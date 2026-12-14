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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Chains
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord

def mix42 (a b : Word) := (b <<< 42) ||| (a >>> 22)

theorem mix42_spec (a b : Word) :
    (mix42 a b).toNat = a.toNat / 2^22 + b.toNat % 2^22 * 2^42 := by
  have h : (a >>> 22).toNat < 2^42 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have := a.isLt;omega
  rw [mix42,BitVec.or_comm,concatenate _ _ 42 22 rfl h,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

def foldWords (head extra : Word) (a b c : FtsVerify.Triple) : ℕ → Word
  | 0 => head
  | 1 => (a.low <<< 40) ||| extra
  | 2 => mix40 a.low a.middle
  | 3 => mix40 a.middle a.high ||| (b.low <<< 41)
  | 4 => mix41 b.low b.middle
  | 5 => (c.low <<< 42) ||| mix41 b.middle b.high
  | 6 => mix42 c.low c.middle
  | _ => mix42 c.middle c.high

/-- Eight consecutive stores pack three 129-bit nodes without a gap.
The same layout is used by the leaf compression. -/
theorem fold_block {head extra : Word} {a b c : FtsVerify.Triple} {x y z : Node}
    (ha : a.Holds x) (hb : b.Holds y) (hc : c.Holds z) (he : extra.toNat < 2^40)
    (tag l tr i j st ctr : ℕ)
    (ht : head.toNat + extra.toNat * 2^64 =
      tag + 256 * (l + 4 * (tr + 2^37 * (i + 1024 * (j + 32 * (st + 128 * ctr)))))) :
    S2795.Wire.packWords 8 (foldWords head extra a b c) = HT.block tag l tr i j st ctr x y z := by
  have hw : (S2795.Wire.packWords 8 (foldWords head extra a b c)).toNat =
      head.toNat + ((a.low <<< 40) ||| extra).toNat * 2^64 +
      (mix40 a.low a.middle).toNat * 2^128 +
      (mix40 a.middle a.high ||| (b.low <<< 41)).toNat * 2^192 +
      (mix41 b.low b.middle).toNat * 2^256 +
      ((c.low <<< 42) ||| mix41 b.middle b.high).toNat * 2^320 +
      (mix42 c.low c.middle).toNat * 2^384 + (mix42 c.middle c.high).toNat * 2^448 := by
    simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [foldWords]
  have hh := ha.2
  have hh' := hb.2
  have hh'' := hc.2
  have hm : (mix40 a.middle a.high).toNat < 2^41 := by
    rw [mix40_spec];have := a.middle.isLt;omega
  have hn : (mix41 b.middle b.high).toNat < 2^42 := by
    rw [mix41_spec];have := b.middle.isLt;omega
  have hp : (S2795.Wire.packWords 8 (foldWords head extra a b c)).toNat =
      head.toNat + extra.toNat * 2^64 + 2^104*(x.toNat + 2^129*(y.toNat + 2^129*z.toNat)) := by
    rw [hw,BitVec.or_comm _ extra,concatenate _ _ 40 24 rfl he,mix40_spec,
      concatenate _ _ 41 23 rfl hm,mix40_spec,mix41_spec,
      BitVec.or_comm _ (mix41 b.middle b.high),concatenate _ _ 42 22 rfl hn,mix41_spec,
      mix42_spec,mix42_spec,FtsVerify.Triple.value ha,FtsVerify.Triple.value hb,FtsVerify.Triple.value hc]
    omega
  rw [ht] at hp
  apply BitVec.eq_of_toNat_eq
  rw [HT.block,BitVec.toNat_ofNat]
  have := (S2795.Wire.packWords 8 (foldWords head extra a b c)).isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def payload (u : MachineState) :=
  foldWords (u.getReg .x30 ||| u.getReg .x6) (u.getReg .x14 >>> 2)
    (loadNode u (u.getReg .x17)) (firstEnd u) (secondEnd u)

theorem payload_spec {u : MachineState} {p : Pos} {l j i : ℕ} {x : Node} {ends : List Node}
    (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l) (hi : i < 128)
    (hh : (u.getReg .x6).toNat = Fast.headerWord p l j 0)
    (hc : (u.getReg .x14).toNat = i) (hs : u.getReg .x30 = u.getReg .x14 <<< 62)
    (hx : NodeAt u (u.getReg .x17) x)
    (hy : (firstEnd u).Holds (ends.getD (rowAt l j i) 0))
    (hz : (secondEnd u).Holds (ends.getD (rowAt l j i+1) 0)) :
    S2795.Wire.packWords 8 (payload u) = HT.step p l j i ends x := by
  have hj'' : j < 32 := by have := smallL hl;omega
  have ht : (u.getReg .x14 >>> 2).toNat = i/4 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hc]
  simp only [HT.step,if_neg (not_lt_of_ge hj)]
  apply fold_block (a := loadNode u (u.getReg .x17)) hx hy hz (by rw [ht];omega)
  rw [hs,BitVec.or_comm,with_stage hl hj'' hh hc,BitVec.toNat_ofNat,ht,
    Fast.header_split _ _ _ _ hl hj'']
  simp [Fast.headerWord]

def sentFold (k : Caller) (s : MachineState) :=
  foldSendRun.res.st.toState s (loc k 652)
def sendRegs : List Reg := [.x5,.x10,.x11,.x12,.x20,.x21,.x22,.x23,.x24]

theorem fold_store (k : Caller) (s : MachineState) {fp : Word} (hf : s.getReg .x8 = fp)
    (a : Word) :
    (sentFold k s).getMem a = storeBlock s (back fp 272) (payload s) a := by
  rw [sentFold,SymState.toState_getMem]
  simp only [foldSendRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,
    show 0#64 = (0 : Word) from rfl]
  unfold storeBlock
  rw [back_plus fp 272 56 (by decide) (by decide)]
  rw [back_plus fp 272 48 (by decide) (by decide)]
  rw [back_plus fp 272 40 (by decide) (by decide)]
  rw [back_plus fp 272 32 (by decide) (by decide)]
  rw [back_plus fp 272 24 (by decide) (by decide)]
  rw [back_plus fp 272 16 (by decide) (by decide)]
  rw [back_plus fp 272 8 (by decide) (by decide)]
  rw [back_plus fp 272 0 (by decide) (by decide)]
  rfl

theorem send_steps (k : Caller) {s : MachineState} {fp : Word}
    (hp : s.pc = loc k 488) (hf : s.getReg .x8 = fp) (hr : Room fp)
    (ha : accessible (s.getReg .x17)) :
    Steps k.img s 41 41 (sentFold k s) ∧ RegsPreserved sendRegs s (sentFold k s) ∧
    (sentFold k s).getReg .x10 = back fp 272 ∧ (sentFold k s).getReg .x11 = 64 ∧
    (sentFold k s).getReg .x12 = back fp 208 ∧ (sentFold k s).getReg .x5 = 0 := by
  have ho : foldSendRun.res.obligs s := by
    simp only [Result.obligs,foldSendRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨hr.valid 216 (by decide) (by decide) rfl,
      hr.valid 224 (by decide) (by decide) rfl,
      hr.valid 232 (by decide) (by decide) rfl,
      hr.valid 240 (by decide) (by decide) rfl,
      hr.valid 248 (by decide) (by decide) rfl,
      hr.valid 256 (by decide) (by decide) rfl,
      hr.valid 264 (by decide) (by decide) rfl,
      hr.valid 272 (by decide) (by decide) rfl,ha.2.2,ha.2.1,ha.1⟩
  have hh := symRun_reloc foldSendRun rfl (foldSend_at k) s hp ho
  have he : foldSendRun.res.pc.eval s + (loc k 488 - 0x1000#64) = loc k 652 := by
    cases k <;> rfl
  rw [he] at hh
  refine ⟨hh,SymState.regsPreserved rfl _ _,?_,rfl,?_,rfl⟩
  all_goals simp only [sentFold,SymState.toState_getReg,foldSendRun.res,RegFile.get,E.eval,
    BinOp.eval,hf];rfl

structure FoldReply (u : MachineState) (fp : Word) (ans : Answer) : Prop where
  first : u.getMem (back fp 208) = ans.extractLsb' 0 64
  second : u.getMem (back fp 200) = b ans
  third : u.getMem (back fp 192) = c ans
  fourth : u.getMem (back fp 184) = d ans

theorem sent_safe {s v : MachineState} {fp : Word} {f : ℕ → Word}
    (hr : Room fp) (h₃ : v.getReg .x12 = back fp 208)
    (hm : ∀ a, v.getMem a = storeBlock s (back fp 272) f a) (ans : Answer) :
    scratchOnly fp s (writeHash v ans) := by
  intro a ha
  have ne (i n : ℕ) (hi : i ≤ 272) (hh : n+88 ≤ i) : a ≠ back fp i + BitVec.ofNat 64 n := by
    have := hr.1
    intro he
    rw [outsideScratch,he,back_plus fp i n (by omega) hi,hr.addr (by omega) (by omega)] at ha
    omega
  have hn : a ≠ back fp 208 := by simpa using ne 208 0 (by decide) (by decide)
  rw [writeHash_getMem_ne,hm,storeBlock]
  · repeat' rw [if_neg (ne _ _ (by decide) (by decide))]
  · rw [h₃];exact hn
  all_goals rw [h₃];exact ne _ _ (by decide) (by decide)

structure SentAnswer (k : Caller) (s v : MachineState) (fp : Word) (ans : Answer) : Prop where
  pc : v.pc = loc k 656
  reply : FoldReply v fp ans
  regs : RegsPreserved sendRegs s v
  mem : scratchOnly fp s v

theorem call_steps (k : Caller) {s : MachineState} {fp : Word} {q : Block}
    (hp : s.pc = loc k 488) (hf : s.getReg .x8 = fp) (hr : Room fp)
    (ha : accessible (s.getReg .x17)) (hq : S2795.Wire.packWords 8 (payload s) = q) :
    SimRun k.img s (ask q) 42
      (fun v ans c => SentAnswer k s v fp ans ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 171) := by
  obtain ⟨hs,hg,h₁,h₂,h₃,h₅⟩ := send_steps k hp hf hr ha
  have hm := fold_store k s hf
  have ht := hr.addr (i:=272) (by decide) (by decide)
  have hv : hashArgumentsValid (sentFold k s) = true := by
    have := hr.addr (i:=208) (by decide) (by decide)
    apply hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) <;> unfold Room at hr <;> omega
  have hx : hashInput (sentFold k s) = asQuery q := by
    rw [read_block hm _ _ h₁ h₂,hq] <;> unfold Room MEMORY_BYTES at hr <;> omega
  have he : fetch k.img (sentFold k s) = some (.base .ECALL) := by
    exact CodeAt.fetch_at (fold_call_at k) 0 _ rfl _ (by cases k <;> rfl)
  refine (SimRun.steps_then hs (SimRun.of_hash he h₅ hv hx)).conseq le_rfl ?_
  rintro v ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sentFold k s) ans
  rw [h₃,back_plus fp 208 8 (by decide) (by decide),back_plus fp 208 16 (by decide) (by decide),
    back_plus fp 208 24 (by decide) (by decide)] at hw
  refine ⟨⟨?_,⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,
    fun r h => (writeHash_getReg _ _ _).trans (hg r h),sent_safe hr h₃ hm ans⟩,rfl,rfl,rfl⟩
  rw [writeHash_pc];cases k <;> rfl

def storeNode (s : MachineState) (ptr : Word) (t : FtsVerify.Triple) (a : Word) :=
  if a = ptr+16#64 then t.high else if a = ptr+8#64 then t.middle else
  if a = ptr then t.low else s.getMem a

theorem store_spec {s v : MachineState} {ptr : Word} {t : FtsVerify.Triple} {x : Node}
    (h : ∀ a, v.getMem a = storeNode s ptr t a) (ht : t.Holds x) :
    NodeAt v ptr x ∧ ∀ a, untouched a ptr → v.getMem a = s.getMem a := by
  constructor
  · simp [NodeAt,h,storeNode]
    exact ⟨ht.1,Nat.le_of_lt_succ ht.2⟩
  · intro a ha
    rw [h,storeNode,if_neg ha.2.2,if_neg ha.2.1,if_neg ha.1]

def nextPC (k : Caller) (i last : ℕ) := if i = last then loc k 852 else loc k 764

def stepped (k : Caller) (s : MachineState) (i last : ℕ) :=
  foldReadRun.res.st.toState s (nextPC k (i+1) last)

theorem reduce_mem (k : Caller) (s : MachineState) {fp : Word} {ans : Answer} (i last : ℕ)
    (hf : s.getReg .x8 = fp) (hm : s.getReg .x31 = 135#64) (hr : FoldReply s fp ans)
    (a : Word) :
    (stepped k s i last).getMem a = storeNode s (s.getReg .x17) (chainNode ans) a := by
  rw [stepped,SymState.toState_getMem]
  simp only [foldReadRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf,hm,
    show fp+18446744073709551408#64 = back fp 208 by rfl,
    show fp+18446744073709551416#64 = back fp 200 by rfl,
    show fp+18446744073709551424#64 = back fp 192 by rfl,
    show fp+18446744073709551432#64 = back fp 184 by rfl,
    hr.first,hr.second,hr.third,hr.fourth,
    show (63#64).toNat % 64 = 63 from rfl,parity,show (7#64).toNat % 64 = 7 from rfl,mask_low,
    show 0#64 = (0 : Word) from rfl,add_zero]
  rw [add_right_comm _ (d ans >>> ((1#64).toNat % 64))]
  rfl

def readRegs : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14,.x18,.x30]

theorem read_steps (k : Caller) {s : MachineState} {fp : Word} {i last : ℕ}
    (hp : s.pc = loc k 656) (hf : s.getReg .x8 = fp) (hr : Room fp)
    (ha : accessible (s.getReg .x17)) (hi : (s.getReg .x14).toNat = i)
    (hl : (s.getReg .x15).toNat = last) (hb : i < last) :
    Steps k.img s 27 33 (stepped k s i last) ∧ RegsPreserved readRegs s (stepped k s i last) ∧
    ((stepped k s i last).getReg .x14).toNat = i+1 ∧
    (stepped k s i last).getReg .x13 = s.getReg .x13 + 18446744073709551615#64 ∧
    (stepped k s i last).getReg .x30 = s.getReg .x30 + s.getReg .x9 := by
  have ho : foldReadRun.res.obligs s := by
    simp only [Result.obligs,foldReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hf,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨ha.2.2,ha.2.1,ha.1,hr.valid 184 (by decide) (by decide) rfl,
      hr.valid 200 (by decide) (by decide) rfl,hr.valid 208 (by decide) (by decide) rfl,
      hr.valid 192 (by decide) (by decide) rfl⟩
  have hh := symRun_reloc foldReadRun rfl (foldRead_at k) s hp ho
  have hx : (s.getReg .x14 + 1#64).toNat = i+1 := by
    have := (s.getReg .x15).isLt
    rw [BitVec.toNat_add,hi,show (1#64).toNat = 1 by rfl];omega
  have he : s.getReg .x15 = s.getReg .x14 + 1#64 ↔ i+1 = last := by
    rw [BitVec.toNat_eq,hx,hl,eq_comm]
  have hc : foldReadRun.res.pc.eval s + (loc k 656 - 0x1000#64) = nextPC k (i+1) last := by
    simp only [foldReadRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,he,nextPC]
    split <;> cases k <;> rfl
  rw [hc] at hh
  exact ⟨hh,SymState.regsPreserved rfl _ _,hx,rfl,rfl⟩

structure FoldAt (k : Caller) (s u : MachineState) (p : Pos) (l j i last : ℕ) (x : Node) :
    Prop extends ActiveFrame s u where
  pc : u.pc = nextPC k i last
  fp : u.getReg .x8 = s.getReg .x2
  src : u.getReg .x17 = s.getReg .x17
  ends : u.getReg .x16 = s.getReg .x16
  ctr : (u.getReg .x14).toNat = i
  stop : (u.getReg .x15).toNat = last
  head : (u.getReg .x6).toNat = Fast.headerWord p l j 0
  last3 : u.getReg .x7 = BitVec.ofNat 64 (L l-3)
  m : u.getReg .x28 = BitVec.ofNat 64 (fM l)
  count : i < last → (u.getReg .x13).toNat = countAt l j i
  stage : u.getReg .x30 = u.getReg .x14 <<< 62
  inc : u.getReg .x9 = 1#64 <<< 62
  modulus : u.getReg .x31 = 135#64
  input : NodeAt u (s.getReg .x17) x
  mem : OutsideSrc s u

theorem start_fold {k : Caller} {s : MachineState} {p : Pos} {l j i last : ℕ} {x : Node}
    (h : Incoming k s p l j i last x) (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l)
    (hi : i < last) (hb : last ≤ w l-1) :
    ∃ t, Steps k.img s 52 52 t ∧ FoldAt k s t p l j i last x := by
  obtain ⟨u,hu,cu⟩ := begin_chain h hl hj'
  obtain ⟨v,hv,pv,gv,mv⟩ := test_fold cu hj hi.le
  rw [if_neg hi.ne] at pv
  have mm : SafeMem s v := fun a ha => (congrFun mv a).trans (cu.mem a ha)
  have ct := h.tables.keep hl h.low h.high mm
  obtain ⟨t,ht,rt⟩ := enter_steps k hl hj hj' (by omega : i < w l-1) pv
    (by rw [gv,cu.index]) (by rw [gv,cu.ctr]) ((gv _).trans cu.len)
    ((gv _).trans cu.off) ct.width
  have gt (r : Reg) (hr : r ∉ entryRegs) := (rt.regs r hr).trans (gv r)
  have mt : SafeMem s t := fun a ha => (congrFun rt.mem a).trans (mm a ha)
  have gg : keeps s t := by
    intro r hr
    refine (gt _ ?_).trans (cu.regs r hr)
    simp only [liveRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide
  have ms : SavedRegs s t (s.getReg .x2) :=
    fun r hr => (congrFun (rt.mem.trans mv) _).trans (cu.saved r hr)
  refine ⟨_,(hu.trans hv).trans ht,
    ⟨(gt _ (by decide)).trans cu.sp,(gt _ (by decide)).trans cu.dst,gg,ms⟩,
    ?_,(gt _ (by decide)).trans cu.fp,(gt _ (by decide)).trans cu.src,
    (gt _ (by decide)).trans cu.ends,?_,?_,?_,(gt _ (by decide)).trans cu.last3,
    rt.m,fun _ => rt.count,?_,rt.inc,rt.modulus,mt.src h,fun a ha _ => mt a ha⟩
  · rw [nextPC,if_neg hi.ne,rt.pc]
  · rw [gt _ (by decide),cu.ctr]
  · rw [gt _ (by decide),cu.stop]
  · rw [gt _ (by decide),cu.head]
  · rw [rt.stage,rt.regs _ (by decide)]

theorem count_down {a : Word} {l j i : ℕ} (hl : l < 4) (hj : j < L l)
    (hi : i+1 < w l-1) (ha : a.toNat = countAt l j i) :
    (a + 18446744073709551615#64).toNat = countAt l j (i+1) := by
  have := smallL hl
  have hw : w l ≤ 128 := by interval_cases l <;> decide
  rw [BitVec.toNat_add,ha,show (18446744073709551615#64).toNat = 2^64-1 by rfl]
  unfold countAt
  omega

theorem inc_stage {a b : Word} {i : ℕ} (ha : a.toNat = i) (hb : b.toNat = i+1) :
    (a <<< 62) + (1#64 <<< 62) = b <<< 62 := by
  have he : b = a + 1#64 := by
    rw [BitVec.toNat_eq,BitVec.toNat_add,ha,hb,show (1#64).toNat = 1 by rfl]
    have := b.isLt;omega
  rw [he,BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.shiftLeft_eq_mul_twoPow,add_mul]

def beforeRead : List Reg :=
  [.x5,.x10,.x11,.x12,.x18,.x19,.x20,.x21,.x22,.x23,.x24]
def afterRead : List Reg := .x13 :: .x14 :: .x30 :: beforeRead

theorem fold_advance {k : Caller} {s u v t : MachineState} {l j i last i₀ : ℕ} {p : Pos}
    {x₀ x : Node} {ans : Answer}
    (h : Incoming k s p l j i₀ last x₀) (hl : l < 4) (hj : j < L l)
    (hb : last ≤ w l-1) (hi : i < last) (hu : FoldAt k s u p l j i last x)
    (gv : RegsPreserved loadRegs u v) (mv : v.mem = u.mem)
    (ht : SentAnswer k v t (s.getReg .x2) ans) :
    ∃ z, Steps k.img t 27 33 z ∧ FoldAt k s z p l j (i+1) last (reduce chainRadix ans) := by
  have gt : RegsPreserved beforeRead u t :=
    gv.trans ht.regs (by simp [loadRegs,beforeRead]) (by simp [sendRegs,beforeRead])
  have src := (gt _ (by decide)).trans hu.src
  have fp := (gt _ (by decide)).trans hu.fp
  have ctr : (t.getReg .x14).toNat = i := by rw [gt _ (by decide),hu.ctr]
  have stop : (t.getReg .x15).toNat = last := by rw [gt _ (by decide),hu.stop]
  have mod := (gt _ (by decide)).trans hu.modulus
  obtain ⟨hz,gz,iz,dz,sz⟩ := read_steps k ht.pc fp h.room (by rw [src];exact h.src) ctr stop hi
  have g : RegsPreserved afterRead u (stepped k t i last) := gt.trans gz
    (by simp [afterRead,beforeRead]) (by simp [afterRead,readRegs,beforeRead])
  have hm := reduce_mem k t i last fp mod ht.reply
  rw [src] at hm
  obtain ⟨hx,mz⟩ := store_spec hm (chain_node ans)
  have mt : scratchOnly (s.getReg .x2) u t := fun a ha =>
    (ht.mem a ha).trans (congrFun mv a)
  have saved := (mt.saved h.room hu.saved).keep h.room (v:=stepped k t i last)
    (fun a ha hb => mz a (not_spilled h.room h.srcFar ha hb))
  have gg : keeps s (stepped k t i last) := by
    intro r hr
    refine (g _ ?_).trans (hu.regs r hr)
    simp only [liveRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide
  refine ⟨_,hz,⟨(g _ (by decide)).trans hu.sp,(g _ (by decide)).trans hu.dst,gg,saved⟩,
    rfl,(g _ (by decide)).trans hu.fp,(g _ (by decide)).trans hu.src,(g _ (by decide)).trans hu.ends,
    iz,?_,?_,(g _ (by decide)).trans hu.last3,(g _ (by decide)).trans hu.m,?_,?_,
    (g _ (by decide)).trans hu.inc,(g _ (by decide)).trans hu.modulus,hx,?_⟩
  · rw [g _ (by decide),hu.stop]
  · rw [g _ (by decide),hu.head]
  · intro hi'
    rw [dz,gt _ (by decide)]
    exact count_down hl hj (by omega) (hu.count hi)
  · rw [sz,gt _ (by decide),gt _ (by decide),hu.stage,hu.inc]
    exact inc_stage hu.ctr iz
  · intro a ha hn
    exact (mz a hn).trans ((mt a ha.out).trans (hu.mem a ha hn))

theorem folded_step {k : Caller} {s u : MachineState} {l j i last i₀ : ℕ} {p : Pos}
    {x₀ x : Node} {ends : List Node}
    (h : Incoming k s p l j i₀ last x₀) (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l)
    (hb : last ≤ w l-1) (hi : i < last) (hu : FoldAt k s u p l j i last x)
    (he : Endpoints s l ends) :
    SimRun k.img u (ask (HT.step p l j i ends x)) 88
      (fun z ans c => FoldAt k s z p l j (i+1) last (reduce chainRadix ans) ∧
        c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles ≤ 226) := by
  have pc := hu.pc
  rw [nextPC,if_neg hi.ne] at pc
  obtain ⟨v,n,hv,hn,pv,vy,vz,gv,mv⟩ := pair_to_regs hl hj hj' (by omega) he
    hu.mem pc (hu.count hi) hu.m hu.last3 hu.ends
  have hw : w l ≤ 128 := by interval_cases l <;> decide
  have vs := (gv _ (by decide)).trans hu.src
  have hx : NodeAt v (v.getReg .x17) x := by
    have hm (a : Word) : v.getMem a = u.getMem a := congrFun mv a
    rw [NodeAt,vs,hm,hm,hm];exact hu.input
  have hq := payload_spec (p:=p) hl hj hj' (by omega : i < 128)
    (by rw [gv _ (by decide),hu.head]) (by rw [gv _ (by decide),hu.ctr])
    (by rw [gv _ (by decide),gv _ (by decide),hu.stage]) hx vy vz
  have hh := call_steps k pv ((gv _ (by decide)).trans hu.fp) h.room (by rw [vs];exact h.src) hq
  have hh' := hh.then_steps_var (M:=27)
    (Q:=fun z ans fee => FoldAt k s z p l j (i+1) last (reduce chainRadix ans) ∧
      fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles = 204) (by
    rintro t ans fee ⟨ht,ha,hb',hc⟩ _
    obtain ⟨z,hz,cz⟩ := fold_advance h hl hj' hb hi hu gv mv ht
    exact ⟨27,33,z,le_rfl,hz,cz,by simp [ExecCost.add,ha],by simp [ExecCost.add,hb'],
      by simp [ExecCost.add,hc]⟩)
  refine (SimRun.steps_then hv hh').conseq (by omega) ?_
  rintro z ans c ⟨fee,⟨hz,hc,hb',hf⟩,_,rfl⟩ _
  exact ⟨hz,by simp [ExecCost.add,hc],by simp [ExecCost.add,hb'],
    by change n+3+fee.cycles ≤ 226;omega⟩

def FoldDone (k : Caller) (s : MachineState) (n : ℕ)
    (z : MachineState) (y : Node) (c : ExecCost) : Prop :=
  AtCopy k s z y ∧ c.calls = n ∧ c.blocks = n ∧ c.cycles ≤ 226*n

theorem fold_loop {k : Caller} {s : MachineState} {l j last i₀ : ℕ} {p : Pos}
    {x₀ : Node} {ends : List Node}
    (h : Incoming k s p l j i₀ last x₀) (hl : l < 4) (hj : L l-3 ≤ j) (hj' : j < L l)
    (hb : last ≤ w l-1) (he : Endpoints s l ends) (n i : ℕ) (u : MachineState) (x : Node)
    (hi : i+n = last) (hu : FoldAt k s u p l j i last x) :
    SimRun k.img u (HT.walkM ask p l j ends n i x) (88*n) (FoldDone k s n) := by
  induction n generalizing i u x with
  | zero =>
    rw [Nat.add_zero] at hi
    have hp := hu.pc
    rw [nextPC,if_pos hi] at hp
    rw [HT.walkM]
    refine (SimRun.of_steps_val x (Steps.refl _)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨hu.toActiveFrame,hp,hu.src,hu.input,hu.mem⟩,rfl,rfl,le_rfl⟩
  | succ n ih =>
    have ht := folded_step h hl hj hj' hb (by omega) hu he
    rw [HT.walkM]
    refine (SimRun.bind (m₂:=88*n) (P₂:=fun _ _ _ => FoldDone k s n) ht ?_).conseq (by omega) ?_
    · rintro v ans fee ⟨hv,_⟩ _
      exact ih (i+1) v _ (by omega) hv
    · rintro z y c ⟨v,ans,a,b,⟨_,ha,ha',ta⟩,_,⟨hz,hb,hb',tb⟩,_,rfl⟩ _
      refine ⟨hz,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

/-- Full folded chain subroutine, including the unpaired final endpoint,
variable-length chain and return to either native caller. -/
theorem folded {k : Caller} {s : MachineState} {p : Pos} {l j i last n : ℕ}
    {x : Node} {ends : List Node} (h : Incoming k s p l j i last x) (hl : l < 4)
    (hj : L l-3 ≤ j) (hj' : j < L l) (hb : last ≤ w l-1) (hi : i+n = last)
    (he : Endpoints s l ends) :
    SimRun k.img s (HT.walkM ask p l j ends n i x) (70 + 88*n)
      (WalkPost s n (70 + 226*n)) := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.add_zero] at hi
    subst last
    obtain ⟨u,m,hu,hm,cu⟩ := empty_steps h hl hj'
    rw [HT.walkM]
    refine (SimRun.of_steps_val x hu).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨cu,rfl,rfl,by dsimp;omega⟩
  obtain ⟨u,hu,cu⟩ := start_fold h hl hj hj' (by omega) hb
  have hh := fold_loop h hl hj hj' hb he n i u x hi cu
  have hw := hh.then_steps_var (M:=18) (Q:=WalkPost s n (18+226*n)) (by
    rintro v y fee ⟨hv,hc,hd,hf⟩ _
    obtain ⟨t,ht,ct⟩ := copy_out h hv
    obtain ⟨z,hz,cz⟩ := return_chain h.room ct
    refine ⟨18,18,z,le_rfl,ht.trans hz,cz,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega)
  refine (SimRun.steps_then hu hw).conseq (by omega) ?_
  rintro u y c ⟨fee,⟨hu,hc,hb',hc'⟩,_,rfl⟩ _
  refine ⟨hu,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

end Chains
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace PathChains
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains

/-- 2 instructions, 2 ordinary cycles. -/
def dir0Code : List (BitVec 32) := [
  0x00090513#32, 0xf6090ee3#32]

shrincs_block dir0Run := symRun {noAlias := true} dir0Code 0x1000#64 2

theorem dir0_at : CodeAt verifyImage 0x288c#64 dir0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def dir1Code : List (BitVec 32) := [
  0x000d8513#32, 0xf6991ae3#32]

shrincs_block dir1Run := symRun {noAlias := true} dir1Code 0x1000#64 2

theorem dir1_at : CodeAt verifyImage 0x2894#64 dir1Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def dir2Code : List (BitVec 32) := [
  0x01400513#32, 0xf6dff06f#32]

shrincs_block dir2Run := symRun {noAlias := true} dir2Code 0x1000#64 2

theorem dir2_at : CodeAt verifyImage 0x289c#64 dir2Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 20 instructions, 20 ordinary cycles. -/
def passCutCode : List (BitVec 32) := [
  0x01650533#32, 0x00351593#32, 0x00551513#32, 0x40b50533#32, 0x01950533#32,
  0x56853583#32, 0x000ab683#32, 0xf8b43423#32, 0x56053583#32, 0x55853503#32,
  0x000d3603#32, 0x40db8733#32, 0xf8b43023#32, 0xf6a43c23#32, 0xf3840513#32,
  0xd2840813#32, 0xf7840893#32, 0x00090593#32, 0x000b0693#32, 0x000b8793#32]

shrincs_block passCutRun := symRun {noAlias := true} passCutCode 0x1000#64 20

theorem passCut_at : CodeAt verifyImage 0x280c#64 passCutCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def bumpCutCode : List (BitVec 32) := [
  0xf4843503#32, 0xf4043583#32, 0xf3843603#32, 0x00a9b823#32, 0x00b9b423#32,
  0x00c9b023#32, 0x001b0b13#32, 0x008a8a93#32, 0x01898993#32, 0x016a0e63#32]

shrincs_block bumpCutRun := symRun {noAlias := true} bumpCutCode 0x1000#64 10

theorem bumpCut_at : CodeAt verifyImage 0x2864#64 bumpCutCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem jump_chain (s : MachineState) (hp : s.pc = 0x285c) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = loc .verifier 0 ∧
      u.getReg .x1 &&& ~~~1#64 = 0x2864 ∧ RegsPreserved [.x1] s u ∧ u.mem = s.mem := by
  let v := execInstrBr s (.AUIPC .x1 0)
  have hf : fetch verifyImage s = some (.base (.AUIPC .x1 0)) := by unfold fetch;rw [hp];rfl
  have h : Steps verifyImage s 1 1 v := Steps.step hf rfl (.refl _)
  have pv : v.pc = 0x2860 := by change s.pc + 4 = _; rw [hp]; rfl
  have hv : fetch verifyImage v = some (.base (.JALR .x1 .x1 0x730)) := by unfold fetch;rw [pv];rfl
  have h2 : Steps verifyImage v 1 1 (execInstrBr v (.JALR .x1 .x1 0x730)) :=
    Steps.step hv rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,rfl⟩
  · simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),hp]
    rfl
  · change (v.pc + 4) &&& ~~~1#64 = _
    rw [pv];rfl
  · intro r hr
    have ne : r ≠ .x1 := by simpa using hr
    simp only [v,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

def startIndex (l : ℕ) : Word := if l = 2 then 42 else 63

structure LoopRegs (s : MachineState) (l j : ℕ) : Prop where
  sp : s.getReg .x2 = 16319456
  fp : s.getReg .x8 = 16320336
  one : s.getReg .x9 = 1
  layer : s.getReg .x18 = BitVec.ofNat 64 l
  out : s.getReg .x19 = endAddr 16319608 j
  len : s.getReg .x20 = BitVec.ofNat 64 (L l)
  digit : s.getReg .x21 = digs j
  idx : s.getReg .x22 = BitVec.ofNat 64 j
  width : s.getReg .x23 = BitVec.ofNat 64 (w l-1)
  side : s.getReg .x24 = cell 69728 l
  fields : s.getReg .x25 = 65552
  leaf : s.getReg .x26 = cell 73104 l
  off : s.getReg .x27 = startIndex l

theorem LoopRegs.keep {u v : MachineState} {l j : ℕ} (h : LoopRegs u l j)
    (hg : ∀ r ∈ FtsVerify.preserved, r ≠ .x1 → v.getReg r = u.getReg r) : LoopRegs v l j := by
  constructor <;> rw [hg _ (by decide) (by decide)]
  exacts
    [h.sp,h.fp,h.one,h.layer,h.out,h.len,h.digit,h.idx,h.width,h.side,h.fields,h.leaf,h.off]

theorem keep_move {s v : MachineState} {l j : ℕ} (h : LoopRegs s l j)
    (hg : RegsPreserved [.x10] s v) : LoopRegs v l j := by
  apply h.keep
  intro r hr _
  apply hg
  simp only [List.mem_singleton]
  intro he
  subst r
  exact absurd hr (by decide)

theorem directions {s : MachineState} {l j : ℕ} (hl : l < 4) (hp : s.pc = 0x288c)
    (h : LoopRegs s l j) :
    ∃ t n, Steps verifyImage s n n t ∧ n ≤ 6 ∧ t.pc = 0x280c ∧
      t.getReg .x10 = BitVec.ofNat 64 (HT.chainOff l) ∧ LoopRegs t l j ∧ t.mem = s.mem := by
  have hh := symRun_reloc dir0Run rfl dir0_at s hp (by trivial)
  obtain ⟨v,hv,pv,av,gv,mv⟩ : ∃ v, Steps verifyImage s 2 2 v ∧
      v.pc = (if l = 0 then 0x280c else 0x2894) ∧ v.getReg .x10 = s.getReg .x18 ∧
      RegsPreserved [.x10] s v ∧ v.mem = s.mem := by
    refine ⟨_,hh,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_pc,dir0Run.res,E.eval,CmpOp.eval,h.layer]
    interval_cases l <;> rfl
  have cv := keep_move h gv
  by_cases h0 : l = 0
  · subst l
    exact ⟨_,_,hv,by decide,pv,av.trans h.layer,cv,mv⟩
  rw [if_neg h0] at pv
  have ht := symRun_reloc dir1Run rfl dir1_at v pv (by trivial)
  obtain ⟨u,hu,pu,au,gu,mu⟩ : ∃ u, Steps verifyImage v 2 2 u ∧
      u.pc = (if l = 1 then 0x289c else 0x280c) ∧ u.getReg .x10 = v.getReg .x27 ∧
      RegsPreserved [.x10] v u ∧ u.mem = v.mem := by
    refine ⟨_,ht,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
    simp only [SymState.toState_pc,dir1Run.res,E.eval,CmpOp.eval,cv.layer,cv.one]
    interval_cases l <;> rfl
  have cu := keep_move cv gu
  by_cases h1 : l = 1
  · subst l
    rw [if_pos rfl] at pu
    have hz := symRun_reloc dir2Run rfl dir2_at u pu (by trivial)
    exact ⟨_,_,(hv.trans hu).trans hz,by decide,rfl,rfl,
      keep_move cu (SymState.regsPreserved rfl _ _),mu.trans mv⟩
  rw [if_neg h1] at pu
  refine ⟨_,_,hv.trans hu,by decide,pu,?_,cu,mu.trans mv⟩
  rw [au,cv.off]
  have : 2 ≤ l := by omega
  interval_cases l <;> rfl

def cutAddr (l j : ℕ) := FtsVerify.digit (57 + (HT.chainOff l + j))

theorem chain_bound {l j : ℕ} (hl : l < 4) (hj : j < L l) :
    HT.chainOff l + j < 85 := by
  interval_cases l <;> norm_num [HT.chainOff,L] at * <;> omega

theorem cut_addr {l j : ℕ} (hl : l < 4) (hj : j < L l) :
    (cutAddr l j).toNat = 66920 + 24*(HT.chainOff l+j) := by
  have := chain_bound hl hj
  rw [cutAddr,FtsVerify.digit,BitVec.toNat_ofNat];omega

theorem cut_access {l j : ℕ} (hl : l < 4) (hj : j < L l) :
    accessible (cutAddr l j) := by
  have := chain_bound hl hj
  have := cut_addr hl hj
  unfold accessible
  refine ⟨?_,?_,?_⟩ <;> apply accessValid_of_nat
  all_goals try simp only [BitVec.toNat_add,show (8#64).toNat=8 by rfl,show (16#64).toNat=16 by rfl]
  all_goals try unfold MEMORY_BYTES
  all_goals try rw [Nat.mod_eq_of_lt (by omega : (cutAddr l j).toNat + 8 < 2^64)]
  all_goals try rw [Nat.mod_eq_of_lt (by omega : (cutAddr l j).toNat + 16 < 2^64)]
  all_goals omega

def cutBase (l j : ℕ) : Word :=
  let r := BitVec.ofNat 64 (HT.chainOff l) + BitVec.ofNat 64 j
  ((r <<< 5) - (r <<< 3)) + 65552

theorem cut_base {l j : ℕ} (hl : l < 4) (hj : j < L l) :
    cutBase l j + 1368#64 = cutAddr l j ∧
    cutBase l j + 1376#64 = cutAddr l j + 8#64 ∧
    cutBase l j + 1384#64 = cutAddr l j + 16#64 := by
  unfold cutBase cutAddr FtsVerify.digit
  dsimp only
  have := chain_bound hl hj
  refine ⟨?_,?_,?_⟩ <;> rw [BitVec.toNat_eq]
  all_goals simp only [bv_ofNat_add,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,show (65552 : Word).toNat = 65552 by rfl]
  all_goals omega

def cutIn : Word := 16320200
def cutOut : Word := 16320136
def endsBase : Word := 16319608
def stack : Word := 16319456

def passed (s : MachineState) :=
  passCutRun.res.st.toState s 0x285c

theorem pass_steps {s : MachineState} {l j : ℕ} (hl : l < 4) (hj : j < L l)
    (h : LoopRegs s l j) (hp : s.pc = 0x280c) (hc : s.getReg .x10 = BitVec.ofNat 64 (HT.chainOff l)) :
    Steps verifyImage s 20 20 (passed s) ∧ LoopRegs (passed s) l j := by
  obtain ⟨a,b,c⟩ := cut_base hl hj
  unfold cutBase at a b c
  have hv := cut_access hl hj
  have hu : accessValid (digs j) 8 = true :=
    cell_valid digs_room (by have := smallL hl;omega)
  have ho : passCutRun.res.obligs s := by
    simp only [Result.obligs,passCutRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.fp,h.digit,h.fields,h.leaf,h.idx,hc,show 0#64 = (0 : Word) from rfl,add_zero,
      show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,a,b,c]
    have hx := cut_addr hl hj
    have hh := chain_bound hl hj
    have hn : cutAddr l j ≠ 16320336 + 18446744073709551496#64 := by
      change cutAddr l j ≠ 16320216#64;rw [Ne,BitVec.toNat_eq,show (16320216#64).toNat = 16320216 by rfl];omega
    have hn' : cutAddr l j+8#64 ≠ 16320336 + 18446744073709551496#64 := by
      change cutAddr l j+8#64 ≠ 16320216#64;rw [Ne,BitVec.toNat_eq,BitVec.toNat_add,show (8#64).toNat = 8 by rfl,show (16320216#64).toNat = 16320216 by rfl];omega
    exact ⟨by decide,by decide,by interval_cases l <;> decide,by interval_cases l <;> decide,
      hn,hv.1,hn',hv.2.1,by decide,hu,hv.2.2⟩
  have hh := symRun_reloc passCutRun rfl passCut_at s hp ho
  have hg : RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17] s (passed s) :=
    SymState.regsPreserved rfl _ _
  refine ⟨hh,h.keep ?_⟩
  intro r hr _
  apply hg
  simp only [FtsVerify.preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

structure RawArgs (s : MachineState) (p : Pos) (l j d : ℕ) : Prop where
  dst : s.getReg .x10 = cutOut
  layer : s.getReg .x11 = BitVec.ofNat 64 l
  leaf : (s.getReg .x12).toNat = HT.leaf p l
  index : (s.getReg .x13).toNat = j
  ctr : (s.getReg .x14).toNat = w l-1-d
  stop : (s.getReg .x15).toNat = w l-1
  ends : s.getReg .x16 = endsBase
  src : s.getReg .x17 = cutIn

theorem pass_args {s : MachineState} {p : Pos} {l j d : ℕ}
    (h : LoopRegs s l j) (hl : l < 4) (hj : j < L l) (hd : d < w l)
    (hc : Coordinates s p l) (he : (s.getMem (digs j)).toNat = d) :
    RawArgs (passed s) p l j d := by
  have := smallL hl
  have hw : w l ≤ 128 := by interval_cases l <;> decide
  constructor
  all_goals simp only [passed,SymState.toState_getReg,passCutRun.res,RegFile.get,E.eval,
    BinOp.eval,h.fp,h.layer,h.leaf,h.digit,h.idx,h.width,show 0#64 = (0 : Word) by rfl]
  · rfl
  · exact hc.leaf
  · exact bv_ofNat_toNat_of_lt (by omega)
  · rw [BitVec.toNat_sub,BitVec.toNat_ofNat,he];omega
  · exact bv_ofNat_toNat_of_lt (by omega)
  · rfl
  · rfl

theorem pass_mem {s : MachineState} {l j : ℕ} (hl : l < 4) (hj : j < L l)
    (h : LoopRegs s l j) (hc : s.getReg .x10 = BitVec.ofNat 64 (HT.chainOff l)) (a : Word) :
    (passed s).getMem a = copiedTo s (cutAddr l j) cutIn a := by
  obtain ⟨ha,hb,hd⟩ := cut_base hl hj
  unfold cutBase at ha hb hd
  rw [passed,SymState.toState_getMem]
  simp only [passCutRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,h.fields,h.idx,hc,
    show (3#64).toNat % 64 = 3 by rfl,show (5#64).toNat % 64 = 5 by rfl,ha,hb,hd]
  rfl

def constantAddr (a : Word) := a.toNat < 16319184 ∨ 16320336 ≤ a.toNat
def constants (s u : MachineState) := ∀ a, constantAddr a → u.getMem a = s.getMem a

theorem Meta_stable {s u : MachineState} {p : Pos} {l : ℕ} (hl : l < 4)
    (h : Meta .verifier s p l) (hm : constants s u) : Meta .verifier u p l := by
  constructor
  · rw [hm _ (by interval_cases l <;> unfold constantAddr <;> decide)];exact h.len
  · rw [hm _ (by interval_cases l <;> unfold constantAddr <;> decide)];exact h.width
  · rw [hm _ (by interval_cases l <;> unfold constantAddr <;> decide)];exact h.tree

theorem away_in {a : Word} (ha : constantAddr a) : untouched a cutIn := by
  refine ⟨?_,?_,?_⟩ <;> intro he <;> subst a <;> exact absurd ha (by unfold constantAddr;decide)

theorem prepare_cut {s : MachineState} {p : Pos} {l j d : ℕ} {x : Node}
    (hl : l < 4) (hj : j < L l) (hd : d < w l) (hp : s.pc = 0x288c)
    (h : LoopRegs s l j) (hc : Coordinates s p l) (ht : Parameters s l)
    (he : (s.getMem (digs j)).toNat = d) (hx : NodeAt s (cutAddr l j) x) :
    ∃ t n, Steps verifyImage s n n t ∧ n ≤ 28 ∧
      Incoming .verifier t p l j (w l-1-d) (w l-1) x ∧ t.getReg .x16 = endsBase ∧
      t.getReg .x17 = cutIn ∧ t.getReg .x10 = cutOut ∧ LoopRegs t l j ∧ t.getReg .x1 &&& ~~~1#64 = 0x2864 ∧
      ∀ a, untouched a cutIn → t.getMem a = s.getMem a := by
  obtain ⟨v,n,hv,hn,pv,av,cv,mv⟩ := directions hl hp h
  have vm (a : Word) : v.getMem a = s.getMem a := congrFun mv a
  obtain ⟨hu,cu⟩ := pass_steps hl hj cv pv av
  have vc : Coordinates v p l := ⟨by rw [vm,hc.tree],by rw [vm,hc.leaf]⟩
  have hu' := pass_args cv hl hj hd vc (by rw [vm,he])
  obtain ⟨t,ht',pt,rt,gt,mt⟩ := jump_chain _ (show (passed v).pc = 0x285c from rfl)
  have mx (a : Word) : t.getMem a = copiedTo v (cutAddr l j) cutIn a :=
    (congrFun mt a).trans (pass_mem hl hj cv av a)
  have keep (a : Word) (ha : untouched a cutIn) : t.getMem a = s.getMem a := by
    rw [mx,copiedTo,if_neg ha.1,if_neg ha.2.1,if_neg ha.2.2,vm]
  have ct := cu.keep (v:=t) (fun r _ hr => gt r (by simpa using hr))
  have ht0 := Meta_stable hl (verifier_meta ht hc) (u:=t) (fun a ha => keep _ (away_in ha))
  have hs := (gt _ (by decide)).trans hu'.src
  have ho := (gt _ (by decide)).trans hu'.dst
  have xt : NodeAt t cutIn x := by
    rw [NodeAt,mx,mx,mx]
    simp only [copiedTo,vm]
    exact hx
  refine ⟨_,_,(hv.trans hu).trans ht',by omega,⟨pt,?_,?_,?_,(gt _ (by decide)).trans hu'.layer,
    ?_,?_,?_,?_,ht0,?_,?_,?_,?_,?_⟩,(gt _ (by decide)).trans hu'.ends,hs,ho,ct,rt,keep⟩
  · rw [ct.sp];unfold Room;decide
  · rw [ct.sp];decide
  · rw [ct.sp];decide
  · rw [gt _ (by decide),hu'.leaf]
  · rw [gt _ (by decide),hu'.index]
  · rw [gt _ (by decide),hu'.ctr]
  · rw [gt _ (by decide),hu'.stop]
  · rw [hs];unfold accessible;decide
  · rw [ho];unfold accessible;decide
  · rw [hs];exact xt
  · rw [ct.sp,hs];unfold Far Distant;decide
  · rw [ct.sp,ho];unfold Far Distant;decide

def slot (j : ℕ) := endAddr endsBase j

theorem slot_nat {j : ℕ} (hj : j ≤ 22) : (slot j).toNat = 16319608 + 24*j := by
  rw [slot,endAddr,BitVec.toNat_add,BitVec.toNat_ofNat,show endsBase.toNat = 16319608 by rfl]
  omega

theorem slot_fits {j : ℕ} (hj : j < 22) :
    accessible (slot j) ∧ Far stack (slot j) ∧ untouched (slot j) cutIn ∧
      untouched (slot j + 8#64) cutIn ∧ untouched (slot j + 16#64) cutIn := by
  have := slot_nat hj.le
  have hu : (slot j + 8#64).toNat = 16319616 + 24*j := by
    rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl];omega
  have hv : (slot j + 16#64).toNat = 16319624 + 24*j := by
    rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl];omega
  have ha : accessible (slot j) := by
    refine ⟨?_,?_,?_⟩ <;> apply accessValid_of_nat
    all_goals try unfold MEMORY_BYTES
    all_goals omega
  refine ⟨ha,?_,?_,?_,?_⟩
  · unfold Far Distant;rw [show stack.toNat = 16319456 by rfl];omega
  all_goals
    simp only [untouched,Ne,BitVec.toNat_eq,show cutIn.toNat = 16320200 by rfl,
      show (cutIn+8#64).toNat = 16320208 by rfl,show (cutIn+16#64).toNat = 16320216 by rfl]
    omega

def next (l j : ℕ) : Word := if L l = j then 0x28a4 else 0x288c
def bumped (s : MachineState) (l j : ℕ) :=
  bumpCutRun.res.st.toState s (next l (j+1))

theorem bump_steps {s : MachineState} {l j : ℕ} (hl : l < 4) (hj : j < L l)
    (hp : s.pc = 0x2864) (h : LoopRegs s l j) :
    Steps verifyImage s 10 10 (bumped s l j) ∧ LoopRegs (bumped s l j) l (j+1) := by
  have := smallL hl
  have hv := (slot_fits (by omega : j < 22)).1
  have ho : bumpCutRun.res.obligs s := by
    simp only [Result.obligs,bumpCutRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp,h.out,
      show 0#64 = (0 : Word) by rfl,add_zero]
    exact ⟨hv.1,hv.2.1,hv.2.2,by decide,by decide,by decide⟩
  have hh := symRun_reloc bumpCutRun rfl bumpCut_at s hp ho
  have ht : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j+1) := bv_ofNat_add _ _
  have he : BitVec.ofNat 64 (L l) = BitVec.ofNat 64 (j+1) ↔ L l = j+1 := by
    rw [BitVec.toNat_eq,bv_ofNat_toNat_of_lt (by omega : L l < 2^64),
      bv_ofNat_toNat_of_lt (by omega : j+1 < 2^64)]
  have pc : bumpCutRun.res.pc.eval s + (0x2864#64 - 0x1000#64) = next l (j+1) := by
    simp only [bumpCutRun.res,E.eval,BinOp.eval,CmpOp.eval,h.len,h.idx,ht,beq_iff_eq,he,next]
    split <;> rfl
  rw [pc] at hh
  refine ⟨hh,h.sp,h.fp,h.one,h.layer,?_,h.len,?_,?_,h.width,h.side,h.fields,h.leaf,h.off⟩
  all_goals simp only [bumped,SymState.toState_getReg,bumpCutRun.res,RegFile.get,E.eval,
    BinOp.eval,h.out,h.digit,h.idx]
  · unfold endAddr
    rw [add_assoc,bv_ofNat_add,Nat.mul_succ]
  · exact cell_next _ _
  · exact ht

theorem bump_mem {s : MachineState} {l j : ℕ} (h : LoopRegs s l j) (a : Word) :
    (bumped s l j).getMem a = copiedTo s cutOut (slot j) a := by
  rw [bumped,SymState.toState_getMem]
  simp only [bumpCutRun.res,memEval,Addr.eval,E.eval,h.fp,h.out,
    show 0#64 = (0 : Word) by rfl,add_zero]
  rfl

def protectedAt (j : ℕ) (a : Word) :=
  a.toNat < 16319184 ∨ (16319456 ≤ a.toNat ∧ a.toNat < 16319608+24*j) ∨ 16320224 ≤ a.toNat

def Retains (s u : MachineState) (j : ℕ) := ∀ a, protectedAt j a → u.getMem a = s.getMem a

theorem Retains.constant {s u : MachineState} {j : ℕ} (h : Retains s u j) : constants s u := by
  intro a ha
  apply h;unfold protectedAt;unfold constantAddr at ha;omega

theorem Retains.trans {s u v : MachineState} {j k : ℕ}
    (h : Retains s u j) (h' : Retains u v k) (hk : j ≤ k) : Retains s v j := by
  intro a ha
  exact (h' a (by unfold protectedAt at *;omega)).trans (h a ha)

theorem protected_ok {j : ℕ} (hj : j < 22) {a : Word} (ha : protectedAt j a) :
    Distant stack a ∧ untouched a cutIn ∧ untouched a cutOut ∧ untouched a (slot j) := by
  have hs := slot_nat hj.le
  have hu : (slot j+8#64).toNat = 16319616 + 24*j := by
    rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl];omega
  have hv : (slot j+16#64).toNat = 16319624 + 24*j := by
    rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl];omega
  unfold protectedAt at ha
  refine ⟨?_,?_,?_,?_⟩
  · unfold Distant;rw [show stack.toNat = 16319456 by rfl];omega
  · simp only [untouched,Ne,BitVec.toNat_eq,show cutIn.toNat = 16320200 by rfl,
      show (cutIn+8#64).toNat = 16320208 by rfl,show (cutIn+16#64).toNat = 16320216 by rfl];omega
  · simp only [untouched,Ne,BitVec.toNat_eq,show cutOut.toNat = 16320136 by rfl,
      show (cutOut+8#64).toNat = 16320144 by rfl,show (cutOut+16#64).toNat = 16320152 by rfl];omega
  · simp only [untouched,Ne,BitVec.toNat_eq];omega

theorem Retains.slot_node {s u : MachineState} {x : Node} {j d : ℕ}
    (h : Retains s u j) (hj : j ≤ 22) (hd : d < j)
    (hx : NodeAt s (slot d) x) : NodeAt u (slot d) x := by
  have := slot_nat (by omega : d ≤ 22)
  have ha : protectedAt j (slot d) := by unfold protectedAt;omega
  have hb : protectedAt j (slot d+8#64) := by
    unfold protectedAt;rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl,Nat.mod_eq_of_lt (by omega)];omega
  have hc : protectedAt j (slot d+16#64) := by
    unfold protectedAt;rw [BitVec.toNat_add,show (16#64).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega)];omega
  rw [NodeAt,h _ ha,h _ hb,h _ hc];exact hx

def KnownEnds (s : MachineState) (l j : ℕ) (ends : List Node) : Prop :=
  L l-3 ≤ j → ends.length = L l-3 ∧ ∀ d, d < L l-3 → NodeAt s (slot d) (ends.getD d 0)

theorem KnownEnds.transport {s u : MachineState} {l j : ℕ} {ends : List Node}
    (h : KnownEnds s l j ends) (hj : j < 22) (hm : Retains s u j) :
    KnownEnds u l j ends := by
  intro ha
  obtain ⟨hl,hp⟩ := h ha
  exact ⟨hl,fun d hd => hm.slot_node hj.le (by omega : d < j) (hp d hd)⟩

theorem table_ready {s u : MachineState} {l j : ℕ} {ends : List Node}
    (h : KnownEnds s l j ends) (hj : j < 22) (ha : L l-3 ≤ j)
    (hu : LoopRegs u l j) (hs : u.getReg .x17 = cutIn) (he : u.getReg .x16 = endsBase)
    (hm : ∀ a, untouched a cutIn → u.getMem a = s.getMem a) : Endpoints u l ends := by
  have hh : Retains s u j := fun a h => hm a (protected_ok hj h).2.1
  obtain ⟨hl,hp⟩ := h.transport hj hh ha
  refine ⟨hl,?_⟩
  intro d hd
  rw [he,hs,hu.sp]
  obtain ⟨a,b,c,e,f⟩ := slot_fits (by omega : d < 22)
  exact ⟨a,b,c,e,f,hp d hd⟩

structure Chained (s u : MachineState) (l j : ℕ) (x : Node) : Prop where
  pc : u.pc = next l (j+1)
  regs : LoopRegs u l (j+1)
  out : NodeAt u (slot j) x
  mem : Retains s u j

theorem after_call {s u v : MachineState} {l j : ℕ} {x : Node}
    (hl : l < 4) (hj : j < L l) (hu : LoopRegs u l j)
    (hs : u.getReg .x17 = cutIn) (hd : u.getReg .x10 = cutOut)
    (hr : u.getReg .x1 &&& ~~~1#64 = 0x2864)
    (hm : ∀ a, untouched a cutIn → u.getMem a = s.getMem a) (hv : FinishedChain u v x) :
    ∃ t, Steps verifyImage v 10 10 t ∧ Chained s t l j x := by
  have cv := hu.keep (v:=v) (fun r h _ => hv.regs r h)
  obtain ⟨ht,ct⟩ := bump_steps hl hj (hv.pc.trans hr) cv
  have hx := hv.out
  rw [hd] at hx
  have hy : NodeAt (bumped v l j) (slot j) x := by
    rw [NodeAt,bump_mem cv,bump_mem cv,bump_mem cv]
    simp [copiedTo]
    exact ⟨hx.1,Nat.le_of_lt_succ hx.2⟩
  refine ⟨_,ht,rfl,ct,hy,?_⟩
  intro a ha
  have := smallL hl
  obtain ⟨had,hsi,hdo,hsl⟩ := protected_ok (by omega : j < 22) ha
  rw [bump_mem cv,copiedTo,if_neg hsl.1,if_neg hsl.2.1,if_neg hsl.2.2]
  exact (hv.mem a (by rw [hu.sp];exact had) (by rw [hs];exact hsi)
    (by rw [hd];exact hdo)).trans (hm _ hsi)

def rate (l j : ℕ) := if j < L l-3 then 171 else 226

theorem one_chain {s : MachineState} {p : Pos} {l j d : ℕ} {z : HTFields} {ends : List Node}
    (hl : l < 4) (hj : j < L l) (hd : d < w l) (hp : s.pc = 0x288c)
    (h : LoopRegs s l j) (hc : Coordinates s p l) (ht : Parameters s l)
    (he : (s.getMem (digs j)).toNat = d) (hx : NodeAt s (cutAddr l j) (HT.cut z l j))
    (hy : KnownEnds s l j ends) :
    SimRun verifyImage s (HT.walkM ask p l j ends d (w l-1-d) (HT.cut z l j)) (109+88*d)
      (fun t x c => Chained s t l j x ∧ c.calls = d ∧ c.blocks = d ∧
        c.cycles ≤ 109 + rate l j*d) := by
  obtain ⟨u,n,hu,hn,cu,au,su,du,gu,ru,mu⟩ := prepare_cut hl hj hd hp h hc ht he hx
  have := smallL hl
  have hw : w l ≤ 128 := by interval_cases l <;> decide
  have hh : SimRun verifyImage u (HT.walkM ask p l j ends d (w l-1-d) (HT.cut z l j))
      (71+88*d) (WalkPost u d (71+rate l j*d)) := by
    unfold rate
    split
    · rename_i ha
      exact (ordinary cu hl ha (by omega) (by omega : w l-1-d+d = w l-1) ends).conseq
        (by omega) (fun _ _ _ hc _ => hc)
    · rename_i ha
      have hy' := table_ready hy (by omega) (by omega) gu su au mu
      refine (folded cu hl (by omega) hj le_rfl (by omega : w l-1-d+d = w l-1) hy').conseq
        (by omega) ?_
      rintro _ _ c ⟨hz,hc,hb,hf⟩ _
      exact ⟨hz,hc,hb,by omega⟩
  have hh' := hh.then_steps_var (M:=10)
    (Q:=fun t x c => Chained s t l j x ∧ c.calls = d ∧ c.blocks = d ∧
      c.cycles ≤ 81 + rate l j*d) (by
      rintro v x fee ⟨hv,hc,hb,hf⟩ _
      obtain ⟨t,ht,ct⟩ := after_call hl hj gu su du ru mu hv
      refine ⟨10,10,t,le_rfl,ht,ct,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega)
  refine (SimRun.steps_then hu hh').conseq (by omega) ?_
  rintro t x c ⟨fee,⟨hz,hc,hb,hf⟩,_,rfl⟩ _
  refine ⟨hz,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

end PathChains
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace PathChains
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains

theorem cut_constant {l j : ℕ} (hl : l < 4) (hj : j < L l) :
    constantAddr (cutAddr l j) ∧ constantAddr (cutAddr l j + 8#64) ∧
      constantAddr (cutAddr l j + 16#64) := by
  have := chain_bound hl hj
  have := cut_addr hl hj
  unfold constantAddr
  rw [BitVec.toNat_add,BitVec.toNat_add,show (8#64).toNat = 8 by rfl,show (16#64).toNat = 16 by rfl]
  exact ⟨Or.inl (by omega),Or.inl (by rw [Nat.mod_eq_of_lt (by omega)];omega),
    Or.inl (by rw [Nat.mod_eq_of_lt (by omega)];omega)⟩

theorem constants.coord {s u : MachineState} {p : Pos} {l : ℕ}
    (h : constants s u) (hl : l < 4) (hc : Coordinates s p l) : Coordinates u p l := by
  constructor <;> rw [h _ (by interval_cases l <;> unfold constantAddr <;> decide)]
  exact hc.tree
  exact hc.leaf

theorem constants.params {s u : MachineState} {l : ℕ} (h : constants s u)
    (hl : l < 4) (hp : Parameters s l) : Parameters u l := by
  constructor <;> rw [h _ (by interval_cases l <;> unfold constantAddr <;> decide)]
  exact hp.len
  exact hp.width
  exact hp.sum

structure Inputs (s : MachineState) (p : Pos) (z : HTFields) (l : ℕ) : Prop where
  coord : Coordinates s p l
  params : Parameters s l
  nodes : ∀ j, j < L l → NodeAt s (cutAddr l j) (HT.cut z l j)

theorem Inputs.keep {s u : MachineState} {p : Pos} {z : HTFields} {l : ℕ}
    (h : Inputs s p z l) (hl : l < 4) (hm : constants s u) : Inputs u p z l := by
  refine ⟨hm.coord hl h.coord,hm.params hl h.params,?_⟩
  intro j hj
  obtain ⟨ha,hb,hc⟩ := cut_constant hl hj
  rw [NodeAt,hm _ ha,hm _ hb,hm _ hc];exact h.nodes j hj

def Segment (s : MachineState) (l j : ℕ) (ds : List ℕ) := ∀ k, k < ds.length →
  (s.getMem (digs (j+k))).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l

theorem Segment.keep {s u : MachineState} {l j : ℕ} {ds : List ℕ}
    (h : Segment s l j ds) (hb : j+ds.length ≤ 22) (hm : constants s u) :
    Segment u l j ds := by
  intro k hk
  rw [hm _ (Or.inl (by rw [digs_nat (by omega)];omega))]
  exact h k hk

theorem Segment.tail {s : MachineState} {l j d : ℕ} {ds : List ℕ}
    (h : Segment s l j (d::ds)) : Segment s l (j+1) ds := by
  intro k hk
  have ht := h (k+1) (by simpa)
  rw [show j+(k+1) = j+1+k by omega] at ht
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ] using ht

def batchRate (l endIdx : ℕ) : ℕ := if endIdx ≤ L l-3 then 171 else 226
def Batch (s : MachineState) (l j n : ℕ) (ends : List Node) :=
  j+n ≤ L l-3 ∨ (L l-3 ≤ j ∧ KnownEnds s l j ends)

theorem Batch.head {s : MachineState} {l j n : ℕ} {ends : List Node}
    (h : Batch s l j (n+1) ends) : KnownEnds s l j ends ∧ rate l j = batchRate l (j+(n+1)) := by
  unfold rate batchRate
  rcases h with h|⟨h,h'⟩
  · exact ⟨fun _ => by omega,by rw [if_pos (by omega),if_pos h]⟩
  · exact ⟨h',by rw [if_neg (by omega),if_neg (by omega)]⟩

theorem Batch.tail {s u : MachineState} {l j n : ℕ} {ends : List Node}
    (h : Batch s l j (n+1) ends) (hj : j < 22) (hm : Retains s u j) :
    Batch u l (j+1) n ends := by
  rcases h with h|⟨h,h'⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,fun _ => h'.transport hj hm h⟩

def AllAt (s : MachineState) (j : ℕ) (xs : List Node) :=
  ∀ k, k < xs.length → NodeAt s (slot (j+k)) (xs.getD k 0)

theorem AllAt.cons {s : MachineState} {j : ℕ} {x : Node} {xs : List Node}
    (h : AllAt s (j+1) xs) (hx : NodeAt s (slot j) x) : AllAt s j (x::xs) := by
  intro k hk
  cases k with
  | zero => simpa [List.getD_eq_getElem?_getD] using hx
  | succ k =>
    rw [show j+(k+1) = j+1+k by omega]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ] using h k (by simpa using hk)

structure Returned (s : MachineState) (l j : ℕ) (ds : List ℕ)
    (u : MachineState) (xs : List Node) (fee : ExecCost) : Prop where
  pc : u.pc = next l (j+ds.length)
  regs : LoopRegs u l (j+ds.length)
  len : xs.length = ds.length
  out : AllAt u j xs
  mem : Retains s u j
  calls : fee.calls = ds.sum
  blocks : fee.blocks = ds.sum
  cycles : fee.cycles ≤ 109*ds.length + batchRate l (j+ds.length)*ds.sum

theorem run_batch {l : ℕ} {p : Pos} {z : HTFields} (hl : l < 4) (ends : List Node)
    (ds : List ℕ) (s : MachineState) (j : ℕ) (hb : j+ds.length ≤ L l)
    (hp : s.pc = next l j) (h : LoopRegs s l j) (ht : Inputs s p z l)
    (hd : Segment s l j ds) (he : Batch s l j ds.length ends) :
    SimRun verifyImage s (HT.endsM ask p z l ends ds j) (109*ds.length+88*ds.sum)
      (Returned s l j ds) := by
  induction ds generalizing s j with
  | nil =>
    rw [HT.endsM]
    refine (SimRun.of_steps_val [] (Steps.refl _)).conseq (by simp) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hp,h,rfl,by simp [AllAt],fun _ _ => rfl,rfl,rfl,by simp⟩
  | cons d ds ih =>
    have := smallL hl
    simp only [List.length_cons] at hb he
    have hj : j < L l := by omega
    rw [next,if_neg (by omega)] at hp
    obtain ⟨ha,hr⟩ := he.head
    have hv : (s.getMem (digs j)).toNat = d ∧ d < w l := by
      simpa [List.getD_eq_getElem?_getD] using hd 0 (by simp)
    have hh := one_chain hl hj hv.2 hp h ht.coord ht.params hv.1 (ht.nodes j hj) ha
    rw [hr] at hh
    rw [HT.endsM]
    refine (SimRun.bind (m₂:=109*ds.length+88*ds.sum)
      (P₂:=fun v x _ u ys c => ∃ xs, Returned v l (j+1) ds u xs c ∧ ys = x::xs)
      hh ?_).conseq (by simp only [List.length_cons,List.sum_cons];omega) ?_
    · rintro v x fee ⟨ht',_⟩ _
      have tail := ih v (j+1) (by omega) ht'.pc ht'.regs (ht.keep hl ht'.mem.constant)
        (hd.tail.keep (by omega) ht'.mem.constant) (he.tail (by omega) ht'.mem)
      have hm := tail.map (List.cons x)
      rw [map_eq_bind_pure_comp] at hm
      exact hm
    · rintro u ys c ⟨v,x,a,b,⟨hv,hc,hb',ha'⟩,_,⟨xs,hu,rfl⟩,_,rfl⟩ _
      have had := hu.mem.slot_node (by omega) (Nat.lt_succ_self j) hv.out
      have hk : j+(d::ds).length = j+1+ds.length := by rw [List.length_cons];omega
      refine ⟨by rw [hk];exact hu.pc,by rw [hk];exact hu.regs,by simp [hu.len],hu.out.cons had,
        hv.mem.trans hu.mem (by omega),?_,?_,?_⟩
      · simp [ExecCost.add,hc,hu.calls]
      · simp [ExecCost.add,hb',hu.blocks]
      · have ht' := hu.cycles
        rw [show j+1+ds.length = j+(ds.length+1) by omega] at ht'
        simp only [ExecCost.add,List.length_cons,List.sum_cons,Nat.mul_add]
        omega

theorem Segment.prefix {s : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Segment s l 0 ds) (a : ℕ) : Segment s l 0 (ds.take a) := by
  intro k hk
  rw [List.length_take] at hk
  have he : (ds.take a).getD k 0 = ds.getD k 0 := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega)]
  rw [he];exact h k (by omega)

theorem Segment.suffix {s : MachineState} {l : ℕ} {ds : List ℕ}
    (h : Segment s l 0 ds) (a : ℕ) : Segment s l a (ds.drop a) := by
  intro k hk
  rw [List.length_drop] at hk
  have hh := h (a+k) (by omega)
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.zero_add] using hh

theorem Segment.sum_bound {s : MachineState} {l j : ℕ} {ds : List ℕ}
    (h : Segment s l j ds) : ds.sum ≤ ds.length*(w l-1) := by
  induction ds generalizing j with
  | nil => simp
  | cons d ds ih =>
    have hd : d < w l := by simpa [List.getD_eq_getElem?_getD] using (h 0 (by simp)).2
    have := ih h.tail
    rw [List.sum_cons,List.length_cons,Nat.succ_mul];omega

theorem decode_len {l q : ℕ} {ds : List ℕ} {a : Answer}
    (h : HT.decodeWord l a = some (ds,q)) : ds.length = L l := by
  simp only [HT.decodeWord] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hv
  cases h
  simp only [HT.validDigits,Bool.and_eq_true,beq_iff_eq] at hv
  exact hv.1.1.1.1

def endLists (p : Pos) (z : HTFields) (l : ℕ) (ds : List ℕ) := do
  let es ← HT.endsM ask p z l [] (ds.take (L l-3)) 0
  HT.endsM ask p z l es (ds.drop (L l-3)) (L l-3)

theorem leaf_split (p : Pos) (z : HTFields) (l : ℕ) (ds : List ℕ) :
    HT.leafM ask p z l ds = (do
      let ts ← endLists p z l ds
      let ans ← ask (HT.leafBlock p l ts)
      pure (reduce merkleRadix ans)) := by
  rw [HT.leafM,endLists,bind_assoc]

def chainFuel (l : ℕ) := 109*L l + 88*V l
def chainTime (l : ℕ) := 109*L l + 171*V l + 165*(w l-1)

structure ForLeaf (s u : MachineState) (l : ℕ) (ts : List Node) : Prop where
  pc : u.pc = 0x28a4
  regs : LoopRegs u l (L l)
  len : ts.length = 3
  out : AllAt u (L l-3) ts
  mem : Retains s u 0

/-- First record the ordinary outputs, then use that exact table for the
last three calls. Only these three digits incur the extra folding cost. -/
theorem all_chains {s : MachineState} {p : Pos} {z : HTFields} {l : ℕ} {ds : List ℕ}
    (hl : l < 4) (hn : ds.length = L l) (hs : ds.sum = V l)
    (hp : s.pc = 0x288c) (h : LoopRegs s l 0) (ht : Inputs s p z l) (hd : Segment s l 0 ds) :
    SimRun verifyImage s (endLists p z l ds) (chainFuel l)
      (fun u ts c => ForLeaf s u l ts ∧ c.calls = V l ∧ c.blocks = V l ∧
        c.cycles ≤ chainTime l) := by
  have := smallL hl
  let a := L l-3
  have ha : a = L l-3 := rfl
  have ht₁ : (ds.take a).length = a := by rw [List.length_take];omega
  have ht₂ : (ds.drop a).length = 3 := by rw [List.length_drop];omega
  have hlast : a+(ds.drop a).length = L l := by omega
  have hadd : (ds.take a).sum + (ds.drop a).sum = V l := by
    rw [← List.sum_append,List.take_append_drop,hs]
  have hmax := (hd.suffix a).sum_bound
  rw [ht₂] at hmax
  have hx := run_batch hl [] (ds.take a) s 0 (by omega)
    (by rw [next,if_neg (by omega)];exact hp) h ht (hd.prefix a) (Or.inl (by omega))
  rw [endLists]
  refine (SimRun.bind (m₂:=109*(ds.drop a).length+88*(ds.drop a).sum)
    (P₂:=fun v _ _ => Returned v l a (ds.drop a)) hx ?_).conseq (by unfold chainFuel;omega) ?_
  · intro v es c hv _
    have hm := hv.mem.constant
    have he : KnownEnds v l a es := by
      intro _
      have hv' := hv.len.trans ht₁
      refine ⟨hv',fun k hk => ?_⟩
      simpa only [Nat.zero_add] using hv.out k (by omega)
    have hx' : 0+(ds.take a).length = a := by omega
    exact run_batch hl es (ds.drop a) v a hlast.le (by rw [← hx'];exact hv.pc)
      (by rw [← hx'];exact hv.regs) (ht.keep hl hm) ((hd.suffix a).keep (by omega) hm)
      (Or.inr ⟨le_rfl,he⟩)
  · rintro u ts c ⟨v,es,c₁,c₂,hv,_,hu,_,rfl⟩ _
    have hr := hu.regs
    have hu' := hu.pc
    rw [hlast] at hr hu'
    rw [next,if_pos rfl] at hu'
    have hc := hv.cycles
    have hc' := hu.cycles
    rw [batchRate,if_pos (by omega)] at hc
    rw [batchRate,if_neg (by omega)] at hc'
    refine ⟨⟨hu',hr,hu.len.trans ht₂,hu.out,hv.mem.trans hu.mem (by omega)⟩,?_,?_,?_⟩
    · exact (congrArg₂ (·+·) hv.calls hu.calls).trans hadd
    · exact (congrArg₂ (·+·) hv.blocks hu.blocks).trans hadd
    · simp only [ExecCost.add,chainTime];omega

theorem four_layer_time : chainTime 0 + chainTime 1 + chainTime 2 + chainTime 3 =
    109*85 + 171*1747 + 165*202 := by decide +kernel

end PathChains
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace PathChains
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains

/-- 8 instructions, 8 ordinary cycles. -/
def leafPtrCode : List (BitVec 32) := [
  0xfff00713#32, 0x00875713#32, 0xc9843583#32, 0x00359513#32, 0x00559593#32,
  0x40a585b3#32, 0xd2840513#32, 0x00b50533#32]

shrincs_block leafPtrRun := symRun {noAlias := true} leafPtrCode 0x1000#64 8

theorem leafPtr_at : CodeAt verifyImage 0x28a4#64 leafPtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 21 instructions, 21 ordinary cycles. -/
def leafLoadCode : List (BitVec 32) := [
  0xff853583#32, 0xff053603#32, 0xfe853883#32, 0xfe053283#32, 0xfd853303#32,
  0xfd053383#32, 0xfc853e03#32, 0xfc053e83#32, 0x000127b7#32, 0xdb078793#32,
  0xcc843683#32, 0x00d787b3#32, 0x0007bf03#32, 0x000d3f83#32, 0xfb853503#32,
  0x00891813#32, 0x00af1f13#32, 0x02ff9f93#32, 0x010fefb3#32, 0x01efef33#32,
  0x006f0f13#32]

shrincs_block leafLoadRun := symRun {noAlias := true} leafLoadCode 0x1000#64 21

theorem leafLoad_at : CodeAt verifyImage 0x28c4#64 leafLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 35 instructions, 35 ordinary cycles. -/
def leafQueryCode : List (BitVec 32) := [
  0xf3e43c23#32, 0x02851f13#32, 0xf5e43023#32, 0x01855513#32, 0x028e9f13#32,
  0x00af6533#32, 0xf4a43423#32, 0x018ed513#32, 0x028e1e13#32, 0x00ae6533#32,
  0x02939e13#32, 0x00ae6533#32, 0xf4a43823#32, 0x0173d513#32, 0x02931393#32,
  0x00a3e533#32, 0xf4a43c23#32, 0x01735513#32, 0x02929293#32, 0x00a2e533#32,
  0x02a89293#32, 0x00a2e533#32, 0xf6a43023#32, 0x0168d513#32, 0x02a61893#32,
  0x00a8e533#32, 0xf6a43423#32, 0x01665613#32, 0x02a59593#32, 0x00c5e5b3#32,
  0xf6b43823#32, 0xf3840513#32, 0x04000593#32, 0xf7840613#32, 0x00000293#32]

shrincs_block leafQueryRun := symRun {noAlias := true} leafQueryCode 0x1000#64 35

theorem leafQuery_at : CodeAt verifyImage 0x2918#64 leafQueryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 25 instructions, 34 ordinary cycles. -/
def leafReadCode : List (BitVec 32) := [
  0xf7843503#32, 0xf8843583#32, 0xf8043603#32, 0xf9043883#32, 0x08700293#32,
  0x0255f5b3#32, 0x00859593#32, 0x03865313#32, 0x0065e5b3#32, 0x0258f8b3#32,
  0x011585b3#32, 0x0255f8b3#32, 0x00e67633#32, 0x03889593#32, 0x00591293#32,
  0x40d282b3#32, 0x019282b3#32, 0x4e82b303#32, 0x00f913b7#32, 0x9a038393#32,
  0x00d383b3#32, 0x0003b383#32, 0x4e02b283#32, 0x00c5e5b3#32, 0x0088d613#32]

shrincs_block leafReadRun := symRun {noAlias := true} leafReadCode 0x1000#64 25

theorem leafRead_at : CodeAt verifyImage 0x29a8#64 leafReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def prefixRegs (s : MachineState) (l : ℕ) :=
  s.getMem 16319464 = BitVec.ofNat 64 (L l) ∧ s.getMem 16319512 = BitVec.ofNat 64 (8*l)

theorem ptr_steps {s : MachineState} {l : ℕ} (hl : l < 4)
    (hp : s.pc = 0x28a4) (hr : LoopRegs s l (L l)) (hb : prefixRegs s l) :
    ∃ u, Steps verifyImage s 8 8 u ∧ u.pc = 0x28c4 ∧ u.getReg .x10 = slot (L l) ∧
      u.getReg .x14 = 0x00ffffffffffffff ∧ LoopRegs u l (L l) ∧ u.mem = s.mem := by
  have ho : leafPtrRun.res.obligs s := by
    simp only [Result.obligs,leafPtrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hr.fp]
    decide
  have hh := symRun_reloc leafPtrRun rfl leafPtr_at s hp ho
  refine ⟨_,hh,rfl,?_,rfl,hr.keep ?_,rfl⟩
  · simp only [SymState.toState_getReg,leafPtrRun.res,RegFile.get,E.eval,BinOp.eval,hr.fp,
      show (16320336 : Word)+18446744073709550744#64 = 16319464 by rfl,hb.1]
    interval_cases l <;> rfl
  · have hg : RegsPreserved [.x10,.x11,.x14] s (leafPtrRun.res.st.toState s 0x28c4) :=
      SymState.regsPreserved rfl _ _
    intro r h _
    apply hg
    simp only [FtsVerify.preserved,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def leafX (s : MachineState) : FtsVerify.Triple :=
  ⟨s.getReg .x10,s.getReg .x29,s.getReg .x28⟩
def leafY (s : MachineState) : FtsVerify.Triple :=
  ⟨s.getReg .x7,s.getReg .x6,s.getReg .x5⟩
def leafZ (s : MachineState) : FtsVerify.Triple :=
  ⟨s.getReg .x17,s.getReg .x12,s.getReg .x11⟩
def leafHead (a b c : Word) := ((b <<< 47) ||| (a <<< 8) ||| (c <<< 10)) + 6#64

theorem leaf_head {a b c : Word} {p : Pos} {l : ℕ} (hl : l < 4) (ha : a.toNat = l)
    (hb : b.toNat = HT.leaf p l) (hc : c.toNat = HT.tree p l) :
    (leafHead a b c).toNat =
      6 + 256*(l + 4*(HT.tree p l + 2^37 * HT.leaf p l)) := by
  have hx := head_value hl (by decide : 0 < 32) ha hb (by rfl : (0#64).toNat = 0) hc
  have := Address.tree_lt p l
  have := Address.leaf_lt p l
  unfold headWord at hx
  rw [show 0#64 <<< 57 = 0#64 by rfl,BitVec.or_zero,BitVec.toNat_add,
    show (5#64).toNat = 5 by rfl,Fast.headerWord] at hx
  rw [leafHead,BitVec.or_comm (b <<< 47),BitVec.toNat_add,show (6#64).toNat = 6 by rfl]
  omega
def loadedLeaf (s : MachineState) := leafLoadRun.res.st.toState s 0x2918

theorem load_leaf {s : MachineState} {l : ℕ} (hl : l < 4)
    (hp : s.pc = 0x28c4) (hr : LoopRegs s l (L l)) (hb : prefixRegs s l)
    (ha : s.getReg .x10 = slot (L l)) :
    Steps verifyImage s 21 21 (loadedLeaf s) ∧ LoopRegs (loadedLeaf s) l (L l) ∧
      (loadedLeaf s).getReg .x13 = BitVec.ofNat 64 (8*l) ∧
      (loadedLeaf s).getReg .x14 = s.getReg .x14 ∧ (loadedLeaf s).mem = s.mem := by
  have ho : leafLoadRun.res.obligs s := by
    simp only [Result.obligs,leafLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      hr.fp,hr.leaf,ha,show (16320336 : Word)+18446744073709550792#64 = 16319512 by rfl,hb.2]
    interval_cases l <;> decide
  have hh := symRun_reloc leafLoadRun rfl leafLoad_at s hp ho
  refine ⟨hh,hr.keep ?_,?_,rfl,rfl⟩
  · have hg : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
        s (loadedLeaf s) := SymState.regsPreserved rfl _ _
    intro r h _
    apply hg
    simp only [FtsVerify.preserved,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · simp only [loadedLeaf,SymState.toState_getReg,leafLoadRun.res,RegFile.get,E.eval,hr.fp]
    exact hb.2

def leafWords (s : MachineState) :=
  foldWords (s.getReg .x30) 0 (leafX s) (leafY s) (leafZ s)

theorem leaf_nodes {s : MachineState} {l : ℕ} {ts : List Node}
    (hl : l < 4) (ha : s.getReg .x10 = slot (L l))
    (ht : ts.length = 3) (hx : AllAt s (L l-3) ts) :
    (leafX (loadedLeaf s)).Holds (ts.getD 0 0) ∧
    (leafY (loadedLeaf s)).Holds (ts.getD 1 0) ∧
    (leafZ (loadedLeaf s)).Holds (ts.getD 2 0) := by
  have h0 := hx 0 (by omega)
  have h1 := hx 1 (by omega)
  have h2 := hx 2 (by omega)
  simp only [leafX,leafY,leafZ,loadedLeaf,SymState.toState_getReg,leafLoadRun.res,RegFile.get,
    E.eval,ha]
  interval_cases l <;> exact ⟨h0,h1,h2⟩

theorem leaf_packet {s : MachineState} {p : Pos} {l : ℕ} {ts : List Node} (hl : l < 4)
    (hr : LoopRegs s l (L l)) (hb : prefixRegs s l) (ha : s.getReg .x10 = slot (L l))
    (hc : Coordinates s p l) (ht : ts.length = 3) (hx : AllAt s (L l-3) ts) :
    S2795.Wire.packWords 8 (leafWords (loadedLeaf s)) = HT.leafBlock p l ts := by
  have he : (loadedLeaf s).getReg .x30 =
      leafHead (BitVec.ofNat 64 l) (s.getMem (cell 73104 l)) (s.getMem (cell 73136 l)) := by
    simp only [loadedLeaf,SymState.toState_getReg,leafLoadRun.res,RegFile.get,E.eval,BinOp.eval,
      hr.fp,hr.layer,hr.leaf,show (16320336 : Word)+18446744073709550792#64 = 16319512 by rfl,hb.2]
    interval_cases l <;> rfl
  obtain ⟨h0,h1,h2⟩ := leaf_nodes hl ha ht hx
  have hh := leaf_head hl (bv_ofNat_toNat_of_lt (by omega : l < 2^64)) hc.leaf hc.tree
  unfold leafWords HT.leafBlock
  rw [he]
  apply fold_block h0 h1 h2 (by decide)
  rw [hh];simp

def leafSent (s : MachineState) := leafQueryRun.res.st.toState s 0x29a4

theorem leaf_store {s : MachineState} (hf : s.getReg .x8 = 16320336) (a : Word) :
    (leafSent s).getMem a = storeBlock s cutOut (leafWords s) a := by
  rw [leafSent,SymState.toState_getMem]
  simp only [leafQueryRun.res,memEval,Addr.eval,E.eval,BinOp.eval,hf]
  unfold storeBlock leafWords
  simp only [foldWords,show (0 : Word) = 0#64 from rfl,BitVec.or_zero]
  rw [BitVec.or_comm (mix40 (leafX s).middle (leafX s).high)]
  rfl

theorem leaf_send {s : MachineState} {l : ℕ} (hp : s.pc = 0x2918) (h : LoopRegs s l (L l)) :
    Steps verifyImage s 35 35 (leafSent s) ∧ LoopRegs (leafSent s) l (L l) ∧
      (leafSent s).getReg .x10 = cutOut ∧ (leafSent s).getReg .x11 = 64 ∧
      (leafSent s).getReg .x12 = cutIn ∧ (leafSent s).getReg .x5 = 0 ∧
      (leafSent s).getReg .x13 = s.getReg .x13 ∧ (leafSent s).getReg .x14 = s.getReg .x14 := by
  have ho : leafQueryRun.res.obligs s := by
    simp only [Result.obligs,leafQueryRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    repeat' apply And.intro
    all_goals decide
  have hh := symRun_reloc leafQueryRun rfl leafQuery_at s hp ho
  refine ⟨hh,h.keep ?_,?_,rfl,?_,rfl,rfl,rfl⟩
  · have hg : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x17,.x28,.x29,.x30,.x31]
        s (leafSent s) := SymState.regsPreserved rfl _ _
    intro r hr _
    apply hg
    simp only [FtsVerify.preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  all_goals simp only [leafSent,SymState.toState_getReg,leafQueryRun.res,RegFile.get,E.eval,BinOp.eval,h.fp];rfl

/-- The leaf digest uses the same input and output buffers as the preceding
call, with a fourth answer word just above the three-word cut buffer. -/
def resting (a : Word) :=
  a.toNat < 16319184 ∨ (16319456 ≤ a.toNat ∧ a.toNat < 16319608) ∨ 16320232 ≤ a.toNat

def Still (s u : MachineState) := ∀ a, resting a → u.getMem a = s.getMem a

theorem Still.constant {s u : MachineState} (h : Still s u) : constants s u := by
  intro a ha
  apply h;unfold resting;unfold constantAddr at ha;omega

theorem Still.before {s u v : MachineState} (h : Still u v) (hu : Retains s u 0) :
    Still s v := by
  intro a ha
  exact (h _ ha).trans (hu a (by unfold resting at ha;unfold protectedAt;omega))

structure ParentRegs (s : MachineState) (l : ℕ) : Prop where
  treePtr : s.getReg .x15 = cell 73136 l
  layerTag : s.getReg .x16 = BitVec.ofNat 64 l <<< 8

theorem parent_args {s : MachineState} {l : ℕ} (hl : l < 4)
    (hr : LoopRegs s l (L l)) (hb : prefixRegs s l) : ParentRegs (loadedLeaf s) l := by
  constructor
  all_goals simp only [loadedLeaf,SymState.toState_getReg,leafLoadRun.res,RegFile.get,E.eval,BinOp.eval,
    hr.fp,hr.layer,show (16320336 : Word)+18446744073709550792#64 = 16319512 by rfl,hb.2]
  · interval_cases l <;> rfl
  · rfl

structure LeafReply (s u : MachineState) (l : ℕ) (ans : Answer) : Prop where
  pc : u.pc = 0x29a8
  regs : LoopRegs u l (L l)
  off : u.getReg .x13 = BitVec.ofNat 64 (8*l)
  mask : u.getReg .x14 = 0x00ffffffffffffff
  parent : ParentRegs u l
  w₀ : u.getMem 16320200 = ans.extractLsb' 0 64
  w₁ : u.getMem 16320208 = b ans
  w₂ : u.getMem 16320216 = c ans
  w₃ : u.getMem 16320224 = d ans
  mem : Still s u

theorem leaf_ecall {s : MachineState} {l : ℕ} {q : Block}
    (hp : s.pc = 0x2918) (hg : LoopRegs s l (L l))
    (ho : s.getReg .x13 = BitVec.ofNat 64 (8*l)) (hm : s.getReg .x14 = 0x00ffffffffffffff)
    (ht : ParentRegs s l) (hq : S2795.Wire.packWords 8 (leafWords s) = q) :
    SimRun verifyImage s (ask q) 36
      (fun u ans fee => LeafReply s u l ans ∧ fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles = 165) := by
  obtain ⟨hs,hr,h₁,h₂,h₃,h₅,h₁₃,h₁₄⟩ := leaf_send hp hg
  have hv : hashArgumentsValid (leafSent s) = true :=
    hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx : hashInput (leafSent s) = asQuery q := by
    rw [read_block (leaf_store (s:=s) hg.fp) (by decide) (by decide) h₁ h₂,hq]
  have he : fetch verifyImage (leafSent s) = some (.base .ECALL) := by
    unfold fetch;rw [show (leafSent s).pc = 0x29a4 from rfl];rfl
  refine (SimRun.steps_then hs (SimRun.of_hash he h₅ hv hx)).conseq le_rfl ?_
  rintro u ans fee ⟨cost,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (leafSent s) ans
  rw [h₃] at hw
  refine ⟨⟨(writeHash_pc _ _).trans (by rfl),hr.keep (fun _ _ _ => writeHash_getReg _ _ _),
    (writeHash_getReg _ _ _).trans (h₁₃.trans ho),(writeHash_getReg _ _ _).trans (h₁₄.trans hm),
    ⟨(writeHash_getReg _ _ _).trans ht.treePtr,(writeHash_getReg _ _ _).trans ht.layerTag⟩,
    hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_⟩,rfl,rfl,rfl⟩
  intro a ha
  rw [writeHash_getMem_ne,leaf_store hg.fp,storeBlock]
  · repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by unfold resting;decide))]
  all_goals rw [h₃];intro he;subst a;exact absurd ha (by unfold resting;decide)

theorem leaf_hash {s v : MachineState} {l : ℕ} {p : Pos} {ts : List Node}
    (hl : l < 4) (h : ForLeaf s v l ts) (hp : prefixRegs s l) (hc : Coordinates s p l) :
    SimRun verifyImage v (ask (HT.leafBlock p l ts)) 65
      (fun u ans fee => LeafReply s u l ans ∧ fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles = 194) := by
  have hv : prefixRegs v l := ⟨(h.mem _ (by unfold protectedAt;decide)).trans hp.1,
    (h.mem _ (by unfold protectedAt;decide)).trans hp.2⟩
  obtain ⟨w,hw,pw,aw,mw,gw,ew⟩ := ptr_steps hl h.pc h.regs hv
  have mx (a : Word) : w.getMem a = v.getMem a := congrFun ew a
  have wh : prefixRegs w l := ⟨(mx _).trans hv.1,(mx _).trans hv.2⟩
  obtain ⟨ht,gt,ot,mt,et⟩ := load_leaf hl pw gw wh aw
  have wc := (show constants v w from fun a _ => mx a).coord hl (h.mem.constant.coord hl hc)
  have wx : AllAt w (L l-3) ts := by
    intro k hk
    rw [NodeAt,mx,mx,mx];exact h.out k hk
  have hq := leaf_packet hl gw wh aw wc h.len wx
  have hh := leaf_ecall (s:=loadedLeaf w) rfl gt ot (mt.trans mw) (parent_args hl gw wh) hq
  refine (SimRun.steps_then (hw.trans ht) hh).conseq le_rfl ?_
  rintro u ans fee ⟨cost,⟨hu,hc,hb,hy⟩,_,rfl⟩ _
  have hm : Retains s (loadedLeaf w) 0 :=
    fun a ha => (congrFun (et.trans ew) a).trans (h.mem a ha)
  exact ⟨⟨hu.pc,hu.regs,hu.off,hu.mask,hu.parent,hu.w₀,hu.w₁,hu.w₂,hu.w₃,hu.mem.before hm⟩,
    by simp [ExecCost.add,hc],by simp [ExecCost.add,hb],by simp [ExecCost.add,hy]⟩

def leafResult (u : MachineState) : FtsVerify.Triple :=
  ⟨u.getReg .x10,u.getReg .x11,u.getReg .x12⟩
def reduced (s : MachineState) := leafReadRun.res.st.toState s 0x2a0c

structure AfterLeaf (s u : MachineState) (z : HTFields) (l : ℕ) (x : Node) : Prop where
  pc : u.pc = 0x2a0c
  regs : LoopRegs u l (L l)
  node : (leafResult u).Holds x
  off : u.getReg .x13 = BitVec.ofNat 64 (8*l)
  mask : u.getReg .x14 = 0x00ffffffffffffff
  parent : ParentRegs u l
  low : u.getReg .x5 = lo64 (HT.rem0 z l)
  high : u.getReg .x6 = hi64 (HT.rem0 z l)
  ct : u.getReg .x7 = BitVec.ofNat 64 (CT l)
  mem : Still s u

theorem leaf_reduced {s u : MachineState} {l : ℕ} {ans : Answer} (h : LeafReply s u l ans) :
    leafResult (reduced u) = rootNode ans := by
  simp only [leafResult,reduced,SymState.toState_getReg,leafReadRun.res,RegFile.get,E.eval,
    BinOp.eval,h.regs.fp,h.mask,
    show (16320336 : Word)+18446744073709551480#64 = 16320200 by rfl,
    show (16320336 : Word)+18446744073709551488#64 = 16320208 by rfl,
    show (16320336 : Word)+18446744073709551496#64 = 16320216 by rfl,
    show (16320336 : Word)+18446744073709551504#64 = 16320224 by rfl,
    h.w₀,h.w₁,h.w₂,h.w₃,show (8#64).toNat % 64 = 8 by rfl,show (56#64).toNat % 64 = 56 by rfl,
    show 135#64 = (135 : Word) by rfl,merge_prefix]
  rfl

theorem merkle_steps {s u : MachineState} {l : ℕ} {ans : Answer} {z : HTFields}
    (h : LeafReply s u l ans) (hl : l < 4) (hr : remData s z l) (hc : Constants s l) :
    Steps verifyImage u 25 34 (reduced u) ∧ AfterLeaf s (reduced u) z l (reduce merkleRadix ans) := by
  have ho : leafReadRun.res.obligs u := by
    simp only [Result.obligs,leafReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.regs.fp,h.regs.layer,h.regs.fields,h.off]
    interval_cases l <;> decide
  have hh := symRun_reloc leafReadRun rfl leafRead_at u h.pc ho
  have hx : (reduced u).mem = u.mem := rfl
  have hg : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x17] u (reduced u) :=
    SymState.regsPreserved rfl _ _
  have hm := h.mem.constant
  have hw := hc.keep hl (u:=u) (fun a ha => hm a (Or.inr (by omega)))
  have h₁ := (hm (FtsVerify.digit (52+l)) (by interval_cases l <;> unfold constantAddr <;> decide)).trans hr.1
  have h₂ := (hm (FtsVerify.digit (52+l)+8#64)
    (by interval_cases l <;> unfold constantAddr <;> decide)).trans hr.2
  refine ⟨hh,rfl,h.regs.keep ?_,?_,(hg _ (by decide)).trans h.off,
    (hg _ (by decide)).trans h.mask,⟨(hg _ (by decide)).trans h.parent.treePtr,
    (hg _ (by decide)).trans h.parent.layerTag⟩,?_,?_,?_,
    fun a ha => (congrFun hx a).trans (h.mem a ha)⟩
  · intro r hr _
    apply hg
    simp only [FtsVerify.preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [leaf_reduced h];exact root_node ans
  all_goals simp only [reduced,SymState.toState_getReg,leafReadRun.res,RegFile.get,E.eval,
    BinOp.eval,h.regs.layer,h.regs.fields,h.off]
  · interval_cases l <;> exact h₁
  · interval_cases l <;> exact h₂
  · interval_cases l <;> exact hw.ct

theorem leaf_finish {s v : MachineState} {l : ℕ} {p : Pos} {z : HTFields} {ts : List Node}
    (hl : l < 4) (h : ForLeaf s v l ts) (hp : prefixRegs s l) (hc : Coordinates s p l)
    (hr : remData s z l) (ht : Constants s l) :
    SimRun verifyImage v (do
        let ans ← ask (HT.leafBlock p l ts)
        pure (reduce merkleRadix ans)) 90
      (fun u x fee => AfterLeaf s u z l x ∧ fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles = 228) := by
  have hh := leaf_hash hl h hp hc
  have hv := hh.then_steps_var (M:=25)
    (Q:=fun u ans fee => AfterLeaf s u z l (reduce merkleRadix ans) ∧
      fee.calls = 1 ∧ fee.blocks = 1 ∧ fee.cycles = 228) (by
    rintro t ans fee ⟨h₀,ha,hb,hy⟩ _
    obtain ⟨hu,cu⟩ := merkle_steps h₀ hl hr ht
    exact ⟨25,34,_,le_rfl,hu,cu,by simp [ExecCost.add,ha],by simp [ExecCost.add,hb],
      by simp [ExecCost.add,hy]⟩)
  have hm := hv.map (reduce merkleRadix)
  rw [map_eq_bind_pure_comp] at hm
  refine hm.conseq le_rfl ?_
  rintro _ _ _ ⟨_,hu,rfl⟩ _
  exact hu

/-- The entire native verifier loop from the first digit to the reduced
leaf. Only decoded lengths and sums are assumed, with no conditions on
the hash answers. -/
theorem run_leaf {s : MachineState} {p : Pos} {z : HTFields} {l : ℕ} {ds : List ℕ}
    (hl : l < 4) (hn : ds.length = L l) (hs : ds.sum = V l)
    (hp : s.pc = 0x288c) (h : LoopRegs s l 0) (ht : Inputs s p z l) (hd : Segment s l 0 ds)
    (hf : prefixRegs s l) (hr : remData s z l) (hc : Constants s l) :
    SimRun verifyImage s (HT.leafM ask p z l ds) (chainFuel l+90)
      (fun u x fee => AfterLeaf s u z l x ∧
        fee.calls = V l+1 ∧ fee.blocks = V l+1 ∧ fee.cycles ≤ chainTime l+228) := by
  have hh := all_chains hl hn hs hp h ht hd
  rw [leaf_split]
  refine (SimRun.bind (m₂:=90) (P₂:=fun _ _ _ u x c =>
    AfterLeaf s u z l x ∧ c.calls = 1 ∧ c.blocks = 1 ∧ c.cycles = 228) hh ?_).conseq le_rfl ?_
  · rintro v ts fee ⟨hv,_⟩ _
    exact leaf_finish hl hv hf ht.coord hr hc
  · rintro _ _ _ ⟨_,_,a,b,⟨_,ac,ab,ay⟩,_,⟨hu,bc,bb,by'⟩,_,rfl⟩ _
    refine ⟨hu,?_,?_,?_⟩ <;> simp only [ExecCost.add] <;> omega

end PathChains
end ShrincsGolfCandidate.Match.Tapered.Native
