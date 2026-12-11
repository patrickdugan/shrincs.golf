import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.SgSave
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame

/-!
# Code of the tree routines at any base address

`TreeAt image E`: `ht_leaf`, `ht_tree` and everything they call, with entry points `E`. The proofs use only this, so they serve keygen and sign. `mulmodC` and the
`treeC` lists are the code of `ImgKeygen.lean` and `ImgSign.lean`; the calls (`CallAt`) are separate, because their offsets differ.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

/-- `mulmod` for the prime `136 * 2 ^ 121 - 5`. -/
def mulmodC : List (BitVec 32) := [
  0x02d502b3#32, 0x02d53333#32, 0x02d583b3#32, 0x02d5be33#32, 0x02d60eb3#32, 0x00e282b3#32, 0x00e2bf33#32, 0x01e30333#32, 0x00730333#32, 0x00733f33#32,
  0x00f30333#32, 0x00f33fb3#32, 0x01de0e33#32, 0x01ee0e33#32, 0x01fe0e33#32, 0x010e0e33#32, 0x007e1e13#32, 0x03935e93#32, 0x01de6e33#32, 0x08700f13#32,
  0x03ee58b3#32, 0x03ee7e33#32, 0x00188893#32, 0x00700f93#32, 0x03f88fb3#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x00731313#32, 0x00735313#32, 0x01f30333#32,
  0x03935f93#32, 0x01fe0e33#32, 0x00731313#32, 0x00735313#32, 0x01ee3fb3#32, 0x41f888b3#32, 0xffff8e93#32, 0x01eefeb3#32, 0x41de0e33#32, 0x41f00fb3#32,
  0x007fff93#32, 0x039e1f13#32, 0x01e36333#32, 0x007e5613#32, 0x01f2bf33#32, 0x41f28533#32, 0x01e33fb3#32, 0x41e305b3#32, 0x41f60633#32, 0x00008067#32]
abbrev coefsC : List (BitVec 32) := CODE_coefs
abbrev polyAtC : List (BitVec 32) := CODE_poly_at
abbrev FIELD_coefs : BitVec 64 := 0xc8#64
abbrev FIELD_poly_at : BitVec 64 := 0x1b0#64
/-- Shared body pieces of `poly_at` and `coefs` (identical in KG and SG). -/
abbrev paInitC : List (BitVec 32) := (polyAtC.drop 2).take 6
abbrev paLoadC : List (BitVec 32) := (polyAtC.drop 8).take 3
abbrev paStepC : List (BitVec 32) := (polyAtC.drop 12).take 2
abbrev prfLoopC : List (BitVec 32) := (coefsC.drop 31).take 7
abbrev divInitC : List (BitVec 32) := (coefsC.drop 38).take 8
abbrev divL1C : List (BitVec 32) := (coefsC.drop 46).take 1
abbrev divL2C : List (BitVec 32) := (coefsC.drop 48).take 3
abbrev divStoreC : List (BitVec 32) := (coefsC.drop 51).take 5
/-- `ht_leaf` body pieces (R6: 73w total, uses `s7`/`s9`/`s10` = `x23`/`x25`/`x26` with zero local stack spills). -/
def leafC0 : List (BitVec 32) := [
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0x60018293#32, 0x78018313#32,
  0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00c41b93#32, 0x01091293#32, 0x005bebb3#32, 0x00397513#32, 0x01600293#32, 0x02550533#32,
  0x01b50533#32, 0x00150513#32, 0x000b0593#32]
def leafC1 : List (BitVec 32) := [
  0x01cd9693#32, 0x0176e6b3#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00000893#32, 0x04098463#32, 0x003d9313#32, 0x006182b3#32, 0x2602bc83#32,
  0x419a8833#32, 0x00080d13#32]
def leafS2 : List (BitVec 32) := [
  0x005d9313#32, 0x006982b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x01cd9693#32, 0x0176e6b3#32, 0x00048713#32, 0x000d0793#32, 0x000c8813#32,
  0x00000893#32]
def leafC4 : List (BitVec 32) := [
  0x004d9293#32, 0x00518333#32, 0x60a33823#32, 0x60b33c23#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf74de2e3#32, 0x000a0513#32]
def leafC5 : List (BitVec 32) := [
  0x100be313#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32, 0x04000593#32, 0x04018613#32, 0x00000073#32]
def treeC0 : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32,
  0x003b7293#32, 0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32,
  0x008ab683#32, 0x000b8713#32]
def treeC1 : List (BitVec 32) := [
  0x013b1a63#32, 0x3601b503#32, 0x3681b583#32, 0x3701b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32, 0x00040513#32, 0x00048593#32,
  0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def treeC2 : List (BitVec 32) := [
  0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32]
def treeC3 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf45b62e3#32, 0x06013503#32, 0x00090593#32, 0x00048613#32]
def treeC4 : List (BitVec 32) := [
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x07010113#32, 0x00008067#32]
/-- Entry and exit of the keygen `ht_tree`, which saves and restores `ra` only and leaves `sp` 112 below. -/
def treeK0 : List (BitVec 32) := [0xf9010113#32, 0x00113023#32]
def treeK4 : List (BitVec 32) := [0x00013083#32, 0x00008067#32]

/-- Field routines (`field.s`, sign image using `SgSave` + `restore`). -/
structure FieldAt (image : Image) (b : BitVec 64) : Prop where
  isSG : image = signImage ∧ b = SG_PC_mulmod
  mulmod : CodeAt image b mulmodC
  coefs : CodeAt image (b + FIELD_coefs) coefsC
  poly_at : CodeAt image (b + FIELD_poly_at) polyAtC

/-- Entry points used by the tree routines. -/
structure TreeEnt where
  run_chain : BitVec 64
  run_fold : BitVec 64
  fold_buf : BitVec 64
  hout_nodem : BitVec 64
  field : BitVec 64
  leaf_pos : BitVec 64
  ht_leaf : BitVec 64
  ht_tree : BitVec 64
  ms_search : BitVec 64
  /-- [yG] Real entries: `ht_leaf` and `ht_tree` are body bases (word `i` at `ht_leaf + 4 i`); with the shared save block
  the entries are later than the bases (`ht_leaf + 0x24`, `ht_tree + 0x28`). -/
  leaf_in : BitVec 64
  tree_in : BitVec 64
  /-- [yG] `ht_leaf` saves the slots of `s7`, `s9`, `s10` too (shared save block). -/
  lx : Bool

section Frames
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.TreeT

/-- [yG] The extra slots that a save-block frame of `ht_leaf` holds. -/
def lxL : Bool → List (Reg × Nat)
  | false => []
  | true => [(.x23, 64), (.x25, 80), (.x26, 88)]

theorem lxL_ok : ∀ (b : Bool), ∀ p ∈ lxL b, p.1 ∉ leafAll ∧ p.2 % 8 = 0 ∧ p.2 ≤ 96 := by
  intro b; cases b <;> decide

/-- [yG] Saved registers of `ht_tree`. -/
def treeSv : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80)]

/-- [yG] Frame entry of `ht_leaf` (to body word 11). -/
def LeafPro (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.leaf_in → s.getReg .x2 = BitVec.ofNat 64 (F + 128) → F % 8 = 0 → F + 128 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 16 ∧ Steps image s k k t ∧ t.pc = E.ht_leaf + 0x2c#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 104)] s t ∧
      Saved leafSave F s t ∧ Saved (lxL E.lx) F s t

/-- [yG] Frame exit of `ht_leaf` (from body word 80 = `+0x140`). -/
def LeafEpi (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.ht_leaf + 0x140#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 128 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 17 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved (.x2 :: .x5 :: (leafSave ++ lxL E.lx).map Prod.fst) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧
      ∀ p ∈ leafSave ++ lxL E.lx, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

/-- [yG] Frame entry of `ht_tree` (to body word 12). -/
def TreePro (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.tree_in → s.getReg .x2 = BitVec.ofNat 64 (F + 112) → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 14 ∧ Steps image s k k t ∧ t.pc = E.ht_tree + 0x30#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 88)] s t ∧ Saved treeSv F s t

/-- [yG] Frame exit of `ht_tree` (from body word 72). -/
def TreeEpi (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.ht_tree + 0x120#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 15 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: .x5 :: treeSv.map Prod.fst) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧
      ∀ p ∈ treeSv, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

/-- What the keygen `ht_tree` saves. -/
def treeSaveK : List (Reg × Nat) := [(.x1, 0)]

/-- Frame entry of the keygen `ht_tree` (to body word 12): `ra` goes to the frame, nothing else is saved. -/
def TreeProK (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.tree_in → s.getReg .x2 = BitVec.ofNat 64 (F + 112) → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 14 ∧ Steps image s k k t ∧ t.pc = E.ht_tree + 0x30#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 88)] s t ∧
      t.getMem (BitVec.ofNat 64 (F + 0)) = s.getReg .x1

/-- Frame exit of the keygen `ht_tree` (from body word 72): `ra` comes back, `sp` stays 112 below. -/
def TreeEpiK (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.ht_tree + 0x120#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 15 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ ∀ p ∈ treeSaveK, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

end Frames

/-- What `ht_leaf` uses of the new routines (lane R proves it from their code). -/
structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
  low : RunFoldLow image E.run_fold
  high : RunFoldHigh image E.run_fold
  buf : FoldBuf image E.fold_buf

/-- Code of `ht_leaf` and `ht_tree` (`tree.s`) with everything they call but `ms_search`: segments `_s` and calls `_c`. -/
structure TreeAt (image : Image) (E : TreeEnt) : Prop where
  run_chain : CodeAt image E.run_chain CODE_run_chain
  fold : FoldRuns image E
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  field : FieldAt image E.field
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x2c#64) leafC0
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x88#64) (E.field + FIELD_poly_at)  -- poly_at
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x8c#64) leafC1
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xbc#64) E.run_fold
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xc0#64) leafS2
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xec#64) E.run_fold
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0xf0#64) leafC4
  ht_leaf_c5 : CallAt image (E.ht_leaf + 0x114#64) E.fold_buf
  ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x118#64) leafC5
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x13c#64) E.hout_nodem  -- hout_nodem
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x30#64) (treeC0.drop 12)
  ht_tree_c0 : CallAt image (E.ht_tree + 0x80#64) (E.field + FIELD_coefs)
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x84#64) treeC1
  ht_tree_c1 : CallAt image (E.ht_tree + 0xc0#64) E.leaf_in
  ht_tree_s2 : CodeAt image (E.ht_tree + 0xc4#64) treeC2
  ht_tree_c2 : CallAt image (E.ht_tree + 0xd8#64) E.leaf_pos
  ht_tree_s3 : CodeAt image (E.ht_tree + 0xdc#64) treeC3
  ht_tree_c3 : CallAt image (E.ht_tree + 0x11c#64) E.ms_search
  lpro : LeafPro image E
  lepi : LeafEpi image E
  lx_true : E.lx = true

/-- The three places for coefficients. The third is for the sibling leaf of the layer above, which `ht_sign` computes first. -/
abbrev CBuf (b : Word) : Prop := b = ADDR_COEF_A ∨ b = ADDR_COEF_B ∨ b = 0x4700#64
theorem cbuf {b : Word} (h : b = ADDR_COEF_A ∨ b = ADDR_COEF_B) : CBuf b := h.imp_right Or.inl

/-- Polynomial coefficients as `coefs` leaves them: 32 bytes each, address of the last one at offset 288. -/
structure CoefAt (s : MachineState) (a : Word) (cs : List Nat) : Prop where
  pos : 1 ≤ cs.length
  len : cs.length ≤ 9
  lt : ∀ x ∈ cs, x < P_F
  mem : ∀ i < cs.length, S2795.Machine.MemPreds.NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 (cs.getD i 0))
  last : s.getMem (a + 288#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1))

theorem polyAt_lt (x : Nat) (cs : List Nat) : polyAt x cs < P_F := by
  cases cs with
  | nil => exact (by norm_num [P_F] : 0 < P_F)
  | cons c cs => exact Nat.mod_lt _ (by norm_num [P_F])

end ShrincsGolfCandidate.S2769.Machine
