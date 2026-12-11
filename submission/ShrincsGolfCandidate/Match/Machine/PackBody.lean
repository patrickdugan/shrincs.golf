import ShrincsGolfCandidate.Match.Machine.PackBase
import ShrincsGolfCandidate.Match.Machine.PathBits
import ShrincsGolfCandidate.Match.Machine.DigCw

/-! # `pack_sig`: chain values and the node stream (`CODE_pack_sig[39..136]`) -/

namespace ShrincsGolfCandidate.S2769.Machine.PackP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bind2
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false


/-! ### Bits of the encoding -/

theorem enc_slot (p : ParsedSig) {i k : Nat} (hi : i < 133) (hk : k < 120) : (encodeSig p).getLsbD (8 * (15 * i) + k) = (p.chainLike i).getLsbD k := by
  rw [bits_encode p (by omega), if_pos (by rw [offs.1]; omega), show (8 * (15 * i) + k) / 120 = i by omega, show (8 * (15 * i) + k) % 120 = k by omega]
/-- The node stream. -/
theorem enc_str (p : ParsedSig) {k : Nat} (hk : k < 4120) : (encodeSig p).getLsbD (15960 + k) = p.stream.getLsbD k := by
  obtain ⟨o1, o2, o3, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega), show 15960 + k - OFF_STREAM = k by omega]
/-- Top digits of the 133 chain slots. -/
theorem dig_slot (p : ParsedSig) {i : Nat} (h : i ≤ 132) : (smallDigits p).getD (16 + i) 0 = (p.chainLike i).toNat / 2 ^ 121 := by
  rcases i with _ | i
  · rw [dig_head p (by decide)]; rfl
  · rw [show 16 + (i + 1) = 17 + i by omega, dig_chain p (show i < 132 by omega), Nat.add_comm 1 i]

theorem lo0_bit (nd : Node) {k : Nat} (h : k < 64) : (nodeLo0 nd).getLsbD k = nd.getLsbD k := by
  rw [nodeLo0, BitVec.getLsbD_extractLsb', decide_eq_true h, Bool.true_and, Nat.zero_add]
theorem lo1_bit (nd : Node) {k : Nat} (h : k < 64) : (nodeLo1 nd).getLsbD k = nd.getLsbD (64 + k) := by
  rw [nodeLo1, BitVec.getLsbD_extractLsb', decide_eq_true h, Bool.true_and]

theorem node_hiDig_chain (nd : Node) :
    (nodeLo1 nd >>> (57 : Nat)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< (7 : Nat)) =
      BitVec.ofNat 64 (nd.toNat / 2 ^ 121) := by
  have hlt : nd.toNat < 2 ^ 129 := nd.isLt
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 121)).getLsbD k = nd.toNat.testBit (121 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 121 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk7 : k < 7
  · simp only [show 57 + k < 64 by omega, decide_true, Bool.true_and, hk7, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
    rw [← BitVec.testBit_toNat, show 64 + (57 + k) = 121 + k by omega]
  · by_cases hk8 : k = 7
    · subst hk8
      simp only [show ¬ (57 + 7 < 64) by decide, decide_false, Bool.false_and, Bool.false_or,
        show (7 : Nat) < 64 by decide, decide_true, Bool.true_and, show ¬ ((7 : Nat) < 7) by decide,
        Bool.not_false, Nat.sub_self, nodeHiBit, show 121 + 7 = 128 from rfl]
      rw [← BitVec.testBit_toNat (x := nd) (i := 128)]
      cases nd.toNat.testBit 128 <;> rfl
    · have h1 : ¬ (57 + k < 64) := by omega
      have h2 : ¬ (k < 7) := by omega
      have h3 : (BitVec.ofNat 64 (nodeHiBit nd)).getLsbD (k - 7) = false := by
        unfold nodeHiBit; rw [show k - 7 = (k - 8) + 1 by omega]
        cases nd.getLsbD 128 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
      have h4 : nd.toNat.testBit (121 + k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, h3, h4]

theorem node_hiDig_merkle {nd : Node} (hm : InMerkle nd) :
    nodeLo1 nd >>> (56 : Nat) = BitVec.ofNat 64 (nd.toNat / 2 ^ 120) := by
  have hlt : nd.toNat < 2 ^ 128 := lt_of_lt_of_le hm (by decide)
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 120)).getLsbD k = nd.toNat.testBit (120 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 120 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk8 : k < 8
  · simp only [show 56 + k < 64 by omega, decide_true, Bool.true_and, ← BitVec.testBit_toNat,
      show 64 + (56 + k) = 120 + k by omega]
  · have h1 : ¬ (56 + k < 64) := by omega
    have h4 : nd.toNat.testBit (120 + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1, h4]

theorem node_bit120_word (nd : Node) :
    (nodeLo1 nd >>> (56 : Nat)) &&& 1#64 = BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  cases k with
  | zero =>
    simp only [show (0 : Nat) + 56 < 64 by decide, decide_true, Bool.true_and, Nat.add_zero,
      show 64 + 56 = 120 from rfl, show (1#64 : Word).getLsbD 0 = true from rfl, Bool.and_true]
    cases nd.getLsbD 120 <;> rfl
  | succ k' =>
    have h1 : (1#64 : Word).getLsbD (k' + 1) = false := by
      rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp
    have h2 : (BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0)).getLsbD (k' + 1) = false := by
      cases nd.getLsbD 120 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
    rw [h1, h2, Bool.and_false]

theorem or_bit (acc : Word) (b : Bool) (pos : Nat) (hpos : pos < 64) (k : Nat) (hk : k < 64) :
    (acc ||| (BitVec.ofNat 64 (if b then 1 else 0) <<< ((BitVec.ofNat 64 pos).toNat % 64))).getLsbD k = (acc.getLsbD k || (decide (k = pos) && b)) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hpos, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  congr 1
  by_cases h1 : k < pos
  · simp [h1, show k ≠ pos by omega]
  · by_cases h2 : k = pos
    · subst h2; simp [hk]; cases b <;> rfl
    · obtain ⟨d, hd⟩ : ∃ d, k - pos = d + 1 := ⟨k - pos - 1, by omega⟩
      rw [hd]; cases b <;> simp [h2, ← BitVec.testBit_toNat, Nat.testBit_succ]

/-! ### Chain values -/

/-- Bits 120 of slots `0` to `i - 1` in memory at `0x19e0`, `0x19e8`, `0x19f0`. -/
def Mid (s : MachineState) (p : ParsedSig) (i : Nat) : Prop := ∀ w < 3, ∀ k < 64,
  (s.getMem (BitVec.ofNat 64 (0x19e0 + 8 * w))).getLsbD k = (decide (64 * w + k < i) && (p.chainLike (64 * w + k)).getLsbD 120)

theorem midA {w : Nat} (h : w < 3) : (BitVec.ofNat 64 (0x19e0 + 8 * w)).toNat = 0x19e0 + 8 * w := bv_ofNat_toNat_of_lt (by omega)

theorem Mid.keep {s t : MachineState} {p : ParsedSig} {i : Nat} {rs : List (Nat × Nat)} (h : Mid s p i)
    (hm : MemEqOutside rs s t) (hd : ∀ r ∈ rs, r.2 ≤ 0x19e0 ∨ 0x19f8 ≤ r.1) : Mid t p i := fun w hw k hk => by
  rw [hm _ fun r hr => by rw [midA hw]; have := hd r hr; omega]; exact h w hw k hk

theorem Mid.memEq {s t : MachineState} {p : ParsedSig} {i : Nat} (h : Mid s p i) (hm : ∀ a, t.getMem a = s.getMem a) : Mid t p i :=
  fun w hw k hk => by rw [hm]; exact h w hw k hk

theorem mid_hit (p : ParsedSig) (i k o : Nat) (h : o ≤ i) : (decide (o + k < i + 1) && (p.chainLike (o + k)).getLsbD 120) =
    ((decide (o + k < i) && (p.chainLike (o + k)).getLsbD 120) || (decide (k = i - o) && (p.chainLike i).getLsbD 120)) := by
  by_cases h1 : k = i - o
  · subst h1; rw [show o + (i - o) = i by omega]; simp
  · simp [h1, show o + k < i + 1 ↔ o + k < i by omega]
theorem mid_miss (p : ParsedSig) {i j : Nat} (h : j ≠ i) : (decide (j < i + 1) && (p.chainLike j).getLsbD 120) = (decide (j < i) && (p.chainLike j).getLsbD 120) := by
  simp [show j < i + 1 ↔ j < i by omega]

private def cI : List (BitVec 32) := (CODE_pack_sig.drop 21).take 4
private def cB1 : List (BitVec 32) := (CODE_pack_sig.drop 30).take 11
private def cB2 : List (BitVec 32) := (CODE_pack_sig.drop 41).take 8
shrincs_block cISym := symRun { noAlias := true } cI 0x1000#64 15
shrincs_block cB1Sym := symRun { noAlias := true } cB1 0x1000#64 20
shrincs_block cB2Sym := symRun {} cB2 0x1000#64 20
private theorem cIi : allPcIndep cI = true := rfl
private theorem cB1i : allPcIndep cB1 = true := rfl
private theorem cB2i : allPcIndep cB2 = true := rfl

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-- State at the head of the loop over the 133 chain slots. -/
structure InvC (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 133 then 25 else 49))
  sig : PkIn s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (15 * i)
  x9 : s.getReg .x9 = BitVec.ofNat 64 i
  x18 : s.getReg .x18 = 133#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (slotA i)
  x23 : s.getReg .x23 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (16 + i))
  mid : Mid s p i
  out : SigBytesAt s p (15 * i)
  d0 : Digs s p 0 14
  d1 : Digs s p 16 (16 + i)
  limbs : LimbsAt s (List.replicate 40 0)

theorem fr_of_buf {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (hc : ∀ r ∈ c, r ∈ bodyClob) (hm : MemEqOutside [(0x50, 0xb28)] s t) : Fr s t :=
  ⟨h.pcWeaken hc, hm.pcWeaken (by decide)⟩

/-- A store of one digit. -/
theorem fr_of_dig {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (hc : ∀ r ∈ c, r ∈ bodyClob) {k : Nat} (hk : k < 185)
    (hm : MemEqOutside [(0x1a00 + 8 * k, 0x1a00 + 8 * k + 8)] s t) : Fr s t :=
  ⟨h.pcWeaken hc, hm.pcWeaken fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨(0x1800, 0x1fd0), by decide, by dsimp only; omega, by dsimp only; omega⟩⟩

theorem memEq_of_dig {s t : MachineState} {a : Word} {k : Nat} (hk : k < 185) (ha : a = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k))
    (h : ∀ x, x ≠ a → t.getMem x = s.getMem x) : MemEqOutside [(0x1a00 + 8 * k, 0x1a00 + 8 * k + 8)] s t := fun x hx => h x fun e => by
  have := hx _ (List.mem_singleton.2 rfl)
  rw [e, ha, digA hk] at this; dsimp only at this; omega

private theorem chain_b1 (p : ParsedSig) (i : Nat) (hi : i < 133) (u : MachineState)
    (up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 30))
    (u9 : u.getReg .x9 = BitVec.ofNat 64 i) (u19 : u.getReg .x19 = ADDR_SMALL_DIGS) (u20 : u.getReg .x20 = BitVec.ofNat 64 (slotA i))
    (und : NodeAt u (BitVec.ofNat 64 (slotA i)) (p.chainLike i)) (uM : Mid u p i) :
    ∃ v, Steps signImage u 11 11 v ∧ v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 41) ∧
      v.getReg .x5 = nodeLo1 (p.chainLike i) ∧ v.getReg .x6 = BitVec.ofNat 64 (nodeHiBit (p.chainLike i)) ∧
      Mid v p (i + 1) ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29] u v ∧ MemEqOutside [(0x19e0, 0x19f8)] u v := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hN : ∀ o ≤ 16, (BitVec.ofNat 64 (slotA i) + BitVec.ofNat 64 o).toNat = 0x2000 + 32 * i + o := fun o ho => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega
  have hmidPtr : ADDR_SMALL_DIGS + (BitVec.ofNat 64 i >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64) + 0xffffffffffffffe0#64 =
      BitVec.ofNat 64 (0x19e0 + 8 * (i / 64)) := by
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
      bv_shr_ofNat_eq i 6 (by omega), show 2 ^ 6 = 64 from rfl, bv_shl_ofNat_eq (i / 64) 3 (by decide) (by omega), show 2 ^ 3 = 8 from rfl]
    have hq : i / 64 < 3 := by omega
    generalize i / 64 = q at hq ⊢
    interval_cases q <;> decide
  have hmidN : (BitVec.ofNat 64 (0x19e0 + 8 * (i / 64))).toNat = 0x19e0 + 8 * (i / 64) := midA (by omega)
  have r2 := symRun_reloc cB1Sym cB1i (CodeAt.sub codeAt_SG_pack_sig 30 11 (by decide)) u up
    (by dsimp only [Result.obligs, Oblig.all, cB1Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [u20, u9, u19, hmidPtr]
        exact ⟨pkAcc (by rw [hmidN]; omega) (by rw [hmidN]; omega),
          pkAcc (by rw [hN 16 (by omega)]; omega) (by rw [hN 16 (by omega)]; omega),
          pkAcc (by rw [hN 8 (by omega)]; omega) (by rw [hN 8 (by omega)]; omega)⟩)
  have haMid : Addr.eval u { base := some (E.bin BinOp.add (E.reg Reg.x19) (E.bin BinOp.sll (E.bin BinOp.srl (E.reg Reg.x9) (E.c 6#64)) (E.c 3#64))), off := 18446744073709551584#64 } =
      BitVec.ofNat 64 (0x19e0 + 8 * (i / 64)) := by
    dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [u9, u19, hmidPtr]
  refine ⟨cB1Sym.res.st.toState u _, r2, ?_, ?_, ?_, ?_, regsPreserved_of_sym rfl u _, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [cB1Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [SymState.toState_getReg]; dsimp only [cB1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [u20, und.2.1]
  · rw [SymState.toState_getReg]; dsimp only [cB1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; rw [u20, und.2.2]
  · intro w hw k hk
    by_cases hw' : w = i / 64
    · subst hw'
      rw [SymState.toState_getMem]; dsimp only [cB1Sym.res]
      rw [pkMem_cons_eq haMid.symm]
      dsimp only [E.eval, BinOp.eval, Addr.eval]
      rw [u9, u19, u20, hmidPtr, und.2.1, show (56#64 : Word).toNat % 64 = 56 from rfl, node_bit120_word]
      have hs9 : (BitVec.ofNat 64 i).toNat % 64 = (BitVec.ofNat 64 (i % 64)).toNat % 64 := by
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_mod]
      rw [hs9, or_bit _ _ (i % 64) (Nat.mod_lt _ (by decide)) k hk, uM (i / 64) hw k hk]
      have hhi := mid_hit p i k (64 * (i / 64)) (by omega)
      rw [show i - 64 * (i / 64) = i % 64 by omega] at hhi
      exact hhi.symm
    · rw [SymState.toState_getMem]; dsimp only [cB1Sym.res]
      rw [pkMem_cons_ne (by rw [haMid]; intro e; apply hw'; have := congrArg BitVec.toNat e; rw [midA hw, hmidN] at this; omega)]
      exact (uM w hw k hk).trans (mid_miss p (show 64 * w + k ≠ i by omega)).symm
  · intro x hx
    rw [SymState.toState_getMem]; dsimp only [cB1Sym.res]
    rw [pkMem_cons_ne (by rw [haMid]; intro e; have := hx (0x19e0, 0x19f8) (by simp); rw [e, hmidN] at this; dsimp only at this; omega)]; rfl

private theorem chain_b2 (p : ParsedSig) (i : Nat) (hi : i < 133) (v : MachineState)
    (vp : v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 41))
    (v5 : v.getReg .x5 = nodeLo1 (p.chainLike i)) (v6 : v.getReg .x6 = BitVec.ofNat 64 (nodeHiBit (p.chainLike i)))
    (v9 : v.getReg .x9 = BitVec.ofNat 64 i) (v18 : v.getReg .x18 = 133#64)
    (v20 : v.getReg .x20 = BitVec.ofNat 64 (slotA i)) (v23 : v.getReg .x23 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (16 + i))) :
    ∃ t, Steps signImage v 8 8 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i + 1 < 133 then 25 else 49)) ∧
      t.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧ t.getReg .x20 = BitVec.ofNat 64 (slotA (i + 1)) ∧
      t.getReg .x23 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (16 + (i + 1))) ∧
      t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (16 + i))) = BitVec.ofNat 64 ((smallDigits p).getD (16 + i) 0) ∧
      RegsPreserved [.x7, .x9, .x20, .x23, .x28] v t ∧ MemEqOutside [(0x1a00 + 8 * (16 + i), 0x1a00 + 8 * (16 + i) + 8)] v t := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have r3 := symRun_reloc cB2Sym cB2i (CodeAt.sub codeAt_SG_pack_sig 41 8 (by decide)) v vp
    (by dsimp only [Result.obligs, Oblig.all, cB2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [v23, BitVec.add_zero]
        exact pkAcc (by rw [digA (by omega)]; omega) (by rw [digA (by omega)]; omega))
  have haDig : Addr.eval v { base := some (E.reg Reg.x23), off := 0#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (16 + i)) := by
    dsimp only [Addr.eval, E.eval]; rw [v23, BitVec.add_zero]
  refine ⟨cB2Sym.res.st.toState v _, r3, ?_, ?_, ?_, ?_, ?_, regsPreserved_of_sym rfl v _, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [cB2Sym.res]
    have hc : CmpOp.eval .ltu (v.getReg .x9 + 1#64) (v.getReg .x18) = decide (i + 1 < 133) := by
      dsimp only [CmpOp.eval]; rw [v9, v18]
      exact (congrArg (BitVec.ult · _) (bv_ofNat_add i 1)).trans (ult_ofNat (by omega) (by omega))
    by_cases h6 : i + 1 < 133
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [SymState.toState_getReg]; dsimp only [cB2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [v9]; exact bv_ofNat_add i 1
  · rw [SymState.toState_getReg]; dsimp only [cB2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [v20]; exact bv_ofNat_add (slotA i) 32
  · rw [SymState.toState_getReg]; dsimp only [cB2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [v23, BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (by rw [bv_ofNat_add]; congr 1)
  · rw [SymState.toState_getMem]; dsimp only [cB2Sym.res]
    rw [pkMem_cons_eq haDig.symm, dig_slot p (show i ≤ 132 by omega), ← node_hiDig_chain]
    dsimp only [E.eval, BinOp.eval]; rw [v5, v6]; rfl
  · exact memEq_of_dig (by omega) rfl fun x hx => by
      rw [SymState.toState_getMem]; dsimp only [cB2Sym.res]
      rw [pkMem_cons_ne (by rw [haDig]; exact hx)]; rfl

private theorem chain_step (p : ParsedSig) : ∀ i < 133, ∀ s, InvC p i s → ∃ t k, k ≤ 95 ∧ Steps signImage s k k t ∧ InvC p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hpc := h.pc; rw [if_pos hi] at hpc
  have hnd := h.sig.chains i hi
  obtain ⟨u, r1, up, u8, ur, um, ub⟩ := ps_pair p 25 7 (by decide) rfl rfl rfl (jw 26) (jw 29) (ji 26 SG_PC_store_le_bytes) (ji 29 (SG_PC_store_le_bytes + 4#64)) rfl rfl (by decide) rfl rfl (by decide)
    (by decide) s hpc (15 * i) (by omega) (slotA i) (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) h.x8 h.x20 h.out
    (fun k hk => by rw [enc_slot p (by omega) (by omega), hnd.1, lo0_bit _ hk])
    (fun k hk => by rw [Nat.add_assoc, enc_slot p (by omega) (by omega), hnd.2.1, lo1_bit _ (by omega)])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have uM : Mid u p i := h.mid.keep um (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  obtain ⟨v, r2, vp, v5, v6, vM, vr, vm⟩ := chain_b1 p i hi u up ((ur .x9 (by decide)).trans h.x9) ((ur .x19 (by decide)).trans h.x19) ((ur .x20 (by decide)).trans h.x20) ((uF.sig h.sig).chains i hi) uM
  have vF : Fr s v := uF.trans ⟨vr.pcWeaken (by decide), vm.pcWeaken (by decide)⟩
  obtain ⟨t, r3, tp, t9, t20, t23, td, tr, tm⟩ := chain_b2 p i hi v vp v5 v6 ((vr .x9 (by decide)).trans ((ur .x9 (by decide)).trans h.x9))
    ((vr .x18 (by decide)).trans ((ur .x18 (by decide)).trans h.x18)) ((vr .x20 (by decide)).trans ((ur .x20 (by decide)).trans h.x20))
    ((vr .x23 (by decide)).trans ((ur .x23 (by decide)).trans h.x23))
  have tF : Fr s t := vF.trans (fr_of_dig tr (by decide) (by omega) tm)
  have sw : ∀ {a b}, b ≤ 185 → Digs s p a b → Digs v p a b := fun hb hd =>
    (hd.keep hb um (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)).keep hb vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  refine ⟨t, _, by omega, (r1.trans r2).trans r3, ⟨tp, tF.sig h.sig, ?_, t9, (tr .x18 (by decide)).trans ((vr .x18 (by decide)).trans ((ur .x18 (by decide)).trans h.x18)), tF.x19.trans h.x19, t20, t23, ?_, ?_, ?_, ?_, ?_⟩, tF⟩
  · rw [tr .x8 (by decide), vr .x8 (by decide), u8]; exact congrArg (0x50#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · exact vM.keep tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  · exact (ub.of_memEqOutside (by omega) vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)).of_memEqOutside (by omega) tm
      (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  · exact (sw (by decide) h.d0).keep (by decide) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  · exact ((sw (by omega) h.d1).keep (by omega) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).snoc td
  · exact ((h.limbs.keep um (by decide)).keep vm (by decide)).keep tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)

/-- `CODE_pack_sig[21..48]`. -/
theorem ps_chains (p : ParsedSig) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 21)) (hs : PkIn s p)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) (h20 : s.getReg .x20 = 0x2000#64) (hd : Digs s p 0 14) (hmid0 : Mid s p 0) (hlimbs : LimbsAt s (List.replicate 40 0)) :
    ∃ t k, k ≤ 12642 ∧ Steps signImage s k k t ∧ InvC p 133 t ∧ Fr s t := by
  have r1 := symRun_reloc cISym cIi (CodeAt.sub codeAt_SG_pack_sig 21 4 (by decide)) s hpc (by trivial)
  set u := cISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x8, .x9, .x18, .x23] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have uF : Fr s u := Fr.mk' ur (by decide) um
  obtain ⟨t, k, hk, st, hi, hf⟩ := loop_run (Inv := InvC p) 133 95 (chain_step p) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [cISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, uF.sig hs, rfl, rfl, rfl, uF.x19.trans h19, (ur .x20 (by decide)).trans h20,
     by rw [hu, SymState.toState_getReg]; dsimp only [cISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19],
     hmid0.memEq um, fun k hk => absurd hk (by omega), hd.memEq um, fun k h1 h2 => absurd h1 (by omega), hlimbs.of_memEq um⟩
  exact ⟨t, _, by dsimp only [cISym.res]; omega, r1.trans st, hi, uF.trans hf⟩

/-! ### The node stream: arithmetic

`N` is the string so far, `P` its length, `V` the next piece. -/

open ShrincsGolfCandidate.S2769.Machine.PathP (wd wd_bit funnel row sh_lt slotBits_eq)

section
variable {N V P : Nat} (hN : N < 2 ^ P)
include hN

theorem str_bit (i : Nat) : (N + V * 2 ^ P).testBit i = if i < P then N.testBit i else V.testBit (i - P) := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hN]
theorem str_old {i : Nat} (h : i < P / 64) : wd N (64 * i) = wd (N + V * 2 ^ P) (64 * i) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [wd_bit, wd_bit, str_bit hN, if_pos (by omega)]
theorem str_w0 : wd N (64 * (P / 64)) ||| wd V 0 <<< (P % 64) = wd (N + V * 2 ^ P) (64 * (P / 64)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, wd_bit, wd_bit, wd_bit, str_bit hN]
  by_cases h : k < P % 64
  · simp [h, hk, show 64 * (P / 64) + k < P by omega]
  · have h0 : N.testBit (64 * (P / 64) + k) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, hk, show ¬ 64 * (P / 64) + k < P by omega, h0, show k - P % 64 < 64 by omega, show 64 * (P / 64) + k - P = k - P % 64 by omega]
theorem str_w1 : wd V 0 >>> 1 >>> (63 - P % 64) ||| wd V 64 <<< (P % 64) = wd (N + V * 2 ^ P) (64 * (P / 64) + 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, wd_bit, wd_bit, wd_bit, str_bit hN,
    if_neg (by omega), show 64 * (P / 64) + 64 + k - P = 64 - P % 64 + k by omega]
  by_cases h : k < P % 64
  · simp [h, hk, show 64 - P % 64 + k < 64 by omega, show 1 + (63 - P % 64 + k) = 64 - P % 64 + k by omega]
  · simp [h, hk, show ¬ 1 + (63 - P % 64 + k) < 64 by omega, show k - P % 64 < 64 by omega, show 64 + (k - P % 64) = 64 - P % 64 + k by omega]
theorem str_w2 (hV : V < 2 ^ 120) : wd V 64 >>> 1 >>> (63 - P % 64) = wd (N + V * 2 ^ P) (64 * (P / 64) + 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, wd_bit, wd_bit, str_bit hN, if_neg (by omega), show 64 * (P / 64) + 128 + k - P = 128 - P % 64 + k by omega]
  by_cases h : k < P % 64
  · simp [hk, show 1 + (63 - P % 64 + k) < 64 by omega, show 64 + (1 + (63 - P % 64 + k)) = 128 - P % 64 + k by omega]
  · have h0 : V.testBit (128 - P % 64 + k) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [show ¬ 1 + (63 - P % 64 + k) < 64 by omega, h0]
end

/-- A node without its top digit, as two words. -/
theorem cut0 (nd : Node) : nodeLo0 nd = wd (nd.toNat % 2 ^ 120) 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [lo0_bit _ hk, wd_bit, Nat.testBit_mod_two_pow, ← BitVec.testBit_toNat]; simp [hk, show k < 120 by omega]
theorem cut1 (nd : Node) : (nodeLo1 nd <<< 8) >>> 8 = wd (nd.toNat % 2 ^ 120) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, wd_bit, Nat.testBit_mod_two_pow]
  by_cases h : k < 56
  · rw [show 8 + k - 8 = k by omega, lo1_bit _ hk, ← BitVec.testBit_toNat]; simp [hk, show 8 + k < 64 by omega, show 64 + k < 120 by omega]
  · simp [show ¬ 8 + k < 64 by omega, show ¬ 64 + k < 120 by omega]
/-- The piece: the matched bits `b` are dropped. -/
theorem piece0 {Y b : Nat} (hb : b ≤ 19) : wd Y 0 >>> b ||| (wd Y 64 <<< 1) <<< (63 - b) = wd (Y / 2 ^ b) 0 := by
  have h := funnel Y b
  rw [show b / 64 = 0 by omega, show b % 64 = b by omega] at h
  rw [show wd (Y / 2 ^ b) 0 = wd Y b by rw [wd, pow_zero, Nat.div_one]]
  exact h
theorem piece1 {Y b : Nat} (hY : Y < 2 ^ 120) : wd Y 64 >>> b = wd (Y / 2 ^ b) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, wd_bit, wd_bit, Nat.testBit_div_two_pow, show 64 + k + b = 64 + (b + k) by omega]
  by_cases h : b + k < 64
  · simp [h, hk]
  · have h0 : Y.testBit (64 + (b + k)) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, h0]

/-- The first `j` pieces. -/
def strN (a b : Nat) (nds : List Node) (j : Nat) : Nat :=
  ((List.range j).map fun i => (nds.getD i 0).toNat % 2 ^ 120 / 2 ^ (row a b).getD i 0 * 2 ^ PathP.offs a b i).sum
theorem strN_succ (a b : Nat) (nds : List Node) (j : Nat) :
    strN a b nds (j + 1) = strN a b nds j + (nds.getD j 0).toNat % 2 ^ 120 / 2 ^ (row a b).getD j 0 * 2 ^ PathP.offs a b j := by
  rw [strN, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; rfl
/-- The offsets of the pieces: every route fills the 4,125 bits. -/
theorem offs_ok : ∀ a < 2, ∀ b < 2, (∀ j < 36, PathP.offs a b (j + 1) = PathP.offs a b j + (120 - (row a b).getD j 0) ∧ PathP.offs a b j ≤ 4024) ∧ PathP.offs a b 36 = 4120 := by
  decide +kernel
theorem row_le : ∀ a < 2, ∀ b < 2, ∀ j < 36, (row a b).getD j 0 ≤ 19 := by decide +kernel
theorem strN_lt {a b : Nat} (ha : a < 2) (hb : b < 2) (nds : List Node) : ∀ j ≤ 36, strN a b nds j < 2 ^ PathP.offs a b j := by
  intro j
  induction j with
  | zero => exact fun _ => Nat.two_pow_pos _
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have hB := row_le a ha b hb j (by omega)
    rw [strN_succ, ((offs_ok a ha b hb).1 j (by omega)).1]
    have hV : (nds.getD j 0).toNat % 2 ^ 120 / 2 ^ (row a b).getD j 0 < 2 ^ (120 - (row a b).getD j 0) :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add, show (row a b).getD j 0 + (120 - (row a b).getD j 0) = 120 by omega]; exact Nat.mod_lt _ (by decide))
    rw [pow_add]
    calc _ < 2 ^ PathP.offs a b j + (nds.getD j 0).toNat % 2 ^ 120 / 2 ^ (row a b).getD j 0 * 2 ^ PathP.offs a b j := Nat.add_lt_add_right h _
      _ = ((nds.getD j 0).toNat % 2 ^ 120 / 2 ^ (row a b).getD j 0 + 1) * 2 ^ PathP.offs a b j := by ring
      _ ≤ 2 ^ (120 - (row a b).getD j 0) * 2 ^ PathP.offs a b j := Nat.mul_le_mul_right _ hV
      _ = _ := Nat.mul_comm _ _
theorem streamOf_eq (q : HTPos) (nds : List Node) : streamOf q nds = BitVec.ofNat STREAM_BITS (strN (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) nds 36) := by
  rw [streamOf, strN, slotBits_eq]; simp only [PathP.slotOff_eq]

/-! ### The node stream: code -/

abbrev PK (k : Nat) : Word := SG_PC_pack_sig + BitVec.ofNat 64 (4 * k)
abbrev cut (i n : Nat) : List (BitVec 32) := (CODE_pack_sig.drop i).take n
theorem blk {k n fuel : Nat} {r : Result} (hrun : symRun {} (cut k n) (PK k) fuel = some r) (h : k + n ≤ 174) (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) :
    Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound hrun (CodeAt.sub codeAt_SG_pack_sig k n h) s hpc ho

shrincs_block b83 := symRun {} (cut 49 3) (PK 49) 60
shrincs_block b85 := symRun {} (cut 52 6) (PK 52) 60
shrincs_block b93 := symRun {} (cut 58 1) (PK 58) 60
shrincs_block b94 := symRun {} (cut 59 1) (PK 59) 60
shrincs_block b95 := symRun {} (cut 60 1) (PK 60) 60
shrincs_block b96 := symRun {} (cut 61 6) (PK 61) 60
shrincs_block b103 := symRun {} (cut 68 4) (PK 68) 60
shrincs_block b107 := symRun {} (cut 72 30) (PK 72) 60

theorem rob_row : ∀ a < 2, ∀ b < 2, ∀ j < 36, Dig.rob (1280 + 36 * (a + 2 * b) + j) = (row a b).getD j 0 := by decide +kernel
theorem xor_sh (n : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n ^^^ 18446744073709551615#64).toNat % 64 = 63 - n % 64 := by
  rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_not, bv_ofNat_toNat_of_lt hn]
  omega
theorem strA {i : Nat} (h : i ≤ 65) : (BitVec.ofNat 64 (0x3600 + 8 * i)).toNat = 0x3600 + 8 * i := bv_ofNat_toNat_of_lt (by omega)

/-- At the head of `pst`, `j` pieces written. -/
structure InvS (p : ParsedSig) (nds : List Node) (q : HTPos) (a b j : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if j < 36 then 67 else 102)
  sig : PkIn s p
  nd : NdIn s nds q
  ro : RodataAt s
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 1995
  x10 : s.getReg .x10 = 0x3600#64
  x12 : s.getReg .x12 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (149 + j))
  x13 : s.getReg .x13 = 0x3520#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (mnodeA j)
  x21 : s.getReg .x21 = s.getMem 0x19f0#64
  x28 : s.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (1280 + 36 * (a + 2 * b) + j))
  x30 : s.getReg .x30 = BitVec.ofNat 64 (PathP.offs a b j)
  mid : Mid s p 133
  out : SigBytesAt s p 1995
  d0 : Digs s p 0 15
  d1 : Digs s p 16 (149 + j)
  str : ∀ i ≤ PathP.offs a b j / 64, s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) = wd (strN a b nds j) (64 * i)
  limbs : LimbsAt s (List.replicate 40 0)

theorem node_turn {p : ParsedSig} {nds : List Node} {q : HTPos} {a b : Nat} (ha : a < 2) (hb : b < 2) (hin : ∀ j < 36, InMerkle (nds.getD j 0))
    (hhi : ∀ j < 36, hiN p j = (nds.getD j 0).toNat / 2 ^ 120) :
    ∀ j < 36, ∀ s, InvS p nds q a b j s → ∃ t k, k ≤ 35 ∧ Steps signImage s k k t ∧ InvS p nds q a b (j + 1) t ∧ Fr s t := by
  intro j hj s h
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hj] at hpc
  obtain ⟨o1, o2⟩ := (offs_ok a ha b hb).1 j hj
  have hB := row_le a ha b hb j hj
  -- the matched bits
  obtain ⟨u, st1, upc, ur, u29, um⟩ := Dig.lbu_ro codeAt_SG_pack_sig 67 (w := 0x000e4e83#32) rfl (rd := .x29) (rs := .x28) (off := 0#12) rfl (by decide) s hpc h.ro
    (a := 1280 + 36 * (a + 2 * b) + j) (by omega) (by rw [h.x28]; exact BitVec.add_zero _)
  rw [rob_row a ha b hb j hj] at u29
  have uF : Fr s u := Fr.mk' ur (by decide) um
  have und := (uF.nd h.nd).nodes j hj
  have u20 := (ur .x20 (by decide)).trans h.x20
  have u12 := (ur .x12 (by decide)).trans h.x12
  have hA : mnodeA j = 0x30a0 + 32 * j := rfl
  have hN0 : (BitVec.ofNat 64 (mnodeA j)).toNat = 0x30a0 + 32 * j := bv_ofNat_toNat_of_lt (by omega)
  have hN8 : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = 0x30a0 + 32 * j + 8 := by rw [BitVec.toNat_add, hN0]; simp only [BitVec.toNat_ofNat]; omega
  -- the top digit
  have st2 := blk b103 (by decide) u upc (by
    simp only [Result.obligs, b103.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u20, u12, BitVec.add_zero, and_true]
    refine ⟨pkAcc ?_ ?_, pkAcc ?_ ?_, pkAcc ?_ ?_⟩ <;> first | (rw [digA (by omega)]; omega) | (rw [hN8]; omega) | (rw [hN0]; omega))
  set v := b103.res.toState u with hv
  have vr : RegsPreserved [.x5, .x6, .x7] u v := SymState.regsPreserved (by decide) u _
  have vm' : ∀ x, x ≠ ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (149 + j)) → v.getMem x = u.getMem x := fun x hx => by
    rw [hv, Result.toState_getMem]; dsimp only [b103.res]; rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [u12, BitVec.add_zero]; exact hx)]; rfl
  have vm := memEq_of_dig (s := u) (t := v) (k := 149 + j) (by omega) rfl vm'
  have vd : v.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (149 + j))) = BitVec.ofNat 64 ((smallDigits p).getD (149 + j) 0) := by
    rw [hv, Result.toState_getMem]; dsimp only [b103.res]
    rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [u12, BitVec.add_zero]), show (smallDigits p).getD (149 + j) 0 = _ from dig_node p hj, hhi j hj,
      ← node_hiDig_merkle (hin j hj)]
    dsimp only [E.eval, BinOp.eval, Addr.eval]; rw [u20, und.2.1]; rfl
  have vF : Fr s v := uF.trans (fr_of_dig vr (by decide) (by omega) vm)
  have v6 : v.getReg .x6 = nodeLo0 (nds.getD j 0) := by
    rw [hv, Result.toState_getReg]; dsimp only [b103.res, RegFile.get, E.eval, Addr.eval]; rw [u20]; simpa using und.1
  have v7 : v.getReg .x7 = nodeLo1 (nds.getD j 0) := by
    rw [hv, Result.toState_getReg]; dsimp only [b103.res, RegFile.get, E.eval, Addr.eval]; rw [u20]; exact und.2.1
  have vk : ∀ r, r ∉ [Reg.x29] → r ∉ [Reg.x5, .x6, .x7] → v.getReg r = s.getReg r := fun r h1 h2 => (vr r h2).trans (ur r h1)
  have v10 := (vk .x10 (by decide) (by decide)).trans h.x10
  have v30 := (vk .x30 (by decide) (by decide)).trans h.x30
  have v29 := (vr .x29 (by decide)).trans u29
  have vstr : ∀ i ≤ PathP.offs a b j / 64, v.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) = wd (strN a b nds j) (64 * i) := fun i hi => by
    rw [vm' _ fun e => ?_, um]
    · exact h.str i hi
    · have := congrArg BitVec.toNat e; rw [strA (by omega), digA (by omega)] at this; omega
  -- the piece
  have hlt := strN_lt ha hb nds j (by omega)
  have hsucc := strN_succ a b nds j
  have hY : (nds.getD j 0).toNat % 2 ^ 120 < 2 ^ 120 := Nat.mod_lt _ (by decide)
  have c0 := cut0 (nds.getD j 0)
  have c1 := cut1 (nds.getD j 0)
  generalize (nds.getD j 0).toNat % 2 ^ 120 = Y at *
  generalize hBB : (row a b).getD j 0 = B at *
  generalize strN a b nds j = N at *
  generalize hPP : PathP.offs a b j = P at *
  have hV : Y / 2 ^ B < 2 ^ 120 := lt_of_le_of_lt (Nat.div_le_self _ _) hY
  have p0 := piece0 (Y := Y) hB
  have p1 := piece1 (b := B) hY
  have w0 := str_w0 (V := Y / 2 ^ B) hlt
  have w1 := str_w1 (V := Y / 2 ^ B) hlt
  have w2 := str_w2 (V := Y / 2 ^ B) hlt hV
  have sh : BitVec.ofNat 64 P >>> 6 <<< 3 = BitVec.ofNat 64 (8 * (P / 64)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have sP : (BitVec.ofNat 64 P).toNat % 64 = P % 64 := by rw [bv_ofNat_toNat_of_lt (by omega)]
  have sB : (BitVec.ofNat 64 B).toNat % 64 = B := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have xP := xor_sh P (by omega)
  have xB := xor_sh B (by omega)
  rw [show B % 64 = B by omega] at xB
  have q0 : 0x3600#64 + BitVec.ofNat 64 (8 * (P / 64)) = BitVec.ofNat 64 (0x3600 + 8 * (P / 64)) := bv_ofNat_add 0x3600 _
  have q1 : BitVec.ofNat 64 (0x3600 + 8 * (P / 64)) + 8#64 = BitVec.ofNat 64 (0x3600 + 8 * (P / 64 + 1)) := bv_ofNat_add _ 8
  have q2 : BitVec.ofNat 64 (0x3600 + 8 * (P / 64)) + 16#64 = BitVec.ofNat 64 (0x3600 + 8 * (P / 64 + 2)) := bv_ofNat_add _ 16
  have acc : ∀ i ≤ 64, accessValid (BitVec.ofNat 64 (0x3600 + 8 * i)) 8 = true := fun i hi => pkAcc (by rw [strA (by omega)]; omega) (by rw [strA (by omega)]; omega)
  have st3 := blk b107 (by decide) v rfl (by
    simp only [Result.obligs, b107.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, v10, v30, BitVec.reduceToNat, Nat.reduceMod, sh, BitVec.add_zero, q0, q1, q2, and_true]
    exact ⟨acc _ (by omega), acc _ (by omega), acc _ (by omega)⟩)
  set t := b107.res.toState v with ht
  have tr : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x14, .x20, .x28, .x30, .x31] v t := SymState.regsPreserved (by decide) v _
  have ne : ∀ {x y : Nat}, x ≤ 64 → y ≤ 64 → x ≠ y → BitVec.ofNat 64 (0x3600 + 8 * x) ≠ BitVec.ofNat 64 (0x3600 + 8 * y) := fun h1 h2 h e => h (by
    have := congrArg BitVec.toNat e; rw [strA (by omega), strA (by omega)] at this; omega)
  have tm' : ∀ x, x ≠ BitVec.ofNat 64 (0x3600 + 8 * (P / 64)) → x ≠ BitVec.ofNat 64 (0x3600 + 8 * (P / 64 + 1)) → x ≠ BitVec.ofNat 64 (0x3600 + 8 * (P / 64 + 2)) →
      t.getMem x = v.getMem x := fun x h0 h1 h2 => by
    rw [ht, Result.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [b107.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, v10, v30, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, q2, BitVec.add_zero] <;> assumption
  have tm : MemEqOutside [(0x3600, 0x3810)] v t := fun x hx => by
    have hx := hx _ (List.mem_singleton.2 rfl); dsimp only at hx
    refine tm' x ?_ ?_ ?_ <;> (rintro rfl; rw [strA (by omega)] at hx; omega)
  have tF : Fr s t := vF.trans ⟨tr.pcWeaken (by decide), tm.pcWeaken (by decide)⟩
  have tk : ∀ r, r ∉ [Reg.x29] → r ∉ [Reg.x5, .x6, .x7, .x11, .x12, .x14, .x20, .x28, .x30, .x31] → t.getReg r = s.getReg r := fun r h1 h2 =>
    (tr r h2).trans (vk r h1 (fun h => h2 (by revert h; cases r <;> decide)))
  have sw : ∀ {c d}, d ≤ 185 → Digs v p c d → Digs t p c d := fun hb hd =>
    hd.keep hb tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  refine ⟨t, _, ?_, (st1.trans st2).trans st3, ?_, tF⟩
  · dsimp only [b103.res, b107.res]; omega
  refine ⟨?_, tF.sig h.sig, tF.nd h.nd, tF.ro h.ro, (tk _ (by decide) (by decide)).trans h.x8, (tk _ (by decide) (by decide)).trans h.x10, ?_,
    (tk _ (by decide) (by decide)).trans h.x13, tF.x19.trans h.x19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ht, Result.toState_pc, b107.res, E.eval, BinOp.eval, CmpOp.eval, (vk .x20 (by decide) (by decide)).trans h.x20, (vk .x13 (by decide) (by decide)).trans h.x13]
    clear * - hj; revert j; decide
  · simp only [ht, Result.toState_getReg, b107.res, RegFile.get, E.eval, BinOp.eval]
    rw [vk .x12 (by decide) (by decide), h.x12, BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (bv_ofNat_add (8 * (149 + j)) 8)
  · simp only [ht, Result.toState_getReg, b107.res, RegFile.get, E.eval, BinOp.eval]
    rw [vk .x20 (by decide) (by decide), h.x20]; exact bv_ofNat_add (mnodeA j) 32
  · rw [tk .x21 (by decide) (by decide), h.x21, tm _ (by decide), vm _ (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; show 0x19f0 < _; omega), um]
  · simp only [ht, Result.toState_getReg, b107.res, RegFile.get, E.eval, BinOp.eval]
    rw [vk .x28 (by decide) (by decide), h.x28]; exact bv_ofNat_add _ 1
  · simp only [ht, Result.toState_getReg, b107.res, RegFile.get, E.eval, BinOp.eval, v30, v29]
    rw [o1, show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  · exact ((h.mid.memEq um).keep vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).keep tm (by decide)
  · exact ((h.out.memEq um).of_memEqOutside (by decide) vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)).of_memEqOutside
      (by decide) tm (by decide)
  · exact sw (by decide) ((h.d0.memEq um).keep (by decide) vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega))
  · exact sw (by omega) (((h.d1.memEq um).keep (by omega) vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).snoc vd)
  · intro i hi
    rw [hsucc]
    rw [o1] at hi
    rcases (show i < P / 64 ∨ i = P / 64 ∨ i = P / 64 + 1 ∨ i = P / 64 + 2 by omega) with h1 | rfl | rfl | rfl
    · rw [tm' _ (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega)), vstr i (by omega), str_old hlt h1]
    all_goals simp only [ht, Result.toState_getMem, b107.res, memEval, Addr.eval, E.eval, BinOp.eval, v10, v30, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, q2, BitVec.add_zero]
    · rw [if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, vstr _ le_rfl, ← w0, ← p0]
      simp only [v6, v7, v29, c0, c1, sP, sB, xB]
    · rw [if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, show 64 * (P / 64 + 1) = 64 * (P / 64) + 64 by omega, ← w1, ← p0, ← p1]
      simp only [v6, v7, v29, c0, c1, sP, sB, xB, xP]
    · rw [if_pos trivial, show 64 * (P / 64 + 2) = 64 * (P / 64) + 128 by omega, ← w2, ← p1]
      simp only [v7, v29, c1, sP, sB, xP]
  · exact ((h.limbs.of_memEq um).keep vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).keep tm (by decide)

theorem slt_ne {x c : Nat} {A B : Word} (hx : x < 2 ^ 64) (hc : c < 2 ^ 64) :
    (if ((if (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 c) then 1#64 else 0#64) != 0#64) = true then A else B) = if x < c then A else B := by
  rw [ult_ofNat hx hc]; by_cases h : x < c <;> simp [h]

/-- Digit 14: bit 120 of slots 129 to 132 (2,759: slot 128 is in the tail byte of the stream). -/
theorem last_digit {s : MachineState} {p : ParsedSig} (h : Mid s p 133) : s.getMem 0x19f0#64 >>> 0 = BitVec.ofNat 64 ((smallDigits p).getD 14 0) := by
  have e : (smallDigits p).getD 14 0 = ((p.chainLike 128).getLsbD 120).toNat + 2 * ((p.chainLike 129).getLsbD 120).toNat +
      4 * ((p.chainLike 130).getLsbD 120).toNat + 8 * ((p.chainLike 131).getLsbD 120).toNat + 16 * ((p.chainLike 132).getLsbD 120).toNat := by
    rw [dig_head p (by decide)]; rfl
  have hb : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Nat), k < 5 →
      (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat).testBit k =
      if k = 0 then b0 else if k = 1 then b1 else if k = 2 then b2 else if k = 3 then b3 else b4 := by decide
  have hlt : ∀ (b0 b1 b2 b3 b4 : Bool), b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat < 2 ^ 5 := by decide
  rw [e]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and, Nat.zero_add,
      show (0x19f0#64 : Word) = BitVec.ofNat 64 (0x19e0 + 8 * 2) from rfl, h 2 (by decide) k hk]
  by_cases h5 : k < 5
  · rw [hb _ _ _ _ _ k h5]
    interval_cases k <;> simp
  · rw [decide_eq_false (by omega), Bool.false_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt _ _ _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- `CODE_pack_sig[51..103]`. -/
theorem ps_nodes {p : ParsedSig} {nds : List Node} {q : HTPos} (hin : ∀ j < 36, InMerkle (nds.getD j 0)) (hhi : ∀ j < 36, hiN p j = (nds.getD j 0).toNat / 2 ^ 120)
    (s : MachineState) (h : InvC p 133 s) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (hnd : NdIn s nds q) (hro : RodataAt s) :
    ∃ t k, k ≤ 1300 ∧ Steps signImage s k k t ∧ InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 t ∧ Fr s t := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have b1 : q.lf1.val < 992 := q.lf1.isLt
  have b3 : q.lf3.val < 412 := q.lf3.isLt
  have s1 : shallow 1 q.lf1.val = if q.lf1.val < 960 then 0 else 1 := by unfold shallow; simp only [htDeep]; split_ifs <;> omega
  have s3 : shallow 3 q.lf3.val = if q.lf3.val < 312 then 0 else 1 := by unfold shallow; simp only [htDeep]; split_ifs <;> omega
  have st1 := blk b83 (by decide) s h.pc (by
    simp only [Result.obligs, b83.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x19]; decide)
  set u := b83.res.toState s with hu
  have ur : RegsPreserved [.x5, .x21] s u := SymState.regsPreserved (by decide) s _
  have u3 : u.getReg .x3 = 0x1000#64 := (ur .x3 (by decide)).trans hgp
  have u4 : u.getReg .x4 = 0x1000000#64 := (ur .x4 (by decide)).trans htp
  have ea : Addr.eval s { base := some (E.reg Reg.x19), off := 112#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 14) := by dsimp only [Addr.eval, E.eval]; rw [h.x19]
  have um := memEq_of_dig (s := s) (t := u) (k := 14) (by decide) rfl fun x hx => by
    rw [hu, Result.toState_getMem]; dsimp only [b83.res]; rw [pkMem_cons_ne (by rw [ea]; exact hx)]; rfl
  have u21 : u.getReg .x21 = u.getMem 0x19f0#64 := by
    rw [um _ (by decide), hu, Result.toState_getReg]; dsimp only [b83.res, RegFile.get, E.eval, Addr.eval]; rw [h.x19]; rfl
  have ud : u.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 14)) = BitVec.ofNat 64 ((smallDigits p).getD 14 0) := by
    rw [hu, Result.toState_getMem]; dsimp only [b83.res]; rw [pkMem_cons_eq ea.symm, ← last_digit h.mid]
    simp only [E.eval, BinOp.eval, Addr.eval, h.x19]; rfl
  have uF : Fr s u := fr_of_dig ur (by decide) (by decide) um
  have und := uF.nd hnd
  have st2 := blk b85 (by decide) u rfl (by simp only [Result.obligs, b85.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3]; decide)
  set v := b85.res.toState u with hv
  have vr : RegsPreserved [.x5, .x6, .x7, .x28] u v := SymState.regsPreserved (by decide) u _
  have vm : ∀ m, v.getMem m = u.getMem m := fun _ => rfl
  have e10f0 : (0x1000#64 : Word) + 240#64 = 0x10f0#64 := rfl
  have e1100 : (0x1000#64 : Word) + 256#64 = 0x1100#64 := rfl
  have vp : v.pc = if ((if (u.getMem 0x10f0#64).ult (BitVec.ofNat 64 960) then 1#64 else 0#64) != 0#64) = true then PK 59 else PK 58 := by
    simp only [hv, Result.toState_pc, b85.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, u3, e10f0]; rfl
  have v7 : v.getReg .x7 = (if (u.getMem 0x1100#64).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) := by
    simp only [hv, Result.toState_getReg, b85.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, u3, e1100]; rfl
  have v28 : v.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + 1280) := by
    simp only [hv, Result.toState_getReg, b85.res, RegFile.get, E.eval, BinOp.eval, u4]; rfl
  rw [und.lf1, slt_ne (by omega) (by decide)] at vp
  rw [und.lf3] at v7
  generalize v = v at *
  obtain ⟨w, k1, hk1, st3, wp, wr, wm, w28⟩ : ∃ w k, k ≤ 1 ∧ Steps signImage v k k w ∧ w.pc = PK 59 ∧ RegsPreserved [.x28] v w ∧ (∀ m, w.getMem m = v.getMem m) ∧
      w.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (1280 + 36 * shallow 1 q.lf1.val)) := by
    by_cases hd : q.lf1.val < 960
    · rw [if_pos hd] at vp s1
      exact ⟨v, 0, by decide, Steps.refl _, vp, fun _ _ => rfl, fun _ => rfl, v28.trans (congrArg _ (by rw [s1]))⟩
    · rw [if_neg hd] at vp s1
      refine ⟨_, 1, le_rfl, blk b93 (by decide) _ vp (by simp [Result.obligs, b93.res, Oblig.all]), rfl, SymState.regsPreserved (by decide) v _, fun _ => rfl, ?_⟩
      change v.getReg .x28 + 36#64 = _
      rw [v28, s1]; rfl
  have st4 := blk b94 (by decide) w wp (by simp [Result.obligs, b94.res, Oblig.all])
  have xp : (b94.res.toState w).pc = if (w.getReg .x7 != 0#64) = true then PK 61 else PK 60 := rfl
  rw [wr .x7 (by decide), v7, slt_ne (by omega) (by decide)] at xp
  have xr : RegsPreserved [] w (b94.res.toState w) := SymState.regsPreserved (by decide) w _
  have xm : ∀ m, (b94.res.toState w).getMem m = w.getMem m := fun _ => rfl
  generalize b94.res.toState w = x at *
  obtain ⟨y, k2, hk2, st5, yp, yr, ym, y28⟩ : ∃ y k, k ≤ 1 ∧ Steps signImage x k k y ∧ y.pc = PK 61 ∧ RegsPreserved [.x28] x y ∧ (∀ m, y.getMem m = x.getMem m) ∧
      y.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (1280 + 36 * (shallow 1 q.lf1.val + 2 * shallow 3 q.lf3.val) + 0)) := by
    by_cases hd : q.lf3.val < 312
    · rw [if_pos hd] at xp s3
      exact ⟨x, 0, by decide, Steps.refl _, xp, fun _ _ => rfl, fun _ => rfl, (xr _ (by decide)).trans (w28.trans (congrArg _ (by rw [s3]; omega)))⟩
    · rw [if_neg hd] at xp s3
      refine ⟨_, 1, le_rfl, blk b95 (by decide) _ xp (by simp [Result.obligs, b95.res, Oblig.all]), rfl, SymState.regsPreserved (by decide) x _, fun _ => rfl, ?_⟩
      change x.getReg .x28 + 72#64 = _
      rw [xr _ (by decide), w28, s3]; exact (bv_ofNat_add _ 72).trans (congrArg _ (by omega))
  have yF : Fr s y := (((uF.trans (Fr.mk' vr (by decide) vm)).trans (Fr.mk' wr (by decide) wm)).trans (Fr.mk' xr (by decide) xm)).trans (Fr.mk' yr (by decide) ym)
  have yk : ∀ r, r ∉ [Reg.x5, .x6, .x7, .x28] → y.getReg r = u.getReg r := fun r hr =>
    (yr r (fun h => hr (by revert h; cases r <;> decide))).trans ((xr r (by simp)).trans ((wr r (fun h => hr (by revert h; cases r <;> decide))).trans (vr r hr)))
  have yu : ∀ m, y.getMem m = u.getMem m := fun m => (ym m).trans ((xm m).trans ((wm m).trans (vm m)))
  have st6 := blk b96 (by decide) y yp (by simp [Result.obligs, b96.res, Oblig.all])
  set z := b96.res.toState y with hz
  have zr : RegsPreserved [.x10, .x12, .x13, .x30] y z := SymState.regsPreserved (by decide) y _
  have z0 : z.getMem 0x3600#64 = 0#64 := by
    rw [hz, Result.toState_getMem]; dsimp only [b96.res]; exact pkMem_cons_eq rfl
  have zm : MemEqOutside [(0x3600, 0x3810)] y z := fun m hm => by
    have hm := hm _ (List.mem_singleton.2 rfl); dsimp only at hm
    rw [hz, Result.toState_getMem]; dsimp only [b96.res]; rw [pkMem_cons_ne]; · rfl
    intro e; rw [e] at hm; exact absurd hm (by show ¬ ((0x3600#64 : Word).toNat < 0x3600 ∨ 0x3810 ≤ (0x3600#64 : Word).toNat); decide)
  have zF : Fr s z := yF.trans ⟨zr.pcWeaken (by decide), zm.pcWeaken (by decide)⟩
  have zk : ∀ r, r ∉ [Reg.x5, .x6, .x7, .x28] → r ∉ [Reg.x10, .x12, .x13, .x30] → z.getReg r = u.getReg r := fun r h1 h2 => (zr r h2).trans (yk r h1)
  have y19 := (yk .x19 (by decide)).trans ((ur .x19 (by decide)).trans h.x19)
  have y20 := (yk .x20 (by decide)).trans ((ur .x20 (by decide)).trans h.x20)
  have sw : ∀ {c d}, d ≤ 185 → Digs u p c d → Digs z p c d := fun hb hd =>
    (hd.memEq yu).keep hb zm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  obtain ⟨t, k, hk', st, hi, hf⟩ := loop_run (Inv := InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val)) 36 35 (node_turn (sh_lt _ _) (sh_lt _ _) hin hhi) z
    ⟨rfl, zF.sig h.sig, zF.nd hnd, zF.ro hro, (zk _ (by decide) (by decide)).trans ((ur .x8 (by decide)).trans h.x8), rfl,
      by simp only [hz, Result.toState_getReg, b96.res, RegFile.get, E.eval, BinOp.eval, y19],
      by simp only [hz, Result.toState_getReg, b96.res, RegFile.get, E.eval, BinOp.eval, y20]; rfl,
      zF.x19.trans h.x19, (zk _ (by decide) (by decide)).trans ((ur .x20 (by decide)).trans h.x20),
      by rw [zk .x21 (by decide) (by decide), u21, zm _ (by decide), yu],
      (zr _ (by decide)).trans y28, rfl,
      ((h.mid.keep um (by decide)).memEq yu).keep zm (by decide),
      ((h.out.of_memEqOutside (by decide) um (by decide)).memEq yu).of_memEqOutside (by decide) zm (by decide),
      sw (by decide) ((h.d0.keep (by decide) um (by decide)).snoc ud), sw (by decide) (h.d1.keep (by decide) um (by decide)),
      fun i hi => by
        have hi0 : i = 0 := by
          have : PathP.offs (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 0 = 0 := rfl
          rw [this] at hi; omega
        subst hi0
        rw [show strN (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) nds 0 = 0 from rfl]; exact z0.trans (by decide),
      ((h.limbs.keep um (by decide)).of_memEq yu).keep zm (by decide)⟩
  refine ⟨t, _, ?_, ((((((st1.trans st2).trans st3).trans st4).trans st5).trans st6).trans st), hi, zF.trans hf⟩
  dsimp only [b83.res, b85.res, b94.res, b96.res]; omega

end ShrincsGolfCandidate.S2769.Machine.PackP
