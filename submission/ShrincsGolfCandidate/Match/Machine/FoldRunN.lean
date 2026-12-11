import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.FoldRun

/-! # `run_fold` of sign and verify, sharing `run_chain`'s setup, hash core and epilogue (PR 809, GumbiiDigital 588a0097);
keygen keeps `CODE_KG_run_fold`, proved in `FoldRun.lean` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Blocks -/

private def rfHead : List (BitVec 32) := CODE_run_fold.take 5
private def rfSel : List (BitVec 32) := (CODE_run_fold.drop 5).take 1
private def rfIni : List (BitVec 32) := (CODE_run_fold.drop 6).take 5
private def rfPair : List (BitVec 32) := (CODE_run_fold.drop 11).take 17
private def rfBeq : List (BitVec 32) := (CODE_run_fold.drop 28).take 1
private def rfSet1 : List (BitVec 32) := (CODE_run_fold.drop 29).take 4
private def rfSet2 : List (BitVec 32) := (CODE_run_fold.drop 34).take 8
private def rfPre : List (BitVec 32) := (CODE_run_fold.drop 42).take 4
private def rfBne : List (BitVec 32) := (CODE_run_fold.drop 47).take 1
private def rfAdd : List (BitVec 32) := (CODE_run_fold.drop 48).take 1
private def rfEnd : List (BitVec 32) := (CODE_run_fold.drop 49).take 2

shrincs_block rfHeadSN := symRun {} rfHead 0x1000#64 8
shrincs_block rfSelSN := symRun {} rfSel 0x1000#64 4
shrincs_block rfIniSN := symRun {} rfIni 0x1000#64 8
shrincs_block rfPairSN := symRun { noAlias := true } rfPair 0x1000#64 20
shrincs_block rfBeqSN := symRun {} rfBeq 0x1000#64 4
shrincs_block rfSet1SN := symRun {} rfSet1 0x1000#64 8
shrincs_block rfSet2SN := symRun {} rfSet2 0x1000#64 14
shrincs_block rfPreSN := symRun {} rfPre 0x1000#64 8
shrincs_block rfBneSN := symRun {} rfBne 0x1000#64 4
shrincs_block rfAddSN := symRun {} rfAdd 0x1000#64 4
shrincs_block rfEndSN := symRun {} rfEnd 0x1000#64 4

private theorem decode_jal_x31_152 : decodeInstruction 0x09800fef#32 = some (.base (.JAL .x31 152#21)) := rfl
private theorem decode_jal_x6_144 : decodeInstruction 0x0900036f#32 = some (.base (.JAL .x6 144#21)) := rfl
private theorem decode_jal_x0_64 : decodeInstruction 0x0400006f#32 = some (.base (.JAL .x0 64#21)) := rfl

private theorem fold_base_al {image : Image} {base : Word} {c : List (BitVec 32)}
    (hcode : CodeAt image base c) (n : Nat) (hn : 4 * n < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * n)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * n) := by
  have h4 := hcode.2.1
  have h0 : (base + BitVec.ofNat 64 (4 * n))[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt hn,
        show (2 : Nat) ^ 64 = 18446744073709551616 from rfl,
        Nat.testBit_zero, decide_eq_false_iff_not]; omega
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not]
  cases i with
  | zero => simp [h0]
  | succ k => simp [show (1#64 : Word)[k + 1]'hi = false by simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_succ]]
private theorem foNat (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-! ### The pair blocks -/

/-- One pair block. -/
private def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

private theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

private theorem hiMask_bit (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

private theorem hiMask_pair (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit es (2 * p)
  have h1 := hiMask_bit es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

private theorem pair_bits {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

private theorem pair_step {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat) (hp : p < 10) (hk : k < 10) (s : MachineState)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 11)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p)) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 → s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, Steps image s 17 17 t ∧ PB t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧ t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧ t.pc = b + BitVec.ofNat 64 (4 * if k = 0 then 28 else 11) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_reloc rfPairSN (by rfl) (show CodeAt image _ rfPair by simpa [rfPair] using CodeAt.sub hc 11 17 (by decide)) s hpc (by
    simp only [Result.obligs, rfPairSN.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7, h28, pairA]
    interval_cases p <;> decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hiMask_pair es p
    have e0 := pair_bits hH
    rw [hb] at e0
    simp only [PB, pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [SymState.toState_getMem, rfPairSN.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfPairSN.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [SymState.toState_getReg, rfPairSN.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairSN.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairSN.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [SymState.toState_getReg, rfPairSN.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [SymState.toState_pc, rfPairSN.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> exact bv_reloc_off b _ _ _ rfl

private theorem pair_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 10) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 11) → s.getReg .x7 = BitVec.ofNat 64 (pairA p) → s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) → s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) → s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, Steps image s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → PB t tree es q) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x38d0)] s t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 28) := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := pair_step hc tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, fun q h1 h2 => by obtain rfl : q = p := by omega
                                      exact hpb, hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst, hpb, hr, hme, g7, g28, g29, g30, hpu⟩ := pair_step hc tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    rw [if_neg (by omega)] at hpu
    have hlow : ∀ i < 2 * M, ∀ d, d = 0x1610 ∨ d = 0x1618 → u.getMem (BitVec.ofNat 64 (d + 16 * i)) = s.getMem (BitVec.ofNat 64 (d + 16 * i)) := fun i hi d hd =>
      hme _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega)
    obtain ⟨t, hst', hpb', hr', hme', hpt⟩ := ih (p + 1) u (by omega) hpu g7 g28 g29 g30 (by rw [hr .x14 (by decide), h14])
      (fun i hi => by rw [hlow i hi _ (Or.inl rfl), hlow i hi _ (Or.inr rfl)]; exact hm i hi)
    refine ⟨t, Steps.of_eq (hst.trans hst') (by ring) (by ring), fun q h1 h2 => ?_, hr.trans hr' (by decide) (by decide), ?_, hpt⟩
    · by_cases h : q = p
      · subst h
        exact hpb.frame fun d hd => hme' _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · exact hpb' q (by omega) h2
    · refine (hme.mono ?_).trans (hme'.mono ?_) <;>
        (intro a ha rng hrng
         have h0 := ha _ (List.mem_singleton.2 rfl)
         rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

/-! ### The steps of an absorbing chain -/

private theorem fold_node (ans : BitVec 256) :
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (rv64_remu (ans.extractLsb' 128 64) 135#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = rv64_remu (ans.extractLsb' 128 64) 135#64 >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

private theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- Header of a step: the stored top bits of the pair, the top bit of the node, and the fixed part. -/
private theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

/-- Registers and pair blocks at the head of the loop, `n` steps before the end. -/
private structure LoopSt (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 135#64
  h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 13832#64
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB s tree es p

/-- Registers that the loop changes. -/
private def lpClob : List Reg := [.x6, .x10, .x13, .x14, .x16, .x28, .x29, .x30, .x31]
/-- Memory that a chain changes. -/
private abbrev foldRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem ix_next {l c st : Nat} (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (h : st + 1 ≤ htW l - 2) :
    (foldIx l c st = 0 → foldIx l c (st + 1) = foldM l - 1) ∧ (foldIx l c st ≠ 0 → foldIx l c (st + 1) = foldIx l c st - 1) := by
  unfold foldIx
  rcases foNat l hl with ⟨hL, hA, h1, h2, -⟩ | ⟨hL, hA, h1, h2, -⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [h2] at h ⊢; rw [h1]; interval_cases c <;> omega)

/-- After `chainCore` returns to word 47: advance pointer and branch to word 42 or 51. -/
private theorem fold_tail {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 47)) (h5 : s.getReg .x5 = 0#64) (h7 : s.getReg .x7 = 1#64 <<< 33) (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0) (h14 : s.getReg .x14 = 135#64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)) (h16 : s.getReg .x16 = BitVec.ofNat 64 n) (h17 : s.getReg .x17 = 13832#64)
    (hnode : NodeRegs s .x28 .x29 .x30 (chainNodeOf ans))
    (hblk : ∀ p < foldM l, PB s tree es p) :
    ∃ t k, k ≤ 4 ∧ Steps image s k k t ∧ LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 51 else 42) ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_reloc rfBneSN (by rfl) (show CodeAt image _ rfBne by simpa [rfBne] using CodeAt.sub hc 47 1 (by decide)) s hpc (by simp [Result.obligs, rfBneSN.res, Oblig.all])
  set u := rfBneSN.res.st.toState s (rfBneSN.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hmid : ∃ v k, k ≤ 1 ∧ Steps image u k k v ∧ v.pc = b + BitVec.ofNat 64 (4 * 49) ∧ RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l c st = 0 then foldM l else foldIx l c st) + 8) := by
    by_cases h0 : foldIx l c st = 0
    · have hupc : u.pc = b + BitVec.ofNat 64 (4 * 48) := by
        simp only [hu, SymState.toState_pc, rfBneSN.res, E.eval, h10, h17, h0, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
      have hst2 := symRun_reloc rfAddSN (by rfl) (show CodeAt image _ rfAdd by simpa [rfAdd] using CodeAt.sub hc 48 1 (by decide)) u hupc (by simp [Result.obligs, rfAddSN.res, Oblig.all])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _, ?_⟩
      · simp only [SymState.toState_pc, rfAddSN.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
      · simp only [SymState.toState_getReg, rfAddSN.res, RegFile.get, E.eval, BinOp.eval, hur .x10 (by decide), hur .x15 (by decide), h10, h15, h0, if_true, ← BitVec.ofNat_add, pairA]
        congr 1; ring
    · refine ⟨u, 0, by omega, Steps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l c st) + 8) ≠ 13832#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (13832#64).toNat = 13832 := rfl
          omega
        simp only [hu, SymState.toState_pc, rfBneSN.res, E.eval, h10, h17, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl
      · rw [hur .x10 (by decide), h10, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_reloc rfEndSN (by rfl) (show CodeAt image _ rfEnd by simpa [rfEnd] using CodeAt.sub hc 49 2 (by decide)) v hvpc (by simp [Result.obligs, rfEndSN.res, Oblig.all])
  set t := rfEndSN.res.st.toState v (rfEndSN.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hall : RegsPreserved [.x10] s t := (hur.trans hvr (by decide) (by decide)).trans htr (fun _ h => h) (fun _ h => h)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 1 + k + 2, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x5 (by decide), h5]
  · rw [hall .x7 (by decide), h7]
  · simp only [ht, SymState.toState_getReg, rfEndSN.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next hl hcA hcL (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 11 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 10 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l c st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hall .x13 (by decide), h13]
  · rw [hall .x14 (by decide), h14]
  · rw [hall .x15 (by decide), h15]
  · rw [hall .x16 (by decide), h16]
  · rw [hall .x17 (by decide), h17]
  · exact ⟨by rw [hall .x28 (by decide)]; exact hnode.1, by rw [hall .x29 (by decide)]; exact hnode.2.1, by rw [hall .x30 (by decide)]; exact hnode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, SymState.toState_pc, rfEndSN.res, E.eval, hvr .x16 (by decide), hur .x16 (by decide), h16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off b _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off b _ _ _ rfl

private theorem fold_step {image : Image} {b rc : Word} (hF : FoldAtN image b rc) (l tree lf c st n : Nat) (x : Node) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 42)) (h : LoopSt s l tree lf c st (n + 1) x es) :
    SimRun image s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) 26 fun t ans k =>
      LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 51 else 42) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k 28 1 := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hp : foldIx l c st < 10 := by omega
  have hst1 := symRun_reloc rfPreSN (by rfl) (show CodeAt image _ rfPre by simpa [rfPre] using CodeAt.sub hF.fold 42 4 (by decide)) s hpc (by
    simp only [Result.obligs, rfPreSN.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, pairA]
    generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide)
  set u := rfPreSN.res.st.toState s (rfPreSN.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 46) := by
    simp only [hu, SymState.toState_pc, rfPreSN.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hf_jal : fetch image u = some (.base (.JAL .x6 144#21)) := by
    rw [CodeAt.fetch_at hF.fold 46 0x0900036f#32 rfl u hupc, decode_jal_x6_144]
  have hstJal := Steps.of_jal hf_jal
  set u2 := (u.setReg .x6 (u.pc + 4#64)).setPC (u.pc + signExtend21 144#21) with hu2
  have hu2pc : u2.pc = rc + BitVec.ofNat 64 (4 * 30) := by
    change u.pc + signExtend21 144#21 = _; rw [hupc, hF.adj, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hu2r : RegsPreserved [.x6, .x31] s u2 := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by intro e; subst e; simp at hr))]
    exact hur r hr
  have hu2m : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hum]
  have hu2_6 : u2.getReg .x6 = b + BitVec.ofNat 64 (4 * 47) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hupc, BitVec.add_assoc]; rfl
  have hu2_31 : u2.getReg .x31 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2]) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hB0 := hB.1; rw [hP] at hB0
    rw [← fold_hdr, ← hB0, ← h.node.2.2, ← h.h13]
    have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
      rw [h10]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
    simp only [hu, SymState.toState_getReg, rfPreSN.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, e8]; rfl
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hcore := SafeSimRun.toSimRun <| chainCore_spec_safe hF.chain u2 hu2pc (BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (Or.inl (by rw [eN]; simp only [pairA, VM_LO]; omega))
    (by rw [hu2r .x5 (by decide), h.h5]) (by rw [hu2r .x7 (by decide), h.h7])
    (by rw [hu2r .x10 (by decide), h10]) (by rw [hu2r .x11 (by decide), h.h11])
    (by rw [hu2r .x12 (by decide), h.h12]) false (by rw [hu2r .x14 (by decide), h.h14]; rfl)
    (fun j => if j = 0 then packHdr0 TAG_CIRCUIT KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2])
      else if j = 1 then BitVec.ofNat 64 tree else nodesPayloadWord [x, P.1, P.2] (j - 2))
    (by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB; rw [hP] at b0 b2 b3 b4 b5
      intro j hj
      rw [← BitVec.ofNat_add]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hu2_31, TAG_CIRCUIT]
      · simp only [if_neg (by decide : (1 : Nat) ≠ 0), if_neg (by decide : (1 : Nat) ≠ 2), if_neg (by decide : (1 : Nat) ≠ 3), if_pos rfl]
        rw [hu2m]; exact b1
      · simp [hu2r .x28 (by decide), h.node.1, nodesPayloadWord]
      · simp [hu2r .x29 (by decide), h.node.2.1, nodesPayloadWord]
      · simp only [if_neg (by decide : (4 : Nat) ≠ 0), if_neg (by decide : (4 : Nat) ≠ 1), if_neg (by decide : (4 : Nat) ≠ 2), if_neg (by decide : (4 : Nat) ≠ 3)]
        rw [hu2m]; exact b2
      · simp only [if_neg (by decide : (5 : Nat) ≠ 0), if_neg (by decide : (5 : Nat) ≠ 1), if_neg (by decide : (5 : Nat) ≠ 2), if_neg (by decide : (5 : Nat) ≠ 3)]
        rw [hu2m]; exact b3
      · simp only [if_neg (by decide : (6 : Nat) ≠ 0), if_neg (by decide : (6 : Nat) ≠ 1), if_neg (by decide : (6 : Nat) ≠ 2), if_neg (by decide : (6 : Nat) ≠ 3)]
        rw [hu2m]; exact b4
      · simp only [if_neg (by decide : (7 : Nat) ≠ 0), if_neg (by decide : (7 : Nat) ≠ 1), if_neg (by decide : (7 : Nat) ≠ 2), if_neg (by decide : (7 : Nat) ≠ 3)]
        rw [hu2m]; exact b5)
  have hbase_al := fold_base_al hF.fold 47 (by decide)
  have hq_eq : mkQuery 1 le_rfl (fun j => if j = 0 then packHdr0 TAG_CIRCUIT KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2])
      else if j = 1 then BitVec.ofNat 64 tree else nodesPayloadWord [x, P.1, P.2] (j - 2)) = wireFold l tree lf c st x P := rfl
  rw [hq_eq] at hcore
  refine ((SimRun.steps_then (hst1.trans hstJal) hcore).then_steps_var (M := 4) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro v ans k ⟨k', ⟨vpc, v13, v14, v16, v28, v29, v30, vReg, vMem, rfl⟩, _, rfl⟩ _
  simp only [Bool.false_eq_true, ↓reduceIte] at v28 v29 v30
  have hvpc' : v.pc = b + BitVec.ofNat 64 (4 * 47) := by rw [vpc, hu2_6, hbase_al]
  have hv13' : v.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    rw [v13, hu2r .x13 (by decide), h.h13]; exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have hv16' : v.getReg .x16 = BitVec.ofNat 64 n := by
    rw [v16, hu2r .x16 (by decide), h.h16]; exact bv_add_neg_one (by omega)
  have h_out : ADDR_HOUT.toNat = 0x1040 ∧ (ADDR_HOUT + 8#64).toNat = 0x1048 ∧ (ADDR_HOUT + 16#64).toNat = 0x1050 ∧ (ADDR_HOUT + 24#64).toNat = 0x1058 := by decide
  have eN16 : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8) + 16#64).toNat = pairA (foldIx l c st) + 24 := by
    rw [BitVec.toNat_add, eN, show (16#64 : Word).toNat = 16 from rfl]; simp only [pairA]; omega
  have eN24 : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8) + 24#64).toNat = pairA (foldIx l c st) + 32 := by
    rw [BitVec.toNat_add, eN, show (24#64 : Word).toNat = 24 from rfl]; simp only [pairA]; omega
  have hv_blk : ∀ q < foldM l, PB v tree es q := fun q hq => (h.blk q hq).frame fun d hd => by
    have ea : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
    rw [vMem _]
    · exact hu2m _
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, eN] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, eN16] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, eN24] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.1] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.2.1] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.2.2.1] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.2.2.2] at htn; simp only [pairA] at htn; omega
  obtain ⟨t, kt, hkt, hst2, hL, hpt, hrt, hmt⟩ := fold_tail hF.fold l tree lf c st n es ans hl hcA hcL hst v hvpc'
    ((vReg .x5 (by decide)).trans ((hu2r .x5 (by decide)).trans h.h5))
    ((vReg .x7 (by decide)).trans ((hu2r .x7 (by decide)).trans h.h7))
    ((vReg .x10 (by decide)).trans ((hu2r .x10 (by decide)).trans h10))
    ((vReg .x11 (by decide)).trans ((hu2r .x11 (by decide)).trans h.h11))
    ((vReg .x12 (by decide)).trans ((hu2r .x12 (by decide)).trans h.h12))
    hv13' v14
    ((vReg .x15 (by decide)).trans ((hu2r .x15 (by decide)).trans h.h15))
    hv16'
    ((vReg .x17 (by decide)).trans ((hu2r .x17 (by decide)).trans h.h17))
    ⟨v28, v29, v30⟩ hv_blk
  refine ⟨kt, kt, t, hkt, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact (hu2r.trans vReg (c := lpClob) (by decide) (by decide)).trans hrt (fun _ h => h) (by decide)
  · have h0 := ha (0x1000, 0x1060) (by simp)
    have h1 := ha (0x3600, 0x38d0) (by simp)
    rw [hmt, vMem a]
    · exact hu2m a
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [eN] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [eN16] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [eN24] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.1] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.2.1] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.2.2.1] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.2.2.2] at htn; omega
  · simp only [Cost, ExecCost.add, rfPreSN.res, wireFold, wireCircuit, mkQuery_blocks, Nat.add_zero, Nat.zero_add]; omega

private theorem fold_loop {image : Image} {b rc : Word} (hF : FoldAtN image b rc) (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 51 else 42) → LoopSt s l tree lf c st n x es →
      SimRun image s (foldChainM l tree lf c es st n x) (26 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB t tree es p) ∧ t.pc = b + BitVec.ofNat 64 (4 * 51) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (28 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SimRun.of_steps_val x (Steps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step hF l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

/-! ### `run_fold` -/

private theorem hdr_toNat (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_chain (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_layer (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem rf_head {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = b)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = b + BitVec.ofNat 64 (4 * if c < foldA l then 52 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_reloc rfHeadSN (by rfl) (show CodeAt image b rfHead by simpa [rfHead] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligs, rfHeadSN.res, Oblig.all])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadSN.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq b _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadSN.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadSN.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadSN.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

/-- To word 28, with the pair blocks in place. -/
private theorem rf_pairs {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (s : MachineState) (l tree c : Nat) (es : List Node) (hl : l < 4) (hcL : c < 32) (hes : es.length = foldA l)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) (h5 : s.getReg .x5 = BitVec.ofNat 64 c) (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (hE : if c = foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k + 44 ≤ foldC l c ∧ Steps image s k k u ∧ u.pc = b + BitVec.ofNat 64 (4 * 28) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRng s u ∧ ∀ p < foldM l, PB u tree es p := by
  have hN := foNat l hl
  have hst := symRun_reloc rfSelSN (by rfl) (show CodeAt image _ rfSel by simpa [rfSel] using CodeAt.sub hc 5 1 (by decide)) s hpc (by simp [Result.obligs, rfSelSN.res, Oblig.all])
  set u := rfSelSN.res.st.toState s (rfSelSN.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : c = foldA l
  · rw [if_pos h] at hE
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, rfSelSN.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc rfIniSN (by rfl) (show CodeAt image _ rfIni by simpa [rfIni] using CodeAt.sub hc 6 5 (by decide)) u hupc (by simp [Result.obligs, rfIniSN.res, Oblig.all])
    set v := rfIniSN.res.st.toState u (rfIniSN.res.pc.eval u + ((b + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := pair_loop hc tree (foldM l) es (by omega) (by omega) (foldM l - 1) 0 v (by omega)
      (by simp only [hv, SymState.toState_pc, rfIniSN.res, E.eval]; exact bv_reloc_off b _ _ _ rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniSN.res, RegFile.get, E.eval]; rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniSN.res, RegFile.get, E.eval])
      (by simp only [hv, SymState.toState_getReg, rfIniSN.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, SymState.toState_getReg, rfIniSN.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 5 + 17 * (foldM l - 1 + 1), by rw [foldC, if_pos h]; omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x3600, 0x38d0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, by rw [foldC, if_neg h], hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => PB.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, SymState.toState_pc, rfSelSN.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl

private theorem rfSet_ptr (l c st : Nat) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st ≤ htW l - 2) :
    (rv64_remu ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) (BitVec.ofNat 64 (l % 2) + 9#64) * 72#64 + 13832#64 : Word) =
      BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
  have hN := foNat l hl
  have hc22 : c < 22 := by omega
  have e1 : ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 : Word) = BitVec.ofNat 64 (3 * c + 34) := by
    clear * - hc22; interval_cases c <;> decide
  have e2 : (BitVec.ofNat 64 (l % 2) + 9#64 : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have e3 : rv64_remu (BitVec.ofNat 64 (3 * c + 34 - st)) (BitVec.ofNat 64 (foldM l)) = BitVec.ofNat 64 (foldIx l c st) := by
    have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
      clear * - hl; interval_cases l <;> decide
    have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    unfold foldIx
    rcases hN with ⟨hL, hA, hM, hW, _⟩ | ⟨hL, hA, hM, hW, _⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [hW] at hst ⊢; rw [hM]; interval_cases c <;> omega)
  rw [e1, e2, bv_ofNat_sub (by omega) (by omega), e3, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, show (13832#64 : Word) = BitVec.ofNat 64 13832 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; unfold pairA; ring

theorem runFoldHigh_ofN {image : Image} {b rc : Word} (hF : FoldAtN image b rc) : RunFoldHigh image b := by
  intro s l tree lf c st n x es hpc hgp hl hcA hcL hst hes ha hE
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head hF.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  obtain ⟨v, k, hk, hst2, hvpc, hvr, hvm, hvb⟩ := rf_pairs hF.fold u l tree c es hl (by omega) hes hupc u5 u6 u7 (by rw [hur .x14 (by decide), ha.tree]) (by
    split_ifs at hE ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hE.mem i hi, by rw [hur .x24 (by decide)]; exact hE.hi⟩
    · exact fun p hp => PB.frame (hE p hp) fun d _ => hum _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v := hur.trans hvr (by decide) (by decide)
  have hmv : MemEqOutside foldRng s v := fun a ha => by rw [hvm a ha, hum]
  have v5 : v.getReg .x5 = BitVec.ofNat 64 c := by rw [hvr .x5 (by decide), u5]
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hvr .x6 (by decide), u6]
  have hst3 := symRun_reloc rfBeqSN (by rfl) (show CodeAt image _ rfBeq by simpa [rfBeq] using CodeAt.sub hF.fold 28 1 (by decide)) v hvpc (by simp [Result.obligs, rfBeqSN.res, Oblig.all])
  set w := rfBeqSN.res.st.toState v (rfBeqSN.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hw
  have hwr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s w := hsv.trans hwr (fun _ h => h) (by decide)
  have hmw : MemEqOutside foldRng s w := fun a ha => by rw [hwm, hmv a ha]
  by_cases h0 : n = 0
  · subst h0
    have hwpc : w.pc = rc + BitVec.ofNat 64 (4 * 18) := by
      simp only [hw, SymState.toState_pc, rfBeqSN.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_self_eq_true, ↓reduceIte]
      rw [hF.adj, BitVec.add_assoc]; exact bv_reloc_off b _ _ _ rfl
    refine (SimRun.of_steps_val x (((hst1.trans hst2).trans hst3).trans (Steps.of_ret hF.chain 18 rfl w hwpc))).conseq (by simp only [rfBeqSN.res]; omega) ?_
    rintro t y k' ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [MachineState.getMem_setPC, hwm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC, hsw .x10 (by decide)]; exact ha.node.1
    · rw [MachineState.getReg_setPC, hsw .x11 (by decide)]; exact ha.node.2.1
    · rw [MachineState.getReg_setPC, hsw .x12 (by decide)]; exact ha.node.2.2
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hsw.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hmw a ha
    · simp only [Cost, rfBeqSN.res]; omega
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 29) := by
      simp only [hw, SymState.toState_pc, rfBeqSN.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_iff_eq, if_neg hne]; exact bv_reloc_off b _ _ _ rfl
    have hst4a := symRun_reloc rfSet1SN (by rfl) (show CodeAt image _ rfSet1 by simpa [rfSet1] using CodeAt.sub hF.fold 29 4 (by decide)) w hwpc (by simp [Result.obligs, rfSet1SN.res, Oblig.all])
    set z1 := rfSet1SN.res.st.toState w (rfSet1SN.res.pc.eval w + ((b + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hz1
    have hz1pc : z1.pc = b + BitVec.ofNat 64 (4 * 33) := by
      simp only [hz1, SymState.toState_pc, rfSet1SN.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hz1r : RegsPreserved [.x17] w z1 := SymState.regsPreserved rfl w _
    have hz1m : ∀ a, z1.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := by rw [hwr .x5 (by decide), v5]
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hz1_17 : z1.getReg .x17 = ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) := by
      simp only [hz1, SymState.toState_getReg, rfSet1SN.res, RegFile.get, E.eval, BinOp.eval, w5, w15]; rfl
    have hf_jal : fetch image z1 = some (.base (.JAL .x31 152#21)) := by
      rw [CodeAt.fetch_at hF.fold 33 0x09800fef#32 rfl z1 hz1pc, decode_jal_x31_152]
    have hst4b := Steps.of_jal hf_jal
    set z2 := (z1.setReg .x31 (z1.pc + 4#64)).setPC (z1.pc + signExtend21 152#21) with hz2
    have hz2pc : z2.pc = rc + BitVec.ofNat 64 (4 * 19) := by
      change z1.pc + signExtend21 152#21 = _; rw [hz1pc, hF.adj, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hz2r : RegsPreserved [.x17, .x31] w z2 := fun r hr => by
      rw [hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by intro e; subst e; simp at hr))]
      exact hz1r r (by simp_all)
    have hz2m : ∀ a, z2.getMem a = w.getMem a := fun a => by
      rw [hz2, MachineState.getMem_setPC, MachineState.getMem_setReg, hz1m]
    have hz2_31 : z2.getReg .x31 = b + BitVec.ofNat 64 (4 * 34) := by
      rw [hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hz1pc, BitVec.add_assoc]; rfl
    obtain ⟨z3, hst4c, hz3pc, hz3_5, hz3_7, hz3_11, hz3_12, hz3_13, hz3_14, hz3_28, hz3_29, hz3_30, hz3r, hz3m⟩ :=
      rcSetup_spec_safe hF.chain z2 hz2pc ((hz2r .x3 (by decide)).trans ((hsw .x3 (by decide)).trans hgp))
        KIND_F_HT l lf c st (by omega) ((hz2r .x13 (by decide)).trans ((hsw .x13 (by decide)).trans ha.hdr))
        ((hz2r .x15 (by decide)).trans w15)
    replace hst4c := hst4c.toSteps
    have hz3pc' : z3.pc = b + BitVec.ofNat 64 (4 * 34) := by
      rw [hz3pc, hz2_31, fold_base_al hF.fold 34 (by decide)]
    have hst4d := symRun_reloc rfSet2SN (by rfl) (show CodeAt image _ rfSet2 by simpa [rfSet2] using CodeAt.sub hF.fold 34 8 (by decide)) z3 hz3pc' (by simp [Result.obligs, rfSet2SN.res, Oblig.all])
    set z := rfSet2SN.res.st.toState z3 (rfSet2SN.res.pc.eval z3 + ((b + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hz
    have hz_r : RegsPreserved [.x10, .x15, .x17, .x31] z3 z := SymState.regsPreserved rfl z3 _
    have hz_m : ∀ a, z.getMem a = w.getMem a := fun a => (SymState.memEq_of_nil rfl z3 _ a).trans ((hz3m a).trans (hz2m a))
    have hzr : RegsPreserved leafClob w z :=
      ((hz2r.trans hz3r (c := leafClob) (by decide) (by decide)).trans hz_r (fun _ h => h) (by decide))
    have hz3_6 : z3.getReg .x6 = BitVec.ofNat 64 (l % 2) := (hz3r .x6 (by decide)).trans ((hz2r .x6 (by decide)).trans w6)
    have hz3_17 : z3.getReg .x17 = ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) := by
      rw [hz3r .x17 (by decide), hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hz1_17]
    have hL : LoopSt z l tree lf c st n x es := by
      refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [hz_m, hwm]⟩
      · exact (hz_r .x5 (by decide)).trans hz3_5
      · exact (hz_r .x7 (by decide)).trans hz3_7
      · simp only [hz, SymState.toState_getReg, rfSet2SN.res, RegFile.get, E.eval, BinOp.eval, hz3_6, hz3_17]
        exact rfSet_ptr l c st hl hcA hcL (by omega)
      · exact (hz_r .x11 (by decide)).trans hz3_11
      · exact (hz_r .x12 (by decide)).trans hz3_12
      · exact (hz_r .x13 (by decide)).trans hz3_13
      · exact (hz_r .x14 (by decide)).trans hz3_14
      · simp only [hz, SymState.toState_getReg, rfSet2SN.res, RegFile.get, E.eval, BinOp.eval, hz3_6]
        clear * - hl; interval_cases l <;> decide
      · exact (hz_r .x16 (by decide)).trans ((hz3r .x16 (by decide)).trans ((hz2r .x16 (by decide)).trans ((hsw .x16 (by decide)).trans ha.n)))
      · simp only [hz, SymState.toState_getReg, rfSet2SN.res, RegFile.get, E.eval, BinOp.eval]
      · exact (hz_r .x28 (by decide)).trans (hz3_28.trans ((hz2r .x10 (by decide)).trans ((hsw .x10 (by decide)).trans ha.node.1)))
      · exact (hz_r .x29 (by decide)).trans (hz3_29.trans ((hz2r .x11 (by decide)).trans ((hsw .x11 (by decide)).trans ha.node.2.1)))
      · exact (hz_r .x30 (by decide)).trans (hz3_30.trans ((hz2r .x12 (by decide)).trans ((hsw .x12 (by decide)).trans ha.node.2.2)))
    have hrun := fold_loop hF l tree lf c es hl hcA hcL n st x z hst (by
      rw [if_neg h0]; simp only [hz, SymState.toState_pc, rfSet2SN.res, E.eval]; exact bv_reloc_off b _ _ _ rfl) hL
    have hst4 := ((hst4a.trans hst4b).trans hst4c).trans hst4d
    refine ((SimRun.steps_then (((hst1.trans hst2).trans hst3).trans hst4) hrun).then_steps_var (M := 5) (Q := fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 28 * n) n) ?_).conseq
      (by simp only [rfBeqSN.res, rfSet1SN.res, rfSet2SN.res]; omega) fun t a k hp _ => hp
    rintro t y _ ⟨k', ⟨tn, tb, tpc, tr, tm, tk⟩, -, rfl⟩ -
    have hf_j : fetch image t = some (.base (.JAL .x0 64#21)) := by
      rw [CodeAt.fetch_at hF.fold 51 0x0400006f#32 rfl t tpc, decode_jal_x0_64]
    have hst5a := Steps.of_jal hf_j
    set f0 := (t.setReg .x0 (t.pc + 4#64)).setPC (t.pc + signExtend21 64#21) with hf0
    have hf0pc : f0.pc = rc + BitVec.ofNat 64 (4 * 15) := by
      change t.pc + signExtend21 64#21 = _; rw [tpc, hF.adj, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hf0r : ∀ r, f0.getReg r = t.getReg r := fun r => by
      rw [hf0, MachineState.getReg_setPC]; simp [MachineState.setReg]
    have hf0m : ∀ a, f0.getMem a = t.getMem a := fun a => by
      rw [hf0, MachineState.getMem_setPC, MachineState.getMem_setReg]
    obtain ⟨f, hst5b, hfpc, hf10, hf11, hf12, hfr, hfm⟩ := rcFin_spec_safe hF.chain f0 hf0pc
    replace hst5b := hst5b.toSteps
    have hall : RegsPreserved leafClob s f :=
      (((hsw.trans hzr (c := leafClob) (by decide) (fun _ h => h)).trans tr (c := leafClob) (fun _ h => h) (by decide)).trans
        (fun r _ => hf0r r) (fun _ h => h) (fun _ h => h)).trans hfr (fun _ h => h) (by decide)
    refine ⟨5, 5, f, le_rfl, hst5a.trans hst5b, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (tb p hp) fun d _ => by rw [hfm, hf0m], ⟨?_, hall, fun a ha => ?_⟩, ?_⟩
    · rw [hf10, hf0r]; exact tn.1
    · rw [hf11, hf0r]; exact tn.2.1
    · rw [hf12, hf0r]; exact tn.2.2
    · rw [hfpc, hf0r, tr .x1 (by decide), hzr .x1 (by decide), hsw .x1 (by decide)]
    · rw [hfm, hf0m, tm a ha, hz_m, hmw a ha]
    · simp only [Cost, ExecCost.add, rfBeqSN.res, rfSet1SN.res, rfSet2SN.res, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

/-- An ordinary chain. -/
theorem runFoldLow_ofN {image : Image} {b rc : Word} (h : FoldAtN image b rc) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hgp hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head h.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA] at hupc
  have hupc' : u.pc = rc := by rw [hupc, h.adj]
  have hrun := runChain_spec h.chain u hupc' (by rw [hur .x3 (by decide), hgp]) KIND_F_HT l lf c tree st n false x hst
    (by rw [hur .x10 (by decide)]; exact ha.node.1) (by rw [hur .x11 (by decide)]; exact ha.node.2.1)
    (by rw [hur .x12 (by decide)]; exact ha.node.2.2) (by rw [hur .x13 (by decide), ha.hdr]) (by rw [hur .x14 (by decide), ha.tree]) (by rw [hur .x15 (by decide), ha.st])
    (by rw [hur .x16 (by decide), ha.n]) (by rw [hur .x17 (by decide), ha.z]; rfl)
  rw [chainIdeal_eq_htChainM] at hrun
  refine (SimRun.steps_then hst1 hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨tpc, t0, t1, t2, tr, tm, -, tcy, tb, -⟩, -, rfl⟩ -
  refine ⟨⟨t0, t1, t2⟩, ⟨by rw [tpc, hur .x1 (by decide)], hur.trans tr (by decide) (by decide), fun a ha => by rw [tm a ha, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, tb, Nat.zero_add]
  have e : (23 + ORACLE_QUERY_RISCV_CYCLES) * n = 23 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at tcy
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

end ShrincsGolfCandidate.S2769.Machine
