import ShrincsGolfCandidate.Match.Machine.TreeLeafBlocks

/-! # Lane T1: entry, leaf hash and exit of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

def lfP2 : List (BitVec 32) := (leafC0.drop 0).take 10
def lfZ2 : List (BitVec 32) := (leafC0.drop 13).take 4
shrincs_block lfP2Sym := symRun {} lfP2 0x1000#64 30
shrincs_block lfZ2Sym := symRun {} lfZ2 0x1000#64 30
def lfN : List (BitVec 32) := (leafC4.drop 8).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 8
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30

section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word}
include hT

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.leaf_in) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hgp : s.getReg .x3 = 0x1000#64)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t k, k ≤ 176 ∧ Steps image s k k t ∧ t.pc = T.ht_leaf + 0x70#64 ∧ RegsPreserved (leafAll ++ [.x23, .x25, .x26]) s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave F s t ∧ Saved (lxL T.lx) F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  -- [yG] the frame (own stores, or the shared save block)
  obtain ⟨t0, n0, hn0, st0, pc0, sp0, rg0, mu0, sv0, sx0⟩ := hT.lpro s F hpc hsp hF8 hFhi
  have r0 : RegsPreserved (leafAll ++ [.x23, .x25, .x26]) s t0 := fun r hr =>
    rg0 r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
  -- register moves and the bounds of the zero loop
  have st1 := symRun_reloc lfP2Sym rfl (piece (off' := 0x2c#64) hT.ht_leaf_s0 0 10 (by decide) rfl) t0 pc0
    (by simp [Result.obligs, lfP2Sym.res, Oblig.all])
  generalize hq : lfP2Sym.res.pc.eval t0 + (T.ht_leaf + 0x2c#64 - 0x1000#64) = q at st1
  have p1 : q = T.ht_leaf + 0x54#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfP2Sym.res, E.eval]))
  have r1' : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] t0 (lfP2Sym.res.st.toState t0 q) :=
    SymState.regsPreserved rfl t0 _
  have r1 : RegsPreserved (leafAll ++ [.x23, .x25, .x26]) s (lfP2Sym.res.st.toState t0 q) := r0.trans r1' (fun _ h => h) (by decide)
  have mq : ∀ a, (lfP2Sym.res.st.toState t0 q).getMem a = t0.getMem a := SymState.memEq_of_nil rfl t0 q
  have m1 : MemEqOutside [(F, F + 104)] s (lfP2Sym.res.st.toState t0 q) := fun a ha => (mq a).trans (mu0 a ha)
  have v1 : (lfP2Sym.res.st.toState t0 q).getReg .x2 = BitVec.ofNat 64 F := (r1' .x2 (by decide)).trans sp0
  have v3 : (lfP2Sym.res.st.toState t0 q).getReg .x3 = 0x1000#64 := (r1' .x3 (by decide)).trans ((rg0 .x3 (by decide) (by decide)).trans hgp)
  have sv1 : Saved leafSave F s (lfP2Sym.res.st.toState t0 q) := fun p hp => (mq _).trans (sv0 p hp)
  have sx1 : Saved (lxL T.lx) F s (lfP2Sym.res.st.toState t0 q) := fun p hp => (mq _).trans (sx0 p hp)
  have k0 : ∀ r, r ≠ .x2 → r ≠ .x29 → t0.getReg r = s.getReg r := rg0
  have t0_gp : t0.getReg .x3 = 0x1000#64 := (k0 .x3 (by decide) (by decide)).trans hgp
  have w1 : (lfP2Sym.res.st.toState t0 q).getReg .x8 = s.getReg .x10 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x9 = s.getReg .x11 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x18 = s.getReg .x12 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x19 = s.getReg .x13 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x20 = s.getReg .x14 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x21 = s.getReg .x15 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x22 = s.getReg .x16 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x24 = 0#64 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨(show _ = t0.getReg .x10 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x11 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x12 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x13 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x14 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x15 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x16 from rfl).trans (k0 _ (by decide) (by decide)), rfl,
      by simp only [SymState.toState_getReg, lfP2Sym.res, RegFile.get, E.eval, BinOp.eval, t0_gp]; rfl,
      by simp only [SymState.toState_getReg, lfP2Sym.res, RegFile.get, E.eval, BinOp.eval, t0_gp]; rfl⟩
  have pc1 : (lfP2Sym.res.st.toState t0 q).pc = T.ht_leaf + 0x54#64 := p1
  have st1' : Steps image t0 10 10 (lfP2Sym.res.st.toState t0 q) := st1
  clear st1 hq
  generalize lfP2Sym.res.st.toState t0 q = t1 at *
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  -- zero loop
  have hz : CodeAt image (T.ht_leaf + 0x54#64) CODE_zeroLoop := piece (off' := 0x54#64) hT.ht_leaf_s0 10 3 (by decide) rfl
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_reloc lfZ2Sym rfl (piece (off' := 0x60#64) hT.ht_leaf_s0 13 4 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligs, lfZ2Sym.res, Oblig.all])
  generalize hq : lfZ2Sym.res.pc.eval t2 + (T.ht_leaf + 0x60#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x5, .x23, .x27] t2 (lfZ2Sym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZ2Sym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x23, .x5] → (lfZ2Sym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  have t2_8 : t2.getReg .x8 = BitVec.ofNat 64 l := (r2 .x8 (by decide)).trans (w8.trans ha0)
  have t2_18 : t2.getReg .x18 = BitVec.ofNat 64 lf := (r2 .x18 (by decide)).trans (w18.trans ha2)
  have w23 : (lfZ2Sym.res.st.toState t2 q3).getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := by
    simp only [SymState.toState_getReg, lfZ2Sym.res, RegFile.get, E.eval, BinOp.eval, t2_8, t2_18]; rfl
  refine ⟨_, n0 + 158, by omega, Steps.of_eq ((st0.trans (st1'.trans st2)).trans st3) (by simp [lfZ2Sym.res] <;> omega) (by simp [lfZ2Sym.res] <;> omega),
    hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZ2Sym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans v3, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), w23, rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide),
    (sx1.keep m2 (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega) (by omega) (by simp only [List.forall_mem_singleton]; omega)
      (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega)).keep (rs := []) (fun a _ => m3 a)
      (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega) (by omega) (by simp) (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega),
    fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

/-- `fold_buf`, then the header of the leaf hash. -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x110#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, Steps image s 16 16 t ∧ t.pc = T.ht_leaf + 0x138#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_reloc lfNSym rfl (piece (off' := 0x110#64) hT.ht_leaf_s4 8 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfNSym.res, Oblig.all])
  have p1 : lfNSym.res.pc.eval s + (T.ht_leaf + 0x110#64 - 0x1000#64) = T.ht_leaf + 0x114#64 := bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)).pc = T.ht_leaf + 0x114#64 := rfl
  generalize lfNSym.res.st.toState s (T.ht_leaf + 0x114#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c5 s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := hT.fold.buf s2 (htL l) p2 ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans h.r3)) (by omega) hL2 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y3 : s3.getReg .x3 = 0x1000#64 := (R3 _ (by decide)).trans h.r3
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y23 : s3.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (R3 _ (by decide)).trans h.r23
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_reloc lfRSym rfl (piece (off' := 0x118#64) hT.ht_leaf_s6 0 8 (by decide) rfl) s3 p3 (by
    simp only [Result.obligs, lfRSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    oblw)
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, by simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, BinOp.eval, y3, ADDR_HOUT]; rfl, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, y23, BitVec.add_zero]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega), if_pos trivial]
    rw [BitVec.or_comm ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) 256#64, ← BitVec.or_assoc, show (40#64 : Word).toNat % 64 = 40 from rfl]
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
