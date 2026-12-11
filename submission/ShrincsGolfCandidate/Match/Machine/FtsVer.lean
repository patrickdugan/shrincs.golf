import ShrincsGolfCandidate.Match.Machine.FtsVerTree

/-! # Lane V1: `bgs_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_bgs_verify) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (gd : GoodDigest) (p : ParsedSig) (hro : RodataAt s) (hsig : SigInMem s p)
    (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hdig : ∀ j, p.hi j < 135) (hnon : p.non 4 < 128) (hsp : StackOK s 144) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    SimRun verifyImage s (ftsVerifyM gd p) 28400 (fun t r c =>
      (t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) ∧ RegsPreserved (.x2 :: allClob) s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] s t) ∧ NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0 ∧ Cost c 28400 600) := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hsub : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) := S2795.Machine.VfCommonHelpers.bv_add_neg_imm (k := 144) (by omega)
  have hn : (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)).toNat = (s.getReg .x2).toNat - 144 := bv_ofNat_toNat_of_lt (by omega)
  let e : FtsVerP.Env gd p := ⟨s, BitVec.ofNat 64 ((s.getReg .x2).toNat - 144), s.getMem (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)), hgp, htp, hro, hsig, hgd, hsl, hdig, hnon, by rw [hn]; omega, by rw [hn]; omega,
    by rw [hn]; omega⟩
  refine SimRun.conseq (FtsVerP.whole (e := e) rfl hpc hsub rfl) (by decide) ?_
  rintro t r c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hc⟩ _
  refine ⟨⟨h1, h2, h3, h4.mono fun a ha rng hr => ?_⟩, h5, h6, h7, h8, h9, hc⟩
  have hs := ha (stk s 144) (by simp)
  simp only [FtsVerP.Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha _ (by simp)
  · exact ha _ (by simp)
  · simp only [stk] at hs
    simp only [e, hn]; omega

end ShrincsGolfCandidate.S2769.Machine
