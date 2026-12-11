import ShrincsGolfCandidate.Match.Machine.HtSignSib
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # round 0 of `ht_sign` (2,760): the message call of the accepted pair once more, words 130 to 151 and 202 to 206 -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block c1 := symRun {} (hsC 110 9) (hsP 110) 60
shrincs_block c2 := symRun {} (hsC 129 2) (hsP 129) 60
shrincs_block b9 := symRun {} (hsC 137 3) (hsP 137) 60

/-- Words 110 to 124 (via `hdr_go`): the input of the message call of layer 0, counter 0, and `hash64_go`. -/
theorem c1_run {s : MachineState} {tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 110) (hgp : s.getReg .x3 = 0x1000#64) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg)
    (ka : InMerkle msg.1) (kb : InMerkle msg.2) :
    ∃ t, Steps signImage s 18 18 t ∧ t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧ t.getReg .x1 = hsP 129 ∧
      (∀ j < 8, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tree else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0) ∧
      RegsPreserved [.x1, .x6, .x7, .x29, .x30] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have ew : TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49 = 4 + 0 * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have s1 : Steps signImage s 9 9 (c1.res.toState s) := hs_steps 110 9 c1 (by decide) s hpc (by
    ev [c1.res, hgp, h2]
    exact ⟨by decide, by decide, by decide, by decide, accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  have p1 : (c1.res.toState s).pc = SG_PC_hs_again + 44#64 := by simp only [Result.toState_pc, c1.res, E.eval]; decide
  have u1 : (c1.res.toState s).getReg .x1 = hsP 129 := by simp only [Result.toState_getReg, RegFile.get, c1.res, E.eval]; decide
  have r1 : RegsPreserved [.x1, .x6, .x7, .x29, .x30] s (c1.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1010, 0x1030)] s (c1.res.toState s) := memOne (by decide) fun x hx => by
    have k : ∀ n : Nat, 0x1010 ≤ n → n < 0x1030 → x ≠ BitVec.ofNat 64 n := hx
    ev [c1.res, hgp, h2]; simp [k]
  have w2 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 2)) = nodeLo0 msg.1 := by ev [c1.res, hgp, h2, hm.a0, ADDR_HBUF]; simp
  have w3 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 3)) = nodeLo1 msg.1 := by ev [c1.res, hgp, h2, hm.a1, ADDR_HBUF]; simp
  have w4 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 4)) = nodeLo0 msg.2 := by ev [c1.res, hgp, h2, hm.b0, ADDR_HBUF]; simp
  have w5 : (c1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 5)) = nodeLo1 msg.2 := by ev [c1.res, hgp, h2, hm.b1, ADDR_HBUF]; simp
  obtain ⟨t, s2, p2, o0, o1, o6, o7, r2, m2⟩ := hdrGo_run p1 ((r1 .x3 (by decide)).trans hgp) (by decide) hlf
    ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21) ((r1 _ (by decide)).trans h22)
  refine ⟨t, s1.trans s2, p2, (r2 _ (by decide)).trans u1, fun j hj => ?_, r1.trans r2 (fun _ h => h) (by decide), fun x hx => ?_⟩
  · rw [ew]
    interval_cases j
    · exact o0
    · exact o1
    · rw [m2 _ (by rng; decide)]; exact w2
    · rw [m2 _ (by rng; decide)]; exact w3
    · rw [m2 _ (by rng; decide)]; exact w4
    · rw [m2 _ (by rng; decide)]; exact w5
    · exact o6
    · exact o7
  · rngat hx; rw [m2 x (by rng; omega), m1 x (by rng; omega)]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 137) (hgp : s.getReg .x3 = 0x1000#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = hsP 140 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  refine ⟨_, hs_steps 137 3 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, hgp, h20, sh3, e4, Nat.zero_mul, Nat.zero_add]
  · exact accN0 (by decide) (by decide)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

/-- **Round 0**: the call, then the counter 0 to `ADDR_CTRS`. -/
theorem ag0_spec : Ag0Spec := by
  intro s gd msg F up ds hF hpc hgp hfm ka kb sb hwd hlt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have hlf := leaf_lt gd.pos (l := 0) (by decide)
  obtain ⟨u, s1, p1, u1, hw, r1, m1⟩ := c1_run hpc hgp hlf hf8 (by omega) sb.lr.x2 sb.lr.x20 sb.lr.x21 sb.lr.x22 hfm ka kb
  have hh := S2769.Machine.hash64Go_spec codeAt_SG_hash_merge_m u p1 ((r1 .x3 (by decide)).trans hgp) _ hw
  have hq : mkQuery 1 le_rfl (fun j => if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (0 % 16) * 2 ^ 8 + (gd.pos.leafAt 0 % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit msg.1 * 2 ^ 48 + nodeHiBit msg.2 * 2 ^ 49)
    else if j = 1 then BitVec.ofNat 64 (htTree 0 gd.pos.nat) else if j = 2 then nodeLo0 msg.1 else if j = 3 then nodeLo1 msg.1 else if j = 4 then nodeLo0 msg.2 else if j = 5 then nodeLo1 msg.2 else 0) =
    wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 msg.1 msg.2 := rfl
  rw [hq] at hh
  have q := hh.map fun _ => ()
  rw [map_eq_bind_pure_comp] at q
  unfold againS0
  refine srun (m := 12) s1 ?_ (by omega)
  refine (q.then_steps_var (M := 5) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro z _ _ ⟨ans, ⟨hzp, -, -, -, -, -, -, -, -, hzr, hwo, rfl⟩, rfl⟩ _
  rw [u1, ret_hsP (by decide)] at hzp
  have s2 : Steps signImage z 2 2 (c2.res.toState z) := hs_steps 129 2 c2 (by decide) z hzp (by simp [Result.obligs, c2.res, Oblig.all])
  have p2 : (c2.res.toState z).pc = hsP 137 := by simp only [Result.toState_pc, c2.res, E.eval]; decide
  have v18 : (c2.res.toState z).getReg .x18 = 0#64 := rfl
  have r2 : RegsPreserved [.x18] z (c2.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ x, (c2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  generalize c2.res.toState z = w at *
  have R1 : RegsPreserved pClob s w := (r1.trans hzr (c := pClob) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)
  obtain ⟨t, s3, p3, c3, r3, m3⟩ := b9_run p2 ((R1 .x3 (by decide)).trans hgp) (sb.lr.keep R1).x20
  have R : RegsPreserved pClob s t := R1.trans r3 (fun _ h => h) (by decide)
  have M : MemEqOutside ag0R s t := fun x hx => by
    unfold ag0R at hx; rngat hx
    rw [m3 x (by rng; omega), m2, hwo x (by rng; omega), m1 x (by rng; omega)]
  refine ⟨5, 5, t, by omega, s2.trans s3, p3, sb.lr.keep R, ⟨?_, ?_, hlt⟩, R.mono (by decide), M, ?_⟩
  · rw [ctr_addr, show 0x1070 + 8 * 0 = 0x1070 from rfl, c3, v18]
  · exact wdigs_frame M hwd (by decide) (by unfold ag0R; rng; omega)
  · simp only [Cost, ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.HtS
