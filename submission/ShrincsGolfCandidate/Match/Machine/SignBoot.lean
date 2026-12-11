import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode := CODE_sg_start.take 1
private def mtPrepCode := (CODE_SG_mt_boot.drop 86).take 4
private def endCode := (CODE_SG_mt_boot.drop 159).take 3

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgMtPrep := symRun {} mtPrepCode 0x36c4#64 6
shrincs_block sgEnd := symRun {} endCode 0x37e8#64 5

private theorem codeAt_mtPrep : CodeAt signImage 0x36c4#64 mtPrepCode :=
  CodeAt.sub codeAt_SG_sg_mt_boot 86 4 (by decide)

private theorem codeAt_mt : CodeAt signImage 0x36d4#64 MtExpand.bodyWords := by
  have h := CodeAt.sub codeAt_SG_sg_mt_boot 90 33 (by decide)
  have e : (CODE_SG_mt_boot.drop 90).take 33 = MtExpand.bodyWords := by decide +kernel
  rwa [e] at h

private theorem codeAt_ro : CodeAt signImage 0x3758#64 Rodec.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_mt_boot 123 20 (by decide)
  have e : (CODE_SG_mt_boot.drop 123).take 20 = Rodec.rodecCode := by decide +kernel
  rwa [e] at h

private theorem codeAt_lz : CodeAt signImage 0x37a8#64 NibbleTail.vfWords := by
  have h := CodeAt.sub codeAt_SG_sg_mt_boot 143 16 (by decide)
  have e : (CODE_SG_mt_boot.drop 143).take 16 = NibbleTail.vfWords := by decide +kernel
  rwa [e] at h

private theorem sg_mt_slice : ∀ i < 138, sgData.getD (138 + i) 0#8 = mtPacked.getD i 0#8 := by
  have h1 : msParams.length = 138 := by decide +kernel
  have h2 : mtPacked.length = 138 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 138 + i), h1,
    show 138 + i - 138 = i by omega, List.getElem?_append_left (by omega : i < mtPacked.length)]

private theorem sg_vf_slice : ∀ i < 412, sgData.getD (276 + i) 0#8 = vfData.getD i 0#8 := by
  have h1 : msParams.length = 138 := by decide +kernel
  have h2 : mtPacked.length = 138 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 276 + i), h1,
    show 276 + i - 138 = 138 + i by omega, List.getElem?_append_right (by omega : mtPacked.length ≤ 138 + i), h2,
    show 138 + i - 138 = i by omega]

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd50#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 20000 ∧ cyc ≤ 20000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  have stE := symRun_sound sgEntry (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hpc trivial
  let u := sgEntry.res.toState s
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a27, aMs, aMem⟩ :=
    SgGen.generate u rfl hsp hs0 (hleb.of_getMem_eq fun _ _ => rfl) hzero
  have stMP := symRun_sound sgMtPrep codeAt_mtPrep a pa trivial
  let p := sgMtPrep.res.toState a
  have p2 : p.getReg .x2 = BitVec.ofNat 64 0xfffdda := by
    have : p.getReg .x2 = a.getReg .x2 := rfl
    rw [this, a2]
  have p6 : p.getReg .x6 = 0xffe4f0#64 := by
    change a.getReg .x27 + 0xfffffffffffffd00#64 = 0xffe4f0#64
    rw [a27]; decide
  have p27 : p.getReg .x27 = 0xffe7f0#64 := a27
  have pSrc : ∀ i < 138, p.getByte (BitVec.ofNat 64 (0xfffdda + i)) = mtPacked.getD i 0#8 := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffdda + i)) = s.getByte (BitVec.ofNat 64 (0xfffdda + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffdda + i)) = s.getByte (BitVec.ofNat 64 (0xfffdda + i))
      unfold MachineState.getByte
      rw [aMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffdda + i) (by omega)]; omega))]
      rfl
    rw [hkeep, show 0xfffdda + i = 0xfffd50 + (138 + i) by omega, hleb (138 + i) (by omega), sg_mt_slice i hi]
  obtain ⟨g, stG, pg, g2, g6, g4, gR0, gR1, gR14, gMt, gMem, gRegs⟩ :=
    MtExpand.run_body codeAt_mt 0xfffdda (by decide) (by decide) p rfl p2 p6 rfl rfl rfl pSrc
  have gVf : ∀ i < 412, g.getByte (BitVec.ofNat 64 (0xfffe64 + i)) = vfData.getD i 0#8 := by
    intro i hi
    have hkeep : g.getByte (BitVec.ofNat 64 (0xfffe64 + i)) = s.getByte (BitVec.ofNat 64 (0xfffe64 + i)) := by
      unfold MachineState.getByte
      have hhi : 0xfffa70 ≤ (alignToDword (BitVec.ofNat 64 (0xfffe64 + i))).toNat := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffe64 + i) (by omega)]; omega
      have hpa : ∀ w, p.getMem w = a.getMem w := fun _ => rfl
      have hus : ∀ w, u.getMem w = s.getMem w := fun _ => rfl
      rw [gMem _ (.inr (.inr hhi)), hpa, aMem _ (.inr (by omega)), hus]
    rw [hkeep, show 0xfffe64 + i = 0xfffd50 + (276 + i) by omega, hleb (276 + i) (by omega), sg_vf_slice i hi]
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ :=
    Rodec.rd_run codeAt_ro 0xfffe64 (by decide) (by decide) g (pg.trans (by decide)) g2 g6 g4 (fun i hi => gVf i (by omega))
  have rSrc : ∀ i < 124, r.getByte (BitVec.ofNat 64 (0xffff84 + i)) = NibbleTail.lzData i := by
    intro i hi
    have hkeep : r.getByte (BitVec.ofNat 64 (0xffff84 + i)) = g.getByte (BitVec.ofNat 64 (0xffff84 + i)) := by
      unfold MachineState.getByte
      rw [rMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xffff84 + i) (by omega)]; omega))]
    rw [hkeep, show 0xffff84 + i = 0xfffe64 + (288 + i) by omega, gVf (288 + i) (by omega)]; rfl
  have rPre : ∀ m < 824, r.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = NibbleTail.roByte m := by
    intro m hm
    have hdw := rRo (m / 8) (by omega)
    unfold MachineState.getByte NibbleTail.roByte
    have hal : alignToDword (BitVec.ofNat 64 (0xfffa70 + m)) = BitVec.ofNat 64 (0xfffa70 + 8 * (m / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbo : byteOffset (BitVec.ofNat 64 (0xfffa70 + m)) = m % 8 := by
      unfold byteOffset; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hal, hbo, hdw]
  have r4 : r.getReg .x4 = 0x1000000#64 := (rRegs .x4 (by decide)).trans g4
  obtain ⟨w, stW, pw, wRegs, wRo, wMem⟩ :=
    NibbleTail.run_vf codeAt_lz 0xffff84 (by decide) (by decide) r (pr.trans (by decide)) r2 r6 r4 rSrc rPre
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_sg_mt_boot 159 3 (by decide)) w (pw.trans (by decide)) trivial
  let t := sgEnd.res.toState w
  have w27 : w.getReg .x27 = 0xffe7f0#64 :=
    (wRegs .x27 (by decide)).trans ((rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans p27))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change w.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [w27]; decide
  have t4 : t.getReg .x4 = 0x1000000#64 := (wRegs .x4 (by decide)).trans r4
  have memFinal (x : Word) (hx : x.toNat < 0xfffda8) : t.getMem x = r.getMem x := wMem x hx
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (memFinal x (by omega)).trans (rMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgMtPrep.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgMtPrep.res, sgEnd.res]; omega,
    (((((stE.trans stA).trans stMP).trans stG).trans stR).trans stW).trans stFinal,
    rfl, t2, rfl, t4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe7f0 + 8 * i)).toNat = 0xffe7f0 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [memMid _ (by omega), gMem _ (.inr (.inl (by omega)))]
    exact aMs i hi
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR0 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR1 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR14 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gMt i hi)
  · intro i hi; exact wRo i hi
  · intro x hx
    have h0 : RO_R0 = 0xffe4f0 := rfl
    rw [memMid x (by omega), gMem x (.inl (by omega))]
    exact aMem x (.inl (by omega))

end ShrincsGolfCandidate.S2769.Machine.SignBoot
