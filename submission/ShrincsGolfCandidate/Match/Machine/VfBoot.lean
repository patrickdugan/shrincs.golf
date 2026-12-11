import ShrincsGolfCandidate.Match.Machine.Rodec
import ShrincsGolfCandidate.Match.Machine.MtExpand

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private theorem vf_mt : CodeAt verifyImage 0x2058#64 MtExpand.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1046).take 38 = MtExpand.words := by decide +kernel
  exact h ▸ List.take_prefix 38 (verifyImage.code.drop 1046)

private abbrev vf_main : BitVec 64 := 0x20f0#64
private theorem codeAt_main : CodeAt verifyImage vf_main rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1084).take 20 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 20 (verifyImage.code.drop 1084)

private abbrev vf_lz : BitVec 64 := 0x2140#64
private theorem codeAt_lz : CodeAt verifyImage vf_lz NibbleTail.vfWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1104).take 16 = NibbleTail.vfWords := by decide +kernel
  exact h ▸ List.take_prefix 16 (verifyImage.code.drop 1104)

private def exitCode : List (BitVec 32) := [0x00ffe137#32, 0x4f010113#32, 0x000011b7#32, 0xd1cff06f#32]
private abbrev vf_exit : BitVec 64 := 0x2180#64
private theorem codeAt_exit : CodeAt verifyImage vf_exit exitCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1120).take 4 = exitCode := by decide +kernel
  exact h ▸ List.take_prefix 4 (verifyImage.code.drop 1120)

shrincs_block vfExit := symRun {} exitCode vf_exit 6

theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffdd0#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 14935 14935 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31] s t := by
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 4184#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x058010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 4184#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨z, hz, zpc, zsp, z6, z4, hleb, zr0, zr1, zr14, zmt, zm, zr⟩ := MtExpand.run vf_mt s1
    (by change s.pc + _ = _; rw [hpc]; decide) (by rw [hs1r .x2 (by decide), hsp])
    (hin.of_getMem_eq fun a _ => hs1m a)
  obtain ⟨s2, h2, s2pc, s2sp, s2dst, mainWords, mainMem, mainRegs⟩ :=
    rd_run codeAt_main 0xfffe5a (by decide) (by decide) z (zpc.trans (by decide)) zsp z6 z4
      (fun i hi => hleb i (by omega))
  have htail_src : ∀ j < 124, s2.getByte (BitVec.ofNat 64 (0xffff7a + j)) = NibbleTail.lzData j := by
    intro j hj
    have hkeep : s2.getByte (BitVec.ofNat 64 (0xffff7a + j)) = z.getByte (BitVec.ofNat 64 (0xffff7a + j)) := by
      unfold MachineState.getByte
      rw [mainMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    rw [hkeep, show 0xffff7a + j = 0xfffe5a + (288 + j) by omega, hleb (288 + j) (by omega)]; rfl
  have hpre : ∀ m < 824, s2.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = NibbleTail.roByte m := by
    intro m hm
    have hdw := mainWords (m / 8) (by omega)
    unfold MachineState.getByte NibbleTail.roByte
    have hal : alignToDword (BitVec.ofNat 64 (0xfffa70 + m)) = BitVec.ofNat 64 (0xfffa70 + 8 * (m / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbo : byteOffset (BitVec.ofNat 64 (0xfffa70 + m)) = m % 8 := by
      unfold byteOffset; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hal, hbo, hdw]
  have hs2x4 : s2.getReg .x4 = 0x1000000#64 := (mainRegs .x4 (by decide)).trans z4
  obtain ⟨u, hrun, up, ur, uRo, um⟩ := NibbleTail.run_vf codeAt_lz 0xffff7a (by decide) (by decide) s2
    (s2pc.trans (by decide)) s2sp s2dst hs2x4 htail_src hpre
  have hx := symRun_sound vfExit codeAt_exit u (up.trans (by decide)) trivial
  set t := vfExit.res.toState u
  have tr : RegsPreserved [.x2, .x3] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun a => rfl
  have tm0 : ∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s2.getMem a :=
    fun a ha => (tm a).trans (um a ha)
  let clobbered : List Reg := [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31]
  have r2 : RegsPreserved clobbered s s2 := by
    have r1 : RegsPreserved clobbered s z := hs1r.trans zr (by decide) (by decide)
    exact r1.trans mainRegs (fun _ h => h) (by decide)
  have ru : RegsPreserved clobbered s u := r2.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((h1.trans hz).trans h2).trans hrun).trans hx) rfl rfl, rfl,
    ?_, rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, clob⟩
  · have hs : s1.getReg .x1 = 0x1004#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), mainRegs .x1 (by decide), zr .x1 (by decide), hs]
  · rw [tr .x4 (by decide), ur .x4 (by decide), hs2x4]
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe4f0 + 8 * k)).toNat = 0xffe4f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr0 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe5f0 + 8 * k)).toNat = 0xffe5f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr1 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe6f0 + 8 * k)).toNat = 0xffe6f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr14 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8 * k)).toNat = 0xfff970 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zmt k hk
  · intro k hk; rw [tm]; exact uRo k hk
  · intro a ha
    unfold RO_R0 at ha
    exact (tm0 a (by omega)).trans ((mainMem a (.inl (by omega))).trans ((zm a (.inl ha)).trans (hs1m a)))

end ShrincsGolfCandidate.S2769.Machine.Rodec
