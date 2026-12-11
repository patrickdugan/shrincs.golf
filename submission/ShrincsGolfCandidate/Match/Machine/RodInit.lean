import ShrincsGolfCandidate.Match.Machine.KgDec

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd80

/-- [zK] The table that `kg_rodec` writes at `KG_SP69`: the 79 non-zero words of the top search table (word 79 is 0). -/
theorem kro_tab : ∀ i < 79, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel
theorem ms_tab3_79 : msWords.getD (240 + 79) 0 = 0#64 := by decide +kernel

theorem kg_leb_data : KgDec.LebAt (RodInit.dataSt 0xffff30 kgData) := by
  intro i hi
  have h := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 0xffff30) kgData (by decide)
    (by rw [KgDec.kg_len]; decide) i (by rw [KgDec.kg_len]; omega)
  rw [bv_ofNat_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [KgDec.kg_len]; omega), Option.getD_some]

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt 0xffff30 kgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xffff30) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

/-- [zK] The initial state: the decoder stream at `dataBase = 0xffff30`, the secret key at `0`, `0xfffff8` is `0`, and `[0x50000, 0xdd3000)` is `0`. -/
theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xffff30#64 ∧ SkSeedInMem s (skSeedOf sk) ∧ KgDec.LebAt s ∧ s.getMem 0xfffff8#64 = 0#64 ∧
      (∀ a, 0x50000 ≤ a → a < 0xdd3000 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) := by
  rw [keygen_fold]
  set d := RodInit.dataSt 0xffff30 kgData with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xffff30)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, ?_, ?_, ?_⟩
  · exact kg_leb_data.of_getMem_eq fun a h => by
      rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by omega))]
  · rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by decide))]
    exact RodInit.load_ne initialMachine 0xffff30 198 kgData 0xfffff8#64 KgDec.kg_len (by decide) (.inr (by decide))
  · intro a h1 h2 _
    have hto : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [hto]; omega))]
    exact RodInit.load_ne initialMachine 0xffff30 198 kgData (BitVec.ofNat 64 a) KgDec.kg_len (by decide) (.inl (by rw [hto]; omega))

/-- [zK] The start-up decoder, from `0x1000` to `0x1004`: `sp = KG_SP69`, `gp = 0x1000`, top search table at `KG_SP69`, `[0x50000, 0xdd3000)` zero. -/
theorem keygen_start (sk : SecretKey) : ∃ u, SafeSteps keygenImage (initialState submission69 .keygen sk) 1614 1614 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x3 = 0x1000#64 ∧ SkSeedInMem u (skSeedOf sk) ∧
      MsTabAt u (BitVec.ofNat 64 KG_SP69) 3 ∧ (∀ a, 0x50000 ≤ a → a < 0xdd3000 → a % 8 = 0 → u.getMem (BitVec.ofNat 64 a) = 0#64) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := keygen_init sk
  obtain ⟨u, hst, hpc, hsp, hgp, ro, m⟩ := KgDec.kg_rodec _ h1 h2 h4
  refine ⟨u, hst, hpc, hsp, hgp, ⟨(m _ (.inl (by decide))).trans h3.1, (m _ (.inl (by decide))).trans h3.2⟩, fun i hi => ?_, fun a ha1 ha2 ha8 => ?_⟩
  · by_cases h79 : i < 79
    · rw [bv_ofNat_add, ro i h79]
      exact kro_tab i h79
    · obtain rfl : i = 79 := by omega
      rw [bv_ofNat_add]
      exact (m 0xfffff8#64 (.inr (by decide))).trans (h5.trans ms_tab3_79.symm)
  · exact (m _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (h6 a ha1 ha2 ha8)

end ShrincsGolfCandidate.S2769.Machine
