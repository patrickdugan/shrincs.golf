import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldDiv

/-! # Lane F, part 3: the PRF calls of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### The answers as limbs -/

theorem joinAns_lt : ∀ as : List (BitVec 256), joinAns as < 2 ^ (64 * (4 * as.length))
  | [] => by simp [joinAns]
  | a :: as => by
    have h := joinAns_lt as
    have ha := a.isLt
    rw [joinAns, List.length_cons, show 64 * (4 * (as.length + 1)) = 256 + 64 * (4 * as.length) by ring, pow_add]
    generalize 2 ^ (64 * (4 * as.length)) = B at *
    omega

theorem joinAns_limb : ∀ (as : List (BitVec 256)) (j i : Nat), j < as.length → i < 4 →
    BitVec.ofNat 64 (joinAns as / 2 ^ (64 * (4 * j + i))) = (as.getD j 0).extractLsb' (64 * i) 64
  | a :: as, 0, i, _, hi => by
    apply BitVec.eq_of_toNat_eq
    rw [joinAns, List.getD_cons_zero, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    interval_cases i <;> simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul] <;> omega
  | a :: as, j + 1, i, hj, hi => by
    have ha := a.isLt
    rw [List.getD_cons_succ, ← joinAns_limb as j i (by simpa using hj) hi, joinAns, show 64 * (4 * (j + 1) + i) = 256 + 64 * (4 * j + i) by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

/-! ### One call -/

private def cfP1 : List (BitVec 32) := prfLoopC.take 1
private def cfP2 : List (BitVec 32) := (prfLoopC.drop 2).take 5
shrincs_block cfSymP1 := symRun {} cfP1 0x1000#64 30
shrincs_block cfSymP2 := symRun {} cfP2 0x1000#64 30
private theorem cfIndP1 : allPcIndep cfP1 = true := rfl
private theorem cfIndP2 : allPcIndep cfP2 = true := rfl

/-- The hash input block without its header word. -/
def PrfBuf (s : MachineState) (seed : BitVec 128) (tree : Nat) : Prop :=
  s.getMem 0x1008#64 = BitVec.ofNat 64 tree ∧ s.getMem 0x1010#64 = seed.extractLsb' 0 64 ∧ s.getMem 0x1018#64 = seed.extractLsb' 64 64 ∧
    s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

/-- Registers that stay fixed in the loop (`x3 = 0x1000`). -/
def PrfRegs (s : MachineState) : Prop := s.getReg .x5 = 0#64 ∧ s.getReg .x7 = 0x10000000#64 ∧ s.getReg .x10 = 0x1000#64 ∧ s.getReg .x11 = 64#64 ∧ s.getReg .x3 = 0x1000#64

def prfClob : List Reg := [.x6, .x9, .x12, .x13]

theorem hdr_succ (l g c : Nat) (hc : c < 31) : packHdr0 TAG_PRF 0 l g c 0 0 + 0x10000000#64 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 := by
  unfold packHdr0
  rw [show (0x10000000#64 : Word) = BitVec.ofNat 64 (2 ^ 28) from rfl, bv_ofNat_add]
  refine congrArg (BitVec.ofNat 64) ?_; omega

theorem ge_dec (r : Nat) (hr : r < 5) : CmpOp.eval .ge (BitVec.ofNat 64 r + 18446744073709551615#64) 0#64 = decide (r ≠ 0) ∧
    ∀ r', r = r' + 1 → BitVec.ofNat 64 r + 18446744073709551615#64 = BitVec.ofNat 64 r' := by
  constructor
  · interval_cases r <;> rfl
  · rintro r' rfl
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega

theorem cf_turn_safe {image : Image} {p : Word} (hc : CodeAt image p prfLoopC) (seed : BitVec 128) (l tree g c r : Nat) (hcr : c + r < 5)
    (s : MachineState) (hpc : s.pc = p) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0) (hR : PrfRegs s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (h13 : s.getReg .x13 = BitVec.ofNat 64 r) (hB : PrfBuf s seed tree) :
    SafeSimRun image s (hQuery (wirePrfHt l tree g c seed)) 7 (fun t a k =>
      t.pc = p + BitVec.ofNat 64 (4 * if r = 0 then 7 else 0) ∧ RegsPreserved prfClob s t ∧ t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * c + 24) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧ (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧ k = ⟨7, 6 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨h5, h7, h10, h11, h3⟩ := hR
  have s1 := symRun_safe_reloc cfSymP1 cfIndP1 (by have h := CodeAt.sub hc 0 1 (by decide); rwa [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at h) s hpc (by
    simp only [Result.obligsSafe, cfSymP1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h3]; decide)
  generalize hq1 : cfSymP1.res.pc.eval s + (p - 0x1000#64) = q1 at *
  have r1 : ∀ r, (cfSymP1.res.st.toState s q1).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : (cfSymP1.res.st.toState s q1).getMem 0x1000#64 = packHdr0 TAG_PRF 0 l g c 0 0 := by
    have := read_reg cfSymP1.res.st s q1 .x3 0#64 (v := .reg .x6) rfl
    rw [h3] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → (cfSymP1.res.st.toState s q1).getMem m = s.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymP1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, h3, BitVec.add_zero] using hm
  have p1 : (cfSymP1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 1) := hq1.symm.trans (bv_reloc_eq p _ _ (by simp [cfSymP1.res, E.eval]))
  generalize cfSymP1.res.st.toState s q1 = t1 at *
  have hf : fetch image t1 = some (.base .ECALL) := (CodeAt.fetch_at hc 1 0x00000073#32 rfl t1 p1).trans decode_ecall
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1 ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12)
    le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; omega)
  have hq : hashInput t1 = wirePrfHt l tree g c seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery t1 0x1000#64 1 le_rfl _ ((r1 _).trans h10) ((r1 _).trans h11) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1
    · exact (m1 _ (by decide)).trans b1
    · exact (m1 _ (by decide)).trans b2
    · exact (m1 _ (by decide)).trans b3
    · exact (m1 _ (by decide)).trans b4
    · exact (m1 _ (by decide)).trans b5
    · exact (m1 _ (by decide)).trans b6
    · exact (m1 _ (by decide)).trans b7
  refine ((SafeSimRun.steps_then s1 (SafeSimRun.of_hash hf (by rw [r1, h5]) hva ⟨Or.inl (by rw [r1, h10, r1, h11]; decide), Or.inl (by rw [r1, h12, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)⟩ hq)).then_steps_var (M := 5) ?_).conseq (by simp [cfSymP1.res]) (fun _ _ _ h _ => h)
  rintro t a k ⟨k', ⟨rfl, rfl⟩, -, rfl⟩ -
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = p + BitVec.ofNat 64 (4 * 2) := by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl
  generalize writeHash t1 a = z at *
  have s3 := symRun_safe_reloc cfSymP2 cfIndP2 (CodeAt.sub hc 2 5 (by decide)) z pz (by simp [Result.obligsSafe, cfSymP2.res, Oblig.allSafe])
  obtain ⟨g1, g2⟩ := ge_dec r (by omega)
  have m3 := SymState.memEq_of_nil (st := cfSymP2.res.st) rfl z (cfSymP2.res.pc.eval z + (p + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  refine ⟨_, _, _, by simp [cfSymP2.res], s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymP2.res, E.eval, BinOp.eval, rz, h13, g1, decide_eq_true_eq]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos h0]
      exact bv_reloc_off p _ _ _ (by decide)
  · intro r hr
    rw [SymState.regsPreserved (clob := prfClob) rfl z _ r hr, rz]
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h6, h7]
    exact hdr_succ l g c (by omega)
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 32
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 24
  · intro r' hr'
    simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h13]
    exact g2 r' hr'
  · intro i hi
    rw [m3, ← bv_ofNat_add]
    interval_cases i
    · exact (congrArg z.getMem (BitVec.add_zero _)).trans hwo.1
    · exact hwo.2.1
    · exact hwo.2.2.1
    · exact hwo.2.2.2
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    have hk : ∀ k < 32, m ≠ BitVec.ofNat 64 (0x4000 + 32 * c) + BitVec.ofNat 64 k := by
      rintro k hk rfl
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h2; omega
    rw [m3, hwn m (fun h => hk 0 (by omega) (h.trans (BitVec.add_zero _).symm)) (hk 8 (by omega)) (hk 16 (by omega)) (hk 24 (by omega)), m1]
    rintro rfl
    exact absurd h1 (by decide)
  · simp [ExecCost.add, cfSymP1.res, cfSymP2.res]; omega

/-! ### All calls -/

theorem cf_prf_safe {image : Image} {p : Word} (hc : CodeAt image p prfLoopC) (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 5 → ∀ s : MachineState, s.pc = p → s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 → PrfRegs s →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r → PrfBuf s seed tree →
      SafeSimRun image s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (7 * (r + 1)) (fun t as k =>
        t.pc = p + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved prfClob s t ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + r) + 24) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        k = ⟨7 * (r + 1), (6 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) := by
  intro r
  induction r with
  | zero =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn_safe hc seed l tree g c 0 hcr s hpc h6 hR h12 h13 hB).map (fun a => [a])
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (0 + 1) c = (fun a => [a]) <$> hQuery (wirePrfHt l tree g c seed) := by
      simp [seqM]
    rw [e]
    refine h.conseq (by omega) ?_
    rintro t as k ⟨a, ⟨pt, rt, -, -, e9, -, wt, mt, rfl⟩, rfl⟩ -
    refine ⟨pt, rt, e9, rfl, fun j hj i hi => ?_, mt, by simp⟩
    obtain rfl : j = 0 := by omega
    exact wt i hi
  | succ r ih =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn_safe hc seed l tree g c (r + 1) hcr s hpc h6 hR h12 h13 hB).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) (m₂ := 7 * (r + 1))
      (P₂ := fun t a k1 u bs k => ∃ as, (u.pc = p + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved prfClob t u ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + r) + 24) ∧
        as.length = r + 1 ∧ (∀ j < r + 1, ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * (c + 1), 0x4000 + 32 * (c + 1 + r + 1))] t u ∧
        k = ⟨7 * (r + 1), (6 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) ∧ bs = a :: as)
      (by
        rintro t a k ⟨pt, rt, e6, e12, -, e13, wt, mt, -⟩ -
        have hM : ∀ m : Word, (m.toNat < 0x1000 ∨ 0x1008 ≤ m.toNat) → m.toNat < 0x4000 → t.getMem m = s.getMem m := fun m h1 h2 => mt m fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact h1
          · left; simp only; omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
        obtain ⟨h5, h7, h10, h11, h3⟩ := hR
        exact (ih (c + 1) (by omega) t (pt.trans (BitVec.add_zero p)) e6 ⟨(rt _ (by decide)).trans h5, (rt _ (by decide)).trans h7, (rt _ (by decide)).trans h10, (rt _ (by decide)).trans h11,
          (rt _ (by decide)).trans h3⟩ e12 (e13 r rfl) ⟨(hM _ (by decide) (by decide)).trans b1, (hM _ (by decide) (by decide)).trans b2,
          (hM _ (by decide) (by decide)).trans b3, (hM _ (by decide) (by decide)).trans b4, (hM _ (by decide) (by decide)).trans b5,
          (hM _ (by decide) (by decide)).trans b6, (hM _ (by decide) (by decide)).trans b7⟩).map _)
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1 + 1) c = (hQuery (wirePrfHt l tree g c seed) >>= fun a =>
        (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h.conseq (by omega) ?_
    rintro u bs k ⟨t, a, k1, k2, ⟨pt, rt, -, -, -, -, wt, mt, rfl⟩, -, ⟨as, ⟨pu, ru, e9, hl, wu, mu, rfl⟩, rfl⟩, -, rfl⟩ -
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), by rw [e9]; congr 1; omega, by simp [hl], fun j hj i hi => ?_, fun m hm => ?_, ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.add_zero, wt i hi]; · rfl
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl <;> simp only <;> omega
      | succ j =>
        have := wu j (by omega) i hi
        rw [show c + 1 + j = c + (j + 1) by omega] at this
        exact this
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add, ExecCost.mk.injEq]; refine ⟨by omega, by ring, by omega, by omega⟩

theorem cf_prf {image : Image} {p : Word} (hc : CodeAt image p prfLoopC) (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 5 → ∀ s : MachineState, s.pc = p → s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 → PrfRegs s →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r → PrfBuf s seed tree →
      SimRun image s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (7 * (r + 1)) (fun t as k =>
        t.pc = p + BitVec.ofNat 64 (4 * 7) ∧ RegsPreserved prfClob s t ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + r) + 24) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        k = ⟨7 * (r + 1), (6 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) :=
  fun r c hcr s hpc h6 hR h12 h13 hB => (cf_prf_safe hc seed l tree g r c hcr s hpc h6 hR h12 h13 hB).toSimRun

end ShrincsGolfCandidate.S2769.Machine.FieldRun
