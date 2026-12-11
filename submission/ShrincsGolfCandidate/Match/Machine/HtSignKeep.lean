import ShrincsGolfCandidate.Match.Machine.HtSignBlk

/-! # `hs_keep`: the layer whose word is known waits for its tree -/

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

shrincs_block k0 := symRun { noAlias := true } (hsC 140 9) (hsP 140) 60
shrincs_block k1 := symRun {} (hsC 149 4) (hsP 149) 60
shrincs_block k2 := symRun {} (hsC 153 3) (hsP 153) 60
shrincs_block k3 := symRun {} (hsC 156 4) (hsP 156) 60
shrincs_block k4 := symRun {} (hsC 160 3) (hsP 160) 60

theorem k0_run {s : MachineState} {F : Nat} {nd : Node} (hpc : s.pc = hsP 140) (hgp : s.getReg .x3 = 0x1000#64) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hn : NodeAt s (BitVec.ofNat 64 (F + 168)) nd) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = hsP 149 ∧ NodeAt t ADDR_AUTH0 nd ∧ t.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * 0) ∧ t.getReg .x6 = BitVec.ofNat 64 0x4420 ∧
      RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  obtain ⟨n0, n1, n2⟩ := hn
  simp only [bv_ofNat_add, Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2
  have q : ∀ i j : Nat, i < 2 ^ 21 → j < 200 → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps' 140 9 k0 (by decide) s hpc ?_, by simp only [Result.toState_pc, k0.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, rfl, rfl,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · ev [k0.res, hgp, h2]
    repeat' first | exact (q _ _ (by decide) (by decide)) | exact (q _ _ (by decide) (by decide)).symm | exact accN0 (by omega) (by omega) | decide | refine ⟨?_, ?_⟩
  · ev [k0.res, hgp, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, hgp, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, hgp, h2, n0, n1, n2]; first | rfl | simp [ADDR_AUTH0]
  · ev [k0.res, hgp, h2]
    exact ((if_neg (ha 4976 (by decide) (by decide))).trans ((if_neg (ha 4968 (by decide) (by decide))).trans (if_neg (ha 4960 (by decide) (by decide)))))

theorem k1_run {s : MachineState} {i : Nat} (hpc : s.pc = hsP 149) (hi : i < 36) (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * i)) (h6 : s.getReg .x6 = BitVec.ofNat 64 0x4420) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = (if i + 1 < 36 then hsP 149 else hsP 153) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * (i + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0x4300 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * i)) ∧ RegsPreserved [.x5, .x7] s t ∧ MemEqOutside [(0x4300 + 8 * i, 0x4300 + 8 * i + 8)] s t := by
  have a1 : 0x4300 + 8 * i + 1024 = 0x4700 + 8 * i := by omega
  refine ⟨_, hs_steps 149 4 k1 (by decide) s hpc ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [k1.res, h5, h6, a1]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
    by_cases h : i + 1 < 36
    · rw [if_pos h, if_pos (by omega)]; decide
    · rw [if_neg h, if_neg (by omega)]; decide
  · rw [show 0x4300 + 8 * i + 8 = 0x4300 + 8 * (i + 1) by omega]
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem copyC_run : ∀ (r i : Nat) (s : MachineState), i + (r + 1) = 36 → s.pc = hsP 149 → s.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 0x4420 →
    ∃ t, Steps signImage s (4 * (r + 1)) (4 * (r + 1)) t ∧ t.pc = hsP 153 ∧ t.getReg .x5 = BitVec.ofNat 64 0x4420 ∧
      (∀ j, i ≤ j → j < 36 → t.getMem (BitVec.ofNat 64 (0x4300 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * j))) ∧ RegsPreserved [.x5, .x7] s t ∧
      MemEqOutside [(0x4300 + 8 * i, 0x4420)] s t := by
  intro r
  induction r with
  | zero =>
    intro i s hi hpc h5 h6
    obtain rfl : i = 35 := by omega
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := k1_run hpc (by decide) h5 h6
    exact ⟨t, st, p, v5, fun j h1 h2 => by obtain rfl : j = 35 := by omega
                                           exact w, r1, m1⟩
  | succ r ih =>
    intro i s hi hpc h5 h6
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := k1_run hpc (by omega) h5 h6
    rw [if_pos (by omega)] at p
    obtain ⟨u, su, pu, v5', w', r2, m2⟩ := ih (i + 1) t (by omega) p v5 ((r1 _ (by decide)).trans h6)
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, v5', fun j h1 h2 => ?_, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · rw [fr m2 (by omega) (by rng; omega), w]
      · rw [w' j h h2, fr m1 (by omega) (by rng; omega)]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- The pointer to the last coefficient moves with them. -/
theorem k2_run {s : MachineState} (hpc : s.pc = hsP 153) (h5 : s.getReg .x5 = BitVec.ofNat 64 0x4420) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = hsP 156 ∧ t.getMem (BitVec.ofNat 64 0x4420) = s.getMem (BitVec.ofNat 64 0x4820) + 18446744073709550592#64 ∧
      RegsPreserved [.x7] s t ∧ MemEqOutside [(0x4420, 0x4428)] s t := by
  refine ⟨_, hs_steps 153 3 k2 (by decide) s hpc ?_, by simp only [Result.toState_pc, k2.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [k2.res, h5, Nat.reduceAdd]
  · exact ⟨accN0 (by decide) (by decide), accN0 (by decide) (by decide)⟩
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem k3_run {s : MachineState} {F : Nat} (hpc : s.pc = hsP 156) (hF : Fr F) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 160 ∧ t.getMem (BitVec.ofNat 64 (F + 192)) = s.getReg .x21 ∧ t.getMem (BitVec.ofNat 64 (F + 200)) = s.getReg .x22 ∧
      t.getMem (BitVec.ofNat 64 (F + 208)) = s.getReg .x23 ∧ t.getMem (BitVec.ofNat 64 (F + 216)) = s.getReg .x27 ∧ RegsPreserved [] s t ∧ MemEqOutside [(F + 192, F + 224)] s t := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hf8 := hF.f8
  have q : ∀ i j : Nat, i < 224 → j < 224 → i ≠ j → BitVec.ofNat 64 (F + i) ≠ BitVec.ofNat 64 (F + j) := fun i j hi hj h => ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨_, hs_steps 156 4 k3 (by decide) s hpc ?_, by simp only [Result.toState_pc, k3.res, E.eval]; decide, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [k3.res, h2]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · simp [q]
  · simp [q]
  · simp [q]
  · simp
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem k4_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 160) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = (if l < 3 then hsP 15 else hsP 163) ∧ t.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧ RegsPreserved [.x5, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 160 3 k4 (by decide) s hpc (by simp [Result.obligs, k4.res, Oblig.all]), ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  all_goals ev [k4.res, h20]
  interval_cases l <;> decide

/-- Coefficients at `0x4300` after the copy. -/
theorem coef_copy {s t : MachineState} {cs : List Nat} (h : CoefAt s 0x4700#64 cs) (hm : ∀ j < 36, t.getMem (BitVec.ofNat 64 (0x4300 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * j)))
    (hl : t.getMem (BitVec.ofNat 64 0x4420) = s.getMem (BitVec.ofNat 64 0x4820) + 18446744073709550592#64) : CoefAt t ADDR_COEF_B cs := by
  have h9 := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := h.mem i hi
    have e : (0x4700#64 : Word) = BitVec.ofNat 64 0x4700 := rfl
    have e' : (ADDR_COEF_B : Word) = BitVec.ofNat 64 0x4300 := rfl
    have e8 : (8#64 : Word) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : Word) = BitVec.ofNat 64 16 := rfl
    rw [e, bv_ofNat_add] at a b c
    rw [e8, bv_ofNat_add] at b
    rw [e16, bv_ofNat_add] at c
    have k0 := hm (4 * i) (by omega); have k1 := hm (4 * i + 1) (by omega); have k2 := hm (4 * i + 2) (by omega)
    rw [show 0x4300 + 8 * (4 * i) = 0x4300 + 32 * i by omega, show 0x4700 + 8 * (4 * i) = 0x4700 + 32 * i by omega] at k0
    rw [show 0x4300 + 8 * (4 * i + 1) = 0x4300 + 32 * i + 8 by omega, show 0x4700 + 8 * (4 * i + 1) = 0x4700 + 32 * i + 8 by omega] at k1
    rw [show 0x4300 + 8 * (4 * i + 2) = 0x4300 + 32 * i + 16 by omega, show 0x4700 + 8 * (4 * i + 2) = 0x4700 + 32 * i + 16 by omega] at k2
    rw [e', bv_ofNat_add]
    exact ⟨k0.trans a, by rw [e8, bv_ofNat_add]; exact k1.trans b, by rw [e16, bv_ofNat_add]; exact k2.trans c⟩
  · have := h.last
    change s.getMem (BitVec.ofNat 64 0x4820) = _ at this
    change t.getMem (BitVec.ofNat 64 0x4420) = _
    rw [hl, this, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (32 * (cs.length - 1)))]; rfl

theorem keep_run : KeepSpec := by
  intro s p F l ctr up ds hF hl hpc hgp hs hg hpt
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  have hL : htL l ≤ 22 := by interval_cases l <;> decide
  obtain ⟨t0, s0, p0, n0, v5, v6, r0, m0⟩ := k0_run hpc hgp hF hs.lr.x2 hs.nd
  obtain ⟨t1, s1, p1, w5, c1, r1, m1⟩ := copyC_run 35 0 t0 (by decide) p0 v5 v6
  obtain ⟨t2, s2, p2, c2, r2, m2⟩ := k2_run p1 w5
  have R2 : RegsPreserved [.x5, .x6, .x7] s t2 := (r0.trans r1 (c := [.x5, .x6, .x7]) (by decide) (by decide)).trans r2 (by decide) (by decide)
  obtain ⟨t3, s3, p3, f0, f1, f2, f3, r3, m3⟩ := k3_run p2 hF ((R2 _ (by decide)).trans hs.lr.x2)
  have R3 : RegsPreserved [.x5, .x6, .x7] s t3 := R2.trans r3 (by decide) (by decide)
  obtain ⟨t4, s4, p4, v20, r4, m4⟩ := k4_run p3 hl ((R3 _ (by decide)).trans hs.lr.x20)
  have R4 : RegsPreserved [.x5, .x6, .x7, .x20] s t4 := R3.trans r4 (by decide) (by decide)
  have M14 : MemEqOutside [(0x4300, 0x4428), (F + 192, F + 224)] t0 t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4, m3 a (by rng; omega), m2 a (by rng; omega), m1 a (by rng; omega)]
  have M : MemEqOutside (keepR F) s t4 := fun a ha => by
    unfold keepR at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [M14 a (by rng; omega), m0 a (by rng; omega)]
  have M' := M
  unfold keepR at M'
  refine ⟨t4, _, ?_, (((s0.trans s1).trans s2).trans s3).trans s4, p4, ?_, ⟨⟨?_, wdigs_frame M' hg.wd hL (by rng; omega), hg.lt⟩, hs.lf, hs.mer, node_frame (a := 0x1360) M14 n0 (by decide) (by rng; omega),
    fun h3 => ?_, w2_frame hl M' hs.rem (by rng; omega), hpt.frame M' (by omega) (by rng; omega), ?_, ?_, ?_, ?_⟩, R4.mono (by decide), M,
    ((r4 .x6 (by decide)).trans ((r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans (r1 .x6 (by decide))))).trans v6⟩
  · decide
  · exact ⟨(R4 _ (by decide)).trans hs.lr.x2, v20, (R4 _ (by decide)).trans hs.lr.x21, (R4 _ (by decide)).trans hs.lr.x22, (R4 _ (by decide)).trans hs.lr.x23, (R4 _ (by decide)).trans hs.lr.x25,
      (R4 _ (by decide)).trans hs.lr.x27⟩
  · rw [← hg.ctr, ctr_addr]; exact fr M' (by omega) (by rng; omega)
  · refine coef_copy (coef_frame (a := 0x4700) m0 (hs.co h3) (by decide) (by rng; omega)) (fun j hj => ?_) ?_
    · rw [m4, fr m3 (by omega) (by rng; omega), fr m2 (by omega) (by rng; omega), c1 j (Nat.zero_le _) hj]
    · rw [m4, fr m3 (by omega) (by rng; omega), c2, fr m1 (by omega) (by rng; omega)]
  · rw [m4, f0, R2 _ (by decide), hs.lr.x21]
  · rw [m4, f1, R2 _ (by decide), hs.lr.x22]
  · rw [m4, f2, R2 _ (by decide), hs.lr.x23]
  · rw [m4, f3, R2 _ (by decide), hs.lr.x27]

end ShrincsGolfCandidate.S2769.Machine.HtS
