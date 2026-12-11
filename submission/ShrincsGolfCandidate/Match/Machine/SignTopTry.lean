import ShrincsGolfCandidate.Match.Machine.SignTopEnv
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # Lane S0: one digest of the search -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block tPrep := symRun { noAlias := true } (mC 63 4) (mP 63) 60
shrincs_block tCopy := symRun { noAlias := true } (mC 164 9) (mP 164) 60
shrincs_block t93 := symRun {} (mC 67 8) (mP 67) 60
shrincs_block t106 := symRun {} (mC 75 1) (mP 75) 60
shrincs_block t107 := symRun {} (mC 76 1) (mP 76) 60
shrincs_block t108 := symRun {} (mC 77 2) (mP 77) 60
shrincs_block t110 := symRun {} (mC 79 1) (mP 79) 60
shrincs_block t111 := symRun {} (mC 80 1) (mP 80) 60
shrincs_block t112 := symRun {} (mC 81 1) (mP 81) 60
shrincs_block t113a := symRun {} (mC 82 3) (mP 82) 60
shrincs_block t113b := symRun {} (rawMC 75 2) (rawMP 75) 60
shrincs_block t121a := symRun {} (mC 90 4) (mP 90) 60
shrincs_block t121b := symRun {} (rawMC 81 2) (rawMP 81) 60
shrincs_block tBm := symRun {} (rawMC 152 7) (rawMP 152) 60
shrincs_block t193 := symRun {} (mC 155 2) (mP 155) 60

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-- The salt in two registers. -/
def saltLo (r0 : RVal) (i : Nat) : Word := (rAt r0 i).extractLsb' 0 64
def saltHi (r0 : RVal) (i : Nat) : Word := ((rAt r0 i).extractLsb' 64 33).setWidth 64

/-- `copy_msg` helper (words 164..172). -/
theorem copy_msg_run (s : MachineState) (hpc : s.pc = mP 164) (hgp : s.getReg .x3 = 0x1000#64) (msg : Message) (h : MsgInMem s msg) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
      RegsPreserved [.x6] s t ∧ MemEqOutside [(0x1018, 0x1038)] s t := by
  refine ⟨_, m_steps_na 164 9 tCopy (by decide) s hpc (by simp [Result.obligs, tCopy.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, accessValid, rangeValid, MEMORY_BYTES]), rfl,
    fun i hi => ?_, SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · rw [← h i hi]; interval_cases i <;> simp [Result.toState_getMem, memEval, tCopy.res, Addr.eval, E.eval, hgp]
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [tCopy.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, hgp] at h0

/-- `sg_prep_hbuf` (words 63..66 + `copy_msg`). -/
theorem prep_run (s : MachineState) (hpc : s.pc = mP 63) (hgp : s.getReg .x3 = 0x1000#64) (msg : Message) (h : MsgInMem s msg) : ∃ t, Steps signImage s 13 13 t ∧ t.pc = mP 67 ∧ BufAt t msg ∧
    RegsPreserved [.x1, .x5, .x6] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  have s1 := m_steps_na 63 4 tPrep (by decide) s hpc (by simp [Result.obligs, tPrep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, accessValid, rangeValid, MEMORY_BYTES])
  set u := tPrep.res.toState s with hu
  have pu : u.pc = mP 164 := rfl
  have x1u : u.getReg .x1 = mP 67 := rfl
  have r1 : RegsPreserved [.x1, .x5] s u := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1000, 0x1040)] s u := SymState.memEqOutside s _ fun kv hkv a ha => by
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [tPrep.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, hgp] at h0
  have u0 : u.getMem 0x1000#64 = 3#64 := by simp [hu, Result.toState_getMem, memEval, tPrep.res, Addr.eval, E.eval, hgp]
  have u56 : u.getMem 0x1038#64 = 0#64 := by simp [hu, Result.toState_getMem, memEval, tPrep.res, Addr.eval, E.eval, hgp]
  have hmsu : MsgInMem u msg := fun i hi => (m1 _ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h i hi)
  obtain ⟨t, s2, p2, hm2, r2, m2⟩ := copy_msg_run u pu ((r1 .x3 (by decide)).trans hgp) msg hmsu
  have m2' : MemEqOutside [(0x1000, 0x1040)] u t := fun a ha => m2 a (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)
  refine ⟨t, s1.trans s2, p2.trans (by rw [x1u]; decide),
    ⟨(m2 _ (by decide)).trans u0, hm2, (m2 _ (by decide)).trans u56⟩,
    r1.trans r2 (by decide) (by decide), m1.trans m2'⟩

/-- Up to the `hash64_go` call. -/
theorem salt_run (s : MachineState) (hpc : s.pc = mP 67) {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) (ht : trial < 2 ^ 64) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧ t.getReg .x1 = mP 75 ∧
      RegsPreserved [.x1, .x6, .x7] s t ∧ t.getMem 0x1008#64 = saltLo r0 trial ∧ t.getMem 0x1010#64 = saltHi r0 trial ∧ MemEqOutside [(0x1008, 0x1018)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  refine ⟨_, m_steps 67 8 t93 (by decide) s hpc (by simp [Result.obligs, t93.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x3, accessValid, rangeValid, MEMORY_BYTES]), rfl, rfl,
    SymState.regsPreserved rfl s _, ?_, ?_, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · simp only [Result.toState_getMem, memEval, t93.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.x3]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, show (4096#64 : Word) + 8#64 = 4104#64 from rfl,
      show (4104#64 : Word) = 4112#64 ↔ False from by decide, ite_false, ite_true]
    rw [h.x8, h.x18]; exact e1
  · simp only [Result.toState_getMem, memEval, t93.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.x3]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, ite_true]
    rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [t93.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, h.x3] at h0

/-- `sg_trial_next`. -/
theorem next_run (s : MachineState) (hpc : s.pc = mP 155) {trial : Nat} (ht : trial < 2 ^ 26) (h18 : s.getReg .x18 = BitVec.ofNat 64 trial)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)) : ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if trial + 1 < 2 ^ 26 then mP 67 else mP 157) ∧
      t.getReg .x18 = BitVec.ofNat 64 (trial + 1) ∧ RegsPreserved [.x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : s.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [h18]; exact bv_ofNat_add ..
  refine ⟨_, m_steps 155 2 t193 (by decide) s hpc trivial, ?_, e, SymState.regsPreserved rfl s _, fun a => rfl⟩
  change (if (s.getReg .x18 + 1#64).ult (s.getReg .x19) then _ else _) = _
  rw [e, h19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
  by_cases h : trial + 1 < 2 ^ 26
  · rw [if_pos h, if_pos (decide_eq_true h)]; rfl
  · rw [if_neg h, if_neg (by rw [decide_eq_true_eq]; exact h)]; rfl

/-- Word of bit `i` of a bitmap. -/
theorem bitA (i base : Nat) (hi : i < 2 ^ 30) : (BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
  rw [bv_shr_ofNat_eq i 6 (by omega), bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem bitOK (i base : Nat) (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0) : accessValid ((BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base) 8 = true := by
  rw [bitA i base (by omega)]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)

/-- Leaves of layers 3 and 2 as one number. -/
theorem idx2 {a b : Nat} (ha : a < 512) (hb : b < 512) : BitVec.ofNat 64 a <<< 9 ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 512 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega

/-- Shared bitmap helper `bm` (`rawMP 152`, 7 words). -/
theorem bm_run (s : MachineState) (hpc : s.pc = rawMP 152) {i base : Nat} (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 i) (h7 : s.getReg .x7 = BitVec.ofNat 64 base) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 8 * (i / 64)) ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) ∧
      t.getReg .x31 = 1#64 <<< ((BitVec.ofNat 64 i).toNat % 64) ∧
      RegsPreserved [.x6, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hA : BitVec.ofNat 64 base + (BitVec.ofNat 64 i >>> 6) <<< 3 = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
    rw [BitVec.add_comm]; exact bitA i base (by omega)
  refine ⟨_, raw_m_steps 152 7 tBm (by decide) s hpc ?_, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩
  · simp only [Result.obligs, tBm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · simp only [Result.toState_getReg, tBm.res, RegFile.get, E.eval, BinOp.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA]
  · simp only [Result.toState_getReg, tBm.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
  · simp only [Result.toState_getReg, tBm.res, RegFile.get, E.eval, BinOp.eval, h5]

/-- Tests of the two bitmaps. -/
theorem memo3_run (s : MachineState) (hpc : s.pc = mP 82) {i : Nat} (hi : i < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i) {f : Nat → Bool} (hb : Bits s 0x60000 512 f) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if f i then mP 155 else mP 90) ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := m_steps 82 3 t113a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (t113a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t113a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (t113a.res.toState s).pc = rawMP 152 := by simp [Result.toState_pc, t113a.res, E.eval]; decide
  obtain ⟨u, s2, p2, _, u28, u31, r2, m2⟩ := bm_run (t113a.res.toState s) p1 (i := i) (base := 0x60000) (by omega) (by decide) (by decide) h12 rfl
  have p2' : u.pc = rawMP 75 := p2.trans (by change (t113a.res.toState s).getReg .x30 &&& ~~~1#64 = _; simp [Result.toState_getReg, t113a.res, RegFile.get, E.eval]; decide)
  have s3 := raw_m_steps 75 2 t113b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (t113b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_, (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then mP 155 else mP 90) = _
  rw [u28, m1, u31, bit_test_mask, hb i hi]

theorem memo2_run (s : MachineState) (hpc : s.pc = mP 90) {i j : Nat} (hi : i < 512) (hj : j < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 j) {f : Nat → Bool} (hb : Bits s 0x61000 (2 ^ 18) f) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = (if f (i * 512 + j) then mP 155 else mP 100) ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := m_steps 90 4 t121a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (t121a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t121a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (t121a.res.toState s).pc = rawMP 152 := by simp [Result.toState_pc, t121a.res, E.eval]; decide
  have h5 : (t121a.res.toState s).getReg .x5 = BitVec.ofNat 64 (i * 512 + j) := by
    change s.getReg .x12 <<< 9 ||| s.getReg .x13 = _; rw [h12, h13, idx2 hi hj]
  obtain ⟨u, s2, p2, _, u28, u31, r2, m2⟩ := bm_run (t121a.res.toState s) p1 (i := i * 512 + j) (base := 0x61000) (by omega) (by decide) (by decide) h5 rfl
  have p2' : u.pc = rawMP 81 := p2.trans (by change (t121a.res.toState s).getReg .x30 &&& ~~~1#64 = _; simp [Result.toState_getReg, t121a.res, RegFile.get, E.eval]; decide)
  have s3 := raw_m_steps 81 2 t121b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (t121b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_, (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then mP 155 else mP 100) = _
  rw [u28, m1, u31, bit_test_mask, hb _ (by omega)]

/-- The carry test. -/
theorem gate_run (s : MachineState) (hpc : s.pc = mP 77) {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) {lf c : Nat} (hlf : lf < 412)
    (hc : c < 2 ^ 64) (h11 : s.getReg .x11 = BitVec.ofNat 64 c) (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) :
    ∃ t k, k ≤ 4 ∧ Steps signImage s k k t ∧ t.pc = (if c = (authTopStrip (topSib t3 lf)).2 then mP 82 else mP 155) ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hT : ∀ x : Nat, x % HMSG_T < 2 ^ 64 := fun x => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have tr : ∀ (σ : SymState) (v : MachineState) (pc : Word), regFilePreserved [] σ.regs = true → RegsPreserved [.x5] s v → RegsPreserved [.x5] s (σ.toState v pc) :=
    fun σ v pc h hv => hv.trans (SymState.regsPreserved h v pc) (fun _ h => h) (by decide)
  have s1 := m_steps 77 2 t108 (by decide) s hpc trivial
  have p1 : (t108.res.toState s).pc = if lf / 256 = 0 then mP 79 else mP 81 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then mP 81 else mP 79) = _
    rw [h12, bv_shr_ofNat_eq lf 8 (by omega)]
    by_cases h0 : lf / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show lf / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved [.x5] s (t108.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t108.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t108.res.toState s = u at *
  rw [topStrip t3 hlf]
  by_cases h0 : lf / 256 = 0
  · rw [if_pos h0] at p1 ⊢
    have s2 := m_steps 79 1 t110 (by decide) u p1 trivial
    have p2 : (t110.res.toState u).pc = if c = TA t3 1 % HMSG_T then mP 80 else mP 155 := by
      change (if u.getReg .x11 != u.getReg .x23 then mP 155 else mP 80) = _
      rw [r1 _ (by decide), r1 _ (by decide), h11, h.x23]
      by_cases h1 : c = TA t3 1 % HMSG_T
      · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
      · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]
    by_cases h1 : c = TA t3 1 % HMSG_T
    · rw [if_pos h1] at p2 ⊢
      exact ⟨_, 4, le_rfl, (s1.trans s2).trans (m_steps 80 1 t111 (by decide) _ p2 trivial), rfl, tr _ _ _ rfl (tr _ _ _ rfl r1), m1⟩
    · rw [if_neg h1] at p2 ⊢
      exact ⟨_, 3, by decide, s1.trans s2, p2, tr _ _ _ rfl r1, m1⟩
  · rw [if_neg h0] at p1 ⊢
    refine ⟨_, 3, by decide, s1.trans (m_steps 81 1 t112 (by decide) u p1 trivial), ?_, tr _ _ _ rfl r1, m1⟩
    change (if u.getReg .x11 != u.getReg .x22 then mP 155 else mP 82) = _
    rw [r1 _ (by decide), r1 _ (by decide), h11, h.x22]
    by_cases h1 : c = TA t3 0 % HMSG_T
    · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
    · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]

/-- The carry target of the search. -/
abbrev tgt (t3 : Scheme.Top) : Nat → Nat := fun lf3 => (authTopStrip (topSib t3 lf3)).2

/-- After a digest: the loop goes on, or an attempt starts. -/
def Verdict (t : MachineState) (t3 : Scheme.Top) (b3 : List Nat) (b2 : List (Nat × Nat)) (ans : BitVec 256) : Prop :=
  match decodeHMsgTarget (tgt t3) ans with
  | none => t.pc = mP 155
  | some gd => if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then t.pc = mP 155 else
      t.pc = mP 100 ∧ HoutAt t ans ∧ (∃ c, decodeHMsg ans = some (gd, c)) ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val

/-- From the answer of `check_hmsg` to the verdict. -/
theorem verdict_run (s : MachineState) (hpc : s.pc = mP 76) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ans : BitVec 256) (ho : HoutAt s ans)
    (hd : match decodeHMsg ans with
      | none => s.getReg .x10 = 0#64
      | some (gd, carry) => s.getReg .x10 = 1#64 ∧ s.getReg .x11 = BitVec.ofNat 64 carry ∧ s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 30 ∧ Steps signImage s k k t ∧ Verdict t t3 b3 b2 ans ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps signImage s 1 1 (t107.res.toState s) := m_steps 76 1 t107 (by decide) s hpc trivial
  have p1 : (t107.res.toState s).pc = if s.getReg .x10 == 0#64 then mP 155 else mP 77 := rfl
  have r1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s (t107.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t107.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t107.res.toState s = t1 at *
  unfold Verdict decodeHMsgTarget
  rcases hD : decodeHMsg ans with _ | ⟨gd, carry⟩ <;> rw [hD] at hd
  · rw [hd] at p1
    exact ⟨t1, 1, by decide, s1, p1, r1, m1⟩
  obtain ⟨a10, a11, a12, a13⟩ := hd
  rw [a10] at p1
  have hl : gd.pos.lf0.val < 512 ∧ gd.pos.lf1.val < 992 ∧ gd.pos.lf2.val < 512 ∧ gd.pos.lf3.val < 412 := ⟨gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt⟩
  have hc : carry < 2 ^ 64 := by
    unfold decodeHMsg at hD; split at hD
    · cases hD; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    · cases hD
  have rg1 : Regs t1 t3 r0 trial rej := (h.frame (r1.mono (by decide)) fun a _ => m1 a).rg
  obtain ⟨t2, k, hk, s2, p2, r2, m2⟩ := gate_run t1 p1 rg1 hl.2.2.2 hc ((r1 _ (by decide)).trans a11) ((r1 _ (by decide)).trans a12)
  have r12 := r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  dsimp only
  by_cases h1 : carry = tgt t3 gd.pos.lf3.val
  swap
  · rw [if_neg h1] at p2
    simp only [if_neg h1]
    exact ⟨t2, _, by omega, s1.trans s2, p2, r12, m12⟩
  rw [if_pos h1] at p2
  simp only [if_pos h1]
  have e2 := h.frame (r12.mono (by decide)) fun a _ => m12 a
  obtain ⟨t3, s3, p3, r3, m3⟩ := memo3_run t2 p2 (i := gd.pos.lf3.val) (by omega) ((r12 _ (by decide)).trans a12) e2.m3
  have r13 := r12.trans r3 (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)
  have m13 : ∀ a, t3.getMem a = s.getMem a := fun a => (m3 a).trans (m12 a)
  by_cases h3 : b3.contains gd.pos.lf3.val = true
  · rw [show f3 b3 gd.pos.lf3.val = true from h3, if_pos rfl] at p3
    simp only [h3, Bool.true_or, ↓reduceIte]
    exact ⟨t3, _, by omega, (s1.trans s2).trans s3, p3, r13, m13⟩
  rw [if_neg (show ¬ f3 b3 gd.pos.lf3.val = true from h3)] at p3
  rw [Bool.eq_false_iff.2 h3, Bool.false_or]
  have e3 := h.frame (r13.mono (by decide)) fun a _ => m13 a
  obtain ⟨t4, s4, p4, r4, m4⟩ := memo2_run t3 p3 (i := gd.pos.lf3.val) (j := gd.pos.lf2.val) (by omega) (by omega) ((r13 _ (by decide)).trans a12)
    ((r13 _ (by decide)).trans a13) e3.m2
  have r14 := r13.trans r4 (c := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)
  have m14 : ∀ a, t4.getMem a = s.getMem a := fun a => (m4 a).trans (m13 a)
  rw [f2, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) / 512 = gd.pos.lf3.val by omega, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) % 512 = gd.pos.lf2.val by omega] at p4
  refine ⟨t4, _, ?_, ((s1.trans s2).trans s3).trans s4, ?_, r14, m14⟩
  · omega
  by_cases h2 : b2.contains (gd.pos.lf3.val, gd.pos.lf2.val) = true
  · rw [if_pos h2] at p4 ⊢; exact p4
  · rw [if_neg h2] at p4 ⊢
    exact ⟨p4, fun i hi => (m14 _).trans (ho i hi), ⟨carry, rfl⟩, (r14 _ (by decide)).trans a12, (r14 _ (by decide)).trans a13⟩

/-- **One digest**: at most 96 steps and 248 cycles, hash call included. -/
theorem try_run (s : MachineState) (hpc : s.pc = mP 67) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (hb : BufAt s msg) (ht : trial < 2 ^ 26) :
    SimRun signImage s (hQuery (wireHMsg (rAt r0 trial) msg)) 96 (fun t ans c => Verdict t t3 b3 b2 ans ∧ Env t seed msg t3 r0 trial rej b3 b2 ∧ BufAt t msg ∧
      t.getMem 0x1008#64 = saltLo r0 trial ∧ t.getMem 0x1010#64 = saltHi r0 trial ∧ c.cycles ≤ 248) := by
  obtain ⟨u, s1, p1, ux1, r1, w1, w2, m1⟩ := salt_run s hpc h.rg (by omega)
  have b1 : BufAt u msg := hb.frame fun a ha => m1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  let ws : Nat → Word := fun j =>
    match j with
    | 0 => 3#64
    | 1 => saltLo r0 trial
    | 2 => saltHi r0 trial
    | 3 => msg.extractLsb' 0 64
    | 4 => msg.extractLsb' 64 64
    | 5 => msg.extractLsb' 128 64
    | 6 => msg.extractLsb' 192 64
    | _ => 0#64
  have hws : mkQuery 1 le_rfl ws = wireHMsg (rAt r0 trial) msg := by
    unfold wireHMsg; congr 1; funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => rfl
  have hwu : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j := by
    obtain ⟨t1, t2, t3⟩ := b1
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [t1, w1, w2, t2 0 (by decide), t2 1 (by decide), t2 2 (by decide), t2 3 (by decide), t3]
  have hgo := hash64Go_spec codeAt_SG_hash_merge_m u p1 ((r1 .x3 (by decide)).trans h.rg.x3) ws hwu
  rw [hws] at hgo
  refine srun (m := 88) s1 ?_ (by decide)
  refine hgo.then_steps_var (M := 82) ?_
  rintro z ans c1 ⟨hzp, _, _, _, _, hw0, hw1, hw2, hw3, hzr, hwo, rfl⟩ _
  rw [ux1] at hzp
  replace hzp : z.pc = mP 75 := hzp.trans (by decide)
  have s2 := m_steps 75 1 t106 (by decide) z hzp trivial
  have p2 : (t106.res.toState z).pc = SG_PC_check_hmsg := rfl
  have q1 : (t106.res.toState z).getReg .x1 = mP 76 := rfl
  have r2 : RegsPreserved [.x1] z (t106.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ a, (t106.res.toState z).getMem a = z.getMem a := fun a => rfl
  generalize t106.res.toState z = y at *
  have rY : RegsPreserved bClob s y := fun r hr => by
    rw [r2.mono (c₂ := bClob) (by decide) r hr, hzr.mono (c₂ := bClob) (by decide) r hr, r1.mono (c₂ := bClob) (by decide) r hr]
  have mY : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s y := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m2, hwo a (by simpa using ha.2), m1 a (by simpa using ha.1)]
  have wy1 : y.getMem 0x1008#64 = saltLo r0 trial := by rw [m2, hwo _ (by decide), w1]
  have wy2 : y.getMem 0x1010#64 = saltHi r0 trial := by rw [m2, hwo _ (by decide), w2]
  have eY : Env y seed msg t3 r0 trial rej b3 b2 := h.frame rY fun a ha => mY a (by
    have hR : RODATA_LO = 0xfffa70 := rfl
    have hM : RO_R0 = 0xffe4f0 := rfl
    unfold Prot at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have bY : BufAt y msg := hb.frame fun a ha => mY a (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have oY : HoutAt y ans := fun i hi => by
    rw [m2]; interval_cases i
    exacts [hw0, hw1, hw2, hw3]
  obtain ⟨x, k, cyc, hk, hcyc, s3, ⟨p3, r3, m3⟩, hd⟩ := checkHmsg_spec codeAt_SG_check_hmsg y p2 eY.rg.x3 eY.rg.x4 ans eY.fx.ro oY
  rw [q1] at p3
  have m3' : ∀ a, x.getMem a = y.getMem a := fun a => m3 a (by simp)
  obtain ⟨t, k', hk', s4, hV, r4, m4⟩ := verdict_run x (p3.trans (by decide)) (eY.frame (r3.mono (by decide)) fun a _ => m3' a) ans (fun i hi => (m3' _).trans (oY i hi)) hd
  have r34 := r3.trans r4 (c := bClob) (by decide) (by decide)
  have m34 : ∀ a, t.getMem a = y.getMem a := fun a => (m4 a).trans (m3' a)
  refine ⟨_, _, t, ?_, (s2.trans s3).trans s4, hV, eY.frame r34 fun a _ => m34 a, bY.frame fun a _ => m34 a,
    (m34 _).trans wy1, (m34 _).trans wy2, ?_⟩
  · change 1 + k + k' ≤ 82; omega
  · change 8 + (5 + ORACLE_QUERY_RISCV_CYCLES + (1 + cyc + k')) ≤ 248
    unfold ORACLE_QUERY_RISCV_CYCLES; omega

end ShrincsGolfCandidate.S2769.Machine.SgTop
