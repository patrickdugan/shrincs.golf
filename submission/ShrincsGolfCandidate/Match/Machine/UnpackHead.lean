import ShrincsGolfCandidate.Match.Machine.UnpackTri

/-! # Lane U: prologue, limbs and the first 17 digits (instructions 0 to 37) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-- Part of a run of bytes. -/
theorem byt_sub (sig : Sig) (j m a n : Nat) (h : a + n ≤ m) : byt sig (j + a) n = byt sig j m / 2 ^ (8 * a) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [byt, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8 * n
  · rw [decide_eq_true hi, decide_eq_true (by omega : i + 8 * a < 8 * m), Bool.true_and, Bool.true_and, Bool.true_and]
    congr 1; ring
  · simp [hi]

/-- The mixed-radix number. -/
def smallN (sig : Sig) : Nat := byt sig 2599 159
theorem smallN_lt (sig : Sig) : smallN sig < 2 ^ 1272 := byt_lt sig 2599 159

theorem limb_at (sig : Sig) (k : Nat) (hk : k < 39) : byt sig (2599 + 4 * k) 4 = smallN sig / 2 ^ (32 * k) % 2 ^ 32 := by
  rw [byt_sub sig 2599 159 (4 * k) 4 (by omega), smallN, show 8 * (4 * k) = 32 * k by ring]
theorem limb_last (sig : Sig) : byt sig 2755 3 = smallN sig / 2 ^ (32 * 39) % 2 ^ 32 := by
  have h := byt_sub sig 2599 159 156 3 (by decide)
  have hlt : smallN sig / 2 ^ 1248 < 2 ^ 24 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact smallN_lt sig
  rw [show 2755 = 2599 + 156 from rfl, h]
  change smallN sig / 2 ^ 1248 % 2 ^ 24 = smallN sig / 2 ^ 1248 % 2 ^ 32
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

/-! ### Prologue and limbs: 0 to 16 -/

shrincs_block hA := symRun {} (ucut 0 4) (PU 0) 19
shrincs_block hB := symRun {} (ucut 4 2) (PU 4) 19
shrincs_block hC := symRun {} (ucut 6 3) (PU 6) 19
shrincs_block hD := symRun {} (ucut 9 2) (PU 9) 19
shrincs_block hE := symRun {} (ucut 11 5) (PU 11) 19

/-- The first `k` limbs are in memory. -/
def Lims (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1800 + 8 * i)) = BitVec.ofNat 64 (N / 2 ^ (32 * i) % 2 ^ 32)

structure LimI (s0 : MachineState) (sp : Nat) (sig : Sig) (k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 39 then 4 else 9)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 (0x1800 + 8 * k)
  s2 : t.getReg .x18 = 0x1938#64
  lims : Lims t (smallN sig) k

/-- A store of one limb extends `Lims`. -/
theorem Lims.store {t u : MachineState} {N k : Nat} (h : Lims t N k) (hk : k < 41)
    (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (N / 2 ^ (32 * k) % 2 ^ 32) else t.getMem x) : Lims u N (k + 1) := fun i hi => by
  rw [hm]
  by_cases hik : i = k
  · subst hik; rw [if_pos rfl]
  · rw [if_neg (by rw [onat_inj] <;> omega), h i (by omega)]

theorem store_frame {t u : MachineState} {p : Nat} {v : Word} (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 p then v else t.getMem x) (hp : p < 2 ^ 63) :
    MemEqOutside [(p, p + 8)] t u := fun x hx => by
  have := hx _ List.mem_cons_self
  rw [hm, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)]

theorem prologue (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t, Go 4 s t ∧ LimI s (s.getReg .x2).toNat sig 0 t := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffa70 := by unfold RO_R0 at hhi; omega
  have e2 : s.getReg .x2 = BitVec.ofNat 64 (s.getReg .x2).toNat := by simp
  generalize hS : (s.getReg .x2).toNat = sp at *
  have g := go_sym hA 4 (by decide) (by decide) s hpc (by simp [Result.obligs, hA.res, Oblig.all])
  have hm : ∀ x, (hA.res.toState s).getMem x = s.getMem x := fun _ => rfl
  have hk : RegsPreserved [.x8, .x9, .x18] s (hA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨?_, ?_, ?_, ?_, (hk _ (by decide)).trans hgp, (hk _ (by decide)).trans htp, fun a _ => hm a⟩, rfl, ?_, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  · rw [← hsig]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD _ 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte
    rw [hm]
  · intro k hk
    have e : (roWords.drop 72 |>.take 17).getD k 0 = ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 := by rw [roWords_head]
    have e' : ∀ k < 17, (roWords.drop 72 |>.take 17).getD k 0 = roWords.getD (72 + k) 0 ∧
        ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 = BitVec.ofNat 64 (smallRad.getD k 0) := by decide +kernel
    rw [(e' k hk).1, (e' k hk).2, ← hro (72 + k) (by omega)] at e
    rw [← e, show RODATA_LO + 8 * (72 + k) = RO_HEAD + 8 * k by unfold RODATA_LO RO_HEAD; omega, hm]
  · exact (hk .x2 (by decide)).trans e2
  · exact hm _
  · simp only [Result.toState_getReg, hA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl

theorem lim_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {k : Nat} (hk : k < 39) (s : MachineState)
    (h : LimI s0 sp sig k s) : ∃ t, Go 33 s t ∧ LimI s0 sp sig (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym hB 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hB.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x11] s (hB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hB.res.toState s).getReg .x1 = PU 6 := rfl
  have e8 : (hB.res.toState s).getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k) := h.s0
  have e11 : (hB.res.toState s).getReg .x11 = BitVec.ofNat 64 4 := rfl
  have p1 : (hB.res.toState s).pc = VF_PC_load_le_bytes + 4#64 := rfl
  generalize hB.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, w8, k2, m2⟩ := call_llb_r3 t1 p1 sig f1.raw _ 4 (by decide) (by decide) (by omega) e8 e11
  rw [e1] at p2
  rw [show 2679 + 4 * k - 80 = 2599 + 4 * k by omega, limb_at sig k hk] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h18 := (k12 .x18 (by decide)).trans h.s2
  have g3 := go_sym hC 3 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * k) % 2 ^ 32) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hC.res, memEval, Addr.eval, E.eval, h9, v2, BitVec.add_zero]
  have k3 : RegsPreserved [.x9] t2 (hC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hu : (BitVec.ofNat 64 (0x1800 + 8 * k + 8)).ult 0x1938#64 = decide (0x1800 + 8 * k + 8 < 0x1938) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame hm (by omega)) ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hC.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 39
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [(k3 _ (by decide)).trans w8]; congr 1
  · simp only [Result.toState_getReg, hC.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]; congr 1
  · exact (k3 _ (by decide)).trans h18
  · exact Lims.store (fun i hi => (m12 _).trans (h.lims i hi)) (by omega) hm

/-! ### The first 17 digits: 17 to 24 -/

shrincs_block hF := symRun {} (ucut 16 2) (PU 16) 19
shrincs_block hG := symRun {} (ucut 18 4) (PU 18) 19
shrincs_block hH := symRun {} (ucut 22 2) (PU 22) 19

structure HeadI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 17 then 16 else 22)
  s1 : t.getReg .x9 = 0x1a88#64
  s2 : t.getReg .x18 = BitVec.ofNat 64 (RO_HEAD + 8 * k)
  s3 : t.getReg .x19 = 0x1a00#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * k)
  limbs : LimbsInMem t 40 (N / preRad k)
  digs : Digs t N k

/-- Last limb, constants of the next loop. -/
theorem lim_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState)
    (h : LimI s0 sp sig 39 s) : ∃ t, Go 30 s t ∧ HeadI s0 sp sig (smallN sig) 0 t := by
  have hpc : s.pc = PU 9 := h.pc
  have g1 := go_sym hD 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hD.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x11] s (hD.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hD.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hD.res.toState s).getReg .x1 = PU 11 := rfl
  have e8 : (hD.res.toState s).getReg .x8 = BitVec.ofNat 64 2835 := h.s0
  have e11 : (hD.res.toState s).getReg .x11 = BitVec.ofNat 64 3 := rfl
  have p1 : (hD.res.toState s).pc = VF_PC_load_le_bytes + 4#64 := rfl
  generalize hD.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, _, k2, m2⟩ := call_llb_r3 t1 p1 sig f1.raw _ 3 (by decide) (by decide) (by omega) e8 e11
  rw [e1] at p2
  rw [show 2835 - 80 = 2755 from rfl, limb_last sig] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h9 : t2.getReg .x9 = 6456#64 := (k12 .x9 (by decide)).trans h.s1
  have h4 : t2.getReg .x4 = 0x1000000#64 := (k12 .x4 (by decide)).trans h.fr.tp
  have g3 := go_sym hE 5 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, and_true]; decide)
  have hm : ∀ x, (hE.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * 39) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * 39) % 2 ^ 32) else t2.getMem x :=
    fun x => by
      simp only [Result.toState_getMem, hE.res, memEval, Addr.eval, E.eval, h9, v2]
      rfl
  have k3 : RegsPreserved [.x9, .x18, .x19, .x21] t2 (hE.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hL : Lims (hE.res.toState t2) (smallN sig) 40 := Lims.store (k := 39) (fun i hi => (m12 _).trans (h.lims i hi)) (by decide) hm
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, rfl, ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega)⟩
  · refine (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame hm (by decide)) ?_
    simp only [List.mem_singleton, forall_eq]; decide
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h4]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · rw [show preRad 0 = 1 from rfl, Nat.div_one]
    refine ⟨lt_trans (smallN_lt sig) (Nat.pow_lt_pow_right (by decide) (by decide)), fun i hi => ?_⟩
    rw [← hL i hi]; congr 1; exact bv_ofNat_add _ _

theorem shl3 (k : Nat) : BitVec.ofNat 64 k <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem head_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 17) (s : MachineState)
    (h : HeadI s0 sp sig N k s) : ∃ t, Go 572 s t ∧ HeadI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have hro := h.fr.ro k hk
  have g1 := go_sym hF 2 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, hF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s2, BitVec.add_zero, and_true]
    exact valid8 (by unfold RO_HEAD; omega) (by unfold RO_HEAD; omega))
  have k1 : RegsPreserved [.x1, .x10] s (hF.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hF.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (hF.res.toState s).getReg .x1 = PU 18 := rfl
  have e10 : (hF.res.toState s).getReg .x10 = BitVec.ofNat 64 (smallRad.getD k 0) := by
    simp only [Result.toState_getReg, hF.res, RegFile.get, E.eval, h.s2, hro]
  have p1 : (hF.res.toState s).pc = VF_PC_divmod_limbs32 := rfl
  generalize hF.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, l2, k2, m2⟩ := call_dml_r3 t1 p1 (N / preRad k) _ (headRad_pos k hk).1 (headRad_pos k hk).2
    ⟨h.limbs.1, fun i hi => by rw [m1]; exact h.limbs.2 i hi⟩ e10
  rw [e1] at p2
  rw [dig_next N (by omega)] at l2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : MemEqOutside [(0x1800, 0x1940)] s t2 := fun a ha => (m2 a ha).trans (m1 a)
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h18 := (k12 .x18 (by decide)).trans h.s2
  have h19 := (k12 .x19 (by decide)).trans h.s3
  have h21 := (k12 .x21 (by decide)).trans h.s5
  have g3 := go_sym hG 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hG.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1a00 + 8 * k) then BitVec.ofNat 64 (dig N k) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hG.res, memEval, Addr.eval, E.eval, h21, v2, BitVec.add_zero, dig]
  have k3 : RegsPreserved [.x18, .x21] t2 (hG.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 := store_frame hm (by omega)
  have hu : (BitVec.ofNat 64 (0x1a00 + 8 * k + 8)).ult 0x1a88#64 = decide (0x1a00 + 8 * k + 8 < 0x1a88) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, (k3 _ (by decide)).trans h9, ?_, (k3 _ (by decide)).trans h19, ?_, ?_, fun i hi => ?_⟩
  · refine (h.fr.next hsp k12 (by decide) m12 (by simp)).next hsp k3 (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hG.res, E.eval, CmpOp.eval, BinOp.eval, h21, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 17
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h18, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]; congr 1
  · refine l2.of_memEqOutside (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [hm]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl]
    · rw [if_neg (by rw [onat_inj] <;> omega)]
      exact (h.digs.keep (by omega) m12 (by simp)) i (by omega)

theorem head_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : HeadI s0 sp sig N 17 s) : ∃ t, Go 2 s t ∧ TriI s0 sp sig N 0 t := by
  have hpc : s.pc = PU 22 := h.pc
  have g := go_sym hH 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hH.res, Oblig.all])
  have k1 : RegsPreserved [.x9, .x20] s (hH.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hH.res.toState s).getMem a = s.getMem a := fun a => rfl
  refine ⟨_, g, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp), rfl, ?_, (k1 _ (by decide)).trans h.s3, rfl,
    (k1 _ (by decide)).trans h.s5, h.limbs, h.digs⟩
  simp only [Result.toState_getReg, hH.res, RegFile.get, E.eval, BinOp.eval, h.s5]; rfl

/-- From the entry to the rejection test. -/
theorem digits_run (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t, Go 44087 s t ∧ TriI s (s.getReg .x2).toNat sig (smallN sig) 56 t := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := prologue s hpc hgp htp sig hro hsig hsp hhi
  obtain ⟨t2, g2, i2⟩ := Go.loop (n := 39) (a := 33) (fun _ hi s hs => lim_step hsp' hi s hs) i1
  obtain ⟨t3, g3, i3⟩ := lim_end hsp' t2 i2
  obtain ⟨t4, g4, i4⟩ := Go.loop (n := 17) (a := 572) (fun _ hi s hs => head_step hsp' hi s hs) i3
  obtain ⟨t5, g5, i5⟩ := head_end hsp' t4 i4
  obtain ⟨t6, g6, i6⟩ := tri_loop hsp' t5 i5
  exact ⟨t6, ((((g1.trans g2).trans g3).trans g4).trans g5 |>.trans g6).mono (by decide), i6⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU
