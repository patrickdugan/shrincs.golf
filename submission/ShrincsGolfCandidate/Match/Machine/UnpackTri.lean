import ShrincsGolfCandidate.Match.Machine.UnpackBase

/-! # Lane U: the digits of the mixed-radix number, and the rejection test -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Numbers -/

/-- Product of the first `i` radices. -/
def preRad (i : Nat) : Nat := (smallRad.take i).prod
/-- Digits of `N`. -/
def dig (N i : Nat) : Nat := N / preRad i % smallRad.getD i 0

theorem decode_getD : ∀ (rs : List Nat) (v i : Nat), i < rs.length → (FracCodec.decode rs v).getD i 0 = v / (rs.take i).prod % rs.getD i 0
  | [], _, _, h => absurd h (by simp)
  | r :: rs, v, 0, _ => by simp
  | r :: rs, v, i + 1, h => by
    rw [FracCodec.decode_cons, List.getD_cons_succ, decode_getD rs (v / r) i (by simpa using h), List.take_succ_cons, List.prod_cons, List.getD_cons_succ,
      Nat.div_div_eq_div_mul]

theorem dig_eq (N : Nat) {i : Nat} (h : i < 185) : (FracCodec.decode smallRad N).getD i 0 = dig N i :=
  decode_getD _ _ _ (by rw [smallRad_length]; exact h)

theorem preRad_succ {i : Nat} (h : i < 185) : preRad (i + 1) = preRad i * smallRad.getD i 0 := by
  have h' : i < smallRad.length := by rw [smallRad_length]; exact h
  rw [preRad, preRad, List.take_add_one, List.getElem?_eq_getElem h', Option.toList_some, List.prod_append, List.prod_singleton,
    List.getD_eq_getElem _ _ h']

theorem dig_next (N : Nat) {i : Nat} (h : i < 185) : N / preRad i / smallRad.getD i 0 = N / preRad (i + 1) := by
  rw [preRad_succ h, Nat.div_div_eq_div_mul]

theorem triRad_eq : ∀ k < 56, smallRad.getD (17 + 3 * k) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 1) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 2) 0 = 135 := by
  decide +kernel
theorem headRad_pos : ∀ k < 17, 0 < smallRad.getD k 0 ∧ smallRad.getD k 0 < 2 ^ 32 := by decide +kernel
theorem smallRad_big : 2 ^ 1272 < 2 ^ 32 * smallRad.prod := by decide +kernel
theorem preRad_all : preRad 185 = smallRad.prod := by
  rw [preRad, List.take_of_length_le (by rw [smallRad_length])]

/-- The three digits of one division by `135 ^ 3`. -/
theorem tri_math (N k : Nat) (hk : k < 56) :
    let q := N / preRad (17 + 3 * k) % 2460375
    q % 135 = dig N (17 + 3 * k) ∧ q / 135 % 135 = dig N (17 + 3 * k + 1) ∧ q / 135 / 135 = dig N (17 + 3 * k + 2) ∧
      N / preRad (17 + 3 * k) / 2460375 = N / preRad (17 + 3 * (k + 1)) := by
  intro q
  obtain ⟨e0, e1, e2⟩ := triRad_eq k hk
  have n0 := dig_next N (i := 17 + 3 * k) (by omega)
  have n1 := dig_next N (i := 17 + 3 * k + 1) (by omega)
  have n2 := dig_next N (i := 17 + 3 * k + 2) (by omega)
  rw [e0] at n0; rw [e1] at n1; rw [e2] at n2
  have n3 : preRad (17 + 3 * (k + 1)) = preRad (17 + 3 * k + 2 + 1) := rfl
  rw [dig, dig, dig, e0, e1, e2, n3, ← n2, ← n1, ← n0]
  simp only [q]
  generalize N / preRad (17 + 3 * k) = x
  omega

/-- The program rejects exactly the numbers that the definition rejects: the last quotient fits one limb. -/
theorem reject_iff {N : Nat} (hN : N < 2 ^ 1272) : N / preRad 185 % 2 ^ 32 = 0 ↔ N < smallRad.prod := by
  have hb := smallRad_big
  rw [preRad_all]
  have hp : 0 < smallRad.prod := by omega
  have h2 : N / smallRad.prod < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_zero_iff]
  omega

/-! ### The triples: 25 to 36 -/

/-- Digits `0 .. k - 1` in memory. -/
def Digs (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs.keep {t u : MachineState} {N k : Nat} (h : Digs t N k) (hk : k ≤ 185) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * k ≤ r.1) : Digs u N k := fun i hi => by
  rw [← h i hi]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

shrincs_block tC := symRun {} (ucut 24 3) (PU 24) 9
shrincs_block tD := symRun {} (ucut 27 9) (PU 27) 19

structure TriI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 56 then 24 else 36)
  s1 : t.getReg .x9 = 0x1fc8#64
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = 135#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * (17 + 3 * k))
  limbs : LimbsInMem t 40 (N / preRad (17 + 3 * k))
  digs : Digs t N (17 + 3 * k)

theorem tri_post (a p k : Nat) (ha : a < 2 ^ 64) (hk : k < 56) (hp : p = 0x1a00 + 8 * (17 + 3 * k)) (r : Nat) (hr : 0 < r ∧ r < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = PU 27) (h9 : s.getReg .x9 = 0x1fc8#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 r) (h21 : s.getReg .x21 = BitVec.ofNat 64 p) :
    ∃ t, Go 21 s t ∧ t.pc = PU (if k + 1 < 56 then 24 else 36) ∧ t.getReg .x21 = BitVec.ofNat 64 (p + 24) ∧
      RegsPreserved [.x6, .x10, .x21] s t ∧ MemEqOutside [(p, p + 24)] s t ∧ t.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 (a % r) ∧
      t.getMem (BitVec.ofNat 64 (p + 8)) = BitVec.ofNat 64 (a / r % r) ∧ t.getMem (BitVec.ofNat 64 (p + 16)) = BitVec.ofNat 64 (a / r / r) := by
  have hq : a / r < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have g := go_sym tD 21 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, tD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, bv_ofNat_add, and_true, BitVec.add_zero]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have hu : (BitVec.ofNat 64 (p + 24)).ult 0x1fc8#64 = decide (p + 24 < 0x1fc8) := onat_ult (by omega) (by decide)
  have hmem : ∀ x, (tD.res.toState s).getMem x = if x = BitVec.ofNat 64 (p + 16) then BitVec.ofNat 64 (a / r / r) else
      if x = BitVec.ofNat 64 (p + 8) then BitVec.ofNat 64 (a / r % r) else if x = BitVec.ofNat 64 p then BitVec.ofNat 64 (a % r) else s.getMem x := fun x => by
    simp only [Result.toState_getMem, tD.res, memEval, Addr.eval, E.eval, BinOp.eval, h21, h20, h10, bv_ofNat_add, BitVec.add_zero,
      rv64_divu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat (a / r) r hq hr.1 hr.2, rv64_divu_ofNat (a / r) r hq hr.1 hr.2]
  refine ⟨_, g, ?_, ?_, SymState.regsPreserved (by decide) s _, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, tD.res, E.eval, CmpOp.eval, BinOp.eval, h21, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 56
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, tD.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hmem, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_pos rfl]

theorem tri_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 56) (s : MachineState)
    (h : TriI s0 sp sig N k s) : ∃ t, Go 590 s t ∧ TriI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g2 := go_sym tC 3 (by decide) (by decide) s hpc (by simp [Result.obligs, tC.res, Oblig.all])
  have k2 : RegsPreserved [.x1, .x10] s (tC.res.toState s) := SymState.regsPreserved (by decide) s _
  have m2 : ∀ a, (tC.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (tC.res.toState s).getReg .x1 = PU 27 := rfl
  have e10 : (tC.res.toState s).getReg .x10 = BitVec.ofNat 64 2460375 := rfl
  have p2 : (tC.res.toState s).pc = VF_PC_divmod_limbs32 := rfl
  generalize tC.res.toState s = t2 at *
  obtain ⟨t3, g3, p3, v3, l3, k3, m3⟩ := call_dml_r3 t2 p2 (N / preRad (17 + 3 * k)) _ (by decide) (by decide)
    ⟨h.limbs.1, fun i hi => by rw [m2]; exact h.limbs.2 i hi⟩ e10
  rw [e1] at p3
  obtain ⟨t4, g4, p4, v21, k4, m4, d0, d1, d2⟩ := tri_post _ _ k (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hk rfl 135 (by decide) t3 p3
    (by rw [k3 _ (by decide), k2 _ (by decide), h.s1]) v3
    (by rw [k3 _ (by decide), k2 _ (by decide), h.s4]) (by rw [k3 _ (by decide), k2 _ (by decide), h.s5])
  obtain ⟨q0, q1, q2, q3⟩ := tri_math N k hk
  have m13 : MemEqOutside [(0x1800, 0x1940)] s t3 := fun a ha => by rw [m3 a ha, m2]
  have k13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29] s t3 := k2.trans k3 (by decide) (by decide)
  have f3 := h.fr.next hsp k13 (by decide) m13 (by simp)
  refine ⟨t4, ((g2.trans g3).trans g4).mono (by decide), ?_, p4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine f3.next hsp k4 (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [k4 _ (by decide), k13 _ (by decide), h.s1]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s3]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s4]
  · rw [v21]; congr 1
  · rw [← q3]
    refine l3.of_memEqOutside (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · have hd : Digs t4 N (17 + 3 * k) := (h.digs.keep (by omega) m13 (by simp)).keep (by omega) m4 (by simp)
    intro i hi
    rcases (show i < 17 + 3 * k ∨ i = 17 + 3 * k ∨ i = 17 + 3 * k + 1 ∨ i = 17 + 3 * k + 2 by omega) with h | rfl | rfl | rfl
    · exact hd i h
    · rw [d0, q0]
    · rw [← q1, ← d1]; congr 2
    · rw [← q2, ← d2]; congr 2

theorem tri_loop {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : TriI s0 sp sig N 0 s) : ∃ t, Go 33040 s t ∧ TriI s0 sp sig N 56 t :=
  Go.loop (n := 56) (a := 590) (fun _ hi s hs => tri_step hsp hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU
