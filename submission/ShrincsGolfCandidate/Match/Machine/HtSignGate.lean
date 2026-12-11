import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.SgSave

/-!
# Entry and exit of `ht_sign`: `EntrySpec` and `ExitSpec`
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Tools -/

macro "evr" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all,
    Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

/-- Words written to one range. -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

theorem hs_stepsA (i n : Nat) {r : Result} (h : symRun { noAlias := true } (hsC i n) (hsP i) 60 = some r) (hin : hsIdx i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign (hsIdx i) n hin) s hpc ho

/-! ### Entry and exit -/

shrincs_block c0 := symRun { noAlias := true } (hsC 2 13) (hsP 2) 60
shrincs_block c20 := symRun {} (hsC 174 2) (hsP 174) 60
shrincs_block c21 := symRun {} CODE_restore SG_PC_restore 60

theorem spk (F k : Nat) : BitVec.ofNat 64 (F + 224) + BitVec.ofNat 64 (18446744073709551392 + k) = BitVec.ofNat 64 (F + k) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add (n := 64) 18446744073709551392 k, BitVec.ofNat_add (n := 64) F k, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 224),
    show BitVec.ofNat 64 224 + BitVec.ofNat 64 18446744073709551392 = 0#64 by decide, BitVec.zero_add]

theorem entry_run {s : MachineState} {F : Nat} {msg : Node × Node} (hpc : s.pc = SG_PC_ht_sign) (hgp : s.getReg .x3 = 0x1000#64) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224))
    {d : Nat} (hd : d ≤ 6) (hu : s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d) (hF0 : 0x200000 ≤ F)
    (hL : NodeRegs s .x10 .x11 .x12 msg.1) (hR : NodeRegs s .x13 .x14 .x15 msg.2) :
    ∃ t, Steps signImage s 29 29 t ∧ t.pc = hsP 15 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ FM t F msg ∧ PT t F d ∧
      RegsPreserved [.x2, .x5, .x6, .x20, .x29] s t ∧ MemEqOutside [(F, F + 168)] s t := by
  -- words 0, 1: `addi sp, sp, -224; jal t4, save`: the shared save block stores `s11 .. s0, ra` (`SgSave`).
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨u, su, pu, u2, ur, us, um⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_sign 0 2 (by decide +kernel)) 0 (by decide)
    0xf20#12 2820#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 224 _ h2 (by decide) (by decide) (by omega)) hF8 (by rw [hms]; omega)
  have uR : ∀ r, r ≠ .x2 → r ≠ .x29 → u.getReg r = s.getReg r := ur
  have g0 : u.getMem (BitVec.ofNat 64 F) = s.getReg .x1 := by
    have h := SgSave.slot_at us 12 0 (by decide) (by decide) rfl; rw [Nat.add_zero] at h; exact h
  have g1 : u.getMem (BitVec.ofNat 64 (F + 8)) = s.getReg .x8 := SgSave.slot_at us 11 8 (by decide) (by decide) rfl
  have g2 : u.getMem (BitVec.ofNat 64 (F + 16)) = s.getReg .x9 := SgSave.slot_at us 10 16 (by decide) (by decide) rfl
  have g3 : u.getMem (BitVec.ofNat 64 (F + 24)) = s.getReg .x18 := SgSave.slot_at us 9 24 (by decide) (by decide) rfl
  have g4 : u.getMem (BitVec.ofNat 64 (F + 32)) = s.getReg .x19 := SgSave.slot_at us 8 32 (by decide) (by decide) rfl
  have g5 : u.getMem (BitVec.ofNat 64 (F + 40)) = s.getReg .x20 := SgSave.slot_at us 7 40 (by decide) (by decide) rfl
  have g6 : u.getMem (BitVec.ofNat 64 (F + 48)) = s.getReg .x21 := SgSave.slot_at us 6 48 (by decide) (by decide) rfl
  have g7 : u.getMem (BitVec.ofNat 64 (F + 56)) = s.getReg .x22 := SgSave.slot_at us 5 56 (by decide) (by decide) rfl
  have g8 : u.getMem (BitVec.ofNat 64 (F + 64)) = s.getReg .x23 := SgSave.slot_at us 4 64 (by decide) (by decide) rfl
  have g9 : u.getMem (BitVec.ofNat 64 (F + 72)) = s.getReg .x24 := SgSave.slot_at us 3 72 (by decide) (by decide) rfl
  have g10 : u.getMem (BitVec.ofNat 64 (F + 80)) = s.getReg .x25 := SgSave.slot_at us 2 80 (by decide) (by decide) rfl
  have g11 : u.getMem (BitVec.ofNat 64 (F + 88)) = s.getReg .x26 := SgSave.slot_at us 1 88 (by decide) (by decide) rfl
  have g12 : u.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x27 := SgSave.slot_at us 0 96 (by decide) (by decide) rfl
  have uo : MemEqOutside [(F, F + 104)] s u := SgSave.save_out (by omega) um 104 (by decide)
  have u10 := uR .x10 (by decide) (by decide); have u11 := uR .x11 (by decide) (by decide); have u12 := uR .x12 (by decide) (by decide)
  have u13 := uR .x13 (by decide) (by decide); have u14 := uR .x14 (by decide) (by decide); have u15 := uR .x15 (by decide) (by decide)
  have ac : ∀ k : Nat, k % 8 = 0 → k < 184 → accessValid (BitVec.ofNat 64 (F + k)) 8 = true := fun k h1 h2 => accN0 (by omega) (by omega)
  have hi64 : F + 168 < 2 ^ 64 := by omega
  have q : ∀ i j : Nat, i < 200 → j < 200 → (BitVec.ofNat 64 (F + i) = BitVec.ofNat 64 (F + j) ↔ i = j) := fun i j hi hj =>
    ⟨fun h => by by_contra hne; exact ofNat_ne (by omega) (by omega) (by omega) h, fun h => by rw [h]⟩
  have q0 : ∀ j : Nat, 0 < j → j < 200 → (BitVec.ofNat 64 F = BitVec.ofNat 64 (F + j)) = False := fun j h0 hj => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have z : ∀ k : Nat, k < 200 → (4376#64 = BitVec.ofNat 64 (F + k)) = False := fun k hk => eq_false (ofNat_ne (a := 4376) (by decide) (by omega) (by omega))
  have z' : ∀ k : Nat, k < 200 → (BitVec.ofNat 64 (F + k) = 4376#64) = False := fun k hk => eq_false (ofNat_ne (b := 4376) (by omega) (by decide) (by omega))
  have az : accessValid 4376#64 8 = true := by decide
  have hu' : u.getMem 4376#64 = BitVec.ofNat 64 d := by
    rw [uo _ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; rw [show (4376#64 : Word).toNat = 4376 from rfl]; omega]; exact hu
  have u3 := (uR .x3 (by decide) (by decide)).trans hgp
  have st := hs_stepsA 2 13 c0 (by decide) u (pu.trans (by decide)) (by
    simp only [Result.obligs, c0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u2, u3, bv_ofNat_add, Nat.reduceAdd]
    simp [ac, z, z', az])
  refine ⟨_, Steps.of_eq (su.trans st) rfl rfl, by simp only [Result.toState_pc, c0.res, E.eval]; decide, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, c0.res, RegFile.get, E.eval, BinOp.eval, u2]
  · intro i hi
    interval_cases i <;>
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, bv_ofNat_add,
        Nat.mul_zero, Nat.add_zero, BitVec.add_zero, Nat.reduceMul, Nat.reduceAdd] <;> simp [q, q0, svR, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]
  · constructor <;>
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, bv_ofNat_add, Nat.reduceAdd] <;>
      simp [q, u10, u11, u12, u13, u14, u15, hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2]
  · rw [PT]
    simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, u3, bv_ofNat_add, Nat.reduceAdd, hu']
    interval_cases d <;> simp [mnodeA]
  · have rsu : RegsPreserved [.x2, .x29] s u := fun r hr => uR r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
    have rut : RegsPreserved [.x5, .x6, .x20] u (c0.res.toState u) := SymState.regsPreserved rfl u _
    exact rsu.trans rut (by decide) (by decide)
  · intro a ha
    have ha' := ha _ List.mem_cons_self; simp only at ha'
    have k : ∀ n : Nat, n < 168 → a ≠ BitVec.ofNat 64 (F + n) := fun n hn e => by
      rw [e, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega
    have k0 : a ≠ BitVec.ofNat 64 F := by simpa using k 0 (by decide)
    have : (c0.res.toState u).getMem a = u.getMem a := by
      simp only [Result.toState_getMem, c0.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, bv_ofNat_add, Nat.reduceAdd]
      simp [k, k0]
    rw [this, uo a fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; dsimp only; rcases ha' with h | h <;> [left; right] <;> omega]

theorem exit_run {s0 s : MachineState} {F : Nat} (hpc : s.pc = hsP 174) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 224))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hs : Sv s0 s F) (hr : RegsPreserved (.x2 :: allClob) s0 s) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, st, pt, v5, r1, m1⟩ : ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_restore ∧ t.getReg .x5 = BitVec.ofNat 64 (F + 224) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    ⟨_, hs_steps 174 2 c20 (by decide) s hpc (by simp [Result.obligs, c20.res, Oblig.all]), by simp only [Result.toState_pc, c20.res, E.eval], by evr [c20.res, h2],
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have h2' : t.getReg .x2 = BitVec.ofNat 64 F := (r1 _ (by decide)).trans h2
  have hs' : Sv s0 t F := fun i hi => (m1 _).trans (hs i hi)
  have g := fun i hi => hs' i hi
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
  have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide); have g9 := g 9 (by decide); have g10 := g 10 (by decide); have g11 := g 11 (by decide)
  have g12 := g 12 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have su := symRun_sound c21 codeAt_SG_restore t pt (by
    evr [c21.res, h2']
    repeat' first | trivial | exact accN0 (by omega) (by omega) | refine ⟨?_, ?_⟩)
  have hp : RegsPreserved (.x2 :: .x5 :: svR) t (c21.res.toState t) := SymState.regsPreserved rfl t _
  refine ⟨_, st.trans su, ?_, (hp _ (by decide)).trans (r1 _ (by decide)), ?_, fun a => (SymState.memEq_of_nil rfl t _ a).trans (m1 a)⟩
  · evr [c21.res, h2', g0]; rfl
  · intro r hrc
    by_cases hm : r ∈ Reg.x2 :: svR
    · simp only [svR, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · evr [c21.res, v5, h0]
      · exact absurd (by decide) hrc
      all_goals evr [c21.res, h2', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]; rfl
    · have h5 : r ≠ .x5 := by rintro rfl; exact hrc (by decide)
      have hn : r ∉ Reg.x2 :: .x5 :: svR := by simp only [List.mem_cons, not_or] at hm ⊢; exact ⟨hm.1, h5, hm.2⟩
      rw [hp r hn, r1 r (by simpa using h5), hr r ?_]
      revert hrc hm; cases r <;> decide

end TR

theorem entrySpec : EntrySpec := fun _ _ _ _ hF hpc hgp h2 hd hu hL hR => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.entry_run hpc hgp hF.f8 (by omega) h2 hd hu (by omega) hL hR

theorem exitSpec : ExitSpec := fun _ _ _ hF hpc h0 h2 hs hr => by
  obtain ⟨h1, h3, h4⟩ := hF.num
  exact TR.exit_run hpc hF.f8 (by omega) h0 h2 hs hr

end ShrincsGolfCandidate.S2769.Machine.HtS
