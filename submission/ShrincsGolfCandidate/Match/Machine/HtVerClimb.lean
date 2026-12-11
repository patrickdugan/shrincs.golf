import ShrincsGolfCandidate.Match.Machine.HtVerPath

/-! # `ht_verify`: the climb to the top of a tree -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

shrincs_block b174 := symRun { noAlias := true } (sl 118 2) (pcv 118) 60
shrincs_block b176 := symRun { noAlias := true } (sl 120 1) (pcv 120) 60
shrincs_block b194 := symRun { noAlias := true } (sl 121 11) (pcv 121) 60
shrincs_block b206 := symRun { noAlias := true } (sl 132 1) (pcv 132) 60
shrincs_block b207 := symRun { noAlias := true } (sl 133 4) (pcv 133) 60

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

/-- The loop runs while the height is below this. -/
def climbN (l : Nat) : Nat := if l = 3 then 9 else htHeight l - 1
theorem climbN_le : ∀ l < 4, climbN l ≤ 9 := by decide

/-- Where the loop is at height `k`. -/
def atPc (l k : Nat) : Word := if k < climbN l then pcv 118 else pcv 137

/-- Node `cur` of height `k` in layer `l`; its sibling is in slot `P`, and `nc` is the nonce of the node above. -/
structure Nd (s0 : MachineState) (l tree lf P k idx nc : Nat) (cur : Node) (s : MachineState) : Prop where
  lr : LR s0 l tree lf s
  x20 : s.getReg .x20 = nodeLo0 cur
  x21 : s.getReg .x21 = nodeLo1 cur
  hb : nodeHiBit cur = 0
  x22 : s.getReg .x22 = BitVec.ofNat 64 nc <<< 33
  x23 : s.getReg .x23 = BitVec.ofNat 64 (climbN l)
  x24 : s.getReg .x24 = BitVec.ofNat 64 (mnodeA P)
  x25 : s.getReg .x25 = BitVec.ofNat 64 idx
  x26 : s.getReg .x26 = BitVec.ofNat 64 k

/-- Left and right child into the argument registers (via `vf_sib_ht`). -/
theorem children {s : MachineState} {A l tree lf P k idx nc : Nat} {cur sib : Node} (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 120)
    (hi : idx < 2 ^ 64) (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    ∃ t n, n ≤ 24 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 121 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur sib).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur sib).2 ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ ([.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29] : List Reg), r ∈ ([.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29] : List Reg) := fun _ h => h
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
  have e24 : BitVec.ofNat 64 A + 24#64 = BitVec.ofNat 64 (A + 24) := bv_ofNat_add _ _
  have v0 := ofNat_valid (a := A) h8 (by omega)
  have v8 := ofNat_valid (a := A + 8) (by omega) (by omega)
  have v24 := ofNat_valid (a := A + 24) (by omega) (by omega)
  obtain ⟨g0, g8, gh⟩ := hs
  have s1 := stp b176 (by decide) s hpc (by simp [Result.obligs, b176.res, Oblig.all])
  have p1 : (b176.res.toState s).pc = VF_PC_vf_sib_ord := rfl
  have r1 : RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29] s (b176.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b176.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u29 : (b176.res.toState s).getReg .x29 = pcv 121 := rfl
  have u5 : (b176.res.toState s).getReg .x5 = BitVec.ofNat 64 A := hx5
  have u25 : (b176.res.toState s).getReg .x25 = BitVec.ofNat 64 idx := H.x25
  have u20 : (b176.res.toState s).getReg .x20 = nodeLo0 cur := H.x20
  have u21 : (b176.res.toState s).getReg .x21 = nodeLo1 cur := H.x21
  generalize b176.res.toState s = u at *
  obtain ⟨t, n2, hn2, s2, p2, o1, o2, r2, m2⟩ := FtsVerP.vf_sib_ht_spec u p1 idx hi (BitVec.ofNat 64 A) cur sib u5 u25 u20 u21 H.hb
    v0 (e8.symm ▸ v8) (e24.symm ▸ v24) (by rw [e24, m1, m1]; exact g0) (by rw [e8, m1]; exact g8) gh
  exact ⟨t, 1 + n2, by omega, s1.trans s2, p2.trans (by rw [u29]; decide), o1, o2, r1.trans r2 hid (by decide), fun a => (m2 a).trans (m1 a)⟩

theorem hdr_node (l idx k nc : Nat) (hl : l < 4) (hi : idx < 1024) (hk : k < 9) (hn : nc < 128) :
    (((((BitVec.ofNat 64 l <<< 12) ||| 512#64) ||| (BitVec.ofNat 64 (idx / 2) <<< 16)) ||| (BitVec.ofNat 64 k <<< 28)) ||| (BitVec.ofNat 64 nc <<< 33)) =
      packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 12) 512#64]
  rw [← hdr_nonce KIND_H_HT l (idx / 2) k nc hn]
  have hm := packHdr0_or_fields 0 KIND_H_HT l (idx / 2) k 0 (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
  rw [← hm]
  simp [KIND_H_HT, show (0#64 ||| (2#64 <<< 8) : Word) = 512#64 from rfl]

/-- Registers that one step of the climb changes. -/
abbrev bodyClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x21, .x22, .x24, .x25, .x26, .x28, .x29]

/-- One path step, with the sibling at address `A`. -/
theorem body_spec {l k idx nc A tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hnc : nc < 128)
    (H : Nd s0 l tree lf P k idx nc cur s) (hpc : s.pc = pcv 120) (hx5 : s.getReg .x5 = BitVec.ofNat 64 A) (h8 : A % 8 = 0) (hA : A + 32 ≤ 0x1000000) (hs : Sib s A cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k nc (order idx cur sib).1 (order idx cur sib).2)) 75 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf P (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 75 1) := by
  have h9 := climbN_le l hl
  have hid : ∀ r ∈ bodyClob, r ∈ bodyClob := fun _ h => h
  obtain ⟨u, n, hn, s1, p1, a1, a2, r1, m1⟩ := children H hpc (by omega) hx5 h8 hA hs
  have s2 := stp b194 (by decide) u p1 (by simp [Result.obligs, b194.res, Oblig.all])
  have r2 : RegsPreserved bodyClob s (b194.res.toState u) := r1.trans (SymState.regsPreserved (clob := [.x1, .x5, .x10, .x11, .x22, .x25]) rfl u _) (by decide) (by decide)
  have e25 : (b194.res.toState u).getReg .x25 = BitVec.ofNat 64 (idx / 2) := by
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have e10 : (b194.res.toState u).getReg .x10 = packHdr0 0 KIND_H_HT l (idx / 2) k nc 0 := by
    rw [← hdr_node l idx k nc hl hi (by omega) hnc, ← pow_one 2, ← bv_shr_ofNat_eq idx 1 (by omega), ← H.x22]
    simp only [Result.toState, SymState.toState_getReg, b194.res, RegFile.get, E.eval, BinOp.eval, r1 .x25 (by decide), H.x25, r1 .x8 (by decide), H.lr.x8,
      r1 .x26 (by decide), H.x26, r1 .x22 (by decide)]
    rfl
  have e11 : (b194.res.toState u).getReg .x11 = BitVec.ofNat 64 tree := (r1 .x18 (by decide)).trans H.lr.x18
  have a1' : NodeRegs (b194.res.toState u) .x12 .x13 .x14 _ := a1
  have a2' : NodeRegs (b194.res.toState u) .x15 .x16 .x17 _ := a2
  have m2 : ∀ a, (b194.res.toState u).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (m1 a)
  have p2 : (b194.res.toState u).pc = VF_PC_hash_merge_m := rfl
  have x1 : (b194.res.toState u).getReg .x1 = pcv 132 := rfl
  have e22 : (b194.res.toState u).getReg .x22 = 0#64 := rfl
  have e23 : (b194.res.toState u).getReg .x23 = BitVec.ofNat 64 (climbN l) := (r1 .x23 (by decide)).trans H.x23
  have e24 : (b194.res.toState u).getReg .x24 = BitVec.ofNat 64 (mnodeA P) := (r1 .x24 (by decide)).trans H.x24
  have e26 : (b194.res.toState u).getReg .x26 = BitVec.ofNat 64 k := (r1 .x26 (by decide)).trans H.x26
  have s12 := s1.trans s2
  generalize b194.res.toState u = v at *
  have hm := FtsVerP.hashMergeN_z56 v p2 ((r2 .x3 (by decide)).trans H.lr.x3) KIND_H_HT l tree (idx / 2) k nc _ _ e10 e11 a1'.1 a1'.2.1 a1'.2.2 a2'.1 a2'.2.1 a2'.2.2
  refine (SimRun.then_exists_steps (k := 20) (simPre s12 hm (Q := fun w ans c => w.pc = pcv 132 ∧ HoutAt w ans ∧ w.getMem 0x1038#64 = 0#64 ∧ RegsPreserved hashMergeMClob v w ∧
    MemEqOutside hashBufRange v w ∧ Cost c (n + 11 + 18) 1) ?_) (Q := _) ?_).conseq (by change n + 11 + 18 + 20 ≤ 75; omega) (fun _ _ _ h _ => h)
  · rintro w ans c ⟨wpc, w0, w8, w16, w24, wz56, wr, wm, rfl⟩
    refine ⟨by rw [wpc, x1]; decide, fun i hi4 => ?_, wz56, wr, wm, costMono (costAdd (costSteps _ _) (show Cost _ 18 1 from by simp [Cost, ORACLE_QUERY_RISCV_CYCLES])) le_rfl (by decide)⟩
    interval_cases i
    · simpa using w0
    · exact w8
    · exact w16
    · exact w24
  · rintro w ans c ⟨wpc, wh, wz56, wr, wm, wc⟩ _
    have s3 := stp b206 (by decide) w wpc (by simp [Result.obligs, b206.res, Oblig.all])
    have m3 : ∀ a, (b206.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have r3 : RegsPreserved [.x1] w (b206.res.toState w) := SymState.regsPreserved rfl w _
    obtain ⟨y, s4, yp, y10, y11, -, yr, ym⟩ := houtNodeM_spec codeAt_VF_hout_nodem (b206.res.toState w) rfl
      ((r3 .x3 (by decide)).trans ((wr .x3 (by decide)).trans ((r2 .x3 (by decide)).trans H.lr.x3))) ans ((m3 _).trans (by simpa using wh 0 (by decide)))
      ((m3 _).trans (wh 1 (by decide))) ((m3 _).trans (wh 2 (by decide)))
    have ry : RegsPreserved (hashMergeMClob ++ .x1 :: houtNodeC1Clob) v y := (wr.trans r3 (by decide) (by decide)).trans yr (fun _ h => h) (by decide)
    have s5 := stp b207 (by decide) y (yp.trans (show pcv 133 &&& ~~~1#64 = pcv 133 by decide)) (by simp [Result.obligs, b207.res, Oblig.all])
    have m5 : ∀ a, (b207.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
    have r5 : RegsPreserved [.x20, .x21, .x26] y (b207.res.toState y) := SymState.regsPreserved rfl y _
    have rA : RegsPreserved bodyClob s (b207.res.toState y) := (r2.trans ry hid (by decide)).trans r5 hid (by decide)
    have y26 := (ry .x26 (by decide)).trans e26
    have y23 := (ry .x23 (by decide)).trans e23
    refine ⟨_, _, _, by decide, (s3.trans s4).trans s5, ?_, ⟨H.lr.keep rA (by decide), y10, y11, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, y23,
      (ry .x24 (by decide)).trans e24, (ry .x25 (by decide)).trans e25, ?_⟩, fun i hi4 => ((m5 _).trans ((ym _).trans (m3 _))).trans (wh i hi4),
      ((m5 _).trans ((ym _).trans (m3 _))).trans wz56, rA, fun a ha => ?_, ?_⟩
    · simp only [Result.toState, SymState.toState_pc, b207.res, E.eval, BinOp.eval, CmpOp.eval, y26, y23]
      rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [decide_eq_true_eq]; rfl
    · exact ((ry .x22 (by decide)).trans e22).trans (by decide)
    · simp only [Result.toState, SymState.toState_getReg, b207.res, RegFile.get, E.eval, BinOp.eval, y26]
      exact bv_ofNat_add _ _
    · rw [m5, ym, m3, wm a ha, m2]
    · exact costMono (costAdd wc (costSteps _ _)) (by change n + 11 + 18 + (1 + 16 + 4) ≤ 75; omega) (by decide)

/-- One turn of the loop: the sibling is in slot `P`. -/
theorem turn_spec {l k idx tree lf P : Nat} {cur sib : Node} {s : MachineState} (hl : l < 4) (hk : k < climbN l) (hi : idx < 1024) (hP : P ≤ 36)
    (H : Nd s0 l tree lf P k idx 0 cur s) (hpc : s.pc = atPc l k) (hs : Sib s (mnodeA P) cur sib) :
    SimRun verifyImage s (hQuery (wireHN l tree (idx / 2) k 0 (order idx cur sib).1 (order idx cur sib).2)) 77 (fun t ans c =>
      t.pc = atPc l (k + 1) ∧ Nd s0 l tree lf (P + 1) (k + 1) (idx / 2) 0 (merkleNodeOf ans) t ∧ HoutAt t ans ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 77 1) := by
  rw [atPc, if_pos hk] at hpc
  have s1 := stp b174 (by decide) s hpc (by simp [Result.obligs, b174.res, Oblig.all])
  have r1 : RegsPreserved [.x5, .x24] s (b174.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b174.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u5 : (b174.res.toState s).getReg .x5 = BitVec.ofNat 64 (mnodeA P) := H.x24
  have u24 : (b174.res.toState s).getReg .x24 = BitVec.ofNat 64 (mnodeA (P + 1)) := by
    simp only [Result.toState, SymState.toState_getReg, b174.res, RegFile.get, E.eval, BinOp.eval, H.x24]
    exact (bv_ofNat_add _ 32).trans (congrArg _ (by unfold mnodeA; omega))
  have up : (b174.res.toState s).pc = pcv 120 := rfl
  generalize b174.res.toState s = u at *
  have H' : Nd s0 l tree lf (P + 1) k idx 0 cur u := ⟨H.lr.keep r1 (by decide), (r1 _ (by decide)).trans H.x20, (r1 _ (by decide)).trans H.x21, H.hb,
    (r1 _ (by decide)).trans H.x22, (r1 _ (by decide)).trans H.x23, u24, (r1 _ (by decide)).trans H.x25, (r1 _ (by decide)).trans H.x26⟩
  refine (simPre s1 (body_spec hl hk hi (by decide) H' up u5 (by unfold mnodeA; omega) (by unfold mnodeA; omega) (by simpa only [Sib, m1] using hs)) (Q := _) ?_).conseq
    (by decide) (fun _ _ _ h _ => h)
  rintro t ans c ⟨q1, q2, q3, qz, q4, q5, q6⟩
  exact ⟨q1, q2, q3, qz, (r1.mono (by decide)).trans q4 (fun _ h => h) (fun _ h => h), fun a ha => (q5 a ha).trans (m1 a), costMono (costAdd (costSteps _ _) q6) (by decide) (by decide)⟩

/-- The loop from height `k` up to the two nodes below the root, `n` turns. -/
theorem climb_loop (V : Env s0 gd p authTop) {l tree lf b sh : Nat} (hl : l < 4) (hb : b + (htHeight l - 1 - (sh + 1)) ≤ 36) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState),
    sh + 1 ≤ k → k + n = htHeight l - 1 → idx < 1024 → Fr s0 s → s.getMem 0x1038#64 = 0#64 → Nd s0 l tree lf (b + (k - sh - 1)) k idx 0 cur s → s.pc = atPc l k →
    SimRun verifyImage s (climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt gd.pos p (b + (k - sh - 1))) n k idx cur) (77 * n) (fun t r c =>
      t.pc = atPc l (htHeight l - 1) ∧ Nd s0 l tree lf (b + (htHeight l - 1 - sh - 1)) (htHeight l - 1) (idx / 2 ^ n) 0 r t ∧ t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved bodyClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c (77 * n) n) := by
  intro n
  induction n with
  | zero =>
    intro k idx cur s _ hkn _ _ hz56 H hpc
    obtain rfl : k = htHeight l - 1 := by omega
    rw [climbM]
    exact simPure _ (Steps.refl s) ⟨hpc, by simpa using H, hz56, RegsPreserved.refl _ _, fun _ _ => rfl, costSteps 0 0⟩
  | succ n ih =>
    intro k idx cur s hk hkn hi hF _ H hpc
    have hc : htHeight l - 1 ≤ climbN l := by interval_cases l <;> decide
    rw [climbM]
    refine (SimRun.bind_flat (turn_spec hl (by omega) hi (by omega) H hpc (slot_sib V hF (by omega) cur)) (m₂ := 77 * n) (fun t ans c ht _ => ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, -, qz, q4, q5, q6⟩ := ht
    rw [show b + (k - sh - 1) + 1 = b + (k + 1 - sh - 1) by omega] at q2
    refine (ih (k + 1) (idx / 2) (merkleNodeOf ans) t (by omega) (by omega) (by omega) (hF.step q5 (by simp)) qz q2 q1).conseq le_rfl ?_
    rintro u r c' ⟨w1, w2, wz, w3, w4, w5⟩ _
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at w2
    exact ⟨w1, w2, wz, q4.trans w3 (fun _ h => h) (fun _ h => h), q5.trans w4, costMono (costAdd q6 w5) (by omega) (by omega)⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
