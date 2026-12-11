import ShrincsGolfCandidate.Match.Machine.HtVerClimb
import ShrincsGolfCandidate.Match.Machine.HtVerHead

/-! # `ht_verify`: before and after the climb -/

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
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b154 := symRun { noAlias := true } (sl 99 10) (pcv 99) 60
shrincs_block b164 := symRun { noAlias := true } (sl 109 1) (pcv 109) 60
shrincs_block b165 := symRun { noAlias := true } (sl 110 3) (pcv 110) 60
shrincs_block b168 := symRun { noAlias := true } (sl 113 5) (pcv 113) 60
shrincs_block b211 := symRun { noAlias := true } (sl 137 2) (pcv 137) 60
shrincs_block b213 := symRun { noAlias := true } (sl 139 4) (pcv 139) 60
shrincs_block b236 := symRun { noAlias := true } (sl 143 2) (pcv 143) 60

theorem eq3 : ∀ l < 4, (BitVec.ofNat 64 l == 3#64) = decide (l = 3) := by decide

theorem sp_eq (V : Env s0 gd p authTop) (a b : Nat) (ha : a < 144) (hb : b < 144) :
    (BitVec.ofNat 64 (spn s0 + a) = BitVec.ofNat 64 (spn s0 + b)) = (a = b) := by
  have h := V.spn_spec
  apply propext
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
  omega

theorem sp_valid (V : Env s0 gd p authTop) (a : Nat) (ha : a + 8 ≤ 144) (h8 : a % 8 = 0) : accessValid (BitVec.ofNat 64 (spn s0 + a)) 8 = true := by
  have h := V.spn_spec
  exact ofNat_valid (by omega) (by omega)

theorem sp_off (a : Nat) : BitVec.ofNat 64 (spn s0) + BitVec.ofNat 64 a = BitVec.ofNat 64 (spn s0 + a) := bv_ofNat_add _ _

/-- The two message nodes in registers `x12..x17`, and the address of the next path slot at `sp + 136`. -/
def MsgAt (t : MachineState) (m : Node × Node) : Prop := NodeRegs t .x12 .x13 .x14 m.1 ∧ NodeRegs t .x15 .x16 .x17 m.2 ∧ nodeHiBit m.1 = 0 ∧ nodeHiBit m.2 = 0
def PtrAt (s0 t : MachineState) (P : Nat) : Prop := t.getMem (BitVec.ofNat 64 (spn s0 + 136)) = BitVec.ofNat 64 (mnodeA P)

/-! ### Before the climb -/

abbrev initClob : List Reg := [.x1, .x5, .x6, .x10, .x11, .x20, .x21, .x22, .x23, .x24, .x25, .x26]

theorem climb_init (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l tree P : Nat} (hl : l < 4) (hR : LR s0 l tree (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 99) {ans : BitVec 256} (hn : NodeRegs s .x10 .x11 .x12 (merkleNodeOf ans)) (hP : PtrAt s0 s P) :
    ∃ t n, n ≤ 27 ∧ Steps verifyImage s n n t ∧ t.pc = pcv 120 ∧ t.getReg .x5 = BitVec.ofNat 64 0x1360 ∧
      Nd s0 l tree (gd.pos.leafAt l) P (shallow l (gd.pos.leafAt l)) (leafIdx l (gd.pos.leafAt l)) (p.non l) (merkleNodeOf ans) t ∧ RegsPreserved initClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hid : ∀ r ∈ initClob, r ∈ initClob := fun _ h => h
  have hrow : ∀ i < 16, s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by
    rw [bv_ofNat_add]; exact V.row hF hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have k3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have aN : BitVec.ofNat 64 l <<< 3 + 6688#64 = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> rfl
  have gN : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = BitVec.ofNat 64 (p.non l) := by
    rw [V.get hF _ (by unfold Saf; omega), ← V.sig.nonce l (by omega)]
    exact congrArg _ (by interval_cases l <;> rfl)
  have vN := ofNat_valid (a := 0x1a20 + 8 * l) (by omega) (by omega)
  have s1 := stp b154 (by decide) s hpc (by
    simp only [Result.obligs, b154.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hR.x9, hR.x8, k3, aN, and_true]
    exact ⟨hval 0 (by decide), vN⟩)
  have p1 : (b154.res.toState s).pc = if l = 3 then pcv 110 else pcv 109 := by
    simp only [Result.toState, SymState.toState_pc, b154.res, E.eval, CmpOp.eval, hR.x8, eq3 l hl, decide_eq_true_eq]
  have r1 : RegsPreserved initClob s (b154.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b154.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have n1 : (b154.res.toState s).getReg .x20 = nodeLo0 (merkleNodeOf ans) := hn.1
  have n2 : (b154.res.toState s).getReg .x21 = nodeLo1 (merkleNodeOf ans) := hn.2.1
  have n3 : (b154.res.toState s).getReg .x22 = BitVec.ofNat 64 (p.non l) <<< 33 := by
    simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, BinOp.eval, hR.x8, k3, aN, gN]; rfl
  have x1 : (b154.res.toState s).getReg .x23 = BitVec.ofNat 64 (htHeight l) := by
    refine Eq.trans ?_ (hrow 0 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b154.res, RegFile.get, E.eval, hR.x9]
    exact congrArg s.getMem (BitVec.add_zero _).symm
  generalize b154.res.toState s = u at *
  obtain ⟨v, n, hn1, s2, p2, x2, rv, m2⟩ : ∃ v n, n ≤ 1 ∧ Steps verifyImage u n n v ∧ v.pc = pcv 110 ∧
      v.getReg .x23 = BitVec.ofNat 64 (climbN l) ∧ RegsPreserved [.x23] u v ∧ ∀ a, v.getMem a = u.getMem a := by
    by_cases h3 : l = 3
    · rw [if_pos h3] at p1
      subst h3
      exact ⟨u, 0, by decide, Steps.refl _, p1, x1, RegsPreserved.refl _ _, fun _ => rfl⟩
    · rw [if_neg h3] at p1
      refine ⟨_, _, by decide, stp b164 (by decide) u p1 (by simp [Result.obligs, b164.res, Oblig.all]), rfl, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
      simp only [Result.toState, SymState.toState_getReg, b164.res, RegFile.get, E.eval, BinOp.eval, x1]
      interval_cases l <;> first | rfl | omega
  have r2 : RegsPreserved initClob s v := r1.trans rv hid (by decide)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have v9 := (r2 .x9 (by decide)).trans hR.x9
  have s3 := stp b165 (by decide) v p2 (by
    simp only [Result.obligs, b165.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]
    exact hval 13 (by decide))
  have rw3 : RegsPreserved [.x1, .x10, .x11] v (b165.res.toState v) := SymState.regsPreserved rfl v _
  have m3 : ∀ a, (b165.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have a3 : (b165.res.toState v).getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) := (r2 .x19 (by decide)).trans hR.x19
  have b3 : (b165.res.toState v).getReg .x11 = BitVec.ofNat 64 (htDeep l) := by
    refine Eq.trans ?_ (hrow 13 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b165.res, RegFile.get, E.eval, BinOp.eval, v9, mv]
  have p3 : (b165.res.toState v).pc = VF_PC_leaf_pos := rfl
  have l3 : (b165.res.toState v).getReg .x1 = pcv 113 := rfl
  generalize b165.res.toState v = w at *
  obtain ⟨y, s4, y10, y11, yp, yr, ym⟩ := leafPos_spec codeAt_VF_leaf_pos w p3 l _ hl (leafAt_lt _ _ hl) a3 b3
  have ry : RegsPreserved [.x1, .x5, .x10, .x11] v y := rw3.trans yr (by decide) (by decide)
  have r4 : RegsPreserved initClob s y := r2.trans ry hid (by decide)
  have m4 : ∀ a, y.getMem a = s.getMem a := fun a => (ym a (by simp)).trans (m3 a)
  have y2 := (r4 .x2 (by decide)).trans hR.x2
  have y3 := (r4 .x3 (by decide)).trans hR.x3
  have s5 := stp b168 (by decide) y (by rw [yp, l3]; decide) (by
    simp only [Result.obligs, b168.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y2, and_true]
    exact (sp_off (s0 := s0) 136).symm ▸ sp_valid V 136 (by decide) (by decide))
  have r5 : RegsPreserved initClob s (b168.res.toState y) := r4.trans (SymState.regsPreserved (clob := initClob) rfl y _) hid hid
  refine ⟨_, _, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, rfl, ?_, ⟨hR.keep r5 (by decide), ?_, ?_, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, ?_, ?_, y10, y11⟩,
    r5, fun a => (SymState.memEq_of_nil rfl y _ a).trans (m4 a)⟩
  · simp only [b154.res, b165.res, b168.res]; omega
  · simp only [Result.toState, SymState.toState_getReg, b168.res, RegFile.get, E.eval, BinOp.eval, y3]; rfl
  · exact ((ry .x20 (by decide)).trans (rv .x20 (by decide))).trans n1
  · exact ((ry .x21 (by decide)).trans (rv .x21 (by decide))).trans n2
  · exact ((ry .x22 (by decide)).trans (rv .x22 (by decide))).trans n3
  · exact (ry .x23 (by decide)).trans x2
  · simp only [Result.toState, SymState.toState_getReg, b168.res, RegFile.get, E.eval, BinOp.eval, y2, m4]
    exact (congrArg s.getMem (sp_off 136)).trans hP

/-! ### After the climb -/

abbrev nxClob : List Reg := [.x5, .x7, .x8, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x28, .x29]

/-- Layers 0 to 2: store the next slot pointer and put the pair that the next layer signs into `x12..x17` (via `vf_sib_ht`). -/
theorem next_layer (V : Env s0 gd p authTop) {s : MachineState} {l tree lf P k idx : Nat} {cur sib : Node} (hl : l < 3) (hpc : s.pc = pcv 137) (hP : P < 36)
    (hi : idx < 2 ^ 64) (H : Nd s0 l tree lf P k idx 0 cur s) (hs : Sib s (mnodeA P) cur sib) :
    ∃ t n c, n ≤ 31 ∧ c ≤ 31 ∧ Steps verifyImage s n c t ∧ t.pc = pcv 2 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt t (order idx cur sib) ∧ PtrAt s0 t (P + 1) ∧
      RegsPreserved nxClob s t ∧ MemEqOutside [(spn s0 + 136, spn s0 + 144)] s t := by
  have hid : ∀ r ∈ nxClob, r ∈ nxClob := fun _ h => h
  have hsp := V.spn_spec
  have s1 := stp b211 (by decide) s hpc (by simp [Result.obligs, b211.res, Oblig.all])
  have p1 : (b211.res.toState s).pc = pcv 139 := by
    simp only [Result.toState, SymState.toState_pc, b211.res, E.eval, CmpOp.eval, H.lr.x8, eq3 l (by omega), show ¬ l = 3 by omega, decide_false]
    rfl
  have r1 : RegsPreserved nxClob s (b211.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b211.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u24 : (b211.res.toState s).getReg .x24 = BitVec.ofNat 64 (mnodeA P) := H.x24
  have u8 : (b211.res.toState s).getReg .x8 = BitVec.ofNat 64 l := H.lr.x8
  have u2 : (b211.res.toState s).getReg .x2 = BitVec.ofNat 64 (spn s0) := H.lr.x2
  have u20 : (b211.res.toState s).getReg .x20 = nodeLo0 cur := H.x20
  have u21 : (b211.res.toState s).getReg .x21 = nodeLo1 cur := H.x21
  have u25 : (b211.res.toState s).getReg .x25 = BitVec.ofNat 64 idx := H.x25
  generalize b211.res.toState s = u at *
  have e8 : BitVec.ofNat 64 (mnodeA P) + 8#64 = BitVec.ofNat 64 (mnodeA P + 8) := bv_ofNat_add _ _
  have e24 : BitVec.ofNat 64 (mnodeA P) + 24#64 = BitVec.ofNat 64 (mnodeA P + 24) := bv_ofNat_add _ _
  have e32 : BitVec.ofNat 64 (mnodeA P) + 32#64 = BitVec.ofNat 64 (mnodeA (P + 1)) := (bv_ofNat_add _ _).trans (congrArg _ (by unfold mnodeA; omega))
  have v0 := ofNat_valid (a := mnodeA P) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v8 := ofNat_valid (a := mnodeA P + 8) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have v24 := ofNat_valid (a := mnodeA P + 24) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
  have o136 := sp_off (s0 := s0) 136
  obtain ⟨g0, g8, gh⟩ := hs
  have s2 := stp b213 (by decide) u p1 (by
    simp only [Result.obligs, b213.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2, o136, and_true]
    exact sp_valid V 136 (by decide) (by decide))
  have r2 : RegsPreserved nxClob s (b213.res.toState u) := r1.trans (SymState.regsPreserved (clob := nxClob) rfl u _) hid hid
  have p2 : (b213.res.toState u).pc = VF_PC_vf_sib_ord := rfl
  have v29 : (b213.res.toState u).getReg .x29 = pcv 143 := rfl
  have v5 : (b213.res.toState u).getReg .x5 = BitVec.ofNat 64 (mnodeA P) := u24
  have v20 : (b213.res.toState u).getReg .x20 = nodeLo0 cur := u20
  have v21 : (b213.res.toState u).getReg .x21 = nodeLo1 cur := u21
  have v25 : (b213.res.toState u).getReg .x25 = BitVec.ofNat 64 idx := u25
  have v8' : (b213.res.toState u).getReg .x8 = BitVec.ofNat 64 l := u8
  have m2 : MemEqOutside [(spn s0 + 136, spn s0 + 144)] s (b213.res.toState u) := fun a ha => by
    have h := ha (spn s0 + 136, spn s0 + 144) (by simp)
    rw [← m1]
    apply memEval_eq_of_ne
    simp only [b213.res, List.forall_mem_cons, Addr.eval, E.eval, u2, o136]
    exact ⟨by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega, by simp⟩
  have t2 : PtrAt s0 (b213.res.toState u) (P + 1) := by
    simp only [PtrAt, Result.toState, SymState.toState_getMem, b213.res, memEval, Addr.eval, E.eval, BinOp.eval, u2, u24, o136, e32, if_true]
  have m2slot : ∀ n, n < 0x10000 → (b213.res.toState u).getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn =>
    m2 _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)
  generalize b213.res.toState u = v at *
  obtain ⟨w, nw, hnw, s3, p3, o1, o2, r3, m3⟩ := FtsVerP.vf_sib_ht_spec v p2 idx hi (BitVec.ofNat 64 (mnodeA P)) cur sib v5 v25 v20 v21 H.hb
    v0 (e8.symm ▸ v8) (e24.symm ▸ v24)
    (by rw [e24, m2slot _ (by unfold mnodeA; omega), m2slot _ (by unfold mnodeA; omega)]; exact g0)
    (by rw [e8, m2slot _ (by unfold mnodeA; omega)]; exact g8) gh
  have w8 : w.getReg .x8 = BitVec.ofNat 64 l := (r3 .x8 (by decide)).trans v8'
  have s4 := stp b236 (by decide) w (p3.trans (by rw [v29]; decide)) (by simp [Result.obligs, b236.res, Oblig.all])
  have r4 : RegsPreserved [.x8] w (b236.res.toState w) := SymState.regsPreserved rfl w _
  have m4 : ∀ a, (b236.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have hord : nodeHiBit (order idx cur sib).1 = 0 ∧ nodeHiBit (order idx cur sib).2 = 0 := by
    unfold order; split_ifs <;> (first | exact ⟨H.hb, gh⟩ | exact ⟨gh, H.hb⟩)
  refine ⟨_, 2 + 4 + nw + 2, 2 + 4 + nw + 2, by omega, by omega, ((s1.trans s2).trans s3).trans s4, rfl, ?_,
    ⟨nrKeep o1 r4 (by decide), nrKeep o2 r4 (by decide), hord.1, hord.2⟩, (m4 _).trans ((m3 _).trans t2),
    (r2.trans r3 hid (by decide)).trans r4 hid (by decide), fun a ha => (m4 a).trans ((m3 a).trans (m2 a ha))⟩
  simp only [Result.toState, SymState.toState_getReg, b236.res, RegFile.get, E.eval, BinOp.eval, w8]
  exact bv_ofNat_add _ _

/-! ### The whole tail -/

/-- End of `verifyLayerM`, from the leaf node. -/
def tailM (q : HTPos) (sg : ParsedSig) (authTop : Nat) (auth0 : Node) (l : Nat) (leaf : Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) := do
  let tree := htTree l q.nat
  let lf := q.leafAt l
  let s := shallow l lf
  let i := leafIdx l lf
  let o := order i leaf auth0
  let ans ← hQuery (wireHN l tree (i / 2) s (sg.non l) o.1 o.2)
  let n := pathLen l lf - 2
  let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt q sg (laySlot q l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
  let t := order (i / 2 ^ (n + 1)) nd (if l = 3 then topJoin authTop nd else sibAt q sg (laySlot q l + n) nd)
  if l = 3 then do
    let raw ← hQuery (wireHN 3 tree 0 8 0 t.1 t.2)
    pure (some ((0, 0), pkRootOf raw))
  else pure (some (t, 0))

/-- What a finished layer leaves. -/
def Done (q : HTPos) (s0 t : MachineState) (l : Nat) (r : (Node × Node) × PublicKey) : Prop :=
  (l < 3 ∧ t.pc = pcv 2 ∧ t.getReg .x8 = BitVec.ofNat 64 (l + 1) ∧ MsgAt t r.1 ∧ PtrAt s0 t (laySlot q (l + 1))) ∨
    (l = 3 ∧ t.pc = pcv 145 ∧ ∃ raw, HoutAt t raw ∧ r.2 = pkRootOf raw)

theorem leafIdx_lt (l lf : Nat) (hl : l < 4) (h : lf < htN l) : leafIdx l lf < 1024 := by
  unfold leafIdx
  split_ifs <;> interval_cases l <;> simp only [htN, htDeep] at * <;> omega

/-- Two nodes are left below the root. -/
theorem top_idx (lf : Nat) (h : lf < htN 3) : leafIdx 3 lf / 2 ^ (pathLen 3 lf - 2 + 1) / 2 = 0 := by
  unfold leafIdx pathLen shallow
  simp only [htN, htDeep, htHeight] at *
  split_ifs <;> norm_num <;> omega

abbrev tlRng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (spn s0 + 136, spn s0 + 144)]

theorem tail_spec (V : Env s0 gd p authTop) {s : MachineState} (hF : Fr s0 s) {l : Nat} (hl : l < 4) (hR : LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) s)
    (hpc : s.pc = pcv 99) {la : BitVec 256} {auth0 : Node} (hn : NodeRegs s .x10 .x11 .x12 (merkleNodeOf la)) (h0 : A0 s auth0) (hP : PtrAt s0 s (laySlot gd.pos l)) :
    SimRun verifyImage s (tailM gd.pos p authTop auth0 l (merkleNodeOf la)) 800 (fun t o c => ∃ r, o = some r ∧ Done gd.pos s0 t l r ∧ RegsPreserved allClob s t ∧
      MemEqOutside (tlRng s0) s t ∧ Cost c 800 9) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have hlf := leafAt_lt gd.pos l hl
  have hs1 := shallow_le l _ hl hlf
  have hslot := lay_slots gd.pos l hl
  have hH : htHeight l = 9 + (if l = 1 then 1 else 0) := by interval_cases l <;> rfl
  have hc : climbN l = if l = 3 then 9 else htHeight l - 1 := rfl
  have hi := leafIdx_lt _ _ hl hlf
  have hpl : pathLen l (gd.pos.leafAt l) = htHeight l - shallow l (gd.pos.leafAt l) := rfl
  have hnc : p.non l < 128 := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact (V.enc.2.1 ⟨l, by omega⟩).trans ((by decide : ∀ t < 5, mNonce t < 128) l (by omega))
  obtain ⟨u, n0, hn0, s1, up, u5, H, ur, um⟩ := climb_init V hF hl hR hpc hn hP
  have hSib : Sib u 0x1360 (merkleNodeOf la) auth0 := by
    obtain ⟨a1, a2, a3, a4⟩ := h0
    refine ⟨?_, (um _).trans a2, a4⟩
    rw [um, um, a1, a3, BitVec.zero_and, BitVec.or_zero]
  have hfirst := simPre s1 (body_spec hl (by split_ifs at hH hc <;> omega) hi hnc H up u5 (by decide) (by decide) hSib)
    (Q := fun t ans c => t.pc = atPc l (shallow l (gd.pos.leafAt l) + 1) ∧ Nd s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) (laySlot gd.pos l) (shallow l (gd.pos.leafAt l) + 1)
      (leafIdx l (gd.pos.leafAt l) / 2) 0 (merkleNodeOf ans) t ∧ t.getMem 0x1038#64 = 0#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 102 1)
    (fun t ans c h => by
      obtain ⟨q1, q2, -, qz, q4, q5, q6⟩ := h
      exact ⟨q1, q2, qz, (ur.mono (by decide)).trans (q4.mono (c₂ := allClob) (by decide)) hid hid, fun a ha => (q5 a ha).trans (um a), costMono (costAdd (costSteps _ _) q6) (by omega) (by decide)⟩)
  unfold tailM
  simp only
  generalize hsh : shallow l (gd.pos.leafAt l) = sh at *
  generalize hix : leafIdx l (gd.pos.leafAt l) = ix at *
  generalize hm : pathLen l (gd.pos.leafAt l) - 2 = m at *
  have h15 : l % 2 ≤ 1 := by omega
  have hm8 : m ≤ 8 ∧ sh + 1 + m = htHeight l - 1 := by split_ifs at hH <;> omega
  refine (SimRun.bind_flat hfirst (m₂ := 77 * m + 79) (fun t ans c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, tz, t3, t4, t5⟩ := ht
  have hloop := climb_loop V (tree := htTree l gd.pos.nat) (lf := gd.pos.leafAt l) (b := laySlot gd.pos l) (sh := sh) hl (by split_ifs at hslot <;> omega) m (sh + 1) (ix / 2) (merkleNodeOf ans) t le_rfl
    hm8.2 (by omega) (hF.step t4 (by simp)) tz (by rw [show sh + 1 - sh - 1 = 0 by omega]; exact t2) t1
  refine SimRun.bind_flat hloop (m₂ := 79) (fun v nd c' hv _ => ?_)
  obtain ⟨v1, v2, vz, v3, v4, v5⟩ := hv
  rw [show htHeight l - 1 - sh - 1 = m by omega, Nat.div_div_eq_div_mul, ← pow_succ'] at v2
  have rv : RegsPreserved allClob s v := t3.trans (v3.mono (c₂ := allClob) (by decide)) hid hid
  have mv : MemEqOutside [(0x1000, 0x1060)] s v := t4.trans v4
  have hFv : Fr s0 v := hF.step mv (by simp)
  by_cases h3 : l = 3
  · subst h3
    simp only [if_true] at hslot ⊢
    rw [hslot] at v2
    have hk : htHeight 3 - 1 = 8 := rfl
    rw [hk] at v1 v2
    have hz : ix / 2 ^ (m + 1) / 2 = 0 := by rw [← hix, ← hm]; exact top_idx _ hlf
    have hq := turn_spec (by decide) (by decide) (lt_of_le_of_lt (Nat.div_le_self _ _) hi) le_rfl v2 v1 (top_sib V hFv nd)
    rw [hz] at hq
    refine (SimRun.bind_flat hq (m₂ := 2) (fun w raw c2 hw _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, -, w4, w5, w6⟩ := hw
    have s2 := stp b211 (by decide) w w1 (by simp [Result.obligs, b211.res, Oblig.all])
    have m2 : ∀ a, (b211.res.toState w).getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    refine simPure _ s2 ⟨_, rfl, Or.inr ⟨rfl, ?_, raw, fun i hi => (m2 _).trans (w3 i hi), rfl⟩,
      (rv.trans (w4.mono (c₂ := allClob) (by decide)) hid hid).trans (SymState.regsPreserved (clob := allClob) rfl w _) hid hid,
      fun a ha => (m2 a).trans ((mv.trans w5) a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costAdd w6 (costSteps _ _)))) (by change _ + (_ + (_ + 2)) ≤ _; omega) (by omega)⟩
    simp only [Result.toState, SymState.toState_pc, b211.res, E.eval, CmpOp.eval, w2.lr.x8]
    rfl
  · simp only [if_neg h3] at hslot ⊢
    rw [atPc, if_neg (by rw [hc, if_neg h3]; omega)] at v1
    obtain ⟨w, k, c2, hk, hc2, s2, w1, w2, w3, w4, w5, w6⟩ := next_layer V (by omega) v1 hslot.1 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) v2 (slot_sib V hFv hslot.1 nd)
    refine (simPure _ s2 ⟨_, rfl, Or.inl ⟨by omega, w1, w2, w3, by rw [hslot.2]; exact w4⟩, rv.trans (w5.mono (c₂ := allClob) (by decide)) hid hid,
      fun a ha => (w6 a fun r hr => ha r (by simp at hr; simp [hr])).trans (mv a fun r hr => ha r (by simp at hr; simp [hr])),
      costMono (costAdd t5 (costAdd v5 (costSteps _ _))) (by omega) (by omega)⟩).conseq (by omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.S2769.Machine.HtVer
