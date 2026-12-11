import ShrincsGolfCandidate.Match.Machine.TreeAllOne

/-! # Lane T2: the leaf loop of `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


section
variable {image : Image} {T : TreeEnt} (hT : TreeAt image T) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C hT

/-- Leaf `i`, from `tr_have` to the next round. -/
theorem leaf_step (co : List Nat) (cb : Word) (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (leaf1M l tree pre ds co i) 41138 (fun u a c => u.pc = T.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x110#64) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 48538 (htL l * (htW l - 1) + 2)) := by
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hoR := opR_bd C.hl opn
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hhb : htHeight l ≤ 10 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  refine (SimRun.then_steps_var (M := 26) (getLeaf_spec hT C co cb hcb i xs t hi I hpc h23 hco) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, o1, c1⟩ _
  have hiR : (if opn = some i then opR l opn else (0, 0)) = (0, 0) ∨ 0x2000 ≤ (if opn = some i then opR l opn else (0, 0)).1 ∧
      (if opn = some i then opR l opn else (0, 0)).2 ≤ 0x30a0 ∧ (if opn = some i then opR l opn else (0, 0)) = opR l opn ∧ opn = some i := by
    by_cases ho : opn = some i
    · rw [if_pos ho]
      rcases hoR with ⟨e, _⟩ | ⟨e1, e2, _⟩
      · rw [ho] at e; exact absurd e (by simp)
      · exact Or.inr ⟨e1, e2, rfl, ho⟩
    · exact Or.inl (if_neg ho)
  generalize (if opn = some i then opR l opn else (0, 0)) = iR at m1 hiR
  have kR : ∀ r ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
  have mem1 : MemEqOutside (treeW F l H opn) s t1 := fun b hb => by
    rw [m1 b, I.mem b hb]
    simp only [treeW] at hb; rngs at hb ⊢
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by omega⟩
    rcases hiR with e | ⟨_, _, e, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · rw [e]; exact hb.2.2.2.2.2.1
  have R1 := I.regs.keep r1 kR
  obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_spec hT t1 p1 R1 (C.still mem1).1 C.M8 C.Mhi
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step hT.ht_tree_c2 t2 p2
  obtain ⟨t4, a4, y10, y11, p4, r4, m4⟩ := leafPos_spec hT.leaf_pos t3 p3 l i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
  have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
  have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_spec hT t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) (R1.keep R4 kR)
    (C.still (fun b hb => (M4 b).trans (mem1 b hb))).1 C.M8 (by omega) C.Mhi (by omega) (by omega) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
  have k4 : ∀ r ∈ [Reg.x13, .x14, .x15], t4.getReg r = t2.getReg r := by
    intro r hr
    have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
    exact (r4 r (h1 r hr).1).trans (r3 r (h1 r hr).2)
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    ((r1.trans R4 (fun _ h => h) (fun _ h => h)).trans r5 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), iR, (F - 160, F), (H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] t t5 := fun b hb => by
    rngs at hb
    rw [m5 b (by rngs; exact hb.2.2.2.2.2), M4, m1 b (by rngs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have hiR' : iR = (0, 0) ∨ 0x2000 ≤ iR.1 ∧ iR.2 ≤ 0x30a0 := hiR.imp id fun h => ⟨h.1, h.2.1⟩
  -- addresses that this round leaves alone
  have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x2000 ∨ 0x30a0 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
      (b.toNat < H + 32 * leafSlot l i ∨ H + 32 * leafSlot l i + 32 ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h1 h2 h3 => M5 b (by
    rngs
    refine ⟨by omega, by omega, by omega, ?_, h2, h3⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨26, 26, t5, le_rfl, Steps.of_eq (((a2.trans a3).trans a4).trans a5) rfl rfl, p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  · have S := I.regs
    refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r3, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
      (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R5 (fun _ h => h) (by decide), fun b hb' => ?_, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb'
      simp only [treeW] at hb''; rngs at hb''
      rw [m5 b (by rngs; omega), M4, mem1 b hb']
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.tab
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact I.lt x h
      · rw [List.mem_singleton.mp h]; exact lt1
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have hne := leafSlot_inj C.hl (by omega : j < htN l) hi (by omega)
        have hbj := leafSlot_bd C.hl (by omega : j < htN l)
        obtain ⟨e0, e8, e16⟩ := I.nodes j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans ((k4 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k4 _ (by decide)).trans (x14.trans v1.2.1)),
          g16.trans ((k4 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have e : iR = (0, 0) := by
          rcases hiR with e | ⟨_, _, _, e⟩
          · exact e
          · rw [hlf] at e; exact absurd (Option.some.inj e) (by omega)
        refine (I.opened lf hlf h c hc).of_memEqOutside M5 ?_ ?_ ?_ <;> rw [hsl, e] <;> rngs <;> natw <;> omega
      · obtain rfl : lf = i := by omega
        refine (o1 hlf c hc).of_memEqOutside (fun b hb => (m5 b hb).trans (M4 b)) ?_ ?_ ?_ <;> rw [hsl] <;> rngs <;> natw <;> omega
  · have hcl := hco.len
    have hbn : cb.toNat = 0x4100 ∨ cb.toNat = 0x4300 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    rngs
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega

/-- Coefficients of a group: the known ones, or a call of `coefs`. -/
def coM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (g : Nat) : OracleComp HashSpec (List Nat) :=
  match pre with
  | some p => if p.lf / 4 = g then pure p.coefs else coefsM seed l tree g
  | none => coefsM seed l tree g

theorem group_head (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (4 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coM seed l tree pre g) 32013 (fun u co c => u.pc = T.ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op opn s (4 * g) xs u ∧
      (∃ cb, (cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c 32013 5) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  -- the invariant only needs registers and untouched memory
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] t u → LeavesInv F l tree H M pr op opn s (4 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x4228 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, I.lt, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb
      simp only [treeW] at hb''; rngs at hb''
      rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]
      exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]
      exact I.tab
    · have hbj := leafSlot_bd C.hl (by omega : j < htN l)
      obtain ⟨e0, e8, e16⟩ := I.nodes j hj
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      have e := I.opened lf hlf hj c hc
      rw [hsl] at e ⊢
      obtain ⟨e0, e8, e16⟩ := e
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, m1⟩ := trA_spec hT t hpc I.regs
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_spec hT t1 p1 R1 (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  by_cases hp : ∃ p, pre = some p ∧ p.lf / 4 = g
  · rw [if_pos ((C.hprg g (by omega)).mpr hp)] at p2
    obtain ⟨p, hp, hpg⟩ := hp
    rw [show coM seed l tree pre g = pure p.coefs by rw [hp]; exact if_pos hpg]
    refine (SimRun.of_steps_val _ (a1.trans a2)).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨p2, I2, ⟨_, Or.inr rfl, x23, ((C.still I2.mem).2.2.1 p hp).2⟩, cost_mono (cost_steps _ _) (by decide) (Nat.zero_le _)⟩
  · rw [if_neg (fun h => hp ((C.hprg g (by omega)).mp h))] at p2
    have hM : coM seed l tree pre g = coefsM seed l tree g := by
      unfold coM
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_spec hT t2 p2 I2.regs (C.still I2.mem).1 C.M8 C.Mhi x23
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c0 t3 p3
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
    have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
    have I4 := keepI t4 R4 (fun b _ => M4 b)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
    have run := coefs_spec hT.field t4 p4 seed l tree g ADDR_COEF_A C.hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ I4.regs.r3 (C.still I4.mem).2.1 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
      ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
    refine steps_run (((a1.trans a2).trans a3).trans a4) (run.conseq (m₂ := 32000) le_rfl ?_) (by decide)
    rintro u co c ⟨⟨q1, q2, q3⟩, q4, _, q6⟩ _
    refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
      ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, cost_mono (cost_add (cost_steps _ _) q6) (by decide) (by decide)⟩
    rw [q3 b, M4]
    rngs at hb ⊢
    rw [stk, sp4, show ADDR_COEF_A.toNat = 0x4100 from rfl]
    omega

/-- One group of up to four leaves. -/
theorem group_step (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 4 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (4 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0) 196573 (fun u ys c =>
      u.pc = T.ht_tree + (if 4 * g + grpLeaves l g < htN l then 0x50#64 else 0x110#64) ∧ LeavesInv F l tree H M pr op opn s (4 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c 226173 (4 * (htL l * (htW l - 1) + 2) + 5)) := by
  have hgl : grpLeaves l g = min 4 (htN l - 4 * g) := rfl
  refine (VfCommonHelpers.SimRun.bind_flat (m₂ := 4 * 41140) (group_head hT C g xs t hg I hpc) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have loop := seqM_run (image := image) (f := fun j => leaf1M l tree pre ds co (4 * g + j)) (n := grpLeaves l g) (m := 41140) (K := 48540) (B := htL l * (htW l - 1) + 2)
    (I := fun j ys u => u.pc = T.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 4 * g + j < htN l then 0x50#64 else 0x110#64) ∧
      LeavesInv F l tree H M pr op opn s (4 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves l g * 41140 ≤ 4 * 41140 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb2 : grpLeaves l g * 48540 ≤ 4 * 48540 := Nat.mul_le_mul_right _ (by omega)
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 2) ≤ 4 * (htL l * (htW l - 1) + 2) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (SimRun.then_steps_var (M := 2) (leaf_step hT C co cb hcb (4 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq le_rfl (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves l g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, b4⟩ := trA_spec hT v e1 e2.regs
      rw [if_neg (by omega)] at b2
      refine ⟨2, 2, w, le_rfl, b1, ⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab,
        e2.len, e2.lt, fun j hj => nk (e2.nodes j hj), fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩
    · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩

theorem leaves_run (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (htLeavesM seed l tree pre ds) (nGrps l * 196573) (fun u xs c => u.pc = T.ht_tree + 0x110#64 ∧
      LeavesInv F l tree H M pr op opn s (htN l) xs u ∧ Cost c (nGrps l * 226173) (nGrps l * (4 * (htL l * (htW l - 1) + 2) + 5))) := by
  have e : htLeavesM seed l tree pre ds = List.flatten <$> seqM (fun g => coM seed l tree pre g >>= fun co =>
      seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    cases pre with
    | none => rfl
    | some p =>
      unfold htLeavesM
      refine congrArg (fun f => seqM f (nGrps l) 0 >>= pure ∘ List.flatten) (funext fun g => ?_)
      simp only [coM, leaf1M]
      split_ifs <;> rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 3) / 4 := rfl
  have loop := seqM_run (image := image) (n := nGrps l) (m := 196573) (K := 226173) (B := 4 * (htL l * (htW l - 1) + 2) + 5)
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (4 * g + j)) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = T.ht_tree + (if 4 * g < htN l then 0x50#64 else 0x110#64) ∧ LeavesInv F l tree H M pr op opn s (min (4 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map List.flatten).conseq le_rfl ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, q2, q3⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 4 (htN l - 4 * g) := rfl
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_step hT C g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
    · rw [e1]
      by_cases h : 4 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (4 * (g + 1)) (htN l) = 4 * g + grpLeaves l g by omega]
      exact e2

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
