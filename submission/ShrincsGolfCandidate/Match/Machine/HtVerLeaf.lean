import ShrincsGolfCandidate.Match.Machine.HtVerChains

/-! # `ht_verify`: from the digits to the leaf node

`fold_ok` rejects a word before any chain. The leaf hash has two blocks: the 7 absorbing ends, with the header written over the end before them. -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b96 := symRun { noAlias := true } (sl 52 2) (pcv 52) 60
shrincs_block b98 := symRun { noAlias := true } (sl 54 1) (pcv 54) 60
shrincs_block b99 := symRun { noAlias := true } (sl 55 11) (pcv 55) 60
shrincs_block b137 := symRun { noAlias := true } (sl 87 2) (pcv 87) 60
shrincs_block b139 := symRun { noAlias := true } (sl 89 8) (pcv 89) 60
shrincs_block b153 := symRun { noAlias := true } (sl 98 1) (pcv 98) 60

abbrev lfClob : List Reg := .x20 :: .x21 :: .x22 :: chClob

/-- `fold_ok`, then the place of end 15 and the start of the loop. -/
theorem chains_init (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hF : Fr s0 s) (hR : LR s0 l tree lf s)
    (hD : WDigs s ds (htL l)) (hds : ∀ c < htL l, ds.getD c 0 < htW l) (hpc : s.pc = pcv 52) :
    ∃ t k, k ≤ 53 ∧ Steps verifyImage s k k t ∧ RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ if FoldOK l ds then t.pc = pcv 66 ∧ ChI s0 l tree lf ds 0 [] t else t.pc = 0x10f0#64 := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, _, hW, hW1, hO, _, _⟩ := htL_le l hl
  have hrow : ∀ {v : MachineState}, Fr s0 v → ∀ i < 16, v.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun hv i hi => by
    rw [bv_ofNat_add]; exact V.row hv hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have s1 := stp b96 (by decide) s hpc (by
    simp only [Result.obligs, b96.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, and_true]; exact hval 3 (by decide))
  have r1 : RegsPreserved lfClob s (b96.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b96.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x10 : (b96.res.toState s).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    refine Eq.trans ?_ (hrow hF 3 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b96.res, RegFile.get, E.eval, BinOp.eval, hR.x9]
  have x1 : (b96.res.toState s).getReg .x1 = pcv 54 := rfl
  have p1 : (b96.res.toState s).pc = VF_PC_fold_ok := rfl
  obtain ⟨u, k, hk, s2, u10, up, ur, um⟩ := X.ok _ l ds p1 ((r1 .x3 (by decide)).trans hR.x3) hl x10 (fun i hi => (m1 _).trans (hD i hi)) (fun c hc => by have := hds c hc; omega)
  rw [x1, show pcv 54 &&& ~~~1#64 = pcv 54 by decide] at up
  have ru : RegsPreserved lfClob s u := r1.trans ur hid (by decide)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (um a).trans (m1 a)
  have s3 := stp b98 (by decide) u up (by simp [Result.obligs, b98.res, Oblig.all])
  have r3 : RegsPreserved lfClob u (b98.res.toState u) := SymState.regsPreserved rfl u _
  have m3 : ∀ a, (b98.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have p3 : (b98.res.toState u).pc = if FoldOK l ds then pcv 55 else 0x10f0#64 := by
    simp only [Result.toState, SymState.toState_pc, b98.res, E.eval, BinOp.eval, CmpOp.eval, u10]
    by_cases h : FoldOK l ds <;> simp [h] <;> rfl
  have c3 : b98.res.steps = 1 ∧ b98.res.cycles = 1 := ⟨rfl, rfl⟩
  have c1 : b96.res.steps = 2 ∧ b96.res.cycles = 2 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  rw [c3.1, c3.2] at s3
  generalize b98.res.toState u = v at *
  have rv : RegsPreserved lfClob s v := ru.trans r3 hid hid
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m3 a).trans (mu a)
  by_cases hok : FoldOK l ds
  swap
  · rw [if_neg hok] at p3
    exact ⟨v, 2 + k + 1, by omega, (s1.trans s2).trans s3, rv, fun a _ => mv a, by rw [if_neg hok]; exact p3⟩
  rw [if_pos hok] at p3
  have hFv : Fr s0 v := hF.step (rs := chRng) (fun a _ => mv a) (by simp)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  have v3 := (rv .x3 (by decide)).trans hR.x3
  have ne : ∀ d n, d < 128 → n < 0x10000 → BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 d ≠ BitVec.ofNat 64 n := fun d n h1 h2 => by
    rw [bv_ofNat_add]; exact ofNat_ne (by omega) (by omega) (by omega)
  have s4 := stp b99 (by decide) v p3 (by
    simp only [Result.obligs, b99.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v3, v9, and_true]
    exact ⟨ne 112 _ (by decide) (by decide), ne 112 _ (by decide) (by decide), hval 14 (by decide), ne 32 _ (by decide) (by decide), ne 32 _ (by decide) (by decide), hval 4 (by decide),
      ne 24 _ (by decide) (by decide), ne 24 _ (by decide) (by decide), hval 3 (by decide), by decide, by decide⟩)
  have m4 : ∀ a, (b99.res.toState v).getMem a = if a = 0x1748#64 then 0#64 else if a = 0x1740#64 then 0#64 else v.getMem a := fun a => by
    simp only [Result.toState, SymState.toState_getMem, b99.res, memEval, Addr.eval, E.eval, BinOp.eval, v3]; rfl
  have rt : RegsPreserved lfClob s (b99.res.toState v) := rv.trans (SymState.regsPreserved (clob := lfClob) rfl v _) hid hid
  have mt : MemEqOutside chRng s (b99.res.toState v) := fun a ha => by
    have h := ha (0x1600, 0x1780) (by simp)
    rw [m4, if_neg (by rintro rfl; revert h; decide), if_neg (by rintro rfl; revert h; decide), mv]
  refine ⟨_, 2 + k + 1 + b99.res.steps, by simp only [b99.res]; omega, ((s1.trans s2).trans s3).trans s4, rt, mt, ?_⟩
  rw [if_pos hok]
  refine ⟨rfl, ⟨hF.step mt (by simp), hR.keep rt (by decide), fun i hi => ?_, ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, rfl, rfl, fun h => absurd h (Nat.not_lt_zero _)⟩⟩
  · have := hD i hi
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at this ⊢
    rw [mt _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega), this]
  · rw [m4, if_neg (by decide), if_pos rfl]
  · rw [m4, if_pos rfl]
  · refine Eq.trans ?_ (hrow hFv 3 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v9]
  · have h4 := hrow hFv 4 (by decide)
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v9]
    refine (congrArg (· + 18446744073709551615#64) (Eq.trans ?_ h4)).trans ?_
    · rfl
    interval_cases l <;> rfl
  · have v8 := (rv .x8 (by decide)).trans hR.x8
    have v19 := (rv .x19 (by decide)).trans hR.x19
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v8, v19]; rfl
  · refine Eq.trans ?_ (hrow hFv 14 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v9]

/-! ### Leaf hash -/

theorem hiMaskOf_append (xs : List Node) (ys : List Node) : hiMaskOf (xs ++ ys) = hiMaskOf xs + 2 ^ xs.length * hiMaskOf ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [hiMaskOf]
  | append_singleton ys y ih =>
    rw [← List.append_assoc, hiMaskOf_append_singleton, hiMaskOf_append_singleton, ih, List.length_append, pow_add]; ring

theorem leaf_input {s : MachineState} {l tree lf a : Nat} {ts : List Node} (hlen : ts.length = 3) (ha : a < 0x10000) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h11 : s.getReg .x11 = 64#64) (h8 : a % 8 = 0) (w0 : s.getMem (BitVec.ofNat 64 a) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf ts))
    (w1 : s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 tree)
    (hE : ∀ i < 3, s.getMem (BitVec.ofNat 64 (a + 16 + 16 * i)) = nodeLo0 (ts.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (a + 24 + 16 * i)) = nodeLo1 (ts.getD i 0)) : hashInput s = wireFoldLeaf l tree lf ts := by
  unfold wireFoldLeaf wireCircuit
  apply hashInput_eq_mkQuery s (BitVec.ofNat 64 a) 1 (by decide) _ h10 h11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  intro j hj
  rw [bv_ofNat_add]
  rcases j with _ | _ | k
  · simpa [TAG_CIRCUIT] using w0
  · simpa using w1
  · simp only [show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
    obtain ⟨x, y⟩ := hE (k / 2) (by omega)
    have hk : k / 2 < ts.length := by omega
    rw [List.getD_eq_getElem _ _ hk] at x y
    unfold nodesPayloadWord
    rw [List.getElem?_eq_getElem hk]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show a + 8 * (k + 2) = a + 16 + 16 * (k / 2) by omega, x]; simp [h]
    · rw [show a + 8 * (k + 2) = a + 24 + 16 * (k / 2) by omega, y]; simp [h]

/-- Leaf hash and its node. -/
theorem leaf_hash (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} {es ts : List Node} (hl : l < 4) (hlf : lf < 1024) (hes : es.length = foldA l) (hts : ts.length = 3)
    (hI : ChI s0 l tree lf ds (htL l) (es ++ ts) s) (hpc : s.pc = pcv 87) :
    SimRun verifyImage s (hQuery (wireFoldLeaf l tree lf ts)) 39 (fun t a c => t.pc = pcv 99 ∧ NodeRegs t .x10 .x11 .x12 (merkleNodeOf a) ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 41 1) := by
  have hid : ∀ r ∈ chClob, r ∈ chClob := fun _ h => h
  obtain ⟨hA, hA'⟩ := foldA_eq l hl
  have hm := hiMaskOf_lt_pow ts
  rw [hts] at hm
  obtain ⟨A, eA⟩ : ∃ A, A = 0x15d0 + 16 * htL l := ⟨_, rfl⟩
  have rA : 0x1720 ≤ A ∧ A ≤ 0x1730 ∧ A % 16 = 0 ∧ A + 16 = 0x1610 + 16 * foldA l := by omega
  have s1 := stp b137 (by decide) s hpc (by simp only [Result.obligs, b137.res, Oblig.all])
  have r1 : RegsPreserved chClob s (b137.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b137.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : (b137.res.toState s).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [Result.toState, SymState.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, hI.x20]
  have u1 : (b137.res.toState s).getReg .x1 = pcv 89 := rfl
  have u24 : (b137.res.toState s).getReg .x24 = BitVec.ofNat 64 (hiMaskOf (es ++ ts)) := hI.x24
  obtain ⟨u, s2, v10, v24, vp, vr, vm⟩ := X.buf (b137.res.toState s) (htL l) rfl ((r1 .x3 (by decide)).trans hI.lr.x3) (by omega) (by omega) u10
  rw [u1, show pcv 89 &&& ~~~1#64 = pcv 89 by decide] at vp
  rw [← eA] at v10
  have v24 : u.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ts) := by
    rw [v24, u24]
    apply BitVec.eq_of_toNat_eq
    have h1 := hiMaskOf_lt_pow (es ++ ts)
    have h2 := hiMaskOf_lt_pow es
    rw [List.length_append] at h1
    have h3 : hiMaskOf (es ++ ts) < 2 ^ 64 := h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h3, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, hiMaskOf_append, show htL l - 3 = es.length by omega,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, Nat.zero_add]
  have ru : RegsPreserved chClob s u := r1.trans vr hid (by decide)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (vm a).trans (m1 a)
  have hR := hI.lr.keep ru (by decide)
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
  have o0 := ofNat_valid (a := A) (by omega) (by omega)
  have o8 := ofNat_valid (a := A + 8) (by omega) (by omega)
  have s3 := stp b139 (by decide) u vp (by
    simp [Result.obligs, b139.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, v10, e8, o0, o8])
  have r3 : RegsPreserved chClob u (b139.res.toState u) := SymState.regsPreserved rfl u _
  have m3 : MemEqOutside [(A, A + 16)] u (b139.res.toState u) := fun a ha => by
    have h := ha (A, A + 16) (by simp)
    apply memEval_eq_of_ne
    simp only [b139.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, v10, e8, BitVec.add_zero]
    exact ⟨by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega, by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega, by simp⟩
  have w0 : (b139.res.toState u).getMem (BitVec.ofNat 64 A) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf ts) := by
    have u22 : u.getReg .x22 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (ru .x22 (by decide)).trans hI.x22
    rw [← packHdr0_wotsLeaf l lf (hiMaskOf ts) (by omega) (by omega) (by omega)]
    simp only [Result.toState, SymState.toState_getMem, b139.res, memEval, Addr.eval, E.eval, BinOp.eval, u22, v24, v10, e8, BitVec.add_zero]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_true]
    change (((BitVec.ofNat 64 l <<< 12 ||| BitVec.ofNat 64 lf <<< 16) ||| 256#64) ||| BitVec.ofNat 64 (hiMaskOf ts) <<< 40) = _
    rw [BitVec.or_comm (BitVec.ofNat 64 l <<< 12 ||| BitVec.ofNat 64 lf <<< 16) 256#64, ← BitVec.or_assoc]
  have w1 : (b139.res.toState u).getMem (BitVec.ofNat 64 (A + 8)) = BitVec.ofNat 64 tree := by
    simp only [Result.toState, SymState.toState_getMem, b139.res, memEval, Addr.eval, E.eval, BinOp.eval, hR.x18, v10, e8, if_true]
  have hE : ∀ i < 3, (b139.res.toState u).getMem (BitVec.ofNat 64 (A + 16 + 16 * i)) = nodeLo0 (ts.getD i 0) ∧ (b139.res.toState u).getMem (BitVec.ofNat 64 (A + 24 + 16 * i)) = nodeLo1 (ts.getD i 0) := fun i hi => by
    obtain ⟨x, y⟩ := hI.ends.mem (foldA l + i) (by rw [List.length_append]; omega)
    rw [List.getD_append_right _ _ _ _ (by omega), show foldA l + i - es.length = i by omega] at x y
    rw [m3 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega),
      m3 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega), mu, mu,
      show A + 16 + 16 * i = 0x1610 + 16 * (foldA l + i) by omega, show A + 24 + 16 * i = 0x1618 + 16 * (foldA l + i) by omega]
    exact ⟨x, y⟩
  have y5 : (b139.res.toState u).getReg .x5 = 0#64 := rfl
  have y10 : (b139.res.toState u).getReg .x10 = BitVec.ofNat 64 A := v10
  have y11 : (b139.res.toState u).getReg .x11 = BitVec.ofNat 64 (64 * 1) := rfl
  have y12 : (b139.res.toState u).getReg .x12 = ADDR_HOUT := by
    simp only [Result.toState, SymState.toState_getReg, b139.res, RegFile.get, E.eval, BinOp.eval, hR.x3]; rfl
  have p3 : (b139.res.toState u).pc = pcv 97 := rfl
  have pre := ((s1.trans s2).trans s3)
  have rw3 : RegsPreserved chClob s (b139.res.toState u) := ru.trans r3 hid hid
  have mw : MemEqOutside chRng s (b139.res.toState u) := fun x hx => by
    have h6 := hx (0x1600, 0x1780) (by simp)
    rw [m3 x fun r hr => by simp at hr; subst hr; simp only at h6 ⊢; omega, mu]
  generalize b139.res.toState u = w at *
  have hh := hash_step 97 A 1 _ (by decide) (by decide) p3 y5 y10 y11 y12 (by decide) (by omega) (by omega) (leaf_input hts (by omega) y10 y11 (by omega) w0 w1 hE) rfl
  refine (SimRun.then_exists_steps (k := 16) (simPre pre hh (Q := fun t a c => t.pc = pcv 98 ∧ HoutAt t a ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 22 1)
    ?_) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  · rintro t a c ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun r hr => (h3 r).trans (rw3 r hr), fun x hx => (h4 x fun r hr => hx r (by simp at hr; simp [hr])).trans (mw x hx),
      costMono (costAdd (costSteps _ _) h5) (by decide) (by decide)⟩
  · rintro t a c ⟨h1, h2, h3, h4, h5⟩ _
    have s2 := stp b153 (by decide) t h1 (by simp [Result.obligs, b153.res, Oblig.all])
    have m2 : ∀ a, (b153.res.toState t).getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have r2 : RegsPreserved chClob t (b153.res.toState t) := SymState.regsPreserved rfl t _
    obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec codeAt_VF_hout_nodem (b153.res.toState t) rfl ((r2 .x3 (by decide)).trans ((h3 .x3 (by decide)).trans hI.lr.x3)) a ((m2 _).trans (by simpa using h2 0 (by decide)))
      ((m2 _).trans (h2 1 (by decide))) ((m2 _).trans (h2 2 (by decide)))
    exact ⟨y, _, _, by decide, s2.trans s3, yp.trans (show pcv 99 &&& ~~~1#64 = pcv 99 by decide), ⟨y10, y11, y12⟩, (h3.trans r2 hid hid).trans yr hid (by decide),
      fun x hx => ((ym x).trans (m2 x)).trans (h4 x hx), costMono (costAdd h5 (costSteps _ _)) (by decide) (by decide)⟩

/-! ### The leaf -/

/-- The leaf node, or nothing if the word is rejected. -/
def leafO (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (Option Node) := if FoldOK l ds then some <$> foldLeafM l tree lf ds x else pure none

/-- `fold_ok`, chains and leaf hash. -/
theorem leaf_spec (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hds : WotsOK l ds) (hF : Fr s0 s)
    (hR : LR s0 l tree lf s) (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 52) :
    SimRun verifyImage s (leafO l tree lf ds fun c => p.chainLike (1 + htChainOff l + c)) (1726 + 28 * htV l) (fun t o c =>
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c (1726 + 28 * htV l) (htV l + 1) ∧
      match o with
      | none => t.pc = 0x10f0#64
      | some nd => t.pc = pcv 99 ∧ ∃ raw, nd = merkleNodeOf raw ∧ NodeRegs t .x10 .x11 .x12 nd) := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, hL1, hW, hW1, hO, _, hV⟩ := htL_le l hl
  obtain ⟨hA, hA'⟩ := foldA_eq l hl
  obtain ⟨d1, d2, d3⟩ := hds
  have hd : ∀ c < htL l, ds.getD c 0 < htW l := fun c hc => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact d2 _ (List.getElem_mem _)
  obtain ⟨u, k, hk, s1, ur, um, hu⟩ := chains_init V X hl hF hR hD hd hpc
  unfold leafO
  by_cases hok : FoldOK l ds
  swap
  · rw [if_neg hok] at hu ⊢
    exact (simPure _ s1 ⟨ur, um, costMono (costSteps _ _) (by omega) (Nat.zero_le _), hu⟩).conseq (by omega) (fun _ _ _ h _ => h)
  rw [if_pos hok] at hu ⊢
  obtain ⟨up, hI⟩ := hu
  have fx := fixC_le l hl
  have st : stC ds (foldA l) 0 + stC ds 3 (foldA l) = htV l := by
    have a1 := stC_drop ds (foldA l) 0 (by omega)
    have a2 := stC_drop ds 3 (foldA l) (by omega)
    rw [hA, List.drop_eq_nil_of_le (by omega), List.sum_nil] at a2
    rw [Nat.zero_add, List.drop_zero, d3] at a1
    omega
  unfold foldLeafM lowM highM
  simp only [map_bind, map_pure]
  have h1 := chain_loop V X hl hlf hd (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (foldA l) 0 [] u (by omega) rfl hI
    (by rw [if_pos (by omega)]; exact up) (fun c' r _ h2 _ => by rw [chI, if_pos (by omega)])
  refine (simPre s1 (SimRun.bind_flat h1 (m₂ := fixC l 3 (foldA l) + 28 * stC ds 3 (foldA l) + 39) (Q := fun t o c => RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧
    Cost c (fixC l (foldA l) 0 + 28 * stC ds (foldA l) 0 + (fixC l 3 (foldA l) + 28 * stC ds 3 (foldA l) + 41)) (htV l + 1) ∧ match o with
      | none => t.pc = 0x10f0#64
      | some nd => t.pc = pcv 99 ∧ ∃ raw, nd = merkleNodeOf raw ∧ NodeRegs t .x10 .x11 .x12 nd) (fun t es c ht _ => ?_)) (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ht
    rw [List.nil_append, Nat.zero_add] at q3
    rw [Nat.zero_add] at q1
    have h2 := chain_loop V X hl hlf hd (fun c => foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) 3 (foldA l) es t (by omega) q2 q3 q1
      (fun c' r h1 _ _ => by rw [chI, if_neg (by omega), List.take_left' q2])
    refine (SimRun.bind_flat h2 (m₂ := 39) (fun v ts c' hv _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hv
    rw [hA] at w1 w3
    rw [if_neg (lt_irrefl _)] at w1
    refine (SimRun.bind_flat (leaf_hash X hl hlf q2 w2 w3 w1) (m₂ := 0) (fun z a k' hz _ => simPure _ (Steps.refl z) ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨z1, z2, z3, z4, z5⟩ := hz
    exact ⟨((ur.trans q4 hid (by decide)).trans w4 hid (by decide)).trans z3 hid (by decide), ((um.trans q5).trans w5).trans z4,
      costMono (costAdd q6 (costAdd w6 (costAdd z5 (costSteps 0 0)))) (by omega) (by omega), z1, a, rfl, z2⟩
  · rintro t o c ⟨q1, q2, q3, q4⟩
    exact ⟨q1, q2, costMono (costAdd (costSteps _ _) q3) (by omega) (by omega), q4⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
