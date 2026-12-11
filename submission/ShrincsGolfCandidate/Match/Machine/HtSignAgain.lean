import ShrincsGolfCandidate.Match.Machine.HtSignTreeR
import ShrincsGolfCandidate.Match.Machine.Hash

/-!
# The end of a tree round: word 129 of `ht_sign` and `hs_again`

The program asks the message call of the accepted pair once more and drops the answer. With `mid_run` this gives `TreeRSpec`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS.TR

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The scheme side -/

/-- The repeated call, after a success. -/
def askTop (tr lf l : Nat) : Nat ⊕ (LayerOut × List Nat) → OracleComp HashSpec (Nat ⊕ (LayerOut × List Nat))
  | .inl k => pure (.inl k)
  | .inr x => do
    let _ ← hQuery (wireHWots (l + 1) tr lf 0 x.1.top.1 x.1.top.2)
    pure (.inr x)

/-- The repeated call is the last one of the tree. -/
theorem signTree_again (U : WordFn) (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) : signTreeS (againU U) seed p l ctr pre up ds =
    signTreeS U seed p l ctr pre up ds >>= askTop (htTree (l + 1) p.nat) (p.leafAt (l + 1)) l := by
  simp only [signTreeS, htTreeU, againU, bind_assoc]
  refine bind_congr fun lv => bind_congr fun r => ?_
  rcases r with _ | ⟨q, a⟩
  · simp only [pure_bind, askTop]
  · simp only [pure_bind, bind_assoc, askTop, nodesOf, upCtx, if_true]

/-! ### The program -/

shrincs_block a0 := symRun {} (hsC 109 1) (hsP 109) 60
shrincs_block a1 := symRun { noAlias := true } (CODE_hs_again.take 10) SG_PC_hs_again 60
shrincs_block a2 := symRun {} ((CODE_hs_again.drop 10).take 1) (SG_PC_hs_again + 40#64) 60

/-- The block of the call (`CODE_hs_again[0..9]` + `hdr_go`). -/
theorem a1_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = SG_PC_hs_again) (hgp : s.getReg .x3 = 0x1000#64) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    ∃ t, Steps signImage s 19 19 t ∧ t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧ t.getReg .x1 = SG_PC_hs_again + 40#64 ∧
      (∀ j < 8, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
          nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
        else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0) ∧
      RegsPreserved [.x1, .x6, .x7] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  obtain ⟨a0', a1', _⟩ := ha
  obtain ⟨b0', b1', _⟩ := hb
  simp only [bv_ofNat_add, Nat.reduceAdd] at a0' a1' b0' b1'
  have ew : TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 + nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49 = 4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : l + 1 < 16), Nat.mod_eq_of_lt (by omega : lf < 4096)]; unfold TAG_H_WOTS; omega
  have hc : CodeAt signImage SG_PC_hs_again (CODE_hs_again.take 10) := by have := CodeAt.sub codeAt_SG_hs_again 0 10 (by decide); simpa using this
  have s1 : Steps signImage s 10 10 (a1.res.toState s) := symRun_sound a1 hc s hpc (by ev [a1.res, hgp]; decide)
  have p1 : (a1.res.toState s).pc = SG_PC_hs_again + 44#64 := by simp only [Result.toState_pc, a1.res, E.eval]; decide
  have u1 : (a1.res.toState s).getReg .x1 = SG_PC_hs_again + 40#64 := by simp only [Result.toState_getReg, RegFile.get, a1.res, E.eval]; decide
  have r1 : RegsPreserved [.x1, .x6, .x7] s (a1.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1010, 0x1030)] s (a1.res.toState s) := memOne (by decide) fun x hx => by
    have k : ∀ n : Nat, 0x1010 ≤ n → n < 0x1030 → x ≠ BitVec.ofNat 64 n := hx
    ev [a1.res, hgp]; simp [k]
  have w2 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 2)) = nodeLo0 a := by ev [a1.res, hgp, ADDR_HBUF]; simp [a0']
  have w3 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 3)) = nodeLo1 a := by ev [a1.res, hgp, ADDR_HBUF]; simp [a1']
  have w4 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 4)) = nodeLo0 b := by ev [a1.res, hgp, ADDR_HBUF]; simp [b0']
  have w5 : (a1.res.toState s).getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 5)) = nodeLo1 b := by ev [a1.res, hgp, ADDR_HBUF]; simp [b1']
  obtain ⟨t, s2, p2, o0, o1, o6, o7, r2, m2⟩ := hdrGo_run p1 ((r1 .x3 (by decide)).trans hgp) (by omega) hlf
    ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21) ((r1 _ (by decide)).trans h22)
  refine ⟨t, s1.trans s2, p2, (r2 _ (by decide)).trans u1, fun j hj => ?_, r1.trans r2 (fun _ h => h) (by decide), fun x hx => ?_⟩
  · rw [ew]
    interval_cases j
    · exact o0
    · exact o1
    · rw [m2 _ (by rng; decide)]; exact w2
    · rw [m2 _ (by rng; decide)]; exact w3
    · rw [m2 _ (by rng; decide)]; exact w4
    · rw [m2 _ (by rng; decide)]; exact w5
    · exact o6
    · exact o7
  · rngat hx; rw [m2 x (by rng; omega), m1 x (by rng; omega)]

/-- Word 109 and `hs_again`. -/
theorem again_run {s : MachineState} {l tr lf : Nat} {a b : Node} (hpc : s.pc = hsP 109) (hgp : s.getReg .x3 = 0x1000#64) (hl : l < 3) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 (l + 1))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (ha : NodeAt s (BitVec.ofNat 64 0x100040) a) (hb : NodeAt s (BitVec.ofNat 64 0x100060) b)
    (ka : InMerkle a) (kb : InMerkle b) :
    SimRun signImage s (hQuery (wireHWots (l + 1) tr lf 0 a b)) 28 (fun t _ c => t.pc = hsP 140 ∧ RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 28 1) := by
  have s0 : Steps signImage s 1 1 (a0.res.toState s) := hs_steps 109 1 a0 (by decide) s hpc (by simp [Result.obligs, a0.res, Oblig.all])
  have r0 : RegsPreserved [] s (a0.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ x, (a0.res.toState s).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have p0 : (a0.res.toState s).pc = SG_PC_hs_again := by simp only [Result.toState_pc, a0.res, E.eval]
  generalize a0.res.toState s = s' at *
  have M0 : MemEqOutside [] s s' := fun x _ => m0 x
  obtain ⟨u, s1, p1, u1, hw, r1, m1⟩ := a1_run p0 ((r0 _ (by simp)).trans hgp) hl hlf ((r0 _ (by simp)).trans h20) ((r0 _ (by simp)).trans h21) ((r0 _ (by simp)).trans h22)
    (node_frame M0 ha (by decide) (by simp)) (node_frame M0 hb (by decide) (by simp)) ka kb
  have hh := S2769.Machine.hash64Go_spec codeAt_SG_hash_merge_m u p1 ((r1 .x3 (by decide)).trans ((r0 _ (by simp)).trans hgp)) _ hw
  have hq : mkQuery 1 le_rfl (fun j => if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + ((l + 1) % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
    else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0) =
    wireHWots (l + 1) tr lf 0 a b := rfl
  rw [hq] at hh
  refine srun (m := 7) (s0.trans s1) ?_ (by decide)
  refine hh.then_steps_var (M := 1) ?_
  rintro z ans _ ⟨hzp, -, -, -, -, -, -, -, -, hzr, hwo, rfl⟩ _
  rw [u1, show (SG_PC_hs_again + 40#64) &&& ~~~1#64 = SG_PC_hs_again + 40#64 by decide] at hzp
  have s2 := symRun_sound a2 (CodeAt.sub codeAt_SG_hs_again 10 1 (by decide)) z hzp (by simp [Result.obligs, a2.res, Oblig.all])
  have r3 : RegsPreserved [] z (a2.res.toState z) := SymState.regsPreserved rfl z _
  have m3 : ∀ x, (a2.res.toState z).getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  refine ⟨1, 1, _, le_rfl, s2, by simp only [Result.toState_pc, a2.res, E.eval]; decide, fun r hr => ?_, fun x hx => ?_, ?_⟩
  · rw [r3 r (by simp), hzr r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide), r0 r (by simp)]
  · rngat hx
    rw [m3, hwo x (by rng; omega), m1 x (by rng; omega), m0]
  · simp only [Cost, ExecCost.add]; omega

/-- **One tree of `ht_sign`.** -/
theorem tree_round (hT : HtTreeUSpec) : TreeRSpec := by
  intro s seed t3 gd F l ctr pre up ds hF hl hpc hgp env wt sb h8
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hlu : gd.pos.leafAt (l + 1) < 1024 := lt_of_lt_of_le (pos_nums gd.pos (l := l + 1) (by omega)).1 ((by decide : ∀ k < 4, htN k ≤ 1024) _ (by omega))
  have hLu : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
  obtain ⟨o1, o2, o3⟩ := off_nums (l := l) (by omega)
  obtain ⟨_, _, _, _, h37, _⟩ := pos_nums gd.pos (l := l) (by omega)
  have hmA : ∀ j, mnodeA j = 0x30a0 + 32 * j := fun _ => rfl
  rw [signTree_again]
  have hm := mid_run hT s seed t3 gd F l ctr pre up ds hF hl hpc hgp env wt sb h8
  generalize trCyc l + msCyc l + PC * mTop l = T at *
  refine (SimRun.bind_flat (m₂ := 28) hm ?_).conseq (by omega) fun _ _ _ h _ => h
  rintro t r c ⟨rt, mt, ct, hr⟩ _
  rcases r with k | ⟨o, d⟩
  · exact sdone (Steps.refl _) ⟨rt, mt, cost_mono (cost_add ct (cost_st 0 0)) (by omega) (by omega), hr⟩ (Nat.zero_le _)
  obtain ⟨p1, lr, got, lim, pt, ⟨na, nb⟩, ka, kb⟩ := hr
  have q := (again_run p1 ((rt .x3 (by decide)).trans hgp) hl hlu lr.x20 lr.x21 lr.x22 na nb ka kb).map fun _ => (.inr (o, d) : Nat ⊕ (LayerOut × List Nat))
  rw [map_eq_bind_pure_comp] at q
  refine q.conseq (by omega) ?_
  rintro u _ c2 ⟨_, ⟨p2, r2, m2, c2'⟩, rfl⟩ _
  refine ⟨rt.trans r2 (fun _ h => h) (by decide), fun a ha => ?_, cost_mono (cost_add ct c2') (by omega) (by omega), p2, LR.keep lr r2 (by decide),
    ⟨?_, wdigs_frame m2 got.wd hLu (by rng; omega), got.lt⟩, ⟨?_, ?_, w2_frame (by omega) m2 lim.rem (by rng; omega), fun c hc => ?_, fun j hj => ?_⟩, pt.frame m2 (by omega) (by rng; omega)⟩
  · rw [m2 a, mt a ha]
    simp only [treeR, uMem, List.cons_append, List.nil_append] at ha
    rngat ha
    omega
  · rw [← got.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
  · rw [← lim.ctr, ctr_addr]; exact fr m2 (by omega) (by rng; omega)
  · have := lim.nonce
    rw [NonceAt, non_addr] at this ⊢
    exact (fr m2 (by omega) (by rng; omega)).trans this
  · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
    exact node_frame m2 (lim.chains c hc) (by omega) (by rng; omega)
  · have e : laySlot gd.pos l + j < pEnd gd.pos l := Nat.add_lt_add_left hj _
    exact node_frame m2 (lim.path j hj) (by rw [hmA]; omega) (by rng; rw [hmA]; omega)

end ShrincsGolfCandidate.S2769.Machine.HtS.TR
