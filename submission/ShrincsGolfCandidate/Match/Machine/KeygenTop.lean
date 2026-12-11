import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.KeygenTree
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.TopP

/-! # The keygen program computes `keygenIdealS searchP` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace KeygenTopP

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 26)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg ((CODE_kg_start.drop k).take len) (PK k) fuel SymState.init = true := by decide) :
    SafeSteps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_safe_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho hcs

shrincs_block k1 := symRun {} ((CODE_kg_start.drop 1).take 1) (PK 1) 10
shrincs_block k2 := symRun {} ((CODE_kg_start.drop 2).take 7) (PK 2) 20
shrincs_block k9 := symRun {} ((CODE_kg_start.drop 9).take 5) (PK 9) 20
shrincs_block k14 := symRun {} ((CODE_kg_start.drop 14).take 5) (PK 14) 20
shrincs_block k19 := symRun ⟨true⟩ ((CODE_kg_start.drop 19).take 7) (PK 19) 30

private theorem fit_inMerkle {t : Tr} {v : VT} (h : Fit t v) : InMerkle v.val := by
  cases t <;> cases v <;> first | exact h.1 | exact False.elim h

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PK k) (d : PK k &&& ~~~1#64 = PK k) : t.pc = PK k := by
  rw [h, hx, d]

/-- The public key in two words. -/
theorem read_pk (t : MachineState) (ans : BitVec 256) (h0 : t.getMem 32#64 = ans.extractLsb' 0 64) (h1 : t.getMem 40#64 = ans.extractLsb' 64 64) :
    readBuffer t 32 16 = pkRootOf ans := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = ans.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb', pkRootOf, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add,
    show 64 * (i / 64) + i % 64 = i by omega]

/-- The two children of the root in `x12..x17`, or zeros after a failed search. -/
theorem top_run (t : MachineState) (hpc : t.pc = PK 2) (top : Option (VT × VT))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) :
    let pr := (top.map nodesOf).getD (0, 0)
    ∃ u n, n ≤ 12 ∧ SafeSteps keygenImage t n n u ∧ u.pc = PK 14 ∧ u.getReg .x3 = t.getReg .x3 ∧
      NodeRegs u .x12 .x13 .x14 pr.1 ∧ NodeRegs u .x15 .x16 .x17 pr.2 := by
  have s1 := blk k2 (by decide) t hpc trivial
  cases top with
  | none =>
    have p1 : (k2.res.toState t).pc = PK 14 := by
      change (if (t.getReg .x10 == 0#64) = true then _ else _) = _
      rw [h]; rfl
    exact ⟨_, 7, by decide, s1, p1, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  | some p =>
    have p1 : (k2.res.toState t).pc = PK 9 := by
      change (if (t.getReg .x10 == 0#64) = true then _ else _) = _
      rw [h.1]; rfl
    have s2 := blk k9 (by decide) (k2.res.toState t) p1 (by
      simp only [Result.obligsSafe, k9.res, Oblig.allSafe])
    have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
      intro x i hx
      cases x with
      | low _ _ => exact hx.1
      | up _ _ _ => exact hx.1
    have n0 := v _ _ h.2.left
    have n1 := v _ _ h.2.right
    have hfit := h.2.fit
    have hhi1 : nodeHiBit p.1.val = 0 := merkle_hiBit_zero (fit_inMerkle hfit.1)
    have hhi2 : nodeHiBit p.2.val = 0 := merkle_hiBit_zero (fit_inMerkle hfit.2)
    have m2 : ∀ a, (k2.res.toState t).getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    refine ⟨_, 12, le_rfl, s1.trans s2, rfl, rfl, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n0.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n0.2.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, k2.res, RegFile.get, E.eval]
      change 0#64 = BitVec.ofNat 64 (nodeHiBit p.1.val); rw [hhi1]
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n1.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, RegFile.get, E.eval]; exact n1.2.1
    · simp only [Result.toState, SymState.toState_getReg, k9.res, k2.res, RegFile.get, E.eval]
      change 0#64 = BitVec.ofNat 64 (nodeHiBit p.2.val); rw [hhi2]

/-- SafeSteps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2100

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run_safe (sk : SecretKey) :
    SafeSimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 1)) := by
  obtain ⟨s, hs0, h1, h2, hgp, hseed, htab, hzr⟩ := keygen_start sk
  have hs := hs0.trans (blk k1 (by decide) s h1 trivial)
  set u := k1.res.toState s
  have hT := KgTree.kg_htTree_spec u (skSeedOf sk) rfl hgp h2 hseed htab hzr
  unfold keygenIdealS
  refine SafeSimRun.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 50) hs ?_ (by unfold KG_STEPS; simp only [k1.res]; omega)
  refine SafeSimRun.bind_flat hT ?_
  rintro t ⟨nds, mids, top⟩ c ⟨t1, tgp, hc, htop⟩ _
  obtain ⟨t', n, hn, st, p', x3', n0, n1⟩ := top_run t (rpc 2 t1 rfl (by decide)) top htop
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at n0 n1 ⊢
  have hs' := blk k14 (by decide) t' p' trivial
  set v := k14.res.toState t'
  have vgp : v.getReg .x3 = 0x1000#64 := x3'.trans tgp
  have hM := S2769.Machine.hashMergeM_spec_buf_safe codeAt_KG_hash_merge_m v rfl vgp KIND_H_HT 3 0 0 8 p.1 p.2
    (show (8 <<< 28 ||| 12800#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    n0.1 n0.2.1 n0.2.2 n1.1 n1.2.1 n1.2.2
  refine SafeSimRun.steps_run (m := 24) (st.trans hs') (SafeSimRun.bind_flat hM (m₂ := 6) (ideal₂ := fun ans => pure (pkRootOf ans)) ?_) (by simp only [k14.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, -, -, wr, -, -, -, -, -, rfl⟩ _
  have wgp : w.getReg .x3 = 0x1000#64 := (wr .x3 (by decide)).trans vgp
  have hb := blk k19 (by decide) w (rpc 19 w1 rfl (by decide)) (by
    simp only [Result.obligsSafe, k19.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, wgp]; decide)
  refine (SafeSimRun.of_steps_val (pkRootOf ans) hb).conseq (by decide) ?_
  rintro x pk c'' ⟨rfl, rfl, rfl⟩ _
  refine ⟨?_, rfl, rfl, read_pk _ ans ?_ ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_KG_kg_start 25 _ rfl (k19.res.toState w) rfl, decode_ecall]
  · simp only [Result.toState_getMem, memEval, k19.res, Addr.eval, E.eval, wgp]; exact w2
  · simp only [Result.toState_getMem, memEval, k19.res, Addr.eval, E.eval, wgp]; exact w3
  · obtain ⟨c1, c2⟩ := hc
    simp only [Cost, ExecCost.add, k1.res, k14.res, k19.res, ORACLE_QUERY_RISCV_CYCLES] at c1 c2 ⊢
    constructor <;> omega

theorem all_run (sk : SecretKey) :
    SimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 1)) :=
  (all_run_safe sk).toSimRun

end KeygenTopP

theorem kg_limit : KeygenTopP.KG_STEPS < CYCLE_LIMIT ∧ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + (trCyc 3 + msCyc 3 + 2300) + 1000 < CYCLE_LIMIT := by decide +kernel

/-- **The keygen program**: output, compressions and cycles. -/
theorem keygen_sim (sk : SecretKey) : ExecSim
    (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission69 .keygen sk)) (keygenIdealS searchP sk) :=
  (KeygenTopP.all_run sk).halt kg_limit.1 fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ => by
    refine ⟨h1, h2, ?_, h4, rfl, ?_⟩
    · rw [h3]; rfl
    · have hl := kg_limit.2
      have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES h5.2
      have := h5.1
      change c.cycles + 1 < CYCLE_LIMIT
      exact (fun (a b b2 S L : Nat) (h1 : a ≤ b + S) (h2 : b ≤ b2) (h3 : b2 + S + 1000 < L) => (by omega : a + 1 < L)) _ _ _ _ _ this hb hl

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- `ProgOkP` for keygen. -/
theorem keygen_ok_of : ProgOkP layout69 images69 .keygen := by
  intro h sk
  have ho := eval_run_output submission69 .keygen sk h
  have hb := eval_run_compressions submission69 .keygen sk h
  have hy := eval_run_cycles submission69 .keygen sk h
  have hc := hashCalls_run submission69 .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := (keygen_sim sk).eval h
  refine ⟨?_, (hb.trans h3).trans (Base.compBlocks_map h _ _).symm, (hc.trans ((keygen_sim sk).hashCalls_eq h)).trans (Base.hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

end
