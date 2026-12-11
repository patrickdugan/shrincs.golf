import ShrincsGolfCandidate.Match.Machine.SignBoot
import ShrincsGolfCandidate.Match.Machine.SignTopInit
import ShrincsGolfCandidate.Match.TopP

/-! # The whole run of sign, from the statements of its routines (`IfaceSign.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The first state -/

/-- The first `n` words of a byte list. One pass, for the kernel. -/
def wordsOf : Nat → List Byte → List Word
  | 0, _ => []
  | n + 1, l => bytesToWordLE (l.take 8) :: wordsOf n (l.drop 8)
theorem wordsOf_get : ∀ (n i : Nat) (l : List Byte), i < n → (wordsOf n l).getD i 0 = bytesToWordLE ((l.drop (8 * i)).take 8)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, l, _ => by simp [wordsOf]
  | n + 1, i + 1, l, h => by
    rw [wordsOf, List.getD_cons_succ, wordsOf_get n i _ (by omega), List.drop_drop, show 8 + 8 * i = 8 * (i + 1) by ring]

theorem ms_len : msBytes.length = 4480 := by decide +kernel
theorem ms_words : wordsOf 560 msBytes = msWords := by decide +kernel

theorem sign_fold (sk : SecretKey) (msg : Message) : initialState submission69 .sign (sk, msg) =
    (((RodInit.dataSt SG_DB sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
      (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 (BitVec.ofNat 64 SG_DB) := by
  have h : initialState submission69 .sign (sk, msg) =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) sgData).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
      (BitVec.ofNat 64 (dataBase signImage)) := rfl
  rw [h, dataBase_sign]

private theorem getReg_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) (r : Reg) :
    (s.writeBytesAsWords base bs).getReg r = s.getReg r := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem sign_init (sk : SecretKey) (msg : Message) : let s := initialState submission69 .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffd50#64 ∧ s.getReg .x8 = 0#64 ∧ SkSeedInMem s (skSeedOf sk) ∧
    SkPrfInMem s (skPrfOf sk) ∧ MsgInMem s msg ∧ SgGen.LebAt s ∧
    ∀ a : Word, 80 ≤ a.toNat → a.toNat < SG_DB → s.getMem a = 0 := by
  rw [sign_fold]
  set d := RodInit.dataSt SG_DB sgData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h2
  have m : ∀ a, (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)).getMem a = d.getMem a := fun a h =>
    (m a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have k : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  have hleb : SgGen.LebAt (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)) :=
    ((SgGen.LebAt.of_writeBytesAsWords initialMachine).writeBytesAsWords_below (BitVec.ofNat 64 0) (bytes sk)
      (by rw [RodInit.len_bytes sk]; decide)).writeBytesAsWords_below (BitVec.ofNat 64 48) (bytes msg)
      (by rw [RodInit.len_bytes msg]; decide) |>.setReg .x2 _
  refine ⟨by simp only [h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide),
    by rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), h2, getReg_writeBytesAsWords, h1, getReg_writeBytesAsWords, hd, RodInit.dataSt, getReg_writeBytesAsWords]; rfl,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 2 (by decide)).trans (RodInit.seed_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 3 (by decide)).trans (RodInit.seed_hi sk)))⟩,
    ⟨(m _).trans ((m2 _ (.inl (by decide))).trans ((k 0 (by decide)).trans (RodInit.prf_lo sk))),
      (m _).trans ((m2 _ (.inl (by decide))).trans ((k 1 (by decide)).trans (RodInit.prf_hi sk)))⟩,
    fun i hi => (m _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega)),
    hleb,
    fun a h h' => (hi_eq a h).trans (RodInit.data_zero SG_DB 688 _ _ SgGen.data_length (by decide) h')⟩

/-! ### The end -/

shrincs_block t195 := symRun {} (mC 157 2) (mP 157) 60
shrincs_block tEx := symRun {} (rawMC 135 1) (rawMP 135) 60
shrincs_block t198 := symRun {} (mC 160 1) (mP 160) 60
shrincs_block t199 := symRun {} (mC 161 2) (mP 161) 60

/-- The program stands at its last `ecall`. -/
def Done (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit. -/
theorem end_run (PK : PackSpec) (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 157
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 80003 ∧ Steps signImage s k cyc t ∧ cyc ≤ 80003 ∧ Done t o := by
  cases o with
  | none =>
    have s1 : Steps signImage s 2 2 (t195.res.toState s) := m_steps 157 2 t195 (by decide) s h trivial
    have s2 : Steps signImage (t195.res.toState s) 1 1 (tEx.res.toState (t195.res.toState s)) :=
      raw_m_steps 135 1 tEx (by decide) _ (by simp [Result.toState_pc, t195.res, E.eval]; decide) trivial
    refine ⟨3, 3, _, by decide, s1.trans s2, by decide, ?_, rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 136 0x00000073#32 rfl _ (by simp [Result.toState_pc, tEx.res, E.eval]; decide), decode_ecall]
  | some sig =>
    obtain ⟨p, h2, h3, h4, hro, ps, nds, gd, he, hn, hh, hs, hm, hg, rfl⟩ := h
    have s1 : Steps signImage s 1 1 (t198.res.toState s) := m_steps 160 1 t198 (by decide) s p trivial
    have q2 : ((t198.res.toState s).getReg .x2).toNat = 0xffe4f0 := by change (s.getReg .x2).toNat = _; rw [h2]; rfl
    have hM : RO_R0 = 0xffe4f0 := rfl
    have hMS : RO_MS = 0xffe7f0 := rfl
    have hB : MS_TAB_END = 0xdd3000 := rfl
    obtain ⟨u, k, cyc, hk, hc, s2, ⟨p2, r2, m2⟩, hb⟩ := PK (t198.res.toState s) ps nds gd rfl h3 h4 he hn hh hs (fun i hi => hro i hi)
      ⟨hm.r0, hm.r1, hm.ctr, hm.top, hm.carried, hm.chains, hm.nonce, hm.nodes⟩ (hg.frame fun _ _ => rfl) (by unfold StackMS MEMORY_BYTES; omega) (by omega)
    have p2' : u.pc = mP 161 := p2.trans (by simp [Result.toState_getReg, t198.res, RegFile.get, E.eval]; decide)
    have s3 : Steps signImage u 2 2 (t199.res.toState u) := m_steps 161 2 t199 (by decide) u p2' trivial
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, rfl, rfl, fun sig h => ?_⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 136 0x00000073#32 rfl _ (by simp [Result.toState_pc, t199.res, E.eval]; decide), decode_ecall]
    · cases h; exact hb

/-! ### The whole run -/

abbrev MAIN_STEPS (T L : Nat) : Nat := 11 + T + 47700 + 29 + L + 80003
abbrev MAIN_CYC (T L : Nat) : Nat := 11 + T + 47700 + 158 + L + 80003

/-- The run from a state like the first one, with the loop as a hypothesis. -/
theorem body_run (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (PK : PackSpec) (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat)
    (f : Scheme.Top → RVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ t3 r0 x, Head x seed msg t3 r0 M_FTS 0 0 [] [] → SimRun signImage x (f t3 r0) L (LoopPost K))
    (hpc : s.pc = 0x1004#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64) (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (htb : MsTabs s) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0) :
    SimRun signImage s (htTreeS searchP seed 3 0 none [] >>= fun t => match t.top with
        | none => pure none
        | some p => hQuery (wirePrfMsg prf msg) >>= fun a => f ⟨t.nds, p⟩ (rOfAns a))
      (MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) L) (fun t o c => Done t o ∧ c.cycles ≤ MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) K) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have s1 : Steps signImage s 9 9 (t0.res.toState s) := m_steps 1 9 t0 (by decide) s hpc trivial
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RO_R0 := h2
  have q3 : (t0.res.toState s).getReg .x3 = 0x1000#64 := h3
  have q4 : (t0.res.toState s).getReg .x4 = 0x1000000#64 := h4
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := HT (t0.res.toState s) seed 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + 640 * 3)) rfl q3 rfl (by decide) (Or.inl rfl)
    (fun i hi => (m1 _).trans (hro.meta (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide) (fun i hi => (m1 _).trans (htb 3 (by decide) i hi)) (by decide) (by rw [q2]; decide) (by decide)
    ⟨hsd.1, hsd.2⟩ (fun p h => by cases h) (fun p h => by cases h) (fun c => by rw [List.getD_nil]; decide) (by unfold StackMS; rw [q2]; decide) rfl rfl rfl rfl rfl
      (by change s.getReg .x4 + 0xfffffffffffffbf0#64 = _; rw [h4]; decide) rfl
  have q1 : (t0.res.toState s).getReg .x1 = mP 10 := rfl
  generalize t0.res.toState s = v at *
  generalize trBl 3 = B at *
  generalize trCyc 3 + msCyc 3 = C at *
  refine srun (m := C + B + (1 + 47700 + 29 + L + 80003)) s1 ?_ (by unfold MAIN_STEPS; omega)
  refine sbind hT (m₂ := 1 + 47700 + 29 + L + 80003) ?_ (by omega)
  rintro u ⟨nds, mids, top⟩ c1 ⟨⟨p1, r1, M1⟩, hc1, hlv, -, htop⟩
  dsimp only at hlv htop ⊢
  have sp : (v.getReg .x2).toNat = 0xffe4f0 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, hA, hB, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u.getMem a = s.getMem a :=
    fun a ha => (M1 a (by omega)).trans (m1 a)
  rw [q1] at p1
  replace p1 : u.pc = mP 10 := p1.trans (by decide)
  obtain ⟨h3', h4'⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3'
  have s0 : Steps signImage u 1 1 (t10.res.toState u) := m_steps 10 1 t10 (by decide) u p1 trivial
  have p0 : (t10.res.toState u).pc = if u.getReg .x10 == 0#64 then mP 157 else mP 11 := rfl
  cases top with
  | none =>
    dsimp only at htop ⊢
    rw [htop] at p0
    obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK _ none p0
    refine sdone (s0.trans s3) ⟨hD, ?_⟩ (by omega)
    simp only [ExecCost.add, MAIN_CYC]; omega
  | some p =>
  dsimp only at htop ⊢
  obtain ⟨x10, hpair⟩ := htop
  rw [x10] at p0
  replace p0 : (t10.res.toState u).pc = mP 11 := p0
  have m0 : ∀ a, (t10.res.toState u).getMem a = u.getMem a := fun a => rfl
  have x2 : (t10.res.toState u).getReg .x2 = u.getReg .x2 := rfl
  have x3 : (t10.res.toState u).getReg .x3 = u.getReg .x3 := rfl
  have x4 : (t10.res.toState u).getReg .x4 = u.getReg .x4 := rfl
  generalize t10.res.toState u = u' at *
  have k2 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RO_R0 ≤ a.toNat → u'.getMem a = s.getMem a :=
    fun a ha => (m0 a).trans (k1 a ha)
  have lv : TopTreeAt u' ⟨nds, p⟩ := TopTreeAt.frame (s := u) ⟨hlv, hpair⟩ fun a _ => m0 a
  obtain ⟨w, k, cyc, hk, hcyc, s2, p2, wx1, w2, w3, w4, hq, fx, mz⟩ := mid_run u' p0 (x3.trans ((r1 _ (by decide)).trans q3)) (x4.trans ((r1 _ (by decide)).trans q4)) (seed := seed) (prf := prf) (msg := msg)
    ⟨(k2 _ (by decide)).trans hsd.1, (k2 _ (by decide)).trans hsd.2⟩ ⟨(k2 _ (by decide)).trans hpr.1, (k2 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi))
    (fun j hj i hi => (k2 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (htb j hj i hi)) lv
    ⟨fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
     fun i hi => (k2 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩
    (fun a h1 h2 => (k2 a (by omega)).trans (hz a (by omega) (by omega)))
  refine srun (m := 29 + (L + 80003)) (s0.trans s2) ?_ (by omega)
  refine sbind (salt0_run w p2 wx1 (w2.trans (x2.trans ((r1 _ (by decide)).trans q2))) w3 w4 hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k2 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 80003) ?_ (by omega)
  rintro x ans c2 ⟨hc2, hH⟩
  refine (hloop _ _ x hH).then_steps_var (M := 80003) ?_
  rintro y o c3 ⟨hc3, ho⟩ _
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run PK y o ho
  refine ⟨k', cyc', t, hk', s3, hD, ?_⟩
  simp only [ExecCost.add, MAIN_CYC] at hc3 ⊢; omega

end SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- **The sign program**, for every hash. -/
theorem sign_sim (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (P0 : Pre0Spec) (HS : HtSignSpec) (PK : PackSpec) (sk : SecretKey) (msg : Message) : ExecSim
    (fun e o blks _ => e.exit = (if o.isSome then .success else .failure) ∧ (∀ sig, o = some sig → readBuffer e.state 80 S_BYTES = sig) ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT (initialState submission69 .sign (sk, msg))) (signIdealS searchP (againU fullUP) sk msg) := by
  obtain ⟨hpc, h2, h8, hsd, hpr, hms, hleb, hz⟩ := SgTop.sign_init sk msg
  obtain ⟨u, k, cyc, hk, hc, hboot, up, u2, u3, u4, ums, ur0, ur1, ur14, umt, uro, umem⟩ :=
    SignBoot.run _ hpc h2 h8 hleb (fun a ha hb => hz a (by omega) (by change a.toNat < 0xfffd50; omega))
  have hseed : SkSeedInMem u (skSeedOf sk) :=
    ⟨(umem _ (by decide)).trans hsd.1, (umem _ (by decide)).trans hsd.2⟩
  have hprf : SkPrfInMem u (skPrfOf sk) :=
    ⟨(umem _ (by decide)).trans hpr.1, (umem _ (by decide)).trans hpr.2⟩
  have hmsg : MsgInMem u msg := fun i hi =>
    (umem (BitVec.ofNat 64 (48 + 8 * i)) (by rw [bv_ofNat_toNat_of_lt (by omega)]; change _ < 0xffe4f0; omega)).trans (hms i hi)
  have utab : MsTabs u := by
    intro j hj i hi
    rw [bv_ofNat_add, show RO_MS + 640 * j + 8 * i = 0xffe7f0 + 8 * (80 * j + i) by
      change 0xffe7f0 + 640 * j + 8 * i = _; omega]
    exact ums _ (by omega)
  have umid : CodeW.Dig.M.MidTabAt u :=
    ⟨fun i hi => (ur0 i hi).trans (r0_words i hi),
     fun i hi => (ur1 i hi).trans (r1_words i hi),
     fun i hi => (ur14 i hi).trans (r14_words i hi),
     fun i hi => (umt i hi).trans (mt_words i hi)⟩
  have hzero : ∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := fun a h h' =>
    (umem a h').trans (hz a h (by change a.toNat < 0xffe4f0 at h'; change a.toNat < 0xfffd50; omega))
  have hbody := SgTop.body_run HT PK (skSeedOf sk) (skPrfOf sk) msg u _ _
    (fun t3 r0 => signLoopS searchP (againU fullUP) (skSeedOf sk) msg t3 r0 M_FTS 0 0 [] [])
    (fun t3 r0 x h => SgTop.loop_run P0 HS M_FTS 0 0 [] [] x (Nat.zero_add _) (by decide) h)
    up u2 u3 u4 hseed hprf hmsg uro utab umid hzero
  have hfull := SgTop.srun
    (m' := 20000 + SgTop.MAIN_STEPS (trCyc 3 + msCyc 3 + trBl 3) (SgTop.LOOP_STEPS M_FTS 0))
    (Q := fun t o c => SgTop.Done t o ∧ c.cycles ≤ 20000 +
      SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0))
    hboot (hbody.conseq le_rfl (by
      rintro t o c ⟨hd, hcost⟩ _
      exact ⟨hd, by simp only [ExecCost.add]; exact Nat.add_le_add hc hcost⟩)) (Nat.add_le_add_right hk _)
  refine hfull.halt (by decide +kernel) ?_
  rintro t o c ⟨⟨hf, h5, h10, ho⟩, hc'⟩ _
  refine ⟨hf, h5, ?_, ho, rfl, ?_⟩
  · rw [h10]; cases o <;> rfl
  · have h1 : 20000 + SgTop.MAIN_CYC (130 * trBl 3 + (trCyc 3 + msCyc 3)) (SgTop.LOOP_CYC M_FTS 0) + 1 < CYCLE_LIMIT :=
      by decide +kernel
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hc' 1) h1

/-- `Open.sign` (`SkelSolution.lean`), from the four routines. -/
theorem sign_ok (HT : HtTreeSpec3 signImage SG_PC_ht_tree) (P0 : Pre0Spec) (HS : HtSignSpec) (PK : PackSpec) : ProgOkP layout69 images69 .sign := by
  rintro h ⟨sk, msg⟩
  have S := sign_sim HT P0 HS PK sk msg
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  have ho := eval_run_output submission69 .sign (sk, msg) h
  have hb := eval_run_compressions submission69 .sign (sk, msg) h
  have hy := eval_run_cycles submission69 .sign (sk, msg) h
  have hc := hashCalls_run submission69 .sign (sk, msg) h
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine
