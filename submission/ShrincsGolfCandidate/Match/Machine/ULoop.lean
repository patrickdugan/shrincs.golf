import ShrincsGolfCandidate.Match.Machine.UOne
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrFrameSG

/-! # 2,762: the offers for a new entry of the root (`u1_offers`, `u_hit`): `U1Spec` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ### Blocks -/

def u1Idx (i : Nat) : Nat := if i < 34 then i else i - 1
abbrev u1P (i : Nat) : Word := SG_PC_u1_offers + BitVec.ofNat 64 (4 * u1Idx i)
abbrev u1C (i n : Nat) : List (BitVec 32) := (CODE_u1_offers.drop (u1Idx i)).take n
abbrev uhP (i : Nat) : Word := SG_PC_u_hit + BitVec.ofNat 64 (4 * i)
abbrev uhC (i n : Nat) : List (BitVec 32) := (CODE_u_hit.drop i).take n

theorem u1_steps (i n : Nat) {r : Result} (h : symRun {} (u1C i n) (u1P i) 60 = some r) (hin : u1Idx i + n ≤ CODE_u1_offers.length) (s : MachineState)
    (hpc : s.pc = u1P i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_u1_offers (u1Idx i) n hin) s hpc ho
theorem uh_steps (i n : Nat) {r : Result} (h : symRun {} (uhC i n) (uhP i) 60 = some r) (hin : i + n ≤ CODE_u_hit.length) (s : MachineState)
    (hpc : s.pc = uhP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub codeAt_SG_u_hit i n hin) s hpc ho

shrincs_block pA := symRun {} (u1C 0 10) (u1P 0) 60
shrincs_block pB := symRun {} (u1C 10 4) (u1P 10) 60
shrincs_block pC := symRun {} (u1C 14 1) (u1P 14) 60
shrincs_block pD := symRun {} (u1C 15 2) (u1P 15) 60
shrincs_block pE := symRun {} (u1C 17 2) (u1P 17) 60
shrincs_block pF := symRun {} (u1C 19 4) (u1P 19) 60
shrincs_block pG := symRun {} (u1C 23 2) (u1P 23) 60
shrincs_block pH := symRun {} (u1C 25 3) (u1P 25) 60
shrincs_block lA := symRun {} (u1C 28 5) (u1P 28) 60
shrincs_block lB := symRun {} (u1C 34 1) (u1P 34) 60
shrincs_block lC := symRun {} (u1C 35 1) (u1P 35) 60
shrincs_block eA := symRun {} (u1C 36 2) (u1P 36) 60
shrincs_block eB := symRun {} (u1C 38 5) (u1P 38) 60
shrincs_block hA := symRun {} (uhC 0 8) (uhP 0) 60
shrincs_block hB := symRun {} (uhC 8 3) (uhP 8) 60
shrincs_block hC := symRun {} (uhC 11 2) (uhP 11) 60
shrincs_block hD := symRun {} (uhC 13 1) (uhP 13) 60
shrincs_block hE := symRun {} (uhC 14 2) (uhP 14) 60
shrincs_block hQ := symRun {} (uhC 16 4) (uhP 16) 60
shrincs_block hG := symRun {} (uhC 20 1) (uhP 20) 60
/-! ### The loop -/

/-- The loop needs no more than this. `EB`: entries of the partners, `N` of them with the values `P`; `pt`: place for the partner, `v`: the fixed value. -/
structure LP (U : Up) (F pt EB N : Nat) (P : Nat → Node) (v : Node) (ps : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U pt s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  gp : s.getReg .x3 = 0x1000#64
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ps)
  ch : Chain 32 s EB ps
  fx : Val s (fixA pt) v
  pt : ub s 136 = BitVec.ofNat 64 pt
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  vs : ∀ x < N, Val s (EB + 24 * x) (P x)

/-- Addresses. -/
structure GP (U : Up) (F pt EB N : Nat) : Prop where
  up : UpOK U
  pt : pt = UB + 16 ∨ pt = UB + 32
  F8 : F % 8 = 0
  F2 : F + 144 ≤ U.m
  F1 : MS_TAB_END + 48 ≤ F
  E8 : EB % 8 = 0
  E1 : 0x110000 ≤ EB
  E2 : EB + 24 * N ≤ MS_TAB_END
  N1 : N < 2 ^ 16

def luClob : List Reg := .x8 :: .x21 :: offClob

theorem mul24_ofNat (n : Nat) : BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]

theorem lA_run (s : MachineState) (hpc : s.pc = u1P 28) (EB x : Nat) (h9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h0 : s.getReg .x8 = BitVec.ofNat 64 (x + 1))
    (h8 : EB % 8 = 0) (hE : EB + 24 * x + 24 ≤ 2 ^ 24) : ∃ t, Steps signImage s 5 8 t ∧ t.pc = SG_PC_u_offer ∧ t.getReg .x1 = u1P 34 ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) ∧
      t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) ∧ RegsPreserved [.x1, .x7, .x8, .x21] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : s.getReg .x8 * 24#64 + s.getReg .x25 = BitVec.ofNat 64 (EB + 24 * x) := by
    rw [h0, mul24_ofNat, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h9, ← BitVec.ofNat_add, Nat.add_comm]
  have e16 : BitVec.ofNat 64 (EB + 24 * x) + 16#64 = BitVec.ofNat 64 (EB + 24 * x + 16) := (BitVec.ofNat_add ..).symm
  have e20 : BitVec.ofNat 64 (EB + 24 * x) + 20#64 = BitVec.ofNat 64 (EB + 24 * x + 16) + 4#64 := by
    rw [← e16, BitVec.add_assoc]; rfl
  refine ⟨_, u1_steps 28 5 lA (by decide) s hpc ?_, by simp only [Result.toState_pc, lA.res, E.eval] <;> decide, by simp only [Result.toState_getReg, lA.res, RegFile.get, E.eval] <;> decide, e, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have h1 : (s.getReg .x8 * 24#64 + s.getReg .x25).toNat % 8 = 0 := by
      rw [e, bv_ofNat_toNat_of_lt (by omega)]; omega
    have h2 : accessValid (s.getReg .x8 * 24#64 + s.getReg .x25 + 20#64) 2 = true := by
      rw [e, e20]; exact ok_to_av2_add (av (by omega) (by omega)) (Or.inr (Or.inl rfl))
    exact ⟨h1, h2⟩
  · change (UnOp.ld .hu 4).eval (s.getMem (s.getReg .x8 * 24#64 + s.getReg .x25 + 16#64)) = _
    rw [unop_hu4_eq, e, e16, fld32]; rfl

/-- The two tests after an offer. -/
theorem lB_run (s : MachineState) (hpc : s.pc = u1P 34) (n q : Nat) (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h8 : s.getReg .x8 = BitVec.ofNat 64 q) :
    ∃ t k, k ≤ 2 ∧ Steps signImage s k k t ∧ t.pc = (if n = 0 then ufP else if q = 0 then u1P 36 else u1P 28) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have sB : Steps signImage s 1 1 _ := u1_steps 34 1 lB (by decide) s hpc (by simp [Result.obligs, lB.res, Oblig.all])
  have pB : (lB.res.toState s).pc = if n = 0 then ufP else u1P 35 := by
    simp only [Result.toState_pc, lB.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
    by_cases c : n = 0
    · rw [if_pos c, if_pos (by rw [c])] <;> decide
    · rw [if_neg c, if_neg (ofN_ne hn (by decide) c)] <;> decide
  have rB : ∀ r, (lB.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mB : ∀ a, (lB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize lB.res.toState s = u at *
  by_cases c : n = 0
  · exact ⟨u, 1, by decide, sB, by rw [pB, if_pos c, if_pos c], rB, mB⟩
  rw [if_neg c] at pB
  have sC : Steps signImage u 1 1 _ := u1_steps 35 1 lC (by decide) u pB (by simp [Result.obligs, lC.res, Oblig.all])
  refine ⟨_, 2, le_rfl, sB.trans sC, ?_, fun r => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (rB r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mB a)⟩
  simp only [Result.toState_pc, lC.res, E.eval, CmpOp.eval, rB, h8, bne_iff_ne, if_neg c]
  by_cases d : q = 0
  · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
  · rw [if_neg d, if_pos (ofN_ne hq (by decide) d)] <;> decide

/-- What one round does not touch. -/
theorem lp_out {U : Up} {F pt EB N : Nat} (g : GP U F pt EB N) {s t : MachineState} (hm : MemEqOutside (offR F pt) s t) (a : Nat)
    (ha : UB + 128 ≤ a ∧ a < F - 48 ∨ fixA pt ≤ a ∧ a < fixA pt + 16) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.F2; have h2 := roLo; have h3 := g.up.m; have h4 := g.up.y; have h5 := g.F1; have h6 := tabE
  have hfa : fixA pt = UB + 16 ∧ pt = UB + 32 ∨ fixA pt = UB + 32 ∧ pt = UB + 16 := by
    rcases g.pt with h | h <;> rw [h]
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  refine hm _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem chain_hd {ps : List Nat} (h : ∀ x ∈ ps, x < 2 ^ 16) : hd1 ps ≤ 2 ^ 16 := by
  cases ps with
  | nil => simp [hd1]
  | cons x l => have := h x (by simp); simp only [hd1]; omega

variable {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}

/-- After `lA_run` and one offer, the loop state for the rest. -/
theorem LP.next (g : GP U F pt EB N) {x : Nat} {ps : List Nat} {n j n' j' : Nat} {s t : MachineState} (h : LP U F pt EB N P v (x :: ps) n j s) (hx : ∀ y ∈ x :: ps, y < N)
    (hr : RegsPreserved luClob s t) (h8 : t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x)) (hm : MemEqOutside (offR F pt) s t) (oc : OC U pt t) (hn : t.getReg .x26 = BitVec.ofNat 64 n')
    (hj : ub t 120 = BitVec.ofNat 64 j') : LP U F pt EB N P v ps n' j' t := by
  have hB : UB = 0x4900 := rfl
  have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2
  have o := lp_out g hm
  refine ⟨h.fix.frame g.up g.pt g.F1 g.F2 hm, oc, (hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, by rw [hr _ (by decide)]; exact h.s9, by rw [h8, h.ch.1],
    Chain.frameZ (n := N) (fun y hy => o _ (by omega)) ps (fun y hy => hx y (by simp [hy])) h.ch.2, ⟨(o _ (by omega)).trans h.fx.1, (o _ (by omega)).trans h.fx.2.1, h.fx.2.2⟩,
    (o (UB + 136) (by have := tabE; omega)).trans h.pt, hn, hj, fun y hy => ⟨(o _ (by omega)).trans (h.vs y hy).1, (o _ (by omega)).trans (h.vs y hy).2.1, (h.vs y hy).2.2⟩⟩

/-- End of the loop. -/
def LPost (U : Up) (F pt EB : Nat) (f : Nat → Nat × Nat) (ps : List Nat) (n j : Nat) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved luClob s t ∧ MemEqOutside (offR F pt) s t ∧
  match r with
  | .inr (n', j') => t.pc = u1P 36 ∧ t.getReg .x26 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧ 1 ≤ n' ∧ n' + m = n ∧ m = ps.length ∧ j' ≤ j ∧ κ ≤ 58 * m + 13800 * (j - j')
  | .inl none => t.pc = ufP ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = SG_PC_u_hit ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1) ∧ (∃ x ∈ ps, p = f x ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x)) ∧
      ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

theorem LPost.next {f : Nat → Nat × Nat} {x : Nat} {ps : List Nat} {n j j1 : Nat} {s s1 t : MachineState} {r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)} {κ κ1 m : Nat}
    (hr : RegsPreserved luClob s s1) (hm : MemEqOutside (offR F pt) s s1) (hj : j1 ≤ j) (hκ : κ1 ≤ 58 + 13800 * (j - j1)) (h : LPost U F pt EB f ps n j1 s1 t r κ m) :
    LPost U F pt EB f (x :: ps) (n + 1) j s t r (κ1 + κ) (1 + m) := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨hr.trans a1 (fun _ h => h) (fun _ h => h), fun y hy => (a2 y hy).trans (hm y hy), ?_⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · obtain ⟨b1, b2, b3⟩ := a3; exact ⟨b1, by omega, by omega⟩
  · obtain ⟨b1, b2, b3, ⟨y, b4, b5⟩, b6⟩ := a3; exact ⟨b1, by omega, by omega, ⟨y, by simp [b4], b5⟩, b6⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a3; exact ⟨b1, b2, b3, b4, by omega, by simp; omega, by omega, by omega⟩

theorem bud {L j j1 κ : Nat} (h : j1 ≤ j) (hκ : κ ≤ 48 + 13800 * (j - j1)) : 2 + (58 * L + 13800 * (j1 + 1)) ≤ 58 * (L + 1) + 13800 * (j + 1) - 8 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 13800 * (j1 + d + 1) = 13800 * (j1 + 1) + 13800 * d := by ring
  rw [e]
  generalize 13800 * (j1 + 1) = x at *
  generalize 13800 * d = y at *
  omega

theorem loop_run (g : GP U F pt EB N) {c : Ctx} {k : Nat} {l r : PSt} {f : Nat → Nat × Nat} (hq : ∀ x < N, c.ask k 0 0 (l.at' (f x).1) (r.at' (f x).2) = msgQ U pt v (P x)) :
    ∀ (ps : List Nat) (n j : Nat) (s : MachineState), ps ≠ [] → s.pc = u1P 28 → LP U F pt EB N P v ps n j s → (∀ x ∈ ps, x < N) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt signImage s (offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) n j) (58 * ps.length + 13800 * (j + 1)) (LPost U F pt EB f ps n j s)
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | x :: ps, 0, _, _, _, _, _, _, h, _, _ => by omega
  | x :: ps, n + 1, j, s, _, hpc, h, hx, _, hn, hj => by
    have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have g5 := g.E8; have g6 := g.N1
    have hM := roLo; have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have x1 := hx x (by simp)
    obtain ⟨u, su, pu, u1, u21, u8, ru, mu⟩ := lA_run s hpc EB x h.s9 h.s0 (by omega) (by omega)
    have mu' : MemEqOutside (offR F pt) s u := fun a _ => mu a
    have oc := h.oc
    have k1 : ∀ r, r ∉ [Reg.x1, .x7, .x8, .x21] → u.getReg r = s.getReg r := ru
    have ocu : OC U pt u := ⟨(k1 _ (by decide)).trans oc.t0, (k1 _ (by decide)).trans oc.a0, (k1 _ (by decide)).trans oc.a1, (k1 _ (by decide)).trans oc.a2, (k1 _ (by decide)).trans oc.a3,
      (k1 _ (by decide)).trans oc.a4, (k1 _ (by decide)).trans oc.a5, (k1 _ (by decide)).trans oc.a6, (k1 _ (by decide)).trans oc.a7, (k1 _ (by decide)).trans oc.s1,
      (k1 _ (by decide)).trans oc.s7, (k1 _ (by decide)).trans oc.s11⟩
    have one := oneSpec_SG u U F pt (EB + 24 * x) n j v (P x) pu g.up (h.fix.frame g.up g.pt g.F1 g.F2 mu') ocu g.pt ((mu _).trans h.pt) ((k1 _ (by decide)).trans h.sp) g.F8 g.F1 g.F2
      (by rw [u1]; decide) u21 (by omega) (by omega) (by omega) ⟨(mu _).trans (h.vs x x1).1, (mu _).trans (h.vs x x1).2.1, (h.vs x x1).2.2⟩ ⟨(mu _).trans h.fx.1, (mu _).trans h.fx.2.1, h.fx.2.2⟩
      ((k1 _ (by decide)).trans h.n) (by omega) ((mu _).trans h.j) hj ((k1 _ (by decide)).trans h.gp)
    have hc1 : cW1 = 13800 := rfl
    simp only [List.map_cons, offP, hq x x1]
    have hfin : ∀ (t : MachineState) (a : BitVec 256) (κ j1 : Nat), RegsPreserved offClob u t → MemEqOutside (offR F pt) u t → j1 ≤ j → κ ≤ 48 + 13800 * (j - j1) →
        t.pc = u.getReg .x1 → OC U pt t → t.getReg .x26 = BitVec.ofNat 64 n → ub t 120 = BitVec.ofNat 64 j1 →
        Amt signImage t (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) j1)
          (58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ) fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m') := fun t a κ j1 rt mt hj1 hκ pt' oct t26 tj => by
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR F pt) s t := fun y hy => (mt y hy).trans (mu y)
      have t8 : t.getReg .x8 = BitVec.ofNat 64 (hd1 ps) := by rw [rt _ (by decide), u8, h.ch.1]
      have hps : ∀ y ∈ ps, y < 2 ^ 16 := fun y hy => (hx y (by simp [hy])).trans g6
      obtain ⟨w, kw, hkw, sw, pw, rw', mw⟩ := lB_run t (pt'.trans u1) n (hd1 ps) (by omega) (lt_of_le_of_lt (chain_hd hps) (by decide)) t26 t8
      have rsw : RegsPreserved luClob s w := fun r hr => (rw' r).trans (rst r hr)
      have msw : MemEqOutside (offR F pt) s w := fun y hy => (mw y).trans (mst y hy)
      have hb : 2 + (58 * ps.length + 13800 * (j1 + 1)) ≤ 58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ := bud hj1 hκ
      refine Amt.mono (Q := fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m'))
        (Amt.steps (k1 := 2) (K := 58 * ps.length + 13800 * (j1 + 1)) sw hkw hkw ?_) hb (fun _ _ _ _ _ h => h)
      by_cases n0 : n = 0
      · rw [if_pos n0] at pw
        rw [if_pos (by simp [n0])]
        exact Amt.pure ⟨rsw, msw, pw, by omega, by omega⟩
      rw [if_neg n0] at pw
      rw [if_neg (by simp [n0]), Nat.add_sub_cancel]
      have ocw : OC U pt w := ⟨(rw' _).trans oct.t0, (rw' _).trans oct.a0, (rw' _).trans oct.a1, (rw' _).trans oct.a2, (rw' _).trans oct.a3, (rw' _).trans oct.a4, (rw' _).trans oct.a5, (rw' _).trans oct.a6,
        (rw' _).trans oct.a7, (rw' _).trans oct.s1, (rw' _).trans oct.s7, (rw' _).trans oct.s11⟩
      by_cases e : ps = []
      · subst e
        rw [if_pos (by rfl)] at pw
        simp only [List.map_nil, offP]
        exact Amt.pure ⟨rsw, msw, pw, (rw' _).trans t26, (mw _).trans tj, by omega, by omega, by simp, hj1, by omega⟩
      · rw [if_neg (by cases ps with | nil => exact absurd rfl e | cons y l => simp [hd1])] at pw
        have hl := h.next g hx rsw (by rw [rw', rt _ (by decide), u8]) msw ocw ((rw' _).trans t26) ((mw _).trans tj)
        refine (loop_run g hq ps n j1 w e pw hl (fun y hy => hx y (by simp [hy])) (by omega) (by omega) (by omega)).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := LPost.next (x := x) (κ1 := 8 + κ + 2) rsw msw hj1 (by omega) h'
        rwa [show 8 + (κ + (2 + κ')) = 8 + κ + 2 + κ' by omega]
    refine (Amt.steps (k1 := 8) (K := 58 * (ps.length + 1) + 13800 * (j + 1) - 8) su (by decide) (by decide) (Amt.bind one (by omega) ?_)).mono (by simp only [List.length_cons]; omega) (fun _ _ _ _ _ h => h)
    rintro t a κ m hκ ⟨rfl, rt, mt, H⟩
    cases hd : decodeHWotsTarget U.y U.cr a with
    | none =>
      rw [hd] at H
      obtain ⟨a1, a2, a3⟩ := accU_none (ok := skipOK U.y) hd j
      rw [a1, a2, a3]
      exact hfin t a κ j rt mt le_rfl (by omega) H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2
    | some ds =>
      rw [hd] at H
      obtain ⟨a1, a2⟩ := accU_some (ok := skipOK U.y) hd j
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR F pt) s t := fun y hy => (mt y hy).trans (mu y)
      rw [a1]
      by_cases ok : skipOK U.y ds = true
      · simp only [if_pos ok] at H ⊢
        exact Amt.pure ⟨rst, mst, H.1, by omega, by omega, ⟨x, by simp, rfl, by rw [rt _ (by decide), u21]⟩, ds, hd, ok, H.2.1⟩
      · obtain ⟨a3, a4⟩ := a2 (by simpa using ok)
        rw [a3, a4, if_neg ok]
        simp only [if_neg ok] at H
        by_cases j0 : j = 0
        · rw [if_pos j0] at H
          rw [if_pos (by simp [j0])]
          exact Amt.pure ⟨rst, mst, H, by omega, by omega⟩
        · rw [if_neg j0] at H
          rw [show (j == 0) = false by simpa using j0, Bool.false_or]
          exact hfin t a κ (j - 1) rt mt (by omega) (by omega) H.1 H.2.1 H.2.2.1 H.2.2.2

/-! ### Start -/

/-- Place of the partner's value after `st` half-steps of the root. -/
abbrev ptU (st : Nat) : Nat := if st % 2 = 1 then UB + 32 else UB + 16

theorem pA_run (s : MachineState) (hpc : s.pc = u1P 0) (A e st : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24)
    (he : s.getMem (BitVec.ofNat 64 (A + 16)) = BitVec.ofNat 64 e) (hs : s.getMem (BitVec.ofNat 64 (A + 8)) = BitVec.ofNat 64 st) :
    ∃ t k, k ≤ 14 ∧ Steps signImage s k k t ∧ t.pc = u1P 14 ∧ t.getReg .x27 = BitVec.ofNat 64 UB ∧ t.getReg .x5 = BitVec.ofNat 64 (st % 2) ∧ t.getReg .x7 = BitVec.ofNat 64 e ∧
      t.getReg .x10 = BitVec.ofNat 64 (if st % 2 = 1 then e else 2 ^ 64 - 1) ∧ t.getReg .x11 = BitVec.ofNat 64 (if st % 2 = 1 then 2 ^ 64 - 1 else e) ∧
      t.getReg .x30 = BitVec.ofNat 64 (fixA (ptU st)) ∧ t.getReg .x31 = BitVec.ofNat 64 (ptU st) ∧ RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e8 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have e16 : s.getReg .x24 + 16#64 = BitVec.ofNat 64 (A + 16) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps signImage s 10 10 _ := u1_steps 0 10 pA (by decide) s hpc (by
    simp only [Result.obligs, pA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e8, e16, av (n := A + 8) (by omega) (by omega), av (n := A + 16) (by omega) (by omega), and_true])
  have a7 : (pA.res.toState s).getReg .x7 = BitVec.ofNat 64 e := by change s.getMem (s.getReg .x24 + 16#64) = _; rw [e16, he]
  have a10 : (pA.res.toState s).getReg .x10 = BitVec.ofNat 64 e := a7
  have a5 : (pA.res.toState s).getReg .x5 = BitVec.ofNat 64 (st % 2) := by change s.getMem (s.getReg .x24 + 8#64) &&& 1#64 = _; rw [e8, hs, and1]
  have aP : (pA.res.toState s).pc = if st % 2 = 1 then u1P 14 else u1P 10 := by
    have : (pA.res.toState s).pc = if ((pA.res.toState s).getReg .x5 != 0#64) = true then u1P 14 else u1P 10 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, a5]; exact if_congr (odd_ne st) rfl rfl
  have a27 : (pA.res.toState s).getReg .x27 = BitVec.ofNat 64 UB := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a11 : (pA.res.toState s).getReg .x11 = BitVec.ofNat 64 (2 ^ 64 - 1) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a30 : (pA.res.toState s).getReg .x30 = BitVec.ofNat 64 (UB + 16) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have a31 : (pA.res.toState s).getReg .x31 = BitVec.ofNat 64 (UB + 32) := by simp only [Result.toState_getReg, pA.res, RegFile.get, E.eval] <;> decide
  have aR : RegsPreserved [.x5, .x7, .x10, .x11, .x27, .x30, .x31] s (pA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (pA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize pA.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [ptU, if_pos h] at aP ⊢
    exact ⟨u, 10, by decide, sA, aP, a27, a5, a7, a10, a11, a30, a31, aR, aM⟩
  · simp only [ptU, if_neg h] at aP ⊢
    have sB : Steps signImage u 4 4 _ := u1_steps 10 4 pB (by decide) u aP (by simp [Result.obligs, pB.res, Oblig.all])
    have bR : RegsPreserved [.x10, .x11, .x30, .x31] u (pB.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_, 14, le_rfl, sA.trans sB, by simp only [Result.toState_pc, pB.res, E.eval] <;> decide, (bR _ (by decide)).trans a27, (bR _ (by decide)).trans a5, (bR _ (by decide)).trans a7, ?_, ?_, ?_, ?_,
      fun r hr => by rw [bR.mono (c₂ := [.x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr, aR r hr], fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval] <;> decide
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a7]
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, a27] <;> decide
    · simp only [Result.toState_getReg, pB.res, RegFile.get, E.eval, BinOp.eval, a27] <;> decide

/-- After `ms_kids`: base of the partners to s9, fixed entry to a0. -/
theorem pD_run (s : MachineState) (hpc : s.pc = u1P 15) (st : Nat) (h5 : s.getReg .x5 = BitVec.ofNat 64 (st % 2)) :
    ∃ t k, k ≤ 4 ∧ Steps signImage s k k t ∧ t.pc = u1P 19 ∧ t.getReg .x25 = (if st % 2 = 1 then s.getReg .x11 else s.getReg .x10) ∧
      t.getReg .x10 = (if st % 2 = 1 then s.getReg .x10 else s.getReg .x11) ∧ RegsPreserved [.x10, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have sD : Steps signImage s 2 2 _ := u1_steps 15 2 pD (by decide) s hpc (by simp [Result.obligs, pD.res, Oblig.all])
  have dP : (pD.res.toState s).pc = if st % 2 = 1 then u1P 19 else u1P 17 := by
    have : (pD.res.toState s).pc = if (s.getReg .x5 != 0#64) = true then u1P 19 else u1P 17 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, h5]; exact if_congr (odd_ne st) rfl rfl
  have d25 : (pD.res.toState s).getReg .x25 = s.getReg .x11 := by simp only [Result.toState_getReg, pD.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have dR : RegsPreserved [.x25] s (pD.res.toState s) := SymState.regsPreserved rfl s _
  have dM : ∀ a, (pD.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize pD.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [if_pos h] at dP ⊢
    exact ⟨u, 2, by decide, sD, dP, d25, dR _ (by decide), dR.mono (by decide), dM⟩
  · simp only [if_neg h] at dP ⊢
    have sE : Steps signImage u 2 2 _ := u1_steps 17 2 pE (by decide) u dP (by simp [Result.obligs, pE.res, Oblig.all])
    have eR : RegsPreserved [.x10, .x25] u (pE.res.toState u) := SymState.regsPreserved rfl u _
    refine ⟨_, 4, le_rfl, sD.trans sE, by simp only [Result.toState_pc, pE.res, E.eval] <;> decide, ?_, ?_,
      fun r hr => by rw [eR r hr, dR.mono (c₂ := [.x10, .x25]) (by decide) r hr], fun a => (SymState.memEq_of_nil rfl u _ a).trans (dM a)⟩
    · simp only [Result.toState_getReg, pE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x10 (by decide)]
    · simp only [Result.toState_getReg, pE.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, dR .x11 (by decide)]

/-- The fixed value, the index and the place of the partner. -/
theorem pF_run (s : MachineState) (hpc : s.pc = u1P 19) (A q pt e : Nat) (hA : A % 8 = 0 ∧ A + 16 ≤ 2 ^ 24) (hq : q % 8 = 0 ∧ q + 16 ≤ 2 ^ 24)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 q) (h31 : s.getReg .x31 = BitVec.ofNat 64 pt) (h7 : s.getReg .x7 = BitVec.ofNat 64 e)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) : ∃ t, Steps signImage s 6 6 t ∧ t.pc = u1P 25 ∧ RegsPreserved [.x5, .x6] s t ∧
    ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 136) then BitVec.ofNat 64 pt else if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 e else
      if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := by
  have e1 : s.getReg .x10 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h10]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x30 + 8#64 = BitVec.ofNat 64 (q + 8) := by rw [h30]; exact (BitVec.ofNat_add ..).symm
  have e3 : s.getReg .x30 + 0#64 = BitVec.ofNat 64 q := by rw [h30, BitVec.add_zero]
  have e4 : s.getReg .x10 + 0#64 = BitVec.ofNat 64 A := by rw [h10, BitVec.add_zero]
  have sF : Steps signImage s 4 4 _ := u1_steps 19 4 pF (by decide) s hpc (by
    simp only [Result.obligs, pF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, e3, e4, av hA.1 (by omega), av hq.1 (by omega), av (n := A + 8) (by omega) (by omega),
      av (n := q + 8) (by omega) (by omega), and_true])
  have fP : (pF.res.toState s).pc = u1P 23 := by simp only [Result.toState_pc, pF.res, E.eval] <;> decide
  have fR : RegsPreserved [.x5, .x6] s (pF.res.toState s) := SymState.regsPreserved rfl s _
  have fM : ∀ a, (pF.res.toState s).getMem a = if a = BitVec.ofNat 64 (q + 8) then s.getMem (BitVec.ofNat 64 (A + 8)) else if a = BitVec.ofNat 64 q then s.getMem (BitVec.ofNat 64 A) else s.getMem a := fun a => by
    rw [← e1, ← e2, ← e3, ← h10]; rfl
  generalize pF.res.toState s = u at *
  have g27 := (fR .x27 (by decide)).trans h27
  refine ⟨_, sF.trans (u1_steps 23 2 pG (by decide) u fP ?_), by simp only [Result.toState_pc, pG.res, E.eval] <;> decide,
    fun r hr => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (fR r hr), fun a => ?_⟩
  · simp only [Result.obligs, pG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g27]; decide
  · rw [← fM a, ← ubA, ← ubA, ← g27, ← h31, ← h7, ← fR .x31 (by decide), ← fR .x7 (by decide)]; rfl

theorem pH_run (s : MachineState) (hpc : s.pc = u1P 25) (A : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_u_const ∧ t.getReg .x1 = u1P 28 ∧ t.getReg .x8 = s.getMem (BitVec.ofNat 64 (A + 24)) ∧ t.getReg .x26 = ub s 112 ∧
      RegsPreserved [.x1, .x8, .x26] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e1 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (A + 24) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  refine ⟨_, u1_steps 25 3 pH (by decide) s hpc ?_, by simp only [Result.toState_pc, pH.res, E.eval] <;> decide, by simp only [Result.toState_getReg, pH.res, RegFile.get, E.eval] <;> decide, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.obligs, pH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, av (n := A + 24) (by omega) (by omega), h27, and_true, true_and]; decide
  · change s.getMem (s.getReg .x24 + 24#64) = _; rw [e1]
  · change s.getMem (s.getReg .x27 + 112#64) = _; rw [h27, ubA]

theorem pC_run (s : MachineState) (hpc : s.pc = u1P 14) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = ad SG_B_ms_search 347 ∧ t.getReg .x1 = u1P 15 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, u1_steps 14 1 pC (by decide) s hpc (by simp [Result.obligs, pC.res, Oblig.all]), by simp only [Result.toState_pc, pC.res, E.eval] <;> decide,
    by simp only [Result.toState_getReg, pC.res, RegFile.get, E.eval] <;> decide, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-! ### The two ways out -/

/-- s1, s5 and s7 of `ms_search` again: `tb` at `F + 104`, row 0 of the table. -/
theorem eA_run (s : MachineState) (hpc : s.pc = u1P 36) (A F tb n : Nat) (h24 : s.getReg .x24 = BitVec.ofNat 64 A) (hA : A % 8 = 0 ∧ A + 32 ≤ 2 ^ 24) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF : F % 8 = 0 ∧ F + 112 ≤ 2 ^ 24) (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) (n1 : F + 104 ≠ UB + 112) (n2 : F + 104 ≠ A + 24) (n3 : tb + 8 ≠ UB + 112 ∧ tb + 16 ≠ UB + 112) (n4 : tb + 8 ≠ A + 24 ∧ tb + 16 ≠ A + 24) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = ad SG_B_ms_search 48 ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧ RegsPreserved [.x8, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := by
  have hB : UB = 0x4900 := rfl
  have e1 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (A + 24) := by rw [h24]; exact (BitVec.ofNat_add ..).symm
  have sA : Steps signImage s 2 2 _ := u1_steps 36 2 eA (by decide) s hpc (by
    simp only [Result.obligs, eA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, av (n := A + 24) (by omega) (by omega), h27, and_true, true_and]; decide)
  have aP : (eA.res.toState s).pc = u1P 38 := by simp only [Result.toState_pc, eA.res, E.eval] <;> decide
  have aR : ∀ r, (eA.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have aM : ∀ a, (eA.res.toState s).getMem a = if a = BitVec.ofNat 64 (A + 24) then 0#64 else if a = BitVec.ofNat 64 (UB + 112) then BitVec.ofNat 64 n else s.getMem a := fun a => by
    rw [← e1, ← ubA, ← h27, ← h26]; rfl
  generalize eA.res.toState s = u at *
  have k : ∀ x, x < 2 ^ 64 → x ≠ A + 24 → x ≠ UB + 112 → u.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 h2 => by
    rw [aM, if_neg (ofN_ne h0 (by omega) h1), if_neg (ofN_ne h0 (by omega) h2)]
  have f1 : u.getMem (u.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm, k _ (by omega) n2 n1, hm]
  have f0 : accessValid (u.getReg .x2 + 104#64) 8 = true := by
    rw [aR, h2, show BitVec.ofNat 64 F + 104#64 = BitVec.ofNat 64 (F + 104) from (BitVec.ofNat_add ..).symm]; exact av (by omega) (by omega)
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, sA.trans (u1_steps 38 5 eB (by decide) u aP ?_), by simp only [Result.toState_pc, eB.res, E.eval] <;> decide, rfl, f1, ?_, ?_,
    fun r hr => (SymState.regsPreserved (clob := [.x8, .x9, .x21, .x23]) rfl u _ r hr).trans (aR r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
  · simp only [Result.obligs, eB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2, av (n := tb + 8) (by omega) (by omega), av (n := tb + 16) (by omega) (by omega), and_true]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) n4.1 n3.1]
  · change u.getMem (u.getMem (u.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) n4.2 n3.2]

theorem quot24 (x : Nat) (hx : x < 2 ^ 32) : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  have : rv64_divu (BitVec.ofNat 64 (24 * (x + 1))) 24#64 = BitVec.ofNat 64 (x + 1) := by
    unfold rv64_divu
    rw [if_neg (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt (by omega : 24 * (x + 1) < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : x + 1 < 2 ^ 64)]
    exact Nat.mul_div_cancel_left (x + 1) (show 0 < 24 by decide)
  rw [this, ofN_dec]

/-- `u_hit` up to the stores: t1 = left entry, t0 = right entry. -/
theorem hA_run (s : MachineState) (hpc : s.pc = SG_PC_u_hit) (EB x e st : Nat) (hx : x < 2 ^ 32) (h25 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h21 : s.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (he : ub s 128 = BitVec.ofNat 64 e) (hp : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t k c, k ≤ 11 ∧ c ≤ 70 ∧ Steps signImage s k c t ∧ t.pc = uhP 11 ∧ t.getReg .x6 = BitVec.ofNat 64 (prU st e x).1 ∧ t.getReg .x5 = BitVec.ofNat 64 (prU st e x).2 ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have d : s.getReg .x21 - s.getReg .x25 = BitVec.ofNat 64 (24 * (x + 1)) := by
    rw [h21, BitVec.ofNat_add, ← h25, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add]; bv_omega
  have m1 : s.getMem (s.getReg .x27 + 128#64) = BitVec.ofNat 64 e := by rw [h27, ubA]; exact he
  have m2 : s.getMem (s.getReg .x27 + 136#64) = BitVec.ofNat 64 (ptU st) := by rw [h27, ubA]; exact hp
  have sA := uh_steps 0 8 hA (by decide) s (hpc.trans (by decide)) (by simp only [Result.obligs, hA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27]; decide)
  have hc : hA.res.steps = 8 ∧ hA.res.cycles ≤ 67 := by decide
  have a5 : (hA.res.toState s).getReg .x5 = BitVec.ofNat 64 x := by
    change rv64_divu (s.getReg .x21 - s.getReg .x25) 24#64 + 18446744073709551615#64 = _; rw [d, quot24 x hx]
  have a6 : (hA.res.toState s).getReg .x6 = BitVec.ofNat 64 e := m1
  have aP : (hA.res.toState s).pc = if st % 2 = 1 then uhP 11 else uhP 8 := by
    have : (hA.res.toState s).pc = if (s.getMem (s.getReg .x27 + 136#64) == s.getReg .x27 + 32#64) = true then uhP 11 else uhP 8 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, m2, h27, ubA]
    by_cases h : st % 2 = 1
    · simp only [ptU, if_pos h]; rfl
    · simp only [ptU, if_neg h]; rfl
  have aR : RegsPreserved [.x5, .x6, .x7, .x28] s (hA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (hA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize hA.res.toState s = u at *
  by_cases h : st % 2 = 1
  · simp only [prU, if_pos h] at aP ⊢
    exact ⟨u, _, _, by omega, by omega, sA, aP, a6, a5, aR, aM⟩
  · simp only [prU, if_neg h] at aP ⊢
    have sB : Steps signImage u 3 3 _ := uh_steps 8 3 hB (by decide) u aP (by simp [Result.obligs, hB.res, Oblig.all])
    refine ⟨_, _, _, by omega, by omega, sA.trans sB, by simp only [Result.toState_pc, hB.res, E.eval] <;> decide, ?_, ?_,
      fun r hr => (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x28]) rfl u _ r hr).trans (aR r hr), fun a => (SymState.memEq_of_nil rfl u _ a).trans (aM a)⟩
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a5]
    · simp only [Result.toState_getReg, hB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, a6]

/-- `u_hit` from the stores to its last jump. -/
theorem hC_run (s : MachineState) (hpc : s.pc = uhP 11) (H F tb : Nat) (h19 : s.getReg .x19 = BitVec.ofNat 64 H) (hH : H % 8 = 0 ∧ UB + 152 ≤ H) (hH2 : H + 128 ≤ F) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (ht : tb % 8 = 0 ∧ tb + 24 ≤ 2 ^ 24) (hFt : F + 144 ≤ tb) (hw : ub s 144 = 0#64)
    (hm : s.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 tb) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = uhP 20 ∧ t.getReg .x9 = BitVec.ofNat 64 tb ∧ t.getReg .x21 = s.getMem (BitVec.ofNat 64 (tb + 8)) ∧
      t.getReg .x23 = s.getMem (BitVec.ofNat 64 (tb + 16)) ∧ RegsPreserved [.x5, .x6, .x9, .x21, .x23] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have e1 : s.getReg .x19 + 88#64 = BitVec.ofNat 64 (H + 88) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have e2 : s.getReg .x19 + 120#64 = BitVec.ofNat 64 (H + 120) := by rw [h19]; exact (BitVec.ofNat_add ..).symm
  have sC : Steps signImage s 2 2 _ := uh_steps 11 2 hC (by decide) s hpc (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e1, e2, av (n := H + 88) (by omega) (by omega), av (n := H + 120) (by omega) (by omega), and_true])
  have cP : (hC.res.toState s).pc = uhP 13 := by simp only [Result.toState_pc, hC.res, E.eval] <;> decide
  have cR : ∀ r, (hC.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have cM : ∀ a, (hC.res.toState s).getMem a = if a = BitVec.ofNat 64 (H + 120) then s.getReg .x5 else if a = BitVec.ofNat 64 (H + 88) then s.getReg .x6 else s.getMem a := fun a => by
    rw [← e1, ← e2]; rfl
  generalize hC.res.toState s = u at *
  have u27 := (cR .x27).trans h27
  have sD : Steps signImage u 1 1 _ := uh_steps 13 1 hD (by decide) u cP (by simp only [Result.obligs, hD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u27]; decide)
  have dP : (hD.res.toState u).pc = uhP 14 := by simp only [Result.toState_pc, hD.res, E.eval] <;> decide
  have dR : RegsPreserved [.x5] u (hD.res.toState u) := SymState.regsPreserved rfl u _
  have dM : ∀ a, (hD.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have d5 : (hD.res.toState u).getReg .x5 = 0#64 := by
    change u.getMem (u.getReg .x27 + 144#64) = _
    rw [u27, ubA, cM, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega))]; exact hw
  generalize hD.res.toState u = v at *
  have v27 := (dR .x27 (by decide)).trans u27
  have sE : Steps signImage v 2 2 _ := uh_steps 14 2 hE (by decide) v dP (by simp only [Result.obligs, hE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v27]; decide)
  have eP : (hE.res.toState v).pc = uhP 16 := by simp only [Result.toState_pc, hE.res, E.eval] <;> decide
  have eR : RegsPreserved [.x6] v (hE.res.toState v) := SymState.regsPreserved rfl v _
  have eM : ∀ a, (hE.res.toState v).getMem a = if a = BitVec.ofNat 64 (UB + 144) then 1#64 else v.getMem a := fun a => by rw [← ubA, ← v27]; rfl
  generalize hE.res.toState v = w at *
  have k : ∀ x, x < 2 ^ 64 → F ≤ x → w.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h0 h1 => by
    rw [eM, if_neg (ofN_ne h0 (by omega) (by omega)), dM, cM, if_neg (ofN_ne h0 (by omega) (by omega)), if_neg (ofN_ne h0 (by omega) (by omega))]
  have w2 : w.getReg .x2 + 104#64 = BitVec.ofNat 64 (F + 104) := by rw [eR _ (by decide), dR _ (by decide), cR, h2]; exact (BitVec.ofNat_add ..).symm
  have f1 : w.getMem (w.getReg .x2 + 104#64) = BitVec.ofNat 64 tb := by rw [w2, k _ (by omega) (by omega), hm]
  have f0 : accessValid (w.getReg .x2 + 104#64) 8 = true := by rw [w2]; exact av (by omega) (by omega)
  have t1 : BitVec.ofNat 64 tb + 8#64 = BitVec.ofNat 64 (tb + 8) := (BitVec.ofNat_add ..).symm
  have t2 : BitVec.ofNat 64 tb + 16#64 = BitVec.ofNat 64 (tb + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, ((sC.trans sD).trans sE).trans (uh_steps 16 4 hQ (by decide) w eP ?_), ?_, f1, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · simp only [Result.obligs, hQ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, f0, f1, t1, t2, av (n := tb + 8) (by omega) (by omega), av (n := tb + 16) (by omega) (by omega), and_true]
  · simp only [Result.toState_pc, hQ.res, E.eval, BinOp.eval, CmpOp.eval, eR .x5 (by decide), d5] <;> decide
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 8#64) = _; rw [f1, t1, k _ (by omega) (by omega)]
  · change w.getMem (w.getMem (w.getReg .x2 + 104#64) + 16#64) = _; rw [f1, t2, k _ (by omega) (by omega)]
  · refine (SymState.regsPreserved (clob := [.x9, .x21, .x23]) rfl w _ r (fun h => hr (by revert h; cases r <;> decide))).trans ?_
    rw [eR r (fun h => hr (by revert h; cases r <;> decide)), dR r (fun h => hr (by revert h; cases r <;> decide)), cR]
  · rw [← cM a, ← dM a, ← eM a]; exact SymState.memEq_of_nil rfl w _ a

/-- The last jump of `u_hit`. -/
theorem hG_run (s : MachineState) (hpc : s.pc = uhP 20) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = ad SG_B_ms_search 69 ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, uh_steps 20 1 hG (by decide) s hpc (by simp [Result.obligs, hG.res, Oblig.all]), by simp only [Result.toState_pc, hG.res, E.eval] <;> decide,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩

/-! ### All together -/

/-- Memory of the offers without the two indices in the heap. -/
def u1R0 (F : Nat) : List (Nat × Nat) :=
  [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 112, UB + 152), (0x1260, 0x1310), (Tab.sa 1 + 24, Tab.sa 1 + 32), (F - 48, F), (F + 136, F + 144)]

theorem u1R0_sub {T : Tab} {s t : MachineState} (h : MemEqOutside (u1R0 T.F) s t) : MemEqOutside (u1R T) s t := fun x hx => h x (by
  simp only [u1R0, u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)

/-- No node has memory behind the tables. -/
theorem ownE {T : Tab} (h : TabOK T) {i a : Nat} (hi : i < 2 * T.tip0) (ho : Own T i a) : a < MS_TAB_END := (Own.rangeZ h hi ho).2

/-- Facts about the addresses of one call. -/
structure GU (T : Tab) (U : Up) : Prop where
  ok : TabOK T
  tu : TabU T
  up : UpOK U
  F : MS_TAB_END + 48 ≤ T.F
  F2 : T.F + 144 ≤ U.m
  tb : T.F + 144 ≤ T.tb
  hp : 0x5000 ≤ T.hp

theorem GU.nums {T : Tab} {U : Up} (g : GU T U) : T.F % 8 = 0 ∧ T.F + 144 ≤ U.m ∧ RODATA_LO + 512 ≤ 2 ^ 24 ∧ U.m + 128 ≤ 2 ^ 24 ∧ 0x200000 ≤ MS_TAB_END ∧ T.tb % 8 = 0 ∧ T.tb + 640 ≤ 2 ^ 24 ∧
    T.hp % 8 = 0 ∧ T.hp + 128 * T.tip0 ≤ 0x110000 ∧ 2 ≤ T.tip0 := by
  have h1 := g.up.m; have h2 := roLo; have h3 := g.F2; have h4 := tabE
  have h5 : T.tb + 640 ≤ 2 ^ 24 := g.ok.tb.2.1
  exact ⟨g.ok.F.1, by omega, by omega, by omega, h4, g.ok.tb.1, h5, g.ok.hp.1, g.ok.hp.2, g.ok.tip0.1⟩

/-- A word that the offers do not write. -/
theorem out1 {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (a : Nat)
    (ha : UB + 96 ≤ a ∧ a < UB + 112 ∨ T.hp + 128 ≤ a ∧ a < Tab.sa 1 + 24 ∨ Tab.sa 1 + 32 ≤ a ∧ a < MS_TAB_END ∨ T.F ≤ a ∧ a < T.F + 136 ∨ T.F + 144 ≤ a ∧ a < 2 ^ 64) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp
  have hs : Tab.sa 1 = 0x110020 := rfl
  refine h _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem GU.env {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (e : Env T s) (hr : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x22], t.getReg r = s.getReg r)
    (h21 : t.getReg .x21 = s.getMem (BitVec.ofNat 64 (T.tb + 8))) (h23 : t.getReg .x23 = s.getMem (BitVec.ofNat 64 (T.tb + 16))) : Env T t := by
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  have hs : Tab.sa 1 = 0x110020 := rfl
  refine ⟨(hr _ (by decide)).trans e.sp, (hr _ (by decide)).trans e.gp, (hr _ (by decide)).trans e.s2, (hr _ (by decide)).trans e.s3, (hr _ (by decide)).trans e.s4, ?_, (hr _ (by decide)).trans e.s6, ?_, fun d hd k hk => ?_, fun i i1 i2 => ?_⟩
  · rw [h21, ← g.tu.r1]; exact e.tab 0 (by decide) 1 (by decide)
  · rw [h23, ← g.tu.r2]; exact e.tab 0 (by decide) 2 (by decide)
  · exact (out1 g h _ (by omega)).trans (e.tab d hd k hk)
  · have key : ∀ x < 64, t.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) = s.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) := fun x hx => out1 g h _ (by omega)
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := e.inp i i1 i2
    have e8 : ∀ x, BitVec.ofNat 64 x + 8#64 = BitVec.ofNat 64 (x + 8) := fun x => ad8 x 8
    have e16 : ∀ x, BitVec.ofNat 64 x + 16#64 = BitVec.ofNat 64 (x + 16) := fun x => ad8 x 16
    rw [e8] at a1 b1; rw [e16] at a2 b2
    refine ⟨⟨(key 0 (by omega)).trans a0, ?_, ?_⟩, (key 32 (by omega)).trans b0, ?_, ?_⟩
    · rw [e8]; exact (key 8 (by omega)).trans a1
    · rw [e16]; exact (key 16 (by omega)).trans a2
    · rw [e8]; exact (key 40 (by omega)).trans b1
    · rw [e16]; exact (key 48 (by omega)).trans b2

theorem GU.own {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (j a : Nat) (h2 : 2 ≤ j) (hj : j < 2 * T.tip0) (ho : Own T j a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := ownE g.ok hj ho
  refine out1 g h a (.inr (.inr (.inl ⟨?_, h1⟩)))
  rcases ho with h | ⟨hN, h | h | h⟩
  · unfold Tab.sa at h ⊢; omega
  · have := (g.ok.eb j hN).2.2.1; omega
  · have := (g.ok.lb j hN).2.2.1; omega
  · have := (g.ok.ub j hN).2.2.1; omega

theorem GU.fix {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R0 T.F) s t) (fx : UFix U s) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have hy := g.up.y
  have hs : Tab.sa 1 = 0x110020 := rfl
  have k : ∀ n, (UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 112 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ U.m ≤ n ∧ n < 2 ^ 64) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => h _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(k _ (by omega)).trans fx.hd, (k _ (by omega)).trans fx.tree, (k _ (by omega)).trans fx.z6, (k _ (by omega)).trans fx.z7, (k _ (by omega)).trans fx.cr, (k _ (by omega)).trans fx.m, ?_, ?_⟩
  · intro i hi; rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact k _ (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact k _ (by omega)

theorem ptU_cases (st : Nat) : st % 2 = 1 ∧ ptU st = UB + 32 ∧ fixA (ptU st) = UB + 16 ∨ st % 2 = 0 ∧ ptU st = UB + 16 ∧ fixA (ptU st) = UB + 32 := by
  rcases Nat.mod_two_eq_zero_or_one st with h | h
  · right; refine ⟨h, ?_, ?_⟩ <;> simp [ptU, h, fixA]
  · left; refine ⟨h, ?_, ?_⟩ <;> simp [ptU, h, fixA]

/-- `u1_offers` up to its loop. -/
theorem start_run (hb : SrAt signImage SG_B_ms_search) {T : Tab} {U : Up} (g : GU T U) {c : Ctx} {β N0 k n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState} (hpc : s.pc = u1P 0)
    (hF : Fits T c (.join β N0 tl tr) 1 k 0) (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N0 tl tr 1 0 [] h s) (hu : UAt T U n j s) (x : Nat) (ps : List Nat)
    (hx : x < (if h.s % 2 = 1 then h.l else h.r).es.length) (w1 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 16)) = BitVec.ofNat 64 x)
    (w2 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 24)) = BitVec.ofNat 64 (hd1 ps)) (w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps) (hps : ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length) :
    GP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length ∧
    ∃ t k c, k ≤ 62 ∧ c ≤ 62 ∧ Steps signImage s k c t ∧ t.pc = u1P 28 ∧ LP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length (if h.s % 2 = 1 then h.r else h.l).at'
      ((if h.s % 2 = 1 then h.l else h.r).at' x) ps n j t ∧ ub t 128 = BitVec.ofNat 64 x ∧ RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s t ∧ MemEqOutside (u1R0 T.F) s t ∧
      ∀ y, UB + 144 ≤ y → y < 2 ^ 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  obtain ⟨n', ⟨⟨r8, r9⟩, r24, r25⟩, -⟩ := hA
  obtain ⟨-, l1, -, -, -, l6, l7⟩ := hH.lazy
  have nl := l6.nodeZ (by decide)
  have nr := l7.nodeZ (by decide)
  have N2 : T.Nd 2 := ⟨by omega, by omega⟩
  have N3 : T.Nd 3 := ⟨by omega, by omega⟩
  -- entries of a child lie in the tables
  have bd : ∀ i, T.Nd i → T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ MS_TAB_END ∧ T.room i < 2 ^ 16 := fun i hi => by
    obtain ⟨-, b2, b3, -⟩ := g.ok.eb i hi
    obtain ⟨-, b5, b6⟩ := g.ok.cap i hi
    have := ownE (a := T.eb i + 24 * T.room i - 1) g.ok hi.2 (.inr ⟨hi, .inl ⟨by omega, by omega⟩⟩)
    exact ⟨b2, b3, by omega, b6⟩
  have b2 := bd 2 N2; have b3 := bd 3 N3
  have rl : h.l.es.length ≤ T.room 2 := nl.room
  have rr : h.r.es.length ≤ T.room 3 := nr.room
  have el : ∀ y < h.l.es.length, Val s (T.eb 2 + 24 * y) (h.l.at' y) := fun y hy => (nl.ents y hy).1
  have er : ∀ y < h.r.es.length, Val s (T.eb 3 + 24 * y) (h.r.at' y) := fun y hy => (nr.ents y hy).1
  -- one statement for both sides
  obtain ⟨EB, hEB⟩ : ∃ EB, EB = T.eb (2 + h.s % 2) := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ EX, EX = T.eb (3 - h.s % 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = if h.s % 2 = 1 then h.r else h.l := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = if h.s % 2 = 1 then h.l else h.r := ⟨_, rfl⟩
  rw [← hEB] at w3 ⊢
  rw [← hS] at hps ⊢
  rw [← hV] at hx ⊢
  have side : (EB % 8 = 0 ∧ 0x190000 ≤ EB ∧ EB + 24 * S.es.length ≤ MS_TAB_END ∧ S.es.length < 2 ^ 16) ∧ (EX % 8 = 0 ∧ 0x190000 ≤ EX ∧ EX + 24 * V.es.length ≤ MS_TAB_END) ∧
      (∀ y < S.es.length, Val s (EB + 24 * y) (S.at' y)) ∧ ∀ y < V.es.length, Val s (EX + 24 * y) (V.at' y) := by
    rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0
    · simp only [h0, Nat.zero_ne_one, if_false, Nat.add_zero, Nat.sub_zero] at hEB hEX hS hV
      subst hEB hEX hS hV
      exact ⟨by omega, by omega, el, er⟩
    · simp only [h0, if_true, Nat.reduceAdd, Nat.reduceSub] at hEB hEX hS hV
      subst hEB hEX hS hV
      exact ⟨by omega, by omega, er, el⟩
  obtain ⟨sb, sx, vb, vx⟩ := side
  have gp : GP U T.F (ptU h.s) EB S.es.length := ⟨g.up, by rcases ptU_cases h.s with h | h <;> omega, g.ok.F.1, by omega, h2, sb.1, by omega, sb.2.2.1, sb.2.2.2⟩
  refine ⟨gp, ?_⟩
  obtain ⟨a, ka, hka, sa, pa, a27, a5, a7, a10, a11, a30, a31, ra, ma⟩ := pA_run s hpc (Tab.sa 1) x h.s r24 (by omega) w1 l1
  obtain ⟨b, sb', pb, b1, rb, mb⟩ := pC_run a pa
  have rab : ∀ r, r ∉ [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31] → b.getReg r = s.getReg r := fun r hr => by
    rw [rb.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr, ra.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr]
  have mab : ∀ y, b.getMem y = s.getMem y := fun y => (mb y).trans (ma y)
  have eb' : Env T b := ⟨(rab _ (by decide)).trans e.sp, (rab _ (by decide)).trans e.gp, (rab _ (by decide)).trans e.s2, (rab _ (by decide)).trans e.s3, (rab _ (by decide)).trans e.s4, (rab _ (by decide)).trans e.s5,
    (rab _ (by decide)).trans e.s6, (rab _ (by decide)).trans e.s7, fun d hd k hk => (mab _).trans (e.tab d hd k hk), fun i i1 i2 => by
      obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := e.inp i i1 i2
      exact ⟨⟨(mab _).trans a0, (mab _).trans a1, (mab _).trans a2⟩, (mab _).trans b0, (mab _).trans b1, (mab _).trans b2⟩⟩
  obtain ⟨d, ⟨kd, cd, hkd, hcd, sd⟩, d10, d11, pd, rd, md⟩ := kids_spec hb g.ok b 1 _ _ pb eb' le_rfl (by omega) ⟨(rab _ (by decide)).trans r8, (rab _ (by decide)).trans r9⟩
    ((rb _ (by decide)).trans a10) ((rb _ (by decide)).trans a11)
  rw [b1, show u1P 15 &&& ~~~1#64 = u1P 15 by decide] at pd
  obtain ⟨f, kf, hkf, sf, pf, f25, f10, rf, mf⟩ := pD_run d pd h.s (by rw [rd _ (by decide), rb _ (by decide), a5])
  have f10' : f.getReg .x10 = BitVec.ofNat 64 (EX + 24 * x) := by
    rw [f10, d10, d11, hEX]
    rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
  have f25' : f.getReg .x25 + 24#64 = BitVec.ofNat 64 EB := by
    have : f.getReg .x25 = BitVec.ofNat 64 (EB + 24 * (2 ^ 64 - 1)) := by
      rw [f25, d10, d11, hEB]
      rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
    rw [this, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 (24 * (2 ^ 64 - 1)) + 24#64 = 0#64 by decide, BitVec.add_zero]
  have rsf : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31] → f.getReg r = s.getReg r := fun r hr => by
    rw [rf.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31]) (by decide) r hr,
      rd.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31]) (by decide) r hr]
    exact rab r (fun h => hr (by revert h; cases r <;> decide))
  have kaf : ∀ r ∈ [Reg.x7, .x27, .x30, .x31], f.getReg r = a.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [rf _ (by decide), rd _ (by decide), rb _ (by decide)]
  have msf : ∀ y, f.getMem y = s.getMem y := fun y => by rw [mf, md, mab]
  have pc := ptU_cases h.s
  obtain ⟨p, hp⟩ : ∃ p, p = ptU h.s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = fixA (ptU h.s) := ⟨_, rfl⟩
  obtain ⟨l, sl, pl, rl', ml⟩ := pF_run f pf (EX + 24 * x) q p x (by omega) (by omega) f10' (by rw [kaf _ (by decide), a30, hq]) (by rw [kaf _ (by decide), a31, hp]) (by rw [kaf _ (by decide), a7]) (by rw [kaf _ (by decide), a27])
  have l27 : l.getReg .x27 = BitVec.ofNat 64 UB := by rw [rl' _ (by decide), kaf _ (by decide), a27]
  have msl : MemEqOutside (u1R0 T.F) s l := fun y hy => by
    simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy
    rw [ml, if_neg, if_neg, if_neg, if_neg, msf] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hy; omega)
  have kl : ∀ y, y < 2 ^ 64 → (UB + 112 ≤ y ∧ y < UB + 128 ∨ UB + 144 ≤ y) → l.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [ml, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), msf]
  obtain ⟨o, so, po, o1, o8, o26, ro, mo⟩ := pH_run l pl (Tab.sa 1) (by rw [rl' _ (by decide), rsf _ (by decide)]; exact r24) (by omega) l27
  have mso : MemEqOutside (u1R0 T.F) s o := fun y hy => (mo y).trans (msl y hy)
  have l136 : ub l 136 = BitVec.ofNat 64 p := by rw [ub, ml, if_pos rfl]
  obtain ⟨t, st, pt, oc, rt, mt⟩ := const_run o po U p g.up ((ro _ (by decide)).trans l27) (g.fix mso hu.fix) ((mo _).trans l136)
  rw [o1, show u1P 28 &&& ~~~1#64 = u1P 28 by decide] at pt
  have mlt : ∀ y, t.getMem y = l.getMem y := fun y => (mt y).trans (mo y)
  have mst : MemEqOutside (u1R0 T.F) s t := fun y hy => (mlt y).trans (msl y hy)
  have kt := fun y y0 y1 => (mlt (BitVec.ofNat 64 y)).trans (kl y y0 y1)
  refine ⟨t, _, _, ?_, ?_, (((((sa.trans sb').trans sd.toSteps).trans sf).trans sl).trans so).trans st, pt, ?_, ?_, ?_, mst, fun y y1 y0 => kt y y0 (.inr y1)⟩
  · omega
  · omega
  · rw [← hp]
    refine ⟨g.fix mst hu.fix, oc, ?_, ?_, ?_, ?_, ?_, ?_, (mlt _).trans l136, ?_, ?_, fun y hy => ?_⟩
    · rw [rt _ (by decide), ro _ (by decide), rl' _ (by decide), rsf _ (by decide), e.sp]
    · rw [rt _ (by decide), ro _ (by decide), rl' _ (by decide), rsf _ (by decide), e.gp]
    · rw [rt _ (by decide), ro _ (by decide), rl' _ (by decide), f25']
    · rw [rt _ (by decide), o8, kl _ (by omega) (by omega), w2]
    · exact Chain.frameZ (n := S.es.length) (fun y hy => kt _ (by omega) (by omega)) ps hps w3
    · rw [hp, ← hq]
      refine ⟨?_, ?_, (vx x hx).2.2⟩
      · rw [mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, msf]; exact (vx x hx).1
      · rw [mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, msf]; exact (vx x hx).2.1
    · rw [rt _ (by decide), o26]; exact (kl _ (by omega) (by omega)).trans hu.n
    · exact (kt _ (by omega) (by omega)).trans hu.j
    · exact ⟨(kt _ (by omega) (by omega)).trans (vb y hy).1, (kt _ (by omega) (by omega)).trans (vb y hy).2.1, (vb y hy).2.2⟩
  · rw [ub, mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
  · intro r hr
    have h1 : r ∉ ucClob := fun h => hr (by revert h; cases r <;> decide)
    have h2 : r ∉ [Reg.x1, .x8, .x26] := fun h => hr (by revert h; cases r <;> decide)
    have h3 : r ∉ [Reg.x5, .x6] := fun h => hr (by revert h; cases r <;> decide)
    have h4 : r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31] := fun h => hr (by revert h; cases r <;> decide)
    rw [rt r h1, ro r h2, rl' r h3, rsf r h4]

/-- End of `u1_offers`. An accepted pair: at `acc`, with the own cycles `ex` for `u_hit`. -/
def U1Post (b fail acc : Word) (ex : Nat) (T : Tab) (U : Up) (β N n j : Nat) (tl tr : Tr) (h : HalfP) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved allClob s t ∧ MemEqOutside (u1R T) s t ∧ t.getReg .x2 = BitVec.ofNat 64 T.F ∧ m ≤ n ∧
  match r with
  | .inr (n', j') => t.pc = ad b 48 ∧ Env T t ∧ AtJ T t 1 0 ∧ HalfOK T β N tl tr 1 0 [] { h with q := [] } t ∧ UAt T U n' j' t ∧ 1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧
      κ ≤ 69 + 58 * m + 13800 * (j - j')
  | .inl none => t.pc = fail ∧ κ ≤ 69 + 58 * m + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = acc ∧ Env T t ∧ p ∈ h.q ∧ LazyAt T t (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) ∧ ub t 144 = 1#64 ∧
      t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
      t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
      (∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)) ∧ κ ≤ ex + 58 * m + 13800 * (j + 1)

theorem bud1 {L q j : Nat} (h : q = L) : 62 + (58 * L + 13800 * (j + 1) + 80) ≤ 150 + 58 * q + 13800 * (j + 1) := by
  generalize 13800 * (j + 1) = x; omega
/-- The 100 cycles between `cWd` and 13,800 pay for `u_hit`. -/
theorem bud2 (j : Nat) : 13800 * (j + 1) + 100 ≤ cWd * (j + 1) := by
  have : cWd * (j + 1) = 13800 * (j + 1) + 100 * (j + 1) := by rw [← Nat.add_mul]
  rw [this]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)) _

theorem lu_all : ∀ r, r ∉ allClob → r ∉ (.x9 :: .x23 :: .x25 :: .x27 :: luClob : List Reg) := by intro r; cases r <;> decide

/-- **All partners of a new entry**, with an accepted pair up to the last jump of `u_hit`. -/
theorem u1_run (hb : SrAt signImage SG_B_ms_search) {T : Tab} {U : Up} (g : GU T U) {c : Ctx} {β N k n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState} (hpc : s.pc = SG_PC_u1_offers)
    (hF : Fits T c (.join β N tl tr) 1 k 0) (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N tl tr 1 0 [] h s) (hq : h.q ≠ [])
    (hu : UAt T U n j s) (hn : 1 ≤ n) (hn' : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt signImage s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j) (150 + 58 * h.q.length + 13800 * (j + 1))
      (U1Post SG_B_ms_search ufP (uhP 20) 142 T U β N n j tl tr h s) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  obtain ⟨l0, l1, ⟨x, ps, w0, w1, w2, w3⟩, l4, l5, l6, l7⟩ := hH.lazy
  have w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps := w3
  have w0' : h.q = ps.map (prU h.s x) := w0
  have ne : ps ≠ [] := fun h' => hq (by rw [w0', h']; rfl)
  have hbd : x < (if h.s % 2 = 1 then h.l else h.r).es.length ∧ ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length := by
    have q1 : ∀ y ∈ ps, (prU h.s x y).1 < h.l.es.length ∧ (prU h.s x y).2 < h.r.es.length := fun y hy => l5 _ (by rw [w0']; exact List.mem_map_of_mem hy)
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ps ne
    by_cases o : h.s % 2 = 1
    · simp only [prU, if_pos o] at q1 ⊢; exact ⟨(q1 y0 hy0).1, fun y hy => (q1 y hy).2⟩
    · simp only [prU, if_neg o] at q1 ⊢; exact ⟨(q1 y0 hy0).2, fun y hy => (q1 y hy).1⟩
  obtain ⟨gp, u, ku, cu, hku, hcu, su, pu, lp, u128, ru, mu, ku'⟩ := start_run hb g (hpc.trans (by decide)) hF e hA hH hu x ps hbd.1 w1 w2 w3 hbd.2
  obtain ⟨n0, ⟨⟨-, r9⟩, r24, -⟩, -⟩ := hA
  have pc := ptU_cases h.s
  have key := loop_run gp (c := c) (k := k) (l := h.l) (r := h.r) (f := prU h.s x) (fun y _ => (msgQ_ask hc h x y).symm) ps n j u ne pu lp hbd.2 hn hn' hj
  rw [← w0'] at key
  have len : h.q.length = ps.length := by rw [w0', List.length_map]
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)]
  refine Amt.mono (Q := U1Post SG_B_ms_search ufP (uhP 20) 142 T U β N n j tl tr h s) (Amt.steps (k1 := 62) (K := 58 * ps.length + 13800 * (j + 1) + 80) su hku hcu (Amt.bind key (Nat.le_add_right _ _) ?_)) (bud1 len)
    (fun _ _ _ _ _ h => h)
  rintro t r κ m hκ ⟨rt, mt, H⟩
  have mst : MemEqOutside (u1R0 T.F) s t := fun y hy => (mt y (by
    simp only [u1R0, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy ⊢; omega)).trans (mu y hy)
  have o2 := lp_out gp mt
  have rst : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s t := fun r hr => by rw [rt r (fun h => hr (by simp [h])), ru r hr]
  have t2 : t.getReg .x2 = BitVec.ofNat 64 T.F := (rst _ (by decide)).trans e.sp
  have t27 : t.getReg .x27 = BitVec.ofNat 64 UB := (rt _ (by decide)).trans lp.oc.s11
  have kt : ∀ y, UB + 144 ≤ y → y < MS_TAB_END → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y1 y2 => (o2 y (by omega)).trans (ku' y y1 (by omega))
  have tw : ub t 144 = 0#64 := (kt _ (by omega) (by omega)).trans hu.w
  have tF : t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb := (out1 g (u1R0_sub mst) _ (by omega)).trans hu.tb
  have tT : ∀ y, y < 640 → t.getMem (BitVec.ofNat 64 (T.tb + y)) = s.getMem (BitVec.ofNat 64 (T.tb + y)) := fun y hy => out1 g (u1R0_sub mst) _ (by omega)
  have row1 : T.row 1 = T.tb := by unfold Tab.row; rw [show Nat.log2 1 = 0 by decide]; rfl
  have sub : ∀ {v : MachineState}, MemEqOutside (u1R T) s v → LazyAt T v tl 2 (min ((h.s + 1) / 2) h.l.es.length) h.l ∧ LazyAt T v tr 3 (min (h.s / 2) h.r.es.length) h.r := fun {v} hv => by
    obtain ⟨-, -, -, -, -, f6, f7⟩ := hF
    exact ⟨LazyAt.frameZ g.ok f6 (by decide) (fun i hi hi' a ha => g.own hv i a hi.geZ hi' ha) l6, LazyAt.frameZ g.ok f7 (by decide) (fun i hi hi' a ha => g.own hv i a (by have := hi.geZ; omega) hi' ha) l7⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · -- failed
    obtain ⟨pt, m1, m2⟩ := H
    exact Amt.pure ⟨fun r hr => rst r (lu_all r hr), u1R0_sub mst, t2, m1, pt, by omega⟩
  · -- accepted
    obtain ⟨pt, m1, m2, ⟨y, hy, rfl, t21⟩, ds, d1, d2, d3⟩ := H
    have hN := gp.N1
    have yb := hbd.2 y hy
    obtain ⟨v, kv, cv, hkv, hcv, sv, pv, v6, v5, rv, mv⟩ := hA_run t pt (T.eb (2 + h.s % 2)) y x h.s (by omega) (by rw [rt _ (by decide)]; exact lp.s9) t21 t27 ((o2 _ (by omega)).trans u128) ((o2 _ (by omega)).trans lp.pt)
    have v19 : v.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [rv _ (by decide), rst _ (by decide), e.s3]
    obtain ⟨w, sw, pw, w9, w21, w23, rw', mw⟩ := hC_run v pv T.hp T.F T.tb v19 (by omega) (by omega) ((rv _ (by decide)).trans t27) ((rv _ (by decide)).trans t2) h1.1 (by omega) (by omega)
      ((mv _).trans tw) ((mv _).trans tF)
    rw [v5, v6] at mw
    have msw : MemEqOutside (u1R T) s w := fun z hz => by
      rw [mw, if_neg, if_neg, if_neg, mv, u1R0_sub mst z hz] <;>
        (simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
    have kw : ∀ z, z < 2 ^ 64 → z ≠ UB + 144 → z ≠ T.hp + 120 → z ≠ T.hp + 88 → w.getMem (BitVec.ofNat 64 z) = t.getMem (BitVec.ofNat 64 z) := fun z z0 z1 z2 z3 => by
      rw [mw, if_neg (ofN_ne z0 (by omega) z1), if_neg (ofN_ne z0 (by omega) z2), if_neg (ofN_ne z0 (by omega) z3), mv]
    have rsw : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s w := fun r hr => by
      rw [rw' r (fun h => hr (by revert h; cases r <;> decide)), rv r (fun h => hr (by revert h; cases r <;> decide)), rst r hr]
    have ew : Env T w := g.env msw e (fun r hr => rsw r (by revert hr; cases r <;> decide)) (by rw [w21, mv, tT _ (by omega)]) (by rw [w23, mv, tT _ (by omega)])
    obtain ⟨s6, s7⟩ := sub msw
    have wL : LazyAt T w (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := by
      refine ⟨fun h => absurd rfl h, ?_, ⟨x, ps, w0, ?_, ?_, ?_⟩, l4, l5, s6, s7⟩
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact l1
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w1
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w2
      · have gE := gp.E2; have gE1 := gp.E1
        show Chain 32 w (T.eb (2 + h.s % 2)) ps
        exact Chain.frameZ (n := (if h.s % 2 = 1 then h.r else h.l).es.length) (fun z hz => by rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]) ps hbd.2 w3
    refine (Amt.steps (k1 := 80) (K := 0) (sv.trans sw) (by omega) (by omega) (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨fun r hr => rsw r (lu_all r hr), msw, (rsw _ (by decide)).trans e.sp, m1, pw, ew, by rw [w0']; exact List.mem_map_of_mem hy, wL, by rw [ub, mw, if_pos rfl], ?_, w9, ?_, ?_, ⟨ds, d1, d2, fun i hi => ?_⟩, by omega⟩
    · rw [kw _ (by omega) (by omega) (by omega) (by omega), tF]
    · rw [mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · rw [mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · have hL := (numU g.up.y.2).2.1
      rw [← d3 i hi, show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
      exact kw _ (by omega) (by omega) (by omega) (by omega)
  · -- go on
    obtain ⟨pt, t26, tj, m1, m2, m3, m4, m5⟩ := H
    obtain ⟨w, sw, pw, w8, w9, w21, w23, rw', mw⟩ := eA_run t pt (Tab.sa 1) T.F T.tb n' ((rst _ (by decide)).trans r24) (by omega) t27 t26 t2 (by omega) (by omega) tF (by omega) (by omega) (by omega) (by omega)
    have msw : MemEqOutside (u1R0 T.F) s w := fun z hz => by
      rw [mw, if_neg, if_neg, mst z hz] <;>
        (simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
    have kw : ∀ z, z < 2 ^ 64 → z ≠ Tab.sa 1 + 24 → z ≠ UB + 112 → w.getMem (BitVec.ofNat 64 z) = t.getMem (BitVec.ofNat 64 z) := fun z z0 z1 z2 => by
      rw [mw, if_neg (ofN_ne z0 (by omega) z1), if_neg (ofN_ne z0 (by omega) z2)]
    have rsw : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s w := fun r hr => by
      rw [rw' r (fun h => hr (by revert h; cases r <;> decide)), rst r hr]
    have ew : Env T w := g.env (u1R0_sub msw) e (fun r hr => rsw r (by revert hr; cases r <;> decide)) (by rw [w21, tT _ (by omega)]) (by rw [w23, tT _ (by omega)])
    obtain ⟨s6, s7⟩ := sub (u1R0_sub msw)
    refine (Amt.steps (k1 := 7) (K := 0) sw le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨fun r hr => rsw r (lu_all r hr), u1R0_sub msw, (rsw _ (by decide)).trans e.sp, by omega, pw, ew, ⟨(w.getReg .x25).toNat, ⟨⟨w8, by rw [w9, row1]⟩, (rsw _ (by decide)).trans r24, by simp⟩, fun h => absurd rfl h⟩,
      ⟨⟨fun h => absurd rfl h, ?_, ⟨x, [], rfl, ?_, by rw [mw, if_pos rfl]; rfl, trivial⟩, l4, fun _ h => absurd h List.not_mem_nil, s6, s7⟩, hH.ll, hH.lr, hH.el, hH.er⟩,
      ⟨g.fix msw hu.fix, by rw [ub, mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl], (kw _ (by omega) (by omega) (by omega)).trans tj, (kw _ (by omega) (by omega) (by omega)).trans tw,
        (kw _ (by omega) (by omega) (by omega)).trans tF⟩, m1, by omega, by omega, m4, by omega⟩
    · rw [kw _ (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact l1
    · rw [kw _ (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w1

/-- **All partners of a new entry**, up to the twin check (word 69): the last jump of `u_hit` added. -/
theorem u1Spec_SG (hb : SrAt signImage SG_B_ms_search) : U1Spec signImage SG_B_ms_search SG_PC_u1_offers ufP := by
  intro s T U c β N k n j tl tr h hpc hT hT' hF hU h1 h2 h3 h4 hc e hA hH hq hu hn hn' hj
  have bj := bud2 j
  have key := u1_run hb (g := ⟨hT, hT', hU, h1, h2, h3, h4⟩) hpc hF hc e hA hH hq hu hn hn' hj
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)]
  generalize hX : cWd * (j + 1) = X at bj ⊢
  generalize hY : 13800 * (j + 1) = Y at bj key
  refine Amt.bind key (by omega) ?_
  rintro t r κ m hκ ⟨a1, a2, a3, a4, H⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · exact Amt.pure ⟨a1, a2, a3, a4, H.1, by have := H.2; rw [hY] at this; omega⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, ⟨ds, d1, d2, d3⟩, b10⟩ := H
    rw [hY] at b10
    obtain ⟨w, sw, pw, rw', mw⟩ := hG_run t b1
    have ew : Env T w := ⟨(rw' _).trans b2.sp, (rw' _).trans b2.gp, (rw' _).trans b2.s2, (rw' _).trans b2.s3, (rw' _).trans b2.s4, (rw' _).trans b2.s5, (rw' _).trans b2.s6, (rw' _).trans b2.s7,
      fun d hd k hk => (mw _).trans (b2.tab d hd k hk), fun i i1 i2 => by
        obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := b2.inp i i1 i2
        exact ⟨⟨(mw _).trans a0, (mw _).trans a1, (mw _).trans a2⟩, (mw _).trans b0, (mw _).trans b1, (mw _).trans b2⟩⟩
    refine (Amt.steps (k1 := 1) (K := 0) sw le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨fun r hr => (rw' r).trans (a1 r hr), fun x hx => (mw x).trans (a2 x hx), (rw' _).trans a3, a4, pw, ew, b3, LazyAt.frameZ hT hF le_rfl (fun _ _ _ _ _ => mw _) b4, (mw _).trans b5, (mw _).trans b6,
      (rw' _).trans b7, (mw _).trans b8, (mw _).trans b9, ⟨ds, d1, d2, fun i hi => (mw _).trans (d3 i hi)⟩, by omega⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := H
    exact Amt.pure ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)⟩

theorem srAtU : SrAt signImage SG_B_ms_search :=
  ⟨(by decide : SG_PC_ms_go = SG_B_ms_search - 44#64) ▸ codeAt_SG_ms_go, searchAt_sg, codeAt_SG_ms_base, codeAt_SG_ms_kids, codeAt_SG_ms_hjoin, codeAt_SG_ms_htip, codeAt_SG_ms_append, codeAt_SG_ms_link,
    codeAt_SG_ms_mark, codeAt_SG_ms_twins, codeAt_SG_ms_pair, codeAt_SG_ms_next_pair, codeAt_SG_ms_read, codeAt_SG_hash_merge_m, Or.inl codeAt_SG_hout_nodem⟩

/-- `U1Spec` without hypotheses. -/
theorem u1Spec : U1Spec signImage SG_B_ms_search SG_PC_u1_offers ufP := u1Spec_SG srAtU

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
