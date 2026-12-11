import ShrincsGolfCandidate.Match.Machine.FtsSignAll
import ShrincsGolfCandidate.Match.Machine.FtsSignPath
import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # `bgs_sign`: prologue, rounds, the search of the top, both outcomes
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

shrincs_block bP := symRun {} ((CODE_bgs_sign.drop 2).take 3) 0x281c#64 40
shrincs_block bI := symRun {} ((CODE_bgs_sign.drop 42).take 13) 0x28bc#64 40
shrincs_block bQ := symRun {} ((CODE_bgs_sign.drop 55).take 2) 0x28f0#64 40
shrincs_block bN := symRun {} ((CODE_bgs_sign.drop 57).take 6) 0x28f8#64 40
shrincs_block bE := symRun {} ((CODE_bgs_sign.drop 63).take 8) 0x2910#64 40
shrincs_block bF := symRun {} ((CODE_bgs_sign.drop 69).take 2) 0x2928#64 40
shrincs_block bX := symRun {} ((CODE_restore.drop 3).take 12) 0x293c#64 40

/-! ### Saved registers -/

/-- Writes at number addresses, the last one first. -/
def chain (d : Word) (b : Word) : List (Nat × Word) → Word
  | [] => d
  | (a, v) :: l => if b = BitVec.ofNat 64 a then v else chain d b l

theorem chain_out {d b : Word} : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, b ≠ BitVec.ofNat 64 x.1) → chain d b l = d
  | [], _ => rfl
  | (a, v) :: l, h => by rw [chain, if_neg (h _ List.mem_cons_self)]; exact chain_out fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem chain_get {d : Word} {a : Nat} {v : Word} (ha : a < 2 ^ 64) : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, x.1 < 2 ^ 64 ∧ (x.1 = a → x.2 = v)) →
    (a, v) ∈ l → chain d (BitVec.ofNat 64 a) l = v
  | (a', v') :: l, h, hm => by
    have h0 := h _ List.mem_cons_self
    rw [chain]
    by_cases c : a' = a
    · rw [if_pos (by rw [c])]; exact h0.2 c
    · rw [if_neg]
      · refine chain_get ha (fun x hx => h x (List.mem_cons_of_mem _ hx)) ?_
        rcases List.mem_cons.1 hm with e | e
        · exact absurd (congrArg Prod.fst e).symm c
        · exact e
      · intro e; have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt h0.1] at this; exact c this.symm

theorem sub_imm (x : Word) (j : Nat) (hj : 0 < j) (h : j ≤ x.toNat) : x + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (x.toNat - j) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The frame at `q` and the registers it keeps. -/
def saves (q : Nat) (s : MachineState) : List (Nat × Word) :=
  [(q + 72, s.getReg .x24), (q + 64, s.getReg .x23), (q + 56, s.getReg .x22), (q + 48, s.getReg .x21), (q + 40, s.getReg .x20), (q + 32, s.getReg .x19),
    (q + 24, s.getReg .x18), (q + 16, s.getReg .x9), (q + 8, s.getReg .x8), (q, s.getReg .x1)]

/-- Words 0, 1: `addi sp, sp, -80; jal t4, save + 12` (the shared stores of `s8 .. s0, ra`, `SgSave`), then words 2 to 4. -/
theorem runP (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (hsp : StackOK s 224) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = 0x2828#64 ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 80) ∧ t.getReg .x8 = BitVec.ofNat 64 0xa0000 ∧
      t.getReg .x9 = BitVec.ofNat 64 0xa8000 ∧ t.getReg .x22 = BitVec.ofNat 64 14 ∧ RegsPreserved [.x2, .x8, .x9, .x22, .x29] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ saves ((s.getReg .x2).toNat - 80) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 80 = q := by omega
  have hx : s.getReg .x2 = BitVec.ofNat 64 (q + 80) := by rw [hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hq8 : q % 8 = 0 := by omega
  obtain ⟨u, su, pu, u2, ur, us, um⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_bgs_sign 0 2 (by decide +kernel)) 3 (by decide)
    0xfb0#12 3368#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) q
    (SgSave.sp_sub 80 _ hx (by decide) (by decide) (by omega)) hq8 (by rw [hms]; omega)
  have mo : MemEqOutside [(q, q + 80)] s u := SgSave.save_out (by omega) um 80 (by decide)
  have rsu : RegsPreserved [.x2, .x29] s u := fun r hr => ur r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
  have rut : RegsPreserved [.x8, .x9, .x22] u (bP.res.toState u) := SymState.regsPreserved rfl u _
  have mt : ∀ b, (bP.res.toState u).getMem b = u.getMem b := SymState.memEq_of_nil rfl u _
  refine ⟨_, Steps.of_eq (su.trans (symRun_sound bP (bsAt 2 3 (by decide)) u (pu.trans (by decide)) trivial)) rfl rfl, rfl, ?_, rfl, rfl, rfl,
    rsu.trans rut (by decide) (by decide), ?_, fun x hx => ?_⟩
  · rw [eq]; exact u2
  · rw [eq, ← hq]; exact fun b hb => (mt b).trans (mo b hb)
  · rw [eq] at hx
    rw [mt]
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact us 3 (by decide) (by decide)
    · exact us 4 (by decide) (by decide)
    · exact us 5 (by decide) (by decide)
    · exact us 6 (by decide) (by decide)
    · exact us 7 (by decide) (by decide)
    · exact us 8 (by decide) (by decide)
    · exact us 9 (by decide) (by decide)
    · exact us 10 (by decide) (by decide)
    · exact us 11 (by decide) (by decide)
    · have h := us 12 (by decide) (by decide); rw [show 96 - 8 * 12 = 0 from rfl, Nat.add_zero] at h; exact h

/-- Registers that `restore_s8` loads. -/
def backR : List Reg := .x1 :: .x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

theorem runX (u : MachineState) (hpc : u.pc = 0x293c#64) (q : Nat) (s : MachineState) (hq : q + 80 = (s.getReg .x2).toNat)
    (hq8 : q % 8 = 0) (hqM : q + 80 ≤ MEMORY_BYTES) (u2 : u.getReg .x2 = BitVec.ofNat 64 q) (a5 : u.getReg .x5 = BitVec.ofNat 64 (q + 80))
    (hs : ∀ x ∈ saves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved (.x2 :: rdClob ++ [.x24]) s u) :
    ∃ v, Steps signImage u 12 12 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ (∀ x, v.getMem x = u.getMem x) ∧ RegsPreserved backR u v := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have o2 : bX.res.obligs u := by
    have v : ∀ j, j % 8 = 0 → j ≤ 72 → accessValid (u.getReg .x2 + BitVec.ofNat 64 j) 8 = true := fun j h8 hj => by
      rw [u2, bv_ofNat_add]; exact valid8 (by omega) (by omega)
    simp only [Result.obligs, bX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨v 0 rfl (by decide), v 8 rfl (by decide), v 16 rfl (by decide), v 24 rfl (by decide), v 32 rfl (by decide), v 40 rfl (by decide), v 48 rfl (by decide),
      v 56 rfl (by decide), v 64 rfl (by decide), v 72 rfl (by decide)⟩
  have s2 := symRun_sound bX (CodeAt.sub codeAt_SG_restore 3 12 (by decide)) u hpc o2
  have r2 : RegsPreserved backR u (bX.res.toState u) := SymState.regsPreserved rfl u _
  have ld : ∀ j w, (q + j, w) ∈ saves q s → u.getMem (u.getReg .x2 + BitVec.ofNat 64 j) = w := fun j w h => by
    rw [u2, bv_ofNat_add]; exact hs _ h
  have ra : u.getMem (u.getReg .x2) = s.getReg .x1 := by rw [u2]; exact hs (q, s.getReg .x1) (by simp [saves])
  refine ⟨_, s2, ?_, fun r hr => ?_, fun x => rfl, r2⟩
  · change u.getMem (u.getReg .x2) &&& _ = _
    rw [ra]; rfl
  · by_cases c : r ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change u.getReg .x5 = _
        rw [a5, hq]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
      · exact ld 8 _ (by simp [saves])
      · exact ld 16 _ (by simp [saves])
      · exact ld 24 _ (by simp [saves])
      · exact ld 32 _ (by simp [saves])
      · exact ld 40 _ (by simp [saves])
      · exact ld 48 _ (by simp [saves])
      · exact ld 56 _ (by simp [saves])
      · exact ld 64 _ (by simp [saves])
      · exact ld 72 _ (by simp [saves])
    · rw [r2 r (fun h => (List.mem_cons.1 h).elim (fun h => hr (by rw [h]; decide)) c), hk r]
      intro h
      have key : ∀ x ∈ Reg.x2 :: rdClob ++ [Reg.x24], x ∈ callerClob ∨ x ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] := by decide
      exact (key r h).elim hr c

/-! ### A found tree -/

/-- From the return of `ms_search` with a tree to `restore_s8`: nonce, path (via `hs_path + 20`) and the two top nodes. -/
theorem runFound (s : MachineState) (hpc : s.pc = 0x28f8#64) {hp j n q : Nat} {t : Tr} {p : VT × VT} (hn : n < 6) (hf : full t (n + 1) = true) (hj : j / 2 ^ (n + 1) = 1)
    (h8 : hp % 8 = 0) (h5 : 0x50000 ≤ hp) (hh : hp ≤ 0x100000) (h : PairAt s (BitVec.ofNat 64 hp) t p)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q) (h16 : s.getReg .x16 = 1#64) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (h23 : s.getReg .x23 = BitVec.ofNat 64 hp) :
    ∃ v, Steps signImage s (6 + (8 + 12 * (n + 1)) + 8) (6 + (8 + 12 * (n + 1)) + 8) v ∧ v.pc = 0x293c#64 ∧ v.getReg .x5 = BitVec.ofNat 64 (q + 80) ∧ v.getReg .x16 = 1#64 ∧
      NodeRegs v .x10 .x11 .x12 p.1.val ∧ NodeRegs v .x13 .x14 .x15 p.2.val ∧ RegsPreserved (.x18 :: callerClob) s v ∧
      MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA (n + 1))] s v ∧ NonceAt v 4 (openPair p (route (n + 1) j)).2 ∧
      ∀ k < n + 1, NodeAt v (BitVec.ofNat 64 (mnodeA k)) ((openPair p (route (n + 1) j)).1.getD k 0) := by
  have ho := opens_pair hf h hj
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos (n + 1))
    rw [hj] at h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show n + 1 ≤ 6 by omega)
    omega
  have hh' : hp + 0x1000 ≤ 0x110000 := by omega
  have s1 := symRun_sound bN (bsAt 57 6 (by decide)) s hpc trivial
  have r1 : RegsPreserved [.x6, .x10, .x11, .x12, .x29] s (bN.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ b, (bN.res.toState s).getMem b = s.getMem b := SymState.memEq_of_nil rfl s _
  have p1 : (bN.res.toState s).pc = HtS.haP 5 := by simp only [Result.toState_pc, bN.res, E.eval]; decide
  have a29 : (bN.res.toState s).getReg .x29 = 0x2910#64 := by simp only [Result.toState_getReg, RegFile.get, bN.res, E.eval]
  have a10 : (bN.res.toState s).getReg .x10 = BitVec.ofNat 64 4 := rfl
  have a11 : (bN.res.toState s).getReg .x11 = BitVec.ofNat 64 hp := h23
  have a12 : (bN.res.toState s).getReg .x12 = BitVec.ofNat 64 j := h18
  have a6 : (bN.res.toState s).getReg .x6 = BitVec.ofNat 64 (mnodeA 0) := rfl
  generalize bN.res.toState s = u at *
  have hmer : ∀ x ∈ (openPair p (route (n + 1) j)).1, InMerkle x := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [ho.2.1] at hk
    have := (ho.2.2 k hk).2
    rwa [List.getD_eq_getElem _ _ (by rw [ho.2.1]; exact hk)] at this
  have hv0 : u.getMem (BitVec.ofNat 64 (hp + 32 * j + 24)) = BitVec.ofNat 64 (openPair p (route (n + 1) j)).2 := by
    rw [m1, ← ho.1, bv_ofNat_add, Nat.add_assoc]
  have hsib : ∀ i < n + 1, NodeAt u (BitVec.ofNat 64 (hp + 32 * (j / 2 ^ i ^^^ 1))) ((openPair p (route (n + 1) j)).1.getD i 0) := fun i hi => by
    have := (ho.2.2 i hi).1
    rw [bv_ofNat_add] at this
    exact NodeAt.same m1 this
  obtain ⟨v, s2, p2, nd, wn, _, r2, m2⟩ := HtS.pathRaw_run (l := 4) (H := hp) (D := mnodeA 0) (e := j) (N := n + 1)
    (o := (openPair p (route (n + 1) j)).1) (v := BitVec.ofNat 64 (openPair p (route (n + 1) j)).2)
    (by decide) h8 h5 (by omega) (by unfold mnodeA; omega) (by unfold mnodeA; omega) (by omega) (by unfold mnodeA; omega)
    (by omega) hj hmer ho.2.1 p1 a10 a11 a12 a6 hv0 hsib
  rw [a29, show (0x2910#64 : Word) &&& ~~~1#64 = 0x2910#64 from rfl] at p2
  have hME : mnodeA 0 + 32 * (n + 1) = mnodeA (n + 1) := by unfold mnodeA; ring
  have hN4 : 0x1a20 + 8 * 4 = 0x1a40 := rfl
  rw [hN4, hME] at m2
  rw [hN4] at wn
  have v23 : v.getReg .x23 = BitVec.ofNat 64 hp := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h23)
  have v2 : v.getReg .x2 = BitVec.ofNat 64 q := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h2)
  have top : ∀ k z, k < 128 → NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z → NodeAt v (BitVec.ofNat 64 (hp + 32 * k)) z := fun k z hk h => by
    rw [bv_ofNat_add] at h
    exact node_frame m2 (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold mnodeA; omega) (NodeAt.same m1 h)
  have t1 := top 2 _ (by decide) (vt_node h.left)
  have t2 := top 3 _ (by decide) (vt_node h.right)
  have i1 : InMerkle p.1.val ∧ InMerkle p.2.val := by
    have := h.fit
    cases t with
    | tip _ => exact this.elim
    | join _ _ _ _ => exact ⟨fit_val this.1, fit_val this.2⟩
  have o3 : bE.res.obligs v := by
    simp only [Result.obligs, bE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have w : ∀ j, j % 8 = 0 → j ≤ 104 → accessValid (v.getReg .x23 + BitVec.ofNat 64 j) 8 = true := fun j a b => by
      rw [v23, bv_ofNat_add]; refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES) <;> omega
    exact ⟨w 104 rfl (by decide), w 96 rfl (by decide), w 72 rfl (by decide), w 64 rfl (by decide)⟩
  have e : ∀ j, v.getMem (v.getReg .x23 + BitVec.ofNat 64 j) = v.getMem (BitVec.ofNat 64 (hp + j)) := fun j => by rw [v23, bv_ofNat_add]
  have b1 := t1.2.1
  have b2 := t2.2.1
  rw [bv_ofNat_add _ 8] at b1 b2
  refine ⟨_, (s1.trans s2).trans (symRun_sound bE (bsAt 63 8 (by decide)) v p2 o3), rfl, (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80),
    (SymState.regsPreserved (clob := [.x5, .x10, .x11, .x12, .x13, .x14, .x15]) rfl v _ .x16 (by decide)).trans ((r2 .x16 (by decide)).trans ((r1 .x16 (by decide)).trans h16)),
    ⟨(e 64).trans t1.1, (e 72).trans b1, ?_⟩, ⟨(e 96).trans t2.1, (e 104).trans b2, ?_⟩, ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [hiBit_zero i1.1]; rfl
  · rw [hiBit_zero i1.2]; rfl
  · exact (r1.trans r2 (c := .x18 :: callerClob) (by decide) (by decide)).trans (SymState.regsPreserved rfl v _ : RegsPreserved callerClob v _) (fun _ h => h) (by decide)
  · intro b hb; exact (m2 b hb).trans (m1 b)
  · exact wn
  · have hmk : mnodeA 0 + 32 * k = mnodeA k := by unfold mnodeA; ring
    have := nd k hk; rw [hmk] at this
    exact NodeAt.same (fun _ => rfl) this

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
