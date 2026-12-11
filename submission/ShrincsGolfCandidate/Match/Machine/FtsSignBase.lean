import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.S2795.RedCircuitFts

/-! # `bgs_sign`: frames, costs, the blocks before the owner loop

The `FtsSign*.lean` files are those of `S2795/Machine`; the tree over the owner roots is now a call of `ms_search`.  -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Frames -/

theorem getMem_frame {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {n : Nat} (hn : n < 2 ^ 64)
    (hd : ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) :=
  h _ (by rw [bv_ofNat_toNat_of_lt hn]; exact hd)

theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {nd : Node} (h : MemEqOutside rs s t) {n : Nat} (hn : n + 16 < 2 ^ 64)
    (hd : ∀ r ∈ rs, n + 16 < r.1 ∨ r.2 ≤ n) (hs : NodeAt s (BitVec.ofNat 64 n) nd) : NodeAt t (BitVec.ofNat 64 n) nd := by
  have e : ∀ k, BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := fun k => bv_ofNat_add n k
  have q : ∀ k ≤ 16, t.getMem (BitVec.ofNat 64 (n + k)) = s.getMem (BitVec.ofNat 64 (n + k)) := fun k hk =>
    getMem_frame h (by omega) fun r hr => by have := hd r hr; omega
  refine ⟨(q 0 (by omega)).trans hs.1, ?_, ?_⟩
  · have := hs.2.1; rw [e 8] at this ⊢; exact (q 8 (by omega)).trans this
  · have := hs.2.2; rw [e 16] at this ⊢; exact (q 16 (by omega)).trans this

theorem frame_of_eq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside [] s t := fun a _ => h a

theorem frame_sub {r₁ r₂ : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r₁ s t)
    (hs : ∀ n : Nat, (∀ r ∈ r₂, n < r.1 ∨ r.2 ≤ n) → ∀ r ∈ r₁, n < r.1 ∨ r.2 ≤ n) : MemEqOutside r₂ s t := fun a ha => h a (hs _ ha)

theorem cost_add {a b : ExecCost} {K₁ K₂ B₁ B₂ : Nat} (h₁ : Cost a K₁ B₁) (h₂ : Cost b K₂ B₂) : Cost (a.add b) (K₁ + K₂) (B₁ + B₂) := by
  simp only [Cost, ExecCost.add, Nat.mul_add] at *; omega
theorem cost_steps {k y K : Nat} (h : y ≤ K) : Cost ⟨k, y, 0, 0⟩ K 0 := by simp only [Cost]; omega
theorem cost_mono {c : ExecCost} {K₁ K₂ B₁ B₂ : Nat} (h : Cost c K₁ B₁) (hK : K₁ ≤ K₂) (hB : B₁ ≤ B₂) : Cost c K₂ B₂ := by
  simp only [Cost] at *; omega

/-! ### Constants of the rounds -/

/-- 1 in the round that also writes the guard slot. -/
def gSlot (r : Nat) : Nat := if r = 14 then 1 else 0
/-- Edge slots of the first `n` rounds. -/
def eEnd : Nat → Nat
  | 0 => 0
  | r + 1 => ftsEdgeOff r + roundL r
theorem eEnd_eq : ∀ r < 15, eEnd r = ftsEdgeOff r := by decide
theorem eEnd_le : ∀ r < 16, eEnd r ≤ 46 := by decide
theorem eEnd_succ (r : Nat) (h : r < 15) : eEnd (r + 1) = eEnd r + roundL r := by rw [eEnd_eq r h]; rfl

theorem uLog_mem (p : HTPos) : p.uLog = 4 ∨ p.uLog = 5 ∨ p.uLog = 6 := by have := BudU.sh_lt p; unfold HTPos.uLog; omega

/-- At most this many owners in round `r`. -/
def nCap (r : Nat) : Nat := if r = 0 then 64 else 512
theorem nOwners_cap (p : HTPos) (r : Nat) : nOwners p.U r ≤ nCap r ∧ 0 < nOwners p.U r := by
  unfold nOwners nCap HTPos.U
  rcases uLog_mem p with h | h | h <;> rw [h] <;> split_ifs <;> decide

theorem owner_lt (gd : GoodDigest) {r : Nat} (_hr : r < 15) : gd.owner r < nOwners gd.pos.U r := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  obtain ⟨h0, h1, h2⟩ := CodeW.Mean.owner_lt hU gd.ch
  unfold GoodDigest.owner nOwners
  rcases r with _ | _ | r
  · simpa using h0
  · rw [if_neg (by omega), if_pos rfl]; exact lt_min h1 (h2 1)
  · rw [if_neg (by omega), if_neg (by omega)]; exact h2 _

/-! ### Blocks -/

theorem bsAt (i n : Nat) (h : i + n ≤ CODE_bgs_sign.length) :
    CodeAt signImage (SG_PC_bgs_sign + BitVec.ofNat 64 (4 * i)) ((CODE_bgs_sign.drop i).take n) := CodeAt.sub codeAt_SG_bgs_sign i n h

shrincs_block bR := symRun {} ((CODE_bgs_sign.drop 5).take 8) 0x2828#64 40
shrincs_block bN1 := symRun {} ((CODE_bgs_sign.drop 13).take 4) 0x2848#64 40
shrincs_block bN2 := symRun {} ((CODE_bgs_sign.drop 17).take 4) 0x2858#64 40
shrincs_block bN3 := symRun {} ((CODE_bgs_sign.drop 21).take 3) 0x2868#64 40
shrincs_block bN4 := symRun {} ((CODE_bgs_sign.drop 24).take 1) 0x2874#64 40
shrincs_block bN6 := symRun {} ((CODE_bgs_sign.drop 25).take 1) 0x2878#64 40

theorem valid8 {n : Nat} (h8 : n % 8 = 0) (h : n + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_align8 h8 h

theorem runR (s : MachineState) (hpc : s.pc = 0x2828#64) (hgp : s.getReg .x3 = 0x1000#64) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = SG_PC_unrank_cw ∧ t.getReg .x1 = 0x2848#64 ∧ t.getReg .x10 = BitVec.ofNat 64 r ∧
      t.getReg .x11 = s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x12 = ADDR_BGS_DIGS ∧
      t.getReg .x18 = s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x19 = s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 r <<< 3 = BitVec.ofNat 64 (8 * r) := by rw [bv_shl_ofNat_eq r 3 (by decide) (by omega)]; exact congrArg _ (Nat.mul_comm _ _)
  have hb : bR.res.obligs s := by
    simp only [Result.obligs, bR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h22, hgp]
    change accessValid (0x1000#64 + BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧ accessValid (0x1000#64 + BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧
      accessValid (0x1000#64 + BitVec.ofNat 64 r <<< 3 + _) 8 = true
    rw [e]; simp only [bv_ofNat_add]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega
  refine ⟨_, symRun_sound bR (bsAt 5 8 (by decide)) s hpc hb, rfl, rfl, h22, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩
  · change s.getMem (s.getReg .x3 + s.getReg .x22 <<< 3 + 0x500#64) = _
    rw [hgp, h22, e, bv_ofNat_add, bv_ofNat_add, show ADDR_BGS_RK = BitVec.ofNat 64 0x1500 from rfl, bv_ofNat_add]; congr 2; omega
  · change s.getReg .x3 + 0x240#64 = _; rw [hgp]; rfl
  · change s.getMem (s.getReg .x3 + s.getReg .x22 <<< 3 + 0x480#64) = _
    rw [hgp, h22, e, bv_ofNat_add, bv_ofNat_add, show ADDR_OWNERS = BitVec.ofNat 64 0x1480 from rfl, bv_ofNat_add]; congr 2; omega
  · change s.getMem (s.getReg .x3 + s.getReg .x22 <<< 3 + 0x400#64) = _
    rw [hgp, h22, e, bv_ofNat_add, bv_ofNat_add, show ADDR_LEAVES = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add]; congr 2; omega

/-- The number of owners: `s5 = nOwners U r`, `s7 = log2` of the bytes per owner, `s4 = 0`. -/
theorem runN (s : MachineState) (hpc : s.pc = 0x2848#64) (p : HTPos) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hu : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 p.uLog) (h12 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t k, k ≤ 15 ∧ Steps signImage s k k t ∧ t.pc = 0x287c#64 ∧ t.getReg .x20 = 0#64 ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ RegsPreserved [.x5, .x20, .x21, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have tr : ∀ {a b c : MachineState}, RegsPreserved [.x5, .x20, .x21, .x23] a b → RegsPreserved [.x5, .x20, .x21, .x23] b c →
    RegsPreserved [.x5, .x20, .x21, .x23] a c := fun h1 h2 => h1.trans h2 (fun _ h => h) (fun _ h => h)
  -- the last instruction, from 0x28d8
  have fin : ∀ (u : MachineState) (k : Nat), k ≤ 14 → Steps signImage s k k u → u.pc = 0x2878#64 → u.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) →
      u.getReg .x23 = BitVec.ofNat 64 6 → RegsPreserved [.x5, .x20, .x21, .x23] s u → (∀ a, u.getMem a = s.getMem a) →
      ∃ t k, k ≤ 15 ∧ Steps signImage s k k t ∧ t.pc = 0x287c#64 ∧ t.getReg .x20 = 0#64 ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ RegsPreserved [.x5, .x20, .x21, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a :=
    fun u k hk hs hp h1 h2 hr hm => ⟨_, k + 1, by omega, hs.trans (symRun_sound bN6 (bsAt 25 1 (by decide)) u hp trivial), rfl, rfl, h1, h2,
      tr hr (SymState.regsPreserved rfl u _), hm⟩
  have s1 := symRun_sound bN1 (bsAt 13 4 (by decide)) s hpc trivial
  have r1 : RegsPreserved [.x5, .x20, .x21, .x23] s (bN1.res.toState s) := SymState.regsPreserved rfl s _
  by_cases c : 1 < r
  · refine fin _ 4 (by decide) s1 ?_ ?_ ?_ r1 fun a => rfl
    · change (if (1#64).ult (s.getReg .x22) then 0x2878#64 else 0x2858#64) = _
      rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_pos (decide_eq_true (by exact c))]
    · rw [nOwners, if_neg (by omega), if_neg (by omega)]; rfl
    · rfl
  have p1 : (bN1.res.toState s).pc = 0x2858#64 := by
    change (if (1#64).ult (s.getReg .x22) then 0x2878#64 else 0x2858#64) = _
    rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_neg (by rw [decide_eq_true_eq]; exact c)]
  have m1 : ∀ a, (bN1.res.toState s).getMem a = s.getMem a := fun a => rfl
  have q1 : (bN1.res.toState s).getReg .x22 = BitVec.ofNat 64 r := h22
  have w1 : (bN1.res.toState s).getReg .x23 = 6#64 := rfl
  have q12 : (bN1.res.toState s).getReg .x12 = ADDR_BGS_DIGS := h12
  generalize bN1.res.toState s = t1 at *
  have s2 := symRun_sound bN2 (bsAt 17 4 (by decide)) t1 p1 (by
    simp only [Result.obligs, bN2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q12]; decide)
  have r2 : RegsPreserved [.x5, .x20, .x21, .x23] t1 (bN2.res.toState t1) := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, (bN2.res.toState t1).getMem a = t1.getMem a := fun a => rfl
  have w2 : (bN2.res.toState t1).getReg .x23 = 6#64 := w1
  have v2 : (bN2.res.toState t1).getReg .x21 = BitVec.ofNat 64 p.U := by
    have e12 : t1.getReg .x12 + 18446744073709551320#64 = 0x1118#64 := by rw [q12]; rfl
    change 1#64 <<< ((t1.getMem (t1.getReg .x12 + 18446744073709551320#64)).toNat % 64) = _
    rw [e12, m1, show s.getMem 0x1118#64 = _ from hu, HTPos.U]
    rcases uLog_mem p with h | h | h <;> rw [h] <;> rfl
  have p2 : (bN2.res.toState t1).pc = if r = 0 then 0x2878#64 else 0x2868#64 := by
    change (if t1.getReg .x22 == 0#64 then 0x2878#64 else 0x2868#64) = _
    rw [q1]; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
  generalize bN2.res.toState t1 = t2 at *
  have s12 := s1.trans s2
  have r12 := tr r1 r2
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact fin t2 _ (by decide) s12 p2 v2 w2 r12 fun a => (m2 a).trans (m1 a)
  have s3 := symRun_sound bN3 (bsAt 21 3 (by decide)) t2 p2 trivial
  have r3 : RegsPreserved [.x5, .x20, .x21, .x23] t2 (bN3.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, (bN3.res.toState t2).getMem a = t2.getMem a := fun a => rfl
  have w3 : (bN3.res.toState t2).getReg .x23 = 6#64 := w2
  have v3 : (bN3.res.toState t2).getReg .x21 = BitVec.ofNat 64 p.U <<< 4 := by rw [← v2]; rfl
  have p3 : (bN3.res.toState t2).pc = if (BitVec.ofNat 64 p.U <<< 4 &&& 256#64) != 0#64 then 0x2878#64 else 0x2874#64 := by rw [← v2]; rfl
  generalize bN3.res.toState t2 = t3 at *
  have s13 := s12.trans s3
  have r13 := tr r12 r3
  have m13 : ∀ a, t3.getMem a = s.getMem a := fun a => ((m3 a).trans (m2 a)).trans (m1 a)
  by_cases c4 : p.uLog = 4
  · rw [HTPos.U, c4] at p3 v3
    refine fin t3 _ (by decide) s13 p3 (v3.trans ?_) w3 r13 m13
    rw [HTPos.U, c4]; rfl
  · have p3' : t3.pc = 0x2874#64 := by rw [p3, HTPos.U]; rcases uLog_mem p with h | h | h <;> [exact absurd h c4; skip; skip] <;> rw [h] <;> rfl
    refine fin _ _ (by decide) (s13.trans (symRun_sound bN4 (bsAt 24 1 (by decide)) t3 p3' trivial)) rfl ?_ w3 (tr r13 (SymState.regsPreserved rfl t3 _)) m13
    rw [HTPos.U]; rcases uLog_mem p with h | h | h <;> [exact absurd h c4; skip; skip] <;> rw [h] <;> rfl

/-- From the head of a round to the owner loop. -/
theorem roundPre (s : MachineState) (hpc : s.pc = 0x2828#64) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (gd : GoodDigest) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hro : RodataAt s) (hgd : DigestInMem s gd) :
    ∃ t k y, k ≤ 330 ∧ y ≤ 330 ∧ Steps signImage s k y t ∧ t.pc = 0x287c#64 ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
      t.getReg .x19 = BitVec.ofNat 64 (gd.ch.leaf r) ∧ t.getReg .x20 = 0#64 ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ FDigs t r (gd.ch.digits r) ∧
      RegsPreserved (callerClob ++ [.x18, .x19, .x20, .x21, .x23]) s t ∧ MemEqOutside [(0x1240, 0x1260)] s t := by
  obtain ⟨t1, s1, p1, a1, a10, a11, a12, a18, a19, r1, m1⟩ := runR s hpc hgp r hr h22
  have hro1 : RodataAt t1 := fun i hi => (m1 _).trans (hro i hi)
  have hpl := CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt
  obtain ⟨t2, k, y, hk, hy, s2, ⟨p2, r2, m2⟩, hf, b12⟩ := unrankCw_spec12 codeAt_SG_unrank_cw t1 p1 ((r1 .x4 (by decide)).trans htp) r (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) hr hpl.1 hro1 a10
    (a11.trans (hgd.words ⟨r, hr⟩)) a12
  have e2 : t2.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog :=
    (getMem_frame m2 (n := 0x1118) (by decide) (by decide)).trans ((m1 _).trans hgd.uLog)
  obtain ⟨t3, k3, hk3, s3, p3, a20, a21, a23, r3, m3⟩ := runN t2 (by rw [p2, a1]; rfl) gd.pos r hr
    ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans h22)) e2 b12
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3, ?_, ?_, a20, a21, a23, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [r3 _ (by decide), r2 _ (by decide), a18]; exact hgd.owners r hr
  · rw [r3 _ (by decide), r2 _ (by decide), a19]; exact hgd.leaves r hr
  · intro d hd; rw [m3, CodeW.Choice.digits, dif_pos hr, hpl.2]; exact hf d hd
  · exact (r1.trans r2 (c := callerClob ++ [.x18, .x19, .x20, .x21, .x23]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  · intro a ha; rw [m3, m2 a ha, m1]

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
