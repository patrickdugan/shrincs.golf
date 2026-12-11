import ShrincsGolfCandidate.Match.Machine.WotsDpTab

/-! # Lane W: the loops of `build_dp0_only` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Rows `0, ..., k` and the first `n` entries of row `k + 1` are written; the rest is zero. -/
def Filled (tbl w N k n : Nat) (s : MachineState) : Prop := ∀ i ≤ 11, ∀ y < 64 + N,
  s.getMem (BitVec.ofNat 64 (cell tbl i y)) = if 64 ≤ y ∧ (i ≤ k ∨ i = k + 1 ∧ y < 64 + n) then BitVec.ofNat 64 (cntW w i (y - 64)) else 0#64

/-- The running sum before entry `n`. -/
def run (w k n : Nat) : Nat := if n = 0 then 0 else cntW w (k + 1) (n - 1)

theorem run_step {w : Nat} (hw : 0 < w) (k n : Nat) : BitVec.ofNat 64 (run w k n) + BitVec.ofNat 64 (cntW w k n) -
    (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (cntW w (k + 1) n) := by
  have h : run w k n + cntW w k n = cntW w (k + 1) n + if w ≤ n then cntW w k (n - w) else 0 := by
    rcases n with _ | n
    · rw [run, if_pos rfl, if_neg (by omega), cnt_first hw, Nat.zero_add, Nat.add_zero]
    · rw [cnt_step, run, if_neg (by omega)]; rfl
  rw [ofNat_add, h, show (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (if w ≤ n then cntW w k (n - w) else 0) by split_ifs <;> rfl,
    ← ofNat_add, BitVec.add_sub_cancel]

/-- What one entry does to the table. -/
theorem fill_step {tbl w N k n : Nat} (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (hN : N ≤ 448) (hk : k ≤ 10) (hn : n < N) {s t : MachineState}
    (hf : Filled tbl w N k n s) {v : Word} (hv : v = BitVec.ofNat 64 (run w k n) + s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n))) - s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n - w))))
    (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) then v else s.getMem a) :
    v = BitVec.ofNat 64 (run w k (n + 1)) ∧ Filled tbl w N k (n + 1) t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have hv' : v = BitVec.ofNat 64 (cntW w (k + 1) n) := by
    rw [hv, hf k (by omega) _ (by omega), hf k (by omega) _ (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, ← run_step hw0]
    congr 1
    by_cases h : w ≤ n
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, show 64 + n - w - 64 = n - w by omega]
    · rw [if_neg h, if_neg (by omega)]
  refine ⟨hv', fun i hi y hy => ?_, fun a ha => ?_⟩
  · rw [hm]
    by_cases e : i = k + 1 ∧ y = 64 + n
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩, hv', Nat.add_sub_cancel_left]
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hf i hi y hy]
      exact if_congr (by omega) rfl rfl
  · rw [hm, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega

def sumClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x30]

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) {tbl w N k : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
  (hN : N ≤ 448) (hk : k ≤ 10)
include hc h8 ht hw0 hw hN hk

/-- Two entries. -/
theorem pair_run {M : Nat} (hMN : M ≤ N) (n : Nat) (hn : n + 2 ≤ M) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 19)) (hf : Filled tbl w N k n s)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (run w k n)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w))) (h10 : s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M))) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = (if n + 2 < M then b + BitVec.ofNat 64 (4 * 19) else b + BitVec.ofNat 64 (4 * 33)) ∧ Filled tbl w N k (n + 2) t ∧
      t.getReg .x7 = BitVec.ofNat 64 (run w k (n + 2)) ∧ t.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + (n + 2))) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + (n + 2) - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 2))) ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have bP : cell tbl k (64 + n) % 8 = 0 ∧ cell tbl k (64 + n) + 32 ≤ MEMORY_BYTES := by unfold cell MEMORY_BYTES; omega
  have bQ : cell tbl k (64 + n - w) % 8 = 0 ∧ cell tbl k (64 + n - w) + 32 ≤ MEMORY_BYTES := by unfold cell MEMORY_BYTES; omega
  have bR : cell tbl (k + 1) (64 + n) % 8 = 0 ∧ cell tbl (k + 1) (64 + n) + 32 ≤ MEMORY_BYTES := by unfold cell MEMORY_BYTES; omega
  have aP : ∀ j, cell tbl k (64 + n) + 8 * j = cell tbl k (64 + (n + j)) := fun j => by unfold cell; omega
  have aQ : ∀ j, cell tbl k (64 + n - w) + 8 * j = cell tbl k (64 + (n + j) - w) := fun j => by unfold cell; omega
  have aR : ∀ j, cell tbl (k + 1) (64 + n) + 8 * j = cell tbl (k + 1) (64 + (n + j)) := fun j => by unfold cell; omega
  obtain ⟨t0, s0, p0, v0, r0, m0⟩ := elem0 hc s hpc h28 h30 h10 bP bQ bR
  rw [aR 0] at m0
  obtain ⟨e0, f0, o0⟩ := fill_step ht hw0 hw hN hk (by omega) hf (by rw [h7, aP 0, aQ 0]; rfl) m0
  obtain ⟨t1, s1, p1, v1, r1, m1⟩ := elem1 hc t0 p0 ((r0 _ (by decide)).trans h28) ((r0 _ (by decide)).trans h30) ((r0 _ (by decide)).trans h10) bP bQ bR
  rw [aR 1] at m1
  obtain ⟨e1, f1, o1⟩ := fill_step ht hw0 hw hN hk (by omega) f0 (by rw [v0, e0, aP 1, aQ 1]) m1
  have id3 : ∀ r ∈ [Reg.x5, .x6, .x7], r ∈ [Reg.x5, .x6, .x7] := fun _ h => h
  have R1 := r0.trans r1 id3 id3
  obtain ⟨t4, s4, p4, w10, w28, w30, r4, m4⟩ := dpS_run hc t1 p1
  rw [R1 .x28 (by decide), h28, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ofNat_add, aP 2] at w28 p4
  rw [R1 .x31 (by decide), h31, ofNat_ult (by unfold cell; omega) (by unfold cell; omega)] at p4
  rw [R1 .x30 (by decide), h30, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ofNat_add, aQ 2] at w30
  rw [R1 .x10 (by decide), h10, show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, ofNat_add, aR 2] at w10
  refine ⟨t4, ((s0.trans s1).trans s4), ?_, fun i hi y hy => (m4 _).trans (f1 i hi y hy), (r4 _ (by decide)).trans (v1.trans e1), w28, w30, w10,
    R1.trans r4 (by decide) (by decide), fun a ha => (m4 a).trans ((o1 a ha).trans (o0 a ha))⟩
  rw [p4]
  exact if_congr (by rw [decide_eq_true_eq]; unfold cell; omega) rfl rfl

/-- One row: `M = n + 2 (c + 1)` entries. -/
theorem sum_run {M : Nat} (hMN : M ≤ N) : ∀ (c n : Nat) (s : MachineState), n + 2 * (c + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 19) → Filled tbl w N k n s →
    s.getReg .x7 = BitVec.ofNat 64 (run w k n) → s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)) →
    s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) → s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) →
    s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M)) →
    ∃ t, Steps image s (14 * (c + 1)) (14 * (c + 1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 33) ∧ Filled tbl w N k M t ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  intro c
  induction c with
  | zero =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, -, -, -, -, r1, m1⟩ := pair_run hc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_neg (by omega)] at p1
    exact ⟨t, s1, p1, (show n + 2 = M by omega) ▸ f1, r1, m1⟩
  | succ c ih =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, g7, g28, g30, g10, r1, m1⟩ := pair_run hc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_pos (by omega)] at p1
    obtain ⟨u, s2, p2, f2, r2, m2⟩ := ih (n + 2) t (by omega) p1 f1 g7 g28 g30 g10 ((r1 _ (by decide)).trans h31)
    exact ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, f2, r1.trans r2 (fun _ h => h) (fun _ h => h), m1.trans m2⟩
end

/-- Cycles of the rows `k + 1, ..., k + c`. -/
def rowsCost (w V : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, k => 19 + 7 * rowN w V k + rowsCost w V c (k + 1)

/-- The row loop. -/
theorem rows_run {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) {tbl w V : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w)
    (hw : w ≤ 54) (hV : V ≤ 445) : ∀ (c k : Nat) (s : MachineState), k + c = 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (V / 2 * 2 + 2) k 0 s →
    s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
    ∃ t n cyc, n ≤ rowsCost w V (c + 1) k ∧ cyc ≤ rowsCost w V (c + 1) k ∧ Steps image s n cyc t ∧ t.pc = b + BitVec.ofNat 64 (4 * 36) ∧
      Filled tbl w (V / 2 * 2 + 2) 11 0 t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t ∧
      t.getReg .x11 = BitVec.ofNat 64 11 := by
  have row : ∀ (k : Nat) (s : MachineState), k ≤ 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (V / 2 * 2 + 2) k 0 s →
      s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
      ∃ t n cyc, n ≤ 19 + 7 * rowN w V k ∧ cyc ≤ 19 + 7 * rowN w V k ∧ Steps image s n cyc t ∧
        t.pc = (if k < 10 then b + BitVec.ofNat 64 (4 * 6) else b + BitVec.ofNat 64 (4 * 36)) ∧ Filled tbl w (V / 2 * 2 + 2) (k + 1) 0 t ∧
        t.getReg .x16 = BitVec.ofNat 64 (k + 1 + 1) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t1, n1, c1, hn1, hc1, s1, p1, a28, a30, a10, a7, a29, a31, r1, m1⟩ := dpHead hc s hpc ht hw hV hk h13 h14 h15 h16 h17
    have hle : rowN w V k ≤ V / 2 * 2 + 2 := by unfold rowN; omega
    obtain ⟨t2, s2, p2, f2, r2, m2⟩ := sum_run hc h8 ht hw0 hw (N := V / 2 * 2 + 2) (by omega) hk hle (min ((k + 1) * (w - 1)) V / 2) 0 t1 (by unfold rowN; omega) p1
      (fun i hi y hy => (m1 _).trans (hf i hi y hy)) a7 a28 a30 a10 a31
    obtain ⟨t3, s3, p3, b17, b16, r3, m3⟩ := dpK_run hc t2 p2
    rw [r2 .x16 (by decide), r1 .x16 (by decide), h16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add] at b16 p3
    rw [r2 .x11 (by decide), r1 .x11 (by decide), h11, ofNat_ult (by omega) (by omega)] at p3
    refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, ?_, fun i hi y hy => ?_, b16, b17.trans ((r2 _ (by decide)).trans a29),
      (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun a ha => (m3 a).trans ((m2 a ha).trans (m1 a))⟩
    · unfold rowN; omega
    · unfold rowN; omega
    · rw [p3]
      exact if_congr (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) rfl rfl
    · rw [m3, f2 i hi y hy]
      by_cases e : i = k + 1 ∧ 64 + rowN w V k ≤ y
      · -- beyond the largest sum
        obtain ⟨rfl, hy'⟩ := e
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, cnt_zero w (k + 1) _ (by unfold rowN at hy'; omega)]
      · exact if_congr (by omega) rfl rfl
  intro c
  induction c with
  | zero =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, -, -, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    obtain rfl : k = 10 := by omega
    exact ⟨t, n, cyc, hn, hcyc, s1, p1, f1, r1.mono (by decide), m1, (r1 _ (by decide)).trans h11⟩
  | succ c ih =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, g16, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    rw [if_pos (by omega)] at p1
    obtain ⟨u, n', cyc', hn', hcyc', s2, p2, f2, r2, m2, x2⟩ := ih (k + 1) t (by omega) p1 f1 ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13)
      ((r1 _ (by decide)).trans h14) ((r1 _ (by decide)).trans h15) g16 g17
    refine ⟨u, _, _, ?_, ?_, s1.trans s2, p2, f2, r1.trans r2 (by decide) (fun _ h => h), m1.trans m2, x2⟩ <;> rw [rowsCost] <;> omega

theorem build_run {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l))
    (D : Nat) (hD : rowsCost (htW l) (htV l) 11 0 + 50 ≤ D) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 := by
  obtain ⟨fw0, fw, fV, f8, fb⟩ : 0 < htW l ∧ htW l ≤ 54 ∧ htV l ≤ 445 ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 := by
    interval_cases l <;> decide
  generalize dpA l = tbl at *
  generalize htW l = w at *
  generalize htV l = V at *
  obtain ⟨t1, s1, p1, a14, a15, a16, a17, r1, a11, a13, m1⟩ := dpI_run hc s hpc f8 fb fw0 fw ha0 ha2
  have f1 : Filled tbl w (V / 2 * 2 + 2) 0 0 t1 := fun i hi y hy => by
    have hz' := hz (BitVec.ofNat 64 (cell tbl i y))
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hz'
    rw [m1]
    by_cases e : i = 0 ∧ y = 64
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]; rfl
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hz' (by unfold cell; omega) (by unfold cell; omega)]
      by_cases e' : 64 ≤ y ∧ (i ≤ 0 ∨ i = 0 + 1 ∧ y < 64 + 0)
      · obtain rfl : i = 0 := by omega
        rw [if_pos e', cntW, if_neg (by omega)]; rfl
      · rw [if_neg e']; rfl
  obtain ⟨t2, n, cyc, hn, hcyc, s2, p2, f2, r2, m2, x2⟩ := rows_run hc f8 fb fw0 fw fV 10 0 t1 (by omega) p1 f1 (a11.trans ha1) (a13.trans ha3) a14 a15 a16 a17
  simp only [Nat.reduceAdd] at hn hcyc
  have s3 := Steps.of_ret hc 36 rfl t2 p2
  have R := r1.trans r2 (fun _ h => h) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (R r hr), fun a ha => (m2 a ha).trans ?_⟩, fun k hk x hx => ?_, MachineState.getReg_setPC.trans x2⟩
  · omega
  · omega
  · change t2.getReg .x1 &&& ~~~1#64 = _
    rw [R .x1 (by decide)]
  · rw [m1, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega
  · have h := f2 k hk (64 + x) (by omega)
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at h
    rw [← h]
    exact congrArg t2.getMem (congrArg (BitVec.ofNat 64) (by unfold cell; omega))

end ShrincsGolfCandidate.S2769.Machine.WDp
