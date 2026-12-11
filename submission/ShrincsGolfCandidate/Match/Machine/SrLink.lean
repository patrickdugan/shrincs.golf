import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

/-! # Tree search, part 2: `ms_link` and `ms_read` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

/-! ### A bucket with one more entry, without the machine -/

/-- A field that was 0 gets the value `v`. -/
theorem or_fld {w : Word} {f v : Nat} (hf : f = 32 ∨ f = 48) (hv : v < 2 ^ 16) (h : w.toNat / 2 ^ f % 2 ^ 16 = 0) : (w ||| BitVec.ofNat 64 v <<< f).toNat = w.toNat + 2 ^ f * v := by
  have e : (BitVec.ofNat 64 v <<< f : Word).toNat = 2 ^ f * v := by
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt]
    rcases hf with rfl | rfl <;> omega
  have a0 : w &&& BitVec.ofNat 64 v <<< f = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (0#64 : Word).toNat = 0 from rfl, Nat.zero_testBit, Nat.testBit_two_pow_mul]
    by_cases c : f ≤ i
    · by_cases c' : i - f < 16
      · have := congrArg (fun n => n.testBit (i - f)) h
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit, c', decide_true, Bool.true_and] at this
        rw [show i = i - f + f by omega, this, Bool.false_and]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i - f))), Bool.and_false, Bool.and_false]
    · simp [c]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ a0, BitVec.toNat_add, e, Nat.mod_eq_of_lt]
  have := w.isLt
  rcases hf with rfl | rfl <;> omega

theorem hd1_lt {l : List Nat} {n : Nat} (h : ∀ k ∈ l, k < n) : hd1 l ≤ n := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons k l => exact h k List.mem_cons_self

theorem chain_snoc {f : Nat} {s t : MachineState} {eb j : Nat} : ∀ {l : List Nat}, l.Nodup → Chain f s eb l → fld f t eb j = 0 → (∀ k ∈ l, fld f t eb k = if l.getLast? = some k then j + 1 else fld f s eb k) →
    Chain f t eb (l ++ [j])
  | [], _, _, h0, _ => ⟨h0, trivial⟩
  | [k], _, _, h0, h => ⟨by rw [h k List.mem_cons_self]; simp [hd1], h0, trivial⟩
  | k :: k' :: l, hn, hc, h0, h => by
      have hn' := List.nodup_cons.mp hn
      have hl : (k :: k' :: l).getLast? = (k' :: l).getLast? := List.getLast?_cons_cons
      refine ⟨?_, chain_snoc hn'.2 hc.2 h0 fun z hz => by rw [h z (List.mem_cons_of_mem _ hz), hl]⟩
      rw [h k List.mem_cons_self, hl, if_neg (fun e => hn'.1 (List.mem_of_getLast? e))]
      exact hc.1

theorem inB_snoc {bt x j : Nat} {es : List PEnt} {L : List Nat} : inB bt es (L ++ [j]) x = if (es.getD j default).v.toNat % 2 ^ bt = x then inB bt es L x ++ [j] else inB bt es L x := by
  unfold inB
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases c : (es.getD j default).v.toNat % 2 ^ bt = x
  · rw [if_pos c, if_pos (by simpa using c)]
  · rw [if_neg c, if_neg (by simpa using c), List.append_nil]

/-- What `ms_link` does to the memory: the bucket word `x`, and the field of the last entry of its list `l`. -/
structure Lnk (f B eb bt n j x : Nat) (l : List Nat) (s t : MachineState) : Prop where
  bw : t.getMem (BitVec.ofNat 64 (B + 8 * x)) = BitVec.ofNat 64 (hd1 (l ++ [j]) + 2 ^ 32 * (j + 1))
  bo : ∀ y < 2 ^ bt, y ≠ x → t.getMem (BitVec.ofNat 64 (B + 8 * y)) = s.getMem (BitVec.ofNat 64 (B + 8 * y))
  v0 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k))
  v1 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k + 8))
  v2 : ∀ k < n, lw t eb k = lw s eb k + if l.getLast? = some k then 2 ^ f * (j + 1) else 0

theorem Lnk.spec {f B eb bt j : Nat} {es : List PEnt} {L : List Nat} {s t : MachineState} (h : Lnk f B eb bt es.length j ((es.getD j default).v.toNat % 2 ^ bt) (inB bt es L ((es.getD j default).v.toNat % 2 ^ bt)) s t)
    (hf : f = 32 ∨ f = 48) (hE : EntsAt s eb es) (h16 : es.length < 2 ^ 16) (hj : j < es.length) (hL : ∀ k ∈ L, k < es.length) (hn : L.Nodup) (hjL : j ∉ L) (h0 : fld f s eb j = 0)
    (hB : Bkts f s B eb bt es L) :
    EntsAt t eb es ∧ Bkts f t B eb bt es (L ++ [j]) ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t eb es.length) ∧ ∀ k < es.length, k ∉ L → fld f t eb k = fld f s eb k := by
  generalize hx : (es.getD j default).v.toNat % 2 ^ bt = x at *
  have hx2 : x < 2 ^ bt := by rw [← hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have inL : ∀ {y k}, k ∈ inB bt es L y → k ∈ L := fun hk => (List.mem_filter.mp hk).1
  obtain ⟨-, hC⟩ := hB x hx2
  -- the last entry of the list had 0 in the field
  have last0 : ∀ {l : List Nat} {k}, Chain f s eb l → l.getLast? = some k → fld f s eb k = 0 := by
    intro l
    induction l with
    | nil => intro k _ h; simp at h
    | cons a l ih =>
      intro k hc hk
      cases l with
      | nil => simp at hk; rw [← hk]; exact hc.1
      | cons a' l => rw [List.getLast?_cons_cons] at hk; exact ih hc.2 hk
  have lt64 : ∀ k, lw s eb k < 2 ^ 64 := fun k => (s.getMem _).isLt
  have key : ∀ k < es.length, lw t eb k % 2 ^ 32 = lw s eb k % 2 ^ 32 ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → fld g t eb k = fld g s eb k) ∧
      fld f t eb k = if (inB bt es L x).getLast? = some k then j + 1 else fld f s eb k := by
    intro k hk
    have e := h.v2 k hk
    by_cases c : (inB bt es L x).getLast? = some k
    · rw [if_pos c] at e ⊢
      have z := last0 hC c
      have l64 := lt64 k
      unfold fld at z ⊢
      rw [e]
      rcases hf with rfl | rfl
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 48 := by omega
                                            omega, by omega⟩
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 32 := by omega
                                            omega, by omega⟩
    · rw [if_neg c, Nat.add_zero] at e
      rw [if_neg c]; unfold fld; rw [e]; exact ⟨rfl, fun _ _ _ => rfl, rfl⟩
  have notlast : ∀ k, k ∉ inB bt es L x → (inB bt es L x).getLast? ≠ some k := fun k hk e => hk (List.mem_of_getLast? e)
  refine ⟨fun k hk => ?_, fun y hy => ?_, fun g hg hne k hk => (key k hk).2.1 g hg hne, fun k hk hkL => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hE k hk
    exact ⟨⟨(h.v0 k hk).trans a1, (h.v1 k hk).trans a2, a3⟩, (key k hk).1.trans a4, a5⟩
  · rw [inB_snoc, hx]
    by_cases c : x = y
    · subst c
      rw [if_pos rfl]
      refine ⟨by rw [h.bw, List.reverse_append]; rfl, chain_snoc (hn.filter _) hC ?_ fun k hk => (key k (hL k (inL hk))).2.2⟩
      rw [(key j hj).2.2, if_neg (notlast j (fun e => hjL (inL e)))]; exact h0
    · rw [if_neg c]
      refine ⟨(h.bo y hy (Ne.symm c)).trans (hB y hy).1, (hB y hy).2.congr fun k hk => ?_⟩
      rw [(key k (hL k (inL hk))).2.2, if_neg (notlast k (fun e => c ?_))]
      have e1 := (List.mem_filter.mp hk).2
      have e2 := (List.mem_filter.mp e).2
      simp only [beq_iff_eq] at e1 e2
      omega
  · rw [(key k hk).2.2, if_neg (notlast k (fun e => hkL (inL e)))]

/-! ### `ms_link` -/

shrincs_block lk1 := symRun {} (CODE_ms_link.take 14) 0x1000#64 14
shrincs_block lk2 := symRun {} ((CODE_ms_link.drop 14).take 1) 0x1000#64 1
shrincs_block lk3 := symRun { noAlias := true } ((CODE_ms_link.drop 16).take 8) 0x1000#64 8

private theorem ok_sw4 {a : Word} (h : Ok a) : a.toNat % 8 = 0 ∧ safeAccessValid (a + 4#64) 4 = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hav := safeAccessValid_accessValid h
  have hsw := safeAccessValid_safeWord h
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at hav
  unfold SafeWord VM_LO VM_HI at hsw
  have ha : (a + 4#64).toNat = a.toNat + 4 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨by omega, safeAccessValid_of_nat _ 4 (by rw [ha]; omega) (by rw [ha]; omega) ?_⟩
  unfold SafeWord VM_LO VM_HI; rw [ha]
  rcases hsw with hsw | hsw
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem replaceWord32_hi {x y z : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    replaceWord32 (BitVec.ofNat 64 (x + 2 ^ 32 * y)) 1 ((BitVec.ofNat 64 z).truncate 32) = BitVec.ofNat 64 (x + 2 ^ 32 * z) := by
  unfold replaceWord32
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.truncate,
    BitVec.toNat_setWidth, Nat.testBit_or, Nat.testBit_and]
  have hm : (~~~((0xFFFFFFFF#64 : Word) <<< (1 * 32))).toNat = 2 ^ 32 - 1 := by decide
  rw [hm, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : z < 2 ^ 32), Nat.mod_eq_of_lt (by omega : z < 2 ^ 64), Nat.one_mul,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : z * 2 ^ 32 < 2 ^ 64),
      Nat.mul_comm z (2 ^ 32), Nat.add_comm x (2 ^ 32 * y), Nat.add_comm x (2 ^ 32 * z),
      Nat.two_pow_add_eq_or_of_lt hx, Nat.two_pow_add_eq_or_of_lt hx,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h32 : i < 32
  · simp [h32, show ¬ i ≥ 32 by omega]
  · have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h32, show i ≥ 32 by omega, hx0]

private theorem replaceWord32_lo {x y z : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    replaceWord32 (BitVec.ofNat 64 (x + 2 ^ 32 * y)) 0 ((BitVec.ofNat 64 z).truncate 32) = BitVec.ofNat 64 (z + 2 ^ 32 * y) := by
  unfold replaceWord32
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.truncate,
    BitVec.toNat_setWidth, Nat.testBit_or, Nat.testBit_and]
  have hm : (~~~((0xFFFFFFFF#64 : Word) <<< (0 * 32))).toNat = (2 ^ 32 - 1) * 2 ^ 32 := by decide
  rw [hm, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : z < 2 ^ 32), Nat.mod_eq_of_lt (by omega : z < 2 ^ 64), Nat.zero_mul,
      Nat.shiftLeft_eq, pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by omega : z < 2 ^ 64),
      Nat.mul_comm (2 ^ 32 - 1) (2 ^ 32), Nat.add_comm x (2 ^ 32 * y), Nat.add_comm z (2 ^ 32 * y),
      Nat.two_pow_add_eq_or_of_lt hx, Nat.two_pow_add_eq_or_of_lt hz,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h32 : i < 32
  · simp [show ¬ i ≥ 32 by omega]
  · have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    have hz0 : z.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases h64 : i < 64
    · simp [show i ≥ 32 by omega, show i - 32 < 32 by omega, hx0, hz0]
    · have hy0 : y.testBit (i - 32) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [show i ≥ 32 by omega, show ¬ i - 32 < 32 by omega, hx0, hz0, hy0]

theorem lo0_toNat (v : Node) : (nodeLo0 v).toNat = v.toNat % 2 ^ 64 := by unfold nodeLo0; rw [BitVec.extractLsb'_toNat]; simp

theorem bucket_no (v : Node) {β : Nat} (h : β ≤ 20) : (nodeLo0 v &&& BitVec.ofNat 64 (2 ^ β - 1)) <<< 3 = BitVec.ofNat 64 (8 * (v.toNat % 2 ^ β)) := by
  have l : 2 ^ β ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) h
  have m := Nat.mod_lt v.toNat (Nat.two_pow_pos β)
  rw [bv_and_mask_eq _ _ (by omega), lo0_toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), bv_shl_ofNat_eq _ 3 (by omega) (by omega), Nat.mul_comm]; rfl

/-- First and last in one word. -/
theorem two_halves {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : BitVec.ofNat 64 x ||| BitVec.ofNat 64 y <<< 32 = BitVec.ofNat 64 (x + 2 ^ 32 * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]; omega
theorem lowHalf {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (BitVec.ofNat 64 (x + 2 ^ 32 * y) <<< 32) >>> 32 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
theorem highHalf {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : BitVec.ofNat 64 (x + 2 ^ 32 * y) >>> 32 = BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega

/-- `ms_link`, from the one table word that it reads. `B`: buckets, with `β` bits. -/
theorem link_core (hc : SrAt image b) (h : TabOK T) {s : MachineState} {i j f B β : Nat} {es : List PEnt} {L : List Nat} (hpc : s.pc = ad b 408) (hi : T.Nd i) (hA : AtN T s i) (hβ : β ≤ 20)
    (w5 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 5)) = T.w i.log2 5) (hB : BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat + s.getReg .x15 = BitVec.ofNat 64 B) (B8 : B % 8 = 0)
    (B0 : srTabLo ≤ B) (B1 : B + 8 * 2 ^ β ≤ srTabHi) (hf : f = 32 ∨ f = 48) (r14 : s.getReg .x14 = BitVec.ofNat 64 f)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 (T.eb i)) (r31 : s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1)) (r10 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hE : EntsAt s (T.eb i) es) (hR : es.length ≤ T.room i) (hj : j < es.length) (hL : ∀ k ∈ L, k < es.length) (hn : L.Nodup) (hjL : j ∉ L) (h0 : fld f s (T.eb i) j = 0)
    (hBk : Bkts f s B (T.eb i) β es L) :
    ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ β)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
      (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
      Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨-, e8, e0, eB⟩ := h.eb i hi
  have h16 := (h.cap i hi).2.2
  have sh := h.sh i hi
  obtain ⟨⟨E0, -, -⟩, -⟩ := hE j hj
  have LS := fun t H => Lnk.spec (t := t) H hf hE (by omega) hj hL hn hjL h0 hBk
  generalize hx : (es.getD j default).v.toNat % 2 ^ β = x at *
  have hx2 : x < 2 ^ β := by rw [← hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨W, hC⟩ := hBk x hx2
  generalize hl : inB β es L x = l at *
  have ll : ∀ k ∈ l, k < es.length := fun k hk => hL k (by rw [← hl] at hk; exact (List.mem_filter.mp hk).1)
  have d1 : hd1 l < 2 ^ 32 := by have := hd1_lt ll; omega
  have d2 : hd1 l.reverse < 2 ^ 32 := by have := hd1_lt (l := l.reverse) (n := es.length) (fun k hk => ll k (List.mem_reverse.mp hk)); omega
  have v5 := rowOk h hi (k := 5) (by omega)
  rw [← ad8 _ (8 * 5), ← hA.2] at v5 w5
  have a1 : s.getReg .x13 + s.getReg .x10 * 24#64 = BitVec.ofNat 64 (T.eb i + 24 * j) := by rw [r13, r10, m24, ad8]
  have a2 : (s.getMem (s.getReg .x13 + s.getReg .x10 * 24#64) &&& s.getReg .x31) <<< 3 = BitVec.ofNat 64 (8 * x) := by rw [a1, E0, r31, bucket_no _ hβ, hx]
  have a3 : s.getReg .x8 <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + (s.getMem (s.getReg .x13 + s.getReg .x10 * 24#64) &&& s.getReg .x31) <<< 3 =
      BitVec.ofNat 64 (B + 8 * x) := by
    rw [a2, show s.getMem (s.getReg .x9 + 40#64) = _ from w5, Nat.mod_eq_of_lt sh, hA.1, hB, ad8]
  obtain ⟨u, hu_st, hu_pc, hu_rg, u10, u30, u6, u29, u7, mu⟩ : ∃ u, SafeSteps image s 14 17 u ∧ u.pc = ad (ad b 408) (if hd1 l + 2 ^ 32 * hd1 l.reverse = 0 then 14 else 16) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x29, .x30] s u ∧
      u.getReg .x10 = BitVec.ofNat 64 (j + 1) ∧ u.getReg .x30 = BitVec.ofNat 64 (8 * x) ∧ u.getReg .x6 = BitVec.ofNat 64 (B + 8 * x) ∧ u.getReg .x29 = 24#64 ∧
      u.getReg .x7 = BitVec.ofNat 64 (hd1 l + 2 ^ 32 * hd1 l.reverse) ∧
      ∀ a, u.getMem a = if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (hd1 l + 2 ^ 32 * (j + 1)) else s.getMem a := by
    have o1 : Ok (s.getReg .x13 + s.getReg .x10 * 24#64) := by rw [a1]; exact ok (by omega) (by omega)
    have o3 : Ok (s.getReg .x8 <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + (s.getMem (s.getReg .x13 + s.getReg .x10 * 24#64) &&& s.getReg .x31) <<< 3) :=
      (congrArg (fun a => safeAccessValid a 8) a3).trans (ok (x := B + 8 * x) (by omega) (by omega))
    obtain ⟨o3_al, o3_sw⟩ := ok_sw4 o3
    refine ⟨_, symRun_safe_reloc lk1 rfl (CodeAt.sub hc.link 0 14 (by decide)) s (codeA hpc hc.link)
      (by simp only [Result.obligsSafe, lk1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨o3_al, o3_sw, o3, v5, o1⟩),
      ?_, SymState.regsPreserved rfl s _, ?_, a2, a3, rfl, ?_, fun a => ?_⟩
    · rw [SymState.toState_pc]; dsimp only [lk1.res, E.eval]
      refine pcF (c := CmpOp.ne.eval _ _) ?_ rfl rfl
      have e7 := (congrArg s.getMem a3).trans W
      refine (cN _ _).trans (not_congr ?_)
      refine (Eq.congr_left e7).trans ⟨fun e => ?_, fun e => by rw [e]⟩
      have := congrArg BitVec.toNat e
      rwa [bv_ofNat_toNat_of_lt (by omega)] at this
    · rw [← ad8 j 1, ← r10]; rfl
    · exact (congrArg s.getMem a3).trans W
    · simp only [SymState.toState_getMem, lk1.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, BitVec.add_zero]
      have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
      change (if a = _ then replaceWord32 (s.getMem _) 1 ((s.getReg .x10 + 1#64).truncate 32) else s.getMem a) = _
      rw [h3, a3, W, r10, ad8, replaceWord32_hi d1 d2 (by omega)]
  have vB : Ok (u.getReg .x6) := by rw [u6]; exact ok (by omega) (by omega)
  -- both ways end in a state with the memory of `Lnk`
  have fin : ∀ w n k p, SafeSteps image s n k w → n ≤ k → k ≤ 29 → w.pc = ad (ad b 408) p → RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s w →
      CODE_ms_link[p]? = some 0x00008067#32 → w.getReg .x30 = BitVec.ofNat 64 (8 * x) →
      Lnk f B (T.eb i) β es.length j x l s w → MemEqOutside [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)] s w → _ := fun w n k p hst hnk hk hpcw hrg hp w30 hk' hO =>
    have S := LS w hk'
    (⟨w.setPC (w.getReg .x1 &&& ~~~1#64), ⟨_, _, by omega, by omega, hst.trans (SafeSteps.of_ret hc.link p hp w hpcw)⟩, w30, S.1.congr (fun _ _ _ => rfl),
      Bkts.congr (s := w) (n := es.length) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun k hk => by
        rcases List.mem_append.mp hk with hk | hk
        · exact hL k hk
        · rw [List.mem_singleton.mp hk]; exact hj) S.2.1, S.2.2.1, S.2.2.2, congrArg (· &&& ~~~1#64) (hrg .x1 (by decide)), hrg, hO⟩ :
      ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * x) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
        (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
        Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)])
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · -- an empty bucket
    rw [if_pos (by rfl)] at hu_pc
    obtain ⟨w, hw, mw⟩ : ∃ w, Stp image (ad b 408) 1 15 [] u w ∧ ∀ a, w.getMem a = if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (j + 1 + 2 ^ 32 * (j + 1)) else s.getMem a := by
      refine ⟨_, ⟨symRun_safe_reloc lk2 rfl (CodeAt.sub hc.link 14 1 (by decide)) u hu_pc (by
          simp only [Result.obligsSafe, lk2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
          exact ⟨ok_align8 vB, ok_to_av4 vB⟩),
        by rw [SymState.toState_pc]; dsimp only [lk2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _⟩, fun a => ?_⟩
      simp only [SymState.toState_getMem, lk2.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, BitVec.add_zero]
      rw [u6, u10]
      by_cases ha : a = BitVec.ofNat 64 (B + 8 * x)
      · subst ha; simp only [if_pos rfl, mu]
        exact replaceWord32_lo (x := 0) (by decide) (by omega) (by omega)
      · simp only [if_neg ha, mu]
    have keep : ∀ a, a ≤ MEMORY_BYTES → a ≠ B + 8 * x → w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by rw [mw, if_neg (ne' ha (by omega) hne)]
    refine fin w 15 18 15 (hu_st.trans hw.run) (by omega) (by omega) hw.pc (hu_rg.trans hw.regs (by decide) (by decide)) rfl ((hw.keep .x30).trans u30)
      ⟨by rw [mw, if_pos rfl]; rfl, fun y hy hne => keep _ (by omega) (by omega), fun k hk => keep _ (by omega) (by omega),
       fun k hk => keep _ (by omega) (by omega), fun k hk => ?_⟩ fun a ha => ?_
    · unfold lw; rw [keep _ (by omega) (by omega)]; simp
    · have a1 := ha _ List.mem_cons_self
      dsimp only at a1
      rw [mw, if_neg]
      rintro rfl; rw [tn (by omega)] at a1; omega
  · -- after the last entry `z`
    rw [List.concat_eq_append] at *
    have hz : z < es.length := ll z (by simp)
    have rz : hd1 (l' ++ [z]).reverse = z + 1 := by rw [List.reverse_append]; rfl
    rw [rz] at hu_pc u7 d2
    rw [if_neg (by omega)] at hu_pc
    have u14 := (hu_rg .x14 (by decide)).trans r14
    have u13 := (hu_rg .x13 (by decide)).trans r13
    have z1 : u.getReg .x7 >>> 32 + 18446744073709551615#64 = BitVec.ofNat 64 z := by rw [u7, highHalf d1 d2, dec1]
    have z2 : u.getReg .x13 + (u.getReg .x7 >>> 32 + 18446744073709551615#64) * u.getReg .x29 = BitVec.ofNat 64 (T.eb i + 24 * z) := by
      rw [z1, u29, m24, u13, ad8]
    have fz : fld f s (T.eb i) z = 0 := by
      have : ∀ m : List Nat, Chain f s (T.eb i) (m ++ [z]) → fld f s (T.eb i) z = 0 := fun m => by
        induction m with
        | nil => exact fun q => q.1
        | cons a m ih => exact fun q => ih q.2
      exact this l' hC
    have wz : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * z) + 16#64) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * z + 16)) := by
      rw [ad8, mu, if_neg (ne' (by omega) (by omega) (by omega))]
    have f64 : (BitVec.ofNat 64 f : Word).toNat % 64 = f := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    obtain ⟨w, hw_st, hw_pc, hw_rg, mw⟩ : ∃ w, SafeSteps image u 8 11 w ∧ w.pc = ad (ad b 408) 24 ∧ RegsPreserved [.x5, .x10, .x28] u w ∧
        ∀ a, w.getMem a = if a = BitVec.ofNat 64 (T.eb i + 24 * z + 16) then s.getMem (BitVec.ofNat 64 (T.eb i + 24 * z + 16)) ||| BitVec.ofNat 64 (j + 1) <<< f
                          else if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (hd1 (l' ++ [z]) + 2 ^ 32 * (j + 1)) else s.getMem a := by
      have vZ := (congrArg (fun a => safeAccessValid (a + 16#64) 8) z2).trans ((congrArg (fun a => safeAccessValid a 8) (ad8 _ 16)).trans (ok (x := T.eb i + 24 * z + 16) (by omega) (by omega)))
      refine ⟨_, symRun_safe_reloc lk3 rfl (CodeAt.sub hc.link 16 8 (by decide)) u hu_pc (by simp only [Result.obligsSafe, lk3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact vZ),
        by rw [SymState.toState_pc]; dsimp only [lk3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _, fun a => ?_⟩
      simp only [SymState.toState_getMem, lk3.res, memEval, Addr.eval, E.eval, BinOp.eval]
      have h32 : (32#64 : Word).toNat % 64 = 32 := rfl
      change (if a = _ + 16#64 then u.getMem (_ + 16#64) ||| u.getReg .x10 <<< ((u.getReg .x14).toNat % 64) else u.getMem a) = _
      rw [h32, z2, wz, ad8, u10, u14, f64, mu]
    have keep : ∀ a, a ≤ MEMORY_BYTES → a ≠ B + 8 * x → a ≠ T.eb i + 24 * z + 16 → w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne hne' => by
      rw [mw, if_neg (ne' ha (by omega) hne'), if_neg (ne' ha (by omega) hne)]
    have hh : hd1 (l' ++ [z] ++ [j]) = hd1 (l' ++ [z]) := by cases l' <;> rfl
    refine fin w 22 28 24 (hu_st.trans hw_st) (by omega) (by omega) hw_pc (hu_rg.trans hw_rg (by decide) (by decide)) rfl ((hw_rg .x30 (by decide)).trans u30)
      ⟨by rw [mw, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl, hh], fun y hy hne => keep _ (by omega) (by omega) (by omega),
       fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => ?_⟩ fun a ha => ?_
    · rw [List.getLast?_append, List.getLast?_singleton, Option.some_or]
      by_cases c : z = k
      · subst c
        rw [if_pos rfl]; unfold lw
        rw [mw, if_pos rfl]
        exact or_fld hf (by omega) fz
      · rw [if_neg (fun e => c (Option.some.inj e))]; unfold lw; rw [keep _ (by omega) (by omega) (by omega)]; rfl
    · have a1 := ha _ List.mem_cons_self
      have a2 := ha (T.eb i, T.eb i + 24 * es.length) (by simp)
      dsimp only at a1 a2
      rw [mw, if_neg, if_neg]
      · rintro rfl; rw [tn (by omega)] at a1; omega
      · rintro rfl; rw [tn (by omega)] at a2; omega

/-- **`ms_link`** with `β` bits. -/
theorem link_specB (hc : SrAt image b) (h : TabOK T) : LinkSpecB image b T := by
  intro s i j f B β es L hpc hE hi hA hβ hf r14 r13 r31 r10 h1 h2 h3 h4 h5 h6 h7 h8
  have hb := (h.bt i hi).1
  have l := Nat.pow_le_pow_right (n := 2) (by omega) hβ
  obtain ⟨l1, l2, l3, l4⟩ := h.lb i hi
  obtain ⟨u1, u2, u3, u4⟩ := h.ub i hi
  rcases hf with ⟨rfl, rfl, r15⟩ | ⟨rfl, rfl, r15⟩
  · exact link_core hc h hpc hi hA (by omega) (rowW h hE hi (by omega)) (by rw [r15, l1]) l2 l3 (by omega) (Or.inl rfl) r14 r13 r31 r10 h1 h2 h3 h4 h5 h6 h7 h8
  · exact link_core hc h hpc hi hA (by omega) (rowW h hE hi (by omega)) (by rw [r15, u1]) u2 u3 (by omega) (Or.inr rfl) r14 r13 r31 r10 h1 h2 h3 h4 h5 h6 h7 h8

/-- **`ms_link`.** -/
theorem link_spec (hc : SrAt image b) (h : TabOK T) : LinkSpec image b T := fun s i j f B es L h1 h2 h3 h4 => link_specB hc h s i j f B (T.bt i) es L h1 h2 h3 h4 le_rfl

end ShrincsGolfCandidate.S2769.Machine.Sr
