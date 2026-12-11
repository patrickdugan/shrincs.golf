import ShrincsGolfCandidate.Match.Machine.SrCall

/-! # Tree search, part 2: `ms_kids`, `ms_append`, `ms_pair`, `ms_next_pair` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

shrincs_block kdS := symRun {} (CODE_ms_kids.take 11) 0x1000#64 11
shrincs_block apS := symRun { noAlias := true } (CODE_ms_append.take 12) 0x1000#64 12
shrincs_block pr1 := symRun {} (CODE_ms_pair.take 6) 0x1000#64 9
shrincs_block pr2 := symRun {} ((CODE_ms_pair.drop 6).take 3) 0x1000#64 3
shrincs_block nx1 := symRun { noAlias := true } (CODE_ms_next_pair.take 4) 0x1000#64 4
shrincs_block nx2 := symRun {} ((CODE_ms_next_pair.drop 5).take 4) 0x1000#64 9
shrincs_block nx3 := symRun {} ((CODE_ms_next_pair.drop 9).take 1) 0x1000#64 1
shrincs_block nx4 := symRun {} ((CODE_ms_next_pair.drop 10).take 2) 0x1000#64 2
shrincs_block nx5 := symRun {} ((CODE_ms_next_pair.drop 13).take 2) 0x1000#64 2

/-! ### Words -/

theorem t24 (x : Nat) : (BitVec.ofNat 64 x <<< 1 + BitVec.ofNat 64 x) <<< 3 = BitVec.ofNat 64 (24 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem shl1 (x : Nat) : BitVec.ofNat 64 x <<< 1 = BitVec.ofNat 64 (2 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
theorem and1 (x : Nat) : BitVec.ofNat 64 x &&& 1#64 = BitVec.ofNat 64 (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
/-- The `nx` field of a last word. -/
theorem fld32 (w : Word) : (w <<< 16) >>> 48 = BitVec.ofNat 64 (w.toNat / 2 ^ 32 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
theorem dec1 (x : Nat) : BitVec.ofNat 64 (x + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  rw [← ad8 x 1, BitVec.add_assoc, show (BitVec.ofNat 64 1 + 18446744073709551615#64 : Word) = 0#64 by decide, BitVec.add_zero]

/-! ### Memory that stays -/

/-- The words from `x` to `y` are the same. -/
def Eqr (s t : MachineState) (x y : Nat) : Prop := ∀ a, x ≤ a → a < y → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

theorem Eqr.of_out {s t : MachineState} {rs : List (Nat × Nat)} {x y : Nat} (h : MemEqOutside rs s t) (hy : y ≤ MEMORY_BYTES) (hd : ∀ r ∈ rs, y ≤ r.1 ∨ r.2 ≤ x) : Eqr s t x y := fun a h1 h2 =>
  h _ fun r hr => by rw [tn (by omega)]; have := hd r hr; omega

theorem fld_congr {s t : MachineState} {eb n k f : Nat} (h : Eqr s t eb (eb + 24 * n)) (hk : k < n) : fld f t eb k = fld f s eb k := by
  unfold fld lw; rw [h _ (by omega) (by omega)]
theorem EntAt.congr {s t : MachineState} {eb n k : Nat} {e : PEnt} (h : Eqr s t eb (eb + 24 * n)) (hk : k < n) (he : EntAt s eb k e) : EntAt t eb k e := by
  unfold EntAt Val lw at *
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact he
theorem EntsAt.congr {s t : MachineState} {eb : Nat} {es : List PEnt} (h : Eqr s t eb (eb + 24 * es.length)) (he : EntsAt s eb es) : EntsAt t eb es := fun j hj => (he j hj).congr h hj
theorem Chain.congr {f : Nat} {s t : MachineState} {eb : Nat} : ∀ {l : List Nat}, (∀ k ∈ l, fld f t eb k = fld f s eb k) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | _ :: _, h, hc => ⟨(h _ List.mem_cons_self).trans hc.1, Chain.congr (fun k hk => h k (List.mem_cons_of_mem _ hk)) hc.2⟩
theorem Bkts.congr {f : Nat} {s t : MachineState} {a eb bt n : Nat} {es : List PEnt} {L : List Nat} (h : Eqr s t eb (eb + 24 * n)) (h' : Eqr s t a (a + 8 * 2 ^ bt)) (hL : ∀ k ∈ L, k < n)
    (hB : Bkts f s a eb bt es L) : Bkts f t a eb bt es L := fun x hx =>
  ⟨(h' _ (by omega) (by omega)).trans (hB x hx).1, (hB x hx).2.congr fun k hk => fld_congr h (hL k (List.mem_filter.mp hk).1)⟩

theorem NodeL.congr {s t : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeL T s i rd es) (h0 : t.getMem (BitVec.ofNat 64 (Tab.sa i)) = s.getMem (BitVec.ofNat 64 (Tab.sa i)))
    (h1 : Eqr s t (T.eb i) (T.eb i + 24 * es.length)) (h2 : Eqr s t (T.lb i) (T.lb i + 8 * 2 ^ T.bt i)) : NodeL T t i rd es :=
  ⟨h0.trans h.cnt, h.room, h.le, h.ents.congr h1, fun j hj hr => (fld_congr h1 hj).trans (h.nx j hj hr), fun j hj => by rw [fld_congr h1 hj]; exact h.us j hj,
    h.bk.congr h1 h2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) h.le⟩

/-! ### The table at a join node -/

theorem log2_half {c : Nat} (h : 2 ≤ c) : c.log2 = (c / 2).log2 + 1 := by rw [Nat.log2_def, if_pos h]

theorem kidNd {i : Nat} (h1 : 1 ≤ i) (h2 : i < T.tip0) (k : Nat) (hk : k < 2) : T.Nd (2 * i + k) := ⟨by omega, by omega⟩

theorem row_kid {i k : Nat} (h1 : 1 ≤ i) (hk : k < 2) : T.row (2 * i + k) = T.row i + 64 := by
  unfold Tab.row; rw [log2_half (by omega : 2 ≤ 2 * i + k), show (2 * i + k) / 2 = i by omega]; ring

theorem m24 (x : Nat) : BitVec.ofNat 64 x * 24#64 = BitVec.ofNat 64 (24 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-- `ms_kids`, from the two table words that it reads. -/
theorem kids_core (hc : SrAt image b) (h : TabOK T) {s : MachineState} {i x y : Nat} (hpc : s.pc = ad b 347) (h1 : 1 ≤ i) (h2 : i < T.tip0)
    (w0 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 0)) = T.w (2 * i + 0).log2 0) (w1 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 1)) = T.w (2 * i + 0).log2 1)
    (hA : AtN T s i) (r10 : s.getReg .x10 = BitVec.ofNat 64 x) (r11 : s.getReg .x11 = BitVec.ofNat 64 y) :
    ∃ t, Run image s t 21 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := kidNd h1 h2 0 (by omega)
  have hN' := kidNd h1 h2 1 (by omega)
  have v0 := rowOk h hN (k := 0) (by omega)
  have v1 := rowOk h hN (k := 1) (by omega)
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 0 = T.row i + 64 by omega, ← ad8, ← hA.2] at v0 w0
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 1 = T.row i + 72 by omega, ← ad8, ← hA.2] at v1 w1
  have r := symRun_safe_reloc kdS rfl (CodeAt.sub hc.kids 0 11 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsSafe, kdS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨v0, v1⟩)
  have p : kdS.res.pc.eval s + (ad b 347 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 347) 11 := by dsimp only [kdS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have el : (2 * i + 1).log2 = (2 * i + 0).log2 := by rw [log2_half (by omega), log2_half (by omega : 2 ≤ 2 * i + 0)]; congr 2; omega
  have b0 := (h.eb _ hN).1
  have b1 := (h.eb _ hN').1
  rw [el] at b1
  have o1 : BitVec.ofNat 64 (2 * i + 1) = BitVec.ofNat 64 (2 * i) + 1#64 := (ad8 _ 1).symm
  rw [Nat.add_zero] at b0 w0 w1 b1
  refine ⟨_, ⟨12, 21, by omega, le_rfl, r.trans (SafeSteps.of_ret hc.kids 11 rfl _ p)⟩, ?_, ?_, rfl, SymState.regsPreserved (clob := [.x6, .x10, .x11, .x28, .x29]) rfl s _, fun a => rfl⟩
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + s.getReg .x10 * 24#64 = _
    rw [w0, w1, hA.1, r10, m24, shl1, BitVec.mul_comm, b0, ad8]
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + s.getReg .x11 * 24#64 + s.getMem (s.getReg .x9 + 72#64) = _
    rw [w0, w1, hA.1, r11, m24, shl1, ← ad8, ← b1, o1, BitVec.mul_add, BitVec.mul_one, BitVec.mul_comm]
    ac_rfl

/-- **`ms_kids`.** -/
theorem kids_spec (hc : SrAt image b) (h : TabOK T) : KidsSpec image b T := fun _ _ _ _ hpc e h1 h2 hA r10 r11 =>
  kids_core hc h hpc h1 h2 (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) hA r10 r11

/-! ### `ms_append` -/

theorem inB_append {bt rd x : Nat} {es : List PEnt} {e : PEnt} (h : rd ≤ es.length) : inB bt (es ++ [e]) (List.range rd) x = inB bt es (List.range rd) x :=
  List.filter_congr fun k hk => by rw [List.getD_append _ _ _ _ (lt_of_lt_of_le (List.mem_range.mp hk) h)]

theorem Twin.append {es : List PEnt} {e : PEnt} {j : Nat} (hj : j < es.length) (h : Twin es j) : Twin (es ++ [e]) j := by
  unfold Twin at *
  rw [List.getD_append _ _ _ _ hj, List.map_append, List.count_append]; omega

/-- **`ms_append`.** -/
theorem append_spec (hc : SrAt image b) (h : TabOK T) : AppendSpec image b T := by
  intro s i rd es e hpc hE hi hA hN hlt r10 r11 hv r12 l1 l2
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨⟨r8, r9⟩, r24, r25⟩ := hA
  obtain ⟨eb1, e8, e0, eB⟩ := h.eb i hi
  have hl := h.lb i hi
  have i2 := hi.2
  have t2 := h.tip0.2
  have v0 := rowOk h hi (k := 0) (by omega)
  have v1 := rowOk h hi (k := 1) (by omega)
  have w0 := rowW h hE hi (k := 0) (by omega)
  have w1 := rowW h hE hi (k := 1) (by omega)
  rw [Nat.mul_zero, Nat.add_zero, ← r9] at v0 w0
  rw [Nat.mul_one, ← ad8, ← r9] at v1 w1
  generalize hn : es.length = n at *
  have eA : (s.getMem (s.getReg .x9 + 8#64) * s.getReg .x8 + s.getMem (s.getReg .x9)) + s.getReg .x25 * 24#64 = BitVec.ofNat 64 (T.eb i + 24 * n) := by
    rw [w0, w1, r8, r25, m24, eb1, ad8]
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  have o0 : Ok (BitVec.ofNat 64 (T.eb i + 24 * n)) := ok (by omega) (by omega)
  have o1 : Ok (BitVec.ofNat 64 (T.eb i + 24 * n) + 8#64) := by rw [ad8]; exact ok (by omega) (by omega)
  have o2 : Ok (BitVec.ofNat 64 (T.eb i + 24 * n) + 16#64) := by rw [ad8]; exact ok (by omega) (by omega)
  have o3 : Ok (s.getReg .x24) := by rw [r24]; exact ok (by omega) (by omega)
  rw [← eA] at o0 o1 o2
  have r := symRun_safe_reloc apS rfl (CodeAt.sub hc.append 0 12 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsSafe, apS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨o3, o2, o1, o0, v0, v1⟩)
  have p : apS.res.pc.eval s + (ad b 395 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 395) 12 := by dsimp only [apS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have r' := r.trans (SafeSteps.of_ret hc.append 12 rfl _ p)
  have m : ∀ a, (apS.res.st.toState s (apS.res.pc.eval s + (ad b 395 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getMem a =
      if a = BitVec.ofNat 64 (Tab.sa i) then BitVec.ofNat 64 (n + 1) else if a = BitVec.ofNat 64 (T.eb i + 24 * n + 16) then s.getReg .x12 else
        if a = BitVec.ofNat 64 (T.eb i + 24 * n + 8) then s.getReg .x11 else if a = BitVec.ofNat 64 (T.eb i + 24 * n) then s.getReg .x10 else s.getMem a := fun a => by
    rw [← ad8 (T.eb i + 24 * n) 16, ← ad8 (T.eb i + 24 * n) 8, ← eA, ← r24, ← ad8 n 1, ← r25]
    simp only [SymState.toState_getMem, apS.res, memEval, Addr.eval, E.eval, BitVec.add_zero, BinOp.eval]
  have g : RegsPreserved [.x5, .x6, .x13, .x25] s (apS.res.st.toState s (apS.res.pc.eval s + (ad b 395 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))) := SymState.regsPreserved rfl s _
  have g13 : (apS.res.st.toState s (apS.res.pc.eval s + (ad b 395 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 (T.eb i) := by
    rw [← eb1, ← w0, ← w1, ← r8]; rfl
  have g25 : (apS.res.st.toState s (apS.res.pc.eval s + (ad b 395 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getReg .x25 = BitVec.ofNat 64 (n + 1) := by
    rw [← ad8 n 1, ← r25]; rfl
  generalize apS.res.st.toState s (apS.res.pc.eval s + (ad b 395 + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) = u at *
  have hO : MemEqOutside [(T.eb i + 24 * n, T.eb i + 24 * n + 24), (Tab.sa i, Tab.sa i + 8)] s u := fun a ha => by
    have a1 := ha _ List.mem_cons_self
    have a2 := ha (Tab.sa i, Tab.sa i + 8) (by simp)
    dsimp only at a1 a2
    rw [m, if_neg, if_neg, if_neg, if_neg] <;> rintro rfl <;> rw [tn (by omega)] at a1 a2 <;> omega
  have m0 : u.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 (n + 1) := by rw [m, if_pos rfl]
  have mw : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * n + 16)) = s.getReg .x12 := by rw [m, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have mv1 : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * n + 8)) = s.getReg .x11 := by
    rw [m, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have mv0 : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * n)) = s.getReg .x10 := by
    rw [m, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have q1 : Eqr s u (T.eb i) (T.eb i + 24 * es.length) := Eqr.of_out hO (by omega) (by simp; omega)
  have q2 : Eqr s u (T.lb i) (T.lb i + 8 * 2 ^ T.bt i) := Eqr.of_out hO (by omega) (by simp; omega)
  have lwn : lw u (T.eb i) n = e.li + 2 ^ 16 * e.ri := by unfold lw; rw [mw, r12, bv_ofNat_toNat_of_lt (by omega)]
  have gl : ∀ j < n, (es ++ [e]).getD j default = es.getD j default := fun j hj => List.getD_append _ _ _ _ (by omega)
  have gn : (es ++ [e]).getD n default = e := by rw [List.getD_append_right _ _ _ _ (by omega), hn, Nat.sub_self]; rfl
  have ll : (es ++ [e]).length = n + 1 := by rw [List.length_append, hn]; rfl
  refine ⟨_, ⟨13, 19, by omega, le_rfl, r'⟩, ⟨⟨(g _ (by decide)).trans r8, (g _ (by decide)).trans r9⟩, (g _ (by decide)).trans r24, g25⟩, g13, ?_, congrArg (· &&& ~~~1#64) (g .x1 (by decide)), fun r hr => g r hr, fun a ha => hO a ha⟩
  have hN' : NodeL T u i rd (es ++ [e]) := by
    refine ⟨by rw [m0, ll], by omega, by have := hN.le; omega, fun j hj => ?_, fun j hj hr => ?_, fun j hj => ?_, fun x hx => ?_⟩
    · by_cases c : j < n
      · rw [gl j c]; exact EntAt.congr q1 (by omega) (hN.ents j (by omega))
      · obtain rfl : j = n := by omega
        rw [gn]
        exact ⟨⟨mv0.trans r10, mv1.trans r11, hv⟩, by rw [lwn]; omega, l1, l2⟩
    · by_cases c : j < n
      · rw [fld_congr q1 (by omega)]; exact hN.nx j (by omega) hr
      · obtain rfl : j = n := by omega
        unfold fld; rw [lwn]; omega
    · by_cases c : j < n
      · rw [fld_congr q1 (by omega)]
        rcases hN.us j (by omega) with k | ⟨k, k'⟩
        · exact Or.inl k
        · exact Or.inr ⟨k, k'.append (by omega)⟩
      · obtain rfl : j = n := by omega
        left; unfold fld; rw [lwn]; omega
    · rw [inB_append hN.le]
      exact (hN.bk.congr q1 q2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) hN.le) x hx
  exact hN'.congr rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-! ### `ms_pair` -/

theorem codeA {base : Word} {code : List (BitVec 32)} {s : MachineState} (h : s.pc = base) (_ : CodeAt image base code) : s.pc = ad base 0 := h.trans (BitVec.add_zero _).symm

/-- The first pair of a queue. -/
theorem WaitAt.cons {s : MachineState} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h : WaitAt T s i st (p :: q)) :
    ∃ e j ps, p = (if st % 2 = 1 then (e, j) else (j, e)) ∧ q = ps.map (fun j => if st % 2 = 1 then (e, j) else (j, e)) ∧ s.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 e ∧
      s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (j + 1) ∧ fld 32 s (T.eb (2 * i + st % 2)) j = hd1 ps ∧ Chain 32 s (T.eb (2 * i + st % 2)) ps := by
  obtain ⟨e, ps, h1, h2, h3, h4⟩ := h
  cases ps with
  | nil => simp at h1
  | cons j ps =>
    rw [List.map_cons, List.cons.injEq] at h1
    exact ⟨e, j, ps, h1.1, h1.2, h2, h3, h4.1, h4.2⟩

theorem odd_ne (st : Nat) : (BitVec.ofNat 64 (st % 2) != 0#64) = true ↔ st % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one st with h | h <;> rw [h] <;> decide

/-- **`ms_pair`.** -/
theorem pair_spec (hc : SrAt image b) (h : TabOK T) : PairSpec image b T := by
  intro s i st p q hpc h1 h2 r24 c1 hW
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have t2 := h.tip0.2
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨e, j, ps, hp, -, w16, w24, -, -⟩ := hW.cons
  have v8 : Ok (s.getReg .x24 + 8#64) := by rw [r24, ad8]; exact ok (by omega) (by omega)
  have v16 : Ok (s.getReg .x24 + 16#64) := by rw [r24, ad8]; exact ok (by omega) (by omega)
  have v24 : Ok (s.getReg .x24 + 24#64) := by rw [r24, ad8]; exact ok (by omega) (by omega)
  rw [← ad8, ← r24] at c1 w16 w24
  obtain ⟨u, hu, u10, u11, mu⟩ : ∃ u, Stp image (ad b 530) 6 (if st % 2 = 1 then 9 else 6) [.x5, .x6, .x10, .x11] s u ∧ u.getReg .x10 = BitVec.ofNat 64 e ∧ u.getReg .x11 = BitVec.ofNat 64 j ∧
      ∀ a, u.getMem a = s.getMem a := by
    refine ⟨_, ⟨symRun_safe_reloc pr1 rfl (CodeAt.sub hc.pair 0 6 (by decide)) s (codeA hpc hc.pair)
      (by simp only [Result.obligsSafe, pr1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨v8, v24, v16⟩), ?_, SymState.regsPreserved rfl s _⟩, w16, ?_, fun a => rfl⟩
    · rw [SymState.toState_pc]; dsimp only [pr1.res, E.eval]
      exact pcT (c := CmpOp.ne.eval (s.getMem (s.getReg .x24 + 8#64) &&& 1#64) 0#64) (by rw [c1, and1]; exact odd_ne st) rfl rfl
    · exact (congrArg (· + 18446744073709551615#64) w24).trans (dec1 j)
  by_cases c : st % 2 = 1
  · rw [if_pos c] at hu hp
    exact ⟨_, ⟨_, _, le_rfl, by omega, hu.run.trans (SafeSteps.of_ret hc.pair 9 rfl u hu.pc)⟩, by rw [hp]; exact u10, by rw [hp]; exact u11, congrArg (· &&& ~~~1#64) (hu.keep .x1), hu.regs, mu⟩
  · rw [if_neg c] at hu hp
    obtain ⟨w, hw, w10, w11, mw⟩ : ∃ w, Stp image (ad b 530) 3 9 [.x6, .x10, .x11] u w ∧ w.getReg .x10 = u.getReg .x11 ∧ w.getReg .x11 = u.getReg .x10 ∧ ∀ a, w.getMem a = u.getMem a :=
      ⟨_, ⟨symRun_safe_reloc pr2 rfl (CodeAt.sub hc.pair 6 3 (by decide)) u hu.pc (by trivial), by rw [SymState.toState_pc]; dsimp only [pr2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
        SymState.regsPreserved rfl u _⟩, rfl, rfl, fun a => rfl⟩
    have j2 := hu.trans hw [.x5, .x6, .x10, .x11]
    exact ⟨_, ⟨_, _, le_rfl, by omega, j2.run.trans (SafeSteps.of_ret hc.pair 9 rfl w j2.pc)⟩, by rw [hp]; exact w10.trans u11, by rw [hp]; exact w11.trans u10, congrArg (· &&& ~~~1#64) (j2.keep .x1),
      j2.regs, fun a => (mw a).trans (mu a)⟩

/-! ### `ms_next_pair` -/

/-- **`ms_next_pair`, last part.** -/
theorem next_end (hc : SrAt image b) (h : TabOK T) : NextEnd image b T := by
  intro s ra hpc r2 hr
  obtain ⟨F8, F0, F1⟩ := h.F
  have v1 : Ok (s.getReg .x2 + 128#64) := by rw [r2, ad8]; exact ok (by omega) (by omega)
  have v2 : Ok (s.getReg .x2 + 136#64) := by rw [r2, ad8]; exact ok (by omega) (by omega)
  rw [← ad8, ← r2] at hr
  have r := symRun_safe_reloc nx5 rfl (CodeAt.sub hc.next 13 2 (by decide)) s (hpc.trans (adAdd b 540 13).symm)
    (by simp only [Result.obligsSafe, nx5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨v2, v1⟩)
  have p : nx5.res.pc.eval s + (ad b 540 + BitVec.ofNat 64 (4 * 13) - 0x1000#64) = ad (ad b 540) 15 := by dsimp only [nx5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  exact ⟨_, ⟨3, 3, le_rfl, le_rfl, r.trans (SafeSteps.of_ret hc.next 15 rfl _ p)⟩, congrArg (· &&& ~~~1#64) hr, hr, by rw [← ad8, ← r2]; rfl,
    SymState.regsPreserved (clob := [.x1, .x12]) rfl s _, fun a => rfl⟩

/-- **`ms_next_pair`, first part.** -/
theorem next_spec (hc : SrAt image b) (h : TabOK T) : NextSpec image b T := by
  intro s i st p q hpc hE h1 h2 hA r24 c1 hW hq r10 r11
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have t2 := h.tip0.2
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  have hN := kidNd h1 h2 0 (by omega)
  have hN' := kidNd h1 h2 1 (by omega)
  rw [Nat.add_zero] at hN
  have hb := h.eb _ hN
  have hb' := h.eb _ hN'
  have c2 := (h.cap _ hN).2.2
  have c2' := (h.cap _ hN').2.2
  obtain ⟨hp1, hp2⟩ := hq p List.mem_cons_self
  obtain ⟨e, j, ps, hp, hq', w16, w24, fj, cj⟩ := hW.cons
  -- save the return address and the indices
  obtain ⟨s1, t1, m1⟩ : ∃ u, Stp image (ad b 540) 4 4 [.x6] s u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) else
      if a = BitVec.ofNat 64 (T.F + 136) then s.getReg .x1 else s.getMem a := by
    have v1 : Ok (s.getReg .x2 + 128#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    have v2 : Ok (s.getReg .x2 + 136#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    refine ⟨_, ⟨symRun_safe_reloc nx1 rfl (CodeAt.sub hc.next 0 4 (by decide)) s (codeA hpc hc.next)
      (by simp only [Result.obligsSafe, nx1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨v1, v2⟩), by rw [SymState.toState_pc]; dsimp only [nx1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
      SymState.regsPreserved rfl s _⟩, fun a => ?_⟩
    have eo : s.getReg .x10 ||| s.getReg .x11 <<< 16 = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) := by
      rw [r10, r11]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
        Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : p.1 < 2 ^ 16)]; omega
    rw [← eo, ← ad8 T.F 128, ← ad8 T.F 136, ← hE.sp]
    simp only [SymState.toState_getMem, nx1.res, memEval, Addr.eval, E.eval, BinOp.eval, show (16#64 : Word).toNat % 64 = 16 from rfl]; rfl
  have o1 : MemEqOutside [(T.F + 128, T.F + 144)] s s1 := fun a ha => by
    have := ha _ List.mem_cons_self
    dsimp only at this
    rw [m1, if_neg, if_neg] <;> rintro rfl <;> rw [tn (by omega)] at this <;> omega
  -- the addresses
  obtain ⟨s2, t2', q2, ra2, g2, m2⟩ := callS (i := 4) hc.next rfl rfl s1 t1.pc
  have q2' : s2.pc = ad b 347 := by rw [q2]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x6], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (t1.regs r (by simp [hr]))
  have om : ∀ a, (∀ x ∈ [(T.F + 128, T.F + 144)], a.toNat < x.1 ∨ x.2 ≤ a.toNat) → s2.getMem a = s.getMem a := fun a ha => (m2 a).trans (o1 a ha)
  have tabW : ∀ k < 8, s2.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * k)) = T.w (2 * i + 0).log2 k := fun k hk => by
    have h0 := log2_lt h (kidNd h1 h2 0 (by omega))
    have h2 := h.tb
    have h3 := (h.tbo (T.row (2 * i + 0) + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [om _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact hE.tab _ h0 k hk
  obtain ⟨s3, ⟨n3, k3, hn3, hk3, t3⟩, x10, x11, q3, g3, m3⟩ := kids_core hc h q2' h1 h2 (tabW 0 (by omega)) (tabW 1 (by omega)) ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩
    ((k2 _ (by decide)).trans r10) ((k2 _ (by decide)).trans r11)
  rw [ra2, adEven hc.next] at q3
  have o3 : MemEqOutside [(T.F + 128, T.F + 144)] s s3 := fun a ha => (m3 a).trans (om a ha)
  have k3' : ∀ r ∉ [Reg.x1, .x6, .x10, .x11, .x28, .x29], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g3 r (by simp [hr])).trans (k2 r (by simp [hr]))
  -- the address of the partner
  have x24 := (k3' .x24 (by decide)).trans r24
  have c3 : s3.getMem (s3.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by
    rw [x24, ad8, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact c1
  have v8 : Ok (s3.getReg .x24 + 8#64) := by rw [x24, ad8]; exact ok (by omega) (by omega)
  have hj : j < T.room (2 * i + st % 2) := by
    rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at hp ⊢ <;> simp at hp <;> rw [hp] at hp1 hp2
    · exact hp1
    · exact hp2
  have hbj := h.eb _ (kidNd h1 h2 (st % 2) (Nat.mod_lt _ (by omega)))
  obtain ⟨s4, n4, hn4, t4, x6, m4⟩ : ∃ u n, n ≤ 5 ∧ Stp image (ad b 540) n 10 [.x5, .x6] s3 u ∧ u.getReg .x6 = BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j) ∧ ∀ a, u.getMem a = s3.getMem a := by
    obtain ⟨u, hu, u6, mu⟩ : ∃ u, Stp image (ad b 540) 4 (if st % 2 = 1 then 10 else 9) [.x5, .x6] s3 u ∧ u.getReg .x6 = s3.getReg .x11 ∧ ∀ a, u.getMem a = s3.getMem a := by
      refine ⟨_, ⟨symRun_safe_reloc nx2 rfl (CodeAt.sub hc.next 5 4 (by decide)) s3 q3 (by simp only [Result.obligsSafe, nx2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact v8), ?_,
        SymState.regsPreserved rfl s3 _⟩, rfl, fun a => rfl⟩
      rw [SymState.toState_pc]; dsimp only [nx2.res, E.eval]
      exact pcT (c := CmpOp.ne.eval (s3.getMem (s3.getReg .x24 + 8#64) &&& 1#64) 0#64) (by rw [c3, and1]; exact odd_ne st) rfl rfl
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hu hp
      exact ⟨u, 4, by omega, hu, by rw [u6, x11, hp, c], mu⟩
    · rw [if_neg c] at hu hp
      obtain ⟨w, hw, w6, mw⟩ : ∃ w, Stp image (ad b 540) 1 10 [.x6] u w ∧ w.getReg .x6 = u.getReg .x10 ∧ ∀ a, w.getMem a = u.getMem a :=
        ⟨_, ⟨symRun_safe_reloc nx3 rfl (CodeAt.sub hc.next 9 1 (by decide)) u hu.pc (by trivial), by rw [SymState.toState_pc]; dsimp only [nx3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
          SymState.regsPreserved rfl u _⟩, rfl, fun a => rfl⟩
      exact ⟨w, 5, le_rfl, hu.trans hw [.x5, .x6], by rw [w6, hu.keep .x10, x10, hp, show st % 2 = 0 by omega]; rfl, fun a => (mw a).trans (mu a)⟩
  have hlw : s4.getMem (s4.getReg .x6 + 16#64) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j + 16)) := by
    rw [x6, ad8, m4, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]
  have y24 := (t4.keep .x24).trans x24
  -- the queue moves on
  obtain ⟨s5, t5, m5⟩ : ∃ u, Stp image (ad b 540) 2 12 [.x6] s4 u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (Tab.sa i + 24) then BitVec.ofNat 64 (hd1 ps) else s4.getMem a := by
    have v1 : Ok (s4.getReg .x24 + 24#64) := by rw [y24, ad8]; exact ok (by omega) (by omega)
    have v2 : Ok (s4.getReg .x6 + 16#64) := by rw [x6, ad8]; exact ok (by omega) (by omega)
    have h20 : s4.getReg .x6 + 20#64 = (s4.getReg .x6 + 16#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
    have hal6 : (s4.getReg .x6).toNat % 8 = 0 := by rw [x6, bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨_, ⟨symRun_safe_reloc nx4 rfl (CodeAt.sub hc.next 10 2 (by decide)) s4 t4.pc (by simp only [Result.obligsSafe, nx4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; rw [h20]; exact ⟨v1, hal6, ok_to_av2_add v2 (Or.inr (Or.inl rfl))⟩),
      by rw [SymState.toState_pc]; dsimp only [nx4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s4 _⟩, fun a => ?_⟩
    have ev : (UnOp.ld .hu 4).eval (s4.getMem (s4.getReg .x6 + 16#64)) = BitVec.ofNat 64 (hd1 ps) := by
      rw [unop_hu4_eq, hlw, fld32, ← fj]; rfl
    rw [← ev, ← ad8 (Tab.sa i) 24, ← y24]
    simp only [SymState.toState_getMem, nx4.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl
  obtain ⟨s6, t6, q6, ra6, g6, m6⟩ := callS (i := 12) hc.next rfl rfl s5 t5.pc
  have q6' : s6.pc = ad b 359 := by rw [q6]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k6 : ∀ r ∉ [Reg.x1, .x5, .x6], s6.getReg r = s3.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g6 r (by simp [hr])).trans ((t5.regs r (by simp [hr])).trans (t4.regs r (by simp [hr])))
  have far : ∀ a, a ≤ MEMORY_BYTES → a ≠ Tab.sa i + 24 → s6.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun a ha hne => by
    rw [m6, m5, if_neg (ne' ha (by omega) hne), m4]
  have low : ∀ a, a < T.F + 128 → a ≠ Tab.sa i + 24 → s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by
    rw [far a (by omega) hne, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; exact Or.inl ha)]
  refine ⟨s6, ⟨_, _, ?_, ?_, ((((t1.run.trans t2').trans t3).trans t4.run).trans t5.run).trans t6⟩, q6', by rw [ra6, adAdd], (k6 _ (by decide)).trans x10, (k6 _ (by decide)).trans x11, ?_, ?_, ?_,
    fun r hr => ?_, fun a ha => ?_⟩
  · omega
  · omega
  · refine ⟨e, ps, hq', by rw [low _ (by omega) (by omega)]; exact w16, by rw [m6, m5, if_pos rfl], cj.congr fun k hk => ?_⟩
    have hk' : k < T.room (2 * i + st % 2) := by
      have := hq (if st % 2 = 1 then (e, k) else (k, e)) (List.mem_cons_of_mem _ (by rw [hq']; exact List.mem_map.mpr ⟨k, hk, rfl⟩))
      rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at this ⊢ <;> simp at this
      · exact this.1
      · exact this.2
    unfold fld lw; rw [low _ (by omega) (by omega)]
  · rw [far _ (by omega) (by omega), m3, m2, m1, if_pos rfl]
  · rw [far _ (by omega) (by omega), m3, m2, m1, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (k6 r (by simp [hr])).trans (k3' r (by simp [hr]))
  · have a1 := ha _ List.mem_cons_self
    have a2 := ha (Tab.sa i + 24, Tab.sa i + 32) (by simp)
    dsimp only at a1 a2
    rw [m6, m5, if_neg, m4, o3 a (fun x hx => by rw [List.mem_singleton.mp hx]; exact a1)]
    rintro rfl; rw [tn (by omega)] at a2; omega

end ShrincsGolfCandidate.S2769.Machine.Sr
