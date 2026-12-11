import ShrincsGolfCandidate.Match.Machine.SrLink

/-! # Tree search, part 2: `ms_read` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

shrincs_block rd1 := symRun { noAlias := true } (CODE_ms_read.take 2) 0x1000#64 2
shrincs_block rd2 := symRun {} ((CODE_ms_read.drop 3).take 2) 0x1000#64 2
shrincs_block rd3 := symRun {} ((CODE_ms_read.drop 5).take 1) 0x1000#64 1
shrincs_block rd4 := symRun {} ((CODE_ms_read.drop 6).take 2) 0x1000#64 2
shrincs_block rd5 := symRun { noAlias := true } ((CODE_ms_read.drop 9).take 18) 0x1000#64 18

theorem NodeK.congr {s t : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeK T s i rd es) (h0 : t.getMem (BitVec.ofNat 64 (Tab.sa i)) = s.getMem (BitVec.ofNat 64 (Tab.sa i)))
    (h1 : Eqr s t (T.eb i) (T.eb i + 24 * es.length)) (h2 : Eqr s t (T.lb i) (T.lb i + 8 * 2 ^ T.bt i)) : NodeK T t i rd es :=
  ⟨h0.trans h.cnt, h.room, h.le, h.ents.congr h1, fun j hj hr => (fld_congr h1 hj).trans (h.nx j hj hr), h.bk.congr h1 h2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) h.le⟩

/-- Two disjoint stretches of two nodes. -/
theorem apart {x y x' y' : Nat} (h : ∀ a, x ≤ a → a < y → x' ≤ a → a < y' → False) (h1 : x < y) (h2 : x' < y') : y ≤ x' ∨ y' ≤ x := by
  by_contra c
  rcases Nat.le_total x x' with k | k
  · exact h x' k (by omega) le_rfl h2
  · exact h x le_rfl h1 k (by omega)

/-- The sibling: same row, same bits, entries and lazy buckets apart. -/
theorem sib (h : TabOK T) {i : Nat} (h1 : 1 ≤ i) (h2 : i < T.tip0) (st : Nat) : 
    T.Nd (2 * i + st % 2) ∧ T.Nd (2 * i + (st + 1) % 2) ∧ (2 * i + (st + 1) % 2).log2 = (2 * i + st % 2).log2 ∧ T.bt (2 * i + (st + 1) % 2) = T.bt (2 * i + st % 2) ∧
      BitVec.ofNat 64 (2 * i + st % 2) ^^^ 1#64 = BitVec.ofNat 64 (2 * i + (st + 1) % 2) ∧
      (T.eb (2 * i + st % 2) + 24 * T.room (2 * i + st % 2) ≤ T.eb (2 * i + (st + 1) % 2) ∨ T.eb (2 * i + (st + 1) % 2) + 24 * T.room (2 * i + (st + 1) % 2) ≤ T.eb (2 * i + st % 2)) ∧
      (T.lb (2 * i + st % 2) + 8 * 2 ^ T.bt (2 * i + st % 2) ≤ T.lb (2 * i + (st + 1) % 2) ∨ T.lb (2 * i + (st + 1) % 2) + 8 * 2 ^ T.bt (2 * i + (st + 1) % 2) ≤ T.lb (2 * i + st % 2)) := by
  have m1 := Nat.mod_lt st (by omega : 0 < 2)
  have m2 := Nat.mod_lt (st + 1) (by omega : 0 < 2)
  have n1 := kidNd h1 h2 _ m1
  have n2 := kidNd h1 h2 _ m2
  have x1 : (2 * i + st % 2) ^^^ 1 = 2 * i + (st + 1) % 2 := by
    have a1 : ((2 * i + st % 2) ^^^ 1) / 2 = (2 * i + st % 2) / 2 := by rw [Nat.xor_div_two]; simp
    have a2 : ((2 * i + st % 2) ^^^ 1) % 2 = ((2 * i + st % 2) + 1) % 2 := Nat.xor_mod_two_eq
    omega
  have p1 := Nat.two_pow_pos (T.bt (2 * i + st % 2))
  have p2 := Nat.two_pow_pos (T.bt (2 * i + (st + 1) % 2))
  have q1 := (h.cap _ n1).2.1
  have q2 := (h.cap _ n2).2.1
  have S : ∀ a, Own T (2 * i + st % 2) a → Own T (2 * i + (st + 1) % 2) a → False := fun a k1 k2 => by
    have := h.sep _ _ a (by omega) n1.2 (by omega) n2.2 k1 k2
    omega
  refine ⟨n1, n2, ?_, by rw [← x1]; exact (h.bt _ n1).2.1, ?_, apart (fun a a1 a2 a3 a4 => S a (Or.inr ⟨n1, Or.inl ⟨a1, a2⟩⟩) (Or.inr ⟨n2, Or.inl ⟨a3, a4⟩⟩)) (by omega) (by omega),
    apart (fun a a1 a2 a3 a4 => S a (Or.inr ⟨n1, Or.inr (Or.inl ⟨a1, a2⟩)⟩) (Or.inr ⟨n2, Or.inr (Or.inl ⟨a3, a4⟩)⟩)) (by omega) (by omega)⟩
  · rw [log2_half n1.1, log2_half n2.1]; congr 2; omega
  · rw [← x1, BitVec.ofNat_xor]

/-- The last block of `ms_read`, on words. -/
theorem read5 (hc : SrAt image b) {s : MachineState} {F S B : Word} (hpc : s.pc = ad (ad b 556) 9) (hF : s.getReg .x2 = F) (hS : s.getReg .x22 + (s.getReg .x8 >>> 1) <<< 5 = S)
    (hB : (s.getReg .x8 ^^^ 1#64) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + s.getReg .x30 = B) (v1 : Ok (s.getReg .x9 + 40#64)) (v2 : Ok B) (v3 : Ok (F + 112#64))
    (v4 : Ok (F + 136#64)) (v5 : Ok S) (v6 : Ok (S + 8#64)) (v7 : Ok (S + 16#64)) (v8 : Ok (S + 24#64)) (n1 : F + 136#64 ≠ S + 8#64) (n2 : F + 136#64 ≠ S + 16#64) (n3 : F + 136#64 ≠ S + 24#64) :
    ∃ t, Stp image (ad b 556) 18 27 [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t ∧ t.getReg .x1 = s.getMem (F + 136#64) ∧ t.getReg .x8 = s.getReg .x8 >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧ t.getReg .x24 = S ∧ t.getReg .x25 = s.getMem S ∧
      ∀ a, t.getMem a = if a = S + 24#64 then (s.getMem B <<< 32) >>> 32 else if a = S + 16#64 then s.getMem (F + 112#64) else if a = S + 8#64 then s.getMem (S + 8#64) + 1#64 else s.getMem a := by
  subst hF hS hB
  have hBal : (((s.getReg .x8 ^^^ 1#64) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + s.getReg .x30)).toNat % 8 = 0 := by
    exact ok_align8 v2
  refine ⟨_, ⟨symRun_safe_reloc rd5 rfl (CodeAt.sub hc.read 9 18 (by decide)) s hpc (by
      simp only [Result.obligsSafe, rd5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨n1, n2, n3, v4, v5, v8, v7, v6, v3, hBal, ok_to_av4 v2, v1⟩),
    by rw [SymState.toState_pc]; dsimp only [rd5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s _⟩, rfl, rfl, rfl, rfl, rfl, fun a => ?_⟩
  simp only [SymState.toState_getMem, rd5.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
    unop_wu0_eq]

/-- **`ms_read`** for children in any phase. -/
theorem read_specB (hc : SrAt image b) (h : TabOK T) : ReadSpecB image b T := by
  intro s i c d st j rd n es es' hpc hE h1 h2 hcd hdd hA r10 w0 w8 hC hj hD
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have t2 := h.tip0.2
  have hs : ∀ i, Tab.sa i = 0x110000 + 32 * i := fun _ => rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨n1, n2, lg, bt, xr, apE, apL⟩ := sib h h1 h2 st
  rw [← hcd, ← hdd] at lg bt xr apE apL
  rw [← hcd] at n1
  rw [← hdd] at n2
  have m1' := Nat.mod_lt st (by omega : 0 < 2)
  have ci : c / 2 = i := by omega
  have cne : c ≠ i ∧ d ≠ i := by omega
  have eC := h.eb c n1
  have eD := h.eb d n2
  have lC := h.lb c n1
  have lD := h.lb d n2
  have bC := (h.bt c n1).1
  have sh := h.sh c n1
  have rC := hC.room
  have rD := hD.room
  have rc16 := (h.cap c n1).2.2
  have rd16 := (h.cap d n2).2.2
  have c2 := n1.2
  have d2 := n2.2
  -- save the return address and the index
  obtain ⟨s1, t1, m1⟩ : ∃ u, Stp image (ad b 556) 2 2 [] s u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 112) then BitVec.ofNat 64 j else if a = BitVec.ofNat 64 (T.F + 136) then s.getReg .x1 else s.getMem a := by
    have v1 : Ok (s.getReg .x2 + 112#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    have v2 : Ok (s.getReg .x2 + 136#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    refine ⟨_, ⟨symRun_safe_reloc rd1 rfl (CodeAt.sub hc.read 0 2 (by decide)) s (codeA hpc hc.read)
      (by simp only [Result.obligsSafe, rd1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨v1, v2⟩), by rw [SymState.toState_pc]; dsimp only [rd1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
      SymState.regsPreserved rfl s _⟩, fun a => ?_⟩
    rw [← r10, ← ad8 T.F 112, ← ad8 T.F 136, ← hE.sp]
    simp only [SymState.toState_getMem, rd1.res, memEval, Addr.eval, E.eval]; rfl
  have k1 : ∀ r, s1.getReg r = s.getReg r := fun r => t1.regs r (by simp)
  -- the words that the search keeps
  have low1 : ∀ a, a < T.F + 112 → s1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => by
    rw [m1, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega))]
  have tab1 : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row c + 8 * k)) = T.w c.log2 k := fun k hk => by
    have h0 := log2_lt h n1
    have h2 := h.tb
    have h3 := (h.tbo (T.row c + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    have hr : T.row c + 8 * k ≤ MEMORY_BYTES := by unfold Tab.row; omega
    have hr8 : (T.row c + 8 * k) % 8 = 0 := by unfold Tab.row; omega
    rw [m1, if_neg (ne' hr (by omega) (by omega)), if_neg (ne' hr (by omega) (by omega))]
    exact rowW h hE n1 hk
  -- ms_base
  obtain ⟨s2, t2', q2, ra2, g2, m2⟩ := callS (i := 2) hc.read rfl rfl s1 t1.pc
  have q2' : s2.pc = ad b 342 := by rw [q2]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k2 : ∀ r, r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr => (g2 r (by simpa using hr)).trans (k1 r)
  obtain ⟨s3, t3, x13, q3, g3, m3⟩ := base_core hc h n1 ((m2 _).trans (tab1 0 (by omega))) ((m2 _).trans (tab1 1 (by omega))) ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩ q2'
  rw [ra2, adEven hc.read] at q3
  have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g3 r (by simp [hr])).trans (k2 r hr.1)
  have M3 : ∀ a, s3.getMem a = s1.getMem a := fun a => (m3 a).trans (m2 a)
  -- mask, field, bucket base
  obtain ⟨s4, n4, hn4, t4, x31, M4⟩ : ∃ u n, n ≤ 3 ∧ Stp image (ad b 556) n 6 [.x31] s3 u ∧ u.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt c - 1) ∧ ∀ a, u.getMem a = s1.getMem a := by
    obtain ⟨u, hu, u31, mu⟩ : ∃ u, Stp image (ad b 556) 2 (if (s3.getReg .x8).toNat < (s3.getReg .x20).toNat then 5 else 6) [.x31] s3 u ∧ u.getReg .x31 = s3.getReg .x23 ∧ ∀ a, u.getMem a = s3.getMem a :=
      ⟨_, ⟨symRun_safe_reloc rd2 rfl (CodeAt.sub hc.read 3 2 (by decide)) s3 q3 (by trivial), by rw [SymState.toState_pc]; dsimp only [rd2.res, E.eval]; exact pcF (by sr_c) rfl rfl,
        SymState.regsPreserved rfl s3 _⟩, rfl, fun a => rfl⟩
    rw [k3 _ (by decide), k3 _ (by decide), hA.1, hE.s4, tn (by omega), tn (by omega)] at hu
    have hb := (h.bt c n1).2.2
    by_cases q : c < T.tip0
    · rw [if_pos q] at hu hb
      have v3 := rowOk h n1 (k := 3) (by omega)
      have y9 : u.getReg .x9 = BitVec.ofNat 64 (T.row c) := (hu.keep .x9).trans ((k3 _ (by decide)).trans hA.2)
      have w3 := tab1 3 (by omega)
      rw [← ad8 _ (8 * 3), ← y9] at v3 w3
      obtain ⟨w, hw, w31, mw⟩ : ∃ w, Stp image (ad b 556) 1 6 [.x31] u w ∧ w.getReg .x31 = u.getMem (u.getReg .x9 + 24#64) ∧ ∀ a, w.getMem a = u.getMem a :=
        ⟨_, ⟨symRun_safe_reloc rd3 rfl (CodeAt.sub hc.read 5 1 (by decide)) u hu.pc (by simp only [Result.obligsSafe, rd3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact v3),
          by rw [SymState.toState_pc]; dsimp only [rd3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _⟩, rfl, fun a => rfl⟩
      exact ⟨w, 3, le_rfl, hu.trans hw [.x31], by rw [w31, mu, M3, ← hb]; exact w3, fun a => (mw a).trans ((mu a).trans (M3 a))⟩
    · rw [if_neg q] at hu hb
      exact ⟨u, 2, by omega, hu, by rw [u31, k3 _ (by decide), hE.s7, hb]; cases T.few <;> rfl, fun a => (mu a).trans (M3 a)⟩
  have y9 : s4.getReg .x9 = BitVec.ofNat 64 (T.row c) := (t4.keep .x9).trans ((k3 _ (by decide)).trans hA.2)
  obtain ⟨s5, t5, x14, x15, M5⟩ : ∃ u, Stp image (ad b 556) 2 8 [.x14, .x15] s4 u ∧ u.getReg .x14 = BitVec.ofNat 64 32 ∧ u.getReg .x15 = T.w c.log2 4 ∧ ∀ a, u.getMem a = s1.getMem a := by
    have v4 := rowOk h n1 (k := 4) (by omega)
    have w4 := tab1 4 (by omega)
    rw [← ad8 _ (8 * 4), ← y9] at v4 w4
    exact ⟨_, ⟨symRun_safe_reloc rd4 rfl (CodeAt.sub hc.read 6 2 (by decide)) s4 t4.pc (by simp only [Result.obligsSafe, rd4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact v4),
      by rw [SymState.toState_pc]; dsimp only [rd4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s4 _⟩, rfl, (M4 _).trans w4, M4⟩
  -- ms_link
  obtain ⟨s6, t6, q6, ra6, g6, m6⟩ := callS (i := 8) hc.read rfl rfl s5 t5.pc
  have q6' : s6.pc = ad b 408 := by rw [q6]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have M6 : ∀ a, s6.getMem a = s1.getMem a := fun a => (m6 a).trans (M5 a)
  have k6 : ∀ r ∉ [Reg.x1, .x14, .x15, .x31], s6.getReg r = s3.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g6 r (by simp [hr])).trans ((t5.regs r (by simp [hr])).trans (t4.regs r (by simp [hr])))
  have qC : Eqr s s6 (T.eb c) (T.eb c + 24 * es.length) := fun a a1 a2 => (M6 _).trans (low1 a (by omega))
  have qL : Eqr s s6 (T.lb c) (T.lb c + 8 * 2 ^ T.bt c) := fun a a1 a2 => (M6 _).trans (low1 a (by omega))
  have y15 : s6.getReg .x15 = T.w c.log2 4 := (g6 _ (by decide)).trans x15
  obtain ⟨s7, ⟨n7, k7, hn7, hk7, t7⟩, x30, E7, B7, S7, N7, q7, g7, o7⟩ := link_core hc h (s := s6) (i := c) (j := j) (f := 32) (B := T.lb c) (β := T.bt c) (es := es) (L := List.range j) q6' n1
    ⟨(k6 _ (by decide)).trans ((k3 _ (by decide)).trans hA.1), (k6 _ (by decide)).trans ((k3 _ (by decide)).trans hA.2)⟩ bC ((M6 _).trans (tab1 5 (by omega))) (by rw [y15]; exact lC.1) lC.2.1 lC.2.2.1
    lC.2.2.2 (Or.inl rfl) ((g6 _ (by decide)).trans x14) ((k6 _ (by decide)).trans x13) ((g6 _ (by decide)).trans ((t5.keep .x31).trans x31))
    ((k6 _ (by decide)).trans ((k3 _ (by decide)).trans r10)) (hC.ents.congr qC) rC hj (fun k hk => (List.mem_range.mp hk).trans hj) List.nodup_range (by simp)
    ((fld_congr qC hj).trans (hC.nx j hj le_rfl)) (hC.bk.congr qC qL fun k hk => (List.mem_range.mp hk).trans hj)
  rw [ra6, adEven hc.read] at q7
  have k7' : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x13, .x14, .x15, .x28, .x29, .x30, .x31], s7.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g7 r (by simp [hr])).trans ((k6 r (by simp [hr])).trans (k3 r (by simp [hr])))
  -- everything but the entries and buckets of `c`
  have far7 : ∀ a ≤ MEMORY_BYTES, (a < T.lb c ∨ T.lb c + 8 * 2 ^ T.bt c ≤ a) → (a < T.eb c ∨ T.eb c + 24 * es.length ≤ a) → s7.getMem (BitVec.ofNat 64 a) = s1.getMem (BitVec.ofNat 64 a) :=
    fun a ha a1 a2 => (o7 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [tn ha]; rcases hr with rfl | rfl
      · exact a1
      · exact a2)).trans (M6 _)
  have far7' : ∀ a < T.F + 112, (a < T.lb c ∨ T.lb c + 8 * 2 ^ T.bt c ≤ a) → (a < T.eb c ∨ T.eb c + 24 * es.length ≤ a) → s7.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
    fun a ha a1 a2 => (far7 a (by omega) a1 a2).trans (low1 a ha)
  -- the first partner
  generalize hx : (es.getD j default).v.toNat % 2 ^ T.bt c = x at *
  have hx2 : x < 2 ^ T.bt c := by rw [← hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨W, hCh⟩ := hD.bk x (by rw [bt]; exact hx2)
  rw [bt] at W hCh apL lD
  generalize hl : inB (T.bt c) es' (List.range rd) x = l at *
  have ll : ∀ k ∈ l, k < es'.length := fun k hk => by
    rw [← hl] at hk
    exact lt_of_lt_of_le (List.mem_range.mp (List.mem_filter.mp hk).1) hD.le
  have d1 : hd1 l < 2 ^ 32 := by have := hd1_lt ll; omega
  have d3 : hd1 l.reverse < 2 ^ 32 := by have := hd1_lt (l := l.reverse) (n := es'.length) (fun k hk => ll k (List.mem_reverse.mp hk)); omega
  have z2 := (k7' .x2 (by decide)).trans hE.sp
  have z8 := (k7' .x8 (by decide)).trans hA.1
  have z9 := (k7' .x9 (by decide)).trans hA.2
  have z22 := (k7' .x22 (by decide)).trans hE.s6
  have z15 : s7.getReg .x15 = T.w c.log2 4 := (g7 _ (by decide)).trans y15
  have i8 : s7.getReg .x8 >>> 1 = BitVec.ofNat 64 i := by
    rw [z8]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
  have hrow : T.row c + 64 ≤ MEMORY_BYTES := by
    have h0 := log2_lt h n1
    have h2 := h.tb
    unfold Tab.row; omega
  have w5 : s7.getMem (s7.getReg .x9 + 40#64) = T.w c.log2 5 := by
    have h0 := log2_lt h n1
    have h2 := h.tb
    have h3 := (h.tbo (T.row c + 40) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).2
    rw [z9, ad8, far7 _ (by omega) (by omega) (by omega)]; exact tab1 5 (by omega)
  obtain ⟨s8, t8, y1, y8, y9', y24, y25, M8⟩ := read5 hc (F := BitVec.ofNat 64 T.F) (S := BitVec.ofNat 64 (Tab.sa i)) (B := BitVec.ofNat 64 (T.lb d + 8 * x)) q7 z2
    (by rw [i8, z22, bv_shl_ofNat_eq _ 5 (by omega) (by omega), ad8, hs]; congr 1; omega)
    (by rw [w5, Nat.mod_eq_of_lt sh, z8, xr, z15, x30, ← lg, lD.1, ad8])
    (by rw [z9, ad8]; exact rowOk h n1 (k := 5) (by omega)) (ok (by omega) (by omega)) (by rw [ad8]; exact ok (by omega) (by omega)) (by rw [ad8]; exact ok (by omega) (by omega))
    (ok (by rw [hs]; omega) (by rw [hs]; omega) (Or.inl (by rw [hs]; omega))) (by rw [ad8]; exact ok (by rw [hs]; omega) (by rw [hs]; omega) (Or.inl (by rw [hs]; omega))) (by rw [ad8]; exact ok (by rw [hs]; omega) (by rw [hs]; omega) (Or.inl (by rw [hs]; omega)))
    (by rw [ad8]; exact ok (by rw [hs]; omega) (by rw [hs]; omega) (Or.inl (by rw [hs]; omega))) (by rw [ad8, ad8]; exact ne' (by omega) (by rw [hs]; omega) (by rw [hs]; omega))
    (by rw [ad8, ad8]; exact ne' (by omega) (by rw [hs]; omega) (by rw [hs]; omega)) (by rw [ad8, ad8]; exact ne' (by omega) (by rw [hs]; omega) (by rw [hs]; omega))
  have si := hs i
  have r136 : s7.getMem (BitVec.ofNat 64 T.F + 136#64) = s.getReg .x1 := by
    rw [ad8, far7 _ (by omega) (by omega) (by omega), m1, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have r112 : s7.getMem (BitVec.ofNat 64 T.F + 112#64) = BitVec.ofNat 64 j := by rw [ad8, far7 _ (by omega) (by omega) (by omega), m1, if_pos rfl]
  have rB : (s7.getMem (BitVec.ofNat 64 (T.lb d + 8 * x)) <<< 32) >>> 32 = BitVec.ofNat 64 (hd1 l) := by rw [far7' _ (by omega) (by omega) (by omega), W, lowHalf d1 d3]
  have r8' : s7.getMem (BitVec.ofNat 64 (Tab.sa i) + 8#64) + 1#64 = BitVec.ofNat 64 (st + 1) := by rw [ad8, far7' _ (by omega) (by omega) (by omega), w8]; exact ad8 st 1
  rw [r112, rB, r8', ad8, ad8, ad8] at M8
  have a24 : s8.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 l) := by rw [M8, if_pos rfl]
  have a16 : s8.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 j := by rw [M8, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have a8 : s8.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) := by
    rw [M8, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have far8 : ∀ a ≤ MEMORY_BYTES, (a < Tab.sa i + 8 ∨ Tab.sa i + 32 ≤ a) → s8.getMem (BitVec.ofNat 64 a) = s7.getMem (BitVec.ofNat 64 a) := fun a ha h => by
    rw [M8, if_neg (ne' ha (by omega) (by omega)), if_neg (ne' ha (by omega) (by omega)), if_neg (ne' ha (by omega) (by omega))]
  have all8 : ∀ a < T.F + 112, (a < Tab.sa i + 8 ∨ Tab.sa i + 32 ≤ a) → (a < T.lb c ∨ T.lb c + 8 * 2 ^ T.bt c ≤ a) → (a < T.eb c ∨ T.eb c + 24 * es.length ≤ a) →
      s8.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha a0 a1 a2 => (far8 a (by omega) a0).trans (far7' a ha a1 a2)
  have uC : Eqr s7 s8 (T.eb c) (T.eb c + 24 * es.length) := fun a a1 a2 => far8 a (by omega) (by omega)
  have uL : Eqr s7 s8 (T.lb c) (T.lb c + 8 * 2 ^ T.bt c) := fun a a1 a2 => far8 a (by omega) (by omega)
  have uD : Eqr s s8 (T.eb d) (T.eb d + 24 * es'.length) := fun a a1 a2 => all8 a (by omega) (by omega) (by omega) (by omega)
  have uM : Eqr s s8 (T.lb d) (T.lb d + 8 * 2 ^ T.bt d) := fun a a1 a2 => by rw [bt] at a2; exact all8 a (by omega) (by omega) (by omega) (by omega)
  have sc := hs c
  have sd := hs d
  have hw0 : s8.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n := (all8 _ (by omega) (by omega) (by omega) (by omega)).trans w0
  have f7 : ∀ k < es.length, ∀ g, fld g s6 (T.eb c) k = fld g s (T.eb c) k := fun k hk g => fld_congr qC hk
  have hrg : List.range (j + 1) = List.range j ++ [j] := List.range_succ
  refine ⟨s8.setPC (s8.getReg .x1 &&& ~~~1#64), ⟨_, _, ?_, ?_, (((((((t1.run.trans t2').trans t3).trans t4.run).trans t5.run).trans t6).trans t7).trans t8.run).trans (SafeSteps.of_ret hc.read 27 rfl s8 t8.pc)⟩,
    ⟨⟨y8.trans i8, ?_⟩, y24, ?_⟩, ?_, fun k hk => ?_, hD.congr (all8 _ (by omega) (by omega) (by omega) (by omega)) uD uM, hw0, a8, ?_, congrArg (· &&& ~~~1#64) (y1.trans r136), fun r hr => ?_, fun a ha => ?_⟩
  · omega
  · omega
  · refine y9'.trans ?_
    rw [z9, show T.row c = T.row i + 64 by rw [hcd]; exact row_kid h1 m1', ← ad8 (T.row i) 64, BitVec.add_assoc, show (BitVec.ofNat 64 64 + 18446744073709551552#64 : Word) = 0#64 by decide, BitVec.add_zero]
  · refine y25.trans ?_
    rw [far7' _ (by omega) (by omega) (by omega)]; exact w0
  · refine ⟨(all8 _ (by omega) (by omega) (by omega) (by omega)).trans hC.cnt, rC, hj, E7.congr uC, fun k hk hr => ?_, ?_⟩
    · refine (fld_congr uC hk).trans ((N7 k hk (by simp; omega)).trans ((f7 k hk 32).trans (hC.nx k hk (by omega))))
    · rw [hrg]
      exact B7.congr (n := es.length) uC uL fun k hk => by
        rcases List.mem_append.mp hk with hk | hk
        · exact (List.mem_range.mp hk).trans hj
        · rw [List.mem_singleton.mp hk]; exact hj
  · exact (fld_congr uC hk).trans ((S7 48 (Or.inr rfl) (by omega) k hk).trans (f7 k hk 48))
  · have p1 : (st + 1) % 2 = 1 ↔ st % 2 = 0 := by omega
    refine ⟨j, l, by simp only [p1], a16, a24, ?_⟩
    rw [← hdd]
    exact hCh.congr fun k hk => fld_congr uD (ll k hk)
  · by_cases c1 : r = .x1
    · rw [c1]; exact y1.trans r136
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (t8.regs r (by simp [hr, c1])).trans (k7' r (by simp [hr, c1]))
  · have b1 := ha (T.F + 112, T.F + 120) (by simp)
    have b2 := ha (T.F + 136, T.F + 144) (by simp)
    have b3 := ha (T.eb c, T.eb c + 24 * es.length) (by simp)
    have b4 := ha (T.lb c, T.lb c + 8 * 2 ^ T.bt c) (by simp)
    have b5 := ha (Tab.sa i + 8, Tab.sa i + 32) (by simp)
    dsimp only at b1 b2 b3 b4 b5
    have e8 : s8.getMem a = s7.getMem a := by
      rw [M8, if_neg, if_neg, if_neg] <;> rintro rfl <;> rw [tn (by omega)] at b5 <;> omega
    have e7 : s7.getMem a = s1.getMem a := (o7 a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact b4
      · exact b3)).trans (M6 a)
    refine (e8.trans e7).trans ?_
    rw [m1, if_neg, if_neg]
    · rintro rfl; rw [tn (by omega)] at b2; omega
    · rintro rfl; rw [tn (by omega)] at b1; omega

/-- **`ms_read`.** -/
theorem read_spec (hc : SrAt image b) (h : TabOK T) : ReadSpec image b T := by
  intro s i c d st j rd n es es' hpc hE h1 h2 hcd hdd hA r10 w0 w8 hC hj hD
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := read_specB hc h s i c d st j rd n es es' hpc hE h1 h2 hcd hdd hA r10 w0 w8 hC.k hj hD.k
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨n1, n2, -, -, -, apE, -⟩ := sib h h1 h2 st
  rw [← hcd, ← hdd] at apE
  rw [← hcd] at n1
  rw [← hdd] at n2
  have eD := h.eb d n2
  have lC := h.lb c n1
  have rC := hC.room
  have rD := hD.room
  have F0 := h.F.2.1
  have t2 := h.tip0.2
  have si : Tab.sa i = 0x110000 + 32 * i := rfl
  have uD : Eqr s t (T.eb d) (T.eb d + 24 * es'.length) := Eqr.of_out a9.2.2 (by omega) (by simp; omega)
  exact ⟨t, a1, a2, ⟨a3.cnt, a3.room, a3.le, a3.ents, a3.nx, fun k hk => by rw [a4 k hk]; exact hC.us k hk, a3.bk⟩,
    ⟨a5.cnt, a5.room, a5.le, a5.ents, a5.nx, fun k hk => by rw [fld_congr uD hk]; exact hD.us k hk, a5.bk⟩, a6, a7, a8, a9⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
