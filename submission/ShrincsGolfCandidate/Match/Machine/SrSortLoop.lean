import ShrincsGolfCandidate.Match.Machine.SrSortRun

/-! # Tree search: the passes of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- Two arrays for `m` pointers (one word more must be memory) and `m` entries, apart from each other. -/
structure Geo (a c eb m : Nat) : Prop where
  a8 : a % 8 = 0
  c8 : c % 8 = 0
  e8 : eb % 8 = 0
  ab : a + 8 * m + 8 ≤ 0xe00000
  cb : c + 8 * m + 8 ≤ 0xe00000
  eB : eb + 24 * m ≤ 0xe00000
  ac : a + 8 * m ≤ c ∨ c + 8 * m ≤ a
  ae : a + 8 * m ≤ eb ∨ eb + 24 * m ≤ a
  ce : c + 8 * m ≤ eb ∨ eb + 24 * m ≤ c

theorem Geo.swap {a c eb m : Nat} (h : Geo a c eb m) : Geo c a eb m := ⟨h.c8, h.a8, h.e8, h.cb, h.ab, h.eB, h.ac.symm, h.ce, h.ae⟩

theorem outMono {s t : MachineState} {x y x' y' : Nat} (h : MemEqOutside [(x, y)] s t) (h1 : x' ≤ x) (h2 : y ≤ y') : MemEqOutside [(x', y')] s t := fun a ha =>
  h a fun r hr => by have := ha _ (List.mem_singleton.mpr rfl); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega

/-- `so_run` to `so_step`: the bounds of the two runs. -/
theorem headS (hc : CodeAt image b CODE_sort) {s : MachineState} {a c lo w m : Nat} (hpc : s.pc = ad b 11) (r5 : s.getReg .x5 = BitVec.ofNat 64 (8 * lo)) (r14 : s.getReg .x14 = BitVec.ofNat 64 (8 * w))
    (r12 : s.getReg .x12 = BitVec.ofNat 64 (8 * m)) (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (hw : w < m) (hlo : lo < m)
    (hm : 32 * m ≤ 4 * MEMORY_BYTES) :
    ∃ t k, k ≤ 13 ∧ Stp image b k 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧ t.getReg .x5 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ t.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo) ∧
      t.getReg .x7 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧ t.getReg .x13 = BitVec.ofNat 64 (c + 8 * min (lo + 2 * w) m) ∧ t.getReg .x15 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧
      t.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) ∧ t.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo) ∧ ∀ x, t.getMem x = s.getMem x := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have tl : ∀ x, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x h => bv_ofNat_toNat_of_lt h
  have p1 : ∃ t k, k ≤ 3 ∧ Stp image b k 14 [.x15] s t ∧ t.getReg .x15 = BitVec.ofNat 64 (8 * min (lo + w) m) ∧ ∀ x, t.getMem x = s.getMem x := by
    obtain ⟨t, h, e, mt⟩ := sR1 hc s hpc
    rw [r5, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [r5, r14, ad8] at e
    by_cases g : 8 * lo + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨t, 2, by omega, h, by rw [e]; congr 1; omega, mt⟩
    · rw [if_neg g] at h
      obtain ⟨u, h', e', mu⟩ := sR2 hc t h.pc
      exact ⟨u, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, r12]; congr 1; omega, fun x => (mu x).trans (mt x)⟩
  obtain ⟨t, k, hk, ht, t15, mt⟩ := p1
  have p2 : ∃ u k, k ≤ 3 ∧ Stp image b k 17 [.x16] t u ∧ u.getReg .x16 = BitVec.ofNat 64 (8 * min (lo + 2 * w) m) ∧ ∀ x, u.getMem x = t.getMem x := by
    obtain ⟨u, h, e, mu⟩ := sR3 hc t ht.pc
    rw [t15, ht.keep .x14, ht.keep .x12, r14, r12, ad8, tl _ (by omega), tl _ (by omega)] at h
    rw [t15, ht.keep .x14, r14, ad8] at e
    by_cases g : 8 * min (lo + w) m + 8 * w < 8 * m
    · rw [if_pos g] at h
      exact ⟨u, 2, by omega, h, by rw [e]; congr 1; omega, mu⟩
    · rw [if_neg g] at h
      obtain ⟨v, h', e', mv⟩ := sR4 hc u h.pc
      exact ⟨v, 3, le_rfl, h.trans h' _, by rw [e', h.keep .x12, ht.keep .x12, r12]; congr 1; omega, fun x => (mv x).trans (mu x)⟩
  obtain ⟨u, k', hk', hu, u16, mu⟩ := p2
  have j := ht.trans hu [.x15, .x16]
  obtain ⟨v, hv, v5, v6, v7, v13, v15, v16, v28, mv⟩ := sR5 hc u hu.pc
  have u15 := (hu.keep .x15).trans t15
  have u10 := (j.keep .x10).trans r10
  have u11 := (j.keep .x11).trans r11
  have u5 := (j.keep .x5).trans r5
  exact ⟨v, k + k' + 7, by omega, j.trans hv _, by rw [v5, u16], by rw [v6, u10, u5, ad8], by rw [v7, u10, u15, ad8], by rw [v13, u11, u16, ad8], by rw [v15, u10, u15, ad8],
    by rw [v16, u10, u16, ad8], by rw [v28, u11, u5, ad8], fun x => (mv x).trans ((mu x).trans (mt x))⟩

/-- Registers of `so_run`. -/
abbrev clR : List Reg := [.x5, .x6, .x7, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_run`.** The runs of length `w` in the rest `l` are merged in pairs. -/
theorem runS (hc : CodeAt image b CODE_sort) {a c eb m w : Nat} {K : Nat → Nat} (g : Geo a c eb m) (hw : 0 < w) (hwm : w < m) : ∀ (C : Nat) {s : MachineState} {lo : Nat} {l : List Nat},
    l.length ≤ 2 * w * C → 0 < l.length → lo + l.length = m → s.pc = ad b 11 → s.getReg .x5 = BitVec.ofNat 64 (8 * lo) → s.getReg .x14 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x11 = BitVec.ofNat 64 c → Arr s (a + 8 * lo) (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K →
    Runs K w l → ∃ t k l', k ≤ 16 * l.length + 14 * C ∧ Stp image b k 43 clR s t ∧ Arr t (c + 8 * lo) (ptr eb l') ∧ l'.Perm l ∧ Runs K (2 * w) l' ∧
      MemEqOutside [(c + 8 * lo, c + 8 * m)] s t := by
  intro C
  induction C with
  | zero => intro s lo l h1 h2; rw [Nat.mul_zero] at h1; omega
  | succ C ih =>
    intro s lo l h1 h2 h3 hpc r5 r14 r12 r10 r11 hA hl hK hR
    have hMB : MEMORY_BYTES = 0x1000000 := rfl
    obtain ⟨a8, c8, e8, ab, cb, eB, ac, ae, ce⟩ := g
    obtain ⟨s1, k1, hk1, t1, u5, u6, u7, u13, u15, u16, u28, m1⟩ := headS hc hpc r5 r14 r12 r10 r11 hwm (by omega) (by omega)
    generalize hLd : l.take w = L at *
    generalize hRd : (l.drop w).take w = R' at *
    generalize hTd : l.drop (2 * w) = T at *
    have eL : L.length = min w l.length := by rw [← hLd, List.length_take]
    have eR : R'.length = min w (l.length - w) := by rw [← hRd, List.length_take, List.length_drop]
    have eT : T.length = l.length - 2 * w := by rw [← hTd, List.length_drop]
    have e0 : l = L ++ (R' ++ T) := by
      rw [← hLd, ← hRd, ← hTd, show 2 * w = w + w by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hA' := hA
    rw [e0, ptr, List.map_append, List.map_append, arr_append, arr_append] at hA'
    obtain ⟨aL, aR, aT⟩ := hA'
    simp only [List.length_map] at aR aT
    have st : StI s1 eb m K L R' (a + 8 * lo) (a + 8 * lo + 8 * L.length) (c + 8 * lo) :=
      ⟨u6, by rw [u15]; congr 1; omega, by rw [u7]; congr 1; omega, by rw [u16]; congr 1; omega, u28, by rw [u13]; congr 1; omega, aL.same m1, aR.same m1,
        fun x hx => hl x (by rw [e0]; simp [hx]), fun x hx => hl x (by rw [e0]; simp [hx]), hK.same m1, by omega, by omega, by omega, e8, by omega, by omega, by omega, eB,
        by omega, by omega, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N, L.length + R'.length = N + 1 := ⟨L.length + R'.length - 1, by omega⟩
    obtain ⟨s2, k2, hk2, t2, a2, o2⟩ := mergeS hc N hN t1.pc st
    obtain ⟨s3, t3, m3⟩ := sE hc s2 t2.pc
    have j2 := t1.trans t2 clR
    have hM : MEMORY_BYTES = 2 ^ 24 := rfl
    rw [t2.keep .x5, u5, j2.keep .x12, r12, tn (by omega), tn (by omega)] at t3
    have j3 := j2.trans t3 clR
    have o3 : MemEqOutside [(c + 8 * lo, c + 8 * lo + 8 * (N + 1))] s s3 := fun x hx => by rw [m3, o2 x hx, m1]
    have hMs := mrg_srt hR.fst hR.snd
    rw [hLd, hRd] at hMs
    have hMl := mrg_length K L R'
    by_cases c3 : 2 * w < l.length
    · rw [if_pos (by omega)] at t3 j3
      have q : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], s3.getReg r = s.getReg r := fun r hr => j3.regs r (by revert r; decide)
      have hRT := hR.rest
      rw [hTd] at hRT
      have eN : N + 1 = 2 * w := by omega
      obtain ⟨t, k, l', hk, ht, al, pl, rl, ol⟩ := ih (s := s3) (lo := lo + 2 * w) (l := T) (by rw [eT]; rw [Nat.mul_succ] at h1; omega) (by omega) (by omega) t3.pc
        (by rw [t3.keep .x5, t2.keep .x5, u5]; congr 1; omega) (by rw [q _ (by simp), r14]) (by rw [q _ (by simp), r12]) (by rw [q _ (by simp), r10]) (by rw [q _ (by simp), r11])
        (by
          have := aT.out o3 (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
          rwa [show a + 8 * lo + 8 * L.length + 8 * R'.length = a + 8 * (lo + 2 * w) by omega] at this)
        (fun x hx => hl x (by rw [e0]; simp [hx])) (hK.out o3 (by have : MEMORY_BYTES = 2 ^ 24 := rfl; omega) (by omega)) hRT
      refine ⟨t, k1 + k2 + 1 + k, mrg K L R' ++ l', by omega, j3.trans ht clR, ?_, ?_, Runs.cons hMs rl (Or.inl (by omega)), fun x hx => ?_⟩
      · rw [ptr, List.map_append, arr_append]
        refine ⟨Arr.out (a2.same m3) ol (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega), ?_⟩
        rw [List.length_map, show c + 8 * lo + 8 * (mrg K L R').length = c + 8 * (lo + 2 * w) by omega]; exact al
      · rw [e0, ← List.append_assoc]; exact (mrg_perm K L R').append pl
      · rw [outMono ol (by omega) le_rfl x hx, outMono o3 le_rfl (by omega) x hx]
    · rw [if_neg (by omega)] at j3
      have T0 : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨s3, k1 + k2 + 1, mrg K L R', by omega, j3, a2.same m3, ?_, ?_, outMono o3 le_rfl (by omega)⟩
      · rw [e0, T0, List.append_nil]; exact mrg_perm K L R'
      · have := Runs.cons (w := 2 * w) (r := []) hMs (fun k => by simp [Srt]) (Or.inr ⟨by omega, rfl⟩)
        rwa [List.append_nil] at this

/-- Registers of `so_pass`. -/
abbrev clP : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- **`so_pass`.** After at most `p` passes the pointers are sorted, in one of the two arrays. `R` bounds the number of runs. -/
theorem passS (hc : CodeAt image b CODE_sort) {eb m : Nat} {K : Nat → Nat} : ∀ (p : Nat) {s : MachineState} {a c w R : Nat} {l : List Nat}, Geo a c eb m → 0 < w → w ≤ 2 * m → m ≤ w * 2 ^ p →
    m ≤ w * R → l.length = m → s.pc = ad b 9 → s.getReg .x14 = BitVec.ofNat 64 (8 * w) → s.getReg .x12 = BitVec.ofNat 64 (8 * m) → s.getReg .x10 = BitVec.ofNat 64 a →
    s.getReg .x11 = BitVec.ofNat 64 c → Arr s a (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K → Runs K w l →
    ∃ t k l' a', k ≤ p * (16 * m + 21) + 14 * R + 1 ∧ Stp image b k 48 clP s t ∧ (a' = a ∨ a' = c) ∧ t.getReg .x10 = BitVec.ofNat 64 a' ∧ Arr t a' (ptr eb l') ∧ l'.Perm l ∧ Srt K l' ∧
      Ks t eb m K ∧ MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s t := by
  intro p
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction p with
  | zero =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), if_neg (by simp at hp; omega)] at ht
    exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by simp at hp; omega), hK.same mt,
      fun x _ => mt x⟩
  | succ p ih =>
    intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab
    have cb := g.cb
    obtain ⟨t, ht, mt⟩ := sP hc s hpc
    rw [r14, r12, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at ht
    by_cases c1 : w < m
    · rw [if_pos (by omega)] at ht
      obtain ⟨u, hu, u5, mu⟩ := sP2 hc t ht.pc
      have j1 := ht.trans hu clP
      have h1 : m ≤ 2 * w * ((R + 1) / 2) := by
        rcases Nat.even_or_odd' R with ⟨z, rfl | rfl⟩
        · rw [show (2 * z + 1) / 2 = z by omega]; nlinarith
        · rw [show (2 * z + 1 + 1) / 2 = z + 1 by omega]; nlinarith
      have q1 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], u.getReg r = s.getReg r := fun r hr => (hu.regs r (by revert r; decide)).trans (ht.regs r (by simp))
      obtain ⟨v, k, l', hk, hv, av, pv, rv, ov⟩ := runS hc g hw c1 ((R + 1) / 2) (s := u) (lo := 0) (l := l) (by omega) (by omega) (by omega) hu.pc u5 (by rw [q1 _ (by simp), r14])
        (by rw [q1 _ (by simp), r12]) (by rw [q1 _ (by simp), r10]) (by rw [q1 _ (by simp), r11]) ((hA.same mt).same mu) hn ((hK.same mt).same mu) hr
      obtain ⟨y, hy, y10, y11, y14, my⟩ := sW hc v hv.pc
      have q2 : ∀ r ∈ [Reg.x14, .x12, .x10, .x11], v.getReg r = s.getReg r := fun r hr => (hv.regs r (by revert r; decide)).trans (q1 r hr)
      have oy : MemEqOutside [(c, c + 8 * m)] s y := fun x hx => by rw [my, ov x hx, mu, mt]
      obtain ⟨z, k', l2, a', hk', hz, ha', z10, az, pz, sz, kz, oz⟩ := ih (s := y) (a := c) (c := a) (w := 2 * w) (R := (R + 1) / 2) (l := l') g.swap (by omega) (by omega)
        (by rw [Nat.pow_succ] at hp; nlinarith) h1 (by rw [pv.length_eq, hl]) hy.pc
        (by rw [y14, q2 _ (by simp), r14, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; omega)
        (by rw [hy.keep .x12, q2 _ (by simp), r12]) (by rw [y10, q2 _ (by simp), r11]) (by rw [y11, q2 _ (by simp), r10]) (av.same my) (fun x hx => hn x (pv.mem_iff.mp hx))
        (hK.out oy (by have := g.eB; unfold MEMORY_BYTES; omega) g.ce.symm) rv
      refine ⟨z, 1 + 1 + k + 5 + k', l2, a', ?_, ((j1.trans hv clP).trans hy clP).trans hz clP, ha'.symm, z10, az, pz.trans pv, sz, kz, fun x hx => ?_⟩
      · rw [hl] at hk; rw [Nat.succ_mul]; omega
      · rw [oz x (fun r hr => hx r (by simp at hr ⊢; tauto)), oy x (fun r hr => hx r (by simp at hr ⊢; tauto))]
    · rw [if_neg (by omega)] at ht
      exact ⟨t, 1, l, a, by omega, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, Or.inl rfl, (ht.keep .x10).trans r10, hA.same mt, List.Perm.refl _, hr.srt (by omega), hK.same mt,
        fun x _ => mt x⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
