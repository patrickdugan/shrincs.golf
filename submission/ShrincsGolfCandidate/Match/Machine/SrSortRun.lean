import ShrincsGolfCandidate.Match.Machine.SrSortBlk

/-! # Tree search: the merge loops of the sort in `ms_twins` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Words, steps, arrays -/

private theorem _m_pad : MEMORY_BYTES = 0x1000000 := rfl
theorem tn {x : Nat} (h : x ≤ MEMORY_BYTES) : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h; omega)
theorem ok {x : Nat} (h8 : x % 8 = 0) (h : x + 8 ≤ MEMORY_BYTES) (hs : x < 0xe00000 ∨ 0xe10000 ≤ x := by simp only [MEMORY_BYTES] at *; omega) : Ok (BitVec.ofNat 64 x) :=
  safeAccessValid_of_align8 h8 h hs
theorem ad8 (x k : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := bv_ofNat_add x k
theorem ne' {x y : Nat} (hx : x ≤ MEMORY_BYTES) (hy : y ≤ MEMORY_BYTES) (h : x ≠ y) : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h (by
  rw [← tn hx, ← tn hy, e])

theorem Stp.trans {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : MachineState} (h₁ : Stp image b n p c₁ s t) (h₂ : Stp image b m q c₂ t u) (c : List Reg)
    (k₁ : ∀ r ∈ c₁, r ∈ c := by decide) (k₂ : ∀ r ∈ c₂, r ∈ c := by decide) : Stp image b (n + m) q c s u :=
  ⟨h₁.run.trans h₂.run, h₂.pc, h₁.regs.trans h₂.regs k₁ k₂⟩

/-- The register `r` is not among those that changed. -/
theorem Stp.keep {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) (r : Reg) (hr : r ∉ cl := by decide) : t.getReg r = s.getReg r := h.regs r hr

theorem Arr.nil (s : MachineState) (a : Nat) : Arr s a [] := fun i h => absurd h (Nat.not_lt_zero i)
theorem arr_cons {s : MachineState} {a x : Nat} {l : List Nat} : Arr s a (x :: l) ↔ s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 x ∧ Arr s (a + 8) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    rw [show a + 8 + 8 * i = a + 8 * (i + 1) by ring]; exact this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact h i (by simpa using hi)
theorem arr_append {s : MachineState} : ∀ {l r : List Nat} {a : Nat}, Arr s a (l ++ r) ↔ Arr s a l ∧ Arr s (a + 8 * l.length) r
  | [], r, a => by simp [Arr.nil]
  | x :: l, r, a => by
      rw [List.cons_append, arr_cons, arr_cons, arr_append, and_assoc, List.length_cons, show a + 8 + 8 * l.length = a + 8 * (l.length + 1) by ring]

theorem Arr.same {s t : MachineState} {a : Nat} {l : List Nat} (h : Arr s a l) (hm : ∀ a, t.getMem a = s.getMem a) : Arr t a l := fun i hi => (hm _).trans (h i hi)
/-- An array apart from the one changed range. -/
theorem Arr.out {s t : MachineState} {a x y : Nat} {l : List Nat} (h : Arr s a l) (hm : MemEqOutside [(x, y)] s t) (hb : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ x ∨ y ≤ a) : Arr t a l := fun i hi => by
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]; exact h i hi

/-- The `n` entries at `eb` have the keys `K`. -/
def Ks (s : MachineState) (eb n : Nat) (K : Nat → Nat) : Prop := ∀ j < n, keyAt s eb j = K j
theorem Ks.same {s t : MachineState} {eb n : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : ∀ a, t.getMem a = s.getMem a) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt; rw [hm, hm]
theorem Ks.out {s t : MachineState} {eb n x y : Nat} {K : Nat → Nat} (h : Ks s eb n K) (hm : MemEqOutside [(x, y)] s t) (hb : eb + 24 * n ≤ MEMORY_BYTES)
    (hd : eb + 24 * n ≤ x ∨ y ≤ eb) : Ks t eb n K := fun j hj => by
  rw [← h j hj]; unfold keyAt
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]

/-- Pointers to the entries `l`. -/
abbrev ptr (eb : Nat) (l : List Nat) : List Nat := l.map fun j => eb + 24 * j

theorem memOut {s t : MachineState} {r v : Nat} {w : Word} (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then w else s.getMem a) (hr : r + 8 ≤ MEMORY_BYTES) (hv : r + 8 ≤ v) :
    MemEqOutside [(r, v)] s t := fun a ha => by
  rw [hm, if_neg]
  rintro rfl
  have := ha (r, v) (by simp)
  rw [tn (by omega)] at this; dsimp only at this; omega

/-! ### `so_step` -/

/-- The comparison of two heads. -/
theorem cmpS (hc : CodeAt image b CODE_sort) {s : MachineState} (hpc : s.pc = ad b 27) {eb n x y q e₂ : Nat} {K : Nat → Nat} (hK : Ks s eb n K) (hx : x < n) (hy : y < n)
    (h8 : eb % 8 = 0) (hb : eb + 24 * n ≤ 0xe00000) (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r16 : s.getReg .x16 = BitVec.ofNat 64 e₂) (hq : q < e₂) (he : e₂ ≤ MEMORY_BYTES)
    (r29 : s.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x)) (r30 : s.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y)) :
    ∃ t k, k ≤ 8 ∧ Stp image b k (if K x ≤ K y then 35 else 38) [.x17, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨s1, h1, m1⟩ := sS2 hc s hpc
  rw [r7, r16, tn (by omega), tn he, if_pos hq] at h1
  have k29 := (h1.keep .x29).trans r29
  have k30 := (h1.keep .x30).trans r30
  obtain ⟨s2, h2, a17, a31, m2⟩ := sS3 hc s1 h1.pc (by rw [k29]; exact ok (by omega) (by omega)) (by rw [k30]; exact ok (by omega) (by omega))
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have kx := hK x hx
  have ky := hK y hy
  unfold keyAt at kx ky
  have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
  have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
  rw [k29, k30, m1, m1] at h2
  rw [k29, m1] at a17
  rw [k30, m1] at a31
  by_cases c1 : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat
  · rw [if_pos c1] at h2
    refine ⟨s2, 4, by omega, ?_, m12⟩
    rw [if_pos (by omega)]
    exact h1.trans h2 [.x17, .x31]
  rw [if_neg c1] at h2
  obtain ⟨s3, h3, m3⟩ := sS4 hc s2 h2.pc
  rw [a17, a31] at h3
  by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
  · rw [if_pos c2] at h3
    have c2' := congrArg BitVec.toNat c2
    have j29 := ((h2.trans h3 [.x17, .x31]).keep .x29).trans k29
    have j30 := ((h2.trans h3 [.x17, .x31]).keep .x30).trans k30
    obtain ⟨s4, h4, m4⟩ := sS5 hc s3 h3.pc (by rw [j29, ad8]; exact ok (by omega) (by omega)) (by rw [j30, ad8]; exact ok (by omega) (by omega))
    rw [j29, j30, ad8, ad8, m3, m12, m3, m12] at h4
    refine ⟨s4, 8, by omega, ?_, fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩
    have e : (if K x ≤ K y then 35 else 38) = if (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat then 38 else 35 := by
      split_ifs <;> omega
    rw [e]
    exact ((h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]).trans h4 [.x17, .x31]
  · rw [if_neg c2] at h3
    have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat := fun e => c2 (BitVec.eq_of_toNat_eq e)
    refine ⟨s3, 5, by omega, ?_, fun a => (m3 a).trans (m12 a)⟩
    rw [if_neg (by omega)]
    exact (h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]

/-- Registers of `so_step`. -/
abbrev clS : List Reg := [.x6, .x7, .x17, .x28, .x29, .x30, .x31]

/-- One entry from the left run to the output. -/
theorem putL (hc : CodeAt image b CODE_sort) {s : MachineState} (hpc : s.pc = ad b 35) {p r z : Nat} (r6 : s.getReg .x6 = BitVec.ofNat 64 p) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ 0xe00000) :
    ∃ t, Stp image b 5 (if r + 8 < z then 24 else 42) [.x6, .x28] s t ∧ t.getReg .x6 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x29 else s.getMem a := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨s1, h1, a6, m1⟩ := sL hc s hpc (by rw [r28]; exact ok h8 (by omega))
  obtain ⟨s2, h2, a28, m2⟩ := sQ hc s1 h1.pc
  rw [h1.keep .x28, h1.keep .x13, r28, r13, ad8, tn (by omega), tn (by omega)] at h2
  exact ⟨s2, h1.trans h2 _, by rw [h2.keep .x6, a6, r6, ad8], by rw [a28, h1.keep .x28, r28, ad8], fun a => by rw [m2, m1, r28]⟩

/-- One entry from the right run to the output. -/
theorem putR (hc : CodeAt image b CODE_sort) {s : MachineState} (hpc : s.pc = ad b 38) {q r z : Nat} (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ 0xe00000) :
    ∃ t, Stp image b 4 (if r + 8 < z then 24 else 42) [.x7, .x28] s t ∧ t.getReg .x7 = BitVec.ofNat 64 (q + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x30 else s.getMem a := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨s1, h1, a7, a28, m1⟩ := sRt hc s hpc (by rw [r28]; exact ok h8 (by omega))
  rw [r28, r13, ad8, tn (by omega), tn (by omega)] at h1
  exact ⟨s1, h1, by rw [a7, r7, ad8], by rw [a28, r28, ad8], fun a => by rw [m1, r28]⟩

/-- What `so_step` needs: the rests `L`, `R` of two runs at `p`, `q`, and the output place `r`. -/
structure StI (s : MachineState) (eb n : Nat) (K : Nat → Nat) (L R : List Nat) (p q r : Nat) : Prop where
  r6 : s.getReg .x6 = BitVec.ofNat 64 p
  r15 : s.getReg .x15 = BitVec.ofNat 64 (p + 8 * L.length)
  r7 : s.getReg .x7 = BitVec.ofNat 64 q
  r16 : s.getReg .x16 = BitVec.ofNat 64 (q + 8 * R.length)
  r28 : s.getReg .x28 = BitVec.ofNat 64 r
  r13 : s.getReg .x13 = BitVec.ofNat 64 (r + 8 * (L.length + R.length))
  aL : Arr s p (ptr eb L)
  aR : Arr s q (ptr eb R)
  nL : ∀ x ∈ L, x < n
  nR : ∀ x ∈ R, x < n
  ks : Ks s eb n K
  p8 : p % 8 = 0
  q8 : q % 8 = 0
  r8 : r % 8 = 0
  e8 : eb % 8 = 0
  pb : p + 8 * L.length + 8 ≤ 0xe00000
  qb : q + 8 * R.length + 8 ≤ 0xe00000
  rb : r + 8 * (L.length + R.length) ≤ 0xe00000
  eB : eb + 24 * n ≤ 0xe00000
  dp : p + 8 * L.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ p
  dq : q + 8 * R.length ≤ r ∨ r + 8 * (L.length + R.length) ≤ q
  de : eb + 24 * n ≤ r ∨ r + 8 * (L.length + R.length) ≤ eb

/-- The left head `x` is the next output. -/
theorem StI.left {s u t : MachineState} {eb n p q r x : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K (x :: L) R p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t6 : t.getReg .x6 = BitVec.ofNat 64 (p + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R (p + 8) q (r + 8) := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have k : ∀ r ∈ [Reg.x15, .x7, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (x :: L).length = L.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h15 h13 pb rb dp dq de
  exact ⟨t6, by rw [k _ (by simp), h15]; congr 1; omega, by rw [k _ (by simp), h7], by rw [k _ (by simp), h16], t28, by rw [k _ (by simp), h13]; congr 1; omega,
    ((arr_cons.mp aL).2).out hm (by simp; omega) (by simp; omega), aR.out hm (by simp; omega) (by simp; omega), fun y hy => nL y (List.mem_cons_of_mem _ hy), nR,
    ks.out hm (by have := _m_pad; omega) (by omega), by omega, q8, by omega, e8, by omega, qb, by omega, eB, by omega, by omega, by omega⟩

/-- The right head `y` is the next output. -/
theorem StI.right {s u t : MachineState} {eb n p q r y : Nat} {K : Nat → Nat} {L R : List Nat} (h : StI s eb n K L (y :: R) p q r) {c₁ c₂ : List Reg}
    (g₁ : RegsPreserved c₁ s u) (g₂ : RegsPreserved c₂ u t) (d₁ : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], r ∉ c₁ ∧ r ∉ c₂) (t7 : t.getReg .x7 = BitVec.ofNat 64 (q + 8))
    (t28 : t.getReg .x28 = BitVec.ofNat 64 (r + 8)) (hm : MemEqOutside [(r, r + 8)] s t) : StI t eb n K L R p (q + 8) (r + 8) := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have k : ∀ r ∈ [Reg.x15, .x6, .x16, .x13], t.getReg r = s.getReg r := fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
  have hl : (y :: R).length = R.length + 1 := rfl
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h
  rw [hl] at h16 h13 qb rb dp dq de
  exact ⟨by rw [k _ (by simp), h6], by rw [k _ (by simp), h15], t7, by rw [k _ (by simp), h16]; congr 1; omega, t28, by rw [k _ (by simp), h13]; congr 1; omega,
    aL.out hm (by simp; omega) (by simp; omega), ((arr_cons.mp aR).2).out hm (by simp; omega) (by simp; omega), nL, fun y hy => nR y (List.mem_cons_of_mem _ hy),
    ks.out hm (by have := _m_pad; omega) (by omega), p8, by omega, by omega, e8, pb, by omega, by omega, eB, by omega, by omega, by omega⟩

/-- One round of `so_step`: the head `m` of the merge goes to `r`, the rests are `L'`, `R'`. -/
theorem stepS (hc : CodeAt image b CODE_sort) {s : MachineState} {eb n p q r : Nat} {K : Nat → Nat} {L R : List Nat} (hpc : s.pc = ad b 24) (h : StI s eb n K L R p q r)
    (hne : 0 < L.length + R.length) :
    ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
      StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have h' := h
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h'
  obtain ⟨u, hu, a29, a30, mu⟩ := sS1 hc s hpc (by rw [h6]; exact ok p8 (by omega)) (by rw [h7]; exact ok q8 (by omega))
  rw [h6, h15, tn (by omega), tn (by omega)] at hu
  rw [h6] at a29
  rw [h7] at a30
  -- the two ways out, from a state `v` that has made its choice
  have goL : ∀ x L₁ v k, L = x :: L₁ → Stp image b k 35 [.x17, .x29, .x30, .x31] s v → k ≤ 11 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x) →
      mrg K L R = x :: mrg K L₁ R → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro x L₁ v k rfl hv hk mv v29 hmr
    have hl : (x :: L₁).length = L₁.length + 1 := rfl
    obtain ⟨t, ht, t6, t28, mt⟩ := putL hc hv.pc ((hv.keep .x6).trans h6) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x29) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 5, x, L₁, R, p + 8, q, by omega, ?_, hmr, by omega, h.left hv.regs ht.regs (by decide) t6 t28 hm, by rw [mt, if_pos rfl, v29], hm⟩
    have e : (if 0 < L₁.length + R.length then 24 else 42) = if r + 8 < r + 8 * ((x :: L₁).length + R.length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  have goR : ∀ y R₁ v k, R = y :: R₁ → Stp image b k 38 [.x17, .x29, .x30, .x31] s v → k ≤ 12 → (∀ a, v.getMem a = s.getMem a) → v.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y) →
      mrg K L R = y :: mrg K L R₁ → ∃ t k m L' R' p' q', k ≤ 16 ∧ Stp image b k (if 0 < L'.length + R'.length then 24 else 42) clS s t ∧ mrg K L R = m :: mrg K L' R' ∧
        L.length + R.length = L'.length + R'.length + 1 ∧ StI t eb n K L' R' p' q' (r + 8) ∧ t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro y R₁ v k rfl hv hk mv v30 hmr
    have hl : (y :: R₁).length = R₁.length + 1 := rfl
    obtain ⟨t, ht, t7, t28, mt⟩ := putR hc hv.pc ((hv.keep .x7).trans h7) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x30) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 4, y, L, R₁, p, q + 8, by omega, ?_, hmr, by omega, h.right hv.regs ht.regs (by decide) t7 t28 hm, by rw [mt, if_pos rfl, v30], hm⟩
    have e : (if 0 < L.length + R₁.length then 24 else 42) = if r + 8 < r + 8 * (L.length + (y :: R₁).length) then 24 else 42 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  rcases hL : L with _ | ⟨x, L₁⟩
  · rcases hR : R with _ | ⟨y, R₁⟩
    · subst hL hR; simp at hne
    · rw [← hL, ← hR]
      rw [if_neg (by subst hL; simp)] at hu
      have a0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      exact goR y R₁ u 3 hR ⟨hu.run, hu.pc, hu.regs.mono (by decide)⟩ (by omega) mu (a30.trans a0) (by rw [hL, hR, mrg_nil_left, mrg_nil_left])
  · have x0 := (arr_cons.mp (by rw [hL] at aL; exact aL)).1
    have hl : L.length = L₁.length + 1 := by rw [hL]; rfl
    rw [if_pos (by omega)] at hu
    rcases hR : R with _ | ⟨y, R₁⟩
    · rw [← hL, ← hR]
      obtain ⟨v, hv, mv⟩ := sS2 hc u hu.pc
      rw [hu.keep .x7, hu.keep .x16, h7, h16, tn (by omega), tn (by omega), if_neg (by rw [hR]; simp)] at hv
      exact goL x L₁ v 4 hL (hu.trans hv _) (by omega) (fun a => (mv a).trans (mu a)) ((hv.keep .x29).trans (a29.trans x0)) (by rw [hL, hR, mrg_nil_right, mrg_nil_right])
    · rw [← hL, ← hR]
      have y0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      have hr : R.length = R₁.length + 1 := by rw [hR]; rfl
      obtain ⟨v, k, hk, hv, mv⟩ := cmpS hc hu.pc (ks.same mu) (nL x (by simp [hL])) (nR y (by simp [hR])) e8 eB ((hu.keep .x7).trans h7) ((hu.keep .x16).trans h16) (by omega) (by omega)
        (a29.trans x0) (a30.trans y0)
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
      have hmr := mrg_cons K x y L₁ R₁
      rw [← hL, ← hR] at hmr
      by_cases c : K x ≤ K y
      · rw [if_pos c] at hv hmr
        exact goL x L₁ v (3 + k) hL (hu.trans hv _) (by omega) mv' ((hv.keep .x29).trans (a29.trans x0)) hmr
      · rw [if_neg c] at hv hmr
        exact goR y R₁ v (3 + k) hR (hu.trans hv _) (by omega) mv' ((hv.keep .x30).trans (a30.trans y0)) hmr

/-- **`so_step`.** The merge of the two runs goes to `r`. -/
theorem mergeS (hc : CodeAt image b CODE_sort) {eb n : Nat} {K : Nat → Nat} : ∀ (N : Nat) {s : MachineState} {p q r : Nat} {L R : List Nat}, L.length + R.length = N + 1 → s.pc = ad b 24 →
    StI s eb n K L R p q r → ∃ t k, k ≤ 16 * (N + 1) ∧ Stp image b k 42 clS s t ∧ Arr t r (ptr eb (mrg K L R)) ∧ MemEqOutside [(r, r + 8 * (N + 1))] s t := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  intro N
  induction N with
  | zero =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, -, hw, ho⟩ := stepS hc hpc h (by omega)
    rw [if_neg (by omega)] at ht
    have e := List.eq_nil_of_length_eq_zero (l := mrg K L' R') (by rw [mrg_length]; omega)
    refine ⟨t, k, by omega, ht, ?_, ho⟩
    rw [hm, e]; exact arr_cons.mpr ⟨hw, Arr.nil _ _⟩
  | succ N ih =>
    intro s p q r L R hN hpc h
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, hi, hw, ho⟩ := stepS hc hpc h (by omega)
    have rb := h.rb
    rw [if_pos (by omega)] at ht
    obtain ⟨u, k', hk', hu, ha, ho'⟩ := ih (by omega) ht.pc hi
    refine ⟨u, k + k', by omega, ht.trans hu clS, ?_, fun a ha => ?_⟩
    · rw [hm]
      refine arr_cons.mpr ⟨?_, ha⟩
      rw [ho' _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact hw
    · have h0 := ha _ (List.mem_singleton.mpr rfl)
      dsimp only at h0
      rw [ho' a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega), ho a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega)]

end ShrincsGolfCandidate.S2769.Machine.Sr
