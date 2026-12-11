import ShrincsGolfCandidate.Match.Machine.SrSortLoop
import Mathlib.Data.Nat.Log

/-! # Tree search: `ms_twins` marks the entries whose value occurs twice (`sort_spec`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-! ### Marks -/

/-- The twin bit of the last word of an entry. -/
abbrev tbit : Word := 1#64 <<< 48

/-- Setting byte 6 of a word to 1 (what `sb x17, 22(ptr)` writes). -/
abbrev setTbit (w : Word) : Word := replaceByte w 6 1#8

theorem setTbit_idem (w : Word) : setTbit (setTbit w) = setTbit w := by
  unfold setTbit replaceByte
  change ((w &&& ~~~((255#64 : Word) <<< 48) ||| (1#64 <<< 48)) &&& ~~~((255#64 : Word) <<< 48) ||| (1#64 <<< 48)) =
         (w &&& ~~~((255#64 : Word) <<< 48) ||| (1#64 <<< 48))
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_self,
      show (1#64 <<< 48 : Word) &&& ~~~((255#64 : Word) <<< 48) = 0#64 from by decide, BitVec.or_zero]

theorem setTbit_eq_or_tbit (w : Word) (h : w.toNat / 2 ^ 48 % 256 < 2) : setTbit w = w ||| tbit := by
  unfold setTbit replaceByte tbit
  change (w &&& ~~~((255#64 : Word) <<< 48)) ||| (1#64 <<< 48) = w ||| (1#64 <<< 48)
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_and, Nat.testBit_or, Nat.testBit_and]
  have hm : (~~~((255#64 : Word) <<< 48)).toNat = 2 ^ 64 - 1 - 255 * 2 ^ 48 := by decide
  have hb : (1#64 <<< 48 : Word).toNat = 2 ^ 48 := by decide
  rw [hm, hb]
  by_cases hi : i < 64
  · by_cases h48 : i = 48
    · subst h48; rw [show Nat.testBit (2 ^ 48) 48 = true from by decide]; simp
    · by_cases hr : 49 ≤ i ∧ i < 56
      · have hw0 : w.toNat.testBit i = false := by
          have hd := Nat.testBit_div_two_pow (n := 48) w.toNat (i - 48)
          rw [show i - 48 + 48 = i by omega] at hd
          have hm8 := Nat.testBit_mod_two_pow (w.toNat / 2 ^ 48) 8 (i - 48)
          rw [decide_eq_true (by omega), Bool.true_and] at hm8
          rw [← hd, ← hm8]
          have : w.toNat / 2 ^ 48 % 2 ^ 8 = 0 ∨ w.toNat / 2 ^ 48 % 2 ^ 8 = 1 := by omega
          rcases this with h0 | h0 <;> rw [h0]
          · simp
          · cases h' : i - 48 with
            | zero => omega
            | succ k => simp [Nat.testBit_succ]
        rw [hw0]; simp
      · have hm1 : (2 ^ 64 - 1 - 255 * 2 ^ 48).testBit i = true := by
          have : i < 48 ∨ (56 ≤ i ∧ i < 64) := by omega
          rcases this with h1 | ⟨h1, h2⟩ <;> interval_cases i <;> decide
        rw [hm1]; simp
  · have hw0 : w.toNat.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hw0]; simp

open Classical in
/-- The only change: the entries `j < m` with `P j` get byte 6 set to 1. -/
def Mk (eb m : Nat) (P : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ w : Word, t.getMem w = if ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) then setTbit (s.getMem w) else s.getMem w

theorem Mk.refl {eb m : Nat} {P : Nat → Prop} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (hP : ∀ j, ¬ P j) : Mk eb m P s t := fun w => by
  rw [if_neg (by rintro ⟨j, -, hj, -⟩; exact hP j hj), h]

theorem Mk.trans {eb m : Nat} {P Q O : Nat → Prop} {s t u : MachineState} (h₁ : Mk eb m P s t) (h₂ : Mk eb m Q t u) (hO : ∀ j, O j ↔ P j ∨ Q j) : Mk eb m O s u := fun w => by
  have e : (∃ j < m, O j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)) ↔
      (∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)) ∨ ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) := by
    constructor
    · rintro ⟨j, hj, ho, hw⟩
      rcases (hO j).mp ho with h | h
      · exact Or.inl ⟨j, hj, h, hw⟩
      · exact Or.inr ⟨j, hj, h, hw⟩
    · rintro (⟨j, hj, ho, hw⟩ | ⟨j, hj, ho, hw⟩)
      · exact ⟨j, hj, (hO j).mpr (Or.inl ho), hw⟩
      · exact ⟨j, hj, (hO j).mpr (Or.inr ho), hw⟩
  rw [h₂ w, h₁ w]
  by_cases p : ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
  · by_cases q : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos q, if_pos p, if_pos (e.mpr (Or.inl p)), setTbit_idem]
    · rw [if_neg q, if_pos p, if_pos (e.mpr (Or.inl p))]
  · by_cases q : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos q, if_neg p, if_pos (e.mpr (Or.inr q))]
    · rw [if_neg q, if_neg p, if_neg (fun h => (e.mp h).elim p q)]

/-- A word that is not the last word of an entry keeps its value. -/
theorem Mk.other {eb m x : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hx : x ≤ MEMORY_BYTES)
    (hn : ∀ j < m, x ≠ eb + 24 * j + 16) : t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := by
  rw [h, if_neg]
  rintro ⟨j, hj, -, e⟩
  exact ne' hx (by omega) (hn j hj) e

open Classical in
theorem Mk.last {eb m j : Nat} {P : Nat → Prop} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hj : j < m) :
    t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = if P j then setTbit (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) else s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) := by
  rw [h]
  by_cases p : P j
  · rw [if_pos ⟨j, hj, p, rfl⟩, if_pos p]
  · rw [if_neg, if_neg p]
    rintro ⟨i, hi, hp, e⟩
    have : i = j := by
      by_contra hne
      exact ne' (by omega) (by omega) (by omega) e
    exact p (this ▸ hp)

theorem Mk.ks {eb m : Nat} {P : Nat → Prop} {K : Nat → Nat} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hk : Ks s eb m K) : Ks t eb m K := fun j hj => by
  rw [← hk j hj]; unfold keyAt
  rw [h.other hb (by omega) (fun i hi => by omega), h.other hb (by omega) (fun i hi => by omega)]

theorem Mk.arr {eb m a : Nat} {P : Nat → Prop} {l : List Nat} {s t : MachineState} (h : Mk eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (ha : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ eb ∨ eb + 24 * m ≤ a) (hA : Arr s a l) : Arr t a l := fun i hi => by
  rw [h.other hb (by omega) (fun j hj => by omega)]; exact hA i hi

/-- Registers of `so_twin`. -/
abbrev clT : List Reg := [.x5, .x6, .x10, .x17, .x29, .x30]

open Classical in
/-- **`so_twin`.** Equal neighbours of the rest `x :: l` get the mark. -/
theorem twinS (hc : CodeAt image b CODE_sort) {eb m : Nat} {K : Nat → Nat} (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ 0xe00000) : ∀ (l : List Nat) {s : MachineState} {x a : Nat},
    s.pc = ad b 51 → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x12 = BitVec.ofNat 64 (a + 8 * l.length) → a % 8 = 0 → a + 8 * l.length + 8 ≤ 0xe00000 →
    (a + 8 * l.length + 8 ≤ eb ∨ eb + 24 * m ≤ a) → Arr s a (ptr eb (x :: l)) → (∀ j ∈ x :: l, j < m) → (x :: l).Nodup → Ks s eb m K →
    ∃ t k, k ≤ 14 * l.length + 1 ∧ Stp image b k 65 clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: l) j then 1#64 else s.getReg .x17) ∧ Mk eb m (tw K (x :: l)) s t := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro l
  induction l with
  | nil =>
    intro s x a hpc r10 r12 _ ab _ _ _ _ _
    obtain ⟨t, ht, mt⟩ := sT1 hc s hpc
    rw [r10, r12, if_neg (by simp)] at ht
    exact ⟨t, 1, by simp, ⟨ht.run, ht.pc, ht.regs.mono (by decide)⟩, by rw [if_neg (by simp [tw]), ht.keep .x17], Mk.refl mt (fun j => by simp [tw])⟩
  | cons y l ih =>
    intro s x a hpc r10 r12 a8 ab ad hA hn hd hK
    have hl : (y :: l).length = l.length + 1 := rfl
    rw [hl] at r12 ab ad
    obtain ⟨t, ht, mt⟩ := sT1 hc s hpc
    rw [r10, r12, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    obtain ⟨x0, hA1⟩ := arr_cons.mp hA
    obtain ⟨y0, -⟩ := arr_cons.mp hA1
    dsimp only at x0 y0
    have hx : x < m := hn x (by simp)
    have hy : y < m := hn y (by simp)
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    have t10 := (ht.keep .x10).trans r10
    obtain ⟨u, hu, u10, u29, u30, mu⟩ := sT2 hc t ht.pc (by rw [t10]; exact ok a8 (by omega)) (by rw [t10, ad8]; exact ok (by omega) (by omega))
      (by rw [t10, mt, x0]; exact ok (by omega) (by omega)) (by rw [t10, ad8, mt, y0]; exact ok (by omega) (by omega))
    rw [t10, ad8, mt (BitVec.ofNat 64 a), x0, mt (BitVec.ofNat 64 (a + 8)), y0, mt, mt] at hu
    rw [t10, ad8] at u10
    rw [t10, mt, x0] at u29
    rw [t10, ad8, mt, y0] at u30
    have mu' : ∀ a, u.getMem a = s.getMem a := fun a => (mu a).trans (mt a)
    have kx := hK x hx
    have ky := hK y hy
    unfold keyAt at kx ky
    have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
    have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
    -- no mark for this pair: go on
    have goN : ∀ v k, Stp image b k 51 clT s v → k ≤ 10 → K x ≠ K y → v.getReg .x10 = BitVec.ofNat 64 (a + 8) → v.getReg .x17 = s.getReg .x17 → (∀ a, v.getMem a = s.getMem a) →
        ∃ t k, k ≤ 14 * (y :: l).length + 1 ∧ Stp image b k 65 clT s t ∧ t.getReg .x17 = (if ∃ j, tw K (x :: y :: l) j then 1#64 else s.getReg .x17) ∧ Mk eb m (tw K (x :: y :: l)) s t := by
      intro v k hv hk hne v10 v17 mv
      obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := v) (x := y) (a := a + 8) hv.pc v10 (by rw [hv.keep .x12, r12]; congr 1; omega) (by omega) (by omega) (by omega)
        (hA1.same mv) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (hK.same mv)
      have e : ∀ j, tw K (x :: y :: l) j ↔ tw K (y :: l) j := fun j => by simp [tw, hne]
      refine ⟨z, k + k', by omega, hv.trans hz clT, ?_, (Mk.refl (P := fun _ => False) mv (fun _ => id)).trans mz (fun j => by rw [e]; simp)⟩
      rw [z17, v17]; simp only [e]
    have j1 := ht.trans hu clT
    by_cases c1 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
    · rw [if_pos c1] at hu j1
      obtain ⟨v, hv, mv⟩ := sT3 hc u hu.pc (by rw [u29, ad8]; exact ok (by omega) (by omega)) (by rw [u30, ad8]; exact ok (by omega) (by omega))
      rw [u29, u30, ad8, ad8, mu', mu'] at hv
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu' a)
      have j2 := j1.trans hv clT
      have v10 := (hv.keep .x10).trans u10
      have v17 : v.getReg .x17 = s.getReg .x17 := by rw [hv.keep .x17, hu.keep .x17, ht.keep .x17]
      by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))
      · rw [if_pos c2] at hv j2
        have hk : K x = K y := by rw [← kx, ← ky, c1, c2]
        have v29 := (hv.keep .x29).trans u29
        have v30 := (hv.keep .x30).trans u30
        obtain ⟨w, hw, w17, mw⟩ := sT4 hc v hv.pc (by rw [v29, ad8]; exact ok (by omega) (by omega)) (by rw [v30, ad8]; exact ok (by omega) (by omega))
          (by rw [v29, v30, ad8, ad8]; exact ne' (by omega) (by omega) (by omega))
        have j3 := j2.trans hw clT
        have mk1 : Mk eb m (fun j => j = x ∨ j = y) s w := fun q => by
          rw [mw, v29, v30, ad8, ad8, mv', mv', mv']
          by_cases q1 : q = BitVec.ofNat 64 (eb + 24 * y + 16)
          · rw [if_pos q1, if_pos ⟨y, hy, Or.inr rfl, q1⟩, q1]
          · by_cases q2 : q = BitVec.ofNat 64 (eb + 24 * x + 16)
            · rw [if_neg q1, if_pos q2, if_pos ⟨x, hx, Or.inl rfl, q2⟩, q2]
            · rw [if_neg q1, if_neg q2, if_neg]
              rintro ⟨j, -, rfl | rfl, e⟩
              · exact q2 e
              · exact q1 e
        obtain ⟨z, k', hk', hz, z17, mz⟩ := ih (s := w) (x := y) (a := a + 8) hw.pc ((hw.keep .x10).trans v10) (by rw [j3.keep .x12, r12]; congr 1; omega) (by omega)
          (by omega) (by omega) (mk1.arr (by omega) (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega) hA1) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (mk1.ks (by have : MEMORY_BYTES = 0x1000000 := rfl; omega) hK)
        refine ⟨z, 1 + 6 + 3 + 4 + k', by omega, j3.trans hz clT, ?_, mk1.trans mz (fun j => by simp [tw, hk])⟩
        rw [z17, w17, ite_self, if_pos ⟨x, Or.inl ⟨hk, Or.inl rfl⟩⟩]
      · rw [if_neg c2] at j2
        have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat := fun e => c2 (BitVec.eq_of_toNat_eq e)
        have c1' := congrArg BitVec.toNat c1
        exact goN v _ j2 (by omega) (by omega) v10 v17 mv'
    · rw [if_neg c1] at j1
      have c1' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat := fun e => c1 (BitVec.eq_of_toNat_eq e)
      exact goN u _ j1 (by omega) (by omega) u10 (by rw [hu.keep .x17, ht.keep .x17]) mu'

theorem subL : ∀ r ∈ Reg.x12 :: clP, r ∈ leafClob := by decide

/-- **`so_fill`.** -/
theorem fillS (hc : CodeAt image b CODE_sort) {a eb m : Nat} (a8 : a % 8 = 0) (ab : a + 8 * m + 8 ≤ 0xe00000) : ∀ (N : Nat) {s : MachineState} {i : Nat}, i + N + 1 = m → s.pc = ad b 4 →
    s.getReg .x5 = BitVec.ofNat 64 (a + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * m) → s.getReg .x13 = BitVec.ofNat 64 (eb + 24 * i) →
    ∃ t, Stp image b (4 * (N + 1)) 8 [.x5, .x13] s t ∧ Arr t (a + 8 * i) (ptr eb (List.range' i (N + 1))) ∧ MemEqOutside [(a + 8 * i, a + 8 * m)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro N
  induction N with
  | zero =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, -, -, mt⟩ := sF hc s hpc (by rw [r5]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at ht
    rw [r5, r13] at mt
    exact ⟨t, ht, arr_cons.mpr ⟨by rw [mt, if_pos rfl], Arr.nil _ _⟩, memOut mt (by omega) (by omega)⟩
  | succ N ih =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, t5, t13, mt⟩ := sF hc s hpc (by rw [r5]; exact ok (by omega) (by omega))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    rw [r5, r13] at mt
    obtain ⟨u, hu, au, ou⟩ := ih (s := t) (i := i + 1) (by omega) ht.pc (by rw [t5, r5, ad8]; congr 1) ((ht.keep .x6).trans r6) (by rw [t13, r13, ad8]; congr 1)
    have j := ht.trans hu [.x5, .x13]
    rw [show 4 + 4 * (N + 1) = 4 * (N + 1 + 1) by omega] at j
    refine ⟨u, j, ?_, fun x hx => ?_⟩
    · rw [List.range'_succ]
      refine arr_cons.mpr ⟨?_, au⟩
      rw [ou _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), mt, if_pos rfl]
    · rw [outMono ou (by omega) le_rfl x hx, memOut mt (v := a + 8 * m) (by omega) (by omega) x hx]

open Classical in
/-- **The sort of `ms_twins`**, from its first instruction after the array addresses are set: `m` entries at `eb`, arrays at `a` and `c`. The entries keep their values; the twin bit
is set exactly where a value occurs twice, and a7 tells if there is such an entry. -/
theorem sort_spec (hc : CodeAt image b CODE_sort) {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (hpc : s.pc = b) (r25 : s.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c) (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) (r17 : s.getReg .x17 = 0#64) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 36 * m + 3 ∧ SafeSteps image s k k t ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = if Dup (keyAt s eb) m j then setTbit (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) else s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) ∧
      Ret s t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ab := g.ab
  have cb := g.cb
  have eB := g.eB
  obtain ⟨s1, h1, e12, m1⟩ := sA hc s (by rw [hpc]; exact (BitVec.add_zero b).symm)
  rw [r25, bv_shl_ofNat_eq _ 3 (by omega) (by omega)] at h1 e12
  -- the return
  have fin : ∀ (t : MachineState) (k : Nat), Stp image b k 65 (.x12 :: clP) s t →
      ∃ u, SafeSteps image s (k + 1) (k + 1) u ∧ (∀ r, u.getReg r = t.getReg r) ∧ (∀ w, u.getMem w = t.getMem w) ∧ u.pc = s.getReg .x1 &&& ~~~1#64 := fun t k h =>
    ⟨_, h.run.trans (SafeSteps.of_ret hc 65 rfl t h.pc), fun r => MachineState.getReg_setPC .., fun w => MachineState.getMem_setPC .., by rw [← h.keep .x1]; rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos (by simp)] at h1
    obtain ⟨u, su, ru, mu, pu⟩ := fin s1 2 ⟨h1.run, h1.pc, h1.regs.mono (by decide)⟩
    refine ⟨u, 3, by omega, su, by rw [ru, h1.keep .x17, r17, if_neg (by simp)], fun j hj => absurd hj (Nat.not_lt_zero j), pu, fun r hr => ?_, fun w _ => by rw [mu, m1]⟩
    rw [ru]; exact h1.regs r (fun h => hr (subL r (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))))
  have ne0 : ¬ BitVec.ofNat 64 (m * 2 ^ 3) = 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    simp at this; omega
  rw [if_neg ne0] at h1
  obtain ⟨s2, h2, e5, e6, m2⟩ := sB hc s1 h1.pc
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s3, h3, a3, o3⟩ := fillS hc g.a8 ab N (s := s2) (i := 0) (by omega) h2.pc (by rw [e5, h1.keep .x10, r10]; rfl) (by rw [e6, h1.keep .x10, r10, e12, ad8]; congr 1; omega)
    (by rw [h2.keep .x13, h1.keep .x13, r13]; rfl)
  obtain ⟨s4, h4, e14, m4⟩ := sG hc s3 h3.pc
  have j4 := ((h1.trans h2 (.x12 :: clP)).trans h3 (.x12 :: clP)).trans h4 (.x12 :: clP)
  have k4 : ∀ r ∈ [Reg.x10, .x11], s4.getReg r = s.getReg r := fun r hr =>
    (h4.regs r (by revert r; decide)).trans ((h3.regs r (by revert r; decide)).trans ((h2.regs r (by revert r; decide)).trans (h1.regs r (by revert r; decide))))
  have f12 : s4.getReg .x12 = BitVec.ofNat 64 (8 * m) := by rw [h4.keep .x12, h3.keep .x12, h2.keep .x12, e12]; congr 1; omega
  have o4 : MemEqOutside [(a, a + 8 * m)] s s4 := fun w hw => by rw [m4, o3 w hw, m2, m1]
  have K0 : Ks s eb m (keyAt s eb) := fun _ _ => rfl
  rw [← hN, ← List.range_eq_range'] at a3
  obtain ⟨s5, k5, l, a', hk5, h5, ha', f10, a5, p5, t5, K5, o5⟩ := passS hc (Nat.clog 2 m) (s := s4) (w := 1) (R := m) (l := List.range m) g (by omega) (by omega)
    (by rw [Nat.one_mul]; exact Nat.le_pow_clog (by omega) m) (by omega) List.length_range h4.pc e14 f12 (by rw [k4 _ (by simp), r10]) (by rw [k4 _ (by simp), r11]) (a3.same m4)
    (fun x hx => List.mem_range.mp hx) (K0.out o4 (by have : MEMORY_BYTES = 2 ^ 24 := rfl; omega) g.ae.symm) (runs_one _ _)
  obtain ⟨s6, h6, g12, g17, m6⟩ := sT0 hc s5 h5.pc
  have hl : l.length = m := by rw [p5.length_eq, List.length_range]
  obtain ⟨x, l, rfl⟩ : ∃ x l', l = x :: l' := by
    cases l with
    | nil => simp at hl; omega
    | cons x l => exact ⟨x, l, rfl⟩
  rw [List.length_cons] at hl
  have ga : a' % 8 = 0 ∧ a' + 8 * m + 8 ≤ 0xe00000 ∧ (a' + 8 * m ≤ eb ∨ eb + 24 * m ≤ a') := by
    rcases ha' with rfl | rfl
    · exact ⟨g.a8, ab, g.ae⟩
    · exact ⟨g.c8, cb, g.ce⟩
  obtain ⟨s7, k7, hk7, h7, g7, mk7⟩ := twinS hc g.e8 eB l (s := s6) (x := x) (a := a') h6.pc ((h6.keep .x10).trans f10)
    (by
      rw [g12, f10, h5.keep .x12, f12, ad8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [BitVec.toNat_ofNat]; omega)
    ga.1 (by omega) (by omega) (a5.same m6) (fun j hj => List.mem_range.mp (p5.mem_iff.mp hj)) (p5.nodup_iff.mpr List.nodup_range) (K5.same m6)
  have tw' := tw_iff_dup p5 t5
  have o6 : MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s s6 := fun w hw => by
    rw [m6, o5 w hw, o4 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
  have hE : ∀ y, eb ≤ y → y < eb + 24 * m → s6.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 h2 => o6 _ (fun r hr => by
    have ae := g.ae
    have ce := g.ce
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [tn (by omega)]
    rcases hr with rfl | rfl <;> dsimp only <;> omega)
  have j7 := ((j4.trans h5 (.x12 :: clP)).trans h6 (.x12 :: clP)).trans h7 (.x12 :: clP)
  obtain ⟨u, su, ru, mu, pu⟩ := fin s7 _ j7
  refine ⟨u, _, ?_, su, ?_, fun j hj => ⟨?_, ?_, ?_⟩, pu, fun r hr => ?_, fun w hw => ?_⟩
  · omega
  · rw [ru, g7, g17]; simp only [tw']
  · rw [mu, mk7.other (by have : MEMORY_BYTES = 2 ^ 24 := rfl; omega) (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.other (by have : MEMORY_BYTES = 2 ^ 24 := rfl; omega) (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mu, mk7.last (by have : MEMORY_BYTES = 2 ^ 24 := rfl; omega) hj, hE _ (by omega) (by omega)]; simp only [tw', hj, true_and]
  · rw [ru]; exact j7.regs r (fun h => hr (subL r h))
  · rw [mu, mk7 w, if_neg, o6 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
    rintro ⟨j, hj, -, rfl⟩
    have := hw (eb, eb + 24 * m) (by simp)
    rw [tn (by omega)] at this; dsimp only at this; omega

end ShrincsGolfCandidate.S2769.Machine.Sr
