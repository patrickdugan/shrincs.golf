import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.Match.Machine.SrBatch
import ShrincsGolfCandidate.Match.Machine.SrBatchBlk

/-! # Tree search, second phase: the loops without a call

`m2_fill`, `m2_zhl`, `m2_zt`, `m2_hl` (known pairs by left index) and `mm_loop` (known pairs of one left entry). -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- `n` words at `a` hold `f 0`, `f 1`, .. -/
def Wds (s : MachineState) (a n : Nat) (f : Nat → Nat) : Prop := ∀ i < n, s.getMem (BitVec.ofNat 64 (a + 8 * i)) = BitVec.ofNat 64 (f i)

theorem Wds.out {s t : MachineState} {a n x y : Nat} {f : Nat → Nat} (h : Wds s a n f) (hm : MemEqOutside [(x, y)] s t) (hb : a + 8 * n ≤ MEMORY_BYTES) (hd : a + 8 * n ≤ x ∨ y ≤ a) :
    Wds t a n f := fun i hi => by
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]; exact h i hi

/-- One written word. -/
theorem out1 {s t : MachineState} {r : Nat} {w : Word} (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then w else s.getMem a) (hr : r + 8 ≤ MEMORY_BYTES) {x y : Nat} (hx : x ≤ r)
    (hy : r + 8 ≤ y) : MemEqOutside [(x, y)] s t := fun a ha => by
  rw [hm, if_neg]
  rintro rfl
  have := ha (x, y) (by simp)
  rw [tn (by omega)] at this; dsimp only at this; omega

/-! ### Clearing and filling -/

/-- **`m2_zhl`** clears `m + 1` words: the loop tests at its end. -/
theorem zhlS (hc : SearchAt image b) : ∀ (m : Nat) {s : MachineState} {a e : Nat}, s.pc = ad b 171 → s.getReg .x6 = BitVec.ofNat 64 a → s.getReg .x5 = BitVec.ofNat 64 e →
    (m = 0 ∧ e ≤ a + 8 ∨ e = a + 8 * (m + 1)) → a % 8 = 0 → a + 8 * (m + 1) ≤ 0xe00000 →
    ∃ t, Stp image b (3 * (m + 1)) 174 [.x6] s t ∧ Wds t a (m + 1) (fun _ => 0) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro m
  induction m with
  | zero =>
    intro s a e hpc r6 r5 he h8 hb
    obtain ⟨t, h, e6, m1⟩ := lZ hc s hpc (by rw [r6]; exact ok h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at h
    rw [r6] at m1
    refine ⟨t, h, fun i hi => ?_, out1 m1 (by omega) le_rfl (by omega)⟩
    obtain rfl : i = 0 := by omega
    rw [m1]; exact if_pos rfl
  | succ m ih =>
    intro s a e hpc r6 r5 he h8 hb
    obtain ⟨t, h, e6, m1⟩ := lZ hc s hpc (by rw [r6]; exact ok h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r6] at m1 e6
    rw [ad8] at e6
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 8) (e := e) h.pc e6 (by rw [h.keep .x5, r5]) (by omega) (by omega) (by omega)
    refine ⟨u, by have := h.trans h' [.x6]; rwa [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by ring] at this, fun i hi => ?_,
      (out1 m1 (by omega) le_rfl (by omega)).trans (outMono o' (by omega) (by omega))⟩
    cases i with
    | zero => rw [o' _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), m1]; exact if_pos rfl
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact w' i (by omega)

/-- **`m2_zt`** clears `m + 1` buckets; `x6` is the last. -/
theorem ztS (hc : SearchAt image b) : ∀ (m : Nat) {s : MachineState} {a : Nat}, s.pc = ad b 264 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * m) →
    a % 8 = 0 → a + 8 * (m + 1) ≤ 0xe00000 →
    ∃ t, Stp image b (3 * (m + 1)) 267 [.x5] s t ∧ Wds t a (m + 1) (fun _ => 0) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro m
  induction m with
  | zero =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := lT hc s hpc (by rw [r5]; exact ok h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r5] at m1
    refine ⟨t, h, fun i hi => ?_, out1 m1 (by omega) le_rfl (by omega)⟩
    obtain rfl : i = 0 := by omega
    rw [m1]; exact if_pos rfl
  | succ m ih =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := lT hc s hpc (by rw [r5]; exact ok h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at h
    rw [r5] at m1 e5
    rw [ad8] at e5
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 8) h.pc e5 (by rw [h.keep .x6, r6]; congr 1; ring) (by omega) (by omega)
    refine ⟨u, by have := h.trans h' [.x5]; rwa [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by ring] at this, fun i hi => ?_,
      (out1 m1 (by omega) le_rfl (by omega)).trans (outMono o' (by omega) (by omega))⟩
    cases i with
    | zero => rw [o' _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), m1]; exact if_pos rfl
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact w' i (by omega)

/-- **`m2_fill`**: a nonce node uses all its entries. -/
theorem fillES (hc : SearchAt image b) : ∀ (m : Nat) {s : MachineState} {a i n : Nat}, s.pc = ad b 128 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x26 = BitVec.ofNat 64 i →
    s.getReg .x25 = BitVec.ofNat 64 n → n = i + m + 1 → a % 8 = 0 → a + 8 * (m + 1) ≤ 0xe00000 → n < 2 ^ 16 →
    ∃ t, Stp image b (4 * (m + 1)) 132 [.x5, .x26] s t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Wds t a (m + 1) (fun j => i + j) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  intro m
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction m with
  | zero =>
    intro s a i n hpc r5 r26 r25 hn h8 hb h16
    obtain ⟨t, h, e5, e26, m1⟩ := lF hc s hpc (by rw [r5]; exact ok h8 (by omega))
    rw [r26, r25, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at h
    rw [r5, r26] at m1
    refine ⟨t, h, by rw [e26, r26, ad8, hn], fun j hj => ?_, out1 m1 (by omega) le_rfl (by omega)⟩
    obtain rfl : j = 0 := by omega
    rw [m1]; exact if_pos rfl
  | succ m ih =>
    intro s a i n hpc r5 r26 r25 hn h8 hb h16
    obtain ⟨t, h, e5, e26, m1⟩ := lF hc s hpc (by rw [r5]; exact ok h8 (by omega))
    rw [r26, r25, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r5, r26] at m1
    rw [r5, ad8] at e5
    rw [r26, ad8] at e26
    obtain ⟨u, h', g26, w', o'⟩ := ih (a := a + 8) (i := i + 1) h.pc e5 e26 (by rw [h.keep .x25, r25]) (by omega) (by omega) (by omega) h16
    refine ⟨u, by have := h.trans h' [.x5, .x26]; rwa [show 4 + 4 * (m + 1) = 4 * (m + 1 + 1) by ring] at this, g26, fun j hj => ?_,
      (out1 m1 (by omega) le_rfl (by omega)).trans (outMono o' (by omega) (by omega))⟩
    cases j with
    | zero => rw [o' _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), m1]; exact if_pos rfl
    | succ j => rw [show a + 8 * (j + 1) = a + 8 + 8 * j by ring, w' j (by omega)]; dsimp only; congr 1; ring

/-! ### Known pairs -/

abbrev aHL : Nat := 0x118000
abbrev aMK : Nat := 0x120000
abbrev aES : Nat := 0x128000
abbrev aHN : Nat := 0x17e000

/-- The list `l` of entry numbers, from the head `h` on, through the links in `MS_HN`. -/
def Lk (s : MachineState) : Nat → List Nat → Prop
  | h, [] => h = 0
  | h, j :: l => h = j + 1 ∧ Lk s (s.getMem (BitVec.ofNat 64 (aHN + 8 * j))).toNat l

theorem Lk.congr {s t : MachineState} : ∀ {l : List Nat} {h : Nat}, Lk s h l → (∀ j ∈ l, t.getMem (BitVec.ofNat 64 (aHN + 8 * j)) = s.getMem (BitVec.ofNat 64 (aHN + 8 * j))) → Lk t h l
  | [], _, h, _ => h
  | j :: l, _, h, e => ⟨h.1, by rw [e j List.mem_cons_self]; exact h.2.congr fun i hi => e i (List.mem_cons_of_mem _ hi)⟩

/-- Entries from `m` on with left index `x`. -/
def wl (F : List PEnt) (x m : Nat) : List Nat := (List.range' m (F.length - m)).filter fun j => (F.getD j default).li == x
theorem wl_zero (F : List PEnt) (x : Nat) : wl F x 0 = withL F x := by rw [wl, withL, Nat.sub_zero, List.range_eq_range']
theorem wl_end (F : List PEnt) (x : Nat) : wl F x F.length = [] := by simp [wl]
theorem wl_step {F : List PEnt} {m : Nat} (h : m < F.length) (x : Nat) : wl F x m = if (F.getD m default).li = x then m :: wl F x (m + 1) else wl F x (m + 1) := by
  rw [wl, show F.length - m = F.length - (m + 1) + 1 by omega, List.range'_succ, List.filter_cons]
  simp only [beq_iff_eq]; rfl
theorem mem_wl {F : List PEnt} {x m j : Nat} (h : j ∈ wl F x m) : m ≤ j ∧ j < F.length := by
  have := List.mem_range'_1.1 (List.mem_filter.1 h).1; omega

/-- `MS_HL` and `MS_HN` hold the entries from `m` on by left index. -/
def HlI (s : MachineState) (F : List PEnt) (nx m : Nat) : Prop := ∀ x < nx, Lk s (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat (wl F x m)

/-- Last words of the entries: both indices. -/
def Lws (s : MachineState) (eb : Nat) (F : List PEnt) : Prop := ∀ j < F.length, lw s eb j % 2 ^ 32 = (F.getD j default).li + 2 ^ 16 * (F.getD j default).ri ∧
  (F.getD j default).li < 2 ^ 16 ∧ (F.getD j default).ri < 2 ^ 16
theorem EntsAt.lws {s : MachineState} {eb : Nat} {F : List PEnt} (h : EntsAt s eb F) : Lws s eb F := fun j hj => (h j hj).2

theorem hlA_eq (w : Word) : hlA w = BitVec.ofNat 64 (8 * (w.toNat % 2 ^ 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [hlA, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega
theorem riA_eq (w : Word) : riA w = BitVec.ofNat 64 (8 * (w.toNat % 2 ^ 32 / 2 ^ 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [riA, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem sub8 {x k : Nat} (c : Word) (hc : c = -BitVec.ofNat 64 k) : BitVec.ofNat 64 (x + k) + c = BitVec.ofNat 64 x := by
  rw [hc, ← ad8, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

/-- **`m2_hl`.** From the last entry to the first. -/
theorem hlS (hc : SearchAt image b) {F : List PEnt} {eb nx : Nat} (e8 : eb % 8 = 0) (e0 : 0x190000 ≤ eb) (eB : eb + 24 * F.length ≤ 0xe00000) (hnx : nx ≤ 4096)
    (hF : F.length ≤ 9216) (hli : ∀ e ∈ F, e.li < nx) : ∀ (m : Nat) {s : MachineState}, m ≤ F.length → s.pc = ad b 183 → s.getReg .x5 = BitVec.ofNat 64 m →
    s.getReg .x6 = BitVec.ofNat 64 (eb + 24 * m) → s.getReg .x30 = BitVec.ofNat 64 (aHN + 8 * m) → s.getReg .x31 = BitVec.ofNat 64 aHL → Lws s eb F → HlI s F nx m →
    ∃ t, Stp image b (11 * m + 1) 194 [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧ HlI t F nx 0 ∧ MemEqOutside [(aHL, aHL + 8 * nx), (aHN, aHN + 8 * F.length)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q2 : aMK = 0x120000 := rfl
  have q3 : aHN = 0x17e000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  intro m
  induction m with
  | zero =>
    intro s _ hpc r5 _ _ _ _ hI
    obtain ⟨t, h, m1⟩ := lH hc s hpc
    rw [r5, if_pos rfl] at h
    refine ⟨t, ⟨h.run, h.pc, fun r _ => h.keep r (by simp)⟩, fun x hx => ?_, fun a _ => m1 a⟩
    rw [m1]; exact (hI x hx).congr fun j _ => m1 _
  | succ m ih =>
    intro s hm hpc r5 r6 r30 r31 hL hI
    obtain ⟨s1, h1, m1⟩ := lH hc s hpc
    rw [r5, if_neg (fun e => by have := congrArg BitVec.toNat e; rw [tn (by omega)] at this; simp at this)] at h1
    obtain ⟨l1, l2, l3⟩ := hL m (by omega)
    set x0 := (F.getD m default).li with hx0
    have hx : x0 < nx := hli _ (by rw [List.getD_eq_getElem _ _ (by omega : m < F.length)]; exact List.getElem_mem _)
    have a6 : s1.getReg .x6 + 18446744073709551608#64 = BitVec.ofNat 64 (eb + 24 * m + 16) := by
      rw [h1.keep .x6, r6, show eb + 24 * (m + 1) = eb + 24 * m + 16 + 8 by ring]; exact sub8 _ (by decide)
    have a30 : s1.getReg .x30 + 18446744073709551608#64 = BitVec.ofNat 64 (aHN + 8 * m) := by
      rw [h1.keep .x30, r30, show aHN + 8 * (m + 1) = aHN + 8 * m + 8 by ring]; exact sub8 _ (by decide)
    obtain ⟨t, h2, t5, t6, t30, m2⟩ := lH1 hc s1 h1.pc (w := s.getMem (BitVec.ofNat 64 (eb + 24 * m + 16))) (e := BitVec.ofNat 64 (aHL + 8 * x0)) (by rw [a6, m1])
      (by rw [h1.keep .x31, r31, hlA_eq, ad8]; congr 3; unfold lw at l1; omega) (by rw [a6]; exact ok (by omega) (by omega)) (ok (by omega) (by omega) (Or.inl (by omega))) (by rw [a30]; exact ok (by omega) (by omega) (Or.inl (by omega)))
    rw [a30, h1.keep .x5, r5] at m2
    have nHL : ∀ x < nx, x ≠ x0 → t.getMem (BitVec.ofNat 64 (aHL + 8 * x)) = s.getMem (BitVec.ofNat 64 (aHL + 8 * x)) := fun x h h' => by
      rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), m1]
    have nHN : ∀ j < F.length, j ≠ m → t.getMem (BitVec.ofNat 64 (aHN + 8 * j)) = s.getMem (BitVec.ofNat 64 (aHN + 8 * j)) := fun x h h' => by
      rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), m1]
    have o2 : MemEqOutside [(aHL, aHL + 8 * nx), (aHN, aHN + 8 * F.length)] s t := fun a ha => by
      rw [m2, if_neg, if_neg, m1]
      · rintro rfl; have := ha (aHN, aHN + 8 * F.length) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
      · rintro rfl; have := ha (aHL, aHL + 8 * nx) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
    obtain ⟨u, h3, hu, o3⟩ := ih (s := t) (by omega) h2.pc
      (by rw [t5, h1.keep .x5, r5]; exact sub8 _ (by decide)) (by rw [t6, h1.keep .x6, r6, show eb + 24 * (m + 1) = eb + 24 * m + 24 by ring]; exact sub8 _ (by decide)) (by rw [t30, a30])
      (by rw [h2.keep .x31, h1.keep .x31, r31])
      (fun j hj => by
        have : lw t eb j = lw s eb j := by
          unfold lw; rw [o2 _ fun r hr => by rw [tn (by omega)]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega]
        rw [this]; exact hL j hj)
      (fun x h => by
        rw [wl_step (by omega) x]
        split_ifs with e
        · have e : x = x0 := e.symm
          subst e
          refine ⟨by rw [m2, if_pos rfl, tn (by omega)], ?_⟩
          rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl, m1]
          exact (hI _ h).congr fun j hj => nHN j (mem_wl hj).2 (by have := (mem_wl hj).1; omega)
        · rw [nHL x h (Ne.symm e)]
          exact (hI _ h).congr fun j hj => nHN j (mem_wl hj).2 (by have := (mem_wl hj).1; omega))
    refine ⟨u, ?_, hu, o2.trans o3⟩
    have := (h1.trans h2 [.x5, .x6, .x7, .x28, .x29, .x30]).trans h3 [.x5, .x6, .x7, .x28, .x29, .x30]
    rwa [show 1 + 10 + (11 * m + 1) = 11 * (m + 1) + 1 by ring] at this

/-- **`mm_loop`.** `v = -1` writes the numbers (+ 1) of the entries in `l` at their right indices, `v = 0` clears these places. -/
theorem markS (hc : CodeAt image b CODE_ms_mark) {F : List PEnt} {eb ny : Nat} (e8 : eb % 8 = 0) (e0 : 0x190000 ≤ eb) (eB : eb + 24 * F.length ≤ 0xe00000) (hny : ny ≤ 4096)
    (hF : F.length ≤ 9216) (hri : ∀ e ∈ F, e.ri < ny) {on : Bool} : ∀ (l : List Nat) {s : MachineState} {h : Nat} {f : Nat → Nat}, (∀ j ∈ l, j < F.length) → s.pc = ad b 10 →
    s.getReg .x5 = BitVec.ofNat 64 h → h < 2 ^ 64 → s.getReg .x13 = BitVec.ofNat 64 eb → s.getReg .x14 = (if on then -1#64 else 0#64) → s.getReg .x30 = 24#64 → s.getReg .x31 = BitVec.ofNat 64 aMK → Lws s eb F → Lk s h l →
    Wds s aMK ny f →
    ∃ t, SafeSteps image s (14 * l.length + 1) (17 * l.length + 1) t ∧ t.pc = ad b 24 ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      Wds t aMK ny (l.foldl (fun m j => Function.update m (F.getD j default).ri (if on then j + 1 else 0)) f) ∧ MemEqOutside [(aMK, aMK + 8 * ny)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q2 : aMK = 0x120000 := rfl
  have q3 : aHN = 0x17e000 := rfl
  intro l
  induction l with
  | nil =>
    intro s h f _ hpc r5 hh _ _ _ _ _ hl hf
    obtain ⟨t, h1, m1⟩ := lM hc s hpc
    obtain rfl : h = 0 := hl
    rw [r5, if_pos rfl] at h1
    exact ⟨t, h1.run, h1.pc, fun r _ => h1.keep r (by simp), fun i hi => (m1 _).trans (hf i hi), fun a _ => m1 a⟩
  | cons j l ih =>
    intro s h f hjl hpc r5 hh r13 r14 r30 r31 hL hl hf
    obtain ⟨rfl, hl⟩ := hl
    have hj : j < F.length := hjl j List.mem_cons_self
    obtain ⟨s1, h1, m1⟩ := lM hc s hpc
    rw [r5, if_neg (fun e => by have := congrArg BitVec.toNat e; rw [tn (by omega)] at this; simp at this)] at h1
    obtain ⟨l1, l2, l3⟩ := hL j hj
    set y0 := (F.getD j default).ri with hy0
    have hy : y0 < ny := hri _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
    have a5 : BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j := sub8 _ (by decide)
    obtain ⟨t, r2, p2, g2, t5, m2⟩ := lM1 hc s1 h1.pc (by rw [h1.keep .x30, r30]) (wa := BitVec.ofNat 64 (eb + 24 * j + 16)) (w := s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) (e := BitVec.ofNat 64 (aMK + 8 * y0))
      (n := BitVec.ofNat 64 (aHN + 8 * j))
      (by rw [h1.keep .x13, h1.keep .x5, r13, r5, mwA, a5, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul, ad8, ad8]; congr 1; ring) (m1 _)
      (by rw [h1.keep .x31, r31, riA_eq, ad8]; congr 3; unfold lw at l1; omega)
      (by rw [h1.keep .x5, r5, a5, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x17e000#64 : Word) = BitVec.ofNat 64 aHN from rfl, ad8]; congr 1; ring)
      (ok (by omega) (by omega)) (ok (by omega) (by omega) (Or.inl (by omega))) (ok (by omega) (by omega) (Or.inl (by omega))) (ne' (by omega) (by omega) (by omega))
    have ev : s1.getReg .x5 &&& s1.getReg .x14 = BitVec.ofNat 64 (if on then j + 1 else 0) := by
      rw [h1.keep .x5, h1.keep .x14, r5, r14]; cases on
      · exact BitVec.and_zero
      · exact BitVec.and_allOnes
    rw [ev] at m2
    have o2 : MemEqOutside [(aMK, aMK + 8 * ny)] s t := fun a ha => by
      rw [m2, if_neg, m1]
      rintro rfl; have := ha (aMK, aMK + 8 * ny) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
    have out : ∀ x, 0x17e000 ≤ x → x ≤ MEMORY_BYTES → t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h1 h2 =>
      o2 _ fun r hr => by rw [List.mem_singleton.mp hr, tn h2]; dsimp only; omega
    obtain ⟨u, r3, p3, g3, hu, o3⟩ := ih (s := t) (h := (s.getMem (BitVec.ofNat 64 (aHN + 8 * j))).toNat) (f := Function.update f y0 (if on then j + 1 else 0))
      (fun i hi => hjl i (List.mem_cons_of_mem _ hi)) p2 (by rw [t5, m1, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (BitVec.isLt _)
      (by rw [g2 .x13 (by decide), h1.keep .x13, r13]) (by rw [g2 .x14 (by decide), h1.keep .x14, r14]) (by rw [g2 .x30 (by decide), h1.keep .x30, r30]) (by rw [g2 .x31 (by decide), h1.keep .x31, r31])
      (fun i hi => by have : lw t eb i = lw s eb i := by { unfold lw; rw [out _ (by omega) (by omega)] }
                      rw [this]; exact hL i hi)
      (hl.congr fun i hi => by have := hjl i (List.mem_cons_of_mem _ hi); exact out _ (by omega) (by omega))
      (fun i hi => by
        rw [m2]
        by_cases e : i = y0
        · rw [e, if_pos rfl, Function.update_self]
        · rw [if_neg (ne' (by omega) (by omega) (by omega)), m1, hf i hi, Function.update_of_ne e])
    refine ⟨u, ?_, p3, fun r hr => (g3 r hr).trans ((g2 r hr).trans (h1.keep r (by simp))), hu, o2.trans o3⟩
    have := (h1.run.trans r2).trans r3
    rwa [show 1 + 13 + (14 * l.length + 1) = 14 * (j :: l).length + 1 by rw [List.length_cons]; ring,
      show 1 + 16 + (17 * l.length + 1) = 17 * (j :: l).length + 1 by rw [List.length_cons]; ring] at this

end ShrincsGolfCandidate.S2769.Machine.Sr
