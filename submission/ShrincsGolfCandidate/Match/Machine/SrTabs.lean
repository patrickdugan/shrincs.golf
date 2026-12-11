import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrBatchNode
import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-!
# Tree search: the seven real tables satisfy `TabOK` and `Lim`

`msT k F tb hp x2 inp` is the `Tab` of table `k` (layers 0 to 3, then the few-time top with 16, 32 and 64 owners). `msT_ok`, `msT_lim`, `msT_room`: in the situation of `MsSpec3`
(`F` = stack pointer inside `ms_search`). `msT_w`: the words that `MsTabAt` gives. The numbers are checked row by row (`rows_ok`, `rows_apart`): in every table the entries,
and also the buckets, lie in the order of the depth.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Rows -/

/-- Word `j` of row `d` of table `k`. -/
def tN (k d j : Nat) : Nat := (msWords.getD (80 * k + (8 * d + j)) 0).toNat
/-- End of the nodes of depth `d`. -/
def tH (k d : Nat) : Nat := min (2 ^ (d + 1)) (2 * tip0 k)
/-- Match bits. -/
def tB (k d : Nat) : Nat := (tN k d 3 + 1).log2
/-- First entry, lazy bucket and usable bucket of depth `d`. -/
def tE (k d : Nat) : Nat := tN k d 1 * 2 ^ d + tN k d 0
def tL (k d : Nat) : Nat := (2 ^ d * 2 ^ tN k d 5 + tN k d 4) % 2 ^ 64
def tU (k d : Nat) : Nat := (2 ^ d * 2 ^ tN k d 5 + tN k d 7) % 2 ^ 64

structure RowP (k d : Nat) : Prop where
  sh : tN k d 5 < 64
  bits : tN k d 3 = 2 ^ tB k d - 1
  b20 : tB k d ≤ 20
  cap1 : 1 ≤ tN k d 2
  cap2 : tN k d 2 ≤ 8704
  cap4 : 2 ≤ d → 2 * tN k d 2 ≤ 4096
  room : 2 ^ d < tip0 k → 48 * tN k d 2 ≤ tN k d 1
  roomT : 24 * tN k 0 1 ≤ tN k d 1
  bk : 8 * 2 ^ tB k d ≤ 2 ^ tN k d 5
  al1 : tN k d 1 % 8 = 0
  al2 : tE k d % 8 = 0
  al3 : 2 ^ tN k d 5 % 8 = 0
  al4 : tL k d % 8 = 0
  al5 : tU k d % 8 = 0
  e0 : 0x190000 ≤ tE k d
  e1 : tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ srTabLo
  l0 : srTabLo ≤ tL k d
  lu : tL k d ≤ tU k d
  u1 : tU k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ srTabHi
  one : d = 1 → tU k d = tL k d
  two : 2 ≤ d → tL k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ tU k d

theorem rowP_iff (k d : Nat) : RowP k d ↔ (tN k d 5 < 64 ∧ tN k d 3 = 2 ^ tB k d - 1 ∧ tB k d ≤ 20 ∧ 1 ≤ tN k d 2 ∧ tN k d 2 ≤ 8704 ∧ (2 ≤ d → 2 * tN k d 2 ≤ 4096) ∧
    (2 ^ d < tip0 k → 48 * tN k d 2 ≤ tN k d 1) ∧ 24 * tN k 0 1 ≤ tN k d 1 ∧ 8 * 2 ^ tB k d ≤ 2 ^ tN k d 5 ∧ tN k d 1 % 8 = 0 ∧ tE k d % 8 = 0 ∧ 2 ^ tN k d 5 % 8 = 0 ∧ tL k d % 8 = 0 ∧
    tU k d % 8 = 0 ∧ 0x190000 ≤ tE k d ∧ tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ srTabLo ∧ srTabLo ≤ tL k d ∧ tL k d ≤ tU k d ∧ tU k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ srTabHi ∧
    (d = 1 → tU k d = tL k d) ∧ (2 ≤ d → tL k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ tU k d)) :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩⟩
instance (k d : Nat) : Decidable (RowP k d) := decidable_of_iff _ (rowP_iff k d).symm

theorem rows_ok : ∀ k < 7, ∀ d < 10, 1 ≤ d → 2 ^ d < 2 * tip0 k → RowP k d := by decide +kernel
/-- Depth `d` lies before depth `d'`. -/
def RowQ (k d' d : Nat) : Prop := 2 ^ d' < 2 * tip0 k → d < d' → 1 ≤ d →
  tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ tE k d' ∧ tU k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ tL k d'
instance (k d' d : Nat) : Decidable (RowQ k d' d) := by unfold RowQ; infer_instance
/-- The same for all pairs of depths of one table. -/
def RowsQ (k : Nat) : Prop := ∀ d' < 10, ∀ d < 10, RowQ k d' d
instance (k : Nat) : Decidable (RowsQ k) := by unfold RowsQ; infer_instance
theorem rows_apart : ∀ k < 7, RowsQ k := by decide +kernel
theorem heads_ok : ∀ k < 7, 2 ≤ tip0 k ∧ tip0 k ≤ 512 ∧ tip0 k % 2 = 0 ∧ 1 ≤ tN k 0 1 ∧ tN k 0 1 < 2 ^ 7 ∧ (tN k 0 2 = 0 ∨ tN k 0 2 = 7) := by decide +kernel
theorem fts_tip_bt : ∀ k < 7, tN k 0 2 = 7 → ∀ d < 10, 2 ^ d < 2 * tip0 k → tip0 k ≤ 2 ^ (d + 1) - 1 → tB k d = 3 := by decide +kernel

/-! ### The table as a `Tab` -/

def msT (k F tb hp : Nat) (x2 : Word) (inp : Nat → Node × Node) : Tab where
  tip0 := tip0 k
  R := tN k 0 1
  few := tN k 0 2 == 7
  w d j := msWords.getD (80 * k + (8 * d + j)) 0
  eb i := tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1
  lb i := tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5
  ub i := tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5
  bt i := if i < tip0 k then tB k i.log2 else if tN k 0 2 == 7 then 3 else 0
  cap i := tN k i.log2 2
  F := F
  tb := tb
  hp := hp
  x2 := x2
  inp := inp

variable {k F tb hp : Nat} {x2 : Word} {inp : Nat → Node × Node}

theorem wordN (k d j : Nat) : msWords.getD (80 * k + (8 * d + j)) 0 = BitVec.ofNat 64 (tN k d j) := by unfold tN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The head of the table, as the frame needs it. -/
theorem msT_head (hk : k < 7) : (msT k F tb hp x2 inp).w 0 0 = BitVec.ofNat 64 (tip0 k) ∧ (msT k F tb hp x2 inp).w 0 1 = BitVec.ofNat 64 (tN k 0 1) ∧
    (msT k F tb hp x2 inp).w 0 2 = if (msT k F tb hp x2 inp).few then 7#64 else 0#64 := by
  refine ⟨tip0_tab k hk, wordN k 0 1, (wordN k 0 2).trans ?_⟩
  obtain ⟨-, -, -, -, -, h | h⟩ := heads_ok k hk <;> simp [msT, h]

/-- The words in memory. -/
theorem msT_w {s : MachineState} (h : MsTabAt s (BitVec.ofNat 64 tb) k) : ∀ d < 10, ∀ j < 8, s.getMem (BitVec.ofNat 64 (tb + 64 * d + 8 * j)) = (msT k F tb hp x2 inp).w d j := fun d hd j hj => by
  have := h (8 * d + j) (by omega)
  rw [bv_ofNat_add, show tb + 8 * (8 * d + j) = tb + 64 * d + 8 * j by ring] at this
  exact this

/-- A node in its row. -/
theorem nodeRow (hk : k < 7) {i : Nat} (hi : 2 ≤ i ∧ i < 2 * tip0 k) : RowP k i.log2 ∧ 1 ≤ i.log2 ∧ i.log2 < 10 ∧ 2 ^ i.log2 ≤ i ∧ i < tH k i.log2 := by
  have h1 := Nat.log2_self_le (by omega : i ≠ 0)
  have h2 : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
  have h3 := (heads_ok k hk).2.1
  have h4 : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have h5 : 1 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact ⟨rows_ok k hk _ h4 h5 (by omega), h5, h4, h1, by unfold tH; omega⟩

theorem slot {x n w : Nat} (h : x < n) : x * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w h

theorem linW {i p w v : Nat} (hp : p ≤ i) : w * i + v = w * p + v + (i - p) * w := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]; ring

theorem shiftW {i p sh v : Nat} (h : sh < 64) (hp : p ≤ i) : BitVec.ofNat 64 i <<< sh + BitVec.ofNat 64 v = BitVec.ofNat 64 ((p * 2 ^ sh + v) % 2 ^ 64 + (i - p) * 2 ^ sh) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hp
  have e : BitVec.ofNat 64 (p + y) <<< sh = BitVec.ofNat 64 ((p + y) * 2 ^ sh) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [e, bv_ofNat_add, Nat.add_sub_cancel_left]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]; congr 1; ring

/-- Numbers of one node. -/
theorem msT_room (hk : k < 7) {i : Nat} (hi : (msT k F tb hp x2 inp).Nd i) :
    (msT k F tb hp x2 inp).room i ≤ 17408 ∧ 1 ≤ (msT k F tb hp x2 inp).room i ∧ (4 ≤ i → (msT k F tb hp x2 inp).room i ≤ 4096) ∧ 24 * (msT k F tb hp x2 inp).room i ≤ tN k i.log2 1 := by
  obtain ⟨r, h1, h2, h3, h4⟩ := nodeRow hk hi
  have h := heads_ok k hk
  have c1 := r.cap1
  have c2 := r.cap2
  have c5 := r.roomT
  have e : (msT k F tb hp x2 inp).room i = if i < tip0 k then 2 * tN k i.log2 2 else tN k 0 1 := rfl
  rw [e]
  split
  · have c4 := r.room (by omega)
    exact ⟨by omega, by omega, fun g => r.cap4 ((Nat.le_log2 (by omega)).mpr (by omega)), by omega⟩
  · omega

theorem msT_bt (hk : k < 7) {i : Nat} (hi : (msT k F tb hp x2 inp).Nd i) : 8 * 2 ^ (msT k F tb hp x2 inp).bt i ≤ 2 ^ tN k i.log2 5 := by
  obtain ⟨r, _, h4, h3, _⟩ := nodeRow hk hi
  have b1 := r.bk
  have e : (msT k F tb hp x2 inp).bt i = if i < tip0 k then tB k i.log2 else if tN k 0 2 == 7 then 3 else 0 := rfl
  rw [e]
  split
  · exact b1
  · split
    · rename_i hlt h7
      have hi_lt : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
      have hhi : i < 2 * tip0 k := hi.2
      have htb := fts_tip_bt k hk (beq_iff_eq.mp h7) i.log2 h4 (by omega) (by omega)
      rwa [htb] at b1
    · have := Nat.two_pow_pos (tB k i.log2); omega

/-- **Limits of the work arrays.** -/
theorem msT_lim (hk : k < 7) : Lim (msT k F tb hp x2 inp) := ⟨fun i hi h4 => (msT_room hk hi).2.2.1 h4, fun i hi _ => (nodeRow hk hi).1.cap2⟩

/-- Where an address of a node is, with the row and the place in it. -/
theorem own_row (hk : k < 7) {i a : Nat} (hi : 1 ≤ i) (h : Own (msT k F tb hp x2 inp) i a) :
    (0x110000 + 32 * i ≤ a ∧ a < 0x110000 + 32 * i + 32) ∨ ((2 ≤ i ∧ i < 2 * tip0 k) ∧
      ((tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 ≤ a ∧ a < tE k i.log2 + ((i - 2 ^ i.log2) * tN k i.log2 1 + tN k i.log2 1)) ∨
       (tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 ≤ a ∧ a < tL k i.log2 + ((i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 + 2 ^ tN k i.log2 5)) ∨
       (tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 ≤ a ∧ a < tU k i.log2 + ((i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 + 2 ^ tN k i.log2 5)))) := by
  rcases h with h | ⟨hN, h⟩
  · exact Or.inl h
  · have r := (msT_room hk hN).2.2.2
    have b := msT_bt hk hN
    have e1 : (msT k F tb hp x2 inp).eb i = tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 := rfl
    have e2 : (msT k F tb hp x2 inp).lb i = tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := rfl
    have e3 : (msT k F tb hp x2 inp).ub i = tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := rfl
    rw [e1, e2, e3] at h
    exact Or.inr ⟨hN, by omega⟩

/-- An address of two nodes: the depth of the first is not smaller. -/
theorem sep_le (hk : k < 7) {i j a : Nat} (hi : 1 ≤ i) (hi2 : i < 2 * tip0 k) (hj : 1 ≤ j) (hj2 : j < 2 * tip0 k) (h1 : Own (msT k F tb hp x2 inp) i a) (h2 : Own (msT k F tb hp x2 inp) j a) :
    i = j ∨ 2 ≤ i ∧ 2 ≤ j ∧ j.log2 ≤ i.log2 := by
  have t := heads_ok k hk
  rcases own_row hk hi h1 with p | ⟨n1, p⟩ <;> rcases own_row hk hj h2 with q | ⟨n2, q⟩
  · left; omega
  · obtain ⟨r, -, -, -, -⟩ := nodeRow hk n2
    have := r.e0; have := r.l0; have := r.lu
    omega
  · obtain ⟨r, -, -, -, -⟩ := nodeRow hk n1
    have := r.e0; have := r.l0; have := r.lu
    omega
  · right
    refine ⟨n1.1, n2.1, ?_⟩
    by_contra c
    obtain ⟨r1, a1, a2, a3, a4⟩ := nodeRow hk n1
    obtain ⟨r2, b1, b2, b3, b4⟩ := nodeRow hk n2
    obtain ⟨c1, c2⟩ := rows_apart k hk j.log2 b2 i.log2 a2 (by omega) (by omega) a1
    have s1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
    have s2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
    have s3 := slot (w := tN k j.log2 1) (show j - 2 ^ j.log2 < tH k j.log2 - 2 ^ j.log2 by omega)
    have := r1.e1; have := r1.l0; have := r1.lu; have := r2.e1; have := r2.l0; have := r2.lu
    omega

theorem msT_sep (hk : k < 7) {i j a : Nat} (hi : 1 ≤ i) (hi2 : i < 2 * tip0 k) (hj : 1 ≤ j) (hj2 : j < 2 * tip0 k) (h1 : Own (msT k F tb hp x2 inp) i a)
    (h2 : Own (msT k F tb hp x2 inp) j a) : i = j := by
  rcases sep_le hk hi hi2 hj hj2 h1 h2 with h | ⟨i1, j1, g1⟩
  · exact h
  rcases sep_le hk hj hj2 hi hi2 h2 h1 with h | ⟨-, -, g2⟩
  · exact h.symm
  have g : j.log2 = i.log2 := by omega
  have t := heads_ok k hk
  obtain ⟨r, a1, a2, a3, a4⟩ := nodeRow hk ⟨i1, hi2⟩
  obtain ⟨-, b1, b2, b3, b4⟩ := nodeRow hk ⟨j1, hj2⟩
  have p := own_row hk hi h1
  have q := own_row hk hj h2
  rw [g] at q b3 b4
  have e0 := r.e0; have e1 := r.e1; have l0 := r.l0; have lu := r.lu; have one := r.one; have two := r.two
  have s1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  have s2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  have s3 := slot (w := tN k i.log2 1) (show j - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  have s4 := slot (w := 2 ^ tN k i.log2 5) (show j - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  by_contra hne
  have d1 : i.log2 = 1 ∨ 2 ≤ i.log2 := by omega
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have k1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < j - 2 ^ i.log2 by omega)
    have k2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < j - 2 ^ i.log2 by omega)
    rcases d1 with d1 | d1
    · have := one d1; omega
    · have := two d1; omega
  · have k1 := slot (w := tN k i.log2 1) (show j - 2 ^ i.log2 < i - 2 ^ i.log2 by omega)
    have k2 := slot (w := 2 ^ tN k i.log2 5) (show j - 2 ^ i.log2 < i - 2 ^ i.log2 by omega)
    rcases d1 with d1 | d1
    · have := one d1; omega
    · have := two d1; omega

/-- **The real tables are good**, wherever `MsSpec3` allows the table, the heap and the stack. `F + 144` is the stack pointer of the caller. -/
theorem msT_ok (hk : k < 7) (hF : F % 8 = 0) (hF0 : 0xe10000 ≤ F) (hF1 : F + 144 ≤ MEMORY_BYTES) (ht : tb % 8 = 0) (ht0 : F + 144 ≤ tb) (ht1 : tb + 640 ≤ MEMORY_BYTES)
    (hh : hp % 8 = 0) (hh0 : 0x1060 ≤ hp) (hh1 : hp + 128 * tip0 k ≤ MS_STATE) : TabOK (msT k F tb hp x2 inp) := by
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := heads_ok k hk
  have eE : ∀ i, (msT k F tb hp x2 inp).eb i = tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 := fun _ => rfl
  have eL : ∀ i, (msT k F tb hp x2 inp).lb i = tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := fun _ => rfl
  have eU : ∀ i, (msT k F tb hp x2 inp).ub i = tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := fun _ => rfl
  have eB : ∀ i, (msT k F tb hp x2 inp).bt i = if i < tip0 k then tB k i.log2 else if tN k 0 2 == 7 then 3 else 0 := fun _ => rfl
  have eW : ∀ d j, (msT k F tb hp x2 inp).w d j = BitVec.ofNat 64 (tN k d j) := wordN k
  have sh' : ∀ i, (msT k F tb hp x2 inp).Nd i → ((msT k F tb hp x2 inp).w i.log2 5).toNat = tN k i.log2 5 := fun i hi => rfl
  have tbo : ∀ a, (msT k F tb hp x2 inp).tb ≤ a → a < (msT k F tb hp x2 inp).tb + 640 → ¬ Scr (msT k F tb hp x2 inp) a ∧ (a < 0x110000 ∨ srTabHi ≤ a) := fun a h1 _ => by
    have h1' : tb ≤ a := h1
    show ¬ ((0x1000 ≤ a ∧ a < 0x1060) ∨ F + 112 ≤ a ∧ a < F + 144) ∧ _
    omega
  refine ⟨⟨t1, t2⟩, ⟨t4, t5⟩, ⟨hF, hF0, hF1⟩, ⟨ht, ht1, Or.inr (by change 0xe10000 ≤ tb; omega)⟩, ⟨hh, hh1⟩, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i j a h1 h2 h3 h4 h5 h6 => msT_sep hk h1 h2 h3 h4 h5 h6, fun i hi h4 => ?_, tbo, hh0⟩
  all_goals obtain ⟨r, a1, a2, a3, a4⟩ := nodeRow hk hi
  all_goals have s1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  all_goals have s2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  all_goals have hr := msT_room hk hi
  all_goals have hb := msT_bt hk hi
  · have m1 : (i - 2 ^ i.log2) * tN k i.log2 1 % 8 = 0 := by rw [Nat.mul_mod, r.al1]; simp
    have z1 := r.al2; have z2 := r.e0; have z3 := r.e1
    refine ⟨?_, ?_⟩
    · rw [eW, eW, eE, ← BitVec.ofNat_mul, bv_ofNat_add]
      exact congrArg _ (linW a3)
    · rw [eE]; omega
  · exact ⟨eW _ _, hr.2.1, by omega⟩
  · have x1 : (i ^^^ 1) / 2 = i / 2 := by rw [Nat.xor_div_two]; simp
    have x2 : (i ^^^ 1) % 2 = (i + 1) % 2 := Nat.xor_mod_two_eq
    have i2 := hi.1
    have i3 : i < 2 * tip0 k := hi.2
    have lg : (i ^^^ 1).log2 = i.log2 := by rw [log2_half (by omega : 2 ≤ i ^^^ 1), log2_half i2, x1]
    have lt : (i ^^^ 1 < tip0 k) = (i < tip0 k) := propext (by omega)
    have b20 := r.b20
    refine ⟨by rw [eB]; split <;> (try split) <;> omega, by rw [eB, eB, lg]; simp only [lt], ?_⟩
    show if i < tip0 k then _ else _
    split
    · rename_i c; rw [eW, eB, if_pos c, ← r.bits]
    · rename_i c; rw [eB, if_neg c]; rfl
  · rw [sh' i hi]; exact r.sh
  · have m1 : (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 % 8 = 0 := by rw [Nat.mul_mod, r.al3]; simp
    have z1 := r.al4; have z2 := r.l0; have z3 := r.lu; have z4 := r.u1
    refine ⟨?_, ?_⟩
    · rw [sh' i hi, eW, eL]; exact shiftW r.sh a3
    · rw [eL]; omega
  · have m1 : (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 % 8 = 0 := by rw [Nat.mul_mod, r.al3]; simp
    have z1 := r.al5; have z2 := r.l0; have z3 := r.lu; have z4 := r.u1
    refine ⟨?_, ?_⟩
    · rw [sh' i hi, eW, eU]; exact shiftW r.sh a3
    · rw [eU]; omega
  · have z := r.two ((Nat.le_log2 (by omega)).mpr (by omega))
    left; rw [eL, eU]; omega

end ShrincsGolfCandidate.S2769.Machine.Sr
