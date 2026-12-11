import ShrincsGolfCandidate.Match.Machine.FtsSignBase

/-! # `bgs_sign`: the path in the chosen tree, and the loop that copies it
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Opening a chosen tree in the heap -/

/-- All paths down the tree have `n` steps. -/
def full : Tr → Nat → Bool
  | .tip _, 0 => true
  | .join _ _ a b, n + 1 => full a n && full b n
  | _, _ => false
theorem full_fts : full (ftsShape 4) 4 = true ∧ full (ftsShape 5) 5 = true ∧ full (ftsShape 6) 6 = true := by decide +kernel

theorem fit_val : ∀ {t : Tr} {x : VT}, Fit t x → InMerkle x.val
  | .tip _, .low _ _, h => h.1
  | .join _ _ _ _, .up _ _ _, h => h.1
  | .tip _, .up _ _ _, h => h.elim
  | .join _ _ _ _, .low _ _, h => h.elim
theorem vt_node {s : MachineState} {heap : Word} {x : VT} {i : Nat} (h : VTAt s heap x i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val := by
  cases x <;> exact h.1

theorem route_succ (n j : Nat) : route (n + 1) j = j.testBit n :: route n j := by
  unfold route; rw [List.range_succ, List.reverse_append, List.map_append]; rfl

/-- The path `o` ends at node `j` of the heap, `n` levels down: its nonce, and the siblings on the way. -/
def Opens (s : MachineState) (heap : Word) (n j : Nat) (o : List Node × Nat) : Prop :=
  s.getMem (heap + BitVec.ofNat 64 (32 * j + 24)) = BitVec.ofNat 64 o.2 ∧ o.1.length = n ∧
    ∀ k < n, NodeAt s (heap + BitVec.ofNat 64 (32 * (j / 2 ^ k ^^^ 1))) (o.1.getD k 0) ∧ InMerkle (o.1.getD k 0)

theorem Opens.snoc {s : MachineState} {heap : Word} {n j : Nat} {o : List Node × Nat} {z : Node} (h : Opens s heap n j o)
    (hz : NodeAt s (heap + BitVec.ofNat 64 (32 * (j / 2 ^ n ^^^ 1))) z) (hm : InMerkle z) : Opens s heap (n + 1) j (o.1 ++ [z], o.2) := by
  refine ⟨h.1, by rw [List.length_append, h.2.1]; rfl, fun k hk => ?_⟩
  by_cases hk' : k < n
  · have e : (o.1 ++ [z]).getD k 0 = o.1.getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h.2.1]; exact hk')]
    dsimp only; rw [e]; exact h.2.2 k hk'
  · obtain rfl : k = n := by omega
    have e : (o.1 ++ [z]).getD k 0 = z := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h.2.1]), h.2.1, Nat.sub_self]; rfl
    dsimp only; rw [e]; exact ⟨hz, hm⟩

theorem half (j n : Nat) : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + (if j.testBit n then 1 else 0) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega
theorem flip (m : Nat) : (2 * m) ^^^ 1 = 2 * m + 1 ∧ (2 * m + 1) ^^^ 1 = 2 * m := by
  have a : (2 * m ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp
  have b : ((2 * m + 1) ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp; omega
  have c : (2 * m ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq]; omega
  have d : ((2 * m + 1) ^^^ 1) % 2 = 0 := by rw [Nat.xor_mod_two_eq]; omega
  omega

/-- One step down, from node `j / 2 ^ (n + 1)` with the children `x` and `y`. -/
theorem opens_step {s : MachineState} {heap : Word} {n j : Nat} {a b : Tr} {x y : VT} (hx : Fit a x) (hy : Fit b y)
    (h1 : VTAt s heap x (2 * (j / 2 ^ (n + 1)))) (h2 : VTAt s heap y (2 * (j / 2 ^ (n + 1)) + 1))
    (ix : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) → Opens s heap n j (x.path (route n j)))
    (iy : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + 1 → Opens s heap n j (y.path (route n j))) :
    Opens s heap (n + 1) j (((if j.testBit n then y else x).path (route n j)).1 ++ [(if j.testBit n then x else y).val], ((if j.testBit n then y else x).path (route n j)).2) := by
  have e := half j n
  have f := flip (j / 2 ^ (n + 1))
  by_cases hb : j.testBit n = true
  · rw [if_pos hb] at e
    rw [if_pos hb, if_pos hb]
    exact (iy e).snoc (by rw [e, f.2]; exact vt_node h1) (fit_val hx)
  · rw [if_neg hb, Nat.add_zero] at e
    rw [if_neg hb, if_neg hb]
    exact (ix e).snoc (by rw [e, f.1]; exact vt_node h2) (fit_val hy)

theorem opens_vt {s : MachineState} {heap : Word} {j : Nat} : ∀ {n : Nat} {t : Tr} {x : VT}, full t n = true → Fit t x → VTAt s heap x (j / 2 ^ n) →
    Opens s heap n j (x.path (route n j))
  | 0, .tip _, .low _ _, _, _, h => ⟨by have := h.2; rw [pow_zero, Nat.div_one] at this; exact this, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, .join _ _ a b, .up v x y, hf, hx, h => by
    have hf := Bool.and_eq_true_iff.1 hf
    rw [route_succ]
    exact opens_step hx.2.1 hx.2.2 h.2.1 h.2.2 (fun e => opens_vt hf.1 hx.2.1 (by rw [e]; exact h.2.1)) fun e => opens_vt hf.2 hx.2.2 (by rw [e]; exact h.2.2)
  | 0, .tip _, .up _ _ _, _, h, _ => h.elim
  | 0, .join _ _ _ _, _, h, _, _ => by cases h
  | _ + 1, .tip _, _, h, _, _ => by cases h
  | _ + 1, .join _ _ _ _, .low _ _, _, h, _ => h.elim

/-- **The opened path**, for node `j` in the lowest row of a tree of height `n`. -/
theorem opens_pair {s : MachineState} {heap : Word} {j n : Nat} {t : Tr} {p : VT × VT} (hf : full t (n + 1) = true) (h : PairAt s heap t p) (hj : j / 2 ^ (n + 1) = 1) :
    Opens s heap (n + 1) j (openPair p (route (n + 1) j)) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases t with
  | tip _ => exact h1.elim
  | join b c tl tr =>
    have hf := Bool.and_eq_true_iff.1 hf
    rw [route_succ]
    exact opens_step h1.1 h1.2 (by rw [hj]; exact h2) (by rw [hj]; exact h3) (fun e => opens_vt hf.1 h1.1 (by rw [e, hj]; exact h2))
      fun e => opens_vt hf.2 h1.2 (by rw [e, hj]; exact h3)

/-! ### Helpers for the path copy -/

theorem hiBit_zero {x : Node} (h : InMerkle x) : nodeHiBit x = 0 := by
  have h' : x.toNat < 2 ^ 128 := lt_of_lt_of_le h (by decide)
  unfold nodeHiBit
  rw [if_neg]
  rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow h']; decide

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
