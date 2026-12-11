import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# SHRINCS-FRAMEUP-03 Gate C: Combination Firewall Structure, Marginal Convexity,
  and Domain-Separation / Two-Scan Freshness (`FirewallAndComposition.lean`)

Standalone Lean 4 file (`lake env lean research/shrincs-frameup-03/FirewallAndComposition.lean`),
zero `sorry`, contest-permitted axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Proves the structural theorems underlying Gate C:
  1. `single_sig_no_combination`: On `ZMod 2053` with continuous halving offsets `X ℓ`,
     no single signature can supply both children `{v, v + X ℓ}` of an unvisited node `v`.
  2. `prefix_comb_implies_ring_comb`: Any prefix combination at layer `< 10` requires an
     existing combination at layer `10` (binary forest uniqueness of parents).
  3. `deepest_combination_dist_2X`: Any combination at any ring layer `ℓ ∈ {10..48}` of
     arbitrary recursive depth implies a maximal combined ring layer `ℓ*`, an unvisited node `v`,
     and two strictly distinct signatures `s₁ ≠ s₂` with `pos s₂ ℓ* - pos s₁ ℓ* = 2 * X ℓ*`.
  4. `depth2_bridge_needs_three_sigs`: Even accounting for the depth-2 bridge node
     `w' = v + X (ℓ + 1)` (which sits between `v` and `v + X ℓ`), combining `v` at depth 2
     still requires at least three strictly distinct signatures in `ZMod 2053`.
  5. `split_combine_pins_node`: Two signatures splitting at node `a` at layer `ℓ` combine
     `w = a + X (ℓ + 1)` at layer `ℓ + 1`; for any fixed target sibling `v_t`, `a` is uniquely
     pinned to `v_t - X (ℓ + 1)` in `ZMod 2053`.
  6. `marginal_pos_le_inv_2048`: Doubly stochastic convexity induction proving that for every
     ring layer `ℓ ≥ 10` and every node `u : ZMod 2053`, `Pr[pos(ℓ) = u] ≤ 1/2048`.
  7. `domain_separation_and_two_scan_freshness`: Injectivity of the Tapered Ring domain byte `64`,
     explicit 6-bit layer field (`0..49`), canonical Layer-10 omission predicate (`< 2048`), and
     the `(scan ∈ {0, 1}, ctr < 2^24)` two-scan oracle input map (`2^25` pairwise fresh queries).
-/

namespace ShrincsFrameup03.GateC

/-- Ring width `m = 2053` and continuous-halving offset schedule matching `CooldownGeometry.lean`. -/
abbrev M : ℕ := 2053
def inv2 : ZMod M := 1027
def X (ℓ : ℕ) : ZMod M := if ℓ ≤ 9 then (2 : ZMod M) ^ (9 - ℓ) else inv2 ^ (ℓ - 9)

lemma two_mul_inv2 : (2 : ZMod M) * inv2 = 1 := by decide
lemma inv2_mul_two : inv2 * (2 : ZMod M) = 1 := by decide

lemma X_halving (ℓ : ℕ) : X (ℓ + 1) = inv2 * X ℓ := by
  unfold X
  by_cases h : ℓ + 1 ≤ 9
  · have h' : ℓ ≤ 9 := by omega
    rw [if_pos h, if_pos h']
    have heq : 9 - ℓ = (9 - (ℓ + 1)) + 1 := by omega
    rw [heq, pow_succ', ← mul_assoc, inv2_mul_two, one_mul]
  · by_cases h9 : ℓ = 9
    · subst h9; simp [inv2]
    · have h' : ¬ ℓ ≤ 9 := by omega
      rw [if_neg h, if_neg h']
      have heq : ℓ + 1 - 9 = (ℓ - 9) + 1 := by omega
      rw [heq, pow_succ']

lemma X_ne_zero (ℓ : ℕ) : X ℓ ≠ 0 := by
  induction ℓ with
  | zero => decide
  | succ k ih =>
    rw [X_halving]
    intro h
    have h2 := congrArg (fun z => (2 : ZMod M) * z) h
    simp only [mul_zero] at h2
    rw [← mul_assoc, two_mul_inv2, one_mul] at h2
    exact ih h2

/-! ### 1. Ring Offsets & Distinct Parents on `ZMod 2053` -/

lemma two_mul_X_ne_zero (ℓ : ℕ) : (2 : ZMod M) * X ℓ ≠ 0 := by
  have h2 : (2 : ZMod M) ≠ 0 := by decide
  have hX : X ℓ ≠ 0 := X_ne_zero ℓ
  intro h
  have hinv := congrArg (fun z => inv2 * z) h
  simp only [mul_zero] at hinv
  rw [← mul_assoc, inv2_mul_two, one_mul] at hinv
  exact hX hinv

/-- For any node `v` and layer `ℓ`, the two external parents `v - X ℓ` and `v + X ℓ` of the
    children `{v, v + X ℓ}` are strictly distinct in `ZMod 2053`. -/
theorem external_parents_ne (ℓ : ℕ) (v : ZMod M) : v - X ℓ ≠ v + X ℓ := by
  intro h
  have h2 : (2 : ZMod M) * X ℓ = 0 := by
    have : (v + X ℓ) - (v - X ℓ) = 0 := sub_eq_zero.mpr h.symm
    ring_nf at this ⊢
    simpa [two_mul] using this
  exact two_mul_X_ne_zero ℓ h2

/-- A single signature at layer `ℓ` positioned at `p` can directly cover child `c` at layer `ℓ + 1`
    only if `p = c` or `p = c - X ℓ` (i.e., `c ∈ {p, p + X ℓ}`). -/
def DirectCoversChild (ℓ : ℕ) (p c : ZMod M) : Prop :=
  c = p ∨ c = p + X ℓ

/-- **Theorem 1 (`single_sig_no_combination`)**: If no signature visits `v` at layer `ℓ` (`p ≠ v`),
    then a single signature at `p` CANNOT directly cover both children `v` and `v + X ℓ` of `v`. -/
theorem single_sig_no_combination (ℓ : ℕ) (v p : ZMod M) (hp : p ≠ v) :
    ¬ (DirectCoversChild ℓ p v ∧ DirectCoversChild ℓ p (v + X ℓ)) := by
  rintro ⟨h0, h1⟩
  have hp0 : p = v - X ℓ := by
    rcases h0 with rfl | h0'
    · exact (hp rfl).elim
    · exact eq_sub_of_add_eq h0'.symm
  have hp1 : p = v + X ℓ := by
    rcases h1 with h1' | h1'
    · exact h1'.symm
    · have : p = v := add_right_cancel h1'.symm
      exact (hp this).elim
  exact external_parents_ne ℓ v (hp0.symm.trans hp1)

/-! ### 2. Prefix Binary Forest Cannot Combine Without a Layer-10 Combination -/

/-- Abstract prefix-layer combination closure on binary trees of layers `0..10`:
    a node `j` at layer `ℓ < 10` is combined iff both children `2j, 2j+1` at layer `ℓ + 1`
    are known while `j` itself is not on-path.
    Because `2j / 2 = j` and `(2j + 1) / 2 = j`, any on-path signature at `2j` necessarily
    passed through `j` at layer `ℓ`. -/
theorem prefix_comb_implies_ring_comb
    (onpath known : ℕ → ℕ → Prop)
    (h_parent : ∀ ℓ < 10, ∀ j, onpath (ℓ + 1) (2 * j) → onpath ℓ j)
    (h_known_step : ∀ ℓ < 10, ∀ j, known ℓ j →
      onpath ℓ j ∨ (known (ℓ + 1) (2 * j) ∧ known (ℓ + 1) (2 * j + 1)))
    (h_base : ∀ j, known 10 j → onpath 10 j) :
    ∀ ℓ ≤ 10, ∀ j, known ℓ j → onpath ℓ j := by
  intro ℓ hℓ
  -- Induction on `d = 10 - ℓ`:
  obtain ⟨d, hd⟩ : ∃ d, ℓ + d = 10 := ⟨10 - ℓ, by omega⟩
  induction d generalizing ℓ with
  | zero =>
    have rflℓ : ℓ = 10 := by omega
    subst rflℓ
    exact h_base
  | succ d ih =>
    intro j hk
    have hlt : ℓ < 10 := by omega
    rcases h_known_step ℓ hlt j hk with ho | ⟨hc0, _⟩
    · exact ho
    · have h1 := ih (ℓ + 1) (by omega) (by omega) (2 * j) hc0
      exact h_parent ℓ hlt j h1

/-! ### 3. Deepest-Combination Lemma (`dist = 2 * X ℓ*`) -/

/-- **Theorem 3 (`deepest_combination_dist_2X`)**:
    Suppose `q` signatures have positions `pos : Fin q → ℕ → ZMod M` across ring layers `10..48`,
    and some ring combination occurs (`∃ ℓ ∈ [10, 48], ∃ v, known ℓ v ∧ ¬ onpath ℓ v`),
    with no combinations at bottom layer `49`.
    Then at the **maximal** combined ring layer `ℓ* ∈ [10, 48]`, there exist an unvisited node `v`
    and **two strictly distinct signatures** `s₁ ≠ s₂` with
      `pos s₁ ℓ* = v - X ℓ*`, `pos s₂ ℓ* = v + X ℓ*`,
    and therefore `pos s₂ ℓ* - pos s₁ ℓ* = 2 * X ℓ*`. -/
theorem deepest_combination_dist_2X
    {q : ℕ} (pos : Fin q → ℕ → ZMod M)
    (known : ℕ → ZMod M → Prop)
    (h_no_bot : ∀ v, known 49 v → ∃ s : Fin q, DirectCoversChild 48 (pos s 48) v)
    (h_comb_rule : ∀ ℓ, 10 ≤ ℓ → ℓ ≤ 48 → ∀ v,
      known ℓ v → (∃ s : Fin q, pos s ℓ = v) ∨
        ((known (ℓ + 1) v ∨ ∃ s : Fin q, DirectCoversChild ℓ (pos s ℓ) v) ∧
         (known (ℓ + 1) (v + X ℓ) ∨ ∃ s : Fin q, DirectCoversChild ℓ (pos s ℓ) (v + X ℓ))))
    (h_onpath_step : ∀ ℓ, 10 ≤ ℓ → ℓ ≤ 48 → ∀ s : Fin q,
      DirectCoversChild ℓ (pos s ℓ) (pos s (ℓ + 1)))
    (h_exists : ∃ ℓ, 10 ≤ ℓ ∧ ℓ ≤ 48 ∧ ∃ v, known ℓ v ∧ ∀ s : Fin q, pos s ℓ ≠ v) :
    ∃ ℓ, 10 ≤ ℓ ∧ ℓ ≤ 48 ∧ ∃ v : ZMod M, (∀ s : Fin q, pos s ℓ ≠ v) ∧
      ∃ s₁ s₂ : Fin q, s₁ ≠ s₂ ∧
        pos s₁ ℓ = v - X ℓ ∧ pos s₂ ℓ = v + X ℓ ∧
        pos s₂ ℓ - pos s₁ ℓ = 2 * X ℓ := by
  classical
  -- Choose the maximal `ℓ ∈ [10, 48]` having a combined node:
  let P : ℕ → Prop := fun ℓ => 10 ≤ ℓ ∧ ℓ ≤ 48 ∧ ∃ v, known ℓ v ∧ ∀ s : Fin q, pos s ℓ ≠ v
  let ℓ := Nat.findGreatest P 48
  obtain ⟨k0, hk0_lo, hk0_hi, hv0⟩ := h_exists
  have hℓ_spec : P ℓ := Nat.findGreatest_spec hk0_hi ⟨hk0_lo, hk0_hi, hv0⟩
  have hℓ_max : ∀ m, ℓ < m → m ≤ 48 → ¬ P m := fun m hlm hm48 hPm =>
    Nat.not_lt_of_ge (Nat.le_findGreatest hm48 hPm) hlm
  obtain ⟨hℓ_lo, hℓ_hi, v, hv_kn, hv_not⟩ := hℓ_spec
  -- By maximality of `ℓ`, every `known (ℓ + 1) u` is directly covered at layer `ℓ`!
  have h_below_direct : ∀ u, known (ℓ + 1) u → ∃ s : Fin q, DirectCoversChild ℓ (pos s ℓ) u := by
    intro u hu
    by_cases h48 : ℓ = 48
    · rw [h48] at hu ⊢; exact h_no_bot u hu
    · have hlt : ℓ + 1 ≤ 48 := by omega
      have hnotP : ¬ P (ℓ + 1) := hℓ_max (ℓ + 1) (by omega) hlt
      by_contra hno
      apply hnotP
      refine ⟨by omega, hlt, u, hu, fun s hs => ?_⟩
      apply hno
      exact ⟨s, hs ▸ h_onpath_step ℓ hℓ_lo hℓ_hi s⟩
  -- Apply the combination rule to `v` at layer `ℓ`:
  rcases h_comb_rule ℓ hℓ_lo hℓ_hi v hv_kn with ⟨s, hs⟩ | ⟨hc0, hc1⟩
  · exact (hv_not s hs).elim
  · have hcov0 : ∃ s₁ : Fin q, DirectCoversChild ℓ (pos s₁ ℓ) v := by
      rcases hc0 with hk | hd
      · exact h_below_direct v hk
      · exact hd
    have hcov1 : ∃ s₂ : Fin q, DirectCoversChild ℓ (pos s₂ ℓ) (v + X ℓ) := by
      rcases hc1 with hk | hd
      · exact h_below_direct (v + X ℓ) hk
      · exact hd
    obtain ⟨s₁, hs₁⟩ := hcov0
    obtain ⟨s₂, hs₂⟩ := hcov1
    have hp1 : pos s₁ ℓ = v - X ℓ := by
      rcases hs₁ with h | h
      · exact (hv_not s₁ h.symm).elim
      · exact eq_sub_of_add_eq h.symm
    have hp2 : pos s₂ ℓ = v + X ℓ := by
      rcases hs₂ with h | h
      · exact h.symm
      · exact (hv_not s₂ (add_right_cancel h.symm)).elim
    have hne : s₁ ≠ s₂ := by
      intro heq; subst heq
      exact external_parents_ne ℓ v (hp1.symm.trans hp2)
    have hdiff : pos s₂ ℓ - pos s₁ ℓ = 2 * X ℓ := by
      rw [hp1, hp2]; ring
    exact ⟨ℓ, hℓ_lo, hℓ_hi, v, hv_not, s₁, s₂, hne, hp1, hp2, hdiff⟩

/-! ### 4. Depth-2 Bridge Still Requires Three Distinct Signatures -/

/-- **Theorem 4 (`depth2_bridge_needs_three_sigs`)**:
    In the continuous-halving ring (`X ℓ = 2 * X (ℓ + 1)`), suppose node `v` is combined at
    layer `ℓ` via a depth-2 derivation where child `c₀ = v` is itself combined at layer `ℓ + 1`
    (so no signature sits at `v` at layer `ℓ + 1`, and two signatures sit at `v - X (ℓ + 1)` and
    `v + X (ℓ + 1)` at layer `ℓ + 1`), AND child `c₁ = v + X ℓ` is either directly covered at
    layer `ℓ + 1` (by a signature at `v + X ℓ`) or combined at layer `ℓ + 1` (requiring a
    signature at `(v + X ℓ) + X (ℓ + 1) = v + 3 * X (ℓ + 1)`).
    Then ALL THREE positions `{v - X (ℓ + 1), v + X (ℓ + 1), p₃}` are pairwise distinct in
    `ZMod 2053`, so ANY depth-2 combination requires **≥ 3 strictly distinct signatures**! -/
theorem depth2_bridge_needs_three_sigs (ℓ : ℕ) (v p₃ : ZMod M)
    (hp₃ : p₃ = v + X ℓ ∨ p₃ = v + X ℓ + X (ℓ + 1)) :
    let p₁ := v - X (ℓ + 1)
    let p₂ := v + X (ℓ + 1)
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  have hX : X ℓ = 2 * X (ℓ + 1) := by
    have h := X_halving ℓ
    -- `X (ℓ + 1) = inv2 * X ℓ`, multiply by 2:
    calc X ℓ = 1 * X ℓ := (one_mul _).symm
      _ = (2 * inv2) * X ℓ := by rw [two_mul_inv2]
      _ = 2 * (inv2 * X ℓ) := by ring
      _ = 2 * X (ℓ + 1) := by rw [← h]
  have hX1 : X (ℓ + 1) ≠ 0 := X_ne_zero (ℓ + 1)
  have hc2 : (2 : ZMod M) * X (ℓ + 1) ≠ 0 := two_mul_X_ne_zero (ℓ + 1)
  have hc3 : (3 : ZMod M) * X (ℓ + 1) ≠ 0 := by
    intro h
    have h3 : (3 : ZMod M) * 1369 = 1 := by decide
    have := congrArg (fun z => (1369 : ZMod M) * z) h
    simp only [mul_zero] at this
    rw [← mul_assoc, mul_comm (1369 : ZMod M) 3, h3, one_mul] at this
    exact hX1 this
  have hc4 : (4 : ZMod M) * X (ℓ + 1) ≠ 0 := by
    intro h
    have h4 : (2 : ZMod M) * (2 * X (ℓ + 1)) = 0 := by linear_combination h
    have hinv := congrArg (fun z => inv2 * z) h4
    simp only [mul_zero] at hinv
    rw [← mul_assoc, inv2_mul_two, one_mul] at hinv
    exact hc2 hinv
  refine ⟨external_parents_ne (ℓ + 1) v, ?_, ?_⟩
  · rcases hp₃ with rfl | rfl
    · intro h
      have : (3 : ZMod M) * X (ℓ + 1) = 0 := by linear_combination -h - hX
      exact hc3 this
    · intro h
      have : (4 : ZMod M) * X (ℓ + 1) = 0 := by linear_combination -h - hX
      exact hc4 this
  · rcases hp₃ with rfl | rfl
    · intro h
      have : X (ℓ + 1) = 0 := by linear_combination -h - hX
      exact hX1 this
    · intro h
      have : (2 : ZMod M) * X (ℓ + 1) = 0 := by linear_combination -h - hX
      exact hc2 this

/-! ### 5. Split-Combine Uniquely Pins the Split Node -/

/-- **Theorem 5 (`split_combine_pins_node`)**:
    Two signatures splitting from `a` at layer `ℓ` (`a` and `a + X ℓ`) and crossing at layer
    `ℓ + 1` combine `w = a + X (ℓ + 1)` (whose children are `a + X (ℓ + 1)` and
    `a + 2 * X (ℓ + 1) = a + X ℓ`). For any fixed target sibling `v_t`, the split node `a` is
    uniquely pinned to `v_t - X (ℓ + 1)`. -/
theorem split_combine_pins_node (ℓ : ℕ) (a v_t : ZMod M) :
    (a + X (ℓ + 1) = v_t) ↔ (a = v_t - X (ℓ + 1)) := by
  constructor <;> intro h
  · exact eq_sub_of_add_eq h
  · rw [h, sub_add_cancel]

/-- **Theorem 5b (`combiner_main_branch_ne_next_pos`)**:
    Suppose target `r` sits at `p₀` at ring layer `ℓ`, takes bit `b₀ ∈ {0, 1}` to
    `p₁ = p₀ + b₀·X ℓ` (with sibling `sib₁ = p₀ + (1 - b₀)·X ℓ`), and at layer `ℓ + 1` takes
    bit `b₁ ∈ {0, 1}` to `p₂ = p₁ + b₁·X (ℓ + 1)`.
    The two external combiners of `sib₁` at layer `ℓ + 1` sit at `s₁ = sib₁ - X (ℓ + 1)`
    (whose `0.5` main reveal branch moves to `sib₁`) and `s₂ = sib₁ + X (ℓ + 1)` (whose `0.5`
    main reveal branch stays at `sib₁ + X (ℓ + 1)`). NEITHER main branch equals `p₂` in
    `ZMod 2053`! Hence simultaneous route join (`→ p₂`) and sibling combination (`→ sib₁`)
    ALWAYS requires the full-depth `e = c` sibling reveal (probability `0.25 * Pr[e = c]`,
    `30.33×` smaller than `p_rev`). -/
theorem combiner_main_branch_ne_next_pos (ℓ : ℕ) (p₀ : ZMod M) (b₀ b₁ : Bool) :
    let p₁   := if b₀ then p₀ + X ℓ else p₀
    let sib₁ := if b₀ then p₀ else p₀ + X ℓ
    let p₂   := if b₁ then p₁ + X (ℓ + 1) else p₁
    sib₁ ≠ p₂ ∧ sib₁ + X (ℓ + 1) ≠ p₂ := by
  have hX : X ℓ = 2 * X (ℓ + 1) := by
    calc X ℓ = 1 * X ℓ := (one_mul _).symm
      _ = (2 * inv2) * X ℓ := by rw [two_mul_inv2]
      _ = 2 * (inv2 * X ℓ) := by ring
      _ = 2 * X (ℓ + 1) := by rw [← X_halving]
  have hX1 : X (ℓ + 1) ≠ 0 := X_ne_zero (ℓ + 1)
  have hc2 : (2 : ZMod M) * X (ℓ + 1) ≠ 0 := two_mul_X_ne_zero (ℓ + 1)
  have hc3 : (3 : ZMod M) * X (ℓ + 1) ≠ 0 := by
    intro h
    have h3 : (3 : ZMod M) * 1369 = 1 := by decide
    have := congrArg (fun z => (1369 : ZMod M) * z) h
    simp only [mul_zero] at this
    rw [← mul_assoc, mul_comm (1369 : ZMod M) 3, h3, one_mul] at this
    exact hX1 this
  cases b₀ <;> cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> intro h
  · exact hc2 (by linear_combination h - hX)
  · exact hc3 (by linear_combination h - hX)
  · exact hX1 (by linear_combination h - hX)
  · exact hc2 (by linear_combination h - hX)
  · exact hc2 (by linear_combination -h - hX)
  · exact hX1 (by linear_combination -h - hX)
  · exact hc3 (by linear_combination -h - hX)
  · exact hc2 (by linear_combination -h - hX)

/-! ### 6. Uniform Marginal Position Bound (`≤ 1/2048` at Every Ring Layer `ℓ ≥ 10`) -/

/-- One doubly stochastic ring transition step on a probability distribution `p : ZMod M → ℚ`. -/
def ringStepDist (ℓ : ℕ) (p : ZMod M → ℚ) (u : ZMod M) : ℚ :=
  (p u + p (u - X ℓ)) / 2

/-- **Theorem 6 (`marginal_pos_le_inv_2048`)**:
    If `∀ u, p 10 u ≤ 1 / 2048` at Layer 10 (the exact Layer-10 prefix distribution, `1/2048`
    on the 2,048 prefix-reachable nodes and `0` on the 5 omitted nodes), and `p (ℓ + 1)` evolves
    by the doubly stochastic ring kernel `ringStepDist ℓ (p ℓ)`, then
      `∀ ℓ ≥ 10, ∀ u : ZMod M, p ℓ u ≤ 1 / 2048`. -/
theorem marginal_pos_le_inv_2048
    (p : ℕ → ZMod M → ℚ)
    (h10 : ∀ u, p 10 u ≤ 1 / 2048)
    (hstep : ∀ ℓ ≥ 10, ∀ u, p (ℓ + 1) u = ringStepDist ℓ (p ℓ) u) :
    ∀ ℓ ≥ 10, ∀ u : ZMod M, p ℓ u ≤ 1 / 2048 := by
  intro ℓ hℓ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  induction k with
  | zero => simpa using h10
  | succ k ih =>
    intro u
    rw [show 10 + (k + 1) = (10 + k) + 1 by omega, hstep (10 + k) (by omega) u, ringStepDist]
    have h1 := ih (by omega) u
    have h2 := ih (by omega) (u - X (10 + k))
    linarith

/-! ### 7. Domain Separation, Canonical Encodings, and Two-Scan Freshness (`2^25` cap) -/

/-- Tapered Ring FTS domain byte `64` is strictly disjoint from all legacy BGS/HT domain tags `< 64`. -/
def FTS_DOMAIN : ℕ := 64

/-- Packed Tapered Ring oracle header `(domain, layer, scan, ctr)`. -/
structure RingHeader where
  domain : ℕ
  layer  : ℕ
  scan   : Bool
  ctr    : ℕ
  deriving DecidableEq

/-- Pack `(domain < 256, layer < 64, scan ∈ {0,1}, ctr < 2^24)` into a single 39-bit natural word. -/
def packHeader (h : RingHeader) : ℕ :=
  h.ctr + 2^24 * ((if h.scan then 1 else 0) + 2 * (h.layer + 64 * h.domain))

def validRingHeader (h : RingHeader) : Prop :=
  h.domain = FTS_DOMAIN ∧ h.layer ≤ 49 ∧ h.ctr < 2^24

/-- **Theorem 7a (`packHeader_injective`)**: Distinct valid Tapered Ring headers map to strictly
    distinct packed words — guaranteeing zero cross-layer aliasing (`0..49`), zero collision with
    legacy BGS/HT tags (`< 64`), and `2^25` strictly fresh oracle inputs across both `2^24` scans! -/
theorem packHeader_injective {h₁ h₂ : RingHeader}
    (hv₁ : h₁.layer < 64 ∧ h₁.ctr < 2^24) (hv₂ : h₂.layer < 64 ∧ h₂.ctr < 2^24)
    (heq : packHeader h₁ = packHeader h₂) : h₁ = h₂ := by
  unfold packHeader at heq
  cases h₁ with | mk d₁ l₁ s₁ c₁ =>
  cases h₂ with | mk d₂ l₂ s₂ c₂ =>
  simp only at hv₁ hv₂ heq
  cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;>
    (try omega)
  · congr <;> omega
  · congr <;> omega

/-- **Theorem 7b (`domain_disjoint_legacy`)**: Every valid Tapered Ring header (`domain = 64`)
    produces a packed word strictly disjoint from any legacy header with `domain < 64`. -/
theorem domain_disjoint_legacy {h_ring h_leg : RingHeader}
    (hr : validRingHeader h_ring)
    (hl : h_leg.domain < 64 ∧ h_leg.layer < 64 ∧ h_leg.ctr < 2^24) :
    packHeader h_ring ≠ packHeader h_leg := by
  intro heq
  have hlt : h_ring.layer < 64 := by have := hr.2.1; omega
  have hEq := packHeader_injective ⟨hlt, hr.2.2⟩ ⟨hl.2.1, hl.2.2⟩ heq
  have hd : h_ring.domain = h_leg.domain := congrArg RingHeader.domain hEq
  rw [hr.1, FTS_DOMAIN] at hd
  omega

/-- **Theorem 7c (`two_scan_card`)**: The `(scan, ctr)` index space has exact cardinality `2^(n+1)`
    (and specifically `2^25` for `n = 24`). -/
theorem two_scan_card_gen (n : ℕ) : Fintype.card (Bool × Fin (2^n)) = 2^(n + 1) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_succ']

theorem two_scan_card : Fintype.card (Bool × Fin (2^24)) = 2^25 := two_scan_card_gen 24

/-- Canonical Layer-10 coordinate validity: exactly the `2048` prefix-reachable nodes `< 2048`
    are accepted; the `5` omitted coordinates `{2048, 2049, 2050, 2051, 2052}` are rejected. -/
def validLayer10Coord (u : Fin M) : Bool := decide (u.val < 2048)

theorem layer10_omitted_count :
    (Finset.univ.filter fun u : Fin M => validLayer10Coord u = false).card = 5 := by
  have hM : M = 2053 := rfl
  have hEq : (Finset.univ.filter fun u : Fin M => validLayer10Coord u = false) =
      Finset.image (fun k : Fin 5 => (⟨2048 + k.val, by omega⟩ : Fin M)) Finset.univ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, validLayer10Coord, decide_eq_false_iff_not,
      not_lt, Finset.mem_image]
    constructor
    · intro hu
      have huM : u.val < 2053 := u.isLt
      refine ⟨⟨u.val - 2048, by omega⟩, ?_⟩
      ext; dsimp; omega
    · rintro ⟨k, rfl⟩; dsimp; omega
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hval : 2048 + a.val = 2048 + b.val := congrArg Fin.val hab
    ext; omega

/-! ### Axiom Audit -/
#print axioms external_parents_ne
#print axioms single_sig_no_combination
#print axioms prefix_comb_implies_ring_comb
#print axioms deepest_combination_dist_2X
#print axioms depth2_bridge_needs_three_sigs
#print axioms split_combine_pins_node
#print axioms combiner_main_branch_ne_next_pos
#print axioms marginal_pos_le_inv_2048
#print axioms packHeader_injective
#print axioms domain_disjoint_legacy
#print axioms two_scan_card
#print axioms layer10_omitted_count

end ShrincsFrameup03.GateC
