import Track2EventBV734

/-!
# Track2LMinV735: 100%-ZERO-FE `v7.35` `L_min` 5-Bucket & Outer Envelope Soundness Theorems

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` / `CodeWCovFrontier` imports).
Proves all four exact mathematical theorems powering `v7.35` (`L_min` 5-bucket partition + `S1+k ≤ 9` `lo/hi`
+ zero-loss outer `Env2D`/`Env1D` over the 4-simplex cover):
1. **`lmin_pairOkL2_false_le8`** & **`lmin_pairOkL2_false_d9`**: exact `decide +kernel` proofs that for
   every `b ∈ 1..8`, `s1 ∈ 0..4`, `j ∈ 0..4`:
   - `j + 2 ≤ s1` (`D ≤ 8`): `pairOkL2N (5*b + 1 + s1) k1 (5*b + 11 + j) = false` for ALL `k1 ≤ 9`;
   - `j + 1 = s1` (`D = 9`): `pairOkL2N (5*b + 1 + s1) k1 (5*b + 11 + j) = false` for ALL `2 ≤ k1 ≤ 9`.
2. **`simplex_round_dom`**: for every `R, st > 0` and `(m0, m1, m2, m3, m4)` with `m0 + m1 + m2 + m3 + m4 ≤ R`,
   the grid-rounded tuple `t_j = min R (((m_j + st - 1) / st) * st)` satisfies `m_j ≤ t_j` and
   `∑_j (if t_j > 0 then t_j - st + 1 else 0) ≤ R` (so the maximal-tuple cover `build_simplex_cover(R, st)`
   dominates EVERY partition of `≤ R` donors!).
3. **`env1d_upper_tail_sound`**: exact K-way 1D upper-tail envelope (`Env1DAccT`) dominates every input slice
   against every non-negative monotone `f : ℕ → ℚ`.
4. **`env2d_upper_tail_sound`**: exact K-way 2D upper-tail envelope (`Env2DAccT`) dominates every input slice
   against every non-negative `F : ℕ → ℕ → ℚ` that is monotone in `c` and satisfies `F 0 0 ≤ F r 0` for all `r`.

All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2LMinV735

open Track2NatDyadic
open Track2EventBGold
open Track2EventBV734
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact `L_min` Parity-Disjointness (`D ≤ 8` and `D = 9`) -/

/-- Check over all `b ∈ [1, 8]`, `s1 ∈ [0, 4]`, `j ∈ [0, 4]`, `k1 ∈ [0, 9]`:
    - `j + 2 ≤ s1` (`D ≤ 8`): `pairOkL2N` is always `false`;
    - `j + 1 = s1` (`D = 9`) and `2 ≤ k1`: `pairOkL2N` is always `false`. -/
def lminPairOkCheck : Bool :=
  (List.range 8).all fun b0 =>
    let b := b0 + 1
    (List.range 5).all fun s1 =>
      (List.range 5).all fun j =>
        (List.range 10).all fun k1 =>
          let i1 := 5 * b + 1 + s1
          let La := 5 * b + 11 + j
          if j + 2 ≤ s1 then !(pairOkL2N i1 k1 La)
          else if j + 1 == s1 && 2 ≤ k1 then !(pairOkL2N i1 k1 La)
          else true

theorem lminPairOkCheck_proved : lminPairOkCheck = true := by decide +kernel

theorem lmin_pairOkL2_false_le8 {b s1 j k1 : ℕ}
    (hb1 : 1 ≤ b) (hb8 : b ≤ 8) (hs : s1 < 5) (hj : j < 5) (hk : k1 < 10)
    (hD : j + 2 ≤ s1) :
    pairOkL2N (5 * b + 1 + s1) k1 (5 * b + 11 + j) = false := by
  have h := lminPairOkCheck_proved
  unfold lminPairOkCheck at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hb0 : b - 1 < 8 := by omega
  have hsub := h (b - 1) hb0 s1 hs j hj k1 hk
  have hb_eq : b - 1 + 1 = b := by omega
  rw [hb_eq, if_pos hD] at hsub
  simpa using hsub

theorem lmin_pairOkL2_false_d9 {b s1 j k1 : ℕ}
    (hb1 : 1 ≤ b) (hb8 : b ≤ 8) (hs : s1 < 5) (hj : j < 5) (hk2 : 2 ≤ k1) (hk : k1 < 10)
    (hD : j + 1 = s1) :
    pairOkL2N (5 * b + 1 + s1) k1 (5 * b + 11 + j) = false := by
  have h := lminPairOkCheck_proved
  unfold lminPairOkCheck at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hb0 : b - 1 < 8 := by omega
  have hsub := h (b - 1) hb0 s1 hs j hj k1 hk
  have hb_eq : b - 1 + 1 = b := by omega
  have hnot : ¬ (j + 2 ≤ s1) := by omega
  have hcond : ((j + 1 == s1) && decide (2 ≤ k1)) = true := by
    simp [hD, hk2]
  rw [hb_eq, if_neg hnot, if_pos hcond] at hsub
  simpa using hsub

/-! ### 2. Exact 4-Simplex Grid Cover Dominance (`simplex_round_dom`) -/

def gridCeil (R st m : ℕ) : ℕ :=
  min R (((m + st - 1) / st) * st)

def minSupport (st t : ℕ) : ℕ :=
  if t > 0 then t + 1 - st else 0

theorem le_gridCeil {R st m : ℕ} (hst : 0 < st) (hm : m ≤ R) :
    m ≤ gridCeil R st m := by
  unfold gridCeil
  apply le_min hm
  have hdiv : m ≤ ((m + st - 1) / st) * st := by
    have hq := Nat.div_add_mod (m + st - 1) st
    have hmod : (m + st - 1) % st < st := Nat.mod_lt _ hst
    have hcomm : st * ((m + st - 1) / st) = ((m + st - 1) / st) * st := Nat.mul_comm _ _
    omega
  exact hdiv

theorem minSupport_gridCeil_le {R st m : ℕ} (hst : 0 < st) :
    minSupport st (gridCeil R st m) ≤ m := by
  unfold minSupport gridCeil
  split_ifs with hpos
  · by_cases hm0 : m = 0
    · subst hm0
      have h0 : (0 + st - 1) / st = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at hpos; simp at hpos
    · have hlt : ((m + st - 1) / st) * st ≤ m + st - 1 := by
        have := Nat.mul_div_le (m + st - 1) st
        linarith [Nat.mul_comm st ((m + st - 1) / st)]
      have hmin : min R (((m + st - 1) / st) * st) ≤ ((m + st - 1) / st) * st := min_le_right _ _
      omega
  · exact Nat.zero_le m

/-- Every 5-tuple `(m0..m4)` with `m0 + m1 + m2 + m3 + m4 ≤ R` is componentwise dominated by
    `(t0..t4)` on the step-`st` grid whose `minSupport` sum is `≤ R` (hence included in or
    dominated by the maximal-tuple cover `build_simplex_cover(R, st)`!). -/
theorem simplex_round_dom {R st m0 m1 m2 m3 m4 : ℕ} (hst : 0 < st)
    (hsum : m0 + m1 + m2 + m3 + m4 ≤ R) :
    let t0 := gridCeil R st m0
    let t1 := gridCeil R st m1
    let t2 := gridCeil R st m2
    let t3 := gridCeil R st m3
    let t4 := gridCeil R st m4
    (m0 ≤ t0 ∧ m1 ≤ t1 ∧ m2 ≤ t2 ∧ m3 ≤ t3 ∧ m4 ≤ t4) ∧
    minSupport st t0 + minSupport st t1 + minSupport st t2 + minSupport st t3 + minSupport st t4 ≤ R := by
  refine ⟨⟨le_gridCeil hst (by omega), le_gridCeil hst (by omega),
           le_gridCeil hst (by omega), le_gridCeil hst (by omega),
           le_gridCeil hst (by omega)⟩, ?_⟩
  have h0 := minSupport_gridCeil_le (R := R) (m := m0) hst
  have h1 := minSupport_gridCeil_le (R := R) (m := m1) hst
  have h2 := minSupport_gridCeil_le (R := R) (m := m2) hst
  have h3 := minSupport_gridCeil_le (R := R) (m := m3) hst
  have h4 := minSupport_gridCeil_le (R := R) (m := m4) hst
  omega

/-! ### 3. Exact 1D & 2D K-Way Upper-Tail Envelopes (`env1d_upper_tail_sound`, `env2d_upper_tail_sound`) -/

/-- Upper-tail sum `∑_{i=k}^n w i` over `Finset.range (n + 1)` (zero `Finset.Ico` import needed). -/
def tailSum (n k : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), if k ≤ i then w i else 0

theorem tailSum_succ (n k : ℕ) (hk : k ≤ n + 1) (w : ℕ → ℚ) :
    tailSum (n + 1) k w = tailSum n k w + w (n + 1) := by
  unfold tailSum
  rw [Finset.sum_range_succ, if_pos hk]

theorem tailSum_self (n : ℕ) (w : ℕ → ℚ) :
    tailSum n n w = w n := by
  unfold tailSum
  rw [Finset.sum_range_succ, if_pos le_rfl]
  have h0 : ∑ i ∈ Finset.range n, (if n ≤ i then w i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]
  rw [h0, zero_add]

/-- Exact Abel summation identity on `Finset.range (n + 1)`:
    `∑_{i=0}^n w_i * f_i = (∑_{i=0}^n w_i) * f_0 + ∑_{k=1}^n tailSum n k w * (f_k - f_{k-1})`. -/
theorem abel_sum_range (n : ℕ) (w f : ℕ → ℚ) :
    ∑ i ∈ Finset.range (n + 1), w i * f i =
      (∑ i ∈ Finset.range (n + 1), w i) * f 0 +
      ∑ k ∈ Finset.range n, tailSum n (k + 1) w * (f (k + 1) - f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun i => w i) (n + 1)]
    rw [Finset.sum_range_succ (fun k => tailSum (n + 1) (k + 1) w * (f (k + 1) - f k)) n]
    have htail : ∑ k ∈ Finset.range n, tailSum (n + 1) (k + 1) w * (f (k + 1) - f k) =
        (∑ k ∈ Finset.range n, tailSum n (k + 1) w * (f (k + 1) - f k)) +
        w (n + 1) * (f n - f 0) := by
      have h1 : ∑ k ∈ Finset.range n, tailSum (n + 1) (k + 1) w * (f (k + 1) - f k) =
          ∑ k ∈ Finset.range n,
            (tailSum n (k + 1) w * (f (k + 1) - f k) + w (n + 1) * (f (k + 1) - f k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [tailSum_succ n (k + 1) (by omega), add_mul]
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub f n]
    rw [htail, tailSum_self (n + 1) w]
    ring

/-- **1D Upper-Tail Dominance (`Env1DAccT`):**
    If `M` has every upper tail `tailSum n k M ≥ tailSum n k A` (for all `0 ≤ k ≤ n`),
    then for every non-negative monotone `f`, `∑ A i * f i ≤ ∑ M i * f i`! -/
theorem env1d_upper_tail_sound (n : ℕ) {A M f : ℕ → ℚ}
    (hf0 : 0 ≤ f 0) (hf_mono : ∀ k < n, f k ≤ f (k + 1))
    (h0 : ∑ i ∈ Finset.range (n + 1), A i ≤ ∑ i ∈ Finset.range (n + 1), M i)
    (htail : ∀ k < n, tailSum n (k + 1) A ≤ tailSum n (k + 1) M) :
    ∑ i ∈ Finset.range (n + 1), A i * f i ≤ ∑ i ∈ Finset.range (n + 1), M i * f i := by
  rw [abel_sum_range n A f, abel_sum_range n M f]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right h0 hf0
  · apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    exact mul_le_mul_of_nonneg_right (htail k hk) (sub_nonneg.mpr (hf_mono k hk))

/-- **2D Upper-Tail Dominance (`Env2DAccT`):**
    Let `A, M : ℕ → ℕ → ℚ` on `r ∈ 0..nr`, `c ∈ 0..nc`, and `F : ℕ → ℕ → ℚ` with:
    - `0 ≤ F 0 0` and `F 0 0 ≤ F r 0` for all `r ≤ nr`;
    - `F r c ≤ F r (c + 1)` for all `r ≤ nr, c < nc`.
    If `M` satisfies:
    1. Total mass: `∑_{r, c} A r c ≤ ∑_{r, c} M r c`;
    2. Positive rows `r ≥ 1`: row sum `∑_c A r c ≤ ∑_c M r c`;
    3. All rows `r ≥ 0`, every strict upper tail `k ≥ 1`: `tailSum nc (k + 1) (A r) ≤ tailSum nc (k + 1) (M r)`;
    then `∑_{r, c} A r c * F r c ≤ ∑_{r, c} M r c * F r c`! -/
theorem env2d_upper_tail_sound (nr nc : ℕ) {A M F : ℕ → ℕ → ℚ}
    (hF00 : 0 ≤ F 0 0)
    (hFr0 : ∀ r ≤ nr, F 0 0 ≤ F r 0)
    (hFc : ∀ r ≤ nr, ∀ c < nc, F r c ≤ F r (c + 1))
    (htot : ∑ r ∈ Finset.range (nr + 1), ∑ c ∈ Finset.range (nc + 1), A r c ≤
            ∑ r ∈ Finset.range (nr + 1), ∑ c ∈ Finset.range (nc + 1), M r c)
    (hrow : ∀ r, 1 ≤ r → r ≤ nr →
      ∑ c ∈ Finset.range (nc + 1), A r c ≤ ∑ c ∈ Finset.range (nc + 1), M r c)
    (htail : ∀ r ≤ nr, ∀ k < nc,
      tailSum nc (k + 1) (A r) ≤ tailSum nc (k + 1) (M r)) :
    ∑ r ∈ Finset.range (nr + 1), ∑ c ∈ Finset.range (nc + 1), A r c * F r c ≤
    ∑ r ∈ Finset.range (nr + 1), ∑ c ∈ Finset.range (nc + 1), M r c * F r c := by
  have expand : ∀ (W : ℕ → ℕ → ℚ),
      ∑ r ∈ Finset.range (nr + 1), ∑ c ∈ Finset.range (nc + 1), W r c * F r c =
        (∑ r ∈ Finset.range (nr + 1), ∑ c ∈ Finset.range (nc + 1), W r c) * F 0 0 +
        (∑ r ∈ Finset.range (nr + 1),
          (∑ c ∈ Finset.range (nc + 1), W r c) * (F r 0 - F 0 0)) +
        ∑ r ∈ Finset.range (nr + 1), ∑ k ∈ Finset.range nc,
          tailSum nc (k + 1) (W r) * (F r (k + 1) - F r k) := by
    intro W
    have h1 : ∑ r ∈ Finset.range (nr + 1), ∑ c ∈ Finset.range (nc + 1), W r c * F r c =
        ∑ r ∈ Finset.range (nr + 1),
          ((∑ c ∈ Finset.range (nc + 1), W r c) * F r 0 +
           ∑ k ∈ Finset.range nc, tailSum nc (k + 1) (W r) * (F r (k + 1) - F r k)) := by
      apply Finset.sum_congr rfl
      intro r _
      exact abel_sum_range nc (W r) (F r)
    rw [h1, Finset.sum_add_distrib]
    congr 1
    have h2 : ∑ r ∈ Finset.range (nr + 1), (∑ c ∈ Finset.range (nc + 1), W r c) * F r 0 =
        ∑ r ∈ Finset.range (nr + 1),
          ((∑ c ∈ Finset.range (nc + 1), W r c) * F 0 0 +
           (∑ c ∈ Finset.range (nc + 1), W r c) * (F r 0 - F 0 0)) := by
      apply Finset.sum_congr rfl
      intro r _; ring
    rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [expand A, expand M]
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_right htot hF00
    · apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0; simp
      · exact mul_le_mul_of_nonneg_right (hrow r (by omega) (by omega))
          (sub_nonneg.mpr (hFr0 r (by omega)))
  · apply Finset.sum_le_sum
    intro r hr
    rw [Finset.mem_range] at hr
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    exact mul_le_mul_of_nonneg_right (htail r (by omega) k hk)
      (sub_nonneg.mpr (hFc r (by omega) k hk))

#print axioms lmin_pairOkL2_false_le8
#print axioms lmin_pairOkL2_false_d9
#print axioms simplex_round_dom
#print axioms env1d_upper_tail_sound
#print axioms env2d_upper_tail_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2LMinV735
