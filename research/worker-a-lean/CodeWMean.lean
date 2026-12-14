import ShrincsGolfCandidate.Match.Tapered.CodeWCovGame

/-!
# Worker A: Sign-Free Negative Association (`F_na`) & Exact `E0 / E1 / E2` Block Bounds

This module establishes the sign-free block-coverage upper bounds on `Fin rankCount` (`words 5 12`,
5 coordinates in `0..6` summing to `12`):
1. Exact bijection between `Fin rankCount` and fixed-sum vectors `wordSet 5 12`.
2. Efron stochastic monotonicity for `wordSet m s` (`m ≤ 5`, `s ≤ 6 * m`) via an explicit
   non-negative interleaving coupling checked by `decide +kernel` on the memoized `wordCnt` table.
3. Chebyshev sum inequality + 1-vs-rest Negative Association on `wordSet (m + 1) s`.
4. Independent-union Negative Association across `k` i.i.d. donors `Fin k → Fin rankCount`,
   yielding the universal `F_na` coordinate-wise product upper bound for ALL `k ≥ 1`.
5. Exact `E0`, `E1` (6 symmetry classes), `E2` (33 symmetry classes), and `F_na` block expectations
   over `cdf5`, using only `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolf ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ### 1. Fixed-sum word sets `wordSet m s` and memoized exact counts `wordCnt m s` -/

/-- One convolution step for `Fin 7` sums (`O(m)` instead of `O(7^m)`). -/
def conv7Step (prev : List ℕ) : List ℕ :=
  (List.range (prev.length + 6)).map fun s =>
    (List.finRange 7).foldl
      (fun acc (a : Fin 7) => acc + if a.val ≤ s then prev.getD (s - a.val) 0 else 0) 0

def wordCntRow : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => conv7Step (wordCntRow m)

/-- Exact number of vectors `v : Fin m → Fin 7` with `∑ i, (v i).val = s`. -/
def wordCnt (m s : ℕ) : ℕ :=
  (wordCntRow m).getD s 0

/-- Unnormalized cumulative count of `v 0 ≤ k` inside `wordSet (m + 1) s`. -/
def wordCum (m s k : ℕ) : ℕ :=
  let row := wordCntRow m
  (List.finRange 7).foldl
    (fun acc (a : Fin 7) => acc + if a.val ≤ k ∧ a.val ≤ s then row.getD (s - a.val) 0 else 0) 0

theorem wordCnt_pos_iff : ∀ m < 6, ∀ s ≤ 6 * m, 0 < wordCnt m s := by
  decide +kernel

/-- Exact interleaving CDF inequalities for `m < 5`, `s < 6 * (m + 1)`, `k < 7`:
    `F_{s+1}(k) ≤ F_s(k)` and (for `k < 6`) `F_s(k) ≤ F_{s+1}(k + 1)`. -/
theorem wordCum_interleave :
    ∀ m < 5, ∀ s < 6 * (m + 1), ∀ k < 7,
      wordCum m (s + 1) k * wordCnt (m + 1) s ≤ wordCum m s k * wordCnt (m + 1) (s + 1) ∧
      (k < 6 → wordCum m s k * wordCnt (m + 1) (s + 1) ≤
               wordCum m (s + 1) (k + 1) * wordCnt (m + 1) s) := by
  decide +kernel

theorem wordCnt_5_12 : wordCnt 5 12 = rankCount := by decide +kernel

/-- Finite set of all `v : Fin m → Fin 7` with coordinate sum `s`. -/
def wordSet (m s : ℕ) : Finset (Fin m → Fin 7) :=
  Finset.univ.filter fun v => (∑ i : Fin m, (v i).val) = s

private theorem foldl_add_finRange (f : Fin 7 → ℕ) (init : ℕ) :
    (List.finRange 7).foldl (fun acc a => acc + f a) init = init + ∑ a : Fin 7, f a := by
  have hsum : ∑ a : Fin 7, f a = ((List.finRange 7).map f).sum := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  generalize List.finRange 7 = l
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem wordCntRow_length (m : ℕ) : (wordCntRow m).length = 6 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [wordCntRow, conv7Step, List.length_map, List.length_range, ih]
    omega

theorem wordCnt_zero (s : ℕ) : wordCnt 0 s = if s = 0 then 1 else 0 := by
  cases s <;> rfl

theorem wordCnt_gt (m s : ℕ) (hs : 6 * m < s) : wordCnt m s = 0 := by
  unfold wordCnt
  rw [List.getD_eq_default]
  rw [wordCntRow_length]; omega

theorem wordCnt_succ (m s : ℕ) :
    wordCnt (m + 1) s = ∑ a : Fin 7, if a.val ≤ s then wordCnt m (s - a.val) else 0 := by
  by_cases hs : s < 6 * (m + 1) + 1
  · unfold wordCnt
    rw [wordCntRow, conv7Step]
    have hl : s < ((List.range ((wordCntRow m).length + 6)).map fun s =>
        (List.finRange 7).foldl
          (fun acc (a : Fin 7) => acc + if a.val ≤ s then (wordCntRow m).getD (s - a.val) 0 else 0) 0).length := by
      simp only [List.length_map, List.length_range, wordCntRow_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
        List.getElem_map, List.getElem_range, foldl_add_finRange, Nat.zero_add]
  · rw [wordCnt_gt (m + 1) s (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro a _
    split
    · exact wordCnt_gt m (s - a.val) (by have := a.isLt; omega)
    · rfl

theorem wordCum_eq (m s k : ℕ) :
    wordCum m s k = ∑ a : Fin 7, if a.val ≤ k ∧ a.val ≤ s then wordCnt m (s - a.val) else 0 := by
  unfold wordCum wordCnt
  rw [foldl_add_finRange, Nat.zero_add]

theorem wordCum_six (m s : ℕ) : wordCum m s 6 = wordCnt (m + 1) s := by
  rw [wordCum_eq, wordCnt_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : a.val ≤ 6 := Nat.lt_succ_iff.mp a.isLt
  simp [ha]

theorem wordCum_zero (m s : ℕ) :
    wordCum m s 0 = wordCnt m s := by
  rw [wordCum_eq, Fin.sum_univ_succ]
  simp only [Fin.val_zero, le_refl, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero]
  have hzero : ∑ i : Fin 6,
      (if (i.succ : Fin 7).val ≤ 0 ∧ (i.succ : Fin 7).val ≤ s then wordCnt m (s - (i.succ : Fin 7).val) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp
  rw [hzero, add_zero]

theorem wordCum_step (m s k : ℕ) (hk : k < 6) :
    wordCum m s (k + 1) =
      wordCum m s k + (if k + 1 ≤ s then wordCnt m (s - (k + 1)) else 0) := by
  rw [wordCum_eq, wordCum_eq]
  let ak : Fin 7 := ⟨k + 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ak),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ak)]
  have h1 : (if ak.val ≤ k ∧ ak.val ≤ s then wordCnt m (s - ak.val) else 0) = 0 := by
    simp [ak]
  have h2 : (if ak.val ≤ k + 1 ∧ ak.val ≤ s then wordCnt m (s - ak.val) else 0) =
      if k + 1 ≤ s then wordCnt m (s - (k + 1)) else 0 := by
    simp [ak]
  rw [h1, h2, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have hne : a ≠ ak := (Finset.mem_erase.mp ha).1
  have hval : a.val ≠ k + 1 := fun h => hne (Fin.ext h)
  have hiff : a.val ≤ k + 1 ↔ a.val ≤ k := by omega
  simp [hiff]

/-- Split `wordSet (m + 1) s` by first coordinate `a = v 0`. -/
theorem sum_wordSet_succ {α : Type} [AddCommMonoid α] (m s : ℕ)
    (f : (Fin (m + 1) → Fin 7) → α) :
    ∑ v ∈ wordSet (m + 1) s, f v =
      ∑ a : Fin 7, if a.val ≤ s then
        ∑ u ∈ wordSet m (s - a.val), f (Fin.cons a u)
      else 0 := by
  classical
  let e : Fin 7 × (Fin m → Fin 7) ≃ (Fin (m + 1) → Fin 7) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, Fin.tail v)
      left_inv := fun p => by ext <;> simp
      right_inv := fun v => by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp [Fin.tail] }
  rw [wordSet, Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hle : a.val ≤ s
  · rw [if_pos hle, wordSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsum : (∑ i : Fin (m + 1), ((Fin.cons a u : Fin (m + 1) → Fin 7) i).val) =
        a.val + ∑ i : Fin m, (u i).val := by
      rw [Fin.sum_univ_succ]; simp
    have hiff : (∑ i : Fin (m + 1), ((Fin.cons a u : Fin (m + 1) → Fin 7) i).val) = s ↔
        (∑ i : Fin m, (u i).val) = s - a.val := by
      rw [hsum]; omega
    simp [e, hiff]
  · rw [if_neg hle]
    apply Finset.sum_eq_zero
    intro u _
    have hsum : (∑ i : Fin (m + 1), ((Fin.cons a u : Fin (m + 1) → Fin 7) i).val) =
        a.val + ∑ i : Fin m, (u i).val := by
      rw [Fin.sum_univ_succ]; simp
    have hne : (∑ i : Fin (m + 1), ((Fin.cons a u : Fin (m + 1) → Fin 7) i).val) ≠ s := by
      rw [hsum]; omega
    simp [e, hne]

theorem card_wordSet (m s : ℕ) : (wordSet m s).card = wordCnt m s := by
  induction m generalizing s with
  | zero =>
    rw [wordCnt_zero]
    unfold wordSet
    by_cases hs : s = 0
    · subst hs; simp
    · simp [Ne.symm hs, hs]
  | succ m ih =>
    rw [Finset.card_eq_sum_ones, sum_wordSet_succ, wordCnt_succ]
    refine Finset.sum_congr rfl fun a _ => ?_
    split
    · rw [← Finset.card_eq_sum_ones, ih]
    · rfl

/-! ### 2. Efron Stochastic Monotonicity on `wordSet m s` -/

/-- Uniform expectation of `f` over `wordSet m s` in `ℚ`. -/
def avgWord (m s : ℕ) (f : (Fin m → Fin 7) → ℚ) : ℚ :=
  (∑ v ∈ wordSet m s, f v) / (wordCnt m s : ℚ)

/-- Coordinate-wise monotonicity on `Fin m → Fin 7`. -/
def CoordMono {m : ℕ} (f : (Fin m → Fin 7) → ℚ) : Prop :=
  ∀ u v : Fin m → Fin 7, (∀ i, u i ≤ v i) → f u ≤ f v

/-- Explicit interleaving quantile coupling on `Fin 7` for `g : ℕ → ℕ → ℚ`:
    if `g` is monotone in both arguments and `F, G : Fin 7 → ℚ` are CDFs of `μ, ν` with
    `G(a) ≤ F(a)` and `F(a) ≤ G(a+1)`, then `∑ μ(a) g(a, s - a) ≤ ∑ ν(b) g(b, s + 1 - b)`. -/
theorem interleave_sum_le (μ ν F G : Fin 7 → ℚ) (g : ℕ → ℕ → ℚ) (s : ℕ)
    (hF0 : F 0 = μ 0) (hG0 : G 0 = ν 0)
    (hFstep : ∀ i : Fin 6, F i.succ = F i.castSucc + μ i.succ)
    (hGstep : ∀ i : Fin 6, G i.succ = G i.castSucc + ν i.succ)
    (hF6 : F 6 = 1) (hG6 : G 6 = 1)
    (hG0_nn : 0 ≤ G 0)
    (hGF : ∀ i : Fin 7, G i ≤ F i)
    (hFG : ∀ i : Fin 6, F i.castSucc ≤ G i.succ)
    (hg1 : ∀ a₁ a₂ t, a₁ ≤ a₂ → g a₁ t ≤ g a₂ t)
    (hg2 : ∀ a t₁ t₂, t₁ ≤ t₂ → g a t₁ ≤ g a t₂) :
    ∑ a : Fin 7, μ a * g a.val (s - a.val) ≤
      ∑ b : Fin 7, ν b * g b.val (s + 1 - b.val) := by
  have hW_same_nn : ∀ i : Fin 6, 0 ≤ G i.succ - F i.castSucc := fun i => sub_nonneg.mpr (hFG i)
  have hW_up_nn : ∀ i : Fin 6, 0 ≤ F i.castSucc - G i.castSucc := fun i => sub_nonneg.mpr (hGF i.castSucc)
  have hμ_eq : ∀ i : Fin 6, μ i.succ = (G i.succ - F i.castSucc) + (F i.succ - G i.succ) := by
    intro i; linarith [hFstep i]
  have hν_eq : ∀ i : Fin 6, ν i.succ = (F i.castSucc - G i.castSucc) + (G i.succ - F i.castSucc) := by
    intro i; linarith [hGstep i]
  have hLHS : ∑ a : Fin 7, μ a * g a.val (s - a.val) =
      G 0 * g 0 (s - 0) +
      (∑ i : Fin 6, (F i.castSucc - G i.castSucc) * g i.val (s - i.val)) +
      (∑ i : Fin 6, (G i.succ - F i.castSucc) * g (i.val + 1) (s - (i.val + 1))) := by
    rw [Fin.sum_univ_succ]
    have h0 : μ 0 = G 0 + (F 0 - G 0) := by linarith [hF0]
    have htail : ∑ i : Fin 6, μ i.succ * g i.succ.val (s - i.succ.val) =
        (∑ i : Fin 6, (G i.succ - F i.castSucc) * g (i.val + 1) (s - (i.val + 1))) +
        (∑ i : Fin 6, (F i.succ - G i.succ) * g (i.val + 1) (s - (i.val + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv : i.succ.val = i.val + 1 := rfl
      rw [hv, hμ_eq i, add_mul]
    rw [htail, Fin.val_zero, h0, add_mul]
    have hshift : (F 0 - G 0) * g 0 (s - 0) +
        ∑ i : Fin 6, (F i.succ - G i.succ) * g (i.val + 1) (s - (i.val + 1)) =
        ∑ i : Fin 6, (F i.castSucc - G i.castSucc) * g i.val (s - i.val) := by
      have h7 : ∑ a : Fin 7, (F a - G a) * g a.val (s - a.val) =
          (F 0 - G 0) * g 0 (s - 0) +
          ∑ i : Fin 6, (F i.succ - G i.succ) * g (i.val + 1) (s - (i.val + 1)) := by
        rw [Fin.sum_univ_succ]; rfl
      have h7' : ∑ a : Fin 7, (F a - G a) * g a.val (s - a.val) =
          (∑ i : Fin 6, (F i.castSucc - G i.castSucc) * g i.val (s - i.val)) +
          (F 6 - G 6) * g 6 (s - 6) := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [← h7, h7', hF6, hG6, sub_self, zero_mul, add_zero]
    linarith
  have hRHS : ∑ b : Fin 7, ν b * g b.val (s + 1 - b.val) =
      G 0 * g 0 (s + 1 - 0) +
      (∑ i : Fin 6, (F i.castSucc - G i.castSucc) * g (i.val + 1) (s + 1 - (i.val + 1))) +
      (∑ i : Fin 6, (G i.succ - F i.castSucc) * g (i.val + 1) (s + 1 - (i.val + 1))) := by
    rw [Fin.sum_univ_succ, Fin.val_zero, ← hG0]
    have htail : ∑ i : Fin 6, ν i.succ * g i.succ.val (s + 1 - i.succ.val) =
        (∑ i : Fin 6, (F i.castSucc - G i.castSucc) * g (i.val + 1) (s + 1 - (i.val + 1))) +
        (∑ i : Fin 6, (G i.succ - F i.castSucc) * g (i.val + 1) (s + 1 - (i.val + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv : i.succ.val = i.val + 1 := rfl
      rw [hv, hν_eq i, add_mul]
    rw [htail]; ring
  rw [hLHS, hRHS]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (hg2 0 (s - 0) (s + 1 - 0) (by omega)) hG0_nn
  · refine Finset.sum_le_sum fun i _ => ?_
    have hsub : s + 1 - (i.val + 1) = s - i.val := by omega
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (hg1 i.val (i.val + 1) (s - i.val) (by omega)) (hW_up_nn i)
  · refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (hg2 (i.val + 1) (s - (i.val + 1)) (s + 1 - (i.val + 1)) (by omega)) (hW_same_nn i)

/-- **Efron's Stochastic Monotonicity Theorem for `wordSet m s` (`m ≤ 5`)**:
    For every coordinate-wise monotone `f : (Fin m → Fin 7) → ℚ` and `s < 6 * m`,
    `avgWord m s f ≤ avgWord m (s + 1) f`. -/
theorem efron_step : ∀ m ≤ 5, ∀ s < 6 * m, ∀ (f : (Fin m → Fin 7) → ℚ),
    CoordMono f → avgWord m s f ≤ avgWord m (s + 1) f := by
  intro m
  induction m with
  | zero => intro _ s hs; omega
  | succ m ih =>
    intro hm s hs f hf
    have hm5 : m < 5 := by omega
    have hZs : 0 < wordCnt (m + 1) s := wordCnt_pos_iff (m + 1) (by omega) s (by omega)
    have hZs1 : 0 < wordCnt (m + 1) (s + 1) := wordCnt_pos_iff (m + 1) (by omega) (s + 1) (by omega)
    have hZsq : (0 : ℚ) < (wordCnt (m + 1) s : ℚ) := Nat.cast_pos.mpr hZs
    have hZs1q : (0 : ℚ) < (wordCnt (m + 1) (s + 1) : ℚ) := Nat.cast_pos.mpr hZs1
    let clamp (a : ℕ) : Fin 7 := ⟨min a 6, by omega⟩
    let clampT (t : ℕ) : ℕ := min t (6 * m)
    let g (a t : ℕ) : ℚ := avgWord m (clampT t) (fun u => f (Fin.cons (clamp a) u))
    have hg1 : ∀ a₁ a₂ t, a₁ ≤ a₂ → g a₁ t ≤ g a₂ t := by
      intro a₁ a₂ t hle
      unfold g avgWord
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hf _ _ fun i => ?_) (Nat.cast_nonneg _)
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.le_iff_val_le_val, clamp]; exact min_le_min_right 6 hle
      | succ j => simp
    have hg2 : ∀ a t₁ t₂, t₁ ≤ t₂ → g a t₁ ≤ g a t₂ := by
      intro a t₁ t₂ hle
      have hct : clampT t₁ ≤ clampT t₂ := min_le_min_right (6 * m) hle
      have hbd : clampT t₂ ≤ 6 * m := min_le_right _ _
      have hmono : ∀ t d, t + d ≤ 6 * m →
          avgWord m t (fun u => f (Fin.cons (clamp a) u)) ≤
          avgWord m (t + d) (fun u => f (Fin.cons (clamp a) u)) := by
        intro t d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
          intro htd
          have hstep := ih (by omega) (t + d) (by omega) (fun u => f (Fin.cons (clamp a) u))
            (fun u v huv => hf _ _ fun i => by cases i using Fin.cases <;> simp [huv])
          exact (ihd (by omega)).trans hstep
      have hsub := hmono (clampT t₁) (clampT t₂ - clampT t₁) (by omega)
      rwa [Nat.add_sub_of_le hct] at hsub
    let μ (a : Fin 7) : ℚ := (if a.val ≤ s then (wordCnt m (s - a.val) : ℚ) else 0) / (wordCnt (m + 1) s : ℚ)
    let ν (b : Fin 7) : ℚ := (if b.val ≤ s + 1 then (wordCnt m (s + 1 - b.val) : ℚ) else 0) / (wordCnt (m + 1) (s + 1) : ℚ)
    let F (a : Fin 7) : ℚ := (wordCum m s a.val : ℚ) / (wordCnt (m + 1) s : ℚ)
    let G (b : Fin 7) : ℚ := (wordCum m (s + 1) b.val : ℚ) / (wordCnt (m + 1) (s + 1) : ℚ)
    have havg_eq : ∀ s', 0 < wordCnt (m + 1) s' →
        avgWord (m + 1) s' f =
          ∑ a : Fin 7, ((if a.val ≤ s' then (wordCnt m (s' - a.val) : ℚ) else 0) / (wordCnt (m + 1) s' : ℚ)) *
            g a.val (s' - a.val) := by
      intro s' _
      unfold avgWord
      rw [sum_wordSet_succ, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val ≤ s'
      · rw [if_pos ha, if_pos ha]
        by_cases hct : s' - a.val ≤ 6 * m
        · have hpos : (wordCnt m (s' - a.val) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (wordCnt_pos_iff m (by omega) (s' - a.val) hct))
          have hcl : clamp a.val = a := Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp a.isLt))
          have hclT : clampT (s' - a.val) = s' - a.val := Nat.min_eq_left hct
          simp only [g, avgWord, hcl, hclT]
          field_simp [hpos]
        · have hzero : wordCnt m (s' - a.val) = 0 := wordCnt_gt m (s' - a.val) (by omega)
          have hemp : wordSet m (s' - a.val) = ∅ := by
            rw [← Finset.card_eq_zero, card_wordSet, hzero]
          simp [hemp, hzero]
      · simp [ha]
    rw [havg_eq s hZs, havg_eq (s + 1) hZs1]
    apply interleave_sum_le μ ν F G g s
    · simp only [F, μ, Fin.val_zero, wordCum_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    · simp only [G, ν, Fin.val_zero, wordCum_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    · intro i
      simp only [F, μ, Fin.val_succ, Fin.val_castSucc]
      rw [wordCum_step m s i.val i.isLt, Nat.cast_add, add_div]
      congr 1; split <;> simp
    · intro i
      simp only [G, ν, Fin.val_succ, Fin.val_castSucc]
      rw [wordCum_step m (s + 1) i.val i.isLt, Nat.cast_add, add_div]
      congr 1; split <;> simp
    · simp only [F]; change (wordCum m s 6 : ℚ) / _ = 1
      rw [wordCum_six, div_self (ne_of_gt hZsq)]
    · simp only [G]; change (wordCum m (s + 1) 6 : ℚ) / _ = 1
      rw [wordCum_six, div_self (ne_of_gt hZs1q)]
    · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hZs1q)
    · intro i
      simp only [F, G]
      rw [div_le_div_iff₀ hZs1q hZsq]
      exact_mod_cast (wordCum_interleave m hm5 s hs i.val i.isLt).1
    · intro i
      simp only [F, G, Fin.val_castSucc, Fin.val_succ]
      rw [div_le_div_iff₀ hZsq hZs1q]
      exact_mod_cast (wordCum_interleave m hm5 s hs i.val (by omega)).2 i.isLt
    · exact hg1
    · exact hg2

theorem efron_mono (m : ℕ) (hm : m ≤ 5) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ 6 * m)
    (f : (Fin m → Fin 7) → ℚ) (hf : CoordMono f) :
    avgWord m s₁ f ≤ avgWord m s₂ f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans (efron_step m hm (s₁ + d) (by omega) f hf)

/-! ### 3. Chebyshev's Sum Inequality & 1-vs-Rest Negative Association -/

/-- Weighted Chebyshev inequality: an increasing and a decreasing function have non-positive covariance. -/
theorem chebyshev_anti {α : Type} [LinearOrder α] (s : Finset α) (μ f h : α → ℚ)
    (hμ : ∀ a ∈ s, 0 ≤ μ a) (hsum : ∑ a ∈ s, μ a = 1)
    (hf : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → f a ≤ f b)
    (hh : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → h b ≤ h a) :
    ∑ a ∈ s, μ a * (f a * h a) ≤ (∑ a ∈ s, μ a * f a) * (∑ a ∈ s, μ a * h a) := by
  have hdiff : ∑ a ∈ s, ∑ b ∈ s, μ a * μ b * ((f a - f b) * (h a - h b)) ≤ 0 := by
    refine Finset.sum_nonpos fun a ha => Finset.sum_nonpos fun b hb => ?_
    have hprod : (f a - f b) * (h a - h b) ≤ 0 := by
      rcases le_total a b with hab | hba
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf a ha b hb hab))
          (sub_nonneg.mpr (hh a ha b hb hab))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf b hb a ha hba))
          (sub_nonpos.mpr (hh b hb a ha hba))
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hμ a ha) (hμ b hb)) hprod
  have hexp : ∑ a ∈ s, ∑ b ∈ s, μ a * μ b * ((f a - f b) * (h a - h b)) =
      2 * ((∑ a ∈ s, μ a * (f a * h a)) - (∑ a ∈ s, μ a * f a) * (∑ a ∈ s, μ a * h a)) := by
    have h1 : ∀ a b, μ a * μ b * ((f a - f b) * (h a - h b)) =
        (μ a * (f a * h a)) * μ b + μ a * (μ b * (f b * h b)) -
        (μ a * f a) * (μ b * h b) - (μ a * h a) * (μ b * f b) := fun a b => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
    ring
  linarith

/-- **1-vs-Rest Negative Association for `wordSet (m + 1) s` (`m < 5`)**:
    For any increasing `f : Fin 7 → ℚ` and coordinate-wise increasing `g : (Fin m → Fin 7) → ℚ`,
    `E[f(v 0) * g(Fin.tail v)] ≤ E[f(v 0)] * E[g(Fin.tail v)]`. -/
theorem na_one_vs_rest (m s : ℕ) (hm : m < 5) (hs : s ≤ 6 * (m + 1))
    (f : Fin 7 → ℚ) (g : (Fin m → Fin 7) → ℚ)
    (hf : ∀ a b : Fin 7, a ≤ b → f a ≤ f b)
    (hg : CoordMono g) :
    avgWord (m + 1) s (fun v => f (v 0) * g (Fin.tail v)) ≤
      avgWord (m + 1) s (fun v => f (v 0)) * avgWord (m + 1) s (fun v => g (Fin.tail v)) := by
  have hZ : 0 < wordCnt (m + 1) s := wordCnt_pos_iff (m + 1) (by omega) s hs
  have hZq : (0 : ℚ) < (wordCnt (m + 1) s : ℚ) := Nat.cast_pos.mpr hZ
  let Sa : Finset (Fin 7) := Finset.univ.filter fun a => a.val ≤ s ∧ s - a.val ≤ 6 * m
  let μ (a : Fin 7) : ℚ := (wordCnt m (s - a.val) : ℚ) / (wordCnt (m + 1) s : ℚ)
  let h (a : Fin 7) : ℚ := avgWord m (s - a.val) g
  have hsum_μ : ∑ a ∈ Sa, μ a = 1 := by
    simp only [μ, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (ne_of_gt hZq)]
    norm_cast
    rw [wordCnt_succ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hle : a.val ≤ s
    · by_cases hbd : s - a.val ≤ 6 * m
      · simp [hle, hbd]
      · simp [hle, hbd, wordCnt_gt m (s - a.val) (by omega)]
    · simp [hle]
  have hdecomp : ∀ (φ : Fin 7 → (Fin m → Fin 7) → ℚ),
      avgWord (m + 1) s (fun v => φ (v 0) (Fin.tail v)) =
        ∑ a ∈ Sa, μ a * avgWord m (s - a.val) (φ a) := by
    intro φ
    unfold avgWord
    rw [sum_wordSet_succ, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hle : a.val ≤ s
    · by_cases hbd : s - a.val ≤ 6 * m
      · have hpos : (wordCnt m (s - a.val) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (wordCnt_pos_iff m (by omega) (s - a.val) hbd))
        simp only [if_pos hle, if_pos (And.intro hle hbd), μ, Fin.cons_zero, Fin.tail_cons]
        field_simp [hpos]
      · have hz : wordCnt m (s - a.val) = 0 := wordCnt_gt m (s - a.val) (by omega)
        have hemp : wordSet m (s - a.val) = ∅ := by rw [← Finset.card_eq_zero, card_wordSet, hz]
        simp [hle, hemp]
    · simp [hle]
  have hL : avgWord (m + 1) s (fun v => f (v 0) * g (Fin.tail v)) = ∑ a ∈ Sa, μ a * (f a * h a) := by
    rw [hdecomp (fun a u => f a * g u)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [h, avgWord, ← Finset.mul_sum, mul_div_assoc]
  have hR1 : avgWord (m + 1) s (fun v => f (v 0)) = ∑ a ∈ Sa, μ a * f a := by
    rw [hdecomp (fun a _ => f a)]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨_, hbd⟩ := (Finset.mem_filter.mp ha).2
    have hpos : (wordCnt m (s - a.val) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (wordCnt_pos_iff m (by omega) (s - a.val) hbd))
    simp only [avgWord, Finset.sum_const, card_wordSet, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]
  have hR2 : avgWord (m + 1) s (fun v => g (Fin.tail v)) = ∑ a ∈ Sa, μ a * h a :=
    hdecomp (fun _ u => g u)
  rw [hL, hR1, hR2]
  exact chebyshev_anti Sa μ f h
    (fun a _ => div_nonneg (Nat.cast_nonneg _) (le_of_lt hZq))
    hsum_μ
    (fun a _ b _ hab => hf a b hab)
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact efron_mono m (by omega) (by omega) ha'.2 g hg)

/-! ### 4. Independent-Union NA & Universal `F_na` Theorem for `k` Donors -/

/-- Exact coordinate vector of a word `c : Fin rankCount`. -/
def wordVec (c : Fin rankCount) (u : Fin 5) : Fin 7 :=
  (Route.unrank c).getD u.val 0

/-- Bijection between `Fin rankCount` and `wordSet 5 12`. -/
theorem wordVec_mem (c : Fin rankCount) : wordVec c ∈ wordSet 5 12 := by
  rw [wordSet, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨hl, hs⟩ := Route.unrank_spec c
  have hlist : List.ofFn (wordVec c) = Route.unrank c := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      rw [List.getElem_ofFn]
      simp [wordVec, List.getD_eq_getElem?_getD, h2]
  have hsum : (∑ i : Fin 5, (wordVec c i).val) = ((List.ofFn (wordVec c)).map Fin.val).sum := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hsum, hlist, hs]

theorem wordVec_inj : Function.Injective wordVec := by
  intro a b h
  apply Route.unrank_inj
  obtain ⟨hla, _⟩ := Route.unrank_spec a
  obtain ⟨hlb, _⟩ := Route.unrank_spec b
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have hi := congrFun h ⟨i, by omega⟩
  simpa [wordVec, List.getD_eq_getElem?_getD, h1, h2] using hi

theorem sum_rankCount_eq_wordSet {α : Type} [AddCommMonoid α] (f : (Fin 5 → Fin 7) → α) :
    ∑ c : Fin rankCount, f (wordVec c) = ∑ v ∈ wordSet 5 12, f v := by
  refine Finset.sum_bij (fun c _ => wordVec c) (fun c _ => wordVec_mem c)
    (fun a _ b _ h => wordVec_inj h) ?_ (fun _ _ => rfl)
  intro v hv
  have hcard : (Finset.univ.image wordVec).card = (wordSet 5 12).card := by
    rw [Finset.card_image_of_injective _ wordVec_inj, Finset.card_fin, card_wordSet, wordCnt_5_12]
  have hsub : Finset.univ.image wordVec ⊆ wordSet 5 12 := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact wordVec_mem c
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  rw [← heq] at hv
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hv
  exact ⟨c, Finset.mem_univ c, hc⟩

/-- Expectation over `Fin rankCount` equals `avgWord 5 12`. -/
def avgRank (f : (Fin 5 → Fin 7) → ℚ) : ℚ :=
  (∑ c : Fin rankCount, f (wordVec c)) / (rankCount : ℚ)

theorem avgRank_eq_avgWord (f : (Fin 5 → Fin 7) → ℚ) :
    avgRank f = avgWord 5 12 f := by
  unfold avgRank avgWord
  rw [sum_rankCount_eq_wordSet, wordCnt_5_12]

/-- Permutation symmetry of `wordSet 5 12`. -/
theorem avgWord_perm (σ : Equiv.Perm (Fin 5)) (f : (Fin 5 → Fin 7) → ℚ) :
    avgWord 5 12 (fun v => f (v ∘ σ)) = avgWord 5 12 f := by
  unfold avgWord
  congr 1
  refine Finset.sum_bij (fun v _ => v ∘ σ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    rw [wordSet, Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [Function.comp] using (Equiv.sum_comp σ (fun i => (v i).val)).trans hv.2
  · intro a _ b _ h
    funext i
    simpa [Function.comp] using congrFun h (σ.symm i)
  · intro v hv
    refine ⟨v ∘ σ.symm, ?_, by funext i; simp [Function.comp]⟩
    rw [wordSet, Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [Function.comp] using (Equiv.sum_comp σ.symm (fun i => (v i).val)).trans hv.2

/-- 1-vs-rest NA for `avgRank` at ANY coordinate `u : Fin 5`. -/
theorem na_rank_coord (u : Fin 5) (f : Fin 7 → ℚ) (g : (Fin 5 → Fin 7) → ℚ)
    (hf : ∀ a b : Fin 7, a ≤ b → f a ≤ f b)
    (hg : CoordMono g) (hgu : ∀ v w : Fin 5 → Fin 7, (∀ i ≠ u, v i = w i) → g v = g w) :
    avgRank (fun v => f (v u) * g v) ≤ avgRank (fun v => f (v u)) * avgRank g := by
  rw [avgRank_eq_avgWord, avgRank_eq_avgWord, avgRank_eq_avgWord]
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 u
  rw [← avgWord_perm σ (fun v => f (v u) * g v),
      ← avgWord_perm σ (fun v => f (v u)),
      ← avgWord_perm σ g]
  let g' (t : Fin 4 → Fin 7) : ℚ := g ((Fin.cons 0 t) ∘ σ)
  have hg'_eq : ∀ v : Fin 5 → Fin 7, g (v ∘ σ) = g' (Fin.tail v) := by
    intro v
    apply hgu
    intro i hi
    have hne : σ i ≠ 0 := by
      intro h0
      have : i = σ.symm 0 := by rw [← h0]; simp
      have hsym : σ.symm 0 = u := by simp [σ]
      exact hi (this.trans hsym)
    simp only [Function.comp]
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hne
    rw [hj]; simp [Fin.tail]
  have hmono' : CoordMono g' := by
    intro t₁ t₂ ht
    apply hg
    intro i
    simp only [Function.comp]
    cases h : σ i using Fin.cases with
    | zero => simp
    | succ j => simp [ht j]
  have h1 : (fun v : Fin 5 → Fin 7 => f ((v ∘ σ) u) * g (v ∘ σ)) =
            (fun v => f (v 0) * g' (Fin.tail v)) := by
    funext v; rw [hg'_eq]; simp [Function.comp, σ]
  have h2 : (fun v : Fin 5 → Fin 7 => f ((v ∘ σ) u)) = (fun v => f (v 0)) := by
    funext v; simp [Function.comp, σ]
  have h3 : (fun v : Fin 5 → Fin 7 => g (v ∘ σ)) = (fun v => g' (Fin.tail v)) := by
    funext v; exact hg'_eq v
  rw [h1, h2, h3]
  exact na_one_vs_rest 4 12 (by omega) (by omega) f g' hf hmono'

/-- Uniform expectation over `k` i.i.d. words `Fin k → Fin rankCount`. -/
def avgK (k : ℕ) (F : (Fin k → Fin 5 → Fin 7) → ℚ) : ℚ :=
  (∑ x : Fin k → Fin rankCount, F (fun d => wordVec (x d))) / ((rankCount : ℚ) ^ k)

theorem avgK_succ (k : ℕ) (F : (Fin (k + 1) → Fin 5 → Fin 7) → ℚ) :
    avgK (k + 1) F =
      avgK k (fun xs => avgRank (fun v => F (Fin.cons v xs))) := by
  unfold avgK avgRank
  let e : Fin rankCount × (Fin k → Fin rankCount) ≃ (Fin (k + 1) → Fin rankCount) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun p => by ext <;> simp
      right_inv := fun x => by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp [Fin.tail] }
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hcons : ∀ (xs : Fin k → Fin rankCount) (c : Fin rankCount),
      (fun d : Fin (k + 1) => wordVec ((Fin.cons c xs : Fin (k + 1) → Fin rankCount) d)) =
        Fin.cons (wordVec c) (fun d => wordVec (xs d)) := by
    intro xs c; funext d; cases d using Fin.cases <;> simp
  simp only [e, Equiv.coe_fn_mk, hcons, ← Finset.sum_div, div_div, pow_succ, mul_comm]

/-- **Independent-Union NA for `k` i.i.d. words**:
    Coordinate `u` is negatively associated with the remaining 4 coordinates across ALL `k` donors. -/
theorem na_k_coord (k : ℕ) (u : Fin 5)
    (F : (Fin k → Fin 7) → ℚ) (G : (Fin k → Fin 5 → Fin 7) → ℚ)
    (hF : ∀ x y : Fin k → Fin 7, (∀ d, x d ≤ y d) → F x ≤ F y)
    (hG : ∀ X Y : Fin k → Fin 5 → Fin 7, (∀ d i, X d i ≤ Y d i) → G X ≤ G Y)
    (hGu : ∀ X Y : Fin k → Fin 5 → Fin 7, (∀ d, ∀ i ≠ u, X d i = Y d i) → G X = G Y) :
    avgK k (fun X => F (fun d => X d u) * G X) ≤
      avgK k (fun X => F (fun d => X d u)) * avgK k G := by
  induction k with
  | zero =>
    unfold avgK
    simp
  | succ k ih =>
    rw [avgK_succ, avgK_succ, avgK_succ]
    have hcons_u : ∀ (v : Fin 5 → Fin 7) (Xs : Fin k → Fin 5 → Fin 7),
        (fun d : Fin (k + 1) => (Fin.cons v Xs : Fin (k + 1) → Fin 5 → Fin 7) d u) =
          Fin.cons (v u) (fun d => Xs d u) := by
      intro v Xs; funext d; cases d using Fin.cases <;> simp
    simp_rw [hcons_u]
    let F1 (xs : Fin k → Fin 7) : ℚ := avgRank (fun v => F (Fin.cons (v u) xs))
    let G1 (Xs : Fin k → Fin 5 → Fin 7) : ℚ := avgRank (fun v => G (Fin.cons v Xs))
    have hstep1 : avgK k (fun Xs => avgRank (fun v => F (Fin.cons (v u) (fun d => Xs d u)) * G (Fin.cons v Xs))) ≤
        avgK k (fun Xs => F1 (fun d => Xs d u) * G1 Xs) := by
      unfold avgK
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun xs _ => ?_) (by positivity)
      exact na_rank_coord u
        (fun a => F (Fin.cons a (fun d => wordVec (xs d) u)))
        (fun v => G (Fin.cons v (fun d => wordVec (xs d))))
        (fun a b hab => hF _ _ fun d => by cases d using Fin.cases <;> simp [hab])
        (fun v w hvw => hG _ _ fun d i => by cases d using Fin.cases <;> simp [hvw i])
        (fun v w hvw => hGu _ _ fun d i hi => by cases d using Fin.cases <;> simp [hvw i hi])
    have hF1 : ∀ x y : Fin k → Fin 7, (∀ d, x d ≤ y d) → F1 x ≤ F1 y := by
      intro x y hxy
      unfold F1 avgRank
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => ?_) (by positivity)
      exact hF _ _ fun d => by cases d using Fin.cases with | zero => simp | succ j => simp [hxy j]
    have hG1 : ∀ X Y : Fin k → Fin 5 → Fin 7, (∀ d i, X d i ≤ Y d i) → G1 X ≤ G1 Y := by
      intro X Y hXY
      unfold G1 avgRank
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => ?_) (by positivity)
      exact hG _ _ fun d i => by cases d using Fin.cases with | zero => simp | succ j => simp [hXY j i]
    have hG1u : ∀ X Y : Fin k → Fin 5 → Fin 7, (∀ d, ∀ i ≠ u, X d i = Y d i) → G1 X = G1 Y := by
      intro X Y hXY
      unfold G1 avgRank
      congr 1
      refine Finset.sum_congr rfl fun c _ =>
        hGu _ _ fun d i hi => by cases d using Fin.cases with | zero => simp | succ j => simp [hXY j i hi]
    exact hstep1.trans (ih F1 G1 hF1 hG1 hG1u)

private theorem rankCount_rat_ne_zero : (rankCount : ℚ) ≠ 0 := by
  decide

/-- **Universal 5-Coordinate Negative Association Product Bound for `k` Donors**:
    For ANY non-negative coordinate-wise increasing functions `f_0, ..., f_4 : (Fin k → Fin 7) → ℚ`,
    `E[∏ u : Fin 5, f u (col u)] ≤ ∏ u : Fin 5, E[f u (col u)]`. -/
theorem na_k_prod5 (k : ℕ) (f : Fin 5 → (Fin k → Fin 7) → ℚ)
    (hnn : ∀ u x, 0 ≤ f u x)
    (hmono : ∀ u x y, (∀ d, x d ≤ y d) → f u x ≤ f u y) :
    avgK k (fun X => ∏ u : Fin 5, f u (fun d => X d u)) ≤
      ∏ u : Fin 5, avgK k (fun X => f u (fun d => X d u)) := by
  have havg_nn : ∀ (G : (Fin k → Fin 5 → Fin 7) → ℚ), (∀ X, 0 ≤ G X) → 0 ≤ avgK k G := by
    intro G hG; unfold avgK; exact div_nonneg (Finset.sum_nonneg fun _ _ => hG _) (by positivity)
  have peel : ∀ (S : Finset (Fin 5)) (u : Fin 5), u ∉ S →
      avgK k (fun X => f u (fun d => X d u) * ∏ j ∈ S, f j (fun d => X d j)) ≤
      avgK k (fun X => f u (fun d => X d u)) * avgK k (fun X => ∏ j ∈ S, f j (fun d => X d j)) := by
    intro S u hu
    refine na_k_coord k u (f u) (fun X => ∏ j ∈ S, f j (fun d => X d j)) (hmono u) ?_ ?_
    · intro X Y hXY
      exact Finset.prod_le_prod (fun j _ => hnn j _) (fun j _ => hmono j _ _ fun d => hXY d j)
    · intro X Y hXY
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ u := fun h => hu (h ▸ hj)
      congr 1; funext d; exact hXY d j hne
  have hstep : ∀ (S : Finset (Fin 5)),
      avgK k (fun X => ∏ j ∈ S, f j (fun d => X d j)) ≤
      ∏ j ∈ S, avgK k (fun X => f j (fun d => X d j)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      unfold avgK
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow, div_self (pow_ne_zero k rankCount_rat_ne_zero)]
    | @insert u S hu ih =>
      simp only [Finset.prod_insert hu]
      exact (peel S u hu).trans
        (mul_le_mul_of_nonneg_left ih (havg_nn _ fun X => hnn u _))
  exact hstep Finset.univ

/-! ### 5. Exact Marginal Tail `p_ge` and `F_na` Coverage Upper Bound -/

/-- Exact count of words in `Fin rankCount` with coordinate `0` at least `t`. -/
def tailCnt (t : ℕ) : ℕ :=
  let row := wordCntRow 4
  (List.finRange 7).foldl (fun acc (a : Fin 7) => acc + if t ≤ a.val then row.getD (12 - a.val) 0 else 0) 0

theorem tailCnt_vals :
    tailCnt 0 = 1190 ∧ tailCnt 1 = 959 ∧ tailCnt 2 = 735 ∧
    tailCnt 3 = 529 ∧ tailCnt 4 = 349 ∧ tailCnt 5 = 200 ∧ tailCnt 6 = 84 := by
  decide +kernel

theorem card_ge_coord (u : Fin 5) (t : Fin 7) :
    (Finset.univ.filter fun c : Fin rankCount => t ≤ wordVec c u).card = tailCnt t.val := by
  have h1 : ((Finset.univ.filter fun c : Fin rankCount => t ≤ wordVec c u).card : ℚ) =
      (rankCount : ℚ) * avgRank (fun v => if t ≤ v u then 1 else 0) := by
    unfold avgRank
    rw [mul_div_cancel₀ _ rankCount_rat_ne_zero, Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast; rfl
  have h2 : avgRank (fun v => if t ≤ v u then 1 else 0) =
      avgWord 5 12 (fun v => if t ≤ v 0 then 1 else 0) := by
    rw [avgRank_eq_avgWord, ← avgWord_perm (Equiv.swap 0 u) (fun v => if t ≤ v u then 1 else 0)]
    congr 1; funext v; simp [Function.comp]
  have h3 : avgWord 5 12 (fun v => if t ≤ v 0 then 1 else 0) = (tailCnt t.val : ℚ) / (rankCount : ℚ) := by
    unfold avgWord tailCnt
    rw [sum_wordSet_succ, wordCnt_5_12, foldl_add_finRange, Nat.zero_add]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha12 : a.val ≤ 12 := by have := a.isLt; omega
    rw [if_pos ha12]
    by_cases hta : t.val ≤ a.val
    · have hta' : t ≤ a := hta
      simp only [Fin.cons_zero, if_pos hta', if_pos hta, Finset.sum_const, card_wordSet, nsmul_eq_mul, mul_one, wordCnt]
    · have hta' : ¬ t ≤ a := hta
      simp [Fin.cons_zero, hta', hta]
  rw [h2, h3, mul_div_cancel₀ _ rankCount_rat_ne_zero] at h1
  exact_mod_cast h1

/-- Exact single-coordinate coverage probability when `n` independent donors expose coordinate `u`
    against threshold `t : Fin 7`. -/
def naCoordProb (t : Fin 7) (n : ℕ) : ℚ :=
  1 - (1 - (tailCnt t.val : ℚ) / (rankCount : ℚ)) ^ n

theorem avgK_single_coord (k : ℕ) (u : Fin 5) (t : Fin 7) (D : Finset (Fin k)) :
    avgK k (fun X => if ∃ d ∈ D, t ≤ X d u then (1 : ℚ) else 0) = naCoordProb t D.card := by
  have hcomp : ∀ X : Fin k → Fin 5 → Fin 7,
      (if ∃ d ∈ D, t ≤ X d u then (1 : ℚ) else 0) =
      1 - ∏ d : Fin k, (if d ∈ D then (if t ≤ X d u then (0 : ℚ) else 1) else 1) := by
    intro X
    by_cases hex : ∃ d ∈ D, t ≤ X d u
    · obtain ⟨d₀, hd₀, ht₀⟩ := hex
      rw [if_pos ⟨d₀, hd₀, ht₀⟩]
      have hprod0 : ∏ d : Fin k, (if d ∈ D then (if t ≤ X d u then (0 : ℚ) else 1) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀, ht₀])
      rw [hprod0, sub_zero]
    · rw [if_neg hex]
      have hprod1 : ∏ d : Fin k, (if d ∈ D then (if t ≤ X d u then (0 : ℚ) else 1) else 1) = 1 := by
        refine Finset.prod_eq_one fun d _ => ?_
        by_cases hd : d ∈ D
        · have hnt : ¬ t ≤ X d u := fun ht => hex ⟨d, hd, ht⟩
          simp [hd, hnt]
        · simp [hd]
      rw [hprod1, sub_self]
  simp_rw [hcomp]
  unfold avgK naCoordProb
  rw [Finset.sum_sub_distrib, sub_div]
  have h1 : (∑ _x : Fin k → Fin rankCount, (1 : ℚ)) / (rankCount : ℚ) ^ k = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, div_self (pow_ne_zero k rankCount_rat_ne_zero)]
  rw [h1]
  congr 1
  rw [← Fintype.prod_sum (fun d (c : Fin rankCount) =>
    if d ∈ D then (if t ≤ wordVec c u then (0 : ℚ) else 1) else 1)]
  have hpow_prod : (rankCount : ℚ) ^ k = ∏ _d : Fin k, (rankCount : ℚ) := by simp
  rw [hpow_prod, ← Finset.prod_div_distrib]
  have hfac : ∀ d : Fin k,
      (∑ c : Fin rankCount, if d ∈ D then (if t ≤ wordVec c u then (0 : ℚ) else 1) else 1) / (rankCount : ℚ) =
      if d ∈ D then (1 - (tailCnt t.val : ℚ) / (rankCount : ℚ)) else 1 := by
    intro d
    by_cases hd : d ∈ D
    · rw [if_pos hd]
      simp_rw [if_pos hd]
      have hsum : ∑ c : Fin rankCount, (if t ≤ wordVec c u then (0 : ℚ) else (1 : ℚ)) =
          (rankCount : ℚ) - (tailCnt t.val : ℚ) := by
        have htot : (∑ c : Fin rankCount, (if t ≤ wordVec c u then (1 : ℚ) else 0)) +
            (∑ c : Fin rankCount, (if t ≤ wordVec c u then (0 : ℚ) else 1)) = (rankCount : ℚ) := by
          rw [← Finset.sum_add_distrib]
          have hpair : ∀ c : Fin rankCount,
              (if t ≤ wordVec c u then (1 : ℚ) else 0) + (if t ≤ wordVec c u then 0 else 1) = 1 := by
            intro c; split <;> norm_num
          simp_rw [hpair]
          simp [Finset.sum_const]
        have hlt : ∑ c : Fin rankCount, (if t ≤ wordVec c u then (1 : ℚ) else 0) = (tailCnt t.val : ℚ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_ge_coord]
        linarith
      rw [hsum, sub_div, div_self rankCount_rat_ne_zero]
    · rw [if_neg hd]
      simp_rw [if_neg hd]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, div_self rankCount_rat_ne_zero]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  simp

/-- Exact block height vector for `k` donors with cut mask `mc` and per-coordinate word donor sets `D`. -/
def blockHeight {k : ℕ} (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k))
    (X : Fin k → Fin 5 → Fin 7) (u : Fin 5) : ℕ :=
  if mc u then 7 else (D u).sup fun d => (X d u).val + 1

/-- Universal sign-free Negative Association upper bound `F_na`. -/
def Fna (mc : Fin 5 → Bool) (cnts : Fin 5 → ℕ) : ℚ :=
  (∑ w : Fin rankCount, ∏ u : Fin 5, if mc u then (1 : ℚ) else naCoordProb (wordVec w u) (cnts u)) /
    (rankCount : ℚ)

/-- **Main Theorem of Section 1 (`cdf5_avgK_le_Fna`)**:
    For ANY number `k` of independent uniform words `Fin k → Fin rankCount`, ANY cut mask `mc`,
    and ANY per-coordinate donor sets `D`, the exact expected block coverage is `≤ Fna mc (|D|)`! -/
theorem cdf5_avgK_le_Fna (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k)) :
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) ≤
      Fna mc (fun u => (D u).card) := by
  have hcdf : ∀ X : Fin k → Fin 5 → Fin 7,
      (cdf5 (blockHeight mc D X) : ℚ) =
      ∑ w : Fin rankCount, ∏ u : Fin 5,
        (if mc u then (1 : ℚ) else if ∃ d ∈ D u, wordVec w u ≤ X d u then 1 else 0) := by
    intro X
    unfold cdf5
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hiff : below (blockHeight mc D X) w ↔
        ∀ u : Fin 5, mc u = true ∨ ∃ d ∈ D u, wordVec w u ≤ X d u := by
      unfold below blockHeight wordVec
      refine forall_congr' fun u => ?_
      cases hm : mc u
      · simp only [Bool.false_eq_true, false_or, if_false]
        rw [Nat.lt_iff_add_one_le, Finset.le_sup_iff (Nat.succ_pos _)]
        refine exists_congr fun d => and_congr_right fun _ => ?_
        exact Nat.succ_le_succ_iff
      · simp only [true_or, iff_true, if_true]
        exact ((Route.unrank w).getD u.val 0).isLt
    by_cases hb : below (blockHeight mc D X) w
    · rw [if_pos hb, Nat.cast_one]
      symm
      refine Finset.prod_eq_one fun u _ => ?_
      rcases (hiff.mp hb) u with hm | hex
      · simp [hm]
      · cases mc u <;> simp [hex]
    · rw [if_neg hb, Nat.cast_zero]
      symm
      have hnot : ∃ u : Fin 5, mc u = false ∧ ¬ ∃ d ∈ D u, wordVec w u ≤ X d u := by
        rw [hiff] at hb; push Not at hb
        obtain ⟨u, hm, hex⟩ := hb
        exact ⟨u, Bool.eq_false_iff.mpr hm, fun ⟨d, hd, hle⟩ => not_le.mpr (hex d hd) hle⟩
      obtain ⟨u₀, hm₀, hex₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hm₀, hex₀])
  simp_rw [hcdf]
  have hswap : avgK k (fun X =>
      (∑ w : Fin rankCount, ∏ u : Fin 5,
        (if mc u then (1 : ℚ) else if ∃ d ∈ D u, wordVec w u ≤ X d u then 1 else 0)) /
        (rankCount : ℚ)) =
      (∑ w : Fin rankCount,
        avgK k (fun X => ∏ u : Fin 5,
          (if mc u then (1 : ℚ) else if ∃ d ∈ D u, wordVec w u ≤ X d u then 1 else 0))) /
        (rankCount : ℚ) := by
    unfold avgK
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), div_right_comm]
  rw [hswap]
  unfold Fna
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  let fw (u : Fin 5) (col : Fin k → Fin 7) : ℚ :=
    if mc u then 1 else if ∃ d ∈ D u, wordVec w u ≤ col d then 1 else 0
  have hna := na_k_prod5 k fw
    (fun u col => by unfold fw; split <;> [norm_num; split <;> norm_num])
    (fun u x y hxy => by
      unfold fw
      split
      · exact le_rfl
      · split
        · rename_i hex; obtain ⟨d, hd, hle⟩ := hex
          rw [if_pos ⟨d, hd, hle.trans (hxy d)⟩]
        · split <;> norm_num)
  refine hna.trans (le_of_eq (Finset.prod_congr rfl fun u _ => ?_))
  unfold fw
  cases hm : mc u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact avgK_single_coord k u (wordVec w u) (D u)
  · simp only [↓reduceIte]
    unfold avgK
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, div_self (pow_ne_zero k rankCount_rat_ne_zero)]


def fnaTabVal : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0, 0, 0 => 1000000000
  | 0, 0, 0, 0, 1 => 578064589
  | 0, 0, 0, 0, 2 => 729955572
  | 0, 0, 0, 0, 3 => 806032715
  | 0, 0, 0, 0, 4 => 851039572
  | 0, 0, 0, 1, 1 => 311441067
  | 0, 0, 0, 1, 2 => 401529007
  | 0, 0, 0, 1, 3 => 448411815
  | 0, 0, 0, 1, 4 => 476955814
  | 0, 0, 0, 2, 2 => 514660296
  | 0, 0, 0, 2, 3 => 572884594
  | 0, 0, 0, 2, 4 => 608034576
  | 0, 0, 0, 3, 3 => 636551541
  | 0, 0, 0, 3, 4 => 674808208
  | 0, 0, 0, 4, 4 => 714809262
  | 0, 0, 1, 1, 1 => 152707686
  | 0, 0, 1, 1, 2 => 202262612
  | 0, 0, 1, 1, 3 => 229257929
  | 0, 0, 1, 1, 4 => 246253077
  | 0, 0, 1, 2, 2 => 265934357
  | 0, 0, 1, 2, 3 => 300177879
  | 0, 0, 1, 2, 4 => 321531927
  | 0, 0, 1, 3, 3 => 338044997
  | 0, 0, 1, 3, 4 => 361533420
  | 0, 0, 1, 4, 4 => 386258518
  | 0, 0, 2, 2, 2 => 347194912
  | 0, 0, 2, 2, 3 => 390356727
  | 0, 0, 2, 2, 4 => 417023402
  | 0, 0, 2, 3, 3 => 437922403
  | 0, 0, 2, 3, 4 => 467158435
  | 0, 0, 2, 4, 4 => 497868678
  | 0, 0, 3, 3, 3 => 490245265
  | 0, 0, 3, 3, 4 => 522242426
  | 0, 0, 3, 4, 4 => 555815435
  | 0, 0, 4, 4, 4 => 591016714
  | 0, 1, 1, 1, 1 => 65867927
  | 0, 1, 1, 1, 2 => 90377234
  | 0, 1, 1, 1, 3 => 104483483
  | 0, 1, 1, 1, 4 => 113720659
  | 0, 1, 1, 2, 2 => 122858294
  | 0, 1, 1, 2, 3 => 141278912
  | 0, 1, 1, 2, 4 => 153213574
  | 0, 1, 1, 3, 3 => 161970886
  | 0, 1, 1, 3, 4 => 175296225
  | 0, 1, 1, 4, 4 => 189459319
  | 0, 1, 2, 2, 2 => 165529887
  | 0, 1, 2, 2, 3 => 189385098
  | 0, 1, 2, 2, 4 => 204680931
  | 0, 1, 2, 3, 3 => 216059571
  | 0, 1, 2, 3, 4 => 233062436
  | 0, 1, 2, 4, 4 => 251081794
  | 0, 1, 3, 3, 3 => 245812090
  | 0, 1, 3, 3, 4 => 264667097
  | 0, 1, 3, 4, 4 => 284617912
  | 0, 1, 4, 4, 4 => 305706635
  | 0, 2, 2, 2, 2 => 221129142
  | 0, 2, 2, 2, 3 => 251780634
  | 0, 2, 2, 2, 4 => 271235216
  | 0, 2, 2, 3, 3 => 285907548
  | 0, 2, 2, 3, 4 => 307443599
  | 0, 2, 2, 4, 4 => 330205129
  | 0, 2, 3, 3, 3 => 323815242
  | 0, 2, 3, 3, 4 => 347601968
  | 0, 2, 3, 4, 4 => 372705554
  | 0, 2, 4, 4, 4 => 399173919
  | 0, 3, 3, 3, 3 => 365828270
  | 0, 3, 3, 3, 4 => 392044436
  | 0, 3, 3, 4, 4 => 419673441
  | 0, 3, 4, 4, 4 => 448765332
  | 0, 4, 4, 4, 4 => 479371105
  | 1, 1, 1, 1, 1 => 24226013
  | 1, 1, 1, 1, 2 => 34587695
  | 1, 1, 1, 1, 3 => 40928418
  | 1, 1, 1, 1, 4 => 45268412
  | 1, 1, 1, 2, 2 => 48909462
  | 1, 1, 1, 2, 3 => 57546459
  | 1, 1, 1, 2, 4 => 63396174
  | 1, 1, 1, 3, 3 => 67480728
  | 1, 1, 1, 3, 4 => 74166561
  | 1, 1, 1, 4, 4 => 81382993
  | 1, 1, 2, 2, 2 => 68494180
  | 1, 1, 2, 2, 3 => 80129997
  | 1, 1, 2, 2, 4 => 87926121
  | 1, 1, 2, 3, 3 => 93428541
  | 1, 1, 2, 3, 4 => 102281505
  | 1, 1, 2, 4, 4 => 111795248
  | 1, 1, 3, 3, 3 => 108572236
  | 1, 1, 3, 3, 4 => 118588571
  | 1, 1, 3, 4, 4 => 129326158
  | 1, 1, 4, 4, 4 => 140818213
  | 1, 2, 2, 2, 2 => 94997128
  | 1, 2, 2, 2, 3 => 110507338
  | 1, 2, 2, 2, 4 => 120786343
  | 1, 2, 2, 3, 3 => 128126937
  | 1, 2, 2, 3, 4 => 139728607
  | 1, 2, 2, 4, 4 => 152145484
  | 1, 2, 3, 3, 3 => 148074662
  | 1, 2, 3, 3, 4 => 161124894
  | 1, 2, 3, 4, 4 => 175060766
  | 1, 2, 4, 4, 4 => 189920416
  | 1, 3, 3, 3, 3 => 170584711
  | 1, 3, 3, 3, 4 => 185217302
  | 1, 3, 3, 4, 4 => 200809851
  | 1, 3, 4, 4, 4 => 217402334
  | 1, 4, 4, 4, 4 => 235035556
  | 2, 2, 2, 2, 2 => 130501437
  | 2, 2, 2, 2, 3 => 150967876
  | 2, 2, 2, 2, 4 => 164383514
  | 2, 2, 2, 3, 3 => 174085504
  | 2, 2, 2, 3, 4 => 189141763
  | 2, 2, 2, 4, 4 => 205195307
  | 2, 2, 3, 3, 3 => 200114937
  | 2, 2, 3, 3, 4 => 216959759
  | 2, 2, 3, 4, 4 => 234883501
  | 2, 2, 4, 4, 4 => 253929774
  | 2, 3, 3, 3, 3 => 229334362
  | 2, 3, 3, 3, 4 => 248124569
  | 2, 3, 3, 4, 4 => 268079650
  | 2, 3, 4, 4, 4 => 289245235
  | 2, 4, 4, 4, 4 => 311667861
  | 3, 3, 3, 3, 3 => 262040314
  | 3, 3, 3, 3, 4 => 282941947
  | 3, 3, 3, 4, 4 => 305098872
  | 3, 3, 4, 4, 4 => 328558798
  | 3, 4, 4, 4, 4 => 353370366
  | 4, 4, 4, 4, 4 => 379583150
  | _, _, _, _, _ => 1000000000

def e2NumVal : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0 => 1685159000
  | 0, 0, 1 => 1230084913
  | 0, 0, 2 => 853705287
  | 0, 0, 3 => 551012801
  | 0, 0, 4 => 317015021
  | 0, 0, 5 => 146734400
  | 0, 1, 0 => 974125670
  | 0, 1, 1 => 661872688
  | 0, 1, 2 => 415091078
  | 0, 1, 3 => 228911843
  | 0, 1, 4 => 98480873
  | 0, 2, 0 => 495698070
  | 0, 2, 1 => 299606540
  | 0, 2, 2 => 156223331
  | 0, 2, 3 => 60817770
  | 0, 3, 0 => 203379330
  | 0, 3, 1 => 97860727
  | 0, 3, 2 => 32747432
  | 0, 4, 0 => 52739610
  | 0, 4, 1 => 13276537
  | 0, 5, 0 => 1416100
  | 1, 1, 0 => 524821899
  | 1, 1, 1 => 321041293
  | 1, 1, 2 => 170786961
  | 1, 1, 3 => 69327641
  | 1, 2, 0 => 239191477
  | 1, 2, 1 => 121359680
  | 1, 2, 2 => 45556901
  | 1, 3, 0 => 80182627
  | 1, 3, 1 => 26797252
  | 1, 4, 0 => 12679030
  | 2, 2, 0 => 90546596
  | 2, 2, 1 => 32311515
  | 2, 3, 0 => 21042539
  | _, _, _ => 0

private def p1Lit : ℕ → List ℕ
  | 0 => [100000, 100000, 100000, 100000, 100000, 100000, 100000, 0, 0, 0, 0, 0, 0]
  | 1 => [100000, 80589, 61765, 44454, 29328, 16807, 7059, 0, 0, 0, 0, 0, 0]
  | 2 => [100000, 96232, 85381, 69147, 50055, 30789, 13620, 0, 0, 0, 0, 0, 0]
  | 3 => [100000, 99269, 94411, 82862, 64703, 42421, 19717, 0, 0, 0, 0, 0, 0]
  | 4 => [100000, 99859, 97863, 90481, 75055, 52099, 25384, 0, 0, 0, 0, 0, 0]
  | _ => []

private def p2Lit : ℕ → ℕ → List ℕ
  | 0, 0 => [10000000000, 20000000000, 30000000000, 40000000000, 50000000000, 60000000000, 70000000000, 60000000000, 50000000000, 40000000000, 30000000000, 20000000000, 10000000000]
  | 0, 1 => [10000000000, 18058900000, 24235400000, 28680800000, 31613600000, 33294300000, 34000200000, 24000200000, 15941300000, 9764800000, 5319400000, 2386600000, 705900000]
  | 0, 2 => [10000000000, 19623200000, 28161300000, 35076000000, 40081500000, 43160400000, 44522400000, 34522400000, 24899200000, 16361100000, 9446400000, 4440900000, 1362000000]
  | 0, 3 => [10000000000, 19926900000, 29368000000, 37654200000, 44124500000, 48366600000, 50338300000, 40338300000, 30411400000, 20970300000, 12684100000, 6213800000, 1971700000]
  | 0, 4 => [10000000000, 19985900000, 29772200000, 38820300000, 46325800000, 51535700000, 54074100000, 44074100000, 34088200000, 24301900000, 15253800000, 7748300000, 2538400000]
  | 1, 1 => [10000000000, 16117800000, 18847586921, 18845959170, 16845522037, 13579831004, 9719764602, 5821418036, 3226406610, 1613432964, 696527953, 237281226, 49829481]
  | 1, 2 => [10000000000, 17682100000, 22469840648, 24184638889, 23062242376, 19682165920, 14836087726, 9366693106, 5442804654, 2837826330, 1270256328, 446250891, 96143580]
  | 1, 3 => [10000000000, 17985800000, 23617589441, 26471437864, 26325065259, 23363429323, 18213494003, 11803095824, 7060322106, 3793008785, 1747968400, 630833458, 139182303]
  | 1, 4 => [10000000000, 18044800000, 24010336951, 27547972442, 28213713490, 25806832914, 20649377037, 13603375771, 8296593830, 4556534572, 2149903090, 794395729, 179185656]
  | 2, 2 => [10000000000, 19246400000, 26336797824, 30262168784, 30609223369, 27599265534, 21978573615, 14801257068, 9089215431, 4965851070, 2311460721, 838692360, 185504400]
  | 2, 3 => [10000000000, 19550100000, 27532054408, 32761945841, 34374835118, 32119486730, 26452159075, 18399893555, 11692566667, 6607475661, 3174289464, 1184840733, 268545540]
  | 2, 4 => [10000000000, 19609100000, 27934031288, 33906413495, 36478758668, 35002226127, 29551842846, 20983055834, 13645392451, 7906262508, 3896921331, 1491136356, 345730080]
  | 3, 3 => [10000000000, 19853800000, 28736534361, 35316571118, 38305292677, 36976372778, 31449041408, 22647431780, 14939659387, 8757112034, 4351039343, 1672829714, 388760089]
  | 3, 4 => [10000000000, 19912800000, 29140303071, 36476850196, 40471618540, 40015337269, 34833518186, 25632528764, 17337699099, 10442252637, 5332372066, 2104050647, 500496328]
  | 4, 4 => [10000000000, 19971800000, 29544419881, 37641202634, 42658851127, 43119118696, 38358934373, 28848873496, 20029501047, 12414120298, 6524698041, 2644962032, 644347456]
  | _, _ => []

private def p3Lit : ℕ → ℕ → ℕ → List ℕ
  | 0, 0, 0 => [1000000000000000, 3000000000000000, 6000000000000000, 10000000000000000, 15000000000000000, 21000000000000000, 28000000000000000, 33000000000000000, 36000000000000000, 37000000000000000, 36000000000000000, 33000000000000000, 28000000000000000]
  | 0, 0, 1 => [1000000000000000, 2805890000000000, 5229430000000000, 8097510000000000, 11258870000000000, 14588300000000000, 17988320000000000, 19388340000000000, 19176580000000000, 17729520000000000, 15393380000000000, 12470680000000000, 9211840000000000]
  | 0, 0, 2 => [1000000000000000, 2962320000000000, 5778450000000000, 9286050000000000, 13294200000000000, 17610240000000000, 22062480000000000, 24514720000000000, 25042320000000000, 23862300000000000, 21299340000000000, 17735280000000000, 13555440000000000]
  | 0, 0, 3 => [1000000000000000, 2992690000000000, 5929490000000000, 9694910000000000, 14107360000000000, 18944020000000000, 23977850000000000, 27011680000000000, 28060130000000000, 27220360000000000, 24723350000000000, 20932280000000000, 16292790000000000]
  | 0, 0, 4 => [1000000000000000, 2998590000000000, 5975810000000000, 9857840000000000, 14490420000000000, 19643990000000000, 25051400000000000, 28458810000000000, 29869040000000000, 29322010000000000, 26965360000000000, 23107610000000000, 18207880000000000]
  | 0, 1, 1 => [1000000000000000, 2611780000000000, 4496538692100000, 6381134609100000, 8065686812800000, 9423669913200000, 10395646373400000, 9977788177000000, 8688648838000000, 6965233442300000, 5150290320600000, 3489466239500000, 2136466087200000]
  | 0, 1, 2 => [1000000000000000, 2768210000000000, 5015194064800000, 7433657953700000, 9739882191300000, 11708098783300000, 13191707555900000, 13128376866500000, 11904447331900000, 9941245900100000, 7649807644000000, 5388208495500000, 3429606261500000]
  | 0, 1, 3 => [1000000000000000, 2798580000000000, 5160338944100000, 7807482730500000, 10439989256400000, 12776332188700000, 14597681589000000, 14777991171400000, 13685443382000000, 11702985316400000, 9230638370000000, 6661215189900000, 4338790487900000]
  | 0, 1, 4 => [1000000000000000, 2804480000000000, 5205513695100000, 7960310939300000, 10781682288300000, 13362365579700000, 15427303283400000, 15787640860500000, 14812820243500000, 12867440005600000, 10327633070400000, 7585701294300000, 5022936568500000]
  | 0, 2, 2 => [1000000000000000, 2924640000000000, 5558319782400000, 8584536660800000, 11645458997700000, 14405385551100000, 16603242912600000, 17083368619400000, 16067650162500000, 13930555487100000, 11135484680800000, 8158431579900000, 5417055466500000]
  | 0, 2, 3 => [1000000000000000, 2955010000000000, 5708215440800000, 8984410024900000, 12421893536700000, 15633842209700000, 18279058117200000, 19119047472700000, 18333294139400000, 16240836264700000, 13282070627000000, 9963071188500000, 6777977069500000]
  | 0, 2, 4 => [1000000000000000, 2960910000000000, 5754313128800000, 9144954478300000, 12792830345100000, 16293052957800000, 19248237242400000, 20346542825800000, 19750172070900000, 17747395192900000, 14746445976500000, 11247683745300000, 7782034140600000]
  | 0, 3, 3 => [1000000000000000, 2985380000000000, 5859033436100000, 9390690547900000, 13221219815600000, 16918857093400000, 20063761234200000, 21328504412200000, 20837090350900000, 18839148118200000, 15742594940700000, 12079348644400000, 8420587375500000]
  | 0, 3, 4 => [1000000000000000, 2991280000000000, 5905310307100000, 9552995326700000, 13600157180700000, 17601690907600000, 21085042726200000, 22648295602600000, 22390785512500000, 20520980469100000, 17406532656100000, 13569775866800000, 9618291772700000]
  | 0, 4, 4 => [1000000000000000, 2997180000000000, 5951621988100000, 9715742251500000, 13981627364200000, 18293539233800000, 22129432671100000, 24014320020700000, 24020090125400000, 22307060167100000, 19195409707800000, 15194020798300000, 10946543674300000]
  | 1, 1, 1 => [1000000000000000, 2417670000000000, 3801326076300000, 4843560016376469, 5377231094626695, 5358191011360977, 4838847292358929, 3936318245824443, 2939636609344215, 2027424077646339, 1289952082065657, 752891639149575, 399926247135465]
  | 1, 1, 2 => [1000000000000000, 2574100000000000, 4289616821700000, 5765960783381672, 6722409882049341, 7006068788784741, 6596086720676670, 5584928329989646, 4331890133668487, 3096035096357543, 2036992336074556, 1227219468731488, 671967914010427]
  | 1, 1, 3 => [1000000000000000, 2604470000000000, 4428866580300000, 6105894638860749, 7317374396945261, 7838315839537725, 7572447764265286, 6561670431376727, 5204469778140492, 3801475959554089, 2553910386026477, 1569282953318999, 875342961007065]
  | 1, 1, 4 => [1000000000000000, 2610370000000000, 4472896082300000, 6248843360744139, 7619876901106853, 8320542178945494, 8189966257751792, 7211468589666896, 5808507086662903, 4307939384460783, 2937861432109536, 1831133570991083, 1035001468155539]
  | 1, 2, 2 => [1000000000000000, 2730530000000000, 4802377912000000, 6781966974238336, 8275272040233136, 8999140540096197, 8824377555512019, 7782759811937391, 6278379427890299, 4657812169845280, 3175228487349246, 1979223687595008, 1120139122348914]
  | 1, 2, 3 => [1000000000000000, 2760900000000000, 4946378449700000, 7147027243286312, 8940613451090469, 9971069124647099, 10019883077440878, 9045279163369301, 7466866916923153, 5666418262508773, 3948332146646226, 2513133952312414, 1451020792708877]
  | 1, 2, 4 => [1000000000000000, 2766800000000000, 4991330888700000, 7297513058468632, 9270688197851875, 10519184036190879, 10755774333899017, 9865713476816497, 8273701718026635, 6379000006143670, 4514920770079252, 2917234807010100, 1708361283188411]
  | 1, 3, 3 => [1000000000000000, 2791270000000000, 5091301324300000, 7518315636418629, 9627429287535667, 10993746669333917, 11307740197620127, 10444746426279871, 8825131966922333, 6854077514759360, 4884544275094814, 3176723657810733, 1872502785828845]
  | 1, 3, 4 => [1000000000000000, 2797170000000000, 5136432946300000, 7670526995788819, 9965129164825759, 11563569276894234, 12089310489573813, 11341242501951084, 9735523273339893, 7684401842698791, 5564923673000735, 3675497416522690, 2198342584759765]
  | 1, 4, 4 => [1000000000000000, 2803070000000000, 5181599378300000, 7823173744189909, 10305269482921391, 12141825495552787, 12891680844512903, 12277279638033714, 10706197393391746, 8589902303175648, 6323303984675170, 4242620904148220, 2575508810319200]
  | 2, 2, 2 => [1000000000000000, 2886960000000000, 5339609347200000, 7895406484999168, 10053154319132832, 11381706680728440, 11606839992424045, 10655949156459633, 8940828897758340, 6890836399285896, 4875317588574378, 3152264255862354, 1850012769846168]
  | 2, 2, 3 => [1000000000000000, 2917330000000000, 5488360664000000, 8286336331990656, 10793326186080560, 12507384725575773, 13052731433071385, 12258700132243043, 10523719669553644, 8298360805849896, 6005074972188319, 3969520690652838, 2380849429458087]
  | 2, 2, 4 => [1000000000000000, 2923230000000000, 5534236040000000, 8444503615506816, 11152253813351568, 13126587969426907, 13920820693045577, 13277382677540312, 11577595834522338, 9275711505797685, 6820241928321178, 4579613589135741, 2789048940383730]
  | 2, 3, 3 => [1000000000000000, 2947700000000000, 5638034317700000, 8683638584227752, 11556048288403917, 13687913461779089, 14601679458763634, 14019871967421912, 12311454377785931, 9932897438839043, 7353748758369017, 4972235730558591, 3050312245564994]
  | 2, 3, 4 => [1000000000000000, 2953600000000000, 5684088876700000, 8843559441528472, 11922890700166523, 14330218209276393, 15519792847155865, 15124654380838820, 13487284094827021, 11055694013698769, 8317686032070082, 5714504057668116, 3561331311328450]
  | 2, 4, 4 => [1000000000000000, 2959500000000000, 5730178245700000, 9003921133188392, 12292245493034749, 14981388403858525, 16460321761604512, 16273318832005360, 14732435554979928, 12268865911159274, 9380721871060354, 6549636849034056, 4147702478684040]
  | 3, 3, 3 => [1000000000000000, 2978070000000000, 5788630308300000, 9087341253082109, 12341570487169113, 14924415303995793, 16257082425567028, 15947265561452019, 14318455357042590, 11816621303258936, 8950180854893334, 6192423762401769, 3888802168850324]
  | 3, 3, 4 => [1000000000000000, 2983970000000000, 5834864050300000, 9249021125955099, 12716391882942905, 15590178423071018, 17226500991280166, 17141531767977752, 15623282522224883, 13096861925340946, 10079963943930797, 7087400832291170, 4523588279180866]
  | 3, 4, 4 => [1000000000000000, 2989870000000000, 5881132602300000, 9411142890366989, 13093741173959637, 16264912039584159, 18218781684903272, 18381043793566470, 17000651122452551, 14473608637861358, 11318486523546325, 8087923160420774, 5247749562286633]
  | 4, 4, 4 => [1000000000000000, 2995770000000000, 5927435964300000, 9573706751696779, 13473621965142909, 16948645201914996, 19234069556900874, 19666313365197231, 18451935778039794, 15949803249050143, 12670898488008306, 9201468394953471, 6070341403698130]
  | _, _, _ => []

private def wpLit1 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def wpLit2 : List (List ℕ) := [[1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1], [0, 2, 4, 6, 8, 10, 12, 12, 10, 8, 6, 4, 2], [0, 0, 3, 6, 9, 12, 15, 16, 15, 12, 9, 6, 3], [0, 0, 0, 4, 8, 12, 16, 18, 18, 16, 12, 8, 4], [0, 0, 0, 0, 5, 10, 15, 18, 19, 18, 15, 10, 5], [0, 0, 0, 0, 0, 6, 12, 16, 18, 18, 16, 12, 6], [0, 0, 0, 0, 0, 0, 7, 12, 15, 16, 15, 12, 7], [0, 0, 0, 0, 0, 0, 0, 6, 10, 12, 12, 10, 6], [0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 9, 8, 5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 6, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def wpLit3 : List (List ℕ) := [[1, 3, 6, 10, 15, 21, 28, 33, 36, 37, 36, 33, 28], [0, 3, 9, 18, 30, 45, 63, 81, 93, 99, 99, 93, 81], [0, 0, 6, 18, 36, 60, 90, 123, 153, 171, 177, 171, 153], [0, 0, 0, 10, 30, 60, 100, 147, 195, 235, 255, 255, 235], [0, 0, 0, 0, 15, 45, 90, 147, 210, 270, 315, 330, 315], [0, 0, 0, 0, 0, 21, 63, 123, 195, 270, 336, 378, 378], [0, 0, 0, 0, 0, 0, 28, 81, 153, 235, 315, 378, 406], [0, 0, 0, 0, 0, 0, 0, 33, 93, 171, 255, 330, 378], [0, 0, 0, 0, 0, 0, 0, 0, 36, 99, 177, 255, 315], [0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 99, 171, 235], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 93, 153], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 81], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28]]
private def wpLit4 : List (List ℕ) := [[1, 4, 10, 20, 35, 56, 84, 116, 149, 180, 206, 224, 231], [0, 4, 16, 40, 80, 140, 224, 332, 452, 572, 680, 764, 812], [0, 0, 10, 40, 100, 200, 350, 556, 812, 1088, 1354, 1580, 1736], [0, 0, 0, 20, 80, 200, 400, 696, 1092, 1568, 2064, 2520, 2876], [0, 0, 0, 0, 35, 140, 350, 696, 1197, 1848, 2604, 3360, 4011], [0, 0, 0, 0, 0, 56, 224, 556, 1092, 1848, 2800, 3864, 4872], [0, 0, 0, 0, 0, 0, 84, 332, 812, 1568, 2604, 3864, 5208], [0, 0, 0, 0, 0, 0, 0, 116, 452, 1088, 2064, 3360, 4872], [0, 0, 0, 0, 0, 0, 0, 0, 149, 572, 1354, 2520, 4011], [0, 0, 0, 0, 0, 0, 0, 0, 0, 180, 680, 1580, 2876], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 206, 764, 1736], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 224, 812], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 231]]
private def wpLit5 : List (List ℕ) := [[1, 5, 15, 35, 70, 126, 210, 325, 470, 640, 826, 1015, 1190], [0, 5, 25, 75, 175, 350, 630, 1045, 1605, 2300, 3100, 3955, 4795], [0, 0, 15, 75, 225, 525, 1050, 1885, 3105, 4725, 6700, 8925, 11235], [0, 0, 0, 35, 175, 525, 1225, 2445, 4365, 7125, 10725, 15025, 19745], [0, 0, 0, 0, 70, 350, 1050, 2445, 4855, 8595, 13875, 20625, 28495], [0, 0, 0, 0, 0, 126, 630, 1885, 4365, 8595, 15051, 23985, 35145], [0, 0, 0, 0, 0, 0, 210, 1045, 3105, 7125, 13875, 23985, 37665], [0, 0, 0, 0, 0, 0, 0, 325, 1605, 4725, 10725, 20625, 35145], [0, 0, 0, 0, 0, 0, 0, 0, 470, 2300, 6700, 15025, 28495], [0, 0, 0, 0, 0, 0, 0, 0, 0, 640, 3100, 8925, 19745], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 826, 3955, 11235], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1015, 4795], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1190]]


/-! ### 2. Fast Weighted Product DP (`wordProdDP`), Permutation-Invariant `FnaTab`, and Exact `E0 / E1 / E2` -/

/-- One weighted convolution step on sums `0..12` (fixed length 13). -/
def convWeightedStep (g : Fin 7 → ℕ) (prev : List ℕ) : List ℕ :=
  (List.range 13).map fun s =>
    (List.finRange 7).foldl
      (fun acc (a : Fin 7) => acc + if a.val ≤ s then prev.getD (s - a.val) 0 * g a else 0) 0

/-- Memoized 1D DP for `∑ v ∈ wordSet m s, ∏ i, g i (v i)` at `s ≤ 12`. -/
def wordProdDP : (m : ℕ) → (Fin m → Fin 7 → ℕ) → List ℕ
  | 0, _ => [1]
  | m + 1, g => convWeightedStep (g 0) (wordProdDP m (fun i => g i.succ))

private lemma foldl_finRange7_add (f : Fin 7 → ℕ) (init : ℕ) :
    (List.finRange 7).foldl (fun acc a => acc + f a) init =
      init + ∑ a : Fin 7, f a := by
  have h1 : ∀ (l : List (Fin 7)) (acc : ℕ),
      l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [h1]
  congr 1

theorem wordProdDP_getD (m : ℕ) (g : Fin m → Fin 7 → ℕ) (s : ℕ) (hs : s ≤ 12) :
    (wordProdDP m g).getD s 0 = ∑ v ∈ wordSet m s, ∏ i : Fin m, g i (v i) := by
  induction m generalizing s with
  | zero =>
    cases s with
    | zero =>
      simp only [wordProdDP, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      have hcard : wordSet 0 0 = {Fin.elim0} := by
        ext v; simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.univ_eq_empty, Finset.sum_empty, true_iff]
        exact funext fun i => Fin.elim0 i
      rw [hcard]; simp
    | succ s =>
      simp only [wordProdDP, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_nil, Option.getD_none]
      have hemp : wordSet 0 (s + 1) = ∅ := by ext v; simp [wordSet]
      rw [hemp]; simp
  | succ m ih =>
    have hlt : s < 13 := by omega
    simp only [wordProdDP, convWeightedStep, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
    rw [foldl_finRange7_add, zero_add]
    rw [sum_wordSet_succ m s (fun v => ∏ i : Fin (m + 1), g i (v i))]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with hle
    · change (wordProdDP m (fun i => g i.succ)).getD (s - a.val) 0 * g 0 a = _
      rw [ih (fun i => g i.succ) (s - a.val) (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fin.prod_univ_succ, mul_comm]
      rfl
    · rfl

theorem sum_rankCount_prod_eq_DP (g : Fin 5 → Fin 7 → ℕ) :
    ∑ w : Fin rankCount, ∏ u : Fin 5, g u (wordVec w u) = (wordProdDP 5 g).getD 12 0 := by
  rw [sum_rankCount_eq_wordSet (fun v => ∏ u : Fin 5, g u (v u)), wordProdDP_getD 5 g 12 le_rfl]

/-! ### 2a. Permutation Invariance, Monotonicity, and `FnaTab` (126 sorted 5-tuples) -/

theorem sum_wordSet_perm (σ : Equiv.Perm (Fin 5)) (f : (Fin 5 → Fin 7) → ℚ) :
    ∑ v ∈ wordSet 5 12, f (v ∘ σ) = ∑ v ∈ wordSet 5 12, f v := by
  have h := avgWord_perm σ f
  unfold avgWord at h
  have hwc : (wordCnt 5 12 : ℚ) ≠ 0 := by rw [wordCnt_5_12]; decide
  exact (div_left_inj' hwc).mp h

theorem Fna_perm (mc : Fin 5 → Bool) (cnts : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) :
    Fna (mc ∘ σ) (cnts ∘ σ) = Fna mc cnts := by
  unfold Fna
  congr 1
  simp only [Function.comp_apply]
  rw [sum_rankCount_eq_wordSet (fun v => ∏ u : Fin 5,
        if mc (σ u) then (1 : ℚ) else naCoordProb (v u) (cnts (σ u))),
      sum_rankCount_eq_wordSet (fun v => ∏ u : Fin 5,
        if mc u then (1 : ℚ) else naCoordProb (v u) (cnts u))]
  rw [← sum_wordSet_perm σ]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Fintype.prod_equiv σ _ _ fun u => ?_
  rfl

private lemma tailCnt_eq (t : Fin 7) :
    tailCnt t.val = [1190, 959, 735, 529, 349, 200, 84].getD t.val 0 := by
  revert t; decide +kernel

private lemma tailRatio_bounds (t : Fin 7) :
    0 ≤ 1 - (tailCnt t.val : ℚ) / (rankCount : ℚ) ∧
    1 - (tailCnt t.val : ℚ) / (rankCount : ℚ) ≤ 1 := by
  rw [tailCnt_eq]
  fin_cases t <;> norm_num [rankCount]

theorem naCoordProb_nonneg (t : Fin 7) (k : ℕ) : 0 ≤ naCoordProb t k := by
  unfold naCoordProb
  have ⟨h0, h1⟩ := tailRatio_bounds t
  have hp : (1 - (tailCnt t.val : ℚ) / (rankCount : ℚ)) ^ k ≤ 1 := pow_le_one₀ h0 h1
  linarith

theorem naCoordProb_le_one (t : Fin 7) (k : ℕ) : naCoordProb t k ≤ 1 := by
  unfold naCoordProb
  have ⟨h0, _⟩ := tailRatio_bounds t
  have hp : 0 ≤ (1 - (tailCnt t.val : ℚ) / (rankCount : ℚ)) ^ k := pow_nonneg h0 k
  linarith

theorem naCoordProb_mono (t : Fin 7) {a b : ℕ} (h : a ≤ b) :
    naCoordProb t a ≤ naCoordProb t b := by
  unfold naCoordProb
  have ⟨h0, h1⟩ := tailRatio_bounds t
  have hp := pow_le_pow_of_le_one h0 h1 h
  linarith

theorem naCoordProb_zero (t : Fin 7) : naCoordProb t 0 = 0 := by
  unfold naCoordProb; simp

/-- Generic 9-comparator Bose-Nelson sorting network on `Fin 5 → α` for any `[LinearOrder α]`. -/
def cmpSwap {α : Type*} [LinearOrder α] (i j : Fin 5) (f : Fin 5 → α) : Fin 5 → α :=
  f ∘ (if f j < f i then Equiv.swap i j else Equiv.refl (Fin 5))

def sort5 {α : Type*} [LinearOrder α] (f : Fin 5 → α) : Fin 5 → α :=
  f |> cmpSwap 0 1 |> cmpSwap 3 4 |> cmpSwap 2 4 |> cmpSwap 2 3 |>
    cmpSwap 0 3 |> cmpSwap 0 2 |> cmpSwap 1 4 |> cmpSwap 1 3 |> cmpSwap 1 2

theorem sort5_perm {α : Type*} [LinearOrder α] (f : Fin 5 → α) :
    ∃ σ : Equiv.Perm (Fin 5), sort5 f = f ∘ σ := by
  have step : ∀ (i j : Fin 5) (g : Fin 5 → α),
      (∃ σ : Equiv.Perm (Fin 5), g = f ∘ σ) →
      ∃ τ : Equiv.Perm (Fin 5), cmpSwap i j g = f ∘ τ := by
    intro i j g ⟨σ, hg⟩
    let ρ : Equiv.Perm (Fin 5) := if g j < g i then Equiv.swap i j else Equiv.refl (Fin 5)
    exact ⟨ρ.trans σ, by
      subst hg; unfold cmpSwap; funext x
      dsimp only [Function.comp_apply, Equiv.trans_apply, ρ]
      split_ifs <;> rfl⟩
  unfold sort5
  refine step 1 2 _ (step 1 3 _ (step 1 4 _ (step 0 2 _ (step 0 3 _
    (step 2 3 _ (step 2 4 _ (step 3 4 _ (step 0 1 _ ⟨Equiv.refl _, rfl⟩))))))))

private def cmpSwapVal {α : Type*} [LinearOrder α] (i j : Fin 5) (f : Fin 5 → α) (k : Fin 5) : α :=
  if k = i then min (f i) (f j)
  else if k = j then max (f i) (f j)
  else f k

private lemma cmpSwap_eq_val {α : Type*} [LinearOrder α] (i j : Fin 5) (hij : i ≠ j)
    (f : Fin 5 → α) : cmpSwap i j f = cmpSwapVal i j f := by
  funext k
  unfold cmpSwap cmpSwapVal
  dsimp only [Function.comp_apply]
  by_cases hlt : f j < f i
  · rw [if_pos hlt]
    by_cases hki : k = i
    · subst hki; rw [Equiv.swap_apply_left, if_pos rfl, min_eq_right hlt.le]
    · by_cases hkj : k = j
      · subst hkj; rw [Equiv.swap_apply_right, if_neg hki, if_pos rfl, max_eq_left hlt.le]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, if_neg hki, if_neg hkj]
  · rw [if_neg hlt, Equiv.refl_apply]
    have hle : f i ≤ f j := not_lt.mp hlt
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, min_eq_left hle]
    · by_cases hkj : k = j
      · subst hkj; rw [if_neg hki, if_pos rfl, max_eq_right hle]
      · rw [if_neg hki, if_neg hkj]

private lemma cmpSwap_mono_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (h : α → β) (hmono : Monotone h) (i j : Fin 5) (hij : i ≠ j) (f : Fin 5 → α) :
    cmpSwap i j (h ∘ f) = h ∘ cmpSwap i j f := by
  rw [cmpSwap_eq_val i j hij, cmpSwap_eq_val i j hij]
  funext k
  unfold cmpSwapVal
  dsimp only [Function.comp_apply]
  split_ifs
  · exact (hmono.map_min).symm
  · exact (hmono.map_max).symm
  · rfl

private lemma sort5_mono_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (h : α → β) (hmono : Monotone h) (f : Fin 5 → α) :
    sort5 (h ∘ f) = h ∘ sort5 f := by
  unfold sort5
  rw [cmpSwap_mono_map h hmono 0 1 (by decide),
      cmpSwap_mono_map h hmono 3 4 (by decide),
      cmpSwap_mono_map h hmono 2 4 (by decide),
      cmpSwap_mono_map h hmono 2 3 (by decide),
      cmpSwap_mono_map h hmono 0 3 (by decide),
      cmpSwap_mono_map h hmono 0 2 (by decide),
      cmpSwap_mono_map h hmono 1 4 (by decide),
      cmpSwap_mono_map h hmono 1 3 (by decide),
      cmpSwap_mono_map h hmono 1 2 (by decide)]

private def cmpSwapB (i j : Fin 5) (f : Fin 5 → Bool) (k : Fin 5) : Bool :=
  if k = i then (f i && f j) else if k = j then (f i || f j) else f k

private lemma cmpSwap_bool_eq (i j : Fin 5) (hij : i ≠ j) (f : Fin 5 → Bool) :
    cmpSwap i j f = cmpSwapB i j f := by
  rw [cmpSwap_eq_val i j hij]
  funext k; unfold cmpSwapVal cmpSwapB
  split_ifs <;> cases f i <;> cases f j <;> rfl

private def sort5B (f : Fin 5 → Bool) : Fin 5 → Bool :=
  f |> cmpSwapB 0 1 |> cmpSwapB 3 4 |> cmpSwapB 2 4 |> cmpSwapB 2 3 |>
    cmpSwapB 0 3 |> cmpSwapB 0 2 |> cmpSwapB 1 4 |> cmpSwapB 1 3 |> cmpSwapB 1 2

private lemma sort5_eq_sort5B (f : Fin 5 → Bool) : sort5 f = sort5B f := by
  unfold sort5 sort5B
  rw [cmpSwap_bool_eq 0 1 (by decide),
      cmpSwap_bool_eq 3 4 (by decide),
      cmpSwap_bool_eq 2 4 (by decide),
      cmpSwap_bool_eq 2 3 (by decide),
      cmpSwap_bool_eq 0 3 (by decide),
      cmpSwap_bool_eq 0 2 (by decide),
      cmpSwap_bool_eq 1 4 (by decide),
      cmpSwap_bool_eq 1 3 (by decide),
      cmpSwap_bool_eq 1 2 (by decide)]

/-- Knuth's 0-1 principle check: only `2^5 = 32` Boolean cases (`< 0.005s`)! -/
private theorem sort5B_sorted : ∀ b0 b1 b2 b3 b4 : Bool,
    let s := sort5B ![b0, b1, b2, b3, b4]
    (s 0 ≤ s 1 ∧ s 1 ≤ s 2 ∧ s 2 ≤ s 3 ∧ s 3 ≤ s 4) := by
  decide +kernel

theorem sort5_sorted {α : Type*} [LinearOrder α] (f : Fin 5 → α) :
    sort5 f 0 ≤ sort5 f 1 ∧ sort5 f 1 ≤ sort5 f 2 ∧
    sort5 f 2 ≤ sort5 f 3 ∧ sort5 f 3 ≤ sort5 f 4 := by
  have step : ∀ a b : Fin 5, (∀ g : Fin 5 → Bool, sort5 g a ≤ sort5 g b) →
      sort5 f a ≤ sort5 f b := by
    intro a b hbool
    by_contra hlt
    have hgt : sort5 f b < sort5 f a := not_le.mp hlt
    let h : α → Bool := fun x => decide (sort5 f a ≤ x)
    have hmono : Monotone h := by
      intro x y hxy
      unfold h
      by_cases hx : sort5 f a ≤ x
      · rw [decide_eq_true hx, decide_eq_true (hx.trans hxy)]
      · rw [decide_eq_false hx]; exact Bool.false_le _
    have hb := hbool (h ∘ f)
    rw [sort5_mono_map h hmono f] at hb
    dsimp only [Function.comp_apply, h] at hb
    rw [decide_eq_true le_rfl, decide_eq_false (not_le.mpr hgt)] at hb
    exact absurd hb (by decide)
  have hB : ∀ g : Fin 5 → Bool,
      sort5 g 0 ≤ sort5 g 1 ∧ sort5 g 1 ≤ sort5 g 2 ∧
      sort5 g 2 ≤ sort5 g 3 ∧ sort5 g 3 ≤ sort5 g 4 := by
    intro g
    have hg : g = ![g 0, g 1, g 2, g 3, g 4] := by funext i; fin_cases i <;> rfl
    rw [sort5_eq_sort5B, hg]
    exact sort5B_sorted (g 0) (g 1) (g 2) (g 3) (g 4)
  exact ⟨step 0 1 (fun g => (hB g).1), step 1 2 (fun g => (hB g).2.1),
         step 2 3 (fun g => (hB g).2.2.1), step 3 4 (fun g => (hB g).2.2.2)⟩

/-- Upper-bound table for coordinate coverage probability, scaled by `100000`.
    `k = 0` denotes a `cut` coordinate (probability `1`). -/
def pUp (k : Fin 5) (h : Fin 7) : ℕ :=
  match k.val, h.val with
  | 0, _ => 100000
  | 1, 0 => 100000 | 1, 1 => 80589 | 1, 2 => 61765 | 1, 3 => 44454 | 1, 4 => 29328 | 1, 5 => 16807 | 1, 6 => 7059
  | 2, 0 => 100000 | 2, 1 => 96232 | 2, 2 => 85381 | 2, 3 => 69147 | 2, 4 => 50055 | 2, 5 => 30789 | 2, 6 => 13620
  | 3, 0 => 100000 | 3, 1 => 99269 | 3, 2 => 94411 | 3, 3 => 82862 | 3, 4 => 64703 | 3, 5 => 42421 | 3, 6 => 19717
  | 4, 0 => 100000 | 4, 1 => 99859 | 4, 2 => 97863 | 4, 3 => 90481 | 4, 4 => 75055 | 4, 5 => 52099 | 4, 6 => 25384
  | _, _ => 100000

theorem pUp_spec (k : Fin 5) (h : Fin 7) :
    (if k.val = 0 then (1 : ℚ) else naCoordProb h k.val) ≤ (pUp k h : ℚ) / 100000 := by
  unfold naCoordProb
  rw [tailCnt_eq]
  fin_cases k <;> fin_cases h <;> norm_num [pUp, rankCount]

-- STAGE2_CONSTS_PLACEHOLDER
-- STAGE2_P23_LITS_PLACEHOLDER

private theorem p1Lit_eq : ∀ a : Fin 5, convWeightedStep (pUp a) [1] = p1Lit a.val := by
  decide +kernel

private theorem p2Lit_eq : ∀ a b : Fin 5, a ≤ b →
    convWeightedStep (pUp a) (p1Lit b.val) = p2Lit a.val b.val := by
  decide +kernel

private theorem p3Lit_eq : ∀ a b c : Fin 5, a ≤ b → b ≤ c →
    convWeightedStep (pUp a) (p2Lit b.val c.val) = p3Lit a.val b.val c.val := by
  decide +kernel

private lemma wordProdDP_2_eq (a b : Fin 5) (hab : a ≤ b) :
    wordProdDP 2 (fun u => pUp (![a, b] u)) = p2Lit a.val b.val := by
  change convWeightedStep (pUp a) (convWeightedStep (pUp b) [1]) = p2Lit a.val b.val
  rw [p1Lit_eq b, p2Lit_eq a b hab]

private lemma wordProdDP_3_eq (a b c : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) :
    wordProdDP 3 (fun u => pUp (![a, b, c] u)) = p3Lit a.val b.val c.val := by
  change convWeightedStep (pUp a) (convWeightedStep (pUp b) (convWeightedStep (pUp c) [1])) =
    p3Lit a.val b.val c.val
  rw [p1Lit_eq c, p2Lit_eq b c hbc, p3Lit_eq a b c hab hbc]

private def dot13 (u v : List ℕ) : ℕ :=
  (List.range 13).foldl (fun acc s => acc + u.getD s 0 * v.getD (12 - s) 0) 0

private lemma dot13_eq_sum (u v : List ℕ) :
    dot13 u v = ∑ s ∈ Finset.range 13, u.getD s 0 * v.getD (12 - s) 0 := by
  have haux : ∀ n init, (List.range n).foldl (fun acc s => acc + u.getD s 0 * v.getD (12 - s) 0) init =
      init + ∑ s ∈ Finset.range n, u.getD s 0 * v.getD (12 - s) 0 := by
    intro n; induction n with
    | zero => intro init; simp
    | succ n ih => intro init; rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]; simp; omega
  rw [dot13, haux, zero_add]

private lemma dot13_conv_comm (g : Fin 7 → ℕ) (u v : List ℕ) :
    ∑ s ∈ Finset.range 13, (convWeightedStep g u).getD s 0 * v.getD (12 - s) 0 =
    ∑ s ∈ Finset.range 13, u.getD s 0 * (convWeightedStep g v).getD (12 - s) 0 := by
  have hstep : ∀ (w : List ℕ) (t : ℕ), t < 13 →
      (convWeightedStep g w).getD t 0 =
      ∑ a : Fin 7, if a.val ≤ t then w.getD (t - a.val) 0 * g a else 0 := by
    intro w t ht
    simp only [convWeightedStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range ht, Option.map_some, Option.getD_some]
    rw [foldl_finRange7_add, zero_add]
  calc ∑ s ∈ Finset.range 13, (convWeightedStep g u).getD s 0 * v.getD (12 - s) 0
      = ∑ s ∈ Finset.range 13, ∑ a : Fin 7,
          if a.val ≤ s then u.getD (s - a.val) 0 * g a * v.getD (12 - s) 0 else 0 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hstep u s (Finset.mem_range.mp hs), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    _ = ∑ a : Fin 7, ∑ s ∈ Finset.range 13,
          if a.val ≤ s then u.getD (s - a.val) 0 * g a * v.getD (12 - s) 0 else 0 := Finset.sum_comm
    _ = ∑ a : Fin 7, ∑ t ∈ Finset.range 13,
          if a.val ≤ 12 - t then u.getD t 0 * (v.getD (12 - t - a.val) 0 * g a) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun s _ => s - a.val) ?_ ?_ ?_ ?_
        · intro s hs
          obtain ⟨hs13, has⟩ := Finset.mem_filter.mp hs
          have hs12 : s ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs13)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro s₁ hs₁ s₂ hs₂ he
          have h1 := (Finset.mem_filter.mp hs₁).2
          have h2 := (Finset.mem_filter.mp hs₂).2
          omega
        · intro t ht
          obtain ⟨ht13, hat⟩ := Finset.mem_filter.mp ht
          have ht12 : t ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht13)
          refine ⟨t + a.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro s hs
          have hs12 : s ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
          have has := (Finset.mem_filter.mp hs).2
          rw [show 12 - (s - a.val) - a.val = 12 - s by omega]; ring
    _ = ∑ s ∈ Finset.range 13, u.getD s 0 * (convWeightedStep g v).getD (12 - s) 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs12 : s ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [hstep v (12 - s) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

private lemma dot13_unit (v : List ℕ) :
    ∑ s ∈ Finset.range 13, ([1] : List ℕ).getD s 0 * v.getD (12 - s) 0 = v.getD 12 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; cases b with
    | zero => exact absurd rfl hb
    | succ b => simp
  · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h

private theorem fnaTabVal_dot_spec : ∀ a0 a1 a2 a3 a4 : Fin 5,
    a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
    dot13 (p3Lit a0.val a1.val a2.val) (p2Lit a3.val a4.val) * 1000000000 ≤
      fnaTabVal a0.val a1.val a2.val a3.val a4.val * (rankCount * 100000 ^ 5) := by
  decide +kernel

private theorem p3Lit_rev_eq : ∀ a b c : Fin 5, a ≤ b → b ≤ c →
    convWeightedStep (pUp c) (p2Lit a.val b.val) = p3Lit a.val b.val c.val := by
  decide +kernel

private theorem p2Lit_rev_eq : ∀ a b : Fin 5, a ≤ b →
    convWeightedStep (pUp b) (p1Lit a.val) = p2Lit a.val b.val := by
  decide +kernel

theorem fnaTabVal_spec (a0 a1 a2 a3 a4 : Fin 5)
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) :
    (wordProdDP 5 (fun u => pUp (![a0, a1, a2, a3, a4] u))).getD 12 0 * 1000000000 ≤
      fnaTabVal a0.val a1.val a2.val a3.val a4.val * (rankCount * 100000 ^ 5) := by
  have hdp : (wordProdDP 5 (fun u => pUp (![a0, a1, a2, a3, a4] u))).getD 12 0 =
      dot13 (p3Lit a0.val a1.val a2.val) (p2Lit a3.val a4.val) := by
    have h3rev : convWeightedStep (pUp a2) (convWeightedStep (pUp a1) (convWeightedStep (pUp a0) [1])) =
        p3Lit a0.val a1.val a2.val := by
      rw [p1Lit_eq a0, p2Lit_rev_eq a0 a1 h01, p3Lit_rev_eq a0 a1 a2 h01 h12]
    rw [dot13_eq_sum, ← h3rev, ← wordProdDP_2_eq a3 a4 h34]
    rw [dot13_conv_comm, dot13_conv_comm, dot13_conv_comm, dot13_unit]
    rfl
  rw [hdp]
  exact fnaTabVal_dot_spec a0 a1 a2 a3 a4 h01 h12 h23 h34

/-- Encode `(mc u, cnts u)` into `Fin 5`: `0` = cut (or `cnts u ≥ 5`), `1..4` = exact count.
    Requires `mc u = true ∨ 0 < cnts u`. -/
def capCoord (mc : Bool) (c : ℕ) : Fin 5 :=
  if h : mc = true ∨ 5 ≤ c then 0 else ⟨c, by omega⟩

/-- Lookup `FnaTab` (scaled by `10^9`) for arbitrary `(mc, cnts)`. Returns `0` if any non-cut
    coordinate has count `0`. -/
def fnaLookup (mc : Fin 5 → Bool) (cnts : Fin 5 → ℕ) : ℕ :=
  if ∃ u : Fin 5, mc u = false ∧ cnts u = 0 then 0
  else
    let s := sort5 (fun u => capCoord (mc u) (cnts u))
    fnaTabVal (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val

theorem Fna_le_fnaLookup (mc : Fin 5 → Bool) (cnts : Fin 5 → ℕ) :
    Fna mc cnts ≤ (fnaLookup mc cnts : ℚ) / 1000000000 := by
  unfold fnaLookup
  split_ifs with hzero
  · obtain ⟨u₀, hm₀, hc₀⟩ := hzero
    have hf0 : Fna mc cnts = 0 := by
      unfold Fna
      have hsum0 : ∑ w : Fin rankCount, ∏ u : Fin 5,
          (if mc u then (1 : ℚ) else naCoordProb (wordVec w u) (cnts u)) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hm₀, hc₀, naCoordProb_zero])
      rw [hsum0, zero_div]
    rw [hf0]; norm_num
  · push Not at hzero
    let f : Fin 5 → Fin 5 := fun u => capCoord (mc u) (cnts u)
    have hstep1 : Fna mc cnts ≤ Fna (fun u => decide ((f u).val = 0)) (fun u => (f u).val) := by
      unfold Fna
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
      refine Finset.prod_le_prod (fun u _ => by
        cases mc u
        · exact naCoordProb_nonneg _ _
        · norm_num) (fun u _ => ?_)
      have hfu : f u = capCoord (mc u) (cnts u) := rfl
      cases hm : mc u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : 5 ≤ cnts u
        · have hf0 : (f u).val = 0 := by simp [f, capCoord, hm, h5]
          simp only [hf0, decide_true, ↓reduceIte]
          exact naCoordProb_le_one _ _
        · have hne0 : cnts u ≠ 0 := hzero u hm
          have hfv : (f u).val = cnts u := by simp [f, capCoord, hm, h5]
          simp only [hfv, decide_eq_true_eq, if_neg hne0]
          exact le_rfl
      · have hf0 : (f u).val = 0 := by simp [f, capCoord, hm]
        simp [hf0]
    obtain ⟨σ, hσ⟩ := sort5_perm f
    have hperm : Fna (fun u => decide ((f u).val = 0)) (fun u => (f u).val) =
        Fna (fun u => decide ((sort5 f u).val = 0)) (fun u => (sort5 f u).val) := by
      have := Fna_perm (fun u => decide ((f u).val = 0)) (fun u => (f u).val) σ
      rw [← this]
      congr 1 <;> funext u <;> simp [hσ]
    have hbound : Fna (fun u => decide ((sort5 f u).val = 0)) (fun u => (sort5 f u).val) ≤
        ((wordProdDP 5 (fun u => pUp (sort5 f u))).getD 12 0 : ℚ) /
          ((rankCount : ℚ) * (100000 : ℚ) ^ 5) := by
      unfold Fna
      have hsum : (∑ w : Fin rankCount, ∏ u : Fin 5,
          if decide ((sort5 f u).val = 0) then (1 : ℚ)
          else naCoordProb (wordVec w u) (sort5 f u).val) ≤
          ((wordProdDP 5 (fun u => pUp (sort5 f u))).getD 12 0 : ℚ) / (100000 : ℚ) ^ 5 := by
        rw [← sum_rankCount_prod_eq_DP, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [Nat.cast_prod, show (100000 : ℚ) ^ 5 = ∏ _u : Fin 5, (100000 : ℚ) by simp,
          ← Finset.prod_div_distrib]
        refine Finset.prod_le_prod (fun u _ => by
          split_ifs
          · norm_num
          · exact naCoordProb_nonneg _ _) (fun u _ => ?_)
        simpa only [decide_eq_true_eq] using pUp_spec (sort5 f u) (wordVec w u)
      calc _ ≤ (((wordProdDP 5 (fun u => pUp (sort5 f u))).getD 12 0 : ℚ) / (100000 : ℚ) ^ 5) /
              (rankCount : ℚ) := div_le_div_of_nonneg_right hsum (by positivity)
        _ = _ := by rw [div_div, mul_comm]
    have hs := sort5_sorted f
    have hspec := fnaTabVal_spec (sort5 f 0) (sort5 f 1) (sort5 f 2) (sort5 f 3) (sort5 f 4)
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    have hvec : (fun u => pUp (![sort5 f 0, sort5 f 1, sort5 f 2, sort5 f 3, sort5 f 4] u)) =
        (fun u => pUp (sort5 f u)) := by
      funext u; fin_cases u <;> rfl
    rw [hvec] at hspec
    have hq : ((wordProdDP 5 (fun u => pUp (sort5 f u))).getD 12 0 : ℚ) /
        ((rankCount : ℚ) * (100000 : ℚ) ^ 5) ≤
        (fnaTabVal (sort5 f 0).val (sort5 f 1).val (sort5 f 2).val (sort5 f 3).val (sort5 f 4).val : ℚ) /
          1000000000 := by
      rw [div_le_div_iff₀ (by norm_num [rankCount]) (by norm_num)]
      exact_mod_cast hspec
    exact (hstep1.trans (hperm ▸ hbound)).trans hq

theorem cdf5_avgK_le_fnaLookup (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k)) :
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) ≤
      (fnaLookup mc (fun u => (D u).card) : ℚ) / 1000000000 :=
  (cdf5_avgK_le_Fna k mc D).trans (Fna_le_fnaLookup mc (fun u => (D u).card))

/-! ### 2b. Exact `E0`, `E1` (6 values), and `E2` (34 values) via 2D/3D `wordSet` DP -/

/-- Exact 2D DP on `(st, sw) ∈ [0..12]^2` counting pairs `(t, w) ∈ wordSet m st × wordSet m sw`
    with `∀ i, t i ≤ w i`. -/
def convPairLeStep (prev : List (List ℕ)) : List (List ℕ) :=
  (List.range 13).map fun st =>
    (List.range 13).map fun sw =>
      (List.finRange 7).foldl (fun acc (a : Fin 7) =>
        acc + if a.val ≤ st then
          (List.finRange 7).foldl (fun acc2 (b : Fin 7) =>
            acc2 + if a.val ≤ b.val ∧ b.val ≤ sw then
              (prev.getD (st - a.val) []).getD (sw - b.val) 0
            else 0) 0
        else 0) 0

def wordPairDP : ℕ → List (List ℕ)
  | 0 => [[1]]
  | m + 1 => convPairLeStep (wordPairDP m)

def pairLeCnt (m st sw : ℕ) : ℕ :=
  ((wordPairDP m).getD st []).getD sw 0

theorem pairLeCnt_spec (m st sw : ℕ) (hst : st ≤ 12) (hsw : sw ≤ 12) :
    pairLeCnt m st sw =
      ∑ t ∈ wordSet m st, ∑ w ∈ wordSet m sw,
        if ∀ i : Fin m, t i ≤ w i then 1 else 0 := by
  induction m generalizing st sw with
  | zero =>
    unfold pairLeCnt wordPairDP
    cases st with
    | zero =>
      cases sw with
      | zero =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        have h0 : wordSet 0 0 = {Fin.elim0} := by
          ext v; simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Finset.univ_eq_empty, Finset.sum_empty, true_iff]
          exact funext fun i => Fin.elim0 i
        rw [h0]; simp
      | succ sw =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
        have hemp : wordSet 0 (sw + 1) = ∅ := by ext v; simp [wordSet]
        rw [hemp]; simp
    | succ st =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_none]
      have hemp : wordSet 0 (st + 1) = ∅ := by ext v; simp [wordSet]
      rw [hemp]; simp
  | succ m ih =>
    unfold pairLeCnt wordPairDP convPairLeStep
    have hst' : st < 13 := by omega
    have hsw' : sw < 13 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hst',
      List.getElem?_range hsw', Option.map_some, Option.getD_some]
    rw [foldl_finRange7_add, zero_add]
    rw [sum_wordSet_succ m st]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [foldl_finRange7_add, zero_add]
      have hinner : ∑ u ∈ wordSet m (st - a.val),
          ∑ w ∈ wordSet (m + 1) sw,
            (if ∀ i : Fin (m + 1), (Fin.cons a u : Fin (m + 1) → Fin 7) i ≤ w i then 1 else 0) =
          ∑ b : Fin 7, if b.val ≤ sw then
            ∑ u ∈ wordSet m (st - a.val), ∑ v ∈ wordSet m (sw - b.val),
              (if ∀ i : Fin (m + 1), (Fin.cons a u : Fin (m + 1) → Fin 7) i ≤
                (Fin.cons b v : Fin (m + 1) → Fin 7) i then 1 else 0)
          else 0 := by
        simp_rw [sum_wordSet_succ m sw]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
      rw [hinner]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b.val ≤ sw
      · rw [if_pos hb]
        by_cases hab : a.val ≤ b.val
        · rw [if_pos ⟨hab, hb⟩]
          change pairLeCnt m (st - a.val) (sw - b.val) = _
          rw [ih (st - a.val) (sw - b.val) (by omega) (by omega)]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          congr 1; apply propext
          constructor
          · intro h i
            cases i using Fin.cases with
            | zero => exact hab
            | succ j => exact h j
          · intro h j; exact h j.succ
        · rw [if_neg (fun h => hab h.1)]
          symm
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          rw [if_neg]; intro h; exact hab (h 0)
      · rw [if_neg hb, if_neg (fun h => hb h.2)]
    · rfl

-- STAGE2_DP_LITS_PLACEHOLDER

private theorem wordPairDP_1_eq : wordPairDP 1 = wpLit1 := by decide +kernel
private theorem wordPairDP_2_eq : wordPairDP 2 = wpLit2 := by
  change convPairLeStep (wordPairDP 1) = wpLit2; rw [wordPairDP_1_eq]; decide +kernel
private theorem wordPairDP_3_eq : wordPairDP 3 = wpLit3 := by
  change convPairLeStep (wordPairDP 2) = wpLit3; rw [wordPairDP_2_eq]; decide +kernel
private theorem wordPairDP_4_eq : wordPairDP 4 = wpLit4 := by
  change convPairLeStep (wordPairDP 3) = wpLit4; rw [wordPairDP_3_eq]; decide +kernel
private theorem wordPairDP_5_eq : wordPairDP 5 = wpLit5 := by
  change convPairLeStep (wordPairDP 4) = wpLit5; rw [wordPairDP_4_eq]; decide +kernel

/-- Exact 1-donor word count DP for `c` non-cut coordinates (`c ≤ 5`). -/
def e1DPCore (P : List (List ℕ)) (W : List ℕ) : ℕ :=
  (List.range 13).foldl (fun acc st =>
    let row := P.getD st []
    let wt := W.getD (12 - st) 0
    acc + (List.range 13).foldl (fun acc2 sw =>
      acc2 + row.getD sw 0 * wt * W.getD (12 - sw) 0) 0) 0

def e1DP (c : ℕ) : ℕ := e1DPCore (wordPairDP c) (wordCntRow (5 - c))

def e1NumVal : ℕ → ℕ
  | 0 => 1416100
  | 1 => 818593
  | 2 => 416553
  | 3 => 170907
  | 4 => 44319
  | 5 => 1190
  | _ => 0

theorem e1NumVal_spec : ∀ c : Fin 6, e1DP c.val = e1NumVal c.val := by
  intro c
  fin_cases c
  · decide +kernel
  · unfold e1DP; rw [wordPairDP_1_eq]; decide +kernel
  · unfold e1DP; rw [wordPairDP_2_eq]; decide +kernel
  · unfold e1DP; rw [wordPairDP_3_eq]; decide +kernel
  · unfold e1DP; rw [wordPairDP_4_eq]; decide +kernel
  · unfold e1DP; rw [wordPairDP_5_eq]; decide +kernel

private lemma fin_sum_split (m k : ℕ) (hk : k ≤ m) (v : Fin m → ℕ) :
    (∑ i : Fin m, v i) =
      (∑ i : Fin k, v ⟨i.val, by omega⟩) +
      (∑ j : Fin (m - k), v ⟨k + j.val, by omega⟩) := by
  let f1 : Fin k → Fin m := fun i => ⟨i.val, by omega⟩
  let f2 : Fin (m - k) → Fin m := fun j => ⟨k + j.val, by omega⟩
  have hinj1 : Function.Injective f1 := fun a b h => Fin.ext (congrArg (fun x : Fin m => x.val) h)
  have hinj2 : Function.Injective f2 := fun a b h => Fin.ext (by
    have := congrArg (fun x : Fin m => x.val) h; dsimp [f2] at this; omega)
  have heq : (Finset.univ : Finset (Fin m)) = Finset.univ.image f1 ∪ Finset.univ.image f2 := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff]
    by_cases hi : i.val < k
    · left; exact ⟨⟨i.val, hi⟩, trivial, Fin.ext rfl⟩
    · right; exact ⟨⟨i.val - k, by omega⟩, trivial, Fin.ext (by dsimp [f2]; omega)⟩
  have hdisj : Disjoint (Finset.univ.image f1) (Finset.univ.image f2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hx2
    have := congrArg (fun x : Fin m => x.val) hab; dsimp [f1, f2] at this; omega
  conv_lhs => rw [heq, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun a _ b _ h => hinj1 h),
      Finset.sum_image (fun a _ b _ h => hinj2 h)]

/-- Generalized split of `wordSet m s` (`k ≤ m`) into prefix `k` and suffix `m - k`. -/
theorem sum_wordSet_split_gen (m k : ℕ) (hk : k ≤ m) (s : ℕ) (f : (Fin m → Fin 7) → ℕ) :
    ∑ v ∈ wordSet m s, f v =
      ∑ s1 ∈ Finset.range (s + 1),
        ∑ u ∈ wordSet k s1, ∑ w ∈ wordSet (m - k) (s - s1),
          f (fun i => if hi : i.val < k then u ⟨i.val, hi⟩ else w ⟨i.val - k, by omega⟩) := by
  let lhs := wordSet m s
  have hpart : ∑ v ∈ lhs, f v =
      ∑ s1 ∈ Finset.range (s + 1),
        ∑ v ∈ lhs.filter (fun v => (∑ i : Fin k, (v ⟨i.val, by omega⟩).val) = s1), f v := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hv
        have hsum := (Finset.mem_filter.mp hv).2
        have hle : ∑ i : Fin k, (v ⟨i.val, by omega⟩).val ≤ s := by
          have hs := fin_sum_split m k hk (fun i => (v i).val)
          omega
        exact ⟨_, by omega, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun s1 hs1 => ?_
  have hs1le : s1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs1)
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun v _ => (fun i : Fin k => v ⟨i.val, by omega⟩, fun j : Fin (m - k) => v ⟨k + j.val, by omega⟩))
    ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv5, hsc⟩ := Finset.mem_filter.mp hv
    have htot := (Finset.mem_filter.mp hv5).2
    have hs := fin_sum_split m k hk (fun i => (v i).val)
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  · intro v₁ _ v₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext i
    by_cases hi : i.val < k
    · exact congrFun h1 ⟨i.val, hi⟩
    · have := congrFun h2 ⟨i.val - k, by omega⟩
      have hidx : (⟨k + (i.val - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simpa only [hidx] using this
  · rintro ⟨u, w⟩ huw
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp huw
    have hus := (Finset.mem_filter.mp hu).2
    have hws := (Finset.mem_filter.mp hw).2
    let v : Fin m → Fin 7 := fun i =>
      if hi : i.val < k then u ⟨i.val, hi⟩ else w ⟨i.val - k, by omega⟩
    have hv1 : ∑ i : Fin k, (v ⟨i.val, by omega⟩).val = s1 := by
      have hcongr : ∀ i : Fin k, (v ⟨i.val, by omega⟩).val = (u i).val := by
        intro i; simp only [v, dif_pos i.isLt]
      simp_rw [hcongr]; exact hus
    have hv2 : ∑ j : Fin (m - k), (v ⟨k + j.val, by omega⟩).val = s - s1 := by
      have hcongr : ∀ j : Fin (m - k), (v ⟨k + j.val, by omega⟩).val = (w j).val := by
        intro j; simp only [v, show ¬(k + j.val < k) by omega, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      simp_rw [hcongr]; exact hws
    have htot : (∑ i : Fin m, (v i).val) = s := by
      have hs := fin_sum_split m k hk (fun i => (v i).val)
      omega
    have hmem1 : v ∈ wordSet m s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htot⟩
    have hmem2 : v ∈ lhs.filter (fun v => (∑ i : Fin k, (v ⟨i.val, by omega⟩).val) = s1) :=
      Finset.mem_filter.mpr ⟨hmem1, hv1⟩
    refine ⟨v, hmem2, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · simp [v, i.isLt]
    · simp only [v, show ¬(k + i.val < k) by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  · intro v _
    congr 1; funext i
    split_ifs with hi
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)

/-- Split `wordSet 5 12` into prefix `c` and suffix `5 - c` coordinates. -/
theorem sum_wordSet_split (c : ℕ) (hc : c ≤ 5) (f : (Fin 5 → Fin 7) → ℕ) :
    ∑ v ∈ wordSet 5 12, f v =
      ∑ s ∈ Finset.range 13,
        ∑ u ∈ wordSet c s, ∑ w ∈ wordSet (5 - c) (12 - s),
          f (fun i => if hi : i.val < c then u ⟨i.val, hi⟩ else w ⟨i.val - c, by omega⟩) :=
  sum_wordSet_split_gen 5 c hc 12 f

private lemma foldl_range_add (n : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) init =
      init + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]
    simp; omega

theorem sum_e1_canonical (c : ℕ) (hc : c ≤ 5) :
    (∑ t ∈ wordSet 5 12, ∑ w ∈ wordSet 5 12,
      if ∀ i : Fin 5, i.val < c → t i ≤ w i then 1 else 0) = e1NumVal c := by
  have hdp : e1DP c = e1NumVal c := e1NumVal_spec ⟨c, by omega⟩
  rw [← hdp]
  unfold e1DP e1DPCore
  rw [foldl_range_add, zero_add]
  simp_rw [foldl_range_add, zero_add]
  rw [sum_wordSet_split c hc]
  refine Finset.sum_congr rfl fun st hst => ?_
  have hst12 : st ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hst)
  have hswap : (∑ u ∈ wordSet c st, ∑ u2 ∈ wordSet (5 - c) (12 - st),
      ∑ w ∈ wordSet 5 12,
        if ∀ i : Fin 5, i.val < c →
          (if hi : i.val < c then u ⟨i.val, hi⟩ else u2 ⟨i.val - c, by omega⟩) ≤ w i
        then 1 else 0) =
      ∑ sw ∈ Finset.range 13,
        (∑ u ∈ wordSet c st, ∑ w1 ∈ wordSet c sw, if ∀ i : Fin c, u i ≤ w1 i then 1 else 0) *
          (wordSet (5 - c) (12 - st)).card * (wordSet (5 - c) (12 - sw)).card := by
    have hsplitW : ∀ u ∈ wordSet c st, ∀ u2 ∈ wordSet (5 - c) (12 - st),
        (∑ w ∈ wordSet 5 12,
          if ∀ i : Fin 5, i.val < c →
            (if hi : i.val < c then u ⟨i.val, hi⟩ else u2 ⟨i.val - c, by omega⟩) ≤ w i
          then 1 else 0) =
        ∑ sw ∈ Finset.range 13,
          (∑ w1 ∈ wordSet c sw, if ∀ i : Fin c, u i ≤ w1 i then 1 else 0) *
            (wordSet (5 - c) (12 - sw)).card := by
      intro u _ u2 _
      rw [sum_wordSet_split c hc (fun w =>
        if ∀ i : Fin 5, i.val < c →
          (if hi : i.val < c then u ⟨i.val, hi⟩ else u2 ⟨i.val - c, by omega⟩) ≤ w i
        then 1 else 0)]
      refine Finset.sum_congr rfl fun sw _ => ?_
      have hconst : ∀ w1 ∈ wordSet c sw,
          (∑ w2 ∈ wordSet (5 - c) (12 - sw),
            if ∀ i : Fin 5, i.val < c →
              (if hi : i.val < c then u ⟨i.val, hi⟩ else u2 ⟨i.val - c, by omega⟩) ≤
              (if hi : i.val < c then w1 ⟨i.val, hi⟩ else w2 ⟨i.val - c, by omega⟩)
            then 1 else 0) =
          (if ∀ i : Fin c, u i ≤ w1 i then 1 else 0) * (wordSet (5 - c) (12 - sw)).card := by
        intro w1 _
        have heq : ∀ w2 ∈ wordSet (5 - c) (12 - sw),
            (if ∀ i : Fin 5, i.val < c →
              (if hi : i.val < c then u ⟨i.val, hi⟩ else u2 ⟨i.val - c, by omega⟩) ≤
              (if hi : i.val < c then w1 ⟨i.val, hi⟩ else w2 ⟨i.val - c, by omega⟩)
            then 1 else 0) = (if ∀ i : Fin c, u i ≤ w1 i then 1 else 0) := by
          intro w2 _
          congr 1; apply propext
          constructor
          · intro h i; simpa only [dif_pos i.isLt] using h ⟨i.val, by omega⟩ i.isLt
          · intro h i hi; simpa only [dif_pos hi] using h ⟨i.val, hi⟩
        rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun u2 hu2 => hsplitW u hu u2 hu2]
    trans (∑ u ∈ wordSet c st, ∑ sw ∈ Finset.range 13,
        (∑ w1 ∈ wordSet c sw, if ∀ i : Fin c, u i ≤ w1 i then 1 else 0) *
          (wordSet (5 - c) (12 - sw)).card * (wordSet (5 - c) (12 - st)).card)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_const, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sw _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sw _ => ?_
      simp_rw [← Finset.sum_mul]
      ring
  rw [hswap]
  refine Finset.sum_congr rfl fun sw hsw => ?_
  have hsw12 : sw ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsw)
  change _ = pairLeCnt c st sw * wordCnt (5 - c) (12 - st) * wordCnt (5 - c) (12 - sw)
  rw [pairLeCnt_spec c st sw hst12 hsw12, card_wordSet (5 - c) (12 - st),
      card_wordSet (5 - c) (12 - sw)]

/-- Exact `E1` theorem: when 1 donor `d₀` covers every non-cut coordinate `mc u = false`
    (and no other donor is needed), the exact `cdf5` expectation equals `e1NumVal c / 1190^2`! -/
theorem cdf5_avgK_eq_E1 (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k)) (d₀ : Fin k)
    (hD : ∀ u : Fin 5, mc u = false → D u = {d₀}) :
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) =
      (e1NumVal (Finset.univ.filter (fun u : Fin 5 => mc u = false)).card : ℚ) /
        ((rankCount : ℚ) ^ 2) := by
  let S : Finset (Fin 5) := Finset.univ.filter (fun u => mc u = false)
  let c := S.card
  have hc : c ≤ 5 := S.card_le_univ
  -- Build a permutation `σ : Equiv.Perm (Fin 5)` sending `{i | i.val < c}` onto `S`
  have hexσ : ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, mc (σ i) = false ↔ i.val < c := by
    have hcard : (Finset.univ.filter (fun i : Fin 5 => i.val < c)).card = S.card := by
      have h1 : Finset.univ.filter (fun i : Fin 5 => i.val < c) =
          (Finset.univ : Finset (Fin c)).image (fun j : Fin c => (⟨j.val, by omega⟩ : Fin 5)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      have hinj : Function.Injective (fun j : Fin c => (⟨j.val, by omega⟩ : Fin 5)) :=
        fun a b h => Fin.ext (congrArg (fun x : Fin 5 => x.val) h)
      rw [h1, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hcompl : (Finset.univ.filter (fun i : Fin 5 => i.val < c))ᶜ.card = Sᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hcard]
    let e1 : {i : Fin 5 // i.val < c} ≃ {u : Fin 5 // u ∈ S} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hcard])
    let e2 : {i : Fin 5 // ¬ i.val < c} ≃ {u : Fin 5 // u ∉ S} :=
      Fintype.equivOfCardEq (by
        have ha : Fintype.card {i : Fin 5 // ¬ i.val < c} =
            (Finset.univ.filter (fun i : Fin 5 => i.val < c))ᶜ.card := by
          rw [Fintype.card_subtype, Finset.compl_filter]
        have hb : Fintype.card {u : Fin 5 // u ∉ S} = Sᶜ.card := by
          rw [Fintype.card_subtype, Finset.compl_eq_univ_sdiff]
          congr 1; ext u; simp
        rw [ha, hb, hcompl])
    let σ : Equiv.Perm (Fin 5) :=
      (Equiv.sumCompl (fun i : Fin 5 => i.val < c)).symm.trans
        ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun u : Fin 5 => u ∈ S)))
    refine ⟨σ, fun i => ?_⟩
    by_cases hi : i.val < c
    · simp only [hi, iff_true]
      have hpos : (Equiv.sumCompl (fun i : Fin 5 => i.val < c)).symm i = Sum.inl ⟨i, hi⟩ :=
        Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin 5 => i.val < c) hi
      have hstep : σ i = (e1 ⟨i, hi⟩).val := by
        change (Equiv.sumCompl (fun u : Fin 5 => u ∈ S))
          ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (fun i : Fin 5 => i.val < c)).symm i)) = _
        rw [hpos]; rfl
      rw [hstep] at *
      exact (Finset.mem_filter.mp (e1 ⟨i, hi⟩).property).2
    · simp only [hi, iff_false]
      have hneg : (Equiv.sumCompl (fun i : Fin 5 => i.val < c)).symm i = Sum.inr ⟨i, hi⟩ :=
        Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin 5 => i.val < c) hi
      have hstep : σ i = (e2 ⟨i, hi⟩).val := by
        change (Equiv.sumCompl (fun u : Fin 5 => u ∈ S))
          ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (fun i : Fin 5 => i.val < c)).symm i)) = _
        rw [hneg]; rfl
      intro hfalse
      have hmem : σ i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse⟩
      rw [hstep] at hmem
      exact (e2 ⟨i, hi⟩).property hmem
  obtain ⟨σ, hσ⟩ := hexσ
  -- First reduce `avgK k` to `avgRank` over the single donor `d₀`
  have hsingle : ∀ X : Fin k → Fin 5 → Fin 7,
      (cdf5 (blockHeight mc D X) : ℚ) =
      (∑ w : Fin rankCount,
        if ∀ u : Fin 5, mc u = false → wordVec w u ≤ X d₀ u then (1 : ℚ) else 0) := by
    intro X
    unfold cdf5
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hiff : below (blockHeight mc D X) w ↔ ∀ u : Fin 5, mc u = false → wordVec w u ≤ X d₀ u := by
      unfold below blockHeight wordVec
      refine forall_congr' fun u => ?_
      cases hm : mc u
      · simp only [Bool.false_eq_true, ↓reduceIte, true_imp_iff, hD u hm, Finset.sup_singleton]
        exact Nat.lt_succ_iff
      · simp only [↓reduceIte, Bool.true_eq_false, false_imp_iff, iff_true]
        exact ((Route.unrank w).getD u.val 0).isLt
    by_cases hb : below (blockHeight mc D X) w
    · rw [if_pos hb, if_pos (hiff.mp hb), Nat.cast_one]
    · rw [if_neg hb, if_neg (mt hiff.mpr hb), Nat.cast_zero]
  simp_rw [hsingle]
  -- Marginalize all `k - 1` unused coordinates out of `avgK k`
  have hmarg : avgK k (fun X =>
      (∑ w : Fin rankCount,
        if ∀ u : Fin 5, mc u = false → wordVec w u ≤ X d₀ u then (1 : ℚ) else 0) / (rankCount : ℚ)) =
      (∑ t : Fin rankCount, ∑ w : Fin rankCount,
        if ∀ u : Fin 5, mc u = false → wordVec w u ≤ wordVec t u then (1 : ℚ) else 0) /
        ((rankCount : ℚ) ^ 2) := by
    unfold avgK
    simp_rw [← Finset.sum_div]
    rw [div_div]
    -- Split `Fin k → Fin rankCount` into `d₀` and `{j // j ≠ d₀}`
    let e : (Fin k → Fin rankCount) ≃ Fin rankCount × ({j : Fin k // j ≠ d₀} → Fin rankCount) :=
      { toFun := fun f => (f d₀, fun j => f j.val)
        invFun := fun p j => if h : j = d₀ then p.1 else p.2 ⟨j, h⟩
        left_inv := fun f => by funext j; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
        right_inv := fun ⟨a, g⟩ => by
          refine Prod.ext (by simp) ?_
          funext ⟨j, hj⟩; simp [hj] }
    rw [Fintype.sum_equiv e _ (fun p =>
        ∑ w : Fin rankCount,
          if ∀ u : Fin 5, mc u = false → wordVec w u ≤ wordVec p.1 u then (1 : ℚ) else 0)
        (fun f => by simp [e])]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin rankCount,
        (∑ _y : {j : Fin k // j ≠ d₀} → Fin rankCount,
          ∑ w : Fin rankCount,
            if ∀ u : Fin 5, mc u = false → wordVec w u ≤ wordVec x u then (1 : ℚ) else 0) =
        ((rankCount : ℚ) ^ (k - 1)) *
          (∑ w : Fin rankCount,
            if ∀ u : Fin 5, mc u = false → wordVec w u ≤ wordVec x u then (1 : ℚ) else 0) := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hcard_ne : Fintype.card {j : Fin k // j ≠ d₀} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have h1 : Fintype.card {j : Fin k // j = d₀} = 1 := Fintype.card_unique
        omega
      rw [hcard_ne, nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hinner, ← Finset.mul_sum]
    have hk1 : 1 ≤ k := by have := d₀.isLt; omega
    have hpow : (rankCount : ℚ) ^ k = (rankCount : ℚ) ^ (k - 1) * (rankCount : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [hpow, show (rankCount : ℚ) * ((rankCount : ℚ) ^ (k - 1) * (rankCount : ℚ)) =
        (rankCount : ℚ) ^ (k - 1) * (rankCount : ℚ) ^ 2 by ring,
        mul_div_mul_left _ _ (pow_ne_zero _ rankCount_rat_ne_zero)]
  rw [hmarg]
  congr 1
  -- Apply `wordVec` bijection and permutation `σ` to reduce to `sum_e1_canonical`
  have hnat : (∑ t : Fin rankCount, ∑ w : Fin rankCount,
      if ∀ u : Fin 5, mc u = false → wordVec w u ≤ wordVec t u then (1 : ℚ) else 0) =
      ((∑ t ∈ wordSet 5 12, ∑ w ∈ wordSet 5 12,
        if ∀ i : Fin 5, i.val < c → t i ≤ w i then 1 else 0 : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_sum]
    rw [Finset.sum_comm]
    -- Re-index both `w` and `t` to `wordSet 5 12`, then apply `σ⁻¹`
    have h1 := sum_rankCount_eq_wordSet (fun vw =>
      ∑ t : Fin rankCount, if ∀ u : Fin 5, mc u = false → vw u ≤ wordVec t u then (1 : ℚ) else 0)
    rw [h1]
    have h2 : ∀ vw ∈ wordSet 5 12,
        (∑ t : Fin rankCount, if ∀ u : Fin 5, mc u = false → vw u ≤ wordVec t u then (1 : ℚ) else 0) =
        ∑ vt ∈ wordSet 5 12, if ∀ u : Fin 5, mc u = false → vw u ≤ vt u then (1 : ℚ) else 0 :=
      fun vw _ => sum_rankCount_eq_wordSet (fun vt =>
        if ∀ u : Fin 5, mc u = false → vw u ≤ vt u then (1 : ℚ) else 0)
    rw [Finset.sum_congr rfl h2]
    rw [← sum_wordSet_perm σ⁻¹]
    refine Finset.sum_congr rfl fun vw _ => ?_
    rw [← sum_wordSet_perm σ⁻¹]
    refine Finset.sum_congr rfl fun vt _ => ?_
    have hiff : (∀ u : Fin 5, mc u = false → vw (σ⁻¹ u) ≤ vt (σ⁻¹ u)) ↔
        ∀ i : Fin 5, i.val < c → vw i ≤ vt i := by
      constructor
      · intro h i hi
        have h' := h (σ i) ((hσ i).mpr hi)
        change vw (σ.symm (σ i)) ≤ vt (σ.symm (σ i)) at h'
        rw [Equiv.symm_apply_apply] at h'
        exact h'
      · intro h u hu
        have hu' : mc (σ (σ.symm u)) = false := by rw [Equiv.apply_symm_apply]; exact hu
        have hlt : (σ.symm u).val < c := (hσ (σ.symm u)).mp hu'
        exact h (σ.symm u) hlt
    dsimp only [Function.comp_apply]
    by_cases hp : ∀ i : Fin 5, i.val < c → vw i ≤ vt i
    · rw [if_pos (hiff.mpr hp), if_pos hp, Nat.cast_one]
    · rw [if_neg (mt hiff.mp hp), if_neg hp, Nat.cast_zero]
  rw [hnat, sum_e1_canonical c hc]



private def indLt (k : ℕ) (a : Fin 7) : ℕ := if a.val < k then 1 else 0

private def u1Lit : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  | 7 => [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  | _ => []

private def u2Lit : ℕ → ℕ → List ℕ
  | 0, 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 2 => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 3 => [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 4 => [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 5 => [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 6 => [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  | 1, 7 => [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  | 2, 2 => [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2, 3 => [1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2, 4 => [1, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2, 5 => [1, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0]
  | 2, 6 => [1, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0]
  | 2, 7 => [1, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0]
  | 3, 3 => [1, 2, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3, 4 => [1, 2, 3, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0]
  | 3, 5 => [1, 2, 3, 3, 3, 2, 1, 0, 0, 0, 0, 0, 0]
  | 3, 6 => [1, 2, 3, 3, 3, 3, 2, 1, 0, 0, 0, 0, 0]
  | 3, 7 => [1, 2, 3, 3, 3, 3, 3, 2, 1, 0, 0, 0, 0]
  | 4, 4 => [1, 2, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0]
  | 4, 5 => [1, 2, 3, 4, 4, 3, 2, 1, 0, 0, 0, 0, 0]
  | 4, 6 => [1, 2, 3, 4, 4, 4, 3, 2, 1, 0, 0, 0, 0]
  | 4, 7 => [1, 2, 3, 4, 4, 4, 4, 3, 2, 1, 0, 0, 0]
  | 5, 5 => [1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 0, 0, 0]
  | 5, 6 => [1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0, 0, 0]
  | 5, 7 => [1, 2, 3, 4, 5, 5, 5, 4, 3, 2, 1, 0, 0]
  | 6, 6 => [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1, 0, 0]
  | 6, 7 => [1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0]
  | 7, 7 => [1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1]
  | _, _ => []

private def u3Lit : ℕ → ℕ → ℕ → List ℕ
  | 0, 0, 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 0, 1 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 0, 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 0, 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 0, 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 0, 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 0, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 0, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 1 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2, 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2, 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2, 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2, 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 3, 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 3, 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 3, 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 3, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 3, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 4, 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 4, 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 4, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 4, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 5, 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 5, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 5, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 6, 6 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 6, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 7, 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1, 1 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1, 2 => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1, 3 => [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1, 4 => [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1, 5 => [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1, 6 => [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1, 7 => [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  | 1, 2, 2 => [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 2, 3 => [1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 2, 4 => [1, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 2, 5 => [1, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0]
  | 1, 2, 6 => [1, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0]
  | 1, 2, 7 => [1, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0]
  | 1, 3, 3 => [1, 2, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 3, 4 => [1, 2, 3, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0]
  | 1, 3, 5 => [1, 2, 3, 3, 3, 2, 1, 0, 0, 0, 0, 0, 0]
  | 1, 3, 6 => [1, 2, 3, 3, 3, 3, 2, 1, 0, 0, 0, 0, 0]
  | 1, 3, 7 => [1, 2, 3, 3, 3, 3, 3, 2, 1, 0, 0, 0, 0]
  | 1, 4, 4 => [1, 2, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0]
  | 1, 4, 5 => [1, 2, 3, 4, 4, 3, 2, 1, 0, 0, 0, 0, 0]
  | 1, 4, 6 => [1, 2, 3, 4, 4, 4, 3, 2, 1, 0, 0, 0, 0]
  | 1, 4, 7 => [1, 2, 3, 4, 4, 4, 4, 3, 2, 1, 0, 0, 0]
  | 1, 5, 5 => [1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 0, 0, 0]
  | 1, 5, 6 => [1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0, 0, 0]
  | 1, 5, 7 => [1, 2, 3, 4, 5, 5, 5, 4, 3, 2, 1, 0, 0]
  | 1, 6, 6 => [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1, 0, 0]
  | 1, 6, 7 => [1, 2, 3, 4, 5, 6, 6, 5, 4, 3, 2, 1, 0]
  | 1, 7, 7 => [1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1]
  | 2, 2, 2 => [1, 3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2, 2, 3 => [1, 3, 4, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2, 2, 4 => [1, 3, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0, 0]
  | 2, 2, 5 => [1, 3, 4, 4, 4, 3, 1, 0, 0, 0, 0, 0, 0]
  | 2, 2, 6 => [1, 3, 4, 4, 4, 4, 3, 1, 0, 0, 0, 0, 0]
  | 2, 2, 7 => [1, 3, 4, 4, 4, 4, 4, 3, 1, 0, 0, 0, 0]
  | 2, 3, 3 => [1, 3, 5, 5, 3, 1, 0, 0, 0, 0, 0, 0, 0]
  | 2, 3, 4 => [1, 3, 5, 6, 5, 3, 1, 0, 0, 0, 0, 0, 0]
  | 2, 3, 5 => [1, 3, 5, 6, 6, 5, 3, 1, 0, 0, 0, 0, 0]
  | 2, 3, 6 => [1, 3, 5, 6, 6, 6, 5, 3, 1, 0, 0, 0, 0]
  | 2, 3, 7 => [1, 3, 5, 6, 6, 6, 6, 5, 3, 1, 0, 0, 0]
  | 2, 4, 4 => [1, 3, 5, 7, 7, 5, 3, 1, 0, 0, 0, 0, 0]
  | 2, 4, 5 => [1, 3, 5, 7, 8, 7, 5, 3, 1, 0, 0, 0, 0]
  | 2, 4, 6 => [1, 3, 5, 7, 8, 8, 7, 5, 3, 1, 0, 0, 0]
  | 2, 4, 7 => [1, 3, 5, 7, 8, 8, 8, 7, 5, 3, 1, 0, 0]
  | 2, 5, 5 => [1, 3, 5, 7, 9, 9, 7, 5, 3, 1, 0, 0, 0]
  | 2, 5, 6 => [1, 3, 5, 7, 9, 10, 9, 7, 5, 3, 1, 0, 0]
  | 2, 5, 7 => [1, 3, 5, 7, 9, 10, 10, 9, 7, 5, 3, 1, 0]
  | 2, 6, 6 => [1, 3, 5, 7, 9, 11, 11, 9, 7, 5, 3, 1, 0]
  | 2, 6, 7 => [1, 3, 5, 7, 9, 11, 12, 11, 9, 7, 5, 3, 1]
  | 2, 7, 7 => [1, 3, 5, 7, 9, 11, 13, 13, 11, 9, 7, 5, 3]
  | 3, 3, 3 => [1, 3, 6, 7, 6, 3, 1, 0, 0, 0, 0, 0, 0]
  | 3, 3, 4 => [1, 3, 6, 8, 8, 6, 3, 1, 0, 0, 0, 0, 0]
  | 3, 3, 5 => [1, 3, 6, 8, 9, 8, 6, 3, 1, 0, 0, 0, 0]
  | 3, 3, 6 => [1, 3, 6, 8, 9, 9, 8, 6, 3, 1, 0, 0, 0]
  | 3, 3, 7 => [1, 3, 6, 8, 9, 9, 9, 8, 6, 3, 1, 0, 0]
  | 3, 4, 4 => [1, 3, 6, 9, 10, 9, 6, 3, 1, 0, 0, 0, 0]
  | 3, 4, 5 => [1, 3, 6, 9, 11, 11, 9, 6, 3, 1, 0, 0, 0]
  | 3, 4, 6 => [1, 3, 6, 9, 11, 12, 11, 9, 6, 3, 1, 0, 0]
  | 3, 4, 7 => [1, 3, 6, 9, 11, 12, 12, 11, 9, 6, 3, 1, 0]
  | 3, 5, 5 => [1, 3, 6, 9, 12, 13, 12, 9, 6, 3, 1, 0, 0]
  | 3, 5, 6 => [1, 3, 6, 9, 12, 14, 14, 12, 9, 6, 3, 1, 0]
  | 3, 5, 7 => [1, 3, 6, 9, 12, 14, 15, 14, 12, 9, 6, 3, 1]
  | 3, 6, 6 => [1, 3, 6, 9, 12, 15, 16, 15, 12, 9, 6, 3, 1]
  | 3, 6, 7 => [1, 3, 6, 9, 12, 15, 17, 17, 15, 12, 9, 6, 3]
  | 3, 7, 7 => [1, 3, 6, 9, 12, 15, 18, 19, 18, 15, 12, 9, 6]
  | 4, 4, 4 => [1, 3, 6, 10, 12, 12, 10, 6, 3, 1, 0, 0, 0]
  | 4, 4, 5 => [1, 3, 6, 10, 13, 14, 13, 10, 6, 3, 1, 0, 0]
  | 4, 4, 6 => [1, 3, 6, 10, 13, 15, 15, 13, 10, 6, 3, 1, 0]
  | 4, 4, 7 => [1, 3, 6, 10, 13, 15, 16, 15, 13, 10, 6, 3, 1]
  | 4, 5, 5 => [1, 3, 6, 10, 14, 16, 16, 14, 10, 6, 3, 1, 0]
  | 4, 5, 6 => [1, 3, 6, 10, 14, 17, 18, 17, 14, 10, 6, 3, 1]
  | 4, 5, 7 => [1, 3, 6, 10, 14, 17, 19, 19, 17, 14, 10, 6, 3]
  | 4, 6, 6 => [1, 3, 6, 10, 14, 18, 20, 20, 18, 14, 10, 6, 3]
  | 4, 6, 7 => [1, 3, 6, 10, 14, 18, 21, 22, 21, 18, 14, 10, 6]
  | 4, 7, 7 => [1, 3, 6, 10, 14, 18, 22, 24, 24, 22, 18, 14, 10]
  | 5, 5, 5 => [1, 3, 6, 10, 15, 18, 19, 18, 15, 10, 6, 3, 1]
  | 5, 5, 6 => [1, 3, 6, 10, 15, 19, 21, 21, 19, 15, 10, 6, 3]
  | 5, 5, 7 => [1, 3, 6, 10, 15, 19, 22, 23, 22, 19, 15, 10, 6]
  | 5, 6, 6 => [1, 3, 6, 10, 15, 20, 23, 24, 23, 20, 15, 10, 6]
  | 5, 6, 7 => [1, 3, 6, 10, 15, 20, 24, 26, 26, 24, 20, 15, 10]
  | 5, 7, 7 => [1, 3, 6, 10, 15, 20, 25, 28, 29, 28, 25, 20, 15]
  | 6, 6, 6 => [1, 3, 6, 10, 15, 21, 25, 27, 27, 25, 21, 15, 10]
  | 6, 6, 7 => [1, 3, 6, 10, 15, 21, 26, 29, 30, 29, 26, 21, 15]
  | 6, 7, 7 => [1, 3, 6, 10, 15, 21, 27, 31, 33, 33, 31, 27, 21]
  | 7, 7, 7 => [1, 3, 6, 10, 15, 21, 28, 33, 36, 37, 36, 33, 28]
  | _, _, _ => []

private def sortedBucketsLit : ℕ → ℕ → List (List ℕ × ℕ)
  | 0, 0 => [([], 1)]
  | 1, 0 => [([0], 1)]
  | 1, 1 => [([1], 1)]
  | 1, 2 => [([2], 1)]
  | 1, 3 => [([3], 1)]
  | 1, 4 => [([4], 1)]
  | 1, 5 => [([5], 1)]
  | 1, 6 => [([6], 1)]
  | 2, 0 => [([0, 0], 1)]
  | 2, 1 => [([0, 1], 2)]
  | 2, 2 => [([0, 2], 2), ([1, 1], 1)]
  | 2, 3 => [([0, 3], 2), ([1, 2], 2)]
  | 2, 4 => [([0, 4], 2), ([1, 3], 2), ([2, 2], 1)]
  | 2, 5 => [([0, 5], 2), ([1, 4], 2), ([2, 3], 2)]
  | 2, 6 => [([0, 6], 2), ([1, 5], 2), ([2, 4], 2), ([3, 3], 1)]
  | 2, 7 => [([1, 6], 2), ([2, 5], 2), ([3, 4], 2)]
  | 2, 8 => [([2, 6], 2), ([3, 5], 2), ([4, 4], 1)]
  | 2, 9 => [([3, 6], 2), ([4, 5], 2)]
  | 2, 10 => [([4, 6], 2), ([5, 5], 1)]
  | 2, 11 => [([5, 6], 2)]
  | 2, 12 => [([6, 6], 1)]
  | 3, 0 => [([0, 0, 0], 1)]
  | 3, 1 => [([0, 0, 1], 3)]
  | 3, 2 => [([0, 0, 2], 3), ([0, 1, 1], 3)]
  | 3, 3 => [([0, 0, 3], 3), ([0, 1, 2], 6), ([1, 1, 1], 1)]
  | 3, 4 => [([0, 0, 4], 3), ([0, 1, 3], 6), ([0, 2, 2], 3), ([1, 1, 2], 3)]
  | 3, 5 => [([0, 0, 5], 3), ([0, 1, 4], 6), ([0, 2, 3], 6), ([1, 1, 3], 3), ([1, 2, 2], 3)]
  | 3, 6 => [([0, 0, 6], 3), ([0, 1, 5], 6), ([0, 2, 4], 6), ([0, 3, 3], 3), ([1, 1, 4], 3), ([1, 2, 3], 6), ([2, 2, 2], 1)]
  | 3, 7 => [([0, 1, 6], 6), ([0, 2, 5], 6), ([0, 3, 4], 6), ([1, 1, 5], 3), ([1, 2, 4], 6), ([1, 3, 3], 3), ([2, 2, 3], 3)]
  | 3, 8 => [([0, 2, 6], 6), ([0, 3, 5], 6), ([0, 4, 4], 3), ([1, 1, 6], 3), ([1, 2, 5], 6), ([1, 3, 4], 6), ([2, 2, 4], 3), ([2, 3, 3], 3)]
  | 3, 9 => [([0, 3, 6], 6), ([0, 4, 5], 6), ([1, 2, 6], 6), ([1, 3, 5], 6), ([1, 4, 4], 3), ([2, 2, 5], 3), ([2, 3, 4], 6), ([3, 3, 3], 1)]
  | 3, 10 => [([0, 4, 6], 6), ([0, 5, 5], 3), ([1, 3, 6], 6), ([1, 4, 5], 6), ([2, 2, 6], 3), ([2, 3, 5], 6), ([2, 4, 4], 3), ([3, 3, 4], 3)]
  | 3, 11 => [([0, 5, 6], 6), ([1, 4, 6], 6), ([1, 5, 5], 3), ([2, 3, 6], 6), ([2, 4, 5], 6), ([3, 3, 5], 3), ([3, 4, 4], 3)]
  | 3, 12 => [([0, 6, 6], 3), ([1, 5, 6], 6), ([2, 4, 6], 6), ([2, 5, 5], 3), ([3, 3, 6], 3), ([3, 4, 5], 6), ([4, 4, 4], 1)]
  | 4, 0 => [([0, 0, 0, 0], 1)]
  | 4, 1 => [([0, 0, 0, 1], 4)]
  | 4, 2 => [([0, 0, 0, 2], 4), ([0, 0, 1, 1], 6)]
  | 4, 3 => [([0, 0, 0, 3], 4), ([0, 0, 1, 2], 12), ([0, 1, 1, 1], 4)]
  | 4, 4 => [([0, 0, 0, 4], 4), ([0, 0, 1, 3], 12), ([0, 0, 2, 2], 6), ([0, 1, 1, 2], 12), ([1, 1, 1, 1], 1)]
  | 4, 5 => [([0, 0, 0, 5], 4), ([0, 0, 1, 4], 12), ([0, 0, 2, 3], 12), ([0, 1, 1, 3], 12), ([0, 1, 2, 2], 12), ([1, 1, 1, 2], 4)]
  | 4, 6 => [([0, 0, 0, 6], 4), ([0, 0, 1, 5], 12), ([0, 0, 2, 4], 12), ([0, 0, 3, 3], 6), ([0, 1, 1, 4], 12), ([0, 1, 2, 3], 24), ([0, 2, 2, 2], 4), ([1, 1, 1, 3], 4), ([1, 1, 2, 2], 6)]
  | 4, 7 => [([0, 0, 1, 6], 12), ([0, 0, 2, 5], 12), ([0, 0, 3, 4], 12), ([0, 1, 1, 5], 12), ([0, 1, 2, 4], 24), ([0, 1, 3, 3], 12), ([0, 2, 2, 3], 12), ([1, 1, 1, 4], 4), ([1, 1, 2, 3], 12), ([1, 2, 2, 2], 4)]
  | 4, 8 => [([0, 0, 2, 6], 12), ([0, 0, 3, 5], 12), ([0, 0, 4, 4], 6), ([0, 1, 1, 6], 12), ([0, 1, 2, 5], 24), ([0, 1, 3, 4], 24), ([0, 2, 2, 4], 12), ([0, 2, 3, 3], 12), ([1, 1, 1, 5], 4), ([1, 1, 2, 4], 12), ([1, 1, 3, 3], 6), ([1, 2, 2, 3], 12), ([2, 2, 2, 2], 1)]
  | 4, 9 => [([0, 0, 3, 6], 12), ([0, 0, 4, 5], 12), ([0, 1, 2, 6], 24), ([0, 1, 3, 5], 24), ([0, 1, 4, 4], 12), ([0, 2, 2, 5], 12), ([0, 2, 3, 4], 24), ([0, 3, 3, 3], 4), ([1, 1, 1, 6], 4), ([1, 1, 2, 5], 12), ([1, 1, 3, 4], 12), ([1, 2, 2, 4], 12), ([1, 2, 3, 3], 12), ([2, 2, 2, 3], 4)]
  | 4, 10 => [([0, 0, 4, 6], 12), ([0, 0, 5, 5], 6), ([0, 1, 3, 6], 24), ([0, 1, 4, 5], 24), ([0, 2, 2, 6], 12), ([0, 2, 3, 5], 24), ([0, 2, 4, 4], 12), ([0, 3, 3, 4], 12), ([1, 1, 2, 6], 12), ([1, 1, 3, 5], 12), ([1, 1, 4, 4], 6), ([1, 2, 2, 5], 12), ([1, 2, 3, 4], 24), ([1, 3, 3, 3], 4), ([2, 2, 2, 4], 4), ([2, 2, 3, 3], 6)]
  | 4, 11 => [([0, 0, 5, 6], 12), ([0, 1, 4, 6], 24), ([0, 1, 5, 5], 12), ([0, 2, 3, 6], 24), ([0, 2, 4, 5], 24), ([0, 3, 3, 5], 12), ([0, 3, 4, 4], 12), ([1, 1, 3, 6], 12), ([1, 1, 4, 5], 12), ([1, 2, 2, 6], 12), ([1, 2, 3, 5], 24), ([1, 2, 4, 4], 12), ([1, 3, 3, 4], 12), ([2, 2, 2, 5], 4), ([2, 2, 3, 4], 12), ([2, 3, 3, 3], 4)]
  | 4, 12 => [([0, 0, 6, 6], 6), ([0, 1, 5, 6], 24), ([0, 2, 4, 6], 24), ([0, 2, 5, 5], 12), ([0, 3, 3, 6], 12), ([0, 3, 4, 5], 24), ([0, 4, 4, 4], 4), ([1, 1, 4, 6], 12), ([1, 1, 5, 5], 6), ([1, 2, 3, 6], 24), ([1, 2, 4, 5], 24), ([1, 3, 3, 5], 12), ([1, 3, 4, 4], 12), ([2, 2, 2, 6], 4), ([2, 2, 3, 5], 12), ([2, 2, 4, 4], 6), ([2, 3, 3, 4], 12), ([3, 3, 3, 3], 1)]
  | 5, 12 => [([0, 0, 0, 6, 6], 10), ([0, 0, 1, 5, 6], 60), ([0, 0, 2, 4, 6], 60), ([0, 0, 2, 5, 5], 30), ([0, 0, 3, 3, 6], 30), ([0, 0, 3, 4, 5], 60), ([0, 0, 4, 4, 4], 10), ([0, 1, 1, 4, 6], 60), ([0, 1, 1, 5, 5], 30), ([0, 1, 2, 3, 6], 120), ([0, 1, 2, 4, 5], 120), ([0, 1, 3, 3, 5], 60), ([0, 1, 3, 4, 4], 60), ([0, 2, 2, 2, 6], 20), ([0, 2, 2, 3, 5], 60), ([0, 2, 2, 4, 4], 30), ([0, 2, 3, 3, 4], 60), ([0, 3, 3, 3, 3], 5), ([1, 1, 1, 3, 6], 20), ([1, 1, 1, 4, 5], 20), ([1, 1, 2, 2, 6], 30), ([1, 1, 2, 3, 5], 60), ([1, 1, 2, 4, 4], 30), ([1, 1, 3, 3, 4], 30), ([1, 2, 2, 2, 5], 20), ([1, 2, 2, 3, 4], 60), ([1, 2, 3, 3, 3], 20), ([2, 2, 2, 2, 4], 5), ([2, 2, 2, 3, 3], 10)]
  | _, _ => []


/-! ### 2c. Exact `E0`, Exact `E2` (34 symmetry classes via sorted-`tC` IE), and Unified `CovSummary` -/

/-- Exact `E0` (all coordinates cut): expected block coverage is `1`. -/
theorem cdf5_avgK_eq_E0_full (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k))
    (hmc : ∀ u : Fin 5, mc u = true) :
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) = 1 := by
  have h1 : ∀ X : Fin k → Fin 5 → Fin 7, cdf5 (blockHeight mc D X) = rankCount := by
    intro X
    unfold cdf5
    have hall : Finset.univ.filter (below (blockHeight mc D X)) = Finset.univ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro u; unfold blockHeight; rw [hmc u]; simp only [↓reduceIte]
      exact ((Route.unrank w).getD u.val 0).isLt
    rw [hall, Finset.card_univ, Fintype.card_fin]
  simp_rw [h1, div_self rankCount_rat_ne_zero]
  unfold avgK
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, div_self (pow_ne_zero k rankCount_rat_ne_zero)]

/-- Exact `E0` (uncovered coordinate): expected block coverage is `0`. -/
theorem cdf5_avgK_eq_E0_zero (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k))
    (hzero : ∃ u : Fin 5, mc u = false ∧ D u = ∅) :
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) = 0 := by
  obtain ⟨u₀, hm₀, hD₀⟩ := hzero
  have h0 : ∀ X : Fin k → Fin 5 → Fin 7, cdf5 (blockHeight mc D X) = 0 := by
    intro X
    unfold cdf5
    have hemp : Finset.univ.filter (below (blockHeight mc D X)) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hb
      have hu := hb u₀
      unfold blockHeight at hu
      rw [hm₀, hD₀] at hu
      simp at hu
    rw [hemp, Finset.card_empty]
  simp_rw [h0, Nat.cast_zero, zero_div]
  unfold avgK
  simp

/-- Exact inclusion-exclusion for `∀ i, t i ≤ max (w1 i) (w2 i)` on `Fin c → Fin 7`. -/
theorem ie_max_prod (c : ℕ) (t w1 w2 : Fin c → Fin 7) :
    (if ∀ i : Fin c, t i ≤ max (w1 i) (w2 i) then (1 : ℤ) else 0) =
    ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset, (-1 : ℤ) ^ S.card *
      (∏ i : Fin c, if i ∈ S then (if w1 i < t i then (1 : ℤ) else 0) else 1) *
      (∏ i : Fin c, if i ∈ S then (if w2 i < t i then (1 : ℤ) else 0) else 1) := by
  have hlhs : (if ∀ i : Fin c, t i ≤ max (w1 i) (w2 i) then (1 : ℤ) else 0) =
      ∏ i : Fin c, ((1 : ℤ) + (-(if w1 i < t i then (1 : ℤ) else 0) *
        (if w2 i < t i then (1 : ℤ) else 0))) := by
    by_cases h : ∀ i : Fin c, t i ≤ max (w1 i) (w2 i)
    · rw [if_pos h]
      symm; refine Finset.prod_eq_one fun i _ => ?_
      have hi := h i
      by_cases h1 : w1 i < t i
      · have h2 : ¬ (w2 i < t i) := by
          intro hlt; exact not_lt_of_ge hi (max_lt h1 hlt)
        simp [h1, h2]
      · simp [h1]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      have h1 : w1 i₀ < t i₀ := lt_of_le_of_lt (le_max_left _ _) hi₀
      have h2 : w2 i₀ < t i₀ := lt_of_le_of_lt (le_max_right _ _) hi₀
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h1, h2])
  rw [hlhs, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : (∏ i : Fin c, if i ∈ S then (if w1 i < t i then (1 : ℤ) else 0) else 1) =
      ∏ i ∈ S, if w1 i < t i then (1 : ℤ) else 0 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  have h2 : (∏ i : Fin c, if i ∈ S then (if w2 i < t i then (1 : ℤ) else 0) else 1) =
      ∏ i ∈ S, if w2 i < t i then (1 : ℤ) else 0 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  rw [h1, h2]
  have hprod : ∏ i ∈ S, (-(if w1 i < t i then (1 : ℤ) else 0) *
      (if w2 i < t i then (1 : ℤ) else 0)) =
      ∏ i ∈ S, ((-1 : ℤ) * ((if w1 i < t i then (1 : ℤ) else 0) *
        (if w2 i < t i then (1 : ℤ) else 0))) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

/-! #### Commutativity of `convWeightedStep`, `convMany`, and Staged `u1/u2/u3` Lookups -/

private lemma convWeightedStep_length (g : Fin 7 → ℕ) (l : List ℕ) :
    (convWeightedStep g l).length = 13 := by
  simp [convWeightedStep]

private lemma convWeightedStep_getD (g : Fin 7 → ℕ) (l : List ℕ) (s : ℕ) (hs : s < 13) :
    (convWeightedStep g l).getD s 0 =
      ∑ a : Fin 7, if a.val ≤ s then l.getD (s - a.val) 0 * g a else 0 := by
  simp only [convWeightedStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hs, Option.map_some, Option.getD_some]
  rw [foldl_finRange7_add, zero_add]

private lemma convWeightedStep_comm (g1 g2 : Fin 7 → ℕ) (l : List ℕ) :
    convWeightedStep g1 (convWeightedStep g2 l) =
    convWeightedStep g2 (convWeightedStep g1 l) := by
  refine List.ext_getElem (by simp [convWeightedStep_length]) fun s hs1 hs2 => ?_
  have hs13 : s < 13 := by simpa [convWeightedStep_length] using hs1
  have hget : ∀ (u : List ℕ) (hu : s < u.length), u[s] = u.getD s 0 := fun u hu => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  rw [hget _ hs1, hget _ hs2, convWeightedStep_getD g1 _ s hs13, convWeightedStep_getD g2 _ s hs13]
  have expand : ∀ (ga gb : Fin 7 → ℕ),
      (∑ a : Fin 7, if a.val ≤ s then (convWeightedStep gb l).getD (s - a.val) 0 * ga a else 0) =
      ∑ a : Fin 7, ∑ b : Fin 7,
        if a.val + b.val ≤ s then l.getD (s - a.val - b.val) 0 * (ga a * gb b) else 0 := by
    intro ga gb
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val ≤ s
    · rw [if_pos ha, convWeightedStep_getD gb l (s - a.val) (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b.val ≤ s - a.val
      · rw [if_pos hb, if_pos (by omega)]; ring
      · rw [if_neg hb, if_neg (by omega), zero_mul]
    · rw [if_neg ha]
      symm; refine Finset.sum_eq_zero fun b _ => if_neg (by omega)
  rw [expand g1 g2, expand g2 g1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : a.val + b.val ≤ s ↔ b.val + a.val ≤ s := by omega
  by_cases h : a.val + b.val ≤ s
  · rw [if_pos h, if_pos (h1.mp h), show s - a.val - b.val = s - b.val - a.val by omega]; ring
  · rw [if_neg h, if_neg (mt h1.mpr h)]

private def convMany : List ℕ → List ℕ → List ℕ
  | [], u => u
  | k :: ks, u => convWeightedStep (indLt k) (convMany ks u)

private lemma convMany_append (l1 l2 u : List ℕ) :
    convMany (l1 ++ l2) u = convMany l1 (convMany l2 u) := by
  induction l1 with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, convMany, ih]

private lemma convMany_step_comm (ks : List ℕ) (g : Fin 7 → ℕ) (u : List ℕ) :
    convMany ks (convWeightedStep g u) = convWeightedStep g (convMany ks u) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [convMany, ih, convWeightedStep_comm]

private lemma convMany_ofFn (m : ℕ) (f : Fin m → ℕ) :
    convMany (List.ofFn f) [1] = wordProdDP m (fun i => indLt (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, convMany, wordProdDP, ih (fun i => f i.succ)]

private theorem u1Lit_eq : ∀ k0 : Fin 8,
    convWeightedStep (indLt k0.val) [1] = u1Lit k0.val := by
  decide +kernel

private theorem u2Lit_eq : ∀ k0 k1 : Fin 8, k0 ≤ k1 →
    convWeightedStep (indLt k1.val) (u1Lit k0.val) = u2Lit k0.val k1.val := by
  decide +kernel

private theorem u3Lit_eq : ∀ k0 k1 k2 : Fin 8, k0 ≤ k1 → k1 ≤ k2 →
    convWeightedStep (indLt k2.val) (u2Lit k0.val k1.val) = u3Lit k0.val k1.val k2.val := by
  decide +kernel

/-- Fast point evaluator for `(convMany ks [1]).getD s 0` on sorted `ks` of length `≤ 4`, entries `≤ 7`. -/
private def uVecGet (ks : List ℕ) (s : ℕ) : ℕ :=
  match ks with
  | [] => if s == 0 then 1 else 0
  | [k0] => (u1Lit k0).getD s 0
  | [k0, k1] => (u2Lit k0 k1).getD s 0
  | [k0, k1, k2] => (u3Lit k0 k1 k2).getD s 0
  | [k0, k1, k2, k3] =>
    let u3 := u3Lit k0 k1 k2
    (List.finRange 7).foldl (fun acc (a : Fin 7) =>
      acc + if a.val ≤ s ∧ a.val < k3 then u3.getD (s - a.val) 0 else 0) 0
  | _ => (convMany ks [1]).getD s 0

private lemma uVecGet_eq (ks : List ℕ) (s : ℕ) (hs : s < 13) (hlen : ks.length ≤ 4)
    (hsort : ks.Pairwise (· ≤ ·)) (hle : ∀ x ∈ ks, x ≤ 7) :
    uVecGet ks s = (convMany ks [1]).getD s 0 := by
  match ks with
  | [] =>
    cases s with
    | zero => simp [uVecGet, convMany]
    | succ s => simp [uVecGet, convMany]
  | [k0] =>
    have h0 : k0 < 8 := by have := hle k0 (by simp); omega
    simp only [uVecGet, convMany, ← u1Lit_eq ⟨k0, h0⟩]
  | [k0, k1] =>
    have h0 : k0 < 8 := by have := hle k0 (by simp); omega
    have h1 : k1 < 8 := by have := hle k1 (by simp); omega
    have h01 : k0 ≤ k1 := by simpa using hsort
    simp only [uVecGet, convMany]
    rw [← u2Lit_eq ⟨k0, h0⟩ ⟨k1, h1⟩ h01, ← u1Lit_eq ⟨k0, h0⟩, convWeightedStep_comm]
  | [k0, k1, k2] =>
    have h0 : k0 < 8 := by have := hle k0 (by simp); omega
    have h1 : k1 < 8 := by have := hle k1 (by simp); omega
    have h2 : k2 < 8 := by have := hle k2 (by simp); omega
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil, and_true] at hsort
    have h01 : (⟨k0, h0⟩ : Fin 8) ≤ ⟨k1, h1⟩ := hsort.1.1
    have h12 : (⟨k1, h1⟩ : Fin 8) ≤ ⟨k2, h2⟩ := hsort.2.1.1
    simp only [uVecGet, convMany]
    rw [← u3Lit_eq ⟨k0, h0⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ h01 h12,
        ← u2Lit_eq ⟨k0, h0⟩ ⟨k1, h1⟩ h01, ← u1Lit_eq ⟨k0, h0⟩]
    rw [convWeightedStep_comm (indLt k2) (indLt k1),
        convWeightedStep_comm (indLt k2) (indLt k0),
        convWeightedStep_comm (indLt k1) (indLt k0)]
  | [k0, k1, k2, k3] =>
    have h0 : k0 < 8 := by have := hle k0 (by simp); omega
    have h1 : k1 < 8 := by have := hle k1 (by simp); omega
    have h2 : k2 < 8 := by have := hle k2 (by simp); omega
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil, and_true] at hsort
    have h01 : (⟨k0, h0⟩ : Fin 8) ≤ ⟨k1, h1⟩ := hsort.1.1
    have h12 : (⟨k1, h1⟩ : Fin 8) ≤ ⟨k2, h2⟩ := hsort.2.1.1
    have hu3 : u3Lit k0 k1 k2 =
        convWeightedStep (indLt k0) (convWeightedStep (indLt k1) (convWeightedStep (indLt k2) [1])) := by
      rw [← u3Lit_eq ⟨k0, h0⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ h01 h12,
          ← u2Lit_eq ⟨k0, h0⟩ ⟨k1, h1⟩ h01, ← u1Lit_eq ⟨k0, h0⟩]
      rw [convWeightedStep_comm (indLt k2) (indLt k1),
          convWeightedStep_comm (indLt k2) (indLt k0),
          convWeightedStep_comm (indLt k1) (indLt k0)]
    have hstep : convMany [k0, k1, k2, k3] [1] = convWeightedStep (indLt k3) (u3Lit k0 k1 k2) := by
      simp only [convMany, hu3]
      rw [convWeightedStep_comm (indLt k3) (indLt k0),
          convWeightedStep_comm (indLt k3) (indLt k1),
          convWeightedStep_comm (indLt k3) (indLt k2)]
    rw [hstep, convWeightedStep_getD (indLt k3) (u3Lit k0 k1 k2) s hs]
    simp only [uVecGet]
    rw [foldl_finRange7_add, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold indLt
    split_ifs <;> simp_all
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen; omega

private def uVec5Fast : List ℕ → ℕ
  | [k0, k1, k2, k3, k4] => dot13 (u3Lit k0 k1 k2) (u2Lit k3 k4)
  | ks => (convMany ks [1]).getD 12 0

private lemma uVec5Fast_eq (ks : List ℕ) (hlen : ks.length = 5)
    (hsort : ks.Pairwise (· ≤ ·)) (hle : ∀ x ∈ ks, x ≤ 7) :
    uVec5Fast ks = (convMany ks [1]).getD 12 0 := by
  match ks with
  | [k0, k1, k2, k3, k4] =>
    have h0 : k0 < 8 := by have := hle k0 (by simp); omega
    have h1 : k1 < 8 := by have := hle k1 (by simp); omega
    have h2 : k2 < 8 := by have := hle k2 (by simp); omega
    have h3 : k3 < 8 := by have := hle k3 (by simp); omega
    have h4 : k4 < 8 := by have := hle k4 (by simp); omega
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil, and_true] at hsort
    have h01 : (⟨k0, h0⟩ : Fin 8) ≤ ⟨k1, h1⟩ := hsort.1.1
    have h12 : (⟨k1, h1⟩ : Fin 8) ≤ ⟨k2, h2⟩ := hsort.2.1.1
    have h34 : (⟨k3, h3⟩ : Fin 8) ≤ ⟨k4, h4⟩ := hsort.2.2.2.1.1
    simp only [uVec5Fast, convMany]
    rw [dot13_eq_sum,
        ← u3Lit_eq ⟨k0, h0⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ h01 h12,
        ← u2Lit_eq ⟨k0, h0⟩ ⟨k1, h1⟩ h01, ← u1Lit_eq ⟨k0, h0⟩,
        ← u2Lit_eq ⟨k3, h3⟩ ⟨k4, h4⟩ h34, ← u1Lit_eq ⟨k3, h3⟩]
    rw [dot13_conv_comm, dot13_conv_comm, dot13_conv_comm, dot13_unit]
    rw [convWeightedStep_comm (indLt k4) (indLt k3)]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-! #### Zero-Combinatorics Sorted Bucketing for `wordSet c ct` -/

private def enumWords : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | m + 1, s =>
    (List.finRange 7).flatMap fun a =>
      if a.val ≤ s then (enumWords m (s - a.val)).map (a.val :: ·) else []

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℤ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_wordSet_eq_enumWords (m s : ℕ) (g : List ℕ → ℤ) :
    ∑ v ∈ wordSet m s, g (List.ofFn (fun i : Fin m => (v i).val)) =
      ((enumWords m s).map g).sum := by
  induction m generalizing s g with
  | zero =>
    cases s with
    | zero =>
      have h0 : wordSet 0 0 = {Fin.elim0} := by
        ext v; simp only [wordSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty, true_iff]
        exact funext fun i => Fin.elim0 i
      rw [h0]; simp [enumWords]
    | succ s =>
      have hemp : wordSet 0 (s + 1) = ∅ := by ext v; simp [wordSet]
      rw [hemp]; simp [enumWords]
  | succ m ih =>
    rw [sum_wordSet_succ m s]
    simp only [enumWords, List.map_flatMap, list_sum_flatMap]
    have hfin : ∀ f : Fin 7 → ℤ, ((List.finRange 7).map f).sum = ∑ a : Fin 7, f a := fun _ => rfl
    rw [hfin]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [List.map_map]
      have hcons : ∀ u ∈ wordSet m (s - a.val),
          g (List.ofFn (fun i : Fin (m + 1) => ((Fin.cons a u : Fin (m + 1) → Fin 7) i).val)) =
          g (a.val :: List.ofFn (fun i : Fin m => (u i).val)) := by
        intro u _; rw [List.ofFn_succ]; rfl
      rw [Finset.sum_congr rfl hcons, ih (s - a.val) (fun l => g (a.val :: l))]
      rfl
    · simp

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortList xs)

private def listLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then listLt as bs else false

private def insertBucket (k : List ℕ) : List (List ℕ × ℕ) → List (List ℕ × ℕ)
  | [] => [(k, 1)]
  | (k', c) :: rest =>
    if k == k' then (k', c + 1) :: rest
    else if listLt k k' then (k, 1) :: (k', c) :: rest
    else (k', c) :: insertBucket k rest

private def groupSorted (l : List (List ℕ)) : List (List ℕ × ℕ) :=
  l.foldl (fun acc w => insertBucket (sortList w) acc) []

private lemma insertBucket_sum (k : List ℕ) (acc : List (List ℕ × ℕ)) (h : List ℕ → ℤ) :
    ((insertBucket k acc).map (fun p => (p.2 : ℤ) * h p.1)).sum =
      h k + (acc.map (fun p => (p.2 : ℤ) * h p.1)).sum := by
  induction acc with
  | nil => simp [insertBucket]
  | cons hd tl ih =>
    rcases hd with ⟨k', c⟩
    unfold insertBucket
    by_cases heq : k == k'
    · have hk : k = k' := beq_iff_eq.mp heq
      rw [if_pos heq]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, hk]
      ring
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : listLt k k'
      · simp only [hlt, ↓reduceIte, List.map_cons, List.sum_cons]; ring
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]; ring

private lemma groupSorted_sum (l : List (List ℕ)) (h : List ℕ → ℤ) :
    ((groupSorted l).map (fun p => (p.2 : ℤ) * h p.1)).sum =
      (l.map (fun w => h (sortList w))).sum := by
  have aux : ∀ (l : List (List ℕ)) (acc : List (List ℕ × ℕ)),
      ((l.foldl (fun a w => insertBucket (sortList w) a) acc).map
        (fun p => (p.2 : ℤ) * h p.1)).sum =
      (acc.map (fun p => (p.2 : ℤ) * h p.1)).sum + (l.map (fun w => h (sortList w))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, insertBucket_sum]
      ring
  simpa [groupSorted] using aux l []

private theorem groupSorted_eq_lit_le4 : ∀ c : Fin 5, ∀ ct : Fin 13,
    groupSorted (enumWords c.val ct.val) = sortedBucketsLit c.val ct.val := by
  decide +kernel

private theorem groupSorted_eq_lit_5_12 :
    groupSorted (enumWords 5 12) = sortedBucketsLit 5 12 := by
  decide +kernel

private def isSortedLe6 : List ℕ → Bool
  | [] => true
  | [x] => decide (x ≤ 6)
  | x :: y :: rest => decide (x ≤ 6) && decide (x ≤ y) && isSortedLe6 (y :: rest)

private lemma isSortedLe6_spec (l : List ℕ) (h : isSortedLe6 l = true) :
    l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, x ≤ 6 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [isSortedLe6, decide_eq_true_eq] at h
      exact ⟨List.pairwise_singleton _ _, fun a ha => by simp at ha; omega⟩
    | cons y ys =>
      simp only [isSortedLe6, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hx6, hxy⟩, hrest⟩ := h
      obtain ⟨hpw, hle⟩ := ih hrest
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩, fun a ha => ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hys
        · exact hxy
        · exact hxy.trans ((List.pairwise_cons.mp hpw).1 z hys)
      · rcases List.mem_cons.mp ha with rfl | hmem
        · exact hx6
        · exact hle a hmem

private theorem sortedBucketsLit_valid_le4 : ∀ c : Fin 5, ∀ ct : Fin 13,
    (sortedBucketsLit c.val ct.val).all (fun p => p.1.length == c.val && isSortedLe6 p.1) = true := by
  decide +kernel

private theorem sortedBucketsLit_valid_5_12 :
    (sortedBucketsLit 5 12).all (fun p => p.1.length == 5 && isSortedLe6 p.1) = true := by
  decide +kernel

/-! #### Recursive Inclusion-Exclusion `ieSumList` & Fast Sorted Evaluators -/

private def ieSumList : (List ℕ → ℤ) → List ℕ → ℤ
  | W, [] => W [1]
  | W, x :: xs =>
    ieSumList (fun u => W (convWeightedStep (indLt 7) u)) xs -
    ieSumList (fun u => W (convWeightedStep (indLt x) u)) xs

private lemma ieSumList_swap (W : List ℕ → ℤ) (a b : ℕ) (xs : List ℕ) :
    ieSumList W (a :: b :: xs) = ieSumList W (b :: a :: xs) := by
  simp only [ieSumList, convWeightedStep_comm (indLt 7) (indLt a),
    convWeightedStep_comm (indLt 7) (indLt b), convWeightedStep_comm (indLt a) (indLt b)]
  ring

private lemma ieSumList_insertNat (W : List ℕ → ℤ) (x : ℕ) (xs : List ℕ) :
    ieSumList W (insertNat x xs) = ieSumList W (x :: xs) := by
  induction xs generalizing W with
  | nil => rfl
  | cons y ys ih =>
    unfold insertNat
    split_ifs
    · rfl
    · simp only [ieSumList, ih]
      exact (ieSumList_swap W x y ys).symm

private lemma ieSumList_sortList (W : List ℕ → ℤ) (l : List ℕ) :
    ieSumList W (sortList l) = ieSumList W l := by
  induction l generalizing W with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortList, ieSumList_insertNat, ieSumList, ih]

private lemma ieSumList_fin (c : ℕ) (t : Fin c → Fin 7) (W : List ℕ → ℤ) :
    ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset, (-1 : ℤ) ^ S.card *
      W (wordProdDP c (fun i => indLt (if i ∈ S then (t i).val else 7))) =
    ieSumList W (List.ofFn (fun i : Fin c => (t i).val)) := by
  induction c generalizing W with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    rw [huniv, Finset.powerset_empty, Finset.sum_singleton]
    simp [wordProdDP, ieSumList]
  | succ c ih =>
    rw [List.ofFn_succ, ieSumList]
    have hu : (Finset.univ : Finset (Fin (c + 1))) =
        insert 0 ((Finset.univ : Finset (Fin c)).map ⟨Fin.succ, Fin.succ_injective c⟩) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk, true_and, true_iff]
      cases i using Fin.cases with
      | zero => left; rfl
      | succ j => right; exact ⟨j, rfl⟩
    have hnotmem : (0 : Fin (c + 1)) ∉ (Finset.univ : Finset (Fin c)).map ⟨Fin.succ, Fin.succ_injective c⟩ := by
      simp
    rw [hu, Finset.powerset_insert]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin c)).map ⟨Fin.succ, Fin.succ_injective c⟩).powerset
        (((Finset.univ : Finset (Fin c)).map ⟨Fin.succ, Fin.succ_injective c⟩).powerset.image (insert 0)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact hnotmem (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self 0 T))
    rw [Finset.sum_union hdisj]
    have hemb : ∀ S' : Finset (Fin c),
        (0 : Fin (c + 1)) ∉ S'.map ⟨Fin.succ, Fin.succ_injective c⟩ := by
      intro S'; simp
    -- Re-index both halves via `S' ↦ S'.map Fin.succEmb`
    have hpart1 : (∑ S ∈ ((Finset.univ : Finset (Fin c)).map ⟨Fin.succ, Fin.succ_injective c⟩).powerset,
        (-1 : ℤ) ^ S.card * W (wordProdDP (c + 1) (fun i => indLt (if i ∈ S then (t i).val else 7)))) =
        ieSumList (fun u => W (convWeightedStep (indLt 7) u)) (List.ofFn (fun i : Fin c => (t i.succ).val)) := by
      rw [← ih (fun i => t i.succ) (fun u => W (convWeightedStep (indLt 7) u))]
      symm
      refine Finset.sum_bij (fun S' _ => S'.map ⟨Fin.succ, Fin.succ_injective c⟩) ?_ ?_ ?_ ?_
      · intro S' _
        rw [Finset.mem_powerset]
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · intro S₁ _ S₂ _ h
        ext j
        have := Finset.ext_iff.mp h j.succ
        simpa [Finset.mem_map] using this
      · intro S hS
        refine ⟨S.preimage Fin.succ (fun a _ b _ h => Fin.succ_injective c h),
          Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
        · intro hx
          have hx' := Finset.mem_powerset.mp hS hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx'
          exact ⟨j, Finset.mem_preimage.mpr hx, rfl⟩
      · intro S' _
        rw [Finset.card_map]
        congr 1; congr 1
        simp only [wordProdDP, hemb S', ↓reduceIte]
        congr 1; congr 1
        funext i
        have hiff : i.succ ∈ S'.map ⟨Fin.succ, Fin.succ_injective c⟩ ↔ i ∈ S' := by simp
        simp only [hiff]
    have hpart2 : (∑ S ∈ (((Finset.univ : Finset (Fin c)).map ⟨Fin.succ, Fin.succ_injective c⟩).powerset.image (insert 0)),
        (-1 : ℤ) ^ S.card * W (wordProdDP (c + 1) (fun i => indLt (if i ∈ S then (t i).val else 7)))) =
        - ieSumList (fun u => W (convWeightedStep (indLt (t 0).val) u)) (List.ofFn (fun i : Fin c => (t i.succ).val)) := by
      rw [← ih (fun i => t i.succ) (fun u => W (convWeightedStep (indLt (t 0).val) u)), ← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun S' _ => insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective c⟩)) ?_ ?_ ?_ ?_
      · intro S' _
        refine Finset.mem_image.mpr ⟨S'.map ⟨Fin.succ, Fin.succ_injective c⟩, ?_, rfl⟩
        rw [Finset.mem_powerset]
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · intro S₁ _ S₂ _ h
        ext j
        have := Finset.ext_iff.mp h j.succ
        simpa [Finset.mem_insert, Finset.mem_map, Fin.succ_ne_zero] using this
      · intro S hS
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
        refine ⟨T.preimage Fin.succ (fun a _ b _ h => Fin.succ_injective c h),
          Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        congr 1; ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
        · intro hx
          have hx' := Finset.mem_powerset.mp hT hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx'
          exact ⟨j, Finset.mem_preimage.mpr hx, rfl⟩
      · intro S' _
        have hW : wordProdDP (c + 1) (fun i => indLt (if i ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective c⟩) then (t i).val else 7)) =
            convWeightedStep (indLt (t 0).val) (wordProdDP c (fun i => indLt (if i ∈ S' then (t i.succ).val else 7))) := by
          simp only [wordProdDP, Finset.mem_insert_self, ↓reduceIte]
          congr 1; congr 1
          funext i
          have hiff : i.succ ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective c⟩) ↔ i ∈ S' := by
            simp [Finset.mem_insert, Fin.succ_ne_zero]
          simp only [hiff]
        rw [hW, Finset.card_insert_of_notMem (hemb S'), Finset.card_map, pow_succ]
        ring
    rw [hpart1, hpart2]; ring

/-- Fast IE evaluator for sorted lists of length `≤ 4` passing `ks` directly to `F : List ℕ → ℤ`. -/
private def ieEvalFast (F : List ℕ → ℤ) (acc : List ℕ) (n7 : ℕ) : List ℕ → ℤ
  | [] => F (acc ++ List.replicate n7 7)
  | x :: xs => ieEvalFast F acc (n7 + 1) xs - ieEvalFast F (acc ++ [x]) n7 xs

private lemma pairwise_append_replicate7 (acc : List ℕ) (n7 : ℕ)
    (hsort : acc.Pairwise (· ≤ ·)) (hle : ∀ a ∈ acc, a ≤ 6) :
    (acc ++ List.replicate n7 7).Pairwise (· ≤ ·) ∧ ∀ x ∈ acc ++ List.replicate n7 7, x ≤ 7 := by
  refine ⟨List.pairwise_append.mpr ⟨hsort, List.pairwise_replicate.mpr (Or.inr le_rfl),
    fun a ha b hb => ?_⟩, fun x hx => ?_⟩
  · rw [List.mem_replicate.mp hb |>.2]; have := hle a ha; omega
  · rcases List.mem_append.mp hx with ha | hb
    · have := hle x ha; omega
    · rw [List.mem_replicate.mp hb |>.2]

private lemma ieEvalFast_eq_ieSumList (W : List ℕ → ℤ) (F : List ℕ → ℤ)
    (hF : ∀ ks : List ℕ, ks.length ≤ 4 → ks.Pairwise (· ≤ ·) → (∀ x ∈ ks, x ≤ 7) →
      F ks = W (convMany ks [1]))
    (acc xs : List ℕ) (n7 : ℕ)
    (hlen : acc.length + n7 + xs.length ≤ 4)
    (ha_sort : acc.Pairwise (· ≤ ·)) (ha_le : ∀ a ∈ acc, a ≤ 6)
    (hx_sort : xs.Pairwise (· ≤ ·)) (hx_le : ∀ x ∈ xs, x ≤ 6)
    (hax : ∀ a ∈ acc, ∀ x ∈ xs, a ≤ x) :
    ieEvalFast F acc n7 xs = ieSumList (fun u => W (convMany (acc ++ List.replicate n7 7) u)) xs := by
  induction xs generalizing acc n7 with
  | nil =>
    simp only [ieEvalFast, ieSumList]
    have hlen' : (acc ++ List.replicate n7 7).length ≤ 4 := by simp; omega
    have ⟨hs, hl⟩ := pairwise_append_replicate7 acc n7 ha_sort ha_le
    exact hF (acc ++ List.replicate n7 7) hlen' hs hl
  | cons x xs ih =>
    simp only [ieEvalFast, ieSumList]
    obtain ⟨hx_head, hxs_sort⟩ := List.pairwise_cons.mp hx_sort
    have hx6 : x ≤ 6 := hx_le x List.mem_cons_self
    have hxs_le : ∀ y ∈ xs, y ≤ 6 := fun y hy => hx_le y (List.mem_cons_of_mem _ hy)
    have h1 := ih acc (n7 + 1) (by simp at hlen ⊢; omega) ha_sort ha_le hxs_sort hxs_le
      (fun a ha y hy => hax a ha y (List.mem_cons_of_mem _ hy))
    have ha'_sort : (acc ++ [x]).Pairwise (· ≤ ·) :=
      List.pairwise_append.mpr ⟨ha_sort, List.pairwise_singleton _ _,
        fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact hax a ha x List.mem_cons_self⟩
    have ha'_le : ∀ a ∈ acc ++ [x], a ≤ 6 := fun a ha => by
      rcases List.mem_append.mp ha with h | h
      · exact ha_le a h
      · rw [List.mem_singleton.mp h]; exact hx6
    have ha'_x : ∀ a ∈ acc ++ [x], ∀ y ∈ xs, a ≤ y := fun a ha y hy => by
      rcases List.mem_append.mp ha with h | h
      · exact hax a h y (List.mem_cons_of_mem _ hy)
      · rw [List.mem_singleton.mp h]; exact hx_head y hy
    have h2 := ih (acc ++ [x]) n7 (by simp at hlen ⊢; omega) ha'_sort ha'_le hxs_sort hxs_le ha'_x
    rw [h1, h2]
    have heq1 : (fun u => W (convMany (acc ++ List.replicate (n7 + 1) 7) u)) =
        (fun u => W (convMany (acc ++ List.replicate n7 7) (convWeightedStep (indLt 7) u))) := by
      funext u; congr 1
      rw [List.replicate_succ, convMany_append, convMany_append, convMany, ← convMany_step_comm]
    have heq2 : (fun u => W (convMany ((acc ++ [x]) ++ List.replicate n7 7) u)) =
        (fun u => W (convMany (acc ++ List.replicate n7 7) (convWeightedStep (indLt x) u))) := by
      funext u; congr 1
      rw [List.append_assoc, convMany_append, convMany_append]
      change convMany acc (convWeightedStep (indLt x) (convMany (List.replicate n7 7) u)) = _
      rw [← convMany_step_comm, ← convMany_append]
    rw [heq1, heq2]

private lemma ieEvalFast5_eq_ieSumList (W : List ℕ → ℤ) (F : List ℕ → ℤ)
    (hF : ∀ ks : List ℕ, ks.length = 5 → ks.Pairwise (· ≤ ·) → (∀ x ∈ ks, x ≤ 7) →
      F ks = W (convMany ks [1]))
    (acc xs : List ℕ) (n7 : ℕ)
    (hlen : acc.length + n7 + xs.length = 5)
    (ha_sort : acc.Pairwise (· ≤ ·)) (ha_le : ∀ a ∈ acc, a ≤ 6)
    (hx_sort : xs.Pairwise (· ≤ ·)) (hx_le : ∀ x ∈ xs, x ≤ 6)
    (hax : ∀ a ∈ acc, ∀ x ∈ xs, a ≤ x) :
    ieEvalFast F acc n7 xs = ieSumList (fun u => W (convMany (acc ++ List.replicate n7 7) u)) xs := by
  induction xs generalizing acc n7 with
  | nil =>
    simp only [ieEvalFast, ieSumList]
    have hlen' : (acc ++ List.replicate n7 7).length = 5 := by simp; omega
    have ⟨hs, hl⟩ := pairwise_append_replicate7 acc n7 ha_sort ha_le
    exact hF (acc ++ List.replicate n7 7) hlen' hs hl
  | cons x xs ih =>
    simp only [ieEvalFast, ieSumList]
    obtain ⟨hx_head, hxs_sort⟩ := List.pairwise_cons.mp hx_sort
    have hx6 : x ≤ 6 := hx_le x List.mem_cons_self
    have hxs_le : ∀ y ∈ xs, y ≤ 6 := fun y hy => hx_le y (List.mem_cons_of_mem _ hy)
    have h1 := ih acc (n7 + 1) (by simp at hlen ⊢; omega) ha_sort ha_le hxs_sort hxs_le
      (fun a ha y hy => hax a ha y (List.mem_cons_of_mem _ hy))
    have ha'_sort : (acc ++ [x]).Pairwise (· ≤ ·) :=
      List.pairwise_append.mpr ⟨ha_sort, List.pairwise_singleton _ _,
        fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact hax a ha x List.mem_cons_self⟩
    have ha'_le : ∀ a ∈ acc ++ [x], a ≤ 6 := fun a ha => by
      rcases List.mem_append.mp ha with h | h
      · exact ha_le a h
      · rw [List.mem_singleton.mp h]; exact hx6
    have ha'_x : ∀ a ∈ acc ++ [x], ∀ y ∈ xs, a ≤ y := fun a ha y hy => by
      rcases List.mem_append.mp ha with h | h
      · exact hax a h y (List.mem_cons_of_mem _ hy)
      · rw [List.mem_singleton.mp h]; exact hx_head y hy
    have h2 := ih (acc ++ [x]) n7 (by simp at hlen ⊢; omega) ha'_sort ha'_le hxs_sort hxs_le ha'_x
    rw [h1, h2]
    have heq1 : (fun u => W (convMany (acc ++ List.replicate (n7 + 1) 7) u)) =
        (fun u => W (convMany (acc ++ List.replicate n7 7) (convWeightedStep (indLt 7) u))) := by
      funext u; congr 1
      rw [List.replicate_succ, convMany_append, convMany_append, convMany, ← convMany_step_comm]
    have heq2 : (fun u => W (convMany ((acc ++ [x]) ++ List.replicate n7 7) u)) =
        (fun u => W (convMany (acc ++ List.replicate n7 7) (convWeightedStep (indLt x) u))) := by
      funext u; congr 1
      rw [List.append_assoc, convMany_append, convMany_append]
      change convMany acc (convWeightedStep (indLt x) (convMany (List.replicate n7 7) u)) = _
      rw [← convMany_step_comm, ← convMany_append]
    rw [heq1, heq2]

/-! #### Fast Bilinear Weight & Kernel Verification of All 34 `e2NumVal` Entries -/

private def e2FA (Pa : List (List ℕ)) (Wbd : List ℕ) (at_ c1 : ℕ) : ℕ :=
  let ra := Pa.getD at_ []
  (List.range (13 - c1)).foldl (fun acc a1 =>
    let v := ra.getD a1 0
    if v == 0 then acc else acc + v * Wbd.getD (12 - c1 - a1) 0) 0

private def e2DotFA (Pa : List (List ℕ)) (Wbd : List ℕ) (uget : ℕ → ℕ) (at_ : ℕ) : ℕ :=
  let ra := Pa.getD at_ []
  if ra.isEmpty then 0
  else
    (List.range 13).foldl (fun acc c1 =>
      let uc := uget c1
      if uc == 0 then acc else acc + uc * e2FA Pa Wbd at_ c1) 0

private def e2Weight (Pa Pb : List (List ℕ)) (Wbd Wad Wd : List ℕ) (ct : ℕ) (uget : ℕ → ℕ) : ℤ :=
  (((List.range (13 - ct)).foldl (fun (acc : ℕ) at_ =>
    let fa := e2DotFA Pa Wbd uget at_
    if fa == 0 then acc
    else
      let g := (List.range (13 - ct - at_)).foldl (fun (acc2 : ℕ) bt =>
        let wd := Wd.getD (12 - ct - at_ - bt) 0
        if wd == 0 then acc2 else acc2 + wd * e2DotFA Pb Wad uget bt) 0
      acc + fa * g) 0 : ℕ) : ℤ)

private lemma e2FA_eq (Pa : List (List ℕ)) (Wbd : List ℕ) (at_ c1 : ℕ) :
    e2FA Pa Wbd at_ c1 =
      ∑ a1 ∈ Finset.range (13 - c1), (Pa.getD at_ []).getD a1 0 * Wbd.getD (12 - c1 - a1) 0 := by
  unfold e2FA
  have h1 : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a x => let v := (Pa.getD at_ []).getD x 0; if v == 0 then a else a + v * Wbd.getD (12 - c1 - x) 0) acc =
      l.foldl (fun a x => a + (Pa.getD at_ []).getD x 0 * Wbd.getD (12 - c1 - x) 0) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hv : (Pa.getD at_ []).getD x 0 == 0
      · have h0 : (Pa.getD at_ []).getD x 0 = 0 := beq_iff_eq.mp hv
        rw [if_pos hv, h0, zero_mul, add_zero]; exact ih acc
      · rw [if_neg hv]; exact ih _
  rw [h1, foldl_range_add, zero_add]

private lemma e2DotFA_eq (Pa : List (List ℕ)) (Wbd : List ℕ) (uget : ℕ → ℕ) (at_ : ℕ) :
    e2DotFA Pa Wbd uget at_ =
      ∑ c1 ∈ Finset.range 13, uget c1 * e2FA Pa Wbd at_ c1 := by
  unfold e2DotFA; dsimp only
  split_ifs with hemp
  · have hnil : Pa.getD at_ [] = [] := List.isEmpty_iff.mp hemp
    symm; refine Finset.sum_eq_zero fun c1 _ => ?_
    rw [e2FA_eq, hnil]; simp
  · have h1 : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun a x => let uc := uget x; if uc == 0 then a else a + uc * e2FA Pa Wbd at_ x) acc =
        l.foldl (fun a x => a + uget x * e2FA Pa Wbd at_ x) acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        by_cases hu : uget x == 0
        · have h0 : uget x = 0 := beq_iff_eq.mp hu
          rw [if_pos hu, h0, zero_mul, add_zero]; exact ih acc
        · rw [if_neg hu]; exact ih _
    rw [h1, foldl_range_add, zero_add]

private lemma e2Weight_eq (Pa Pb : List (List ℕ)) (Wbd Wad Wd : List ℕ) (ct : ℕ) (uget : ℕ → ℕ) :
    e2Weight Pa Pb Wbd Wad Wd ct uget =
      ((∑ at_ ∈ Finset.range (13 - ct),
        e2DotFA Pa Wbd uget at_ *
        ∑ bt ∈ Finset.range (13 - ct - at_),
          Wd.getD (12 - ct - at_ - bt) 0 * e2DotFA Pb Wad uget bt : ℕ) : ℤ) := by
  unfold e2Weight
  congr 1
  have hinner : ∀ at_ : ℕ,
      (List.range (13 - ct - at_)).foldl (fun (acc2 : ℕ) bt =>
        let wd := Wd.getD (12 - ct - at_ - bt) 0
        if wd == 0 then acc2 else acc2 + wd * e2DotFA Pb Wad uget bt) 0 =
      ∑ bt ∈ Finset.range (13 - ct - at_),
        Wd.getD (12 - ct - at_ - bt) 0 * e2DotFA Pb Wad uget bt := by
    intro at_
    have h1 : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun (a : ℕ) bt => let wd := Wd.getD (12 - ct - at_ - bt) 0;
          if wd == 0 then a else a + wd * e2DotFA Pb Wad uget bt) acc =
        l.foldl (fun (a : ℕ) bt => a + Wd.getD (12 - ct - at_ - bt) 0 * e2DotFA Pb Wad uget bt) acc := by
      intro l; induction l with
      | nil => intro acc; rfl
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        by_cases hw : Wd.getD (12 - ct - at_ - x) 0 == 0
        · have h0 : Wd.getD (12 - ct - at_ - x) 0 = 0 := beq_iff_eq.mp hw
          rw [if_pos hw, h0, zero_mul, add_zero]; exact ih acc
        · rw [if_neg hw]; exact ih _
    rw [h1, foldl_range_add, zero_add]
  have houter : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun (a : ℕ) at_ =>
        let fa := e2DotFA Pa Wbd uget at_
        if fa == 0 then a else
          let g := (List.range (13 - ct - at_)).foldl (fun (acc2 : ℕ) bt =>
            let wd := Wd.getD (12 - ct - at_ - bt) 0
            if wd == 0 then acc2 else acc2 + wd * e2DotFA Pb Wad uget bt) 0
          a + fa * g) acc =
      l.foldl (fun (a : ℕ) at_ => a + e2DotFA Pa Wbd uget at_ *
          ∑ bt ∈ Finset.range (13 - ct - at_),
            Wd.getD (12 - ct - at_ - bt) 0 * e2DotFA Pb Wad uget bt) acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons]
      by_cases hf : e2DotFA Pa Wbd uget x == 0
      · have h0 : e2DotFA Pa Wbd uget x = 0 := beq_iff_eq.mp hf
        rw [if_pos hf, h0, zero_mul, add_zero]; exact ih acc
      · rw [if_neg hf, hinner x]; exact ih _
  rw [houter, foldl_range_add, zero_add]

private def e2EvalLe4 (Pa Pb : List (List ℕ)) (Wbd Wad Wd : List ℕ) (c : ℕ) : ℤ :=
  (List.range 13).foldl (fun acc ct =>
    acc + ((sortedBucketsLit c ct).map (fun p =>
      (p.2 : ℤ) * ieEvalFast (fun ks => e2Weight Pa Pb Wbd Wad Wd ct (uVecGet ks)) [] 0 p.1)).sum) 0

private def checkAllE2_le4 : Bool :=
  let Ps := [[[1]], wpLit1, wpLit2, wpLit3, wpLit4, wpLit5]
  let Ws := [wordCntRow 0, wordCntRow 1, wordCntRow 2, wordCntRow 3, wordCntRow 4, wordCntRow 5]
  (List.finRange 6).all fun a =>
    (List.finRange 6).all fun b =>
      (List.finRange 5).all fun c =>
        if a.val ≤ b.val ∧ a.val + b.val + c.val ≤ 5 then
          let d := 5 - a.val - b.val - c.val
          e2EvalLe4 (Ps.getD a.val []) (Ps.getD b.val [])
            (Ws.getD (b.val + d) []) (Ws.getD (a.val + d) []) (Ws.getD d []) c.val ==
            (e2NumVal a.val b.val c.val : ℤ)
        else true

private theorem checkAllE2_le4_true : checkAllE2_le4 = true := by
  decide +kernel

private theorem checkE2_005 :
    ((sortedBucketsLit 5 12).map (fun p =>
      (p.2 : ℤ) * ieEvalFast (fun ks => let v := (uVec5Fast ks : ℤ); v * v) [] 0 p.1)).sum =
      (e2NumVal 0 0 5 : ℤ) := by
  decide +kernel

/-! #### General Coordinate Permutation on `wordSet m s` and `sum_e2_canonical` -/

private lemma sum_wordSet_perm_gen (m s : ℕ) (σ : Equiv.Perm (Fin m)) (f : (Fin m → Fin 7) → ℕ) :
    ∑ v ∈ wordSet m s, f (v ∘ σ) = ∑ v ∈ wordSet m s, f v := by
  refine Finset.sum_bij (fun v _ => v ∘ σ) ?_ ?_ ?_ ?_
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [Function.comp_apply]
    rw [Fintype.sum_equiv σ (fun i => (v (σ i)).val) (fun j => (v j).val) (fun _ => rfl)]
    exact (Finset.mem_filter.mp hv).2
  · intro v₁ _ v₂ _ h
    funext i
    have := congrFun h (σ.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
  · intro w hw
    refine ⟨w ∘ σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only [Function.comp_apply]
      rw [Fintype.sum_equiv σ.symm (fun i => (w (σ.symm i)).val) (fun j => (w j).val) (fun _ => rfl)]
      exact (Finset.mem_filter.mp hw).2
    · funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · intro _ _; rfl

private lemma foldl_range_add_int (n : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc i => acc + f i) init =
      init + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]
    simp; ring

private theorem wordPairDP_0_eq : wordPairDP 0 = [[1]] := rfl

private lemma wordCntRow_getD (m s : ℕ) (_hs : s ≤ 12) :
    (wordCntRow m).getD s 0 = wordCnt m s := rfl

section SumE2
attribute [local irreducible] wordSet wordPairDP wordCntRow e2FA wordCnt

/-- Exact `E2` canonical word-triple sum equals `e2NumVal a b c` for all 34 symmetry classes! -/
theorem sum_e2_canonical (a b c : ℕ) (hab : a ≤ b) (hsum : a + b + c ≤ 5) :
    (∑ t ∈ wordSet 5 12, ∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
      if (∀ i : Fin 5, i.val < c → t i ≤ max (w1 i) (w2 i)) ∧
         (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a → t i ≤ w1 i) ∧
         (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b → t i ≤ w2 i)
      then 1 else 0) = e2NumVal a b c := by
  apply Int.ofNat.inj
  change ((_ : ℕ) : ℤ) = (e2NumVal a b c : ℤ)
  by_cases hc5 : c = 5
  · -- Case `c = 5` (`a = 0, b = 0`): use `checkE2_005`!
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hc5; subst ha0; subst hb0
    rw [← checkE2_005]
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_sum]
    have hinner : ∀ t ∈ wordSet 5 12,
        (∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
          ((if (∀ i : Fin 5, i.val < 5 → t i ≤ max (w1 i) (w2 i)) ∧
               (∀ i : Fin 5, 5 ≤ i.val ∧ i.val < 5 + 0 → t i ≤ w1 i) ∧
               (∀ i : Fin 5, 5 + 0 ≤ i.val ∧ i.val < 5 + 0 + 0 → t i ≤ w2 i)
            then 1 else 0 : ℕ) : ℤ)) =
        ieSumList (fun u => ((u.getD 12 0 : ℤ) * (u.getD 12 0 : ℤ)))
          (sortList (List.ofFn (fun i : Fin 5 => (t i).val))) := by
      intro t _
      have hsimp : ∀ w1 w2 : Fin 5 → Fin 7,
          ((if (∀ i : Fin 5, i.val < 5 → t i ≤ max (w1 i) (w2 i)) ∧
               (∀ i : Fin 5, 5 ≤ i.val ∧ i.val < 5 + 0 → t i ≤ w1 i) ∧
               (∀ i : Fin 5, 5 + 0 ≤ i.val ∧ i.val < 5 + 0 + 0 → t i ≤ w2 i)
            then 1 else 0 : ℕ) : ℤ) =
          if ∀ i : Fin 5, t i ≤ max (w1 i) (w2 i) then (1 : ℤ) else 0 := by
        intro w1 w2
        have hiff : ((∀ i : Fin 5, i.val < 5 → t i ≤ max (w1 i) (w2 i)) ∧
            (∀ i : Fin 5, 5 ≤ i.val ∧ i.val < 5 + 0 → t i ≤ w1 i) ∧
            (∀ i : Fin 5, 5 + 0 ≤ i.val ∧ i.val < 5 + 0 + 0 → t i ≤ w2 i)) ↔
            (∀ i : Fin 5, t i ≤ max (w1 i) (w2 i)) := by
          constructor
          · intro h i; exact h.1 i i.isLt
          · intro h; exact ⟨fun i _ => h i, fun i hi => by omega, fun i hi => by omega⟩
        by_cases hp : ∀ i : Fin 5, t i ≤ max (w1 i) (w2 i)
        · rw [if_pos (hiff.mpr hp), if_pos hp]; rfl
        · rw [if_neg (mt hiff.mp hp), if_neg hp]; rfl
      simp_rw [hsimp, ie_max_prod 5 t]
      rw [Finset.sum_comm]
      trans (∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ S.card *
          ((wordProdDP 5 (fun i => indLt (if i ∈ S then (t i).val else 7))).getD 12 0 : ℤ) *
          ((wordProdDP 5 (fun i => indLt (if i ∈ S then (t i).val else 7))).getD 12 0 : ℤ))
      · trans (∑ w1 ∈ wordSet 5 12, ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset,
            ∑ w2 ∈ wordSet 5 12, (-1 : ℤ) ^ S.card *
              (∏ i : Fin 5, if i ∈ S then (if w1 i < t i then (1 : ℤ) else 0) else 1) *
              (∏ i : Fin 5, if i ∈ S then (if w2 i < t i then (1 : ℤ) else 0) else 1))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w1 _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hDP : ∀ (u : Fin 5 → Fin 7),
              (∏ i : Fin 5, if i ∈ S then (if u i < t i then (1 : ℤ) else 0) else 1) =
              ((∏ i : Fin 5, indLt (if i ∈ S then (t i).val else 7) (u i) : ℕ) : ℤ) := by
            intro u; rw [Nat.cast_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            unfold indLt
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              by_cases hlt : u i < t i
              · have hlt' : (u i).val < (t i).val := hlt
                simp [hlt, hlt']
              · have hlt' : ¬((u i).val < (t i).val) := hlt
                simp [hlt, hlt']
            · simp only [hi, ↓reduceIte, (u i).isLt]; rfl
          simp_rw [hDP, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
            ← wordProdDP_getD 5 (fun i => indLt (if i ∈ S then (t i).val else 7)) 12 le_rfl]
      · rw [ieSumList_sortList, ← ieSumList_fin 5 t (fun u => ((u.getD 12 0 : ℤ) * (u.getD 12 0 : ℤ)))]
        refine Finset.sum_congr rfl fun S _ => by ring
    rw [Finset.sum_congr rfl hinner]
    let W5 : List ℕ → ℤ := fun u => (u.getD 12 0 : ℤ) * (u.getD 12 0 : ℤ)
    change ∑ t ∈ wordSet 5 12, ieSumList W5 (sortList (List.ofFn (fun i : Fin 5 => (t i).val))) = _
    rw [sum_wordSet_eq_enumWords 5 12 (fun l => ieSumList W5 (sortList l)),
        ← groupSorted_sum (enumWords 5 12) (ieSumList W5), groupSorted_eq_lit_5_12]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    congr 1
    have hval := List.all_eq_true.mp sortedBucketsLit_valid_5_12 p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨hlen, hs6⟩ := hval
    obtain ⟨hpw, hle6⟩ := isSortedLe6_spec p.1 hs6
    symm
    exact ieEvalFast5_eq_ieSumList W5 (fun ks => let v := (uVec5Fast ks : ℤ); v * v)
      (fun ks hl hs h7 => by dsimp only; rw [uVec5Fast_eq ks hl hs h7])
      [] p.1 0 (by simpa using hlen) List.Pairwise.nil (fun _ h => by simp at h)
      hpw hle6 (fun _ h => by simp at h)
  · -- Case `c ≤ 4` (33 classes): factor out `A, B, D`, reduce to `checkAllE2_le4_true`!
    have hc4 : c < 5 := by omega
    let d := 5 - a - b - c
    have hP : ∀ i : Fin 6, ([[[1]], wpLit1, wpLit2, wpLit3, wpLit4, wpLit5]).getD i.val [] =
        wordPairDP i.val := by
      intro i; fin_cases i
      · exact wordPairDP_0_eq.symm
      · exact wordPairDP_1_eq.symm
      · exact wordPairDP_2_eq.symm
      · exact wordPairDP_3_eq.symm
      · exact wordPairDP_4_eq.symm
      · exact wordPairDP_5_eq.symm
    have hW : ∀ i : Fin 6, ([wordCntRow 0, wordCntRow 1, wordCntRow 2, wordCntRow 3,
        wordCntRow 4, wordCntRow 5]).getD i.val [] = wordCntRow i.val := by
      intro i; fin_cases i <;> rfl
    have hall := checkAllE2_le4_true
    unfold checkAllE2_le4 at hall
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
    have hchk := hall ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc4⟩
    rw [if_pos ⟨hab, hsum⟩, beq_iff_eq] at hchk
    dsimp only at hchk
    rw [hP ⟨a, by omega⟩, hP ⟨b, by omega⟩,
        hW ⟨b + d, by omega⟩, hW ⟨a + d, by omega⟩, hW ⟨d, by omega⟩] at hchk
    rw [← hchk]
    -- Step 1: Factor the triple sum on `wordSet 5 12` by splitting `(C, A, B, D)`
    have hfactor : (∑ t ∈ wordSet 5 12, ∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
        if (∀ i : Fin 5, i.val < c → t i ≤ max (w1 i) (w2 i)) ∧
           (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a → t i ≤ w1 i) ∧
           (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b → t i ≤ w2 i)
        then 1 else 0) =
      ∑ ct ∈ Finset.range 13, ∑ tC ∈ wordSet c ct,
        ∑ at_ ∈ Finset.range (13 - ct), ∑ bt ∈ Finset.range (13 - ct - at_),
          wordCnt d (12 - ct - at_ - bt) *
          ∑ c1 ∈ Finset.range 13, ∑ c2 ∈ Finset.range 13,
            (∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
              if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0) *
            e2FA (wordPairDP a) (wordCntRow (b + d)) at_ c1 *
            e2FA (wordPairDP b) (wordCntRow (a + d)) bt c2 := by
      -- Define block-swap permutation on `Fin (5 - c)` moving `[a..a+b-1]` to `[0..b-1]`
      let rotAB : Equiv.Perm (Fin (5 - c)) :=
        { toFun := fun j =>
            if h1 : j.val < b then ⟨a + j.val, by omega⟩
            else if h2 : j.val < a + b then ⟨j.val - b, by omega⟩
            else j
          invFun := fun j =>
            if h1 : j.val < a then ⟨b + j.val, by omega⟩
            else if h2 : j.val < a + b then ⟨j.val - a, by omega⟩
            else j
          left_inv := fun j => by
            dsimp only
            by_cases h1 : j.val < b
            · simp only [h1, ↓reduceDIte, show ¬(a + j.val < a) by omega, show a + j.val < a + b by omega]
              exact Fin.ext (by dsimp; omega)
            · by_cases h2 : j.val < a + b
              · simp only [h1, h2, ↓reduceDIte, show j.val - b < a by omega]
                exact Fin.ext (by dsimp; omega)
              · simp only [h1, h2, ↓reduceDIte, show ¬(j.val < a) by omega]
          right_inv := fun j => by
            dsimp only
            by_cases h1 : j.val < a
            · simp only [h1, ↓reduceDIte, show ¬(b + j.val < b) by omega, show b + j.val < a + b by omega]
              exact Fin.ext (by dsimp; omega)
            · by_cases h2 : j.val < a + b
              · simp only [h1, h2, ↓reduceDIte, show j.val - a < b by omega]
                exact Fin.ext (by dsimp; omega)
              · simp only [h1, h2, ↓reduceDIte, show ¬(j.val < b) by omega] }
      -- Helper for inner `w1` sum given `(tC, tA)`
      have hw1_sum : ∀ (tC : Fin c → Fin 7) (tA : Fin a → Fin 7)
          (P : (Fin c → Fin 7) → ℕ),
          (∑ w1 ∈ wordSet 5 12,
            (if ∀ i : Fin a, tA i ≤ w1 ⟨c + i.val, by omega⟩ then 1 else 0) *
            P (fun i : Fin c => w1 ⟨i.val, by omega⟩)) =
          ∑ c1 ∈ Finset.range 13,
            (∑ w1C ∈ wordSet c c1, P w1C) *
            (∑ a1 ∈ Finset.range (13 - c1),
              (∑ w1A ∈ wordSet a a1, if ∀ i : Fin a, tA i ≤ w1A i then 1 else 0) *
              wordCnt (b + d) (12 - c1 - a1)) := by
        intro tC tA P
        rw [sum_wordSet_split_gen 5 c (by omega) 12]
        refine Finset.sum_congr rfl fun c1 hc1 => ?_
        have hc1_12 : c1 ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc1)
        have hinner1 : ∀ w1C ∈ wordSet c c1,
            (∑ w1r ∈ wordSet (5 - c) (12 - c1),
              (if ∀ i : Fin a, tA i ≤
                (if hi : (⟨c + i.val, by omega⟩ : Fin 5).val < c then w1C ⟨_, hi⟩
                 else w1r ⟨(c + i.val) - c, by omega⟩) then 1 else 0) *
              P (fun i : Fin c => if hi : (⟨i.val, by omega⟩ : Fin 5).val < c then w1C ⟨_, hi⟩
                 else w1r ⟨i.val - c, by omega⟩)) =
            P w1C * ∑ a1 ∈ Finset.range (13 - c1),
              (∑ w1A ∈ wordSet a a1, if ∀ i : Fin a, tA i ≤ w1A i then 1 else 0) *
              wordCnt (b + d) (12 - c1 - a1) := by
          intro w1C _
          have hAeq : ∀ w1r : Fin (5 - c) → Fin 7,
              (∀ i : Fin a, tA i ≤ (if hi : (⟨c + i.val, by omega⟩ : Fin 5).val < c then w1C ⟨_, hi⟩
                else w1r ⟨(c + i.val) - c, by omega⟩)) ↔
              (∀ i : Fin a, tA i ≤ w1r ⟨i.val, by omega⟩) := by
            intro w1r; refine forall_congr' fun i => ?_
            simp only [show ¬(c + i.val < c) by omega, ↓reduceDIte]
            have : (⟨c + i.val - c, by omega⟩ : Fin (5 - c)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]
          trans (P w1C * ∑ w1r ∈ wordSet (5 - c) (12 - c1),
              if ∀ i : Fin a, tA i ≤ w1r ⟨i.val, by omega⟩ then 1 else 0)
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w1r _ => ?_
            have hp : (fun i : Fin c => if hi : i.val < c then w1C ⟨i.val, hi⟩ else w1r ⟨i.val - c, by omega⟩) = w1C := by
              funext i; simp [i.isLt]
            rw [hp, mul_comm]; congr 1; exact if_congr (hAeq w1r) rfl rfl
          · congr 1
            rw [sum_wordSet_split_gen (5 - c) a (by omega) (12 - c1)]
            rw [show 12 - c1 + 1 = 13 - c1 by omega]
            refine Finset.sum_congr rfl fun a1 ha1 => ?_
            have hconst : ∀ w1A ∈ wordSet a a1,
                (∑ w1bd ∈ wordSet (5 - c - a) (12 - c1 - a1),
                  if ∀ i : Fin a, tA i ≤ (if hi : i.val < a then w1A ⟨i.val, hi⟩
                    else w1bd ⟨i.val - a, by omega⟩) then 1 else 0) =
                (if ∀ i : Fin a, tA i ≤ w1A i then 1 else 0) * wordCnt (b + d) (12 - c1 - a1) := by
              intro w1A _
              have hcongr : ∀ w1bd ∈ wordSet (5 - c - a) (12 - c1 - a1),
                  (if ∀ i : Fin a, tA i ≤ (if hi : i.val < a then w1A ⟨i.val, hi⟩
                    else w1bd ⟨i.val - a, by omega⟩) then 1 else 0) =
                  (if ∀ i : Fin a, tA i ≤ w1A i then 1 else 0) := by
                intro w1bd _; congr 1; apply propext
                refine forall_congr' fun i => by simp [i.isLt]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm,
                  show 5 - c - a = b + d by omega, card_wordSet]
            rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        rw [Finset.sum_congr rfl hinner1, ← Finset.sum_mul]
      -- Helper for inner `w2` sum given `(tC, tB)` using `rotAB`
      have hw2_sum : ∀ (tB : Fin b → Fin 7) (Q : (Fin c → Fin 7) → ℕ),
          (∑ w2 ∈ wordSet 5 12,
            (if ∀ i : Fin b, tB i ≤ w2 ⟨c + a + i.val, by omega⟩ then 1 else 0) *
            Q (fun i : Fin c => w2 ⟨i.val, by omega⟩)) =
          ∑ c2 ∈ Finset.range 13,
            (∑ w2C ∈ wordSet c c2, Q w2C) *
            (∑ b2 ∈ Finset.range (13 - c2),
              (∑ w2B ∈ wordSet b b2, if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) *
              wordCnt (a + d) (12 - c2 - b2)) := by
        intro tB Q
        rw [sum_wordSet_split_gen 5 c (by omega) 12]
        refine Finset.sum_congr rfl fun c2 hc2 => ?_
        have hc2_12 : c2 ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc2)
        have hinner2 : ∀ w2C ∈ wordSet c c2,
            (∑ w2r ∈ wordSet (5 - c) (12 - c2),
              (if ∀ i : Fin b, tB i ≤
                (if hi : (⟨c + a + i.val, by omega⟩ : Fin 5).val < c then w2C ⟨_, hi⟩
                 else w2r ⟨(c + a + i.val) - c, by omega⟩) then 1 else 0) *
              Q (fun i : Fin c => if hi : (⟨i.val, by omega⟩ : Fin 5).val < c then w2C ⟨_, hi⟩
                 else w2r ⟨i.val - c, by omega⟩)) =
            Q w2C * ∑ b2 ∈ Finset.range (13 - c2),
              (∑ w2B ∈ wordSet b b2, if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) *
              wordCnt (a + d) (12 - c2 - b2) := by
          intro w2C _
          trans (Q w2C * ∑ w2r ∈ wordSet (5 - c) (12 - c2),
              if ∀ i : Fin b, tB i ≤ w2r ⟨a + i.val, by omega⟩ then 1 else 0)
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w2r _ => ?_
            have hq : (fun i : Fin c => if hi : i.val < c then w2C ⟨i.val, hi⟩ else w2r ⟨i.val - c, by omega⟩) = w2C := by
              funext i; simp [i.isLt]
            rw [hq, mul_comm]; congr 1
            refine if_congr (forall_congr' fun i => ?_) rfl rfl
            simp only [show ¬(c + a + i.val < c) by omega, ↓reduceDIte]
            have : (⟨c + a + i.val - c, by omega⟩ : Fin (5 - c)) = ⟨a + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]
          · congr 1
            rw [← sum_wordSet_perm_gen (5 - c) (12 - c2) rotAB.symm]
            have hrot : ∀ w2r : Fin (5 - c) → Fin 7,
                (∀ i : Fin b, tB i ≤ (w2r ∘ rotAB.symm) ⟨a + i.val, by omega⟩) ↔
                (∀ i : Fin b, tB i ≤ w2r ⟨i.val, by omega⟩) := by
              intro w2r; refine forall_congr' fun i => ?_
              have hmap : rotAB.symm ⟨a + i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
                change ((if h1 : a + i.val < a then ⟨b + (a + i.val), by omega⟩
                  else if h2 : a + i.val < a + b then ⟨(a + i.val) - a, by omega⟩
                  else ⟨a + i.val, by omega⟩) : Fin (5 - c)) = ⟨i.val, by omega⟩
                simp only [show ¬(a + i.val < a) by omega, show a + i.val < a + b by omega, ↓reduceDIte]
                exact Fin.ext (by dsimp; omega)
              simp only [Function.comp_apply, hmap]
            have hcong : ∑ w2r ∈ wordSet (5 - c) (12 - c2),
                (if ∀ i : Fin b, tB i ≤ (w2r ∘ rotAB.symm) ⟨a + i.val, by omega⟩ then 1 else 0) =
                ∑ w2r ∈ wordSet (5 - c) (12 - c2),
                (if ∀ i : Fin b, tB i ≤ w2r ⟨i.val, by omega⟩ then 1 else 0) :=
              Finset.sum_congr rfl fun w2r _ => if_congr (hrot w2r) rfl rfl
            rw [hcong, sum_wordSet_split_gen (5 - c) b (by omega) (12 - c2),
                show 12 - c2 + 1 = 13 - c2 by omega]
            refine Finset.sum_congr rfl fun b2 _ => ?_
            have hconst : ∀ w2B ∈ wordSet b b2,
                (∑ w2ad ∈ wordSet (5 - c - b) (12 - c2 - b2),
                  if ∀ i : Fin b, tB i ≤ (if hi : i.val < b then w2B ⟨i.val, hi⟩
                    else w2ad ⟨i.val - b, by omega⟩) then 1 else 0) =
                (if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) * wordCnt (a + d) (12 - c2 - b2) := by
              intro w2B _
              have hcongr : ∀ w2ad ∈ wordSet (5 - c - b) (12 - c2 - b2),
                  (if ∀ i : Fin b, tB i ≤ (if hi : i.val < b then w2B ⟨i.val, hi⟩
                    else w2ad ⟨i.val - b, by omega⟩) then 1 else 0) =
                  (if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) := by
                intro w2ad _; congr 1; apply propext
                refine forall_congr' fun i => by simp [i.isLt]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm,
                  show 5 - c - b = a + d by omega, card_wordSet]
            rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
        rw [Finset.sum_congr rfl hinner2, ← Finset.sum_mul]
      -- Now split `t` into `(C, A, B, D)` and apply `hw1_sum` + `hw2_sum`!
      rw [sum_wordSet_split_gen 5 c (by omega) 12]
      refine Finset.sum_congr rfl fun ct hct => ?_
      have hct12 : ct ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hct)
      refine Finset.sum_congr rfl fun tC _ => ?_
      rw [sum_wordSet_split_gen (5 - c) a (by omega) (12 - ct), show 12 - ct + 1 = 13 - ct by omega]
      refine Finset.sum_congr rfl fun at_ hat => ?_
      have hat12 : at_ ≤ 12 - ct := by have := Finset.mem_range.mp hat; omega
      have hsplit_tA : ∀ tA ∈ wordSet a at_,
          (∑ tbd ∈ wordSet (5 - c - a) (12 - ct - at_),
            ∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
              if (∀ i : Fin 5, i.val < c →
                    (if hi : i.val < c then tC ⟨i.val, hi⟩
                     else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                           else tbd ⟨i.val - c - a, by omega⟩)) ≤ max (w1 i) (w2 i)) ∧
                 (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a →
                    (if hi : i.val < c then tC ⟨i.val, hi⟩
                     else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                           else tbd ⟨i.val - c - a, by omega⟩)) ≤ w1 i) ∧
                 (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b →
                    (if hi : i.val < c then tC ⟨i.val, hi⟩
                     else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                           else tbd ⟨i.val - c - a, by omega⟩)) ≤ w2 i)
              then 1 else 0) =
          ∑ bt ∈ Finset.range (13 - ct - at_),
            wordCnt d (12 - ct - at_ - bt) *
            ∑ c1 ∈ Finset.range 13, ∑ c2 ∈ Finset.range 13,
              (∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
                if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0) *
              (∑ a1 ∈ Finset.range (13 - c1),
                (∑ w1A ∈ wordSet a a1, if ∀ i : Fin a, tA i ≤ w1A i then 1 else 0) *
                wordCnt (b + d) (12 - c1 - a1)) *
              e2FA (wordPairDP b) (wordCntRow (a + d)) bt c2 := by
        intro tA _
        rw [sum_wordSet_split_gen (5 - c - a) b (by omega) (12 - ct - at_),
            show 12 - ct - at_ + 1 = 13 - ct - at_ by omega]
        refine Finset.sum_congr rfl fun bt hbt => ?_
        have hbt12 : bt ≤ 12 - ct - at_ := by have := Finset.mem_range.mp hbt; omega
        have hconst_tD : ∀ tB ∈ wordSet b bt,
            (∑ tD ∈ wordSet (5 - c - a - b) (12 - ct - at_ - bt),
              ∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
                if (∀ i : Fin 5, i.val < c →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ max (w1 i) (w2 i)) ∧
                   (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ w1 i) ∧
                   (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ w2 i)
                then 1 else 0) =
            wordCnt d (12 - ct - at_ - bt) *
            ∑ c1 ∈ Finset.range 13, ∑ c2 ∈ Finset.range 13,
              (∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
                if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0) *
              (∑ a1 ∈ Finset.range (13 - c1),
                (∑ w1A ∈ wordSet a a1, if ∀ i : Fin a, tA i ≤ w1A i then 1 else 0) *
                wordCnt (b + d) (12 - c1 - a1)) *
              (∑ b2 ∈ Finset.range (13 - c2),
                (∑ w2B ∈ wordSet b b2, if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) *
                wordCnt (a + d) (12 - c2 - b2)) := by
          intro tB _
          have hind : ∀ tD ∈ wordSet (5 - c - a - b) (12 - ct - at_ - bt),
              (∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
                if (∀ i : Fin 5, i.val < c →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ max (w1 i) (w2 i)) ∧
                   (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ w1 i) ∧
                   (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ w2 i)
                then 1 else 0) =
              ∑ c1 ∈ Finset.range 13, ∑ c2 ∈ Finset.range 13,
                (∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
                  if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0) *
                (∑ a1 ∈ Finset.range (13 - c1),
                  (∑ w1A ∈ wordSet a a1, if ∀ i : Fin a, tA i ≤ w1A i then 1 else 0) *
                  wordCnt (b + d) (12 - c1 - a1)) *
                (∑ b2 ∈ Finset.range (13 - c2),
                  (∑ w2B ∈ wordSet b b2, if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) *
                  wordCnt (a + d) (12 - c2 - b2)) := by
            intro tD _
            have hrew : ∀ w1 w2 : Fin 5 → Fin 7,
                (if (∀ i : Fin 5, i.val < c →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ max (w1 i) (w2 i)) ∧
                   (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ w1 i) ∧
                   (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b →
                      (if hi : i.val < c then tC ⟨i.val, hi⟩
                       else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                             else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                                   else tD ⟨i.val - c - a - b, by omega⟩))) ≤ w2 i)
                then 1 else 0) =
                (if ∀ i : Fin a, tA i ≤ w1 ⟨c + i.val, by omega⟩ then 1 else 0) *
                ((if ∀ i : Fin b, tB i ≤ w2 ⟨c + a + i.val, by omega⟩ then 1 else 0) *
                 (if ∀ i : Fin c, tC i ≤ max (w1 ⟨i.val, by omega⟩) (w2 ⟨i.val, by omega⟩) then 1 else 0)) := by
              intro w1 w2
              let tv : Fin 5 → Fin 7 := fun i =>
                if hi : i.val < c then tC ⟨i.val, hi⟩
                else (if hi2 : i.val - c < a then tA ⟨i.val - c, hi2⟩
                      else (if hi3 : i.val - c - a < b then tB ⟨i.val - c - a, hi3⟩
                            else tD ⟨i.val - c - a - b, by omega⟩))
              have hC : (∀ i : Fin 5, i.val < c → tv i ≤ max (w1 i) (w2 i)) ↔
                    (∀ i : Fin c, tC i ≤ max (w1 ⟨i.val, by omega⟩) (w2 ⟨i.val, by omega⟩)) := by
                constructor
                · intro h i; simpa only [tv, i.isLt, ↓reduceDIte] using h ⟨i.val, by omega⟩ i.isLt
                · intro h i hi; simpa only [tv, hi, ↓reduceDIte] using h ⟨i.val, hi⟩
              have hA : (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a → tv i ≤ w1 i) ↔
                    (∀ i : Fin a, tA i ≤ w1 ⟨c + i.val, by omega⟩) := by
                constructor
                · intro h i
                  have h' := h ⟨c + i.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
                  simp only [tv, show ¬(c + i.val < c) by omega, show c + i.val - c < a by omega, ↓reduceDIte] at h'
                  have he : (⟨c + i.val - c, by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
                  rwa [he] at h'
                · intro h i ⟨h1, h2⟩
                  simp only [tv, show ¬(i.val < c) by omega, show i.val - c < a by omega, ↓reduceDIte]
                  have he : (⟨c + (i.val - c), by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
                  simpa only [he] using h ⟨i.val - c, by omega⟩
              have hB : (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b → tv i ≤ w2 i) ↔
                    (∀ i : Fin b, tB i ≤ w2 ⟨c + a + i.val, by omega⟩) := by
                constructor
                · intro h i
                  have h' := h ⟨c + a + i.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
                  simp only [tv, show ¬(c + a + i.val < c) by omega,
                    show ¬(c + a + i.val - c < a) by omega,
                    show c + a + i.val - c - a < b by omega, ↓reduceDIte] at h'
                  have he : (⟨c + a + i.val - c - a, by omega⟩ : Fin b) = i := Fin.ext (by dsimp; omega)
                  rwa [he] at h'
                · intro h i ⟨h1, h2⟩
                  simp only [tv, show ¬(i.val < c) by omega, show ¬(i.val - c < a) by omega,
                    show i.val - c - a < b by omega, ↓reduceDIte]
                  have he : (⟨c + a + (i.val - c - a), by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
                  simpa only [he] using h ⟨i.val - c - a, by omega⟩
              by_cases pC : ∀ i : Fin c, tC i ≤ max (w1 ⟨i.val, by omega⟩) (w2 ⟨i.val, by omega⟩)
              · by_cases pA : ∀ i : Fin a, tA i ≤ w1 ⟨c + i.val, by omega⟩
                · by_cases pB : ∀ i : Fin b, tB i ≤ w2 ⟨c + a + i.val, by omega⟩
                  · rw [if_pos ⟨hC.mpr pC, hA.mpr pA, hB.mpr pB⟩, if_pos pA, if_pos pB, if_pos pC]
                  · rw [if_neg (fun h => pB (hB.mp h.2.2)), if_pos pA, if_neg pB]; norm_num
                · rw [if_neg (fun h => pA (hA.mp h.2.1)), if_neg pA]; norm_num
              · rw [if_neg (fun h => pC (hC.mp h.1)), if_neg pC]; simp
            have hstep1 : (∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
                (if ∀ i : Fin a, tA i ≤ w1 ⟨c + i.val, by omega⟩ then 1 else 0) *
                ((if ∀ i : Fin b, tB i ≤ w2 ⟨c + a + i.val, by omega⟩ then 1 else 0) *
                 (if ∀ i : Fin c, tC i ≤ max (w1 ⟨i.val, by omega⟩) (w2 ⟨i.val, by omega⟩) then 1 else 0))) =
                ∑ w1 ∈ wordSet 5 12,
                  (if ∀ i : Fin a, tA i ≤ w1 ⟨c + i.val, by omega⟩ then 1 else 0) *
                  ∑ c2 ∈ Finset.range 13,
                    (∑ w2C ∈ wordSet c c2,
                      if ∀ i : Fin c, tC i ≤ max (w1 ⟨i.val, by omega⟩) (w2C i) then 1 else 0) *
                    (∑ b2 ∈ Finset.range (13 - c2),
                      (∑ w2B ∈ wordSet b b2, if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) *
                      wordCnt (a + d) (12 - c2 - b2)) := by
              refine Finset.sum_congr rfl fun w1 _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              exact hw2_sum tB (fun w2C => if ∀ i : Fin c, tC i ≤ max (w1 ⟨i.val, by omega⟩) (w2C i) then 1 else 0)
            rw [Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => hrew w1 w2, hstep1]
            rw [hw1_sum tC tA (fun w1C => ∑ c2 ∈ Finset.range 13,
              (∑ w2C ∈ wordSet c c2, if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0) *
              (∑ b2 ∈ Finset.range (13 - c2),
                (∑ w2B ∈ wordSet b b2, if ∀ i : Fin b, tB i ≤ w2B i then 1 else 0) *
                wordCnt (a + d) (12 - c2 - b2)))]
            refine Finset.sum_congr rfl fun c1 _ => ?_
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c2 _ => ?_
            rw [← Finset.sum_mul]; ring
          rw [Finset.sum_congr rfl hind, Finset.sum_const, smul_eq_mul,
              show 5 - c - a - b = d by omega, card_wordSet]
        rw [Finset.sum_congr rfl hconst_tD, ← Finset.mul_sum]
        refine congrArg (wordCnt d (12 - ct - at_ - bt) * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c2 hc2 => ?_
        have hc2_12 : c2 ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc2)
        rw [← Finset.mul_sum]
        refine congrArg₂ (· * ·) rfl ?_
        rw [e2FA_eq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b2 hb2 => ?_
        have hb2_12 : b2 ≤ 12 - c2 := by have := Finset.mem_range.mp hb2; omega
        rw [← Finset.sum_mul]
        refine congrArg₂ (· * ·) ?_ (wordCntRow_getD (a + d) (12 - c2 - b2) (by omega)).symm
        change _ = pairLeCnt b bt b2
        rw [pairLeCnt_spec b bt b2 (by omega) (by omega)]
      rw [Finset.sum_congr rfl hsplit_tA, Finset.sum_comm]
      refine Finset.sum_congr rfl fun bt _ => ?_
      rw [← Finset.mul_sum]
      refine congrArg (wordCnt d (12 - ct - at_ - bt) * ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 hc1 => ?_
      have hc1_12 : c1 ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc1)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
      rw [e2FA_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha1_12 : a1 ≤ 12 - c1 := by have := Finset.mem_range.mp ha1; omega
      rw [← Finset.sum_mul]
      refine congrArg₂ (· * ·) ?_ (wordCntRow_getD (b + d) (12 - c1 - a1) (by omega)).symm
      change _ = pairLeCnt a at_ a1
      rw [pairLeCnt_spec a at_ a1 (by omega) (by omega)]
    -- Step 2: Apply `ie_max_prod` inside `hfactor` and reduce to `e2EvalLe4`!
    rw [hfactor]
    unfold e2EvalLe4
    rw [foldl_range_add_int, zero_add, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ct hct => ?_
    have hct12 : ct ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hct)
    rw [Nat.cast_sum]
    let Wct : List ℕ → ℤ := fun u =>
      e2Weight (wordPairDP a) (wordPairDP b) (wordCntRow (b + d)) (wordCntRow (a + d))
        (wordCntRow d) ct (fun s => u.getD s 0)
    have htC_eq : ∀ tC ∈ wordSet c ct,
        ((∑ at_ ∈ Finset.range (13 - ct), ∑ bt ∈ Finset.range (13 - ct - at_),
          wordCnt d (12 - ct - at_ - bt) *
          ∑ c1 ∈ Finset.range 13, ∑ c2 ∈ Finset.range 13,
            (∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
              if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0) *
            e2FA (wordPairDP a) (wordCntRow (b + d)) at_ c1 *
            e2FA (wordPairDP b) (wordCntRow (a + d)) bt c2 : ℕ) : ℤ) =
        ieSumList Wct (sortList (List.ofFn (fun i : Fin c => (tC i).val))) := by
      intro tC _
      rw [ieSumList_sortList, ← ieSumList_fin c tC Wct]
      -- Expand `ie_max_prod` inside the `(c1, c2, w1C, w2C)` sum
      have hie_inner : ∀ c1 ∈ Finset.range 13, ∀ c2 ∈ Finset.range 13,
          ((∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
            if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0 : ℕ) : ℤ) =
          ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset, (-1 : ℤ) ^ S.card *
            ((wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD c1 0 : ℤ) *
            ((wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD c2 0 : ℤ) := by
        intro c1 hc1 c2 hc2
        have hc1_12 : c1 ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc1)
        have hc2_12 : c2 ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc2)
        rw [Nat.cast_sum]; simp_rw [Nat.cast_sum]
        have hcast : ∀ w1C w2C : Fin c → Fin 7,
            ((if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0 : ℕ) : ℤ) =
            if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then (1 : ℤ) else 0 := fun w1C w2C => by
          split_ifs <;> rfl
        simp_rw [hcast, ie_max_prod c tC]
        trans (∑ w1C ∈ wordSet c c1, ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset,
            ∑ w2C ∈ wordSet c c2, (-1 : ℤ) ^ S.card *
              (∏ i : Fin c, if i ∈ S then (if w1C i < tC i then (1 : ℤ) else 0) else 1) *
              (∏ i : Fin c, if i ∈ S then (if w2C i < tC i then (1 : ℤ) else 0) else 1))
        · refine Finset.sum_congr rfl fun w1C _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hDP : ∀ (u : Fin c → Fin 7),
              (∏ i : Fin c, if i ∈ S then (if u i < tC i then (1 : ℤ) else 0) else 1) =
              ((∏ i : Fin c, indLt (if i ∈ S then (tC i).val else 7) (u i) : ℕ) : ℤ) := by
            intro u; rw [Nat.cast_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            unfold indLt
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              by_cases hlt : u i < tC i
              · have hlt' : (u i).val < (tC i).val := hlt; simp [hlt, hlt']
              · have hlt' : ¬((u i).val < (tC i).val) := hlt; simp [hlt, hlt']
            · simp only [hi, ↓reduceIte, (u i).isLt]; rfl
          simp_rw [hDP, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum]
          exact congrArg ((-1 : ℤ) ^ S.card * ·)
            (congrArg₂ (· * ·)
              (congrArg Nat.cast (wordProdDP_getD c (fun i => indLt (if i ∈ S then (tC i).val else 7)) c1 hc1_12).symm)
              (congrArg Nat.cast (wordProdDP_getD c (fun i => indLt (if i ∈ S then (tC i).val else 7)) c2 hc2_12).symm))
      -- Pull `∑ S` to the outside and fold into `Wct`!
      simp_rw [Nat.cast_sum, Nat.cast_mul]
      trans (∑ at_ ∈ Finset.range (13 - ct), ∑ bt ∈ Finset.range (13 - ct - at_),
          ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset, (-1 : ℤ) ^ S.card *
            ((wordCnt d (12 - ct - at_ - bt) : ℤ) *
             (e2DotFA (wordPairDP a) (wordCntRow (b + d))
                (fun s => (wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD s 0) at_ : ℤ) *
             (e2DotFA (wordPairDP b) (wordCntRow (a + d))
                (fun s => (wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD s 0) bt : ℤ)))
      · refine Finset.sum_congr rfl fun at_ _ => Finset.sum_congr rfl fun bt _ => ?_
        have hstep : (∑ c1 ∈ Finset.range 13, ∑ c2 ∈ Finset.range 13,
            ((∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
              if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0 : ℕ) : ℤ) *
            (e2FA (wordPairDP a) (wordCntRow (b + d)) at_ c1 : ℤ) *
            (e2FA (wordPairDP b) (wordCntRow (a + d)) bt c2 : ℤ)) =
            ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset, (-1 : ℤ) ^ S.card *
              ((e2DotFA (wordPairDP a) (wordCntRow (b + d))
                  (fun s => (wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD s 0) at_ : ℤ) *
               (e2DotFA (wordPairDP b) (wordCntRow (a + d))
                  (fun s => (wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD s 0) bt : ℤ)) := by
          have h1 : ∀ c1 ∈ Finset.range 13, ∀ c2 ∈ Finset.range 13,
              ((∑ w1C ∈ wordSet c c1, ∑ w2C ∈ wordSet c c2,
                if ∀ i : Fin c, tC i ≤ max (w1C i) (w2C i) then 1 else 0 : ℕ) : ℤ) *
              (e2FA (wordPairDP a) (wordCntRow (b + d)) at_ c1 : ℤ) *
              (e2FA (wordPairDP b) (wordCntRow (a + d)) bt c2 : ℤ) =
              ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset, (-1 : ℤ) ^ S.card *
                (((wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD c1 0 : ℤ) *
                 (e2FA (wordPairDP a) (wordCntRow (b + d)) at_ c1 : ℤ)) *
                (((wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD c2 0 : ℤ) *
                 (e2FA (wordPairDP b) (wordCntRow (a + d)) bt c2 : ℤ)) := by
            intro c1 hc1 c2 hc2
            rw [hie_inner c1 hc1 c2 hc2, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ => by ring
          rw [Finset.sum_congr rfl fun c1 hc1 => Finset.sum_congr rfl fun c2 hc2 => h1 c1 hc1 c2 hc2]
          trans (∑ c1 ∈ Finset.range 13, ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset,
              ∑ c2 ∈ Finset.range 13, (-1 : ℤ) ^ S.card *
                (((wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD c1 0 : ℤ) *
                 (e2FA (wordPairDP a) (wordCntRow (b + d)) at_ c1 : ℤ)) *
                (((wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD c2 0 : ℤ) *
                 (e2FA (wordPairDP b) (wordCntRow (a + d)) bt c2 : ℤ)))
          · refine Finset.sum_congr rfl fun c1 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [e2DotFA_eq, e2DotFA_eq, Nat.cast_sum, Nat.cast_sum]
            simp_rw [Nat.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        simp_rw [Nat.cast_sum, Nat.cast_mul]
        rw [hstep, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      · trans (∑ at_ ∈ Finset.range (13 - ct), ∑ S ∈ (Finset.univ : Finset (Fin c)).powerset,
            ∑ bt ∈ Finset.range (13 - ct - at_), (-1 : ℤ) ^ S.card *
              ((wordCnt d (12 - ct - at_ - bt) : ℤ) *
               (e2DotFA (wordPairDP a) (wordCntRow (b + d))
                  (fun s => (wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD s 0) at_ : ℤ) *
               (e2DotFA (wordPairDP b) (wordCntRow (a + d))
                  (fun s => (wordProdDP c (fun i => indLt (if i ∈ S then (tC i).val else 7))).getD s 0) bt : ℤ)))
        · refine Finset.sum_congr rfl fun at_ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only [Wct]
          rw [e2Weight_eq, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun at_ hat => ?_
          have hat12 : at_ ≤ 12 - ct := by have := Finset.mem_range.mp hat; omega
          rw [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bt hbt => ?_
          have hbt12 : bt ≤ 12 - ct - at_ := by have := Finset.mem_range.mp hbt; omega
          rw [wordCntRow_getD d (12 - ct - at_ - bt) (by omega), Nat.cast_mul]
          ring
    rw [Finset.sum_congr rfl htC_eq]
    rw [sum_wordSet_eq_enumWords c ct (fun l => ieSumList Wct (sortList l)),
        ← groupSorted_sum (enumWords c ct) (ieSumList Wct),
        groupSorted_eq_lit_le4 ⟨c, hc4⟩ ⟨ct, by omega⟩]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    congr 1
    have hval := List.all_eq_true.mp (sortedBucketsLit_valid_le4 ⟨c, hc4⟩ ⟨ct, by omega⟩) p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨hlen, hs6⟩ := hval
    obtain ⟨hpw, hle6⟩ := isSortedLe6_spec p.1 hs6
    symm
    exact ieEvalFast_eq_ieSumList Wct
      (fun ks => e2Weight (wordPairDP a) (wordPairDP b) (wordCntRow (b + d))
        (wordCntRow (a + d)) (wordCntRow d) ct (uVecGet ks))
      (fun ks hl hs h7 => by
        dsimp only [Wct]
        rw [e2Weight_eq, e2Weight_eq]
        congr 1
        refine Finset.sum_congr rfl fun at_ _ => ?_
        congr 1
        · rw [e2DotFA_eq, e2DotFA_eq]
          refine Finset.sum_congr rfl fun c1 hc1 => ?_
          rw [uVecGet_eq ks c1 (Finset.mem_range.mp hc1) hl hs h7]
        · refine Finset.sum_congr rfl fun bt _ => ?_
          congr 1
          rw [e2DotFA_eq, e2DotFA_eq]
          refine Finset.sum_congr rfl fun c2 hc2 => ?_
          rw [uVecGet_eq ks c2 (Finset.mem_range.mp hc2) hl hs h7])
      [] p.1 0 (by simp [hlen]; omega) List.Pairwise.nil (fun _ h => by simp at h)
      hpw hle6 (fun _ h => by simp at h)

end SumE2

/-- Helper for `cdf5_avgK_eq_E2` when `a ≤ b`. -/
private theorem cdf5_avgK_eq_E2_le (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k))
    (d₁ d₂ : Fin k) (hne : d₁ ≠ d₂)
    (hD : ∀ u : Fin 5, mc u = false → D u ⊆ {d₁, d₂} ∧ (D u).Nonempty)
    (hle : (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁})).card ≤
           (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₂})).card) :
    let a0 := (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁})).card
    let b0 := (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₂})).card
    let c0 := (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁, d₂})).card
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) =
      (e2NumVal a0 b0 c0 : ℚ) / ((rankCount : ℚ) ^ 3) := by
  let SC : Finset (Fin 5) := Finset.univ.filter (fun u => mc u = false ∧ D u = {d₁, d₂})
  let SA : Finset (Fin 5) := Finset.univ.filter (fun u => mc u = false ∧ D u = {d₁})
  let SB : Finset (Fin 5) := Finset.univ.filter (fun u => mc u = false ∧ D u = {d₂})
  let SD : Finset (Fin 5) := Finset.univ.filter (fun u => mc u = true)
  let c := SC.card
  let a := SA.card
  let b := SB.card
  have hcls : ∀ u : Fin 5, u ∈ SC ∨ u ∈ SA ∨ u ∈ SB ∨ u ∈ SD := by
    intro u
    cases hm : mc u
    · obtain ⟨hsub, hneD⟩ := hD u hm
      by_cases h1 : d₁ ∈ D u <;> by_cases h2 : d₂ ∈ D u
      · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ?_⟩
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; exact by simpa using hsub hx
        · rintro (rfl | rfl) <;> assumption
      · right; left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ?_⟩
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases (by simpa using hsub hx : x = d₁ ∨ x = d₂) with rfl | rfl
          · rfl
          · exact absurd hx h2
        · rintro rfl; exact h1
      · right; right; left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ?_⟩
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases (by simpa using hsub hx : x = d₁ ∨ x = d₂) with rfl | rfl
          · exact absurd hx h1
          · rfl
        · rintro rfl; exact h2
      · obtain ⟨x, hx⟩ := hneD
        rcases (by simpa using hsub hx : x = d₁ ∨ x = d₂) with rfl | rfl
        · exact absurd hx h1
        · exact absurd hx h2
    · right; right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hdCA : Disjoint SC SA := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2
    have e2 := (Finset.mem_filter.mp h2).2.2
    have : d₂ ∈ ({d₁} : Finset (Fin k)) := by rw [← e2, e1]; simp
    exact hne.symm (Finset.mem_singleton.mp this)
  have hdCB : Disjoint SC SB := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2
    have e2 := (Finset.mem_filter.mp h2).2.2
    have : d₁ ∈ ({d₂} : Finset (Fin k)) := by rw [← e2, e1]; simp
    exact hne (Finset.mem_singleton.mp this)
  have hdAB : Disjoint SA SB := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2
    have e2 := (Finset.mem_filter.mp h2).2.2
    have : d₁ ∈ ({d₂} : Finset (Fin k)) := by rw [← e2, e1]; simp
    exact hne (Finset.mem_singleton.mp this)
  have hdD : Disjoint (SC ∪ SA ∪ SB) SD := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have ht := (Finset.mem_filter.mp h2).2
    have h1' : u ∈ SC ∨ u ∈ SA ∨ u ∈ SB := by simpa [Finset.mem_union] using h1
    rcases h1' with h | h | h
    · have hf := (Finset.mem_filter.mp h).2.1; rw [hf] at ht; exact Bool.noConfusion ht
    · have hf := (Finset.mem_filter.mp h).2.1; rw [hf] at ht; exact Bool.noConfusion ht
    · have hf := (Finset.mem_filter.mp h).2.1; rw [hf] at ht; exact Bool.noConfusion ht
  have hunion : SC ∪ SA ∪ SB ∪ SD = Finset.univ := by
    ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hcls u with h | h | h | h
    · left; left; left; exact h
    · left; left; right; exact h
    · left; right; exact h
    · right; exact h
  have hcard_tot : c + a + b + SD.card = 5 := by
    have h5 : (SC ∪ SA ∪ SB ∪ SD).card = 5 := by rw [hunion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdD,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdCB, hdAB⟩),
        Finset.card_union_of_disjoint hdCA] at h5
    exact h5
  have hsum : a + b + c ≤ 5 := by omega
  -- Build permutation `σ : Equiv.Perm (Fin 5)` mapping the 4 intervals onto `SC, SA, SB, SD`
  have hIC : Fintype.card {i : Fin 5 // i.val < c} = Fintype.card {u : Fin 5 // u ∈ SC} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : Finset.univ.filter (fun i : Fin 5 => i.val < c) =
        (Finset.univ : Finset (Fin c)).image (fun j : Fin c => (⟨j.val, by omega⟩ : Fin 5)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    have hinj : Function.Injective (fun j : Fin c => (⟨j.val, by omega⟩ : Fin 5)) :=
      fun x y h => Fin.ext (congrArg (fun z : Fin 5 => z.val) h)
    rw [h1, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    simp [c]
  have hIA : Fintype.card {i : Fin 5 // c ≤ i.val ∧ i.val < c + a} = Fintype.card {u : Fin 5 // u ∈ SA} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : Finset.univ.filter (fun i : Fin 5 => c ≤ i.val ∧ i.val < c + a) =
        (Finset.univ : Finset (Fin a)).image (fun j : Fin a => (⟨c + j.val, by omega⟩ : Fin 5)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨i.val - c, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩
    have hinj : Function.Injective (fun j : Fin a => (⟨c + j.val, by omega⟩ : Fin 5)) :=
      fun x y h => Fin.ext (by have := congrArg (fun z : Fin 5 => z.val) h; dsimp at this; omega)
    rw [h1, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    simp [a]
  have hIB : Fintype.card {i : Fin 5 // c + a ≤ i.val ∧ i.val < c + a + b} = Fintype.card {u : Fin 5 // u ∈ SB} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : Finset.univ.filter (fun i : Fin 5 => c + a ≤ i.val ∧ i.val < c + a + b) =
        (Finset.univ : Finset (Fin b)).image (fun j : Fin b => (⟨c + a + j.val, by omega⟩ : Fin 5)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨⟨i.val - c - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩
    have hinj : Function.Injective (fun j : Fin b => (⟨c + a + j.val, by omega⟩ : Fin 5)) :=
      fun x y h => Fin.ext (by have := congrArg (fun z : Fin 5 => z.val) h; dsimp at this; omega)
    rw [h1, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    simp [b]
  have hID : Fintype.card {i : Fin 5 // c + a + b ≤ i.val} = Fintype.card {u : Fin 5 // u ∈ SD} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : Finset.univ.filter (fun i : Fin 5 => c + a + b ≤ i.val) =
        (Finset.univ : Finset (Fin SD.card)).image (fun j : Fin SD.card => (⟨c + a + b + j.val, by omega⟩ : Fin 5)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1; exact ⟨⟨i.val - c - a - b, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp only; omega
    have hinj : Function.Injective (fun j : Fin SD.card => (⟨c + a + b + j.val, by omega⟩ : Fin 5)) :=
      fun x y h => Fin.ext (by have := congrArg (fun z : Fin 5 => z.val) h; dsimp at this; omega)
    rw [h1, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    simp
  let eC := Fintype.equivOfCardEq hIC
  let eA := Fintype.equivOfCardEq hIA
  let eB := Fintype.equivOfCardEq hIB
  let eD := Fintype.equivOfCardEq hID
  let fσ : Fin 5 → Fin 5 := fun i =>
    if h1 : i.val < c then (eC ⟨i, h1⟩).val
    else if h2 : i.val < c + a then (eA ⟨i, ⟨by omega, h2⟩⟩).val
    else if h3 : i.val < c + a + b then (eB ⟨i, ⟨by omega, h3⟩⟩).val
    else (eD ⟨i, by omega⟩).val
  have hfσ_inj : Function.Injective fσ := by
    intro i j hij
    have hdisj_ne : ∀ {S₁ S₂ : Finset (Fin 5)}, Disjoint S₁ S₂ → ∀ {x y : Fin 5}, x ∈ S₁ → y ∈ S₂ → x ≠ y :=
      fun hd x y hx hy hxy => Finset.disjoint_left.mp hd hx (hxy ▸ hy)
    dsimp only [fσ] at hij
    by_cases hi1 : i.val < c <;> by_cases hj1 : j.val < c
    · simp only [hi1, hj1, ↓reduceDIte] at hij
      exact congrArg Subtype.val (eC.injective (Subtype.ext hij))
    · simp only [hi1, hj1, ↓reduceDIte] at hij
      by_cases hj2 : j.val < c + a
      · simp only [hj2, ↓reduceDIte] at hij
        exact absurd hij (hdisj_ne hdCA (eC ⟨i, hi1⟩).property (eA ⟨j, ⟨by omega, hj2⟩⟩).property)
      · by_cases hj3 : j.val < c + a + b
        · simp only [hj2, hj3, ↓reduceDIte] at hij
          exact absurd hij (hdisj_ne hdCB (eC ⟨i, hi1⟩).property (eB ⟨j, ⟨by omega, hj3⟩⟩).property)
        · simp only [hj2, hj3, ↓reduceDIte] at hij
          exact absurd hij (hdisj_ne hdD (Finset.mem_union_left _ (Finset.mem_union_left _ (eC ⟨i, hi1⟩).property)) (eD ⟨j, by omega⟩).property)
    · simp only [hi1, hj1, ↓reduceDIte] at hij
      by_cases hi2 : i.val < c + a
      · simp only [hi2, ↓reduceDIte] at hij
        exact absurd hij.symm (hdisj_ne hdCA (eC ⟨j, hj1⟩).property (eA ⟨i, ⟨by omega, hi2⟩⟩).property)
      · by_cases hi3 : i.val < c + a + b
        · simp only [hi2, hi3, ↓reduceDIte] at hij
          exact absurd hij.symm (hdisj_ne hdCB (eC ⟨j, hj1⟩).property (eB ⟨i, ⟨by omega, hi3⟩⟩).property)
        · simp only [hi2, hi3, ↓reduceDIte] at hij
          exact absurd hij.symm (hdisj_ne hdD (Finset.mem_union_left _ (Finset.mem_union_left _ (eC ⟨j, hj1⟩).property)) (eD ⟨i, by omega⟩).property)
    · simp only [hi1, hj1, ↓reduceDIte] at hij
      by_cases hi2 : i.val < c + a <;> by_cases hj2 : j.val < c + a
      · simp only [hi2, hj2, ↓reduceDIte] at hij
        exact congrArg Subtype.val (eA.injective (Subtype.ext hij))
      · simp only [hi2, hj2, ↓reduceDIte] at hij
        by_cases hj3 : j.val < c + a + b
        · simp only [hj3, ↓reduceDIte] at hij
          exact absurd hij (hdisj_ne hdAB (eA ⟨i, ⟨by omega, hi2⟩⟩).property (eB ⟨j, ⟨by omega, hj3⟩⟩).property)
        · simp only [hj3, ↓reduceDIte] at hij
          exact absurd hij (hdisj_ne hdD (Finset.mem_union_left _ (Finset.mem_union_right _ (eA ⟨i, ⟨by omega, hi2⟩⟩).property)) (eD ⟨j, by omega⟩).property)
      · simp only [hi2, hj2, ↓reduceDIte] at hij
        by_cases hi3 : i.val < c + a + b
        · simp only [hi3, ↓reduceDIte] at hij
          exact absurd hij.symm (hdisj_ne hdAB (eA ⟨j, ⟨by omega, hj2⟩⟩).property (eB ⟨i, ⟨by omega, hi3⟩⟩).property)
        · simp only [hi3, ↓reduceDIte] at hij
          exact absurd hij.symm (hdisj_ne hdD (Finset.mem_union_left _ (Finset.mem_union_right _ (eA ⟨j, ⟨by omega, hj2⟩⟩).property)) (eD ⟨i, by omega⟩).property)
      · simp only [hi2, hj2, ↓reduceDIte] at hij
        by_cases hi3 : i.val < c + a + b <;> by_cases hj3 : j.val < c + a + b
        · simp only [hi3, hj3, ↓reduceDIte] at hij
          exact congrArg Subtype.val (eB.injective (Subtype.ext hij))
        · simp only [hi3, hj3, ↓reduceDIte] at hij
          exact absurd hij (hdisj_ne hdD (Finset.mem_union_right _ (eB ⟨i, ⟨by omega, hi3⟩⟩).property) (eD ⟨j, by omega⟩).property)
        · simp only [hi3, hj3, ↓reduceDIte] at hij
          exact absurd hij.symm (hdisj_ne hdD (Finset.mem_union_right _ (eB ⟨j, ⟨by omega, hj3⟩⟩).property) (eD ⟨i, by omega⟩).property)
        · simp only [hi3, hj3, ↓reduceDIte] at hij
          exact congrArg Subtype.val (eD.injective (Subtype.ext hij))
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
  have hσ_mem : ∀ i : Fin 5,
      (i.val < c → σ i ∈ SC) ∧
      (c ≤ i.val ∧ i.val < c + a → σ i ∈ SA) ∧
      (c + a ≤ i.val ∧ i.val < c + a + b → σ i ∈ SB) ∧
      (c + a + b ≤ i.val → σ i ∈ SD) := by
    intro i
    refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
    · change fσ i ∈ SC; simp only [fσ, h1, ↓reduceDIte]; exact (eC ⟨i, h1⟩).property
    · change fσ i ∈ SA; simp only [fσ, show ¬(i.val < c) by omega, h2, ↓reduceDIte]
      exact (eA ⟨i, ⟨h1, h2⟩⟩).property
    · change fσ i ∈ SB; simp only [fσ, show ¬(i.val < c) by omega, show ¬(i.val < c + a) by omega, h2, ↓reduceDIte]
      exact (eB ⟨i, ⟨h1, h2⟩⟩).property
    · change fσ i ∈ SD; simp only [fσ, show ¬(i.val < c) by omega, show ¬(i.val < c + a) by omega,
        show ¬(i.val < c + a + b) by omega, ↓reduceDIte]
      exact (eD ⟨i, h1⟩).property
  -- Express `cdf5 (blockHeight mc D X)` purely in terms of `X d₁` and `X d₂`
  have hpair : ∀ X : Fin k → Fin 5 → Fin 7,
      (cdf5 (blockHeight mc D X) : ℚ) =
      ∑ w : Fin rankCount,
        if (∀ u ∈ SC, wordVec w u ≤ max (X d₁ u) (X d₂ u)) ∧
           (∀ u ∈ SA, wordVec w u ≤ X d₁ u) ∧
           (∀ u ∈ SB, wordVec w u ≤ X d₂ u)
        then (1 : ℚ) else 0 := by
    intro X
    unfold cdf5
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hiff : below (blockHeight mc D X) w ↔
        (∀ u ∈ SC, wordVec w u ≤ max (X d₁ u) (X d₂ u)) ∧
        (∀ u ∈ SA, wordVec w u ≤ X d₁ u) ∧
        (∀ u ∈ SB, wordVec w u ≤ X d₂ u) := by
      unfold below blockHeight wordVec
      constructor
      · intro hb
        refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · obtain ⟨_, hm, hDu⟩ := Finset.mem_filter.mp hu
          have h := hb u; rw [hm, hDu] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.sup_insert, Finset.sup_singleton] at h
          rcases le_total (X d₁ u) (X d₂ u) with h12 | h21
          · rw [max_eq_right h12, Fin.le_def]; rw [max_eq_right (by exact Nat.add_le_add_right h12 1)] at h; omega
          · rw [max_eq_left h21, Fin.le_def]; rw [max_eq_left (by exact Nat.add_le_add_right h21 1)] at h; omega
        · obtain ⟨_, hm, hDu⟩ := Finset.mem_filter.mp hu
          have h := hb u; rw [hm, hDu] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.sup_singleton, Nat.lt_succ_iff] at h
          exact h
        · obtain ⟨_, hm, hDu⟩ := Finset.mem_filter.mp hu
          have h := hb u; rw [hm, hDu] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.sup_singleton, Nat.lt_succ_iff] at h
          exact h
      · rintro ⟨hC, hA, hB⟩ u
        rcases hcls u with hu | hu | hu | hu
        · obtain ⟨_, hm, hDu⟩ := Finset.mem_filter.mp hu
          rw [hm, hDu]; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sup_insert,
            Finset.sup_singleton]
          have h := hC u hu
          rcases le_total (X d₁ u) (X d₂ u) with h12 | h21
          · rw [max_eq_right h12, Fin.le_def] at h; rw [max_eq_right (by exact Nat.add_le_add_right h12 1)]; omega
          · rw [max_eq_left h21, Fin.le_def] at h; rw [max_eq_left (by exact Nat.add_le_add_right h21 1)]; omega
        · obtain ⟨_, hm, hDu⟩ := Finset.mem_filter.mp hu
          rw [hm, hDu]; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sup_singleton, Nat.lt_succ_iff]
          exact hA u hu
        · obtain ⟨_, hm, hDu⟩ := Finset.mem_filter.mp hu
          rw [hm, hDu]; simp only [Bool.false_eq_true, ↓reduceIte, Finset.sup_singleton, Nat.lt_succ_iff]
          exact hB u hu
        · obtain ⟨_, hm⟩ := Finset.mem_filter.mp hu
          rw [hm]; simp only [↓reduceIte]
          exact ((Route.unrank w).getD u.val 0).isLt
    by_cases hb : below (blockHeight mc D X) w
    · rw [if_pos hb, if_pos (hiff.mp hb), Nat.cast_one]
    · rw [if_neg hb, if_neg (mt hiff.mpr hb), Nat.cast_zero]
  simp_rw [hpair]
  -- Marginalize the `k - 2` unused coordinates `{j // j ≠ d₁ ∧ j ≠ d₂}` out of `avgK k`
  have hmarg : avgK k (fun X =>
      (∑ w : Fin rankCount,
        if (∀ u ∈ SC, wordVec w u ≤ max (X d₁ u) (X d₂ u)) ∧
           (∀ u ∈ SA, wordVec w u ≤ X d₁ u) ∧
           (∀ u ∈ SB, wordVec w u ≤ X d₂ u)
        then (1 : ℚ) else 0) / (rankCount : ℚ)) =
      (∑ t1 : Fin rankCount, ∑ t2 : Fin rankCount, ∑ w : Fin rankCount,
        if (∀ u ∈ SC, wordVec w u ≤ max (wordVec t1 u) (wordVec t2 u)) ∧
           (∀ u ∈ SA, wordVec w u ≤ wordVec t1 u) ∧
           (∀ u ∈ SB, wordVec w u ≤ wordVec t2 u)
        then (1 : ℚ) else 0) / ((rankCount : ℚ) ^ 3) := by
    unfold avgK
    simp_rw [← Finset.sum_div]
    rw [div_div]
    let e : (Fin k → Fin rankCount) ≃
        (Fin rankCount × Fin rankCount) × ({j : Fin k // j ≠ d₁ ∧ j ≠ d₂} → Fin rankCount) :=
      { toFun := fun f => ((f d₁, f d₂), fun j => f j.val)
        invFun := fun p j =>
          if h1 : j = d₁ then p.1.1
          else if h2 : j = d₂ then p.1.2
          else p.2 ⟨j, ⟨h1, h2⟩⟩
        left_inv := fun f => by
          funext j; dsimp only
          by_cases h1 : j = d₁
          · subst h1; simp
          · by_cases h2 : j = d₂
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨⟨x1, x2⟩, g⟩ => by
          refine Prod.ext (Prod.ext (by simp) (by simp [hne.symm])) ?_
          funext ⟨j, hj1, hj2⟩; simp [hj1, hj2] }
    rw [Fintype.sum_equiv e _ (fun p =>
        ∑ w : Fin rankCount,
          if (∀ u ∈ SC, wordVec w u ≤ max (wordVec p.1.1 u) (wordVec p.1.2 u)) ∧
             (∀ u ∈ SA, wordVec w u ≤ wordVec p.1.1 u) ∧
             (∀ u ∈ SB, wordVec w u ≤ wordVec p.1.2 u)
          then (1 : ℚ) else 0) (fun f => by simp [e])]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcard_ne : Fintype.card {j : Fin k // j ≠ d₁ ∧ j ≠ d₂} = k - 2 := by
      have hsub : (Finset.univ.filter (fun j : Fin k => j ≠ d₁ ∧ j ≠ d₂)) =
          Finset.univ \ ({d₁, d₂} : Finset (Fin k)) := by
        ext j; simp [not_or]
      rw [Fintype.card_subtype, hsub, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]
    have hinner : ∀ x1 x2 : Fin rankCount,
        (∑ _y : {j : Fin k // j ≠ d₁ ∧ j ≠ d₂} → Fin rankCount,
          ∑ w : Fin rankCount,
            if (∀ u ∈ SC, wordVec w u ≤ max (wordVec x1 u) (wordVec x2 u)) ∧
               (∀ u ∈ SA, wordVec w u ≤ wordVec x1 u) ∧
               (∀ u ∈ SB, wordVec w u ≤ wordVec x2 u)
            then (1 : ℚ) else 0) =
        ((rankCount : ℚ) ^ (k - 2)) *
          (∑ w : Fin rankCount,
            if (∀ u ∈ SC, wordVec w u ≤ max (wordVec x1 u) (wordVec x2 u)) ∧
               (∀ u ∈ SA, wordVec w u ≤ wordVec x1 u) ∧
               (∀ u ∈ SB, wordVec w u ≤ wordVec x2 u)
            then (1 : ℚ) else 0) := by
      intro x1 x2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          hcard_ne, nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hinner, ← Finset.mul_sum]
    have hk2 : 2 ≤ k := by
      have hcard2 : ({d₁, d₂} : Finset (Fin k)).card ≤ Fintype.card (Fin k) :=
        Finset.card_le_univ _
      rw [Finset.card_pair hne, Fintype.card_fin] at hcard2
      exact hcard2
    have hpow : (rankCount : ℚ) ^ k = (rankCount : ℚ) ^ (k - 2) * (rankCount : ℚ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hk2]
    rw [hpow, show (rankCount : ℚ) * ((rankCount : ℚ) ^ (k - 2) * (rankCount : ℚ) ^ 2) =
        (rankCount : ℚ) ^ (k - 2) * (rankCount : ℚ) ^ 3 by ring,
        mul_div_mul_left _ _ (pow_ne_zero _ rankCount_rat_ne_zero)]
  rw [hmarg]
  congr 1
  -- Apply `wordVec` bijection and permutation `σ⁻¹` to reduce to `sum_e2_canonical`
  have hnat : (∑ t1 : Fin rankCount, ∑ t2 : Fin rankCount, ∑ w : Fin rankCount,
      if (∀ u ∈ SC, wordVec w u ≤ max (wordVec t1 u) (wordVec t2 u)) ∧
         (∀ u ∈ SA, wordVec w u ≤ wordVec t1 u) ∧
         (∀ u ∈ SB, wordVec w u ≤ wordVec t2 u)
      then (1 : ℚ) else 0) =
      ((∑ t ∈ wordSet 5 12, ∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
        if (∀ i : Fin 5, i.val < c → t i ≤ max (w1 i) (w2 i)) ∧
           (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a → t i ≤ w1 i) ∧
           (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b → t i ≤ w2 i)
        then 1 else 0 : ℕ) : ℚ) := by
    rw [Nat.cast_sum]; simp_rw [Nat.cast_sum]
    -- Reorder `w` to the outside
    trans (∑ w : Fin rankCount, ∑ t1 : Fin rankCount, ∑ t2 : Fin rankCount,
        if (∀ u ∈ SC, wordVec w u ≤ max (wordVec t1 u) (wordVec t2 u)) ∧
           (∀ u ∈ SA, wordVec w u ≤ wordVec t1 u) ∧
           (∀ u ∈ SB, wordVec w u ≤ wordVec t2 u)
        then (1 : ℚ) else 0)
    · trans (∑ t1 : Fin rankCount, ∑ w : Fin rankCount, ∑ t2 : Fin rankCount,
          if (∀ u ∈ SC, wordVec w u ≤ max (wordVec t1 u) (wordVec t2 u)) ∧
             (∀ u ∈ SA, wordVec w u ≤ wordVec t1 u) ∧
             (∀ u ∈ SB, wordVec w u ≤ wordVec t2 u)
          then (1 : ℚ) else 0)
      · refine Finset.sum_congr rfl fun t1 _ => Finset.sum_comm
      · exact Finset.sum_comm
    · rw [sum_rankCount_eq_wordSet (fun vw => ∑ t1 : Fin rankCount, ∑ t2 : Fin rankCount,
          if (∀ u ∈ SC, vw u ≤ max (wordVec t1 u) (wordVec t2 u)) ∧
             (∀ u ∈ SA, vw u ≤ wordVec t1 u) ∧
             (∀ u ∈ SB, vw u ≤ wordVec t2 u)
          then (1 : ℚ) else 0)]
      have h2 : ∀ vw ∈ wordSet 5 12,
          (∑ t1 : Fin rankCount, ∑ t2 : Fin rankCount,
            if (∀ u ∈ SC, vw u ≤ max (wordVec t1 u) (wordVec t2 u)) ∧
               (∀ u ∈ SA, vw u ≤ wordVec t1 u) ∧
               (∀ u ∈ SB, vw u ≤ wordVec t2 u)
            then (1 : ℚ) else 0) =
          ∑ w1 ∈ wordSet 5 12, ∑ w2 ∈ wordSet 5 12,
            if (∀ u ∈ SC, vw u ≤ max (w1 u) (w2 u)) ∧
               (∀ u ∈ SA, vw u ≤ w1 u) ∧
               (∀ u ∈ SB, vw u ≤ w2 u)
            then (1 : ℚ) else 0 := by
        intro vw _
        rw [sum_rankCount_eq_wordSet (fun w1 => ∑ t2 : Fin rankCount,
          if (∀ u ∈ SC, vw u ≤ max (w1 u) (wordVec t2 u)) ∧
             (∀ u ∈ SA, vw u ≤ w1 u) ∧
             (∀ u ∈ SB, vw u ≤ wordVec t2 u)
          then (1 : ℚ) else 0)]
        refine Finset.sum_congr rfl fun w1 _ => sum_rankCount_eq_wordSet (fun w2 =>
          if (∀ u ∈ SC, vw u ≤ max (w1 u) (w2 u)) ∧
             (∀ u ∈ SA, vw u ≤ w1 u) ∧
             (∀ u ∈ SB, vw u ≤ w2 u)
          then (1 : ℚ) else 0)
      rw [Finset.sum_congr rfl h2]
      rw [← sum_wordSet_perm σ⁻¹]
      refine Finset.sum_congr rfl fun vw _ => ?_
      rw [← sum_wordSet_perm σ⁻¹]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [← sum_wordSet_perm σ⁻¹]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      dsimp only [Function.comp_apply]
      have hiff : ((∀ u ∈ SC, vw (σ⁻¹ u) ≤ max (w1 (σ⁻¹ u)) (w2 (σ⁻¹ u))) ∧
          (∀ u ∈ SA, vw (σ⁻¹ u) ≤ w1 (σ⁻¹ u)) ∧
          (∀ u ∈ SB, vw (σ⁻¹ u) ≤ w2 (σ⁻¹ u))) ↔
          ((∀ i : Fin 5, i.val < c → vw i ≤ max (w1 i) (w2 i)) ∧
           (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a → vw i ≤ w1 i) ∧
           (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b → vw i ≤ w2 i)) := by
        have hinv : ∀ (u : Fin 5) (S : Finset (Fin 5)), u ∈ S →
            (∀ i : Fin 5, σ i = u → True) := fun _ _ _ _ _ => trivial
        constructor
        · rintro ⟨hC, hA, hB⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
          · have h := hC (σ i) ((hσ_mem i).1 hi)
            change vw (σ.symm (σ i)) ≤ max (w1 (σ.symm (σ i))) (w2 (σ.symm (σ i))) at h
            rwa [Equiv.symm_apply_apply] at h
          · have h := hA (σ i) ((hσ_mem i).2.1 hi)
            change vw (σ.symm (σ i)) ≤ w1 (σ.symm (σ i)) at h
            rwa [Equiv.symm_apply_apply] at h
          · have h := hB (σ i) ((hσ_mem i).2.2.1 hi)
            change vw (σ.symm (σ i)) ≤ w2 (σ.symm (σ i)) at h
            rwa [Equiv.symm_apply_apply] at h
        · rintro ⟨hC, hA, hB⟩
          have hidx_cls : ∀ u : Fin 5,
              (u ∈ SC → (σ.symm u).val < c) ∧
              (u ∈ SA → c ≤ (σ.symm u).val ∧ (σ.symm u).val < c + a) ∧
              (u ∈ SB → c + a ≤ (σ.symm u).val ∧ (σ.symm u).val < c + a + b) := by
            intro u
            set i := σ.symm u
            have hiu : σ i = u := Equiv.apply_symm_apply σ u
            have hmem := hσ_mem i
            rw [hiu] at hmem
            refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
            · by_contra hge
              by_cases h2 : i.val < c + a
              · exact Finset.disjoint_left.mp hdCA hu (hmem.2.1 ⟨by omega, h2⟩)
              · by_cases h3 : i.val < c + a + b
                · exact Finset.disjoint_left.mp hdCB hu (hmem.2.2.1 ⟨by omega, h3⟩)
                · exact Finset.disjoint_left.mp hdD (Finset.mem_union_left _ (Finset.mem_union_left _ hu)) (hmem.2.2.2 (by omega))
            · by_contra hnot
              by_cases h1 : i.val < c
              · exact Finset.disjoint_left.mp hdCA (hmem.1 h1) hu
              · by_cases h3 : i.val < c + a + b
                · exact Finset.disjoint_left.mp hdAB hu (hmem.2.2.1 ⟨by omega, h3⟩)
                · exact Finset.disjoint_left.mp hdD (Finset.mem_union_left _ (Finset.mem_union_right _ hu)) (hmem.2.2.2 (by omega))
            · by_contra hnot
              by_cases h1 : i.val < c
              · exact Finset.disjoint_left.mp hdCB (hmem.1 h1) hu
              · by_cases h2 : i.val < c + a
                · exact Finset.disjoint_left.mp hdAB (hmem.2.1 ⟨by omega, h2⟩) hu
                · exact Finset.disjoint_left.mp hdD (Finset.mem_union_right _ hu) (hmem.2.2.2 (by omega))
          refine ⟨fun u hu => hC (σ.symm u) ((hidx_cls u).1 hu),
                  fun u hu => hA (σ.symm u) ((hidx_cls u).2.1 hu),
                  fun u hu => hB (σ.symm u) ((hidx_cls u).2.2 hu)⟩
      by_cases hp : (∀ i : Fin 5, i.val < c → vw i ≤ max (w1 i) (w2 i)) ∧
          (∀ i : Fin 5, c ≤ i.val ∧ i.val < c + a → vw i ≤ w1 i) ∧
          (∀ i : Fin 5, c + a ≤ i.val ∧ i.val < c + a + b → vw i ≤ w2 i)
      · rw [if_pos (hiff.mpr hp), if_pos hp, Nat.cast_one]
      · rw [if_neg (mt hiff.mp hp), if_neg hp, Nat.cast_zero]
  rw [hnat, sum_e2_canonical a b c hle hsum]

/-- Exact `E2` theorem: when 2 distinct donors `d₁ ≠ d₂` cover every non-cut coordinate,
    the exact `cdf5` expectation equals `e2NumVal (min a b) (max a b) c / 1190^3`! -/
theorem cdf5_avgK_eq_E2 (k : ℕ) (mc : Fin 5 → Bool) (D : Fin 5 → Finset (Fin k))
    (d₁ d₂ : Fin k) (hne : d₁ ≠ d₂)
    (hD : ∀ u : Fin 5, mc u = false → D u ⊆ {d₁, d₂} ∧ (D u).Nonempty) :
    let a0 := (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁})).card
    let b0 := (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₂})).card
    let c0 := (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁, d₂})).card
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) =
      (e2NumVal (min a0 b0) (max a0 b0) c0 : ℚ) / ((rankCount : ℚ) ^ 3) := by
  dsimp only
  by_cases hle : (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁})).card ≤
      (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₂})).card
  · rw [min_eq_left hle, max_eq_right hle]
    exact cdf5_avgK_eq_E2_le k mc D d₁ d₂ hne hD hle
  · have hle' : (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₂})).card ≤
        (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁})).card := by omega
    rw [min_eq_right hle', max_eq_left hle']
    have hD' : ∀ u : Fin 5, mc u = false → D u ⊆ {d₂, d₁} ∧ (D u).Nonempty := by
      intro u hm; simpa only [Finset.pair_comm d₁ d₂] using hD u hm
    have heq : (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₁, d₂})).card =
        (Finset.univ.filter (fun u : Fin 5 => mc u = false ∧ D u = {d₂, d₁})).card := by
      congr 1; ext u; simp [Finset.pair_comm]
    rw [heq]
    exact cdf5_avgK_eq_E2_le k mc D d₂ d₁ hne.symm hD' hle'



/-! ### 2d. Unified 100% Sign-Free `CovSummary` Monoid & `cdf5_avgK_le_covEval` -/

/-- Read bit `u ∈ {0..4}` from a 5-bit mask `m : ℕ`. -/
def bitAt (m : ℕ) (u : Fin 5) : Bool :=
  (m >>> u.val) % 2 == 1

/-- Population count on the low 5 bits of `m : ℕ`. -/
def pop5 (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin 5 => bitAt m u = true)).card

/-- 100% sign-free 5-step block coverage summary monoid (`E0 / E1 / E2 / FnaTab`). -/
inductive CovSummary where
  | cutOnly (mc : ℕ) : CovSummary
  | one (mc m1 : ℕ) : CovSummary
  | two (mc m1 m2 : ℕ) : CovSummary
  | many (mc c0 c1 c2 c3 c4 : ℕ) : CovSummary
  deriving DecidableEq, Repr

/-- Mask bit-or / bit-and lemmas for `bitAt` via `Nat.testBit`. -/
private lemma bitAt_eq_testBit (m : ℕ) (u : Fin 5) :
    bitAt m u = m.testBit u.val := by
  unfold bitAt
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> u.val) with h | h <;> simp [h]

private lemma bitAt_or (a b : ℕ) (u : Fin 5) :
    bitAt (a ||| b) u = (bitAt a u || bitAt b u) := by
  simp only [bitAt_eq_testBit, Nat.testBit_or]

private lemma bitAt_and (a b : ℕ) (u : Fin 5) :
    bitAt (a &&& b) u = (bitAt a u && bitAt b u) := by
  simp only [bitAt_eq_testBit, Nat.testBit_and]

private lemma bitAt_31 (u : Fin 5) : bitAt 31 u = true := by
  fin_cases u <;> decide

private lemma bitAt_zero (u : Fin 5) : bitAt 0 u = false := by
  fin_cases u <;> decide

private lemma bitAt_xor31 (a : ℕ) (u : Fin 5) :
    bitAt (31 ^^^ (a &&& 31)) u = !(bitAt a u) := by
  have h31 : (31 : ℕ).testBit u.val = true := by fin_cases u <;> decide
  simp only [bitAt_eq_testBit, Nat.testBit_xor, Nat.testBit_and, h31, Bool.and_true, Bool.true_bne]

private lemma mask_eq_31_iff (m : ℕ) :
    (m &&& 31) = 31 ↔ ∀ u : Fin 5, bitAt m u = true := by
  constructor
  · intro hm u
    have h := congrArg (fun x => bitAt x u) hm
    rw [bitAt_and, bitAt_31, Bool.and_true] at h
    exact h
  · intro hall
    have hlt : m &&& 31 < 32 := Nat.and_lt_two_pow m (by decide : 31 < 2 ^ 5)
    have hbit : ∀ u : Fin 5, bitAt (m &&& 31) u = true := fun u => by
      rw [bitAt_and, bitAt_31, Bool.and_true]; exact hall u
    have hfin : ∀ n : Fin 32, (∀ u : Fin 5, bitAt n.val u = true) → n.val = 31 := by decide +kernel
    exact hfin ⟨m &&& 31, hlt⟩ hbit

private lemma mask_eq_0_iff (m : ℕ) :
    (m &&& 31) = 0 ↔ ∀ u : Fin 5, bitAt m u = false := by
  constructor
  · intro hm u
    have h := congrArg (fun x => bitAt x u) hm
    rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_zero] at h
    exact h
  · intro hall
    have hlt : m &&& 31 < 32 := Nat.and_lt_two_pow m (by decide : 31 < 2 ^ 5)
    have hbit : ∀ u : Fin 5, bitAt (m &&& 31) u = false := fun u => by
      rw [bitAt_and, bitAt_31, Bool.and_true]; exact hall u
    have hfin : ∀ n : Fin 32, (∀ u : Fin 5, bitAt n.val u = false) → n.val = 0 := by decide +kernel
    exact hfin ⟨m &&& 31, hlt⟩ hbit

private def covCnt (cs : CovSummary) (u : Fin 5) : ℕ :=
  match cs with
  | .many _ c0 c1 c2 c3 c4 => ![c0, c1, c2, c3, c4] u
  | _ => 0

/-- Add one fresh donor with `(mc_d, mw_d)` masks to a `CovSummary`. -/
def covAddMask (cs : CovSummary) (mc_d mw_d : ℕ) : CovSummary :=
  match cs with
  | .cutOnly mc0 =>
    let mc := (mc0 ||| mc_d) &&& 31
    if mc == 31 then .cutOnly 31
    else
      let rem := 31 ^^^ mc
      let mw := mw_d &&& rem
      if mw == 0 then .cutOnly mc else .one mc mw
  | .one mc0 m1_0 =>
    let mc := (mc0 ||| mc_d) &&& 31
    if mc == 31 then .cutOnly 31
    else
      let rem := 31 ^^^ mc
      let m1 := m1_0 &&& rem
      let mw := mw_d &&& rem
      if m1 == 0 then
        if mw == 0 then .cutOnly mc else .one mc mw
      else if mw == 0 then .one mc m1
      else if m1 ≤ mw then .two mc m1 mw else .two mc mw m1
  | .two mc0 m1_0 m2_0 =>
    let mc := (mc0 ||| mc_d) &&& 31
    if mc == 31 then .cutOnly 31
    else
      let rem := 31 ^^^ mc
      let m1 := m1_0 &&& rem
      let m2 := m2_0 &&& rem
      let mw := mw_d &&& rem
      if m1 == 0 && m2 == 0 then
        if mw == 0 then .cutOnly mc else .one mc mw
      else if m1 == 0 then
        if mw == 0 then .one mc m2 else if m2 ≤ mw then .two mc m2 mw else .two mc mw m2
      else if m2 == 0 then
        if mw == 0 then .one mc m1 else if m1 ≤ mw then .two mc m1 mw else .two mc mw m1
      else if mw == 0 then
        if m1 ≤ m2 then .two mc m1 m2 else .two mc m2 m1
      else
        let cnt (u : Fin 5) : ℕ :=
          if bitAt mc u then 0
          else (if bitAt m1 u then 1 else 0) + (if bitAt m2 u then 1 else 0) + (if bitAt mw u then 1 else 0)
        .many mc (cnt 0) (cnt 1) (cnt 2) (cnt 3) (cnt 4)
  | .many mc0 c0 c1 c2 c3 c4 =>
    let mc1 := (mc0 ||| mc_d) &&& 31
    let raw (u : Fin 5) : ℕ :=
      if bitAt mc1 u then 5
      else ![c0, c1, c2, c3, c4] u + (if bitAt mw_d u then 1 else 0)
    let mc :=
      mc1 |||
      (if 5 ≤ raw 0 then 1 else 0) |||
      (if 5 ≤ raw 1 then 2 else 0) |||
      (if 5 ≤ raw 2 then 4 else 0) |||
      (if 5 ≤ raw 3 then 8 else 0) |||
      (if 5 ≤ raw 4 then 16 else 0)
    if (mc &&& 31) == 31 then .cutOnly 31
    else
      let c (u : Fin 5) : ℕ := if 5 ≤ raw u then 0 else raw u
      .many (mc &&& 31) (c 0) (c 1) (c 2) (c 3) (c 4)

/-- Merge two `CovSummary` values corresponding to disjoint donor subsets. -/
def covMerge (cs1 cs2 : CovSummary) : CovSummary :=
  match cs1, cs2 with
  | .cutOnly 0, s => s
  | s, .cutOnly 0 => s
  | s, .cutOnly mc2 => covAddMask s mc2 0
  | .cutOnly mc1, s => covAddMask s mc1 0
  | s, .one mc2 m2 => covAddMask s mc2 m2
  | .one mc1 m1, s => covAddMask s mc1 m1
  | s, .two mc2 m2a m2b => covAddMask (covAddMask s mc2 m2a) 0 m2b
  | .two mc1 m1a m1b, s => covAddMask (covAddMask s mc1 m1a) 0 m1b
  | .many mc1 a0 a1 a2 a3 a4, .many mc2 b0 b1 b2 b3 b4 =>
    let mc0 := (mc1 ||| mc2) &&& 31
    let raw (u : Fin 5) : ℕ :=
      if bitAt mc0 u then 5 else ![a0, a1, a2, a3, a4] u + ![b0, b1, b2, b3, b4] u
    let mc :=
      mc0 |||
      (if 5 ≤ raw 0 then 1 else 0) |||
      (if 5 ≤ raw 1 then 2 else 0) |||
      (if 5 ≤ raw 2 then 4 else 0) |||
      (if 5 ≤ raw 3 then 8 else 0) |||
      (if 5 ≤ raw 4 then 16 else 0)
    if (mc &&& 31) == 31 then .cutOnly 31
    else
      let c (u : Fin 5) : ℕ := if 5 ≤ raw u then 0 else raw u
      .many (mc &&& 31) (c 0) (c 1) (c 2) (c 3) (c 4)

/-- Exact rational upper bound (`E0 / E1 / E2 / FnaTab`) for a `CovSummary`. -/
def covEval (cs : CovSummary) : ℚ :=
  match cs with
  | .cutOnly mc => if (mc &&& 31) == 31 then 1 else 0
  | .one mc m1 =>
    if (mc &&& 31) == 31 then 1
    else if ((mc ||| m1) &&& 31) == 31 then
      (e1NumVal (pop5 (31 ^^^ (mc &&& 31))) : ℚ) / ((rankCount : ℚ) ^ 2)
    else 0
  | .two mc m1 m2 =>
    if (mc &&& 31) == 31 then 1
    else if ((mc ||| m1 ||| m2) &&& 31) == 31 then
      let rem := 31 ^^^ (mc &&& 31)
      let u1 := m1 &&& rem
      let u2 := m2 &&& rem
      let c := pop5 (u1 &&& u2)
      let a := pop5 (u1 &&& (31 ^^^ (u2 &&& 31)))
      let b := pop5 (u2 &&& (31 ^^^ (u1 &&& 31)))
      (e2NumVal (min a b) (max a b) c : ℚ) / ((rankCount : ℚ) ^ 3)
    else 0
  | .many mc c0 c1 c2 c3 c4 =>
    (fnaLookup (bitAt mc) ![c0, c1, c2, c3, c4] : ℚ) / 1000000000

/-- Soundness invariant connecting a `CovSummary` to actual `(mc, D)` supported on donor set `S`. -/
def CovSummary.Sound {k : ℕ} (S : Finset (Fin k)) (mc : Fin 5 → Bool)
    (D : Fin 5 → Finset (Fin k)) : CovSummary → Prop
  | .cutOnly mc0 =>
      (∀ u, mc u = true → bitAt mc0 u = true) ∧
      (∀ u, bitAt mc0 u = false → D u = ∅)
  | .one mc0 m1 =>
      ∃ d₁ ∈ S,
        (∀ u, mc u = true → bitAt mc0 u = true) ∧
        (∀ u, bitAt mc0 u = false → D u ⊆ {d₁} ∧ (d₁ ∈ D u → bitAt m1 u = true))
  | .two mc0 m1 m2 =>
      ∃ d₁ ∈ S, ∃ d₂ ∈ S, d₁ ≠ d₂ ∧
        (∀ u, mc u = true → bitAt mc0 u = true) ∧
        (∀ u, bitAt mc0 u = false → D u ⊆ {d₁, d₂} ∧
          (d₁ ∈ D u → bitAt m1 u = true) ∧ (d₂ ∈ D u → bitAt m2 u = true))
  | .many mc0 c0 c1 c2 c3 c4 =>
      (∀ u, mc u = true → bitAt mc0 u = true) ∧
      (∀ u, bitAt mc0 u = false → (D u).card ≤ ![c0, c1, c2, c3, c4] u)

/-- Monotonicity of `cdf5 (blockHeight mc D X)` in `(mc, D)`. -/
theorem cdf5_avgK_mono {k : ℕ} (mc₁ mc₂ : Fin 5 → Bool) (D₁ D₂ : Fin 5 → Finset (Fin k))
    (hmc : ∀ u : Fin 5, mc₁ u = true → mc₂ u = true)
    (hD : ∀ u : Fin 5, mc₂ u = false → D₁ u ⊆ D₂ u) :
    avgK k (fun X => (cdf5 (blockHeight mc₁ D₁ X) : ℚ) / (rankCount : ℚ)) ≤
    avgK k (fun X => (cdf5 (blockHeight mc₂ D₂ X) : ℚ) / (rankCount : ℚ)) := by
  unfold avgK
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) (by positivity)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  unfold cdf5
  refine Finset.card_le_card fun w hw => ?_
  obtain ⟨_, hbel⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩
  have hu := hbel u
  unfold blockHeight at hu ⊢
  cases hm2 : mc₂ u
  · have hm1 : mc₁ u = false := by
      cases h1 : mc₁ u
      · rfl
      · exact absurd (hmc u h1) (by rw [hm2]; decide)
    rw [hm1] at hu
    simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢
    exact lt_of_lt_of_le hu (Finset.sup_mono (hD u hm2))
  · simp only [↓reduceIte]
    exact ((Route.unrank w).getD u.val 0).isLt

/-- Every `CovSummary` sound for `(mc, D)` yields a certified upper bound on expected `cdf5` coverage! -/
theorem cdf5_avgK_le_covEval {k : ℕ} {S : Finset (Fin k)} {mc : Fin 5 → Bool}
    {D : Fin 5 → Finset (Fin k)} {cs : CovSummary} (hs : cs.Sound S mc D) :
    avgK k (fun X => (cdf5 (blockHeight mc D X) : ℚ) / (rankCount : ℚ)) ≤ covEval cs := by
  cases cs with
  | cutOnly mc0 =>
    obtain ⟨hmc, hD⟩ := hs
    unfold covEval; dsimp only
    by_cases hall : (mc0 &&& 31) == 31
    · rw [if_pos hall]
      have h1 : ∀ u, bitAt mc0 u = true := (mask_eq_31_iff mc0).mp (beq_iff_eq.mp hall)
      calc _ ≤ avgK k (fun X => (cdf5 (blockHeight (bitAt mc0) D X) : ℚ) / (rankCount : ℚ)) :=
              cdf5_avgK_mono mc (bitAt mc0) D D hmc (fun u hu => by rw [h1 u] at hu)
        _ = 1 := cdf5_avgK_eq_E0_full k (bitAt mc0) D h1
    · rw [if_neg hall]
      have hex : ∃ u : Fin 5, bitAt mc0 u = false := by
        by_contra hnone; push Not at hnone
        have htrue : ∀ u : Fin 5, bitAt mc0 u = true := fun u => by
          cases hb : bitAt mc0 u; exact absurd hb (hnone u); rfl
        exact hall (beq_iff_eq.mpr ((mask_eq_31_iff mc0).mpr htrue))
      obtain ⟨u₀, hu₀⟩ := hex
      have hmc0 : mc u₀ = false := by
        cases h : mc u₀
        · rfl
        · exact absurd (hmc u₀ h) (by rw [hu₀]; decide)
      rw [cdf5_avgK_eq_E0_zero k mc D ⟨u₀, hmc0, hD u₀ hu₀⟩]
  | one mc0 m1 =>
    obtain ⟨d₁, _, hmc, hD⟩ := hs
    unfold covEval; dsimp only
    by_cases hall : (mc0 &&& 31) == 31
    · rw [if_pos hall]
      have h1 : ∀ u, bitAt mc0 u = true := (mask_eq_31_iff mc0).mp (beq_iff_eq.mp hall)
      calc _ ≤ avgK k (fun X => (cdf5 (blockHeight (bitAt mc0) D X) : ℚ) / (rankCount : ℚ)) :=
              cdf5_avgK_mono mc (bitAt mc0) D D hmc (fun u hu => by rw [h1 u] at hu)
        _ = 1 := cdf5_avgK_eq_E0_full k (bitAt mc0) D h1
    · rw [if_neg hall]
      by_cases hcov : ((mc0 ||| m1) &&& 31) == 31
      · rw [if_pos hcov]
        have h1 : ∀ u, bitAt mc0 u = false → D u ⊆ {d₁} := fun u hu => (hD u hu).1
        calc _ ≤ avgK k (fun X => (cdf5 (blockHeight (bitAt mc0) (fun _ => {d₁}) X) : ℚ) / (rankCount : ℚ)) :=
                cdf5_avgK_mono mc (bitAt mc0) D (fun _ => {d₁}) hmc h1
          _ = (e1NumVal (Finset.univ.filter (fun u : Fin 5 => bitAt mc0 u = false)).card : ℚ) / ((rankCount : ℚ) ^ 2) :=
                cdf5_avgK_eq_E1 k (bitAt mc0) (fun _ => {d₁}) d₁ (fun _ _ => rfl)
          _ = _ := by
                congr 2; congr 1; unfold pop5; congr 1; ext u
                simp [bitAt_xor31]
      · rw [if_neg hcov]
        have hex : ∃ u : Fin 5, bitAt (mc0 ||| m1) u = false := by
          by_contra hnone; push Not at hnone
          have htrue : ∀ u : Fin 5, bitAt (mc0 ||| m1) u = true := fun u => by
            cases hb : bitAt (mc0 ||| m1) u; exact absurd hb (hnone u); rfl
          exact hcov (beq_iff_eq.mpr ((mask_eq_31_iff _).mpr htrue))
        obtain ⟨u₀, hu₀⟩ := hex
        rw [bitAt_or, Bool.or_eq_false_iff] at hu₀
        have hmc0 : mc u₀ = false := by
          cases h : mc u₀
          · rfl
          · exact absurd (hmc u₀ h) (by rw [hu₀.1]; decide)
        have hD0 : D u₀ = ∅ := by
          ext d; simp only [Finset.notMem_empty, iff_false]
          intro hd
          have hd1 : d = d₁ := Finset.mem_singleton.mp ((hD u₀ hu₀.1).1 hd)
          subst hd1
          exact absurd ((hD u₀ hu₀.1).2 hd) (by rw [hu₀.2]; decide)
        rw [cdf5_avgK_eq_E0_zero k mc D ⟨u₀, hmc0, hD0⟩]
  | two mc0 m1 m2 =>
    obtain ⟨d₁, _, d₂, _, hne, hmc, hD⟩ := hs
    unfold covEval; dsimp only
    by_cases hall : (mc0 &&& 31) == 31
    · rw [if_pos hall]
      have h1 : ∀ u, bitAt mc0 u = true := (mask_eq_31_iff mc0).mp (beq_iff_eq.mp hall)
      calc _ ≤ avgK k (fun X => (cdf5 (blockHeight (bitAt mc0) D X) : ℚ) / (rankCount : ℚ)) :=
              cdf5_avgK_mono mc (bitAt mc0) D D hmc (fun u hu => by rw [h1 u] at hu)
        _ = 1 := cdf5_avgK_eq_E0_full k (bitAt mc0) D h1
    · rw [if_neg hall]
      by_cases hcov : ((mc0 ||| m1 ||| m2) &&& 31) == 31
      · rw [if_pos hcov]
        have hcovAll : ∀ u : Fin 5, bitAt mc0 u = false → bitAt m1 u = true ∨ bitAt m2 u = true := by
          intro u hu
          have h := (mask_eq_31_iff _).mp (beq_iff_eq.mp hcov) u
          rw [bitAt_or, bitAt_or, hu, Bool.false_or, Bool.or_eq_true] at h
          exact h
        let D' : Fin 5 → Finset (Fin k) := fun u =>
          (if bitAt m1 u then {d₁} else ∅) ∪ (if bitAt m2 u then {d₂} else ∅)
        have hsub : ∀ u : Fin 5, bitAt mc0 u = false → D u ⊆ D' u := by
          intro u hu d hd
          obtain ⟨h12, hm1, hm2⟩ := hD u hu
          rcases (by simpa using h12 hd : d = d₁ ∨ d = d₂) with rfl | rfl
          · exact Finset.mem_union_left _ (by simp [hm1 hd])
          · exact Finset.mem_union_right _ (by simp [hm2 hd])
        have hD' : ∀ u : Fin 5, bitAt mc0 u = false → D' u ⊆ {d₁, d₂} ∧ (D' u).Nonempty := by
          intro u hu
          refine ⟨fun d hd => ?_, ?_⟩
          · rcases Finset.mem_union.mp hd with h1 | h2
            · split_ifs at h1 <;> simp_all
            · split_ifs at h2 <;> simp_all
          · rcases hcovAll u hu with h1 | h2
            · exact ⟨d₁, Finset.mem_union_left _ (by simp [h1])⟩
            · exact ⟨d₂, Finset.mem_union_right _ (by simp [h2])⟩
        calc _ ≤ avgK k (fun X => (cdf5 (blockHeight (bitAt mc0) D' X) : ℚ) / (rankCount : ℚ)) :=
                cdf5_avgK_mono mc (bitAt mc0) D D' hmc hsub
          _ = _ := by
                rw [cdf5_avgK_eq_E2 k (bitAt mc0) D' d₁ d₂ hne hD']
                have ha : (Finset.univ.filter (fun u : Fin 5 => bitAt mc0 u = false ∧ D' u = {d₁})).card =
                    pop5 ((m1 &&& (31 ^^^ (mc0 &&& 31))) &&& (31 ^^^ (((m2 &&& (31 ^^^ (mc0 &&& 31)))) &&& 31))) := by
                  unfold pop5; congr 1; ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitAt_and, bitAt_xor31,
                    Bool.and_eq_true, Bool.not_eq_true']
                  constructor
                  · rintro ⟨h0, heq⟩
                    have h1 : bitAt m1 u = true := by
                      cases hm1 : bitAt m1 u
                      · have : d₁ ∈ D' u := by rw [heq]; simp
                        simp only [D', hm1, Bool.false_eq_true, ↓reduceIte, Finset.empty_union] at this
                        split_ifs at this <;> simp_all
                      · rfl
                    have h2 : bitAt m2 u = false := by
                      cases hm2 : bitAt m2 u
                      · rfl
                      · have : d₂ ∈ D' u := Finset.mem_union_right _ (by simp [hm2])
                        rw [heq] at this; exact absurd (Finset.mem_singleton.mp this) hne.symm
                    exact ⟨⟨h1, h0⟩, by simp [h2]⟩
                  · rintro ⟨⟨h1, h0⟩, h2⟩
                    have hm2 : bitAt m2 u = false := by
                      cases hm : bitAt m2 u
                      · rfl
                      · simp [hm, h0] at h2
                    exact ⟨h0, by simp [D', h1, hm2]⟩
                have hb : (Finset.univ.filter (fun u : Fin 5 => bitAt mc0 u = false ∧ D' u = {d₂})).card =
                    pop5 ((m2 &&& (31 ^^^ (mc0 &&& 31))) &&& (31 ^^^ (((m1 &&& (31 ^^^ (mc0 &&& 31)))) &&& 31))) := by
                  unfold pop5; congr 1; ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitAt_and, bitAt_xor31,
                    Bool.and_eq_true, Bool.not_eq_true']
                  constructor
                  · rintro ⟨h0, heq⟩
                    have h2 : bitAt m2 u = true := by
                      cases hm2 : bitAt m2 u
                      · have : d₂ ∈ D' u := by rw [heq]; simp
                        simp only [D', hm2, Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at this
                        split_ifs at this <;> simp_all
                      · rfl
                    have h1 : bitAt m1 u = false := by
                      cases hm1 : bitAt m1 u
                      · rfl
                      · have : d₁ ∈ D' u := Finset.mem_union_left _ (by simp [hm1])
                        rw [heq] at this; exact absurd (Finset.mem_singleton.mp this) hne
                    exact ⟨⟨h2, h0⟩, by simp [h1]⟩
                  · rintro ⟨⟨h2, h0⟩, h1⟩
                    have hm1 : bitAt m1 u = false := by
                      cases hm : bitAt m1 u
                      · rfl
                      · simp [hm, h0] at h1
                    exact ⟨h0, by simp [D', hm1, h2]⟩
                have hc : (Finset.univ.filter (fun u : Fin 5 => bitAt mc0 u = false ∧ D' u = {d₁, d₂})).card =
                    pop5 ((m1 &&& (31 ^^^ (mc0 &&& 31))) &&& (m2 &&& (31 ^^^ (mc0 &&& 31)))) := by
                  unfold pop5; congr 1; ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitAt_and, bitAt_xor31,
                    Bool.and_eq_true, Bool.not_eq_true']
                  constructor
                  · rintro ⟨h0, heq⟩
                    have h1 : bitAt m1 u = true := by
                      cases hm1 : bitAt m1 u
                      · have : d₁ ∈ D' u := by rw [heq]; simp
                        simp only [D', hm1, Bool.false_eq_true, ↓reduceIte, Finset.empty_union] at this
                        split_ifs at this <;> simp_all
                      · rfl
                    have h2 : bitAt m2 u = true := by
                      cases hm2 : bitAt m2 u
                      · have : d₂ ∈ D' u := by rw [heq]; simp
                        simp only [D', hm2, Bool.false_eq_true, ↓reduceIte, Finset.union_empty] at this
                        split_ifs at this; simp_all
                      · rfl
                    exact ⟨⟨h1, h0⟩, ⟨h2, h0⟩⟩
                  · rintro ⟨⟨h1, h0⟩, ⟨h2, _⟩⟩
                    exact ⟨h0, by ext x; simp [D', h1, h2]⟩
                rw [ha, hb, hc]
      · rw [if_neg hcov]
        have hex : ∃ u : Fin 5, bitAt (mc0 ||| m1 ||| m2) u = false := by
          by_contra hnone; push Not at hnone
          have htrue : ∀ u : Fin 5, bitAt (mc0 ||| m1 ||| m2) u = true := fun u => by
            cases hb : bitAt (mc0 ||| m1 ||| m2) u; exact absurd hb (hnone u); rfl
          exact hcov (beq_iff_eq.mpr ((mask_eq_31_iff _).mpr htrue))
        obtain ⟨u₀, hu₀⟩ := hex
        rw [bitAt_or, bitAt_or, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hu₀
        have hmc0 : mc u₀ = false := by
          cases h : mc u₀
          · rfl
          · exact absurd (hmc u₀ h) (by rw [hu₀.1.1]; decide)
        have hD0 : D u₀ = ∅ := by
          ext d; simp only [Finset.notMem_empty, iff_false]
          intro hd
          obtain ⟨h12, hm1, hm2⟩ := hD u₀ hu₀.1.1
          rcases (by simpa using h12 hd : d = d₁ ∨ d = d₂) with rfl | rfl
          · exact absurd (hm1 hd) (by rw [hu₀.1.2]; decide)
          · exact absurd (hm2 hd) (by rw [hu₀.2]; decide)
        rw [cdf5_avgK_eq_E0_zero k mc D ⟨u₀, hmc0, hD0⟩]
  | many mc0 c0 c1 c2 c3 c4 =>
    obtain ⟨hmc, hcnt⟩ := hs
    unfold covEval; dsimp only
    calc _ ≤ Fna mc (fun u => (D u).card) := cdf5_avgK_le_Fna k mc D
      _ ≤ Fna (bitAt mc0) ![c0, c1, c2, c3, c4] := by
            unfold Fna
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
            refine Finset.prod_le_prod (fun u _ => by
              cases mc u
              · exact naCoordProb_nonneg _ _
              · norm_num) (fun u _ => ?_)
            cases hm0 : bitAt mc0 u
            · have hm : mc u = false := by
                cases h : mc u
                · rfl
                · exact absurd (hmc u h) (by rw [hm0]; decide)
              simp only [hm, Bool.false_eq_true, ↓reduceIte]
              exact naCoordProb_mono (wordVec w u) (hcnt u hm0)
            · simp only [↓reduceIte]
              cases mc u
              · exact naCoordProb_le_one _ _
              · exact le_rfl
      _ ≤ (fnaLookup (bitAt mc0) ![c0, c1, c2, c3, c4] : ℚ) / 1000000000 :=
            Fna_le_fnaLookup (bitAt mc0) ![c0, c1, c2, c3, c4]


/-! ### 2e. `CovSummary` Monoid Soundness (`zero`, `single`, `addFresh`, `merge`) -/

private lemma vec5_apply {α : Type*} (f : Fin 5 → α) (u : Fin 5) :
    ![f 0, f 1, f 2, f 3, f 4] u = f u := by
  fin_cases u <;> rfl

private lemma bitAt_pow2_ite (k u : Fin 5) (p : Prop) [Decidable p] :
    bitAt (if p then 2 ^ k.val else 0) u = (decide p && decide (k = u)) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, decide_true, Bool.true_and]
    fin_cases k <;> fin_cases u <;> decide
  · simp only [hp, ↓reduceIte, decide_false, Bool.false_and]
    exact bitAt_zero u

private lemma bitAt_cap5 (mc1 : ℕ) (raw : Fin 5 → ℕ) (u : Fin 5) :
    bitAt ((mc1 |||
      (if 5 ≤ raw 0 then 1 else 0) |||
      (if 5 ≤ raw 1 then 2 else 0) |||
      (if 5 ≤ raw 2 then 4 else 0) |||
      (if 5 ≤ raw 3 then 8 else 0) |||
      (if 5 ≤ raw 4 then 16 else 0)) &&& 31) u =
    (bitAt mc1 u || decide (5 ≤ raw u)) := by
  rw [bitAt_and, bitAt_31, Bool.and_true]
  simp only [bitAt_or]
  have h0 := bitAt_pow2_ite 0 u (5 ≤ raw 0)
  have h1 := bitAt_pow2_ite 1 u (5 ≤ raw 1)
  have h2 := bitAt_pow2_ite 2 u (5 ≤ raw 2)
  have h3 := bitAt_pow2_ite 3 u (5 ≤ raw 3)
  have h4 := bitAt_pow2_ite 4 u (5 ≤ raw 4)
  change (((((bitAt mc1 u || bitAt (if 5 ≤ raw 0 then 2 ^ (0 : Fin 5).val else 0) u) ||
    bitAt (if 5 ≤ raw 1 then 2 ^ (1 : Fin 5).val else 0) u) ||
    bitAt (if 5 ≤ raw 2 then 2 ^ (2 : Fin 5).val else 0) u) ||
    bitAt (if 5 ≤ raw 3 then 2 ^ (3 : Fin 5).val else 0) u) ||
    bitAt (if 5 ≤ raw 4 then 2 ^ (4 : Fin 5).val else 0) u) = _
  rw [h0, h1, h2, h3, h4]
  fin_cases u <;> simp

theorem CovSummary.Sound.zero {k : ℕ} :
    CovSummary.Sound (k := k) ∅ (fun _ => false) (fun _ => ∅) (.cutOnly 0) :=
  ⟨fun _ h => Bool.noConfusion h, fun _ _ => rfl⟩

/-- Adding a fresh donor `d ∉ S` (with `D' u ⊆ {d}`) preserves `CovSummary.Sound` under `covAddMask`. -/
theorem CovSummary.Sound.addFresh {k : ℕ} {S : Finset (Fin k)} {d : Fin k} (hd : d ∉ S)
    {mc mc' : Fin 5 → Bool} {D D' : Fin 5 → Finset (Fin k)}
    {cs : CovSummary} (hs : cs.Sound S mc D)
    {mc_d mw_d : ℕ}
    (hmc' : ∀ u, mc' u = true → bitAt mc_d u = true)
    (hD' : ∀ u, D' u ⊆ {d} ∧ (d ∈ D' u → bitAt mw_d u = true)) :
    (covAddMask cs mc_d mw_d).Sound (insert d S)
      (fun u => mc u || mc' u) (fun u => D u ∪ D' u) := by
  have hmc_or : ∀ (mc0 : ℕ), (∀ u, mc u = true → bitAt mc0 u = true) →
      ∀ u, (mc u || mc' u) = true → bitAt ((mc0 ||| mc_d) &&& 31) u = true := by
    intro mc0 h0 u hu
    rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, Bool.or_eq_true]
    rcases Bool.or_eq_true_iff.mp hu with h | h
    · exact Or.inl (h0 u h)
    · exact Or.inr (hmc' u h)
  have hrem_bit : ∀ (mc0 : ℕ) (m : ℕ) (u : Fin 5),
      bitAt ((mc0 ||| mc_d) &&& 31) u = false →
      bitAt (m &&& (31 ^^^ ((mc0 ||| mc_d) &&& 31))) u = bitAt m u := by
    intro mc0 m u h0
    rw [bitAt_and, bitAt_xor31]; rw [bitAt_and, bitAt_31, Bool.and_true] at h0; rw [h0]; simp
  have h0_split : ∀ (mc0 : ℕ) (u : Fin 5),
      bitAt ((mc0 ||| mc_d) &&& 31) u = false → bitAt mc0 u = false ∧ bitAt mc_d u = false := by
    intro mc0 u h0
    rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, Bool.or_eq_false_iff] at h0
    exact h0
  cases cs with
  | cutOnly mc0 =>
    obtain ⟨hmc0, hD0⟩ := hs
    unfold covAddMask; dsimp only
    by_cases h31 : ((mc0 ||| mc_d) &&& 31) == 31
    · rw [if_pos h31]
      exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
    · rw [if_neg h31]
      by_cases hmw : (mw_d &&& (31 ^^^ ((mc0 ||| mc_d) &&& 31))) == 0
      · rw [if_pos hmw]
        refine ⟨hmc_or mc0 hmc0, fun u hu => ?_⟩
        have h0 := (h0_split mc0 u hu).1
        dsimp only
        rw [hD0 u h0, Finset.empty_union]
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxd : x = d := Finset.mem_singleton.mp ((hD' u).1 hx)
        subst hxd
        have hm := (hD' u).2 hx
        have hzero : bitAt (mw_d &&& (31 ^^^ ((mc0 ||| mc_d) &&& 31))) u = false := by rw [beq_iff_eq.mp hmw, bitAt_zero]
        rw [hrem_bit mc0 mw_d u hu, hm] at hzero
        exact Bool.noConfusion hzero
      · rw [if_neg hmw]
        refine ⟨d, Finset.mem_insert_self d S, hmc_or mc0 hmc0, fun u hu => ?_⟩
        have h0 := (h0_split mc0 u hu).1
        dsimp only
        rw [hD0 u h0, Finset.empty_union]
        exact ⟨(hD' u).1, fun hx => by rw [hrem_bit mc0 mw_d u hu]; exact (hD' u).2 hx⟩
  | one mc0 m1_0 =>
    obtain ⟨d₁, hd₁S, hmc0, hD0⟩ := hs
    have hne : d₁ ≠ d := fun h => hd (h ▸ hd₁S)
    unfold covAddMask; dsimp only
    by_cases h31 : ((mc0 ||| mc_d) &&& 31) == 31
    · rw [if_pos h31]
      exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
    · rw [if_neg h31]
      set mc := (mc0 ||| mc_d) &&& 31
      set rem := 31 ^^^ mc
      set m1 := m1_0 &&& rem
      set mw := mw_d &&& rem
      have hD_emp : m1 == 0 → ∀ u, bitAt mc u = false → D u = ∅ := by
        intro hm1 u hu
        have h0 := (h0_split mc0 u hu).1
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxd1 : x = d₁ := Finset.mem_singleton.mp ((hD0 u h0).1 hx)
        subst hxd1
        have hb := (hD0 u h0).2 hx
        have hz : bitAt m1 u = false := by rw [beq_iff_eq.mp hm1, bitAt_zero]
        rw [hrem_bit mc0 m1_0 u hu, hb] at hz; exact Bool.noConfusion hz
      have hD'_emp : mw == 0 → ∀ u, bitAt mc u = false → D' u = ∅ := by
        intro hmw u hu
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxd : x = d := Finset.mem_singleton.mp ((hD' u).1 hx)
        subst hxd
        have hb := (hD' u).2 hx
        have hz : bitAt mw u = false := by rw [beq_iff_eq.mp hmw, bitAt_zero]
        rw [hrem_bit mc0 mw_d u hu, hb] at hz; exact Bool.noConfusion hz
      by_cases hm1 : m1 == 0
      · rw [if_pos hm1]
        by_cases hmw : mw == 0
        · rw [if_pos hmw]
          exact ⟨hmc_or mc0 hmc0, fun u hu => by dsimp only; rw [hD_emp hm1 u hu, hD'_emp hmw u hu, Finset.empty_union]⟩
        · rw [if_neg hmw]
          refine ⟨d, Finset.mem_insert_self d S, hmc_or mc0 hmc0, fun u hu => ?_⟩
          dsimp only
          rw [hD_emp hm1 u hu, Finset.empty_union]
          exact ⟨(hD' u).1, fun hx => by rw [hrem_bit mc0 mw_d u hu]; exact (hD' u).2 hx⟩
      · rw [if_neg hm1]
        by_cases hmw : mw == 0
        · rw [if_pos hmw]
          refine ⟨d₁, Finset.mem_insert_of_mem hd₁S, hmc_or mc0 hmc0, fun u hu => ?_⟩
          dsimp only
          rw [hD'_emp hmw u hu, Finset.union_empty]
          have h0 := (h0_split mc0 u hu).1
          exact ⟨(hD0 u h0).1, fun hx => by rw [hrem_bit mc0 m1_0 u hu]; exact (hD0 u h0).2 hx⟩
        · rw [if_neg hmw]
          -- Handle both `m1 ≤ mw` and `mw < m1` uniformly
          have hmem : ∀ u, bitAt mc u = false →
              D u ∪ D' u ⊆ {d₁, d} ∧
              (d₁ ∈ D u ∪ D' u → bitAt m1 u = true) ∧
              (d ∈ D u ∪ D' u → bitAt mw u = true) := by
            intro u hu
            have h0 := (h0_split mc0 u hu).1
            refine ⟨fun x hx => ?_, fun hx => ?_, fun hx => ?_⟩
            · rcases Finset.mem_union.mp hx with h | h
              · have := Finset.mem_singleton.mp ((hD0 u h0).1 h); simp [this]
              · have := Finset.mem_singleton.mp ((hD' u).1 h); simp [this]
            · rcases Finset.mem_union.mp hx with h | h
              · rw [hrem_bit mc0 m1_0 u hu]; exact (hD0 u h0).2 h
              · exact absurd (Finset.mem_singleton.mp ((hD' u).1 h)) hne
            · rcases Finset.mem_union.mp hx with h | h
              · exact absurd (Finset.mem_singleton.mp ((hD0 u h0).1 h)) hne.symm
              · rw [hrem_bit mc0 mw_d u hu]; exact (hD' u).2 h
          split_ifs
          · exact ⟨d₁, Finset.mem_insert_of_mem hd₁S, d, Finset.mem_insert_self d S, hne,
              hmc_or mc0 hmc0, hmem⟩
          · refine ⟨d, Finset.mem_insert_self d S, d₁, Finset.mem_insert_of_mem hd₁S, hne.symm,
              hmc_or mc0 hmc0, fun u hu => ?_⟩
            obtain ⟨hsub, hm1u, hmwu⟩ := hmem u hu
            exact ⟨by simpa only [Finset.pair_comm] using hsub, hmwu, hm1u⟩
  | two mc0 m1_0 m2_0 =>
    obtain ⟨d₁, hd₁S, d₂, hd₂S, hne12, hmc0, hD0⟩ := hs
    have hne1 : d₁ ≠ d := fun h => hd (h ▸ hd₁S)
    have hne2 : d₂ ≠ d := fun h => hd (h ▸ hd₂S)
    unfold covAddMask; dsimp only
    by_cases h31 : ((mc0 ||| mc_d) &&& 31) == 31
    · rw [if_pos h31]
      exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
    · rw [if_neg h31]
      set mc := (mc0 ||| mc_d) &&& 31
      set rem := 31 ^^^ mc
      set m1 := m1_0 &&& rem
      set m2 := m2_0 &&& rem
      set mw := mw_d &&& rem
      have h1_not : m1 == 0 → ∀ u, bitAt mc u = false → d₁ ∉ D u := by
        intro h u hu hmem
        have h0 := (h0_split mc0 u hu).1
        have hz : bitAt m1 u = false := by rw [beq_iff_eq.mp h, bitAt_zero]
        rw [hrem_bit mc0 m1_0 u hu, (hD0 u h0).2.1 hmem] at hz; exact Bool.noConfusion hz
      have h2_not : m2 == 0 → ∀ u, bitAt mc u = false → d₂ ∉ D u := by
        intro h u hu hmem
        have h0 := (h0_split mc0 u hu).1
        have hz : bitAt m2 u = false := by rw [beq_iff_eq.mp h, bitAt_zero]
        rw [hrem_bit mc0 m2_0 u hu, (hD0 u h0).2.2 hmem] at hz; exact Bool.noConfusion hz
      have hw_emp : mw == 0 → ∀ u, bitAt mc u = false → D' u = ∅ := by
        intro h u hu
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxd : x = d := Finset.mem_singleton.mp ((hD' u).1 hx); subst hxd
        have hz : bitAt mw u = false := by rw [beq_iff_eq.mp h, bitAt_zero]
        rw [hrem_bit mc0 mw_d u hu, (hD' u).2 hx] at hz; exact Bool.noConfusion hz
      have hD_sub1 : m2 == 0 → ∀ u, bitAt mc u = false → D u ⊆ {d₁} := by
        intro h u hu x hx
        have h0 := (h0_split mc0 u hu).1
        rcases (by simpa using (hD0 u h0).1 hx : x = d₁ ∨ x = d₂) with rfl | rfl
        · simp
        · exact absurd hx (h2_not h u hu)
      have hD_sub2 : m1 == 0 → ∀ u, bitAt mc u = false → D u ⊆ {d₂} := by
        intro h u hu x hx
        have h0 := (h0_split mc0 u hu).1
        rcases (by simpa using (hD0 u h0).1 hx : x = d₁ ∨ x = d₂) with rfl | rfl
        · exact absurd hx (h1_not h u hu)
        · simp
      have hD_emp12 : m1 == 0 → m2 == 0 → ∀ u, bitAt mc u = false → D u = ∅ := by
        intro h1 h2 u hu
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have h0 := (h0_split mc0 u hu).1
        rcases (by simpa using (hD0 u h0).1 hx : x = d₁ ∨ x = d₂) with rfl | rfl
        · exact absurd hx (h1_not h1 u hu)
        · exact absurd hx (h2_not h2 u hu)
      by_cases hm12 : (m1 == 0 && m2 == 0) = true
      · rw [if_pos hm12]
        obtain ⟨hm1, hm2⟩ := Bool.and_eq_true_iff.mp hm12
        by_cases hmw : mw == 0
        · rw [if_pos hmw]
          exact ⟨hmc_or mc0 hmc0, fun u hu => by dsimp only; rw [hD_emp12 hm1 hm2 u hu, hw_emp hmw u hu, Finset.empty_union]⟩
        · rw [if_neg hmw]
          refine ⟨d, Finset.mem_insert_self d S, hmc_or mc0 hmc0, fun u hu => ?_⟩
          dsimp only
          rw [hD_emp12 hm1 hm2 u hu, Finset.empty_union]
          exact ⟨(hD' u).1, fun hx => by rw [hrem_bit mc0 mw_d u hu]; exact (hD' u).2 hx⟩
      · rw [if_neg hm12]
        by_cases hm1 : m1 == 0
        · rw [if_pos hm1]
          by_cases hmw : mw == 0
          · rw [if_pos hmw]
            refine ⟨d₂, Finset.mem_insert_of_mem hd₂S, hmc_or mc0 hmc0, fun u hu => ?_⟩
            dsimp only
            rw [hw_emp hmw u hu, Finset.union_empty]
            have h0 := (h0_split mc0 u hu).1
            exact ⟨hD_sub2 hm1 u hu, fun hx => by rw [hrem_bit mc0 m2_0 u hu]; exact (hD0 u h0).2.2 hx⟩
          · rw [if_neg hmw]
            have hmem : ∀ u, bitAt mc u = false → D u ∪ D' u ⊆ {d₂, d} ∧
                (d₂ ∈ D u ∪ D' u → bitAt m2 u = true) ∧ (d ∈ D u ∪ D' u → bitAt mw u = true) := by
              intro u hu; have h0 := (h0_split mc0 u hu).1
              refine ⟨fun x hx => ?_, fun hx => ?_, fun hx => ?_⟩
              · rcases Finset.mem_union.mp hx with h | h
                · have := Finset.mem_singleton.mp (hD_sub2 hm1 u hu h); simp [this]
                · have := Finset.mem_singleton.mp ((hD' u).1 h); simp [this]
              · rcases Finset.mem_union.mp hx with h | h
                · rw [hrem_bit mc0 m2_0 u hu]; exact (hD0 u h0).2.2 h
                · exact absurd (Finset.mem_singleton.mp ((hD' u).1 h)) hne2
              · rcases Finset.mem_union.mp hx with h | h
                · exact absurd (Finset.mem_singleton.mp (hD_sub2 hm1 u hu h)) hne2.symm
                · rw [hrem_bit mc0 mw_d u hu]; exact (hD' u).2 h
            split_ifs
            · exact ⟨d₂, Finset.mem_insert_of_mem hd₂S, d, Finset.mem_insert_self d S, hne2, hmc_or mc0 hmc0, hmem⟩
            · refine ⟨d, Finset.mem_insert_self d S, d₂, Finset.mem_insert_of_mem hd₂S, hne2.symm, hmc_or mc0 hmc0, fun u hu => ?_⟩
              obtain ⟨hsub, h2u, hwu⟩ := hmem u hu
              exact ⟨by simpa only [Finset.pair_comm] using hsub, hwu, h2u⟩
        · rw [if_neg hm1]
          by_cases hm2 : m2 == 0
          · rw [if_pos hm2]
            by_cases hmw : mw == 0
            · rw [if_pos hmw]
              refine ⟨d₁, Finset.mem_insert_of_mem hd₁S, hmc_or mc0 hmc0, fun u hu => ?_⟩
              dsimp only
              rw [hw_emp hmw u hu, Finset.union_empty]
              have h0 := (h0_split mc0 u hu).1
              exact ⟨hD_sub1 hm2 u hu, fun hx => by rw [hrem_bit mc0 m1_0 u hu]; exact (hD0 u h0).2.1 hx⟩
            · rw [if_neg hmw]
              have hmem : ∀ u, bitAt mc u = false → D u ∪ D' u ⊆ {d₁, d} ∧
                  (d₁ ∈ D u ∪ D' u → bitAt m1 u = true) ∧ (d ∈ D u ∪ D' u → bitAt mw u = true) := by
                intro u hu; have h0 := (h0_split mc0 u hu).1
                refine ⟨fun x hx => ?_, fun hx => ?_, fun hx => ?_⟩
                · rcases Finset.mem_union.mp hx with h | h
                  · have := Finset.mem_singleton.mp (hD_sub1 hm2 u hu h); simp [this]
                  · have := Finset.mem_singleton.mp ((hD' u).1 h); simp [this]
                · rcases Finset.mem_union.mp hx with h | h
                  · rw [hrem_bit mc0 m1_0 u hu]; exact (hD0 u h0).2.1 h
                  · exact absurd (Finset.mem_singleton.mp ((hD' u).1 h)) hne1
                · rcases Finset.mem_union.mp hx with h | h
                  · exact absurd (Finset.mem_singleton.mp (hD_sub1 hm2 u hu h)) hne1.symm
                  · rw [hrem_bit mc0 mw_d u hu]; exact (hD' u).2 h
              split_ifs
              · exact ⟨d₁, Finset.mem_insert_of_mem hd₁S, d, Finset.mem_insert_self d S, hne1, hmc_or mc0 hmc0, hmem⟩
              · refine ⟨d, Finset.mem_insert_self d S, d₁, Finset.mem_insert_of_mem hd₁S, hne1.symm, hmc_or mc0 hmc0, fun u hu => ?_⟩
                obtain ⟨hsub, h1u, hwu⟩ := hmem u hu
                exact ⟨by simpa only [Finset.pair_comm] using hsub, hwu, h1u⟩
          · rw [if_neg hm2]
            by_cases hmw : mw == 0
            · rw [if_pos hmw]
              have hmem : ∀ u, bitAt mc u = false → D u ∪ D' u ⊆ {d₁, d₂} ∧
                  (d₁ ∈ D u ∪ D' u → bitAt m1 u = true) ∧ (d₂ ∈ D u ∪ D' u → bitAt m2 u = true) := by
                intro u hu; have h0 := (h0_split mc0 u hu).1
                rw [hw_emp hmw u hu, Finset.union_empty]
                exact ⟨(hD0 u h0).1,
                  fun hx => by rw [hrem_bit mc0 m1_0 u hu]; exact (hD0 u h0).2.1 hx,
                  fun hx => by rw [hrem_bit mc0 m2_0 u hu]; exact (hD0 u h0).2.2 hx⟩
              split_ifs
              · exact ⟨d₁, Finset.mem_insert_of_mem hd₁S, d₂, Finset.mem_insert_of_mem hd₂S, hne12, hmc_or mc0 hmc0, hmem⟩
              · refine ⟨d₂, Finset.mem_insert_of_mem hd₂S, d₁, Finset.mem_insert_of_mem hd₁S, hne12.symm, hmc_or mc0 hmc0, fun u hu => ?_⟩
                obtain ⟨hsub, h1u, h2u⟩ := hmem u hu
                exact ⟨by simpa only [Finset.pair_comm] using hsub, h2u, h1u⟩
            · rw [if_neg hmw]
              refine ⟨hmc_or mc0 hmc0, fun u hu => ?_⟩
              have h0 := (h0_split mc0 u hu).1
              have hval : ![if bitAt mc 0 then 0 else (if bitAt m1 0 then 1 else 0) + (if bitAt m2 0 then 1 else 0) + (if bitAt mw 0 then 1 else 0),
                  if bitAt mc 1 then 0 else (if bitAt m1 1 then 1 else 0) + (if bitAt m2 1 then 1 else 0) + (if bitAt mw 1 then 1 else 0),
                  if bitAt mc 2 then 0 else (if bitAt m1 2 then 1 else 0) + (if bitAt m2 2 then 1 else 0) + (if bitAt mw 2 then 1 else 0),
                  if bitAt mc 3 then 0 else (if bitAt m1 3 then 1 else 0) + (if bitAt m2 3 then 1 else 0) + (if bitAt mw 3 then 1 else 0),
                  if bitAt mc 4 then 0 else (if bitAt m1 4 then 1 else 0) + (if bitAt m2 4 then 1 else 0) + (if bitAt mw 4 then 1 else 0)] u =
                  (if bitAt m1 u then 1 else 0) + (if bitAt m2 u then 1 else 0) + (if bitAt mw u then 1 else 0) := by
                rw [vec5_apply (fun v => if bitAt mc v then 0 else (if bitAt m1 v then 1 else 0) + (if bitAt m2 v then 1 else 0) + (if bitAt mw v then 1 else 0)) u, hu]; rfl
              rw [hval]
              have hsub : D u ∪ D' u ⊆
                  (if bitAt m1 u then {d₁} else ∅) ∪ (if bitAt m2 u then {d₂} else ∅) ∪ (if bitAt mw u then {d} else ∅) := by
                intro x hx
                rcases Finset.mem_union.mp hx with h | h
                · rcases (by simpa using (hD0 u h0).1 h : x = d₁ ∨ x = d₂) with rfl | rfl
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
                      rw [if_pos (by rw [hrem_bit mc0 m1_0 u hu]; exact (hD0 u h0).2.1 h)]; simp))
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
                      rw [if_pos (by rw [hrem_bit mc0 m2_0 u hu]; exact (hD0 u h0).2.2 h)]; simp))
                · have hxd : x = d := Finset.mem_singleton.mp ((hD' u).1 h); subst hxd
                  exact Finset.mem_union_right _ (by
                    rw [if_pos (by rw [hrem_bit mc0 mw_d u hu]; exact (hD' u).2 h)]; simp)
              calc (D u ∪ D' u).card
                  ≤ ((if bitAt m1 u then ({d₁} : Finset (Fin k)) else ∅) ∪ (if bitAt m2 u then {d₂} else ∅) ∪ (if bitAt mw u then {d} else ∅)).card :=
                      Finset.card_le_card hsub
                _ ≤ ((if bitAt m1 u then ({d₁} : Finset (Fin k)) else ∅).card +
                     (if bitAt m2 u then ({d₂} : Finset (Fin k)) else ∅).card) +
                    (if bitAt mw u then ({d} : Finset (Fin k)) else ∅).card := by
                      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
                _ = _ := by split_ifs <;> simp
  | many mc0 c0 c1 c2 c3 c4 =>
    obtain ⟨hmc0, hcnt0⟩ := hs
    unfold covAddMask; dsimp only
    set mc1 := (mc0 ||| mc_d) &&& 31
    let raw : Fin 5 → ℕ := fun u =>
      if bitAt mc1 u then 5 else ![c0, c1, c2, c3, c4] u + if bitAt mw_d u then 1 else 0
    set mc := mc1 |||
      (if 5 ≤ raw 0 then 1 else 0) |||
      (if 5 ≤ raw 1 then 2 else 0) |||
      (if 5 ≤ raw 2 then 4 else 0) |||
      (if 5 ≤ raw 3 then 8 else 0) |||
      (if 5 ≤ raw 4 then 16 else 0)
    by_cases h31 : (mc &&& 31) == 31
    · rw [if_pos h31]
      exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
    · rw [if_neg h31]
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · rw [bitAt_cap5 mc1 raw u, Bool.or_eq_true]
        exact Or.inl (hmc_or mc0 hmc0 u hu)
      · rw [bitAt_cap5 mc1 raw u, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
        obtain ⟨hmc1_f, hlt5⟩ := hu
        have h0 := (h0_split mc0 u hmc1_f).1
        have hraw : raw u = ![c0, c1, c2, c3, c4] u + if bitAt mw_d u then 1 else 0 := by
          simp [raw, hmc1_f]
        have hvec : ![if 5 ≤ raw 0 then 0 else raw 0, if 5 ≤ raw 1 then 0 else raw 1,
            if 5 ≤ raw 2 then 0 else raw 2, if 5 ≤ raw 3 then 0 else raw 3,
            if 5 ≤ raw 4 then 0 else raw 4] u = raw u := by
          rw [vec5_apply (fun v => if 5 ≤ raw v then 0 else raw v) u, if_neg hlt5]
        rw [hvec, hraw]
        have hD'_card : (D' u).card ≤ if bitAt mw_d u then 1 else 0 := by
          by_cases hmw : bitAt mw_d u = true
          · rw [if_pos hmw]
            exact (Finset.card_le_card (hD' u).1).trans (by simp)
          · rw [if_neg hmw]
            have hemp : D' u = ∅ := by
              ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
              have hxd : x = d := Finset.mem_singleton.mp ((hD' u).1 hx); subst hxd
              exact hmw ((hD' u).2 hx)
            rw [hemp]; simp
        exact (Finset.card_union_le (D u) (D' u)).trans (Nat.add_le_add (hcnt0 u h0) hD'_card)

/-- Merging two disjoint donor groups preserves `CovSummary.Sound` under `covMerge`. -/
theorem CovSummary.Sound.merge {k : ℕ} {S₁ S₂ : Finset (Fin k)} (hdisj : Disjoint S₁ S₂)
    {mc₁ mc₂ : Fin 5 → Bool} {D₁ D₂ : Fin 5 → Finset (Fin k)}
    {cs₁ cs₂ : CovSummary} (h1 : cs₁.Sound S₁ mc₁ D₁) (h2 : cs₂.Sound S₂ mc₂ D₂) :
    (covMerge cs₁ cs₂).Sound (S₁ ∪ S₂) (fun u => mc₁ u || mc₂ u) (fun u => D₁ u ∪ D₂ u) := by
  -- Helper: weaken `S` to a superset `S'` in `Sound`
  have weaken : ∀ {A B : Finset (Fin k)} {mc : Fin 5 → Bool} {D : Fin 5 → Finset (Fin k)}
      {cs : CovSummary}, A ⊆ B → cs.Sound A mc D → cs.Sound B mc D := by
    intro A B mc D cs hsub hs
    cases cs with
    | cutOnly _ => exact hs
    | one _ _ => obtain ⟨d1, hd1, h⟩ := hs; exact ⟨d1, hsub hd1, h⟩
    | two _ _ _ => obtain ⟨d1, hd1, d2, hd2, h⟩ := hs; exact ⟨d1, hsub hd1, d2, hsub hd2, h⟩
    | many _ _ _ _ _ _ => exact hs
  -- Helper: `addFresh` when adding a `cutOnly mc2` (no new donor needed!)
  have addCut : ∀ {A B : Finset (Fin k)} {mA mB : Fin 5 → Bool} {DA DB : Fin 5 → Finset (Fin k)}
      {cs : CovSummary} {mc2 : ℕ}, cs.Sound A mA DA → (CovSummary.cutOnly mc2).Sound B mB DB →
      (covAddMask cs mc2 0).Sound (A ∪ B) (fun u => mA u || mB u) (fun u => DA u ∪ DB u) := by
    intro A B mA mB DA DB cs mc2 hsA hsB
    obtain ⟨hmB, hDB⟩ := hsB
    -- Note `DB u = ∅` whenever `bitAt mc2 u = false`; pick any `d` or prove directly by `cases cs`!
    -- Even simpler: if `k = 0`, `DB u = ∅` everywhere and `A = ∅`, handle `covAddMask cs mc2 0` directly:
    have hm_or : ∀ (mc0 : ℕ), (∀ u, mA u = true → bitAt mc0 u = true) →
        ∀ u, (mA u || mB u) = true → bitAt ((mc0 ||| mc2) &&& 31) u = true := by
      intro mc0 h0 u hu
      rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, Bool.or_eq_true]
      rcases Bool.or_eq_true_iff.mp hu with h | h
      · exact Or.inl (h0 u h)
      · exact Or.inr (hmB u h)
    have hDB0 : ∀ (mc0 : ℕ) (u : Fin 5), bitAt ((mc0 ||| mc2) &&& 31) u = false → DB u = ∅ := by
      intro mc0 u hu
      rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, Bool.or_eq_false_iff] at hu
      exact hDB u hu.2
    have h0_fst : ∀ (mc0 : ℕ) (u : Fin 5), bitAt ((mc0 ||| mc2) &&& 31) u = false → bitAt mc0 u = false := by
      intro mc0 u hu
      rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, Bool.or_eq_false_iff] at hu
      exact hu.1
    have hrem : ∀ (mc0 m : ℕ) (u : Fin 5), bitAt ((mc0 ||| mc2) &&& 31) u = false →
        bitAt (m &&& (31 ^^^ ((mc0 ||| mc2) &&& 31))) u = bitAt m u := by
      intro mc0 m u hu; rw [bitAt_and, bitAt_xor31]; rw [bitAt_and, bitAt_31, Bool.and_true] at hu; rw [hu]; simp
    cases cs with
    | cutOnly mc0 =>
      obtain ⟨hmA, hDA⟩ := hsA
      unfold covAddMask; dsimp only
      by_cases h31 : ((mc0 ||| mc2) &&& 31) == 31
      · rw [if_pos h31]; exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
      · rw [if_neg h31]
        have hz : (0 &&& (31 ^^^ ((mc0 ||| mc2) &&& 31))) == 0 := by simp
        rw [if_pos hz]
        exact ⟨hm_or mc0 hmA, fun u hu => by dsimp only; rw [hDA u (h0_fst mc0 u hu), hDB0 mc0 u hu, Finset.empty_union]⟩
    | one mc0 m1_0 =>
      obtain ⟨d1, hd1, hmA, hDA⟩ := hsA
      unfold covAddMask; dsimp only
      by_cases h31 : ((mc0 ||| mc2) &&& 31) == 31
      · rw [if_pos h31]; exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
      · rw [if_neg h31]
        have hz : (0 &&& (31 ^^^ ((mc0 ||| mc2) &&& 31))) == 0 := by simp
        by_cases hm1 : (m1_0 &&& (31 ^^^ ((mc0 ||| mc2) &&& 31))) == 0
        · rw [if_pos hm1, if_pos hz]
          refine ⟨hm_or mc0 hmA, fun u hu => ?_⟩
          dsimp only
          rw [hDB0 mc0 u hu, Finset.union_empty]
          ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
          have h0 := h0_fst mc0 u hu
          have hx1 := Finset.mem_singleton.mp ((hDA u h0).1 hx); subst hx1
          have hb : bitAt (m1_0 &&& (31 ^^^ ((mc0 ||| mc2) &&& 31))) u = false := by rw [beq_iff_eq.mp hm1, bitAt_zero]
          rw [hrem mc0 m1_0 u hu, (hDA u h0).2 hx] at hb; exact Bool.noConfusion hb
        · rw [if_neg hm1, if_pos hz]
          refine ⟨d1, Finset.mem_union_left B hd1, hm_or mc0 hmA, fun u hu => ?_⟩
          dsimp only
          rw [hDB0 mc0 u hu, Finset.union_empty]
          have h0 := h0_fst mc0 u hu
          exact ⟨(hDA u h0).1, fun hx => by rw [hrem mc0 m1_0 u hu]; exact (hDA u h0).2 hx⟩
    | two mc0 m1_0 m2_0 =>
      obtain ⟨d1, hd1, d2, hd2, hne, hmA, hDA⟩ := hsA
      unfold covAddMask; dsimp only
      by_cases h31 : ((mc0 ||| mc2) &&& 31) == 31
      · rw [if_pos h31]; exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
      · rw [if_neg h31]
        set mc := (mc0 ||| mc2) &&& 31
        set rem := 31 ^^^ mc
        set m1 := m1_0 &&& rem
        set m2 := m2_0 &&& rem
        have hz : (0 &&& rem) == 0 := by simp
        have h1_not : m1 == 0 → ∀ u, bitAt mc u = false → d1 ∉ DA u := fun h u hu hx => by
          have hb : bitAt m1 u = false := by rw [beq_iff_eq.mp h, bitAt_zero]
          rw [hrem mc0 m1_0 u hu, (hDA u (h0_fst mc0 u hu)).2.1 hx] at hb; exact Bool.noConfusion hb
        have h2_not : m2 == 0 → ∀ u, bitAt mc u = false → d2 ∉ DA u := fun h u hu hx => by
          have hb : bitAt m2 u = false := by rw [beq_iff_eq.mp h, bitAt_zero]
          rw [hrem mc0 m2_0 u hu, (hDA u (h0_fst mc0 u hu)).2.2 hx] at hb; exact Bool.noConfusion hb
        by_cases hm12 : (m1 == 0 && m2 == 0) = true
        · rw [if_pos hm12, if_pos hz]
          obtain ⟨hm1, hm2⟩ := Bool.and_eq_true_iff.mp hm12
          refine ⟨hm_or mc0 hmA, fun u hu => ?_⟩
          dsimp only
          rw [hDB0 mc0 u hu, Finset.union_empty]
          ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
          rcases (by simpa using (hDA u (h0_fst mc0 u hu)).1 hx : x = d1 ∨ x = d2) with rfl | rfl
          · exact h1_not hm1 u hu hx
          · exact h2_not hm2 u hu hx
        · rw [if_neg hm12]
          by_cases hm1 : m1 == 0
          · rw [if_pos hm1, if_pos hz]
            refine ⟨d2, Finset.mem_union_left B hd2, hm_or mc0 hmA, fun u hu => ?_⟩
            dsimp only
            rw [hDB0 mc0 u hu, Finset.union_empty]
            have h0 := h0_fst mc0 u hu
            refine ⟨fun x hx => ?_, fun hx => by rw [hrem mc0 m2_0 u hu]; exact (hDA u h0).2.2 hx⟩
            rcases (by simpa using (hDA u h0).1 hx : x = d1 ∨ x = d2) with rfl | rfl
            · exact absurd hx (h1_not hm1 u hu)
            · simp
          · rw [if_neg hm1]
            by_cases hm2 : m2 == 0
            · rw [if_pos hm2, if_pos hz]
              refine ⟨d1, Finset.mem_union_left B hd1, hm_or mc0 hmA, fun u hu => ?_⟩
              dsimp only
              rw [hDB0 mc0 u hu, Finset.union_empty]
              have h0 := h0_fst mc0 u hu
              refine ⟨fun x hx => ?_, fun hx => by rw [hrem mc0 m1_0 u hu]; exact (hDA u h0).2.1 hx⟩
              rcases (by simpa using (hDA u h0).1 hx : x = d1 ∨ x = d2) with rfl | rfl
              · simp
              · exact absurd hx (h2_not hm2 u hu)
            · rw [if_neg hm2, if_pos hz]
              have hmem : ∀ u, bitAt mc u = false → DA u ∪ DB u ⊆ {d1, d2} ∧
                  (d1 ∈ DA u ∪ DB u → bitAt m1 u = true) ∧ (d2 ∈ DA u ∪ DB u → bitAt m2 u = true) := by
                intro u hu; rw [hDB0 mc0 u hu, Finset.union_empty]; have h0 := h0_fst mc0 u hu
                exact ⟨(hDA u h0).1,
                  fun hx => by rw [hrem mc0 m1_0 u hu]; exact (hDA u h0).2.1 hx,
                  fun hx => by rw [hrem mc0 m2_0 u hu]; exact (hDA u h0).2.2 hx⟩
              split_ifs
              · exact ⟨d1, Finset.mem_union_left B hd1, d2, Finset.mem_union_left B hd2, hne, hm_or mc0 hmA, hmem⟩
              · refine ⟨d2, Finset.mem_union_left B hd2, d1, Finset.mem_union_left B hd1, hne.symm, hm_or mc0 hmA, fun u hu => ?_⟩
                obtain ⟨hsub, h1u, h2u⟩ := hmem u hu
                exact ⟨by simpa only [Finset.pair_comm] using hsub, h2u, h1u⟩
    | many mc0 c0 c1 c2 c3 c4 =>
      obtain ⟨hmA, hcntA⟩ := hsA
      unfold covAddMask; dsimp only
      set mc1 := (mc0 ||| mc2) &&& 31
      let raw : Fin 5 → ℕ := fun u =>
        if bitAt mc1 u then 5 else ![c0, c1, c2, c3, c4] u + if bitAt 0 u then 1 else 0
      set mc := mc1 |||
        (if 5 ≤ raw 0 then 1 else 0) |||
        (if 5 ≤ raw 1 then 2 else 0) |||
        (if 5 ≤ raw 2 then 4 else 0) |||
        (if 5 ≤ raw 3 then 8 else 0) |||
        (if 5 ≤ raw 4 then 16 else 0)
      by_cases h31 : (mc &&& 31) == 31
      · rw [if_pos h31]; exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
      · rw [if_neg h31]
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · rw [bitAt_cap5 mc1 raw u, Bool.or_eq_true]; exact Or.inl (hm_or mc0 hmA u hu)
        · rw [bitAt_cap5 mc1 raw u, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
          obtain ⟨hmc1_f, hlt5⟩ := hu
          dsimp only
          rw [hDB0 mc0 u hmc1_f, Finset.union_empty]
          have hvec : ![if 5 ≤ raw 0 then 0 else raw 0, if 5 ≤ raw 1 then 0 else raw 1,
              if 5 ≤ raw 2 then 0 else raw 2, if 5 ≤ raw 3 then 0 else raw 3,
              if 5 ≤ raw 4 then 0 else raw 4] u = raw u := by rw [vec5_apply (fun v => if 5 ≤ raw v then 0 else raw v) u, if_neg hlt5]
          rw [hvec]; simp only [raw, hmc1_f, Bool.false_eq_true, ↓reduceIte, bitAt_zero, add_zero]
          exact hcntA u (h0_fst mc0 u hmc1_f)
  -- Helper: add a `one mc2 m2` from disjoint `B`
  have addOne : ∀ {A B : Finset (Fin k)} (hd : Disjoint A B)
      {mA mB : Fin 5 → Bool} {DA DB : Fin 5 → Finset (Fin k)}
      {cs : CovSummary} {mc2 m2 : ℕ}, cs.Sound A mA DA → (CovSummary.one mc2 m2).Sound B mB DB →
      (covAddMask cs mc2 m2).Sound (A ∪ B) (fun u => mA u || mB u) (fun u => DA u ∪ DB u) := by
    intro A B hd mA mB DA DB cs mc2 m2 hsA hsB
    obtain ⟨d1, hd1B, hmB, hDB⟩ := hsB
    have hd1A : d1 ∉ A := Finset.disjoint_right.mp hd hd1B
    let DB' : Fin 5 → Finset (Fin k) := fun u => if bitAt mc2 u then ∅ else DB u
    have hfresh := CovSummary.Sound.addFresh hd1A hsA (mc' := fun u => bitAt mc2 u) (D' := DB')
      (fun _ h => h) (fun u => by
        by_cases h : bitAt mc2 u = true
        · simp [DB', h]
        · simp only [DB', h]
          exact hDB u (Bool.eq_false_iff.mpr h))
    have hweaken : (covAddMask cs mc2 m2).Sound (A ∪ B)
        (fun u => mA u || bitAt mc2 u) (fun u => DA u ∪ DB' u) :=
      weaken (Finset.insert_subset (Finset.mem_union_right A hd1B) Finset.subset_union_left) hfresh
    -- Replace `(mA u || bitAt mc2 u, DA u ∪ DB' u)` with `(mA u || mB u, DA u ∪ DB u)`:
    -- `mB u = true → bitAt mc2 u = true`, and whenever `bitAt mc_out u = false`, `bitAt mc2 u = false` so `DB' u = DB u`!
    -- Even simpler: prove `Sound` is closed under strengthening `(m', D') ≤ (m, D)` pointwise!
    have htight : ∀ {S : Finset (Fin k)} {cs' : CovSummary} {m1 m2' : Fin 5 → Bool}
        {D1 D2' : Fin 5 → Finset (Fin k)},
        (∀ u, m1 u = true → m2' u = true) →
        (∀ u, bitAt mc2 u = false → D1 u = D2' u) →
        (∀ u, bitAt mc2 u = true → m2' u = true) →
        cs'.Sound S m2' D2' → cs'.Sound S m1 D1 := by
      intro S cs' m1 m2' D1 D2' hle heq h2t hs'
      have hmc_imp : ∀ mc0, (∀ u, m2' u = true → bitAt mc0 u = true) →
          ∀ u, bitAt mc0 u = false → bitAt mc2 u = false := fun mc0 hm0 u hu => by
        cases h : bitAt mc2 u
        · rfl
        · exact absurd (hm0 u (h2t u h)) (by rw [hu]; decide)
      cases cs' with
      | cutOnly mc0 =>
        exact ⟨fun u h => hs'.1 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hs'.1 u hu)]; exact hs'.2 u hu⟩
      | one mc0 k1 =>
        obtain ⟨x1, hx1, hm0, hD0⟩ := hs'
        exact ⟨x1, hx1, fun u h => hm0 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hm0 u hu)]; exact hD0 u hu⟩
      | two mc0 k1 k2 =>
        obtain ⟨x1, hx1, x2, hx2, hne, hm0, hD0⟩ := hs'
        exact ⟨x1, hx1, x2, hx2, hne, fun u h => hm0 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hm0 u hu)]; exact hD0 u hu⟩
      | many mc0 c0 c1 c2 c3 c4 =>
        exact ⟨fun u h => hs'.1 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hs'.1 u hu)]; exact hs'.2 u hu⟩
    refine htight (fun u hu => ?_) (fun u hu => ?_) (fun u hu => by simp [hu]) hweaken
    · rcases Bool.or_eq_true_iff.mp hu with h | h
      · simp [h]
      · simp [hmB u h]
    · simp [DB', hu]
  -- Helper: add a `two mc2 m2a m2b` from disjoint `B`
  have addTwo : ∀ {A B : Finset (Fin k)} (hd : Disjoint A B)
      {mA mB : Fin 5 → Bool} {DA DB : Fin 5 → Finset (Fin k)}
      {cs : CovSummary} {mc2 m2a m2b : ℕ}, cs.Sound A mA DA → (CovSummary.two mc2 m2a m2b).Sound B mB DB →
      (covAddMask (covAddMask cs mc2 m2a) 0 m2b).Sound (A ∪ B) (fun u => mA u || mB u) (fun u => DA u ∪ DB u) := by
    intro A B hd mA mB DA DB cs mc2 m2a m2b hsA hsB
    obtain ⟨d1, hd1B, d2, hd2B, hne12, hmB, hDB⟩ := hsB
    have hd1A : d1 ∉ A := Finset.disjoint_right.mp hd hd1B
    have hd2A : d2 ∉ insert d1 A := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne12.symm, Finset.disjoint_right.mp hd hd2B⟩
    let DB1 : Fin 5 → Finset (Fin k) := fun u => if bitAt mc2 u = false ∧ d1 ∈ DB u then {d1} else ∅
    let DB2 : Fin 5 → Finset (Fin k) := fun u => if bitAt mc2 u = false ∧ d2 ∈ DB u then {d2} else ∅
    have hstep1 := CovSummary.Sound.addFresh hd1A hsA (mc' := fun u => bitAt mc2 u) (D' := DB1)
      (fun _ h => h) (fun u => by
        by_cases h : bitAt mc2 u = false ∧ d1 ∈ DB u
        · simp only [DB1, h, and_self, ↓reduceIte]; exact ⟨le_rfl, fun _ => (hDB u h.1).2.1 h.2⟩
        · simp [DB1, h])
    have hstep2 := CovSummary.Sound.addFresh hd2A hstep1 (mc' := fun _ => false) (D' := DB2)
      (mc_d := 0) (mw_d := m2b)
      (fun _ h => Bool.noConfusion h) (fun u => by
        by_cases h : bitAt mc2 u = false ∧ d2 ∈ DB u
        · simp only [DB2, h, and_self, ↓reduceIte]; exact ⟨le_rfl, fun _ => (hDB u h.1).2.2 h.2⟩
        · simp [DB2, h])
    have hweaken := weaken (Finset.insert_subset (Finset.mem_union_right A hd2B)
      (Finset.insert_subset (Finset.mem_union_right A hd1B) Finset.subset_union_left)) hstep2
    have htight : ∀ {S : Finset (Fin k)} {cs' : CovSummary} {m1 m2' : Fin 5 → Bool}
        {D1 D2' : Fin 5 → Finset (Fin k)},
        (∀ u, m1 u = true → m2' u = true) →
        (∀ u, bitAt mc2 u = false → D1 u = D2' u) →
        (∀ u, bitAt mc2 u = true → m2' u = true) →
        cs'.Sound S m2' D2' → cs'.Sound S m1 D1 := by
      intro S cs' m1 m2' D1 D2' hle heq h2t hs'
      have hmc_imp : ∀ mc0, (∀ u, m2' u = true → bitAt mc0 u = true) →
          ∀ u, bitAt mc0 u = false → bitAt mc2 u = false := fun mc0 hm0 u hu => by
        cases h : bitAt mc2 u
        · rfl
        · exact absurd (hm0 u (h2t u h)) (by rw [hu]; decide)
      cases cs' with
      | cutOnly mc0 =>
        exact ⟨fun u h => hs'.1 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hs'.1 u hu)]; exact hs'.2 u hu⟩
      | one mc0 k1 =>
        obtain ⟨x1, hx1, hm0, hD0⟩ := hs'
        exact ⟨x1, hx1, fun u h => hm0 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hm0 u hu)]; exact hD0 u hu⟩
      | two mc0 k1 k2 =>
        obtain ⟨x1, hx1, x2, hx2, hne, hm0, hD0⟩ := hs'
        exact ⟨x1, hx1, x2, hx2, hne, fun u h => hm0 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hm0 u hu)]; exact hD0 u hu⟩
      | many mc0 c0 c1 c2 c3 c4 =>
        exact ⟨fun u h => hs'.1 u (hle u h), fun u hu => by rw [heq u (hmc_imp mc0 hs'.1 u hu)]; exact hs'.2 u hu⟩
    refine htight (fun u hu => ?_) (fun u hu => ?_) (fun u hu => by simp [hu]) hweaken
    · rcases Bool.or_eq_true_iff.mp hu with h | h
      · simp [h]
      · simp [hmB u h]
    · rw [Finset.union_assoc]; congr 1
      ext x; simp only [DB1, DB2, hu, true_and, Finset.mem_union]
      constructor
      · intro hx
        rcases (by simpa using (hDB u hu).1 hx : x = d1 ∨ x = d2) with rfl | rfl
        · left; simp [hx]
        · right; simp [hx]
      · rintro (h | h)
        · split_ifs at h with h1 <;> simp_all
        · split_ifs at h with h2 <;> simp_all
  -- Helper: symmetry wrapper for commuting `(S₁, S₂)`
  have commWrap : ∀ {cs : CovSummary},
      cs.Sound (S₂ ∪ S₁) (fun u => mc₂ u || mc₁ u) (fun u => D₂ u ∪ D₁ u) →
      cs.Sound (S₁ ∪ S₂) (fun u => mc₁ u || mc₂ u) (fun u => D₁ u ∪ D₂ u) := by
    intro cs h
    have heqS : S₂ ∪ S₁ = S₁ ∪ S₂ := Finset.union_comm S₂ S₁
    have heqm : (fun u => mc₂ u || mc₁ u) = (fun u => mc₁ u || mc₂ u) := funext fun u => Bool.or_comm _ _
    have heqD : (fun u => D₂ u ∪ D₁ u) = (fun u => D₁ u ∪ D₂ u) := funext fun u => Finset.union_comm _ _
    rwa [heqS, heqm, heqD] at h
  -- Dispatch all `cs₁, cs₂` pairs
  cases cs₁ with
  | cutOnly mc1 =>
    cases mc1 with
    | zero =>
      simp only [covMerge]
      have hm1 : ∀ u, mc₁ u = false := fun u => by
        cases h : mc₁ u
        · rfl
        · exact absurd (h1.1 u h) (by rw [bitAt_zero]; decide)
      have hD1 : ∀ u, D₁ u = ∅ := fun u => h1.2 u (bitAt_zero u)
      have heqm : (fun u => mc₁ u || mc₂ u) = mc₂ := funext fun u => by simp [hm1 u]
      have heqD : (fun u => D₁ u ∪ D₂ u) = D₂ := funext fun u => by simp [hD1 u]
      rw [heqm, heqD]
      exact weaken Finset.subset_union_right h2
    | succ mc1' =>
      cases cs₂ with
      | cutOnly mc2 =>
        cases mc2 with
        | zero =>
          simp only [covMerge]
          have hm2 : ∀ u, mc₂ u = false := fun u => by
            cases h : mc₂ u
            · rfl
            · exact absurd (h2.1 u h) (by rw [bitAt_zero]; decide)
          have hD2 : ∀ u, D₂ u = ∅ := fun u => h2.2 u (bitAt_zero u)
          have heqm : (fun u => mc₁ u || mc₂ u) = mc₁ := funext fun u => by simp [hm2 u]
          have heqD : (fun u => D₁ u ∪ D₂ u) = D₁ := funext fun u => by simp [hD2 u]
          rw [heqm, heqD]
          exact weaken Finset.subset_union_left h1
        | succ mc2' => exact addCut h1 h2
      | one _ _ => exact commWrap (addCut h2 h1)
      | two _ _ _ => exact commWrap (addCut h2 h1)
      | many _ _ _ _ _ _ => exact commWrap (addCut h2 h1)
  | one mc1 m1 =>
    cases cs₂ with
    | cutOnly mc2 =>
      cases mc2 with
      | zero =>
        simp only [covMerge]
        have hm2 : ∀ u, mc₂ u = false := fun u => by
          cases h : mc₂ u
          · rfl
          · exact absurd (h2.1 u h) (by rw [bitAt_zero]; decide)
        have hD2 : ∀ u, D₂ u = ∅ := fun u => h2.2 u (bitAt_zero u)
        have heqm : (fun u => mc₁ u || mc₂ u) = mc₁ := funext fun u => by simp [hm2 u]
        have heqD : (fun u => D₁ u ∪ D₂ u) = D₁ := funext fun u => by simp [hD2 u]
        rw [heqm, heqD]
        exact weaken Finset.subset_union_left h1
      | succ mc2' => exact addCut h1 h2
    | one _ _ => exact addOne hdisj h1 h2
    | two _ _ _ => exact commWrap (addOne hdisj.symm h2 h1)
    | many _ _ _ _ _ _ => exact commWrap (addOne hdisj.symm h2 h1)
  | two mc1 m1a m1b =>
    cases cs₂ with
    | cutOnly mc2 =>
      cases mc2 with
      | zero =>
        simp only [covMerge]
        have hm2 : ∀ u, mc₂ u = false := fun u => by
          cases h : mc₂ u
          · rfl
          · exact absurd (h2.1 u h) (by rw [bitAt_zero]; decide)
        have hD2 : ∀ u, D₂ u = ∅ := fun u => h2.2 u (bitAt_zero u)
        have heqm : (fun u => mc₁ u || mc₂ u) = mc₁ := funext fun u => by simp [hm2 u]
        have heqD : (fun u => D₁ u ∪ D₂ u) = D₁ := funext fun u => by simp [hD2 u]
        rw [heqm, heqD]
        exact weaken Finset.subset_union_left h1
      | succ mc2' => exact addCut h1 h2
    | one _ _ => exact addOne hdisj h1 h2
    | two _ _ _ => exact addTwo hdisj h1 h2
    | many _ _ _ _ _ _ => exact commWrap (addTwo hdisj.symm h2 h1)
  | many mc1 a0 a1 a2 a3 a4 =>
    cases cs₂ with
    | cutOnly mc2 =>
      cases mc2 with
      | zero =>
        simp only [covMerge]
        have hm2 : ∀ u, mc₂ u = false := fun u => by
          cases h : mc₂ u
          · rfl
          · exact absurd (h2.1 u h) (by rw [bitAt_zero]; decide)
        have hD2 : ∀ u, D₂ u = ∅ := fun u => h2.2 u (bitAt_zero u)
        have heqm : (fun u => mc₁ u || mc₂ u) = mc₁ := funext fun u => by simp [hm2 u]
        have heqD : (fun u => D₁ u ∪ D₂ u) = D₁ := funext fun u => by simp [hD2 u]
        rw [heqm, heqD]
        exact weaken Finset.subset_union_left h1
      | succ mc2' => exact addCut h1 h2
    | one _ _ => exact addOne hdisj h1 h2
    | two _ _ _ => exact addTwo hdisj h1 h2
    | many mc2 b0 b1 b2 b3 b4 =>
      obtain ⟨hm1, hcnt1⟩ := h1
      obtain ⟨hm2, hcnt2⟩ := h2
      unfold covMerge; dsimp only
      set mc0 := (mc1 ||| mc2) &&& 31
      let raw : Fin 5 → ℕ := fun u =>
        if bitAt mc0 u then 5 else ![a0, a1, a2, a3, a4] u + ![b0, b1, b2, b3, b4] u
      set mc := mc0 |||
        (if 5 ≤ raw 0 then 1 else 0) |||
        (if 5 ≤ raw 1 then 2 else 0) |||
        (if 5 ≤ raw 2 then 4 else 0) |||
        (if 5 ≤ raw 3 then 8 else 0) |||
        (if 5 ≤ raw 4 then 16 else 0)
      by_cases h31 : (mc &&& 31) == 31
      · rw [if_pos h31]; exact ⟨fun u _ => bitAt_31 u, fun u hu => absurd hu (by rw [bitAt_31]; decide)⟩
      · rw [if_neg h31]
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · rw [bitAt_cap5 mc0 raw u, Bool.or_eq_true]
          left
          rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, Bool.or_eq_true]
          rcases Bool.or_eq_true_iff.mp hu with h | h
          · exact Or.inl (hm1 u h)
          · exact Or.inr (hm2 u h)
        · rw [bitAt_cap5 mc0 raw u, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
          obtain ⟨hmc0_f, hlt5⟩ := hu
          rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, Bool.or_eq_false_iff] at hmc0_f
          have hvec : ![if 5 ≤ raw 0 then 0 else raw 0, if 5 ≤ raw 1 then 0 else raw 1,
              if 5 ≤ raw 2 then 0 else raw 2, if 5 ≤ raw 3 then 0 else raw 3,
              if 5 ≤ raw 4 then 0 else raw 4] u = raw u := by rw [vec5_apply (fun v => if 5 ≤ raw v then 0 else raw v) u, if_neg hlt5]
          rw [hvec]
          have hmc0_f' : bitAt mc0 u = false := by
            rw [bitAt_and, bitAt_31, Bool.and_true, bitAt_or, hmc0_f.1, hmc0_f.2]; rfl
          simp only [raw, hmc0_f', Bool.false_eq_true, ↓reduceIte]
          exact (Finset.card_union_le (D₁ u) (D₂ u)).trans (Nat.add_le_add (hcnt1 u hmc0_f.1) (hcnt2 u hmc0_f.2))

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
