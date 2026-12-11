import ShrincsGolfCandidate.Match.CostLevel

/-!
# Fourth-Moment Pair-Collision Lemma (SHRINCS-FRAMEUP-02)

Formalizes the exact fourth central moment of `cnt f g` (equal pairs between two
independent uniform lists `f : Fin n → R` and `g : Fin m → R` over a finite type `R`
of cardinality `c = Fintype.card R`), explicitly preserving the bipartite four-cycle (`C₄`)
correlation term `6 * n * (n - 1) * m * (m - 1) * (c - 1) / c ^ 4`.

Also formalizes the resulting fourth-moment tail bound `markov4` and its drop-in natural
number kernel checker `cheb4_ok` (using `(n - 1) * (m - 1) ≤ n * m = p` so it operates on
the existing `Pl` key `p = n * m` without altering `CostEval.Pl`), which regenerates
`Unsent60Tab1.v7` and lowers the conditional Layer-0 search cost `X 0` from `32,834` to `32,802`.
-/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.FourthMoment

section Moments

variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

omit [DecidableEq R] [Nonempty R] in
/-- Helper: split an expectation over `Fin (n + 1) → R` into head `x : R` and tail `f : Fin n → R`. -/
lemma ex_cons_sum (h : R → ℝ) (n : ℕ) (F : ℝ → ℝ) :
    𝔼 f : Fin (n + 1) → R, F (∑ i, h (f i))
      = 𝔼 x : R, 𝔼 f : Fin n → R, F (h x + ∑ i, h (f i)) := by
  rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n + 1) => R), ex_prod]
  refine expect_congr rfl fun x _ => expect_congr rfl fun f _ => ?_
  rw [Fin.sum_univ_succ]; simp [Fin.consEquiv]

omit [DecidableEq R] in
/-- Fourth moment of a sum of `n` i.i.d. centered terms `h (f i)`. -/
lemma iid_fourth (h : R → ℝ) (h0 : 𝔼 r, h r = 0) : ∀ n : ℕ,
    𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 4
      = (n : ℝ) * (𝔼 r, h r ^ 4) + 3 * (n : ℝ) * ((n : ℝ) - 1) * (𝔼 r, h r ^ 2) ^ 2
  | 0 => by simp
  | n + 1 => by
    have ih := iid_fourth h h0 n
    obtain ⟨m1, m2⟩ := iid_sq h h0 n
    rw [ex_cons_sum h n fun x => x ^ 4]
    have step : ∀ x : R, 𝔼 f : Fin n → R, (h x + ∑ i, h (f i)) ^ 4
        = h x ^ 4 + 6 * h x ^ 2 * ((n : ℝ) * 𝔼 r, h r ^ 2)
          + 4 * h x * (𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 3)
          + ((n : ℝ) * (𝔼 r, h r ^ 4) + 3 * (n : ℝ) * ((n : ℝ) - 1) * (𝔼 r, h r ^ 2) ^ 2) := by
      intro x
      have poly : ∀ f : Fin n → R, (h x + ∑ i, h (f i)) ^ 4
          = h x ^ 4 + (4 * h x ^ 3) * (∑ i, h (f i)) + (6 * h x ^ 2) * (∑ i, h (f i)) ^ 2
            + (4 * h x) * (∑ i, h (f i)) ^ 3 + (∑ i, h (f i)) ^ 4 := fun f => by ring
      simp only [poly]
      rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, ← mul_expect, ← mul_expect, m1, m2, ih]
      ring
    simp only [step]
    rw [expect_add_distrib, expect_add_distrib, expect_add_distrib,
      Fintype.expect_const, ← expect_mul, ← mul_expect, ← expect_mul, ← mul_expect, h0]
    push_cast
    ring

/-- Mean of `k r x ^ 4` for the centered indicator `k r x = 1_{x = r} - 1 / |R|`. -/
lemma ex_k_fourth (r : R) :
    𝔼 x : R, ((if x = r then (1 : ℝ) else 0) - 1 / Fintype.card R) ^ 4
      = (1 / (Fintype.card R : ℝ)) * (1 - 1 / Fintype.card R)
        * (1 - 3 * (1 / Fintype.card R) * (1 - 1 / Fintype.card R)) := by
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℝ := (Fintype.card R : ℝ)
  have poly : ∀ x : R, ((if x = r then (1 : ℝ) else 0) - 1 / c) ^ 4
      = (1 - 4 / c + 6 / c ^ 2 - 4 / c ^ 3) * (if x = r then (1 : ℝ) else 0) + 1 / c ^ 4 := by
    intro x; split_ifs <;> field_simp <;> ring
  simp only [poly]
  rw [expect_add_distrib, ← mul_expect, ex_hit, Fintype.expect_const]
  simp only [show (Fintype.card R : ℝ) = c from rfl]
  field_simp
  ring

/-- Inner product identity: `𝔼 r, k r x * H g r = (1 / |R|) * H g x` whenever `𝔼 r, H g r = 0`. -/
lemma ex_k_mul_centered (H : R → ℝ) (h0 : 𝔼 r, H r = 0) (x : R) :
    𝔼 r : R, ((if x = r then (1 : ℝ) else 0) - 1 / Fintype.card R) * H r
      = (1 / Fintype.card R) * H x := by
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : ∀ r : R, ((if x = r then (1 : ℝ) else 0) - 1 / Fintype.card R) * H r
      = (if r = x then H r else 0) - (1 / Fintype.card R) * H r := by
    intro r; by_cases hrx : r = x
    · subst hrx; simp; ring
    · have hxr : x ≠ r := Ne.symm hrx
      simp [hrx, hxr]
  simp only [e1]
  rw [expect_sub_distrib, ← mul_expect, h0, mul_zero, sub_zero, Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv, mul_comm]

/-- Second moment of the conditional row-variance `S_m(g) = 𝔼 r, (∑ j, k r (g j)) ^ 2`.
    This exact closed form generates the bipartite four-cycle `C₄` term `2 m (m - 1) p³ (1 - p)`. -/
lemma ex_row_var_sq : ∀ m : ℕ,
    let c : ℝ := (Fintype.card R : ℝ)
    let k : R → R → ℝ := fun r x => (if x = r then (1 : ℝ) else 0) - 1 / c
    𝔼 g : Fin m → R, (𝔼 r : R, (∑ j, k r (g j)) ^ 2) ^ 2
      = (m : ℝ) ^ 2 * (1 / c * (1 - 1 / c)) ^ 2
        + 2 * (m : ℝ) * ((m : ℝ) - 1) * (1 / c) ^ 3 * (1 - 1 / c)
  | 0 => by simp
  | m + 1 => by
    have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    set c : ℝ := (Fintype.card R : ℝ) with hc_def
    set k : R → R → ℝ := fun r x => (if x = r then (1 : ℝ) else 0) - 1 / c
    have k0 : ∀ r, 𝔼 x, k r x = 0 := fun r => by
      simp only [k]; rw [expect_sub_distrib, ex_hit, Fintype.expect_const, sub_self]
    have s0 : ∀ x, 𝔼 r, k r x = 0 := fun x => by
      have : ∀ r, k r x = k x r := fun r => by simp only [k, eq_comm]
      simp only [this]; exact k0 x
    have k2 : ∀ x, 𝔼 r, k r x ^ 2 = 1 / c * (1 - 1 / c) := fun x => by
      have poly : ∀ r, k r x ^ 2 = (1 - 2 / c) * (if r = x then (1 : ℝ) else 0) + 1 / c ^ 2 := by
        intro r; simp only [k]; by_cases hrx : r = x
        · subst hrx; simp; field_simp; ring
        · have hxr : x ≠ r := Ne.symm hrx; simp [hrx, hxr]
      simp only [poly]
      rw [expect_add_distrib, ← mul_expect, ex_hit, Fintype.expect_const, ← hc_def]
      field_simp; ring
    have ih := ex_row_var_sq m
    dsimp only at ih ⊢
    -- First moment of S_m(g): 𝔼 g, S_m(g) = m * (1/c) * (1 - 1/c)
    have ex_S : 𝔼 g : Fin m → R, (𝔼 r : R, (∑ j, k r (g j)) ^ 2) = (m : ℝ) * (1 / c * (1 - 1 / c)) := by
      rw [expect_comm]
      have inner : ∀ r : R, 𝔼 g : Fin m → R, (∑ j, k r (g j)) ^ 2 = (m : ℝ) * (1 / c * (1 - 1 / c)) := fun r => by
        rw [(iid_sq (k r) (k0 r) m).2]
        have : 𝔼 x, k r x ^ 2 = 1 / c * (1 - 1 / c) := by
          have sym : ∀ x, k r x ^ 2 = k x r ^ 2 := fun x => by simp only [k, eq_comm]
          simp only [sym]; exact k2 r
        rw [this]
      simp only [inner, Fintype.expect_const]
    -- Split Fin (m + 1) → R into head x : R and tail g : Fin m → R
    rw [← ex_equiv (Fin.consEquiv fun _ : Fin (m + 1) => R), ex_prod, expect_comm]
    have split_S : ∀ (g : Fin m → R) (x : R),
        (𝔼 r : R, (∑ j : Fin (m + 1), k r (Fin.consEquiv (fun _ => R) (x, g) j)) ^ 2)
          = 1 / c * (1 - 1 / c) + 2 * (1 / c) * (∑ j, k x (g j)) + (𝔼 r : R, (∑ j, k r (g j)) ^ 2) := by
      intro g x
      have hsum : ∀ r : R, (∑ j : Fin (m + 1), k r (Fin.consEquiv (fun _ => R) (x, g) j)) ^ 2
          = k r x ^ 2 + 2 * (k r x * ∑ j, k r (g j)) + (∑ j, k r (g j)) ^ 2 := by
        intro r; rw [Fin.sum_univ_succ]; simp [Fin.consEquiv]; ring
      simp only [hsum]
      rw [expect_add_distrib, expect_add_distrib, k2 x, ← mul_expect]
      have hH0 : 𝔼 r : R, (∑ j, k r (g j)) = 0 := by rw [expect_sum_comm]; simp [s0]
      rw [ex_k_mul_centered (fun r => ∑ j, k r (g j)) hH0 x, ← hc_def]
      ring
    have inner_x : ∀ g : Fin m → R,
        𝔼 x : R, (𝔼 r : R, (∑ j : Fin (m + 1), k r (Fin.consEquiv (fun _ => R) (x, g) j)) ^ 2) ^ 2
          = (1 / c * (1 - 1 / c)) ^ 2
            + (2 * (1 / c * (1 - 1 / c)) + 4 * (1 / c) ^ 2) * (𝔼 r : R, (∑ j, k r (g j)) ^ 2)
            + (𝔼 r : R, (∑ j, k r (g j)) ^ 2) ^ 2 := by
      intro g
      simp only [split_S g]
      set a := 1 / c * (1 - 1 / c)
      set b := 2 * (1 / c)
      set s := 𝔼 r : R, (∑ j, k r (g j)) ^ 2
      have poly : ∀ x : R, (a + b * (∑ j, k x (g j)) + s) ^ 2
          = (a + s) ^ 2 + (2 * (a + s) * b) * (∑ j, k x (g j)) + b ^ 2 * (∑ j, k x (g j)) ^ 2 := fun x => by ring
      simp only [poly]
      have hH0 : 𝔼 x : R, ∑ j, k x (g j) = 0 := by rw [expect_sum_comm]; simp [s0]
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, ← mul_expect, hH0]
      change (a + s) ^ 2 + 2 * (a + s) * b * 0 + b ^ 2 * s = _
      ring
    have h_eq : 𝔼 g : Fin m → R, 𝔼 x : R,
        (𝔼 r : R, (∑ j : Fin (m + 1), k r (Fin.consEquiv (fun _ : Fin (m + 1) => R) (x, g) j)) ^ 2) ^ 2
        = 𝔼 g : Fin m → R, ((1 / c * (1 - 1 / c)) ^ 2
            + (2 * (1 / c * (1 - 1 / c)) + 4 * (1 / c) ^ 2) * (𝔼 r : R, (∑ j, k r (g j)) ^ 2)
            + (𝔼 r : R, (∑ j, k r (g j)) ^ 2) ^ 2) :=
      expect_congr rfl fun g _ => inner_x g
    rw [h_eq]
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, ex_S, ih]
    push_cast
    ring

/-- **Exact Fourth Central Moment of Pair Collisions (`cnt f g`), preserving the bipartite `C₄` term.** -/
theorem cnt_fourth (n m : ℕ) :
    let c : ℝ := (Fintype.card R : ℝ)
    let p : ℝ := 1 / c
    let v : ℝ := (n : ℝ) * m * p * (1 - p)
    𝔼 p_pair : (Fin n → R) × (Fin m → R), ((cnt p_pair.1 p_pair.2 : ℝ) - n * m / c) ^ 4
      = 3 * v ^ 2 + v * (1 - 6 * p * (1 - p) + 6 * ((n : ℝ) - 1) * ((m : ℝ) - 1) * p ^ 2) := by
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℝ := (Fintype.card R : ℝ) with hc_def
  set p : ℝ := 1 / c with hp_def
  set k : R → R → ℝ := fun r x => (if x = r then (1 : ℝ) else 0) - 1 / c
  have k0 : ∀ r, 𝔼 x, k r x = 0 := fun r => by
    simp only [k]; rw [expect_sub_distrib, ex_hit, Fintype.expect_const, sub_self]
  have s0 : ∀ x, 𝔼 r, k r x = 0 := fun x => by
    have : ∀ r, k r x = k x r := fun r => by simp only [k, eq_comm]
    simp only [this]; exact k0 x
  have k2 : ∀ r, 𝔼 x, k r x ^ 2 = p * (1 - p) := fun r => by
    have poly : ∀ x, k r x ^ 2 = (1 - 2 / c) * (if x = r then (1 : ℝ) else 0) + 1 / c ^ 2 := by
      intro x; simp only [k]; split_ifs <;> field_simp <;> ring
    simp only [poly]
    rw [expect_add_distrib, ← mul_expect, ex_hit, Fintype.expect_const, ← hc_def, hp_def]
    field_simp; ring
  have k4 : ∀ r, 𝔼 x, k r x ^ 4 = p * (1 - p) * (1 - 3 * p * (1 - p)) := fun r => by
    simpa [k, hc_def, hp_def] using ex_k_fourth r
  have e : ∀ q : (Fin n → R) × (Fin m → R), (cnt q.1 q.2 : ℝ) - n * m / c = ∑ i, ∑ j, k (q.1 i) (q.2 j) := by
    intro q
    have : (cnt q.1 q.2 : ℝ) = ∑ i, ∑ j, if q.2 j = q.1 i then (1 : ℝ) else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun i j => if q.2 j = q.1 i then (1 : ℝ) else 0), sum_boole]
      simp only [cnt, eq_comm]
    simp only [k, sum_sub_distrib, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [e]
  have h0 : ∀ g : Fin m → R, 𝔼 r, ∑ j, k r (g j) = 0 := fun g => by
    rw [expect_sum_comm]; simp [s0]
  rw [ex_prod, expect_comm]
  have inner_f : ∀ g : Fin m → R,
      𝔼 f : Fin n → R, (∑ i, ∑ j, k (f i) (g j)) ^ 4
        = (n : ℝ) * (𝔼 r : R, (∑ j, k r (g j)) ^ 4)
          + 3 * (n : ℝ) * ((n : ℝ) - 1) * (𝔼 r : R, (∑ j, k r (g j)) ^ 2) ^ 2 := fun g =>
    iid_fourth (fun r => ∑ j, k r (g j)) (h0 g) n
  simp only [inner_f]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect]
  -- Evaluate Term A: 𝔼 g, 𝔼 r, (∑ j, k r (g j)) ^ 4
  have termA : 𝔼 g : Fin m → R, 𝔼 r : R, (∑ j, k r (g j)) ^ 4
      = (m : ℝ) * (p * (1 - p) * (1 - 3 * p * (1 - p)))
        + 3 * (m : ℝ) * ((m : ℝ) - 1) * (p * (1 - p)) ^ 2 := by
    rw [expect_comm]
    have inner_g : ∀ r : R, 𝔼 g : Fin m → R, (∑ j, k r (g j)) ^ 4
        = (m : ℝ) * (p * (1 - p) * (1 - 3 * p * (1 - p)))
          + 3 * (m : ℝ) * ((m : ℝ) - 1) * (p * (1 - p)) ^ 2 := fun r => by
      rw [iid_fourth (k r) (k0 r) m, k4 r, k2 r]
    simp only [inner_g, Fintype.expect_const]
  -- Evaluate Term B: 𝔼 g, (𝔼 r, (∑ j, k r (g j)) ^ 2) ^ 2
  have termB : 𝔼 g : Fin m → R, (𝔼 r : R, (∑ j, k r (g j)) ^ 2) ^ 2
      = (m : ℝ) ^ 2 * (p * (1 - p)) ^ 2 + 2 * (m : ℝ) * ((m : ℝ) - 1) * p ^ 3 * (1 - p) := by
    simpa [k, hc_def, hp_def] using ex_row_var_sq (R := R) m
  rw [termA, termB]
  ring

/-- **Fourth-Moment Pair-Collision Tail Bound (`markov4`)**, preserving the bipartite `C₄` term. -/
theorem markov4 (n m T : ℕ) (μ : ℝ)
    (hμ : μ = (n : ℝ) * m / Fintype.card R) (hT : (T : ℝ) - 1 < μ) :
    let c : ℝ := (Fintype.card R : ℝ)
    let p : ℝ := 1 / c
    let v : ℝ := (n : ℝ) * m * p * (1 - p)
    pT R n m T ≤ (3 * v ^ 2 + v * (1 - 6 * p * (1 - p) + 6 * ((n : ℝ) - 1) * ((m : ℝ) - 1) * p ^ 2))
                  / (μ - T + 1) ^ 4 := by
  classical
  have ha : 0 < μ - T + 1 := by linarith
  have h4 := cnt_fourth (R := R) n m
  dsimp only at h4 ⊢
  rw [← hμ] at h4
  have key : pT R n m T ≤ 𝔼 q : (Fin n → R) × (Fin m → R),
      ((cnt q.1 q.2 : ℝ) - μ) ^ 4 / (μ - T + 1) ^ 4 := by
    refine ex_le_ex fun q => ?_
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      have hq : (cnt q.1 q.2 : ℝ) + 1 ≤ T := by exact_mod_cast h
      have hge : μ - T + 1 ≤ μ - cnt q.1 q.2 := by linarith
      calc (μ - T + 1) ^ 4 ≤ (μ - cnt q.1 q.2) ^ 4 := pow_le_pow_left₀ ha.le hge 4
        _ = ((cnt q.1 q.2 : ℝ) - μ) ^ 4 := by ring
    · positivity
  refine key.trans (le_of_eq ?_)
  rw [← expect_div, h4]

/-- Monotone pure-product corollary (valid for all `n, m : ℕ` with `1 ≤ n, 1 ≤ m`, or even `0` since
    `((n : ℝ) - 1) * ((m : ℝ) - 1) ≤ (n : ℝ) * m` whenever `1 ≤ n * m`): drops dependence on `(n, m)`
    to `p = n * m` alone so it plugs directly into `CostEval.Pl` without changing key representation. -/
theorem markov4_prod (n m T : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (μ : ℝ)
    (hμ : μ = (n : ℝ) * m / Fintype.card R) (hT : (T : ℝ) - 1 < μ) :
    let c : ℝ := (Fintype.card R : ℝ)
    let p : ℝ := 1 / c
    let v : ℝ := (n : ℝ) * m * p * (1 - p)
    pT R n m T ≤ (3 * v ^ 2 + v * (1 - 6 * p * (1 - p) + 6 * ((n : ℝ) * m) * p ^ 2))
                  / (μ - T + 1) ^ 4 := by
  have h := markov4 (R := R) n m T μ hμ hT
  dsimp only at h ⊢
  refine h.trans ?_
  have hc : (1 : ℝ) ≤ Fintype.card R := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have hv : 0 ≤ (n : ℝ) * m * (1 / Fintype.card R) * (1 - 1 / Fintype.card R) := by
    have : 1 / (Fintype.card R : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hc
    have : 0 ≤ 1 - 1 / (Fintype.card R : ℝ) := by linarith
    positivity
  have hnm : ((n : ℝ) - 1) * ((m : ℝ) - 1) ≤ (n : ℝ) * m := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hdiff : (n : ℝ) * m - ((n : ℝ) - 1) * ((m : ℝ) - 1) = (n : ℝ) + m - 1 := by ring
    linarith
  have ha : 0 < μ - T + 1 := by linarith
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : 6 * ((n : ℝ) - 1) * ((m : ℝ) - 1) * (1 / (Fintype.card R : ℝ)) ^ 2
      ≤ 6 * ((n : ℝ) * m) * (1 / (Fintype.card R : ℝ)) ^ 2 := by
    have h6 : 6 * (((n : ℝ) - 1) * ((m : ℝ) - 1)) ≤ 6 * ((n : ℝ) * m) := by linarith
    have h6' : 6 * ((n : ℝ) - 1) * ((m : ℝ) - 1) ≤ 6 * ((n : ℝ) * m) := by
      simpa [mul_assoc] using h6
    exact mul_le_mul_of_nonneg_right h6' (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hv)

end Moments

section KernelChecker

open ShrincsGolfCandidate.Match.Cost

/-- Drop-in combined Cantelli + Fourth-Moment kernel checker as a pure function of `p = n * m`,
    parameterized by denominator `w` (instantiated at `W = 2 ^ 32` in `cheb4`).
    Uses `c = 2 ^ b`, `X = (T - 1) * c`, `v = p * (c - 1)`, `d = p - X`. -/
noncomputable def cheb4W (w X c p : ℕ) : ℕ :=
  cond (Nat.ble p X) w
    (fn (Nat.mul p (Nat.pred c)) fun v =>
     fn (Nat.sub p X) fun d =>
     fn (Nat.mul d d) fun d2 =>
     fn (Nat.succ (Nat.div (Nat.mul v w) (Nat.add v d2))) fun b2 =>
     fn (Nat.add (Nat.mul 3 (Nat.mul v v))
          (Nat.mul v (Nat.add (Nat.sub (Nat.mul c c) (Nat.mul 6 (Nat.pred c))) (Nat.mul 6 p)))) fun num4 =>
     fn (Nat.succ (Nat.div (Nat.mul num4 w) (Nat.mul d2 d2))) fun b4 =>
     cond (Nat.ble b2 b4) b2 b4)

/-- Instantiated at `W = 2 ^ 32` (`CostEval.W`), matching `Unsent60V7Fourth.cheb4` identically. -/
noncomputable def cheb4 (X c p : ℕ) : ℕ := cheb4W W X c p

private lemma cheb4_div_eq (p c T d v num4 : ℝ) (hc : c ≠ 0)
    (hdel : p / c - T + 1 = d / c)
    (hvar : p * (1 / c) * (1 - 1 / c) = v / c ^ 2)
    (hnum : num4 = 3 * v ^ 2 + v * (c ^ 2 - 6 * (c - 1) + 6 * p)) :
    (3 * (p * (1 / c) * (1 - 1 / c)) ^ 2 +
      p * (1 / c) * (1 - 1 / c) * (1 - 6 * (1 / c) * (1 - 1 / c) + 6 * p * (1 / c) ^ 2)) /
      (p / c - T + 1) ^ 4 = num4 / d ^ 4 := by
  rw [hdel, hvar, hnum]
  have h1 : (1 - 6 * (1 / c) * (1 - 1 / c) + 6 * p * (1 / c) ^ 2) =
      (c ^ 2 - 6 * (c - 1) + 6 * p) / c ^ 2 := by field_simp
  rw [h1]
  have h2 : (3 * (v / c ^ 2) ^ 2 + v / c ^ 2 * ((c ^ 2 - 6 * (c - 1) + 6 * p) / c ^ 2)) =
      (3 * v ^ 2 + v * (c ^ 2 - 6 * (c - 1) + 6 * p)) / c ^ 4 := by field_simp
  rw [h2, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 4 hc)]

/-- Soundness of `cheb4W` for any positive denominator `w` and `b ≥ 3`. -/
lemma cheb4W_ok (w : ℕ) (hw : 0 < w) (b T s : ℕ) (hb3 : 3 ≤ b) (hT : 1 ≤ T) :
    pr2 b T s ≤ (cheb4W w ((T - 1) * 2 ^ b) (2 ^ b) (Ky Nat.mul s) : ℕ) / (w : ℝ) := by
  set p := Ky Nat.mul s with hp
  set c := 2 ^ b with hc_def
  set X := (T - 1) * c with hX
  have hc8 : 8 ≤ c := by
    have : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
    simpa [hc_def] using this
  have h6c : 6 * (c - 1) ≤ c * c :=
    (Nat.mul_le_mul_left 6 (Nat.sub_le c 1)).trans (Nat.mul_le_mul_right c (by omega))
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have heq_val : cheb4W w X c p =
      cond (Nat.ble p X) w
        (let v := p * (c - 1)
         let d := p - X
         let d2 := d * d
         let b2 := v * w / (v + d2) + 1
         let num4 := 3 * (v * v) + v * (c * c - 6 * (c - 1) + 6 * p)
         let b4 := num4 * w / (d2 * d2) + 1
         cond (Nat.ble b2 b4) b2 b4) := rfl
  rw [heq_val]
  cases hb : Nat.ble p X
  · simp only [cond_false]
    have hlt : X < p := by
      by_contra h
      rw [Nat.ble_eq_true_of_le (not_lt.1 h)] at hb; cases hb
    have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le X) hlt
    have hp_mul : 0 < (s + 1) / 2 * (s / 2) := hp_pos
    have hn1 : 1 ≤ (s + 1) / 2 := Nat.pos_of_mul_pos_right hp_mul
    have hm1 : 1 ≤ s / 2 := Nat.pos_of_mul_pos_left hp_mul
    have c0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    have pc : (p : ℝ) = ((s + 1) / 2 : ℕ) * (s / 2 : ℕ) := by rw [hp, Ky]; exact Nat.cast_mul _ _
    have Xc : (X : ℝ) = ((T : ℝ) - 1) * c := by rw [hX]; push_cast [Nat.cast_sub hT]; ring
    have hlt' : (X : ℝ) < p := by exact_mod_cast hlt
    set v : ℕ := p * (c - 1) with hv
    set d : ℕ := p - X with hd
    set d2 : ℕ := d * d with hd2
    set b2 : ℕ := v * w / (v + d2) + 1 with hb2
    set num4 : ℕ := 3 * (v * v) + v * (c * c - 6 * (c - 1) + 6 * p) with hnum4
    set b4 : ℕ := num4 * w / (d2 * d2) + 1 with hb4
    have vc : (v : ℝ) = (p : ℝ) * (c - 1) := by
      rw [hv]; push_cast [Nat.cast_sub (by omega : 1 ≤ c)]; ring
    have dc : (d : ℝ) = (p : ℝ) - X := by rw [hd, Nat.cast_sub hlt.le]
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hd2_pos : 0 < d2 := Nat.mul_pos hd_pos hd_pos
    change pr2 b T s ≤ (cond (Nat.ble b2 b4) b2 b4 : ℕ) / (w : ℝ)
    cases Nat.ble b2 b4
    · simp only [cond_false]
      -- Fourth-moment branch via `markov4_prod`
      have hm4 := markov4_prod (R := Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T hn1 hm1 (p / c)
        (by rw [pc, hc_def]; simp) (by rw [lt_div_iff₀ c0, ← Xc]; exact hlt')
      simp only [Fintype.card_fin, ← hc_def, ← pc] at hm4
      have num4c : (num4 : ℝ) = 3 * (v : ℝ) ^ 2 + (v : ℝ) * ((c : ℝ) ^ 2 - 6 * ((c : ℝ) - 1) + 6 * (p : ℝ)) := by
        rw [hnum4]
        push_cast [Nat.cast_sub h6c, Nat.cast_sub (by omega : 1 ≤ c)]
        ring
      have d4_pos : (0 : ℝ) < (d : ℝ) ^ 4 := by exact_mod_cast (show 0 < d ^ 4 by positivity)
      have eq_rhs :
          (3 * ((p : ℝ) * (1 / c) * (1 - 1 / c)) ^ 2 +
            (p : ℝ) * (1 / c) * (1 - 1 / c) * (1 - 6 * (1 / c) * (1 - 1 / c) + 6 * (p : ℝ) * (1 / c) ^ 2)) /
            ((p : ℝ) / c - T + 1) ^ 4 = (num4 : ℝ) / (d : ℝ) ^ 4 :=
        cheb4_div_eq p c T d v num4 c0.ne'
          (by rw [dc, Xc]; field_simp; ring)
          (by rw [vc]; field_simp)
          num4c
      rw [eq_rhs] at hm4
      refine hm4.trans ?_
      have hdiv : num4 * w < (d2 * d2) * b4 := by
        rw [hb4]; exact Nat.lt_mul_div_succ _ (Nat.mul_pos hd2_pos hd2_pos)
      rw [div_le_div_iff₀ d4_pos hwR]
      have hdiv' : ((num4 * w : ℕ) : ℝ) ≤ (((d2 * d2) * b4 : ℕ) : ℝ) := by exact_mod_cast hdiv.le
      have hd4 : ((d2 * d2 : ℕ) : ℝ) = (d : ℝ) ^ 4 := by
        rw [hd2]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_mul, hd4, mul_comm ((d : ℝ) ^ 4) (b4 : ℝ)] at hdiv'
      exact hdiv'
    · simp only [cond_true]
      -- Cantelli branch via `cantelli`
      have hca := cantelli (R := Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T (p / c) (p / c * (1 - 1 / c))
        (by rw [pc, hc_def]; simp) (by rw [hc_def]; simp) (by rw [lt_div_iff₀ c0, ← Xc]; exact hlt')
      have d0' : (0 : ℝ) < v + d2 := by exact_mod_cast Nat.add_pos_right v hd2_pos
      have e1 : (p : ℝ) / c * (1 - 1 / c) / (p / c * (1 - 1 / c) + (p / c - T + 1) ^ 2) = v / (v + d2) := by
        have hdel : (p : ℝ) / c - T + 1 = d / c := by rw [dc, Xc]; field_simp; ring
        have hvar : (p : ℝ) / c * (1 - 1 / c) = v / c ^ 2 := by rw [vc]; field_simp
        have hd2c : (d2 : ℝ) = (d : ℝ) ^ 2 := by rw [hd2]; push_cast; ring
        rw [hdel, hvar, hd2c, div_pow, ← add_div, div_div_div_cancel_right₀ (pow_ne_zero 2 c0.ne')]
      rw [e1] at hca
      refine hca.trans ?_
      have hdiv : v * w < (v + d2) * b2 := by
        rw [hb2]; exact Nat.lt_mul_div_succ _ (Nat.add_pos_right v hd2_pos)
      rw [div_le_div_iff₀ d0' hwR]
      have hdiv' : ((v * w : ℕ) : ℝ) ≤ (((v + d2) * b2 : ℕ) : ℝ) := by exact_mod_cast hdiv.le
      rw [Nat.cast_mul v w, Nat.cast_mul (v + d2) b2, Nat.cast_add v d2,
        mul_comm ((v : ℝ) + (d2 : ℝ)) (b2 : ℝ)] at hdiv'
      exact hdiv'
  · simp only [cond_true]
    rw [div_self hwR.ne']
    exact pr2_le b T s

/-- Soundness of `cheb4` (`W = 2 ^ 32`) for all `b ≥ 3`. -/
lemma cheb4_ok (b T s : ℕ) (hb3 : 3 ≤ b) (hT : 1 ≤ T) :
    pr2 b T s ≤ (cheb4 ((T - 1) * 2 ^ b) (2 ^ b) (Ky Nat.mul s) : ℕ) / W :=
  cheb4W_ok W (by decide) b T s hb3 hT

end KernelChecker

end ShrincsGolfCandidate.Match.FourthMoment

#print axioms ShrincsGolfCandidate.Match.FourthMoment.cnt_fourth
#print axioms ShrincsGolfCandidate.Match.FourthMoment.markov4
#print axioms ShrincsGolfCandidate.Match.FourthMoment.cheb4_ok
