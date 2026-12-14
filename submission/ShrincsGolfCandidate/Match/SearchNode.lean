import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ShrincsGolfCandidate.Match.SearchProb

section
/-! Matched pairs between two lists of uniform residues: exponential-moment bound without Poisson loss. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

/-- Truncated exponential series. -/
noncomputable def ex (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1), x ^ k / k.factorial

lemma ex_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ex n x :=
  sum_nonneg fun _ _ => by positivity

lemma ex_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : ex n x ≤ ex n y :=
  sum_le_sum fun k _ => by gcongr

lemma ex_zero (n : ℕ) : ex n 0 = 1 := by
  unfold ex; rw [sum_range_succ']; simp

lemma ex_add_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ex n (x + y) ≤ ex n x * ex n y := by
  unfold ex
  have h1 : ∀ k ∈ range (n + 1), (x + y) ^ k / (k.factorial : ℝ)
      = ∑ p ∈ antidiagonal k, (x ^ p.1 / p.1.factorial) * (y ^ p.2 / p.2.factorial) := by
    intro k _
    rw [add_pow, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j => x ^ i * y ^ j * (k.choose i : ℝ)) k, sum_div]
    refine sum_congr rfl fun p hp => ?_
    have hp' := HasAntidiagonal.mem_antidiagonal.1 hp
    have : (k.choose p.1 : ℝ) = k.factorial / (p.1.factorial * p.2.factorial) := by
      rw [← hp', Nat.cast_add_choose]
    rw [this]; field_simp
  rw [sum_congr rfl h1, sum_mul_sum, ← sum_product', ← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    simp only [mem_biUnion, mem_range, HasAntidiagonal.mem_antidiagonal, mem_product] at hp ⊢
    obtain ⟨a, ha, hb⟩ := hp
    omega
  · intro i _ j _ hij
    refine disjoint_left.2 fun p hp hq => hij ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp hq
    omega

lemma ex_sum_le (n : ℕ) {R : Type*} (s : Finset R) (y : R → ℝ) (hy : ∀ r, 0 ≤ y r) :
    ex n (∑ r ∈ s, y r) ≤ ∏ r ∈ s, ex n (y r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (ex_add_le n (hy a) (sum_nonneg fun _ _ => hy _)).trans
      (mul_le_mul_of_nonneg_left ih (ex_nonneg n (hy a)))

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Factor `z` for every equal pair. -/
def wt (z : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) : ℝ :=
  ∏ i, ∏ j, if f i = g j then z else 1

/-- Sum of the weights over all pairs of lists. -/
noncomputable def Zs (R : Type*) [Fintype R] [DecidableEq R] (z : ℝ) (n m : ℕ) : ℝ :=
  ∑ g : Fin m → R, ∑ f : Fin n → R, wt z f g

lemma Zs_eq (z : ℝ) (n m : ℕ) :
    Zs R z n m = ∑ g : Fin m → R, (∑ r, ∏ j, if r = g j then z else 1) ^ n := by
  unfold Zs wt
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_pow (fun r => ∏ j, if r = g j then z else 1) n]

/-- Generating function of one residue. -/
noncomputable def phi (z μ : ℝ) (n m : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), μ ^ k / k.factorial * ex m (μ * z ^ k)

theorem gen_le (z μ : ℝ) (hz : 0 ≤ z) (hμ : 0 ≤ μ) (n m : ℕ) :
    ∑ m' ∈ range (m + 1), ∑ n' ∈ range (n + 1),
      μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
      ≤ phi z μ n m ^ Fintype.card R := by
  have hy : ∀ (m' : ℕ) (g : Fin m' → R) (r : R), 0 ≤ ∏ j, (if r = g j then z else 1) :=
    fun m' g r => prod_nonneg fun j _ => by split_ifs <;> positivity
  have h1 : ∀ m' ∈ range (m + 1), ∑ n' ∈ range (n + 1),
      μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
      ≤ μ ^ m' / m'.factorial * ∑ k ∈ Fintype.piFinset fun _ : R => range (n + 1),
        (∏ r, μ ^ k r / (k r).factorial) * (∑ r, z ^ k r) ^ m' := by
    intro m' _
    have e1 : ∑ n' ∈ range (n + 1), μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) * Zs R z n' m'
        = μ ^ m' / m'.factorial * ∑ g : Fin m' → R,
          ex n (∑ r, μ * ∏ j, if r = g j then z else 1) := by
      unfold ex
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun n' _ => ?_
      rw [Zs_eq, mul_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum, mul_pow]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e2 : ∀ k : R → ℕ, (∑ r, z ^ k r) ^ m' = ∑ g : Fin m' → R, ∏ j, z ^ k (g j) :=
      fun k => Fintype.sum_pow (fun r => z ^ k r) m'
    simp_rw [e2, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    refine (ex_sum_le n univ _ fun r => mul_nonneg hμ (hy m' g r)).trans (le_of_eq ?_)
    unfold ex
    rw [prod_univ_sum]
    refine sum_congr rfl fun k _ => ?_
    have : ∏ j, z ^ k (g j) = ∏ r, (∏ j, if r = g j then z else 1) ^ k r := by
      simp_rw [← prod_pow]
      rw [prod_comm]
      refine prod_congr rfl fun j _ => ?_
      rw [prod_eq_single (g j)]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    rw [this, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    rw [mul_pow]; ring
  refine (sum_le_sum h1).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  have : phi z μ n m ^ Fintype.card R = ∑ k ∈ Fintype.piFinset fun _ : R => range (n + 1),
      ∏ r, (μ ^ k r / (k r).factorial * ex m (μ * z ^ k r)) := by
    rw [← prod_univ_sum (fun _ : R => range (n + 1))
      (fun _ k => μ ^ k / (k.factorial : ℝ) * ex m (μ * z ^ k)), prod_const, card_univ]; rfl
  rw [this]
  refine sum_le_sum fun k _ => ?_
  rw [prod_mul_distrib]
  have e3 : ∑ m' ∈ range (m + 1), μ ^ m' / (m'.factorial : ℝ) *
      ((∏ r, μ ^ k r / ((k r).factorial : ℝ)) * (∑ r, z ^ k r) ^ m')
      = (∏ r, μ ^ k r / ((k r).factorial : ℝ)) * ex m (∑ r, μ * z ^ k r) := by
    unfold ex
    rw [mul_sum]
    refine sum_congr rfl fun m' _ => ?_
    rw [← mul_sum, mul_pow]; ring
  rw [e3]
  exact mul_le_mul_of_nonneg_left (ex_sum_le m univ _ fun r => by positivity)
    (prod_nonneg fun r _ => by positivity)

/-- Longer lists only lower the mean weight. -/
lemma Zs_anti (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) {n n' m m' : ℕ} (hn : n' ≤ n) (hm : m' ≤ m) :
    Zs R z n m ≤ (Fintype.card R : ℝ) ^ (n - n') * (Fintype.card R : ℝ) ^ (m - m') * Zs R z n' m' := by
  have w0 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then z else 1 := fun P _ => by
    split_ifs <;> positivity
  have w1 : ∀ (P : Prop) [Decidable P], (if P then z else 1) ≤ (1 : ℝ) := fun P _ => by
    split_ifs <;> simp [hz1]
  have stepn : ∀ a b, Zs R z (a + 1) b ≤ Fintype.card R * Zs R z a b := by
    intro a b
    rw [Zs_eq, Zs_eq, mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [pow_succ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (sum_nonneg fun r _ => prod_nonneg fun j _ => w0 _) _)
    calc _ ≤ ∑ _r : R, (1 : ℝ) := sum_le_sum fun r _ => prod_le_one (fun j _ => w0 _) fun j _ => w1 _
      _ = _ := by simp
  have symm : ∀ a b, Zs R z a b = Zs R z b a := by
    intro a b
    unfold Zs wt
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    rw [prod_comm]
    simp_rw [eq_comm]
  have iter : ∀ d a b, Zs R z (a + d) b ≤ (Fintype.card R : ℝ) ^ d * Zs R z a b := by
    intro d a b
    induction d with
    | zero => simp
    | succ d ih =>
      refine (stepn (a + d) b).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, mul_assoc]
  refine (iter d n' _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [symm, symm n' m']
  exact iter e m' n'

/-- Mean weight at fixed list lengths, no loss for the fixed lengths except `ex`. -/
theorem Zs_le (z μ : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hμ : 0 ≤ μ) (n m : ℕ) [Nonempty R] :
    Zs R z n m / (Fintype.card R : ℝ) ^ (n + m)
      * (ex n (Fintype.card R * μ) * ex m (Fintype.card R * μ)) ≤ phi z μ n m ^ Fintype.card R := by
  refine le_trans ?_ (gen_le z μ hz hμ n m)
  have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [mul_comm (ex n _)]
  unfold ex
  rw [sum_mul_sum, mul_sum]
  refine sum_le_sum fun m' hm => ?_
  rw [mul_sum]
  refine sum_le_sum fun n' hn => ?_
  rw [mem_range] at hm hn
  have h := Zs_anti (R := R) z hz hz1 (Nat.lt_succ_iff.1 hn) (Nat.lt_succ_iff.1 hm)
  set c : ℝ := (Fintype.card R : ℝ)
  have hp : c ^ (n + m) = c ^ (n - n') * c ^ (m - m') * (c ^ n' * c ^ m') := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have h2 : Zs R z n m / c ^ (n + m) * (c ^ n' * c ^ m') ≤ Zs R z n' m' := by
    rw [hp, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ (c ^ (n - n') * c ^ (m - m') * Zs R z n' m') * (c ^ n' * c ^ m') := by gcongr
      _ = _ := by ring
  calc _ = μ ^ m' / m'.factorial * (μ ^ n' / n'.factorial) *
        (Zs R z n m / c ^ (n + m) * (c ^ n' * c ^ m')) := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end ShrincsGolfCandidate.Match

end

/-! One node of the search: two lists of fresh values give `T` matched pairs without twins. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

section
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Number of equal pairs of two lists. -/
def cnt {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) : ℕ :=
  #{p : ι × κ | f p.1 = g p.2}

lemma wt_eq (z : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → R) (g : κ → R) :
    wt z f g = z ^ cnt f g := by
  unfold wt cnt
  rw [← Fintype.prod_prod_type' (f := fun i j => if f i = g j then z else 1), prod_ite]
  simp

/-- Chance that lists of `n` and `m` uniform residues have fewer than `T` equal pairs. -/
noncomputable def pT (R : Type*) [Fintype R] [DecidableEq R] (n m T : ℕ) : ℝ :=
  pr fun p : (Fin n → R) × (Fin m → R) => cnt p.1 p.2 < T

theorem pT_le [Nonempty R] (z μ : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hμ : 0 ≤ μ) (n m T : ℕ) :
    pT R n m (T + 1) * z ^ T * (ex n (Fintype.card R * μ) * ex m (Fintype.card R * μ))
      ≤ phi z μ n m ^ Fintype.card R := by
  refine le_trans ?_ (Zs_le (R := R) z μ hz.le hz1 hμ n m)
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (ex_nonneg _ (by positivity)) (ex_nonneg _ (by positivity)))
  have : Zs R z n m / (Fintype.card R : ℝ) ^ (n + m)
      = 𝔼 p : (Fin n → R) × (Fin m → R), wt z p.1 p.2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, sum_comm]
    simp [Zs, pow_add]
  rw [this, pT, pr, expect_mul]
  refine ex_le_ex fun p => ?_
  rw [wt_eq]
  split_ifs with h
  · rw [one_mul]; exact pow_le_pow_of_le_one hz.le hz1 (Nat.lt_succ_iff.1 h)
  · rw [zero_mul]; positivity

/-- No equal pair at all (`T = 1`), for many residues. -/
theorem pT_one_le [Nonempty R] (n m : ℕ) (hn : n ≤ Fintype.card R) (t : ℝ) (ht1 : t ≤ 1)
    (ht : (1 - 1 / (Fintype.card R : ℝ)) ^ m ≤ t) :
    pT R n m 1 ≤ (t + (1 - t) * (n / Fintype.card R)) ^ n := by
  classical
  set c : ℝ := (Fintype.card R : ℝ) with hc
  have hc1 : (1 : ℝ) ≤ c := by
    rw [hc]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have hc0 : 0 < c := by linarith
  have hic : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  have ht0 : 0 ≤ t := (pow_nonneg (by linarith) _).trans ht
  -- given `f`, the other list avoids its image
  have h1 : ∀ f : Fin n → R, pr (fun g : Fin m → R => cnt f g < 1) ≤ t ^ #(univ.image f) := by
    intro f
    set D := univ.image f
    have e : ∀ g : Fin m → R, cnt f g < 1 ↔ g ∈ Fintype.piFinset fun _ : Fin m => Dᶜ := by
      intro g
      simp only [cnt, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff,
        Prod.forall, Fintype.mem_piFinset, mem_compl, D, mem_image, not_exists, true_and]
      exact ⟨fun H j i => H i j, fun H i j => H j i⟩
    have hD : (#D : ℝ) ≤ c := by rw [hc]; exact_mod_cast card_le_univ D
    calc pr (fun g : Fin m → R => cnt f g < 1) = (1 - #D / c) ^ m := by
          rw [pr_congr e, pr_card]
          simp only [filter_univ_mem, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
            Fintype.card_pi, card_compl, Nat.cast_pow]
          rw [← div_pow, Nat.cast_sub (card_le_univ D), ← hc, sub_div, div_self hc0.ne']
      _ ≤ ((1 - 1 / c) ^ #D) ^ m := by
          refine pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hc0]; exact hD) ?_ m
          have := one_add_mul_le_pow (a := -(1 / c)) (by linarith) #D
          calc 1 - #D / c = 1 + #D * -(1 / c) := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = ((1 - 1 / c) ^ m) ^ #D := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ t ^ #D := pow_le_pow_left₀ (pow_nonneg (by linarith) _) ht _
  -- every new entry is new with chance at least `1 - n / c`
  have h2 : ∀ k ≤ n, 𝔼 f : Fin k → R, t ^ #(univ.image f) ≤ (t + (1 - t) * (n / c)) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hB : 0 ≤ t + (1 - t) * (n / c) := by
        have : 0 ≤ (1 - t) * (n / c) := mul_nonneg (by linarith) (by positivity)
        linarith
      calc 𝔼 f : Fin (k + 1) → R, t ^ #(univ.image f)
          = 𝔼 p : R × (Fin k → R), t ^ #(insert p.1 (univ.image p.2)) := by
            rw [← ex_equiv (Fin.consEquiv fun _ : Fin (k + 1) => R)]
            refine expect_congr rfl fun p _ => ?_
            congr 2
            ext r
            simp [Fin.consEquiv, Fin.exists_fin_succ, eq_comm]
        _ = 𝔼 f : Fin k → R, 𝔼 r : R, t ^ #(insert r (univ.image f)) := by
            rw [ex_prod, expect_comm]
        _ ≤ 𝔼 f : Fin k → R, t ^ #(univ.image f) * (t + (1 - t) * (n / c)) := by
            refine ex_le_ex fun f => ?_
            set D := univ.image f
            have hDk : (#D : ℝ) ≤ n := by
              have : #D ≤ k := card_image_le.trans (by simp)
              exact_mod_cast this.trans (by omega)
            have : ∀ r, t ^ #(insert r D) = t ^ #D * (t + (1 - t) * if r ∈ D then 1 else 0) := by
              intro r
              by_cases hr : r ∈ D
              · simp [hr]
              · rw [card_insert_of_notMem hr, pow_succ]; simp [hr]
            simp_rw [this]
            rw [← mul_expect, expect_add_distrib, ← mul_expect]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 _)
            have e2 : 𝔼 r : R, (if r ∈ D then (1 : ℝ) else 0) = #D / c := by
              rw [Fintype.expect_eq_sum_div_card]; simp [← hc]
            rw [e2]
            simp only [Fintype.expect_const]
            have : (#D : ℝ) / c ≤ n / c := by gcongr
            nlinarith
        _ = (𝔼 f : Fin k → R, t ^ #(univ.image f)) * (t + (1 - t) * (n / c)) := by rw [expect_mul]
        _ ≤ _ := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_right (ih (by omega)) hB
  calc pT R n m 1 = 𝔼 f : Fin n → R, pr (fun g : Fin m → R => cnt f g < 1) := by
        rw [pT, pr, ex_prod]; rfl
    _ ≤ 𝔼 f : Fin n → R, t ^ #(univ.image f) := ex_le_ex h1
    _ ≤ _ := h2 n le_rfl

end

/-- No other examined input has the same value. -/
def Uniq {V γ : Type*} (U : Finset γ) (h : γ → V) (x : γ) : Prop := ∀ y ∈ U, y ≠ x → h y ≠ h x

instance {V γ : Type*} [DecidableEq V] [DecidableEq γ] (U : Finset γ) (h : γ → V) :
    DecidablePred (Uniq U h) := fun x => inferInstanceAs (Decidable (∀ y ∈ U, y ≠ x → h y ≠ h x))

section node
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]

/-- Matched pairs between the values at two sets of inputs. -/
def cntS (res : V → R) (I J : Finset γ) (h : γ → V) : ℕ := #{p ∈ I ×ˢ J | res (h p.1) = res (h p.2)}

lemma pr_cntS_le [Nonempty V] (res : V → R) (hb : Bal res) (I J : Finset γ) (hd : Disjoint I J)
    {n m T : ℕ} (hn : n ≤ #I) (hm : m ≤ #J) : pr (fun h => cntS res I J h < T) ≤ pT R n m T := by
  classical
  obtain ⟨I', hI, cI⟩ := exists_subset_card_eq hn
  obtain ⟨J', hJ, cJ⟩ := exists_subset_card_eq hm
  set e1 : Fin n → γ := fun i => ((I'.equivFinOfCardEq cI).symm i : γ)
  set e2 : Fin m → γ := fun i => ((J'.equivFinOfCardEq cJ).symm i : γ)
  have m1 : ∀ i, e1 i ∈ I := fun i => hI ((I'.equivFinOfCardEq cI).symm i).2
  have m2 : ∀ i, e2 i ∈ J := fun i => hJ ((J'.equivFinOfCardEq cJ).symm i).2
  have i1 : Function.Injective e1 := Subtype.val_injective.comp (Equiv.injective _)
  have i2 : Function.Injective e2 := Subtype.val_injective.comp (Equiv.injective _)
  have he : Function.Injective (Sum.elim e1 e2) :=
    i1.sumElim i2 fun a b hab => disjoint_left.1 hd (m1 a) (hab ▸ m2 b)
  have key := ex_pull res hb (Sum.elim e1 e2) he
    (fun f => if cnt (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) < T then (1 : ℝ) else 0)
  have e3 : pT R n m T = 𝔼 f : Fin n ⊕ Fin m → R,
      if cnt (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) < T then (1 : ℝ) else 0 := by
    rw [pT, ← pr_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) R), pr]
    refine expect_congr rfl fun f _ => ?_
    simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
    congr
  rw [e3, ← key]
  refine ex_le_ex fun h => ?_
  have hle : cnt (fun i => res (h (e1 i))) (fun j => res (h (e2 j))) ≤ cntS res I J h := by
    refine card_le_card_of_injOn (fun p => (e1 p.1, e2 p.2)) ?_ ?_
    · intro p hp
      have := (mem_filter.1 hp).2
      simp only [coe_filter, Set.mem_setOf_eq, mem_product]
      exact ⟨⟨m1 _, m2 _⟩, this⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hab
      simp only [Prod.mk.injEq] at hab
      rw [i1 hab.1, i2 hab.2]
  exact ind_le fun H => hle.trans_lt H

/-- Matched pairs without twins. -/
def cntU (res : V → R) (U I J : Finset γ) (h : γ → V) : ℕ :=
  #{p ∈ I ×ˢ J | Uniq U h p.1 ∧ Uniq U h p.2 ∧ res (h p.1) = res (h p.2)}

/-- Longer lists fail less often. -/
lemma pT_anti {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {n n' m m' : ℕ} (hn : n' ≤ n)
    (hm : m' ≤ m) (T : ℕ) : pT R n m T ≤ pT R n' m' T := by
  have hb : Bal (id : R → R) := fun r => by simp [filter_eq']
  set I : Finset (Fin n ⊕ Fin m) := univ.map .inl
  set J : Finset (Fin n ⊕ Fin m) := univ.map .inr
  have hd : Disjoint I J := by rw [disjoint_left]; simp [I, J]
  refine le_trans (le_of_eq ?_) (pr_cntS_le (γ := Fin n ⊕ Fin m) (id : R → R) hb I J hd
    (by simpa [I] using hn) (by simpa [J] using hm))
  rw [pT, ← pr_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) R)]
  refine pr_congr fun f => ?_
  have : cnt (fun i => f (Sum.inl i)) (fun j => f (Sum.inr j)) = cntS id I J f := by
    refine card_bij (fun p _ => (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
    · intro p hp; simpa [I, J] using (mem_filter.1 hp).2
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simpa using h
    · rintro ⟨u, v⟩ hq
      simp only [I, J, mem_filter, mem_product, mem_map, mem_univ, true_and] at hq
      obtain ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, e⟩ := hq
      exact ⟨(a, b), by simpa using e, rfl⟩
  rw [← this]; rfl

/-- One node: too few matched twin-free pairs. `δ` is for lists that lose two entries to one coincidence;
two coincidences cost `M ^ 4 / |V| ^ 2`. -/
theorem node_le' [Nonempty V] (res : V → R) (hb : Bal res) (U I J : Finset γ) (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) (δ : ℝ)
    (d1 : pT R (n - 2) n T ≤ δ) (d2 : pT R (n - 1) (n - 1) T ≤ δ) (d3 : pT R n (n - 2) T ≤ δ) :
    pr (fun h => cntU res U I J h < T) ≤ pT R n n T
      + (M : ℝ) ^ 2 * (δ / Fintype.card V)
      + (M : ℝ) ^ 4 * (1 / (Fintype.card V : ℝ) ^ 2) := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  set E1 : (γ → V) → Prop := fun h => cntS res I J h < T
  set E2 : γ × γ → (γ → V) → Prop := fun a h => h a.1 = h a.2 ∧ cntS res (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T
  set E3 : (γ × γ) × (γ × γ) → (γ → V) → Prop := fun a h => h a.1.1 = h a.1.2 ∧ h a.2.1 = h a.2.2
  set Q : Finset ((γ × γ) × (γ × γ)) := (U.offDiag ×ˢ U.offDiag).filter
    fun a => a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2
  have cover : ∀ h, cntU res U I J h < T →
      (E1 h ∨ ∃ a ∈ U.offDiag, E2 a h) ∨ ∃ a ∈ Q, E3 a h := by
    intro h hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    by_cases hc : ∃ a ∈ U.offDiag, h a.1 = h a.2
    · obtain ⟨a, ha, hab⟩ := hc
      have h2' : T ≤ cntS res (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        by_contra hh; exact h2 a ha ⟨hab, not_le.1 hh⟩
      have hu : ∀ x ∈ U, x ≠ a.1 → x ≠ a.2 → Uniq U h x := by
        intro x hx hx1 hx2 y hy hyx hyv
        refine h3 ((x, y), a) ?_ ⟨hyv.symm, hab⟩
        simp only [Q, mem_filter, mem_product, mem_offDiag]
        exact ⟨⟨⟨hx, hy, hyx.symm⟩, mem_offDiag.1 ha⟩, hx1, hx2⟩
      refine absurd (h2'.trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp ⊢
      obtain ⟨⟨⟨p1, p2, p3⟩, p4, p5, p6⟩, p7⟩ := hp
      exact ⟨⟨p1, p4⟩, hu _ (hI p1) p2 p3, hu _ (hJ p4) p5 p6, p7⟩
    · push Not at hc
      have hu : ∀ x ∈ U, Uniq U h x := fun x hx y hy hyx => hc (y, x) (mem_offDiag.2 ⟨hy, hx, hyx⟩)
      refine absurd ((not_lt.1 h1).trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1, hu _ (hI hp.1.1), hu _ (hJ hp.1.2), hp.2⟩
  have cU : (#U.offDiag : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : #U.offDiag ≤ M ^ 2 := by
      rw [offDiag_card, sq]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hM hM)
    exact_mod_cast this
  have cQ : (#Q : ℝ) ≤ (M : ℝ) ^ 4 := by
    calc (#Q : ℝ) ≤ #U.offDiag * #U.offDiag := by
          exact_mod_cast (card_filter_le _ _).trans (card_product _ _).le
      _ ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have b1 : pr E1 ≤ pT R n n T := pr_cntS_le res hb I J hd hn hm
  have b2 : pr (fun h => ∃ a ∈ U.offDiag, E2 a h) ≤
      #U.offDiag * (δ / Fintype.card V) := by
    refine pr_exists _ _ _ fun a ha => ?_
    obtain ⟨_, _, hne⟩ := mem_offDiag.1 ha
    have sz : ∀ K : Finset γ, #K - #(({a.1, a.2} : Finset γ) ∩ K) ≤ #(K \ {a.1, a.2}) := fun K => by
      have := card_sdiff_add_card_inter K {a.1, a.2}
      rw [inter_comm] at this
      omega
    have two : #(({a.1, a.2} : Finset γ) ∩ I) + #(({a.1, a.2} : Finset γ) ∩ J) ≤ 2 := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right hd))]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans card_le_two
    have sI := sz I
    have sJ := sz J
    have hd' := disjoint_of_subset_left (sdiff_subset (s := I) (t := {a.1, a.2}))
      (disjoint_of_subset_right (sdiff_subset (s := J) (t := {a.1, a.2})) hd)
    have main : pr (fun h => cntS res (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T) ≤ δ := by
      rcases (by omega : #(({a.1, a.2} : Finset γ) ∩ I) = 0 ∨ (#(({a.1, a.2} : Finset γ) ∩ I) ≤ 1 ∧
          #(({a.1, a.2} : Finset γ) ∩ J) ≤ 1) ∨ #(({a.1, a.2} : Finset γ) ∩ J) = 0) with h | h | h
      · exact (pr_cntS_le res hb _ _ hd' (by omega) (by omega)).trans d3
      · exact (pr_cntS_le res hb _ _ hd' (by omega) (by omega)).trans d2
      · exact (pr_cntS_le res hb _ _ hd' (by omega) (by omega)).trans d1
    rw [pr_coord a.1 (fun h => h a.2) (fun h => cntS res (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T)]
    · exact div_le_div_of_nonneg_right main hV.le
    · intro h v; simp [Function.update_of_ne hne.symm]
    · intro h v
      have : cntS res (I \ {a.1, a.2}) (J \ {a.1, a.2}) (Function.update h a.1 v)
          = cntS res (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        unfold cntS
        congr 1
        refine filter_congr fun p hp => ?_
        simp only [mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp
        rw [Function.update_of_ne hp.1.2.1, Function.update_of_ne hp.2.2.1]
      rw [this]
  have b3 : pr (fun h => ∃ a ∈ Q, E3 a h) ≤ #Q * (1 / (Fintype.card V : ℝ) ^ 2) := by
    refine pr_exists _ _ _ fun a ha => ?_
    simp only [Q, mem_filter, mem_product, mem_offDiag] at ha
    obtain ⟨⟨⟨_, _, n1⟩, _, _, n2⟩, n3, n4⟩ := ha
    rw [pr_coord a.1.1 (fun h => h a.1.2) (fun h => h a.2.1 = h a.2.2)]
    · have : pr (fun h : γ → V => h a.2.1 = h a.2.2) ≤ 1 / Fintype.card V := by
        have := pr_coord (V := V) a.2.1 (fun h => h a.2.2) (fun _ => True)
          (fun h v => by simp [Function.update_of_ne n2.symm]) (fun _ _ => Iff.rfl)
        simp only [and_true] at this
        rw [this]
        exact div_le_div_of_nonneg_right (pr_le_one _) hV.le
      calc _ ≤ 1 / (Fintype.card V : ℝ) / Fintype.card V := div_le_div_of_nonneg_right this hV.le
        _ = _ := by rw [div_div, sq]
    · intro h v; simp [Function.update_of_ne n1.symm]
    · intro h v; simp [Function.update_of_ne n3.symm, Function.update_of_ne n4.symm]
  have p0 : 0 ≤ δ / Fintype.card V := div_nonneg ((pr_nonneg _).trans d1) hV.le
  calc _ ≤ _ := pr_mono cover
    _ ≤ (pr E1 + pr fun h => ∃ a ∈ U.offDiag, E2 a h) + pr fun h => ∃ a ∈ Q, E3 a h :=
        (pr_or _ _).trans (add_le_add_left (pr_or _ _) _)
    _ ≤ _ := add_le_add (add_le_add b1 (b2.trans (mul_le_mul_of_nonneg_right cU p0)))
        (b3.trans (mul_le_mul_of_nonneg_right cQ (by positivity)))

/-- One node: too few matched twin-free pairs. `ε` is for full lists, `ε'` for lists that lose two
entries to one coincidence; two coincidences cost `M ^ 4 / |V| ^ 2`. -/
theorem node_le [Nonempty V] (res : V → R) (hb : Bal res) (U I J : Finset γ) (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) :
    pr (fun h => cntU res U I J h < T) ≤ pT R n n T
      + (M : ℝ) ^ 2 * (pT R (n - 2) (n - 2) T / Fintype.card V)
      + (M : ℝ) ^ 4 * (1 / (Fintype.card V : ℝ) ^ 2) := by
  have : Nonempty R := ⟨res (Classical.arbitrary V)⟩
  exact node_le' res hb U I J hd hI hJ hn hm hM _ (pT_anti le_rfl (by omega) T)
    (pT_anti (by omega) (by omega) T) (pT_anti (by omega) le_rfl T)

end node

end ShrincsGolfCandidate.Match
