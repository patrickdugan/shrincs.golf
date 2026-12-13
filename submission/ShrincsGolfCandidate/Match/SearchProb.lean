import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite uniform probability, and lists of independent uniform values read from a random function. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Classical in
/-- Probability of `P` for a uniform point of a finite type. -/
noncomputable def pr {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := 𝔼 ω, if P ω then (1 : ℝ) else 0

lemma ind_le {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

section basic
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

lemma ex_le_ex {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : 𝔼 ω, f ω ≤ 𝔼 ω, g ω :=
  expect_le_expect fun ω _ => h ω

lemma pr_nonneg (P : Ω → Prop) : 0 ≤ pr P := by
  classical
  exact expect_nonneg fun _ _ => by split_ifs <;> norm_num

lemma pr_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : pr P ≤ pr Q := by
  classical
  refine ex_le_ex fun ω => ?_
  by_cases hp : P ω
  · simp [hp, h ω hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

lemma pr_le_one [Nonempty Ω] (P : Ω → Prop) : pr P ≤ 1 := by
  classical
  calc pr P ≤ 𝔼 _ω : Ω, (1 : ℝ) := ex_le_ex fun ω => by split_ifs <;> norm_num
    _ = 1 := by simp

lemma pr_card (P : Ω → Prop) [DecidablePred P] : pr P = #{ω | P ω} / Fintype.card Ω := by
  classical
  rw [pr, Fintype.expect_eq_sum_div_card, ← sum_boole]
  congr 1
  exact sum_congr rfl fun _ _ => by congr

lemma pr_or (P Q : Ω → Prop) : pr (fun ω => P ω ∨ Q ω) ≤ pr P + pr Q := by
  classical
  unfold pr
  rw [← expect_add_distrib]
  refine ex_le_ex fun ω => ?_
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq]

lemma pr_exists {ι : Type*} (s : Finset ι) (P : ι → Ω → Prop) (ε : ℝ) (h : ∀ i ∈ s, pr (P i) ≤ ε) :
    pr (fun ω => ∃ i ∈ s, P i ω) ≤ #s * ε := by
  classical
  calc pr (fun ω => ∃ i ∈ s, P i ω) ≤ 𝔼 ω, ∑ i ∈ s, if P i ω then (1 : ℝ) else 0 := by
        refine ex_le_ex fun ω => ?_
        split_ifs with hp
        · obtain ⟨i, hi, hp⟩ := hp
          calc (1 : ℝ) = if P i ω then (1 : ℝ) else 0 := by simp [hp]
            _ ≤ _ := single_le_sum (f := fun i => if P i ω then (1 : ℝ) else 0)
              (fun i _ => by split_ifs <;> norm_num) hi
        · exact sum_nonneg fun i _ => by split_ifs <;> norm_num
    _ = ∑ i ∈ s, pr (P i) := by rw [expect_sum_comm]; rfl
    _ ≤ _ := by rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ h

lemma pr_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : pr P = pr Q :=
  le_antisymm (pr_mono fun ω => (h ω).1) (pr_mono fun ω => (h ω).2)

lemma ex_prod (f : Ω × Ω' → ℝ) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]

lemma ex_equiv (e : Ω ≃ Ω') (f : Ω' → ℝ) : 𝔼 a, f (e a) = 𝔼 b, f b :=
  Fintype.expect_equiv e _ _ fun _ => rfl

lemma pr_equiv (e : Ω ≃ Ω') (P : Ω' → Prop) : pr (fun a => P (e a)) = pr P := by
  classical
  exact ex_equiv e fun b => if P b then (1 : ℝ) else 0

lemma ex_le_const [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : 𝔼 a, f a ≤ c :=
  expect_le univ_nonempty fun a _ => h a

/-- A bound that holds for every value of the first part holds overall. -/
lemma pr_prod_le [Nonempty Ω] (P : Ω × Ω' → Prop) (ε : ℝ) (h : ∀ a, pr (fun b => P (a, b)) ≤ ε) :
    pr P ≤ ε := by
  classical
  unfold pr
  rw [ex_prod]
  exact ex_le_const h

lemma ex_fst [Nonempty Ω'] (f : Ω → ℝ) : 𝔼 p : Ω × Ω', f p.1 = 𝔼 a, f a := by
  rw [ex_prod]; simp

lemma ex_snd [Nonempty Ω] (f : Ω' → ℝ) : 𝔼 p : Ω × Ω', f p.2 = 𝔼 a, f a := by
  rw [ex_prod]; simp

lemma pr_fst [Nonempty Ω'] (P : Ω → Prop) : pr (fun p : Ω × Ω' => P p.1) = pr P := by
  classical
  exact ex_fst fun a => if P a then (1 : ℝ) else 0

lemma pr_snd [Nonempty Ω] (P : Ω' → Prop) : pr (fun p : Ω × Ω' => P p.2) = pr P := by
  classical
  exact ex_snd fun a => if P a then (1 : ℝ) else 0

/-- A map whose fibres all have the same size keeps means. -/
lemma ex_fibre (π : Ω → Ω') [DecidableEq Ω'] (q : ℕ) (hq : ∀ b, #{a | π a = b} = q) [Nonempty Ω]
    (f : Ω' → ℝ) : 𝔼 a, f (π a) = 𝔼 b, f b := by
  have hc : Fintype.card Ω = Fintype.card Ω' * q := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
    simp [hq]
  have h0 : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hc, Nat.cast_mul] at h0
  have hs : ∑ a, f (π a) = q * ∑ b, f b := by
    rw [← sum_fiberwise (s := univ) (g := π) (f := fun a => f (π a)), mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_congr rfl (g := fun _ => f b) (fun a ha => by rw [(mem_filter.1 ha).2]), sum_const, hq,
      nsmul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hs, hc, Nat.cast_mul,
    mul_comm (Fintype.card Ω' : ℝ), mul_div_mul_left _ _ (right_ne_zero_of_mul h0)]

end basic

/-- All residues are equally likely. -/
def Bal {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R] (res : V → R) : Prop :=
  ∀ r, #{v | res v = r} * Fintype.card R = Fintype.card V

section lists
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]

omit [DecidableEq V] in
/-- Residues of a random function at distinct points are independent and uniform. -/
lemma ex_pull [Nonempty V] (res : V → R) (hb : Bal res) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → γ) (he : Function.Injective e) (F : (ι → R) → ℝ) :
    𝔼 h : γ → V, F (fun i => res (h (e i))) = 𝔼 f, F f := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hR : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨res v0⟩
  set q := Fintype.card V / Fintype.card R
  have hf : ∀ r, #{v | res v = r} = q := fun r => by
    show _ = Fintype.card V / Fintype.card R
    rw [← hb r, Nat.mul_div_cancel _ hR]
  have : Nonempty (γ → V) := ⟨fun _ => v0⟩
  refine ex_fibre (fun h : γ → V => fun i => res (h (e i)))
    (∏ x : γ, if x ∈ univ.image e then q else Fintype.card V) (fun f => ?_) F
  have : ({h : γ → V | (fun i => res (h (e i))) = f} : Finset (γ → V)) =
      Fintype.piFinset fun x => {v | ∀ i, e i = x → res v = f i} := by
    ext h
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun H x i hx => by rw [← hx]; exact H i, fun H i => H (e i) i rfl⟩
  rw [this, Fintype.card_piFinset]
  refine prod_congr rfl fun x _ => ?_
  split_ifs with hx
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    rw [← hf (f i)]
    congr 1; ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun H => H i rfl, fun H j hj => by rw [he hj]; exact H⟩
  · rw [← card_univ]
    congr 1; ext v
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact fun i hi => absurd (mem_image.2 ⟨i, mem_univ _, hi⟩) hx

/-- One coordinate hits a value fixed by the others with probability `1 / |V|`. -/
lemma pr_coord [Nonempty V] (a : γ) (φ : (γ → V) → V) (G : (γ → V) → Prop)
    (hφ : ∀ h v, φ (Function.update h a v) = φ h) (hG : ∀ h v, G (Function.update h a v) ↔ G h) :
    pr (fun h => h a = φ h ∧ G h) = pr G / Fintype.card V := by
  classical
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- average over a fresh value at `a`
  have key : ∀ F : (γ → V) → ℝ, 𝔼 h, F h = 𝔼 h, 𝔼 v, F (Function.update h a v) := by
    intro F
    rw [expect_comm]
    have e : ∀ v, 𝔼 h : γ → V, F (Function.update h a v)
        = (∑ h with h a = v, F h) / Fintype.card (γ → V) * Fintype.card V := by
      intro v
      rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div]
      congr 1
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := {h : γ → V | h a = v})
        (g := fun h => Function.update h a v) (by simp), sum_mul]
      refine sum_congr rfl fun h hh => ?_
      have hh' : h a = v := (mem_filter.1 hh).2
      rw [sum_congr rfl (g := fun _ => F h) (fun k hk => by rw [(mem_filter.1 hk).2]), sum_const,
        nsmul_eq_mul, mul_comm]
      congr 2
      rw [← card_univ]
      refine card_nbij' (fun k => k a) (fun u => Function.update h a u) (by simp) ?_ ?_
        (fun u _ => by simp)
      · intro u _; simp [← hh']
      · intro k hk
        have := (mem_filter.1 hk).2
        rw [← this]; simp
    rw [Fintype.expect_eq_sum_div_card (fun v => 𝔼 h : γ → V, _), sum_congr rfl fun v _ => e v,
      ← sum_mul, mul_div_assoc, div_self hV, mul_one, ← sum_div,
      sum_fiberwise (s := univ) (g := fun h : γ → V => h a) (f := F), Fintype.expect_eq_sum_div_card]
  unfold pr
  rw [key, expect_div]
  refine expect_congr rfl fun h _ => ?_
  simp only [Function.update_self, hφ, hG]
  by_cases hg : G h
  · simp only [hg, and_true, if_true]
    rw [Fintype.expect_eq_sum_div_card]; simp
  · simp [hg]

end lists

end ShrincsGolfCandidate.Match
