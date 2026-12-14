import ShrincsGolfCandidate.Match.Tapered.CodeWCovGame

/-!
# Stage 4c: Abstract 17-State Single-Donor Renewal Chain, Sandwich Coupling, and `q`-Donor Hybrid Domination

This module provides the pure rational (`ℚ`) renewal-chain domination machinery:
1. General `q`-donor Fubini hybrid replacement theorem (`hybrid_iid_dom`).
2. General 1-step two-sided sandwich coupling (`sandwich_step_le`) and hazard/collapse/ON
   1-step monotonicity lemmas (`hazard_step_mono`, `off_le_collapse_step`, `collapse_step_mono`,
   `off_le_onW_step`, `max_le_onP_step`, `on0_le_onW_step`, `onW_le_onP_step`, `adj1_le_onP_step`).
3. The 17-state block-boundary (`RState`) and 22-state intra-block (`StepState`) abstract
   1-donor renewal chain matching the Tapered Ring sandwich schedule, its exact partial order
   `StepLe` / `RStateLe`, mass conservation (`const_one`), and full multi-layer/block monotonicity
   (`stepEval_mono`, `intraEval_mono`, `blockEval_mono`, `lastBlockEval_mono`, `chainEval_mono`).
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.GateC.Renewal
open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ### 1. General `q`-Donor Hybrid Replacement Theorem (`hybrid_iid_dom`) -/

/-- Isolate coordinate `idx : Fin q` from a function `Fin q → α`. -/
def splitCoord {α : Type*} {q : ℕ} (idx : Fin q) :
    (Fin q → α) ≃ α × ({j : Fin q // j ≠ idx} → α) where
  toFun f := (f idx, fun j => f j.val)
  invFun p i := if h : i = idx then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i = idx <;> simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.property]

/-- Hybrid product weight using `ν` on coordinates `< k` and `μ` on coordinates `≥ k`. -/
def hybridWeight {α : Type*} (μ ν : α → ℚ) (q k : ℕ) (xs : Fin q → α) : ℚ :=
  ∏ i : Fin q, if i.val < k then ν (xs i) else μ (xs i)

private theorem prod_erase_eq_subtype {q : ℕ} (idx : Fin q) (f : Fin q → ℚ) :
    ∏ i ∈ Finset.univ.erase idx, f i = ∏ j : {j : Fin q // j ≠ idx}, f j.val := by
  refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => congrArg Subtype.val h)
    (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

private theorem hybrid_step {α : Type*} [Fintype α] [DecidableEq α]
    (Le : α → α → Prop) (hrefl : ∀ x, Le x x)
    (μ ν : α → ℚ) (hμ_nn : ∀ x, 0 ≤ μ x) (hν_nn : ∀ x, 0 ≤ ν x)
    (hdom : ∀ G : α → ℚ, (∀ x, 0 ≤ G x) → (∀ x y, Le x y → G x ≤ G y) →
      ∑ x : α, μ x * G x ≤ ∑ x : α, ν x * G x)
    (q k : ℕ) (hk : k < q) (Ψ : (Fin q → α) → ℚ)
    (hΨ_nn : ∀ xs, 0 ≤ Ψ xs)
    (hΨ_mono : ∀ (xs ys : Fin q → α), (∀ i, Le (xs i) (ys i)) → Ψ xs ≤ Ψ ys) :
    ∑ xs : Fin q → α, hybridWeight μ ν q k xs * Ψ xs ≤
    ∑ xs : Fin q → α, hybridWeight μ ν q (k + 1) xs * Ψ xs := by
  let idx : Fin q := ⟨k, hk⟩
  let e : α × ({j : Fin q // j ≠ idx} → α) ≃ (Fin q → α) := (splitCoord idx).symm
  let remW (r : {j : Fin q // j ≠ idx} → α) : ℚ :=
    ∏ j : {j : Fin q // j ≠ idx}, if j.val.val < k then ν (r j) else μ (r j)
  have hremW_nn : ∀ r, 0 ≤ remW r := fun r =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> [exact hν_nn _; exact hμ_nn _]
  have hwk : ∀ (x : α) (r : {j : Fin q // j ≠ idx} → α),
      hybridWeight μ ν q k (e (x, r)) = μ x * remW r := by
    intro x r
    unfold hybridWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
    have h1 : (if idx.val < k then ν (e (x, r) idx) else μ (e (x, r) idx)) = μ x := by
      simp [idx, e, splitCoord]
    rw [h1, prod_erase_eq_subtype idx]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : e (x, r) j.val = r j := by simp [e, splitCoord, j.property]
    rw [hj]
  have hwk1 : ∀ (x : α) (r : {j : Fin q // j ≠ idx} → α),
      hybridWeight μ ν q (k + 1) (e (x, r)) = ν x * remW r := by
    intro x r
    unfold hybridWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
    have h1 : (if idx.val < k + 1 then ν (e (x, r) idx) else μ (e (x, r) idx)) = ν x := by
      simp [idx, e, splitCoord]
    rw [h1, prod_erase_eq_subtype idx]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : e (x, r) j.val = r j := by simp [e, splitCoord, j.property]
    have hne : j.val.val ≠ k := fun he => j.property (Fin.ext he)
    have hiff : j.val.val < k + 1 ↔ j.val.val < k := by omega
    simp only [hj, hiff]
  let G (x : α) : ℚ := ∑ r : {j : Fin q // j ≠ idx} → α, remW r * Ψ (e (x, r))
  have hG_nn : ∀ x, 0 ≤ G x := fun x =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hremW_nn r) (hΨ_nn _)
  have hG_mono : ∀ x y, Le x y → G x ≤ G y := by
    intro x y hxy
    refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hremW_nn r)
    apply hΨ_mono
    intro i
    by_cases hi : i = idx
    · subst hi
      simpa [e, splitCoord] using hxy
    · simp only [e, splitCoord, Equiv.coe_fn_symm_mk, dif_neg hi]
      exact hrefl _
  have hL : ∑ xs : Fin q → α, hybridWeight μ ν q k xs * Ψ xs = ∑ x : α, μ x * G x := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hwk x r, mul_assoc]
  have hR : ∑ xs : Fin q → α, hybridWeight μ ν q (k + 1) xs * Ψ xs = ∑ x : α, ν x * G x := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hwk1 x r, mul_assoc]
  rw [hL, hR]
  exact hdom G hG_nn hG_mono

/-- **General `q`-Donor Hybrid Replacement Theorem**:
    1-donor stochastic domination `μ ⪯ ν` lifts to `q` independent donors for any
    non-negative coordinatewise-monotone test function `Ψ : (Fin q → α) → ℚ`. -/
theorem hybrid_iid_dom {α : Type*} [Fintype α] [DecidableEq α]
    (Le : α → α → Prop) (hrefl : ∀ x, Le x x)
    (μ ν : α → ℚ) (hμ_nn : ∀ x, 0 ≤ μ x) (hν_nn : ∀ x, 0 ≤ ν x)
    (hdom : ∀ G : α → ℚ, (∀ x, 0 ≤ G x) → (∀ x y, Le x y → G x ≤ G y) →
      ∑ x : α, μ x * G x ≤ ∑ x : α, ν x * G x)
    (q : ℕ) (Ψ : (Fin q → α) → ℚ)
    (hΨ_nn : ∀ xs, 0 ≤ Ψ xs)
    (hΨ_mono : ∀ (xs ys : Fin q → α), (∀ i, Le (xs i) (ys i)) → Ψ xs ≤ Ψ ys) :
    ∑ xs : Fin q → α, (∏ i : Fin q, μ (xs i)) * Ψ xs ≤
    ∑ ys : Fin q → α, (∏ i : Fin q, ν (ys i)) * Ψ ys := by
  have hind : ∀ m ≤ q,
      ∑ xs : Fin q → α, hybridWeight μ ν q 0 xs * Ψ xs ≤
      ∑ xs : Fin q → α, hybridWeight μ ν q m xs * Ψ xs := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact (ih (Nat.le_of_succ_le hm)).trans
        (hybrid_step Le hrefl μ ν hμ_nn hν_nn hdom q m hm Ψ hΨ_nn hΨ_mono)
  have h0 : ∀ xs : Fin q → α, hybridWeight μ ν q 0 xs = ∏ i : Fin q, μ (xs i) := by
    intro xs; unfold hybridWeight; simp
  have hq : ∀ ys : Fin q → α, hybridWeight μ ν q q ys = ∏ i : Fin q, ν (ys i) := by
    intro ys
    unfold hybridWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.isLt]
  simpa only [h0, hq] using hind q le_rfl

/-! ### 2. General 1-Step Sandwich Coupling & Hazard Monotonicity Lemmas -/

/-- **General 1-Step Two-Sided Sandwich Coupling Lemma**:
    For any real target-hit hazards `z₁, z₂ ∈ [h_lo, h_hi]`, the real 1-step transition
    is bounded above by splitting certified mass `h_lo` to pure targets `(sON0, sC20, sC40)`
    and excess mass `h_hi - h_lo` to phantom-safe targets `(sONW, sC2W, sC4IN)`. -/
theorem sandwich_step_le {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {st_stay sON0 sC20 sC40 sONW sC2W sC4IN : S}
    (hON : SLe sON0 sONW) (hC2 : SLe sC20 sC2W) (hC4 : SLe sC40 sC4IN)
    (hs1 : SLe st_stay sONW) (hs2 : SLe st_stay sC2W) (hs3 : SLe st_stay sC4IN)
    {h_lo h_hi z₁ z₂ : ℚ}
    (h1 : h_lo ≤ z₁) (h2 : z₁ ≤ h_hi) (h3 : h_lo ≤ z₂) (h4 : z₂ ≤ h_hi) :
    (z₁ / 2) * G sON0 false false + (z₁ / 2) * G sC20 false false +
    (z₂ / 2) * G sC20 true false  + (z₂ / 2) * G sC40 false true +
    (1 - z₁ - z₂) * G st_stay false false ≤
    (h_lo / 2) * G sON0 false false + (h_lo / 2) * G sC20 false false +
    (h_lo / 2) * G sC20 true false  + (h_lo / 2) * G sC40 false true +
    ((h_hi - h_lo) / 2) * G sONW false false + ((h_hi - h_lo) / 2) * G sC2W false false +
    ((h_hi - h_lo) / 2) * G sC2W true false  + ((h_hi - h_lo) / 2) * G sC4IN false true +
    (1 - 2 * h_hi) * G st_stay false false := by
  have gON  : G sON0 false false ≤ G sONW false false := hG_mono _ _ _ _ _ _ hON id id
  have gC2a : G sC20 false false ≤ G sC2W false false := hG_mono _ _ _ _ _ _ hC2 id id
  have gC2b : G sC20 true false  ≤ G sC2W true false  := hG_mono _ _ _ _ _ _ hC2 id id
  have gC4  : G sC40 false true  ≤ G sC4IN false true := hG_mono _ _ _ _ _ _ hC4 id id
  have gs1  : G st_stay false false ≤ G sONW false false := hG_mono _ _ _ _ _ _ hs1 id id
  have gs2a : G st_stay false false ≤ G sC2W false false := hG_mono _ _ _ _ _ _ hs2 id id
  have gs2b : G st_stay false false ≤ G sC2W true false  := hG_mono _ _ _ _ _ _ hs2 (by simp) id
  have gs3  : G st_stay false false ≤ G sC4IN false true := hG_mono _ _ _ _ _ _ hs3 id (by simp)
  nlinarith

/-- **General 1-Step Hazard Monotonicity Lemma**:
    Widening a two-sided sandwich interval `[h_loA, h_hiA] ⊆ [h_loB, h_hiB]` and raising
    the stay state `stayA ⪯ stayB` monotonically increases the 1-step expectation. -/
theorem hazard_step_mono {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {stayA stayB sON0 sC20 sC40 sONW sC2W sC4IN : S}
    (hON : SLe sON0 sONW) (hC2 : SLe sC20 sC2W) (hC4 : SLe sC40 sC4IN)
    (hs1 : SLe stayA sONW) (hs2 : SLe stayA sC2W) (hs3 : SLe stayA sC4IN)
    (hstay : SLe stayA stayB)
    {h_loA h_hiA h_loB h_hiB : ℚ}
    (hlo : h_loB ≤ h_loA) (hhi : h_hiA ≤ h_hiB) (hcap : 2 * h_hiB ≤ 1) :
    (h_loA / 2) * G sON0 false false + (h_loA / 2) * G sC20 false false +
    (h_loA / 2) * G sC20 true false  + (h_loA / 2) * G sC40 false true +
    ((h_hiA - h_loA) / 2) * G sONW false false + ((h_hiA - h_loA) / 2) * G sC2W false false +
    ((h_hiA - h_loA) / 2) * G sC2W true false  + ((h_hiA - h_loA) / 2) * G sC4IN false true +
    (1 - 2 * h_hiA) * G stayA false false ≤
    (h_loB / 2) * G sON0 false false + (h_loB / 2) * G sC20 false false +
    (h_loB / 2) * G sC20 true false  + (h_loB / 2) * G sC40 false true +
    ((h_hiB - h_loB) / 2) * G sONW false false + ((h_hiB - h_loB) / 2) * G sC2W false false +
    ((h_hiB - h_loB) / 2) * G sC2W true false  + ((h_hiB - h_loB) / 2) * G sC4IN false true +
    (1 - 2 * h_hiB) * G stayB false false := by
  have gON  : G sON0 false false ≤ G sONW false false := hG_mono _ _ _ _ _ _ hON id id
  have gC2a : G sC20 false false ≤ G sC2W false false := hG_mono _ _ _ _ _ _ hC2 id id
  have gC2b : G sC20 true false  ≤ G sC2W true false  := hG_mono _ _ _ _ _ _ hC2 id id
  have gC4  : G sC40 false true  ≤ G sC4IN false true := hG_mono _ _ _ _ _ _ hC4 id id
  have gs1  : G stayA false false ≤ G sONW false false := hG_mono _ _ _ _ _ _ hs1 id id
  have gs2a : G stayA false false ≤ G sC2W false false := hG_mono _ _ _ _ _ _ hs2 id id
  have gs2b : G stayA false false ≤ G sC2W true false  := hG_mono _ _ _ _ _ _ hs2 (by simp) id
  have gs3  : G stayA false false ≤ G sC4IN false true := hG_mono _ _ _ _ _ _ hs3 id (by simp)
  have gAB  : G stayA false false ≤ G stayB false false := hG_mono _ _ _ _ _ _ hstay id id
  nlinarith

/-- Comparing a two-sided off-path sandwich step against a collapsed-second (`ON_P / MAX`) step. -/
theorem off_le_collapse_step {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {stayA stayB sON0 sC20 sC40 sONW sC2W sC4IN sONP sMAX : S}
    (hON0 : SLe sON0 sONP) (hC20 : SLe sC20 sMAX) (hC40 : SLe sC40 sMAX)
    (hONW : SLe sONW sONP) (hC2W : SLe sC2W sMAX) (hC4I : SLe sC4IN sMAX)
    (hsP : SLe stayA sONP) (hsM : SLe stayA sMAX) (hstay : SLe stayA stayB)
    {h_loA h_hiA h_hiB : ℚ}
    (h0 : 0 ≤ h_loA) (hle : h_loA ≤ h_hiA) (hhi : h_hiA ≤ h_hiB) (hcap : 2 * h_hiB ≤ 1) :
    (h_loA / 2) * G sON0 false false + (h_loA / 2) * G sC20 false false +
    (h_loA / 2) * G sC20 true false  + (h_loA / 2) * G sC40 false true +
    ((h_hiA - h_loA) / 2) * G sONW false false + ((h_hiA - h_loA) / 2) * G sC2W false false +
    ((h_hiA - h_loA) / 2) * G sC2W true false  + ((h_hiA - h_loA) / 2) * G sC4IN false true +
    (1 - 2 * h_hiA) * G stayA false false ≤
    (h_hiB / 2) * G sONP false false + (h_hiB / 2) * G sMAX false false +
    (h_hiB / 2) * G sMAX true false  + (h_hiB / 2) * G sMAX false true +
    (1 - 2 * h_hiB) * G stayB false false := by
  have gON0  : G sON0 false false ≤ G sONP false false := hG_mono _ _ _ _ _ _ hON0 id id
  have gC20a : G sC20 false false ≤ G sMAX false false := hG_mono _ _ _ _ _ _ hC20 id id
  have gC20b : G sC20 true false  ≤ G sMAX true false  := hG_mono _ _ _ _ _ _ hC20 id id
  have gC40  : G sC40 false true  ≤ G sMAX false true  := hG_mono _ _ _ _ _ _ hC40 id id
  have gONW  : G sONW false false ≤ G sONP false false := hG_mono _ _ _ _ _ _ hONW id id
  have gC2Wa : G sC2W false false ≤ G sMAX false false := hG_mono _ _ _ _ _ _ hC2W id id
  have gC2Wb : G sC2W true false  ≤ G sMAX true false  := hG_mono _ _ _ _ _ _ hC2W id id
  have gC4I  : G sC4IN false true ≤ G sMAX false true  := hG_mono _ _ _ _ _ _ hC4I id id
  have gsP   : G stayA false false ≤ G sONP false false := hG_mono _ _ _ _ _ _ hsP id id
  have gsMa  : G stayA false false ≤ G sMAX false false := hG_mono _ _ _ _ _ _ hsM id id
  have gsMb  : G stayA false false ≤ G sMAX true false  := hG_mono _ _ _ _ _ _ hsM (by simp) id
  have gsMc  : G stayA false false ≤ G sMAX false true  := hG_mono _ _ _ _ _ _ hsM id (by simp)
  have gAB   : G stayA false false ≤ G stayB false false := hG_mono _ _ _ _ _ _ hstay id id
  nlinarith

/-- Comparing two collapsed-second (`ON_P / MAX`) steps with `h_hiA ≤ h_hiB` and `stayA ⪯ stayB`. -/
theorem collapse_step_mono {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {stayA stayB sONP sMAX : S}
    (hsP : SLe stayA sONP) (hsM : SLe stayA sMAX) (hstay : SLe stayA stayB)
    {h_hiA h_hiB : ℚ} (hhi : h_hiA ≤ h_hiB) (hcap : 2 * h_hiB ≤ 1) :
    (h_hiA / 2) * G sONP false false + (h_hiA / 2) * G sMAX false false +
    (h_hiA / 2) * G sMAX true false  + (h_hiA / 2) * G sMAX false true +
    (1 - 2 * h_hiA) * G stayA false false ≤
    (h_hiB / 2) * G sONP false false + (h_hiB / 2) * G sMAX false false +
    (h_hiB / 2) * G sMAX true false  + (h_hiB / 2) * G sMAX false true +
    (1 - 2 * h_hiB) * G stayB false false := by
  have gsP  : G stayA false false ≤ G sONP false false := hG_mono _ _ _ _ _ _ hsP id id
  have gsMa : G stayA false false ≤ G sMAX false false := hG_mono _ _ _ _ _ _ hsM id id
  have gsMb : G stayA false false ≤ G sMAX true false  := hG_mono _ _ _ _ _ _ hsM (by simp) id
  have gsMc : G stayA false false ≤ G sMAX false true  := hG_mono _ _ _ _ _ _ hsM id (by simp)
  have gAB  : G stayA false false ≤ G stayB false false := hG_mono _ _ _ _ _ _ hstay id id
  nlinarith

/-- Comparing a two-sided off-path sandwich step (`h_hiA ≤ hW`) against the phantom-safe `ON_W` step. -/
theorem off_le_onW_step {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {stayA sON0 sC20 sC40 sONW sC2W sC4IN sONP : S}
    (hON0 : SLe sON0 sONW) (hC20 : SLe sC20 sC2W)
    (hC40 : SLe sC40 sONP) (hC4I : SLe sC4IN sONP)
    (hONWr : SLe sONW sONW) (hC2Wr : SLe sC2W sC2W)
    (hsW : SLe stayA sONW) (hsC : SLe stayA sC2W) (hsP : SLe stayA sONP)
    {h_loA h_hiA hW : ℚ}
    (h0 : 0 ≤ h_loA) (hle : h_loA ≤ h_hiA) (hhi : h_hiA ≤ hW) (hcap : 2 * hW ≤ 1) :
    (h_loA / 2) * G sON0 false false + (h_loA / 2) * G sC20 false false +
    (h_loA / 2) * G sC20 true false  + (h_loA / 2) * G sC40 false true +
    ((h_hiA - h_loA) / 2) * G sONW false false + ((h_hiA - h_loA) / 2) * G sC2W false false +
    ((h_hiA - h_loA) / 2) * G sC2W true false  + ((h_hiA - h_loA) / 2) * G sC4IN false true +
    (1 - 2 * h_hiA) * G stayA false false ≤
    (1 / 2 - hW / 2) * G sONW false true +
    (hW / 2) * G sONP false true +
    (1 / 2) * G sC2W true false := by
  have gON0  : G sON0 false false ≤ G sONW false true := hG_mono _ _ _ _ _ _ hON0 id (by simp)
  have gONW  : G sONW false false ≤ G sONW false true := hG_mono _ _ _ _ _ _ hONWr id (by simp)
  have gC20a : G sC20 false false ≤ G sC2W true false := hG_mono _ _ _ _ _ _ hC20 (by simp) id
  have gC20b : G sC20 true false  ≤ G sC2W true false := hG_mono _ _ _ _ _ _ hC20 id id
  have gC2Wa : G sC2W false false ≤ G sC2W true false := hG_mono _ _ _ _ _ _ hC2Wr (by simp) id
  have gC40  : G sC40 false true  ≤ G sONP false true := hG_mono _ _ _ _ _ _ hC40 id id
  have gC4I  : G sC4IN false true ≤ G sONP false true := hG_mono _ _ _ _ _ _ hC4I id id
  have gsW   : G stayA false false ≤ G sONW false true := hG_mono _ _ _ _ _ _ hsW id (by simp)
  have gsC   : G stayA false false ≤ G sC2W true false := hG_mono _ _ _ _ _ _ hsC (by simp) id
  have gsP   : G stayA false false ≤ G sONP false true := hG_mono _ _ _ _ _ _ hsP id (by simp)
  nlinarith

/-- **`MAX ≤ ON_P` 1-step coupling lemma**:
    For any `0 ≤ h ≤ 1 / 2` and `sMAX ⪯ sONP`, the collapsed `MAX` step is dominated by `ON_P`. -/
theorem max_le_onP_step {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {sMAX sONP : S} (hM : SLe sMAX sONP) (hMr : SLe sMAX sMAX) (hPr : SLe sONP sONP)
    {h : ℚ} (h0 : 0 ≤ h) (h1 : 2 * h ≤ 1) :
    (h / 2) * G sONP false false + (h / 2) * G sMAX false false +
    (h / 2) * G sMAX true false  + (h / 2) * G sMAX false true +
    (1 - 2 * h) * G sMAX false false ≤
    (1 / 2) * G sONP false true + (1 / 2) * G sMAX true false := by
  have gP  : G sONP false false ≤ G sONP false true := hG_mono _ _ _ _ _ _ hPr id (by simp)
  have gM1 : G sMAX false false ≤ G sMAX true false := hG_mono _ _ _ _ _ _ hMr (by simp) id
  have gM2 : G sMAX false false ≤ G sONP false true := hG_mono _ _ _ _ _ _ hM id (by simp)
  have gM3 : G sMAX false true  ≤ G sONP false true := hG_mono _ _ _ _ _ _ hM id id
  nlinarith

/-- `ON_0 ≤ ON_W` 1-step coupling lemma. -/
theorem on0_le_onW_step {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {sON0 sONW sONP sC20 sC2W : S}
    (h1 : SLe sON0 sONW) (h2 : SLe sON0 sONP) (h3 : SLe sC20 sC2W)
    {hW : ℚ} (h0 : 0 ≤ hW) (hcap : hW ≤ 1) :
    (1 / 2) * G sON0 false true + (1 / 2) * G sC20 true false ≤
    (1 / 2 - hW / 2) * G sONW false true +
    (hW / 2) * G sONP false true +
    (1 / 2) * G sC2W true false := by
  have g1 : G sON0 false true ≤ G sONW false true := hG_mono _ _ _ _ _ _ h1 id id
  have g2 : G sON0 false true ≤ G sONP false true := hG_mono _ _ _ _ _ _ h2 id id
  have g3 : G sC20 true false ≤ G sC2W true false := hG_mono _ _ _ _ _ _ h3 id id
  nlinarith

/-- `ON_W ≤ ON_P` 1-step coupling lemma. -/
theorem onW_le_onP_step {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {sONW sONP sC2W sMAX : S}
    (h1 : SLe sONW sONP) (h2 : SLe sC2W sMAX)
    {hW : ℚ} (hcap : hW ≤ 1) :
    (1 / 2 - hW / 2) * G sONW false true +
    (hW / 2) * G sONP false true +
    (1 / 2) * G sC2W true false ≤
    (1 / 2) * G sONP false true + (1 / 2) * G sMAX true false := by
  have g1 : G sONW false true ≤ G sONP false true := hG_mono _ _ _ _ _ _ h1 id id
  have g2 : G sC2W true false ≤ G sMAX true false := hG_mono _ _ _ _ _ _ h2 id id
  nlinarith

/-- `ADJ1 ≤ ON_P` 1-step coupling lemma. -/
theorem adj1_le_onP_step {S : Type*} (SLe : S → S → Prop)
    (G : S → Bool → Bool → ℚ)
    (hG_mono : ∀ s1 s2 mc1 mc2 mw1 mw2,
      SLe s1 s2 → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G s1 mc1 mw1 ≤ G s2 mc2 mw2)
    {sON0 sC20 sC40 sONP sMAX : S}
    (h1 : SLe sON0 sONP) (h2 : SLe sC40 sONP) (h3 : SLe sC20 sMAX) :
    (1 / 4) * G sON0 false false + (1 / 4) * G sC20 true false +
    (1 / 4) * G sC40 false true  + (1 / 4) * G sC20 false false ≤
    (1 / 2) * G sONP false true + (1 / 2) * G sMAX true false := by
  have g1 : G sON0 false false ≤ G sONP false true := hG_mono _ _ _ _ _ _ h1 id (by simp)
  have g2 : G sC40 false true  ≤ G sONP false true := hG_mono _ _ _ _ _ _ h2 id id
  have g3 : G sC20 true false  ≤ G sMAX true false := hG_mono _ _ _ _ _ _ h3 id id
  have g4 : G sC20 false false ≤ G sMAX true false := hG_mono _ _ _ _ _ _ h3 (by simp) id
  nlinarith

/-! ### 3. The 17-State Abstract 1-Donor Renewal Chain (`RState`, `StepState`) -/

/-- Exact 17 block-boundary renewal states of the Tapered Ring model. -/
inductive RState where
  | ON_0 | FAR | S1_a | S1_b | ON_W | S1_W | W1_a | W1_b
  | W1_W | W2L | W2 | C4_1 | C4_2 | MAX | ON_P | ADJ1 | C4_1W
  deriving DecidableEq, Repr

/-- Exact 22 intra-block states (17 block-boundary states + 5 intra-block states). -/
inductive StepState where
  | ofR (s : RState)
  | C2_0a | C2_0b | C2_W | C4_0 | C4_IN
  deriving DecidableEq, Repr

/-- Exact finite enumeration of `RState`. -/
def RState.toFin : RState → Fin 17
  | .ON_0  => ⟨0, by decide⟩
  | .FAR   => ⟨1, by decide⟩
  | .S1_a  => ⟨2, by decide⟩
  | .S1_b  => ⟨3, by decide⟩
  | .ON_W  => ⟨4, by decide⟩
  | .S1_W  => ⟨5, by decide⟩
  | .W1_a  => ⟨6, by decide⟩
  | .W1_b  => ⟨7, by decide⟩
  | .W1_W  => ⟨8, by decide⟩
  | .W2L   => ⟨9, by decide⟩
  | .W2    => ⟨10, by decide⟩
  | .C4_1  => ⟨11, by decide⟩
  | .C4_2  => ⟨12, by decide⟩
  | .MAX   => ⟨13, by decide⟩
  | .ON_P  => ⟨14, by decide⟩
  | .ADJ1  => ⟨15, by decide⟩
  | .C4_1W => ⟨16, by decide⟩

def RState.ofFin : Fin 17 → RState
  | ⟨0, _⟩  => .ON_0
  | ⟨1, _⟩  => .FAR
  | ⟨2, _⟩  => .S1_a
  | ⟨3, _⟩  => .S1_b
  | ⟨4, _⟩  => .ON_W
  | ⟨5, _⟩  => .S1_W
  | ⟨6, _⟩  => .W1_a
  | ⟨7, _⟩  => .W1_b
  | ⟨8, _⟩  => .W1_W
  | ⟨9, _⟩  => .W2L
  | ⟨10, _⟩ => .W2
  | ⟨11, _⟩ => .C4_1
  | ⟨12, _⟩ => .C4_2
  | ⟨13, _⟩ => .MAX
  | ⟨14, _⟩ => .ON_P
  | ⟨15, _⟩ => .ADJ1
  | ⟨_, _⟩  => .C4_1W

def RState.equivFin : RState ≃ Fin 17 where
  toFun := RState.toFin
  invFun := RState.ofFin
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype RState := Fintype.ofEquiv (Fin 17) RState.equivFin.symm

def StepState.toFin : StepState → Fin 22
  | .ofR r => ⟨(RState.toFin r).val, by have := (RState.toFin r).isLt; omega⟩
  | .C2_0a => ⟨17, by decide⟩
  | .C2_0b => ⟨18, by decide⟩
  | .C2_W  => ⟨19, by decide⟩
  | .C4_0  => ⟨20, by decide⟩
  | .C4_IN => ⟨21, by decide⟩

def StepState.ofFin (i : Fin 22) : StepState :=
  if h : i.val < 17 then .ofR (RState.ofFin ⟨i.val, h⟩)
  else match i.val with
    | 17 => .C2_0a
    | 18 => .C2_0b
    | 19 => .C2_W
    | 20 => .C4_0
    | _  => .C4_IN

def StepState.equivFin : StepState ≃ Fin 22 where
  toFun := StepState.toFin
  invFun := StepState.ofFin
  left_inv s := by
    cases s with
    | ofR r => cases r <;> rfl
    | C2_0a | C2_0b | C2_W | C4_0 | C4_IN => rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype StepState := Fintype.ofEquiv (Fin 22) StepState.equivFin.symm

/-- Exact end-of-block state transition `endState : StepState → RState`. -/
def endState : StepState → RState
  | .ofR .ON_0  => .ON_0
  | .ofR .FAR   => .FAR
  | .C2_0a      => .S1_a
  | .C2_0b      => .S1_b
  | .ofR .S1_a  => .W1_a
  | .ofR .S1_b  => .W1_b
  | .ofR .ON_W  => .ON_W
  | .C2_W       => .S1_W
  | .ofR .S1_W  => .W1_W
  | .ofR .W1_a  => .W2L
  | .ofR .W1_b  => .W2
  | .ofR .W1_W  => .W2
  | .ofR .W2L   => .FAR
  | .ofR .W2    => .FAR
  | .C4_0       => .C4_1
  | .C4_IN      => .C4_1W
  | .ofR .C4_1  => .C4_2
  | .ofR .C4_1W => .C4_2
  | .ofR .C4_2  => .W2
  | .ofR .MAX   => .MAX
  | .ofR .ON_P  => .ON_P
  | .ofR .ADJ1  => .ADJ1

/-- On-path predicate at terminal layer 49 (`{ON_0, ON_W, ON_P}`). -/
def isOn : StepState → Bool
  | .ofR .ON_0 => true
  | .ofR .ON_W => true
  | .ofR .ON_P => true
  | _          => false

/-! ### 4. Exact Rational Hazard Constants and Per-Step Schedules -/

def hLoFAR : ℚ := 427246 / 10 ^ 9
def hFAR   : ℚ := 468289 / 10 ^ 9
def hW2    : ℚ := 492611 / 10 ^ 9
def hW10   : ℚ := 980393 / 10 ^ 9
def hMAX   : ℚ := 1953125 / 10 ^ 9
def pwLo12 : ℚ := 244140 / 10 ^ 9
def pwLo13 : ℚ := 366210 / 10 ^ 9
def pwLo14 : ℚ := 427246 / 10 ^ 9

theorem hLoFAR_eq_champ : hLoFAR = rate champHazardParams.hLoFAR := by
  norm_num [hLoFAR, rate, champHazardParams, GateC.Renewal.Q.mkQ]
theorem hFAR_eq_champ : hFAR = rate champHazardParams.hFAR := by
  norm_num [hFAR, rate, champHazardParams, GateC.Renewal.Q.mkQ]
theorem hW2_eq_champ : hW2 = rate champHazardParams.hW2_4 := by
  norm_num [hW2, rate, champHazardParams, GateC.Renewal.Q.mkQ]
theorem hW10_eq_champ : hW10 = rate champHazardParams.hW10 := by
  norm_num [hW10, rate, champHazardParams, GateC.Renewal.Q.mkQ]
theorem hMAX_eq_champ : hMAX = rate champHazardParams.hMAX := by
  norm_num [hMAX, rate, champHazardParams, GateC.Renewal.Q.mkQ]
theorem pwLo12_le_dyadic : pwLo12 ≤ 1 / 4096 := by norm_num [pwLo12]
theorem pwLo13_le_dyadic : pwLo13 ≤ 3 / 8192 := by norm_num [pwLo13]
theorem pwLo14_le_dyadic : pwLo14 ≤ 7 / 16384 := by norm_num [pwLo14]

def w1aLo : Fin 5 → ℚ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => pwLo12 | ⟨4, _⟩ => pwLo13

def w1aHi : Fin 5 → ℚ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => hW10 | ⟨2, _⟩ => hW2 | ⟨3, _⟩ => hW2 | ⟨4, _⟩ => hW2

def w1bLo : Fin 5 → ℚ := fun _ => 0

def w1bHi : Fin 5 → ℚ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => hW10 | ⟨3, _⟩ => hW10 | ⟨4, _⟩ => hW10

def w2lLo : Fin 5 → ℚ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => pwLo12 | ⟨2, _⟩ => pwLo13 | ⟨3, _⟩ => pwLo14 | ⟨4, _⟩ => hLoFAR

def w2lHi : Fin 5 → ℚ
  | ⟨0, _⟩ => hW2 | ⟨1, _⟩ => hW2 | ⟨2, _⟩ => hW2 | ⟨3, _⟩ => hW2 | ⟨4, _⟩ => hFAR

def w2Lo : Fin 5 → ℚ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => pwLo12 | ⟨3, _⟩ => pwLo13 | ⟨4, _⟩ => pwLo14

def w2Hi : Fin 5 → ℚ
  | ⟨0, _⟩ => hW10 | ⟨1, _⟩ => hW2 | ⟨2, _⟩ => hW2 | ⟨3, _⟩ => hW2 | ⟨4, _⟩ => hW2

private theorem hW10_nonneg : (0 : ℚ) ≤ hW10 := by norm_num [hW10]
private theorem hW10_le_one : hW10 ≤ 1 := by norm_num [hW10]
private theorem two_hW10_le_one : 2 * hW10 ≤ 1 := by norm_num [hW10]
private theorem hW10_le_hMAX : hW10 ≤ hMAX := by norm_num [hW10, hMAX]
private theorem hMAX_nonneg : (0 : ℚ) ≤ hMAX := by norm_num [hMAX]
private theorem two_hMAX_le_one : 2 * hMAX ≤ 1 := by norm_num [hMAX]
private theorem hLoFAR_nonneg : (0 : ℚ) ≤ hLoFAR := by norm_num [hLoFAR]
private theorem hLoFAR_le_hFAR : hLoFAR ≤ hFAR := by norm_num [hLoFAR, hFAR]
private theorem two_hFAR_le_one : 2 * hFAR ≤ 1 := by norm_num [hFAR]

private theorem w2l_bounds (u : Fin 5) :
    0 ≤ w2lLo u ∧ w2lLo u ≤ hLoFAR ∧ hFAR ≤ w2lHi u ∧ w2lLo u ≤ w2lHi u ∧ 2 * w2lHi u ≤ 1 := by
  fin_cases u <;> norm_num [w2lLo, w2lHi, hLoFAR, hFAR, hW2, pwLo12, pwLo13, pwLo14]

private theorem w2_bounds (u : Fin 5) :
    0 ≤ w2Lo u ∧ w2Lo u ≤ w2lLo u ∧ w2lHi u ≤ w2Hi u ∧ w2Lo u ≤ w2Hi u ∧
    w2Hi u ≤ hW10 ∧ 2 * w2Hi u ≤ 1 := by
  fin_cases u <;> norm_num [w2Lo, w2Hi, w2lLo, w2lHi, hLoFAR, hFAR, hW2, hW10, pwLo12, pwLo13, pwLo14]

private theorem w1a_bounds (u : Fin 5) :
    0 ≤ w1aLo u ∧ w1aLo u ≤ w1aHi u ∧ w1aHi u ≤ hW10 ∧ 2 * w1aHi u ≤ 1 := by
  fin_cases u <;> norm_num [w1aLo, w1aHi, hW2, hW10, pwLo12, pwLo13]

private theorem w1b_bounds (u : Fin 5) :
    0 ≤ w1bLo u ∧ w1bLo u ≤ w1bHi u ∧ w1bHi u ≤ hW10 ∧ 2 * w1bHi u ≤ 1 := by
  fin_cases u <;> norm_num [w1bLo, w1bHi, hW10]

/-! ### 5. Single-Step Transition Evaluator `stepEval` -/

/-- Intra-block `C2_0` bucket: `C2_0a` at `u = 0`, `C2_0b` at `u > 0`. -/
def bktOf (u : Fin 5) : StepState :=
  if u.val = 0 then .C2_0a else .C2_0b

/-- Two-sided off-path sandwich step with certified lower hazard `hl` and upper hazard `hh`. -/
def sandwichEval (u : Fin 5) (hl hh : ℚ) (stay : StepState)
    (G : StepState → Bool → Bool → ℚ) : ℚ :=
  let c20 := bktOf u
  (hl / 2) * G (.ofR .ON_0) false false +
  (hl / 2) * G c20 false false +
  (hl / 2) * G c20 true false +
  (hl / 2) * G .C4_0 false true +
  ((hh - hl) / 2) * G (.ofR .ON_W) false false +
  ((hh - hl) / 2) * G .C2_W false false +
  ((hh - hl) / 2) * G .C2_W true false +
  ((hh - hl) / 2) * G .C4_IN false true +
  (1 - 2 * hh) * G stay false false

/-- Collapsed second-hit off-path step with upper hazard `hh`. -/
def collapseEval (hh : ℚ) (stay : StepState)
    (G : StepState → Bool → Bool → ℚ) : ℚ :=
  (hh / 2) * G (.ofR .ON_P) false false +
  (hh / 2) * G (.ofR .MAX) false false +
  (hh / 2) * G (.ofR .MAX) true false +
  (hh / 2) * G (.ofR .MAX) false true +
  (1 - 2 * hh) * G stay false false

/-- Exact 1-step transition expectation for any `StepState` at intra-block position `u : Fin 5`. -/
def stepEval (u : Fin 5) (st : StepState) (G : StepState → Bool → Bool → ℚ) : ℚ :=
  match st with
  | .ofR .ON_0  => (1 / 2) * G (.ofR .ON_0) false true + (1 / 2) * G (bktOf u) true false
  | .ofR .ON_W  =>
      (1 / 2 - hW10 / 2) * G (.ofR .ON_W) false true +
      (hW10 / 2) * G (.ofR .ON_P) false true +
      (1 / 2) * G .C2_W true false
  | .ofR .ON_P  => (1 / 2) * G (.ofR .ON_P) false true + (1 / 2) * G (.ofR .MAX) true false
  | .ofR .ADJ1  =>
      (1 / 4) * G (.ofR .ON_0) false false +
      (1 / 4) * G .C2_0a true false +
      (1 / 4) * G .C4_0 false true +
      (1 / 4) * G .C2_0a false false
  | .C2_0a | .C2_0b | .ofR .S1_a | .ofR .S1_b | .C4_0 | .ofR .C4_1 =>
      G st false false
  | .ofR .FAR   => sandwichEval u hLoFAR hFAR (.ofR .FAR) G
  | .ofR .W2L   => sandwichEval u (w2lLo u) (w2lHi u) (.ofR .W2L) G
  | .ofR .W2    => sandwichEval u (w2Lo u) (w2Hi u) (.ofR .W2) G
  | .ofR .W1_a  => sandwichEval u (w1aLo u) (w1aHi u) (.ofR .W1_a) G
  | .ofR .W1_b  => sandwichEval u (w1bLo u) (w1bHi u) (.ofR .W1_b) G
  | .ofR .W1_W  => sandwichEval u 0 hW10 (.ofR .W1_W) G
  | .ofR .S1_W  => sandwichEval u 0 hW10 (.ofR .S1_W) G
  | .C2_W       => collapseEval hW10 .C2_W G
  | .C4_IN      => collapseEval hW10 .C4_IN G
  | .ofR .C4_1W => collapseEval hW10 (.ofR .C4_1W) G
  | .ofR .C4_2  => collapseEval hMAX (.ofR .C4_2) G
  | .ofR .MAX   => collapseEval hMAX (.ofR .MAX) G

private theorem sandwichEval_zero (u : Fin 5) (stay : StepState)
    (G : StepState → Bool → Bool → ℚ) :
    sandwichEval u 0 0 stay G = G stay false false := by
  unfold sandwichEval
  ring

private theorem sandwichEval_const_one (u : Fin 5) (hl hh : ℚ) (stay : StepState) :
    sandwichEval u hl hh stay (fun _ _ _ => 1) = 1 := by
  unfold sandwichEval
  ring

private theorem collapseEval_const_one (hh : ℚ) (stay : StepState) :
    collapseEval hh stay (fun _ _ _ => 1) = 1 := by
  unfold collapseEval
  ring

theorem stepEval_const_one (u : Fin 5) (st : StepState) :
    stepEval u st (fun _ _ _ => 1) = 1 := by
  cases st with
  | ofR r =>
    cases r <;> simp [stepEval, sandwichEval_const_one, collapseEval_const_one] <;> ring
  | C2_0a | C2_0b | C4_0 => simp [stepEval]
  | C2_W | C4_IN => simp [stepEval, collapseEval_const_one]

private theorem sandwichEval_mono_fun (u : Fin 5) {hl hh : ℚ}
    (h0 : 0 ≤ hl) (hle : hl ≤ hh) (hcap : 2 * hh ≤ 1) (stay : StepState)
    {G1 G2 : StepState → Bool → Bool → ℚ} (hG : ∀ s mc mw, G1 s mc mw ≤ G2 s mc mw) :
    sandwichEval u hl hh stay G1 ≤ sandwichEval u hl hh stay G2 := by
  unfold sandwichEval
  have h1 := hG (.ofR .ON_0) false false
  have h2 := hG (bktOf u) false false
  have h3 := hG (bktOf u) true false
  have h4 := hG .C4_0 false true
  have h5 := hG (.ofR .ON_W) false false
  have h6 := hG .C2_W false false
  have h7 := hG .C2_W true false
  have h8 := hG .C4_IN false true
  have h9 := hG stay false false
  nlinarith

private theorem collapseEval_mono_fun {hh : ℚ} (h0 : 0 ≤ hh) (hcap : 2 * hh ≤ 1)
    (stay : StepState) {G1 G2 : StepState → Bool → Bool → ℚ}
    (hG : ∀ s mc mw, G1 s mc mw ≤ G2 s mc mw) :
    collapseEval hh stay G1 ≤ collapseEval hh stay G2 := by
  unfold collapseEval
  have h1 := hG (.ofR .ON_P) false false
  have h2 := hG (.ofR .MAX) false false
  have h3 := hG (.ofR .MAX) true false
  have h4 := hG (.ofR .MAX) false true
  have h5 := hG stay false false
  nlinarith

theorem stepEval_mono_fun (u : Fin 5) (st : StepState)
    {G1 G2 : StepState → Bool → Bool → ℚ} (hG : ∀ s mc mw, G1 s mc mw ≤ G2 s mc mw) :
    stepEval u st G1 ≤ stepEval u st G2 := by
  cases st with
  | ofR r =>
    cases r with
    | ON_0 =>
      simp only [stepEval]
      have := hG (.ofR .ON_0) false true
      have := hG (bktOf u) true false
      linarith
    | ON_W =>
      simp only [stepEval]
      have := hW10_nonneg
      have := hW10_le_one
      have := hG (.ofR .ON_W) false true
      have := hG (.ofR .ON_P) false true
      have := hG .C2_W true false
      nlinarith
    | ON_P =>
      simp only [stepEval]
      have := hG (.ofR .ON_P) false true
      have := hG (.ofR .MAX) true false
      linarith
    | ADJ1 =>
      simp only [stepEval]
      have := hG (.ofR .ON_0) false false
      have := hG .C2_0a true false
      have := hG .C4_0 false true
      have := hG .C2_0a false false
      linarith
    | S1_a | S1_b | C4_1 => exact hG _ false false
    | FAR => exact sandwichEval_mono_fun u hLoFAR_nonneg hLoFAR_le_hFAR two_hFAR_le_one _ hG
    | W2L =>
      obtain ⟨h0, _, _, hle, hcap⟩ := w2l_bounds u
      exact sandwichEval_mono_fun u h0 hle hcap _ hG
    | W2 =>
      obtain ⟨h0, _, _, hle, _, hcap⟩ := w2_bounds u
      exact sandwichEval_mono_fun u h0 hle hcap _ hG
    | W1_a =>
      obtain ⟨h0, hle, _, hcap⟩ := w1a_bounds u
      exact sandwichEval_mono_fun u h0 hle hcap _ hG
    | W1_b =>
      obtain ⟨h0, hle, _, hcap⟩ := w1b_bounds u
      exact sandwichEval_mono_fun u h0 hle hcap _ hG
    | W1_W | S1_W => exact sandwichEval_mono_fun u le_rfl hW10_nonneg two_hW10_le_one _ hG
    | C4_1W => exact collapseEval_mono_fun hW10_nonneg two_hW10_le_one _ hG
    | C4_2 | MAX => exact collapseEval_mono_fun hMAX_nonneg two_hMAX_le_one _ hG
  | C2_0a | C2_0b | C4_0 => exact hG _ false false
  | C2_W | C4_IN => exact collapseEval_mono_fun hW10_nonneg two_hW10_le_one _ hG

theorem stepEval_nonneg (u : Fin 5) (st : StepState)
    {G : StepState → Bool → Bool → ℚ} (hG : ∀ s mc mw, 0 ≤ G s mc mw) :
    0 ≤ stepEval u st G := by
  have h0 : stepEval u st (fun _ _ _ => 0) = 0 := by
    cases st with
    | ofR r => cases r <;> simp [stepEval, sandwichEval, collapseEval]
    | C2_0a | C2_0b | C2_W | C4_0 | C4_IN => simp [stepEval, collapseEval]
  rw [← h0]
  exact stepEval_mono_fun u st hG

/-! ### 6. Monotone Poset `StepLe` / `RStateLe` and 1-Step Monotonicity -/

/-- Exact cover edges of the 22-state renewal domination poset. -/
inductive StepCov : StepState → StepState → Prop where
  | far_w2l  : StepCov (.ofR .FAR)   (.ofR .W2L)
  | w2l_w2   : StepCov (.ofR .W2L)   (.ofR .W2)
  | w2_w1W   : StepCov (.ofR .W2)    (.ofR .W1_W)
  | w1a_w1W  : StepCov (.ofR .W1_a)  (.ofR .W1_W)
  | w1b_w1W  : StepCov (.ofR .W1_b)  (.ofR .W1_W)
  | w1W_s1W  : StepCov (.ofR .W1_W)  (.ofR .S1_W)
  | s1a_s1W  : StepCov (.ofR .S1_a)  (.ofR .S1_W)
  | s1b_s1W  : StepCov (.ofR .S1_b)  (.ofR .S1_W)
  | s1W_c2W  : StepCov (.ofR .S1_W)  .C2_W
  | c20a_c2W : StepCov .C2_0a        .C2_W
  | c20b_c2W : StepCov .C2_0b        .C2_W
  | c2W_c4IN : StepCov .C2_W         .C4_IN
  | s1W_c41W : StepCov (.ofR .S1_W)  (.ofR .C4_1W)
  | w1W_c42  : StepCov (.ofR .W1_W)  (.ofR .C4_2)
  | c40_c4IN : StepCov .C4_0         .C4_IN
  | c41_c41W : StepCov (.ofR .C4_1)  (.ofR .C4_1W)
  | c4IN_max : StepCov .C4_IN        (.ofR .MAX)
  | c41W_max : StepCov (.ofR .C4_1W) (.ofR .MAX)
  | c42_max  : StepCov (.ofR .C4_2)  (.ofR .MAX)
  | max_onP  : StepCov (.ofR .MAX)   (.ofR .ON_P)
  | on0_onW  : StepCov (.ofR .ON_0)  (.ofR .ON_W)
  | onW_onP  : StepCov (.ofR .ON_W)  (.ofR .ON_P)
  | adj1_onP : StepCov (.ofR .ADJ1)  (.ofR .ON_P)
  | s1W_onW  : StepCov (.ofR .S1_W)  (.ofR .ON_W)
  | c20a_onW : StepCov .C2_0a        (.ofR .ON_W)
  | c20b_onW : StepCov .C2_0b        (.ofR .ON_W)

/-- Reflexive-transitive monotone partial order on all 22 `StepState`s. -/
def StepLe : StepState → StepState → Prop :=
  Relation.ReflTransGen StepCov

/-- Induced monotone partial order on the 17 block-boundary `RState`s. -/
def RStateLe (s1 s2 : RState) : Prop :=
  StepLe (.ofR s1) (.ofR s2)

theorem stepLe_refl (s : StepState) : StepLe s s := Relation.ReflTransGen.refl
theorem stepLe_trans {a b c : StepState} (h1 : StepLe a b) (h2 : StepLe b c) : StepLe a c :=
  Relation.ReflTransGen.trans h1 h2
theorem rstateLe_refl (s : RState) : RStateLe s s := Relation.ReflTransGen.refl
theorem rstateLe_trans {a b c : RState} (h1 : RStateLe a b) (h2 : RStateLe b c) : RStateLe a c :=
  Relation.ReflTransGen.trans h1 h2

/-! #### Named Poset Edges Used by `proj` and Coupling Lemmas -/

theorem rstateLe_far_w2l  : RStateLe .FAR .W2L   := .single .far_w2l
theorem rstateLe_w2l_w2   : RStateLe .W2L .W2    := .single .w2l_w2
theorem rstateLe_w2_w1W   : RStateLe .W2 .W1_W   := .single .w2_w1W
theorem rstateLe_w1a_w1W  : RStateLe .W1_a .W1_W := .single .w1a_w1W
theorem rstateLe_w1b_w1W  : RStateLe .W1_b .W1_W := .single .w1b_w1W
theorem rstateLe_w1W_s1W  : RStateLe .W1_W .S1_W := .single .w1W_s1W
theorem rstateLe_s1a_s1W  : RStateLe .S1_a .S1_W := .single .s1a_s1W
theorem rstateLe_s1b_s1W  : RStateLe .S1_b .S1_W := .single .s1b_s1W
theorem stepLe_s1W_c2W    : StepLe (.ofR .S1_W) .C2_W := .single .s1W_c2W
theorem stepLe_c20a_c2W   : StepLe .C2_0a .C2_W  := .single .c20a_c2W
theorem stepLe_c20b_c2W   : StepLe .C2_0b .C2_W  := .single .c20b_c2W
theorem stepLe_c2W_c4IN   : StepLe .C2_W .C4_IN  := .single .c2W_c4IN
theorem rstateLe_s1W_c41W : RStateLe .S1_W .C4_1W := .single .s1W_c41W
theorem rstateLe_w1W_c42  : RStateLe .W1_W .C4_2  := .single .w1W_c42
theorem stepLe_c40_c4IN   : StepLe .C4_0 .C4_IN  := .single .c40_c4IN
theorem rstateLe_c41_c41W : RStateLe .C4_1 .C4_1W := .single .c41_c41W
theorem stepLe_c4IN_max   : StepLe .C4_IN (.ofR .MAX) := .single .c4IN_max
theorem rstateLe_c41W_max : RStateLe .C4_1W .MAX := .single .c41W_max
theorem rstateLe_c42_max  : RStateLe .C4_2 .MAX  := .single .c42_max
theorem rstateLe_max_onP  : RStateLe .MAX .ON_P  := .single .max_onP
theorem rstateLe_on0_onW  : RStateLe .ON_0 .ON_W := .single .on0_onW
theorem rstateLe_onW_onP  : RStateLe .ON_W .ON_P := .single .onW_onP
theorem rstateLe_adj1_onP : RStateLe .ADJ1 .ON_P := .single .adj1_onP
theorem rstateLe_s1W_onW  : RStateLe .S1_W .ON_W := .single .s1W_onW
theorem stepLe_c20a_onW   : StepLe .C2_0a (.ofR .ON_W) := .single .c20a_onW
theorem stepLe_c20b_onW   : StepLe .C2_0b (.ofR .ON_W) := .single .c20b_onW

theorem rstateLe_on0_onP  : RStateLe .ON_0 .ON_P := rstateLe_trans rstateLe_on0_onW rstateLe_onW_onP
theorem stepLe_c2W_max    : StepLe .C2_W (.ofR .MAX) := stepLe_trans stepLe_c2W_c4IN stepLe_c4IN_max
theorem stepLe_c40_max    : StepLe .C4_0 (.ofR .MAX) := stepLe_trans stepLe_c40_c4IN stepLe_c4IN_max
theorem stepLe_c40_onP    : StepLe .C4_0 (.ofR .ON_P) := stepLe_trans stepLe_c40_max rstateLe_max_onP
theorem stepLe_c4IN_onP   : StepLe .C4_IN (.ofR .ON_P) := stepLe_trans stepLe_c4IN_max rstateLe_max_onP
theorem stepLe_c20a_max   : StepLe .C2_0a (.ofR .MAX) := stepLe_trans stepLe_c20a_c2W stepLe_c2W_max
theorem stepLe_c20b_max   : StepLe .C2_0b (.ofR .MAX) := stepLe_trans stepLe_c20b_c2W stepLe_c2W_max
theorem stepLe_c20a_onP   : StepLe .C2_0a (.ofR .ON_P) := stepLe_trans stepLe_c20a_max rstateLe_max_onP
theorem stepLe_c20b_onP   : StepLe .C2_0b (.ofR .ON_P) := stepLe_trans stepLe_c20b_max rstateLe_max_onP
theorem rstateLe_s1W_max  : RStateLe .S1_W .MAX := stepLe_trans stepLe_s1W_c2W stepLe_c2W_max
theorem rstateLe_s1W_onP  : RStateLe .S1_W .ON_P := rstateLe_trans rstateLe_s1W_max rstateLe_max_onP
theorem rstateLe_w1W_onW  : RStateLe .W1_W .ON_W := rstateLe_trans rstateLe_w1W_s1W rstateLe_s1W_onW
theorem rstateLe_w1W_max  : RStateLe .W1_W .MAX  := rstateLe_trans rstateLe_w1W_s1W rstateLe_s1W_max
theorem rstateLe_w1W_onP  : RStateLe .W1_W .ON_P := rstateLe_trans rstateLe_w1W_max rstateLe_max_onP
theorem rstateLe_w2_max   : RStateLe .W2 .MAX    := rstateLe_trans rstateLe_w2_w1W rstateLe_w1W_max
theorem rstateLe_c41_max  : RStateLe .C4_1 .MAX  := rstateLe_trans rstateLe_c41_c41W rstateLe_c41W_max
theorem rstateLe_c41_onP  : RStateLe .C4_1 .ON_P := rstateLe_trans rstateLe_c41_max rstateLe_max_onP
theorem rstateLe_c41W_onP : RStateLe .C4_1W .ON_P := rstateLe_trans rstateLe_c41W_max rstateLe_max_onP
theorem rstateLe_c42_onP  : RStateLe .C4_2 .ON_P := rstateLe_trans rstateLe_c42_max rstateLe_max_onP

theorem stepLe_bktOf_c2W (u : Fin 5) : StepLe (bktOf u) .C2_W := by
  unfold bktOf; split
  · exact stepLe_c20a_c2W
  · exact stepLe_c20b_c2W

theorem stepLe_bktOf_onW (u : Fin 5) : StepLe (bktOf u) (.ofR .ON_W) := by
  unfold bktOf; split
  · exact stepLe_c20a_onW
  · exact stepLe_c20b_onW

theorem stepLe_bktOf_max (u : Fin 5) : StepLe (bktOf u) (.ofR .MAX) :=
  stepLe_trans (stepLe_bktOf_c2W u) stepLe_c2W_max

theorem stepLe_to_onW_of_le_s1W {s : StepState} (h : StepLe s (.ofR .S1_W)) :
    StepLe s (.ofR .ON_W) :=
  stepLe_trans h rstateLe_s1W_onW

theorem stepLe_to_c2W_of_le_s1W {s : StepState} (h : StepLe s (.ofR .S1_W)) :
    StepLe s .C2_W :=
  stepLe_trans h stepLe_s1W_c2W

theorem stepLe_to_c4IN_of_le_s1W {s : StepState} (h : StepLe s (.ofR .S1_W)) :
    StepLe s .C4_IN :=
  stepLe_trans (stepLe_to_c2W_of_le_s1W h) stepLe_c2W_c4IN

/-- End-of-block transitions preserve `StepLe`. -/
theorem endState_cov {s1 s2 : StepState} (h : StepCov s1 s2) :
    RStateLe (endState s1) (endState s2) := by
  cases h with
  | far_w2l  => exact rstateLe_refl .FAR
  | w2l_w2   => exact rstateLe_refl .FAR
  | w2_w1W   => exact rstateLe_trans rstateLe_far_w2l rstateLe_w2l_w2
  | w1a_w1W  => exact rstateLe_w2l_w2
  | w1b_w1W  => exact rstateLe_refl .W2
  | w1W_s1W  => exact rstateLe_w2_w1W
  | s1a_s1W  => exact rstateLe_w1a_w1W
  | s1b_s1W  => exact rstateLe_w1b_w1W
  | s1W_c2W  => exact rstateLe_w1W_s1W
  | c20a_c2W => exact rstateLe_s1a_s1W
  | c20b_c2W => exact rstateLe_s1b_s1W
  | c2W_c4IN => exact rstateLe_s1W_c41W
  | s1W_c41W => exact rstateLe_w1W_c42
  | w1W_c42  => exact rstateLe_refl .W2
  | c40_c4IN => exact rstateLe_c41_c41W
  | c41_c41W => exact rstateLe_refl .C4_2
  | c4IN_max => exact rstateLe_c41W_max
  | c41W_max => exact rstateLe_c42_max
  | c42_max  => exact rstateLe_w2_max
  | max_onP  => exact rstateLe_max_onP
  | on0_onW  => exact rstateLe_on0_onW
  | onW_onP  => exact rstateLe_onW_onP
  | adj1_onP => exact rstateLe_adj1_onP
  | s1W_onW  => exact rstateLe_w1W_onW
  | c20a_onW => exact rstateLe_trans rstateLe_s1a_s1W rstateLe_s1W_onW
  | c20b_onW => exact rstateLe_trans rstateLe_s1b_s1W rstateLe_s1W_onW

theorem endState_mono {s1 s2 : StepState} (h : StepLe s1 s2) :
    RStateLe (endState s1) (endState s2) := by
  induction h with
  | refl => exact rstateLe_refl _
  | tail _ hcov ih => exact rstateLe_trans ih (endState_cov hcov)

/-- Terminal on-path predicate `isOn` is monotone with respect to `StepLe`. -/
theorem isOn_mono {s1 s2 : StepState} (h : StepLe s1 s2) :
    isOn s1 = true → isOn s2 = true := by
  induction h with
  | refl => exact id
  | tail _ hcov ih =>
    intro h1
    have hm := ih h1
    cases hcov <;> simp [isOn] at hm ⊢

/-- 1-step monotonicity across every cover edge `StepCov`. -/
theorem stepEval_cov (u : Fin 5) {s1 s2 : StepState} (h : StepCov s1 s2)
    (G : StepState → Bool → Bool → ℚ)
    (hG : ∀ a b mc1 mc2 mw1 mw2,
      StepLe a b → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G a mc1 mw1 ≤ G b mc2 mw2) :
    stepEval u s1 G ≤ stepEval u s2 G := by
  have hle_far_s1W : StepLe (.ofR .FAR) (.ofR .S1_W) :=
    stepLe_trans rstateLe_far_w2l (stepLe_trans rstateLe_w2l_w2
      (stepLe_trans rstateLe_w2_w1W rstateLe_w1W_s1W))
  have hle_w2l_s1W : StepLe (.ofR .W2L) (.ofR .S1_W) :=
    stepLe_trans rstateLe_w2l_w2 (stepLe_trans rstateLe_w2_w1W rstateLe_w1W_s1W)
  have hle_w2_s1W : StepLe (.ofR .W2) (.ofR .S1_W) :=
    stepLe_trans rstateLe_w2_w1W rstateLe_w1W_s1W
  have hle_w1a_s1W : StepLe (.ofR .W1_a) (.ofR .S1_W) :=
    stepLe_trans rstateLe_w1a_w1W rstateLe_w1W_s1W
  have hle_w1b_s1W : StepLe (.ofR .W1_b) (.ofR .S1_W) :=
    stepLe_trans rstateLe_w1b_w1W rstateLe_w1W_s1W
  cases h with
  | far_w2l =>
    obtain ⟨_, hlo, hhi, _, hcap⟩ := w2l_bounds u
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W hle_far_s1W) (stepLe_to_c2W_of_le_s1W hle_far_s1W)
      (stepLe_to_c4IN_of_le_s1W hle_far_s1W) rstateLe_far_w2l hlo hhi hcap
  | w2l_w2 =>
    obtain ⟨_, hlo, hhi, _, _, hcap⟩ := w2_bounds u
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W hle_w2l_s1W) (stepLe_to_c2W_of_le_s1W hle_w2l_s1W)
      (stepLe_to_c4IN_of_le_s1W hle_w2l_s1W) rstateLe_w2l_w2 hlo hhi hcap
  | w2_w1W =>
    obtain ⟨h0, _, _, _, hhi, _⟩ := w2_bounds u
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W hle_w2_s1W) (stepLe_to_c2W_of_le_s1W hle_w2_s1W)
      (stepLe_to_c4IN_of_le_s1W hle_w2_s1W) rstateLe_w2_w1W h0 hhi two_hW10_le_one
  | w1a_w1W =>
    obtain ⟨h0, _, hhi, _⟩ := w1a_bounds u
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W hle_w1a_s1W) (stepLe_to_c2W_of_le_s1W hle_w1a_s1W)
      (stepLe_to_c4IN_of_le_s1W hle_w1a_s1W) rstateLe_w1a_w1W h0 hhi two_hW10_le_one
  | w1b_w1W =>
    obtain ⟨h0, _, hhi, _⟩ := w1b_bounds u
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W hle_w1b_s1W) (stepLe_to_c2W_of_le_s1W hle_w1b_s1W)
      (stepLe_to_c4IN_of_le_s1W hle_w1b_s1W) rstateLe_w1b_w1W h0 hhi two_hW10_le_one
  | w1W_s1W =>
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W rstateLe_w1W_s1W) (stepLe_to_c2W_of_le_s1W rstateLe_w1W_s1W)
      (stepLe_to_c4IN_of_le_s1W rstateLe_w1W_s1W) rstateLe_w1W_s1W le_rfl le_rfl two_hW10_le_one
  | s1a_s1W =>
    simp only [stepEval, ← sandwichEval_zero u (.ofR .S1_a) G]
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W rstateLe_s1a_s1W) (stepLe_to_c2W_of_le_s1W rstateLe_s1a_s1W)
      (stepLe_to_c4IN_of_le_s1W rstateLe_s1a_s1W) rstateLe_s1a_s1W le_rfl hW10_nonneg two_hW10_le_one
  | s1b_s1W =>
    simp only [stepEval, ← sandwichEval_zero u (.ofR .S1_b) G]
    exact hazard_step_mono StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_c4IN
      (stepLe_to_onW_of_le_s1W rstateLe_s1b_s1W) (stepLe_to_c2W_of_le_s1W rstateLe_s1b_s1W)
      (stepLe_to_c4IN_of_le_s1W rstateLe_s1b_s1W) rstateLe_s1b_s1W le_rfl hW10_nonneg two_hW10_le_one
  | s1W_c2W =>
    exact off_le_collapse_step StepLe G hG rstateLe_on0_onP (stepLe_bktOf_max u) stepLe_c40_max
      rstateLe_onW_onP stepLe_c2W_max stepLe_c4IN_max
      rstateLe_s1W_onP rstateLe_s1W_max stepLe_s1W_c2W le_rfl hW10_nonneg le_rfl two_hW10_le_one
  | c20a_c2W =>
    simp only [stepEval, ← sandwichEval_zero u .C2_0a G]
    exact off_le_collapse_step StepLe G hG rstateLe_on0_onP (stepLe_bktOf_max u) stepLe_c40_max
      rstateLe_onW_onP stepLe_c2W_max stepLe_c4IN_max
      stepLe_c20a_onP stepLe_c20a_max stepLe_c20a_c2W le_rfl le_rfl hW10_nonneg two_hW10_le_one
  | c20b_c2W =>
    simp only [stepEval, ← sandwichEval_zero u .C2_0b G]
    exact off_le_collapse_step StepLe G hG rstateLe_on0_onP (stepLe_bktOf_max u) stepLe_c40_max
      rstateLe_onW_onP stepLe_c2W_max stepLe_c4IN_max
      stepLe_c20b_onP stepLe_c20b_max stepLe_c20b_c2W le_rfl le_rfl hW10_nonneg two_hW10_le_one
  | c2W_c4IN =>
    exact collapse_step_mono StepLe G hG
      (stepLe_trans stepLe_c2W_max rstateLe_max_onP) stepLe_c2W_max stepLe_c2W_c4IN
      le_rfl two_hW10_le_one
  | s1W_c41W =>
    exact off_le_collapse_step StepLe G hG rstateLe_on0_onP (stepLe_bktOf_max u) stepLe_c40_max
      rstateLe_onW_onP stepLe_c2W_max stepLe_c4IN_max
      rstateLe_s1W_onP rstateLe_s1W_max rstateLe_s1W_c41W le_rfl hW10_nonneg le_rfl two_hW10_le_one
  | w1W_c42 =>
    exact off_le_collapse_step StepLe G hG rstateLe_on0_onP (stepLe_bktOf_max u) stepLe_c40_max
      rstateLe_onW_onP stepLe_c2W_max stepLe_c4IN_max
      rstateLe_w1W_onP rstateLe_w1W_max rstateLe_w1W_c42 le_rfl hW10_nonneg hW10_le_hMAX two_hMAX_le_one
  | c40_c4IN =>
    simp only [stepEval, ← sandwichEval_zero u .C4_0 G]
    exact off_le_collapse_step StepLe G hG rstateLe_on0_onP (stepLe_bktOf_max u) stepLe_c40_max
      rstateLe_onW_onP stepLe_c2W_max stepLe_c4IN_max
      stepLe_c40_onP stepLe_c40_max stepLe_c40_c4IN le_rfl le_rfl hW10_nonneg two_hW10_le_one
  | c41_c41W =>
    simp only [stepEval, ← sandwichEval_zero u (.ofR .C4_1) G]
    exact off_le_collapse_step StepLe G hG rstateLe_on0_onP (stepLe_bktOf_max u) stepLe_c40_max
      rstateLe_onW_onP stepLe_c2W_max stepLe_c4IN_max
      rstateLe_c41_onP rstateLe_c41_max rstateLe_c41_c41W le_rfl le_rfl hW10_nonneg two_hW10_le_one
  | c4IN_max =>
    exact collapse_step_mono StepLe G hG stepLe_c4IN_onP stepLe_c4IN_max stepLe_c4IN_max
      hW10_le_hMAX two_hMAX_le_one
  | c41W_max =>
    exact collapse_step_mono StepLe G hG rstateLe_c41W_onP rstateLe_c41W_max rstateLe_c41W_max
      hW10_le_hMAX two_hMAX_le_one
  | c42_max =>
    exact collapse_step_mono StepLe G hG rstateLe_c42_onP rstateLe_c42_max rstateLe_c42_max
      le_rfl two_hMAX_le_one
  | max_onP =>
    exact max_le_onP_step StepLe G hG rstateLe_max_onP (stepLe_refl _) (stepLe_refl _)
      hMAX_nonneg two_hMAX_le_one
  | on0_onW =>
    exact on0_le_onW_step StepLe G hG rstateLe_on0_onW rstateLe_on0_onP (stepLe_bktOf_c2W u)
      hW10_nonneg hW10_le_one
  | onW_onP =>
    exact onW_le_onP_step StepLe G hG rstateLe_onW_onP stepLe_c2W_max hW10_le_one
  | adj1_onP =>
    exact adj1_le_onP_step StepLe G hG rstateLe_on0_onP stepLe_c40_onP stepLe_c20a_max
  | s1W_onW =>
    exact off_le_onW_step StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_onP
      stepLe_c4IN_onP (stepLe_refl _) (stepLe_refl _)
      rstateLe_s1W_onW stepLe_s1W_c2W rstateLe_s1W_onP le_rfl hW10_nonneg le_rfl two_hW10_le_one
  | c20a_onW =>
    simp only [stepEval, ← sandwichEval_zero u .C2_0a G]
    exact off_le_onW_step StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_onP
      stepLe_c4IN_onP (stepLe_refl _) (stepLe_refl _)
      stepLe_c20a_onW stepLe_c20a_c2W stepLe_c20a_onP le_rfl le_rfl hW10_nonneg two_hW10_le_one
  | c20b_onW =>
    simp only [stepEval, ← sandwichEval_zero u .C2_0b G]
    exact off_le_onW_step StepLe G hG rstateLe_on0_onW (stepLe_bktOf_c2W u) stepLe_c40_onP
      stepLe_c4IN_onP (stepLe_refl _) (stepLe_refl _)
      stepLe_c20b_onW stepLe_c20b_c2W stepLe_c20b_onP le_rfl le_rfl hW10_nonneg two_hW10_le_one

/-- Full 1-step monotonicity for any pair `StepLe s1 s2`. -/
theorem stepEval_mono (u : Fin 5) {s1 s2 : StepState} (h : StepLe s1 s2)
    (G : StepState → Bool → Bool → ℚ)
    (hG : ∀ a b mc1 mc2 mw1 mw2,
      StepLe a b → (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) →
      G a mc1 mw1 ≤ G b mc2 mw2) :
    stepEval u s1 G ≤ stepEval u s2 G := by
  induction h with
  | refl => exact le_rfl
  | tail _ hcov ih => exact ih.trans (stepEval_cov u hcov G hG)

/-! ### 7. Multi-Step Intra-Block, Block, and Full-Chain Monotonicity (`blockEval_mono`, `chainEval_mono`) -/

/-- Monotonicity order on a single `(mc, mw)` emission pair. -/
def maskPairLe (a b : Bool × Bool) : Prop :=
  (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true)

/-- Coordinatewise monotonicity order on a length-`rem` trace of `(mc, mw)` pairs. -/
def traceLe {rem : ℕ} (t1 t2 : Fin rem → Bool × Bool) : Prop :=
  ∀ i : Fin rem, maskPairLe (t1 i) (t2 i)

theorem maskPairLe_refl (a : Bool × Bool) : maskPairLe a a := ⟨id, id⟩
theorem traceLe_refl {rem : ℕ} (t : Fin rem → Bool × Bool) : traceLe t t :=
  fun _ => maskPairLe_refl _

theorem traceLe_cons {rem : ℕ} {a b : Bool × Bool} {t1 t2 : Fin rem → Bool × Bool}
    (hab : maskPairLe a b) (ht : traceLe t1 t2) :
    traceLe (Fin.cons a t1) (Fin.cons b t2) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hab
  | succ j => simpa using ht j

/-- Advance intra-block offset `u : Fin 5` modulo 5. -/
def nextU (u : Fin 5) : Fin 5 :=
  ⟨(u.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

/-- Advance `StepState` across a block boundary when `u = 4`. -/
def nextStepState (u : Fin 5) (st : StepState) : StepState :=
  if u.val = 4 then .ofR (endState st) else st

theorem nextStepState_mono (u : Fin 5) {s1 s2 : StepState} (h : StepLe s1 s2) :
    StepLe (nextStepState u s1) (nextStepState u s2) := by
  unfold nextStepState
  split
  · exact endState_mono h
  · exact h

/-- Pure intra-block `k`-step evaluation (no end-of-block state compression). -/
def intraEval : (k : ℕ) → Fin 5 → StepState → ((Fin k → Bool × Bool) → StepState → ℚ) → ℚ
  | 0, _, st, G => G Fin.elim0 st
  | k + 1, u, st, G =>
      stepEval u st fun st' mc mw =>
        intraEval k (nextU u) st' fun rest stFinal =>
          G (Fin.cons (mc, mw) rest) stFinal

theorem intraEval_const_one : ∀ (k : ℕ) (u : Fin 5) (st : StepState),
    intraEval k u st (fun _ _ => 1) = 1
  | 0, _, _ => rfl
  | k + 1, u, st => by
    simp only [intraEval, intraEval_const_one k]
    exact stepEval_const_one u st

theorem intraEval_mono_fun : ∀ (k : ℕ) (u : Fin 5) (st : StepState)
    {G1 G2 : (Fin k → Bool × Bool) → StepState → ℚ},
    (∀ tr stF, G1 tr stF ≤ G2 tr stF) → intraEval k u st G1 ≤ intraEval k u st G2
  | 0, _, st, _, _, hG => hG Fin.elim0 st
  | k + 1, u, st, _, _, hG =>
      stepEval_mono_fun u st fun st' mc mw =>
        intraEval_mono_fun k (nextU u) st' fun rest stF => hG (Fin.cons (mc, mw) rest) stF

theorem intraEval_nonneg (k : ℕ) (u : Fin 5) (st : StepState)
    {G : (Fin k → Bool × Bool) → StepState → ℚ} (hG : ∀ tr stF, 0 ≤ G tr stF) :
    0 ≤ intraEval k u st G := by
  have h0 : ∀ m v s, intraEval m v s (fun _ _ => 0) = 0 := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro v s
      simp only [intraEval, ih]
      cases s with
      | ofR r => cases r <;> simp [stepEval, sandwichEval, collapseEval]
      | C2_0a | C2_0b | C2_W | C4_0 | C4_IN => simp [stepEval, collapseEval]
  rw [← h0 k u st]
  exact intraEval_mono_fun k u st hG

theorem intraEval_mono : ∀ (k : ℕ) (u : Fin 5) {s1 s2 : StepState}
    (G : (Fin k → Bool × Bool) → StepState → ℚ),
    StepLe s1 s2 →
    (∀ t1 t2 st1 st2, traceLe t1 t2 → StepLe st1 st2 → G t1 st1 ≤ G t2 st2) →
    intraEval k u s1 G ≤ intraEval k u s2 G
  | 0, _, _, _, G, hle, hG => hG Fin.elim0 Fin.elim0 _ _ (traceLe_refl _) hle
  | k + 1, u, _, _, G, hle, hG => by
    refine stepEval_mono u hle _ ?_
    intro a b mc1 mc2 mw1 mw2 hab hmc hmw
    have h1 :
        intraEval k (nextU u) a (fun rest stF => G (Fin.cons (mc1, mw1) rest) stF) ≤
        intraEval k (nextU u) a (fun rest stF => G (Fin.cons (mc2, mw2) rest) stF) :=
      intraEval_mono_fun k (nextU u) a fun rest stF =>
        hG _ _ _ _ (traceLe_cons ⟨hmc, hmw⟩ (traceLe_refl rest)) (stepLe_refl stF)
    have h2 :
        intraEval k (nextU u) a (fun rest stF => G (Fin.cons (mc2, mw2) rest) stF) ≤
        intraEval k (nextU u) b (fun rest stF => G (Fin.cons (mc2, mw2) rest) stF) :=
      intraEval_mono k (nextU u) _ hab fun t1 t2 st1 st2 ht hst =>
        hG _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) hst
    exact h1.trans h2

/-- Exact 5-step regular block evaluation (`u = 0..4`), ending in `RState` via `endState`. -/
def blockEval (st : RState) (G : (Fin 5 → Bool × Bool) → RState → ℚ) : ℚ :=
  intraEval 5 0 (.ofR st) fun tr stFinal => G tr (endState stFinal)

theorem blockEval_const_one (st : RState) :
    blockEval st (fun _ _ => 1) = 1 :=
  intraEval_const_one 5 0 (.ofR st)

theorem blockEval_nonneg (st : RState) {G : (Fin 5 → Bool × Bool) → RState → ℚ}
    (hG : ∀ tr r, 0 ≤ G tr r) : 0 ≤ blockEval st G :=
  intraEval_nonneg 5 0 (.ofR st) fun tr stF => hG tr (endState stF)

/-- **5-Step Block Monotonicity (`blockEval_mono`)**. -/
theorem blockEval_mono {s1 s2 : RState} (h : RStateLe s1 s2)
    (G : (Fin 5 → Bool × Bool) → RState → ℚ)
    (hG : ∀ t1 t2 r1 r2, traceLe t1 t2 → RStateLe r1 r2 → G t1 r1 ≤ G t2 r2) :
    blockEval s1 G ≤ blockEval s2 G :=
  intraEval_mono 5 0 _ h fun t1 t2 _ _ ht hst => hG t1 t2 _ _ ht (endState_mono hst)

/-- Exact 4-step last-block evaluation (`u = 0..3`), exposing the terminal layer-49 `isOn` bit. -/
def lastBlockEval (st : RState) (G : (Fin 4 → Bool × Bool) → Bool → ℚ) : ℚ :=
  intraEval 4 0 (.ofR st) fun tr stFinal => G tr (isOn stFinal)

theorem lastBlockEval_const_one (st : RState) :
    lastBlockEval st (fun _ _ => 1) = 1 :=
  intraEval_const_one 4 0 (.ofR st)

theorem lastBlockEval_nonneg (st : RState) {G : (Fin 4 → Bool × Bool) → Bool → ℚ}
    (hG : ∀ tr b, 0 ≤ G tr b) : 0 ≤ lastBlockEval st G :=
  intraEval_nonneg 4 0 (.ofR st) fun tr stF => hG tr (isOn stF)

/-- **4-Step Last-Block Monotonicity (`lastBlockEval_mono`)**. -/
theorem lastBlockEval_mono {s1 s2 : RState} (h : RStateLe s1 s2)
    (G : (Fin 4 → Bool × Bool) → Bool → ℚ)
    (hG : ∀ t1 t2 b1 b2, traceLe t1 t2 → (b1 = true → b2 = true) → G t1 b1 ≤ G t2 b2) :
    lastBlockEval s1 G ≤ lastBlockEval s2 G :=
  intraEval_mono 4 0 _ h fun t1 t2 _ _ ht hst => hG t1 t2 _ _ ht (isOn_mono hst)

/-- Full multi-layer/multi-block renewal chain evaluator over `rem` remaining layers,
    applying `endState` at every block boundary (`u = 4`). -/
def chainEval : (rem : ℕ) → Fin 5 → StepState → ((Fin rem → Bool × Bool) → StepState → ℚ) → ℚ
  | 0, _, st, G => G Fin.elim0 st
  | rem + 1, u, st, G =>
      stepEval u st fun st' mc mw =>
        chainEval rem (nextU u) (nextStepState u st') fun rest stFinal =>
          G (Fin.cons (mc, mw) rest) stFinal

theorem chainEval_const_one : ∀ (rem : ℕ) (u : Fin 5) (st : StepState),
    chainEval rem u st (fun _ _ => 1) = 1
  | 0, _, _ => rfl
  | rem + 1, u, st => by
    simp only [chainEval, chainEval_const_one rem]
    exact stepEval_const_one u st

theorem chainEval_mono_fun : ∀ (rem : ℕ) (u : Fin 5) (st : StepState)
    {G1 G2 : (Fin rem → Bool × Bool) → StepState → ℚ},
    (∀ tr stF, G1 tr stF ≤ G2 tr stF) → chainEval rem u st G1 ≤ chainEval rem u st G2
  | 0, _, st, _, _, hG => hG Fin.elim0 st
  | rem + 1, u, st, _, _, hG =>
      stepEval_mono_fun u st fun st' mc mw =>
        chainEval_mono_fun rem (nextU u) (nextStepState u st') fun rest stF =>
          hG (Fin.cons (mc, mw) rest) stF

theorem chainEval_nonneg (rem : ℕ) (u : Fin 5) (st : StepState)
    {G : (Fin rem → Bool × Bool) → StepState → ℚ} (hG : ∀ tr stF, 0 ≤ G tr stF) :
    0 ≤ chainEval rem u st G := by
  have h0 : ∀ m v s, chainEval m v s (fun _ _ => 0) = 0 := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro v s
      simp only [chainEval, ih]
      cases s with
      | ofR r => cases r <;> simp [stepEval, sandwichEval, collapseEval]
      | C2_0a | C2_0b | C2_W | C4_0 | C4_IN => simp [stepEval, collapseEval]
  rw [← h0 rem u st]
  exact chainEval_mono_fun rem u st hG

/-- **Main Multi-Layer Monotonicity Theorem (`chainEval_mono`)**:
    For ANY number of remaining layers `rem` (`0..50`), any intra-block offset `u : Fin 5`,
    any `StepLe s1 s2`, and any future monotone payoff `G`, `chainEval rem u s1 G ≤ chainEval rem u s2 G`. -/
theorem chainEval_mono : ∀ (rem : ℕ) (u : Fin 5) {s1 s2 : StepState}
    (G : (Fin rem → Bool × Bool) → StepState → ℚ),
    StepLe s1 s2 →
    (∀ t1 t2 st1 st2, traceLe t1 t2 → StepLe st1 st2 → G t1 st1 ≤ G t2 st2) →
    chainEval rem u s1 G ≤ chainEval rem u s2 G
  | 0, _, _, _, G, hle, hG => hG Fin.elim0 Fin.elim0 _ _ (traceLe_refl _) hle
  | rem + 1, u, _, _, G, hle, hG => by
    refine stepEval_mono u hle _ ?_
    intro a b mc1 mc2 mw1 mw2 hab hmc hmw
    have h1 :
        chainEval rem (nextU u) (nextStepState u a) (fun rest stF => G (Fin.cons (mc1, mw1) rest) stF) ≤
        chainEval rem (nextU u) (nextStepState u a) (fun rest stF => G (Fin.cons (mc2, mw2) rest) stF) :=
      chainEval_mono_fun rem (nextU u) (nextStepState u a) fun rest stF =>
        hG _ _ _ _ (traceLe_cons ⟨hmc, hmw⟩ (traceLe_refl rest)) (stepLe_refl stF)
    have h2 :
        chainEval rem (nextU u) (nextStepState u a) (fun rest stF => G (Fin.cons (mc2, mw2) rest) stF) ≤
        chainEval rem (nextU u) (nextStepState u b) (fun rest stF => G (Fin.cons (mc2, mw2) rest) stF) :=
      chainEval_mono rem (nextU u) _ (nextStepState_mono u hab) fun t1 t2 st1 st2 ht hst =>
        hG _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) hst
    exact h1.trans h2

/-- Block-boundary specialization of `chainEval_mono` on `RState`. -/
theorem rstate_chainEval_mono (rem : ℕ) (u : Fin 5) {r1 r2 : RState}
    (G : (Fin rem → Bool × Bool) → StepState → ℚ)
    (h : RStateLe r1 r2)
    (hG : ∀ t1 t2 st1 st2, traceLe t1 t2 → StepLe st1 st2 → G t1 st1 ≤ G t2 st2) :
    chainEval rem u (.ofR r1) G ≤ chainEval rem u (.ofR r2) G :=
  chainEval_mono rem u G h hG

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
