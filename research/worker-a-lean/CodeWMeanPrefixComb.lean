import ShrincsGolfCandidate.Match.Tapered.CodeWMeanRingComb

/-!
# Stage 4f (`CodeWMeanPrefixComb`): Prefix Combiners (`l = 1..10`) & Decoupled `deep` Tail Bounds

Proves the complete `pid`-independent upper bounds on `hasPrefixComb` (`i : Fin 10`, layers `1..10`)
and the prefix/suffix Radon-Nikodym decoupling theorems closing `deep` across all `q ≤ 80`:

1. **Exact Layer-10 Opposite-Root Theorem & Layer-10 `bothDirect` Weighted Bound:**
   - `layer10_delta13_diff_root`: `delta h r 10 ∈ {±1, ±3} (mod 2203)` forces `h.root ≠ r.root`,
     hence `singleBlockMask p pid a 0 = (0, 0) ∧ singleBlockMask p pid a 1 = (0, 0)`
     (`layer10_delta13_prefix_zero`).
   - `avgPaths_layer10_bothDirect_general_le` & `avgPaths_layer10_bothDirect_le`: exact coupled
     `q`-donor domination bounding `bothDirect` at `(10, r.sibling 9)` with forced `mc₁` bit 4 by
     `q * (q - 1) * (1 / 2048)^2 * seamLayer10BothDirectExact q`.
2. **Exact Prefix-Suffix Radon-Nikodym Decoupling Lemma:**
   - `splitPath_index_cond_le`: for `L + 11 ≤ M`, `10 ≤ M ≤ 49`, conditioned on ANY `(L + 1)`-bit
     prefix `pre`, hitting any ring vertex `v < RING_M` at layer `M` has probability `≤ 1 / 2048`.
   - `single_layer_dom_after10_max` / `_onP`: after a 10-layer gap (`M + 10 ≤ M_post`), ANY
     layer-`M` residue `u_M` is dominated by `.ofR .MAX` (`M_post < 49`) / `.ofR .ON_P` (`M_post ≤ 49`).
   - `avgPaths1_before_index_le`, `avgPaths1_index_after_le`, `avgPaths1_before_index_after_le`,
     and multi-donor certificate decoupling `avgPaths_occurs_prefix_decoupled_le` /
     `avgPaths_occurs_suffix_decoupled_le`.
3. **Exact `deep` Bound Across All `q ≤ 80`:**
   - `deep_impossible_of_lt11` (`q < 11`), `desc11TailPrice`, `avgPaths_deep_prob_le`
     (`≤ 66090 * desc11TailPrice q`), and multi-block decoupled `avgPaths_deep_bound`
     (`≤ deepDirectBound q`).
4. **Exact Prefix Combiners (`l = 9` Pair, `l = 1..8` Quad, `l = 10` Cascade) & `hasPrefixComb` Bound:**
   - `avgPaths_prefix_l9_le` (`regularPairPrice q 0`),
   - `quad_ready_of_extra` & `avgPaths_prefix_le8_quad_le` (`regularQuadPrice q 0 + 4 * desc10TailPrice q`,
     literally `0` for `q ≤ 4`),
   - `cascade_cert_len_ge3`, `series_filter_ge3_le`, `avgPaths_cascade_weighted_le`
     (`regularCascadePrice q t`, subtracting `z^2` from `series`), `avgPaths_layer10_cascade_le`,
   - Master `pid`-independent bound `avgPaths_hasPrefixComb_noRing_le`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanPrefixComb

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanFactor
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanComb
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingle
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanRingComb
open GateC.Renewal
open S2795.Budgets.SignV (qE qE_div qE_add qE_mul qE_mono qE_one)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ### 0. Reusable Heterogeneous Hybrid Stochastic Domination & `RState` Top-Element Lemma -/

private def splitCoordLoc {q : ℕ} {α : Type*} (idx : Fin q) :
    (Fin q → α) ≃ α × ({j : Fin q // j ≠ idx} → α) where
  toFun xs := (xs idx, fun j => xs j.val)
  invFun p j := if h : j = idx then p.1 else p.2 ⟨j, h⟩
  left_inv xs := by
    funext j; dsimp only; split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨x, r⟩
    apply Prod.ext
    · simp
    · funext j; simp [j.property]

private theorem hybrid_hetero_step_loc {α : Type*} [Fintype α] [DecidableEq α]
    (Le : α → α → Prop) (hrefl : ∀ x, Le x x)
    {q : ℕ} (idx : Fin q) (μ₁ μ₂ : Fin q → α → ℚ)
    (h1_nn : ∀ i x, 0 ≤ μ₁ i x)
    (heq : ∀ i, i ≠ idx → μ₁ i = μ₂ i)
    (hdom : ∀ G : α → ℚ, (∀ x, 0 ≤ G x) → (∀ x y, Le x y → G x ≤ G y) →
      ∑ x : α, μ₁ idx x * G x ≤ ∑ x : α, μ₂ idx x * G x)
    (Ψ : (Fin q → α) → ℚ)
    (hΨ_nn : ∀ xs, 0 ≤ Ψ xs)
    (hΨ_mono : ∀ xs ys, (∀ i, Le (xs i) (ys i)) → Ψ xs ≤ Ψ ys) :
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₁ i (xs i)) * Ψ xs ≤
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₂ i (xs i)) * Ψ xs := by
  let e : α × ({j : Fin q // j ≠ idx} → α) ≃ (Fin q → α) := (splitCoordLoc idx).symm
  let remW (r : {j : Fin q // j ≠ idx} → α) : ℚ :=
    ∏ j : {j : Fin q // j ≠ idx}, μ₁ j.val (r j)
  have hrem_nn : ∀ r, 0 ≤ remW r := fun r => Finset.prod_nonneg fun j _ => h1_nn j.val (r j)
  have hprod1 : ∀ x r, (∏ i : Fin q, μ₁ i (e (x, r) i)) = μ₁ idx x * remW r := by
    intro x r
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
    have hidx : e (x, r) idx = x := by simp [e, splitCoordLoc]
    rw [hidx]
    congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj => ?_)
    have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
    simp [e, splitCoordLoc, hne]
  have hprod2 : ∀ x r, (∏ i : Fin q, μ₂ i (e (x, r) i)) = μ₂ idx x * remW r := by
    intro x r
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
    have hidx : e (x, r) idx = x := by simp [e, splitCoordLoc]
    rw [hidx]
    congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj => ?_)
    have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
    simp [e, splitCoordLoc, hne, ← heq j hne]
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun r _ => ?_
  have hL : (∑ x : α, (∏ i : Fin q, μ₁ i (e (x, r) i)) * Ψ (e (x, r))) =
      remW r * ∑ x : α, μ₁ idx x * Ψ (e (x, r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [hprod1]; ring
  have hR : (∑ x : α, (∏ i : Fin q, μ₂ i (e (x, r) i)) * Ψ (e (x, r))) =
      remW r * ∑ x : α, μ₂ idx x * Ψ (e (x, r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [hprod2]; ring
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left (hdom (fun x => Ψ (e (x, r))) (fun x => hΨ_nn _) ?_) (hrem_nn r)
  intro x y hxy
  refine hΨ_mono _ _ fun i => ?_
  change Le (if h : i = idx then x else r ⟨i, h⟩) (if h : i = idx then y else r ⟨i, h⟩)
  split_ifs
  · exact hxy
  · exact hrefl _

/-- Heterogeneous coordinate-by-coordinate hybrid stochastic domination (supports arbitrary
non-negative sub-probability measures `μ₁ i`, `μ₂ i`). -/
theorem hybrid_hetero_dom_pub {α : Type*} [Fintype α] [DecidableEq α]
    (Le : α → α → Prop) (hrefl : ∀ x, Le x x)
    {q : ℕ} (μ₁ μ₂ : Fin q → α → ℚ)
    (h1_nn : ∀ i x, 0 ≤ μ₁ i x) (h2_nn : ∀ i x, 0 ≤ μ₂ i x)
    (hdom : ∀ i (G : α → ℚ), (∀ x, 0 ≤ G x) → (∀ x y, Le x y → G x ≤ G y) →
      ∑ x : α, μ₁ i x * G x ≤ ∑ x : α, μ₂ i x * G x)
    (Ψ : (Fin q → α) → ℚ)
    (hΨ_nn : ∀ xs, 0 ≤ Ψ xs)
    (hΨ_mono : ∀ xs ys, (∀ i, Le (xs i) (ys i)) → Ψ xs ≤ Ψ ys) :
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₁ i (xs i)) * Ψ xs ≤
    ∑ xs : Fin q → α, (∏ i : Fin q, μ₂ i (xs i)) * Ψ xs := by
  let hyb (m : ℕ) (i : Fin q) : α → ℚ := if i.val < m then μ₂ i else μ₁ i
  have hind : ∀ m ≤ q,
      ∑ xs : Fin q → α, (∏ i : Fin q, hyb 0 i (xs i)) * Ψ xs ≤
      ∑ xs : Fin q → α, (∏ i : Fin q, hyb m i (xs i)) * Ψ xs := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine (ih (by omega)).trans ?_
      let idx : Fin q := ⟨m, hm⟩
      refine hybrid_hetero_step_loc Le hrefl idx (hyb m) (hyb (m + 1)) ?_ ?_ ?_ Ψ hΨ_nn hΨ_mono
      · intro i x; dsimp only [hyb]; split_ifs <;> [exact h2_nn i x; exact h1_nn i x]
      · intro i hne
        funext x; dsimp only [hyb]
        have hne' : i.val ≠ m := fun h => hne (Fin.ext h)
        have hiff : i.val < m ↔ i.val < m + 1 := by omega
        simp only [hiff]
      · intro G hG_nn hG_mono
        have h1 : hyb m idx = μ₁ idx := by funext x; simp [hyb, idx]
        have h2 : hyb (m + 1) idx = μ₂ idx := by funext x; simp [hyb, idx]
        rw [h1, h2]
        exact hdom idx G hG_nn hG_mono
  have h0 : (fun xs : Fin q → α => (∏ i : Fin q, hyb 0 i (xs i)) * Ψ xs) =
      fun xs => (∏ i : Fin q, μ₁ i (xs i)) * Ψ xs := by
    funext xs; simp [hyb]
  have hq : (fun xs : Fin q → α => (∏ i : Fin q, hyb q i (xs i)) * Ψ xs) =
      fun xs => (∏ i : Fin q, μ₂ i (xs i)) * Ψ xs := by
    funext xs; congr 1; refine Finset.prod_congr rfl fun i _ => by simp [hyb, i.isLt]
  simpa only [h0, hq] using hind q le_rfl

/-- Every `RState` is dominated by `.ON_P` in the renewal state partial order. -/
theorem rstateLe_onP (s : RState) : RStateLe s .ON_P := by
  cases s with
  | FAR   => exact rstateLe_trans rstateLe_far_w2l (rstateLe_trans rstateLe_w2l_w2 (rstateLe_trans rstateLe_w2_w1W rstateLe_w1W_onP))
  | W2L   => exact rstateLe_trans rstateLe_w2l_w2 (rstateLe_trans rstateLe_w2_w1W rstateLe_w1W_onP)
  | W2    => exact rstateLe_trans rstateLe_w2_w1W rstateLe_w1W_onP
  | W1_a  => exact rstateLe_trans rstateLe_w1a_w1W rstateLe_w1W_onP
  | W1_b  => exact rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_onP
  | W1_W  => exact rstateLe_w1W_onP
  | S1_a  => exact rstateLe_trans rstateLe_s1a_s1W rstateLe_s1W_onP
  | S1_b  => exact rstateLe_trans rstateLe_s1b_s1W rstateLe_s1W_onP
  | S1_W  => exact rstateLe_s1W_onP
  | C4_1  => exact rstateLe_c41_onP
  | C4_1W => exact rstateLe_c41W_onP
  | C4_2  => exact rstateLe_c42_onP
  | MAX   => exact rstateLe_max_onP
  | ON_0  => exact rstateLe_on0_onP
  | ON_W  => exact rstateLe_onW_onP
  | ADJ1  => exact rstateLe_adj1_onP
  | ON_P  => exact rstateLe_refl .ON_P

/-- Monotonicity of `ringTailProb k s` in the starting `RState` `s`. -/
theorem ringTailProb_dom : ∀ (k : ℕ) {s₁ s₂ : RState}, RStateLe s₁ s₂ →
    ∀ G : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ,
      (∀ M₁ M₂, (∀ j, mask2Le (M₁ j) (M₂ j)) → G M₁ ≤ G M₂) →
      ∑ M : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k s₁ M * G M ≤
      ∑ M : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k s₂ M * G M
  | 0, _, _, hle, G, hG => by
      let e : (Fin 32 × Fin 32) ≃ (Fin 1 → Fin 32 × Fin 32) :=
        { toFun := fun m _ => m
          invFun := fun M => M 0
          left_inv := fun _ => rfl
          right_inv := fun M => by funext i; fin_cases i; rfl }
      rw [← e.sum_comp, ← e.sum_comp]
      simpa only [ringTailProb, e, Equiv.coe_fn_mk] using
        lastBlockProb_dom hle (fun m => G (fun _ => m)) fun m1 m2 hm => hG _ _ fun _ => hm
  | k + 1, _, _, hle, G, hG => by
      let e : (Fin 32 × Fin 32) × (Fin (k + 1) → Fin 32 × Fin 32) ≃ (Fin (k + 2) → Fin 32 × Fin 32) :=
        Fin.consEquiv (fun _ : Fin (k + 2) => Fin 32 × Fin 32)
      have hrw : ∀ s : RState,
          (∑ M : Fin (k + 2) → Fin 32 × Fin 32, ringTailProb (k + 1) s M * G M) =
          ∑ x : BlockOut, blockProb s x *
            ∑ M' : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k x.1 M' * G (Fin.cons x.2 M') := by
        intro s
        rw [← e.sum_comp, Fintype.sum_prod_type]
        have hstep : ∀ m0 : Fin 32 × Fin 32,
            (∑ M' : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb (k + 1) s (e (m0, M')) * G (e (m0, M'))) =
            ∑ s' : RState, blockProb s (s', m0) *
              ∑ M' : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k s' M' * G (Fin.cons m0 M') := by
          intro m0
          simp only [ringTailProb, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun M' _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        exact (Fintype.sum_prod_type' (fun s' m0 => blockProb s (s', m0) *
          ∑ M' : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k s' M' * G (Fin.cons m0 M'))).symm
      rw [hrw, hrw]
      refine blockProb_dom hle _ ?_
      intro x1 x2 hx
      have h1 :
          (∑ M' : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k x1.1 M' * G (Fin.cons x1.2 M')) ≤
          ∑ M' : Fin (k + 1) → Fin 32 × Fin 32, ringTailProb k x1.1 M' * G (Fin.cons x2.2 M') := by
        refine Finset.sum_le_sum fun M' _ =>
          mul_le_mul_of_nonneg_left (hG _ _ fun j => ?_) (ringTailProb_nonneg k x1.1 M')
        refine Fin.cases ?_ (fun i => mask2Le_refl _) j
        exact hx.2
      have h2 := ringTailProb_dom k hx.1 (fun M' => G (Fin.cons x2.2 M')) fun M1 M2 hM =>
        hG _ _ fun j => Fin.cases (mask2Le_refl _) (fun i => hM i) j
      exact h1.trans h2

/-! ### 1. Exact Layer-10 Opposite-Root Theorem & Layer-10 `bothDirect` Weighted Bound -/

theorem index_div_pow_eq_root (h : Route) : ∀ {l : ℕ}, l ≤ 10 → h.index l / 2 ^ l = h.root.toNat
  | 0, _ => by simp [Route.index]
  | l + 1, hl => by
      have ih := index_div_pow_eq_root h (by omega : l ≤ 10)
      rw [Route.index, child, if_pos (by omega : l < 10), pow_succ', ← Nat.div_div_eq_div_mul]
      have h2 : (2 * h.index l + (h.branch l).toNat) / 2 = h.index l := by
        cases h.branch l
        · simp
        · simp; omega
      rw [h2, ih]

theorem sibling_div_pow_eq_root (h : Route) {l : ℕ} (hl : l < 10) :
    h.sibling l / 2 ^ (l + 1) = h.root.toNat := by
  rw [Route.sibling, child, if_pos hl, pow_succ', ← Nat.div_div_eq_div_mul]
  have h2 : (2 * h.index l + (!h.branch l).toNat) / 2 = h.index l := by
    cases h.branch l
    · simp; omega
    · simp
  rw [h2]
  exact index_div_pow_eq_root h (by omega)

/-- If `delta h r 10 ∈ {±1, ±3} (mod 2203)`, then `h` and `r` MUST lie on opposite roots
(`h.root ≠ r.root`). -/
theorem layer10_delta13_diff_root (h r : Route)
    (hdel : delta h r 10 = (1 : ℤ) % (RING_M : ℤ) ∨
            delta h r 10 = (-1 : ℤ) % (RING_M : ℤ) ∨
            delta h r 10 = (3 : ℤ) % (RING_M : ℤ) ∨
            delta h r 10 = (-3 : ℤ) % (RING_M : ℤ)) :
    h.root ≠ r.root := by
  intro heq_root
  have hhi : h.index 10 < 2048 := by
    simpa [width] using h.index_lt 10
  have hri : r.index 10 < 2048 := by
    simpa [width] using r.index_lt 10
  have hhdiv : h.index 10 / 1024 = h.root.toNat := index_div_pow_eq_root h le_rfl
  have hrdiv : r.index 10 / 1024 = r.root.toNat := index_div_pow_eq_root r le_rfl
  have hdiff_bd : -1023 ≤ (h.index 10 : ℤ) - (r.index 10 : ℤ) ∧
      (h.index 10 : ℤ) - (r.index 10 : ℤ) ≤ 1023 := by
    rw [heq_root] at hhdiv
    cases hr : r.root <;> simp [hr] at hhdiv hrdiv <;> omega
  have hinvx : (geom.Xinv 10 : ℤ) * (geom.X 10 : ℤ) ≡ 1 [ZMOD (RING_M : ℤ)] := by
    unfold Int.ModEq
    rw [mul_comm, ← Int.natCast_mul, ← Int.natCast_emod,
      show RING_M = geom.M from rfl, geom.X_mul_Xinv]
    decide
  have hx10 : (geom.X 10 : ℤ) = 1102 := by decide
  have hmod_of : ∀ y : ℤ, delta h r 10 = y % (RING_M : ℤ) →
      ((h.index 10 : ℤ) - (r.index 10 : ℤ)) % (RING_M : ℤ) = (y * 1102) % (RING_M : ℤ) := by
    intro y hy
    rw [delta_pos, coord_eq_self_of_ge10 le_rfl, coord_eq_self_of_ge10 le_rfl] at hy
    have h1 : ((h.index 10 : ℤ) - (r.index 10 : ℤ)) * (geom.Xinv 10 : ℤ) ≡ y [ZMOD (RING_M : ℤ)] := hy
    have h2 := h1.mul_right (geom.X 10 : ℤ)
    have hL : ((h.index 10 : ℤ) - (r.index 10 : ℤ)) * (geom.Xinv 10 : ℤ) * (geom.X 10 : ℤ) ≡
        (h.index 10 : ℤ) - (r.index 10 : ℤ) [ZMOD (RING_M : ℤ)] := by
      rw [mul_assoc]
      simpa only [mul_one] using hinvx.mul_left ((h.index 10 : ℤ) - (r.index 10 : ℤ))
    have h3 := hL.symm.trans h2
    rw [hx10] at h3
    exact h3
  have hM : (RING_M : ℤ) = 2203 := rfl
  rcases hdel with h1 | hm1 | h3 | hm3
  · have hm := hmod_of 1 h1
    rw [hM] at hm; norm_num at hm; omega
  · have hm := hmod_of (-1) hm1
    rw [hM] at hm; norm_num at hm; omega
  · have hm := hmod_of 3 h3
    rw [hM] at hm; norm_num at hm; omega
  · have hm := hmod_of (-3) hm3
    rw [hM] at hm; norm_num at hm; omega

/-- Any donor on the opposite root from `pid` contributes zero masks on prefix blocks `b = 0, 1`. -/
theorem diff_root_prefix_masks_zero (p : Pos) (pid a : PathID)
    (hne : (pathOf p a).root ≠ (pathOf p pid).root) :
    singleBlockMask p pid a 0 = (0, 0) ∧ singleBlockMask p pid a 1 = (0, 0) := by
  have hstep : ∀ l < 10, stepMask p (pathOf p pid) a l = (false, false) := by
    intro l hl
    have h1 : (pathOf p a).index (l + 1) ≠ (pathOf p pid).sibling l := by
      intro heq
      have hdiv := congrArg (· / 2 ^ (l + 1)) heq
      rw [index_div_pow_eq_root (pathOf p a) (by omega),
        sibling_div_pow_eq_root (pathOf p pid) hl] at hdiv
      exact hne (by cases ha : (pathOf p a).root <;> cases hp : (pathOf p pid).root <;> simp_all)
    have h2 : (pathOf p a).sibling l ≠ (pathOf p pid).sibling l := by
      intro heq
      have hdiv := congrArg (· / 2 ^ (l + 1)) heq
      rw [sibling_div_pow_eq_root (pathOf p a) hl,
        sibling_div_pow_eq_root (pathOf p pid) hl] at hdiv
      exact hne (by cases ha : (pathOf p a).root <;> cases hp : (pathOf p pid).root <;> simp_all)
    simp [stepMask, h1, h2]
  have hblk : ∀ b : Fin 10, b.val < 2 → singleBlockMask p pid a b = (0, 0) := by
    intro b hb
    have hmc : ∀ u : Fin 5, Mean.bitAt (singleMcMask p pid a b).val u = false := by
      intro u
      rw [bitAt_singleMcMask]
      have hlt : 5 * b.val + u.val < 10 := by have := u.isLt; omega
      have hs := hstep (5 * b.val + u.val) hlt
      simp only [stepMask, Prod.mk.injEq, decide_eq_false_iff_not] at hs
      simp [show 5 * b.val + u.val < 49 by omega, hs.1]
    have hmw : ∀ u : Fin 5, Mean.bitAt (singleMwMask p pid a b).val u = false := by
      intro u
      rw [bitAt_singleMwMask]
      have hlt : 5 * b.val + u.val < 10 := by have := u.isLt; omega
      have hs := hstep (5 * b.val + u.val) hlt
      simp only [stepMask, Prod.mk.injEq, decide_eq_false_iff_not] at hs
      simp [show 5 * b.val + u.val ≠ 49 by omega, hs.2]
    have hzero : ∀ x : Fin 32, (∀ u : Fin 5, Mean.bitAt x.val u = false) → x = 0 := by decide +kernel
    exact Prod.ext (hzero _ hmc) (hzero _ hmw)
  exact ⟨hblk 0 (by decide), hblk 1 (by decide)⟩

/-- Corollary: any donor with `delta h r 10 ∈ {±1, ±3} (mod 2203)` has zero masks on `b = 0, 1`. -/
theorem layer10_delta13_prefix_zero (p : Pos) (pid a : PathID)
    (hdel : delta (pathOf p a) (pathOf p pid) 10 = (1 : ℤ) % (RING_M : ℤ) ∨
            delta (pathOf p a) (pathOf p pid) 10 = (-1 : ℤ) % (RING_M : ℤ) ∨
            delta (pathOf p a) (pathOf p pid) 10 = (3 : ℤ) % (RING_M : ℤ) ∨
            delta (pathOf p a) (pathOf p pid) 10 = (-3 : ℤ) % (RING_M : ℤ)) :
    singleBlockMask p pid a 0 = (0, 0) ∧ singleBlockMask p pid a 1 = (0, 0) :=
  diff_root_prefix_masks_zero p pid a (layer10_delta13_diff_root (pathOf p a) (pathOf p pid) hdel)

/-- Full-trace distribution with zero prefix masks on `b = 0, 1` and `ringTailProb 7 s` on `b = 2..9`. -/
def zeroPrefixFullProb (s : RState) (T : FullTrace) : ℚ :=
  if T 0 = (0, 0) ∧ T 1 = (0, 0) then
    ringTailProb 7 s (fun j : Fin 8 => T ⟨j.val + 2, by omega⟩)
  else 0

theorem zeroPrefixFullProb_nonneg (s : RState) (T : FullTrace) : 0 ≤ zeroPrefixFullProb s T := by
  unfold zeroPrefixFullProb
  split_ifs
  · exact ringTailProb_nonneg 7 s _
  · exact le_rfl

private def cons2TraceLoc (m0 m1 : Fin 32 × Fin 32) (M : Fin 8 → Fin 32 × Fin 32) : FullTrace :=
  fun b => if h0 : b.val = 0 then m0 else if h1 : b.val = 1 then m1 else M ⟨b.val - 2, by omega⟩

private theorem sum_zeroPrefixFullProb_eq (s : RState) (G : FullTrace → ℚ) :
    (∑ T : FullTrace, zeroPrefixFullProb s T * G T) =
      ∑ M : Fin 8 → Fin 32 × Fin 32,
        ringTailProb 7 s M * G (cons2TraceLoc (0, 0) (0, 0) M) := by
  let e : (Fin 32 × Fin 32) × (Fin 32 × Fin 32) × (Fin 8 → Fin 32 × Fin 32) ≃ FullTrace :=
    { toFun := fun p => cons2TraceLoc p.1 p.2.1 p.2.2
      invFun := fun T => (T 0, T 1, fun j => T ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨m0, m1, M⟩ => by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · funext j; simp [cons2TraceLoc]
      right_inv := fun T => by
        funext b
        rcases b with ⟨bv, hbv⟩
        match bv with
        | 0 => rfl
        | 1 => rfl
        | k + 2 => simp [cons2TraceLoc] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((0 : Fin 32), (0 : Fin 32))]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single ((0 : Fin 32), (0 : Fin 32))]
    · refine Finset.sum_congr rfl fun M _ => ?_
      have h0 : e ((0, 0), (0, 0), M) 0 = (0, 0) := rfl
      have h1 : e ((0, 0), (0, 0), M) 1 = (0, 0) := rfl
      have hM : (fun j : Fin 8 => cons2TraceLoc (0, 0) (0, 0) M ⟨j.val + 2, by omega⟩) = M := by
        funext j; simp [cons2TraceLoc]
      simp only [zeroPrefixFullProb, h0, h1, and_self, ↓reduceIte, e, Equiv.coe_fn_mk]
      rw [hM]
    · intro m1 _ hne
      refine Finset.sum_eq_zero fun M _ => ?_
      have h1 : e ((0, 0), m1, M) 1 = m1 := rfl
      simp [zeroPrefixFullProb, h1, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m0 _ hne
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun M _ => ?_
    have h0 : e (m0, m1, M) 0 = m0 := rfl
    simp [zeroPrefixFullProb, h0, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem singleFullTrace_eq_cons2_ring (p : Pos) (pid a : PathID)
    (h0 : singleBlockMask p pid a 0 = (0, 0)) (h1 : singleBlockMask p pid a 1 = (0, 0)) :
    singleFullTrace p pid a =
      cons2TraceLoc (0, 0) (0, 0)
        (packRingTrace 7 (remTrace p (pathOf p pid) a 10 39) (termOn p (pathOf p pid) a)) := by
  funext b
  by_cases hb0 : b.val = 0
  · have hbe : b = 0 := Fin.ext hb0
    subst hbe; exact h0
  · by_cases hb1 : b.val = 1
    · have hbe : b = 1 := Fin.ext hb1
      subst hbe; exact h1
    · simp only [singleFullTrace, cons2TraceLoc, hb0, hb1, ↓reduceDIte]
      have hidx := packRingTrace_remTrace 7 p pid a 2 (by decide) ⟨b.val - 2, by omega⟩
      have hbe : (⟨2 + (b.val - 2), by omega⟩ : Fin 10) = b := Fin.ext (show 2 + (b.val - 2) = b.val by omega)
      rw [hbe] at hidx
      exact hidx.symm

private theorem avgPaths1_eq_pSum (f : PathID → ℚ) :
    avgPaths1 f = pSum (fun _ => True) f / ((2 ^ 50 : ℕ) : ℚ) := by
  unfold avgPaths1
  have : DecidablePred (fun _ : PathID => True) := Classical.decPred _
  rw [pSum_eq_sum (fun _ => True) f]
  simp only [Finset.filter_true, Nat.cast_pow, Nat.cast_ofNat]

private theorem avgPaths1_ite_eq_pSum (P : PathID → Prop) [DecidablePred P] (f : PathID → ℚ) :
    avgPaths1 (fun a => if P a then f a else 0) = pSum P f / ((2 ^ 50 : ℕ) : ℚ) := by
  unfold avgPaths1
  rw [pSum_eq_sum P f, Finset.sum_filter]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem pCard_index10_le_2pow39 (p : Pos) (w : ℕ) :
    (pCard (fun a => (pathOf p a).index 10 = w) : ℚ) / ((2 ^ 50 : ℕ) : ℚ) ≤ (1 / 2048 : ℚ) := by
  have h := avgPaths1_index_le p 0 w (by decide)
  rw [marginal_zero, Nat.add_zero] at h
  have heq := avgPaths1_ite_eq_pSum (fun a => (pathOf p a).index 10 = w) (fun _ => (1 : ℚ))
  rw [pSum_const, mul_one] at heq
  rwa [heq] at h

open Classical in
/-- Single-donor full-trace domination for a `δ = ±1` hit at layer `10`:
prefix masks `b = 0, 1` vanish and ring blocks `b = 2..9` are dominated by `.ON_P`. -/
theorem single_layer10_delta1_fullTrace_dom (p : Pos) (pid : PathID) {w : ℕ} {y : ℤ}
    (hy : targets y)
    (hdel : ∀ a : PathID, (pathOf p a).index 10 = w →
      delta (pathOf p a) (pathOf p pid) 10 = y % (RING_M : ℤ))
    (G : FullTrace → ℚ) (hG_nn : ∀ T, 0 ≤ G T)
    (hG_mono : ∀ T1 T2, fullTraceLe T1 T2 → G T1 ≤ G T2) :
    avgPaths1 (fun a => if (pathOf p a).index 10 = w then G (singleFullTrace p pid a) else 0) ≤
      (1 / 2048 : ℚ) * ∑ T : FullTrace, zeroPrefixFullProb .ON_P T * G T := by
  let E : PathID → Prop := fun a => (pathOf p a).index 10 = w
  have hEpre : ∀ a b, (splitPath 11 (by decide) a).1 = (splitPath 11 (by decide) b).1 → (E a ↔ E b) := by
    intro a b hab
    have hidx := pathOf_index_depends_prefix p 11 (by decide) hab (l := 10) (by decide)
    simp only [E, hidx]
  let H : (Fin 8 → Fin 32 × Fin 32) → ℚ := fun M => G (cons2TraceLoc (0, 0) (0, 0) M)
  have hGtr : MonoG 39 (fun tr b => H (packRingTrace 7 tr b)) := by
    refine ⟨fun tr b => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => ?_⟩
    by_cases h0 : b.val = 0
    · simp only [cons2TraceLoc, h0, ↓reduceDIte]; exact mask2Le_refl _
    · by_cases h1 : b.val = 1
      · simp only [cons2TraceLoc, h1, ↓reduceDIte]; exact mask2Le_refl _
      · simp only [cons2TraceLoc, h0, h1, ↓reduceDIte]
        exact packRingTrace_mono 7 ht hb ⟨b.val - 2, by omega⟩
  have hdom := single_layer_dom_target1_le_onP p (pathOf p pid) (l₀ := 10) (rem := 38)
    (by decide) hy E hEpre hdel (fun tr b => H (packRingTrace 7 tr b)) hGtr
  have hu10 : uOf 10 = 0 := rfl
  rw [hu10, chainEval_39_eq_ringBlocks .ON_P H] at hdom
  have hcongr : pSum E (fun a => G (singleFullTrace p pid a)) =
      pSum E (fun a => H (packRingTrace 7 (remTrace p (pathOf p pid) a 10 39) (termOn p (pathOf p pid) a))) := by
    refine pSum_congr fun a ha => ?_
    have hd13 : delta (pathOf p a) (pathOf p pid) 10 = (1 : ℤ) % (RING_M : ℤ) ∨
        delta (pathOf p a) (pathOf p pid) 10 = (-1 : ℤ) % (RING_M : ℤ) ∨
        delta (pathOf p a) (pathOf p pid) 10 = (3 : ℤ) % (RING_M : ℤ) ∨
        delta (pathOf p a) (pathOf p pid) 10 = (-3 : ℤ) % (RING_M : ℤ) := by
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inl (hdel a ha))
      · exact Or.inl (hdel a ha)
    obtain ⟨hz0, hz1⟩ := layer10_delta13_prefix_zero p pid a hd13
    rw [singleFullTrace_eq_cons2_ring p pid a hz0 hz1]
  rw [avgPaths1_ite_eq_pSum E, hcongr, sum_zeroPrefixFullProb_eq]
  have hsum_nn : 0 ≤ ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .ON_P M * H M :=
    Finset.sum_nonneg fun M _ => mul_nonneg (ringTailProb_nonneg 7 .ON_P M) (hG_nn _)
  have h250 : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
  calc pSum E (fun a => H (packRingTrace 7 (remTrace p (pathOf p pid) a 10 39) (termOn p (pathOf p pid) a))) /
          ((2 ^ 50 : ℕ) : ℚ)
      ≤ ((pCard E : ℚ) * ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .ON_P M * H M) /
          ((2 ^ 50 : ℕ) : ℚ) := div_le_div_of_nonneg_right hdom h250
    _ = ((pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) *
          ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .ON_P M * H M := mul_div_right_comm _ _ _
    _ ≤ (1 / 2048 : ℚ) * ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .ON_P M * H M :=
          mul_le_mul_of_nonneg_right (pCard_index10_le_2pow39 p w) hsum_nn

open Classical in
/-- Single-donor full-trace domination for a `δ = ±3` hit at layer `10`:
prefix masks `b = 0, 1` vanish and ring blocks `b = 2..9` are dominated by `.C4_1`. -/
theorem single_layer10_delta3_fullTrace_dom (p : Pos) (pid : PathID) {w : ℕ} {y : ℤ}
    (hy : targets3 y)
    (hdel : ∀ a : PathID, (pathOf p a).index 10 = w →
      delta (pathOf p a) (pathOf p pid) 10 = y % (RING_M : ℤ))
    (G : FullTrace → ℚ) (hG_nn : ∀ T, 0 ≤ G T)
    (hG_mono : ∀ T1 T2, fullTraceLe T1 T2 → G T1 ≤ G T2) :
    avgPaths1 (fun a => if (pathOf p a).index 10 = w then G (singleFullTrace p pid a) else 0) ≤
      (1 / 2048 : ℚ) * ∑ T : FullTrace, zeroPrefixFullProb .C4_1 T * G T := by
  let E : PathID → Prop := fun a => (pathOf p a).index 10 = w
  have hEpre : ∀ a b, (splitPath 11 (by decide) a).1 = (splitPath 11 (by decide) b).1 → (E a ↔ E b) := by
    intro a b hab
    have hidx := pathOf_index_depends_prefix p 11 (by decide) hab (l := 10) (by decide)
    simp only [E, hidx]
  let H : (Fin 8 → Fin 32 × Fin 32) → ℚ := fun M => G (cons2TraceLoc (0, 0) (0, 0) M)
  have hGtr : MonoG 39 (fun tr b => H (packRingTrace 7 tr b)) := by
    refine ⟨fun tr b => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => ?_⟩
    by_cases h0 : b.val = 0
    · simp only [cons2TraceLoc, h0, ↓reduceDIte]; exact mask2Le_refl _
    · by_cases h1 : b.val = 1
      · simp only [cons2TraceLoc, h1, ↓reduceDIte]; exact mask2Le_refl _
      · simp only [cons2TraceLoc, h0, h1, ↓reduceDIte]
        exact packRingTrace_mono 7 ht hb ⟨b.val - 2, by omega⟩
  have hdom := single_layer_dom_reset3_c41 p (pathOf p pid) (l₀ := 10) (rem := 39)
    (by decide) rfl hy E hEpre hdel (fun tr b => H (packRingTrace 7 tr b)) hGtr
  have hu10 : uOf 10 = 0 := rfl
  rw [hu10, chainEval_39_eq_ringBlocks .C4_1 H] at hdom
  have hcongr : pSum E (fun a => G (singleFullTrace p pid a)) =
      pSum E (fun a => H (packRingTrace 7 (remTrace p (pathOf p pid) a 10 39) (termOn p (pathOf p pid) a))) := by
    refine pSum_congr fun a ha => ?_
    have hd13 : delta (pathOf p a) (pathOf p pid) 10 = (1 : ℤ) % (RING_M : ℤ) ∨
        delta (pathOf p a) (pathOf p pid) 10 = (-1 : ℤ) % (RING_M : ℤ) ∨
        delta (pathOf p a) (pathOf p pid) 10 = (3 : ℤ) % (RING_M : ℤ) ∨
        delta (pathOf p a) (pathOf p pid) 10 = (-3 : ℤ) % (RING_M : ℤ) := by
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (hdel a ha)))
      · exact Or.inr (Or.inr (Or.inr (hdel a ha)))
    obtain ⟨hz0, hz1⟩ := layer10_delta13_prefix_zero p pid a hd13
    rw [singleFullTrace_eq_cons2_ring p pid a hz0 hz1]
  rw [avgPaths1_ite_eq_pSum E, hcongr, sum_zeroPrefixFullProb_eq]
  have hsum_nn : 0 ≤ ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .C4_1 M * H M :=
    Finset.sum_nonneg fun M _ => mul_nonneg (ringTailProb_nonneg 7 .C4_1 M) (hG_nn _)
  have h250 : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
  calc pSum E (fun a => H (packRingTrace 7 (remTrace p (pathOf p pid) a 10 39) (termOn p (pathOf p pid) a))) /
          ((2 ^ 50 : ℕ) : ℚ)
      ≤ ((pCard E : ℚ) * ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .C4_1 M * H M) /
          ((2 ^ 50 : ℕ) : ℚ) := div_le_div_of_nonneg_right hdom h250
    _ = ((pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) *
          ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .C4_1 M * H M := mul_div_right_comm _ _ _
    _ ≤ (1 / 2048 : ℚ) * ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 .C4_1 M * H M :=
          mul_le_mul_of_nonneg_right (pCard_index10_le_2pow39 p w) hsum_nn

private theorem avgPaths_event_eq_sum_fullTrace {q : ℕ} (p : Pos) (pid : PathID)
    (P : Fin q → PathID → Prop) [∀ i, DecidablePred (P i)]
    (F : (Fin q → FullTrace) → ℚ) :
    avgPaths q (fun ps => if (∀ i, P i (ps i)) then F (fun i => singleFullTrace p pid (ps i)) else 0) =
      ∑ Ts : Fin q → FullTrace,
        (∏ i : Fin q,
          (pCard (fun a => P i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) *
          F Ts := by
  unfold avgPaths
  have hfib :
      (∑ ps : Fin q → PathID,
        if (∀ i, P i (ps i)) then F (fun i => singleFullTrace p pid (ps i)) else 0) =
      ∑ Ts : Fin q → FullTrace,
        ((Finset.univ.filter fun ps : Fin q → PathID =>
          (∀ i, P i (ps i)) ∧ (fun i => singleFullTrace p pid (ps i)) = Ts).card : ℚ) * F Ts := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ps : Fin q → PathID => fun i => singleFullTrace p pid (ps i))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun Ts _ => ?_
    have hfilt :
        ((Finset.univ.filter fun ps : Fin q → PathID => ∀ i, P i (ps i)).filter
          fun ps => (fun i => singleFullTrace p pid (ps i)) = Ts) =
        Finset.univ.filter fun ps : Fin q → PathID =>
          (∀ i, P i (ps i)) ∧ (fun i => singleFullTrace p pid (ps i)) = Ts := by
      ext ps; simp
    rw [hfilt, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ps hps => ?_
    rw [(Finset.mem_filter.mp hps).2.2]
  have hcard : ∀ Ts : Fin q → FullTrace,
      (Finset.univ.filter fun ps : Fin q → PathID =>
        (∀ i, P i (ps i)) ∧ (fun i => singleFullTrace p pid (ps i)) = Ts).card =
      ∏ i : Fin q, pCard (fun a => P i a ∧ singleFullTrace p pid a = Ts i) := by
    intro Ts
    have heq :
        (Finset.univ.filter fun ps : Fin q → PathID =>
          (∀ i, P i (ps i)) ∧ (fun i => singleFullTrace p pid (ps i)) = Ts) =
        Fintype.piFinset fun i : Fin q =>
          pFinset (fun a => P i a ∧ singleFullTrace p pid a = Ts i) := by
      ext ps
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, mem_pFinset,
        funext_iff]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [heq, Fintype.card_piFinset]
    simp only [pCard_def]
  rw [hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun Ts _ => ?_
  rw [hcard Ts, Nat.cast_prod, mul_div_right_comm]
  refine congrArg (· * F Ts) ?_
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem sum_fullTrace_cond_eq_avgPaths1 (p : Pos) (pid : PathID)
    (P : PathID → Prop) [DecidablePred P] (G : FullTrace → ℚ) :
    (∑ T : FullTrace,
      ((pCard (fun a => P a ∧ singleFullTrace p pid a = T) : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) * G T) =
    avgPaths1 (fun a => if P a then G (singleFullTrace p pid a) else 0) := by
  rw [avgPaths1_ite_eq_pSum P (fun a => G (singleFullTrace p pid a)), pSum_eq_sum P]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PathID => singleFullTrace p pid a)
    (fun _ _ => Finset.mem_univ _), Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hfilt :
      ((Finset.univ.filter P).filter fun a : PathID => singleFullTrace p pid a = T) =
      pFinset (fun a => P a ∧ singleFullTrace p pid a = T) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pFinset]
  rw [hfilt]
  have hconst : ∀ a ∈ pFinset (fun a => P a ∧ singleFullTrace p pid a = T),
      G (singleFullTrace p pid a) = G T := fun a ha => congrArg G (mem_pFinset.mp ha).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← pCard_def, mul_div_right_comm]

private theorem avgPaths1_eq_sum_realFullProb (p : Pos) (pid : PathID) (G : FullTrace → ℚ) :
    avgPaths1 (fun a => G (singleFullTrace p pid a)) =
      ∑ T : FullTrace, realFullProb p pid T * G T := by
  unfold avgPaths1 realFullProb
  rw [← Finset.sum_fiberwise_of_maps_to (g := singleFullTrace p pid) (fun _ _ => Finset.mem_univ _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hconst : ∀ a ∈ Finset.univ.filter (fun a : PathID => singleFullTrace p pid a = T),
      G (singleFullTrace p pid a) = G T := fun a ha => congrArg G (Finset.mem_filter.mp ha).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
  push_cast
  rfl

open Classical in
/-- **General Coupled Layer-10 `bothDirect` Bound**:
For ANY permutation-invariant, monotone (`fullTraceLe`), non-negative `F : (Fin q → FullTrace) → ℚ`,
bounds `bothDirect` at `(10, r.sibling 9)` by `q * (q - 1) * (1 / 2048)^2` times the exact
coupled expectation with donor `0` in `zeroPrefixFullProb .ON_P`, donor `1` in
`zeroPrefixFullProb .C4_1`, and the `q - 2` free donors in `seamFullProb`. -/
theorem avgPaths_layer10_bothDirect_general_le {q : ℕ} (hq2 : 2 ≤ q) (p : Pos) (pid : PathID)
    (F : (Fin q → FullTrace) → ℚ)
    (hF_nn : ∀ Ts, 0 ≤ F Ts)
    (hF_mono : ∀ Ts1 Ts2, (∀ d, fullTraceLe (Ts1 d) (Ts2 d)) → F Ts1 ≤ F Ts2)
    (hF_perm : ∀ (σ : Equiv.Perm (Fin q)) (Ts : Fin q → FullTrace), F (Ts ∘ σ) = F Ts) :
    avgPaths q (fun ps =>
        if bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9)
        then F (fun d => singleFullTrace p pid (ps d)) else 0) ≤
      ((q * (q - 1) : ℕ) : ℚ) * (1 / 2048 : ℚ) ^ 2 *
        ∑ Ts : Fin q → FullTrace,
          (zeroPrefixFullProb .ON_P (Ts ⟨0, by omega⟩) * zeroPrefixFullProb .C4_1 (Ts ⟨1, by omega⟩) *
            ∏ j : Fin (q - 2), seamFullProb (Ts ⟨j.val + 2, by omega⟩)) * F Ts := by
  let r := pathOf p pid
  let v := r.sibling 9
  have hv : v < RING_M := by
    have hlt := r.sibling_lt 9
    have hw : width (9 + 1) = 2048 := by decide
    have : 2048 < RING_M := by decide
    omega
  -- Order the two external parents as `(w1, w3)` where `w1` has `δ = ±1` and `w3` has `δ = ±3`.
  let w1 : ℕ := if r.branch 9 then jump 10 v else prev 10 v
  let w3 : ℕ := if r.branch 9 then prev 10 v else jump 10 v
  have hw1_ne_w3 : w1 ≠ w3 := by
    have hne := combRing.external_parents_ne 10 hv
    dsimp only [w1, w3]
    cases r.branch 9
    · exact hne
    · exact hne.symm
  have hbd_iff : ∀ S : Set Route,
      bothDirect S 10 v ↔ onPath S 10 w1 ∧ onPath S 10 w3 := by
    intro S
    unfold bothDirect
    dsimp only [w1, w3]
    cases r.branch 9
    · simp
    · simp [and_comm]
  have hdel1 : ∀ a : PathID, (pathOf p a).index 10 = w1 →
      delta (pathOf p a) r 10 = (if r.branch 9 then (-1 : ℤ) else 1) % (RING_M : ℤ) := by
    intro a ha
    have hiff := bothDirect_delta_iff (pathOf p a) r (l := 9) le_rfl
    cases hb : r.branch 9
    · simp only [w1, hb, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      exact (hiff.1 hb).1.mp ha
    · simp only [w1, hb, ↓reduceIte] at ha ⊢
      exact (hiff.2 hb).2.mp ha
  have hdel3 : ∀ a : PathID, (pathOf p a).index 10 = w3 →
      delta (pathOf p a) r 10 = (if r.branch 9 then (-3 : ℤ) else 3) % (RING_M : ℤ) := by
    intro a ha
    have hiff := bothDirect_delta_iff (pathOf p a) r (l := 9) le_rfl
    cases hb : r.branch 9
    · simp only [w3, hb, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      exact (hiff.1 hb).2.mp ha
    · simp only [w3, hb, ↓reduceIte] at ha ⊢
      exact (hiff.2 hb).1.mp ha
  let P0 : Fin q → PathID → Prop := fun i a =>
    if i.val = 0 then (pathOf p a).index 10 = w1
    else if i.val = 1 then (pathOf p a).index 10 = w3
    else True
  -- Pointwise union over all ordered pairs `f : Fin 2 ↪ Fin q`.
  let Gf (f : Fin 2 ↪ Fin q) (ps : Fin q → PathID) : ℚ :=
    if (pathOf p (ps (f 0))).index 10 = w1 ∧ (pathOf p (ps (f 1))).index 10 = w3
    then F (fun d => singleFullTrace p pid (ps d)) else 0
  have hpt : ∀ ps : Fin q → PathID,
      (if bothDirect (pathSet p ps) 10 v then F (fun d => singleFullTrace p pid (ps d)) else 0) ≤
      ∑ f : Fin 2 ↪ Fin q, Gf f ps := by
    intro ps
    by_cases hbd : bothDirect (pathSet p ps) 10 v
    · rw [if_pos hbd]
      rw [hbd_iff] at hbd
      obtain ⟨⟨_, ⟨d0, rfl⟩, h0⟩, ⟨_, ⟨d1, rfl⟩, h1⟩⟩ := hbd
      have hne : d0 ≠ d1 := by rintro rfl; exact hw1_ne_w3 (h0.symm.trans h1)
      let emb : Fin 2 ↪ Fin q :=
        ⟨fun j => if j.val = 0 then d0 else d1, fun i j he => by
          fin_cases i <;> fin_cases j <;> simp at he ⊢
          · exact (hne he).elim
          · exact (hne he.symm).elim⟩
      have hterm : Gf emb ps = F (fun d => singleFullTrace p pid (ps d)) := by
        simp [Gf, emb, h0, h1]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun g => Gf g ps)
        (fun g _ => by dsimp only [Gf]; split_ifs <;> [exact hF_nn _; exact le_rfl])
        (Finset.mem_univ emb)
    · rw [if_neg hbd]
      refine Finset.sum_nonneg fun g _ => ?_
      dsimp only [Gf]
      split_ifs
      · exact hF_nn _
      · exact le_rfl
  -- Every embedding `f : Fin 2 ↪ Fin q` gives the same `avgPaths` by permutation invariance!
  have hperm_eq : ∀ f : Fin 2 ↪ Fin q,
      avgPaths q (Gf f) =
      avgPaths q (fun ps => if (∀ i, P0 i (ps i)) then F (fun d => singleFullTrace p pid (ps d)) else 0) := by
    intro f
    -- Extend `f : Fin 2 ↪ Fin q` to a permutation `σ : Equiv.Perm (Fin q)` with `σ 0 = f 0`, `σ 1 = f 1`.
    let σFun : Fin q → Fin q := fun i =>
      if h0 : i.val = 0 then f 0
      else if h1 : i.val = 1 then f 1
      else (remEquiv f ⟨i.val - 2, by omega⟩).val
    have hσ_inj : Function.Injective σFun := by
      intro a b hab
      dsimp only [σFun] at hab
      split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1' ha1' hb0''
      · exact Fin.ext (ha0.trans hb0.symm)
      · exact absurd (f.injective hab) (by decide)
      · exact absurd ⟨0, hab⟩ (remEquiv f _).property
      · exact absurd (f.injective hab) (by decide)
      · exact Fin.ext (ha1.trans hb1'.symm)
      · exact absurd ⟨1, hab⟩ (remEquiv f _).property
      · exact absurd ⟨0, hab.symm⟩ (remEquiv f _).property
      · exact absurd ⟨1, hab.symm⟩ (remEquiv f _).property
      · have hsub : (⟨a.val - 2, by omega⟩ : Fin (q - 2)) = ⟨b.val - 2, by omega⟩ :=
          (remEquiv f).injective (Subtype.ext hab)
        have hval := congrArg Fin.val hsub
        simp only at hval
        exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin q) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    have hσ0 : σ ⟨0, by omega⟩ = f 0 := by simp [σ, σFun]
    have hσ1 : σ ⟨1, by omega⟩ = f 1 := by simp [σ, σFun]
    let ePs : (Fin q → PathID) ≃ (Fin q → PathID) :=
      { toFun := fun ps d => ps (σ.symm d)
        invFun := fun ps d => ps (σ d)
        left_inv := fun ps => by funext d; simp
        right_inv := fun ps => by funext d; simp }
    unfold avgPaths
    congr 1
    rw [← ePs.sum_comp]
    refine Finset.sum_congr rfl fun ps _ => ?_
    have he0 : ePs ps (f 0) = ps ⟨0, by omega⟩ := by
      dsimp only [ePs, Equiv.coe_fn_mk]
      rw [← hσ0, σ.symm_apply_apply]
    have he1 : ePs ps (f 1) = ps ⟨1, by omega⟩ := by
      dsimp only [ePs, Equiv.coe_fn_mk]
      rw [← hσ1, σ.symm_apply_apply]
    have hcond :
        ((pathOf p (ePs ps (f 0))).index 10 = w1 ∧ (pathOf p (ePs ps (f 1))).index 10 = w3) ↔
        (∀ i : Fin q, P0 i (ps i)) := by
      rw [he0, he1]
      constructor
      · intro ⟨h0, h1⟩ i
        dsimp only [P0]
        split_ifs with hi0 hi1
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rwa [this]
        · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rwa [this]
      · intro hall
        exact ⟨by simpa [P0] using hall ⟨0, by omega⟩, by simpa [P0] using hall ⟨1, by omega⟩⟩
    have hFeq : F (fun d => singleFullTrace p pid (ePs ps d)) =
        F (fun d => singleFullTrace p pid (ps d)) :=
      hF_perm σ.symm (fun d => singleFullTrace p pid (ps d))
    simp only [Gf, hcond, hFeq]
  -- Bound the canonical term via `hybrid_hetero_dom_pub`!
  let μ₁ : Fin q → FullTrace → ℚ := fun i T =>
    (pCard (fun a => P0 i a ∧ singleFullTrace p pid a = T) : ℚ) / ((2 ^ 50 : ℕ) : ℚ)
  let μ₂ : Fin q → FullTrace → ℚ := fun i T =>
    if i.val = 0 then (1 / 2048 : ℚ) * zeroPrefixFullProb .ON_P T
    else if i.val = 1 then (1 / 2048 : ℚ) * zeroPrefixFullProb .C4_1 T
    else seamFullProb T
  have hcanon :
      avgPaths q (fun ps => if (∀ i, P0 i (ps i)) then F (fun d => singleFullTrace p pid (ps d)) else 0) ≤
      (1 / 2048 : ℚ) ^ 2 *
        ∑ Ts : Fin q → FullTrace,
          (zeroPrefixFullProb .ON_P (Ts ⟨0, by omega⟩) * zeroPrefixFullProb .C4_1 (Ts ⟨1, by omega⟩) *
            ∏ j : Fin (q - 2), seamFullProb (Ts ⟨j.val + 2, by omega⟩)) * F Ts := by
    rw [avgPaths_event_eq_sum_fullTrace p pid P0 F]
    have hdom := hybrid_hetero_dom_pub fullTraceLe fullTraceLe_refl μ₁ μ₂
      (fun i T => div_nonneg (Nat.cast_nonneg _) (by positivity))
      (fun i T => by
        dsimp only [μ₂]
        split_ifs
        · exact mul_nonneg (by norm_num) (zeroPrefixFullProb_nonneg .ON_P T)
        · exact mul_nonneg (by norm_num) (zeroPrefixFullProb_nonneg .C4_1 T)
        · exact seamFullProb_nonneg T)
      (fun i G hG_nn hG_mono => by
        rw [show (∑ x : FullTrace, μ₁ i x * G x) =
            avgPaths1 (fun a => if P0 i a then G (singleFullTrace p pid a) else 0) from
            sum_fullTrace_cond_eq_avgPaths1 p pid (P0 i) G]
        dsimp only [P0, μ₂]
        split_ifs with hi0 hi1
        · have hyt : targets (if r.branch 9 then (-1 : ℤ) else 1) := by
            cases r.branch 9 <;> simp [targets]
          simpa only [Finset.mul_sum, mul_assoc] using
            single_layer10_delta1_fullTrace_dom p pid hyt hdel1 G hG_nn hG_mono
        · have hyt : targets3 (if r.branch 9 then (-3 : ℤ) else 3) := by
            cases r.branch 9 <;> simp [targets3]
          simpa only [Finset.mul_sum, mul_assoc] using
            single_layer10_delta3_fullTrace_dom p pid hyt hdel3 G hG_nn hG_mono
        · rw [avgPaths1_eq_sum_realFullProb p pid G]
          exact single_fullTrace_dom p pid G hG_nn hG_mono)
      F hF_nn hF_mono
    refine hdom.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Ts _ => ?_
    have hprod : (∏ i : Fin q, μ₂ i (Ts i)) =
        (1 / 2048 : ℚ) ^ 2 *
          (zeroPrefixFullProb .ON_P (Ts ⟨0, by omega⟩) * zeroPrefixFullProb .C4_1 (Ts ⟨1, by omega⟩) *
            ∏ j : Fin (q - 2), seamFullProb (Ts ⟨j.val + 2, by omega⟩)) := by
      let i0 : Fin q := ⟨0, by omega⟩
      let i1 : Fin q := ⟨1, by omega⟩
      have hne01 : i1 ≠ i0 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i1⟩)]
      have hm0 : μ₂ i0 (Ts i0) = (1 / 2048 : ℚ) * zeroPrefixFullProb .ON_P (Ts ⟨0, by omega⟩) := by
        simp [μ₂, i0]
      have hm1 : μ₂ i1 (Ts i1) = (1 / 2048 : ℚ) * zeroPrefixFullProb .C4_1 (Ts ⟨1, by omega⟩) := by
        simp [μ₂, i1]
      have hrest :
          (∏ i ∈ (Finset.univ.erase i0).erase i1, μ₂ i (Ts i)) =
          ∏ j : Fin (q - 2), seamFullProb (Ts ⟨j.val + 2, by omega⟩) := by
        refine Finset.prod_bij (fun i hi => ⟨i.val - 2, by
            have h1 := (Finset.mem_erase.mp hi).1
            have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hv1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
            have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
            have := i.isLt
            omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb he => by
            have ha1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
            have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
            have hb1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
            have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
            have hv := congrArg Fin.val he
            simp only at hv
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.val + 2, by have := j.isLt; omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [i1] at hv; omega,
              Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [i0] at hv; omega,
                Finset.mem_univ _⟩⟩,
            Fin.ext (by simp)⟩)
          (fun i hi => by
            have h1 : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have h0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
            have := i.isLt
            have hidx : (⟨i.val - 2 + 2, by omega⟩ : Fin q) = i := Fin.ext (by simp; omega)
            simp [μ₂, h0, h1, hidx])
      rw [hm0, hm1, hrest]; ring
    rw [hprod]; ring
  have hdesc2 : q.descFactorial 2 = q * (q - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      mul_one, Nat.mul_comm]
  calc avgPaths q (fun ps =>
          if bothDirect (pathSet p ps) 10 v then F (fun d => singleFullTrace p pid (ps d)) else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin 2 ↪ Fin q, Gf f ps) := avgPaths_mono q hpt
    _ = ∑ f : Fin 2 ↪ Fin q, avgPaths q (Gf f) := avgPaths_sum q Finset.univ _
    _ = ∑ _f : Fin 2 ↪ Fin q,
          avgPaths q (fun ps => if (∀ i, P0 i (ps i)) then F (fun d => singleFullTrace p pid (ps d)) else 0) :=
        Finset.sum_congr rfl fun f _ => hperm_eq f
    _ ≤ ∑ _f : Fin 2 ↪ Fin q,
          (1 / 2048 : ℚ) ^ 2 *
            ∑ Ts : Fin q → FullTrace,
              (zeroPrefixFullProb .ON_P (Ts ⟨0, by omega⟩) * zeroPrefixFullProb .C4_1 (Ts ⟨1, by omega⟩) *
                ∏ j : Fin (q - 2), seamFullProb (Ts ⟨j.val + 2, by omega⟩)) * F Ts :=
        Finset.sum_le_sum fun _ _ => hcanon
    _ = ((q * (q - 1) : ℕ) : ℚ) * (1 / 2048 : ℚ) ^ 2 *
          ∑ Ts : Fin q → FullTrace,
            (zeroPrefixFullProb .ON_P (Ts ⟨0, by omega⟩) * zeroPrefixFullProb .C4_1 (Ts ⟨1, by omega⟩) *
              ∏ j : Fin (q - 2), seamFullProb (Ts ⟨j.val + 2, by omega⟩)) * F Ts := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, hdesc2, nsmul_eq_mul, mul_assoc]

/-! #### Specialization to `blockPayoffDirectWithBit1_4` (forcing `mc₁` bit 4 = `true`) -/

open Classical in
/-- Direct cut mask with coordinate `(b = 1, u = 4)` (layer 9, `r.sibling 9`) forced to `true`. -/
noncomputable def mcDirectWithBit1_4 {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) : Bool :=
  mcDirect p pid ps b u || decide (b.val = 1 ∧ u.val = 4)

/-- Block payoff using `mcDirectWithBit1_4` (identical to `blockPayoffDirect` on `b ≠ 1`,
and forcing bit 4 of `mc` on `b = 1`). -/
noncomputable def blockPayoffDirectWithBit1_4 {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) : ℚ :=
  avgK q (fun X => (cdf5 (blockHeight (mcDirectWithBit1_4 p pid ps b) (dOf p pid ps b) X) : ℚ) /
    (rankCount : ℚ))

/-- Exact 1-block coverage expectation with bit 4 (`u = 4`) of `mc` forced to `true`. -/
def blockCovExactBit4 {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) : ℚ :=
  Mean.avgK q (fun X => (cdf5 (Mean.blockHeight (fun u => donorsMc (fun d => (ms d).1) u || decide (u.val = 4))
    (donorsD (fun d => (ms d).2)) X) : ℚ) / (rankCount : ℚ))

theorem blockCovExactBit4_nonneg {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    0 ≤ blockCovExactBit4 ms := by
  unfold blockCovExactBit4 Mean.avgK
  exact div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
    (by positivity)

theorem blockCovExactBit4_mono {q : ℕ} {ms1 ms2 : Fin q → Fin 32 × Fin 32}
    (h : ∀ d, mask2Le (ms1 d) (ms2 d)) :
    blockCovExactBit4 ms1 ≤ blockCovExactBit4 ms2 := by
  unfold blockCovExactBit4
  refine Mean.cdf5_avgK_mono _ _ _ _ ?_ ?_
  · intro u hu
    rw [Bool.or_eq_true] at hu ⊢
    rcases hu with hd | h4
    · left
      rw [donorsMc, decide_eq_true_eq] at hd ⊢
      obtain ⟨d, hdd⟩ := hd
      exact ⟨d, (h d).1 u hdd⟩
    · exact Or.inr h4
  · intro u _ d hd
    rw [donorsD, Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_univ _, (h d).2 u hd.2⟩

theorem blockCovExactBit4_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (ms : Fin q → Fin 32 × Fin 32) :
    blockCovExactBit4 (ms ∘ σ) = blockCovExactBit4 ms := by
  unfold blockCovExactBit4 Mean.avgK
  congr 1
  let e : (Fin q → Fin rankCount) ≃ (Fin q → Fin rankCount) :=
    Equiv.arrowCongr σ.symm (Equiv.refl (Fin rankCount))
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hbh : Mean.blockHeight (fun u => donorsMc (fun d => ((ms ∘ σ) d).1) u || decide (u.val = 4))
      (donorsD (fun d => ((ms ∘ σ) d).2)) (fun d => Mean.wordVec (e x d)) =
      Mean.blockHeight (fun u => donorsMc (fun d => (ms d).1) u || decide (u.val = 4))
        (donorsD (fun d => (ms d).2)) (fun d => Mean.wordVec (x d)) := by
    funext u
    have hmc : donorsMc (fun d => ((ms ∘ σ) d).1) u = donorsMc (fun d => (ms d).1) u := by
      simp only [donorsMc, Function.comp_apply]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨d, hd⟩ => ⟨σ d, hd⟩, fun ⟨d, hd⟩ => ⟨σ.symm d, by simpa using hd⟩⟩
    unfold Mean.blockHeight
    simp only [hmc]
    split_ifs
    · rfl
    · refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun d hd => ?_
        rw [donorsD, Finset.mem_filter] at hd
        have hmem : σ d ∈ donorsD (fun d => (ms d).2) u := by
          rw [donorsD, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hd.2⟩
        have hle := Finset.le_sup (f := fun i => (Mean.wordVec (x i) u).val + 1) hmem
        simpa [e] using hle
      · refine Finset.sup_le fun d hd => ?_
        rw [donorsD, Finset.mem_filter] at hd
        have hmem : σ.symm d ∈ donorsD (fun d => ((ms ∘ σ) d).2) u := by
          rw [donorsD, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hd.2⟩
        have hle := Finset.le_sup (f := fun i => (Mean.wordVec (e x i) u).val + 1) hmem
        simpa [e] using hle
  dsimp only
  rw [hbh]

theorem blockPayoffDirectWithBit1_4_eq {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) :
    blockPayoffDirectWithBit1_4 p pid ps b =
      if b.val = 1 then blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) b)
      else blockCovExact (fun d => singleBlockMask p pid (ps d) b) := by
  unfold blockPayoffDirectWithBit1_4 blockCovExactBit4 blockCovExact
  have hd : dOf p pid ps b = donorsD (fun d => (singleBlockMask p pid (ps d) b).2) :=
    (donorsD_eq_dOf p pid ps b).symm
  have hmc0 : mcDirect p pid ps b = donorsMc (fun d => (singleBlockMask p pid (ps d) b).1) :=
    (donorsMc_eq_mcDirect p pid ps b).symm
  split_ifs with hb1
  · have hmc : mcDirectWithBit1_4 p pid ps b =
        fun u => donorsMc (fun d => (singleBlockMask p pid (ps d) b).1) u || decide (u.val = 4) := by
      funext u
      simp [mcDirectWithBit1_4, hmc0, hb1]
    rw [hd, hmc]; rfl
  · have hmc : mcDirectWithBit1_4 p pid ps b = donorsMc (fun d => (singleBlockMask p pid (ps d) b).1) := by
      funext u
      simp [mcDirectWithBit1_4, hmc0, hb1]
    rw [hd, hmc]; rfl

/-- Exact `pid`-independent seam-renewal expectation for `bothDirect` at `(10, r.sibling 9)`:
2 fixed opposite-root donors (`(0,0)` on `b = 0, 1`, entering ring at `.ON_P` and `.C4_1`),
`q - 2` free i.i.d. donors, and bit 4 of `mc₁` forced to `true`. -/
def seamLayer10BothDirectExact (q : ℕ) : ℚ :=
  if hq2 : 2 ≤ q then
    ∑ cs : Fin (q - 2) → Fin 12, (∏ j : Fin (q - 2), divWeight (cs j)) *
      (blockCovExact (fun d : Fin q =>
          if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
       blockCovExactBit4 (fun d : Fin q =>
          if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩)) *
       ∑ xs2 : Fin q → BlockOut,
         (blockProb .ON_P (xs2 ⟨0, by omega⟩) * blockProb .C4_1 (xs2 ⟨1, by omega⟩) *
           ∏ j : Fin (q - 2), b2Prob (cs j) (xs2 ⟨j.val + 2, by omega⟩)) *
         (blockCovExact (fun d => (xs2 d).2) * ringMultiVal 6 (fun d => (xs2 d).1)))
  else 0

private theorem sum_layer10_bothDirect_eq_seamExact {q : ℕ} (hq2 : 2 ≤ q) :
    (∑ Ts : Fin q → FullTrace,
      (zeroPrefixFullProb .ON_P (Ts ⟨0, by omega⟩) * zeroPrefixFullProb .C4_1 (Ts ⟨1, by omega⟩) *
        ∏ j : Fin (q - 2), seamFullProb (Ts ⟨j.val + 2, by omega⟩)) *
      (∏ b : Fin 10, if b.val = 1 then blockCovExactBit4 (fun d => Ts d b)
                     else blockCovExact (fun d => Ts d b))) =
    seamLayer10BothDirectExact q := by
  let eT : (Fin q → Fin 32 × Fin 32) × (Fin q → Fin 32 × Fin 32) ×
      (Fin q → Fin 8 → Fin 32 × Fin 32) ≃ (Fin q → FullTrace) :=
    { toFun := fun p d => cons2TraceLoc (p.1 d) (p.2.1 d) (p.2.2 d)
      invFun := fun Ts => (fun d => Ts d 0, fun d => Ts d 1, fun d j => Ts d ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨m0, m1, M⟩ => by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · funext d j; simp [cons2TraceLoc]
      right_inv := fun Ts => by
        funext d b
        rcases b with ⟨bv, hbv⟩
        match bv with
        | 0 => rfl
        | 1 => rfl
        | k + 2 => simp [cons2TraceLoc] }
  rw [← eT.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hprod10 : ∀ m0 m1 M,
      (∏ b : Fin 10, if b.val = 1 then blockCovExactBit4 (fun d => eT (m0, m1, M) d b)
                     else blockCovExact (fun d => eT (m0, m1, M) d b)) =
      blockCovExact m0 * blockCovExactBit4 m1 * ∏ j : Fin 8, blockCovExact (fun d => M d j) := by
    intro m0 m1 M
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 : (0 : Fin 10).val ≠ 1 := by decide
    have h1 : (Fin.succ (0 : Fin 9)).val = 1 := by decide
    simp only [h0, ↓reduceIte, h1]
    have hrest :
        (∏ j : Fin 8, if (Fin.succ (Fin.succ j)).val = 1
          then blockCovExactBit4 (fun d => eT (m0, m1, M) d (Fin.succ (Fin.succ j)))
          else blockCovExact (fun d => eT (m0, m1, M) d (Fin.succ (Fin.succ j)))) =
        ∏ j : Fin 8, blockCovExact (fun d => M d j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne : (Fin.succ (Fin.succ j)).val ≠ 1 := by simp
      rw [if_neg hne]
      exact congrArg blockCovExact (funext fun d => by simp [eT, cons2TraceLoc])
    rw [hrest, mul_assoc]
    rfl
  simp_rw [hprod10]
  -- Expand each `seamFullProb` as sum over `c : Fin 12` and swap sums!
  have hwt : ∀ m0 m1 M,
      zeroPrefixFullProb .ON_P (eT (m0, m1, M) ⟨0, by omega⟩) *
        zeroPrefixFullProb .C4_1 (eT (m0, m1, M) ⟨1, by omega⟩) *
        (∏ j : Fin (q - 2), seamFullProb (eT (m0, m1, M) ⟨j.val + 2, by omega⟩)) =
      ∑ cs : Fin (q - 2) → Fin 12,
        if m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
           m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
        then (∏ j : Fin (q - 2), divWeight (cs j)) *
          (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
            ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))
        else 0 := by
    intro m0 m1 M
    have hzp0 : zeroPrefixFullProb .ON_P (eT (m0, m1, M) ⟨0, by omega⟩) =
        if m0 ⟨0, by omega⟩ = (0, 0) ∧ m1 ⟨0, by omega⟩ = (0, 0)
        then ringTailProb 7 .ON_P (M ⟨0, by omega⟩) else 0 := by
      unfold zeroPrefixFullProb
      have he0 : eT (m0, m1, M) ⟨0, by omega⟩ 0 = m0 ⟨0, by omega⟩ := rfl
      have he1 : eT (m0, m1, M) ⟨0, by omega⟩ 1 = m1 ⟨0, by omega⟩ := rfl
      have heM : (fun j : Fin 8 => eT (m0, m1, M) ⟨0, by omega⟩ ⟨j.val + 2, by omega⟩) = M ⟨0, by omega⟩ := by
        funext j; simp [eT, cons2TraceLoc]
      simp only [he0, he1, heM]
    have hzp1 : zeroPrefixFullProb .C4_1 (eT (m0, m1, M) ⟨1, by omega⟩) =
        if m0 ⟨1, by omega⟩ = (0, 0) ∧ m1 ⟨1, by omega⟩ = (0, 0)
        then ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) else 0 := by
      unfold zeroPrefixFullProb
      have he0 : eT (m0, m1, M) ⟨1, by omega⟩ 0 = m0 ⟨1, by omega⟩ := rfl
      have he1 : eT (m0, m1, M) ⟨1, by omega⟩ 1 = m1 ⟨1, by omega⟩ := rfl
      have heM : (fun j : Fin 8 => eT (m0, m1, M) ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩) = M ⟨1, by omega⟩ := by
        funext j; simp [eT, cons2TraceLoc]
      simp only [he0, he1, heM]
    have hsf : ∀ j : Fin (q - 2),
        seamFullProb (eT (m0, m1, M) ⟨j.val + 2, by omega⟩) =
        ∑ c : Fin 12,
          if m0 ⟨j.val + 2, by omega⟩ = b0Mask c ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask c
          then divWeight c * seamTailProb c (M ⟨j.val + 2, by omega⟩) else 0 := by
      intro j
      unfold seamFullProb
      refine Finset.sum_congr rfl fun c _ => ?_
      have he0 : eT (m0, m1, M) ⟨j.val + 2, by omega⟩ ⟨0, by decide⟩ = m0 ⟨j.val + 2, by omega⟩ := rfl
      have he1 : eT (m0, m1, M) ⟨j.val + 2, by omega⟩ ⟨1, by decide⟩ = m1 ⟨j.val + 2, by omega⟩ := rfl
      have heM : (fun k : Fin 8 => eT (m0, m1, M) ⟨j.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩) =
          M ⟨j.val + 2, by omega⟩ := by
        funext k; simp [eT, cons2TraceLoc]
      simp only [he0, he1, heM]
    rw [hzp0, hzp1]
    simp_rw [hsf]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cs _ => ?_
    have hiff :
        (m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
         m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))) ↔
        ((m0 ⟨0, by omega⟩ = (0, 0) ∧ m1 ⟨0, by omega⟩ = (0, 0)) ∧
         (m0 ⟨1, by omega⟩ = (0, 0) ∧ m1 ⟨1, by omega⟩ = (0, 0)) ∧
         ∀ j : Fin (q - 2), m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧
           m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j)) := by
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun j => ?_⟩
        simp
      · rintro ⟨⟨h00, h10⟩, ⟨h01, h11⟩, hrest⟩
        constructor <;> funext d
        · rcases d with ⟨dv, hdv⟩
          match dv with
          | 0 => exact h00
          | 1 => exact h01
          | k + 2 => simpa using (hrest ⟨k, by omega⟩).1
        · rcases d with ⟨dv, hdv⟩
          match dv with
          | 0 => exact h10
          | 1 => exact h11
          | k + 2 => simpa using (hrest ⟨k, by omega⟩).2
    by_cases hcond :
        m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
        m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
    · rw [if_pos hcond]
      obtain ⟨h0, h1, hrest⟩ := hiff.mp hcond
      rw [if_pos h0, if_pos h1]
      have hprod_eq :
          (∏ j : Fin (q - 2),
            if m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j)
            then divWeight (cs j) * seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩) else 0) =
          (∏ j : Fin (q - 2), divWeight (cs j)) *
            (∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => if_pos (hrest j)
      rw [hprod_eq]; ring
    · rw [if_neg hcond]
      by_cases h0 : m0 ⟨0, by omega⟩ = (0, 0) ∧ m1 ⟨0, by omega⟩ = (0, 0)
      · by_cases h1 : m0 ⟨1, by omega⟩ = (0, 0) ∧ m1 ⟨1, by omega⟩ = (0, 0)
        · have hnotall : ¬ ∀ j : Fin (q - 2),
              m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j) :=
            fun hall => hcond (hiff.mpr ⟨h0, h1, hall⟩)
          push Not at hnotall
          obtain ⟨j0, hj0⟩ := hnotall
          have hnotj : ¬ (m0 ⟨j0.val + 2, by omega⟩ = b0Mask (cs j0) ∧
              m1 ⟨j0.val + 2, by omega⟩ = b1Mask (cs j0)) := fun h => hj0 h.1 h.2
          have hzero : (∏ j : Fin (q - 2),
              if m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j)
              then divWeight (cs j) * seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hnotj)
          rw [hzero, mul_zero]
        · rw [if_neg h1, mul_zero, zero_mul]
      · rw [if_neg h0, zero_mul, zero_mul]
  simp_rw [hwt, Finset.sum_mul]
  -- Swap `cs` to the outermost sum, collapse `m0` and `m1` to their unique matching values!
  trans (∑ cs : Fin (q - 2) → Fin 12,
      ∑ m0 : Fin q → Fin 32 × Fin 32, ∑ m1 : Fin q → Fin 32 × Fin 32,
        ∑ M : Fin q → Fin 8 → Fin 32 × Fin 32,
          (if m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
              m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
           then (∏ j : Fin (q - 2), divWeight (cs j)) *
             (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
               ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))
           else 0) * (blockCovExact m0 * blockCovExactBit4 m1 * ∏ j : Fin 8, blockCovExact (fun d => M d j)))
  · have hs1 : ∀ m0,
        (∑ m1 : Fin q → Fin 32 × Fin 32, ∑ M : Fin q → Fin 8 → Fin 32 × Fin 32, ∑ cs : Fin (q - 2) → Fin 12,
          (if m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
              m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
           then (∏ j : Fin (q - 2), divWeight (cs j)) *
             (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
               ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))
           else 0) * (blockCovExact m0 * blockCovExactBit4 m1 * ∏ j : Fin 8, blockCovExact (fun d => M d j))) =
        ∑ cs : Fin (q - 2) → Fin 12, ∑ m1 : Fin q → Fin 32 × Fin 32, ∑ M : Fin q → Fin 8 → Fin 32 × Fin 32,
          (if m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
              m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
           then (∏ j : Fin (q - 2), divWeight (cs j)) *
             (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
               ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))
           else 0) * (blockCovExact m0 * blockCovExactBit4 m1 * ∏ j : Fin 8, blockCovExact (fun d => M d j)) := by
      intro m0
      have hs2 : ∀ m1,
          (∑ M : Fin q → Fin 8 → Fin 32 × Fin 32, ∑ cs : Fin (q - 2) → Fin 12,
            (if m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
                m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
             then (∏ j : Fin (q - 2), divWeight (cs j)) *
               (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
                 ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))
             else 0) * (blockCovExact m0 * blockCovExactBit4 m1 * ∏ j : Fin 8, blockCovExact (fun d => M d j))) =
          ∑ cs : Fin (q - 2) → Fin 12, ∑ M : Fin q → Fin 8 → Fin 32 × Fin 32,
            (if m0 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
                m1 = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
             then (∏ j : Fin (q - 2), divWeight (cs j)) *
               (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
                 ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))
             else 0) * (blockCovExact m0 * blockCovExactBit4 m1 * ∏ j : Fin 8, blockCovExact (fun d => M d j)) :=
        fun _ => Finset.sum_comm
      simp_rw [hs2]
      exact Finset.sum_comm
    simp_rw [hs1]
    exact Finset.sum_comm
  unfold seamLayer10BothDirectExact
  rw [dif_pos hq2]
  refine Finset.sum_congr rfl fun cs _ => ?_
  let m0c : Fin q → Fin 32 × Fin 32 :=
    fun d => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)
  let m1c : Fin q → Fin 32 × Fin 32 :=
    fun d => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩)
  rw [Finset.sum_eq_single m0c]
  · rw [Finset.sum_eq_single m1c]
    · have hcond_pos : ∀ M : Fin q → Fin 8 → Fin 32 × Fin 32,
          (if m0c = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
              m1c = (fun d : Fin q => if h : d.val < 2 then (0, 0) else b1Mask (cs ⟨d.val - 2, by omega⟩))
           then (∏ j : Fin (q - 2), divWeight (cs j)) *
             (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
               ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))
           else 0) =
          (∏ j : Fin (q - 2), divWeight (cs j)) *
            (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
              ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩)) :=
        fun _ => if_pos ⟨rfl, rfl⟩
      simp_rw [hcond_pos]
      have hfactor :
          (∑ M : Fin q → Fin 8 → Fin 32 × Fin 32,
            ((∏ j : Fin (q - 2), divWeight (cs j)) *
              (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
                ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩))) *
            (blockCovExact m0c * blockCovExactBit4 m1c * ∏ j : Fin 8, blockCovExact (fun d => M d j))) =
          (∏ j : Fin (q - 2), divWeight (cs j)) *
            (blockCovExact m0c * blockCovExactBit4 m1c *
              ∑ M : Fin q → Fin 8 → Fin 32 × Fin 32,
                (ringTailProb 7 .ON_P (M ⟨0, by omega⟩) * ringTailProb 7 .C4_1 (M ⟨1, by omega⟩) *
                  ∏ j : Fin (q - 2), seamTailProb (cs j) (M ⟨j.val + 2, by omega⟩)) *
                (∏ j : Fin 8, blockCovExact (fun d => M d j))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => by ring
      rw [hfactor]
      congr 1; congr 1
      -- Split `M : Fin q → Fin 8 → ...` into block 2 (`m2`) + blocks 3..9 (`Mr`) and apply `sum_ringTailProb_eq_ringMultiVal 6`!
      let e8 : (Fin q → Fin 32 × Fin 32) × (Fin q → Fin 7 → Fin 32 × Fin 32) ≃
          (Fin q → Fin 8 → Fin 32 × Fin 32) :=
        { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
          invFun := fun M => (fun d => M d 0, fun d j => M d j.succ)
          left_inv := fun ⟨m2, Mr⟩ => by
            apply Prod.ext
            · funext d; simp
            · funext d j; simp
          right_inv := fun M => by
            funext d j
            refine Fin.cases ?_ (fun i => by simp) j
            simp }
      rw [← e8.sum_comp, Fintype.sum_prod_type]
      have hsplit : ∀ (m2 : Fin q → Fin 32 × Fin 32) (Mr : Fin q → Fin 7 → Fin 32 × Fin 32),
          (ringTailProb 7 .ON_P (e8 (m2, Mr) ⟨0, by omega⟩) *
            ringTailProb 7 .C4_1 (e8 (m2, Mr) ⟨1, by omega⟩) *
            ∏ j : Fin (q - 2), seamTailProb (cs j) (e8 (m2, Mr) ⟨j.val + 2, by omega⟩)) *
            (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
          ∑ sts3 : Fin q → RState,
            ((blockProb .ON_P (sts3 ⟨0, by omega⟩, m2 ⟨0, by omega⟩) *
              blockProb .C4_1 (sts3 ⟨1, by omega⟩, m2 ⟨1, by omega⟩) *
              ∏ j : Fin (q - 2), b2Prob (cs j) (sts3 ⟨j.val + 2, by omega⟩, m2 ⟨j.val + 2, by omega⟩)) *
             blockCovExact m2) *
            ((∏ d : Fin q, ringTailProb 6 (sts3 d) (Mr d)) *
             (∏ j : Fin 7, blockCovExact (fun d => Mr d j))) := by
        intro m2 Mr
        let f0 (d : Fin q) (s : RState) : ℚ :=
          if h0 : d.val = 0 then blockProb .ON_P (s, m2 d) * ringTailProb 6 s (Mr d)
          else if h1 : d.val = 1 then blockProb .C4_1 (s, m2 d) * ringTailProb 6 s (Mr d)
          else b2Prob (cs ⟨d.val - 2, by omega⟩) (s, m2 d) * ringTailProb 6 s (Mr d)
        have hps :
            ringTailProb 7 .ON_P (e8 (m2, Mr) ⟨0, by omega⟩) *
            ringTailProb 7 .C4_1 (e8 (m2, Mr) ⟨1, by omega⟩) *
            (∏ j : Fin (q - 2), seamTailProb (cs j) (e8 (m2, Mr) ⟨j.val + 2, by omega⟩)) =
            ∏ d : Fin q, ∑ s : RState, f0 d s := by
          let i0 : Fin q := ⟨0, by omega⟩
          let i1 : Fin q := ⟨1, by omega⟩
          have hne01 : i1 ≠ i0 := by
            intro h; have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i1⟩)]
          have h0e : (∑ s : RState, f0 i0 s) = ringTailProb 7 .ON_P (e8 (m2, Mr) i0) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [f0, i0, ↓reduceDIte, e8, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
          have h1e : (∑ s : RState, f0 i1 s) = ringTailProb 7 .C4_1 (e8 (m2, Mr) i1) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [f0, i1, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, e8, Equiv.coe_fn_mk,
              Fin.cons_zero, Fin.cons_succ]
          have hre :
              (∏ d ∈ (Finset.univ.erase i0).erase i1, ∑ s : RState, f0 d s) =
              ∏ j : Fin (q - 2), seamTailProb (cs j) (e8 (m2, Mr) ⟨j.val + 2, by omega⟩) := by
            refine Finset.prod_bij (fun d hd => ⟨d.val - 2, by
                have h1 := (Finset.mem_erase.mp hd).1
                have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
                have hv1 : d.val ≠ 1 := fun h => h1 (Fin.ext h)
                have hv0 : d.val ≠ 0 := fun h => h0 (Fin.ext h)
                have := d.isLt
                omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb he => by
                have ha1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
                have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
                have hb1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
                have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
                have hv := congrArg Fin.val he
                simp only at hv
                exact Fin.ext (by omega))
              (fun j _ => ⟨⟨j.val + 2, by have := j.isLt; omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [i1] at hv; omega,
                  Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [i0] at hv; omega,
                    Finset.mem_univ _⟩⟩,
                Fin.ext (by simp)⟩)
              (fun d hd => by
                have h1 : d.val ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Fin.ext h)
                have h0 : d.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 (Fin.ext h)
                have := d.isLt
                have hidx : (⟨d.val - 2 + 2, by omega⟩ : Fin q) = d := Fin.ext (by simp; omega)
                simp only [seamTailProb, e8, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hidx]
                refine Finset.sum_congr rfl fun s _ => ?_
                simp only [f0, h0, h1, ↓reduceDIte])
          rw [h0e, h1e, hre, mul_assoc]
        rw [hps, Fintype.prod_sum]
        have hcp : (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
            blockCovExact m2 * ∏ j : Fin 7, blockCovExact (fun d => Mr d j) := by
          rw [Fin.prod_univ_succ]; simp [e8]
        rw [hcp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun sts3 _ => ?_
        have hfp : (∏ d : Fin q, f0 d (sts3 d)) =
            (blockProb .ON_P (sts3 ⟨0, by omega⟩, m2 ⟨0, by omega⟩) *
             blockProb .C4_1 (sts3 ⟨1, by omega⟩, m2 ⟨1, by omega⟩) *
             ∏ j : Fin (q - 2), b2Prob (cs j) (sts3 ⟨j.val + 2, by omega⟩, m2 ⟨j.val + 2, by omega⟩)) *
            ∏ d : Fin q, ringTailProb 6 (sts3 d) (Mr d) := by
          let i0 : Fin q := ⟨0, by omega⟩
          let i1 : Fin q := ⟨1, by omega⟩
          have hne01 : i1 ≠ i0 := by
            intro h; have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
          have hA : (∏ d : Fin q, f0 d (sts3 d)) =
              (∏ d : Fin q,
                if h0 : d.val = 0 then blockProb .ON_P (sts3 d, m2 d)
                else if h1 : d.val = 1 then blockProb .C4_1 (sts3 d, m2 d)
                else b2Prob (cs ⟨d.val - 2, by omega⟩) (sts3 d, m2 d)) *
              ∏ d : Fin q, ringTailProb 6 (sts3 d) (Mr d) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun d _ => by dsimp only [f0]; split_ifs <;> rfl
          rw [hA]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i1⟩)]
          have h0v : (if h0 : i0.val = 0 then blockProb .ON_P (sts3 i0, m2 i0)
              else if h1 : i0.val = 1 then blockProb .C4_1 (sts3 i0, m2 i0)
              else b2Prob (cs ⟨i0.val - 2, by omega⟩) (sts3 i0, m2 i0)) =
              blockProb .ON_P (sts3 i0, m2 i0) := by simp [i0]
          have h1v : (if h0 : i1.val = 0 then blockProb .ON_P (sts3 i1, m2 i1)
              else if h1 : i1.val = 1 then blockProb .C4_1 (sts3 i1, m2 i1)
              else b2Prob (cs ⟨i1.val - 2, by omega⟩) (sts3 i1, m2 i1)) =
              blockProb .C4_1 (sts3 i1, m2 i1) := by simp [i1]
          have hrv :
              (∏ d ∈ (Finset.univ.erase i0).erase i1,
                if h0 : d.val = 0 then blockProb .ON_P (sts3 d, m2 d)
                else if h1 : d.val = 1 then blockProb .C4_1 (sts3 d, m2 d)
                else b2Prob (cs ⟨d.val - 2, by omega⟩) (sts3 d, m2 d)) =
              ∏ j : Fin (q - 2), b2Prob (cs j) (sts3 ⟨j.val + 2, by omega⟩, m2 ⟨j.val + 2, by omega⟩) := by
            refine Finset.prod_bij (fun d hd => ⟨d.val - 2, by
                have h1 := (Finset.mem_erase.mp hd).1
                have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
                have hv1 : d.val ≠ 1 := fun h => h1 (Fin.ext h)
                have hv0 : d.val ≠ 0 := fun h => h0 (Fin.ext h)
                have := d.isLt
                omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb he => by
                have ha1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
                have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
                have hb1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
                have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
                have hv := congrArg Fin.val he
                simp only at hv
                exact Fin.ext (by omega))
              (fun j _ => ⟨⟨j.val + 2, by have := j.isLt; omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [i1] at hv; omega,
                  Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; dsimp only [i0] at hv; omega,
                    Finset.mem_univ _⟩⟩,
                Fin.ext (by simp)⟩)
              (fun d hd => by
                have h1 : d.val ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Fin.ext h)
                have h0 : d.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 (Fin.ext h)
                have := d.isLt
                have hidx : (⟨d.val - 2 + 2, by omega⟩ : Fin q) = d := Fin.ext (by simp; omega)
                simp [h0, h1, hidx])
          rw [h0v, h1v, hrv, mul_assoc]
        rw [hfp]; ring
      simp_rw [hsplit]
      have hinner : ∀ m2 : Fin q → Fin 32 × Fin 32,
          (∑ Mr : Fin q → Fin 7 → Fin 32 × Fin 32, ∑ sts3 : Fin q → RState,
            ((blockProb .ON_P (sts3 ⟨0, by omega⟩, m2 ⟨0, by omega⟩) *
              blockProb .C4_1 (sts3 ⟨1, by omega⟩, m2 ⟨1, by omega⟩) *
              ∏ j : Fin (q - 2), b2Prob (cs j) (sts3 ⟨j.val + 2, by omega⟩, m2 ⟨j.val + 2, by omega⟩)) *
             blockCovExact m2) *
            ((∏ d : Fin q, ringTailProb 6 (sts3 d) (Mr d)) *
             (∏ j : Fin 7, blockCovExact (fun d => Mr d j)))) =
          ∑ sts3 : Fin q → RState,
            (blockProb .ON_P (sts3 ⟨0, by omega⟩, m2 ⟨0, by omega⟩) *
             blockProb .C4_1 (sts3 ⟨1, by omega⟩, m2 ⟨1, by omega⟩) *
             ∏ j : Fin (q - 2), b2Prob (cs j) (sts3 ⟨j.val + 2, by omega⟩, m2 ⟨j.val + 2, by omega⟩)) *
            (blockCovExact m2 * ringMultiVal 6 sts3) := by
        intro m2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun sts3 _ => ?_
        rw [← Finset.mul_sum, sum_ringTailProb_eq_ringMultiVal 6 sts3, mul_assoc]
      simp_rw [hinner]
      let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
        { toFun := fun p d => (p.2 d, p.1 d)
          invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e2 _ _ fun ⟨m2, sts3⟩ => rfl
    · intro m1 _ hne
      refine Finset.sum_eq_zero fun M _ => ?_
      rw [if_neg (fun h => hne h.2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m0 _ hne
    refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun M _ => ?_
    rw [if_neg (fun h => hne h.1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
/-- **Exact Layer-10 `bothDirect` Weighted Bound (`avgPaths_layer10_bothDirect_le`)**:
For all `q : ℕ`, bounds the `bothDirect` event at `(10, r.sibling 9)` weighted by
`∏ b, blockPayoffDirectWithBit1_4` by `q * (q - 1) * (1 / 2048)^2 * seamLayer10BothDirectExact q`. -/
theorem avgPaths_layer10_bothDirect_le {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps =>
        if bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9)
        then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) ≤
      ((q * (q - 1) : ℕ) : ℚ) * (1 / 2048 : ℚ) ^ 2 * seamLayer10BothDirectExact q := by
  by_cases hq2 : 2 ≤ q
  · let F : (Fin q → FullTrace) → ℚ := fun Ts =>
      ∏ b : Fin 10, if b.val = 1 then blockCovExactBit4 (fun d => Ts d b)
                    else blockCovExact (fun d => Ts d b)
    have hF_nn : ∀ Ts, 0 ≤ F Ts := fun Ts => Finset.prod_nonneg fun b _ => by
      split_ifs
      · exact blockCovExactBit4_nonneg _
      · exact blockCovExact_nonneg _
    have hF_mono : ∀ Ts1 Ts2, (∀ d, fullTraceLe (Ts1 d) (Ts2 d)) → F Ts1 ≤ F Ts2 := fun Ts1 Ts2 h =>
      Finset.prod_le_prod (fun b _ => by split_ifs <;> [exact blockCovExactBit4_nonneg _; exact blockCovExact_nonneg _])
        (fun b _ => by
          split_ifs
          · exact blockCovExactBit4_mono fun d => h d b
          · exact blockCovExact_mono fun d => h d b)
    have hF_perm : ∀ (σ : Equiv.Perm (Fin q)) (Ts : Fin q → FullTrace), F (Ts ∘ σ) = F Ts := by
      intro σ Ts
      refine Finset.prod_congr rfl fun b _ => ?_
      split_ifs
      · exact blockCovExactBit4_perm σ (fun d => Ts d b)
      · exact blockCovExact_perm σ (fun d => Ts d b)
    have hpt : ∀ ps : Fin q → PathID,
        (∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b) =
        F (fun d => singleFullTrace p pid (ps d)) := by
      intro ps
      refine Finset.prod_congr rfl fun b _ => blockPayoffDirectWithBit1_4_eq p pid ps b
    simp_rw [hpt]
    have hgen := avgPaths_layer10_bothDirect_general_le hq2 p pid F hF_nn hF_mono hF_perm
    rwa [sum_layer10_bothDirect_eq_seamExact hq2] at hgen
  · have hno : ∀ ps : Fin q → PathID, ¬ bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9) := by
      intro ps ⟨⟨_, ⟨d0, rfl⟩, h0⟩, ⟨_, ⟨d1, rfl⟩, h1⟩⟩
      have hv : (pathOf p pid).sibling 9 < RING_M := by
        have := (pathOf p pid).sibling_lt 9
        have hw : width (9 + 1) = 2048 := by decide
        have : 2048 < RING_M := by decide
        omega
      have hne : d0 ≠ d1 := by
        rintro rfl
        exact combRing.external_parents_ne 10 hv (h0.symm.trans h1)
      have : d0.val = d1.val := by have := d0.isLt; have := d1.isLt; omega
      exact hne (Fin.ext this)
    have hzero : avgPaths q (fun ps =>
        if bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9)
        then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) = 0 := by
      unfold avgPaths
      have h0 : ∀ ps, (if bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9)
          then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) = 0 :=
        fun ps => if_neg (hno ps)
      simp [h0]
    rw [hzero]
    unfold seamLayer10BothDirectExact
    rw [dif_neg hq2, mul_zero]

/-! ### 2. Exact Prefix-Suffix Radon-Nikodym Decoupling Lemma -/

/-- Exact algebraic bound `⌈2^d / 2203⌉ / 2^d ≤ 1 / 2048` for ALL `d ≥ 11`. -/
theorem tail_cost_le_inv2048 {d : ℕ} (hd : 11 ≤ d) :
    (((2 ^ d + RING_M - 1) / RING_M : ℕ) : ℚ) / ((2 ^ d : ℕ) : ℚ) ≤ 1 / 2048 := by
  have hdiv : (2 ^ d + RING_M - 1) / RING_M ≤ 2 ^ (d - 11) := by
    have hlt : (2 ^ d + RING_M - 1) / RING_M < 2 ^ (d - 11) + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < RING_M)]
      have hpow : 2 ^ d = 2 ^ (d - 11) * 2048 := by
        rw [show (2048 : ℕ) = 2 ^ 11 by decide, ← pow_add, Nat.sub_add_cancel hd]
      have hpos : 1 ≤ 2 ^ (d - 11) := Nat.one_le_pow _ _ (by decide)
      have hM : RING_M = 2203 := rfl
      rw [hpow, hM]
      omega
    omega
  have hq : (((2 ^ d + RING_M - 1) / RING_M : ℕ) : ℚ) ≤ ((2 ^ (d - 11) : ℕ) : ℚ) := by
    exact_mod_cast hdiv
  have hpowq : ((2 ^ d : ℕ) : ℚ) = ((2 ^ (d - 11) : ℕ) : ℚ) * 2048 := by
    have : 2 ^ d = 2 ^ (d - 11) * 2048 := by
      rw [show (2048 : ℕ) = 2 ^ 11 by decide, ← pow_add, Nat.sub_add_cancel hd]
    exact_mod_cast this
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos d)) (by norm_num)]
  rw [hpowq, one_mul]
  linarith

/-- Exact algebraic bound `⌈2^d / 2203⌉ / 2^d ≤ 1 / 1024` for ALL `d ≥ 10`. -/
theorem tail_cost_le_inv1024 {d : ℕ} (hd : 10 ≤ d) :
    (((2 ^ d + RING_M - 1) / RING_M : ℕ) : ℚ) / ((2 ^ d : ℕ) : ℚ) ≤ 1 / 1024 := by
  have hdiv : (2 ^ d + RING_M - 1) / RING_M ≤ 2 ^ (d - 10) := by
    have hlt : (2 ^ d + RING_M - 1) / RING_M < 2 ^ (d - 10) + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < RING_M)]
      have hpow : 2 ^ d = 2 ^ (d - 10) * 1024 := by
        rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add, Nat.sub_add_cancel hd]
      have hpos : 1 ≤ 2 ^ (d - 10) := Nat.one_le_pow _ _ (by decide)
      have hM : RING_M = 2203 := rfl
      rw [hpow, hM]
      omega
    omega
  have hq : (((2 ^ d + RING_M - 1) / RING_M : ℕ) : ℚ) ≤ ((2 ^ (d - 10) : ℕ) : ℚ) := by
    exact_mod_cast hdiv
  have hpowq : ((2 ^ d : ℕ) : ℚ) = ((2 ^ (d - 10) : ℕ) : ℚ) * 1024 := by
    have : 2 ^ d = 2 ^ (d - 10) * 1024 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add, Nat.sub_add_cancel hd]
    exact_mod_cast this
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos d)) (by norm_num)]
  rw [hpowq, one_mul]
  linarith

private theorem cost_tail_le_inv2048 {wide : Bool} {d : ℕ} (hd : 11 ≤ d) :
    cost wide d ≤ 1 / 2048 := by
  have hhc : hitCap wide d = (2 ^ d + RING_M - 1) / RING_M := by
    unfold hitCap
    cases wide
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [if_neg (by omega)]
    · simp only [↓reduceIte]; rw [if_neg (by omega)]
  unfold cost
  rw [hhc]
  exact tail_cost_le_inv2048 hd

private theorem cost_tail_le_inv1024 {wide : Bool} {d : ℕ} (hd : 10 ≤ d) :
    cost wide d ≤ 1 / 1024 := by
  have hhc : hitCap wide d = (2 ^ d + RING_M - 1) / RING_M := by
    unfold hitCap
    cases wide
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [if_neg (by omega)]
    · simp only [↓reduceIte]; rw [if_neg (by omega)]
  unfold cost
  rw [hhc]
  exact tail_cost_le_inv1024 hd

/-- Prefix-conditioned hitting probability bound in `pCard` form:
for ANY `0 ≤ L`, `L + 11 ≤ M`, `10 ≤ M ≤ 49`, ANY `(L + 1)`-bit prefix `pre`, and ANY `v < RING_M`. -/
theorem pCard_prefix_and_index_le (p : Pos) {L M : ℕ} (hgap : L + 11 ≤ M) (hM10 : 10 ≤ M)
    (hM49 : M ≤ 49) (pre : Fin (2 ^ (L + 1))) {v : ℕ} (hv : v < RING_M) :
    (pCard (fun a => (splitPath (L + 1) (by omega) a).1 = pre ∧ (pathOf p a).index M = v) : ℚ) ≤
      (1 / 2048 : ℚ) * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) := by
  have hL50 : L + 1 ≤ 50 := by omega
  let r0 : Route := pathOf p ⟨0, Nat.two_pow_pos 50⟩
  let a0 : PathID := (splitPath (L + 1) hL50).symm (pre, ⟨0, Nat.two_pow_pos _⟩)
  have ha0 : (splitPath (L + 1) hL50 a0).1 = pre := by
    simp [a0]
  let uPre : ℤ := delta (pathOf p a0) r0 L
  let yv : ℤ := ((v : ℤ) - (r0.index M : ℤ)) * (geom.Xinv M : ℤ)
  have heqv :
      pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) =
      pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ atTargetPath p r0 L (M - L) uPre yv a) := by
    refine pCard_ext fun a => and_congr_right fun hpre => ?_
    rw [index_eq_iff_delta_ring (pathOf p a) r0 hM10 hv]
    have hdelL : delta (pathOf p a) r0 L = uPre :=
      pathOf_delta_depends_prefix p r0 (L + 1) hL50 (hpre.trans ha0.symm) (Nat.lt_succ_self L)
    have hadv : advance L (M - L) uPre (pathOf p a) r0 = delta (pathOf p a) r0 M := by
      rw [← hdelL, advance_eq, Nat.add_sub_cancel' (by omega)]
    simp only [atTargetPath, hadv, yv]
  rw [heqv]
  have hmul := pCard_splitPath_mul (L + 1) hL50
    (fun a => (splitPath (L + 1) hL50 a).1 = pre)
    (atTargetPath p r0 L (M - L) uPre yv)
    (fun _ _ hab => by simp [hab])
    (fun _ _ hab => atTargetPath_depends_suffix p r0 (L + 1) hL50 hab le_rfl uPre yv)
  have hcard_pre : pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre) = 2 ^ (50 - (L + 1)) := by
    rw [pCard_eq_card (fun a => (splitPath (L + 1) hL50 a).1 = pre)]
    trans (Finset.univ : Finset (Fin (2 ^ (50 - (L + 1))))).card
    · refine Finset.card_bij (fun a _ => (splitPath (L + 1) hL50 a).2)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h2 => by
          have ha' : (splitPath (L + 1) hL50 a).1 = pre := (Finset.mem_filter.mp ha).2
          have hb' : (splitPath (L + 1) hL50 b).1 = pre := (Finset.mem_filter.mp hb).2
          exact (splitPath (L + 1) hL50).injective (Prod.ext (ha'.trans hb'.symm) h2))
        (fun suf _ => ⟨(splitPath (L + 1) hL50).symm (pre, suf),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
    · rw [Finset.card_univ, Fintype.card_fin]
  rw [hcard_pre] at hmul
  have hmul_q :
      (pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧
          atTargetPath p r0 L (M - L) uPre yv a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
      ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) *
        (pCard (atTargetPath p r0 L (M - L) uPre yv) : ℚ) := by
    exact_mod_cast hmul
  have hcost : (pCard (atTargetPath p r0 L (M - L) uPre yv) : ℚ) ≤
      (1 / 2048 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) :=
    (pCard_atTargetPath_le_cost_tail p r0 (by omega) (by omega) (wide := false) uPre yv).trans
      (mul_le_mul_of_nonneg_right (cost_tail_le_inv2048 (by omega)) (by positivity))
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  refine le_of_mul_le_mul_right ?_ h250
  rw [hmul_q]
  calc ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) * (pCard (atTargetPath p r0 L (M - L) uPre yv) : ℚ)
      ≤ ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) * ((1 / 2048 : ℚ) * ((2 ^ 50 : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
    _ = (1 / 2048 : ℚ) * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) := by ring

/-- **Exact Prefix-Suffix Radon-Nikodym Conditional Bound (`splitPath_index_cond_le`)**:
Conditioned on ANY `(L + 1)`-bit prefix `pre` with `L + 11 ≤ M`, `10 ≤ M ≤ 49`, the probability
over the suffix `Fin (2 ^ (50 - (L + 1)))` of hitting any ring vertex `v < RING_M` at layer `M`
is at most `1 / 2048`. -/
theorem splitPath_index_cond_le (p : Pos) {L M : ℕ} (hgap : L + 11 ≤ M) (hM10 : 10 ≤ M)
    (hM49 : M ≤ 49) (pre : Fin (2 ^ (L + 1))) {v : ℕ} (hv : v < RING_M) :
    ((Finset.univ.filter fun suf : Fin (2 ^ (50 - (L + 1))) =>
        (pathOf p ((splitPath (L + 1) (by omega)).symm (pre, suf))).index M = v).card : ℚ) /
      ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) ≤ (1 / 2048 : ℚ) := by
  have hL50 : L + 1 ≤ 50 := by omega
  have hcard_eq :
      (Finset.univ.filter fun suf : Fin (2 ^ (50 - (L + 1))) =>
          (pathOf p ((splitPath (L + 1) hL50).symm (pre, suf))).index M = v).card =
      pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) := by
    have : DecidablePred (fun a : PathID => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) :=
      Classical.decPred _
    rw [pCard_eq_card]
    refine Finset.card_bij (fun suf _ => (splitPath (L + 1) hL50).symm (pre, suf))
      (fun suf hsuf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, (Finset.mem_filter.mp hsuf).2⟩)
      (fun s1 _ s2 _ h => congrArg Prod.snd ((splitPath (L + 1) hL50).symm.injective h))
      (fun a ha => ⟨(splitPath (L + 1) hL50 a).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 := (Finset.mem_filter.mp ha).2.1
          have h2 := (Finset.mem_filter.mp ha).2.2
          have haeq : (splitPath (L + 1) hL50).symm (pre, (splitPath (L + 1) hL50 a).2) = a := by
            rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]
          rwa [haeq]⟩,
        by
          have h1 := (Finset.mem_filter.mp ha).2.1
          rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]⟩)
  rw [hcard_eq, div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))]
  exact pCard_prefix_and_index_le p hgap hM10 hM49 pre hv

/-- **Single-Donor Prefix-Before-Hit Decoupling (`avgPaths1_before_index_le`)**:
For ANY `L + 11 ≤ M`, `10 ≤ M ≤ 49`, `v < RING_M`, and non-negative `G_pre` depending only on
the `(L + 1)`-bit prefix `splitPath (L + 1)`. -/
theorem avgPaths1_before_index_le (p : Pos) {L M : ℕ} (hgap : L + 11 ≤ M) (hM10 : 10 ≤ M)
    (hM49 : M ≤ 49) {v : ℕ} (hv : v < RING_M)
    (G_pre : PathID → ℚ) (hG_nn : ∀ a, 0 ≤ G_pre a)
    (hG_pre : ∀ a b, (splitPath (L + 1) (by omega) a).1 = (splitPath (L + 1) (by omega) b).1 →
      G_pre a = G_pre b) :
    avgPaths1 (fun a => if (pathOf p a).index M = v then G_pre a else 0) ≤
      (1 / 2048 : ℚ) * avgPaths1 G_pre := by
  have hL50 : L + 1 ≤ 50 := by omega
  let gVal (pre : Fin (2 ^ (L + 1))) : ℚ :=
    G_pre ((splitPath (L + 1) hL50).symm (pre, ⟨0, Nat.two_pow_pos _⟩))
  have hgVal_eq : ∀ a : PathID, G_pre a = gVal (splitPath (L + 1) hL50 a).1 := fun a =>
    hG_pre a _ (by simp)
  have hgVal_nn : ∀ pre, 0 ≤ gVal pre := fun pre => hG_nn _
  have hsumL :
      (∑ a : PathID, if (pathOf p a).index M = v then G_pre a else 0) =
      ∑ pre : Fin (2 ^ (L + 1)),
        gVal pre * (pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) : ℚ) := by
    rw [← (splitPath (L + 1) hL50).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pre _ => ?_
    have hcard :
        (Finset.univ.filter fun suf : Fin (2 ^ (50 - (L + 1))) =>
            (pathOf p ((splitPath (L + 1) hL50).symm (pre, suf))).index M = v).card =
        pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) := by
      have : DecidablePred (fun a : PathID => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) :=
        Classical.decPred _
      rw [pCard_eq_card]
      refine Finset.card_bij (fun suf _ => (splitPath (L + 1) hL50).symm (pre, suf))
        (fun suf hsuf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, (Finset.mem_filter.mp hsuf).2⟩)
        (fun s1 _ s2 _ h => congrArg Prod.snd ((splitPath (L + 1) hL50).symm.injective h))
        (fun a ha => ⟨(splitPath (L + 1) hL50 a).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := (Finset.mem_filter.mp ha).2.1
            have h2 := (Finset.mem_filter.mp ha).2.2
            have haeq : (splitPath (L + 1) hL50).symm (pre, (splitPath (L + 1) hL50 a).2) = a := by
              rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]
            rwa [haeq]⟩,
          by
            have h1 := (Finset.mem_filter.mp ha).2.1
            rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]⟩)
    rw [← hcard, ← Finset.sum_filter]
    have hconst : ∀ suf ∈ Finset.univ.filter (fun suf : Fin (2 ^ (50 - (L + 1))) =>
        (pathOf p ((splitPath (L + 1) hL50).symm (pre, suf))).index M = v),
        G_pre ((splitPath (L + 1) hL50).symm (pre, suf)) = gVal pre := fun suf _ => by
      rw [hgVal_eq]; simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsumR : (∑ a : PathID, G_pre a) =
      ∑ pre : Fin (2 ^ (L + 1)), gVal pre * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) := by
    rw [← (splitPath (L + 1) hL50).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pre _ => ?_
    have hconst : ∀ suf : Fin (2 ^ (50 - (L + 1))),
        G_pre ((splitPath (L + 1) hL50).symm (pre, suf)) = gVal pre := fun suf => by
      rw [hgVal_eq]; simp
    simp [hconst, mul_comm]
  unfold avgPaths1
  rw [hsumL, hsumR, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun pre _ => ?_
  calc gVal pre * (pCard (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) : ℚ)
      ≤ gVal pre * ((1 / 2048 : ℚ) * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left (pCard_prefix_and_index_le p hgap hM10 hM49 pre hv) (hgVal_nn pre)
    _ = (1 / 2048 : ℚ) * (gVal pre * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ)) := by ring

/-! #### Post-Gap (`M + 10 ≤ M_post`) Arbitrary-Residue Renewal Domination (`.MAX` / `.ON_P`) -/

/-- Event that a path starting at `(M, u_M)` is off-path at `M_post` (`advance ≠ 0`) and
avoids `±1` at every layer `k ∈ [M_post, l)`. -/
def aliveFrom (p : Pos) (r : Route) (M M_post l : ℕ) (u_M : ℤ) (a : PathID) : Prop :=
  advance M (M_post - M) u_M (pathOf p a) r ≠ 0 ∧
  ∀ k, M_post ≤ k → k < l →
    ¬ (atTargetPath p r M (k - M) u_M (-1) a ∨ atTargetPath p r M (k - M) u_M 1 a)

private theorem aliveFrom_depends_suffix (p : Pos) (r : Route) {M M_post l : ℕ}
    (hL : M + 1 ≤ 50) (u_M : ℤ) {a b : PathID}
    (hab : (splitPath (M + 1) hL a).2 = (splitPath (M + 1) hL b).2) :
    aliveFrom p r M M_post l u_M a ↔ aliveFrom p r M M_post l u_M b := by
  refine and_congr ?_ (forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
    not_congr (or_congr (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M (-1))
      (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M 1)))
  have hadv := pathOf_advance_depends_suffix p r (M + 1) hL hab (d := M_post - M) le_rfl u_M
  simp only [hadv]

private theorem aliveFrom_ne_zero (p : Pos) (r : Route) {M M_post l : ℕ}
    (hM : M ≤ M_post) (hMl : M_post ≤ l) (u_M : ℤ) {a : PathID}
    (hdel : delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (hal : aliveFrom p r M M_post l u_M a) :
    delta (pathOf p a) r l ≠ 0 := by
  induction l, hMl using Nat.le_induction with
  | base =>
    have hadv : advance M (M_post - M) u_M (pathOf p a) r = delta (pathOf p a) r M_post := by
      rw [← advance_mod, ← hdel, advance_eq, Nat.add_sub_cancel' hM]
    simpa only [hadv] using hal.1
  | succ k hk ih =>
    have halk : aliveFrom p r M M_post k u_M a :=
      ⟨hal.1, fun j hj1 hj2 => hal.2 j hj1 (by omega)⟩
    have hne_k : delta (pathOf p a) r k ≠ 0 := ih halk
    have hidx_ne : (pathOf p a).index k ≠ r.index k := mt (delta_zero _ _ _).mpr hne_k
    have hadv : advance M (k - M) u_M (pathOf p a) r = delta (pathOf p a) r k := by
      rw [← advance_mod, ← hdel, advance_eq, Nat.add_sub_cancel' (by omega)]
    have hno := hal.2 k hk (Nat.lt_succ_self k)
    simp only [atTargetPath, hadv] at hno
    have hm1 : delta (pathOf p a) r k ≠ (-1 : ℤ) % (RING_M : ℤ) := fun h => hno (Or.inl h)
    have hp1 : delta (pathOf p a) r k ≠ (1 : ℤ) % (RING_M : ℤ) := fun h => hno (Or.inr h)
    exact mt (delta_zero _ _ _).mp (off_step_miss (pathOf p a) r k hidx_ne hm1 hp1).1

private theorem pCard_aliveFrom_ge (p : Pos) (r : Route) {M M_post l : ℕ}
    (hgap : M + 10 ≤ M_post) (hMl : M_post ≤ l) (hl49 : l ≤ 49) (u_M : ℤ) :
    ((95 : ℚ) / 100) * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (aliveFrom p r M M_post l u_M) : ℚ) := by
  have hcov :
      pFinset (fun _ : PathID => True) ⊆
        pFinset (aliveFrom p r M M_post l u_M) ∪
        pFinset (atTargetPath p r M (M_post - M) u_M 0) ∪
        (Finset.Ico M_post l).biUnion (fun k =>
          pFinset (atTargetPath p r M (k - M) u_M (-1)) ∪
          pFinset (atTargetPath p r M (k - M) u_M 1)) := by
    intro a _
    by_cases hal : aliveFrom p r M M_post l u_M a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pFinset.mpr hal))
    · unfold aliveFrom at hal
      push Not at hal
      by_cases hz : advance M (M_post - M) u_M (pathOf p a) r = 0
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (mem_pFinset.mpr ?_))
        simpa only [atTargetPath, Int.zero_emod] using hz
      · obtain ⟨k, hk1, hk2, hhit⟩ := hal hz
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, ?_⟩)
        rw [Finset.mem_union]
        exact hhit.imp mem_pFinset.mpr mem_pFinset.mpr
  have hcard_le :
      2 ^ 50 ≤ pCard (aliveFrom p r M M_post l u_M) +
        pCard (atTargetPath p r M (M_post - M) u_M 0) +
        ∑ k ∈ Finset.Ico M_post l,
          (pCard (atTargetPath p r M (k - M) u_M (-1)) +
           pCard (atTargetPath p r M (k - M) u_M 1)) := by
    have hT : pCard (fun _ : PathID => True) = 2 ^ 50 := pCard_univ fun _ => trivial
    rw [← hT]
    simp only [pCard_def]
    calc (pFinset (fun _ : PathID => True)).card
        ≤ (pFinset (aliveFrom p r M M_post l u_M) ∪
            pFinset (atTargetPath p r M (M_post - M) u_M 0) ∪
            (Finset.Ico M_post l).biUnion (fun k =>
              pFinset (atTargetPath p r M (k - M) u_M (-1)) ∪
              pFinset (atTargetPath p r M (k - M) u_M 1))).card := Finset.card_le_card hcov
      _ ≤ (pFinset (aliveFrom p r M M_post l u_M) ∪
            pFinset (atTargetPath p r M (M_post - M) u_M 0)).card +
            ((Finset.Ico M_post l).biUnion (fun k =>
              pFinset (atTargetPath p r M (k - M) u_M (-1)) ∪
              pFinset (atTargetPath p r M (k - M) u_M 1))).card := Finset.card_union_le _ _
      _ ≤ (pFinset (aliveFrom p r M M_post l u_M)).card +
            (pFinset (atTargetPath p r M (M_post - M) u_M 0)).card +
            ∑ k ∈ Finset.Ico M_post l,
              ((pFinset (atTargetPath p r M (k - M) u_M (-1))).card +
               (pFinset (atTargetPath p r M (k - M) u_M 1)).card) := by
            have hu1 := Finset.card_union_le (pFinset (aliveFrom p r M M_post l u_M))
              (pFinset (atTargetPath p r M (M_post - M) u_M 0))
            have hu2 : ((Finset.Ico M_post l).biUnion (fun k =>
                pFinset (atTargetPath p r M (k - M) u_M (-1)) ∪
                pFinset (atTargetPath p r M (k - M) u_M 1))).card ≤
                ∑ k ∈ Finset.Ico M_post l,
                  ((pFinset (atTargetPath p r M (k - M) u_M (-1))).card +
                   (pFinset (atTargetPath p r M (k - M) u_M 1)).card) :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _)
            omega
  have hz0 : (pCard (atTargetPath p r M (M_post - M) u_M 0) : ℚ) ≤
      (1 / 1024 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) :=
    (pCard_atTargetPath_le_cost_tail p r (by omega) (by omega) (wide := false) u_M 0).trans
      (mul_le_mul_of_nonneg_right (cost_tail_le_inv1024 (by omega)) (by positivity))
  have hsum_tight :
      (∑ k ∈ Finset.Ico M_post l,
        ((pCard (atTargetPath p r M (k - M) u_M (-1)) : ℚ) +
         (pCard (atTargetPath p r M (k - M) u_M 1) : ℚ))) ≤
      ((41 : ℚ) / 1024) * ((2 ^ 50 : ℕ) : ℚ) := by
    have hterm : ∀ k ∈ Finset.Ico M_post l,
        ((pCard (atTargetPath p r M (k - M) u_M (-1)) : ℚ) +
         (pCard (atTargetPath p r M (k - M) u_M 1) : ℚ)) ≤
        ((2 / 2048 : ℚ) + if k = M_post then (1 / 1024 : ℚ) else 0) * ((2 ^ 50 : ℕ) : ℚ) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have hkM49 : M + (k - M) ≤ 49 := by omega
      split_ifs with hkeq
      · have hk10 : 10 ≤ k - M := by omega
        have h1 := (pCard_atTargetPath_le_cost_tail p r hkM49 (by omega) (wide := false) u_M (-1)).trans
          (mul_le_mul_of_nonneg_right (cost_tail_le_inv1024 hk10) (by positivity))
        have h2 := (pCard_atTargetPath_le_cost_tail p r hkM49 (by omega) (wide := false) u_M 1).trans
          (mul_le_mul_of_nonneg_right (cost_tail_le_inv1024 hk10) (by positivity))
        linarith
      · have hk11 : 11 ≤ k - M := by omega
        have h1 := (pCard_atTargetPath_le_cost_tail p r hkM49 (by omega) (wide := false) u_M (-1)).trans
          (mul_le_mul_of_nonneg_right (cost_tail_le_inv2048 hk11) (by positivity))
        have h2 := (pCard_atTargetPath_le_cost_tail p r hkM49 (by omega) (wide := false) u_M 1).trans
          (mul_le_mul_of_nonneg_right (cost_tail_le_inv2048 hk11) (by positivity))
        linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_le39 : ((Finset.Ico M_post l).card : ℚ) ≤ 39 := by
      exact_mod_cast (show (Finset.Ico M_post l).card ≤ 39 by rw [Nat.card_Ico]; omega)
    have hite : (∑ k ∈ Finset.Ico M_post l, if k = M_post then (1 / 1024 : ℚ) else 0) ≤
        (1 / 1024 : ℚ) := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    linarith
  have hcard_q : ((2 ^ 50 : ℕ) : ℚ) ≤
      (pCard (aliveFrom p r M M_post l u_M) : ℚ) +
      (pCard (atTargetPath p r M (M_post - M) u_M 0) : ℚ) +
      ∑ k ∈ Finset.Ico M_post l,
        ((pCard (atTargetPath p r M (k - M) u_M (-1)) : ℚ) +
         (pCard (atTargetPath p r M (k - M) u_M 1) : ℚ)) := by
    exact_mod_cast hcard_le
  have h250_nn : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
  have hmargin : ((42 : ℚ) / 1024) * ((2 ^ 50 : ℕ) : ℚ) ≤ ((5 : ℚ) / 100) * ((2 ^ 50 : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right (by norm_num) h250_nn
  have hcast : ((2 ^ 50 : ℕ) : ℚ) = (2 : ℚ) ^ 50 := by push_cast; rfl
  rw [hcast] at hz0 hsum_tight hcard_q hmargin ⊢
  linarith

private theorem conditional_aliveFrom_hit_le_hMAX (p : Pos) (r : Route) {M M_post l : ℕ}
    (hgap : M + 10 ≤ M_post) (hMl : M_post < l) (hl49 : l < 49) (u_M y : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ)) :
    (pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a ∧
        delta (pathOf p a) r l = y % (RING_M : ℤ)) : ℚ) ≤
      (pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a) : ℚ) * hMAX := by
  have hL : M + 1 ≤ 50 := by omega
  have heqv :
      pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a ∧ delta (pathOf p a) r l = y % (RING_M : ℤ)) =
      pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a) := by
    refine pCard_ext fun a => and_congr_right fun hEa => and_congr_right fun _ => ?_
    have hadv : advance M (l - M) u_M (pathOf p a) r = delta (pathOf p a) r l := by
      rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
    simp only [atTargetPath, hadv]
  rw [heqv]
  have h1 := pCard_splitPath_mul (M + 1) hL E (aliveFrom p r M M_post l u_M) hEpre
    (fun _ _ hab => aliveFrom_depends_suffix p r hL u_M hab)
  have h2 := pCard_splitPath_mul (M + 1) hL E
    (fun a => aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a) hEpre
    (fun _ _ hab => and_congr (aliveFrom_depends_suffix p r hL u_M hab)
      (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M y))
  have h1q : (pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
      (pCard E : ℚ) * (pCard (aliveFrom p r M M_post l u_M) : ℚ) := by exact_mod_cast h1
  have h2q : (pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a ∧
        atTargetPath p r M (l - M) u_M y a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
      (pCard E : ℚ) * (pCard (fun a => aliveFrom p r M M_post l u_M a ∧
        atTargetPath p r M (l - M) u_M y a) : ℚ) := by exact_mod_cast h2
  have huncond :
      (pCard (fun a => aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a) : ℚ) ≤
      (pCard (aliveFrom p r M M_post l u_M) : ℚ) * hMAX := by
    have hnum : (pCard (fun a => aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a) : ℚ) ≤
        (1 / 2048 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) := by
      have hm : (pCard (fun a => aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a) : ℚ) ≤
          (pCard (atTargetPath p r M (l - M) u_M y) : ℚ) := by
        exact_mod_cast pCard_mono (P := fun a => aliveFrom p r M M_post l u_M a ∧
          atTargetPath p r M (l - M) u_M y a) (Q := atTargetPath p r M (l - M) u_M y) fun _ h => h.2
      have hMl49 : M + (l - M) ≤ 49 := by omega
      have h11 : 11 ≤ l - M := by omega
      exact hm.trans ((pCard_atTargetPath_le_cost_tail p r hMl49 (by omega) (wide := false) u_M y).trans
        (mul_le_mul_of_nonneg_right (cost_tail_le_inv2048 h11) (by positivity)))
    have hden := pCard_aliveFrom_ge p r hgap (l := l) (by omega) (by omega) u_M
    have h250_nn : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
    unfold hMAX
    nlinarith
  have h250 : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  refine le_of_mul_le_mul_right ?_ h250
  rw [h2q]
  calc (pCard E : ℚ) *
          (pCard (fun a => aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a) : ℚ)
      ≤ (pCard E : ℚ) * ((pCard (aliveFrom p r M M_post l u_M) : ℚ) * hMAX) :=
        mul_le_mul_of_nonneg_left huncond (Nat.cast_nonneg _)
    _ = ((pCard E : ℚ) * (pCard (aliveFrom p r M M_post l u_M) : ℚ)) * hMAX := by ring
    _ = ((pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ)) * hMAX := by
        rw [← h1q]
    _ = (pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a) : ℚ) * hMAX * ((2 ^ 50 : ℕ) : ℚ) := by
        ring

private theorem single_layer_dom_aliveFrom_max (p : Pos) (r : Route) {M M_post : ℕ}
    (hgap : M + 10 ≤ M_post) (hM49 : M_post ≤ 49) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ)) :
    ∀ (rem l : ℕ), l + rem = 49 → M_post < l →
      ∀ (G : (Fin rem → Bool × Bool) → Bool → ℚ), MonoG rem G →
        pSum (fun a => E a ∧ aliveFrom p r M M_post l u_M a)
          (fun a => G (remTrace p r a l rem) (termOn p r a)) ≤
        (pCard (fun a => E a ∧ aliveFrom p r M M_post l u_M a) : ℚ) *
          chainEval rem (uOf l) (.ofR .MAX) (fun tr stF => G tr (isOn stF)) := by
  intro rem
  induction rem with
  | zero =>
    intro l hl hMl G hG
    have hl49 : l = 49 := by omega
    subst hl49
    have hcongr :
        pSum (fun a => E a ∧ aliveFrom p r M M_post 49 u_M a)
          (fun a => G (remTrace p r a 49 0) (termOn p r a)) =
        pSum (fun a => E a ∧ aliveFrom p r M M_post 49 u_M a)
          (fun _ => G Fin.elim0 false) := by
      refine pSum_congr fun a ⟨hEa, hal⟩ => ?_
      have hne0 := aliveFrom_ne_zero p r (by omega) (by omega) u_M (hEdel a hEa) hal
      have hne49 : (pathOf p a).index 49 ≠ r.index 49 := mt (delta_zero _ _ _).mpr hne0
      rw [remTrace_zero]
      simp [termOn, hne49]
    rw [hcongr, pSum_const]
    exact le_rfl
  | succ rem ih =>
    intro l hl hMl G hG
    have hl49 : l < 49 := by omega
    have hrem : (l + 1) + rem = 49 := by omega
    let A : PathID → Prop := fun a => E a ∧ aliveFrom p r M M_post l u_M a
    let ApJ : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)
    let Aoth : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)
    let Amiss : PathID → Prop := fun a => E a ∧ aliveFrom p r M M_post (l + 1) u_M a
    have hdisj_pJ_oth : ∀ a, ¬ (ApJ a ∧ Aoth a) := by
      intro a ⟨h1, h2⟩
      have heq := h1.2.symm.trans h2.2
      cases hb : r.branch l <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
    have hmiss_iff : ∀ a, Amiss a ↔ A a ∧ ¬ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
        delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)) := by
      intro a
      constructor
      · rintro ⟨hEa, hal1⟩
        have hal0 : aliveFrom p r M M_post l u_M a :=
          ⟨hal1.1, fun k hk1 hk2 => hal1.2 k hk1 (by omega)⟩
        refine ⟨⟨hEa, hal0⟩, fun hhit => ?_⟩
        have hadv : advance M (l - M) u_M (pathOf p a) r = delta (pathOf p a) r l := by
          rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
        have hno := hal1.2 l (by omega) (Nat.lt_succ_self l)
        simp only [atTargetPath, hadv] at hno
        cases hb : r.branch l <;> simp only [bits, bit, hb, Bool.not_false, Bool.not_true,
          Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at hhit
        · rcases hhit with h | h
          · exact hno (Or.inl h)
          · exact hno (Or.inr h)
        · rcases hhit with h | h
          · exact hno (Or.inr h)
          · exact hno (Or.inl h)
      · rintro ⟨⟨hEa, hal0⟩, hnot⟩
        refine ⟨hEa, hal0.1, fun k hk1 hk2 => ?_⟩
        by_cases hkl : k < l
        · exact hal0.2 k hk1 hkl
        · have hkeq : k = l := by omega
          subst k
          have hadv : advance M (l - M) u_M (pathOf p a) r = delta (pathOf p a) r l := by
            rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
          simp only [atTargetPath, hadv]
          intro hhit
          apply hnot
          cases hb : r.branch l <;> simp only [bits, bit, hb, Bool.not_false, Bool.not_true,
            Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
          · exact hhit
          · exact hhit.symm
    have hA_card : pCard A = pCard ApJ + pCard Aoth + pCard Amiss := by
      have h1 := pCard_disj2 A (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
        delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
      have h2 : pCard (fun a => A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
          delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))) =
          pCard ApJ + pCard Aoth := by
        have h2' := pCard_disj2 (fun a => A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
            delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)))
          (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
        rw [h2']
        congr 1
        · exact pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
        · exact pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.1.2.resolve_left h.2⟩,
            fun h => ⟨⟨h.1, Or.inr h.2⟩, fun h1 => hdisj_pJ_oth a ⟨⟨h.1, h1⟩, h⟩⟩⟩
      rw [h1, h2, pCard_ext hmiss_iff]
    have hA_sum :
        pSum A (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
        pSum ApJ (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
        pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
        pSum Amiss (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
      have h1 := pSum_disj2 A (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
        delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
        (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a))
      have h2 : pSum (fun a => A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
          delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)))
          (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
          pSum ApJ (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
          pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
        have h2' := pSum_disj2 (fun a => A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
            delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)))
          (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
          (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a))
        rw [h2']
        congr 1
        · exact pSum_ext _ fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
        · exact pSum_ext _ fun a => ⟨fun h => ⟨h.1.1, h.1.2.resolve_left h.2⟩,
            fun h => ⟨⟨h.1, Or.inr h.2⟩, fun h1 => hdisj_pJ_oth a ⟨⟨h.1, h1⟩, h⟩⟩⟩
      rw [h1, h2, pSum_ext _ hmiss_iff]
    have hA_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
        (A a ↔ A b) := by
      intro a b hab
      have habM : (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 := by
        apply Fin.ext
        have hv : a.val % 2 ^ (l + 1) = b.val % 2 ^ (l + 1) := congrArg Fin.val hab
        have hdiv : 2 ^ (M + 1) ∣ 2 ^ (l + 1) := Nat.pow_dvd_pow 2 (by omega)
        calc a.val % 2 ^ (M + 1) = (a.val % 2 ^ (l + 1)) % 2 ^ (M + 1) :=
              (Nat.mod_mod_of_dvd a.val hdiv).symm
          _ = (b.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := by rw [hv]
          _ = b.val % 2 ^ (M + 1) := Nat.mod_mod_of_dvd b.val hdiv
      refine and_congr (hEpre a b habM) (and_congr ?_ ?_)
      · have hw : window (M + 1) (M_post - M) (pathOf p a) = window (M + 1) (M_post - M) (pathOf p b) := by
          funext i; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := i.isLt; omega)
        simp only [advance, hw]
      · refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk2 => not_congr ?_
        have hw : window (M + 1) (k - M) (pathOf p a) = window (M + 1) (k - M) (pathOf p b) := by
          funext i; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := i.isLt; omega)
        simp only [atTargetPath, advance, hw]
    have hApJ_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
        (ApJ a ↔ ApJ b) := fun a b hab =>
      and_congr (hA_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)])
    have hAoth_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
        (Aoth a ↔ Aoth b) := fun a b hab =>
      and_congr (hA_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)])
    let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
      chainEval rem (nextU (uOf l)) (nextStepState (uOf l) st')
        (fun rest stF => G (Fin.cons (mc, mw) rest) (isOn stF))
    have hF_mono : ∀ s1 s2 mc1 mc2 mw1 mw2, StepLe s1 s2 →
        (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) → F s1 mc1 mw1 ≤ F s2 mc2 mw2 := by
      intro s1 s2 mc1 mc2 mw1 mw2 hs hmc hmw
      have h1 : F s1 mc1 mw1 ≤ F s1 mc2 mw2 :=
        chainEval_mono_fun rem (nextU (uOf l)) (nextStepState (uOf l) s1) fun rest stF =>
          hG.2 _ _ _ _ (traceLe_cons ⟨hmc, hmw⟩ (traceLe_refl rest)) id
      have h2 : F s1 mc2 mw2 ≤ F s2 mc2 mw2 :=
        chainEval_mono rem (nextU (uOf l)) _ (nextStepState_mono (uOf l) hs) fun t1 t2 st1 st2 ht hst =>
          hG.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) (isOn_mono hst)
      exact h1.trans h2
    -- Bound ApJ, Aoth, Amiss matching `collapseEval hMAX`!
    have hApJ_le : pSum ApJ (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
        (pCard ApJ : ℚ) * ((1 / 2 : ℚ) * F (.ofR .ON_P) false false + (1 / 2 : ℚ) * F (.ofR .MAX) false false) := by
      refine (single_layer_dom_pJoin p r hl ApJ hApJ_pre (fun _ h => h.2) G hG).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : F (.ofR .ON_0) false false ≤ F (.ofR .ON_P) false false :=
        hF_mono _ _ _ _ _ _ rstateLe_on0_onP id id
      have h2 : F (bktOf (uOf l)) false false ≤ F (.ofR .MAX) false false :=
        hF_mono _ _ _ _ _ _ (stepLe_bktOf_max (uOf l)) id id
      linarith
    have hAoth_le : pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
        (pCard Aoth : ℚ) * ((1 / 2 : ℚ) * F (.ofR .MAX) true false + (1 / 2 : ℚ) * F (.ofR .MAX) false true) := by
      refine (single_layer_dom_other p r hl Aoth hAoth_pre (fun _ h => h.2) G hG).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : F (bktOf (uOf l)) true false ≤ F (.ofR .MAX) true false :=
        hF_mono _ _ _ _ _ _ (stepLe_bktOf_max (uOf l)) id id
      have h2 : F .C4_0 false true ≤ F (.ofR .MAX) false true :=
        hF_mono _ _ _ _ _ _ stepLe_c40_max id id
      linarith
    have hAmiss_le : pSum Amiss (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
        (pCard Amiss : ℚ) * F (.ofR .MAX) false false := by
      have hstep : ∀ a, Amiss a → stepMask p r a l = (false, false) := by
        intro a ha
        have ⟨⟨hEa, hal0⟩, hnot⟩ := (hmiss_iff a).mp ha
        have hne0 := aliveFrom_ne_zero p r (by omega) (by omega) u_M (hEdel a hEa) hal0
        have hidx_ne : (pathOf p a).index l ≠ r.index l := mt (delta_zero _ _ _).mpr hne0
        have hm1 : delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ) := by
          intro h; apply hnot
          cases hb : r.branch l <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
        have hp1 : delta (pathOf p a) r l ≠ (1 : ℤ) % (RING_M : ℤ) := by
          intro h; apply hnot
          cases hb : r.branch l <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
        have hm := off_step_miss (pathOf p a) r l hidx_ne hm1 hp1
        simp [stepMask, hm.2.1, hm.2.2]
      have hcongr : pSum Amiss (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
          pSum Amiss (fun a => G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a)) :=
        pSum_congr fun a ha => by rw [remTrace_succ, hstep a ha]
      rw [hcongr]
      have hih := ih (l + 1) hrem (by omega) (fun rest b => G (Fin.cons (false, false) rest) b)
        (monoG_cons hG false false)
      have hns : nextStepState (uOf l) (.ofR .MAX) = .ofR .MAX := by
        unfold nextStepState; split <;> rfl
      simpa only [F, nextU_uOf, hns] using hih
    -- Combine via `collapseEval hMAX`!
    have hpJ_bd : (pCard ApJ : ℚ) ≤ (pCard A : ℚ) * hMAX := by
      have h := conditional_aliveFrom_hit_le_hMAX p r hgap hMl hl49 u_M
        (GateA.PrimeRing.pJoin (bits r l)) E hEpre hEdel
      simpa only [A, ApJ, and_assoc] using h
    have hoth_bd : (pCard Aoth : ℚ) ≤ (pCard A : ℚ) * hMAX := by
      have h := conditional_aliveFrom_hit_le_hMAX p r hgap hMl hl49 u_M
        (GateA.PrimeRing.pJoin (bit (!r.branch l))) E hEpre hEdel
      simpa only [A, Aoth, and_assoc] using h
    have hcard_q : (pCard Amiss : ℚ) = (pCard A : ℚ) - (pCard ApJ : ℚ) - (pCard Aoth : ℚ) := by
      have h : (pCard A : ℚ) = (pCard ApJ : ℚ) + (pCard Aoth : ℚ) + (pCard Amiss : ℚ) := by
        exact_mod_cast hA_card
      linarith
    have hF1 : F (.ofR .MAX) false false ≤ F (.ofR .ON_P) false false :=
      hF_mono _ _ _ _ _ _ rstateLe_max_onP id id
    have hF2 : F (.ofR .MAX) false false ≤ F (.ofR .MAX) true false :=
      hF_mono _ _ _ _ _ _ (stepLe_refl _) (fun h => Bool.noConfusion h) id
    have hF3 : F (.ofR .MAX) false false ≤ F (.ofR .MAX) false true :=
      hF_mono _ _ _ _ _ _ (stepLe_refl _) id (fun h => Bool.noConfusion h)
    have hce : chainEval (rem + 1) (uOf l) (.ofR .MAX) (fun tr stF => G tr (isOn stF)) =
        (hMAX / 2) * F (.ofR .ON_P) false false + (hMAX / 2) * F (.ofR .MAX) false false +
        (hMAX / 2) * F (.ofR .MAX) true false + (hMAX / 2) * F (.ofR .MAX) false true +
        (1 - 2 * hMAX) * F (.ofR .MAX) false false := by
      simp only [chainEval, stepEval, collapseEval, F]
    rw [hA_sum, hce]
    have hsum_le :
        pSum ApJ (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
        pSum Aoth (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
        pSum Amiss (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
        (pCard ApJ : ℚ) * ((1 / 2 : ℚ) * F (.ofR .ON_P) false false + (1 / 2 : ℚ) * F (.ofR .MAX) false false) +
        (pCard Aoth : ℚ) * ((1 / 2 : ℚ) * F (.ofR .MAX) true false + (1 / 2 : ℚ) * F (.ofR .MAX) false true) +
        (pCard Amiss : ℚ) * F (.ofR .MAX) false false := by linarith
    refine hsum_le.trans ?_
    rw [hcard_q]
    nlinarith

/-- **Post-Gap (`M + 10 ≤ M_post ≤ 49`) Arbitrary-Residue Domination (`single_layer_dom_after10_onP`)**:
After a 10-layer gap from ANY fixed layer-`M` residue `u_M`, the entire remaining trace from
`M_post` to `49` (including `M_post = 49`) is stochastically dominated by `.ofR .ON_P`. -/
theorem single_layer_dom_after10_onP (p : Pos) (r : Route) {M M_post rem : ℕ}
    (hgap : M + 10 ≤ M_post) (hrem : M_post + rem = 49) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 →
      (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a M_post rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
  cases rem with
  | zero =>
    have hM49 : M_post = 49 := by omega
    subst hM49
    calc pSum E (fun a => G (remTrace p r a 49 0) (termOn p r a))
        ≤ pSum E (fun _ => G Fin.elim0 true) := by
          have : DecidablePred E := Classical.decPred E
          rw [pSum_eq_sum E, pSum_eq_sum E]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [remTrace_zero]
          exact hG.2 Fin.elim0 Fin.elim0 (termOn p r a) true (traceLe_refl _) fun _ => rfl
      _ = (pCard E : ℚ) * chainEval 0 (uOf 49) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
          rw [pSum_const]; rfl
  | succ rem =>
    have hrem1 : (M_post + 1) + rem = 49 := by omega
    let E0 : PathID → Prop := fun a => E a ∧ delta (pathOf p a) r M_post = 0
    let EpJ : PathID → Prop := fun a => E a ∧ delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)
    let Eoth : PathID → Prop := fun a => E a ∧ delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bit (!r.branch M_post)) % (RING_M : ℤ)
    let Emiss : PathID → Prop := fun a => E a ∧ aliveFrom p r M M_post (M_post + 1) u_M a
    have hdisj01 : ∀ a, ¬ (E0 a ∧ EpJ a) := fun a ⟨h1, h2⟩ => by
      have heq := h1.2.symm.trans h2.2
      cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
    have hdisj02 : ∀ a, ¬ (E0 a ∧ Eoth a) := fun a ⟨h1, h2⟩ => by
      have heq := h1.2.symm.trans h2.2
      cases hb : r.branch M_post <;> simp [bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
    have hdisj12 : ∀ a, ¬ (EpJ a ∧ Eoth a) := fun a ⟨h1, h2⟩ => by
      have heq := h1.2.symm.trans h2.2
      cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
    have hmiss_iff : ∀ a, Emiss a ↔ E a ∧
        ¬ (delta (pathOf p a) r M_post = 0 ∨
           delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ) ∨
           delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bit (!r.branch M_post)) % (RING_M : ℤ)) := by
      intro a
      constructor
      · rintro ⟨hEa, hz, hno⟩
        have hadv : advance M (M_post - M) u_M (pathOf p a) r = delta (pathOf p a) r M_post := by
          rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
        rw [hadv] at hz
        have hno' := hno M_post le_rfl (Nat.lt_succ_self M_post)
        simp only [atTargetPath, hadv] at hno'
        refine ⟨hEa, fun hor => ?_⟩
        rcases hor with h0 | h1 | h2
        · exact hz h0
        · cases hb : r.branch M_post <;> simp only [bits, bit, hb, Bool.toNat_false, Bool.toNat_true,
            GateA.PrimeRing.pJoin] at h1
          · exact hno' (Or.inl h1)
          · exact hno' (Or.inr h1)
        · cases hb : r.branch M_post <;> simp only [bit, hb, Bool.not_false, Bool.not_true,
            Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at h2
          · exact hno' (Or.inr h2)
          · exact hno' (Or.inl h2)
      · rintro ⟨hEa, hnot⟩
        have hadv : advance M (M_post - M) u_M (pathOf p a) r = delta (pathOf p a) r M_post := by
          rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
        refine ⟨hEa, ?_, fun k hk1 hk2 => ?_⟩
        · rw [hadv]; exact fun h0 => hnot (Or.inl h0)
        · have hkeq : k = M_post := by omega
          subst k
          simp only [atTargetPath, hadv]
          intro hhit
          apply hnot; right
          cases hb : r.branch M_post <;> simp only [bits, bit, hb, Bool.not_false, Bool.not_true,
            Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
          · exact hhit
          · exact hhit.symm
    let hit3 : PathID → Prop := fun a =>
      delta (pathOf p a) r M_post = 0 ∨
      delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ) ∨
      delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bit (!r.branch M_post)) % (RING_M : ℤ)
    have hE_card : pCard E = pCard E0 + pCard EpJ + pCard Eoth + pCard Emiss := by
      have h1 := pCard_disj2 E hit3
      have h2 := pCard_disj2 (fun a => E a ∧ hit3 a) (fun a => delta (pathOf p a) r M_post = 0)
      have h3 := pCard_disj2 (fun a => (E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0)
        (fun a => delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ))
      have he0 : pCard (fun a => (E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post = 0) = pCard E0 :=
        pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
      have he1 : pCard (fun a => ((E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
          delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)) = pCard EpJ :=
        pCard_ext fun a => ⟨fun h => ⟨h.1.1.1, h.2⟩,
          fun h => ⟨⟨⟨h.1, Or.inr (Or.inl h.2)⟩, fun h0 => hdisj01 a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
      have he2 : pCard (fun a => ((E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
          delta (pathOf p a) r M_post ≠ GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)) = pCard Eoth :=
        pCard_ext fun a => ⟨fun h => ⟨h.1.1.1, (h.1.1.2.resolve_left h.1.2).resolve_left h.2⟩,
          fun h => ⟨⟨⟨h.1, Or.inr (Or.inr h.2)⟩, fun h0 => hdisj02 a ⟨⟨h.1, h0⟩, h⟩⟩,
            fun h1 => hdisj12 a ⟨⟨h.1, h1⟩, h⟩⟩⟩
      have he3 : pCard (fun a => E a ∧ ¬ hit3 a) = pCard Emiss :=
        (pCard_ext hmiss_iff).symm
      rw [h1, h2, h3, he0, he1, he2, he3]; omega
    have hE_sum :
        pSum E (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) =
        pSum E0 (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
        pSum EpJ (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
        pSum Eoth (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
        pSum Emiss (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) := by
      have h1 := pSum_disj2 E hit3 (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a))
      have h2 := pSum_disj2 (fun a => E a ∧ hit3 a) (fun a => delta (pathOf p a) r M_post = 0)
        (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a))
      have h3 := pSum_disj2 (fun a => (E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0)
        (fun a => delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ))
        (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a))
      have he0 : pSum (fun a => (E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post = 0)
          (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) =
          pSum E0 (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) :=
        pSum_ext _ fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
      have he1 : pSum (fun a => ((E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
          delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ))
          (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) =
          pSum EpJ (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) :=
        pSum_ext _ fun a => ⟨fun h => ⟨h.1.1.1, h.2⟩,
          fun h => ⟨⟨⟨h.1, Or.inr (Or.inl h.2)⟩, fun h0 => hdisj01 a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
      have he2 : pSum (fun a => ((E a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
          delta (pathOf p a) r M_post ≠ GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ))
          (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) =
          pSum Eoth (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) :=
        pSum_ext _ fun a => ⟨fun h => ⟨h.1.1.1, (h.1.1.2.resolve_left h.1.2).resolve_left h.2⟩,
          fun h => ⟨⟨⟨h.1, Or.inr (Or.inr h.2)⟩, fun h0 => hdisj02 a ⟨⟨h.1, h0⟩, h⟩⟩,
            fun h1 => hdisj12 a ⟨⟨h.1, h1⟩, h⟩⟩⟩
      rw [h1, h2, h3, he0, he1, he2, pSum_ext _ hmiss_iff]; ring
    have hE_pre_mp : ∀ a b, (splitPath (M_post + 1) (by omega) a).1 = (splitPath (M_post + 1) (by omega) b).1 →
        (E a ↔ E b) := by
      intro a b hab
      apply hEpre
      apply Fin.ext
      have hv : a.val % 2 ^ (M_post + 1) = b.val % 2 ^ (M_post + 1) := congrArg Fin.val hab
      have hdiv : 2 ^ (M + 1) ∣ 2 ^ (M_post + 1) := Nat.pow_dvd_pow 2 (by omega)
      calc a.val % 2 ^ (M + 1) = (a.val % 2 ^ (M_post + 1)) % 2 ^ (M + 1) :=
            (Nat.mod_mod_of_dvd a.val hdiv).symm
        _ = (b.val % 2 ^ (M_post + 1)) % 2 ^ (M + 1) := by rw [hv]
        _ = b.val % 2 ^ (M + 1) := Nat.mod_mod_of_dvd b.val hdiv
    have hE0_pre : ∀ a b, (splitPath (M_post + 1) (by omega) a).1 = (splitPath (M_post + 1) (by omega) b).1 →
        (E0 a ↔ E0 b) := fun a b hab =>
      and_congr (hE_pre_mp a b hab) (by rw [pathOf_delta_depends_prefix p r (M_post + 1) (by omega) hab (Nat.lt_succ_self M_post)])
    have hEpJ_pre : ∀ a b, (splitPath (M_post + 1) (by omega) a).1 = (splitPath (M_post + 1) (by omega) b).1 →
        (EpJ a ↔ EpJ b) := fun a b hab =>
      and_congr (hE_pre_mp a b hab) (by rw [pathOf_delta_depends_prefix p r (M_post + 1) (by omega) hab (Nat.lt_succ_self M_post)])
    have hEoth_pre : ∀ a b, (splitPath (M_post + 1) (by omega) a).1 = (splitPath (M_post + 1) (by omega) b).1 →
        (Eoth a ↔ Eoth b) := fun a b hab =>
      and_congr (hE_pre_mp a b hab) (by rw [pathOf_delta_depends_prefix p r (M_post + 1) (by omega) hab (Nat.lt_succ_self M_post)])
    let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
      chainEval rem (nextU (uOf M_post)) (nextStepState (uOf M_post) st')
        (fun rest stF => G (Fin.cons (mc, mw) rest) (isOn stF))
    have hF_mono : ∀ s1 s2 mc1 mc2 mw1 mw2, StepLe s1 s2 →
        (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) → F s1 mc1 mw1 ≤ F s2 mc2 mw2 := by
      intro s1 s2 mc1 mc2 mw1 mw2 hs hmc hmw
      have h1 : F s1 mc1 mw1 ≤ F s1 mc2 mw2 :=
        chainEval_mono_fun rem (nextU (uOf M_post)) (nextStepState (uOf M_post) s1) fun rest stF =>
          hG.2 _ _ _ _ (traceLe_cons ⟨hmc, hmw⟩ (traceLe_refl rest)) id
      have h2 : F s1 mc2 mw2 ≤ F s2 mc2 mw2 :=
        chainEval_mono rem (nextU (uOf M_post)) _ (nextStepState_mono (uOf M_post) hs)
          fun t1 t2 st1 st2 ht hst => hG.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) (isOn_mono hst)
      exact h1.trans h2
    let onPVal : ℚ := (1 / 2 : ℚ) * F (.ofR .ON_P) false true + (1 / 2 : ℚ) * F (.ofR .MAX) true false
    have hE0_le : pSum E0 (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤
        (pCard E0 : ℚ) * onPVal := by
      refine (single_layer_dom_on_pSum p r hrem E0 hE0_pre (fun _ h => h.2) G hG).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : chainEval (rem + 1) (uOf M_post) (.ofR .ON_0) (fun tr stF => G tr (isOn stF)) ≤
          chainEval (rem + 1) (uOf M_post) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) :=
        chainEval_mono (rem + 1) (uOf M_post) _ rstateLe_on0_onP
          fun t1 t2 st1 st2 ht hst => hG.2 t1 t2 _ _ ht (isOn_mono hst)
      simpa only [chainEval, stepEval, F, onPVal] using h1
    have hEpJ_le : pSum EpJ (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤
        (pCard EpJ : ℚ) * onPVal := by
      refine (single_layer_dom_pJoin p r hrem EpJ hEpJ_pre (fun _ h => h.2) G hG).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : F (.ofR .ON_0) false false ≤ F (.ofR .ON_P) false true :=
        hF_mono _ _ _ _ _ _ rstateLe_on0_onP (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      have h2 : F (bktOf (uOf M_post)) false false ≤ F (.ofR .MAX) true false :=
        hF_mono _ _ _ _ _ _ (stepLe_bktOf_max (uOf M_post)) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      dsimp only [onPVal]; linarith
    have hEoth_le : pSum Eoth (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤
        (pCard Eoth : ℚ) * onPVal := by
      refine (single_layer_dom_other p r hrem Eoth hEoth_pre (fun _ h => h.2) G hG).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h1 : F (bktOf (uOf M_post)) true false ≤ F (.ofR .MAX) true false :=
        hF_mono _ _ _ _ _ _ (stepLe_bktOf_max (uOf M_post)) id id
      have h2 : F .C4_0 false true ≤ F (.ofR .ON_P) false true :=
        hF_mono _ _ _ _ _ _ stepLe_c40_onP id id
      dsimp only [onPVal]; linarith
    have hEmiss_le : pSum Emiss (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤
        (pCard Emiss : ℚ) * onPVal := by
      have hstep : ∀ a, Emiss a → stepMask p r a M_post = (false, false) := by
        intro a ha
        have ⟨_, hnot⟩ := (hmiss_iff a).mp ha
        have hidx_ne : (pathOf p a).index M_post ≠ r.index M_post :=
          mt (delta_zero _ _ _).mpr (fun h0 => hnot (Or.inl h0))
        have hm1 : delta (pathOf p a) r M_post ≠ (-1 : ℤ) % (RING_M : ℤ) := by
          intro h; apply hnot; right
          cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
        have hp1 : delta (pathOf p a) r M_post ≠ (1 : ℤ) % (RING_M : ℤ) := by
          intro h; apply hnot; right
          cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
        have hm := off_step_miss (pathOf p a) r M_post hidx_ne hm1 hp1
        simp [stepMask, hm.2.1, hm.2.2]
      have hcongr : pSum Emiss (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) =
          pSum Emiss (fun a => G (Fin.cons (false, false) (remTrace p r a (M_post + 1) rem)) (termOn p r a)) :=
        pSum_congr fun a ha => by rw [remTrace_succ, hstep a ha]
      rw [hcongr]
      have hih := single_layer_dom_aliveFrom_max p r hgap (by omega) u_M E hEpre hEdel rem (M_post + 1)
        hrem1 (Nat.lt_succ_self M_post) (fun rest b => G (Fin.cons (false, false) rest) b)
        (monoG_cons hG false false)
      have hns : nextStepState (uOf M_post) (.ofR .MAX) = .ofR .MAX := by
        unfold nextStepState; split <;> rfl
      have hih' : pSum Emiss (fun a => G (Fin.cons (false, false) (remTrace p r a (M_post + 1) rem)) (termOn p r a)) ≤
          (pCard Emiss : ℚ) * F (.ofR .MAX) false false := by
        simpa only [F, nextU_uOf, hns] using hih
      refine hih'.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have hF1 : F (.ofR .MAX) false false ≤ F (.ofR .ON_P) false true :=
        hF_mono _ _ _ _ _ _ rstateLe_max_onP (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      have hF2 : F (.ofR .MAX) false false ≤ F (.ofR .MAX) true false :=
        hF_mono _ _ _ _ _ _ (stepLe_refl _) (fun h => Bool.noConfusion h) id
      dsimp only [onPVal]; linarith
    have hcard_q : (pCard E : ℚ) = (pCard E0 : ℚ) + (pCard EpJ : ℚ) + (pCard Eoth : ℚ) + (pCard Emiss : ℚ) := by
      exact_mod_cast hE_card
    have hce : chainEval (rem + 1) (uOf M_post) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) = onPVal := by
      simp only [chainEval, stepEval, F, onPVal]
    rw [hE_sum, hce, hcard_q]
    linarith

/-- **Single-Donor Simultaneous Prefix + Suffix Decoupling (`avgPaths1_before_index_after_le`)**:
For ANY `L + 11 ≤ M`, `10 ≤ M`, `M + 10 ≤ M_post`, `M_post + rem = 49`, `v < RING_M`,
simultaneously decouples a layer-`M` hit from ALL prefix layers `≤ L` AND ALL suffix layers `≥ M_post`! -/
theorem avgPaths1_before_index_after_le (p : Pos) (r : Route) {L M M_post rem : ℕ}
    (hgapPre : L + 11 ≤ M) (hM10 : 10 ≤ M) (hgapPost : M + 10 ≤ M_post) (hrem : M_post + rem = 49)
    {v : ℕ} (hv : v < RING_M)
    (G_pre : PathID → ℚ) (hGpre_nn : ∀ a, 0 ≤ G_pre a)
    (hGpre_dep : ∀ a b, (splitPath (L + 1) (by omega) a).1 = (splitPath (L + 1) (by omega) b).1 →
      G_pre a = G_pre b)
    (G_post : (Fin rem → Bool × Bool) → Bool → ℚ) (hGpost : MonoG rem G_post) :
    avgPaths1 (fun a =>
        if (pathOf p a).index M = v
        then G_pre a * G_post (remTrace p r a M_post rem) (termOn p r a) else 0) ≤
      (1 / 2048 : ℚ) * avgPaths1 G_pre *
        chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G_post tr (isOn stF)) := by
  have hL50 : L + 1 ≤ 50 := by omega
  have hM50 : M + 1 ≤ 50 := by omega
  let gVal (pre : Fin (2 ^ (L + 1))) : ℚ :=
    G_pre ((splitPath (L + 1) hL50).symm (pre, ⟨0, Nat.two_pow_pos _⟩))
  have hgVal_eq : ∀ a : PathID, G_pre a = gVal (splitPath (L + 1) hL50 a).1 := fun a =>
    hGpre_dep a _ (by simp)
  have hgVal_nn : ∀ pre, 0 ≤ gVal pre := fun pre => hGpre_nn _
  let u_M : ℤ := ((v : ℤ) - (r.index M : ℤ)) * (geom.Xinv M : ℤ)
  let cVal : ℚ := chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G_post tr (isOn stF))
  have hcVal_nn : 0 ≤ cVal := chainEval_nonneg rem (uOf M_post) (.ofR .ON_P) fun tr stF => hGpost.1 tr _
  have hper_pre : ∀ pre : Fin (2 ^ (L + 1)),
      pSum (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v)
        (fun a => G_pre a * G_post (remTrace p r a M_post rem) (termOn p r a)) ≤
      gVal pre * ((1 / 2048 : ℚ) * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ)) * cVal := by
    intro pre
    let Epre : PathID → Prop := fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v
    have hEpre_dep : ∀ a b, (splitPath (M + 1) hM50 a).1 = (splitPath (M + 1) hM50 b).1 →
        (Epre a ↔ Epre b) := by
      intro a b hab
      have habL : (splitPath (L + 1) hL50 a).1 = (splitPath (L + 1) hL50 b).1 := by
        apply Fin.ext
        have hv' : a.val % 2 ^ (M + 1) = b.val % 2 ^ (M + 1) := congrArg Fin.val hab
        have hdiv : 2 ^ (L + 1) ∣ 2 ^ (M + 1) := Nat.pow_dvd_pow 2 (by omega)
        calc a.val % 2 ^ (L + 1) = (a.val % 2 ^ (M + 1)) % 2 ^ (L + 1) :=
              (Nat.mod_mod_of_dvd a.val hdiv).symm
          _ = (b.val % 2 ^ (M + 1)) % 2 ^ (L + 1) := by rw [hv']
          _ = b.val % 2 ^ (L + 1) := Nat.mod_mod_of_dvd b.val hdiv
      have hidx := pathOf_index_depends_prefix p (M + 1) hM50 hab (l := M) (by omega)
      simp only [Epre, habL, hidx]
    have hEpre_del : ∀ a, Epre a → delta (pathOf p a) r M = u_M % (RING_M : ℤ) := fun a ha =>
      (index_eq_iff_delta_ring (pathOf p a) r hM10 hv).mp ha.2
    have hfactor :
        pSum Epre (fun a => G_pre a * G_post (remTrace p r a M_post rem) (termOn p r a)) =
        gVal pre * pSum Epre (fun a => G_post (remTrace p r a M_post rem) (termOn p r a)) := by
      have : DecidablePred Epre := Classical.decPred Epre
      rw [pSum_eq_sum Epre, pSum_eq_sum Epre, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 : (splitPath (L + 1) hL50 a).1 = pre := (Finset.mem_filter.mp ha).2.1
      rw [hgVal_eq a, h1]
    rw [hfactor]
    have hdom := single_layer_dom_after10_onP p r hgapPost hrem u_M Epre hEpre_dep hEpre_del G_post hGpost
    have hcard := pCard_prefix_and_index_le p hgapPre hM10 (by omega) pre hv
    calc gVal pre * pSum Epre (fun a => G_post (remTrace p r a M_post rem) (termOn p r a))
        ≤ gVal pre * ((pCard Epre : ℚ) * cVal) := mul_le_mul_of_nonneg_left hdom (hgVal_nn pre)
      _ = gVal pre * (pCard Epre : ℚ) * cVal := by ring
      _ ≤ gVal pre * ((1 / 2048 : ℚ) * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ)) * cVal :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (hgVal_nn pre)) hcVal_nn
  have hsum_eq :
      (∑ a : PathID,
        if (pathOf p a).index M = v
        then G_pre a * G_post (remTrace p r a M_post rem) (termOn p r a) else 0) =
      ∑ pre : Fin (2 ^ (L + 1)),
        pSum (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v)
          (fun a => G_pre a * G_post (remTrace p r a M_post rem) (termOn p r a)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PathID => (splitPath (L + 1) hL50 a).1)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun pre _ => ?_
    rw [pSum_eq_sum]
    have hfilt :
        (Finset.univ.filter fun a : PathID => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v) =
        (Finset.univ.filter fun a : PathID => (splitPath (L + 1) hL50 a).1 = pre).filter
          (fun a => (pathOf p a).index M = v) := by
      ext a; simp
    rw [hfilt]
    exact (Finset.sum_filter _ _).symm
  have hsumG : (∑ a : PathID, G_pre a) =
      ∑ pre : Fin (2 ^ (L + 1)), gVal pre * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ) := by
    rw [← (splitPath (L + 1) hL50).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pre _ => ?_
    have hconst : ∀ suf : Fin (2 ^ (50 - (L + 1))),
        G_pre ((splitPath (L + 1) hL50).symm (pre, suf)) = gVal pre := fun suf => by
      rw [hgVal_eq]; simp
    simp [hconst, mul_comm]
  unfold avgPaths1
  rw [hsum_eq, hsumG]
  have hsum_le :
      (∑ pre : Fin (2 ^ (L + 1)),
        pSum (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v)
          (fun a => G_pre a * G_post (remTrace p r a M_post rem) (termOn p r a))) ≤
      (1 / 2048 : ℚ) * (∑ pre : Fin (2 ^ (L + 1)), gVal pre * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ)) * cVal := by
    refine (Finset.sum_le_sum fun pre _ => hper_pre pre).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun pre _ => by ring
  calc (∑ pre : Fin (2 ^ (L + 1)),
          pSum (fun a => (splitPath (L + 1) hL50 a).1 = pre ∧ (pathOf p a).index M = v)
            (fun a => G_pre a * G_post (remTrace p r a M_post rem) (termOn p r a))) / (2 ^ 50 : ℚ)
      ≤ ((1 / 2048 : ℚ) * (∑ pre : Fin (2 ^ (L + 1)), gVal pre * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ)) * cVal) /
          (2 ^ 50 : ℚ) := div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = (1 / 2048 : ℚ) *
          ((∑ pre : Fin (2 ^ (L + 1)), gVal pre * ((2 ^ (50 - (L + 1)) : ℕ) : ℚ)) / (2 ^ 50 : ℚ)) *
          cVal := by ring

/-- Pure suffix-after-hit decoupling (no prefix gap required; only `10 ≤ M`, `M + 10 ≤ M_post`). -/
theorem avgPaths1_index_after_le (p : Pos) (r : Route) {t M M_post rem : ℕ}
    (ht : t ≤ 39) (hM10 : 10 + t ≤ M) (hgapPost : M + 10 ≤ M_post) (hrem : M_post + rem = 49)
    {v : ℕ} (hv : v < RING_M)
    (G_post : (Fin rem → Bool × Bool) → Bool → ℚ) (hGpost : MonoG rem G_post) :
    avgPaths1 (fun a =>
        if (pathOf p a).index M = v
        then G_post (remTrace p r a M_post rem) (termOn p r a) else 0) ≤
      marginal t *
        chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G_post tr (isOn stF)) := by
  let E : PathID → Prop := fun a => (pathOf p a).index M = v
  have hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 →
      (E a ↔ E b) := fun a b hab => by
    simp only [E, pathOf_index_depends_prefix p (M + 1) (by omega) hab (l := M) (by omega)]
  let u_M : ℤ := ((v : ℤ) - (r.index M : ℤ)) * (geom.Xinv M : ℤ)
  have hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ) := fun a ha =>
    (index_eq_iff_delta_ring (pathOf p a) r (by omega) hv).mp ha
  have hdom := single_layer_dom_after10_onP p r hgapPost hrem u_M E hEpre hEdel G_post hGpost
  have hcard : (pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ) ≤ marginal t := by
    have h1 := avgPaths1_index_le p (M - 10) v (by omega)
    have h1' : avgPaths1 (fun a => if (pathOf p a).index M = v then (1 : ℚ) else 0) ≤ marginal (M - 10) := by
      simpa only [show 10 + (M - 10) = M by omega] using h1
    have hm : marginal (M - 10) ≤ marginal t := marginal_step_rat (by omega) (by omega)
    have heq := avgPaths1_ite_eq_pSum (fun a => (pathOf p a).index M = v) (fun _ => (1 : ℚ))
    rw [pSum_const, mul_one] at heq
    rw [← heq]
    exact h1'.trans hm
  have hc_nn : 0 ≤ chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G_post tr (isOn stF)) :=
    chainEval_nonneg rem (uOf M_post) (.ofR .ON_P) fun tr stF => hGpost.1 tr _
  rw [avgPaths1_ite_eq_pSum (fun a => (pathOf p a).index M = v)]
  calc pSum E (fun a => G_post (remTrace p r a M_post rem) (termOn p r a)) / ((2 ^ 50 : ℕ) : ℚ)
      ≤ ((pCard E : ℚ) *
          chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G_post tr (isOn stF))) /
          ((2 ^ 50 : ℕ) : ℚ) := div_le_div_of_nonneg_right hdom (by positivity)
    _ = ((pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) *
          chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G_post tr (isOn stF)) :=
        mul_div_right_comm _ _ _
    _ ≤ marginal t *
          chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G_post tr (isOn stF)) :=
        mul_le_mul_of_nonneg_right hcard hc_nn

/-! #### Multi-Donor Prefix & Suffix Block Decoupling for Certificates -/

/-- Exact `pid`-independent seam-renewal expectation over the first `b_pre` blocks (`0 .. b_pre - 1`). -/
def seamPrefixBlocksExact (q b_pre : ℕ) : ℚ :=
  ∑ Ts : Fin q → FullTrace, (∏ d : Fin q, seamFullProb (Ts d)) *
    ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b.val < b_pre),
      blockCovExact (fun d => Ts d b)

theorem seamPrefixBlocksExact_nonneg (q b_pre : ℕ) : 0 ≤ seamPrefixBlocksExact q b_pre :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => seamFullProb_nonneg _)
    (Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _)

private theorem intraEval_onP_max_zero : ∀ (rem : ℕ) (u : Fin 5) (st : StepState)
    (G : (Fin rem → Bool × Bool) → StepState → ℚ),
    (st = .ofR .ON_P ∨ st = .ofR .MAX) →
    (∀ tr, G tr (.ofR .ON_P) = 0 ∧ G tr (.ofR .MAX) = 0) →
    intraEval rem u st G = 0
  | 0, _, st, G, hst, hG => by
      rcases hst with rfl | rfl
      · exact (hG Fin.elim0).1
      · exact (hG Fin.elim0).2
  | rem + 1, u, st, G, hst, hG => by
      rcases hst with rfl | rfl
      · simp only [intraEval, stepEval,
          intraEval_onP_max_zero rem _ (.ofR .ON_P) _ (Or.inl rfl) fun rest => hG (Fin.cons _ rest),
          intraEval_onP_max_zero rem _ (.ofR .MAX) _ (Or.inr rfl) fun rest => hG (Fin.cons _ rest),
          mul_zero, add_zero]
      · simp only [intraEval, stepEval, collapseEval,
          intraEval_onP_max_zero rem _ (.ofR .ON_P) _ (Or.inl rfl) fun rest => hG (Fin.cons _ rest),
          intraEval_onP_max_zero rem _ (.ofR .MAX) _ (Or.inr rfl) fun rest => hG (Fin.cons _ rest),
          mul_zero, add_zero]

private theorem blockProb_onP_support (x : BlockOut) (hne : blockProb .ON_P x ≠ 0) :
    x.1 = .ON_P ∨ x.1 = .MAX := by
  by_contra h
  push Not at h
  apply hne
  unfold blockProb blockEval
  refine intraEval_onP_max_zero 5 0 (.ofR .ON_P) _ (Or.inl rfl) fun tr => ?_
  constructor
  · have hne1 : endState (.ofR .ON_P) ≠ x.1 := fun he => h.1 he.symm
    simp [hne1]
  · have hne2 : endState (.ofR .MAX) ≠ x.1 := fun he => h.2 he.symm
    simp [hne2]

private theorem sum_blockProb_loc (s : RState) : ∑ x : BlockOut, blockProb s x = 1 := by
  have h := blockEval_eq_sum_blockProb s (fun _ => (1 : ℚ))
  simp only [mul_one] at h
  rw [← h]
  exact blockEval_const_one s

private theorem ringTailProb_cast {n1 n2 : ℕ} (h : n1 = n2) (st : RState)
    (M : Fin (n1 + 1) → Fin 32 × Fin 32) :
    ringTailProb n1 st M = ringTailProb n2 st (fun j => M ⟨j.val, by omega⟩) := by
  subst h; rfl

/-- Exact 1-donor domination of `seamFullProb` projected onto suffix ring blocks `b_post .. 9`
(`2 ≤ b_post ≤ 9`) by `ringTailProb (9 - b_post) .ON_P`. -/
theorem seamFullProb_suffix_le_onP {b_post : ℕ} (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9)
    (G : (Fin (10 - b_post) → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ M, 0 ≤ G M)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    (∑ T : FullTrace, seamFullProb T * G (fun j => T ⟨b_post + j.val, by omega⟩)) ≤
    ∑ M : Fin (10 - b_post) → Fin 32 × Fin 32,
      ringTailProb (9 - b_post) .ON_P (fun j => M ⟨j.val, by omega⟩) * G M := by
  -- Helper: advancing a suffix projection of `ringTailProb` by `s_idx` blocks is dominated by `.ON_P`!
  have htail_proj : ∀ (s_idx k_rem : ℕ) (st : RState)
      (H : (Fin (k_rem + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ M, 0 ≤ H M) →
      (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → H M1 ≤ H M2) →
      (∑ M : Fin (s_idx + k_rem + 1) → Fin 32 × Fin 32,
        ringTailProb (s_idx + k_rem) st M * H (fun j => M ⟨s_idx + j.val, by omega⟩)) ≤
      ∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32,
        ringTailProb k_rem .ON_P M' * H M' := by
    intro s_idx
    induction s_idx with
    | zero =>
      intro k_rem st H _ hH_mono
      let e0 : (Fin (k_rem + 1) → Fin 32 × Fin 32) ≃ (Fin (0 + k_rem + 1) → Fin 32 × Fin 32) :=
        { toFun := fun M j => M ⟨j.val, by omega⟩
          invFun := fun M' j => M' ⟨j.val, by omega⟩
          left_inv := fun M => by funext j; rfl
          right_inv := fun M' => by funext j; rfl }
      rw [← e0.sum_comp]
      have heqL :
          (∑ x : Fin (k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb (0 + k_rem) st (e0 x) * H (fun j => e0 x ⟨0 + j.val, by omega⟩)) =
          ∑ x : Fin (k_rem + 1) → Fin 32 × Fin 32, ringTailProb k_rem st x * H x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ringTailProb_cast (Nat.zero_add k_rem) st (e0 x)]
        have hx1 : (fun j : Fin (k_rem + 1) => e0 x ⟨j.val, by omega⟩) = x := by
          funext j; rfl
        have hx2 : (fun j : Fin (k_rem + 1) => e0 x ⟨0 + j.val, by omega⟩) = x := by
          funext j; simp [e0]
        rw [hx1, hx2]
      rw [heqL]
      exact ringTailProb_dom k_rem (rstateLe_onP st) H hH_mono
    | succ s ih =>
      intro k_rem st H hH_nn hH_mono
      let e : (Fin 32 × Fin 32) × (Fin (s + k_rem + 1) → Fin 32 × Fin 32) ≃
          (Fin (s + 1 + k_rem + 1) → Fin 32 × Fin 32) :=
        { toFun := fun p j =>
            if h0 : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
          invFun := fun M => (M 0, fun j => M ⟨j.val + 1, by omega⟩)
          left_inv := fun ⟨m0, M'⟩ => by
            apply Prod.ext
            · rfl
            · funext j; simp
          right_inv := fun M => by
            funext j
            rcases j with ⟨jv, hjv⟩
            cases jv with
            | zero => rfl
            | succ k => simp }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hstep : ∀ m0 : Fin 32 × Fin 32,
          (∑ M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb (s + 1 + k_rem) st (e (m0, M')) *
              H (fun j => e (m0, M') ⟨s + 1 + j.val, by omega⟩)) =
          ∑ s' : RState, blockProb st (s', m0) *
            ∑ M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32,
              ringTailProb (s + k_rem) s' M' * H (fun j => M' ⟨s + j.val, by omega⟩) := by
        intro m0
        have hrt : ∀ M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb (s + 1 + k_rem) st (e (m0, M')) =
            ∑ s' : RState, blockProb st (s', m0) * ringTailProb (s + k_rem) s' M' := by
          intro M'
          rw [ringTailProb_cast (show s + 1 + k_rem = (s + k_rem) + 1 by omega) st (e (m0, M'))]
          simp only [ringTailProb]
          refine Finset.sum_congr rfl fun s' _ => ?_
          have hm0 : e (m0, M') ⟨(0 : Fin (s + k_rem + 2)).val, by omega⟩ = m0 := rfl
          have htl : (fun j : Fin (s + k_rem + 1) => e (m0, M') ⟨j.succ.val, by omega⟩) = M' := by
            funext j; simp [e]
          rw [hm0, htl]
        have hidx : ∀ (M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32),
            (fun j : Fin (k_rem + 1) => e (m0, M') ⟨s + 1 + j.val, by omega⟩) =
            (fun j : Fin (k_rem + 1) => M' ⟨s + j.val, by omega⟩) := by
          intro M'; funext j; simp [e]
        simp_rw [hrt, hidx, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun M' _ => by ring
      simp_rw [hstep]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      have hinner : ∀ x : BlockOut,
          (∑ M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb (s + k_rem) x.1 M' * H (fun j => M' ⟨s + j.val, by omega⟩)) ≤
          ∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb k_rem .ON_P M' * H M' := fun x =>
        ih k_rem x.1 H hH_nn hH_mono
      calc (∑ x : BlockOut, blockProb st x *
              ∑ M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32,
                ringTailProb (s + k_rem) x.1 M' * H (fun j => M' ⟨s + j.val, by omega⟩))
          ≤ ∑ x : BlockOut, blockProb st x *
              ∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32,
                ringTailProb k_rem .ON_P M' * H M' :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x) (blockProb_nonneg st x)
        _ = (∑ x : BlockOut, blockProb st x) *
              ∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32,
                ringTailProb k_rem .ON_P M' * H M' := (Finset.sum_mul _ _ _).symm
        _ = ∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32,
              ringTailProb k_rem .ON_P M' * H M' := by
            rw [sum_blockProb_loc st, one_mul]
  -- Expand `seamFullProb` over `c : Fin 12` and `b2Prob c`!
  let eT : (Fin 32 × Fin 32) × (Fin 32 × Fin 32) × (Fin 8 → Fin 32 × Fin 32) ≃ FullTrace :=
    { toFun := fun p => cons2TraceLoc p.1 p.2.1 p.2.2
      invFun := fun T => (T 0, T 1, fun j => T ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨m0, m1, M⟩ => by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · funext j; simp [cons2TraceLoc]
      right_inv := fun T => by
        funext b
        rcases b with ⟨bv, hbv⟩
        match bv with
        | 0 => rfl
        | 1 => rfl
        | k + 2 => simp [cons2TraceLoc] }
  rw [← eT.sum_comp, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2
    ext m0
    rw [Fintype.sum_prod_type]
  have hexp : ∀ m0 m1 M,
      seamFullProb (eT (m0, m1, M)) * G (fun j => eT (m0, m1, M) ⟨b_post + j.val, by omega⟩) =
      ∑ c : Fin 12,
        (if m0 = b0Mask c ∧ m1 = b1Mask c then divWeight c * seamTailProb c M else 0) *
        G (fun j => M ⟨b_post - 2 + j.val, by omega⟩) := by
    intro m0 m1 M
    unfold seamFullProb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have he0 : eT (m0, m1, M) ⟨0, by decide⟩ = m0 := rfl
    have he1 : eT (m0, m1, M) ⟨1, by decide⟩ = m1 := rfl
    have heM : (fun k : Fin 8 => eT (m0, m1, M) ⟨k.val + 2, by omega⟩) = M := by
      funext k; simp [eT, cons2TraceLoc]
    have heG : (fun j : Fin (10 - b_post) => eT (m0, m1, M) ⟨b_post + j.val, by omega⟩) =
        fun j => M ⟨b_post - 2 + j.val, by omega⟩ := by
      funext j
      have hb0 : b_post ≠ 0 := by omega
      have h1 : b_post + j.val ≠ 1 := by omega
      have hsub : b_post + j.val - 2 = b_post - 2 + j.val := by omega
      simp [eT, cons2TraceLoc, hb0, h1, hsub]
    simp only [he0, he1, heM, heG]
  simp_rw [hexp]
  have hswap :
      (∑ m0 : Fin 32 × Fin 32, ∑ m1 : Fin 32 × Fin 32, ∑ M : Fin 8 → Fin 32 × Fin 32,
        ∑ c : Fin 12,
          (if m0 = b0Mask c ∧ m1 = b1Mask c then divWeight c * seamTailProb c M else 0) *
          G (fun j => M ⟨b_post - 2 + j.val, by omega⟩)) =
      ∑ c : Fin 12, divWeight c *
        ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (fun j => M ⟨b_post - 2 + j.val, by omega⟩) := by
    trans (∑ c : Fin 12, ∑ m0 : Fin 32 × Fin 32, ∑ m1 : Fin 32 × Fin 32, ∑ M : Fin 8 → Fin 32 × Fin 32,
        (if m0 = b0Mask c ∧ m1 = b1Mask c then divWeight c * seamTailProb c M else 0) *
        G (fun j => M ⟨b_post - 2 + j.val, by omega⟩))
    · have hs1 : ∀ m0,
          (∑ m1 : Fin 32 × Fin 32, ∑ M : Fin 8 → Fin 32 × Fin 32, ∑ c : Fin 12,
            (if m0 = b0Mask c ∧ m1 = b1Mask c then divWeight c * seamTailProb c M else 0) *
            G (fun j => M ⟨b_post - 2 + j.val, by omega⟩)) =
          ∑ c : Fin 12, ∑ m1 : Fin 32 × Fin 32, ∑ M : Fin 8 → Fin 32 × Fin 32,
            (if m0 = b0Mask c ∧ m1 = b1Mask c then divWeight c * seamTailProb c M else 0) *
            G (fun j => M ⟨b_post - 2 + j.val, by omega⟩) := by
        intro m0
        have hs2 : ∀ m1,
            (∑ M : Fin 8 → Fin 32 × Fin 32, ∑ c : Fin 12,
              (if m0 = b0Mask c ∧ m1 = b1Mask c then divWeight c * seamTailProb c M else 0) *
              G (fun j => M ⟨b_post - 2 + j.val, by omega⟩)) =
            ∑ c : Fin 12, ∑ M : Fin 8 → Fin 32 × Fin 32,
              (if m0 = b0Mask c ∧ m1 = b1Mask c then divWeight c * seamTailProb c M else 0) *
              G (fun j => M ⟨b_post - 2 + j.val, by omega⟩) := fun _ => Finset.sum_comm
        simp_rw [hs2]
        exact Finset.sum_comm
      simp_rw [hs1]
      exact Finset.sum_comm
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (b0Mask c)]
    · rw [Finset.sum_eq_single (b1Mask c)]
      · simp only [and_self, ↓reduceIte, Finset.mul_sum, mul_assoc]
      · intro m1 _ hne; refine Finset.sum_eq_zero fun M _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m0 _ hne; refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun M _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hswap]
  -- Bound each `c : Fin 12` by `∑ M, ringTailProb (9 - b_post) .ON_P ... * G M`!
  let RHS : ℚ := ∑ M : Fin (10 - b_post) → Fin 32 × Fin 32,
    ringTailProb (9 - b_post) .ON_P (fun j => M ⟨j.val, by omega⟩) * G M
  have hc_le : ∀ c : Fin 12,
      (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (fun j => M ⟨b_post - 2 + j.val, by omega⟩)) ≤
      RHS := by
    intro c
    by_cases hb2eq : b_post = 2
    · subst hb2eq
      -- `b_post = 2`: dispatch by the exact `b2Prob c` definition (`blockProb s0` or deterministic `(s3, (0,0))`)!
      let e8 : (Fin 32 × Fin 32) × (Fin 7 → Fin 32 × Fin 32) ≃ (Fin 8 → Fin 32 × Fin 32) :=
        Fin.consEquiv (fun _ : Fin 8 => Fin 32 × Fin 32)
      have hact : ∀ s0 : RState, (∀ x, b2Prob c x = blockProb s0 x) →
          (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (fun j => M ⟨0 + j.val, by omega⟩)) ≤ RHS := by
        intro s0 hs0
        have heq : (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (fun j => M ⟨0 + j.val, by omega⟩)) =
            ∑ M : Fin 8 → Fin 32 × Fin 32, ringTailProb 7 s0 M * G M := by
          refine Finset.sum_congr rfl fun M _ => ?_
          have hst : seamTailProb c M = ringTailProb 7 s0 M := by
            simp only [seamTailProb, ringTailProb, hs0]
          have hGeq : (fun j : Fin 8 => M ⟨0 + j.val, by omega⟩) = M := by funext j; simp
          rw [hst, hGeq]
        rw [heq]
        have hdom := ringTailProb_dom 7 (rstateLe_onP s0) G hG_mono
        simpa only [RHS] using hdom
      have hdet : ∀ s3 : RState, RStateLe s3 .MAX →
          (∀ x, b2Prob c x = if x = (s3, (0, 0)) then 1 else 0) →
          (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (fun j => M ⟨0 + j.val, by omega⟩)) ≤ RHS := by
        intro s3 hle_max hs3
        rw [← e8.sum_comp, Fintype.sum_prod_type]
        have hstep :
            (∑ m2 : Fin 32 × Fin 32, ∑ Mr : Fin 7 → Fin 32 × Fin 32,
              seamTailProb c (e8 (m2, Mr)) * G (fun j => e8 (m2, Mr) ⟨0 + j.val, by omega⟩)) =
            ∑ Mr : Fin 7 → Fin 32 × Fin 32,
              ringTailProb 6 s3 Mr * G (Fin.cons (0, 0) Mr) := by
          rw [Finset.sum_eq_single ((0 : Fin 32), (0 : Fin 32))]
          · refine Finset.sum_congr rfl fun Mr _ => ?_
            have hst : seamTailProb c (e8 ((0, 0), Mr)) = ringTailProb 6 s3 Mr := by
              simp only [seamTailProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hs3]
              rw [Finset.sum_eq_single s3]
              · simp
              · intro s' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hGe : (fun j : Fin 8 => e8 ((0, 0), Mr) ⟨0 + j.val, by omega⟩) = Fin.cons (0, 0) Mr := by
              funext j; simp [e8]
            rw [hst, hGe]
          · intro m2 _ hne
            refine Finset.sum_eq_zero fun Mr _ => ?_
            have hst : seamTailProb c (e8 (m2, Mr)) = 0 := by
              simp only [seamTailProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, hs3]
              refine Finset.sum_eq_zero fun s' _ => ?_
              have hne' : (s', m2) ≠ (s3, (0, 0)) := fun h => hne (congrArg Prod.snd h)
              rw [if_neg hne', zero_mul]
            rw [hst, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep]
        have h1 := ringTailProb_dom 6 hle_max (fun Mr => G (Fin.cons (0, 0) Mr)) fun M1 M2 hM =>
          hG_mono _ _ fun j => Fin.cases (mask2Le_refl _) (fun i => hM i) j
        refine h1.trans ?_
        have hRHS : RHS = ∑ x : BlockOut, blockProb .ON_P x *
            ∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 x.1 Mr * G (Fin.cons x.2 Mr) := by
          unfold RHS
          rw [← e8.sum_comp, Fintype.sum_prod_type]
          have hst : ∀ m2 : Fin 32 × Fin 32,
              (∑ Mr : Fin 7 → Fin 32 × Fin 32,
                ringTailProb 7 .ON_P (fun j => e8 (m2, Mr) ⟨j.val, by omega⟩) * G (e8 (m2, Mr))) =
              ∑ s' : RState, blockProb .ON_P (s', m2) *
                ∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 s' Mr * G (Fin.cons m2 Mr) := by
            intro m2
            have heq1 : ∀ Mr : Fin 7 → Fin 32 × Fin 32,
                (fun j : Fin 8 => e8 (m2, Mr) ⟨j.val, by omega⟩) = Fin.cons m2 Mr := by
              intro Mr; funext j; simp [e8]
            have heq2 : ∀ Mr : Fin 7 → Fin 32 × Fin 32, e8 (m2, Mr) = Fin.cons m2 Mr := fun _ => rfl
            have hrt7 : ∀ Mr : Fin 7 → Fin 32 × Fin 32,
                ringTailProb 7 .ON_P (Fin.cons m2 Mr) =
                ∑ s' : RState, blockProb .ON_P (s', m2) * ringTailProb 6 s' Mr := fun Mr => by
              simp only [ringTailProb, Fin.cons_zero, Fin.cons_succ]
            simp_rw [heq1, heq2, hrt7, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun Mr _ => by ring
          simp_rw [hst]
          rw [Finset.sum_comm, ← Fintype.sum_prod_type']
        rw [hRHS]
        have hsupp : ∀ x : BlockOut, blockProb .ON_P x ≠ 0 → x.1 = .ON_P ∨ x.1 = .MAX :=
          blockProb_onP_support
        have hzero_le : ∀ m : Fin 32 × Fin 32, mask2Le ((0 : Fin 32), (0 : Fin 32)) m := fun m =>
          ⟨fun u hu => by simp [Mean.bitAt] at hu, fun u hu => by simp [Mean.bitAt] at hu⟩
        have hterm_ge : ∀ x : BlockOut,
            blockProb .ON_P x *
              (∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 .MAX Mr * G (Fin.cons (0, 0) Mr)) ≤
            blockProb .ON_P x *
              (∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 x.1 Mr * G (Fin.cons x.2 Mr)) := by
          intro x
          by_cases h0 : blockProb .ON_P x = 0
          · rw [h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (blockProb_nonneg .ON_P x)
            have hle_x : RStateLe .MAX x.1 := by
              rcases hsupp x h0 with h | h <;> rw [h]
              · exact rstateLe_max_onP
              · exact rstateLe_refl .MAX
            have ha :
                (∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 .MAX Mr * G (Fin.cons (0, 0) Mr)) ≤
                ∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 .MAX Mr * G (Fin.cons x.2 Mr) :=
              Finset.sum_le_sum fun Mr _ => mul_le_mul_of_nonneg_left
                (hG_mono _ _ fun j => Fin.cases (hzero_le x.2) (fun _ => mask2Le_refl _) j)
                (ringTailProb_nonneg 6 .MAX Mr)
            have hb := ringTailProb_dom 6 hle_x (fun Mr => G (Fin.cons x.2 Mr)) fun M1 M2 hM =>
              hG_mono _ _ fun j => Fin.cases (mask2Le_refl _) (fun i => hM i) j
            exact ha.trans hb
        calc (∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 .MAX Mr * G (Fin.cons (0, 0) Mr))
            = (∑ x : BlockOut, blockProb .ON_P x) *
                (∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 .MAX Mr * G (Fin.cons (0, 0) Mr)) := by
                rw [sum_blockProb_loc .ON_P, one_mul]
          _ = ∑ x : BlockOut, blockProb .ON_P x *
                (∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 .MAX Mr * G (Fin.cons (0, 0) Mr)) :=
                Finset.sum_mul _ _ _
          _ ≤ ∑ x : BlockOut, blockProb .ON_P x *
                (∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 x.1 Mr * G (Fin.cons x.2 Mr)) :=
                Finset.sum_le_sum fun x _ => hterm_ge x
      have hw1a_max : RStateLe .W1_a .MAX := rstateLe_trans rstateLe_w1a_w1W rstateLe_w1W_max
      have hw1b_max : RStateLe .W1_b .MAX := rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_max
      fin_cases c
      · exact hact .W2 (fun _ => rfl)
      · exact hact .W1_a (fun _ => rfl)
      · exact hact .W1_b (fun _ => rfl)
      · exact hact .W1_b (fun _ => rfl)
      · exact hact .W1_b (fun _ => rfl)
      · exact hdet .W2 rstateLe_w2_max (fun _ => rfl)
      · exact hdet .W1_a hw1a_max (fun _ => rfl)
      · exact hdet .W1_b hw1b_max (fun _ => rfl)
      · exact hdet .W1_b hw1b_max (fun _ => rfl)
      · exact hdet .W1_b hw1b_max (fun _ => rfl)
      · exact hdet .W1_b hw1b_max (fun _ => rfl)
      · exact hact .ON_0 (fun _ => rfl)
    · -- `3 ≤ b_post ≤ 9`: `b_post - 2 ≥ 1`, so block 2 is ignored and `htail_proj (b_post - 3) (9 - b_post)` closes it cleanly!
      let e8 : (Fin 32 × Fin 32) × (Fin 7 → Fin 32 × Fin 32) ≃ (Fin 8 → Fin 32 × Fin 32) :=
        Fin.consEquiv (fun _ : Fin 8 => Fin 32 × Fin 32)
      rw [← e8.sum_comp, Fintype.sum_prod_type]
      have hstep : ∀ m2 : Fin 32 × Fin 32,
          (∑ Mr : Fin 7 → Fin 32 × Fin 32,
            seamTailProb c (e8 (m2, Mr)) *
              G (fun j => e8 (m2, Mr) ⟨b_post - 2 + j.val, by omega⟩)) =
          ∑ s' : RState, b2Prob c (s', m2) *
            ∑ Mr : Fin 7 → Fin 32 × Fin 32,
              ringTailProb 6 s' Mr * G (fun j => Mr ⟨b_post - 3 + j.val, by omega⟩) := by
        intro m2
        simp only [seamTailProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
        have hidx : ∀ (Mr : Fin 7 → Fin 32 × Fin 32) (j : Fin (10 - b_post)),
            (Fin.cons m2 Mr : Fin 8 → Fin 32 × Fin 32) ⟨b_post - 2 + j.val, by have := j.isLt; omega⟩ =
            Mr ⟨b_post - 3 + j.val, by have := j.isLt; omega⟩ := by
          intro Mr j
          have hjlt := j.isLt
          have hsucc : (⟨b_post - 2 + j.val, by omega⟩ : Fin 8) = Fin.succ ⟨b_post - 3 + j.val, by omega⟩ := by
            apply Fin.ext; simp; omega
          rw [hsucc, Fin.cons_succ]
        simp_rw [hidx, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun Mr _ => by ring
      simp_rw [hstep]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      have hinner : ∀ x : BlockOut,
          (∑ Mr : Fin 7 → Fin 32 × Fin 32,
            ringTailProb 6 x.1 Mr * G (fun j => Mr ⟨b_post - 3 + j.val, by omega⟩)) ≤ RHS := by
        intro x
        have hsum6 : (b_post - 3) + (9 - b_post) = 6 := by omega
        have h1 := htail_proj (b_post - 3) (9 - b_post) x.1
          (fun M' => G (fun j => M' ⟨j.val, by omega⟩))
          (fun _ => hG_nn _) (fun M1 M2 hM => hG_mono _ _ fun j => hM _)
        have hL_eq :
            (∑ Mr : Fin 7 → Fin 32 × Fin 32,
              ringTailProb 6 x.1 Mr * G (fun j => Mr ⟨b_post - 3 + j.val, by omega⟩)) =
            ∑ Mr : Fin ((b_post - 3) + (9 - b_post) + 1) → Fin 32 × Fin 32,
              ringTailProb ((b_post - 3) + (9 - b_post)) x.1 Mr *
                G (fun j => Mr ⟨(b_post - 3) + j.val, by omega⟩) := by
          let e6 : (Fin 7 → Fin 32 × Fin 32) ≃ (Fin ((b_post - 3) + (9 - b_post) + 1) → Fin 32 × Fin 32) :=
            { toFun := fun Mr j => Mr ⟨j.val, by omega⟩
              invFun := fun Mr' j => Mr' ⟨j.val, by omega⟩
              left_inv := fun Mr => by funext j; rfl
              right_inv := fun Mr' => by funext j; rfl }
          rw [← e6.sum_comp]
          refine Finset.sum_congr rfl fun Mr _ => ?_
          rw [ringTailProb_cast hsum6.symm x.1 Mr]
          rfl
        have hR_eq :
            (∑ M' : Fin (9 - b_post + 1) → Fin 32 × Fin 32,
              ringTailProb (9 - b_post) .ON_P M' * G (fun j => M' ⟨j.val, by omega⟩)) = RHS := by
          unfold RHS
          let eDim : (Fin (10 - b_post) → Fin 32 × Fin 32) ≃ (Fin (9 - b_post + 1) → Fin 32 × Fin 32) :=
            { toFun := fun M j => M ⟨j.val, by omega⟩
              invFun := fun M' j => M' ⟨j.val, by omega⟩
              left_inv := fun M => by funext j; rfl
              right_inv := fun M' => by funext j; rfl }
          rw [← eDim.sum_comp]
          refine Finset.sum_congr rfl fun M _ => rfl
        rw [hL_eq, ← hR_eq]
        exact h1
      have hsum_b2 : ∑ x : BlockOut, b2Prob c x = 1 := by
        fin_cases c
        · exact sum_blockProb_loc .W2
        · exact sum_blockProb_loc .W1_a
        · exact sum_blockProb_loc .W1_b
        · exact sum_blockProb_loc .W1_b
        · exact sum_blockProb_loc .W1_b
        · change ∑ x : BlockOut, (if x = (.W2, (0, 0)) then (1 : ℚ) else 0) = 1; simp
        · change ∑ x : BlockOut, (if x = (.W1_a, (0, 0)) then (1 : ℚ) else 0) = 1; simp
        · change ∑ x : BlockOut, (if x = (.W1_b, (0, 0)) then (1 : ℚ) else 0) = 1; simp
        · change ∑ x : BlockOut, (if x = (.W1_b, (0, 0)) then (1 : ℚ) else 0) = 1; simp
        · change ∑ x : BlockOut, (if x = (.W1_b, (0, 0)) then (1 : ℚ) else 0) = 1; simp
        · change ∑ x : BlockOut, (if x = (.W1_b, (0, 0)) then (1 : ℚ) else 0) = 1; simp
        · exact sum_blockProb_loc .ON_0
      calc (∑ x : BlockOut, b2Prob c x *
              ∑ Mr : Fin 7 → Fin 32 × Fin 32,
                ringTailProb 6 x.1 Mr * G (fun j => Mr ⟨b_post - 3 + j.val, by omega⟩))
          ≤ ∑ x : BlockOut, b2Prob c x * RHS :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x) (b2Prob_nonneg c x)
        _ = (∑ x : BlockOut, b2Prob c x) * RHS := (Finset.sum_mul _ _ _).symm
        _ = RHS := by rw [hsum_b2, one_mul]
  have hsum_w : ∑ c : Fin 12, divWeight c = 1 := by decide +kernel
  calc (∑ c : Fin 12, divWeight c *
          ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * G (fun j => M ⟨b_post - 2 + j.val, by omega⟩))
      ≤ ∑ c : Fin 12, divWeight c * RHS :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hc_le c) (divWeight_nonneg c)
    _ = (∑ c : Fin 12, divWeight c) * RHS := (Finset.sum_mul _ _ _).symm
    _ = RHS := by rw [hsum_w, one_mul]

private theorem fin32_eq_of_bitAt (x y : Fin 32)
    (h : ∀ u : Fin 5, Mean.bitAt x.val u = Mean.bitAt y.val u) : x = y := by
  revert x y; decide +kernel

open Classical in
/-- Multi-donor **prefix-decoupled** certificate bound:
for any `b_pre` (`1 ≤ b_pre ≤ 9`), `c ∈ trees k 0 xs`, `5 * b_pre + 11 ≤ 10 + t`:
paying donors hit layers `≥ 10 + t ≥ 5 * b_pre + 11`, so every donor's `(0 .. b_pre - 1)` trace
decouples with factor `1 / 2048` per paying donor! -/
theorem avgPaths_occurs_prefix_decoupled_le {q k t v b_pre : ℕ} {xs : Row}
    (p : Pos) (pid : PathID)
    (hb1 : 1 ≤ b_pre) (hb9 : b_pre ≤ 9)
    (ht : t + k ≤ 39) (hk : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (hgap : 5 * b_pre + 11 ≤ 10 + t)
    {c : Cert} (hc : c ∈ trees k 0 xs) :
    avgPaths q (fun ps =>
        if occurs (pathSet p ps) (10 + t) v c
        then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b.val < b_pre),
          blockPayoffDirect p pid ps b
        else 0) ≤
      (q.descFactorial c.length : ℚ) * (1 / 2048 : ℚ) ^ c.length *
        seamPrefixBlocksExact q b_pre := by
  let m := c.length
  let L : ℕ := 5 * b_pre
  have hL50 : L + 1 ≤ 50 := by omega
  let F : (Fin q → FullTrace) → ℚ := fun Ts =>
    ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b.val < b_pre),
      blockCovExact (fun d => Ts d b)
  have hF_nn : ∀ Ts, 0 ≤ F Ts := fun Ts => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _
  have hF_mono : ∀ Ts1 Ts2, (∀ d, fullTraceLe (Ts1 d) (Ts2 d)) → F Ts1 ≤ F Ts2 := fun Ts1 Ts2 h =>
    Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun b _ => blockCovExact_mono fun d => h d b
  have hF_eq : ∀ ps : Fin q → PathID,
      (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b.val < b_pre),
        blockPayoffDirect p pid ps b) = F (fun d => singleFullTrace p pid (ps d)) := fun ps =>
    Finset.prod_congr rfl fun b _ => blockPayoffDirect_eq_blockCovExact p pid ps b
  have hF_dep_pre : ∀ (Ts1 Ts2 : Fin q → FullTrace),
      (∀ d, ∀ b : Fin 10, b.val < b_pre → Ts1 d b = Ts2 d b) → F Ts1 = F Ts2 := fun Ts1 Ts2 h =>
    Finset.prod_congr rfl fun b hb => by
      congr 1; funext d; exact h d b (Finset.mem_filter.mp hb).2
  -- Define prefix-only projection of `FullTrace` (zeroing out blocks `≥ b_pre`).
  let projPre (T : FullTrace) : FullTrace := fun b => if b.val < b_pre then T b else (0, 0)
  have hproj_dep : ∀ a1 a2 : PathID,
      (splitPath (L + 1) hL50 a1).1 = (splitPath (L + 1) hL50 a2).1 →
      projPre (singleFullTrace p pid a1) = projPre (singleFullTrace p pid a2) := by
    intro a1 a2 hab
    funext b
    dsimp only [projPre]
    split_ifs with hlt
    · have hmc : singleMcMask p pid a1 b = singleMcMask p pid a2 b := by
        refine fin32_eq_of_bitAt _ _ fun u => ?_
        rw [bitAt_singleMcMask, bitAt_singleMcMask]
        have hstep := pathOf_step_depends_prefix p (L + 1) hL50 hab (l := 5 * b.val + u.val)
          (by have := u.isLt; omega)
        simp only [hstep.1]
      have hmw : singleMwMask p pid a1 b = singleMwMask p pid a2 b := by
        refine fin32_eq_of_bitAt _ _ fun u => ?_
        rw [bitAt_singleMwMask, bitAt_singleMwMask]
        have hne49 : 5 * b.val + u.val ≠ 49 := by have := u.isLt; omega
        have hstep := pathOf_step_depends_prefix p (L + 1) hL50 hab (l := 5 * b.val + u.val)
          (by have := u.isLt; omega)
        simp only [hne49, ↓reduceIte, hstep.2]
      exact Prod.ext hmc hmw
    · rfl
  -- Pointwise union over all injections `f : Fin m ↪ Fin q` witnessing `occurs`!
  let huniq := pays_unique_gen (l := 10 + t) (v := v) hk hm hc
  let P_emb (f : Fin m ↪ Fin q) (i : Fin q) (a : PathID) : Prop :=
    if h : ∃ j : Fin m, f j = i then pays (10 + t) v (pathOf p a) (c.get (Classical.choose h)) else True
  have hpt : ∀ ps : Fin q → PathID,
      (if occurs (pathSet p ps) (10 + t) v c then F (fun d => singleFullTrace p pid (ps d)) else 0) ≤
      ∑ f : Fin m ↪ Fin q,
        if (∀ i : Fin q, P_emb f i (ps i)) then F (fun d => projPre (singleFullTrace p pid (ps d))) else 0 := by
    intro ps
    by_cases hocc : occurs (pathSet p ps) (10 + t) v c
    · rw [if_pos hocc]
      have hex : ∀ j : Fin m, ∃ d : Fin q, pays (10 + t) v (pathOf p (ps d)) (c.get j) := by
        intro j
        obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hocc (c.get j) (List.get_mem c j)
        exact ⟨d, hd⟩
      let fFun : Fin m → Fin q := fun j => Classical.choose (hex j)
      have hf_pays : ∀ j : Fin m, pays (10 + t) v (pathOf p (ps (fFun j))) (c.get j) :=
        fun j => Classical.choose_spec (hex j)
      have hf_inj : Function.Injective fFun := by
        intro j1 j2 heq
        have hnodup := (label_bounds_gen k 0 xs.length xs (by simp) c hc).1
        have h2 : pays (10 + t) v (pathOf p (ps (fFun j1))) (c.get j2) := heq ▸ hf_pays j2
        have hlab := huniq (pathOf p (ps (fFun j1))) (by omega) (List.get_mem c j1) (List.get_mem c j2)
          (hf_pays j1) h2
        exact (List.Nodup.get_inj_iff hnodup).mp hlab
      let emb : Fin m ↪ Fin q := ⟨fFun, hf_inj⟩
      have hall : ∀ i : Fin q, P_emb emb i (ps i) := by
        intro i
        dsimp only [P_emb]
        split_ifs with h
        let j : Fin m := Classical.choose h
        have hj : emb j = i := Classical.choose_spec h
        have hp := hf_pays j
        change pays (10 + t) v (pathOf p (ps (emb j))) (c.get j) at hp
        rw [hj] at hp
        exact hp
      have hFeq : F (fun d => singleFullTrace p pid (ps d)) =
          F (fun d => projPre (singleFullTrace p pid (ps d))) :=
        hF_dep_pre _ _ fun d b hb => by simp [projPre, hb]
      rw [hFeq]
      calc F (fun d => projPre (singleFullTrace p pid (ps d)))
          = if (∀ i : Fin q, P_emb emb i (ps i))
            then F (fun d => projPre (singleFullTrace p pid (ps d))) else 0 := (if_pos hall).symm
        _ ≤ ∑ f : Fin m ↪ Fin q,
              if (∀ i : Fin q, P_emb f i (ps i))
              then F (fun d => projPre (singleFullTrace p pid (ps d))) else 0 :=
            Finset.single_le_sum (f := fun g : Fin m ↪ Fin q =>
              if (∀ i : Fin q, P_emb g i (ps i))
              then F (fun d => projPre (singleFullTrace p pid (ps d))) else 0)
              (fun g _ => by split_ifs <;> [exact hF_nn _; exact le_rfl]) (Finset.mem_univ emb)
    · rw [if_neg hocc]
      exact Finset.sum_nonneg fun g _ => by split_ifs <;> [exact hF_nn _; exact le_rfl]
  simp_rw [hF_eq]
  -- Bound each `f : Fin m ↪ Fin q` term via `hybrid_hetero_dom_pub`!
  have hper_f : ∀ f : Fin m ↪ Fin q,
      avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
        then F (fun d => projPre (singleFullTrace p pid (ps d))) else 0) ≤
      (1 / 2048 : ℚ) ^ m * seamPrefixBlocksExact q b_pre := by
    intro f
    let Fp : (Fin q → FullTrace) → ℚ := fun Ts => F (fun d => projPre (Ts d))
    rw [avgPaths_event_eq_sum_fullTrace p pid (P_emb f) Fp]
    let μ₁ : Fin q → FullTrace → ℚ := fun i T =>
      (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = T) : ℚ) / ((2 ^ 50 : ℕ) : ℚ)
    let μ₂ : Fin q → FullTrace → ℚ := fun i T =>
      if (∃ j : Fin m, f j = i) then (1 / 2048 : ℚ) * seamFullProb T else seamFullProb T
    -- Wait: `Fp` only sees `projPre`, so we dominate `μ₁ i` on functions `G ∘ projPre`!
    -- Even cleaner: let `P_proj` be the pushforward to `projPre`, or prove `∑ μ₁ i T * G (projPre T) ≤ ∑ μ₂ i T * G (projPre T)`!
    -- Wait: `hybrid_hetero_dom_pub` tests ALL `fullTraceLe`-monotone `G : FullTrace → ℚ`, NOT just `G ∘ projPre`!
    -- So apply `hybrid_hetero_dom_pub` on the `b_pre`-prefix type `PreTrace := Fin b_pre → Fin 32 × Fin 32`!
    let PreT := Fin b_pre → Fin 32 × Fin 32
    let preOf (T : FullTrace) : PreT := fun b => T ⟨b.val, by omega⟩
    let preLe (x y : PreT) : Prop := ∀ b, mask2Le (x b) (y b)
    have hpreLe_refl : ∀ x : PreT, preLe x x := fun _ _ => mask2Le_refl _
    let Fpre : (Fin q → PreT) → ℚ := fun Xs =>
      ∏ b : Fin b_pre, blockCovExact (fun d => Xs d b)
    have hFpre_nn : ∀ Xs, 0 ≤ Fpre Xs := fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _
    have hFpre_mono : ∀ Xs1 Xs2, (∀ d, preLe (Xs1 d) (Xs2 d)) → Fpre Xs1 ≤ Fpre Xs2 := fun _ _ h =>
      Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun b _ => blockCovExact_mono fun d => h d b
    have hFp_eq_Fpre : ∀ Ts : Fin q → FullTrace, Fp Ts = Fpre (fun d => preOf (Ts d)) := by
      intro Ts
      dsimp only [Fp, F, Fpre, preOf]
      refine Finset.prod_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
        (fun b hb => by
          congr 1; funext d; simp [projPre, (Finset.mem_filter.mp hb).2])
    -- Rewrite LHS directly over `PreT` using `avgPaths` fiberwise (or pushforward from `FullTrace`)!
    let ν₁ : Fin q → PreT → ℚ := fun i x =>
      ∑ T ∈ Finset.univ.filter (fun T : FullTrace => preOf T = x), μ₁ i T
    let ν₂ : Fin q → PreT → ℚ := fun i x =>
      ∑ T ∈ Finset.univ.filter (fun T : FullTrace => preOf T = x), μ₂ i T
    have hpush : ∀ (μ : Fin q → FullTrace → ℚ),
        (∑ Ts : Fin q → FullTrace, (∏ i : Fin q, μ i (Ts i)) * Fpre (fun d => preOf (Ts d))) =
        ∑ Xs : Fin q → PreT,
          (∏ i : Fin q, ∑ T ∈ Finset.univ.filter (fun T : FullTrace => preOf T = Xs i), μ i T) *
            Fpre Xs := by
      intro μ
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun Ts : Fin q → FullTrace => fun d => preOf (Ts d)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun Xs _ => ?_
      have hcongr :
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => preOf (Ts d)) = Xs),
            (∏ i : Fin q, μ i (Ts i)) * Fpre (fun d => preOf (Ts d))) =
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => preOf (Ts d)) = Xs),
            ∏ i : Fin q, μ i (Ts i)) * Fpre Xs := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun Ts hTs => by rw [(Finset.mem_filter.mp hTs).2]
      rw [hcongr]
      congr 1
      have hprod_filt :
          (∏ i : Fin q, ∑ T ∈ Finset.univ.filter (fun T : FullTrace => preOf T = Xs i), μ i T) =
          ∑ Ts : Fin q → FullTrace, ∏ i : Fin q, (if preOf (Ts i) = Xs i then μ i (Ts i) else 0) := by
        simp_rw [Finset.sum_filter]
        rw [Fintype.prod_sum]
      rw [hprod_filt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Ts _ => ?_
      by_cases h : (fun d => preOf (Ts d)) = Xs
      · rw [if_pos h]
        exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
      · rw [if_neg h]
        have hex : ∃ i : Fin q, preOf (Ts i) ≠ Xs i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
    simp_rw [hFp_eq_Fpre]
    rw [hpush μ₁]
    have hdom_pre :
        (∑ Xs : Fin q → PreT, (∏ i : Fin q, ν₁ i (Xs i)) * Fpre Xs) ≤
        ∑ Xs : Fin q → PreT, (∏ i : Fin q, ν₂ i (Xs i)) * Fpre Xs := by
      refine hybrid_hetero_dom_pub preLe hpreLe_refl ν₁ ν₂
        (fun i x => Finset.sum_nonneg fun T _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
        (fun i x => Finset.sum_nonneg fun T _ => by
          dsimp only [μ₂]; split_ifs
          · exact mul_nonneg (by norm_num) (seamFullProb_nonneg T)
          · exact seamFullProb_nonneg T)
        (fun i G hG_nn hG_mono => ?_) Fpre hFpre_nn hFpre_mono
      -- Unpush `ν₁ i` and `ν₂ i` back to `FullTrace` for `G ∘ preOf`!
      have hL : (∑ x : PreT, ν₁ i x * G x) =
          avgPaths1 (fun a => if P_emb f i a then G (preOf (singleFullTrace p pid a)) else 0) := by
        rw [← sum_fullTrace_cond_eq_avgPaths1 p pid (P_emb f i) (fun T => G (preOf T))]
        rw [← Finset.sum_fiberwise_of_maps_to (g := preOf) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [ν₁, μ₁]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
      have hR : (∑ x : PreT, ν₂ i x * G x) =
          ∑ T : FullTrace, μ₂ i T * G (preOf T) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := preOf) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [ν₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
      rw [hL, hR]
      have hGfull_mono : ∀ T1 T2, fullTraceLe T1 T2 → G (preOf T1) ≤ G (preOf T2) :=
        fun T1 T2 hT => hG_mono _ _ fun b => hT ⟨b.val, by omega⟩
      have hreal_le_seam : avgPaths1 (fun a => G (preOf (singleFullTrace p pid a))) ≤
          ∑ T : FullTrace, seamFullProb T * G (preOf T) := by
        rw [avgPaths1_eq_sum_realFullProb p pid (fun T => G (preOf T))]
        exact single_fullTrace_dom p pid (fun T => G (preOf T)) (fun _ => hG_nn _) hGfull_mono
      dsimp only [P_emb, μ₂]
      split_ifs with h
      · let j := Classical.choose h
        let u := c.get j
        have hu_mem : u ∈ c := List.get_mem c j
        have hu_bd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu_mem
        have hM_le49 : 10 + t + u.1 ≤ 49 := by omega
        have hpre_dep : ∀ a1 a2 : PathID,
            (splitPath (L + 1) hL50 a1).1 = (splitPath (L + 1) hL50 a2).1 →
            G (preOf (singleFullTrace p pid a1)) = G (preOf (singleFullTrace p pid a2)) := by
          intro a1 a2 hab
          have hp := hproj_dep a1 a2 hab
          exact congrArg G (funext fun b => by
            have hb := congrFun hp ⟨b.val, by omega⟩
            simpa only [projPre, b.isLt, ↓reduceIte] using hb)
        have hstep1 := avgPaths1_before_index_le p (L := L) (M := 10 + t + u.1)
          (by omega) (by omega) hM_le49 (v := slot (10 + t + u.1) v u.2) (prev_lt _ _)
          (fun a => G (preOf (singleFullTrace p pid a))) (fun _ => hG_nn _) hpre_dep
        have hif_eq : (fun a : PathID => if pays (10 + t) v (pathOf p a) u
            then G (preOf (singleFullTrace p pid a)) else 0) =
            (fun a : PathID => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2
            then G (preOf (singleFullTrace p pid a)) else 0) :=
          funext fun a => by
            by_cases hp : (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2 <;>
              simp [pays, hp]
        rw [hif_eq]
        calc avgPaths1 (fun a => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2
                then G (preOf (singleFullTrace p pid a)) else 0)
            ≤ (1 / 2048 : ℚ) * avgPaths1 (fun a => G (preOf (singleFullTrace p pid a))) := hstep1
          _ ≤ (1 / 2048 : ℚ) * ∑ T : FullTrace, seamFullProb T * G (preOf T) :=
              mul_le_mul_of_nonneg_left hreal_le_seam (by norm_num)
          _ = ∑ T : FullTrace, ((1 / 2048 : ℚ) * seamFullProb T) * G (preOf T) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
      · simpa only [↓reduceIte] using hreal_le_seam
    refine hdom_pre.trans (le_of_eq ?_)
    rw [← hpush μ₂]
    -- Factor `(1 / 2048)^m` out of `∏ i, μ₂ i (Ts i)`!
    have hprod_mu2 : ∀ Ts : Fin q → FullTrace,
        (∏ i : Fin q, μ₂ i (Ts i)) = (1 / 2048 : ℚ) ^ m * ∏ i : Fin q, seamFullProb (Ts i) := by
      intro Ts
      have hfactor : ∀ i : Fin q,
          μ₂ i (Ts i) = (if (∃ j : Fin m, f j = i) then (1 / 2048 : ℚ) else 1) * seamFullProb (Ts i) := by
        intro i; dsimp only [μ₂]; split_ifs <;> simp
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      have hcard_range : (Finset.univ.filter fun i : Fin q => ∃ j : Fin m, f j = i).card = m := by
        trans (Finset.univ : Finset (Fin m)).card
        · refine Finset.card_bij (fun i hi => Classical.choose (Finset.mem_filter.mp hi).2)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb he => by
              have ha' : ∃ j : Fin m, f j = a := (Finset.mem_filter.mp ha).2
              have hb' : ∃ j : Fin m, f j = b := (Finset.mem_filter.mp hb).2
              have hae := Classical.choose_spec ha'
              have hbe := Classical.choose_spec hb'
              rw [← hae, ← hbe, he])
            (fun j _ => ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩,
              f.injective (Classical.choose_spec (show ∃ j', f j' = f j from ⟨j, rfl⟩))⟩)
        · rw [Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_range]
    simp_rw [hprod_mu2, ← hFp_eq_Fpre]
    have hF_proj_eq : ∀ Ts : Fin q → FullTrace, Fp Ts = F Ts := fun Ts =>
      hF_dep_pre _ _ fun d b hb => by simp [projPre, hb]
    simp_rw [hF_proj_eq, mul_assoc, ← Finset.mul_sum]
    rfl
  calc avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c
          then F (fun d => singleFullTrace p pid (ps d)) else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin m ↪ Fin q,
          if (∀ i : Fin q, P_emb f i (ps i))
          then F (fun d => projPre (singleFullTrace p pid (ps d))) else 0) := avgPaths_mono q hpt
    _ = ∑ f : Fin m ↪ Fin q, avgPaths q (fun ps =>
          if (∀ i : Fin q, P_emb f i (ps i))
          then F (fun d => projPre (singleFullTrace p pid (ps d))) else 0) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _f : Fin m ↪ Fin q, (1 / 2048 : ℚ) ^ m * seamPrefixBlocksExact q b_pre :=
        Finset.sum_le_sum fun f _ => hper_f f
    _ = (q.descFactorial m : ℚ) * (1 / 2048 : ℚ) ^ m * seamPrefixBlocksExact q b_pre := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]

open Classical in
/-- Multi-donor **suffix-decoupled** certificate bound:
for any `2 ≤ b_post ≤ 9`, `c ∈ trees k 0 xs`, `10 + t + (k - 1) + 10 ≤ 5 * b_post`:
every paying donor hits a layer `M_j ≤ 5 * b_post - 10`, so blocks `b_post .. 9` decouple with
state `.ON_P` for all `q` donors, giving `ringMultiVal (9 - b_post) (fun _ => .ON_P)`! -/
theorem avgPaths_occurs_suffix_decoupled_le {q k t v b_post : ℕ} {xs : Row}
    (p : Pos) (pid : PathID)
    (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9)
    (ht : t + k ≤ 39) (hk : 1 ≤ k) (hk10 : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (hgap : 10 + t + (k - 1) + 10 ≤ 5 * b_post)
    {c : Cert} (hc : c ∈ trees k 0 xs) :
    avgPaths q (fun ps =>
        if occurs (pathSet p ps) (10 + t) v c
        then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
          blockPayoffDirect p pid ps b
        else 0) ≤
      (q.descFactorial c.length : ℚ) * (marginal t) ^ c.length *
        ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P) := by
  let m := c.length
  let kTail := 9 - b_post
  let SufT := Fin (kTail + 1) → Fin 32 × Fin 32
  let sufOf (T : FullTrace) : SufT := fun j => T ⟨b_post + j.val, by omega⟩
  let sufLe (x y : SufT) : Prop := ∀ j, mask2Le (x j) (y j)
  have hsufLe_refl : ∀ x : SufT, sufLe x x := fun _ _ => mask2Le_refl _
  let Fsuf : (Fin q → SufT) → ℚ := fun Xs => ∏ j : Fin (kTail + 1), blockCovExact (fun d => Xs d j)
  have hFsuf_nn : ∀ Xs, 0 ≤ Fsuf Xs := fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _
  have hFsuf_mono : ∀ Xs1 Xs2, (∀ d, sufLe (Xs1 d) (Xs2 d)) → Fsuf Xs1 ≤ Fsuf Xs2 := fun _ _ h =>
    Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun j _ => blockCovExact_mono fun d => h d j
  have hF_eq : ∀ ps : Fin q → PathID,
      (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
        blockPayoffDirect p pid ps b) = Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) := by
    intro ps
    dsimp only [Fsuf, sufOf]
    refine Finset.prod_bij (fun b hb => ⟨b.val - b_post, by have := (Finset.mem_filter.mp hb).2; have := b.isLt; dsimp only [kTail]; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h
        simp only at hv
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨b_post + j.val, by have := j.isLt; dsimp only [kTail] at this; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩)
      (fun b hb => by
        rw [blockPayoffDirect_eq_blockCovExact p pid ps b]
        congr 1; funext d
        have hbge := (Finset.mem_filter.mp hb).2
        have hblt := b.isLt
        have hidx : (⟨b_post + (b.val - b_post), by omega⟩ : Fin 10) = b :=
          Fin.ext (by simp; omega)
        simp [singleFullTrace, hidx])
  let huniq := pays_unique_gen (l := 10 + t) (v := v) hk10 hm hc
  let P_emb (f : Fin m ↪ Fin q) (i : Fin q) (a : PathID) : Prop :=
    if h : ∃ j : Fin m, f j = i then pays (10 + t) v (pathOf p a) (c.get (Classical.choose h)) else True
  have hpt : ∀ ps : Fin q → PathID,
      (if occurs (pathSet p ps) (10 + t) v c then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) ≤
      ∑ f : Fin m ↪ Fin q,
        if (∀ i : Fin q, P_emb f i (ps i)) then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0 := by
    intro ps
    by_cases hocc : occurs (pathSet p ps) (10 + t) v c
    · rw [if_pos hocc]
      have hex : ∀ j : Fin m, ∃ d : Fin q, pays (10 + t) v (pathOf p (ps d)) (c.get j) := by
        intro j
        obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hocc (c.get j) (List.get_mem c j)
        exact ⟨d, hd⟩
      let fFun : Fin m → Fin q := fun j => Classical.choose (hex j)
      have hf_pays : ∀ j : Fin m, pays (10 + t) v (pathOf p (ps (fFun j))) (c.get j) :=
        fun j => Classical.choose_spec (hex j)
      have hf_inj : Function.Injective fFun := by
        intro j1 j2 heq
        have hnodup := (label_bounds_gen k 0 xs.length xs (by simp) c hc).1
        have h2 : pays (10 + t) v (pathOf p (ps (fFun j1))) (c.get j2) := heq ▸ hf_pays j2
        have hlab := huniq (pathOf p (ps (fFun j1))) (by omega) (List.get_mem c j1) (List.get_mem c j2)
          (hf_pays j1) h2
        exact (List.Nodup.get_inj_iff hnodup).mp hlab
      let emb : Fin m ↪ Fin q := ⟨fFun, hf_inj⟩
      have hall : ∀ i : Fin q, P_emb emb i (ps i) := by
        intro i; dsimp only [P_emb]; split_ifs with h
        let j : Fin m := Classical.choose h
        have hj : emb j = i := Classical.choose_spec h
        have hp := hf_pays j
        change pays (10 + t) v (pathOf p (ps (emb j))) (c.get j) at hp
        rw [hj] at hp
        exact hp
      calc Fsuf (fun d => sufOf (singleFullTrace p pid (ps d)))
          = if (∀ i : Fin q, P_emb emb i (ps i))
            then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0 := (if_pos hall).symm
        _ ≤ ∑ f : Fin m ↪ Fin q,
              if (∀ i : Fin q, P_emb f i (ps i))
              then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0 :=
            Finset.single_le_sum (f := fun g : Fin m ↪ Fin q =>
              if (∀ i : Fin q, P_emb g i (ps i))
              then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0)
              (fun g _ => by split_ifs <;> [exact hFsuf_nn _; exact le_rfl]) (Finset.mem_univ emb)
    · rw [if_neg hocc]
      exact Finset.sum_nonneg fun g _ => by split_ifs <;> [exact hFsuf_nn _; exact le_rfl]
  simp_rw [hF_eq]
  have hper_f : ∀ f : Fin m ↪ Fin q,
      avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
        then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) ≤
      (marginal t) ^ m * ringMultiVal kTail (fun _ : Fin q => .ON_P) := by
    intro f
    rw [avgPaths_event_eq_sum_fullTrace p pid (P_emb f) (fun Ts => Fsuf (fun d => sufOf (Ts d)))]
    let μ₁ : Fin q → FullTrace → ℚ := fun i T =>
      (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = T) : ℚ) / ((2 ^ 50 : ℕ) : ℚ)
    let ν₁ : Fin q → SufT → ℚ := fun i x =>
      ∑ T ∈ Finset.univ.filter (fun T : FullTrace => sufOf T = x), μ₁ i T
    let ν₂ : Fin q → SufT → ℚ := fun i x =>
      (if (∃ j : Fin m, f j = i) then marginal t else 1) * ringTailProb kTail .ON_P x
    have hpush :
        (∑ Ts : Fin q → FullTrace, (∏ i : Fin q, μ₁ i (Ts i)) * Fsuf (fun d => sufOf (Ts d))) =
        ∑ Xs : Fin q → SufT, (∏ i : Fin q, ν₁ i (Xs i)) * Fsuf Xs := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun Ts : Fin q → FullTrace => fun d => sufOf (Ts d)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun Xs _ => ?_
      have hcongr :
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => sufOf (Ts d)) = Xs),
            (∏ i : Fin q, μ₁ i (Ts i)) * Fsuf (fun d => sufOf (Ts d))) =
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => sufOf (Ts d)) = Xs),
            ∏ i : Fin q, μ₁ i (Ts i)) * Fsuf Xs := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun Ts hTs => by rw [(Finset.mem_filter.mp hTs).2]
      rw [hcongr]
      congr 1
      have hprod_filt :
          (∏ i : Fin q, ν₁ i (Xs i)) =
          ∑ Ts : Fin q → FullTrace, ∏ i : Fin q, (if sufOf (Ts i) = Xs i then μ₁ i (Ts i) else 0) := by
        dsimp only [ν₁]
        simp_rw [Finset.sum_filter]
        rw [Fintype.prod_sum]
      rw [hprod_filt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Ts _ => ?_
      by_cases h : (fun d => sufOf (Ts d)) = Xs
      · rw [if_pos h]
        exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
      · rw [if_neg h]
        have hex : ∃ i : Fin q, sufOf (Ts i) ≠ Xs i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
    rw [hpush]
    have hdom_suf :
        (∑ Xs : Fin q → SufT, (∏ i : Fin q, ν₁ i (Xs i)) * Fsuf Xs) ≤
        ∑ Xs : Fin q → SufT, (∏ i : Fin q, ν₂ i (Xs i)) * Fsuf Xs := by
      refine hybrid_hetero_dom_pub sufLe hsufLe_refl ν₁ ν₂
        (fun i x => Finset.sum_nonneg fun T _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
        (fun i x => mul_nonneg (by split_ifs <;> [exact marginal_nn t; exact zero_le_one])
          (ringTailProb_nonneg kTail .ON_P x))
        (fun i G hG_nn hG_mono => ?_) Fsuf hFsuf_nn hFsuf_mono
      have hL : (∑ x : SufT, ν₁ i x * G x) =
          avgPaths1 (fun a => if P_emb f i a then G (sufOf (singleFullTrace p pid a)) else 0) := by
        rw [← sum_fullTrace_cond_eq_avgPaths1 p pid (P_emb f i) (fun T => G (sufOf T))]
        rw [← Finset.sum_fiberwise_of_maps_to (g := sufOf) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [ν₁, μ₁]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
      rw [hL]
      dsimp only [P_emb, ν₂]
      split_ifs with h
      · let j := Classical.choose h
        let u := c.get j
        have hu_bd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u (List.get_mem c j)
        have hM_post : 5 * b_post + (5 * kTail + 4) = 49 := by omega
        have hGtr : MonoG (5 * kTail + 4) (fun tr b => G (packRingTrace kTail tr b)) :=
          ⟨fun _ _ => hG_nn _, fun _ _ _ _ ht hb => hG_mono _ _ fun r => packRingTrace_mono kTail ht hb r⟩
        have hpack : ∀ a : PathID,
            sufOf (singleFullTrace p pid a) =
            packRingTrace kTail (remTrace p (pathOf p pid) a (5 * b_post) (5 * kTail + 4))
              (termOn p (pathOf p pid) a) := by
          intro a
          funext r
          exact (packRingTrace_remTrace kTail p pid a b_post (by omega) r).symm
        simp_rw [hpack]
        have hdom1 := avgPaths1_index_after_le p (pathOf p pid) (t := t)
          (M := 10 + t + u.1) (M_post := 5 * b_post) (rem := 5 * kTail + 4)
          (by omega) (by omega) (by omega) hM_post (v := slot (10 + t + u.1) v u.2) (prev_lt _ _)
          (fun tr b => G (packRingTrace kTail tr b)) hGtr
        have hu0 : uOf (5 * b_post) = 0 := by
          apply Fin.ext; simp [uOf]
        rw [hu0, chainEval_eq_sum_ringTailProb kTail .ON_P G] at hdom1
        have hif_eq : (fun a : PathID => if pays (10 + t) v (pathOf p a) u
            then G (packRingTrace kTail (remTrace p (pathOf p pid) a (5 * b_post) (5 * kTail + 4))
              (termOn p (pathOf p pid) a)) else 0) =
            (fun a : PathID => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2
            then G (packRingTrace kTail (remTrace p (pathOf p pid) a (5 * b_post) (5 * kTail + 4))
              (termOn p (pathOf p pid) a)) else 0) :=
          funext fun a => by
            by_cases hp : (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2 <;>
              simp [pays, hp]
        rw [hif_eq]
        refine hdom1.trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      · -- Free donor: `realFullProb ≤ seamFullProb`, then `seamFullProb_suffix_le_onP`!
        rw [avgPaths1_eq_sum_realFullProb p pid (fun T => G (sufOf T))]
        have h1 := single_fullTrace_dom p pid (fun T => G (sufOf T)) (fun _ => hG_nn _)
          fun T1 T2 hT => hG_mono _ _ fun r => hT ⟨b_post + r.val, by omega⟩
        have h2 := seamFullProb_suffix_le_onP hb2 hb9
          (fun M => G (fun r => M ⟨r.val, by omega⟩))
          (fun _ => hG_nn _) (fun M1 M2 hM => hG_mono _ _ fun r => hM _)
        refine h1.trans (h2.trans (le_of_eq ?_))
        let eDim : SufT ≃ (Fin (10 - b_post) → Fin 32 × Fin 32) :=
          { toFun := fun M j => M ⟨j.val, by omega⟩
            invFun := fun M' j => M' ⟨j.val, by omega⟩
            left_inv := fun M => by funext j; rfl
            right_inv := fun M' => by funext j; rfl }
        rw [← eDim.sum_comp]
        refine Finset.sum_congr rfl fun M _ => by rw [one_mul]; rfl
    refine hdom_suf.trans (le_of_eq ?_)
    have hprod_nu2 : ∀ Xs : Fin q → SufT,
        (∏ i : Fin q, ν₂ i (Xs i)) = (marginal t) ^ m * ∏ i : Fin q, ringTailProb kTail .ON_P (Xs i) := by
      intro Xs
      simp only [ν₂, Finset.prod_mul_distrib]
      congr 1
      have hcard_range : (Finset.univ.filter fun i : Fin q => ∃ j : Fin m, f j = i).card = m := by
        trans (Finset.univ : Finset (Fin m)).card
        · refine Finset.card_bij (fun i hi => Classical.choose (Finset.mem_filter.mp hi).2)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb he => by
              have ha' : ∃ j : Fin m, f j = a := (Finset.mem_filter.mp ha).2
              have hb' : ∃ j : Fin m, f j = b := (Finset.mem_filter.mp hb).2
              have hae := Classical.choose_spec ha'
              have hbe := Classical.choose_spec hb'
              rw [← hae, ← hbe, he])
            (fun j _ => ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩,
              f.injective (Classical.choose_spec (show ∃ j', f j' = f j from ⟨j, rfl⟩))⟩)
        · rw [Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_range]
    simp_rw [hprod_nu2, mul_assoc, ← Finset.mul_sum]
    rw [sum_ringTailProb_eq_ringMultiVal kTail (fun _ : Fin q => .ON_P)]
  calc avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin m ↪ Fin q,
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) := avgPaths_mono q hpt
    _ = ∑ f : Fin m ↪ Fin q, avgPaths q (fun ps =>
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _f : Fin m ↪ Fin q, (marginal t) ^ m * ringMultiVal kTail (fun _ : Fin q => .ON_P) :=
        Finset.sum_le_sum fun f _ => hper_f f
    _ = (q.descFactorial m : ℚ) * (marginal t) ^ m * ringMultiVal kTail (fun _ : Fin q => .ON_P) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### 3. Exact `deep` Bound Across All `q ≤ 80` (`desc11TailPrice` & Decoupled `avgPaths_deep_bound`) -/

/-- Exact existential deep-combination event across all 30 ring layers `10..39` and 2203 vertices. -/
def hasDeep {q : ℕ} (p : Pos) (ps : Fin q → PathID) : Prop :=
  ∃ u : Fin 30, ∃ y : Fin RING_M, deep (pathSet p ps) (10 + u.val) y.val

/-- For `q < 11`, NO deep combination can exist at any ring vertex `y < RING_M`. -/
theorem deep_impossible_of_lt11 {q : ℕ} (hq : q < 11) (p : Pos) (ps : Fin q → PathID)
    (u y : ℕ) (hy : y < RING_M) :
    ¬ deep (pathSet p ps) (10 + u) y := by
  intro hdeep
  obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hdeep.1)
  have hc11 : 11 ≤ c.length := hlen (by decide) fun h9 => hdeep.2 ((single_ready hy 9).mp h9)
  have hex : ∀ j : Fin c.length, ∃ d : Fin q, pays (10 + u) y (pathOf p (ps d)) (c.get j) := by
    intro j
    obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hocc (c.get j) (List.get_mem c j)
    exact ⟨d, hd⟩
  let fFun : Fin c.length → Fin q := fun j => Classical.choose (hex j)
  have hf_inj : Function.Injective fFun := by
    intro j1 j2 heq
    have hnodup := (label_bounds_gen 10 0 1 [true] (by simp) c hc).1
    have h1 := Classical.choose_spec (hex j1)
    have h2 : pays (10 + u) y (pathOf p (ps (fFun j1))) (c.get j2) := heq ▸ Classical.choose_spec (hex j2)
    have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
    have hlab := pays_unique_gen le_rfl hm hc (pathOf p (ps (fFun j1))) (by omega)
      (List.get_mem c j1) (List.get_mem c j2) h1 h2
    exact (List.Nodup.get_inj_iff hnodup).mp hlab
  have hcard := Fintype.card_le_of_injective fFun hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Exact falling-factorial-tightened deep tail price (`0` for `q < 11`). -/
def desc11TailPrice (q : ℕ) : ℚ :=
  ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) *
    (((q : ℚ) / 2048) / (9 / 40)) ^ 11 * (107 / 500)

theorem desc11TailPrice_nonneg (q : ℕ) : 0 ≤ desc11TailPrice q := by
  unfold desc11TailPrice; positivity

theorem desc11TailPrice_eq_zero_of_lt11 {q : ℕ} (hq : q < 11) : desc11TailPrice q = 0 := by
  have h0 : q.descFactorial 11 = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hq
  unfold desc11TailPrice
  rw [h0]
  simp

theorem desc11_long_price_inv2048 {q n : ℕ} (hq : 0 < q) (hQ : q ≤ 80) (hn : 11 ≤ n) :
    (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n ≤
      (((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) *
        (((q : ℚ) / 2048) / tilted.z) ^ 11) * tilted.z ^ n := by
  have hz : (0 : ℚ) < tilted.z := by change 0 < (9 / 40 : ℚ); norm_num
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdesc : (q.descFactorial n : ℚ) ≤ ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (q : ℚ) ^ n := by
    apply desc_count hn
    rw [div_mul_cancel₀ _ (pow_ne_zero 11 hq0)]
  let r : ℚ := ((q : ℚ) / 2048) / tilted.z
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    rw [div_le_one hz]
    have hq80 : (q : ℚ) ≤ 80 := by exact_mod_cast hQ
    change (q : ℚ) / 2048 ≤ 9 / 40
    linarith
  have heq : (q : ℚ) * (1 / 2048 : ℚ) = r * tilted.z := by
    dsimp only [r]; rw [div_mul_cancel₀ _ hz.ne']; ring
  calc (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n
      ≤ (((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (q : ℚ) ^ n) * (1 / 2048 : ℚ) ^ n :=
        mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * ((q : ℚ) * (1 / 2048 : ℚ)) ^ n := by
        rw [mul_pow, mul_assoc]
    _ = ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (r ^ n * tilted.z ^ n) := by
        rw [heq, mul_pow]
    _ ≤ ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (r ^ 11 * tilted.z ^ n) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr_nn hr_le hn) (pow_nonneg tilted.hz _)) (by positivity)
    _ = (((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * r ^ 11) * tilted.z ^ n := by ring

theorem desc11_long_price {q n t : ℕ} (hq : 0 < q) (hQ : q ≤ 80) (ht : t ≤ 39) (hn : 11 ≤ n) :
    (q.descFactorial n : ℚ) * marginal t ^ n ≤
      (((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) *
        (((q : ℚ) / 2048) / tilted.z) ^ 11) * tilted.z ^ n := by
  have hm : marginal t ≤ 1 / 2048 := by
    rw [← marginal_zero]; exact marginal_step_rat (Nat.zero_le t) ht
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (marginal_nn t) hm n) (Nat.cast_nonneg _)).trans
    (desc11_long_price_inv2048 hq hQ hn)

open Classical in
/-- Generic list-union helper for certificates with custom per-certificate bound `B`. -/
private theorem avgPaths_cert_list_custom_le {q t v m : ℕ} (p : Pos)
    (w : Law) (b M_rem : ℚ) (hb : 0 ≤ b) (hM : 0 ≤ M_rem)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (cs : List Cert)
    (hsingle : ∀ c ∈ cs, m ≤ c.length →
      avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) ≤
        b * w.z ^ c.length * M_rem) :
    avgPaths q (fun ps =>
      if (∃ c ∈ cs, m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c) then Φ ps else 0) ≤
      b * series w.z cs * M_rem := by
  induction cs with
  | nil => simp [avgPaths, series]
  | cons c cs ih =>
    have hsplit : ∀ ps : Fin q → PathID,
        (if (∃ u ∈ c :: cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0) ≤
        (if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) +
        (if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0) := by
      intro ps
      by_cases h1 : m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c
      · rw [if_pos ⟨c, List.mem_cons_self, h1⟩, if_pos h1]
        have h2 : 0 ≤ (if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u)
            then Φ ps else 0) := by split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
        linarith
      · rw [if_neg h1, zero_add]
        by_cases h2 : ∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u
        · rw [if_pos h2, if_pos (by obtain ⟨u, hu, h⟩ := h2; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩)]
        · have h12 : ¬ ∃ u ∈ c :: cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u := by
            rintro ⟨u, hu, h⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact h1 h
            · exact h2 ⟨u, hu', h⟩
          rw [if_neg h12, if_neg h2]
    have hhead :
        avgPaths q (fun ps => if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) ≤
        b * w.z ^ c.length * M_rem := by
      by_cases hmc : m ≤ c.length
      · simp only [hmc, true_and]
        exact hsingle c List.mem_cons_self hmc
      · simp only [hmc, false_and, ↓reduceIte, avgPaths, Finset.sum_const_zero, zero_div]
        exact mul_nonneg (mul_nonneg hb (pow_nonneg w.hz _)) hM
    have htail := ih (fun u hu => hsingle u (List.mem_cons_of_mem _ hu))
    calc avgPaths q (fun ps =>
            if (∃ u ∈ c :: cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0)
        ≤ avgPaths q (fun ps =>
            (if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) +
            (if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0)) :=
          avgPaths_mono q hsplit
      _ = avgPaths q (fun ps => if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) +
          avgPaths q (fun ps =>
            if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0) :=
          avgPaths_add q _ _
      _ ≤ b * w.z ^ c.length * M_rem + b * series w.z cs * M_rem := add_le_add hhead htail
      _ = b * series w.z (c :: cs) * M_rem := by simp [series]; ring

open Classical in
/-- Single-vertex unweighted `deep` probability bound: `≤ desc11TailPrice q`. -/
theorem avgPaths_deep_single_prob_le {q u y : ℕ} (p : Pos) (hq : 0 < q) (hQ : q ≤ 80)
    (hu : u ≤ 29) (hy : y < RING_M) :
    avgPaths q (fun ps => if deep (pathSet p ps) (10 + u) y then (1 : ℚ) else 0) ≤
      desc11TailPrice q := by
  let b : ℚ := ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (((q : ℚ) / 2048) / tilted.z) ^ 11
  have hb_nn : 0 ≤ b := by have := tilted.hz; dsimp only [b]; positivity
  have h1 : ∀ ps : Fin q → PathID,
      (if deep (pathSet p ps) (10 + u) y then (1 : ℚ) else 0) ≤
      if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + u) y c)
      then 1 else 0 := by
    intro ps
    by_cases hd : deep (pathSet p ps) (10 + u) y
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) fun h9 => hd.2 ((single_ready hy 9).mp h9), hocc⟩]
    · rw [if_neg hd]; split_ifs <;> norm_num
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have htree := avgPaths_tree_weighted_le (xs := [true]) (k := 10) (t := u) (v := y) (m := 11) p
    (by omega) le_rfl hm tilted b 1 hb_nn zero_le_one
    (fun n hn => desc11_long_price hq hQ (by omega) hn)
    (fun _ => (1 : ℚ)) (fun _ => zero_le_one)
    (fun c _ _ => ⟨fun _ => (1 : ℚ), fun _ => zero_le_one, by
      unfold avgPaths
      have hsum : (∑ _ : Fin (q - c.length) → PathID, (1 : ℚ)) = (2 ^ 50 : ℚ) ^ (q - c.length) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsum, div_self (by positivity)], fun _ _ _ => le_rfl⟩)
  have hwt : b * weight tilted false [true] * 1 = desc11TailPrice q := by
    simp [b, weight, unitCost, tilted, desc11TailPrice]
  rw [hwt] at htree
  exact (avgPaths_mono q h1).trans htree

open Classical in
/-- Unweighted `deep` union bound across all `30 * 2203 = 66090` `(u, y)` pairs. -/
theorem avgPaths_deep_prob_le {q : ℕ} (p : Pos) (hq : 0 < q) (hQ : q ≤ 80) :
    avgPaths q (fun ps => if hasDeep p ps then (1 : ℚ) else 0) ≤
      66090 * desc11TailPrice q := by
  have hpt : ∀ ps : Fin q → PathID,
      (if hasDeep p ps then (1 : ℚ) else 0) ≤
      ∑ uy : Fin 30 × Fin RING_M,
        if deep (pathSet p ps) (10 + uy.1.val) uy.2.val then (1 : ℚ) else 0 := by
    intro ps
    by_cases hd : hasDeep p ps
    · rw [if_pos hd]
      obtain ⟨u, y, huy⟩ := hd
      calc (1 : ℚ)
          = if deep (pathSet p ps) (10 + (u, y).1.val) (u, y).2.val then (1 : ℚ) else 0 :=
            (if_pos huy).symm
        _ ≤ ∑ uy : Fin 30 × Fin RING_M,
              if deep (pathSet p ps) (10 + uy.1.val) uy.2.val then (1 : ℚ) else 0 :=
            Finset.single_le_sum (f := fun uy : Fin 30 × Fin RING_M =>
              if deep (pathSet p ps) (10 + uy.1.val) uy.2.val then (1 : ℚ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (u, y))
    · rw [if_neg hd]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc avgPaths q (fun ps => if hasDeep p ps then (1 : ℚ) else 0)
      ≤ avgPaths q (fun ps => ∑ uy : Fin 30 × Fin RING_M,
          if deep (pathSet p ps) (10 + uy.1.val) uy.2.val then (1 : ℚ) else 0) :=
        avgPaths_mono q hpt
    _ = ∑ uy : Fin 30 × Fin RING_M,
          avgPaths q (fun ps => if deep (pathSet p ps) (10 + uy.1.val) uy.2.val then (1 : ℚ) else 0) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _uy : Fin 30 × Fin RING_M, desc11TailPrice q :=
        Finset.sum_le_sum fun uy _ => avgPaths_deep_single_prob_le p hq hQ (by have := uy.1.isLt; omega) uy.2.isLt
    _ = 66090 * desc11TailPrice q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        norm_num [RING_M]

open Classical in
/-- Suffix-decoupled weighted `deep` bound for any `(u, y)` with `10 + u + 19 ≤ 5 * b_post`. -/
theorem avgPaths_deep_u_suffix_le {q u y b_post : ℕ} (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) (hu : u ≤ 29) (hy : y < RING_M)
    (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9) (hgap : 10 + u + 19 ≤ 5 * b_post) :
    avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u) y
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      desc11TailPrice q * ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P) := by
  let S : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b_post ≤ b.val)
  have hdrop : ∀ ps : Fin q → PathID,
      (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ ∏ b ∈ S, blockPayoffDirect p pid ps b := by
    intro ps
    have hsub : S ⊆ Finset.univ := Finset.subset_univ S
    rw [← Finset.prod_sdiff hsub]
    have hle1 : ∏ b ∈ Finset.univ \ S, blockPayoffDirect p pid ps b ≤ 1 :=
      Finset.prod_le_one (fun b _ => blockPayoffDirect_nonneg p pid ps b)
        (fun b _ => blockPayoffDirect_le_one p pid ps b)
    have hS_nn : 0 ≤ ∏ b ∈ S, blockPayoffDirect p pid ps b :=
      Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hS_nn
  let Φ : (Fin q → PathID) → ℚ := fun ps => ∏ b ∈ S, blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  have h1 : ∀ ps : Fin q → PathID,
      (if deep (pathSet p ps) (10 + u) y then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + u) y c)
      then Φ ps else 0 := by
    intro ps
    by_cases hd : deep (pathSet p ps) (10 + u) y
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) fun h9 => hd.2 ((single_ready hy 9).mp h9), hocc⟩]
      exact hdrop ps
    · rw [if_neg hd]; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
  let b : ℚ := ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (((q : ℚ) / 2048) / tilted.z) ^ 11
  have hb_nn : 0 ≤ b := by have := tilted.hz; dsimp only [b]; positivity
  let M_rem : ℚ := ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P)
  have hM_nn : 0 ≤ M_rem := by
    dsimp only [M_rem]
    rw [← sum_ringTailProb_eq_ringMultiVal]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => ringTailProb_nonneg _ _ _)
      (Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _)
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have hlist := avgPaths_cert_list_custom_le (t := u) (v := y) (m := 11) p
    tilted b M_rem hb_nn hM_nn Φ hΦ_nn (trees 10 0 [true]) fun c hc hlen => by
      have hocc := avgPaths_occurs_suffix_decoupled_le (q := q) (t := u) (v := y) (b_post := b_post)
        p pid hb2 hb9 (by omega) (by decide) le_rfl hm (by omega) hc
      refine hocc.trans ?_
      exact mul_le_mul_of_nonneg_right (desc11_long_price hq hQ (by omega) hlen) hM_nn
  refine (avgPaths_mono q h1).trans (hlist.trans ?_)
  have hwt : b * series tilted.z (trees 10 0 [true]) ≤ desc11TailPrice q := by
    have ht := trees_le tilted 10 0 [true]
    have heq : b * weight tilted false [true] = desc11TailPrice q := by
      simp [b, weight, unitCost, tilted, desc11TailPrice]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left ht hb_nn
  exact mul_le_mul_of_nonneg_right hwt hM_nn

open Classical in
/-- Prefix-decoupled weighted `deep` bound for any `(u, y)` with `5 * b_pre + 11 ≤ 10 + u`. -/
theorem avgPaths_deep_u_prefix_le {q u y b_pre : ℕ} (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) (hu : u ≤ 29) (hy : y < RING_M)
    (hb1 : 1 ≤ b_pre) (hb9 : b_pre ≤ 9) (hgap : 5 * b_pre + 11 ≤ 10 + u) :
    avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u) y
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      desc11TailPrice q * seamPrefixBlocksExact q b_pre := by
  let S : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b.val < b_pre)
  have hdrop : ∀ ps : Fin q → PathID,
      (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ ∏ b ∈ S, blockPayoffDirect p pid ps b := by
    intro ps
    have hsub : S ⊆ Finset.univ := Finset.subset_univ S
    rw [← Finset.prod_sdiff hsub]
    have hle1 : ∏ b ∈ Finset.univ \ S, blockPayoffDirect p pid ps b ≤ 1 :=
      Finset.prod_le_one (fun b _ => blockPayoffDirect_nonneg p pid ps b)
        (fun b _ => blockPayoffDirect_le_one p pid ps b)
    have hS_nn : 0 ≤ ∏ b ∈ S, blockPayoffDirect p pid ps b :=
      Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hS_nn
  let Φ : (Fin q → PathID) → ℚ := fun ps => ∏ b ∈ S, blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  have h1 : ∀ ps : Fin q → PathID,
      (if deep (pathSet p ps) (10 + u) y then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + u) y c)
      then Φ ps else 0 := by
    intro ps
    by_cases hd : deep (pathSet p ps) (10 + u) y
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) fun h9 => hd.2 ((single_ready hy 9).mp h9), hocc⟩]
      exact hdrop ps
    · rw [if_neg hd]; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
  let b : ℚ := ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (((q : ℚ) / 2048) / tilted.z) ^ 11
  have hb_nn : 0 ≤ b := by have := tilted.hz; dsimp only [b]; positivity
  let M_rem : ℚ := seamPrefixBlocksExact q b_pre
  have hM_nn : 0 ≤ M_rem := seamPrefixBlocksExact_nonneg q b_pre
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have hlist := avgPaths_cert_list_custom_le (t := u) (v := y) (m := 11) p
    tilted b M_rem hb_nn hM_nn Φ hΦ_nn (trees 10 0 [true]) fun c hc hlen => by
      have hocc := avgPaths_occurs_prefix_decoupled_le (q := q) (t := u) (v := y) (b_pre := b_pre)
        p pid hb1 hb9 (by omega) le_rfl hm hgap hc
      refine hocc.trans ?_
      exact mul_le_mul_of_nonneg_right (desc11_long_price_inv2048 hq hQ hlen) hM_nn
  refine (avgPaths_mono q h1).trans (hlist.trans ?_)
  have hwt : b * series tilted.z (trees 10 0 [true]) ≤ desc11TailPrice q := by
    have ht := trees_le tilted 10 0 [true]
    have heq : b * weight tilted false [true] = desc11TailPrice q := by
      simp [b, weight, unitCost, tilted, desc11TailPrice]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left ht hb_nn
  exact mul_le_mul_of_nonneg_right hwt hM_nn

/-- Combined `pid`-independent decoupled `deep` direct-payoff bound across all 30 layers `u = 0..29`
(4 blocks at `u = 0`, 3 blocks at `u = 1..5`, 2 blocks at `u = 6..15`, 3 blocks at `u = 16..20`,
4 blocks at `u = 21..29`; identically `0` for `q < 11`). -/
def deepDirectBound (q : ℕ) : ℚ :=
  desc11TailPrice q * ((RING_M : ℚ) *
    (1 * ringMultiVal 3 (fun _ : Fin q => .ON_P) +
     5 * ringMultiVal 2 (fun _ : Fin q => .ON_P) +
     5 * ringMultiVal 1 (fun _ : Fin q => .ON_P) +
     5 * seamPrefixBlocksExact q 2 +
     5 * seamPrefixBlocksExact q 3 +
     9 * seamPrefixBlocksExact q 4))

open Classical in
/-- **Main Decoupled `deep` Bound Across All `q ≤ 80` (`avgPaths_deep_bound`)**:
Bounds `hasDeep` weighted by `∏ b, blockPayoffDirect` by `deepDirectBound q` (zero for `q < 11`). -/
theorem avgPaths_deep_bound {q : ℕ} (p : Pos) (pid : PathID) (hq : 0 < q) (hQ : q ≤ 80) :
    avgPaths q (fun ps => if hasDeep p ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      deepDirectBound q := by
  have hpt : ∀ ps : Fin q → PathID,
      (if hasDeep p ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      ∑ u : Fin 30, ∑ y : Fin RING_M,
        if deep (pathSet p ps) (10 + u.val) y.val
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0 := by
    intro ps
    by_cases hd : hasDeep p ps
    · rw [if_pos hd]
      obtain ⟨u0, y0, huy0⟩ := hd
      have hinner : (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤
          ∑ y : Fin RING_M,
            if deep (pathSet p ps) (10 + u0.val) y.val
            then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0 := by
        calc (∏ b : Fin 10, blockPayoffDirect p pid ps b)
            = if deep (pathSet p ps) (10 + u0.val) y0.val
              then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0 := (if_pos huy0).symm
          _ ≤ ∑ y : Fin RING_M,
                if deep (pathSet p ps) (10 + u0.val) y.val
                then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0 :=
              Finset.single_le_sum (f := fun y : Fin RING_M =>
                if deep (pathSet p ps) (10 + u0.val) y.val
                then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
                (fun _ _ => by split_ifs <;> [exact prod_blockPayoffDirect_nonneg p pid ps; exact le_rfl])
                (Finset.mem_univ y0)
      exact hinner.trans (Finset.single_le_sum (f := fun u : Fin 30 => ∑ y : Fin RING_M,
          if deep (pathSet p ps) (10 + u.val) y.val
          then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
        (fun u _ => Finset.sum_nonneg fun y _ => by split_ifs <;> [exact prod_blockPayoffDirect_nonneg p pid ps; exact le_rfl])
        (Finset.mem_univ u0))
    · rw [if_neg hd]
      exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun y _ => by
        split_ifs <;> [exact prod_blockPayoffDirect_nonneg p pid ps; exact le_rfl]
  let layerBound (u : Fin 30) : ℚ :=
    if u.val = 0 then ringMultiVal 3 (fun _ : Fin q => .ON_P)
    else if u.val ≤ 5 then ringMultiVal 2 (fun _ : Fin q => .ON_P)
    else if u.val ≤ 10 then ringMultiVal 1 (fun _ : Fin q => .ON_P)
    else if u.val ≤ 15 then seamPrefixBlocksExact q 2
    else if u.val ≤ 20 then seamPrefixBlocksExact q 3
    else seamPrefixBlocksExact q 4
  have hper_uy : ∀ (u : Fin 30) (y : Fin RING_M),
      avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u.val) y.val
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      desc11TailPrice q * layerBound u := by
    intro u y
    dsimp only [layerBound]
    split_ifs with h0 h5 h10 h15 h20
    · exact avgPaths_deep_u_suffix_le (b_post := 6) p pid hq hQ (by omega) y.isLt (by decide) (by decide) (by omega)
    · exact avgPaths_deep_u_suffix_le (b_post := 7) p pid hq hQ (by omega) y.isLt (by decide) (by decide) (by omega)
    · exact avgPaths_deep_u_suffix_le (b_post := 8) p pid hq hQ (by omega) y.isLt (by decide) (by decide) (by omega)
    · exact avgPaths_deep_u_prefix_le (b_pre := 2) p pid hq hQ (by omega) y.isLt (by decide) (by decide) (by omega)
    · exact avgPaths_deep_u_prefix_le (b_pre := 3) p pid hq hQ (by omega) y.isLt (by decide) (by decide) (by omega)
    · exact avgPaths_deep_u_prefix_le (b_pre := 4) p pid hq hQ (by omega) y.isLt (by decide) (by decide) (by omega)
  have hsum_layer :
      (∑ u : Fin 30, layerBound u) =
      1 * ringMultiVal 3 (fun _ : Fin q => .ON_P) +
      5 * ringMultiVal 2 (fun _ : Fin q => .ON_P) +
      5 * ringMultiVal 1 (fun _ : Fin q => .ON_P) +
      5 * seamPrefixBlocksExact q 2 +
      5 * seamPrefixBlocksExact q 3 +
      9 * seamPrefixBlocksExact q 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, layerBound]
    norm_num
    ring
  calc avgPaths q (fun ps => if hasDeep p ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
      ≤ avgPaths q (fun ps => ∑ u : Fin 30, ∑ y : Fin RING_M,
          if deep (pathSet p ps) (10 + u.val) y.val
          then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) := avgPaths_mono q hpt
    _ = ∑ u : Fin 30, ∑ y : Fin RING_M, avgPaths q (fun ps =>
          if deep (pathSet p ps) (10 + u.val) y.val
          then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) := by
        rw [avgPaths_sum]
        refine Finset.sum_congr rfl fun u _ => avgPaths_sum q Finset.univ _
    _ ≤ ∑ u : Fin 30, ∑ _y : Fin RING_M, desc11TailPrice q * layerBound u :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => hper_uy u y
    _ = desc11TailPrice q * ((RING_M : ℚ) * ∑ u : Fin 30, layerBound u) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ = deepDirectBound q := by rw [hsum_layer]; rfl

/-! ### 4. Exact Prefix Combiners (`l = 9` Pair, `l = 1..8` Quad, `l = 10` Cascade) -/

/-! #### 4a. Prefix `l = 9` Pair Bound (`regularPairPrice q 0`) -/

open Classical in
/-- Prefix `l = 9` (`i = 8`) pair bound via `prefix_extra_pair` + `pair_ready_of_extra`. -/
theorem avgPaths_prefix_l9_le {q i : ℕ} (p : Pos) (hq : 0 < q) (hQ : q ≤ 80)
    (hi : i < width 9) :
    avgPaths q (fun ps =>
        if extra (pathSet p ps) 9 i ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) ≤
      regularPairPrice q 0 := by
  have hw : 2 * i + 1 < RING_M := by
    have := prefix_layer10_pair_lt_ringM (l := 9) (by decide) hi
    simpa only [show 10 - 9 = 1 by decide, pow_one] using this
  have h1 : ∀ ps : Fin q → PathID,
      (if extra (pathSet p ps) 9 i ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) ≤
      if ready (pathSet p ps) 9 10 (2 * i) 0 [true, true] then 1 else 0 := by
    intro ps
    by_cases h : extra (pathSet p ps) 9 i ∧ ¬ hasDeep p ps
    · rw [if_pos h]
      obtain ⟨he0, he1⟩ := prefix_extra_pair (by decide : 9 < 10) h.1
      simp only [show 10 - 9 = 1 by decide, pow_one] at he0 he1
      rw [if_pos (pair_ready_of_extra hw he0 he1 h.2)]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hpair := avgPaths_pair_short_weighted_le (k := 9) (t := 0) (v := 2 * i) p hq hQ
    (by decide) le_rfl 1 zero_le_one (fun _ => (1 : ℚ)) (fun _ => zero_le_one)
    (fun c _ _ => ⟨fun _ => (1 : ℚ), fun _ => zero_le_one, by
      unfold avgPaths
      have hsum : (∑ _ : Fin (q - c.length) → PathID, (1 : ℚ)) = (2 ^ 50 : ℚ) ^ (q - c.length) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsum, div_self (by positivity)], fun _ _ _ => le_rfl⟩)
  rw [mul_one] at hpair
  exact (avgPaths_mono q h1).trans hpair

/-! #### 4b. Prefix `l = 1..8` Quad Bound (`regularQuadPrice q 0 + 4 * desc10TailPrice q`, ZERO for `q ≤ 4`!) -/

theorem center_10_lt_ringM {w j : ℕ} (hw : w + j < RING_M) : center 10 w j = w + j := by
  rw [center_10_eq, Nat.mod_eq_of_lt hw]

theorem quad_ready_of_extra {S : Set Route} {w k : ℕ} (hw : w + 3 < RING_M)
    (h0 : recover S k 10 w) (h1 : recover S k 10 (w + 1))
    (h2 : recover S k 10 (w + 2)) (h3 : recover S k 10 (w + 3)) :
    ready S k 10 w 0 [true, true, true, true] := by
  simp only [ready, true_implies, center_10_lt_ringM (by omega : w + 0 < RING_M),
    center_10_lt_ringM (by omega : w + 1 < RING_M),
    center_10_lt_ringM (by omega : w + 2 < RING_M),
    center_10_lt_ringM (by omega : w + 3 < RING_M), add_zero]
  exact ⟨h0, h1, h2, h3, trivial⟩

/-- Fifth-order falling-factorial discount factor (`0` for `q ≤ 4`). -/
def discount5 (q : ℕ) : ℚ :=
  ((q - 1 : ℕ) : ℚ) * ((q - 2 : ℕ) : ℚ) * ((q - 3 : ℕ) : ℚ) * ((q - 4 : ℕ) : ℚ) / ((q : ℚ) ^ 4)

theorem disc5_nn (q : ℕ) : 0 ≤ discount5 q := by unfold discount5; positivity

theorem discount5_eq_zero_of_le4 {q : ℕ} (hq : q ≤ 4) : discount5 q = 0 := by
  have hcase : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl <;> norm_num [discount5]

theorem desc5 {q n : ℕ} (hq : 0 < q) (hn : 5 ≤ n) :
    (q.descFactorial n : ℚ) ≤ discount5 q * (q : ℚ) ^ n := by
  apply desc_count hn
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.sub_zero, mul_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, discount5]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  exact le_of_eq (by field_simp [hq0])

theorem quad_ordinary_price {q n t : ℕ} (hq : 0 < q) (hn : 5 ≤ n) :
    (q.descFactorial n : ℚ) * marginal t ^ n ≤ discount5 q * ((q : ℚ) * marginal t) ^ n := by
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (desc5 hq hn) (pow_nonneg (marginal_nn t) _)

/-- Exact `O((q * marginal t)^5)` regular-law price for an adjacent quad `[true, true, true, true]`
(identically `0` for `q ≤ 4`). -/
def regularQuadPrice (q t : ℕ) : ℚ :=
  let z := (q : ℚ) * marginal t
  discount5 q * (z ^ 2 * (1 + 7 / 2 * z) * (z + z ^ 2) ^ 3)

theorem regularQuadPrice_nn (q t : ℕ) : 0 ≤ regularQuadPrice q t := by
  have := marginal_nn t
  exact mul_nonneg (disc5_nn q) (by positivity)

theorem regularQuadPrice_eq_zero_of_le4 {q : ℕ} (hq : q ≤ 4) (t : ℕ) :
    regularQuadPrice q t = 0 := by
  simp [regularQuadPrice, discount5_eq_zero_of_le4 hq]

/-- Tenth-order tilted tail price for the 4 fixed layer-10 vertices where `recover 9 ∧ ¬ recover 8`
(identically `0` for `q ≤ 9`). -/
def desc10TailPrice (q : ℕ) : ℚ :=
  ((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) *
    (((q : ℚ) / 2048) / (9 / 40)) ^ 10 * (107 / 500)

theorem desc10TailPrice_nonneg (q : ℕ) : 0 ≤ desc10TailPrice q := by
  unfold desc10TailPrice; positivity

theorem desc10TailPrice_eq_zero_of_lt10 {q : ℕ} (hq : q < 10) : desc10TailPrice q = 0 := by
  have h0 : q.descFactorial 10 = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hq
  unfold desc10TailPrice
  rw [h0]
  simp

theorem desc10_long_price {q n t : ℕ} (hq : 0 < q) (hQ : q ≤ 80) (ht : t ≤ 39) (hn : 10 ≤ n) :
    (q.descFactorial n : ℚ) * marginal t ^ n ≤
      (((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) *
        (((q : ℚ) / 2048) / tilted.z) ^ 10) * tilted.z ^ n := by
  have hz : (0 : ℚ) < tilted.z := by change 0 < (9 / 40 : ℚ); norm_num
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdesc : (q.descFactorial n : ℚ) ≤ ((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) * (q : ℚ) ^ n := by
    apply desc_count hn
    rw [div_mul_cancel₀ _ (pow_ne_zero 10 hq0)]
  have hm : marginal t ≤ 1 / 2048 := by
    rw [← marginal_zero]; exact marginal_step_rat (Nat.zero_le t) ht
  let r : ℚ := ((q : ℚ) / 2048) / tilted.z
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one hz]
    have hq80 : (q : ℚ) ≤ 80 := by exact_mod_cast hQ
    change (q : ℚ) / 2048 ≤ 9 / 40; linarith
  have heq : (q : ℚ) * (1 / 2048 : ℚ) = r * tilted.z := by
    dsimp only [r]; rw [div_mul_cancel₀ _ hz.ne']; ring
  calc (q.descFactorial n : ℚ) * marginal t ^ n
      ≤ (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (marginal_nn t) hm n) (Nat.cast_nonneg _)
    _ ≤ (((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) * (q : ℚ) ^ n) * (1 / 2048 : ℚ) ^ n :=
        mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = ((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) * ((q : ℚ) * (1 / 2048 : ℚ)) ^ n := by
        rw [mul_pow, mul_assoc]
    _ = ((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) * (r ^ n * tilted.z ^ n) := by rw [heq, mul_pow]
    _ ≤ ((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) * (r ^ 10 * tilted.z ^ n) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr_nn hr_le hn) (pow_nonneg tilted.hz _)) (by positivity)
    _ = (((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) * r ^ 10) * tilted.z ^ n := by ring

open Classical in
/-- Single-vertex `recover 9 ∧ ¬ recover 8` bound (`c.length ≥ 10`, bounded by `desc10TailPrice q`). -/
theorem avgPaths_deep9_single_le {q t v : ℕ} (p : Pos) (hq : 0 < q) (hQ : q ≤ 80)
    (ht : t + 9 ≤ 39) (hv : v < RING_M) :
    avgPaths q (fun ps =>
        if recover (pathSet p ps) 9 (10 + t) v ∧ ¬ recover (pathSet p ps) 8 (10 + t) v
        then (1 : ℚ) else 0) ≤
      desc10TailPrice q := by
  let b : ℚ := ((q.descFactorial 10 : ℚ) / ((q : ℚ) ^ 10)) * (((q : ℚ) / 2048) / tilted.z) ^ 10
  have hb_nn : 0 ≤ b := by have := tilted.hz; dsimp only [b]; positivity
  have h1 : ∀ ps : Fin q → PathID,
      (if recover (pathSet p ps) 9 (10 + t) v ∧ ¬ recover (pathSet p ps) 8 (10 + t) v then (1 : ℚ) else 0) ≤
      if (∃ c ∈ trees 9 0 [true], 10 ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c)
      then 1 else 0 := by
    intro ps
    by_cases h : recover (pathSet p ps) 9 (10 + t) v ∧ ¬ recover (pathSet p ps) 8 (10 + t) v
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 9 (10 + t) v 0 [true] ((single_ready hv 9).mpr h.1)
      rw [if_pos h, if_pos ⟨c, hc, hlen (by decide) fun h8 => h.2 ((single_ready hv 8).mp h8), hocc⟩]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hm : ([true] : Row).length * 2 ^ (9 - 1) ≤ 512 := by decide
  have htree := avgPaths_tree_weighted_le (xs := [true]) (k := 9) (t := t) (v := v) (m := 10) p
    ht (by decide) hm tilted b 1 hb_nn zero_le_one
    (fun n hn => desc10_long_price hq hQ (by omega) hn)
    (fun _ => (1 : ℚ)) (fun _ => zero_le_one)
    (fun c _ _ => ⟨fun _ => (1 : ℚ), fun _ => zero_le_one, by
      unfold avgPaths
      have hsum : (∑ _ : Fin (q - c.length) → PathID, (1 : ℚ)) = (2 ^ 50 : ℚ) ^ (q - c.length) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsum, div_self (by positivity)], fun _ _ _ => le_rfl⟩)
  have hwt : b * weight tilted false [true] * 1 = desc10TailPrice q := by
    simp [b, weight, unitCost, tilted, desc10TailPrice]
  rw [hwt] at htree
  exact (avgPaths_mono q h1).trans htree

open Classical in
/-- **Prefix `l = 1..8` Quad Bound (`avgPaths_prefix_le8_quad_le`)**:
For any `l ≤ 8`, `i < width l`, `extra S l i ∧ ¬ hasDeep` has probability
`≤ regularQuadPrice q 0 + 4 * desc10TailPrice q` (identically `0` for `q ≤ 4`!). -/
theorem avgPaths_prefix_le8_quad_le {q l i : ℕ} (p : Pos) (hq : 0 < q) (hQ : q ≤ 80)
    (hl : l ≤ 8) (hi : i < width l) :
    avgPaths q (fun ps =>
        if extra (pathSet p ps) l i ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) ≤
      regularQuadPrice q 0 + 4 * desc10TailPrice q := by
  let w : ℕ := 2 ^ (10 - l) * i
  have hw3 : w + 3 < RING_M := by
    have hwl : width l = 2 ^ (l + 1) := by simp [width, show l ≤ 10 by omega]
    rw [hwl] at hi
    have hmul : 2 ^ (10 - l) * (i + 1) ≤ 2048 := by
      calc 2 ^ (10 - l) * (i + 1) ≤ 2 ^ (10 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_left _ hi
        _ = 2 ^ ((10 - l) + (l + 1)) := (pow_add 2 _ _).symm
        _ = 2048 := by rw [show (10 - l) + (l + 1) = 11 by omega]; decide
    have hpow4 : 4 ≤ 2 ^ (10 - l) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (10 - l) := Nat.pow_le_pow_right (by decide) (by omega)
    have hM : RING_M = 2203 := rfl
    dsimp only [w]
    nlinarith
  -- Pointwise split: either all 4 vertices recover at depth 8 (quad!) or one of the 4 needs depth 9!
  have hpt : ∀ ps : Fin q → PathID,
      (if extra (pathSet p ps) l i ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) ≤
      (if ready (pathSet p ps) 8 10 w 0 [true, true, true, true] then (1 : ℚ) else 0) +
      ∑ j : Fin 4,
        if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
        then (1 : ℚ) else 0 := by
    intro ps
    by_cases h : extra (pathSet p ps) l i ∧ ¬ hasDeep p ps
    · rw [if_pos h]
      have hquad := prefix_extra_quad hl h.1
      have hrec9 : ∀ j : Fin 4, recover (pathSet p ps) 9 10 (w + j.val) := by
        intro j
        have hej : extra (pathSet p ps) 10 (w + j.val) := hquad j.val j.isLt
        rcases deep_or_short (t := 0) (by decide) hej with hr | ⟨u, _, y, hdy⟩
        · simpa only [Nat.sub_zero, min_eq_right (by decide : 9 ≤ 39)] using hr
        · exact (h.2 ⟨u, y, hdy⟩).elim
      by_cases hall8 : ∀ j : Fin 4, recover (pathSet p ps) 8 10 (w + j.val)
      · have hq8 := quad_ready_of_extra hw3
          (by simpa only [Fin.val_zero, add_zero] using hall8 0) (hall8 1) (hall8 2) (hall8 3)
        rw [if_pos hq8]
        have hnn : 0 ≤ ∑ j : Fin 4,
            if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
            then (1 : ℚ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
      · push Not at hall8
        obtain ⟨j0, hj0⟩ := hall8
        have hsum_ge : (1 : ℚ) ≤ ∑ j : Fin 4,
            if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
            then (1 : ℚ) else 0 := by
          calc (1 : ℚ)
              = if recover (pathSet p ps) 9 10 (w + j0.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j0.val)
                then 1 else 0 := (if_pos ⟨hrec9 j0, hj0⟩).symm
            _ ≤ ∑ j : Fin 4,
                  if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
                  then (1 : ℚ) else 0 :=
                Finset.single_le_sum (f := fun j : Fin 4 =>
                  if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
                  then (1 : ℚ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
        have hq_nn : 0 ≤ (if ready (pathSet p ps) 8 10 w 0 [true, true, true, true] then (1 : ℚ) else 0) := by
          split_ifs <;> norm_num
        linarith
    · rw [if_neg h]
      have h1 : 0 ≤ (if ready (pathSet p ps) 8 10 w 0 [true, true, true, true] then (1 : ℚ) else 0) := by
        split_ifs <;> norm_num
      have h2 : 0 ≤ ∑ j : Fin 4,
          if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
          then (1 : ℚ) else 0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
  have hquad_le :
      avgPaths q (fun ps => if ready (pathSet p ps) 8 10 w 0 [true, true, true, true] then (1 : ℚ) else 0) ≤
      regularQuadPrice q 0 := by
    let wLaw := regular ((q : ℚ) * marginal 0) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn 0))
      (load_le hQ (by decide))
    have h1 : ∀ ps : Fin q → PathID,
        (if ready (pathSet p ps) 8 10 w 0 [true, true, true, true] then (1 : ℚ) else 0) ≤
        if (∃ c ∈ trees 8 0 [true, true, true, true], 5 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
        then 1 else 0 := by
      intro ps
      by_cases hr : ready (pathSet p ps) 8 10 w 0 [true, true, true, true]
      · obtain ⟨c, hc, hocc, hlen, _⟩ := actual_tree _ 8 10 w 0 [true, true, true, true] hr
        rw [if_pos hr, if_pos ⟨c, hc, hlen (by decide), hocc⟩]
      · rw [if_neg hr]; split_ifs <;> norm_num
    have hm : ([true, true, true, true] : Row).length * 2 ^ (8 - 1) ≤ 512 := by decide
    have htree := avgPaths_tree_weighted_le (xs := [true, true, true, true]) (k := 8) (t := 0) (v := w) (m := 5) p
      (by decide) (by decide) hm wLaw (discount5 q) 1 (disc5_nn q) zero_le_one
      (fun n hn => quad_ordinary_price hq hn) (fun _ => (1 : ℚ)) (fun _ => zero_le_one)
      (fun c _ _ => ⟨fun _ => (1 : ℚ), fun _ => zero_le_one, by
        unfold avgPaths
        have hsum : (∑ _ : Fin (q - c.length) → PathID, (1 : ℚ)) = (2 ^ 50 : ℚ) ^ (q - c.length) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [hsum, div_self (by positivity)], fun _ _ _ => le_rfl⟩)
    have hwt : discount5 q * weight wLaw false [true, true, true, true] * 1 = regularQuadPrice q 0 := by
      simp only [weight, unitCost, wLaw, regular, regularQuadPrice, mul_one, ↓reduceIte,
        Bool.false_eq_true]; ring
    rw [hwt] at htree
    exact (avgPaths_mono q h1).trans htree
  have hd9_le :
      (∑ j : Fin 4, avgPaths q (fun ps =>
        if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
        then (1 : ℚ) else 0)) ≤ 4 * desc10TailPrice q := by
    calc (∑ j : Fin 4, avgPaths q (fun ps =>
            if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
            then (1 : ℚ) else 0))
        ≤ ∑ _j : Fin 4, desc10TailPrice q :=
          Finset.sum_le_sum fun j _ => avgPaths_deep9_single_le (t := 0) p hq hQ (by decide)
            (by have := j.isLt; omega)
      _ = 4 * desc10TailPrice q := by simp
  calc avgPaths q (fun ps => if extra (pathSet p ps) l i ∧ ¬ hasDeep p ps then (1 : ℚ) else 0)
      ≤ avgPaths q (fun ps =>
          (if ready (pathSet p ps) 8 10 w 0 [true, true, true, true] then (1 : ℚ) else 0) +
          ∑ j : Fin 4,
            if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
            then (1 : ℚ) else 0) := avgPaths_mono q hpt
    _ = avgPaths q (fun ps => if ready (pathSet p ps) 8 10 w 0 [true, true, true, true] then (1 : ℚ) else 0) +
        ∑ j : Fin 4, avgPaths q (fun ps =>
          if recover (pathSet p ps) 9 10 (w + j.val) ∧ ¬ recover (pathSet p ps) 8 10 (w + j.val)
          then (1 : ℚ) else 0) := by
        rw [avgPaths_add, avgPaths_sum]
    _ ≤ regularQuadPrice q 0 + 4 * desc10TailPrice q := add_le_add hquad_le hd9_le

/-! #### 4c. Exact Layer-10 (and general Layer `10 + t`) Cascade Bound (`regularCascadePrice`) -/

private theorem nil_mem_trees_of_not_true : ∀ (k d : ℕ) (xs : Row),
    true ∉ xs → ([] : Cert) ∈ trees k d xs
  | 0, _, xs, hx => by simp [trees, hx]
  | k + 1, d, xs, hx => by
      have hscan : ∀ (i : ℕ) (ys : Row), true ∉ ys →
          ∃ s ∈ scan i false ys, s.hits = [] ∧ true ∉ s.next := by
        intro i ys
        induction ys generalizing i with
        | nil => intro _; exact ⟨⟨[], []⟩, by simp [scan], rfl, by simp⟩
        | cons y ys ih =>
          intro hys
          cases y
          · obtain ⟨t, ht, hhits, hnext⟩ := ih (i + 1) (by simpa using hys)
            refine ⟨extend i false false false t, ?_, by simp [extend, mark, hhits], by simp [extend, hnext]⟩
            rw [scan, List.mem_flatMap]
            refine ⟨false, ?_, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
            cases first ys <;> simp [opts]
          · exact (hys List.mem_cons_self).elim
      obtain ⟨t, ht, hhits, hnext⟩ := hscan 0 xs hx
      have hs_mem : start 0 false t ∈ row xs := by
        rw [row, List.mem_flatMap]
        refine ⟨false, ?_, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
        cases first xs <;> simp [opts]
      have hnil := nil_mem_trees_of_not_true k (d + 1) (start 0 false t).next (by simpa [start] using hnext)
      rw [trees, List.mem_flatMap]
      refine ⟨start 0 false t, hs_mem, List.mem_map.mpr ⟨[], hnil, ?_⟩⟩
      simp [attach, start, mark, hhits]

private theorem row_true_eq :
    row [true] = [⟨[], [true, true]⟩, ⟨[1], [true, false]⟩,
      ⟨[0], [false, true]⟩, ⟨[0, 1], [false, false]⟩] := rfl

/-- For every `k ≥ 1`, the 2-donor direct certificate `[(0, 0), (0, 1)]` lies in `trees k 0 [true]`. -/
theorem direct_cert_mem_trees {k : ℕ} (hk : 1 ≤ k) :
    ([(0, 0), (0, 1)] : Cert) ∈ trees k 0 [true] := by
  cases k with
  | zero => omega
  | succ k =>
    have hs_mem : (⟨[0, 1], [false, false]⟩ : Step) ∈ row [true] := by
      rw [row_true_eq]; simp
    have hnil : ([] : Cert) ∈ trees k 1 [false, false] :=
      nil_mem_trees_of_not_true k 1 [false, false] (by decide)
    rw [trees, List.mem_flatMap]
    exact ⟨⟨[0, 1], [false, false]⟩, hs_mem, List.mem_map.mpr ⟨[], hnil, by simp [attach]⟩⟩

/-- Every certificate in `trees k d xs` with `0 < active xs` has length `≥ active xs + 1`. -/
theorem trees_length_ge_active : ∀ (k d : ℕ) (xs : Row) (c : Cert),
    c ∈ trees k d xs → 0 < active xs → active xs + 1 ≤ c.length
  | 0, _, xs, c, hc, hact => by
      rw [trees] at hc
      have hmem : true ∈ xs := by
        by_contra h
        have h0 := (active_empty xs).mpr h
        omega
      simp [hmem] at hc
  | k + 1, d, xs, c, hc, hact => by
      rw [trees, List.mem_flatMap] at hc
      obtain ⟨s, hs, hc'⟩ := hc
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hc'
      have hdem := row_demand xs s hs hact
      rw [attach, List.length_append, List.length_map]
      by_cases ha : 0 < active s.next
      · have ih := trees_length_ge_active k (d + 1) s.next tail htail ha
        omega
      · omega

/-- Any certificate `c ∈ trees k 0 [true]` (`k ≥ 1`) witnessing `occurs S l v c` when
`¬ bothDirect S l v` MUST have `c.length ≥ 3`! -/
theorem cascade_cert_len_ge3 {S : Set Route} {k l v : ℕ} (hk : 1 ≤ k) (hv : v < RING_M)
    {c : Cert} (hc : c ∈ trees k 0 [true])
    (hocc : occurs S l v c) (hnbd : ¬ bothDirect S l v) :
    3 ≤ c.length := by
  cases k with
  | zero => omega
  | succ k =>
    rw [trees, List.mem_flatMap] at hc
    obtain ⟨s, hs, hc'⟩ := hc
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hc'
    rw [row_true_eq] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have ht := trees_length_ge_active k 1 [true, true] tail htail (by decide)
      simp only [active, Bool.toNat_true] at ht
      simp only [attach, List.length_append, List.length_map, List.length_nil, zero_add]
      omega
    · have ht := trees_length_ge_active k 1 [true, false] tail htail (by decide)
      simp only [active, Bool.toNat_true, Bool.toNat_false] at ht
      simp only [attach, List.length_append, List.length_map, List.length_singleton]
      omega
    · have ht := trees_length_ge_active k 1 [false, true] tail htail (by decide)
      simp only [active, Bool.toNat_true, Bool.toNat_false] at ht
      simp only [attach, List.length_append, List.length_map, List.length_singleton]
      omega
    · exfalso
      apply hnbd
      have h0 : onPath S l (slot l v 0) :=
        hocc (0, 0) (by simp [attach])
      have h1 : onPath S l (slot l v 1) :=
        hocc (0, 1) (by simp [attach])
      have hs0 : slot l v 0 = prev l v := by rw [slot, center_zero hv]
      have hs1 : slot l v 1 = jump l v := by rw [slot_succ, center_zero hv]
      rw [hs0] at h0; rw [hs1] at h1
      exact ⟨h0, h1⟩

private theorem series_sub_mem_ge {z : ℚ} (hz : 0 ≤ z) (P : Cert → Bool) :
    ∀ (cs : List Cert) (c0 : Cert), c0 ∈ cs → P c0 = false →
      z ^ c0.length + series z (cs.filter P) ≤ series z cs
  | [], _, hc0, _ => (List.not_mem_nil hc0).elim
  | c :: cs, c0, hc0, hPc0 => by
      rcases List.mem_cons.mp hc0 with rfl | hmem
      · simp only [List.filter_cons, hPc0, Bool.false_eq_true, ↓reduceIte, series, List.map_cons,
          List.sum_cons]
        have hsub : ∀ l : List Cert, series z (l.filter P) ≤ series z l := by
          intro l
          induction l with
          | nil => simp [series]
          | cons a l ihl =>
            cases ha : P a
            · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, series, List.map_cons,
                List.sum_cons] at ihl ⊢
              linarith [pow_nonneg hz a.length]
            · simp only [List.filter_cons, ha, ↓reduceIte, series, List.map_cons, List.sum_cons] at ihl ⊢
              linarith
        exact add_le_add le_rfl (hsub cs)
      · have ih := series_sub_mem_ge hz P cs c0 hmem hPc0
        cases hPc : P c
        · simp only [List.filter_cons, hPc, Bool.false_eq_true, ↓reduceIte, series, List.map_cons,
            List.sum_cons] at ih ⊢
          linarith [pow_nonneg hz c.length]
        · simp only [List.filter_cons, hPc, ↓reduceIte, series, List.map_cons, List.sum_cons] at ih ⊢
          linarith

/-- Exact `series` bound after removing the 2-donor direct certificate `[(0, 0), (0, 1)]`:
`series w.z ((trees k 0 [true]).filter (3 ≤ ·.length)) ≤ w.c - w.z^2`. -/
theorem series_filter_ge3_le (w : Law) {k : ℕ} (hk : 1 ≤ k) :
    series w.z ((trees k 0 [true]).filter (fun c => decide (3 ≤ c.length))) ≤ w.c - w.z ^ 2 := by
  have hmem := direct_cert_mem_trees hk
  have hsub := series_sub_mem_ge w.hz (fun c => decide (3 ≤ c.length)) (trees k 0 [true])
    [(0, 0), (0, 1)] hmem (by decide)
  have htot := trees_le w k 0 [true]
  have hwt : weight w false [true] = w.c := by simp [weight, unitCost]
  rw [hwt] at htot
  simp only [List.length_cons, List.length_nil] at hsub
  norm_num at hsub
  linarith

/-- Exact `O((q * marginal t)^3)` cascade price (subtracting `z^2` from `regular` series!):
`discount3 q * ((7 / 2) * ((q * marginal t)^3))` (`= 0` for `q ≤ 2`). -/
def regularCascadePrice (q t : ℕ) : ℚ :=
  discount3 q * ((7 / 2 : ℚ) * ((q : ℚ) * marginal t) ^ 3)

theorem regularCascadePrice_nn (q t : ℕ) : 0 ≤ regularCascadePrice q t := by
  have := marginal_nn t
  exact mul_nonneg (disc3_nn q) (by positivity)

open Classical in
/-- **General Cascade Weighted Bound (`avgPaths_cascade_weighted_le`)**:
Applies at ANY ring layer `10 + t` (`1 ≤ k ≤ 10`, `t + k ≤ 39`, `v < RING_M`), bounding
`recover k ∧ ¬ bothDirect` by `regularCascadePrice q t * M_rem`! -/
theorem avgPaths_cascade_weighted_le {q k t v : ℕ} (p : Pos)
    (hq : 0 < q) (hQ : q ≤ 80) (ht : t + k ≤ 39) (hv : v < RING_M) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (M_rem : ℚ) (hM : 0 ≤ M_rem)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (hrem : ∀ c ∈ trees k 0 [true], 3 ≤ c.length →
      ∃ Ψ : (Fin (q - c.length) → PathID) → ℚ,
        (∀ ys, 0 ≤ Ψ ys) ∧ avgPaths (q - c.length) Ψ ≤ M_rem ∧
        (∀ (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID),
          (∀ j, pays (10 + t) v (pathOf p (ps (f j))) (c.get j)) →
          Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val))) :
    avgPaths q (fun ps =>
        if recover (pathSet p ps) k (10 + t) v ∧ ¬ bothDirect (pathSet p ps) (10 + t) v
        then Φ ps else 0) ≤
      regularCascadePrice q t * M_rem := by
  let cs3 := (trees k 0 [true]).filter (fun c => decide (3 ≤ c.length))
  have h1 : ∀ ps : Fin q → PathID,
      (if recover (pathSet p ps) k (10 + t) v ∧ ¬ bothDirect (pathSet p ps) (10 + t) v
        then Φ ps else 0) ≤
      if (∃ c ∈ cs3, 3 ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c) then Φ ps else 0 := by
    intro ps
    by_cases h : recover (pathSet p ps) k (10 + t) v ∧ ¬ bothDirect (pathSet p ps) (10 + t) v
    · obtain ⟨c, hc, hocc, _, _⟩ := actual_tree _ k (10 + t) v 0 [true] ((single_ready hv k).mpr h.1)
      have hlen3 := cascade_cert_len_ge3 hk1 hv hc hocc h.2
      have hmem3 : c ∈ cs3 := List.mem_filter.mpr ⟨hc, decide_eq_true hlen3⟩
      rw [if_pos h, if_pos ⟨c, hmem3, hlen3, hocc⟩]
    · rw [if_neg h]; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
  let w := regular ((q : ℚ) * marginal t) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn _))
    (load_le hQ (by omega))
  have hm : ([true] : Row).length * 2 ^ (k - 1) ≤ 512 := by
    simp only [List.length_singleton, one_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - 1 ≤ 9)).trans_eq (by decide)
  have hlist := avgPaths_cert_list_custom_le (t := t) (v := v) (m := 3) p
    w (discount3 q) M_rem (disc3_nn q) hM Φ hΦ_nn cs3 fun c hc3 hlen3 => by
      have hc : c ∈ trees k 0 [true] := (List.mem_filter.mp hc3).1
      obtain ⟨Ψ, hΨ_nn, hΨ_le, hΨ_bd⟩ := hrem c hc hlen3
      have hocc := avgPaths_occurs_weighted_le p ht hk10 hm hc Φ hΦ_nn Ψ hΨ_nn hΨ_bd
      have hstep1 : (q.descFactorial c.length : ℚ) * marginal t ^ c.length * avgPaths (q - c.length) Ψ ≤
          (discount3 q * w.z ^ c.length) * avgPaths (q - c.length) Ψ :=
        mul_le_mul_of_nonneg_right (pair_ordinary_price hq hlen3) (avgPaths_nonneg _ hΨ_nn)
      have hstep2 : (discount3 q * w.z ^ c.length) * avgPaths (q - c.length) Ψ ≤
          (discount3 q * w.z ^ c.length) * M_rem :=
        mul_le_mul_of_nonneg_left hΨ_le (mul_nonneg (disc3_nn q) (pow_nonneg w.hz _))
      exact hocc.trans (hstep1.trans hstep2)
  refine (avgPaths_mono q h1).trans (hlist.trans ?_)
  have hser := series_filter_ge3_le w hk1
  have hdiff : w.c - w.z ^ 2 = (7 / 2 : ℚ) * ((q : ℚ) * marginal t) ^ 3 := by
    dsimp only [w, regular]; ring
  rw [hdiff] at hser
  have hwt : discount3 q * series w.z cs3 ≤ regularCascadePrice q t :=
    mul_le_mul_of_nonneg_left hser (disc3_nn q)
  exact mul_le_mul_of_nonneg_right hwt hM

open Classical in
/-- Exact layer-10 cascade bound for `(10, r.sibling 9)`:
`extra S 10 v ∧ ¬ bothDirect S 10 v ∧ ¬ hasDeep` has probability `≤ regularCascadePrice q 0`. -/
theorem avgPaths_layer10_cascade_le {q : ℕ} (p : Pos) (pid : PathID) (hq : 0 < q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
        if extra (pathSet p ps) 10 ((pathOf p pid).sibling 9) ∧
           ¬ bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9) ∧
           ¬ hasDeep p ps
        then (1 : ℚ) else 0) ≤
      regularCascadePrice q 0 := by
  let v := (pathOf p pid).sibling 9
  have hv : v < RING_M := by
    have := (pathOf p pid).sibling_lt 9
    have hw : width (9 + 1) = 2048 := by decide
    have : 2048 < RING_M := by decide
    omega
  have h1 : ∀ ps : Fin q → PathID,
      (if extra (pathSet p ps) 10 v ∧ ¬ bothDirect (pathSet p ps) 10 v ∧ ¬ hasDeep p ps
        then (1 : ℚ) else 0) ≤
      if recover (pathSet p ps) 9 10 v ∧ ¬ bothDirect (pathSet p ps) 10 v then 1 else 0 := by
    intro ps
    by_cases h : extra (pathSet p ps) 10 v ∧ ¬ bothDirect (pathSet p ps) 10 v ∧ ¬ hasDeep p ps
    · rcases deep_or_short (t := 0) (by decide) h.1 with hr | ⟨u, _, y, hdy⟩
      · have hr9 : recover (pathSet p ps) 9 10 v := by
          simpa only [Nat.sub_zero, min_eq_right (by decide : 9 ≤ 39)] using hr
        rw [if_pos h, if_pos ⟨hr9, h.2.1⟩]
      · exact (h.2.2 ⟨u, y, hdy⟩).elim
    · rw [if_neg h]; split_ifs <;> norm_num
  have hcas := avgPaths_cascade_weighted_le (k := 9) (t := 0) (v := v) p hq hQ
    (by decide) hv (by decide) (by decide) 1 zero_le_one (fun _ => (1 : ℚ)) (fun _ => zero_le_one)
    (fun c _ _ => ⟨fun _ => (1 : ℚ), fun _ => zero_le_one, by
      unfold avgPaths
      have hsum : (∑ _ : Fin (q - c.length) → PathID, (1 : ℚ)) = (2 ^ 50 : ℚ) ^ (q - c.length) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsum, div_self (by positivity)], fun _ _ _ => le_rfl⟩)
  rw [mul_one] at hcas
  exact (avgPaths_mono q h1).trans hcas

/-! #### 4d. Master `pid`-Independent `hasPrefixComb` Bound -/

/-- Exact `pid`-independent upper bound on `hasPrefixComb ∧ ¬ hasRingComb` weighted by `∏ b, blockPayoff`. -/
def prefixCombBound (q : ℕ) : ℚ :=
  ((q * (q - 1) : ℕ) : ℚ) * (1 / 2048 : ℚ) ^ 2 * seamLayer10BothDirectExact q +
  regularCascadePrice q 0 +
  regularPairPrice q 0 +
  8 * (regularQuadPrice q 0 + 4 * desc10TailPrice q) +
  66090 * desc11TailPrice q

open Classical in
/-- Clean 3-way split of `∏ b, blockPayoff`:
`direct + (hasPrefixComb ∧ ¬ hasRingComb) + hasRingComb`. -/
theorem avgPaths_blockPayoff_split_prefix_ring {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps => ∏ b : Fin 10, blockPayoff p pid ps b) ≤
      avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) +
      avgPaths q (fun ps =>
        if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      avgPaths q (fun ps =>
        if hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
  rw [← avgPaths_add, ← avgPaths_add]
  refine avgPaths_mono q fun ps => ?_
  have hd_nn : 0 ≤ ∏ b : Fin 10, blockPayoffDirect p pid ps b := prod_blockPayoffDirect_nonneg p pid ps
  by_cases hr : hasRingComb p pid ps
  · have hnot : ¬ (hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps) := fun h => h.2 hr
    rw [if_neg hnot, if_pos hr, add_zero]
    linarith
  · by_cases hp : hasPrefixComb p pid ps
    · rw [if_pos ⟨hp, hr⟩, if_neg hr, add_zero]
      linarith
    · have hnot : ¬ (hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps) := fun h => hp h.1
      rw [if_neg hnot, if_neg hr, add_zero, add_zero]
      rw [prod_blockPayoff_eq_direct_of_not_comb p pid ps hp hr]

open Classical in
/-- **Master `pid`-Independent `hasPrefixComb` Theorem (`avgPaths_hasPrefixComb_noRing_le`)**:
For all `0 < q ≤ 80`, completely bounds `hasPrefixComb ∧ ¬ hasRingComb` weighted by
`∏ b, blockPayoff p pid ps b` by `prefixCombBound q`. -/
theorem avgPaths_hasPrefixComb_noRing_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
        if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      prefixCombBound q := by
  let r := pathOf p pid
  -- Pointwise decomposition of `hasPrefixComb ∧ ¬ hasRingComb`:
  -- (1) if `∀ i < 9, ¬ extra (i+1)` and `bothDirect 10 (r.sibling 9)`: `∏ b, blockPayoff = ∏ b, blockPayoffDirectWithBit1_4`!
  -- (2) `extra 10 ∧ ¬ bothDirect 10 ∧ ¬ hasDeep` (payoff ≤ 1)
  -- (3) `extra 9 ∧ ¬ hasDeep` (payoff ≤ 1)
  -- (4) `∃ i : Fin 8, extra (i+1) ∧ ¬ hasDeep` (payoff ≤ 1)
  -- (5) `hasDeep` (payoff ≤ 1)
  have hpt : ∀ ps : Fin q → PathID,
      (if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      (if bothDirect (pathSet p ps) 10 (r.sibling 9)
        then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) +
      (if extra (pathSet p ps) 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
          ¬ hasDeep p ps then (1 : ℚ) else 0) +
      (if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) +
      (∑ i : Fin 8, if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps
        then (1 : ℚ) else 0) +
      (if hasDeep p ps then (1 : ℚ) else 0) := by
    intro ps
    have hnn1 : 0 ≤ (if bothDirect (pathSet p ps) 10 (r.sibling 9)
        then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) := by
      split_ifs
      · refine Finset.prod_nonneg fun b _ => ?_
        rw [blockPayoffDirectWithBit1_4_eq]; split_ifs
        · exact blockCovExactBit4_nonneg _
        · exact blockCovExact_nonneg _
      · exact le_rfl
    have hnn2 : 0 ≤ (if extra (pathSet p ps) 10 (r.sibling 9) ∧
        ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) := by
      split_ifs <;> norm_num
    have hnn3 : 0 ≤ (if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) := by
      split_ifs <;> norm_num
    have hnn4 : 0 ≤ ∑ i : Fin 8,
        if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn5 : 0 ≤ (if hasDeep p ps then (1 : ℚ) else 0) := by split_ifs <;> norm_num
    have hpay_le1 : ∏ b : Fin 10, blockPayoff p pid ps b ≤ 1 := prod_blockPayoff_le_one p pid ps
    by_cases hpr : hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps
    · rw [if_pos hpr]
      by_cases hdeep : hasDeep p ps
      · rw [if_pos hdeep]; linarith
      · by_cases hlt8 : ∃ i : Fin 8, extra (pathSet p ps) (i.val + 1) (r.sibling i.val)
        · obtain ⟨i0, hi0⟩ := hlt8
          have h4ge : (1 : ℚ) ≤ ∑ i : Fin 8,
              if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps
              then (1 : ℚ) else 0 := by
            calc (1 : ℚ)
                = if extra (pathSet p ps) (i0.val + 1) (r.sibling i0.val) ∧ ¬ hasDeep p ps
                  then 1 else 0 := (if_pos ⟨hi0, hdeep⟩).symm
              _ ≤ ∑ i : Fin 8,
                    if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps
                    then (1 : ℚ) else 0 :=
                  Finset.single_le_sum (f := fun i : Fin 8 =>
                    if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps
                    then (1 : ℚ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i0)
          linarith
        · by_cases he9 : extra (pathSet p ps) 9 (r.sibling 8)
          · have h3eq : (if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) = 1 :=
              if_pos ⟨he9, hdeep⟩
            linarith
          · have he10 : extra (pathSet p ps) 10 (r.sibling 9) := by
              obtain ⟨i, hi⟩ := hpr.1
              by_cases h8 : i.val < 8
              · exact (hlt8 ⟨⟨i.val, h8⟩, hi⟩).elim
              · by_cases h9 : i.val = 8
                · rw [h9] at hi; exact (he9 hi).elim
                · have h9' : i.val = 9 := by have := i.isLt; omega
                  simpa only [h9'] using hi
            by_cases hbd : bothDirect (pathSet p ps) 10 (r.sibling 9)
            · -- Exact equality `∏ b, blockPayoff = ∏ b, blockPayoffDirectWithBit1_4`!
              have hprod_eq : (∏ b : Fin 10, blockPayoff p pid ps b) =
                  ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b := by
                refine Finset.prod_congr rfl fun b _ => ?_
                have hmc_eq : mcOf p pid ps b = mcDirectWithBit1_4 p pid ps b := by
                  funext u
                  rw [mcOf_eq_mcDirect_or_combMaskAt]
                  unfold mcDirectWithBit1_4 combMaskAt
                  apply Bool.eq_iff_iff.mpr
                  simp only [Bool.or_eq_true, decide_eq_true_eq]
                  constructor
                  · rintro (hdir | ⟨hlt49, hex⟩)
                    · exact Or.inl hdir
                    · right
                      by_cases hidx8 : 5 * b.val + u.val < 8
                      · exact (hlt8 ⟨⟨5 * b.val + u.val, hidx8⟩, hex⟩).elim
                      · by_cases hidx9 : 5 * b.val + u.val = 8
                        · rw [hidx9] at hex; exact (he9 hex).elim
                        · by_cases hidx10 : 5 * b.val + u.val = 9
                          · have hu5 := u.isLt; omega
                          · by_cases hidx48 : 5 * b.val + u.val < 48
                            · exfalso; apply hpr.2
                              refine ⟨⟨5 * b.val + u.val - 10, by omega⟩, ?_⟩
                              simpa only [show 11 + (5 * b.val + u.val - 10) = 5 * b.val + u.val + 1 by omega,
                                show 10 + (5 * b.val + u.val - 10) = 5 * b.val + u.val by omega] using hex
                            · have h48 : 5 * b.val + u.val = 48 := by omega
                              rw [h48] at hex
                              exact (not_extra_49 (pathSet p ps) (r.sibling 48) hex).elim
                  · rintro (hdir | ⟨hb1, hu4⟩)
                    · exact Or.inl hdir
                    · right
                      rw [hb1, hu4]
                      exact ⟨by decide, he10⟩
                unfold blockPayoff blockPayoffDirectWithBit1_4
                rw [hmc_eq]
              rw [hprod_eq, if_pos hbd]
              linarith
            · have h2eq : (if extra (pathSet p ps) 10 (r.sibling 9) ∧
                  ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) = 1 :=
                if_pos ⟨he10, hbd, hdeep⟩
              linarith
    · rw [if_neg hpr]; linarith
  have h1 := avgPaths_layer10_bothDirect_le (q := q) p pid
  have h2 := avgPaths_layer10_cascade_le (q := q) p pid hq hQ
  have h3 := avgPaths_prefix_l9_le (q := q) (i := r.sibling 8) p hq hQ (r.sibling_lt 8)
  have h4 : (∑ i : Fin 8, avgPaths q (fun ps =>
        if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps
        then (1 : ℚ) else 0)) ≤
      8 * (regularQuadPrice q 0 + 4 * desc10TailPrice q) := by
    calc _ ≤ ∑ _i : Fin 8, (regularQuadPrice q 0 + 4 * desc10TailPrice q) :=
          Finset.sum_le_sum fun i _ =>
            avgPaths_prefix_le8_quad_le p hq hQ (by have := i.isLt; omega) (r.sibling_lt i.val)
      _ = 8 * (regularQuadPrice q 0 + 4 * desc10TailPrice q) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h5 := avgPaths_deep_prob_le (q := q) p hq hQ
  calc avgPaths q (fun ps => if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0)
      ≤ avgPaths q (fun ps =>
          (if bothDirect (pathSet p ps) 10 (r.sibling 9)
            then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) +
          (if extra (pathSet p ps) 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
              ¬ hasDeep p ps then (1 : ℚ) else 0) +
          (if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) +
          (∑ i : Fin 8, if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps
            then (1 : ℚ) else 0) +
          (if hasDeep p ps then (1 : ℚ) else 0)) := avgPaths_mono q hpt
    _ = avgPaths q (fun ps => if bothDirect (pathSet p ps) 10 (r.sibling 9)
            then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) +
        avgPaths q (fun ps => if extra (pathSet p ps) 10 (r.sibling 9) ∧
            ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) +
        avgPaths q (fun ps => if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps
            then (1 : ℚ) else 0) +
        (∑ i : Fin 8, avgPaths q (fun ps =>
            if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps
            then (1 : ℚ) else 0)) +
        avgPaths q (fun ps => if hasDeep p ps then (1 : ℚ) else 0) := by
        rw [avgPaths_add, avgPaths_add, avgPaths_add, avgPaths_add, avgPaths_sum]
    _ ≤ prefixCombBound q := by unfold prefixCombBound; linarith

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanPrefixComb
