import Track2RingSil

/-!
# Track2PairGap: Pre-Image Counting Theorem, 5-Vertex Mutual-Exclusivity Polytope & Abel Tail Summation

Proves the four core mathematical theorems powering the 100%-Lean-strict `Pre-Image + Sandwich +
gate_edges_ok` Event B & Event A engine (`MeanTable` AND `Water`):
1. **`halfPos_inj_on_range`**: For `k ≤ 9`, `a ↦ halfPos i k v₀ a` is injective on `[0, 2^k]`
   (all `≤ 513 < 2203` boundaries at level `k` are pairwise distinct mod `2203`).
2. **`preimg_halfPos_count_le`** (**Grand Unified Pre-Image Theorem**):
   For any `10 ≤ i + k`, `1 ≤ g`, `target < 2203`, and contiguous boundary interval `[a_lo, a_lo + wa)`:
   `|{(a, u) ∈ [a_lo, a_lo + wa) × [0, 2^g) : dest (i + k) g u (halfPos i k v₀ a) = target}| ≤ (wa * 2^g + 2202) / 2203`.
3. **`rev_arc_count_le`**: For `L₁ > L₂` (`g = L₁ - L₂`), the number of `u < 2^g` landing in any
   contiguous arc of length `wa ≤ 2203` mod `2203` is at most `(2^g / 2203) * wa + min wa (2^g % 2203)`.
4. **`vertexMaxCap_sound`** & **`abel_tail_sum_le`**: Exact 5-vertex affine bound over the convex
   polytope `{0 ≤ pI ≤ α, 0 ≤ pB ≤ β, pI + pB ≤ cap}` and exact Abel summation for monotone
   donor-count payoffs `G : ℕ → ℚ`.
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2PairGap

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingGeom
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Witness
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventB
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingSil
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Injectivity of `halfPos` on `[0, 2^k]` (`k ≤ 9`) -/

private theorem two_X_coprime (l : ℕ) : Nat.Coprime (2 * combRing.X l) RING_M := by
  have hp : Nat.Prime RING_M := by change Nat.Prime 2203; decide +kernel
  have h2 : Nat.Coprime 2 RING_M := by change Nat.Coprime 2 2203; decide
  have hX : Nat.Coprime (combRing.X l) RING_M :=
    (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero l)) (combRing.X_lt l))).symm
  exact h2.mul_left hX

private theorem exists_inv_two_X (l : ℕ) :
    ∃ inv < RING_M, ((2 * combRing.X l) * inv) % RING_M = 1 := by
  have hcop := two_X_coprime l
  have hgcd := Nat.gcd_eq_gcd_ab (2 * combRing.X l) RING_M
  rw [hcop.gcd_eq_one] at hgcd
  let inv : ℕ := ((Nat.gcdA (2 * combRing.X l) RING_M % (RING_M : ℤ) + RING_M) % RING_M).toNat
  have hMpos : (0 : ℤ) < RING_M := by decide
  have hinv_lt : inv < RING_M := by
    dsimp only [inv]
    have h1 := Int.emod_lt_of_pos (Nat.gcdA (2 * combRing.X l) RING_M % (RING_M : ℤ) + RING_M) hMpos
    omega
  refine ⟨inv, hinv_lt, ?_⟩
  have hinv_z : (inv : ℤ) ≡ Nat.gcdA (2 * combRing.X l) RING_M [ZMOD RING_M] := by
    have hnn : 0 ≤ (Nat.gcdA (2 * combRing.X l) RING_M % (RING_M : ℤ) + RING_M) % RING_M :=
      Int.emod_nonneg _ (by omega)
    dsimp only [inv]
    rw [Int.toNat_of_nonneg hnn]
    change _ % (RING_M : ℤ) = _ % (RING_M : ℤ)
    rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have hmul : (((2 * combRing.X l : ℕ) : ℤ) * (inv : ℤ)) % RING_M = 1 := by
    have h1 := Int.ModEq.mul_left ((2 * combRing.X l : ℕ) : ℤ) hinv_z
    have h2 : ((2 * combRing.X l : ℕ) : ℤ) * Nat.gcdA (2 * combRing.X l) RING_M ≡ 1 [ZMOD RING_M] := by
      change (((2 * combRing.X l : ℕ) : ℤ) * Nat.gcdA (2 * combRing.X l) RING_M) % RING_M = 1 % RING_M
      have hgcd' : (1 : ℤ) = ((2 * combRing.X l : ℕ) : ℤ) * Nat.gcdA (2 * combRing.X l) RING_M +
          (RING_M : ℤ) * Nat.gcdB (2 * combRing.X l) RING_M := by simpa using hgcd
      have h3 : ((2 * combRing.X l : ℕ) : ℤ) * Nat.gcdA (2 * combRing.X l) RING_M =
          1 - (RING_M : ℤ) * Nat.gcdB (2 * combRing.X l) RING_M := by linarith
      rw [h3]; simp [Int.sub_emod]
    have h3 : (((2 * combRing.X l : ℕ) : ℤ) * (inv : ℤ)) % RING_M = (1 : ℤ) % RING_M := h1.trans h2
    have h1m : (1 : ℤ) % (RING_M : ℤ) = 1 := by decide
    exact h3.trans h1m
  exact_mod_cast hmul

theorem halfPos_inj_on_range {i k v₀ a₁ a₂ : ℕ}
    (hk : k ≤ 9) (ha₁ : a₁ ≤ 2 ^ k) (ha₂ : a₂ ≤ 2 ^ k)
    (heq : halfPos i k v₀ a₁ = halfPos i k v₀ a₂) : a₁ = a₂ := by
  have hlt1 : a₁ < RING_M := by
    have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hk
    have : 2 ^ 9 = 512 := by decide
    have : RING_M = 2203 := rfl
    omega
  have hlt2 : a₂ < RING_M := by
    have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hk
    have : 2 ^ 9 = 512 := by decide
    have : RING_M = 2203 := rfl
    omega
  unfold halfPos at heq
  rw [combRing.addM_comm v₀, combRing.addM_comm v₀] at heq
  have hcancel := combRing.addM_right_cancel (combRing.mulM_lt _ _) (combRing.mulM_lt _ _) v₀ heq
  have hM : combRing.M = RING_M := rfl
  have hp : Nat.Prime RING_M := by change Nat.Prime 2203; decide +kernel
  have hcopX : RING_M.Coprime (combRing.X (i + k)) :=
    hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero _)) (combRing.X_lt _))
  have hmod1 : (2 * a₁ + RING_M - 1) % RING_M = (2 * a₂ + RING_M - 1) % RING_M := by
    have hmeq : Nat.ModEq RING_M ((2 * a₁ + RING_M - 1) * combRing.X (i + k))
        ((2 * a₂ + RING_M - 1) * combRing.X (i + k)) := by
      change ((2 * a₁ + RING_M - 1) * combRing.X (i + k)) % RING_M =
          ((2 * a₂ + RING_M - 1) * combRing.X (i + k)) % RING_M
      unfold GateC.PrimeRing3.mulM at hcancel
      rw [hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod ((2 * a₂ + RING_M - 1) % RING_M), Nat.mod_mod, ← Nat.mul_mod] at hcancel
      exact hcancel
    exact Nat.ModEq.cancel_right_of_coprime hcopX hmeq
  have hmod2 : (2 * a₁) % RING_M = (2 * a₂) % RING_M := by
    have h1 : (2 * a₁ + RING_M - 1 + 1) % RING_M = (2 * a₂ + RING_M - 1 + 1) % RING_M := by
      rw [Nat.add_mod, hmod1, ← Nat.add_mod]
    have hM1 : 1 ≤ RING_M := by decide
    rw [show 2 * a₁ + RING_M - 1 + 1 = 2 * a₁ + RING_M by omega,
        show 2 * a₂ + RING_M - 1 + 1 = 2 * a₂ + RING_M by omega,
        Nat.add_mod_right, Nat.add_mod_right] at h1
    exact h1
  have h2a1 : 2 * a₁ < RING_M := by
    have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hk
    have : 2 ^ 9 = 512 := by decide
    have : RING_M = 2203 := rfl
    omega
  have h2a2 : 2 * a₂ < RING_M := by
    have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hk
    have : 2 ^ 9 = 512 := by decide
    have : RING_M = 2203 := rfl
    omega
  rw [Nat.mod_eq_of_lt h2a1, Nat.mod_eq_of_lt h2a2] at hmod2
  omega

/-! ### 2. Grand Unified Mod-2203 Pre-Image Theorem (`preimg_halfPos_count_le`) -/

private theorem dest_halfPos_eq {i k g v₀ a u : ℕ} (hg : 1 ≤ g) :
    dest (i + k) g u (halfPos i k v₀ a) =
      combRing.addM
        (combRing.addM v₀ (combRing.mulM (RING_M - 1) (combRing.X (i + k))))
        (combRing.mulM (a * 2 ^ g + u) (combRing.mulM 2 (combRing.X (i + k + g)))) := by
  have hM : combRing.M = RING_M := rfl
  have hXeq : combRing.mulM (2 ^ g) (combRing.X (i + k + g)) = combRing.X (i + k) :=
    mul_two_pow_X (i + k) g
  have hX1 : combRing.mulM 2 (combRing.X (i + k + g)) = combRing.X (i + k + g - 1) := by
    have heq : i + k + g = (i + k + g - 1) + 1 := by omega
    rw [heq]
    have h := combRing.two_mul_X_succ (i + k + g - 1)
    simpa [GateC.PrimeRing3.mulM, hM] using h
  -- Rewrite LHS as `v₀ + (2*a + (RING_M - 1)) * X(i+k) + u * X(i+k+g-1)`
  unfold dest halfPos
  rw [combRing.addM_assoc, combRing.addM_assoc]
  congr 1
  -- Both sides are `addM` / `mulM` in `Z/RING_M`
  rw [hX1]
  have h2a : combRing.mulM ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + k)) =
      combRing.addM (combRing.mulM (RING_M - 1) (combRing.X (i + k)))
                    (combRing.mulM (a * 2 ^ g) (combRing.X (i + k + g - 1))) := by
    have hstep1 : combRing.mulM (2 * a) (combRing.X (i + k)) =
        combRing.mulM (a * 2 ^ g) (combRing.X (i + k + g - 1)) := by
      rw [← hX1, ← hXeq]
      unfold GateC.PrimeRing3.mulM
      rw [hM]
      have hL : (2 * a * ((2 ^ g * combRing.X (i + k + g)) % RING_M)) % RING_M =
          (2 * a * 2 ^ g * combRing.X (i + k + g)) % RING_M := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
      have hR : (a * 2 ^ g * ((2 * combRing.X (i + k + g)) % RING_M)) % RING_M =
          (a * 2 ^ g * 2 * combRing.X (i + k + g)) % RING_M := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ring
      rw [hL, hR, show 2 * a * 2 ^ g = a * 2 ^ g * 2 by ring]
    rw [← hstep1]
    unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
    rw [hM]
    have h1 : 2 * a + RING_M - 1 = (RING_M - 1) + 2 * a := by
      have : 1 ≤ RING_M := by decide
      omega
    rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]
  rw [h2a, combRing.addM_assoc]
  congr 1
  unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
  rw [hM]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]

/-- **Grand Unified Pre-Image Theorem**: For any `g ≥ 1`, `target < 2203`, and contiguous
    boundary interval `[a_lo, a_lo + wa)`, the exact number of pairs `(a, u) ∈ [a_lo, a_lo + wa) × [0, 2^g)`
    satisfying `dest (i + k) g u (halfPos i k v₀ a) = target` is at most `(wa * 2^g + 2202) / 2203`! -/
theorem preimg_halfPos_count_le (i k g v₀ a_lo wa target : ℕ)
    (hg : 1 ≤ g) (ht : target < RING_M) :
    (((Finset.Ico a_lo (a_lo + wa)) ×ˢ (Finset.range (2 ^ g))).filter
      (fun p => dest (i + k) g p.2 (halfPos i k v₀ p.1) = target)).card ≤
      (wa * 2 ^ g + RING_M - 1) / RING_M := by
  let base₀ := combRing.addM v₀ (combRing.mulM (RING_M - 1) (combRing.X (i + k)))
  have hbase_lt : base₀ < RING_M := combRing.addM_lt _ _
  obtain ⟨inv, hinv_lt, hinv⟩ := exists_inv_two_X (i + k + g)
  let t' := (((target + RING_M - base₀) % RING_M) * inv) % RING_M
  -- Map `(a, u)` injectively into `w = (a - a_lo) * 2^g + u ∈ Finset.range (wa * 2^g)`
  -- satisfying `(a_lo * 2^g + w) % RING_M = t'`!
  let S_lhs := ((Finset.Ico a_lo (a_lo + wa)) ×ˢ (Finset.range (2 ^ g))).filter
      (fun p => dest (i + k) g p.2 (halfPos i k v₀ p.1) = target)
  let S_rhs := (Finset.range (wa * 2 ^ g)).filter (fun w => (a_lo * 2 ^ g + w) % RING_M = t')
  have hcard : S_lhs.card ≤ S_rhs.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 - a_lo) * 2 ^ g + p.2) ?_ ?_
    · intro p hp
      simp only [S_lhs, S_rhs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_range] at hp ⊢
      obtain ⟨⟨⟨ha1, ha2⟩, hu⟩, hdest⟩ := hp
      constructor
      · have h1 : p.1 - a_lo + 1 ≤ wa := by omega
        have h2 : (p.1 - a_lo) * 2 ^ g + p.2 < (p.1 - a_lo + 1) * 2 ^ g := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right (2 ^ g) h1)
      · rw [dest_halfPos_eq hg] at hdest
        have hN : a_lo * 2 ^ g + ((p.1 - a_lo) * 2 ^ g + p.2) = p.1 * 2 ^ g + p.2 := by
          rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le ha1]
        rw [hN]
        have hM : combRing.M = RING_M := rfl
        have hmul_eq : (base₀ + (p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g))) % RING_M = target := by
          change combRing.addM base₀ (combRing.mulM (p.1 * 2 ^ g + p.2) (combRing.mulM 2 (combRing.X (i + k + g)))) = target at hdest
          unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM at hdest
          rw [hM] at hdest
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (p.1 * 2 ^ g + p.2), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod] at hdest
          exact hdest
        have hsub : ((p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g))) % RING_M =
            (target + RING_M - base₀) % RING_M := by
          have hadd : (base₀ + (p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g)) + (RING_M - base₀)) % RING_M =
              (target + (RING_M - base₀)) % RING_M := by
            rw [Nat.add_mod, hmul_eq, Nat.add_mod_mod]
          have hlhs : (base₀ + (p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g)) + (RING_M - base₀)) % RING_M =
              ((p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g))) % RING_M := by
            rw [show base₀ + (p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g)) + (RING_M - base₀) =
                (p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g)) + RING_M by omega, Nat.add_mod_right]
          rw [hlhs] at hadd
          rw [hadd, show target + (RING_M - base₀) = target + RING_M - base₀ by omega]
        have hinv1 : (((p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g))) * inv) % RING_M = t' := by
          dsimp only [t']
          rw [Nat.mul_mod, hsub, Nat.mod_eq_of_lt hinv_lt]
        have hinv2 : (((p.1 * 2 ^ g + p.2) * (2 * combRing.X (i + k + g))) * inv) % RING_M =
            (p.1 * 2 ^ g + p.2) % RING_M := by
          rw [Nat.mul_assoc, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
        exact hinv2.symm.trans hinv1
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [S_lhs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_range] at hp₁ hp₂
      have hpos : 0 < 2 ^ g := Nat.two_pow_pos g
      have hdiv := congrArg (· / 2 ^ g) heq
      have hmod := congrArg (· % 2 ^ g) heq
      rw [Nat.mul_comm (p₁.1 - a_lo), Nat.mul_comm (p₂.1 - a_lo),
          Nat.mul_add_div hpos, Nat.mul_add_div hpos,
          Nat.div_eq_of_lt hp₁.1.2, Nat.div_eq_of_lt hp₂.1.2, add_zero, add_zero] at hdiv
      rw [Nat.mul_comm (p₁.1 - a_lo), Nat.mul_comm (p₂.1 - a_lo),
          Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hp₁.1.2, Nat.mod_eq_of_lt hp₂.1.2] at hmod
      exact Prod.ext (by omega) hmod
  exact hcard.trans (card_mod_le RING_M (a_lo * 2 ^ g) (wa * 2 ^ g) t' (by decide))

/-! ### 3. Reverse Arc Counting Bound (`L₁ > L₂`) -/

/-- Exact count of integers `u ∈ [0, L)` whose residue `(base + u) % M` falls in a contiguous
    modular arc `{ (t₀ + r) % M : r < wa }` (`wa ≤ M`): at most `(L / M) * wa + min wa (L % M)`. -/
theorem card_mod_arc_le (M base L t₀ wa : ℕ) (hM : 0 < M) (_hwa : wa ≤ M) :
    ((Finset.range L).filter (fun u => ((base + u + M - t₀ % M) % M) < wa)).card ≤
      (L / M) * wa + min wa (L % M) := by
  have hstep : ∀ k base',
      ((Finset.range k).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa)).card ≤
        (k / M) * wa + min wa (k % M) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro base'
      by_cases hk : k < M
      · rw [Nat.div_eq_of_lt hk, zero_mul, zero_add, Nat.mod_eq_of_lt hk]
        refine le_min ?_ ?_
        · -- At most `wa` values in `Finset.range k` since `u ↦ (base' + u + M - t₀ % M) % M` is injective on `k < M`
          have hinj : ((Finset.range k).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa)).card ≤
              (Finset.range wa).card := by
            refine Finset.card_le_card_of_injOn (fun u => (base' + u + M - t₀ % M) % M) ?_ ?_
            · intro u hu
              rw [Finset.mem_coe] at hu ⊢
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
            · intro u₁ hu₁ u₂ hu₂ heq
              dsimp only at heq
              rw [Finset.mem_coe] at hu₁ hu₂
              have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1
              have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1
              have htlt : t₀ % M < M := Nat.mod_lt t₀ hM
              have hm : (base' + (M - t₀ % M) + u₁) % M = (base' + (M - t₀ % M) + u₂) % M := by
                have e1 : base' + u₁ + M - t₀ % M = base' + (M - t₀ % M) + u₁ := by omega
                have e2 : base' + u₂ + M - t₀ % M = base' + (M - t₀ % M) + u₂ := by omega
                rwa [e1, e2] at heq
              have hle : ∀ a b, a < M → b < M → a ≤ b →
                  (base' + (M - t₀ % M) + a) % M = (base' + (M - t₀ % M) + b) % M → a = b := by
                intro a b ha hb hab hmeq
                have hsub : (b - a) % M = 0 := by
                  have h1' : Nat.ModEq M (base' + (M - t₀ % M) + a + (b - a))
                      (base' + (M - t₀ % M) + a + 0) := by
                    simpa [Nat.ModEq, show base' + (M - t₀ % M) + a + (b - a) =
                      base' + (M - t₀ % M) + b by omega] using hmeq.symm
                  exact Nat.ModEq.add_left_cancel' _ h1'
                rw [Nat.mod_eq_of_lt (by omega : b - a < M)] at hsub; omega
              rcases le_total u₁ u₂ with h | h
              · exact hle u₁ u₂ (by omega) (by omega) h hm
              · exact (hle u₂ u₁ (by omega) (by omega) h hm.symm).symm
          simpa using hinj
        · exact (Finset.card_filter_le _ _).trans (by simp)
      · -- Split `[0, k)` into `[0, M)` and `[M, k)`
        have hge : M ≤ k := by omega
        have hsplit :
            ((Finset.range k).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa)).card =
            ((Finset.range M).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa)).card +
            ((Finset.range (k - M)).filter (fun u => ((base' + M + u + M - t₀ % M) % M) < wa)).card := by
          have heq : Finset.range k = Finset.range M ∪ (Finset.range (k - M)).image (· + M) := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
            constructor
            · intro hx
              by_cases hxm : x < M
              · exact Or.inl hxm
              · exact Or.inr ⟨x - M, by omega, by omega⟩
            · rintro (h | ⟨y, hy, rfl⟩) <;> omega
          have hdisj : Disjoint
              ((Finset.range M).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa))
              (((Finset.range (k - M)).image (· + M)).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨y, _, rfl⟩
            omega
          rw [heq, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
          congr 1
          rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
          congr 1; ext u; simp only [Finset.mem_filter]
          rw [show base' + (u + M) + M - t₀ % M = base' + M + u + M - t₀ % M by omega]
        rw [hsplit]
        have hfirst : ((Finset.range M).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa)).card ≤ wa := by
          have hinj : ((Finset.range M).filter (fun u => ((base' + u + M - t₀ % M) % M) < wa)).card ≤
              (Finset.range wa).card := by
            refine Finset.card_le_card_of_injOn (fun u => (base' + u + M - t₀ % M) % M) ?_ ?_
            · intro u hu
              rw [Finset.mem_coe] at hu ⊢
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
            · intro u₁ hu₁ u₂ hu₂ heq
              dsimp only at heq
              rw [Finset.mem_coe] at hu₁ hu₂
              have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1
              have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1
              have htlt : t₀ % M < M := Nat.mod_lt t₀ hM
              have hm : (base' + (M - t₀ % M) + u₁) % M = (base' + (M - t₀ % M) + u₂) % M := by
                have e1 : base' + u₁ + M - t₀ % M = base' + (M - t₀ % M) + u₁ := by omega
                have e2 : base' + u₂ + M - t₀ % M = base' + (M - t₀ % M) + u₂ := by omega
                rwa [e1, e2] at heq
              have hle : ∀ a b, a < M → b < M → a ≤ b →
                  (base' + (M - t₀ % M) + a) % M = (base' + (M - t₀ % M) + b) % M → a = b := by
                intro a b ha hb hab hmeq
                have hsub : (b - a) % M = 0 := by
                  have h1' : Nat.ModEq M (base' + (M - t₀ % M) + a + (b - a))
                      (base' + (M - t₀ % M) + a + 0) := by
                    simpa [Nat.ModEq, show base' + (M - t₀ % M) + a + (b - a) =
                      base' + (M - t₀ % M) + b by omega] using hmeq.symm
                  exact Nat.ModEq.add_left_cancel' _ h1'
                rw [Nat.mod_eq_of_lt (by omega : b - a < M)] at hsub; omega
              rcases le_total u₁ u₂ with h | h
              · exact hle u₁ u₂ h1 h2 h hm
              · exact (hle u₂ u₁ h2 h1 h hm.symm).symm
          simpa using hinj
        have hrest := ih (k - M) (by omega) (base' + M)
        have hdiv : k / M = (k - M) / M + 1 := by rw [Nat.div_eq_sub_div hM hge]
        have hmod : k % M = (k - M) % M := by rw [Nat.mod_eq_sub_mod hge]
        rw [hdiv, hmod, Nat.add_mul, Nat.one_mul]
        omega
  exact hstep L base

/-! ### 4. Exact 5-Vertex Convex Polytope Bound (`vertexMaxCap_sound`) -/

/-- Exact 5-vertex maximum of `(1 - pI - pB) * f0 + pI * fI + pB * fB` over
    `P(α, β, cap) = {0 ≤ pI ≤ α, 0 ≤ pB ≤ β, pI + pB ≤ cap}`. -/
def vertexMaxCap (al be cap f0 fI fB : ℚ) : ℚ :=
  let al' := min al cap
  let be' := min be cap
  let v0 := f0
  let v1 := (1 - al') * f0 + al' * fI
  let v2 := (1 - be') * f0 + be' * fB
  let v3 := if al' + be' ≤ cap then
              (1 - al' - be') * f0 + al' * fI + be' * fB
            else
              max ((1 - cap) * f0 + al' * fI + (cap - al') * fB)
                  ((1 - cap) * f0 + (cap - be') * fI + be' * fB)
  max (max v0 v1) (max v2 v3)

theorem vertexMaxCap_sound {al be cap pI pB f0 fI fB : ℚ}
    (h0I : 0 ≤ pI) (hI : pI ≤ al)
    (h0B : 0 ≤ pB) (hB : pB ≤ be)
    (hsum : pI + pB ≤ cap) :
    (1 - pI - pB) * f0 + pI * fI + pB * fB ≤ vertexMaxCap al be cap f0 fI fB := by
  unfold vertexMaxCap
  dsimp only
  set al' := min al cap
  set be' := min be cap
  have hI' : pI ≤ al' := le_min hI (by linarith)
  have hB' : pB ≤ be' := le_min hB (by linarith)
  have hal0 : 0 ≤ al' := le_trans h0I hI'
  have hbe0 : 0 ≤ be' := le_trans h0B hB'
  have halc : al' ≤ cap := min_le_right al cap
  have hbec : be' ≤ cap := min_le_right be cap
  -- Rewrite LHS as `f0 + pI * (fI - f0) + pB * (fB - f0)`
  set dI := fI - f0
  set dB := fB - f0
  have hlhs : (1 - pI - pB) * f0 + pI * fI + pB * fB = f0 + pI * dI + pB * dB := by ring
  rw [hlhs]
  by_cases hdI : dI ≤ 0
  · by_cases hdB : dB ≤ 0
    · -- Peak at `(0, 0)`
      have h1 : pI * dI ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0I hdI
      have h2 : pB * dB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0B hdB
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    · -- Peak at `(0, be')`
      push Not at hdB
      have h1 : pI * dI ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0I hdI
      have h2 : pB * dB ≤ be' * dB := mul_le_mul_of_nonneg_right hB' (le_of_lt hdB)
      have hv2 : f0 + be' * dB = (1 - be') * f0 + be' * fB := by ring
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
  · push Not at hdI
    by_cases hdB : dB ≤ 0
    · -- Peak at `(al', 0)`
      have h1 : pI * dI ≤ al' * dI := mul_le_mul_of_nonneg_right hI' (le_of_lt hdI)
      have h2 : pB * dB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0B hdB
      have hv1 : f0 + al' * dI = (1 - al') * f0 + al' * fI := by ring
      exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    · push Not at hdB
      -- Both `dI > 0` and `dB > 0`: peak at `v3`!
      refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      split_ifs with hrect
      · have h1 : pI * dI ≤ al' * dI := mul_le_mul_of_nonneg_right hI' (le_of_lt hdI)
        have h2 : pB * dB ≤ be' * dB := mul_le_mul_of_nonneg_right hB' (le_of_lt hdB)
        have hv3 : f0 + al' * dI + be' * dB = (1 - al' - be') * f0 + al' * fI + be' * fB := by ring
        linarith
      · by_cases hcmp : dB ≤ dI
        · -- Peak at `(al', cap - al')`
          have h1 : pI * dI + pB * dB ≤ al' * dI + (cap - al') * dB := by
            have e1 : (al' - pI) * (dI - dB) ≥ 0 := mul_nonneg (by linarith) (by linarith)
            have e2 : (cap - pI - pB) * dB ≥ 0 := mul_nonneg (by linarith) (le_of_lt hdB)
            linarith
          have hv : f0 + al' * dI + (cap - al') * dB =
              (1 - cap) * f0 + al' * fI + (cap - al') * fB := by ring
          exact le_trans (by linarith) (le_max_left _ _)
        · -- Peak at `(cap - be', be')`
          push Not at hcmp
          have h1 : pI * dI + pB * dB ≤ (cap - be') * dI + be' * dB := by
            have e1 : (be' - pB) * (dB - dI) ≥ 0 := mul_nonneg (by linarith) (by linarith)
            have e2 : (cap - pI - pB) * dI ≥ 0 := mul_nonneg (by linarith) (le_of_lt hdI)
            linarith
          have hv : f0 + (cap - be') * dI + be' * dB =
              (1 - cap) * f0 + (cap - be') * fI + be' * fB := by ring
          exact le_trans (by linarith) (le_max_right _ _)

/-! ### 5. Exact Abel Summation for Monotone Payoffs (`abel_tail_sum_le`) -/

/-- Exact Abel summation identity over `Finset.range (M + 1)`:
    `∑_{u=0}^{M} v(u) * G(u) = T(0) * G(0) + ∑_{u=1}^{M} T(u) * (G(u) - G(u - 1))`
    where `T(u) = ∑_{j=u}^{M} v(j)`! -/
theorem abel_sum_eq (M : ℕ) (v G : ℕ → ℚ) :
    ∑ u ∈ Finset.range (M + 1), v u * G u =
      (∑ j ∈ Finset.range (M + 1), v j) * G 0 +
      ∑ u ∈ Finset.range M,
        (∑ j ∈ Finset.Ico (u + 1) (M + 1), v j) * (G (u + 1) - G u) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hT0 : (∑ j ∈ Finset.range (M + 2), v j) = (∑ j ∈ Finset.range (M + 1), v j) + v (M + 1) :=
      Finset.sum_range_succ v (M + 1)
    have hstep : ∑ u ∈ Finset.range (M + 1),
        (∑ j ∈ Finset.Ico (u + 1) (M + 2), v j) * (G (u + 1) - G u) =
      (∑ u ∈ Finset.range M,
        (∑ j ∈ Finset.Ico (u + 1) (M + 1), v j) * (G (u + 1) - G u)) +
      v (M + 1) * (∑ u ∈ Finset.range (M + 1), (G (u + 1) - G u)) := by
      rw [Finset.sum_range_succ, Finset.mul_sum, Finset.sum_range_succ]
      have hlast : ∑ j ∈ Finset.Ico (M + 1) (M + 2), v j = v (M + 1) := by
        rw [show M + 2 = (M + 1) + 1 by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
      rw [hlast]
      have hmid : ∑ u ∈ Finset.range M,
          (∑ j ∈ Finset.Ico (u + 1) (M + 2), v j) * (G (u + 1) - G u) =
        (∑ u ∈ Finset.range M,
          (∑ j ∈ Finset.Ico (u + 1) (M + 1), v j) * (G (u + 1) - G u)) +
        ∑ u ∈ Finset.range M, v (M + 1) * (G (u + 1) - G u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' : u + 1 ≤ M + 1 := by have := Finset.mem_range.mp hu; omega
        rw [show M + 2 = (M + 1) + 1 by omega, Finset.sum_Ico_succ_top hu']
        ring
      rw [hmid]; ring
    have htele : ∑ u ∈ Finset.range (M + 1), (G (u + 1) - G u) = G (M + 1) - G 0 := by
      clear hT0 hstep ih
      induction M with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
    rw [hT0, hstep, htele]
    ring

/-- Upper-tail dominance: if `T(u) ≥ ∑_{j=u}^{M} v(j)` for all `u ≤ M`, `T` is nonincreasing,
    and `G` is monotone nondecreasing with `G 0 ≥ 0`, then
    `∑_{u=0}^{M} v(u) * G(u) ≤ ∑_{u=0}^{M} pmf(T, u) * G(u)`! -/
theorem abel_tail_sum_le (M : ℕ) (v T G : ℕ → ℚ)
    (hG0 : 0 ≤ G 0) (hGmono : ∀ u < M, G u ≤ G (u + 1))
    (hT0 : ∑ j ∈ Finset.range (M + 1), v j ≤ T 0)
    (hTu : ∀ u < M, ∑ j ∈ Finset.Ico (u + 1) (M + 1), v j ≤ T (u + 1)) :
    let pmf : ℕ → ℚ := fun u => if u < M then T u - T (u + 1) else T M
    ∑ u ∈ Finset.range (M + 1), v u * G u ≤ ∑ u ∈ Finset.range (M + 1), pmf u * G u := by
  intro pmf
  rw [abel_sum_eq M v G, abel_sum_eq M pmf G]
  have hpmf_tail : ∀ a ≤ M, ∑ j ∈ Finset.Ico a (M + 1), pmf j = T a := by
    intro a ha
    have hd : ∀ d ≤ M, ∑ j ∈ Finset.Ico (M - d) (M + 1), pmf j = T (M - d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.sub_zero, Nat.Ico_succ_singleton, Finset.sum_singleton, pmf, lt_self_iff_false, ↓reduceIte]
      | succ d ih =>
        intro hd'
        have hlt : M - (d + 1) < M := by omega
        have hsucc : M - (d + 1) + 1 = M - d := by omega
        have hle : M - (d + 1) ≤ M := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : M - (d + 1) < M + 1), hsucc, ih (by omega)]
        simp only [pmf, hlt, ↓reduceIte, hsucc]
        ring
    have heq : M - (M - a) = a := by omega
    simpa [heq] using hd (M - a) (by omega)
  have hpmf0 : ∑ j ∈ Finset.range (M + 1), pmf j = T 0 := by
    rw [← Nat.Ico_zero_eq_range]
    exact hpmf_tail 0 (Nat.zero_le M)
  rw [hpmf0]
  refine add_le_add (mul_le_mul_of_nonneg_right hT0 hG0) ?_
  refine Finset.sum_le_sum fun u hu => ?_
  have hu' : u < M := Finset.mem_range.mp hu
  rw [hpmf_tail (u + 1) (by omega)]
  exact mul_le_mul_of_nonneg_right (hTu u hu') (by linarith [hGmono u hu'])

#print axioms halfPos_inj_on_range
#print axioms preimg_halfPos_count_le
#print axioms card_mod_arc_le
#print axioms vertexMaxCap_sound
#print axioms abel_tail_sum_le

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2PairGap
