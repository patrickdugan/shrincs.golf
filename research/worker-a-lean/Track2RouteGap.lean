import Track2PairGap
import Track2UniversalGap

/-!
# Track2RouteGap: Lifting `odd_even_gap_ineq` & `gate_edges_ok` Directly to `Route`

Completes the exact `Route`-level geometric foundation for Track 2 (`MeanTable` + `Water`):
1. **`direct_offset_from_target`**: `ptParent t L` and `stParent t L` (`L ≥ 10`) have odd offset
   `c = ±1` (`|c| ≤ 1 = 2 * 0 + 1`) from `t.index L` in units of `combRing.X L`.
2. **`halfPos_offset_from_target`**: `halfPos i k (t.sibling (i - 1)) a` (`11 ≤ i`, `a ≤ 2^k`)
   has odd offset `c` with `|c| ≤ 2 * radius k + 1 = 2^(k + 2) - 1` from `t.index (i + k)`.
3. **`route_pair_gap_necessary`**: Lifting `Track2EventB.odd_even_gap_ineq` directly to `Route`:
   if a single route `r` hits an `r₁`-offset witness at `L₁ ≥ 10` and an `r₂`-offset witness at
   `L₂ = L₁ + g` (`g ≥ 1`), then `Track2UniversalGap.gapNec r₁ r₂ g = true`!
4. **`gate_edges_disjoint_route`**: Lifting `Track2GeomNum.gate_edges_ok` directly to `Route`:
   at any calendar layer `L ≥ 10` (`L ≥ 11 + k`), all `gateEdge` witnesses (`a ∈ [1, 2^k]` when
   `t.branch (L - k - 1) = false`, `a ∈ [0, 2^k - 1]` when `true`) for `k = 0..9` are pairwise
   disjoint mod `2203` from `{ptParent t L, stParent t L}` AND from each other!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RouteGap

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2GeomNum
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingGeom
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Witness
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventB
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2UniversalGap
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingSil
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2PairGap

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Signed Offset Predicate `IsOddOffset` -/

/-- Residue `v` lies at odd offset `c` (`|c| ≤ 2*r + 1`) from `t.index L` in units of `X L`. -/
def IsOddOffset (t : Route) (L r v : ℕ) : Prop :=
  ∃ c : ℤ, c % 2 ≠ 0 ∧ |c| ≤ 2 * (r : ℤ) + 1 ∧
    (v : ℤ) ≡ (t.index L : ℤ) + c * (combRing.X L : ℤ) [ZMOD (RING_M : ℤ)]

private theorem addM_zmod (a b : ℕ) :
    ((combRing.addM a b : ℕ) : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD (RING_M : ℤ)] := by
  unfold GateC.PrimeRing3.addM
  have hM : combRing.M = RING_M := rfl
  rw [hM]; change (((a + b) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) = ((a : ℤ) + (b : ℤ)) % (RING_M : ℤ)
  rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl

private theorem subM_zmod (a b : ℕ) (hb : b < RING_M) :
    ((combRing.subM a b : ℕ) : ℤ) ≡ (a : ℤ) - (b : ℤ) [ZMOD (RING_M : ℤ)] := by
  unfold GateC.PrimeRing3.subM
  have hM : combRing.M = RING_M := rfl
  rw [hM]
  have h1 : ((a + (RING_M - b % RING_M) : ℕ) : ℤ) = (a : ℤ) + (RING_M : ℤ) - (b : ℤ) := by
    rw [Nat.mod_eq_of_lt hb]; omega
  change (((a + (RING_M - b % RING_M)) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) = ((a : ℤ) - (b : ℤ)) % (RING_M : ℤ)
  rw [Int.natCast_emod, Int.emod_emod, h1]
  have h2 : (a : ℤ) + (RING_M : ℤ) - (b : ℤ) = ((a : ℤ) - (b : ℤ)) + (RING_M : ℤ) := by ring
  rw [h2, Int.add_emod_right]

private theorem mulM_zmod (a b : ℕ) :
    ((combRing.mulM a b : ℕ) : ℤ) ≡ (a : ℤ) * (b : ℤ) [ZMOD (RING_M : ℤ)] := by
  unfold GateC.PrimeRing3.mulM
  have hM : combRing.M = RING_M := rfl
  rw [hM]; change (((a * b) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) = ((a : ℤ) * (b : ℤ)) % (RING_M : ℤ)
  rw [Int.natCast_emod, Int.emod_emod]; push_cast; rfl

private theorem X_pow_zmod (l g : ℕ) :
    (combRing.X l : ℤ) ≡ (2 ^ g : ℤ) * (combRing.X (l + g) : ℤ) [ZMOD (RING_M : ℤ)] := by
  have h := mul_two_pow_X l g
  rw [← h]
  have hz := mulM_zmod (2 ^ g) (combRing.X (l + g))
  simpa using hz

private theorem dest_zmod (l g u v₀ : ℕ) (hg : 1 ≤ g) :
    (dest l g u v₀ : ℤ) ≡ (v₀ : ℤ) + 2 * (u : ℤ) * (combRing.X (l + g) : ℤ) [ZMOD (RING_M : ℤ)] := by
  unfold dest
  have h1 := addM_zmod v₀ (combRing.mulM u (combRing.X (l + g - 1)))
  have h2 := mulM_zmod u (combRing.X (l + g - 1))
  have h3 : (combRing.X (l + g - 1) : ℤ) ≡ 2 * (combRing.X (l + g) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have heq : l + g - 1 + 1 = l + g := by omega
    have hz := X_pow_zmod (l + g - 1) 1
    rw [heq, pow_one] at hz; exact hz
  have h4 : (u : ℤ) * (combRing.X (l + g - 1) : ℤ) ≡ 2 * (u : ℤ) * (combRing.X (l + g) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have hm := h3.mul_left (u : ℤ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hm
  exact h1.trans ((h2.trans h4).add_left (v₀ : ℤ))

/-- Direct `ptParent` and `stParent` at layer `L ≥ 10` have odd offset `r = 0` (`c = ±1`). -/
theorem direct_offset_from_target (t : Route) (L : ℕ) :
    IsOddOffset t L 0 (ptParent t L) ∧ IsOddOffset t L 0 (stParent t L) := by
  have hXlt : combRing.X L < RING_M := combRing.X_lt L
  have hprev : IsOddOffset t L 0 (prev L (t.index L)) := by
    refine ⟨-1, by decide, by norm_num, ?_⟩
    unfold prev
    have hz := subM_zmod (t.index L) (combRing.X L) hXlt
    simpa [neg_one_mul, sub_eq_add_neg] using hz
  have hjump : IsOddOffset t L 0 (jump L (t.index L)) := by
    refine ⟨1, by decide, by norm_num, ?_⟩
    unfold jump
    have hz := addM_zmod (t.index L) (combRing.X L)
    simpa [one_mul] using hz
  unfold ptParent stParent
  cases t.branch L <;> simp [hprev, hjump]

/-- Exact signed offset of `halfPos i k (t.sibling (i - 1)) a` (`11 ≤ i`, `a ≤ 2^k`) from `t.index (i + k)`. -/
theorem halfPos_zmod_target (t : Route) {i k a : ℕ} (hi : 11 ≤ i) :
    let T := routeBits t i k
    let c : ℤ := (if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) -
                  2 * (T : ℤ) + (2 * (a : ℤ) - 1)
    (halfPos i k (t.sibling (i - 1)) a : ℤ) ≡
      (t.index (i + k) : ℤ) + c * (combRing.X (i + k) : ℤ) [ZMOD (RING_M : ℤ)] := by
  intro T c
  have hi1 : 10 ≤ i - 1 := by omega
  have hti1_lt : t.index (i - 1) < RING_M := index_lt t (i - 1)
  have hcr := child_ring hi1 hti1_lt
  have hi_eq : (i - 1) + 1 = i := by omega
  have ht_child : t.index i = child (i - 1) (t.index (i - 1)) (t.branch (i - 1)) := by
    conv_lhs => rw [← hi_eq]
    rfl
  have hs_child : t.sibling (i - 1) = child (i - 1) (t.index (i - 1)) (!t.branch (i - 1)) := rfl
  -- Relate `t.index (i + k)` to `t.index i`
  have ht_ev : (t.index (i + k) : ℤ) ≡ (t.index i : ℤ) + 2 * (T : ℤ) * (combRing.X (i + k) : ℤ) [ZMOD (RING_M : ℤ)] := by
    rw [route_index_eq_dest t (by omega : 10 ≤ i) k]
    by_cases hk0 : k = 0
    · subst hk0
      have hT0 : routeBits t i 0 = 0 := rfl
      have hti_lt : t.index i < RING_M := index_lt t i
      have hdz : dest i 0 0 (t.index i) = t.index i := by
        unfold dest GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
        have hM : combRing.M = RING_M := rfl
        simp [hM, Nat.mod_eq_of_lt hti_lt]
      dsimp only [T]
      rw [hT0, hdz]; simp
    · exact dest_zmod i k T (t.index i) (by omega)
  -- Relate `halfPos` to `t.sibling (i - 1)`
  have hhp : (halfPos i k (t.sibling (i - 1)) a : ℤ) ≡
      (t.sibling (i - 1) : ℤ) + (2 * (a : ℤ) - 1) * (combRing.X (i + k) : ℤ) [ZMOD (RING_M : ℤ)] := by
    unfold halfPos
    have h1 := addM_zmod (t.sibling (i - 1)) (combRing.mulM ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + k)))
    have h2 := mulM_zmod ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + k))
    have h3 : (((2 * a + RING_M - 1) % RING_M : ℕ) : ℤ) ≡ 2 * (a : ℤ) - 1 [ZMOD (RING_M : ℤ)] := by
      have hM : (RING_M : ℕ) = 2203 := rfl
      have hsub : ((2 * a + RING_M - 1 : ℕ) : ℤ) = (2 * (a : ℤ) - 1) + (RING_M : ℤ) := by omega
      change (((2 * a + RING_M - 1) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) = (2 * (a : ℤ) - 1) % (RING_M : ℤ)
      rw [Int.natCast_emod, Int.emod_emod, hsub, Int.add_emod_right]
    exact h1.trans ((h2.trans (h3.mul_right _)).add_left _)
  -- Relate `t.sibling (i - 1)` to `t.index i` via `X(i - 1) ≡ 2^(k + 1) * X(i + k)`
  have hXi1 : (combRing.X (i - 1) : ℤ) ≡ (2 ^ (k + 1) : ℤ) * (combRing.X (i + k) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have hsum : (i - 1) + (k + 1) = i + k := by omega
    have hz := X_pow_zmod (i - 1) (k + 1)
    rwa [hsum] at hz
  have hsib_rel : (t.sibling (i - 1) : ℤ) ≡
      (t.index i : ℤ) + (if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) * (combRing.X (i + k) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    cases hb : t.branch (i - 1)
    · rw [hb, hcr.1] at ht_child
      rw [hb, Bool.not_false, hcr.2, ← ht_child] at hs_child
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs_child]
      exact (addM_zmod (t.index i) (combRing.X (i - 1))).trans (hXi1.add_left _)
    · rw [hb, hcr.2] at ht_child
      rw [hb, Bool.not_true, hcr.1] at hs_child
      simp only [↓reduceIte]
      have h1 : (t.index i : ℤ) ≡ (t.sibling (i - 1) : ℤ) + (2 ^ (k + 1) : ℤ) * (combRing.X (i + k) : ℤ)
          [ZMOD (RING_M : ℤ)] := by
        rw [ht_child, ← hs_child]
        exact (addM_zmod (t.sibling (i - 1)) (combRing.X (i - 1))).trans (hXi1.add_left _)
      have h2 := h1.symm.sub_right ((2 ^ (k + 1) : ℤ) * (combRing.X (i + k) : ℤ))
      simpa [sub_eq_add_neg, neg_mul, add_assoc] using h2
  -- Combine `hhp`, `hsib_rel`, `ht_ev`
  have hcomb : (halfPos i k (t.sibling (i - 1)) a : ℤ) ≡
      (t.index i : ℤ) +
        ((if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) + (2 * (a : ℤ) - 1)) * (combRing.X (i + k) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    have h1 := hhp.trans (hsib_rel.add_right ((2 * (a : ℤ) - 1) * (combRing.X (i + k) : ℤ)))
    have hring :
        (t.index i : ℤ) +
          (if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) * (combRing.X (i + k) : ℤ) +
          (2 * (a : ℤ) - 1) * (combRing.X (i + k) : ℤ) =
        (t.index i : ℤ) +
          ((if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) + (2 * (a : ℤ) - 1)) * (combRing.X (i + k) : ℤ) := by
      ring
    rwa [hring] at h1
  have hti_sub : (t.index i : ℤ) ≡ (t.index (i + k) : ℤ) - 2 * (T : ℤ) * (combRing.X (i + k) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have h := ht_ev.symm.sub_right (2 * (T : ℤ) * (combRing.X (i + k) : ℤ))
    simpa [add_sub_cancel_right] using h
  have hfinal := hcomb.trans (hti_sub.add_right _)
  have hring2 :
      (t.index (i + k) : ℤ) - 2 * (T : ℤ) * (combRing.X (i + k) : ℤ) +
        ((if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) + (2 * (a : ℤ) - 1)) * (combRing.X (i + k) : ℤ) =
      (t.index (i + k) : ℤ) + c * (combRing.X (i + k) : ℤ) := by
    dsimp only [c]; ring
  rwa [hring2] at hfinal

/-- `halfPos i k (t.sibling (i - 1)) a` (`11 ≤ i`, `a ≤ 2^k`) has `IsOddOffset` with `radius k = 2^(k+1) - 1`. -/
theorem halfPos_offset_from_target (t : Route) {i k a : ℕ} (hi : 11 ≤ i) (ha : a ≤ 2 ^ k) :
    IsOddOffset t (i + k) (radius k) (halfPos i k (t.sibling (i - 1)) a) := by
  let T := routeBits t i k
  have hT : T < 2 ^ k := routeBits_lt t i k
  let c : ℤ := (if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) -
                2 * (T : ℤ) + (2 * (a : ℤ) - 1)
  refine ⟨c, ?_, ?_, halfPos_zmod_target t hi⟩
  · dsimp only [c]
    have h2 : (2 : ℤ) ∣ (2 ^ (k + 1) : ℤ) := by rw [pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := h2
    cases t.branch (i - 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [hm] <;> omega
  · have hrad : 2 * ((radius k : ℕ) : ℤ) + 1 = (2 ^ (k + 2) : ℤ) - 1 := by
      unfold radius
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have h2 : ((2 ^ (k + 1) - 1 : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) - 1 := by omega
      rw [h2]; push_cast; rw [pow_succ (2 : ℤ) (k + 1)]; ring
    rw [hrad, abs_le]
    have hT1 : (T : ℤ) + 1 ≤ (2 ^ k : ℤ) := by exact_mod_cast hT
    have ha1 : (a : ℤ) ≤ (2 ^ k : ℤ) := by exact_mod_cast ha
    have hkp1 : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by rw [pow_succ]; ring
    have hkp2 : (2 ^ (k + 2) : ℤ) = 2 * (2 ^ (k + 1) : ℤ) := by rw [pow_succ]; ring
    dsimp only [c]
    cases t.branch (i - 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

/-! ### 2. Lifting `Track2EventB.odd_even_gap_ineq` to `Route` -/

theorem route_pair_gap_necessary (r t : Route) {L₁ g r₁ r₂ : ℕ}
    (hL₁ : 10 ≤ L₁) (hg : 1 ≤ g)
    (h1 : IsOddOffset t L₁ r₁ (r.index L₁))
    (h2 : IsOddOffset t (L₁ + g) r₂ (r.index (L₁ + g))) :
    2 * (1101 - (r₂ : ℤ)) ≤ (2 * (r₁ : ℤ) + 3) * (2 ^ g : ℤ) - 2 := by
  obtain ⟨c₁, _, hc₁_b, hm₁⟩ := h1
  obtain ⟨c₂, hc₂_o, hc₂_b, hm₂⟩ := h2
  let u := routeBits r L₁ g
  let v := routeBits t L₁ g
  have hu : u < 2 ^ g := routeBits_lt r L₁ g
  have hv : v < 2 ^ g := routeBits_lt t L₁ g
  have hr_ev : (r.index (L₁ + g) : ℤ) ≡ (r.index L₁ : ℤ) + 2 * (u : ℤ) * (combRing.X (L₁ + g) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    rw [route_index_eq_dest r hL₁ g]; exact dest_zmod L₁ g u (r.index L₁) hg
  have ht_ev : (t.index (L₁ + g) : ℤ) ≡ (t.index L₁ : ℤ) + 2 * (v : ℤ) * (combRing.X (L₁ + g) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    rw [route_index_eq_dest t hL₁ g]; exact dest_zmod L₁ g v (t.index L₁) hg
  have hX := X_pow_zmod L₁ g
  -- Express `r.index (L₁ + g) - t.index (L₁ + g)` two ways mod `RING_M`
  have hL : (r.index (L₁ + g) : ℤ) - (t.index (L₁ + g) : ℤ) ≡
      c₂ * (combRing.X (L₁ + g) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have h := hm₂.sub_right (t.index (L₁ + g) : ℤ)
    simpa [add_sub_cancel_left] using h
  have hR : (r.index (L₁ + g) : ℤ) - (t.index (L₁ + g) : ℤ) ≡
      ((2 ^ g : ℤ) * c₁ + 2 * ((u : ℤ) - (v : ℤ))) * (combRing.X (L₁ + g) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have hdiff := hr_ev.sub ht_ev
    have hm1' : (r.index L₁ : ℤ) - (t.index L₁ : ℤ) ≡ c₁ * (combRing.X L₁ : ℤ) [ZMOD (RING_M : ℤ)] := by
      have h := hm₁.sub_right (t.index L₁ : ℤ)
      simpa [add_sub_cancel_left] using h
    have hm1X : c₁ * (combRing.X L₁ : ℤ) ≡ ((2 ^ g : ℤ) * c₁) * (combRing.X (L₁ + g) : ℤ) [ZMOD (RING_M : ℤ)] := by
      have h := hX.mul_left c₁
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hstep : ((r.index L₁ : ℤ) + 2 * (u : ℤ) * (combRing.X (L₁ + g) : ℤ)) -
        ((t.index L₁ : ℤ) + 2 * (v : ℤ) * (combRing.X (L₁ + g) : ℤ)) =
        ((r.index L₁ : ℤ) - (t.index L₁ : ℤ)) + 2 * ((u : ℤ) - (v : ℤ)) * (combRing.X (L₁ + g) : ℤ) := by
      ring
    rw [hstep] at hdiff
    have hfin := hdiff.trans ((hm1'.trans hm1X).add_right _)
    have hring : ((2 ^ g : ℤ) * c₁) * (combRing.X (L₁ + g) : ℤ) + 2 * ((u : ℤ) - (v : ℤ)) * (combRing.X (L₁ + g) : ℤ) =
        ((2 ^ g : ℤ) * c₁ + 2 * ((u : ℤ) - (v : ℤ))) * (combRing.X (L₁ + g) : ℤ) := by ring
    rwa [hring] at hfin
  have hmul_mod : c₂ * (combRing.X (L₁ + g) : ℤ) ≡
      ((2 ^ g : ℤ) * c₁ + 2 * ((u : ℤ) - (v : ℤ))) * (combRing.X (L₁ + g) : ℤ) [ZMOD (RING_M : ℤ)] :=
    hL.symm.trans hR
  -- Cancel `X (L₁ + g)` mod `2203`
  have hcop : IsCoprime (combRing.X (L₁ + g) : ℤ) (RING_M : ℤ) := by
    have hp : Nat.Prime RING_M := by change Nat.Prime 2203; decide +kernel
    have hnat : Nat.Coprime (combRing.X (L₁ + g)) RING_M :=
      (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero _)) (combRing.X_lt _))).symm
    exact Nat.isCoprime_iff_coprime.mpr hnat
  have hmod : c₂ ≡ (2 ^ g : ℤ) * c₁ + 2 * ((u : ℤ) - (v : ℤ)) [ZMOD (RING_M : ℤ)] := by
    have hdvd : (RING_M : ℤ) ∣ (c₂ - ((2 ^ g : ℤ) * c₁ + 2 * ((u : ℤ) - (v : ℤ)))) * (combRing.X (L₁ + g) : ℤ) := by
      have h := Int.modEq_iff_dvd.mp hmul_mod.symm
      rwa [← sub_mul] at h
    exact (Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_right hdvd)).symm
  exact odd_even_gap_ineq hg hc₁_b hc₂_o hc₂_b ⟨by positivity, by exact_mod_cast hu⟩
    ⟨by positivity, by exact_mod_cast hv⟩ hmod

/-! ### 3. Lifting `Track2GeomNum.gate_edges_ok` Directly to `Route` -/

/-- Valid `gate_edges` witness index `a` at depth `k` for sibling `t.sibling (i - 1)`:
    excludes ONLY the single innermost boundary (`a = 0` if `branch = false`, `a = 2^k` if `true`). -/
def IsGateEdge (br : Bool) (k a : ℕ) : Prop :=
  if br then a < 2 ^ k else 1 ≤ a ∧ a ≤ 2 ^ k

private theorem allDisjointFrom_sound {s l : ℕ} {arcs : List (Nat × Nat)}
    (h : allDisjointFrom s l arcs = true) {p : Nat × Nat} (hp : p ∈ arcs) :
    arcDisjoint s l p.1 p.2 = true := by
  induction arcs with
  | nil => cases hp
  | cons q qs ih =>
    unfold allDisjointFrom at h
    cases hd : arcDisjoint s l q.1 q.2
    · rw [hd] at h; cases h
    · rw [hd] at h
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hd
      · exact ih h hmem

private def gateArc (x k : Nat) : Nat × Nat :=
  let w := 2 ^ k
  let bit := Nat.beq ((x / w) % 2) 1
  let xm := x % w
  let lo := w - xm
  let s := match bit with | true => (Track2GeomNum.M - (w + xm) % Track2GeomNum.M) % Track2GeomNum.M
                          | false => (lo + 1) % Track2GeomNum.M
  (s, w)

private theorem checkGateEdgesAll_sound {n x : Nat} (h : checkGateEdgesAll n = true) (hx : x < n) :
    checkGateEdgesOne x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold checkGateEdgesAll at h
    cases h1 : checkGateEdgesOne n
    · rw [h1] at h; cases h
    · rw [h1] at h
      by_cases he : x = n
      · subst he; exact h1
      · exact ih h (by omega)

private theorem checkGateEdgesLoop_sound {x rem : Nat} {arcs : List (Nat × Nat)}
    (h : checkGateEdgesLoop x rem arcs = true) :
    (∀ k < rem, ∀ p ∈ arcs, arcDisjoint (gateArc x (9 - k)).1 (gateArc x (9 - k)).2 p.1 p.2 = true) ∧
    (∀ k₁ k₂, k₁ < k₂ → k₂ < rem →
      arcDisjoint (gateArc x (9 - k₁)).1 (gateArc x (9 - k₁)).2 (gateArc x (9 - k₂)).1 (gateArc x (9 - k₂)).2 = true) := by
  induction rem generalizing arcs with
  | zero => exact ⟨fun _ hk => by omega, fun _ _ _ hk => by omega⟩
  | succ rem ih =>
    unfold checkGateEdgesLoop at h
    dsimp only at h
    change (match allDisjointFrom (gateArc x (9 - rem)).1 (gateArc x (9 - rem)).2 arcs with
      | false => false
      | true => checkGateEdgesLoop x rem (gateArc x (9 - rem) :: arcs)) = true at h
    set g := gateArc x (9 - rem)
    have hdisj : allDisjointFrom g.1 g.2 arcs = true := by
      cases hd : allDisjointFrom g.1 g.2 arcs
      · rw [hd] at h; cases h
      · rfl
    rw [hdisj] at h
    have ⟨hA, hB⟩ := ih h
    constructor
    · intro k hk p hp
      by_cases hkr : k = rem
      · subst hkr; exact allDisjointFrom_sound hdisj hp
      · exact hA k (by omega) p (List.mem_cons_of_mem _ hp)
    · intro k₁ k₂ hlt h2
      by_cases h2r : k₂ = rem
      · subst h2r
        exact hA k₁ (by omega) g List.mem_cons_self
      · exact hB k₁ k₂ hlt (by omega)

/-- Exact target-relative `gateArc` coordinates for `x = routeBits t (L - 10) 10`. -/
private theorem routeBits_tail_eq (t : Route) {L k : ℕ} (hk : k ≤ 9) (hL : 10 ≤ L) :
    let x := routeBits t (L - 10) 10
    routeBits t (L - k) k = x % 2 ^ k ∧
    t.branch (L - k - 1) = Nat.beq ((x / 2 ^ k) % 2) 1 := by
  have hgen : ∀ (l d : ℕ),
      (∀ m ≤ d, routeBits t (l + (d - m)) m = routeBits t l d % 2 ^ m) ∧
      (∀ m < d, (t.branch (l + (d - 1 - m))).toNat = (routeBits t l d / 2 ^ m) % 2) := by
    intro l d
    induction d with
    | zero =>
      refine ⟨fun m hm => ?_, fun _ hm => by omega⟩
      have hm0 : m = 0 := by omega
      subst hm0; simp [routeBits]
    | succ d ih =>
      constructor
      · intro m hm
        cases m with
        | zero => simp [routeBits, Nat.mod_one]
        | succ m =>
          have h1 : routeBits t l (d + 1) = routeBits t l d * 2 + (t.branch (l + d)).toNat := rfl
          have hdm : d + 1 - (m + 1) = d - m := by omega
          have h2 : routeBits t (l + (d + 1 - (m + 1))) (m + 1) =
              routeBits t (l + (d - m)) m * 2 + (t.branch (l + (d - m) + m)).toNat := by
            rw [hdm]; rfl
          have heq : l + (d - m) + m = l + d := by omega
          rw [h2, heq, ih.1 m (by omega), h1, pow_succ]
          have hb : (t.branch (l + d)).toNat < 2 := by cases t.branch (l + d) <;> decide
          have hmod : (routeBits t l d * 2 + (t.branch (l + d)).toNat) % (2 ^ m * 2) =
              (routeBits t l d % 2 ^ m) * 2 + (t.branch (l + d)).toNat := by
            have hq := Nat.div_add_mod (routeBits t l d) (2 ^ m)
            have hmul : routeBits t l d * 2 + (t.branch (l + d)).toNat =
                (2 ^ m * 2) * (routeBits t l d / 2 ^ m) +
                ((routeBits t l d % 2 ^ m) * 2 + (t.branch (l + d)).toNat) := by
              nlinarith
            have hlt : (routeBits t l d % 2 ^ m) * 2 + (t.branch (l + d)).toNat < 2 ^ m * 2 := by
              have := Nat.mod_lt (routeBits t l d) (Nat.two_pow_pos m)
              omega
            rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          exact hmod.symm
      · intro m hm
        cases m with
        | zero =>
          have heq : l + (d + 1 - 1 - 0) = l + d := by omega
          rw [heq, pow_zero, Nat.div_one]
          change (t.branch (l + d)).toNat = (routeBits t l d * 2 + (t.branch (l + d)).toNat) % 2
          cases t.branch (l + d) <;> simp
        | succ m =>
          have heq : l + (d + 1 - 1 - (m + 1)) = l + (d - 1 - m) := by omega
          rw [heq, ih.2 m (by omega)]
          have hdiv : routeBits t l (d + 1) / 2 ^ (m + 1) = routeBits t l d / 2 ^ m := by
            rw [pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.div_div_eq_div_mul]
            change (routeBits t l d * 2 + (t.branch (l + d)).toNat) / 2 / 2 ^ m = routeBits t l d / 2 ^ m
            have hb : (t.branch (l + d)).toNat < 2 := by cases t.branch (l + d) <;> decide
            rw [Nat.mul_comm (routeBits t l d) 2, Nat.mul_add_div (by omega : 0 < 2),
                Nat.div_eq_of_lt hb, add_zero]
          rw [hdiv]
  have ⟨h1, h2⟩ := hgen (L - 10) 10
  have heq1 : L - 10 + (10 - k) = L - k := by omega
  have heq2 : L - 10 + (10 - 1 - k) = L - k - 1 := by omega
  refine ⟨?_, ?_⟩
  · simpa [heq1] using h1 k (by omega)
  · have hb := h2 k (by omega)
    rw [heq2] at hb
    cases hbr : t.branch (L - k - 1) <;> rw [hbr] at hb <;> rw [← hb] <;> decide

private theorem halfPos_gateArc_zmod (t : Route) {L k a : ℕ}
    (hL : 10 ≤ L) (hLk11 : 11 ≤ L - k) (hk : k ≤ 9) (ha : IsGateEdge (t.branch (L - k - 1)) k a) :
    let x := routeBits t (L - 10) 10
    let arc := gateArc x k
    ∃ r < arc.2,
      (halfPos (L - k) k (t.sibling (L - k - 1)) a : ℤ) ≡
        (t.index L : ℤ) + (2 * (((arc.1 + r) % RING_M : ℕ) : ℤ) - 1) * (combRing.X L : ℤ)
        [ZMOD (RING_M : ℤ)] := by
  intro x arc
  have hL10 : 10 ≤ L := hL
  have hi : 11 ≤ L - k := hLk11
  have hLk : (L - k) + k = L := by omega
  have ⟨hxm, hbit⟩ := routeBits_tail_eq t hk hL10
  have hhz := halfPos_zmod_target t (i := L - k) (k := k) (a := a) hi
  rw [hLk, hxm] at hhz
  have hM : Track2GeomNum.M = RING_M := rfl
  have hMval : RING_M = 2203 := rfl
  have h2k : 2 ^ k ≤ 512 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; exact this.trans (by decide)
  have hxm_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
  unfold IsGateEdge at ha
  cases hbr : t.branch (L - k - 1)
  · -- branch = false: `1 ≤ a ≤ 2^k`, `r = a - 1 < 2^k`
    rw [hbr] at ha hhz hbit
    simp only [Bool.false_eq_true, ↓reduceIte] at ha hhz
    refine ⟨a - 1, by dsimp only [arc, gateArc]; omega, ?_⟩
    have hlo : (arc.1 + (a - 1)) % RING_M = 2 ^ k - x % 2 ^ k + a := by
      dsimp only [arc, gateArc]
      rw [← hbit, hM]
      have : ((2 ^ k - x % 2 ^ k + 1) % RING_M + (a - 1)) % RING_M = 2 ^ k - x % 2 ^ k + a := by
        rw [Nat.mod_eq_of_lt (by omega : 2 ^ k - x % 2 ^ k + 1 < RING_M),
            Nat.mod_eq_of_lt (by omega)]
        omega
      exact this
    rw [hlo]
    have hcoeff : ((2 ^ (k + 1) : ℤ) - 2 * ((x % 2 ^ k : ℕ) : ℤ) + (2 * (a : ℤ) - 1)) =
        2 * (((2 ^ k - x % 2 ^ k + a : ℕ) : ℤ)) - 1 := by
      have h1 : ((2 ^ k - x % 2 ^ k + a : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) - ((x % 2 ^ k : ℕ) : ℤ) + (a : ℤ) := by omega
      rw [h1]; push_cast; rw [pow_succ]; ring
    rwa [hcoeff] at hhz
  · -- branch = true: `a < 2^k`, `r = a < 2^k`
    rw [hbr] at ha hhz hbit
    simp only [↓reduceIte] at ha hhz
    refine ⟨a, by dsimp only [arc, gateArc]; exact ha, ?_⟩
    have hmod_e : (((arc.1 + a) % RING_M : ℕ) : ℤ) ≡
        -((2 ^ k : ℤ) + ((x % 2 ^ k : ℕ) : ℤ)) + (a : ℤ) [ZMOD (RING_M : ℤ)] := by
      dsimp only [arc, gateArc]
      rw [← hbit, hM]
      have hlt : 2 ^ k + x % 2 ^ k < RING_M := by omega
      have h1 : (RING_M - (2 ^ k + x % 2 ^ k) % RING_M) % RING_M = RING_M - (2 ^ k + x % 2 ^ k) := by
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      change (((RING_M - (2 ^ k + x % 2 ^ k) + a) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) =
        (-((2 ^ k : ℤ) + ((x % 2 ^ k : ℕ) : ℤ)) + (a : ℤ)) % (RING_M : ℤ)
      rw [Int.natCast_emod, Int.emod_emod]
      have hsub : ((RING_M - (2 ^ k + x % 2 ^ k) + a : ℕ) : ℤ) =
          (-(((2 ^ k : ℕ) : ℤ) + ((x % 2 ^ k : ℕ) : ℤ)) + (a : ℤ)) + (RING_M : ℤ) := by omega
      rw [hsub]; push_cast; rw [Int.add_emod_right]
    have hcoeff : -(2 ^ (k + 1) : ℤ) - 2 * ((x % 2 ^ k : ℕ) : ℤ) + (2 * (a : ℤ) - 1) ≡
        2 * (((arc.1 + a) % RING_M : ℕ) : ℤ) - 1 [ZMOD (RING_M : ℤ)] := by
      have h2 := (hmod_e.symm.mul_left 2).sub_right 1
      have hring : 2 * (-((2 ^ k : ℤ) + ((x % 2 ^ k : ℕ) : ℤ)) + (a : ℤ)) - 1 =
          -(2 ^ (k + 1) : ℤ) - 2 * ((x % 2 ^ k : ℕ) : ℤ) + (2 * (a : ℤ) - 1) := by
        rw [pow_succ]; ring
      rwa [hring] at h2
    exact hhz.trans ((hcoeff.mul_right _).add_left _)

private theorem odd_coord_ne_of_mod_ne {L e₁ e₂ v₁ v₂ : ℕ} {t : Route}
    (h1 : (v₁ : ℤ) ≡ (t.index L : ℤ) + (2 * (e₁ : ℤ) - 1) * (combRing.X L : ℤ) [ZMOD (RING_M : ℤ)])
    (h2 : (v₂ : ℤ) ≡ (t.index L : ℤ) + (2 * (e₂ : ℤ) - 1) * (combRing.X L : ℤ) [ZMOD (RING_M : ℤ)])
    (hne : e₁ % RING_M ≠ e₂ % RING_M) : v₁ ≠ v₂ := by
  intro heq
  rw [heq] at h1
  have h3 := (h1.symm.trans h2).sub_left (t.index L : ℤ)
  have h4 : (2 * (e₁ : ℤ) - 1) * (combRing.X L : ℤ) ≡ (2 * (e₂ : ℤ) - 1) * (combRing.X L : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    simpa [add_sub_cancel_left] using h3
  have hcop : IsCoprime (combRing.X L : ℤ) (RING_M : ℤ) := by
    have hp : Nat.Prime RING_M := by change Nat.Prime 2203; decide +kernel
    exact Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero _)) (combRing.X_lt _))).symm
  have hdvdX : (RING_M : ℤ) ∣ ((2 * (e₁ : ℤ) - 1) - (2 * (e₂ : ℤ) - 1)) * (combRing.X L : ℤ) := by
    have h := Int.modEq_iff_dvd.mp h4.symm
    rwa [← sub_mul] at h
  have hdvd2 : (RING_M : ℤ) ∣ 2 * ((e₁ : ℤ) - (e₂ : ℤ)) := by
    have h := hcop.symm.dvd_of_dvd_mul_right hdvdX
    rwa [show (2 * (e₁ : ℤ) - 1) - (2 * (e₂ : ℤ) - 1) = 2 * ((e₁ : ℤ) - (e₂ : ℤ)) by ring] at h
  have hcop2 : IsCoprime (2 : ℤ) (RING_M : ℤ) := by
    exact Nat.isCoprime_iff_coprime.mpr (by change Nat.Coprime 2 2203; decide)
  have hdvd : (RING_M : ℤ) ∣ (e₁ : ℤ) - (e₂ : ℤ) := hcop2.symm.dvd_of_dvd_mul_left hdvd2
  have hm : (e₁ : ℤ) % (RING_M : ℤ) = (e₂ : ℤ) % (RING_M : ℤ) := (Int.modEq_iff_dvd.mpr hdvd).symm
  exact hne (by exact_mod_cast hm)

/-- **Gate-Edges Disjointness Theorem on `Route` (`L ≥ 20`, `k₁, k₂ ≤ 9`)**:
    At any calendar layer `L ≥ 20`:
    1. Every `gateEdge` witness at depth `k ≤ 9` is distinct from BOTH `ptParent t L` and `stParent t L`.
    2. For `k₁ ≠ k₂ ≤ 9`, `gateEdge` witnesses from slot `L - k₁` and slot `L - k₂` are disjoint! -/
private theorem gateArc_fst_lt (x k : Nat) : (gateArc x k).1 < Track2GeomNum.M := by
  unfold gateArc
  dsimp only
  cases Nat.beq ((x / 2 ^ k) % 2) 1 <;> exact Nat.mod_lt _ (by decide)

theorem gate_edges_disjoint_direct (t : Route) {L k a : ℕ}
    (hL : 10 ≤ L) (hLk11 : 11 ≤ L - k) (hk : k ≤ 9) (ha : IsGateEdge (t.branch (L - k - 1)) k a) :
    halfPos (L - k) k (t.sibling (L - k - 1)) a ≠ ptParent t L ∧
    halfPos (L - k) k (t.sibling (L - k - 1)) a ≠ stParent t L := by
  let x := routeBits t (L - 10) 10
  have hx : x < 1024 := routeBits_lt t (L - 10) 10
  have hone := checkGateEdgesAll_sound gate_edges_ok hx
  have ⟨hA, _⟩ := checkGateEdgesLoop_sound hone
  have hdisj := hA (9 - k) (by omega) (0, 2) List.mem_cons_self
  rw [show 9 - (9 - k) = k by omega] at hdisj
  obtain ⟨r, hr, hzm⟩ := halfPos_gateArc_zmod t hL hLk11 hk ha
  have hM : Track2GeomNum.M = RING_M := rfl
  have hs_lt : (gateArc x k).1 < Track2GeomNum.M := gateArc_fst_lt x k
  have hne0 := arcDisjoint_sound hs_lt (by decide : 0 < Track2GeomNum.M) hr (by decide : 0 < 2) hdisj
  have hne1 := arcDisjoint_sound hs_lt (by decide : 0 < Track2GeomNum.M) hr (by decide : 1 < 2) hdisj
  rw [hM, Nat.zero_add] at hne0 hne1
  have hXlt : combRing.X L < RING_M := combRing.X_lt L
  have hprev : (prev L (t.index L) : ℤ) ≡ (t.index L : ℤ) + (2 * (0 : ℤ) - 1) * (combRing.X L : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    unfold prev; simpa [sub_eq_add_neg] using subM_zmod (t.index L) (combRing.X L) hXlt
  have hjump : (jump L (t.index L) : ℤ) ≡ (t.index L : ℤ) + (2 * (1 : ℤ) - 1) * (combRing.X L : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    unfold jump; simpa using addM_zmod (t.index L) (combRing.X L)
  have hnp : halfPos (L - k) k (t.sibling (L - k - 1)) a ≠ prev L (t.index L) :=
    odd_coord_ne_of_mod_ne hzm hprev (by simpa [Nat.mod_mod] using hne0)
  have hnj : halfPos (L - k) k (t.sibling (L - k - 1)) a ≠ jump L (t.index L) :=
    odd_coord_ne_of_mod_ne hzm hjump (by simpa [Nat.mod_mod] using hne1)
  unfold ptParent stParent
  cases t.branch L <;> simp [hnp, hnj]

theorem gate_edges_disjoint_slots (t : Route) {L k₁ k₂ a₁ a₂ : ℕ}
    (hL : 10 ≤ L) (hLk₁ : 11 ≤ L - k₁) (hLk₂ : 11 ≤ L - k₂)
    (hk₁ : k₁ ≤ 9) (hk₂ : k₂ ≤ 9) (hne_k : k₁ ≠ k₂)
    (ha₁ : IsGateEdge (t.branch (L - k₁ - 1)) k₁ a₁)
    (ha₂ : IsGateEdge (t.branch (L - k₂ - 1)) k₂ a₂) :
    halfPos (L - k₁) k₁ (t.sibling (L - k₁ - 1)) a₁ ≠
    halfPos (L - k₂) k₂ (t.sibling (L - k₂ - 1)) a₂ := by
  let x := routeBits t (L - 10) 10
  have hx : x < 1024 := routeBits_lt t (L - 10) 10
  have hone := checkGateEdgesAll_sound gate_edges_ok hx
  have ⟨_, hB⟩ := checkGateEdgesLoop_sound hone
  obtain ⟨r₁, hr₁, hzm₁⟩ := halfPos_gateArc_zmod t hL hLk₁ hk₁ ha₁
  obtain ⟨r₂, hr₂, hzm₂⟩ := halfPos_gateArc_zmod t hL hLk₂ hk₂ ha₂
  have hM : Track2GeomNum.M = RING_M := rfl
  have hs₁ : (gateArc x k₁).1 < Track2GeomNum.M := gateArc_fst_lt x k₁
  have hs₂ : (gateArc x k₂).1 < Track2GeomNum.M := gateArc_fst_lt x k₂
  rcases lt_or_gt_of_ne hne_k with hlt | hgt
  · have hdisj := hB (9 - k₂) (9 - k₁) (by omega) (by omega)
    rw [show 9 - (9 - k₂) = k₂ by omega, show 9 - (9 - k₁) = k₁ by omega] at hdisj
    have hne := arcDisjoint_sound hs₂ hs₁ hr₂ hr₁ hdisj
    rw [hM] at hne
    exact (odd_coord_ne_of_mod_ne hzm₂ hzm₁ (by simpa [Nat.mod_mod] using hne)).symm
  · have hdisj := hB (9 - k₁) (9 - k₂) (by omega) (by omega)
    rw [show 9 - (9 - k₁) = k₁ by omega, show 9 - (9 - k₂) = k₂ by omega] at hdisj
    have hne := arcDisjoint_sound hs₁ hs₂ hr₁ hr₂ hdisj
    rw [hM] at hne
    exact odd_coord_ne_of_mod_ne hzm₁ hzm₂ (by simpa [Nat.mod_mod] using hne)

#print axioms direct_offset_from_target
#print axioms halfPos_offset_from_target
#print axioms route_pair_gap_necessary
#print axioms gate_edges_disjoint_direct
#print axioms gate_edges_disjoint_slots

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RouteGap
