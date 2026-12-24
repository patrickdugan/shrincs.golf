import Track2RouteGap

/-!
# Track2ParityDisjoint: Exact `Z/2203Z` Parity-Interval Pair & `j_dir` Contact Disjointness (`GOLD v6`)

Proves the exact `Z/2203Z` parity-interval theorems powering `GOLD v6`:
1. **`pair_parity_disjoint_halfPos`** & **`pair_parity_disjoint_direct`**:
   For two distinct slots `11 ≤ i₁ < i₂`, `k₁ ≤ 9` with `IsGateEdge (t.branch (i₁ - 1)) k₁ a₁`,
   and either an `IsGateEdge` witness at `(i₂, k₂)` (`L₂ = i₂ + k₂`) or a direct hit at `i₂`
   (`r.index i₂ ∈ {t.index i₂, prev i₂ (t.index i₂), jump i₂ (t.index i₂)}`, `L₂ = i₂`),
   with `L₁ = i₁ + k₁ ≠ L₂`:
   - If `L₁ < L₂` (`g = L₂ - L₁ ≥ 1`) and `2^(k₁ + g + 2) + 2^g - 1 < 2203`: IMPOSSIBLE!
   - If `L₁ > L₂` (`g = L₁ - L₂ ≥ 1`) and `2^(k₁ + 2) + 2^g - 1 < 2203`: IMPOSSIBLE!
2. **`j_contact_disjoint_lt`**, **`j_contact_disjoint_eq`**, **`j_contact_disjoint_gt`**:
   A direct-contact donor (`r.index L_c ∈ {t.index L_c, prev L_c (t.index L_c), jump L_c (t.index L_c)}`)
   cannot hit `halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁` (`IsGateEdge`) whenever:
   - `10 ≤ L_c < i₁` and `g = (i₁ + k₁) - L_c ≤ 9` (`3 * 2^g - 1 < 2203`),
   - `11 ≤ i₁ = L_c` and `1 ≤ k₁ ≤ 8` (`5 * 2^k₁ - 1 < 2203`),
   - `11 ≤ i₁ < L_c` and `L₁ ≠ L_c` with `pair_parity` bound `< 2203` (all `k₁ ≤ 8`, and `k₁ = 9` for `L_c ≥ i₁ + 2`).
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2ParityDisjoint

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2GeomNum
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingGeom
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Witness
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventB
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingSil
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RouteGap

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Pure Integer Modular Contradiction Helpers -/

private theorem ne_zmod_of_pos_abs_lt {d w : ℤ}
    (hne : d ≠ w) (hlt : |d - w| < (RING_M : ℤ)) :
    ¬ (d ≡ w [ZMOD (RING_M : ℤ)]) := by
  intro hmod
  have hdvd : (RING_M : ℤ) ∣ (d - w) := Int.modEq_iff_dvd.mp hmod.symm
  have hpos : (0 : ℤ) < |d - w| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdvd_abs : (RING_M : ℤ) ∣ |d - w| := by
    rcases abs_choice (d - w) with h | h <;> rw [h]
    · exact hdvd
    · exact dvd_neg.mpr hdvd
  have hge : (RING_M : ℤ) ≤ |d - w| := Int.le_of_dvd hpos hdvd_abs
  linarith

private theorem ne_zmod_of_even_odd_abs_lt {d w : ℤ}
    (hde : d % 2 = 0) (hwo : w % 2 ≠ 0) (hlt : |d - w| < (RING_M : ℤ)) :
    ¬ (d ≡ w [ZMOD (RING_M : ℤ)]) :=
  ne_zmod_of_pos_abs_lt (fun h => hwo (h ▸ hde)) hlt

/-- Pure integer lemma for `L₁ < L₂` (`g = L₂ - L₁ ≥ 1`):
    `d` lies in `[2^(k₁+g+1) + 2^g, 2^(k₁+g+2) + 2^g - 2]` (`b = false`) or
    `[-2^(k₁+g+1) - 2^g, -2^g - 2]` (`b = true`), while `w ∈ [-1, 2^(k₁+g+1) - 1]`. -/
theorem pair_lt_int_ne_mod {k₁ g a₁ u : ℕ} {b : Bool} {w : ℤ}
    (hg : 1 ≤ g) (hu : u < 2 ^ g) (ha : IsGateEdge b k₁ a₁)
    (hwlo : -1 ≤ w) (hwhi : w ≤ (2 ^ (k₁ + g + 1) : ℤ) - 1)
    (hlt : (2 ^ (k₁ + g + 2) : ℤ) + (2 ^ g : ℤ) - 1 < (RING_M : ℤ)) :
    let d : ℤ := (if b then -(2 ^ (k₁ + g + 1) : ℤ) else (2 ^ (k₁ + g + 1) : ℤ)) +
                 (2 * (a₁ : ℤ) - 1) * (2 ^ g : ℤ) + 2 * (u : ℤ)
    ¬ (d ≡ w [ZMOD (RING_M : ℤ)]) := by
  intro d
  have h2g_pos : (2 : ℤ) ≤ (2 ^ g : ℤ) := by
    have : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg
    exact_mod_cast this
  have h2u : 2 * (u : ℤ) ≤ (2 ^ (g + 1) : ℤ) - 2 := by
    have h1 : (u : ℤ) + 1 ≤ (2 ^ g : ℤ) := by exact_mod_cast hu
    have h2 : (2 ^ (g + 1) : ℤ) = 2 * (2 ^ g : ℤ) := by rw [pow_succ]; ring
    linarith
  have hpow_g1 : (2 ^ (g + 1) : ℤ) = 2 * (2 ^ g : ℤ) := by rw [pow_succ]; ring
  have hpow_kg1 : (2 ^ (k₁ + 1) : ℤ) * (2 ^ g : ℤ) = (2 ^ (k₁ + g + 1) : ℤ) := by
    rw [← pow_add, show k₁ + 1 + g = k₁ + g + 1 by omega]
  have hpow_kg2 : (2 ^ (k₁ + g + 2) : ℤ) = 2 * (2 ^ (k₁ + g + 1) : ℤ) := by rw [pow_succ]; ring
  unfold IsGateEdge at ha
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha d ⊢
    have ha_lo : (1 : ℤ) ≤ 2 * (a₁ : ℤ) - 1 := by omega
    have ha_hi : 2 * (a₁ : ℤ) - 1 ≤ (2 ^ (k₁ + 1) : ℤ) - 1 := by
      have h1 : (a₁ : ℤ) ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast ha.2
      have h2 : (2 ^ (k₁ + 1) : ℤ) = 2 * (2 ^ k₁ : ℤ) := by rw [pow_succ]; ring
      linarith
    have hm_lo : (2 ^ g : ℤ) ≤ (2 * (a₁ : ℤ) - 1) * (2 ^ g : ℤ) := by
      nlinarith
    have hm_hi : (2 * (a₁ : ℤ) - 1) * (2 ^ g : ℤ) ≤ (2 ^ (k₁ + g + 1) : ℤ) - (2 ^ g : ℤ) := by
      have := mul_le_mul_of_nonneg_right ha_hi (by positivity : (0 : ℤ) ≤ 2 ^ g)
      linarith
    have hd_lo : (2 ^ (k₁ + g + 1) : ℤ) + (2 ^ g : ℤ) ≤ d := by
      dsimp only [d]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have hd_hi : d ≤ (2 ^ (k₁ + g + 2) : ℤ) + (2 ^ g : ℤ) - 2 := by
      dsimp only [d]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have hne : d ≠ w := by linarith
    have habs : |d - w| < (RING_M : ℤ) := by rw [abs_lt]; constructor <;> linarith
    exact ne_zmod_of_pos_abs_lt hne habs
  · simp only [↓reduceIte] at ha d ⊢
    have ha_lo : (-1 : ℤ) ≤ 2 * (a₁ : ℤ) - 1 := by omega
    have ha_hi : 2 * (a₁ : ℤ) - 1 ≤ (2 ^ (k₁ + 1) : ℤ) - 3 := by
      have h1 : (a₁ : ℤ) + 1 ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast ha
      have h2 : (2 ^ (k₁ + 1) : ℤ) = 2 * (2 ^ k₁ : ℤ) := by rw [pow_succ]; ring
      linarith
    have hm_lo : -(2 ^ g : ℤ) ≤ (2 * (a₁ : ℤ) - 1) * (2 ^ g : ℤ) := by nlinarith
    have hm_hi : (2 * (a₁ : ℤ) - 1) * (2 ^ g : ℤ) ≤ (2 ^ (k₁ + g + 1) : ℤ) - 3 * (2 ^ g : ℤ) := by
      have := mul_le_mul_of_nonneg_right ha_hi (by positivity : (0 : ℤ) ≤ 2 ^ g)
      linarith
    have hd_lo : -(2 ^ (k₁ + g + 1) : ℤ) - (2 ^ g : ℤ) ≤ d := by
      dsimp only [d]; simp only [↓reduceIte]; linarith
    have hd_hi : d ≤ -(2 ^ g : ℤ) - 2 := by
      dsimp only [d]; simp only [↓reduceIte]; linarith
    have hne : d ≠ w := by linarith
    have habs : |d - w| < (RING_M : ℤ) := by rw [abs_lt]; constructor <;> linarith
    exact ne_zmod_of_pos_abs_lt hne habs

/-- Pure integer lemma for `L₁ > L₂` (`g = L₁ - L₂ ≥ 1`):
    `d = w₂ * 2^g + 2*u` is EVEN in `[-2^g, 2^(k₁+1) + 2^g - 2]`, while
    `w₁` (`IsGateEdge`) is ODD in `[2^(k₁+1) + 1, 2^(k₁+2) - 1]` (`b = false`) or
    `[-2^(k₁+1) - 1, -3]` (`b = true`). -/
theorem pair_gt_int_ne_mod {k₁ g a₁ u : ℕ} {b : Bool} {w₂ : ℤ}
    (hg : 1 ≤ g) (hgk : g ≤ k₁) (hu : u < 2 ^ g) (ha : IsGateEdge b k₁ a₁)
    (hwlo : -1 ≤ w₂) (hwhi : w₂ ≤ (2 ^ (k₁ - g + 1) : ℤ) - 1)
    (hlt : (2 ^ (k₁ + 2) : ℤ) + (2 ^ g : ℤ) - 1 < (RING_M : ℤ)) :
    let d : ℤ := w₂ * (2 ^ g : ℤ) + 2 * (u : ℤ)
    let w₁ : ℤ := (if b then -(2 ^ (k₁ + 1) : ℤ) else (2 ^ (k₁ + 1) : ℤ)) + (2 * (a₁ : ℤ) - 1)
    ¬ (d ≡ w₁ [ZMOD (RING_M : ℤ)]) := by
  intro d w₁
  have h2g_even : ((2 ^ g : ℤ)) % 2 = 0 := by
    have : g = (g - 1) + 1 := by omega
    rw [this, pow_succ]; omega
  have hd_even : d % 2 = 0 := by
    dsimp only [d]
    have hmul : (w₂ * (2 ^ g : ℤ)) % 2 = 0 := by
      rw [Int.mul_emod, h2g_even, mul_zero, Int.zero_emod]
    omega
  have hw_odd : w₁ % 2 ≠ 0 := by
    dsimp only [w₁]
    have h2k : ((2 ^ (k₁ + 1) : ℤ)) % 2 = 0 := by rw [pow_succ]; omega
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have h2u : 2 * (u : ℤ) ≤ 2 * (2 ^ g : ℤ) - 2 := by
    have h1 : (u : ℤ) + 1 ≤ (2 ^ g : ℤ) := by exact_mod_cast hu
    linarith
  have hpow_kg : (2 ^ (k₁ - g + 1) : ℤ) * (2 ^ g : ℤ) = (2 ^ (k₁ + 1) : ℤ) := by
    rw [← pow_add, show k₁ - g + 1 + g = k₁ + 1 by omega]
  have hd_lo : -(2 ^ g : ℤ) ≤ d := by
    have h1 : -(2 ^ g : ℤ) ≤ w₂ * (2 ^ g : ℤ) := by nlinarith [show (0 : ℤ) ≤ 2 ^ g by positivity]
    dsimp only [d]; linarith
  have hd_hi : d ≤ (2 ^ (k₁ + 1) : ℤ) + (2 ^ g : ℤ) - 2 := by
    have h1 : w₂ * (2 ^ g : ℤ) ≤ (2 ^ (k₁ + 1) : ℤ) - (2 ^ g : ℤ) := by
      have := mul_le_mul_of_nonneg_right hwhi (by positivity : (0 : ℤ) ≤ 2 ^ g)
      linarith
    dsimp only [d]; linarith
  have h2k1 : (2 ^ (k₁ + 1) : ℤ) = 2 * (2 ^ k₁ : ℤ) := by rw [pow_succ]; ring
  have h2k2 : (2 ^ (k₁ + 2) : ℤ) = 2 * (2 ^ (k₁ + 1) : ℤ) := by rw [pow_succ]; ring
  have h2g_pos : (0 : ℤ) ≤ (2 ^ g : ℤ) := by positivity
  have h2k_pos : (1 : ℤ) ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  unfold IsGateEdge at ha
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha w₁ ⊢
    have ha_hi : (a₁ : ℤ) ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast ha.2
    have ha_lo : (1 : ℤ) ≤ (a₁ : ℤ) := by exact_mod_cast ha.1
    have hw_lo : (2 ^ (k₁ + 1) : ℤ) + 1 ≤ w₁ := by
      dsimp only [w₁]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have hw_hi : w₁ ≤ (2 ^ (k₁ + 2) : ℤ) - 1 := by
      dsimp only [w₁]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have habs : |d - w₁| < (RING_M : ℤ) := by rw [abs_lt]; constructor <;> linarith
    exact ne_zmod_of_even_odd_abs_lt hd_even hw_odd habs
  · simp only [↓reduceIte] at ha w₁ ⊢
    have ha_hi : (a₁ : ℤ) + 1 ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast ha
    have hw_lo : -(2 ^ (k₁ + 1) : ℤ) - 1 ≤ w₁ := by
      dsimp only [w₁]; simp only [↓reduceIte]; linarith
    have hw_hi : w₁ ≤ -3 := by
      dsimp only [w₁]; simp only [↓reduceIte]; linarith
    have habs : |d - w₁| < (RING_M : ℤ) := by rw [abs_lt]; constructor <;> linarith
    exact ne_zmod_of_even_odd_abs_lt hd_even hw_odd habs

/-- Pure integer lemma for `j_dir` contact with `L_c < i₁` (`g = (i₁ + k₁) - L_c ≤ 9`):
    `d = c * 2^g + 2*u` (`c ∈ {-1, 0, 1}`, `u < 2^g`) is EVEN in `[-2^g, 3*2^g - 2]`,
    while `w = T * 2^(k₁+1) + (2*a₁ - 1)` (`T < 2^(g - k₁)`, `a₁ ≤ 2^k₁`) is ODD in `[-1, 2^(g+1) - 1]`,
    so `|d - w| ≤ 3 * 2^g - 1 ≤ 1535 < 2203`. -/
theorem j_contact_lt_int_ne_mod {g k₁ T a₁ u : ℕ} {c : ℤ}
    (hg1 : 1 ≤ g) (hg9 : g ≤ 9) (hk : k₁ ≤ g)
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1) (hu : u < 2 ^ g)
    (hT : T < 2 ^ (g - k₁)) (ha : a₁ ≤ 2 ^ k₁) :
    let d : ℤ := c * (2 ^ g : ℤ) + 2 * (u : ℤ)
    let w : ℤ := (T : ℤ) * (2 ^ (k₁ + 1) : ℤ) + (2 * (a₁ : ℤ) - 1)
    ¬ (d ≡ w [ZMOD (RING_M : ℤ)]) := by
  intro d w
  have h2g_le : (2 ^ g : ℤ) ≤ 512 := by
    have : 2 ^ g ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hg9
    exact_mod_cast this
  have h2g_even : ((2 ^ g : ℤ)) % 2 = 0 := by
    have : g = (g - 1) + 1 := by omega
    rw [this, pow_succ]; omega
  have hd_even : d % 2 = 0 := by
    dsimp only [d]
    have hmul : (c * (2 ^ g : ℤ)) % 2 = 0 := by
      rw [Int.mul_emod, h2g_even, mul_zero, Int.zero_emod]
    omega
  have hw_odd : w % 2 ≠ 0 := by
    dsimp only [w]
    have h2k : ((2 ^ (k₁ + 1) : ℤ)) % 2 = 0 := by rw [pow_succ]; omega
    have hmul : ((T : ℤ) * (2 ^ (k₁ + 1) : ℤ)) % 2 = 0 := by
      rw [Int.mul_emod, h2k, mul_zero, Int.zero_emod]
    omega
  have h2u : 2 * (u : ℤ) ≤ 2 * (2 ^ g : ℤ) - 2 := by
    have h1 : (u : ℤ) + 1 ≤ (2 ^ g : ℤ) := by exact_mod_cast hu
    linarith
  have hd_lo : -(2 ^ g : ℤ) ≤ d := by
    have : -(2 ^ g : ℤ) ≤ c * (2 ^ g : ℤ) := by nlinarith [show (0 : ℤ) ≤ 2 ^ g by positivity]
    dsimp only [d]; linarith
  have hd_hi : d ≤ 3 * (2 ^ g : ℤ) - 2 := by
    have : c * (2 ^ g : ℤ) ≤ (2 ^ g : ℤ) := by nlinarith [show (0 : ℤ) ≤ 2 ^ g by positivity]
    dsimp only [d]; linarith
  have hT_mul : (T : ℤ) * (2 ^ (k₁ + 1) : ℤ) ≤ (2 ^ (g + 1) : ℤ) - (2 ^ (k₁ + 1) : ℤ) := by
    have h1 : (T : ℤ) + 1 ≤ (2 ^ (g - k₁) : ℤ) := by exact_mod_cast hT
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ 2 ^ (k₁ + 1))
    have h3 : (2 ^ (g - k₁) : ℤ) * (2 ^ (k₁ + 1) : ℤ) = (2 ^ (g + 1) : ℤ) := by
      rw [← pow_add, show g - k₁ + (k₁ + 1) = g + 1 by omega]
    linarith
  have ha_mul : 2 * (a₁ : ℤ) - 1 ≤ (2 ^ (k₁ + 1) : ℤ) - 1 := by
    have h1 : (a₁ : ℤ) ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast ha
    have h2 : (2 ^ (k₁ + 1) : ℤ) = 2 * (2 ^ k₁ : ℤ) := by rw [pow_succ]; ring
    linarith
  have h2g1 : (2 ^ (g + 1) : ℤ) = 2 * (2 ^ g : ℤ) := by rw [pow_succ]; ring
  have hw_lo : -1 ≤ w := by
    have : (0 : ℤ) ≤ (T : ℤ) * (2 ^ (k₁ + 1) : ℤ) := by positivity
    dsimp only [w]; linarith
  have hw_hi : w ≤ 2 * (2 ^ g : ℤ) - 1 := by dsimp only [w]; linarith
  have hM : (RING_M : ℤ) = 2203 := rfl
  have habs : |d - w| < (RING_M : ℤ) := by rw [abs_lt]; constructor <;> linarith
  exact ne_zmod_of_even_odd_abs_lt hd_even hw_odd habs

/-- Pure integer lemma for `j_dir` contact with `L_c = i₁` (`1 ≤ k₁ ≤ 8`):
    `d = c * 2^k₁ + 2*u` is EVEN in `[-2^k₁, 3*2^k₁ - 2]`, while
    `w = ±2^(k₁+1) + (2*a₁ - 1)` is ODD in `[-2^(k₁+1) - 1, 2^(k₁+2) - 1]`,
    so `|d - w| ≤ 5 * 2^k₁ - 1 ≤ 1279 < 2203`. -/
theorem j_contact_eq_int_ne_mod {k₁ a₁ u : ℕ} {b : Bool} {c : ℤ}
    (hk1 : 1 ≤ k₁) (hk8 : k₁ ≤ 8) (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1)
    (hu : u < 2 ^ k₁) (ha : a₁ ≤ 2 ^ k₁) :
    let d : ℤ := c * (2 ^ k₁ : ℤ) + 2 * (u : ℤ)
    let w : ℤ := (if b then -(2 ^ (k₁ + 1) : ℤ) else (2 ^ (k₁ + 1) : ℤ)) + (2 * (a₁ : ℤ) - 1)
    ¬ (d ≡ w [ZMOD (RING_M : ℤ)]) := by
  intro d w
  have h2k_le : (2 ^ k₁ : ℤ) ≤ 256 := by
    have : 2 ^ k₁ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8
    exact_mod_cast this
  have h2k_even : ((2 ^ k₁ : ℤ)) % 2 = 0 := by
    have : k₁ = (k₁ - 1) + 1 := by omega
    rw [this, pow_succ]; omega
  have hd_even : d % 2 = 0 := by
    dsimp only [d]
    have hmul : (c * (2 ^ k₁ : ℤ)) % 2 = 0 := by
      rw [Int.mul_emod, h2k_even, mul_zero, Int.zero_emod]
    omega
  have hw_odd : w % 2 ≠ 0 := by
    dsimp only [w]
    have h2k1 : ((2 ^ (k₁ + 1) : ℤ)) % 2 = 0 := by rw [pow_succ]; omega
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have h2u : 2 * (u : ℤ) ≤ 2 * (2 ^ k₁ : ℤ) - 2 := by
    have h1 : (u : ℤ) + 1 ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast hu
    linarith
  have hd_lo : -(2 ^ k₁ : ℤ) ≤ d := by
    have : -(2 ^ k₁ : ℤ) ≤ c * (2 ^ k₁ : ℤ) := by nlinarith [show (0 : ℤ) ≤ 2 ^ k₁ by positivity]
    dsimp only [d]; linarith
  have hd_hi : d ≤ 3 * (2 ^ k₁ : ℤ) - 2 := by
    have : c * (2 ^ k₁ : ℤ) ≤ (2 ^ k₁ : ℤ) := by nlinarith [show (0 : ℤ) ≤ 2 ^ k₁ by positivity]
    dsimp only [d]; linarith
  have h2k1 : (2 ^ (k₁ + 1) : ℤ) = 2 * (2 ^ k₁ : ℤ) := by rw [pow_succ]; ring
  have ha_hi : (a₁ : ℤ) ≤ (2 ^ k₁ : ℤ) := by exact_mod_cast ha
  have hw_lo : -2 * (2 ^ k₁ : ℤ) - 1 ≤ w := by
    dsimp only [w]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hw_hi : w ≤ 4 * (2 ^ k₁ : ℤ) - 1 := by
    dsimp only [w]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hM : (RING_M : ℤ) = 2203 := rfl
  have habs : |d - w| < (RING_M : ℤ) := by rw [abs_lt]; constructor <;> linarith
  exact ne_zmod_of_even_odd_abs_lt hd_even hw_odd habs

/-! ### 2. Lifting Coordinates to `Route` (`IsDirectHit`, `halfPos`, `dest`) -/

/-- Direct contact predicate at layer `L`: `v ∈ {t.index L, prev L (t.index L), jump L (t.index L)}`. -/
def IsDirectHit (t : Route) (L v : ℕ) : Prop :=
  v = t.index L ∨ v = prev L (t.index L) ∨ v = jump L (t.index L)

theorem ptParent_isDirectHit (t : Route) (L : ℕ) : IsDirectHit t L (ptParent t L) := by
  unfold IsDirectHit ptParent; cases t.branch L <;> simp

theorem stParent_isDirectHit (t : Route) (L : ℕ) : IsDirectHit t L (stParent t L) := by
  unfold IsDirectHit stParent; cases t.branch L <;> simp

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
  simpa using mulM_zmod (2 ^ g) (combRing.X (l + g))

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
    simpa [mul_comm, mul_left_comm, mul_assoc] using h3.mul_left (u : ℤ)
  exact h1.trans ((h2.trans h4).add_left (v₀ : ℤ))

private theorem route_index_dest_zmod (r : Route) {l₁ l₂ : ℕ} (hl₁ : 10 ≤ l₁) (hle : l₁ ≤ l₂) :
    let g := l₂ - l₁
    let u := routeBits r l₁ g
    (r.index l₂ : ℤ) ≡ (r.index l₁ : ℤ) + 2 * (u : ℤ) * (combRing.X l₂ : ℤ) [ZMOD (RING_M : ℤ)] := by
  intro g u
  have heq : l₁ + g = l₂ := by omega
  have hr := route_index_eq_dest r hl₁ g
  rw [heq] at hr
  rw [hr]
  by_cases hg0 : g = 0
  · have hl : l₂ = l₁ := by omega
    have hlt : r.index l₁ < RING_M := index_lt r l₁
    have hdz : dest l₁ 0 0 (r.index l₁) = r.index l₁ := by
      unfold dest GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
      have hM : combRing.M = RING_M := rfl
      simp [hM, Nat.mod_eq_of_lt hlt]
    have hu0 : u = 0 := by dsimp only [u]; rw [hg0]; rfl
    have hrb0 : routeBits r l₁ 0 = 0 := rfl
    rw [hg0, hu0, hrb0, hdz]; simp
  · have hdz := dest_zmod l₁ g u (r.index l₁) (by omega)
    rwa [heq] at hdz

private theorem cancel_X_zmod {L v₀ : ℕ} {a b : ℤ}
    (h : (v₀ : ℤ) + a * (combRing.X L : ℤ) ≡ (v₀ : ℤ) + b * (combRing.X L : ℤ) [ZMOD (RING_M : ℤ)]) :
    a ≡ b [ZMOD (RING_M : ℤ)] := by
  have h1 : a * (combRing.X L : ℤ) ≡ b * (combRing.X L : ℤ) [ZMOD (RING_M : ℤ)] := by
    simpa [add_sub_cancel_left] using h.sub_left (v₀ : ℤ)
  have hcop : IsCoprime (combRing.X L : ℤ) (RING_M : ℤ) := by
    have hp : Nat.Prime RING_M := by change Nat.Prime 2203; decide +kernel
    exact Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero _)) (combRing.X_lt _))).symm
  have hdvdX : (RING_M : ℤ) ∣ (a - b) * (combRing.X L : ℤ) := by
    have hd := Int.modEq_iff_dvd.mp h1.symm
    rwa [← sub_mul] at hd
  exact (Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_right hdvdX)).symm

/-- Offset of `halfPos i k (t.sibling (i - 1)) a` from `t.index i` in units of `X (i + k)`. -/
private theorem halfPos_zmod_from_i (t : Route) {i k a : ℕ} (hi : 11 ≤ i) :
    (halfPos i k (t.sibling (i - 1)) a : ℤ) ≡
      (t.index i : ℤ) +
        ((if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) + (2 * (a : ℤ) - 1)) *
          (combRing.X (i + k) : ℤ) [ZMOD (RING_M : ℤ)] := by
  have h1 := halfPos_zmod_target t (i := i) (k := k) (a := a) hi
  have h2 := route_index_dest_zmod t (by omega : 10 ≤ i) (by omega : i ≤ i + k)
  have hsub : i + k - i = k := by omega
  rw [hsub] at h2
  have h3 := h1.trans (h2.add_right _)
  have hring : (t.index i : ℤ) + 2 * ((routeBits t i k : ℕ) : ℤ) * (combRing.X (i + k) : ℤ) +
      ((if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) -
        2 * ((routeBits t i k : ℕ) : ℤ) + (2 * (a : ℤ) - 1)) * (combRing.X (i + k) : ℤ) =
      (t.index i : ℤ) +
        ((if t.branch (i - 1) then -(2 ^ (k + 1) : ℤ) else (2 ^ (k + 1) : ℤ)) + (2 * (a : ℤ) - 1)) *
          (combRing.X (i + k) : ℤ) := by ring
  rwa [hring] at h3

/-- Offset of a witness at slot `i₂ > i₁` (`halfPos` with `IsGateEdge`, or `IsDirectHit`)
    relative to `t.index i₁` in units of `X L₂`: ALWAYS lies in `[-1, 2^(L₂ - i₁ + 1) - 1]`! -/
private theorem later_halfPos_offset (t : Route) {i₁ i₂ k₂ a₂ : ℕ}
    (hi₁ : 10 ≤ i₁) (hlt : i₁ < i₂) (ha₂ : IsGateEdge (t.branch (i₂ - 1)) k₂ a₂) :
    ∃ w : ℤ, -1 ≤ w ∧ w ≤ (2 ^ (i₂ + k₂ - i₁ + 1) : ℤ) - 1 ∧
      (halfPos i₂ k₂ (t.sibling (i₂ - 1)) a₂ : ℤ) ≡
        (t.index i₁ : ℤ) + w * (combRing.X (i₂ + k₂) : ℤ) [ZMOD (RING_M : ℤ)] := by
  let di := i₂ - i₁
  have hdi : 1 ≤ di := by omega
  have hti2m1 := route_index_dest_zmod t hi₁ (by omega : i₁ ≤ i₂ - 1)
  have hsub1 : i₂ - 1 - i₁ = di - 1 := by omega
  rw [hsub1] at hti2m1
  let T_hi := routeBits t i₁ (di - 1)
  have hThi : T_hi < 2 ^ (di - 1) := routeBits_lt t i₁ (di - 1)
  let T := 2 * T_hi + (!t.branch (i₂ - 1)).toNat
  have hT : T < 2 ^ di := by
    have hpow : 2 ^ di = 2 * 2 ^ (di - 1) := by
      conv_lhs => rw [show di = (di - 1) + 1 by omega]
      rw [pow_succ']
    have hb : (!t.branch (i₂ - 1)).toNat ≤ 1 := by cases t.branch (i₂ - 1) <;> decide
    omega
  -- `t.sibling (i₂ - 1) = child (i₂ - 1) (t.index (i₂ - 1)) (!t.branch (i₂ - 1))`
  have hsib : (t.sibling (i₂ - 1) : ℤ) ≡
      (t.index (i₂ - 1) : ℤ) + ((!t.branch (i₂ - 1)).toNat : ℤ) * (combRing.X (i₂ - 1) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    have hcr := child_ring (by omega : 10 ≤ i₂ - 1) (index_lt t (i₂ - 1))
    change (child (i₂ - 1) (t.index (i₂ - 1)) (!t.branch (i₂ - 1)) : ℤ) ≡ _ [ZMOD (RING_M : ℤ)]
    cases !t.branch (i₂ - 1)
    · simp only [hcr.1, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]; rfl
    · simp only [hcr.2, Bool.toNat_true, Nat.cast_one, one_mul]; exact addM_zmod _ _
  have hX : (combRing.X (i₂ - 1) : ℤ) ≡ (2 ^ (k₂ + 1) : ℤ) * (combRing.X (i₂ + k₂) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    have heq : (i₂ - 1) + (k₂ + 1) = i₂ + k₂ := by omega
    have hz := X_pow_zmod (i₂ - 1) (k₂ + 1)
    rwa [heq] at hz
  have hsib_i1 : (t.sibling (i₂ - 1) : ℤ) ≡
      (t.index i₁ : ℤ) + ((T : ℤ) * (2 ^ (k₂ + 1) : ℤ)) * (combRing.X (i₂ + k₂) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    have h1 := hsib.trans (hti2m1.add_right _)
    have h2 : (t.index i₁ : ℤ) + 2 * (T_hi : ℤ) * (combRing.X (i₂ - 1) : ℤ) +
        ((!t.branch (i₂ - 1)).toNat : ℤ) * (combRing.X (i₂ - 1) : ℤ) =
        (t.index i₁ : ℤ) + (T : ℤ) * (combRing.X (i₂ - 1) : ℤ) := by
      dsimp only [T]; push_cast; ring
    rw [h2] at h1
    have h3 := (hX.mul_left (T : ℤ)).add_left (t.index i₁ : ℤ)
    have h4 : (t.index i₁ : ℤ) + (T : ℤ) * ((2 ^ (k₂ + 1) : ℤ) * (combRing.X (i₂ + k₂) : ℤ)) =
        (t.index i₁ : ℤ) + ((T : ℤ) * (2 ^ (k₂ + 1) : ℤ)) * (combRing.X (i₂ + k₂) : ℤ) := by ring
    rw [h4] at h3
    exact h1.trans h3
  have hhp : (halfPos i₂ k₂ (t.sibling (i₂ - 1)) a₂ : ℤ) ≡
      (t.sibling (i₂ - 1) : ℤ) + (2 * (a₂ : ℤ) - 1) * (combRing.X (i₂ + k₂) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    unfold halfPos
    have h1 := addM_zmod (t.sibling (i₂ - 1)) (combRing.mulM ((2 * a₂ + RING_M - 1) % RING_M) (combRing.X (i₂ + k₂)))
    have h2 := mulM_zmod ((2 * a₂ + RING_M - 1) % RING_M) (combRing.X (i₂ + k₂))
    have h3 : (((2 * a₂ + RING_M - 1) % RING_M : ℕ) : ℤ) ≡ 2 * (a₂ : ℤ) - 1 [ZMOD (RING_M : ℤ)] := by
      have hM : (RING_M : ℕ) = 2203 := rfl
      have hsub : ((2 * a₂ + RING_M - 1 : ℕ) : ℤ) = (2 * (a₂ : ℤ) - 1) + (RING_M : ℤ) := by omega
      change (((2 * a₂ + RING_M - 1) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) = (2 * (a₂ : ℤ) - 1) % (RING_M : ℤ)
      rw [Int.natCast_emod, Int.emod_emod, hsub, Int.add_emod_right]
    exact h1.trans ((h2.trans (h3.mul_right _)).add_left _)
  refine ⟨(T : ℤ) * (2 ^ (k₂ + 1) : ℤ) + (2 * (a₂ : ℤ) - 1), ?_, ?_, ?_⟩
  · have : (0 : ℤ) ≤ (T : ℤ) * (2 ^ (k₂ + 1) : ℤ) := by positivity
    linarith
  · have ha_le : a₂ ≤ 2 ^ k₂ := by
      unfold IsGateEdge at ha₂
      cases hbr : t.branch (i₂ - 1) <;> rw [hbr] at ha₂ <;> simp at ha₂ <;> omega
    have hT_mul : (T : ℤ) * (2 ^ (k₂ + 1) : ℤ) ≤ (2 ^ (i₂ + k₂ - i₁ + 1) : ℤ) - (2 ^ (k₂ + 1) : ℤ) := by
      have h1 : (T : ℤ) + 1 ≤ (2 ^ di : ℤ) := by exact_mod_cast hT
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ 2 ^ (k₂ + 1))
      have h3 : (2 ^ di : ℤ) * (2 ^ (k₂ + 1) : ℤ) = (2 ^ (i₂ + k₂ - i₁ + 1) : ℤ) := by
        rw [← pow_add, show di + (k₂ + 1) = i₂ + k₂ - i₁ + 1 by omega]
      linarith
    have ha_mul : 2 * (a₂ : ℤ) - 1 ≤ (2 ^ (k₂ + 1) : ℤ) - 1 := by
      have h1 : (a₂ : ℤ) ≤ (2 ^ k₂ : ℤ) := by exact_mod_cast ha_le
      have h2 : (2 ^ (k₂ + 1) : ℤ) = 2 * (2 ^ k₂ : ℤ) := by rw [pow_succ]; ring
      linarith
    linarith
  · have hcomb := hhp.trans (hsib_i1.add_right _)
    have hring : (t.index i₁ : ℤ) + (T : ℤ) * (2 ^ (k₂ + 1) : ℤ) * (combRing.X (i₂ + k₂) : ℤ) +
        (2 * (a₂ : ℤ) - 1) * (combRing.X (i₂ + k₂) : ℤ) =
        (t.index i₁ : ℤ) + ((T : ℤ) * (2 ^ (k₂ + 1) : ℤ) + (2 * (a₂ : ℤ) - 1)) * (combRing.X (i₂ + k₂) : ℤ) := by
      ring
    rwa [hring] at hcomb

private theorem later_direct_offset (t : Route) {i₁ i₂ v : ℕ}
    (hi₁ : 10 ≤ i₁) (hlt : i₁ < i₂) (hv : IsDirectHit t i₂ v) :
    ∃ w : ℤ, -1 ≤ w ∧ w ≤ (2 ^ (i₂ - i₁ + 1) : ℤ) - 1 ∧
      (v : ℤ) ≡ (t.index i₁ : ℤ) + w * (combRing.X i₂ : ℤ) [ZMOD (RING_M : ℤ)] := by
  have ht := route_index_dest_zmod t hi₁ (by omega : i₁ ≤ i₂)
  let T := routeBits t i₁ (i₂ - i₁)
  have hT : T < 2 ^ (i₂ - i₁) := routeBits_lt t i₁ (i₂ - i₁)
  have h2T : 2 * (T : ℤ) ≤ (2 ^ (i₂ - i₁ + 1) : ℤ) - 2 := by
    have h1 : (T : ℤ) + 1 ≤ (2 ^ (i₂ - i₁) : ℤ) := by exact_mod_cast hT
    have h2 : (2 ^ (i₂ - i₁ + 1) : ℤ) = 2 * (2 ^ (i₂ - i₁) : ℤ) := by rw [pow_succ]; ring
    linarith
  have hXlt : combRing.X i₂ < RING_M := combRing.X_lt i₂
  rcases hv with rfl | rfl | rfl
  · refine ⟨2 * (T : ℤ), by omega, by linarith, ht⟩
  · refine ⟨2 * (T : ℤ) - 1, by omega, by linarith, ?_⟩
    unfold prev
    have h1 := (subM_zmod (t.index i₂) (combRing.X i₂) hXlt).trans (ht.sub_right _)
    have hring : (t.index i₁ : ℤ) + 2 * (T : ℤ) * (combRing.X i₂ : ℤ) - (combRing.X i₂ : ℤ) =
        (t.index i₁ : ℤ) + (2 * (T : ℤ) - 1) * (combRing.X i₂ : ℤ) := by ring
    rwa [hring] at h1
  · refine ⟨2 * (T : ℤ) + 1, by omega, by linarith, ?_⟩
    unfold jump
    have h1 := (addM_zmod (t.index i₂) (combRing.X i₂)).trans (ht.add_right _)
    have hring : (t.index i₁ : ℤ) + 2 * (T : ℤ) * (combRing.X i₂ : ℤ) + (combRing.X i₂ : ℤ) =
        (t.index i₁ : ℤ) + (2 * (T : ℤ) + 1) * (combRing.X i₂ : ℤ) := by ring
    rwa [hring] at h1

/-! ### 3. Main Route-Level Disjointness Theorems -/

/-- Unified core for ANY later witness `v₂` at layer `L₂` whose offset from `t.index i₁`
    lies in `[-1, 2^(L₂ - i₁ + 1) - 1]`: handles BOTH `L₁ < L₂` and `L₁ > L₂`! -/
private theorem pair_parity_core (r t : Route) {i₁ k₁ a₁ L₂ v₂ : ℕ} {w₂ : ℤ}
    (hi₁ : 11 ≤ i₁) (hL₂_gt : i₁ < L₂) (hne_L : i₁ + k₁ ≠ L₂)
    (ha₁ : IsGateEdge (t.branch (i₁ - 1)) k₁ a₁)
    (hwlo : -1 ≤ w₂) (hwhi : w₂ ≤ (2 ^ (L₂ - i₁ + 1) : ℤ) - 1)
    (hv₂ : (v₂ : ℤ) ≡ (t.index i₁ : ℤ) + w₂ * (combRing.X L₂ : ℤ) [ZMOD (RING_M : ℤ)])
    (hr₁ : r.index (i₁ + k₁) = halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁)
    (hr₂ : r.index L₂ = v₂)
    (hbound : if i₁ + k₁ < L₂ then
        (2 ^ (k₁ + (L₂ - (i₁ + k₁)) + 2) : ℤ) + (2 ^ (L₂ - (i₁ + k₁)) : ℤ) - 1 < (RING_M : ℤ)
      else
        (2 ^ (k₁ + 2) : ℤ) + (2 ^ ((i₁ + k₁) - L₂) : ℤ) - 1 < (RING_M : ℤ)) :
    False := by
  have hhp₁ := halfPos_zmod_from_i t (i := i₁) (k := k₁) (a := a₁) hi₁
  rcases lt_or_gt_of_ne hne_L with hlt | hgt
  · -- Case L₁ < L₂ (g = L₂ - L₁ ≥ 1)
    rw [if_pos hlt] at hbound
    let g := L₂ - (i₁ + k₁)
    have hg1 : 1 ≤ g := by omega
    have hr_ev := route_index_dest_zmod r (by omega : 10 ≤ i₁ + k₁) (by omega : i₁ + k₁ ≤ L₂)
    let u := routeBits r (i₁ + k₁) g
    have hu : u < 2 ^ g := routeBits_lt r (i₁ + k₁) g
    have hX : (combRing.X (i₁ + k₁) : ℤ) ≡ (2 ^ g : ℤ) * (combRing.X L₂ : ℤ) [ZMOD (RING_M : ℤ)] := by
      have heq : (i₁ + k₁) + g = L₂ := by omega
      have hz := X_pow_zmod (i₁ + k₁) g
      rwa [heq] at hz
    have hstep1 : (r.index L₂ : ℤ) ≡ (t.index i₁ : ℤ) +
        (((if t.branch (i₁ - 1) then -(2 ^ (k₁ + 1) : ℤ) else (2 ^ (k₁ + 1) : ℤ)) +
          (2 * (a₁ : ℤ) - 1)) * (2 ^ g : ℤ) + 2 * (u : ℤ)) * (combRing.X L₂ : ℤ) [ZMOD (RING_M : ℤ)] := by
      rw [hr₁] at hr_ev
      have h1 := hr_ev.trans (hhp₁.add_right _)
      have h2 := (hX.mul_left ((if t.branch (i₁ - 1) then -(2 ^ (k₁ + 1) : ℤ) else (2 ^ (k₁ + 1) : ℤ)) +
          (2 * (a₁ : ℤ) - 1))).add_left (t.index i₁ : ℤ)
      have h3 := h1.trans (h2.add_right _)
      have hring : (t.index i₁ : ℤ) +
          ((if t.branch (i₁ - 1) then -(2 ^ (k₁ + 1) : ℤ) else (2 ^ (k₁ + 1) : ℤ)) +
            (2 * (a₁ : ℤ) - 1)) * ((2 ^ g : ℤ) * (combRing.X L₂ : ℤ)) +
          2 * (u : ℤ) * (combRing.X L₂ : ℤ) =
          (t.index i₁ : ℤ) +
          (((if t.branch (i₁ - 1) then -(2 ^ (k₁ + 1) : ℤ) else (2 ^ (k₁ + 1) : ℤ)) +
            (2 * (a₁ : ℤ) - 1)) * (2 ^ g : ℤ) + 2 * (u : ℤ)) * (combRing.X L₂ : ℤ) := by ring
      rwa [hring] at h3
    rw [hr₂] at hstep1
    have hmod := cancel_X_zmod (hstep1.symm.trans hv₂)
    have hpow : (2 ^ (k₁ + 1) : ℤ) * (2 ^ g : ℤ) = (2 ^ (k₁ + g + 1) : ℤ) := by
      rw [← pow_add, show k₁ + 1 + g = k₁ + g + 1 by omega]
    have hwhi' : w₂ ≤ (2 ^ (k₁ + g + 1) : ℤ) - 1 := by
      rwa [show L₂ - i₁ + 1 = k₁ + g + 1 by omega] at hwhi
    apply pair_lt_int_ne_mod hg1 hu ha₁ hwlo hwhi' hbound
    have hsimp : ((if t.branch (i₁ - 1) then -(2 ^ (k₁ + 1) : ℤ) else (2 ^ (k₁ + 1) : ℤ)) +
        (2 * (a₁ : ℤ) - 1)) * (2 ^ g : ℤ) + 2 * (u : ℤ) =
        (if t.branch (i₁ - 1) then -(2 ^ (k₁ + g + 1) : ℤ) else (2 ^ (k₁ + g + 1) : ℤ)) +
        (2 * (a₁ : ℤ) - 1) * (2 ^ g : ℤ) + 2 * (u : ℤ) := by
      cases t.branch (i₁ - 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hpow]
    rw [← hsimp]
    exact hmod
  · -- Case L₁ > L₂ (g = L₁ - L₂ ≥ 1)
    rw [if_neg (by omega)] at hbound
    let g := (i₁ + k₁) - L₂
    have hg1 : 1 ≤ g := by omega
    have hgk : g ≤ k₁ := by omega
    have hr_ev := route_index_dest_zmod r (by omega : 10 ≤ L₂) (by omega : L₂ ≤ i₁ + k₁)
    let u := routeBits r L₂ g
    have hu : u < 2 ^ g := routeBits_lt r L₂ g
    have hX : (combRing.X L₂ : ℤ) ≡ (2 ^ g : ℤ) * (combRing.X (i₁ + k₁) : ℤ) [ZMOD (RING_M : ℤ)] := by
      have heq : L₂ + g = i₁ + k₁ := by omega
      have hz := X_pow_zmod L₂ g
      rwa [heq] at hz
    have hstep1 : (r.index (i₁ + k₁) : ℤ) ≡ (t.index i₁ : ℤ) +
        (w₂ * (2 ^ g : ℤ) + 2 * (u : ℤ)) * (combRing.X (i₁ + k₁) : ℤ) [ZMOD (RING_M : ℤ)] := by
      rw [hr₂] at hr_ev
      have h1 := hr_ev.trans (hv₂.add_right _)
      have h2 := (hX.mul_left w₂).add_left (t.index i₁ : ℤ)
      have h3 := h1.trans (h2.add_right _)
      have hring : (t.index i₁ : ℤ) + w₂ * ((2 ^ g : ℤ) * (combRing.X (i₁ + k₁) : ℤ)) +
          2 * (u : ℤ) * (combRing.X (i₁ + k₁) : ℤ) =
          (t.index i₁ : ℤ) + (w₂ * (2 ^ g : ℤ) + 2 * (u : ℤ)) * (combRing.X (i₁ + k₁) : ℤ) := by ring
      rwa [hring] at h3
    rw [hr₁] at hstep1
    have hmod := cancel_X_zmod (hstep1.symm.trans hhp₁)
    have hwhi' : w₂ ≤ (2 ^ (k₁ - g + 1) : ℤ) - 1 := by
      rwa [show L₂ - i₁ + 1 = k₁ - g + 1 by omega] at hwhi
    exact pair_gt_int_ne_mod hg1 hgk hu ha₁ hwlo hwhi' hbound hmod

/-- **Exact `Z/2203Z` Parity-Interval Pair Theorem (`halfPos` × `halfPos`)**:
    For two distinct slots `11 ≤ i₁ < i₂`, `IsGateEdge` witnesses at `(i₁, k₁)` and `(i₂, k₂)`
    with `L₁ = i₁ + k₁ ≠ L₂ = i₂ + k₂`: if the exact parity-interval bound `< 2203`, no route hits both! -/
theorem pair_parity_disjoint_halfPos (r t : Route) {i₁ i₂ k₁ k₂ a₁ a₂ : ℕ}
    (hi₁ : 11 ≤ i₁) (hlt : i₁ < i₂) (hne_L : i₁ + k₁ ≠ i₂ + k₂)
    (ha₁ : IsGateEdge (t.branch (i₁ - 1)) k₁ a₁)
    (ha₂ : IsGateEdge (t.branch (i₂ - 1)) k₂ a₂)
    (hr₁ : r.index (i₁ + k₁) = halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁)
    (hr₂ : r.index (i₂ + k₂) = halfPos i₂ k₂ (t.sibling (i₂ - 1)) a₂)
    (hbound : if i₁ + k₁ < i₂ + k₂ then
        (2 ^ (k₁ + ((i₂ + k₂) - (i₁ + k₁)) + 2) : ℤ) + (2 ^ ((i₂ + k₂) - (i₁ + k₁)) : ℤ) - 1 < (RING_M : ℤ)
      else
        (2 ^ (k₁ + 2) : ℤ) + (2 ^ ((i₁ + k₁) - (i₂ + k₂)) : ℤ) - 1 < (RING_M : ℤ)) :
    False := by
  obtain ⟨w₂, hwlo, hwhi, hv₂⟩ := later_halfPos_offset t (by omega : 10 ≤ i₁) hlt ha₂
  exact pair_parity_core r t hi₁ (by omega) hne_L ha₁ hwlo hwhi hv₂ hr₁ hr₂ hbound

/-- **Exact `Z/2203Z` Parity-Interval Pair Theorem (`halfPos` × `IsDirectHit`)**:
    Covers BOTH `pair_possible_exact(di, k₁, -1)` AND `j_dir` contact with `s_c > s₁` (`L_c > i₁`)! -/
theorem pair_parity_disjoint_direct (r t : Route) {i₁ i₂ k₁ a₁ : ℕ}
    (hi₁ : 11 ≤ i₁) (hlt : i₁ < i₂) (hne_L : i₁ + k₁ ≠ i₂)
    (ha₁ : IsGateEdge (t.branch (i₁ - 1)) k₁ a₁)
    (hr₁ : r.index (i₁ + k₁) = halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁)
    (hr₂ : IsDirectHit t i₂ (r.index i₂))
    (hbound : if i₁ + k₁ < i₂ then
        (2 ^ (k₁ + (i₂ - (i₁ + k₁)) + 2) : ℤ) + (2 ^ (i₂ - (i₁ + k₁)) : ℤ) - 1 < (RING_M : ℤ)
      else
        (2 ^ (k₁ + 2) : ℤ) + (2 ^ ((i₁ + k₁) - i₂) : ℤ) - 1 < (RING_M : ℤ)) :
    False := by
  obtain ⟨w₂, hwlo, hwhi, hv₂⟩ := later_direct_offset t (by omega : 10 ≤ i₁) hlt hr₂
  exact pair_parity_core r t hi₁ hlt hne_L ha₁ hwlo hwhi hv₂ hr₁ rfl hbound

/-- **`j_dir` Contact Disjointness (`L_c < i₁`, `g = (i₁ + k₁) - L_c ≤ 9`)**:
    A direct-contact donor at `10 ≤ L_c < i₁` cannot hit `halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁`
    whenever `(i₁ + k₁) - L_c ≤ 9`! -/
theorem j_contact_disjoint_lt (r t : Route) {L_c i₁ k₁ a₁ : ℕ}
    (hLc : 10 ≤ L_c) (hlt : L_c < i₁) (hg9 : (i₁ + k₁) - L_c ≤ 9) (ha₁ : a₁ ≤ 2 ^ k₁)
    (hr_c : IsDirectHit t L_c (r.index L_c))
    (hr₁ : r.index (i₁ + k₁) = halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁) :
    False := by
  let g := (i₁ + k₁) - L_c
  let delta := i₁ - L_c
  have hg1 : 1 ≤ g := by omega
  have hgk : k₁ ≤ g := by omega
  have hdelta1 : 1 ≤ delta := by omega
  -- 1. `r.index L_c ≡ t.index L_c + c * X L_c` (`c ∈ {-1, 0, 1}`):
  have hXlt : combRing.X L_c < RING_M := combRing.X_lt L_c
  have hc_ex : ∃ c : ℤ, -1 ≤ c ∧ c ≤ 1 ∧
      (r.index L_c : ℤ) ≡ (t.index L_c : ℤ) + c * (combRing.X L_c : ℤ) [ZMOD (RING_M : ℤ)] := by
    rcases hr_c with h0 | h1 | h2
    · exact ⟨0, by omega, by omega, by rw [h0]; simp⟩
    · refine ⟨-1, by omega, by omega, ?_⟩
      rw [h1]; unfold prev; simpa [sub_eq_add_neg] using subM_zmod (t.index L_c) (combRing.X L_c) hXlt
    · refine ⟨1, by omega, by omega, ?_⟩
      rw [h2]; unfold jump; simpa using addM_zmod (t.index L_c) (combRing.X L_c)
  obtain ⟨c, hc_lo, hc_hi, hrc_z⟩ := hc_ex
  -- 2. Evolve `r` from `L_c` to `i₁ + k₁` (`g` steps):
  have hr_ev := route_index_dest_zmod r hLc (by omega : L_c ≤ i₁ + k₁)
  let u := routeBits r L_c g
  have hu : u < 2 ^ g := routeBits_lt r L_c g
  have hXg : (combRing.X L_c : ℤ) ≡ (2 ^ g : ℤ) * (combRing.X (i₁ + k₁) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have heq : L_c + g = i₁ + k₁ := by omega
    have hz := X_pow_zmod L_c g; rwa [heq] at hz
  have hr_norm : (r.index (i₁ + k₁) : ℤ) ≡ (t.index L_c : ℤ) +
      (c * (2 ^ g : ℤ) + 2 * (u : ℤ)) * (combRing.X (i₁ + k₁) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have h1 := hr_ev.trans (hrc_z.add_right _)
    have h2 := (hXg.mul_left c).add_left (t.index L_c : ℤ)
    have h3 := h1.trans (h2.add_right _)
    have hring : (t.index L_c : ℤ) + c * ((2 ^ g : ℤ) * (combRing.X (i₁ + k₁) : ℤ)) +
        2 * (u : ℤ) * (combRing.X (i₁ + k₁) : ℤ) =
        (t.index L_c : ℤ) + (c * (2 ^ g : ℤ) + 2 * (u : ℤ)) * (combRing.X (i₁ + k₁) : ℤ) := by ring
    rwa [hring] at h3
  -- 3. Express `halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁` relative to `t.index L_c`:
  have hti1m1 := route_index_dest_zmod t hLc (by omega : L_c ≤ i₁ - 1)
  have hsub1 : i₁ - 1 - L_c = delta - 1 := by omega
  rw [hsub1] at hti1m1
  let T_hi := routeBits t L_c (delta - 1)
  have hThi : T_hi < 2 ^ (delta - 1) := routeBits_lt t L_c (delta - 1)
  let T := 2 * T_hi + (!t.branch (i₁ - 1)).toNat
  have hT : T < 2 ^ (g - k₁) := by
    have hpow : 2 ^ (g - k₁) = 2 * 2 ^ (delta - 1) := by
      rw [show g - k₁ = (delta - 1) + 1 by omega, pow_succ']
    have hb : (!t.branch (i₁ - 1)).toNat ≤ 1 := by cases t.branch (i₁ - 1) <;> decide
    omega
  have hsib : (t.sibling (i₁ - 1) : ℤ) ≡
      (t.index (i₁ - 1) : ℤ) + ((!t.branch (i₁ - 1)).toNat : ℤ) * (combRing.X (i₁ - 1) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    have hcr := child_ring (by omega : 10 ≤ i₁ - 1) (index_lt t (i₁ - 1))
    change (child (i₁ - 1) (t.index (i₁ - 1)) (!t.branch (i₁ - 1)) : ℤ) ≡ _ [ZMOD (RING_M : ℤ)]
    cases !t.branch (i₁ - 1)
    · simp only [hcr.1, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]; rfl
    · simp only [hcr.2, Bool.toNat_true, Nat.cast_one, one_mul]; exact addM_zmod _ _
  have hXk : (combRing.X (i₁ - 1) : ℤ) ≡ (2 ^ (k₁ + 1) : ℤ) * (combRing.X (i₁ + k₁) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    have heq : (i₁ - 1) + (k₁ + 1) = i₁ + k₁ := by omega
    have hz := X_pow_zmod (i₁ - 1) (k₁ + 1); rwa [heq] at hz
  have hhp_norm : (halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁ : ℤ) ≡ (t.index L_c : ℤ) +
      ((T : ℤ) * (2 ^ (k₁ + 1) : ℤ) + (2 * (a₁ : ℤ) - 1)) * (combRing.X (i₁ + k₁) : ℤ)
      [ZMOD (RING_M : ℤ)] := by
    have h1 := hsib.trans (hti1m1.add_right _)
    have h2 : (t.index L_c : ℤ) + 2 * (T_hi : ℤ) * (combRing.X (i₁ - 1) : ℤ) +
        ((!t.branch (i₁ - 1)).toNat : ℤ) * (combRing.X (i₁ - 1) : ℤ) =
        (t.index L_c : ℤ) + (T : ℤ) * (combRing.X (i₁ - 1) : ℤ) := by
      dsimp only [T]; push_cast; ring
    rw [h2] at h1
    have hsib_Lc : (t.sibling (i₁ - 1) : ℤ) ≡
        (t.index L_c : ℤ) + ((T : ℤ) * (2 ^ (k₁ + 1) : ℤ)) * (combRing.X (i₁ + k₁) : ℤ)
        [ZMOD (RING_M : ℤ)] := by
      have h3 := (hXk.mul_left (T : ℤ)).add_left (t.index L_c : ℤ)
      have h4 : (t.index L_c : ℤ) + (T : ℤ) * ((2 ^ (k₁ + 1) : ℤ) * (combRing.X (i₁ + k₁) : ℤ)) =
          (t.index L_c : ℤ) + ((T : ℤ) * (2 ^ (k₁ + 1) : ℤ)) * (combRing.X (i₁ + k₁) : ℤ) := by ring
      rw [h4] at h3; exact h1.trans h3
    have hhp : (halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁ : ℤ) ≡
        (t.sibling (i₁ - 1) : ℤ) + (2 * (a₁ : ℤ) - 1) * (combRing.X (i₁ + k₁) : ℤ)
        [ZMOD (RING_M : ℤ)] := by
      unfold halfPos
      have h1 := addM_zmod (t.sibling (i₁ - 1)) (combRing.mulM ((2 * a₁ + RING_M - 1) % RING_M) (combRing.X (i₁ + k₁)))
      have h2 := mulM_zmod ((2 * a₁ + RING_M - 1) % RING_M) (combRing.X (i₁ + k₁))
      have h3 : (((2 * a₁ + RING_M - 1) % RING_M : ℕ) : ℤ) ≡ 2 * (a₁ : ℤ) - 1 [ZMOD (RING_M : ℤ)] := by
        have hM : (RING_M : ℕ) = 2203 := rfl
        have hsub : ((2 * a₁ + RING_M - 1 : ℕ) : ℤ) = (2 * (a₁ : ℤ) - 1) + (RING_M : ℤ) := by omega
        change (((2 * a₁ + RING_M - 1) % RING_M : ℕ) : ℤ) % (RING_M : ℤ) = (2 * (a₁ : ℤ) - 1) % (RING_M : ℤ)
        rw [Int.natCast_emod, Int.emod_emod, hsub, Int.add_emod_right]
      exact h1.trans ((h2.trans (h3.mul_right _)).add_left _)
    have hcomb := hhp.trans (hsib_Lc.add_right _)
    have hring : (t.index L_c : ℤ) + (T : ℤ) * (2 ^ (k₁ + 1) : ℤ) * (combRing.X (i₁ + k₁) : ℤ) +
        (2 * (a₁ : ℤ) - 1) * (combRing.X (i₁ + k₁) : ℤ) =
        (t.index L_c : ℤ) + ((T : ℤ) * (2 ^ (k₁ + 1) : ℤ) + (2 * (a₁ : ℤ) - 1)) * (combRing.X (i₁ + k₁) : ℤ) := by
      ring
    rwa [hring] at hcomb
  rw [hr₁] at hr_norm
  exact j_contact_lt_int_ne_mod hg1 hg9 hgk hc_lo hc_hi hu hT ha₁ (cancel_X_zmod (hr_norm.symm.trans hhp_norm))

/-- **`j_dir` Contact Disjointness (`L_c = i₁`, `1 ≤ k₁ ≤ 8`)**:
    A direct-contact donor at `i₁` cannot hit `halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁` for `1 ≤ k₁ ≤ 8`! -/
theorem j_contact_disjoint_eq (r t : Route) {i₁ k₁ a₁ : ℕ}
    (hi₁ : 11 ≤ i₁) (hk1 : 1 ≤ k₁) (hk8 : k₁ ≤ 8) (ha₁ : a₁ ≤ 2 ^ k₁)
    (hr_c : IsDirectHit t i₁ (r.index i₁))
    (hr₁ : r.index (i₁ + k₁) = halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁) :
    False := by
  have hXlt : combRing.X i₁ < RING_M := combRing.X_lt i₁
  have hc_ex : ∃ c : ℤ, -1 ≤ c ∧ c ≤ 1 ∧
      (r.index i₁ : ℤ) ≡ (t.index i₁ : ℤ) + c * (combRing.X i₁ : ℤ) [ZMOD (RING_M : ℤ)] := by
    rcases hr_c with h0 | h1 | h2
    · exact ⟨0, by omega, by omega, by rw [h0]; simp⟩
    · refine ⟨-1, by omega, by omega, ?_⟩
      rw [h1]; unfold prev; simpa [sub_eq_add_neg] using subM_zmod (t.index i₁) (combRing.X i₁) hXlt
    · refine ⟨1, by omega, by omega, ?_⟩
      rw [h2]; unfold jump; simpa using addM_zmod (t.index i₁) (combRing.X i₁)
  obtain ⟨c, hc_lo, hc_hi, hrc_z⟩ := hc_ex
  have hr_ev := route_index_dest_zmod r (by omega : 10 ≤ i₁) (by omega : i₁ ≤ i₁ + k₁)
  have hsub : i₁ + k₁ - i₁ = k₁ := by omega
  rw [hsub] at hr_ev
  let u := routeBits r i₁ k₁
  have hu : u < 2 ^ k₁ := routeBits_lt r i₁ k₁
  have hXk := X_pow_zmod i₁ k₁
  have hr_norm : (r.index (i₁ + k₁) : ℤ) ≡ (t.index i₁ : ℤ) +
      (c * (2 ^ k₁ : ℤ) + 2 * (u : ℤ)) * (combRing.X (i₁ + k₁) : ℤ) [ZMOD (RING_M : ℤ)] := by
    have h1 := hr_ev.trans (hrc_z.add_right _)
    have h2 := (hXk.mul_left c).add_left (t.index i₁ : ℤ)
    have h3 := h1.trans (h2.add_right _)
    have hring : (t.index i₁ : ℤ) + c * ((2 ^ k₁ : ℤ) * (combRing.X (i₁ + k₁) : ℤ)) +
        2 * (u : ℤ) * (combRing.X (i₁ + k₁) : ℤ) =
        (t.index i₁ : ℤ) + (c * (2 ^ k₁ : ℤ) + 2 * (u : ℤ)) * (combRing.X (i₁ + k₁) : ℤ) := by ring
    rwa [hring] at h3
  have hhp := halfPos_zmod_from_i t (i := i₁) (k := k₁) (a := a₁) hi₁
  rw [hr₁] at hr_norm
  exact j_contact_eq_int_ne_mod hk1 hk8 hc_lo hc_hi hu ha₁ (cancel_X_zmod (hr_norm.symm.trans hhp))

#print axioms pair_parity_disjoint_halfPos
#print axioms pair_parity_disjoint_direct
#print axioms j_contact_disjoint_lt
#print axioms j_contact_disjoint_eq

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2ParityDisjoint
