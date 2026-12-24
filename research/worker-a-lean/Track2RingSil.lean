import Track2EventB

/-!
# Track2RingSil: Exact `Z/2203Z` Silent-Hit Zero Region (`g ≤ 9`) & On-Path Witness Disjointness (`W_NJ`)

Proves the two exact `Z/2203Z` parity/interval theorems directly on `Route` (`combRing.X`, `halfPos`, `dest`):
1. **`ring_sil_zero_of_gap_le_9`**: If a route `r` agrees with target `t` at layer `e ≥ 10` and departs
   at layer `e` (`r.branch e ≠ t.branch e`), then for ANY later slot `i > e + 1` and ANY witness depth
   `k` with `g = (i + k) - (e + 1) ≤ 9`, `r.index (i + k) ≠ halfPos i k (t.sibling (i - 1)) a` (`a ≤ 2 ^ k`).
   Hence for every cohort departing in `e ∈ [e_lo, e_hi]` (`e_lo ≥ 10`), `w_sil = 0` whenever
   `L₁ - (e_lo + 1) ≤ 9`, and `≤ atomNum g / 2^g` for `g ≥ 10`!
2. **`onpath_past_zero_of_k_le_9`**: If `r.index i = t.index i` (`i ≥ 10`) and `k ≤ 9`, then
   `r.index (i + k) ≠ halfPos i k (t.sibling (i - 1)) a` (`a ≤ 2 ^ k`), proving `W_NJ = 0` for
   all `k ≤ 9` when `e ≥ i` (and `≤ 1/1024 = atomNum 10 / 2^10` at `k = 10`, and `W_NJ = 0` for
   `s₁ + k ≤ 9` when `e ∈ [5*b, i - 2]`)!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingSil

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingGeom
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Witness
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventB

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-! ### 1. Pure Integer Parity-Interval Lemmas -/

/-- Pure integer proof for `e < i - 1` (`g = (i + k) - (e + 1) ≤ 9`):
    even `donor` and odd `witness` lie in intervals separated by at most `2^(g+2) - 1 ≤ 2047 < 2203`,
    so they cannot be congruent mod `2203`. -/
theorem odd_even_depart_ne_mod {g k : ℕ} {be : Bool} {U T a : ℕ}
    (hg : g ≤ 9) (hk : k ≤ g)
    (hU : U < 2 ^ g) (hT : T < 2 ^ (g - k)) (ha : a ≤ 2 ^ k) :
    let d : ℤ := (if be then 0 else (2 ^ (g + 1) : ℤ)) + 2 * (U : ℤ)
    let w : ℤ := (if be then (2 ^ (g + 1) : ℤ) else 0) + (T : ℤ) * (2 ^ (k + 1) : ℤ) + (2 * (a : ℤ) - 1)
    ¬ (d ≡ w [ZMOD (RING_M : ℤ)]) := by
  intro d w hmod
  have h2pow_le : (2 ^ (g + 2) : ℤ) ≤ 2048 := by
    have h1 : g + 2 ≤ 11 := by omega
    have h2 : (2 : ℤ) ^ (g + 2) ≤ (2 : ℤ) ^ 11 := pow_le_pow_right₀ (by norm_num) h1
    norm_num at h2 ⊢
    exact h2
  have hT_mul : (T : ℤ) * (2 ^ (k + 1) : ℤ) ≤ (2 ^ (g + 1) : ℤ) - (2 ^ (k + 1) : ℤ) := by
    have hT1 : (T : ℤ) + 1 ≤ (2 ^ (g - k) : ℤ) := by exact_mod_cast hT
    have hmul := mul_le_mul_of_nonneg_right hT1 (by positivity : (0 : ℤ) ≤ 2 ^ (k + 1))
    have hpow : (2 ^ (g - k) : ℤ) * (2 ^ (k + 1) : ℤ) = (2 ^ (g + 1) : ℤ) := by
      rw [← pow_add, show g - k + (k + 1) = g + 1 by omega]
    linarith
  have ha_mul : 2 * (a : ℤ) - 1 ≤ (2 ^ (k + 1) : ℤ) - 1 := by
    have ha1 : (a : ℤ) ≤ (2 ^ k : ℤ) := by exact_mod_cast ha
    have hkp : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by rw [pow_succ]; ring
    linarith
  have hU_mul : 2 * (U : ℤ) ≤ (2 ^ (g + 1) : ℤ) - 2 := by
    have hU1 : (U : ℤ) + 1 ≤ (2 ^ g : ℤ) := by exact_mod_cast hU
    have hgp : (2 ^ (g + 1) : ℤ) = 2 * (2 ^ g : ℤ) := by rw [pow_succ]; ring
    linarith
  have h2g2 : (2 ^ (g + 2) : ℤ) = 2 * (2 ^ (g + 1) : ℤ) := by rw [pow_succ]; ring
  have hd_even : d % 2 = 0 := by
    dsimp only [d]; cases be <;> simp [pow_succ] <;> omega
  have hw_odd : w % 2 ≠ 0 := by
    dsimp only [w]
    have hTev : ((T : ℤ) * (2 ^ (k + 1) : ℤ)) % 2 = 0 := by
      rw [pow_succ]; have : (T : ℤ) * ((2 ^ k : ℤ) * 2) = 2 * ((T : ℤ) * (2 ^ k : ℤ)) := by ring
      rw [this]; omega
    have hgev : ((2 ^ (g + 1) : ℤ)) % 2 = 0 := by
      rw [pow_succ]; omega
    cases be
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; omega
    · simp only [↓reduceIte]; omega
  have hne : d ≠ w := fun h => hw_odd (h ▸ hd_even)
  have hdvd : (RING_M : ℤ) ∣ (d - w) := Int.modEq_iff_dvd.mp hmod.symm
  have hdiff_ge : (RING_M : ℤ) ≤ |d - w| := by
    have hnz : d - w ≠ 0 := sub_ne_zero.mpr hne
    have hpos : (0 : ℤ) < |d - w| := abs_pos.mpr hnz
    have hdvd_abs : (RING_M : ℤ) ∣ |d - w| := by
      rcases abs_choice (d - w) with h | h <;> rw [h]
      · exact hdvd
      · exact dvd_neg.mpr hdvd
    exact Int.le_of_dvd hpos hdvd_abs
  have hM : (RING_M : ℤ) = 2203 := rfl
  have hT_nn : (0 : ℤ) ≤ (T : ℤ) * (2 ^ (k + 1) : ℤ) := by positivity
  cases be
  · -- b_e = false: d ∈ [2^(g+1), 2^(g+2) - 2], w ∈ [-1, 2^(g+1) - 1]
    have hlo : (2 ^ (g + 1) : ℤ) ≤ d := by dsimp only [d]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have hhi : d ≤ (2 ^ (g + 2) : ℤ) - 2 := by dsimp only [d]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    have hwlo : -1 ≤ w := by dsimp only [w]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; linarith
    have hwhi : w ≤ (2 ^ (g + 1) : ℤ) - 1 := by dsimp only [w]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; linarith
    have habs : |d - w| ≤ (2 ^ (g + 2) : ℤ) - 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  · -- b_e = true: d ∈ [0, 2^(g+1) - 2], w ∈ [2^(g+1) - 1, 2^(g+2) - 1]
    have hlo : 0 ≤ d := by dsimp only [d]; simp only [↓reduceIte, zero_add]; linarith
    have hhi : d ≤ (2 ^ (g + 1) : ℤ) - 2 := by dsimp only [d]; simp only [↓reduceIte, zero_add]; linarith
    have hwlo : (2 ^ (g + 1) : ℤ) - 1 ≤ w := by dsimp only [w]; simp only [↓reduceIte]; linarith
    have hwhi : w ≤ (2 ^ (g + 2) : ℤ) - 1 := by dsimp only [w]; simp only [↓reduceIte]; linarith
    have habs : |d - w| ≤ (2 ^ (g + 2) : ℤ) - 1 := by rw [abs_le]; constructor <;> linarith
    linarith

/-- Pure integer proof for Case C (`e ≥ i`, `k ≤ 9`):
    even `2 * U` (`U < 2^k`) and odd `± 2^(k+1) + (2*a - 1)` (`a ≤ 2^k`) differ by at most `2^(k+2) - 1 ≤ 2047 < 2203`. -/
theorem odd_even_onpath_ne_mod {k : ℕ} {sgn : Bool} {U a : ℕ}
    (hk : k ≤ 9) (hU : U < 2 ^ k) (ha : a ≤ 2 ^ k) :
    let d : ℤ := 2 * (U : ℤ)
    let w : ℤ := (if sgn then (2 ^ (k + 1) : ℤ) else -(2 ^ (k + 1) : ℤ)) + (2 * (a : ℤ) - 1)
    ¬ (d ≡ w [ZMOD (RING_M : ℤ)]) := by
  intro d w hmod
  have h2pow_le : (2 ^ (k + 2) : ℤ) ≤ 2048 := by
    have h1 : k + 2 ≤ 11 := by omega
    have h2 : (2 : ℤ) ^ (k + 2) ≤ (2 : ℤ) ^ 11 := pow_le_pow_right₀ (by norm_num) h1
    norm_num at h2 ⊢
    exact h2
  have hkp : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by rw [pow_succ]; ring
  have hk2p : (2 ^ (k + 2) : ℤ) = 2 * (2 ^ (k + 1) : ℤ) := by rw [pow_succ]; ring
  have hU_mul : 2 * (U : ℤ) ≤ (2 ^ (k + 1) : ℤ) - 2 := by
    have hU1 : (U : ℤ) + 1 ≤ (2 ^ k : ℤ) := by exact_mod_cast hU
    linarith
  have ha_mul : 2 * (a : ℤ) ≤ (2 ^ (k + 1) : ℤ) := by
    have ha1 : (a : ℤ) ≤ (2 ^ k : ℤ) := by exact_mod_cast ha
    linarith
  have hd_even : d % 2 = 0 := by dsimp only [d]; omega
  have hw_odd : w % 2 ≠ 0 := by
    dsimp only [w]; cases sgn <;> simp [pow_succ] <;> omega
  have hne : d ≠ w := fun h => hw_odd (h ▸ hd_even)
  have hdvd : (RING_M : ℤ) ∣ (d - w) := Int.modEq_iff_dvd.mp hmod.symm
  have hdiff_ge : (RING_M : ℤ) ≤ |d - w| := by
    have hnz : d - w ≠ 0 := sub_ne_zero.mpr hne
    have hpos : (0 : ℤ) < |d - w| := abs_pos.mpr hnz
    have hdvd_abs : (RING_M : ℤ) ∣ |d - w| := by
      rcases abs_choice (d - w) with h | h <;> rw [h]
      · exact hdvd
      · exact dvd_neg.mpr hdvd
    exact Int.le_of_dvd hpos hdvd_abs
  have hM : (RING_M : ℤ) = 2203 := rfl
  cases sgn
  · -- sgn = false: w ∈ [-2^(k+1) - 1, -1], d ∈ [0, 2^(k+1) - 2] -> d - w ∈ [1, 2^(k+2) - 1]
    have habs : |d - w| ≤ (2 ^ (k + 2) : ℤ) - 1 := by
      dsimp only [d, w]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_le]; constructor <;> linarith
    linarith
  · -- sgn = true: w ∈ [2^(k+1) - 1, 2^(k+2) - 1], d ∈ [0, 2^(k+1) - 2] -> w - d ∈ [1, 2^(k+2) - 1]
    have habs : |d - w| ≤ (2 ^ (k + 2) : ℤ) - 1 := by
      dsimp only [d, w]; simp only [↓reduceIte]; rw [abs_le]; constructor <;> linarith
    linarith

/-! ### 2. Lifting to `Route` (`combRing`, `dest`, `halfPos`) -/

private theorem mulM_assoc_nat (a b c : ℕ) :
    combRing.mulM a (combRing.mulM b c) = combRing.mulM (a * b) c := by
  unfold GateC.PrimeRing3.mulM
  simp only [Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

private theorem addM_mulM_X_eq_iff {l : ℕ} {v₀ a b : ℕ} :
    combRing.addM v₀ (combRing.mulM a (combRing.X l)) =
      combRing.addM v₀ (combRing.mulM b (combRing.X l)) ↔
      (a : ℤ) ≡ (b : ℤ) [ZMOD (RING_M : ℤ)] := by
  constructor
  · intro heq
    rw [combRing.addM_comm v₀, combRing.addM_comm v₀] at heq
    have hc := combRing.addM_right_cancel (combRing.mulM_lt _ _) (combRing.mulM_lt _ _) v₀ heq
    have hp : Nat.Prime combRing.M := by change Nat.Prime 2203; decide +kernel
    have hcop : combRing.M.Coprime (combRing.X l) :=
      hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero _)) (combRing.X_lt _))
    have hnat : Nat.ModEq RING_M a b :=
      Nat.ModEq.cancel_right_of_coprime hcop hc
    exact Int.natCast_modEq_iff.mpr hnat
  · intro hmod
    have hnat : a % RING_M = b % RING_M := Int.natCast_modEq_iff.mp hmod
    congr 1
    unfold GateC.PrimeRing3.mulM
    have hM : combRing.M = RING_M := rfl
    rw [hM, Nat.mul_mod, hnat, ← Nat.mul_mod]

private theorem child_eq_addM {l v : ℕ} (hl : 10 ≤ l) (hv : v < RING_M) (b : Bool) :
    child l v b = combRing.addM v (combRing.mulM b.toNat (combRing.X l)) := by
  have hc := child_ring hl hv
  cases b
  · rw [hc.1]
    unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
    have hM : combRing.M = RING_M := rfl
    simp [hM, Nat.mod_eq_of_lt hv]
  · rw [hc.2]
    congr 1
    unfold GateC.PrimeRing3.mulM
    simp [Nat.mod_eq_of_lt (combRing.X_lt l)]

private theorem dest_eq_addM_two {l g u v₀ : ℕ} (hg : 1 ≤ g) :
    dest l g u v₀ = combRing.addM v₀ (combRing.mulM (2 * u) (combRing.X (l + g))) := by
  unfold dest
  congr 1
  have h1 : l + g = (l + g - 1) + 1 := by omega
  conv_rhs => rw [h1, Nat.mul_comm 2 u, ← mulM_assoc_nat, combRing.two_mul_X_succ]

private theorem dest_zero_eq {l v₀ : ℕ} (hv : v₀ < RING_M) : dest l 0 0 v₀ = v₀ := by
  unfold dest GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
  have hM : combRing.M = RING_M := rfl
  simp [hM, Nat.mod_eq_of_lt hv]

private theorem route_index_lt_ring (r : Route) {l : ℕ} (_hl : 10 ≤ l) : r.index l < RING_M :=
  index_lt r l

private theorem addM_mulM_add {v₀ a b l : ℕ} :
    combRing.addM (combRing.addM v₀ (combRing.mulM a (combRing.X l)))
      (combRing.mulM b (combRing.X l)) =
    combRing.addM v₀ (combRing.mulM (a + b) (combRing.X l)) := by
  rw [combRing.addM_assoc]
  congr 1
  unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]

/-- **Exact `Z/2203Z` Silent-Hit Zero Theorem (`g ≤ 9`)**:
    If `r` agrees with `t` at layer `e ≥ 10` and departs at `e` (`r.branch e ≠ t.branch e`),
    then for any later slot `i > e + 1` and any witness depth `k` with `g = (i + k) - (e + 1) ≤ 9`
    and `a ≤ 2 ^ k`, `r.index (i + k) ≠ halfPos i k (t.sibling (i - 1)) a`! -/
theorem ring_sil_zero_of_gap_le_9 (r t : Route) {e i k a : ℕ}
    (he : 10 ≤ e) (hei : e + 1 < i) (hg9 : (i + k) - (e + 1) ≤ 9) (ha : a ≤ 2 ^ k)
    (hidx : r.index e = t.index e) (hdep : r.branch e ≠ t.branch e) :
    r.index (i + k) ≠ halfPos i k (t.sibling (i - 1)) a := by
  let g := (i + k) - (e + 1)
  let delta := i - (e + 1)
  have hg_pos : 1 ≤ g := by omega
  have hdelta_pos : 1 ≤ delta := by omega
  have hgk : k ≤ g := by omega
  have hg_eq : e + 1 + g = i + k := by omega
  have hdelta_eq : delta = g - k := by omega
  have hv_lt : t.index e < RING_M := route_index_lt_ring t he
  -- 1. Express `r.index (i + k)` relative to `v₀ = t.index e` in units of `X (i + k)`:
  have hr1 : r.index (e + 1) =
      combRing.addM (t.index e) (combRing.mulM ((!t.branch e).toNat) (combRing.X e)) := by
    have hstep : r.index (e + 1) = child e (r.index e) (r.branch e) := rfl
    have hbr : r.branch e = !t.branch e := by cases h1 : r.branch e <;> cases h2 : t.branch e <;> simp_all
    rw [hstep, hidx, hbr, child_eq_addM he hv_lt]
  have hr_ev := route_index_eq_dest r (by omega : 10 ≤ e + 1) g
  rw [hg_eq] at hr_ev
  let U := routeBits r (e + 1) g
  have hU : U < 2 ^ g := routeBits_lt r (e + 1) g
  have hXe : combRing.mulM (2 ^ (g + 1)) (combRing.X (i + k)) = combRing.X e := by
    have hsum : e + (g + 1) = i + k := by omega
    rw [← hsum]; exact mul_two_pow_X e (g + 1)
  have hr_norm : r.index (i + k) =
      combRing.addM (t.index e)
        (combRing.mulM ((!t.branch e).toNat * 2 ^ (g + 1) + 2 * U) (combRing.X (i + k))) := by
    rw [hr_ev, dest_eq_addM_two hg_pos, hg_eq, hr1]
    rw [← hXe, mulM_assoc_nat, addM_mulM_add]
  -- 2. Express `t.sibling (i - 1)` relative to `t.index e` in units of `X (i + k)`:
  have ht1 : t.index (e + 1) =
      combRing.addM (t.index e) (combRing.mulM ((t.branch e).toNat) (combRing.X e)) := by
    have hstep : t.index (e + 1) = child e (t.index e) (t.branch e) := rfl
    rw [hstep, child_eq_addM he hv_lt]
  have ht_ev := route_index_eq_dest t (by omega : 10 ≤ e + 1) (delta - 1)
  have hi1_eq : e + 1 + (delta - 1) = i - 1 := by omega
  rw [hi1_eq] at ht_ev
  let T_hi := routeBits t (e + 1) (delta - 1)
  have hThi : T_hi < 2 ^ (delta - 1) := routeBits_lt t (e + 1) (delta - 1)
  let T := 2 * T_hi + (!t.branch (i - 1)).toNat
  have hT : T < 2 ^ (g - k) := by
    have h1 : 2 ^ (g - k) = 2 * 2 ^ (delta - 1) := by
      rw [show g - k = (delta - 1) + 1 by omega, pow_succ']
    have hbt : (!t.branch (i - 1)).toNat ≤ 1 := by cases t.branch (i - 1) <;> decide
    omega
  have hXi1 : combRing.mulM (2 ^ (k + 1)) (combRing.X (i + k)) = combRing.X (i - 1) := by
    have hsum : (i - 1) + (k + 1) = i + k := by omega
    rw [← hsum]; exact mul_two_pow_X (i - 1) (k + 1)
  have hti1_lt : t.index (i - 1) < RING_M := route_index_lt_ring t (by omega)
  have hsib_norm : t.sibling (i - 1) =
      combRing.addM (t.index e)
        (combRing.mulM ((t.branch e).toNat * 2 ^ (g + 1) + T * 2 ^ (k + 1)) (combRing.X (i + k))) := by
    have hsdef : t.sibling (i - 1) = child (i - 1) (t.index (i - 1)) (!t.branch (i - 1)) := rfl
    rw [hsdef, child_eq_addM (by omega) hti1_lt, ht_ev]
    -- `dest (e + 1) (delta - 1) T_hi (t.index (e + 1))`
    have hdest_t : dest (e + 1) (delta - 1) T_hi (t.index (e + 1)) =
        combRing.addM (t.index (e + 1)) (combRing.mulM (2 * T_hi) (combRing.X (i - 1))) := by
      by_cases hd1 : delta = 1
      · have h0 : delta - 1 = 0 := by omega
        have hT0 : T_hi = 0 := by
          have : T_hi < 2 ^ 0 := h0 ▸ hThi
          omega
        have hv1_lt : t.index (e + 1) < RING_M := route_index_lt_ring t (by omega)
        rw [h0, hT0, dest_zero_eq hv1_lt]
        unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
        have hM : combRing.M = RING_M := rfl
        simp [hM, Nat.mod_eq_of_lt hv1_lt]
      · have hpos : 1 ≤ delta - 1 := by omega
        rw [dest_eq_addM_two hpos, hi1_eq]
    rw [hdest_t, ht1]
    rw [← hXe, ← hXi1, mulM_assoc_nat, mulM_assoc_nat, mulM_assoc_nat, addM_mulM_add, addM_mulM_add]
    congr 2
    dsimp only [T]; ring
  -- 3. Express `halfPos i k (t.sibling (i - 1)) a` in units of `X (i + k)` and invoke `odd_even_depart_ne_mod`!
  have hhp_norm : halfPos i k (t.sibling (i - 1)) a =
      combRing.addM (t.index e)
        (combRing.mulM ((t.branch e).toNat * 2 ^ (g + 1) + T * 2 ^ (k + 1) + (2 * a + RING_M - 1)) (combRing.X (i + k))) := by
    unfold halfPos
    rw [hsib_norm]
    have hmod : combRing.mulM ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + k)) =
        combRing.mulM (2 * a + RING_M - 1) (combRing.X (i + k)) := by
      unfold GateC.PrimeRing3.mulM
      have hM : combRing.M = RING_M := rfl
      rw [hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod, addM_mulM_add]
  intro heq
  rw [hr_norm, hhp_norm, addM_mulM_X_eq_iff] at heq
  have hcontra := odd_even_depart_ne_mod (be := t.branch e) hg9 hgk hU hT ha
  apply hcontra
  have hR : (((t.branch e).toNat * 2 ^ (g + 1) + T * 2 ^ (k + 1) + (2 * a + RING_M - 1) : ℕ) : ℤ) ≡
      (if t.branch e then (2 ^ (g + 1) : ℤ) else 0) + (T : ℤ) * (2 ^ (k + 1) : ℤ) + (2 * (a : ℤ) - 1)
      [ZMOD (RING_M : ℤ)] := by
    have hsub : ((2 * a + RING_M - 1 : ℕ) : ℤ) = 2 * (a : ℤ) - 1 + (RING_M : ℤ) := by
      have hM : (RING_M : ℕ) = 2203 := rfl
      omega
    push_cast
    rw [hsub]
    cases t.branch e <;> simp [Int.ModEq, Int.add_emod]
  have hL : (((!t.branch e).toNat * 2 ^ (g + 1) + 2 * U : ℕ) : ℤ) =
      (if t.branch e then 0 else (2 ^ (g + 1) : ℤ)) + 2 * (U : ℤ) := by
    cases t.branch e <;> simp
  rw [← hL]
  exact heq.trans hR

/-- **Exact `Z/2203Z` On-Path-Past Disjointness (`e ≥ i`, `k ≤ 9`)**:
    If `r` agrees with `t` up to layer `i ≥ 10` (`r.index i = t.index i`) and `k ≤ 9`,
    then `r.index (i + k) ≠ halfPos i k (t.sibling (i - 1)) a` (`a ≤ 2 ^ k`)! -/
theorem onpath_past_zero_of_k_le_9 (r t : Route) {i k a : ℕ}
    (hi : 11 ≤ i) (hk9 : k ≤ 9) (ha : a ≤ 2 ^ k)
    (hidx : r.index i = t.index i) :
    r.index (i + k) ≠ halfPos i k (t.sibling (i - 1)) a := by
  have hi1_ge : 10 ≤ i - 1 := by omega
  have hti1_lt : t.index (i - 1) < RING_M := route_index_lt_ring t hi1_ge
  have hti_lt : t.index i < RING_M := route_index_lt_ring t (by omega)
  -- `r.index (i + k)` relative to `t.index i` in units of `X (i + k)`:
  have hr_ev := route_index_eq_dest r (by omega : 10 ≤ i) k
  let U := routeBits r i k
  have hU : U < 2 ^ k := routeBits_lt r i k
  have hr_norm : r.index (i + k) =
      combRing.addM (t.index i) (combRing.mulM (2 * U) (combRing.X (i + k))) := by
    rw [hr_ev, hidx]
    by_cases hk0 : k = 0
    · subst hk0
      have hU0 : U = 0 := by
        have : U < 2 ^ 0 := hU
        omega
      change dest i 0 U (t.index i) = _
      rw [hU0, dest_zero_eq hti_lt]
      unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
      have hM : combRing.M = RING_M := rfl
      simp [hM, Nat.mod_eq_of_lt hti_lt]
    · exact dest_eq_addM_two (by omega)
  -- `t.sibling (i - 1)` vs `t.index i`: they are the two children of `t.index (i - 1)`!
  have hXi1 : combRing.mulM (2 ^ (k + 1)) (combRing.X (i + k)) = combRing.X (i - 1) := by
    have hsum : (i - 1) + (k + 1) = i + k := by omega
    rw [← hsum]; exact mul_two_pow_X (i - 1) (k + 1)
  have hi_eq : (i - 1) + 1 = i := by omega
  have ht_child : t.index i = child (i - 1) (t.index (i - 1)) (t.branch (i - 1)) := by
    conv_lhs => rw [← hi_eq]
    rfl
  have hs_child : t.sibling (i - 1) = child (i - 1) (t.index (i - 1)) (!t.branch (i - 1)) := rfl
  have hcr := child_ring hi1_ge hti1_lt
  intro heq
  cases hb : t.branch (i - 1)
  · -- `t.branch (i - 1) = false`: `t.index i = t.index (i - 1)`, `t.sibling (i - 1) = t.index i + X (i - 1)`
    rw [hb, hcr.1] at ht_child
    rw [hb, Bool.not_false, hcr.2, ← ht_child] at hs_child
    have hhp_norm : halfPos i k (t.sibling (i - 1)) a =
        combRing.addM (t.index i)
          (combRing.mulM (2 ^ (k + 1) + (2 * a + RING_M - 1)) (combRing.X (i + k))) := by
      unfold halfPos
      rw [hs_child, ← hXi1]
      have hmod : combRing.mulM ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + k)) =
          combRing.mulM (2 * a + RING_M - 1) (combRing.X (i + k)) := by
        unfold GateC.PrimeRing3.mulM
        have hM : combRing.M = RING_M := rfl
        rw [hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hmod, addM_mulM_add]
    rw [hr_norm, hhp_norm, addM_mulM_X_eq_iff] at heq
    apply odd_even_onpath_ne_mod (sgn := true) hk9 hU ha
    have hR : ((2 ^ (k + 1) + (2 * a + RING_M - 1) : ℕ) : ℤ) ≡
        (2 ^ (k + 1) : ℤ) + (2 * (a : ℤ) - 1) [ZMOD (RING_M : ℤ)] := by
      have hsub : ((2 * a + RING_M - 1 : ℕ) : ℤ) = 2 * (a : ℤ) - 1 + (RING_M : ℤ) := by
        have hM : (RING_M : ℕ) = 2203 := rfl
        omega
      push_cast; rw [hsub]; simp [Int.ModEq, Int.add_emod]
    exact heq.trans hR
  · -- `t.branch (i - 1) = true`: `t.index i = t.sibling (i - 1) + X (i - 1)`
    rw [hb, hcr.2] at ht_child
    rw [hb, Bool.not_true, hcr.1] at hs_child
    -- Rewrite both relative to `v₀ = t.sibling (i - 1) = t.index (i - 1)`!
    have hr_norm' : r.index (i + k) =
        combRing.addM (t.sibling (i - 1))
          (combRing.mulM (2 ^ (k + 1) + 2 * U) (combRing.X (i + k))) := by
      rw [hr_norm, ht_child, ← hs_child, ← hXi1, addM_mulM_add]
    have hhp_norm' : halfPos i k (t.sibling (i - 1)) a =
        combRing.addM (t.sibling (i - 1))
          (combRing.mulM (2 * a + RING_M - 1) (combRing.X (i + k))) := by
      unfold halfPos GateC.PrimeRing3.mulM
      have hM : combRing.M = RING_M := rfl
      rw [hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hr_norm', hhp_norm', addM_mulM_X_eq_iff] at heq
    apply odd_even_onpath_ne_mod (sgn := false) hk9 hU ha
    have hR : ((2 * a + RING_M - 1 : ℕ) : ℤ) ≡ (2 * (a : ℤ) - 1) [ZMOD (RING_M : ℤ)] := by
      have hsub : ((2 * a + RING_M - 1 : ℕ) : ℤ) = 2 * (a : ℤ) - 1 + (RING_M : ℤ) := by
        have hM : (RING_M : ℕ) = 2203 := rfl
        omega
      rw [hsub]; simp [Int.ModEq, Int.add_emod]
    have h1 := heq.trans hR
    have h2 : (2 * (U : ℤ)) ≡ -(2 ^ (k + 1) : ℤ) + (2 * (a : ℤ) - 1) [ZMOD (RING_M : ℤ)] := by
      have hsub := h1.sub_left (2 ^ (k + 1) : ℤ)
      -- Wait: `h1 : 2^(k+1) + 2*U ≡ 2*a - 1` -> subtract `2^(k+1)` from both sides!
      have hsub2 := h1.sub_right (2 ^ (k + 1) : ℤ)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsub2
    simpa using h2

#print axioms odd_even_depart_ne_mod
#print axioms odd_even_onpath_ne_mod
#print axioms ring_sil_zero_of_gap_le_9
#print axioms onpath_past_zero_of_k_le_9

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingSil
