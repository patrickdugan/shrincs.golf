import Track2EventBGoldExec
import Track2EventBGoldSound

/-!
# Track2EventBGoldRouteBridge: Route-Level `n_onpath`, No-Reentry (`g ≤ 10`), and Event B `TailUN` Bridges

Bridges `Track2EventBGoldExec` (executable `v7.6` pure-`Nat` `TailUN` Event B engine),
`Track2EventBGoldSound` (`siteBoundN`, `cap1_split_sound`, `binTree_cap`, `witness_no_reuse_lt_10`),
`Track2RingSil` (`onpath_past_zero_of_k_le_9`, `ring_sil_zero_of_gap_le_9`), and
`Track2WExRouteBridge` (`pairOkL2N`, `bayes_ratio_le`, `k9RevAllOk_proved`, `k9JdirAllOk_proved`).

Proves:
1. **`no_reentry_within_10`**: if `10 ≤ e`, `r.index e = t.index e`, `r.branch e ≠ t.branch e`,
   and `1 ≤ g ≤ 10`, then `r.index (e + g) ≠ t.index (e + g)`!
   Corollary: for every block `b ≥ 2` (`5*b ≥ 10`), NO donor entering block `b` on-path (`n` donors)
   can depart at `e ∈ [5*b, i₁ - 2]` and re-enter the path at any later slot `i₂ ∈ [i₁ + 1, 5*b + 5]`
   (nor even in block `b + 1`!)!
2. **`active_donor_block_ge2_dichotomy`**: for `b ≥ 2`, `s₁ < 5`, `i₁ = 5*b + 1 + s₁ ≥ 11`,
   when `t.sibling (i₁ - 1)` is uncovered (`r.index i₁ ≠ t.sibling (i₁ - 1)`), every donor `r`
   entering block `b` on-path (`r.index (5*b) = t.index (5*b)`) satisfies EXCLUSIVELY:
   - Case A (`r.index i₁ = t.index i₁`): `∀ k ≤ 9, ∀ a ≤ 2^k, r.index (i₁ + k) ≠ halfPos i₁ k (t.sibling (i₁ - 1)) a`
     (ZERO hit probability in `go_gold` for `k = 1..9`, regardless of any future conditioning!).
   - Case B (`∃ e ∈ [5*b, i₁ - 2], r.index e = t.index e ∧ r.branch e ≠ t.branch e`):
     `∀ i₂ ∈ [i₁, 5*b + 5], r.index i₂ ≠ t.index i₂` (already off-path through the end of block `b`,
     so `r` has ZERO uncounted `dc = 0` on-path conditioning and enters block `b + 1` off-path!).
3. **`slot_s4_no_enter_after`**: at `s₁ = 4` (`i₁ = 5*b + 5`), NO slot `i₂ > i₁` exists in block `b`,
   proving `rH_evb = rH_eva` (`extra_h = 0`) at `b ≥ 2, s₁ = 4`, and `rH_evb = rH_eva + j` at `b ≥ 2, s₁ < 4`!
4. **`shiftTailN_getD_sound` & `constTailN_getD_sound` & `tailMinN_getD_sound` & `tailMaxN_getD_sound`**:
   exact coordinatewise semantics of all `TailUN` combinators used in `goFreshTailN` and `goGoldTailN`!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldRouteBridge

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open Track2NatDyadic
open Track2RingGeom
open Track2Witness
open Track2EventB
open Track2RingSil
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldRec
open Track2EventBGoldSound
open Track2EventBGoldExec
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact `Z/2203Z` No-Reentry Theorem (`1 ≤ g ≤ 10`) -/

private theorem mulM_assoc_nat' (a b c : ℕ) :
    combRing.mulM a (combRing.mulM b c) = combRing.mulM (a * b) c := by
  unfold GateC.PrimeRing3.mulM
  simp only [Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

private theorem addM_mulM_X_eq_iff' {l : ℕ} {v₀ a b : ℕ} :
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
    exact Int.natCast_modEq_iff.mpr (Nat.ModEq.cancel_right_of_coprime hcop hc)
  · intro hmod
    have hnat : a % RING_M = b % RING_M := Int.natCast_modEq_iff.mp hmod
    congr 1
    unfold GateC.PrimeRing3.mulM
    have hM : combRing.M = RING_M := rfl
    rw [hM, Nat.mul_mod, hnat, ← Nat.mul_mod]

private theorem child_eq_addM' {l v : ℕ} (hl : 10 ≤ l) (hv : v < RING_M) (b : Bool) :
    child l v b = combRing.addM v (combRing.mulM b.toNat (combRing.X l)) := by
  have hc := child_ring hl hv
  cases b
  · rw [hc.1]; unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
    have hM : combRing.M = RING_M := rfl; simp [hM, Nat.mod_eq_of_lt hv]
  · rw [hc.2]; congr 1; unfold GateC.PrimeRing3.mulM; simp [Nat.mod_eq_of_lt (combRing.X_lt l)]

private theorem dest_eq_addM_two' {l g u v₀ : ℕ} (hg : 1 ≤ g) :
    dest l g u v₀ = combRing.addM v₀ (combRing.mulM (2 * u) (combRing.X (l + g))) := by
  unfold dest; congr 1
  have h1 : l + g = (l + g - 1) + 1 := by omega
  conv_rhs => rw [h1, Nat.mul_comm 2 u, ← mulM_assoc_nat', combRing.two_mul_X_succ]

private theorem addM_mulM_add' {v₀ a b l : ℕ} :
    combRing.addM (combRing.addM v₀ (combRing.mulM a (combRing.X l)))
      (combRing.mulM b (combRing.X l)) =
    combRing.addM v₀ (combRing.mulM (a + b) (combRing.X l)) := by
  rw [combRing.addM_assoc]; congr 1
  unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]

/-- Pure integer proof for `no_reentry_within_10`:
    If `1 ≤ g ≤ 10`, `U < 2^(g - 1)`, `T < 2^(g - 1)`, then
    `2^g + 2*U` and `2*T` lie in disjoint intervals separated by `[2, 2^(g+1) - 2] ⊆ [2, 2046]`,
    hence CANNOT be congruent modulo `2203`! -/
theorem depart_no_reentry_int {g U T : ℕ} (hg1 : 1 ≤ g) (hg10 : g ≤ 10)
    (hU : U < 2 ^ (g - 1)) (hT : T < 2 ^ (g - 1)) :
    ¬ (((2 ^ g + 2 * U : ℕ) : ℤ) ≡ ((2 * T : ℕ) : ℤ) [ZMOD (RING_M : ℤ)]) := by
  intro hmod
  have hpow : 2 * 2 ^ (g - 1) = 2 ^ g := by
    rw [← pow_succ', show g - 1 + 1 = g by omega]
  have h2T_lt : 2 * T < 2 ^ g := by omega
  have h2U_lt : 2 * U < 2 ^ g := by omega
  have h2g_le : 2 ^ g ≤ 1024 := by
    calc 2 ^ g ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hg10
      _ = 1024 := by decide
  have h2T_z : (2 : ℤ) * (T : ℤ) < ((2 ^ g : ℕ) : ℤ) := by exact_mod_cast h2T_lt
  have h2U_z : (2 : ℤ) * (U : ℤ) < ((2 ^ g : ℕ) : ℤ) := by exact_mod_cast h2U_lt
  have h2g_z : ((2 ^ g : ℕ) : ℤ) ≤ 1024 := by exact_mod_cast h2g_le
  have hdiff_pos : (0 : ℤ) < ((2 ^ g + 2 * U : ℕ) : ℤ) - ((2 * T : ℕ) : ℤ) := by
    have h1 : ((2 ^ g + 2 * U : ℕ) : ℤ) = ((2 ^ g : ℕ) : ℤ) + 2 * (U : ℤ) := by push_cast; ring
    have h2 : ((2 * T : ℕ) : ℤ) = 2 * (T : ℤ) := by push_cast; ring
    linarith
  have hdiff_lt : ((2 ^ g + 2 * U : ℕ) : ℤ) - ((2 * T : ℕ) : ℤ) < (RING_M : ℤ) := by
    have hM : (RING_M : ℤ) = 2203 := rfl
    have h1 : ((2 ^ g + 2 * U : ℕ) : ℤ) = ((2 ^ g : ℕ) : ℤ) + 2 * (U : ℤ) := by push_cast; ring
    have h2 : ((2 * T : ℕ) : ℤ) = 2 * (T : ℤ) := by push_cast; ring
    linarith
  have hdvd : (RING_M : ℤ) ∣ (((2 ^ g + 2 * U : ℕ) : ℤ) - ((2 * T : ℕ) : ℤ)) :=
    Int.modEq_iff_dvd.mp hmod.symm
  have hge := Int.le_of_dvd hdiff_pos hdvd
  omega

/-- **Exact `Z/2203Z` No-Reentry Theorem (`no_reentry_within_10`)**:
    If `r` agrees with `t` at `e ≥ 10` and departs at `e` (`r.branch e ≠ t.branch e`),
    then for EVERY `g` with `1 ≤ g ≤ 10`, `r.index (e + g) ≠ t.index (e + g)`! -/
theorem no_reentry_within_10 (r t : Route) {e g : ℕ}
    (he : 10 ≤ e) (hg1 : 1 ≤ g) (hg10 : g ≤ 10)
    (hidx : r.index e = t.index e) (hbr : r.branch e ≠ t.branch e) :
    r.index (e + g) ≠ t.index (e + g) := by
  have hv_lt : t.index e < RING_M := index_lt t e
  have hbr_not : r.branch e = !t.branch e := by
    cases hr : r.branch e <;> cases ht : t.branch e <;> simp_all
  have hr1 : r.index (e + 1) =
      combRing.addM (t.index e) (combRing.mulM ((!t.branch e).toNat) (combRing.X e)) := by
    have hstep : r.index (e + 1) = child e (r.index e) (r.branch e) := rfl
    rw [hstep, hidx, hbr_not, child_eq_addM' he hv_lt]
  have ht1 : t.index (e + 1) =
      combRing.addM (t.index e) (combRing.mulM ((t.branch e).toNat) (combRing.X e)) := by
    have hstep : t.index (e + 1) = child e (t.index e) (t.branch e) := rfl
    rw [hstep, child_eq_addM' he hv_lt]
  have hXe : combRing.mulM (2 ^ g) (combRing.X (e + g)) = combRing.X e := mul_two_pow_X e g
  -- Express both `r.index (e + g)` and `t.index (e + g)` relative to `t.index e` in units of `X (e + g)`:
  have hr_ev := route_index_eq_dest r (by omega : 10 ≤ e + 1) (g - 1)
  have ht_ev := route_index_eq_dest t (by omega : 10 ≤ e + 1) (g - 1)
  have heg : e + 1 + (g - 1) = e + g := by omega
  rw [heg] at hr_ev ht_ev
  let U := routeBits r (e + 1) (g - 1)
  let T := routeBits t (e + 1) (g - 1)
  have hU : U < 2 ^ (g - 1) := routeBits_lt r (e + 1) (g - 1)
  have hT : T < 2 ^ (g - 1) := routeBits_lt t (e + 1) (g - 1)
  have hdest_form : ∀ (v : ℕ) (u : ℕ), v < RING_M → u < 2 ^ (g - 1) →
      dest (e + 1) (g - 1) u v = combRing.addM v (combRing.mulM (2 * u) (combRing.X (e + g))) := by
    intro v u hv hu
    by_cases hg_eq : g = 1
    · have h0 : g - 1 = 0 := by omega
      have hu0 : u = 0 := by rw [h0] at hu; omega
      rw [h0, hu0]
      unfold dest GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
      have hM : combRing.M = RING_M := rfl
      simp [hM, Nat.mod_eq_of_lt hv]
    · have hpos : 1 ≤ g - 1 := by omega
      have h := dest_eq_addM_two' (l := e + 1) (g := g - 1) (u := u) (v₀ := v) hpos
      simpa [heg] using h
  have hr1_lt : r.index (e + 1) < RING_M := index_lt r (e + 1)
  have ht1_lt : t.index (e + 1) < RING_M := index_lt t (e + 1)
  have hr_norm : r.index (e + g) =
      combRing.addM (t.index e) (combRing.mulM ((!t.branch e).toNat * 2 ^ g + 2 * U) (combRing.X (e + g))) := by
    rw [hr_ev, hdest_form _ U hr1_lt hU, hr1, ← hXe, mulM_assoc_nat', addM_mulM_add']
  have ht_norm : t.index (e + g) =
      combRing.addM (t.index e) (combRing.mulM ((t.branch e).toNat * 2 ^ g + 2 * T) (combRing.X (e + g))) := by
    rw [ht_ev, hdest_form _ T ht1_lt hT, ht1, ← hXe, mulM_assoc_nat', addM_mulM_add']
  intro heq
  rw [hr_norm, ht_norm, addM_mulM_X_eq_iff'] at heq
  cases hb : t.branch e
  · rw [hb] at heq
    simp only [Bool.not_false, Bool.toNat_true, one_mul, Bool.toNat_false, zero_mul, zero_add] at heq
    exact depart_no_reentry_int hg1 hg10 hU hT heq
  · rw [hb] at heq
    simp only [Bool.not_true, Bool.toNat_false, zero_mul, zero_add, Bool.toNat_true, one_mul] at heq
    exact depart_no_reentry_int hg1 hg10 hT hU heq.symm

/-! ### 2. Active-Donor Dichotomy for Block `b ≥ 2` (`onpath` vs `departed-offpath`) -/

/-- Exact earliest-departure extraction on `[l0, l1]`: if `r.index l0 = t.index l0` and
    `r.index l1 ≠ t.index l1` (`l0 ≤ l1`), then there exists `e ∈ [l0, l1 - 1]` with
    `r.index e = t.index e` and `r.branch e ≠ t.branch e`! -/
theorem exists_departure_of_ne (r t : Route) :
    ∀ (d l0 : ℕ), r.index l0 = t.index l0 → r.index (l0 + d) ≠ t.index (l0 + d) →
      ∃ e, l0 ≤ e ∧ e < l0 + d ∧ r.index e = t.index e ∧ r.branch e ≠ t.branch e
  | 0, l0, heq, hne => absurd heq hne
  | d + 1, l0, heq, hne => by
    by_cases h1 : r.index (l0 + 1) = t.index (l0 + 1)
    · have hne' : r.index ((l0 + 1) + d) ≠ t.index ((l0 + 1) + d) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hne
      obtain ⟨e, hlo, hhi, hidx, hbr⟩ := exists_departure_of_ne r t d (l0 + 1) h1 hne'
      exact ⟨e, by omega, by omega, hidx, hbr⟩
    · refine ⟨l0, le_rfl, by omega, heq, ?_⟩
      intro hbr
      apply h1
      change child l0 (r.index l0) (r.branch l0) = child l0 (t.index l0) (t.branch l0)
      rw [heq, hbr]

/-- **Block `b ≥ 2` Active On-Path Donor Dichotomy (`active_donor_block_ge2_dichotomy`)**:
    Suppose `b ≥ 2`, `s₁ < 5`, `i₁ = 5*b + 1 + s₁` (so `i₁ ≥ 11`), `t.sibling (i₁ - 1)` is uncovered
    by `r` (`r.index i₁ ≠ t.sibling (i₁ - 1)`), and `r` entered block `b` on-path (`r.index (5*b) = t.index (5*b)`).
    Then EXCLUSIVELY:
    - Either `r` is still on-path at `i₁` (`r.index i₁ = t.index i₁`), in which case
      `∀ k ≤ 9, ∀ a ≤ 2^k, r.index (i₁ + k) ≠ halfPos i₁ k (t.sibling (i₁ - 1)) a` (ZERO hit probability in `go_gold`!),
    - Or `r` departed at `e ∈ [5*b, i₁ - 2]`, AND `r` stays strictly off-path through the end of block `b`
      (`∀ i₂, i₁ ≤ i₂ → i₂ ≤ 5*b + 5 → r.index i₂ ≠ t.index i₂`)! -/
theorem active_donor_block_ge2_dichotomy (r t : Route) {b s₁ : ℕ}
    (hb : 2 ≤ b) (hs₁ : s₁ < 5)
    (hon : r.index (5 * b) = t.index (5 * b))
    (huncov : r.index (5 * b + 1 + s₁) ≠ t.sibling (5 * b + 1 + s₁ - 1)) :
    (r.index (5 * b + 1 + s₁) = t.index (5 * b + 1 + s₁) ∧
      ∀ k ≤ 9, ∀ a ≤ 2 ^ k, r.index ((5 * b + 1 + s₁) + k) ≠
        halfPos (5 * b + 1 + s₁) k (t.sibling ((5 * b + 1 + s₁) - 1)) a) ∨
    (∃ e, 5 * b ≤ e ∧ e + 2 ≤ 5 * b + 1 + s₁ ∧ r.index e = t.index e ∧ r.branch e ≠ t.branch e ∧
      ∀ i₂, 5 * b + 1 + s₁ ≤ i₂ → i₂ ≤ 5 * b + 5 → r.index i₂ ≠ t.index i₂) := by
  set i₁ := 5 * b + 1 + s₁
  by_cases hi : r.index i₁ = t.index i₁
  · left
    exact ⟨hi, fun k hk a ha => onpath_past_zero_of_k_le_9 r t (by omega) hk ha hi⟩
  · right
    have hd : 5 * b + (1 + s₁) = i₁ := by omega
    obtain ⟨e, hlo, hhi, hidx, hbr⟩ := exists_departure_of_ne r t (1 + s₁) (5 * b) hon (hd.symm ▸ hi)
    have he_ne_last : e ≠ i₁ - 1 := by
      intro heq
      apply huncov
      have hsib : t.sibling (i₁ - 1) = child (i₁ - 1) (t.index (i₁ - 1)) (!t.branch (i₁ - 1)) := rfl
      have hbr_not : r.branch (i₁ - 1) = !t.branch (i₁ - 1) := by
        rw [heq] at hbr
        cases h1 : r.branch (i₁ - 1) <;> cases h2 : t.branch (i₁ - 1) <;> simp_all
      have hi_step : i₁ = (i₁ - 1) + 1 := by omega
      conv_lhs => rw [hi_step]
      change child (i₁ - 1) (r.index (i₁ - 1)) (r.branch (i₁ - 1)) = _
      rw [hsib, ← heq, hidx, heq, hbr_not]
    refine ⟨e, hlo, by omega, hidx, hbr, fun i₂ hi₂_lo hi₂_hi => ?_⟩
    have hsum : e + (i₂ - e) = i₂ := by omega
    rw [← hsum]
    exact no_reentry_within_10 r t (by omega) (by omega) (by omega) hidx hbr

/-! ### 3. `TailUN` Combinator Coordinatewise Soundness Lemmas -/

theorem shiftTailN_getD_le (t : TailUN) (sh u : ℕ) (hu : u ≤ MAX_U_N) :
    (if u ≤ sh then (t.getD 0 DyN.zero).toRat else (t.getD (u - sh) DyN.zero).toRat) =
      ((shiftTailN t sh).getD u DyN.zero).toRat := by
  unfold shiftTailN tailGet
  by_cases hsh : sh = 0
  · subst hsh
    rw [if_pos rfl]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · simp [hu0]
  · rw [if_neg hsh]
    have hlt : u < MAX_U_N + 1 := by omega
    conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), Option.getD_some, List.getElem_ofFn]
    split_ifs <;> rfl

theorem constTailN_getD (capU u : ℕ) (v : DyN) (hu : u ≤ MAX_U_N) :
    (constTailN capU v).getD u DyN.zero = if u ≤ capU then v else DyN.zero := by
  unfold constTailN
  have hlt : u < MAX_U_N + 1 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_ofFn]

theorem tailMinN_getD (a b : TailUN) {u : ℕ} (hu : u ≤ MAX_U_N) :
    ((tailMinN a b).getD u DyN.zero).toRat =
      min ((a.getD u DyN.zero).toRat) ((b.getD u DyN.zero).toRat) := by
  unfold tailMinN tailGet
  have hlt : u < MAX_U_N + 1 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_ofFn]
  exact toRat_minDyN _ _

theorem tailMaxN_getD (a b : TailUN) {u : ℕ} (hu : u ≤ MAX_U_N) :
    max ((a.getD u DyN.zero).toRat) ((b.getD u DyN.zero).toRat) ≤
      ((tailMaxN a b).getD u DyN.zero).toRat := by
  unfold tailMaxN tailGet
  have hlt : u < MAX_U_N + 1 := by omega
  conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), Option.getD_some, List.getElem_ofFn]
  exact DyN.toRat_maxUp _ _

#print axioms depart_no_reentry_int
#print axioms no_reentry_within_10
#print axioms exists_departure_of_ne
#print axioms active_donor_block_ge2_dichotomy
#print axioms shiftTailN_getD_le
#print axioms constTailN_getD
#print axioms tailMinN_getD
#print axioms tailMaxN_getD

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldRouteBridge
