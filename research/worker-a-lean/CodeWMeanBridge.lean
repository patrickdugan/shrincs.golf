import ShrincsGolfCandidate.Match.Tapered.CodeWMeanPrefixComb

/-!
# Stage 4g (`CodeWMeanBridge`): Complete Theoretical Bridge to `RowMean`

Proves the final theoretical bridge theorems closing `RowMean p (q - 1)` for all `1 ≤ q ≤ 80`:
1. **Single-block at-most-one-cut & Zero-Gap First-Hit-Block Domination**:
   - `single_block_atMostOneCut`: every donor contributes `pop5 ≤ 1` direct cuts per block.
   - `pCard_noHit10_zero_or_ge_half`: exact dichotomy for avoiding `{0, ±1}` over 10 layers.
   - `single_layer_dom_after10_mix` / `single_layer_dom_noHit10_mix`: tight `(3/1024) .ON_P + (1021/1024) .MAX`
     and `(3/512) .ON_P + (509/512) .MAX` post-gap renewal domination.
   - `single_layer_dom_firstHit_onP`: exact 11-event pairwise-disjoint partition with ZERO 10-layer gap,
     plus `max` and block-suffix (`single_layer_dom_firstHit_blocks_onP`, `mixTailProb`, `ringMultiValMix`)
     corollaries and simultaneous prefix-suffix decoupling (`seamFullProb_pre_suf_mix_le`).
2. **`ON_0` Zero-Hit-Below-10 & `≤ hMAX` Cascade Lemma**:
   - `on0_no_hit_trees9`: exact parity proof that an `ON_0` donor at `l ≥ 10` CANNOT hit
     `slot (l+d) (r.sibling (l-1)) s` for any `d ≤ 9`, `s ≤ 2^d`.
   - `on0_slot_hit_zero_le9` & `on0_slot_hit_le`: block-boundary generalization (`= 0` for `u + 1 + d ≤ 9`,
     `≤ (1/1024) * pCard E ≤ hMAX * pCard E` for `u + 1 + d ≥ 10`).
3. **Tight Weighted `deep` Bound (`avgPaths_deep_tight_bound`)**.
4. **Tight Weighted Prefix Combiner (`avgPaths_hasPrefixComb_weighted_le`)**.
5. **Per-Block Ring Combiner Domination (`avgPaths_hasRingComb_le`)**.
6. **Master `RowMean` Theorem (`rowMean_of_bounds`)**.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanBridge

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
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanPrefixComb
open GateC.Renewal
open S2795.Budgets.SignV (qE qE_div qE_add qE_mul qE_mono qE_one)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ### Section 1. Single-Block At-Most-One-Cut & Zero-Gap First-Hit-Block Domination -/

/-! #### 1a. `single_block_atMostOneCut` -/

private theorem index_div_pow_prefix (h : Route) (k : ℕ) :
    ∀ j : ℕ, k + j ≤ 10 → h.index (k + j) / 2 ^ j = h.index k
  | 0, _ => by simp
  | j + 1, hle => by
      have ih := index_div_pow_prefix h k j (by omega)
      have hidx : h.index (k + (j + 1)) = 2 * h.index (k + j) + (h.branch (k + j)).toNat := by
        rw [show k + (j + 1) = (k + j) + 1 by omega, Route.index, child, if_pos (by omega : k + j < 10)]
      rw [hidx, pow_succ', ← Nat.div_div_eq_div_mul]
      have h2 : (2 * h.index (k + j) + (h.branch (k + j)).toNat) / 2 = h.index (k + j) := by
        cases h.branch (k + j)
        · simp
        · simp; omega
      rw [h2, ih]

private theorem sibling_div_pow_prefix (r : Route) {k l : ℕ} (hkl : k ≤ l) (hl10 : l < 10) :
    r.sibling l / 2 ^ (l + 1 - k) = r.index k := by
  have hsib : r.sibling l = 2 * r.index l + (!r.branch l).toNat := by
    rw [Route.sibling, child, if_pos hl10]
  have hpow : 2 ^ (l + 1 - k) = 2 * 2 ^ (l - k) := by
    rw [show l + 1 - k = (l - k) + 1 by omega, pow_succ']
  rw [hsib, hpow, ← Nat.div_div_eq_div_mul]
  have h2 : (2 * r.index l + (!r.branch l).toNat) / 2 = r.index l := by
    cases r.branch l
    · simp; omega
    · simp
  rw [h2]
  have hsum : k + (l - k) = l := by omega
  simpa only [hsum] using index_div_pow_prefix r k (l - k) (by omega)

/-- For ANY donor `a : PathID` and ANY block `b : Fin 10`, `a` contributes at most ONE
direct cut bit (`pop5 ≤ 1`) inside block `b`. -/
theorem single_block_atMostOneCut (p : Pos) (pid a : PathID) (b : Fin 10) :
    Mean.pop5 (singleMcMask p pid a b).val ≤ 1 := by
  have hpop : ∀ x : Fin 32,
      (∀ u₁ u₂ : Fin 5, u₁.val < u₂.val →
        ¬ (Mean.bitAt x.val u₁ = true ∧ Mean.bitAt x.val u₂ = true)) →
      Mean.pop5 x.val ≤ 1 := by
    decide +kernel
  apply hpop
  intro u₁ u₂ hlt ⟨h1, h2⟩
  rw [bitAt_singleMcMask] at h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  let r := pathOf p pid
  let l₁ := 5 * b.val + u₁.val
  let l₂ := 5 * b.val + u₂.val
  have hl₁_eq : (pathOf p a).index (l₁ + 1) = r.sibling l₁ := h1.2
  have hl₂_eq : (pathOf p a).index (l₂ + 1) = r.sibling l₂ := h2.2
  by_cases hb2 : b.val < 2
  · have hl₂_10 : l₂ < 10 := by have := u₂.isLt; omega
    have hdivL : (pathOf p a).index (l₂ + 1) / 2 ^ (l₂ + 1 - (l₁ + 1)) = (pathOf p a).index (l₁ + 1) := by
      have hsum : (l₁ + 1) + (l₂ + 1 - (l₁ + 1)) = l₂ + 1 := by omega
      simpa only [hsum] using index_div_pow_prefix (pathOf p a) (l₁ + 1) (l₂ + 1 - (l₁ + 1)) (by omega)
    have hdivR : r.sibling l₂ / 2 ^ (l₂ + 1 - (l₁ + 1)) = r.index (l₁ + 1) :=
      sibling_div_pow_prefix r (by omega) hl₂_10
    have heq : r.sibling l₁ = r.index (l₁ + 1) := by
      rw [← hl₁_eq, ← hdivL, hl₂_eq, hdivR]
    have hs1 : r.sibling l₁ = 2 * r.index l₁ + (!r.branch l₁).toNat := by
      rw [Route.sibling, child, if_pos (by omega : l₁ < 10)]
    have hi1 : r.index (l₁ + 1) = 2 * r.index l₁ + (r.branch l₁).toNat := by
      rw [Route.index, child, if_pos (by omega : l₁ < 10)]
    rw [hs1, hi1] at heq
    cases hb : r.branch l₁ <;> simp [hb] at heq
  · let u₀ : ℤ := if r.branch l₁ then -2 else 2
    have hu₀ : reset false u₀ := by
      dsimp only [u₀]; cases r.branch l₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hdel1 : delta (pathOf p a) r (l₁ + 1) = u₀ % (RING_M : ℤ) :=
      delta_sibling_eq (pathOf p a) r l₁ hl₁_eq
    let d : ℕ := l₂ - (l₁ + 1)
    have hd3 : d ≤ 3 := by have := u₁.isLt; have := u₂.isLt; omega
    have hnohit : ∀ j ≤ d, ¬ (atTargetPath p r (l₁ + 1) j u₀ (-1) a ∨
        atTargetPath p r (l₁ + 1) j u₀ 1 a) := by
      intro j hj hhit
      rcases hhit with hm1 | hp1
      · exact advance_ne_of_hitCount_zero (pathOf p a) r
          (geom.zero_cooldown_pm2_and_outer j (by omega) u₀ hu₀
            (code (l₁ + 1 + 1) j r).val (code (l₁ + 1 + 1) j r).isLt (-1) (by omega)) hm1
      · exact advance_ne_of_hitCount_zero (pathOf p a) r
          (geom.zero_cooldown_pm2_and_outer j (by omega) u₀ hu₀
            (code (l₁ + 1 + 1) j r).val (code (l₁ + 1 + 1) j r).isLt 1 (by omega)) hp1
    have hal : alivePath p r (l₁ + 1) d u₀ a := fun j hj => hnohit j (by omega)
    have hne0 : delta (pathOf p a) r l₂ ≠ 0 := by
      have hne := alivePath_ne_zero p r (l₀ := l₁ + 1) (d := d) (u₀ := u₀) (wide := false)
        hu₀ a hdel1 hal
      simpa only [show (l₁ + 1) + d = l₂ by omega] using hne
    have hidx_ne : (pathOf p a).index l₂ ≠ r.index l₂ := mt (delta_zero _ _ _).mpr hne0
    have hadv_d : advance (l₁ + 1) d u₀ (pathOf p a) r = delta (pathOf p a) r l₂ := by
      rw [← advance_mod, ← hdel1, advance_eq, show (l₁ + 1) + d = l₂ by omega]
    have hm1 : delta (pathOf p a) r l₂ ≠ (-1 : ℤ) % (RING_M : ℤ) := fun he =>
      hnohit d le_rfl (Or.inl (by unfold atTargetPath; rw [hadv_d]; exact he))
    have hp1 : delta (pathOf p a) r l₂ ≠ (1 : ℤ) % (RING_M : ℤ) := fun he =>
      hnohit d le_rfl (Or.inr (by unfold atTargetPath; rw [hadv_d]; exact he))
    exact (off_step_miss (pathOf p a) r l₂ hidx_ne hm1 hp1).2.1 hl₂_eq

/-! #### 1b. Exact 10-Layer Avoidance Dichotomy (`pCard_noHit10_zero_or_ge_half`) -/

/-- Event that a path starting at `(M, u_M)` avoids `{0, ±1}` at layers `M + i` for all `i < k`. -/
def noHitBefore (p : Pos) (r : Route) (M k : ℕ) (u_M : ℤ) (a : PathID) : Prop :=
  ∀ i < k, ¬ (atTargetPath p r M i u_M 0 a ∨
              atTargetPath p r M i u_M (-1) a ∨
              atTargetPath p r M i u_M 1 a)

private theorem noHitBefore_depends_suffix (p : Pos) (r : Route) {M k : ℕ}
    (hL : M + 1 ≤ 50) (u_M : ℤ) {a b : PathID}
    (hab : (splitPath (M + 1) hL a).2 = (splitPath (M + 1) hL b).2) :
    noHitBefore p r M k u_M a ↔ noHitBefore p r M k u_M b := by
  refine forall_congr' fun i => forall_congr' fun _ => not_congr ?_
  refine or_congr (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M 0)
    (or_congr (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M (-1))
      (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M 1))

private theorem int_dvd_sub_of_emod_eq {a b m : ℤ} (h : a % m = b % m) : m ∣ a - b :=
  Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, sub_self, Int.zero_emod])

private theorem bitsVal_window_eq_code (s d : ℕ) (h : Route) :
    GateA.PrimeRing.bitsVal d (window s d h) = (code s d h).val := by
  induction d with
  | zero => rfl
  | succ d _ => simp only [GateA.PrimeRing.bitsVal, code]

private theorem pCard_code_filter_eq (p : Pos) {n d : ℕ} (h : n + d ≤ 50) (P : ℕ → Bool) :
    pCard (fun a => P (code n d (pathOf p a)).val = true) =
      ((List.range (2 ^ d)).filter P).length * 2 ^ (50 - d) := by
  have hc := count_window_path p h P Finset.univ
  simp only [Finset.mem_univ, and_true, Finset.card_univ] at hc
  have hout : Fintype.card (OutsidePath n d) = 2 ^ (50 - d) := by
    have hct := count_window_path p h (fun _ => true) Finset.univ
    simp only [Finset.mem_univ, and_true, Finset.card_univ, Finset.filter_true, Fintype.card_fin] at hct
    have hlen : ((List.range (2 ^ d)).filter fun _ => true).length = 2 ^ d := by simp
    rw [hlen] at hct
    have hpow : 2 ^ 50 = 2 ^ d * 2 ^ (50 - d) := by
      rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) (hct.symm.trans hpow)
  rw [pCard_eq_card, hc, hout]

private theorem pCard_window_bitsVal_eq (p : Pos) {M i₀ : ℕ} (hMi : M + i₀ ≤ 49)
    (w : ℕ) (hw : w < 2 ^ i₀) :
    pCard (fun a => GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w) = 2 ^ (50 - i₀) := by
  have heqv : pCard (fun a => GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w) =
      pCard (fun a => decide ((code (M + 1) i₀ (pathOf p a)).val = w) = true) :=
    pCard_ext fun a => by simp [bitsVal_window_eq_code]
  rw [heqv, pCard_code_filter_eq p (n := M + 1) (d := i₀) (by omega) (fun k : ℕ => decide (k = w))]
  have hflt : ((List.range (2 ^ i₀)).filter (fun k : ℕ => decide (k = w))).length = 1 := by
    have hnd : ((List.range (2 ^ i₀)).filter (fun k : ℕ => decide (k = w))).Nodup :=
      List.nodup_range.filter _
    have hts : ((List.range (2 ^ i₀)).filter (fun k : ℕ => decide (k = w))).toFinset = {w} := by
      ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
    rw [← List.toFinset_card_of_nodup hnd, hts, Finset.card_singleton]
  rw [hflt, one_mul]

private theorem pCard_atTargetPath_le_small (p : Pos) (r : Route) {M i : ℕ}
    (hMi : M + i ≤ 49) (hi9 : i ≤ 9) (u_M y : ℤ) :
    pCard (atTargetPath p r M i u_M y) ≤ 2 ^ (50 - i) := by
  have heqv : pCard (atTargetPath p r M i u_M y) =
      pCard (fun a => geom.hitPred i u_M (code (M + 1) i r).val y (code (M + 1) i (pathOf p a)).val = true) :=
    pCard_ext fun a => advance_hit (pathOf p a) r M i u_M y
  rw [heqv, pCard_code_filter_eq p (n := M + 1) (d := i) (by omega) (geom.hitPred i u_M (code (M + 1) i r).val y)]
  have hle1 : ((List.range (2 ^ i)).filter (geom.hitPred i u_M (code (M + 1) i r).val y)).length ≤ 1 := by
    have hpow : 2 ^ i ≤ 512 := (Nat.pow_le_pow_right (by decide) hi9).trans_eq (by decide)
    have hnd : ((List.range (2 ^ i)).filter (geom.hitPred i u_M (code (M + 1) i r).val y)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd, Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk₁ hk₂
    have h1 : ((2 : ℤ) ^ i * u_M + 2 * ((k₁ : ℤ) - ((code (M + 1) i r).val : ℤ)) - y) % (geom.M : ℤ) = 0 := by
      have hk := hk₁.2; unfold GateA.PrimeRing.hitPred at hk; exact decide_eq_true_eq.mp hk
    have h2 : ((2 : ℤ) ^ i * u_M + 2 * ((k₂ : ℤ) - ((code (M + 1) i r).val : ℤ)) - y) % (geom.M : ℤ) = 0 := by
      have hk := hk₂.2; unfold GateA.PrimeRing.hitPred at hk; exact decide_eq_true_eq.mp hk
    have hsub : ((2 : ℤ) ^ i * u_M + 2 * ((k₁ : ℤ) - ((code (M + 1) i r).val : ℤ)) - y) -
        ((2 : ℤ) ^ i * u_M + 2 * ((k₂ : ℤ) - ((code (M + 1) i r).val : ℤ)) - y) =
        2 * ((k₁ : ℤ) - (k₂ : ℤ)) := by ring
    have hdvd : (2203 : ℤ) ∣ 2 * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      rw [← hsub]; exact int_dvd_sub_of_emod_eq (h1.trans h2.symm)
    obtain ⟨c, hc⟩ := hdvd
    have hlt1 : (k₁ : ℤ) < 512 := by omega
    have hlt2 : (k₂ : ℤ) < 512 := by omega
    have hc0 : c = 0 := by nlinarith
    subst hc0; omega
  calc ((List.range (2 ^ i)).filter (geom.hitPred i u_M (code (M + 1) i r).val y)).length * 2 ^ (50 - i)
      ≤ 1 * 2 ^ (50 - i) := Nat.mul_le_mul_right _ hle1
    _ = 2 ^ (50 - i) := one_mul _

private theorem small_nonzero_avoids_hit (p : Pos) (r : Route) {M i₀ k : ℕ}
    {z : ℤ} (hz_lo : 2 ≤ z.natAbs)
    (hz_bound : (z.natAbs + 2) * 2 ^ k ≤ 2202) (a : PathID) :
    ¬ (atTargetPath p r (M + i₀) k z 0 a ∨
       atTargetPath p r (M + i₀) k z (-1) a ∨
       atTargetPath p r (M + i₀) k z 1 a) := by
  intro hhit
  have hclosed : advance (M + i₀) k z (pathOf p a) r =
      ((2 : ℤ) ^ k * z +
        2 * ((GateA.PrimeRing.bitsVal k (window (M + i₀ + 1) k (pathOf p a)) : ℤ) -
             (GateA.PrimeRing.bitsVal k (window (M + i₀ + 1) k r) : ℤ))) % (RING_M : ℤ) :=
    geom.iterU_closed z k _ _
  have hbh : (GateA.PrimeRing.bitsVal k (window (M + i₀ + 1) k (pathOf p a)) : ℤ) < (2 : ℤ) ^ k := by
    exact_mod_cast GateA.PrimeRing.bitsVal_lt k (window (M + i₀ + 1) k (pathOf p a))
  have hbr : (GateA.PrimeRing.bitsVal k (window (M + i₀ + 1) k r) : ℤ) < (2 : ℤ) ^ k := by
    exact_mod_cast GateA.PrimeRing.bitsVal_lt k (window (M + i₀ + 1) k r)
  let diff : ℤ := (GateA.PrimeRing.bitsVal k (window (M + i₀ + 1) k (pathOf p a)) : ℤ) -
      (GateA.PrimeRing.bitsVal k (window (M + i₀ + 1) k r) : ℤ)
  have hdiff_lo : -((2 : ℤ) ^ k - 1) ≤ diff := by dsimp only [diff]; omega
  have hdiff_hi : diff ≤ (2 : ℤ) ^ k - 1 := by dsimp only [diff]; omega
  let N : ℤ := (2 : ℤ) ^ k * z + 2 * diff
  have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have hzb : ((z.natAbs : ℤ) + 2) * (2 : ℤ) ^ k ≤ 2202 := by exact_mod_cast hz_bound
  have hN_bd : (2 ≤ N ∧ N ≤ 2201) ∨ (-2201 ≤ N ∧ N ≤ -2) := by
    rcases Int.natAbs_eq z with hz | hz
    · left
      have hge : (2 : ℤ) ≤ z := by omega
      have hz_eq : (z.natAbs : ℤ) = z := hz.symm
      constructor
      · dsimp only [N]; nlinarith
      · dsimp only [N]; rw [hz_eq] at hzb; nlinarith
    · right
      have hle : z ≤ -2 := by omega
      have hz_eq : (z.natAbs : ℤ) = -z := by omega
      constructor
      · dsimp only [N]; rw [hz_eq] at hzb; nlinarith
      · dsimp only [N]; nlinarith
  have hM : (RING_M : ℤ) = 2203 := rfl
  rcases hhit with h0 | hm1 | hp1
  · unfold atTargetPath at h0; rw [hclosed, hM] at h0
    have hdvd : (2203 : ℤ) ∣ N := Int.dvd_of_emod_eq_zero (by simpa [N, diff] using h0)
    obtain ⟨c, hc⟩ := hdvd; rcases hN_bd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · unfold atTargetPath at hm1; rw [hclosed, hM] at hm1
    have hdvd : (2203 : ℤ) ∣ N - (-1) := int_dvd_sub_of_emod_eq (by simpa [N, diff] using hm1)
    obtain ⟨c, hc⟩ := hdvd; rcases hN_bd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · unfold atTargetPath at hp1; rw [hclosed, hM] at hp1
    have hdvd : (2203 : ℤ) ∣ N - 1 := int_dvd_sub_of_emod_eq (by simpa [N, diff] using hp1)
    obtain ⟨c, hc⟩ := hdvd; rcases hN_bd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Exact 10-Layer Avoidance Dichotomy (`pCard_noHit10_zero_or_ge_half`)**:
Starting from ANY residue `u_M : ℤ` at ANY layer `M ≤ 39`, the event `noHitBefore p r M 10 u_M`
either is completely empty (`pCard = 0`) or has probability at least `1/2` (`pCard ≥ 2^49`). -/
theorem pCard_noHit10_zero_or_ge_half (p : Pos) (r : Route) {M : ℕ} (hM : M ≤ 39) (u_M : ℤ) :
    pCard (noHitBefore p r M 10 u_M) = 0 ∨ 2 ^ 49 ≤ pCard (noHitBefore p r M 10 u_M) := by
  let hitAt (i : ℕ) (a : PathID) : Prop :=
    atTargetPath p r M i u_M 0 a ∨ atTargetPath p r M i u_M (-1) a ∨ atTargetPath p r M i u_M 1 a
  by_cases h0 : ∃ a : PathID, hitAt 0 a
  · left
    obtain ⟨a₀, ha₀⟩ := h0
    have hall : ∀ a : PathID, ¬ noHitBefore p r M 10 u_M a := by
      intro a hnh
      have hsame : ∀ y : ℤ, atTargetPath p r M 0 u_M y a₀ ↔ atTargetPath p r M 0 u_M y a := by
        intro y; simp [atTargetPath, advance, GateA.PrimeRing.iterU]
      exact hnh 0 (by decide) (by rcases ha₀ with h | h | h <;> simp only [hsame] at h <;> tauto)
    have hemp : pFinset (noHitBefore p r M 10 u_M) = ∅ := by
      ext a; simp only [mem_pFinset, Finset.notMem_empty, iff_false]; exact hall a
    rw [pCard_def, hemp, Finset.card_empty]
  · push Not at h0
    have hcase_small : ∀ (i₀ : ℕ), 1 ≤ i₀ → i₀ ≤ 3 →
        (∀ i < i₀, ∀ a : PathID, ¬ hitAt i a) →
        (∃ a₀ : PathID, hitAt i₀ a₀) →
        pCard (noHitBefore p r M 10 u_M) = 0 ∨ 2 ^ 49 ≤ pCard (noHitBefore p r M 10 u_M) := by
      intro i₀ hi1 hi3 hprev ⟨a₀, ha₀⟩
      let w₀ : ℕ := GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a₀))
      have hw₀ : w₀ < 2 ^ i₀ := GateA.PrimeRing.bitsVal_lt i₀ _
      obtain ⟨y₀, hy₀_mem, hy₀_hit⟩ :
          ∃ y₀ : ℤ, (y₀ = 0 ∨ y₀ = -1 ∨ y₀ = 1) ∧ atTargetPath p r M i₀ u_M y₀ a₀ := by
        rcases ha₀ with h | h | h
        · exact ⟨0, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr (Or.inl rfl), h⟩
        · exact ⟨1, Or.inr (Or.inr rfl), h⟩
      let zOf (w : ℕ) : ℤ := y₀ + 2 * ((w : ℤ) - (w₀ : ℤ))
      have hadv_w : ∀ (a : PathID) (w : ℕ),
          GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w →
          advance M i₀ u_M (pathOf p a) r = zOf w % (RING_M : ℤ) := by
        intro a w hw
        have ha_cl : advance M i₀ u_M (pathOf p a) r =
            ((2 : ℤ) ^ i₀ * u_M +
              2 * ((w : ℤ) - (GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ r) : ℤ))) % (RING_M : ℤ) := by
          rw [← hw]; exact geom.iterU_closed u_M i₀ _ _
        have ha₀_cl : advance M i₀ u_M (pathOf p a₀) r =
            ((2 : ℤ) ^ i₀ * u_M +
              2 * ((w₀ : ℤ) - (GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ r) : ℤ))) % (RING_M : ℤ) :=
          geom.iterU_closed u_M i₀ _ _
        have heq0 : ((2 : ℤ) ^ i₀ * u_M +
              2 * ((w₀ : ℤ) - (GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ r) : ℤ))) % (RING_M : ℤ) =
            y₀ % (RING_M : ℤ) := ha₀_cl.symm.trans hy₀_hit
        have hstep : ((2 : ℤ) ^ i₀ * u_M +
              2 * ((w : ℤ) - (GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ r) : ℤ))) =
            ((2 : ℤ) ^ i₀ * u_M +
              2 * ((w₀ : ℤ) - (GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ r) : ℤ))) +
              2 * ((w : ℤ) - (w₀ : ℤ)) := by ring
        rw [ha_cl, hstep, Int.add_emod, heq0, ← Int.add_emod]
      let S_good : Finset ℕ := (Finset.range (2 ^ i₀)).filter fun w => 2 ≤ (zOf w).natAbs
      have hgood_mem : ∀ (a : PathID),
          GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) ∈ S_good →
          noHitBefore p r M 10 u_M a := by
        intro a ha
        obtain ⟨hw_lt, hz_lo⟩ := Finset.mem_filter.mp ha
        rw [Finset.mem_range] at hw_lt
        let w := GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a))
        have hz_hi : (zOf w).natAbs ≤ 2 ^ (i₀ + 1) - 1 := by
          dsimp only [zOf]
          have h1 : (w : ℤ) < (2 : ℤ) ^ i₀ := by exact_mod_cast hw_lt
          have h2 : (w₀ : ℤ) < (2 : ℤ) ^ i₀ := by exact_mod_cast hw₀
          have hp2 : (2 : ℤ) ^ (i₀ + 1) = 2 * (2 : ℤ) ^ i₀ := by ring
          rcases hy₀_mem with rfl | rfl | rfl <;> omega
        have hz15 : (zOf w).natAbs ≤ 15 := by
          have : 2 ^ (i₀ + 1) ≤ 16 :=
            (Nat.pow_le_pow_right (by decide) (by omega : i₀ + 1 ≤ 4)).trans_eq (by decide)
          omega
        intro j hj
        by_cases hji : j < i₀
        · exact hprev j hji a
        · by_cases hjeq : j = i₀
          · subst j
            have hadv := hadv_w a w rfl
            intro hhit
            have hM : (RING_M : ℤ) = 2203 := rfl
            have hz_lo' : 2 ≤ (zOf w).natAbs := hz_lo
            have hzw : (2 ≤ zOf w ∧ zOf w ≤ 15) ∨ (-15 ≤ zOf w ∧ zOf w ≤ -2) := by
              rcases Int.natAbs_eq (zOf w) with hz | hz <;> omega
            rcases hhit with h | h | h
            · unfold atTargetPath at h; rw [hadv, hM] at h
              have hdvd : (2203 : ℤ) ∣ zOf w := Int.dvd_of_emod_eq_zero (by simpa using h)
              obtain ⟨c, hc⟩ := hdvd; rcases hzw with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · unfold atTargetPath at h; rw [hadv, hM] at h
              have hdvd : (2203 : ℤ) ∣ zOf w - (-1) := int_dvd_sub_of_emod_eq h
              obtain ⟨c, hc⟩ := hdvd; rcases hzw with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · unfold atTargetPath at h; rw [hadv, hM] at h
              have hdvd : (2203 : ℤ) ∣ zOf w - 1 := int_dvd_sub_of_emod_eq h
              obtain ⟨c, hc⟩ := hdvd; rcases hzw with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · have hrel : ∀ y : ℤ, atTargetPath p r M j u_M y a ↔
                atTargetPath p r (M + i₀) (j - i₀) (zOf w) y a := by
              intro y
              have hadv : advance M j u_M (pathOf p a) r =
                  advance (M + i₀) (j - i₀) (zOf w) (pathOf p a) r := by
                have hsum : i₀ + (j - i₀) = j := by omega
                conv_lhs => rw [← hsum, advance_add]
                rw [hadv_w a w rfl, advance_mod]
              simp only [atTargetPath, hadv]
            simp only [hrel]
            have hz_bd : ((zOf w).natAbs + 2) * 2 ^ (j - i₀) ≤ 2202 := by
              have hcases : i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by omega
              rcases hcases with rfl | rfl | rfl
              · have h1 : (zOf w).natAbs ≤ 3 := by omega
                have h2 : 2 ^ (j - 1) ≤ 256 :=
                  (Nat.pow_le_pow_right (by decide) (by omega : j - 1 ≤ 8)).trans_eq (by decide)
                nlinarith
              · have h1 : (zOf w).natAbs ≤ 7 := by omega
                have h2 : 2 ^ (j - 2) ≤ 128 :=
                  (Nat.pow_le_pow_right (by decide) (by omega : j - 2 ≤ 7)).trans_eq (by decide)
                nlinarith
              · have h1 : (zOf w).natAbs ≤ 15 := by omega
                have h2 : 2 ^ (j - 3) ≤ 64 :=
                  (Nat.pow_le_pow_right (by decide) (by omega : j - 3 ≤ 6)).trans_eq (by decide)
                nlinarith
            exact small_nonzero_avoids_hit p r hz_lo hz_bd a
      by_cases hS0 : S_good.card = 0
      · left
        have hemp : pFinset (noHitBefore p r M 10 u_M) = ∅ := by
          ext a
          simp only [mem_pFinset, Finset.notMem_empty, iff_false]
          intro hnh
          let w := GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a))
          have hw_lt : w < 2 ^ i₀ := GateA.PrimeRing.bitsVal_lt i₀ _
          have hnot : w ∉ S_good := by rw [Finset.card_eq_zero.mp hS0]; exact Finset.notMem_empty w
          have hz_lt2 : (zOf w).natAbs < 2 := by
            by_contra hge
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, by omega⟩)
          have hadv := hadv_w a w rfl
          apply hnh i₀ (by omega)
          have hcases : zOf w = 0 ∨ zOf w = -1 ∨ zOf w = 1 := by omega
          rcases hcases with hz | hz | hz
          · exact Or.inl (by simp [atTargetPath, hadv, hz])
          · exact Or.inr (Or.inl (by simp [atTargetPath, hadv, hz]))
          · exact Or.inr (Or.inr (by simp [atTargetPath, hadv, hz]))
        rw [pCard_def, hemp, Finset.card_empty]
      · right
        have hS_ge : 2 ^ (i₀ - 1) ≤ S_good.card := by
          have hbad_le2 : ((Finset.range (2 ^ i₀)).filter fun w => ¬ (2 ≤ (zOf w).natAbs)).card ≤ 2 := by
            rcases hy₀_mem with rfl | rfl | rfl
            · have hsub0 : ((Finset.range (2 ^ i₀)).filter fun w => ¬ (2 ≤ (zOf w).natAbs)) ⊆ {w₀} := by
                intro w hw; have hlt2 : (zOf w).natAbs < 2 := by have := (Finset.mem_filter.mp hw).2; omega
                dsimp only [zOf] at hlt2; simp; omega
              exact (Finset.card_le_card hsub0).trans (by simp)
            · have hsub1 : ((Finset.range (2 ^ i₀)).filter fun w => ¬ (2 ≤ (zOf w).natAbs)) ⊆ {w₀, w₀ + 1} := by
                intro w hw; have hlt2 : (zOf w).natAbs < 2 := by have := (Finset.mem_filter.mp hw).2; omega
                dsimp only [zOf] at hlt2; simp; omega
              exact (Finset.card_le_card hsub1).trans Finset.card_le_two
            · have hsub2 : ((Finset.range (2 ^ i₀)).filter fun w => ¬ (2 ≤ (zOf w).natAbs)) ⊆ {w₀, w₀ - 1} := by
                intro w hw; have hlt2 : (zOf w).natAbs < 2 := by have := (Finset.mem_filter.mp hw).2; omega
                dsimp only [zOf] at hlt2; simp; omega
              exact (Finset.card_le_card hsub2).trans Finset.card_le_two
          have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ i₀))
            (p := fun w => 2 ≤ (zOf w).natAbs)
          rw [Finset.card_range] at hsum
          change S_good.card + ((Finset.range (2 ^ i₀)).filter fun w => ¬ (2 ≤ (zOf w).natAbs)).card = 2 ^ i₀ at hsum
          have hcases : i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by omega
          rcases hcases with rfl | rfl | rfl <;> omega
        have hsub : S_good.biUnion (fun w => pFinset (fun a =>
              GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w)) ⊆
            pFinset (noHitBefore p r M 10 u_M) := by
          intro a ha
          obtain ⟨w, hwS, haw⟩ := Finset.mem_biUnion.mp ha
          have heq : GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w := mem_pFinset.mp haw
          exact mem_pFinset.mpr (hgood_mem a (heq ▸ hwS))
        have hdisj : (S_good : Set ℕ).PairwiseDisjoint (fun w => pFinset (fun a =>
            GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w)) := by
          intro w1 _ w2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a h1 h2
          exact hne ((mem_pFinset.mp h1).symm.trans (mem_pFinset.mp h2))
        have hcard_union :
            (S_good.biUnion (fun w => pFinset (fun a =>
              GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w))).card =
            S_good.card * 2 ^ (50 - i₀) := by
          rw [Finset.card_biUnion hdisj]
          have hterm : ∀ w ∈ S_good,
              (pFinset (fun a => GateA.PrimeRing.bitsVal i₀ (window (M + 1) i₀ (pathOf p a)) = w)).card =
              2 ^ (50 - i₀) := fun w hw => by
            rw [← pCard_def]
            exact pCard_window_bitsVal_eq p (M := M) (i₀ := i₀) (by omega) w
              (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        have hle := Finset.card_le_card hsub
        rw [hcard_union, ← pCard_def] at hle
        have hpow49 : 2 ^ 49 = 2 ^ (i₀ - 1) * 2 ^ (50 - i₀) := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ 49 = 2 ^ (i₀ - 1) * 2 ^ (50 - i₀) := hpow49
          _ ≤ S_good.card * 2 ^ (50 - i₀) := Nat.mul_le_mul_right _ hS_ge
          _ ≤ pCard (noHitBefore p r M 10 u_M) := hle
    by_cases h1 : ∃ a : PathID, hitAt 1 a
    · exact hcase_small 1 le_rfl (by decide)
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact h0) h1
    · push Not at h1
      by_cases h2 : ∃ a : PathID, hitAt 2 a
      · exact hcase_small 2 (by decide) (by decide)
          (fun i hi => by
            have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl | rfl
            · exact h0
            · exact h1) h2
      · push Not at h2
        by_cases h3 : ∃ a : PathID, hitAt 3 a
        · exact hcase_small 3 (by decide) le_rfl
            (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              rcases this with rfl | rfl | rfl
              · exact h0
              · exact h1
              · exact h2) h3
        · push Not at h3
          right
          have hcov : pFinset (fun _ : PathID => True) ⊆
              pFinset (noHitBefore p r M 10 u_M) ∪
              (Finset.Ico 4 10).biUnion (fun i =>
                pFinset (atTargetPath p r M i u_M 0) ∪
                pFinset (atTargetPath p r M i u_M (-1)) ∪
                pFinset (atTargetPath p r M i u_M 1)) := by
            intro a _
            by_cases hnh : noHitBefore p r M 10 u_M a
            · exact Finset.mem_union_left _ (mem_pFinset.mpr hnh)
            · refine Finset.mem_union_right _ ?_
              unfold noHitBefore at hnh
              push Not at hnh
              obtain ⟨i, hi10, hhit⟩ := hnh
              have hi4 : 4 ≤ i := by
                by_contra hlt
                have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                rcases this with rfl | rfl | rfl | rfl
                · exact h0 a hhit
                · exact h1 a hhit
                · exact h2 a hhit
                · exact h3 a hhit
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi4, hi10⟩, ?_⟩
              rcases hhit with h | h | h
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pFinset.mpr h))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_pFinset.mpr h))
              · exact Finset.mem_union_right _ (mem_pFinset.mpr h)
          have hcard_le : 2 ^ 50 ≤ pCard (noHitBefore p r M 10 u_M) +
              ∑ i ∈ Finset.Ico 4 10, (3 * 2 ^ (50 - i)) := by
            have hT : (pFinset (fun _ : PathID => True)).card = 2 ^ 50 := by
              rw [← pCard_def]; exact pCard_univ fun _ => trivial
            rw [← hT, pCard_def]
            refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
            refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi => ?_)) _
            obtain ⟨_, hi10⟩ := Finset.mem_Ico.mp hi
            have hu1 := Finset.card_union_le
              (pFinset (atTargetPath p r M i u_M 0) ∪ pFinset (atTargetPath p r M i u_M (-1)))
              (pFinset (atTargetPath p r M i u_M 1))
            have hu2 := Finset.card_union_le
              (pFinset (atTargetPath p r M i u_M 0))
              (pFinset (atTargetPath p r M i u_M (-1)))
            have h0' := pCard_atTargetPath_le_small p r (M := M) (i := i) (by omega) (by omega) u_M 0
            have hm' := pCard_atTargetPath_le_small p r (M := M) (i := i) (by omega) (by omega) u_M (-1)
            have hp' := pCard_atTargetPath_le_small p r (M := M) (i := i) (by omega) (by omega) u_M 1
            simp only [pCard_def] at h0' hm' hp'
            omega
          have hsum_val : ∑ i ∈ Finset.Ico 4 10, (3 * 2 ^ (50 - i)) = 189 * 2 ^ 41 := by decide
          rw [hsum_val] at hcard_le
          have : 2 ^ 50 = 512 * 2 ^ 41 := by decide
          have : 2 ^ 49 = 256 * 2 ^ 41 := by decide
          omega

/-! #### 1c. Unified Tight Mixture Post-Gap Domination (`single_layer_dom_after10_mix`, `single_layer_dom_noHit10_mix`) -/

private theorem pCard_E_and_atTarget_le_inv1024 (p : Pos) (r : Route) {M M_post : ℕ}
    (hgap : M + 10 ≤ M_post) (hM49 : M_post ≤ 49) (u_M y : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ)) :
    (pCard (fun a => E a ∧ delta (pathOf p a) r M_post = y % (RING_M : ℤ)) : ℚ) ≤
      (1 / 1024 : ℚ) * (pCard E : ℚ) := by
  have hL : M + 1 ≤ 50 := by omega
  have heqv :
      pCard (fun a => E a ∧ delta (pathOf p a) r M_post = y % (RING_M : ℤ)) =
      pCard (fun a => E a ∧ atTargetPath p r M (M_post - M) u_M y a) := by
    refine pCard_ext fun a => and_congr_right fun hEa => ?_
    have hadv : advance M (M_post - M) u_M (pathOf p a) r = delta (pathOf p a) r M_post := by
      rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
    simp only [atTargetPath, hadv]
  rw [heqv]
  have hmul := pCard_splitPath_mul (M + 1) hL E (atTargetPath p r M (M_post - M) u_M y) hEpre
    (fun _ _ hab => atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M y)
  have hmul_q :
      (pCard (fun a => E a ∧ atTargetPath p r M (M_post - M) u_M y a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
      (pCard E : ℚ) * (pCard (atTargetPath p r M (M_post - M) u_M y) : ℚ) := by exact_mod_cast hmul
  have hcost : (pCard (atTargetPath p r M (M_post - M) u_M y) : ℚ) ≤
      (1 / 1024 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) := by
    have h1 := pCard_atTargetPath_le_cost_tail p r (l := M) (d := M_post - M)
      (by omega) (by omega) (wide := false) u_M y
    have h2 : cost false (M_post - M) ≤ 1 / 1024 := by
      unfold cost hitCap
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by omega)]
      exact tail_cost_le_inv1024 (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (Nat.two_pow_pos 50))
  rw [hmul_q]
  calc (pCard E : ℚ) * (pCard (atTargetPath p r M (M_post - M) u_M y) : ℚ)
      ≤ (pCard E : ℚ) * ((1 / 1024 : ℚ) * ((2 ^ 50 : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
    _ = (1 / 1024 : ℚ) * (pCard E : ℚ) * ((2 ^ 50 : ℕ) : ℚ) := by ring

private theorem aliveFrom_ne_zero_loc (p : Pos) (r : Route) {M M_post l : ℕ}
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
    have hne_k : delta (pathOf p a) r k ≠ 0 := ih ⟨hal.1, fun j hj1 hj2 => hal.2 j hj1 (by omega)⟩
    have hidx_ne : (pathOf p a).index k ≠ r.index k := mt (delta_zero _ _ _).mpr hne_k
    have hadv : advance M (k - M) u_M (pathOf p a) r = delta (pathOf p a) r k := by
      rw [← advance_mod, ← hdel, advance_eq, Nat.add_sub_cancel' (by omega)]
    have hno := hal.2 k hk (Nat.lt_succ_self k)
    simp only [atTargetPath, hadv] at hno
    exact mt (delta_zero _ _ _).mp
      (off_step_miss (pathOf p a) r k hidx_ne (fun h => hno (Or.inl h)) (fun h => hno (Or.inr h))).1

private theorem pCard_aliveFrom_ge_loc (p : Pos) (r : Route) {M M_post l : ℕ}
    (hgap : M + 10 ≤ M_post) (hMl : M_post ≤ l) (hl49 : l ≤ 49) (u_M : ℤ) :
    ((9 : ℚ) / 10) * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (aliveFrom p r M M_post l u_M) : ℚ) := by
  have hcov : pFinset (fun _ : PathID => True) ⊆
      pFinset (aliveFrom p r M M_post l u_M) ∪
      pFinset (atTargetPath p r M (M_post - M) u_M 0) ∪
      (Finset.Ico M_post l).biUnion (fun k =>
        pFinset (atTargetPath p r M (k - M) u_M (-1)) ∪
        pFinset (atTargetPath p r M (k - M) u_M 1)) := by
    intro a _
    by_cases hal : aliveFrom p r M M_post l u_M a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pFinset.mpr hal))
    · unfold aliveFrom at hal; push Not at hal
      by_cases hz : advance M (M_post - M) u_M (pathOf p a) r = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_pFinset.mpr (by simpa [atTargetPath] using hz)))
      · obtain ⟨k, hk1, hk2, hhit⟩ := hal hz
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, ?_⟩)
        exact Finset.mem_union.mpr (hhit.imp mem_pFinset.mpr mem_pFinset.mpr)
  have hcard_le : 2 ^ 50 ≤ pCard (aliveFrom p r M M_post l u_M) +
      pCard (atTargetPath p r M (M_post - M) u_M 0) +
      ∑ k ∈ Finset.Ico M_post l,
        (pCard (atTargetPath p r M (k - M) u_M (-1)) + pCard (atTargetPath p r M (k - M) u_M 1)) := by
    have hT : (pFinset (fun _ : PathID => True)).card = 2 ^ 50 := by
      rw [← pCard_def]; exact pCard_univ fun _ => trivial
    rw [← hT]; simp only [pCard_def]
    refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans ?_)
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
  have hc10 : ∀ d, 10 ≤ d → cost false d ≤ 1 / 1024 := fun d hd => by
    unfold cost hitCap; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (by omega)]; exact tail_cost_le_inv1024 hd
  have hz0 : (pCard (atTargetPath p r M (M_post - M) u_M 0) : ℚ) ≤ (1 / 1024 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) :=
    (pCard_atTargetPath_le_cost_tail p r (l := M) (d := M_post - M) (by omega) (by omega) (wide := false) u_M 0).trans
      (mul_le_mul_of_nonneg_right (hc10 _ (by omega)) (by positivity))
  have hsum_bd : (∑ k ∈ Finset.Ico M_post l,
      ((pCard (atTargetPath p r M (k - M) u_M (-1)) : ℚ) +
       (pCard (atTargetPath p r M (k - M) u_M 1) : ℚ))) ≤
      (78 / 1024 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) := by
    have hterm : ∀ k ∈ Finset.Ico M_post l,
        ((pCard (atTargetPath p r M (k - M) u_M (-1)) : ℚ) +
         (pCard (atTargetPath p r M (k - M) u_M 1) : ℚ)) ≤ (2 / 1024 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) := by
      intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have h1 := (pCard_atTargetPath_le_cost_tail p r (l := M) (d := k - M) (by omega) (by omega) (wide := false) u_M (-1)).trans
        (mul_le_mul_of_nonneg_right (hc10 _ (by omega)) (by positivity))
      have h2 := (pCard_atTargetPath_le_cost_tail p r (l := M) (d := k - M) (by omega) (by omega) (wide := false) u_M 1).trans
        (mul_le_mul_of_nonneg_right (hc10 _ (by omega)) (by positivity))
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have h39 : ((Finset.Ico M_post l).card : ℚ) ≤ 39 := by
      exact_mod_cast (show (Finset.Ico M_post l).card ≤ 39 by rw [Nat.card_Ico]; omega)
    have hmul : ((Finset.Ico M_post l).card : ℚ) * (2 / 1024 : ℚ) ≤ 78 / 1024 := by linarith
    exact mul_le_mul_of_nonneg_right hmul (by positivity)
  have hq : ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (aliveFrom p r M M_post l u_M) : ℚ) +
      (pCard (atTargetPath p r M (M_post - M) u_M 0) : ℚ) +
      ∑ k ∈ Finset.Ico M_post l,
        ((pCard (atTargetPath p r M (k - M) u_M (-1)) : ℚ) +
         (pCard (atTargetPath p r M (k - M) u_M 1) : ℚ)) := by exact_mod_cast hcard_le
  have hnn : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
  have hcast : ((2 ^ 50 : ℕ) : ℚ) = (2 : ℚ) ^ 50 := by push_cast; rfl
  rw [hcast] at hz0 hsum_bd hq hnn ⊢
  linarith

/-- Unified post-gap mixture domination for `E ∧ B`, where `B` is an `(M+1)`-suffix predicate
that depends only on bits `< M_post` and has `pCard B ≥ (1/2) * 2^50` (or `pCard B = 0`),
with hit probability `≤ p_hit` (`1/1024` for `B = True`, `1/512` for `B = noHitBefore 10`). -/
private theorem single_layer_dom_postGap_mix_gen (p : Pos) (r : Route) {M M_post rem : ℕ}
    (hgap : M + 10 ≤ M_post) (hrem : M_post + rem = 49) (u_M : ℤ)
    (E B : PathID → Prop) (p_hit : ℚ) (_hp_hit : 0 ≤ p_hit)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (hBsuf : ∀ a b, (splitPath (M + 1) (by omega) a).2 = (splitPath (M + 1) (by omega) b).2 → (B a ↔ B b))
    (hBpre : ∀ (l : ℕ) (_hl : M_post ≤ l) (hl50 : l + 1 ≤ 50) (a b : PathID),
      (splitPath (l + 1) hl50 a).1 = (splitPath (l + 1) hl50 b).1 → (B a ↔ B b))
    (hBcard : pCard B = 0 ∨ 2 ^ 49 ≤ pCard B)
    (hEB_hit : ∀ y : ℤ,
      (pCard (fun a => (E a ∧ B a) ∧ delta (pathOf p a) r M_post = y % (RING_M : ℤ)) : ℚ) ≤
        p_hit * (pCard (fun a => E a ∧ B a) : ℚ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum (fun a => E a ∧ B a) (fun a => G (remTrace p r a M_post rem) (termOn p r a)) ≤
      (pCard (fun a => E a ∧ B a) : ℚ) *
        ((3 * p_hit) * chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) +
         (1 - 3 * p_hit) * chainEval rem (uOf M_post) (.ofR .MAX) (fun tr stF => G tr (isOn stF))) := by
  let En : PathID → Prop := fun a => E a ∧ B a
  have hL : M + 1 ≤ 50 := by omega
  rcases hBcard with hB0 | hBhalf
  · have hz : pCard En = 0 := Nat.eq_zero_of_le_zero ((pCard_mono (P := En) (Q := B) fun _ h => h.2).trans hB0.le)
    have hno : ∀ a, ¬ En a := fun a ha => by
      have hm : a ∈ pFinset En := mem_pFinset.mpr ha
      rw [pCard_def] at hz
      rw [Finset.card_eq_zero.mp hz] at hm
      exact Finset.notMem_empty a hm
    have hsum0 : pSum En (fun a => G (remTrace p r a M_post rem) (termOn p r a)) = 0 := by
      rw [pSum_congr (g := fun _ => (0 : ℚ)) (fun a ha => (hno a ha).elim), pSum_const, hz, Nat.cast_zero, zero_mul]
    rw [hsum0, hz, Nat.cast_zero, zero_mul]
  · -- Core induction on `aliveFrom` for `l > M_post`:
    have halive_dom : ∀ (r' l : ℕ), l + r' = 49 → M_post < l →
        ∀ (H : (Fin r' → Bool × Bool) → Bool → ℚ), MonoG r' H →
          pSum (fun a => En a ∧ aliveFrom p r M M_post l u_M a)
            (fun a => H (remTrace p r a l r') (termOn p r a)) ≤
          (pCard (fun a => En a ∧ aliveFrom p r M M_post l u_M a) : ℚ) *
            chainEval r' (uOf l) (.ofR .MAX) (fun tr stF => H tr (isOn stF)) := by
      intro r'
      induction r' with
      | zero =>
        intro l hl _ H _
        have hl49 : l = 49 := by omega
        subst hl49
        have hcong : pSum (fun a => En a ∧ aliveFrom p r M M_post 49 u_M a)
            (fun a => H (remTrace p r a 49 0) (termOn p r a)) =
            pSum (fun a => En a ∧ aliveFrom p r M M_post 49 u_M a) (fun _ => H Fin.elim0 false) :=
          pSum_congr fun a ⟨hEn, hal⟩ => by
            have hne49 : (pathOf p a).index 49 ≠ r.index 49 :=
              mt (delta_zero _ _ _).mpr (aliveFrom_ne_zero_loc p r (M := M) (M_post := M_post) (l := 49)
                (by omega) (by omega) u_M (hEdel a hEn.1) hal)
            rw [remTrace_zero]; simp [termOn, hne49]
        rw [hcong, pSum_const]
        exact le_rfl
      | succ r' ih =>
        intro l hl hMl H hH
        have hl49 : l < 49 := by omega
        let A : PathID → Prop := fun a => En a ∧ aliveFrom p r M M_post l u_M a
        let ApJ : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)
        let Aoth : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)
        let Amiss : PathID → Prop := fun a => En a ∧ aliveFrom p r M M_post (l + 1) u_M a
        have hdisj : ∀ a, ¬ (ApJ a ∧ Aoth a) := fun a ⟨h1, h2⟩ => by
          have heq := h1.2.symm.trans h2.2
          cases hb : r.branch l <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
        have hmiss_iff : ∀ a, Amiss a ↔ A a ∧ ¬ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
            delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)) := by
          intro a; constructor
          · rintro ⟨hEn, hal1⟩
            refine ⟨⟨hEn, hal1.1, fun k hk1 hk2 => hal1.2 k hk1 (by omega)⟩, fun hhit => ?_⟩
            have hadv : advance M (l - M) u_M (pathOf p a) r = delta (pathOf p a) r l := by
              rw [← advance_mod, ← hEdel a hEn.1, advance_eq, Nat.add_sub_cancel' (by omega)]
            have hno := hal1.2 l (by omega) (Nat.lt_succ_self l)
            simp only [atTargetPath, hadv] at hno
            cases hb : r.branch l <;> simp only [bits, bit, hb, Bool.not_false, Bool.not_true,
              Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at hhit
            · rcases hhit with h | h <;> [exact hno (Or.inl h); exact hno (Or.inr h)]
            · rcases hhit with h | h <;> [exact hno (Or.inr h); exact hno (Or.inl h)]
          · rintro ⟨⟨hEn, hal0⟩, hnot⟩
            refine ⟨hEn, hal0.1, fun k hk1 hk2 => ?_⟩
            by_cases hkl : k < l
            · exact hal0.2 k hk1 hkl
            · have hkeq : k = l := by omega
              subst k
              have hadv : advance M (l - M) u_M (pathOf p a) r = delta (pathOf p a) r l := by
                rw [← advance_mod, ← hEdel a hEn.1, advance_eq, Nat.add_sub_cancel' (by omega)]
              simp only [atTargetPath, hadv]; intro hhit; apply hnot
              cases hb : r.branch l <;> simp only [bits, bit, hb, Bool.not_false, Bool.not_true,
                Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
              · exact hhit
              · exact hhit.symm
        have hA_card : pCard A = pCard ApJ + pCard Aoth + pCard Amiss := by
          have h1 := pCard_disj2 A (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
            delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
          have h2 := pCard_disj2 (fun a => A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)))
            (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
          have he1 : pCard (fun a => (A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))) ∧
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)) = pCard ApJ :=
            pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
          have he2 : pCard (fun a => (A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))) ∧
              delta (pathOf p a) r l ≠ GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)) = pCard Aoth :=
            pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.1.2.resolve_left h.2⟩,
              fun h => ⟨⟨h.1, Or.inr h.2⟩, fun h1 => hdisj a ⟨⟨h.1, h1⟩, h⟩⟩⟩
          rw [h1, h2, he1, he2, pCard_ext hmiss_iff]
        have hA_sum : pSum A (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) =
            pSum ApJ (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) +
            pSum Aoth (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) +
            pSum Amiss (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) := by
          let fH : PathID → ℚ := fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)
          have h1 := pSum_disj2 A (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
            delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)) fH
          have h2 := pSum_disj2 (fun a => A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)))
            (fun a => delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)) fH
          have he1 : pSum (fun a => (A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))) ∧
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)) fH = pSum ApJ fH :=
            pSum_ext fH fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
          have he2 : pSum (fun a => (A a ∧ (delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ) ∨
              delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))) ∧
              delta (pathOf p a) r l ≠ GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)) fH = pSum Aoth fH :=
            pSum_ext fH fun a => ⟨fun h => ⟨h.1.1, h.1.2.resolve_left h.2⟩,
              fun h => ⟨⟨h.1, Or.inr h.2⟩, fun h1 => hdisj a ⟨⟨h.1, h1⟩, h⟩⟩⟩
          exact h1.trans (by rw [h2, he1, he2, pSum_ext fH hmiss_iff])
        have hA_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (A a ↔ A b) := by
          intro a b hab
          have habM : (splitPath (M + 1) hL a).1 = (splitPath (M + 1) hL b).1 := by
            apply Fin.ext
            have hv : a.val % 2 ^ (l + 1) = b.val % 2 ^ (l + 1) := congrArg Fin.val hab
            have hdiv : 2 ^ (M + 1) ∣ 2 ^ (l + 1) := Nat.pow_dvd_pow 2 (by omega)
            calc a.val % 2 ^ (M + 1) = (a.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := (Nat.mod_mod_of_dvd a.val hdiv).symm
              _ = (b.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := by rw [hv]
              _ = b.val % 2 ^ (M + 1) := Nat.mod_mod_of_dvd b.val hdiv
          refine and_congr (and_congr (hEpre a b habM) (hBpre l (by omega) (by omega) a b hab)) (and_congr ?_ ?_)
          · have hw : window (M + 1) (M_post - M) (pathOf p a) = window (M + 1) (M_post - M) (pathOf p b) := by
              funext j; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := j.isLt; omega)
            simp only [advance, hw]
          · refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk2 => not_congr ?_
            have hw : window (M + 1) (k - M) (pathOf p a) = window (M + 1) (k - M) (pathOf p b) := by
              funext j; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := j.isLt; omega)
            simp only [atTargetPath, advance, hw]
        have hcond_hit : ∀ y : ℤ,
            (pCard (fun a => A a ∧ delta (pathOf p a) r l = y % (RING_M : ℤ)) : ℚ) ≤ (pCard A : ℚ) * hMAX := by
          intro y
          have heqv : pCard (fun a => A a ∧ delta (pathOf p a) r l = y % (RING_M : ℤ)) =
              pCard (fun a => E a ∧ (B a ∧ aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a)) := by
            refine pCard_ext fun a => ?_
            constructor
            · rintro ⟨⟨⟨hEa, hBa⟩, hal⟩, hd⟩
              have hadv : advance M (l - M) u_M (pathOf p a) r = delta (pathOf p a) r l := by
                rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
              exact ⟨hEa, hBa, hal, by simpa only [atTargetPath, hadv] using hd⟩
            · rintro ⟨hEa, hBa, hal, ht⟩
              have hadv : advance M (l - M) u_M (pathOf p a) r = delta (pathOf p a) r l := by
                rw [← advance_mod, ← hEdel a hEa, advance_eq, Nat.add_sub_cancel' (by omega)]
              exact ⟨⟨⟨hEa, hBa⟩, hal⟩, by simpa only [atTargetPath, hadv] using ht⟩
          rw [heqv]
          have h1 := pCard_splitPath_mul (M + 1) hL E (fun a => B a ∧ aliveFrom p r M M_post l u_M a) hEpre
            (fun _ _ hab => and_congr (hBsuf _ _ hab) (and_congr
              (by simp only [pathOf_advance_depends_suffix p r (M + 1) hL hab (d := M_post - M) le_rfl u_M])
              (forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
                not_congr (or_congr (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M (-1))
                  (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M 1)))))
          have h2 := pCard_splitPath_mul (M + 1) hL E
            (fun a => B a ∧ aliveFrom p r M M_post l u_M a ∧ atTargetPath p r M (l - M) u_M y a) hEpre
            (fun _ _ hab => and_congr (hBsuf _ _ hab) (and_congr
              (and_congr
                (by simp only [pathOf_advance_depends_suffix p r (M + 1) hL hab (d := M_post - M) le_rfl u_M])
                (forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
                  not_congr (or_congr (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M (-1))
                    (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M 1))))
              (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M y)))
          have hA_eq : pCard A = pCard (fun a => E a ∧ B a ∧ aliveFrom p r M M_post l u_M a) :=
            pCard_ext fun _ => and_assoc
          have h1q : (pCard A : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
              (pCard E : ℚ) * (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a) : ℚ) := by
            rw [hA_eq]; exact_mod_cast h1
          have h2q : (pCard (fun a => E a ∧ (B a ∧ aliveFrom p r M M_post l u_M a ∧
              atTargetPath p r M (l - M) u_M y a)) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
              (pCard E : ℚ) * (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a ∧
              atTargetPath p r M (l - M) u_M y a) : ℚ) := by exact_mod_cast h2
          -- `pCard (B ∧ aliveFrom) ≥ (4/10) * 2^50` since `pCard B ≥ (1/2)*2^50` and `pCard aliveFrom ≥ (9/10)*2^50`!
          have hinter_ge : ((4 : ℚ) / 10) * ((2 ^ 50 : ℕ) : ℚ) ≤
              (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a) : ℚ) := by
            have hal_ge := pCard_aliveFrom_ge_loc p r (M := M) (M_post := M_post) (l := l) hgap (by omega) (by omega) u_M
            have hdisjB := pCard_disj2 B (aliveFrom p r M M_post l u_M)
            have hnot_le : pCard (fun a => B a ∧ ¬ aliveFrom p r M M_post l u_M a) +
                pCard (aliveFrom p r M M_post l u_M) ≤ 2 ^ 50 := by
              have h2' := pCard_disj2 (fun _ : PathID => True) (aliveFrom p r M M_post l u_M)
              have hT : pCard (fun _ : PathID => True) = 2 ^ 50 := pCard_univ fun _ => trivial
              have hm1 : pCard (fun a => True ∧ aliveFrom p r M M_post l u_M a) = pCard (aliveFrom p r M M_post l u_M) :=
                pCard_ext fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩
              have hm2 : pCard (fun a => B a ∧ ¬ aliveFrom p r M M_post l u_M a) ≤
                  pCard (fun a => True ∧ ¬ aliveFrom p r M M_post l u_M a) :=
                pCard_mono (P := fun a => B a ∧ ¬ aliveFrom p r M M_post l u_M a)
                  (Q := fun a => True ∧ ¬ aliveFrom p r M M_post l u_M a) fun _ h => ⟨trivial, h.2⟩
              omega
            have hhalf_q : ((1 : ℚ) / 2) * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard B : ℚ) := by
              have h49 : ((2 ^ 50 : ℕ) : ℚ) = 2 * ((2 ^ 49 : ℕ) : ℚ) := by norm_num
              have h49q : ((2 ^ 49 : ℕ) : ℚ) ≤ (pCard B : ℚ) := by exact_mod_cast hBhalf
              calc ((1 : ℚ) / 2) * ((2 ^ 50 : ℕ) : ℚ) = ((2 ^ 49 : ℕ) : ℚ) := by rw [h49]; ring
                _ ≤ (pCard B : ℚ) := h49q
            have hq1 : (pCard B : ℚ) = (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a) : ℚ) +
                (pCard (fun a => B a ∧ ¬ aliveFrom p r M M_post l u_M a) : ℚ) := by exact_mod_cast hdisjB
            have hq2 : (pCard (fun a => B a ∧ ¬ aliveFrom p r M M_post l u_M a) : ℚ) +
                (pCard (aliveFrom p r M M_post l u_M) : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by exact_mod_cast hnot_le
            have hcast : ((2 ^ 50 : ℕ) : ℚ) = (2 : ℚ) ^ 50 := by push_cast; rfl
            rw [hcast] at hal_ge hhalf_q hq2 ⊢
            linarith
          have hnum_le : (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a ∧
              atTargetPath p r M (l - M) u_M y a) : ℚ) ≤ (1 / 2048 : ℚ) * ((2 ^ 50 : ℕ) : ℚ) := by
            have hm : (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a ∧
                atTargetPath p r M (l - M) u_M y a) : ℚ) ≤ (pCard (atTargetPath p r M (l - M) u_M y) : ℚ) := by
              exact_mod_cast pCard_mono (P := fun a => B a ∧ aliveFrom p r M M_post l u_M a ∧
                atTargetPath p r M (l - M) u_M y a) (Q := atTargetPath p r M (l - M) u_M y) fun _ h => h.2.2
            have hc : cost false (l - M) ≤ 1 / 2048 := by
              unfold cost hitCap; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [if_neg (by omega)]; exact tail_cost_le_inv2048 (by omega)
            exact hm.trans ((pCard_atTargetPath_le_cost_tail p r (by omega) (by omega) (wide := false) u_M y).trans
              (mul_le_mul_of_nonneg_right hc (by positivity)))
          have huncond : (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a ∧
              atTargetPath p r M (l - M) u_M y a) : ℚ) ≤
              (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a) : ℚ) * hMAX := by
            have h250_nn : (0 : ℚ) ≤ ((2 ^ 50 : ℕ) : ℚ) := by positivity
            unfold hMAX; nlinarith
          refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (Nat.two_pow_pos 50))
          rw [h2q]
          calc (pCard E : ℚ) * (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a ∧
                  atTargetPath p r M (l - M) u_M y a) : ℚ)
              ≤ (pCard E : ℚ) * ((pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a) : ℚ) * hMAX) :=
                mul_le_mul_of_nonneg_left huncond (Nat.cast_nonneg _)
            _ = ((pCard E : ℚ) * (pCard (fun a => B a ∧ aliveFrom p r M M_post l u_M a) : ℚ)) * hMAX := by ring
            _ = ((pCard A : ℚ) * ((2 ^ 50 : ℕ) : ℚ)) * hMAX := by rw [← h1q]
            _ = (pCard A : ℚ) * hMAX * ((2 ^ 50 : ℕ) : ℚ) := by ring
        let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
          chainEval r' (nextU (uOf l)) (nextStepState (uOf l) st')
            (fun rest stF => H (Fin.cons (mc, mw) rest) (isOn stF))
        have hF_mono : ∀ s1 s2 mc1 mc2 mw1 mw2, StepLe s1 s2 →
            (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) → F s1 mc1 mw1 ≤ F s2 mc2 mw2 := by
          intro s1 s2 mc1 mc2 mw1 mw2 hs hmc hmw
          exact (chainEval_mono_fun r' _ _ fun rest stF =>
              hH.2 _ _ _ _ (traceLe_cons ⟨hmc, hmw⟩ (traceLe_refl rest)) id).trans
            (chainEval_mono r' _ _ (nextStepState_mono (uOf l) hs) fun t1 t2 st1 st2 ht hst =>
              hH.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) (isOn_mono hst))
        have hApJ_le : pSum ApJ (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) ≤
            (pCard ApJ : ℚ) * ((1 / 2 : ℚ) * F (.ofR .ON_P) false false + (1 / 2 : ℚ) * F (.ofR .MAX) false false) := by
          refine (single_layer_dom_pJoin p r hl ApJ
            (fun a b hab => and_congr (hA_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
            (fun _ h => h.2) H hH).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          have h1 := hF_mono _ _ false false false false rstateLe_on0_onP id id
          have h2 := hF_mono _ _ false false false false (stepLe_bktOf_max (uOf l)) id id
          linarith
        have hAoth_le : pSum Aoth (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) ≤
            (pCard Aoth : ℚ) * ((1 / 2 : ℚ) * F (.ofR .MAX) true false + (1 / 2 : ℚ) * F (.ofR .MAX) false true) := by
          refine (single_layer_dom_other p r hl Aoth
            (fun a b hab => and_congr (hA_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
            (fun _ h => h.2) H hH).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          have h1 := hF_mono _ _ true true false false (stepLe_bktOf_max (uOf l)) id id
          have h2 := hF_mono _ _ false false true true stepLe_c40_max id id
          linarith
        have hAmiss_le : pSum Amiss (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) ≤
            (pCard Amiss : ℚ) * F (.ofR .MAX) false false := by
          have hstep : ∀ a, Amiss a → stepMask p r a l = (false, false) := by
            intro a ha
            have ⟨⟨hEn, hal0⟩, hnot⟩ := (hmiss_iff a).mp ha
            have hne0 := aliveFrom_ne_zero_loc p r (by omega) (by omega) u_M (hEdel a hEn.1) hal0
            have hidx_ne : (pathOf p a).index l ≠ r.index l := mt (delta_zero _ _ _).mpr hne0
            have hm1 : delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ) := by
              intro h; apply hnot; cases hb : r.branch l <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
            have hp1 : delta (pathOf p a) r l ≠ (1 : ℤ) % (RING_M : ℤ) := by
              intro h; apply hnot; cases hb : r.branch l <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
            have hm := off_step_miss (pathOf p a) r l hidx_ne hm1 hp1
            simp [stepMask, hm.2.1, hm.2.2]
          rw [pSum_congr (fun a ha => by rw [remTrace_succ, hstep a ha])]
          have hih := ih (l + 1) (by omega) (by omega) (fun rest b => H (Fin.cons (false, false) rest) b)
            (monoG_cons hH false false)
          have hns : nextStepState (uOf l) (.ofR .MAX) = .ofR .MAX := by unfold nextStepState; split <;> rfl
          simpa only [F, nextU_uOf, hns] using hih
        have hpJ_bd := hcond_hit (GateA.PrimeRing.pJoin (bits r l))
        have hoth_bd := hcond_hit (GateA.PrimeRing.pJoin (bit (!r.branch l)))
        have hcard_q : (pCard Amiss : ℚ) = (pCard A : ℚ) - (pCard ApJ : ℚ) - (pCard Aoth : ℚ) := by
          have h : (pCard A : ℚ) = (pCard ApJ : ℚ) + (pCard Aoth : ℚ) + (pCard Amiss : ℚ) := by exact_mod_cast hA_card
          linarith
        have hF1 := hF_mono _ _ false false false false rstateLe_max_onP id id
        have hF2 := hF_mono (.ofR .MAX) (.ofR .MAX) false true false false (stepLe_refl _) (fun h => Bool.noConfusion h) id
        have hF3 := hF_mono (.ofR .MAX) (.ofR .MAX) false false false true (stepLe_refl _) id (fun h => Bool.noConfusion h)
        have hce : chainEval (r' + 1) (uOf l) (.ofR .MAX) (fun tr stF => H tr (isOn stF)) =
            (hMAX / 2) * F (.ofR .ON_P) false false + (hMAX / 2) * F (.ofR .MAX) false false +
            (hMAX / 2) * F (.ofR .MAX) true false + (hMAX / 2) * F (.ofR .MAX) false true +
            (1 - 2 * hMAX) * F (.ofR .MAX) false false := by
          simp only [chainEval, stepEval, collapseEval, F]
        rw [hA_sum, hce]
        have hsum_le :
            pSum ApJ (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) +
            pSum Aoth (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) +
            pSum Amiss (fun a => H (remTrace p r a l (r' + 1)) (termOn p r a)) ≤
            (pCard ApJ : ℚ) * ((1 / 2 : ℚ) * F (.ofR .ON_P) false false + (1 / 2 : ℚ) * F (.ofR .MAX) false false) +
            (pCard Aoth : ℚ) * ((1 / 2 : ℚ) * F (.ofR .MAX) true false + (1 / 2 : ℚ) * F (.ofR .MAX) false true) +
            (pCard Amiss : ℚ) * F (.ofR .MAX) false false := by linarith
        refine hsum_le.trans ?_
        rw [hcard_q]
        nlinarith
    -- Now dispatch `rem = 0` vs `rem + 1`!
    cases rem with
    | zero =>
      have hM49 : M_post = 49 := by omega
      have hdisj_c := pCard_disj2 En (fun a => delta (pathOf p a) r 49 = 0)
      have hdisj_s := pSum_disj2 En (fun a => delta (pathOf p a) r 49 = 0)
        (fun a => G (remTrace p r a M_post 0) (termOn p r a))
      have hhit0 : (pCard (fun a => En a ∧ delta (pathOf p a) r 49 = 0) : ℚ) ≤ p_hit * (pCard En : ℚ) := by
        simpa only [hM49, Int.zero_emod] using hEB_hit 0
      have hs1 : pSum (fun a => En a ∧ delta (pathOf p a) r 49 = 0)
          (fun a => G (remTrace p r a M_post 0) (termOn p r a)) ≤
          (pCard (fun a => En a ∧ delta (pathOf p a) r 49 = 0) : ℚ) * G Fin.elim0 true := by
        refine pSum_le_const fun a _ => ?_
        rw [remTrace_zero]; exact hG.2 _ _ _ _ (traceLe_refl _) fun _ => rfl
      have hs2 : pSum (fun a => En a ∧ ¬ delta (pathOf p a) r 49 = 0)
          (fun a => G (remTrace p r a M_post 0) (termOn p r a)) =
          (pCard (fun a => En a ∧ ¬ delta (pathOf p a) r 49 = 0) : ℚ) * G Fin.elim0 false := by
        refine (pSum_congr (g := fun _ => G Fin.elim0 false) fun a ha => ?_).trans (pSum_const _ _)
        have hne49 : (pathOf p a).index 49 ≠ r.index 49 := mt (delta_zero _ _ _).mpr ha.2
        rw [remTrace_zero]; simp [termOn, hne49]
      have hmono : G Fin.elim0 false ≤ G Fin.elim0 true :=
        hG.2 _ _ _ _ (traceLe_refl _) (fun h => Bool.noConfusion h)
      have hcard_q : (pCard En : ℚ) = (pCard (fun a => En a ∧ delta (pathOf p a) r 49 = 0) : ℚ) +
          (pCard (fun a => En a ∧ ¬ delta (pathOf p a) r 49 = 0) : ℚ) := by exact_mod_cast hdisj_c
      have hceP : chainEval 0 (uOf M_post) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) = G Fin.elim0 true := rfl
      have hceM : chainEval 0 (uOf M_post) (.ofR .MAX) (fun tr stF => G tr (isOn stF)) = G Fin.elim0 false := rfl
      change pSum En (fun a => G (remTrace p r a M_post 0) (termOn p r a)) ≤
        (pCard En : ℚ) * ((3 * p_hit) * _ + (1 - 3 * p_hit) * _)
      rw [hdisj_s, hceP, hceM]
      have hEn_nn : (0 : ℚ) ≤ (pCard En : ℚ) := Nat.cast_nonneg _
      have h3hit : (pCard (fun a => En a ∧ delta (pathOf p a) r 49 = 0) : ℚ) ≤ 3 * p_hit * (pCard En : ℚ) := by
        nlinarith
      have hsum_le :
          pSum (fun a => En a ∧ delta (pathOf p a) r 49 = 0) (fun a => G (remTrace p r a M_post 0) (termOn p r a)) +
          pSum (fun a => En a ∧ ¬ delta (pathOf p a) r 49 = 0) (fun a => G (remTrace p r a M_post 0) (termOn p r a)) ≤
          (pCard (fun a => En a ∧ delta (pathOf p a) r 49 = 0) : ℚ) * G Fin.elim0 true +
          (pCard (fun a => En a ∧ ¬ delta (pathOf p a) r 49 = 0) : ℚ) * G Fin.elim0 false := by linarith
      refine hsum_le.trans ?_
      have hsub : (pCard (fun a => En a ∧ ¬ delta (pathOf p a) r 49 = 0) : ℚ) =
          (pCard En : ℚ) - (pCard (fun a => En a ∧ delta (pathOf p a) r 49 = 0) : ℚ) := by linarith
      rw [hsub]
      nlinarith
    | succ rem =>
      let E0 : PathID → Prop := fun a => En a ∧ delta (pathOf p a) r M_post = 0
      let EpJ : PathID → Prop := fun a => En a ∧ delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)
      let Eoth : PathID → Prop := fun a => En a ∧ delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bit (!r.branch M_post)) % (RING_M : ℤ)
      let Emiss : PathID → Prop := fun a => En a ∧ aliveFrom p r M M_post (M_post + 1) u_M a
      have hdisj01 : ∀ a, ¬ (E0 a ∧ EpJ a) := fun a ⟨h1, h2⟩ => by
        have heq := h1.2.symm.trans h2.2
        cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
      have hdisj02 : ∀ a, ¬ (E0 a ∧ Eoth a) := fun a ⟨h1, h2⟩ => by
        have heq := h1.2.symm.trans h2.2
        cases hb : r.branch M_post <;> simp [bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
      have hdisj12 : ∀ a, ¬ (EpJ a ∧ Eoth a) := fun a ⟨h1, h2⟩ => by
        have heq := h1.2.symm.trans h2.2
        cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, RING_M] at heq
      have hmiss_iff : ∀ a, Emiss a ↔ En a ∧
          ¬ (delta (pathOf p a) r M_post = 0 ∨
             delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ) ∨
             delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bit (!r.branch M_post)) % (RING_M : ℤ)) := by
        intro a; constructor
        · rintro ⟨hEn, hz, hno⟩
          have hadv : advance M (M_post - M) u_M (pathOf p a) r = delta (pathOf p a) r M_post := by
            rw [← advance_mod, ← hEdel a hEn.1, advance_eq, Nat.add_sub_cancel' (by omega)]
          rw [hadv] at hz
          have hno' := hno M_post le_rfl (Nat.lt_succ_self M_post)
          simp only [atTargetPath, hadv] at hno'
          refine ⟨hEn, fun hor => ?_⟩
          rcases hor with h0 | h1 | h2
          · exact hz h0
          · cases hb : r.branch M_post <;> simp only [bits, bit, hb, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at h1
            · exact hno' (Or.inl h1)
            · exact hno' (Or.inr h1)
          · cases hb : r.branch M_post <;> simp only [bit, hb, Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at h2
            · exact hno' (Or.inr h2)
            · exact hno' (Or.inl h2)
        · rintro ⟨hEn, hnot⟩
          have hadv : advance M (M_post - M) u_M (pathOf p a) r = delta (pathOf p a) r M_post := by
            rw [← advance_mod, ← hEdel a hEn.1, advance_eq, Nat.add_sub_cancel' (by omega)]
          refine ⟨hEn, ?_, fun k hk1 hk2 => ?_⟩
          · rw [hadv]; exact fun h0 => hnot (Or.inl h0)
          · have hkeq : k = M_post := by omega
            subst k
            simp only [atTargetPath, hadv]; intro hhit; apply hnot; right
            cases hb : r.branch M_post <;> simp only [bits, bit, hb, Bool.not_false, Bool.not_true,
              Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin]
            · exact hhit
            · exact hhit.symm
      let hit3 : PathID → Prop := fun a =>
        delta (pathOf p a) r M_post = 0 ∨
        delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ) ∨
        delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bit (!r.branch M_post)) % (RING_M : ℤ)
      have hE_card : pCard En = pCard E0 + pCard EpJ + pCard Eoth + pCard Emiss := by
        have h1 := pCard_disj2 En hit3
        have h2 := pCard_disj2 (fun a => En a ∧ hit3 a) (fun a => delta (pathOf p a) r M_post = 0)
        have h3 := pCard_disj2 (fun a => (En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0)
          (fun a => delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ))
        have he0 : pCard (fun a => (En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post = 0) = pCard E0 :=
          pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
        have he1 : pCard (fun a => ((En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
            delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)) = pCard EpJ :=
          pCard_ext fun a => ⟨fun h => ⟨h.1.1.1, h.2⟩,
            fun h => ⟨⟨⟨h.1, Or.inr (Or.inl h.2)⟩, fun h0 => hdisj01 a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
        have he2 : pCard (fun a => ((En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
            delta (pathOf p a) r M_post ≠ GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)) = pCard Eoth :=
          pCard_ext fun a => ⟨fun h => ⟨h.1.1.1, (h.1.1.2.resolve_left h.1.2).resolve_left h.2⟩,
            fun h => ⟨⟨⟨h.1, Or.inr (Or.inr h.2)⟩, fun h0 => hdisj02 a ⟨⟨h.1, h0⟩, h⟩⟩,
              fun h1 => hdisj12 a ⟨⟨h.1, h1⟩, h⟩⟩⟩
        have hmiss_eq : pCard (fun a => En a ∧ ¬ hit3 a) = pCard Emiss :=
          pCard_ext fun a => (hmiss_iff a).symm
        rw [h1, h2, h3, he0, he1, he2, hmiss_eq]; omega
      have hE_sum :
          pSum En (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) =
          pSum E0 (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
          pSum EpJ (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
          pSum Eoth (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
          pSum Emiss (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) := by
        let fG : PathID → ℚ := fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)
        have h1 := pSum_disj2 En hit3 fG
        have h2 := pSum_disj2 (fun a => En a ∧ hit3 a) (fun a => delta (pathOf p a) r M_post = 0) fG
        have h3 := pSum_disj2 (fun a => (En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0)
          (fun a => delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)) fG
        have he0 : pSum (fun a => (En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post = 0) fG = pSum E0 fG :=
          pSum_ext fG fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
        have he1 : pSum (fun a => ((En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
            delta (pathOf p a) r M_post = GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)) fG = pSum EpJ fG :=
          pSum_ext fG fun a => ⟨fun h => ⟨h.1.1.1, h.2⟩,
            fun h => ⟨⟨⟨h.1, Or.inr (Or.inl h.2)⟩, fun h0 => hdisj01 a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
        have he2 : pSum (fun a => ((En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) ∧
            delta (pathOf p a) r M_post ≠ GateA.PrimeRing.pJoin (bits r M_post) % (RING_M : ℤ)) fG = pSum Eoth fG :=
          pSum_ext fG fun a => ⟨fun h => ⟨h.1.1.1, (h.1.1.2.resolve_left h.1.2).resolve_left h.2⟩,
            fun h => ⟨⟨⟨h.1, Or.inr (Or.inr h.2)⟩, fun h0 => hdisj02 a ⟨⟨h.1, h0⟩, h⟩⟩,
              fun h1 => hdisj12 a ⟨⟨h.1, h1⟩, h⟩⟩⟩
        have hmiss_eq : pSum (fun a => En a ∧ ¬ hit3 a) fG = pSum Emiss fG :=
          pSum_ext fG fun a => (hmiss_iff a).symm
        exact h1.trans (by
          rw [h2, show pSum (fun a => (En a ∧ hit3 a) ∧ ¬ delta (pathOf p a) r M_post = 0) fG =
              pSum (fun a => (En a ∧ hit3 a) ∧ delta (pathOf p a) r M_post ≠ 0) fG from rfl,
            h3, he0, he1, he2, hmiss_eq]; ring)
      have hEn_pre : ∀ a b, (splitPath (M_post + 1) (by omega) a).1 = (splitPath (M_post + 1) (by omega) b).1 →
          (En a ↔ En b) := by
        intro a b hab
        have habM : (splitPath (M + 1) hL a).1 = (splitPath (M + 1) hL b).1 := by
          apply Fin.ext
          have hv : a.val % 2 ^ (M_post + 1) = b.val % 2 ^ (M_post + 1) := congrArg Fin.val hab
          have hdiv : 2 ^ (M + 1) ∣ 2 ^ (M_post + 1) := Nat.pow_dvd_pow 2 (by omega)
          calc a.val % 2 ^ (M + 1) = (a.val % 2 ^ (M_post + 1)) % 2 ^ (M + 1) := (Nat.mod_mod_of_dvd a.val hdiv).symm
            _ = (b.val % 2 ^ (M_post + 1)) % 2 ^ (M + 1) := by rw [hv]
            _ = b.val % 2 ^ (M + 1) := Nat.mod_mod_of_dvd b.val hdiv
        exact and_congr (hEpre a b habM) (hBpre M_post le_rfl (by omega) a b hab)
      let onPVal : ℚ := chainEval (rem + 1) (uOf M_post) (.ofR .ON_P) (fun tr stF => G tr (isOn stF))
      let maxVal : ℚ := chainEval (rem + 1) (uOf M_post) (.ofR .MAX) (fun tr stF => G tr (isOn stF))
      have hmax_le_onP : maxVal ≤ onPVal :=
        chainEval_mono (rem + 1) (uOf M_post) _ rstateLe_max_onP
          fun t1 t2 st1 st2 ht hst => hG.2 t1 t2 _ _ ht (isOn_mono hst)
      have hE0_le : pSum E0 (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤ (pCard E0 : ℚ) * onPVal := by
        refine (single_layer_dom_on_pSum p r hrem E0
          (fun a b hab => and_congr (hEn_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (M_post + 1) (by omega) hab (Nat.lt_succ_self M_post)]))
          (fun _ h => h.2) G hG).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact chainEval_mono (rem + 1) (uOf M_post) _ rstateLe_on0_onP
          fun t1 t2 st1 st2 ht hst => hG.2 t1 t2 _ _ ht (isOn_mono hst)
      have hEpJ_le : pSum EpJ (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤ (pCard EpJ : ℚ) * onPVal :=
        single_layer_dom_pJoin_le_onP p r hrem EpJ
          (fun a b hab => and_congr (hEn_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (M_post + 1) (by omega) hab (Nat.lt_succ_self M_post)]))
          (fun _ h => h.2) G hG
      have hEoth_le : pSum Eoth (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤ (pCard Eoth : ℚ) * onPVal :=
        single_layer_dom_other_le_onP p r hrem Eoth
          (fun a b hab => and_congr (hEn_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (M_post + 1) (by omega) hab (Nat.lt_succ_self M_post)]))
          (fun _ h => h.2) G hG
      have hEmiss_le : pSum Emiss (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤ (pCard Emiss : ℚ) * maxVal := by
        have hstep : ∀ a, Emiss a → stepMask p r a M_post = (false, false) := by
          intro a ha
          have ⟨_, hnot⟩ := (hmiss_iff a).mp ha
          have hidx_ne : (pathOf p a).index M_post ≠ r.index M_post := mt (delta_zero _ _ _).mpr (fun h0 => hnot (Or.inl h0))
          have hm1 : delta (pathOf p a) r M_post ≠ (-1 : ℤ) % (RING_M : ℤ) := by
            intro h; apply hnot; right; cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
          have hp1 : delta (pathOf p a) r M_post ≠ (1 : ℤ) % (RING_M : ℤ) := by
            intro h; apply hnot; right; cases hb : r.branch M_post <;> simp [bits, bit, hb, GateA.PrimeRing.pJoin, h]
          have hm := off_step_miss (pathOf p a) r M_post hidx_ne hm1 hp1
          simp [stepMask, hm.2.1, hm.2.2]
        rw [pSum_congr (fun a ha => by rw [remTrace_succ, hstep a ha])]
        have hih := halive_dom rem (M_post + 1) (by omega) (Nat.lt_succ_self M_post)
          (fun rest b => G (Fin.cons (false, false) rest) b) (monoG_cons hG false false)
        have hns : nextStepState (uOf M_post) (.ofR .MAX) = .ofR .MAX := by unfold nextStepState; split <;> rfl
        have hih' : pSum Emiss (fun a => G (Fin.cons (false, false) (remTrace p r a (M_post + 1) rem)) (termOn p r a)) ≤
            (pCard Emiss : ℚ) *
              chainEval rem (nextU (uOf M_post)) (nextStepState (uOf M_post) (.ofR .MAX))
                (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) := by
          simpa only [nextU_uOf, hns] using hih
        refine hih'.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
          chainEval rem (nextU (uOf M_post)) (nextStepState (uOf M_post) st')
            (fun rest stF => G (Fin.cons (mc, mw) rest) (isOn stF))
        have hF_mono : ∀ s1 s2 mc1 mc2 mw1 mw2, StepLe s1 s2 →
            (mc1 = true → mc2 = true) → (mw1 = true → mw2 = true) → F s1 mc1 mw1 ≤ F s2 mc2 mw2 := by
          intro s1 s2 mc1 mc2 mw1 mw2 hs hmc hmw
          exact (chainEval_mono_fun rem _ _ fun rest stF =>
              hG.2 _ _ _ _ (traceLe_cons ⟨hmc, hmw⟩ (traceLe_refl rest)) id).trans
            (chainEval_mono rem _ _ (nextStepState_mono (uOf M_post) hs) fun t1 t2 st1 st2 ht hst =>
              hG.2 _ _ _ _ (traceLe_cons (maskPairLe_refl _) ht) (isOn_mono hst))
        have hF1 := hF_mono _ _ false false false false rstateLe_max_onP id id
        have hF2 := hF_mono (.ofR .MAX) (.ofR .MAX) false true false false (stepLe_refl _) (fun h => Bool.noConfusion h) id
        have hF3 := hF_mono (.ofR .MAX) (.ofR .MAX) false false false true (stepLe_refl _) id (fun h => Bool.noConfusion h)
        have hmax_eq : maxVal =
            (hMAX / 2) * F (.ofR .ON_P) false false + (hMAX / 2) * F (.ofR .MAX) false false +
            (hMAX / 2) * F (.ofR .MAX) true false + (hMAX / 2) * F (.ofR .MAX) false true +
            (1 - 2 * hMAX) * F (.ofR .MAX) false false := by
          simp only [maxVal, chainEval, stepEval, collapseEval, F]
        rw [hmax_eq]; change F (.ofR .MAX) false false ≤ _; unfold hMAX at *; nlinarith
      have hc0 : (pCard E0 : ℚ) ≤ p_hit * (pCard En : ℚ) := by simpa only [Int.zero_emod] using hEB_hit 0
      have hc1 : (pCard EpJ : ℚ) ≤ p_hit * (pCard En : ℚ) := hEB_hit _
      have hc2 : (pCard Eoth : ℚ) ≤ p_hit * (pCard En : ℚ) := hEB_hit _
      have hcard_q : (pCard Emiss : ℚ) = (pCard En : ℚ) - (pCard E0 : ℚ) - (pCard EpJ : ℚ) - (pCard Eoth : ℚ) := by
        have h : (pCard En : ℚ) = (pCard E0 : ℚ) + (pCard EpJ : ℚ) + (pCard Eoth : ℚ) + (pCard Emiss : ℚ) := by
          exact_mod_cast hE_card
        linarith
      rw [hE_sum]
      change _ ≤ (pCard En : ℚ) * ((3 * p_hit) * onPVal + (1 - 3 * p_hit) * maxVal)
      have h3sum : (pCard E0 : ℚ) + (pCard EpJ : ℚ) + (pCard Eoth : ℚ) ≤ 3 * p_hit * (pCard En : ℚ) := by linarith
      have hsum_le :
          pSum E0 (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
          pSum EpJ (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
          pSum Eoth (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) +
          pSum Emiss (fun a => G (remTrace p r a M_post (rem + 1)) (termOn p r a)) ≤
          ((pCard E0 : ℚ) + (pCard EpJ : ℚ) + (pCard Eoth : ℚ)) * onPVal + (pCard Emiss : ℚ) * maxVal := by linarith
      refine hsum_le.trans ?_
      rw [hcard_q]
      nlinarith

/-- **Tight Mixture Post-Gap Domination for `noHitBefore 10` (`single_layer_dom_noHit10_mix`)**:
Conditioned on `E ∧ noHitBefore p r M 10 u_M` (`M + 10 ≤ 49`), the suffix from `M + 10`
is dominated by `(3 / 512) * .ON_P + (509 / 512) * .MAX` with EXACT weight `pCard (E ∧ noHit10)`! -/
theorem single_layer_dom_noHit10_mix (p : Pos) (r : Route) {M rem : ℕ}
    (hrem : (M + 10) + rem = 49) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum (fun a => E a ∧ noHitBefore p r M 10 u_M a)
      (fun a => G (remTrace p r a (M + 10) rem) (termOn p r a)) ≤
    (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) *
      ((3 / 512 : ℚ) * chainEval rem (uOf (M + 10)) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) +
       (509 / 512 : ℚ) * chainEval rem (uOf (M + 10)) (.ofR .MAX) (fun tr stF => G tr (isOn stF))) := by
  have hL : M + 1 ≤ 50 := by omega
  have hBcard := pCard_noHit10_zero_or_ge_half p r (M := M) (by omega) u_M
  have h := single_layer_dom_postGap_mix_gen p r (M := M) (M_post := M + 10) le_rfl hrem u_M
    E (noHitBefore p r M 10 u_M) (1 / 512) (by norm_num) hEpre hEdel
    (fun _ _ hab => noHitBefore_depends_suffix p r hL u_M hab)
    (fun l hl hl50 a b hab => forall_congr' fun i => forall_congr' fun hi => not_congr <| by
      have hw : window (M + 1) i (pathOf p a) = window (M + 1) i (pathOf p b) := by
        funext j; exact pathBit_depends_prefix p (l + 1) hl50 hab (by have := j.isLt; omega)
      simp only [atTargetPath, advance, hw])
    hBcard
    (fun y => by
      rcases hBcard with h0 | hhalf
      · have hz : pCard (fun a => (E a ∧ noHitBefore p r M 10 u_M a) ∧
            delta (pathOf p a) r (M + 10) = y % (RING_M : ℤ)) = 0 :=
          Nat.eq_zero_of_le_zero ((pCard_mono (P := fun a => (E a ∧ noHitBefore p r M 10 u_M a) ∧
            delta (pathOf p a) r (M + 10) = y % (RING_M : ℤ)) (Q := noHitBefore p r M 10 u_M)
            fun _ h => h.1.2).trans h0.le)
        rw [hz, Nat.cast_zero]; positivity
      · have hleE : (pCard (fun a => (E a ∧ noHitBefore p r M 10 u_M a) ∧
            delta (pathOf p a) r (M + 10) = y % (RING_M : ℤ)) : ℚ) ≤
            (pCard (fun a => E a ∧ delta (pathOf p a) r (M + 10) = y % (RING_M : ℤ)) : ℚ) := by
          exact_mod_cast pCard_mono (P := fun a => (E a ∧ noHitBefore p r M 10 u_M a) ∧
            delta (pathOf p a) r (M + 10) = y % (RING_M : ℤ))
            (Q := fun a => E a ∧ delta (pathOf p a) r (M + 10) = y % (RING_M : ℤ)) fun _ h => ⟨h.1.1, h.2⟩
        have hbdE := pCard_E_and_atTarget_le_inv1024 p r (M := M) (M_post := M + 10) le_rfl (by omega) u_M y E hEpre hEdel
        have hmul := pCard_splitPath_mul (M + 1) hL E (noHitBefore p r M 10 u_M) hEpre
          (fun _ _ hab => noHitBefore_depends_suffix p r hL u_M hab)
        have hmul_q : (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
            (pCard E : ℚ) * (pCard (noHitBefore p r M 10 u_M) : ℚ) := by exact_mod_cast hmul
        have hhalf_q : ((1 : ℚ) / 2) * ((2 ^ 50 : ℕ) : ℚ) ≤ (pCard (noHitBefore p r M 10 u_M) : ℚ) := by
          have h49 : ((2 ^ 50 : ℕ) : ℚ) = 2 * ((2 ^ 49 : ℕ) : ℚ) := by norm_num
          have h49q : ((2 ^ 49 : ℕ) : ℚ) ≤ (pCard (noHitBefore p r M 10 u_M) : ℚ) := by exact_mod_cast hhalf
          calc ((1 : ℚ) / 2) * ((2 ^ 50 : ℕ) : ℚ) = ((2 ^ 49 : ℕ) : ℚ) := by rw [h49]; ring
            _ ≤ (pCard (noHitBefore p r M 10 u_M) : ℚ) := h49q
        have hEn_ge : ((1 : ℚ) / 2) * (pCard E : ℚ) ≤ (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) := by
          refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (Nat.two_pow_pos 50))
          rw [hmul_q]
          calc ((1 : ℚ) / 2) * (pCard E : ℚ) * ((2 ^ 50 : ℕ) : ℚ)
              = (pCard E : ℚ) * (((1 : ℚ) / 2) * ((2 ^ 50 : ℕ) : ℚ)) := by ring
            _ ≤ (pCard E : ℚ) * (pCard (noHitBefore p r M 10 u_M) : ℚ) :=
                mul_le_mul_of_nonneg_left hhalf_q (Nat.cast_nonneg _)
        exact hleE.trans (hbdE.trans (by linarith)))
    G hG
  simpa only [show (3 : ℚ) * (1 / 512) = 3 / 512 by norm_num,
    show (1 : ℚ) - 3 / 512 = 509 / 512 by norm_num] using h

/-- **Tight Mixture Post-Gap Domination (`single_layer_dom_after10_mix`)**:
For ANY `M + 10 ≤ M_post ≤ 49`, ANY `(M + 1)`-bit prefix event `E` with fixed layer-`M` residue `u_M`,
the suffix from `M_post` is dominated by `(3 / 1024) * .ON_P + (1021 / 1024) * .MAX`! -/
theorem single_layer_dom_after10_mix (p : Pos) (r : Route) {M M_post rem : ℕ}
    (hgap : M + 10 ≤ M_post) (hrem : M_post + rem = 49) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a M_post rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        ((3 / 1024 : ℚ) * chainEval rem (uOf M_post) (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) +
         (1021 / 1024 : ℚ) * chainEval rem (uOf M_post) (.ofR .MAX) (fun tr stF => G tr (isOn stF))) := by
  have hT : pCard (fun _ : PathID => True) = 2 ^ 50 := pCard_univ fun _ => trivial
  have h := single_layer_dom_postGap_mix_gen p r hgap hrem u_M E (fun _ => True) (1 / 1024) (by norm_num)
    hEpre hEdel (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl)
    (Or.inr (by rw [hT]; decide))
    (fun y => by
      have he1 : pCard (fun a => (E a ∧ True) ∧ delta (pathOf p a) r M_post = y % (RING_M : ℤ)) =
          pCard (fun a => E a ∧ delta (pathOf p a) r M_post = y % (RING_M : ℤ)) :=
        pCard_ext fun _ => by simp
      have he2 : pCard (fun a => E a ∧ True) = pCard E := pCard_ext fun _ => by simp
      rw [he1, he2]
      exact pCard_E_and_atTarget_le_inv1024 p r hgap (by omega) u_M y E hEpre hEdel)
    G hG
  have heS : pSum (fun a => E a ∧ True) (fun a => G (remTrace p r a M_post rem) (termOn p r a)) =
      pSum E (fun a => G (remTrace p r a M_post rem) (termOn p r a)) := pSum_ext _ fun _ => by simp
  have heC : pCard (fun a => E a ∧ True) = pCard E := pCard_ext fun _ => by simp
  rw [heS, heC] at h
  simpa only [show (3 : ℚ) * (1 / 1024) = 3 / 1024 by norm_num,
    show (1 : ℚ) - 3 / 1024 = 1021 / 1024 by norm_num] using h

/-! #### 1d. Zero-Gap First-Hit-Block Domination (`single_layer_dom_firstHit_onP`) -/

/-- Prepend `k` `(false, false)` steps before a trace of length `rem - k`. -/
def padFalseTrace (k rem : ℕ) (hk : k ≤ rem) (tr : Fin (rem - k) → Bool × Bool) :
    Fin rem → Bool × Bool :=
  fun i => if h : i.val < k then (false, false) else tr ⟨i.val - k, by omega⟩

private theorem padFalseTrace_mono (k rem : ℕ) (hk : k ≤ rem)
    {t1 t2 : Fin (rem - k) → Bool × Bool} (ht : traceLe t1 t2) :
    traceLe (padFalseTrace k rem hk t1) (padFalseTrace k rem hk t2) := by
  intro i; unfold padFalseTrace; split_ifs with h
  · exact maskPairLe_refl _
  · exact ht ⟨i.val - k, by omega⟩

private theorem remTrace_eq_padFalse (p : Pos) (r : Route) (a : PathID) (M k rem : ℕ)
    (hk : k ≤ rem) (hz : ∀ i < k, stepMask p r a (M + i) = (false, false)) :
    remTrace p r a M rem = padFalseTrace k rem hk (remTrace p r a (M + k) (rem - k)) := by
  funext i; unfold padFalseTrace remTrace; split_ifs with h
  · exact hz i.val h
  · congr 1; dsimp only; omega

/-- Evaluate a `rem`-step trace functional `G` with `j` leading `(false, false)` steps followed
by `.ofR .ON_P` starting at layer `M + j` (or `G (const (false,false)) false` if `rem < j`). -/
def padZeroChainEval (M rem j : ℕ) (G : (Fin rem → Bool × Bool) → Bool → ℚ) : ℚ :=
  if h : j ≤ rem then
    chainEval (rem - j) (uOf (M + j)) (.ofR .ON_P)
      (fun tr stF => G (padFalseTrace j rem h tr) (isOn stF))
  else
    G (fun _ => (false, false)) false

/-- The 11 pairwise-disjoint first-hit events starting from `(M, u_M)`:
- `j < 10`: first hit in `{0, ±1}` within `M .. min(M+9, 49)` occurs at `M + j.val`.
- `j = 10`: no hit in `{0, ±1}` at any `M + i` with `i < 10` and `M + i ≤ 49`. -/
def firstHitEvent (p : Pos) (r : Route) (M : ℕ) (u_M : ℤ) (E : PathID → Prop)
    (j : Fin 11) (a : PathID) : Prop :=
  if j.val < 10 then
    E a ∧ M + j.val ≤ 49 ∧ noHitBefore p r M j.val u_M a ∧
    (atTargetPath p r M j.val u_M 0 a ∨
     atTargetPath p r M j.val u_M (-1) a ∨
     atTargetPath p r M j.val u_M 1 a)
  else
    E a ∧ noHitBefore p r M (min 10 (50 - M)) u_M a

theorem firstHitEvent_disjoint (p : Pos) (r : Route) (M : ℕ) (u_M : ℤ) (E : PathID → Prop)
    {j₁ j₂ : Fin 11} (hne : j₁ ≠ j₂) (a : PathID) :
    ¬ (firstHitEvent p r M u_M E j₁ a ∧ firstHitEvent p r M u_M E j₂ a) := by
  rintro ⟨h1, h2⟩
  unfold firstHitEvent at h1 h2
  split_ifs at h1 h2 with hj1 hj2 hj2'
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact h2.2.2.1 j₁.val hlt h1.2.2.2
    · exact h1.2.2.1 j₂.val hgt h2.2.2.2
  · exact h2.2 j₁.val (lt_min hj1 (by omega)) h1.2.2.2
  · exact h1.2 j₂.val (lt_min hj2' (by omega)) h2.2.2.2
  · exact hne (Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega))

private theorem firstHitEvent_union_eq (p : Pos) (r : Route) (M : ℕ) (u_M : ℤ) (E : PathID → Prop) :
    pFinset E = Finset.univ.biUnion (fun j : Fin 11 => pFinset (firstHitEvent p r M u_M E j)) := by
  ext a
  simp only [mem_pFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro hEa
    by_cases hex : ∃ i, i < min 10 (50 - M) ∧
        (atTargetPath p r M i u_M 0 a ∨ atTargetPath p r M i u_M (-1) a ∨ atTargetPath p r M i u_M 1 a)
    · classical
      let i₀ := Nat.find hex
      have hi₀ := Nat.find_spec hex
      have hi₀_10 : i₀ < 10 := lt_of_lt_of_le hi₀.1 (min_le_left _ _)
      have hi₀_50 : i₀ < 50 - M := lt_of_lt_of_le hi₀.1 (min_le_right _ _)
      refine ⟨⟨i₀, by omega⟩, ?_⟩
      unfold firstHitEvent; rw [if_pos hi₀_10]
      exact ⟨hEa, by dsimp only; omega, fun k hk hhit => Nat.find_min hex hk ⟨lt_trans hk hi₀.1, hhit⟩, hi₀.2⟩
    · refine ⟨⟨10, by decide⟩, ?_⟩
      unfold firstHitEvent; rw [if_neg (by decide)]
      exact ⟨hEa, fun i hi hhit => hex ⟨i, hi, hhit⟩⟩
  · rintro ⟨j, hj⟩; unfold firstHitEvent at hj; split_ifs at hj <;> exact hj.1

theorem firstHitEvent_card_sum (p : Pos) (r : Route) (M : ℕ) (u_M : ℤ) (E : PathID → Prop) :
    ∑ j : Fin 11, pCard (firstHitEvent p r M u_M E j) = pCard E := by
  simp only [pCard_def]
  rw [firstHitEvent_union_eq p r M u_M E, Finset.card_biUnion]
  intro j1 _ j2 _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro a h1 h2
  exact firstHitEvent_disjoint p r M u_M E hne a ⟨mem_pFinset.mp h1, mem_pFinset.mp h2⟩

/-- Helper: cast `chainEval` across an equality `n₁ = n₂` of trace lengths. -/
private theorem chainEval_cast_eq {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin 5) (st : StepState)
    (F : (Fin n₁ → Bool × Bool) → StepState → ℚ) :
    chainEval n₁ u st F = chainEval n₂ u st (fun tr stF => F (fun i => tr ⟨i.val, h ▸ i.isLt⟩) stF) := by
  subst h; rfl

/-- **Zero-Gap First-Hit-Block Domination (`single_layer_dom_firstHit_onP`)**:
For ANY `M ≤ 49` and ANY `(M + 1)`-bit prefix event `E` with fixed layer-`M` residue `u_M`,
partitions `E` into 11 pairwise-disjoint events `firstHitEvent j` (`j : Fin 11`) with NO 10-layer gap,
bounding `pSum E` by the exact convex combination of `padZeroChainEval M rem j.val G`! -/
theorem single_layer_dom_firstHit_onP (p : Pos) (r : Route) {M rem : ℕ}
    (hrem : M + rem = 49) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a M rem) (termOn p r a)) ≤
      ∑ j : Fin 11,
        (pCard (firstHitEvent p r M u_M E j) : ℚ) * padZeroChainEval M rem j.val G := by
  have hsum_part :
      pSum E (fun a => G (remTrace p r a M rem) (termOn p r a)) =
      ∑ j : Fin 11, pSum (firstHitEvent p r M u_M E j)
        (fun a => G (remTrace p r a M rem) (termOn p r a)) := by
    have : DecidablePred E := Classical.decPred E
    have : ∀ j : Fin 11, DecidablePred (firstHitEvent p r M u_M E j) := fun _ => Classical.decPred _
    have hE_eq : pSum E (fun a => G (remTrace p r a M rem) (termOn p r a)) =
        ∑ a ∈ pFinset E, G (remTrace p r a M rem) (termOn p r a) := by
      rw [pSum_eq_sum]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp [mem_pFinset]
    have hj_eq : ∀ j : Fin 11,
        pSum (firstHitEvent p r M u_M E j) (fun a => G (remTrace p r a M rem) (termOn p r a)) =
        ∑ a ∈ pFinset (firstHitEvent p r M u_M E j), G (remTrace p r a M rem) (termOn p r a) := fun j => by
      rw [pSum_eq_sum]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp [mem_pFinset]
    rw [hE_eq, firstHitEvent_union_eq p r M u_M E, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun j _ => (hj_eq j).symm
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro a h1 h2
      exact firstHitEvent_disjoint p r M u_M E hne a ⟨mem_pFinset.mp h1, mem_pFinset.mp h2⟩
  rw [hsum_part]
  refine Finset.sum_le_sum fun j _ => ?_
  have hstep_zero : ∀ {k : ℕ} (hk : M + k ≤ 50) (a : PathID),
      E a → noHitBefore p r M k u_M a →
      ∀ i < k, stepMask p r a (M + i) = (false, false) := by
    intro k hk a hEa hnh i hi
    have hadv : advance M i u_M (pathOf p a) r = delta (pathOf p a) r (M + i) := by
      rw [← advance_mod, ← hEdel a hEa, advance_eq]
    have hno := hnh i hi
    simp only [atTargetPath, hadv, Int.zero_emod] at hno
    have hidx_ne : (pathOf p a).index (M + i) ≠ r.index (M + i) :=
      mt (delta_zero _ _ _).mpr (fun h0 => hno (Or.inl h0))
    have hm := off_step_miss (pathOf p a) r (M + i) hidx_ne
      (fun h => hno (Or.inr (Or.inl h))) (fun h => hno (Or.inr (Or.inr h)))
    simp [stepMask, hm.2.1, hm.2.2]
  by_cases hj10 : j.val < 10
  · by_cases hjrem : j.val ≤ rem
    · let Ej := firstHitEvent p r M u_M E j
      let Gj : (Fin (rem - j.val) → Bool × Bool) → Bool → ℚ :=
        fun tr b => G (padFalseTrace j.val rem hjrem tr) b
      have hGj : MonoG (rem - j.val) Gj :=
        ⟨fun _ _ => hG.1 _ _, fun _ _ _ _ ht hb => hG.2 _ _ _ _ (padFalseTrace_mono j.val rem hjrem ht) hb⟩
      have hcongr : pSum Ej (fun a => G (remTrace p r a M rem) (termOn p r a)) =
          pSum Ej (fun a => Gj (remTrace p r a (M + j.val) (rem - j.val)) (termOn p r a)) := by
        refine pSum_congr fun a ha => ?_
        unfold Ej firstHitEvent at ha; rw [if_pos hj10] at ha
        dsimp only [Gj]
        rw [remTrace_eq_padFalse p r a M j.val rem hjrem (hstep_zero (by omega) a ha.1 ha.2.2.1)]
      rw [hcongr]
      unfold padZeroChainEval; rw [dif_pos hjrem]
      by_cases hlast : rem - j.val = 0
      · have hcast_ce := chainEval_cast_eq hlast (uOf (M + j.val)) (.ofR .ON_P) (fun tr stF => Gj tr (isOn stF))
        rw [hcast_ce]
        refine pSum_le_const fun a _ => ?_
        have htr : remTrace p r a (M + j.val) (rem - j.val) = fun i => Fin.elim0 ⟨i.val, hlast ▸ i.isLt⟩ := by
          funext i; exact absurd i.isLt (by omega)
        rw [htr]; exact hGj.2 _ _ _ _ (traceLe_refl _) fun _ => rfl
      · let l := M + j.val
        let k := rem - j.val - 1
        have hkeq : rem - j.val = k + 1 := by omega
        have hlk : l + (k + 1) = 49 := by omega
        let Hk : (Fin (k + 1) → Bool × Bool) → Bool → ℚ :=
          fun tr b => Gj (fun i => tr ⟨i.val, hkeq ▸ i.isLt⟩) b
        have hHk : MonoG (k + 1) Hk :=
          ⟨fun _ _ => hGj.1 _ _, fun _ _ _ _ ht hb => hGj.2 _ _ _ _ (fun i => ht _) hb⟩
        have hcongr2 : pSum Ej (fun a => Gj (remTrace p r a l (rem - j.val)) (termOn p r a)) =
            pSum Ej (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) :=
          pSum_congr fun a _ => by dsimp only [Hk]; congr 1
        rw [hcongr2, chainEval_cast_eq hkeq (uOf l) (.ofR .ON_P) (fun tr stF => Gj tr (isOn stF))]
        have hEj_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
            (Ej a ↔ Ej b) := by
          intro a b hab
          have habM : (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 := by
            apply Fin.ext
            have hv : a.val % 2 ^ (l + 1) = b.val % 2 ^ (l + 1) := congrArg Fin.val hab
            have hdiv : 2 ^ (M + 1) ∣ 2 ^ (l + 1) := Nat.pow_dvd_pow 2 (by omega)
            calc a.val % 2 ^ (M + 1) = (a.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := (Nat.mod_mod_of_dvd a.val hdiv).symm
              _ = (b.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := by rw [hv]
              _ = b.val % 2 ^ (M + 1) := Nat.mod_mod_of_dvd b.val hdiv
          unfold Ej firstHitEvent; rw [if_pos hj10, if_pos hj10]
          refine and_congr (hEpre a b habM) (and_congr Iff.rfl (and_congr ?_ ?_))
          · refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
            have hw : window (M + 1) i (pathOf p a) = window (M + 1) i (pathOf p b) := by
              funext m; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := m.isLt; omega)
            simp only [atTargetPath, advance, hw]
          · have hw : window (M + 1) j.val (pathOf p a) = window (M + 1) j.val (pathOf p b) := by
              funext m; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := m.isLt; omega)
            simp only [atTargetPath, advance, hw]
        have hEj_hit : ∀ a, Ej a →
            delta (pathOf p a) r l = 0 ∨
            delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ) ∨
            delta (pathOf p a) r l = (1 : ℤ) % (RING_M : ℤ) := by
          intro a ha
          unfold Ej firstHitEvent at ha; rw [if_pos hj10] at ha
          have hadv : advance M j.val u_M (pathOf p a) r = delta (pathOf p a) r l := by
            rw [← advance_mod, ← hEdel a ha.1, advance_eq]
          simpa only [atTargetPath, hadv, Int.zero_emod] using ha.2.2.2
        let A0 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = 0
        let Am1 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)
        let Ap1 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = (1 : ℤ) % (RING_M : ℤ)
        have hd0m : ∀ a, ¬ (A0 a ∧ Am1 a) := fun a ⟨h1, h2⟩ => by
          have := h1.2.symm.trans h2.2; simp [RING_M] at this
        have hd0p : ∀ a, ¬ (A0 a ∧ Ap1 a) := fun a ⟨h1, h2⟩ => by
          have := h1.2.symm.trans h2.2; simp [RING_M] at this
        have hdmp : ∀ a, ¬ (Am1 a ∧ Ap1 a) := fun a ⟨h1, h2⟩ => by
          have := h1.2.symm.trans h2.2; simp [RING_M] at this
        have hcard : pCard Ej = pCard A0 + pCard Am1 + pCard Ap1 := by
          have h1 := pCard_disj2 Ej (fun a => delta (pathOf p a) r l = 0)
          have h2 := pCard_disj2 (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0)
            (fun a => delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ))
          have hm : pCard (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
              delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) = pCard Am1 :=
            pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => hd0m a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
          have hp : pCard (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
              delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ)) = pCard Ap1 :=
            pCard_ext fun a => ⟨fun h => ⟨h.1.1, ((hEj_hit a h.1.1).resolve_left h.1.2).resolve_left h.2⟩,
              fun h => ⟨⟨h.1, fun h0 => hd0p a ⟨⟨h.1, h0⟩, h⟩⟩, fun hm1 => hdmp a ⟨⟨h.1, hm1⟩, h⟩⟩⟩
          change pCard Ej = pCard A0 + _ at h1
          rw [h1, h2, hm, hp]; omega
        have hsum : pSum Ej (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) =
            pSum A0 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) +
            pSum Am1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) +
            pSum Ap1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) := by
          let fHk : PathID → ℚ := fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)
          have h1 := pSum_disj2 Ej (fun a => delta (pathOf p a) r l = 0) fHk
          have h2 := pSum_disj2 (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0)
            (fun a => delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) fHk
          have hm : pSum (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
              delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) fHk = pSum Am1 fHk :=
            pSum_ext fHk fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => hd0m a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
          have hp : pSum (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
              delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ)) fHk = pSum Ap1 fHk :=
            pSum_ext fHk fun a => ⟨fun h => ⟨h.1.1, ((hEj_hit a h.1.1).resolve_left h.1.2).resolve_left h.2⟩,
              fun h => ⟨⟨h.1, fun h0 => hd0p a ⟨⟨h.1, h0⟩, h⟩⟩, fun hm1 => hdmp a ⟨⟨h.1, hm1⟩, h⟩⟩⟩
          exact h1.trans (by rw [show pSum (fun a => Ej a ∧ ¬ delta (pathOf p a) r l = 0) fHk =
              pSum (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0) fHk from rfl, h2, hm, hp]; ring)
        have h0_le : pSum A0 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) ≤
            (pCard A0 : ℚ) * chainEval (k + 1) (uOf l) (.ofR .ON_P) (fun tr stF => Hk tr (isOn stF)) := by
          refine (single_layer_dom_on_pSum p r hlk A0
            (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
            (fun _ h => h.2) Hk hHk).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          exact chainEval_mono (k + 1) (uOf l) _ rstateLe_on0_onP
            fun t1 t2 st1 st2 ht hst => hHk.2 t1 t2 _ _ ht (isOn_mono hst)
        have hm_le : pSum Am1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) ≤
            (pCard Am1 : ℚ) * chainEval (k + 1) (uOf l) (.ofR .ON_P) (fun tr stF => Hk tr (isOn stF)) :=
          single_layer_dom_target1_le_onP p r hlk (Or.inl rfl) Am1
            (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
            (fun _ h => h.2) Hk hHk
        have hp_le : pSum Ap1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) ≤
            (pCard Ap1 : ℚ) * chainEval (k + 1) (uOf l) (.ofR .ON_P) (fun tr stF => Hk tr (isOn stF)) :=
          single_layer_dom_target1_le_onP p r hlk (Or.inr rfl) Ap1
            (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
            (fun _ h => h.2) Hk hHk
        have hcq : (pCard Ej : ℚ) = (pCard A0 : ℚ) + (pCard Am1 : ℚ) + (pCard Ap1 : ℚ) := by exact_mod_cast hcard
        rw [hsum, hcq]; linarith
    · have hno : ∀ a, ¬ firstHitEvent p r M u_M E j a := fun a h => by
        unfold firstHitEvent at h; rw [if_pos hj10] at h; omega
      have hc0 : pCard (firstHitEvent p r M u_M E j) = 0 := by
        rw [pCard_def, Finset.card_eq_zero]; ext a; simp [mem_pFinset, hno a]
      have hs0 : pSum (firstHitEvent p r M u_M E j) (fun a => G (remTrace p r a M rem) (termOn p r a)) = 0 := by
        rw [pSum_congr (g := fun _ => (0 : ℚ)) (fun a ha => (hno a ha).elim), pSum_const, hc0, Nat.cast_zero, zero_mul]
      rw [hs0, hc0, Nat.cast_zero, zero_mul]
  · have hj_eq : j.val = 10 := by have := j.isLt; omega
    let E10 := firstHitEvent p r M u_M E j
    by_cases h10rem : 10 ≤ rem
    · have hmin : min 10 (50 - M) = 10 := by omega
      have hE10_iff : ∀ a, E10 a ↔ E a ∧ noHitBefore p r M 10 u_M a := fun a => by
        unfold E10 firstHitEvent; rw [if_neg hj10, hmin]
      let G10 : (Fin (rem - 10) → Bool × Bool) → Bool → ℚ :=
        fun tr b => G (padFalseTrace 10 rem h10rem tr) b
      have hG10 : MonoG (rem - 10) G10 :=
        ⟨fun _ _ => hG.1 _ _, fun _ _ _ _ ht hb => hG.2 _ _ _ _ (padFalseTrace_mono 10 rem h10rem ht) hb⟩
      have hcongr : pSum E10 (fun a => G (remTrace p r a M rem) (termOn p r a)) =
          pSum (fun a => E a ∧ noHitBefore p r M 10 u_M a)
            (fun a => G10 (remTrace p r a (M + 10) (rem - 10)) (termOn p r a)) := by
        rw [pSum_ext _ hE10_iff]
        refine pSum_congr fun a ha => ?_
        dsimp only [G10]
        rw [remTrace_eq_padFalse p r a M 10 rem h10rem (hstep_zero (by omega) a ha.1 ha.2)]
      rw [hcongr, pCard_ext hE10_iff]
      unfold padZeroChainEval
      have hj10_le : j.val ≤ rem := by omega
      rw [dif_pos hj10_le]
      have hmix := single_layer_dom_noHit10_mix p r (M := M) (rem := rem - 10) (by omega) u_M E hEpre hEdel G10 hG10
      have hmax_le : chainEval (rem - 10) (uOf (M + 10)) (.ofR .MAX) (fun tr stF => G10 tr (isOn stF)) ≤
          chainEval (rem - 10) (uOf (M + 10)) (.ofR .ON_P) (fun tr stF => G10 tr (isOn stF)) :=
        chainEval_mono (rem - 10) (uOf (M + 10)) _ rstateLe_max_onP
          fun t1 t2 st1 st2 ht hst => hG10.2 t1 t2 _ _ ht (isOn_mono hst)
      have honP_le :
          (3 / 512 : ℚ) * chainEval (rem - 10) (uOf (M + 10)) (.ofR .ON_P) (fun tr stF => G10 tr (isOn stF)) +
          (509 / 512 : ℚ) * chainEval (rem - 10) (uOf (M + 10)) (.ofR .MAX) (fun tr stF => G10 tr (isOn stF)) ≤
          chainEval (rem - 10) (uOf (M + 10)) (.ofR .ON_P) (fun tr stF => G10 tr (isOn stF)) := by linarith
      refine hmix.trans ((mul_le_mul_of_nonneg_left honP_le (Nat.cast_nonneg _)).trans (le_of_eq ?_))
      congr 1
      have hcast_n : rem - 10 = rem - j.val := by omega
      rw [chainEval_cast_eq hcast_n (uOf (M + 10)) (.ofR .ON_P)]
      have hu_eq : uOf (M + 10) = uOf (M + j.val) := by rw [hj_eq]
      rw [hu_eq]
      congr 1; funext tr stF; dsimp only [G10]; congr 1; funext i
      unfold padFalseTrace; simp only [hj_eq]
    · have hmin : min 10 (50 - M) = rem + 1 := by omega
      have hcongr : pSum E10 (fun a => G (remTrace p r a M rem) (termOn p r a)) =
          pSum E10 (fun _ => G (fun _ => (false, false)) false) := by
        refine pSum_congr fun a ha => ?_
        unfold E10 firstHitEvent at ha; rw [if_neg hj10, hmin] at ha
        have htr : remTrace p r a M rem = fun _ => (false, false) := by
          funext i; exact hstep_zero (by omega) a ha.1 ha.2 i.val (by omega)
        have hterm : termOn p r a = false := by
          have hno49 := ha.2 rem (Nat.lt_succ_self rem)
          have hadv : advance M rem u_M (pathOf p a) r = delta (pathOf p a) r 49 := by
            rw [← advance_mod, ← hEdel a ha.1, advance_eq, hrem]
          simp only [atTargetPath, hadv, Int.zero_emod] at hno49
          have hne49 : (pathOf p a).index 49 ≠ r.index 49 :=
            mt (delta_zero _ _ _).mpr fun h0 => hno49 (Or.inl h0)
          simp [termOn, hne49]
        rw [htr, hterm]
      rw [hcongr, pSum_const]
      unfold padZeroChainEval
      rw [dif_neg (by omega)]

/-- Max-over-`Fin 11` corollary of `single_layer_dom_firstHit_onP`. -/
theorem single_layer_dom_firstHit_onP_max (p : Pos) (r : Route) {M rem : ℕ}
    (hrem : M + rem = 49) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum E (fun a => G (remTrace p r a M rem) (termOn p r a)) ≤
      (pCard E : ℚ) *
        Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
          (fun j : Fin 11 => padZeroChainEval M rem j.val G) := by
  let Mmax : ℚ := Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    (fun j : Fin 11 => padZeroChainEval M rem j.val G)
  calc pSum E (fun a => G (remTrace p r a M rem) (termOn p r a))
      ≤ ∑ j : Fin 11, (pCard (firstHitEvent p r M u_M E j) : ℚ) * padZeroChainEval M rem j.val G :=
        single_layer_dom_firstHit_onP p r hrem u_M E hEpre hEdel G hG
    _ ≤ ∑ j : Fin 11, (pCard (firstHitEvent p r M u_M E j) : ℚ) * Mmax :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun j : Fin 11 => padZeroChainEval M rem j.val G) (Finset.mem_univ j))
          (Nat.cast_nonneg _)
    _ = (∑ j : Fin 11, (pCard (firstHitEvent p r M u_M E j) : ℚ)) * Mmax := (Finset.sum_mul _ _ _).symm
    _ = (pCard E : ℚ) * Mmax := by rw [← Nat.cast_sum, firstHitEvent_card_sum]

/-- Block-level corollary of `single_layer_dom_firstHit_onP` (`5 * b_post ≥ M`, ZERO 10-layer gap!). -/
theorem single_layer_dom_firstHit_blocks_onP (p : Pos) (pid : PathID) {M b_post : ℕ}
    (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9) (hM : M ≤ 5 * b_post) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) (pathOf p pid) M = u_M % (RING_M : ℤ))
    (G : (Fin (10 - b_post) → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ Ms, 0 ≤ G Ms)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
      (pCard E : ℚ) *
        Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
          (fun j : Fin 11 =>
            padZeroChainEval M (49 - M) j.val
              (fun tr on49 =>
                G (fun r =>
                  packRingTrace (9 - b_post)
                    (fun i => tr ⟨(5 * b_post - M) + i.val, by have := i.isLt; omega⟩) on49
                    ⟨r.val, by omega⟩))) := by
  let r := pathOf p pid
  let kTail := 9 - b_post
  let Gtr : (Fin (49 - M) → Bool × Bool) → Bool → ℚ :=
    fun tr on49 =>
      G (fun j =>
        packRingTrace kTail (fun i => tr ⟨(5 * b_post - M) + i.val, by have := i.isLt; omega⟩) on49
          ⟨j.val, by omega⟩)
  have hGtr : MonoG (49 - M) Gtr := by
    refine ⟨fun _ _ => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun j => ?_⟩
    exact packRingTrace_mono kTail (fun i => ht ⟨(5 * b_post - M) + i.val, by have := i.isLt; omega⟩) hb
      ⟨j.val, by omega⟩
  have hcongr : pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) =
      pSum E (fun a => Gtr (remTrace p r a M (49 - M)) (termOn p r a)) := by
    refine pSum_congr fun a _ => ?_
    dsimp only [Gtr]
    congr 1; funext j
    have hpack := packRingTrace_remTrace kTail p pid a b_post (by omega) ⟨j.val, by omega⟩
    have hslice : (fun i : Fin (5 * kTail + 4) => remTrace p r a M (49 - M) ⟨(5 * b_post - M) + i.val, by have := i.isLt; omega⟩) =
        remTrace p r a (5 * b_post) (5 * kTail + 4) := by
      funext i; unfold remTrace; congr 1; dsimp only; omega
    rw [hslice]
    exact hpack.symm
  rw [hcongr]
  exact single_layer_dom_firstHit_onP_max p r (by omega) u_M E hEpre hEdel Gtr hGtr

/-! #### 1e. Mixture Tail Distribution (`mixTailProb`, `ringMultiValMix`) & Free-Donor Pre/Suf Decoupling -/

/-- Parametric mixture of `.ON_P` (weight `pOn`) and `.MAX` (weight `1 - pOn`) on `k + 1` ring blocks. -/
def mixTailProb (pOn : ℚ) (k : ℕ) (M : Fin (k + 1) → Fin 32 × Fin 32) : ℚ :=
  pOn * ringTailProb k .ON_P M + (1 - pOn) * ringTailProb k .MAX M

theorem mixTailProb_nonneg {pOn : ℚ} (h0 : 0 ≤ pOn) (h1 : pOn ≤ 1) (k : ℕ)
    (M : Fin (k + 1) → Fin 32 × Fin 32) :
    0 ≤ mixTailProb pOn k M :=
  add_nonneg (mul_nonneg h0 (ringTailProb_nonneg k .ON_P M))
    (mul_nonneg (by linarith) (ringTailProb_nonneg k .MAX M))

theorem mixTailProb_mono_pOn {p₁ p₂ : ℚ} (hle : p₁ ≤ p₂) (k : ℕ)
    (G : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    (∑ M : Fin (k + 1) → Fin 32 × Fin 32, mixTailProb p₁ k M * G M) ≤
    (∑ M : Fin (k + 1) → Fin 32 × Fin 32, mixTailProb p₂ k M * G M) := by
  have hdom := ringTailProb_dom k rstateLe_max_onP G hG_mono
  have hrw : ∀ p : ℚ, (∑ M : Fin (k + 1) → Fin 32 × Fin 32, mixTailProb p k M * G M) =
      p * (∑ M, ringTailProb k .ON_P M * G M) + (1 - p) * (∑ M, ringTailProb k .MAX M * G M) := by
    intro p
    simp only [mixTailProb, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrw p₁, hrw p₂]
  nlinarith

/-- Exact `O(q)` closed-form `q`-donor multi-block payoff under i.i.d. `mixTailProb pOn k` donors! -/
def ringMultiValMix (pOn : ℚ) (k q : ℕ) : ℚ :=
  ∑ j : Fin (q + 1),
    (Nat.choose q j.val : ℚ) * pOn ^ j.val * (1 - pOn) ^ (q - j.val) *
      ringMultiVal k (fun d : Fin q => if d.val < j.val then .ON_P else .MAX)

theorem ringMultiValMix_nonneg {pOn : ℚ} (h0 : 0 ≤ pOn) (h1 : pOn ≤ 1) (k q : ℕ) :
    0 ≤ ringMultiValMix pOn k q :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
      (pow_nonneg (by linarith) _)) (ringMultiVal_nonneg k _)

theorem sum_mixTailProb_eq_ringMultiValMix (pOn : ℚ) (k q : ℕ) :
    (∑ Ms : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
      (∏ d : Fin q, mixTailProb pOn k (Ms d)) *
        (∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j))) =
    ringMultiValMix pOn k q := by
  have hprod : ∀ Ms : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
      (∏ d : Fin q, mixTailProb pOn k (Ms d)) =
      ∑ bs : Fin q → Bool,
        (∏ d : Fin q, if bs d then pOn else 1 - pOn) *
        (∏ d : Fin q, ringTailProb k (if bs d then .ON_P else .MAX) (Ms d)) := by
    intro Ms
    have h1 : ∀ d : Fin q, mixTailProb pOn k (Ms d) =
        ∑ b : Bool, (if b then pOn else 1 - pOn) * ringTailProb k (if b then .ON_P else .MAX) (Ms d) := by
      intro d; simp [mixTailProb]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun bs _ => Finset.prod_mul_distrib
  simp_rw [hprod, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hinner : ∀ bs : Fin q → Bool,
      (∑ Ms : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
        (∏ d : Fin q, if bs d then pOn else 1 - pOn) *
          ((∏ d : Fin q, ringTailProb k (if bs d then .ON_P else .MAX) (Ms d)) *
           (∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j)))) =
      (∏ d : Fin q, if bs d then pOn else 1 - pOn) *
        ringMultiVal k (fun d => if bs d then .ON_P else .MAX) := by
    intro bs
    rw [← Finset.mul_sum, sum_ringTailProb_eq_ringMultiVal]
  simp_rw [hinner]
  let cnt (bs : Fin q → Bool) : Fin (q + 1) :=
    ⟨(Finset.univ.filter fun d : Fin q => bs d = true).card, by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun d => bs d = true)
      rw [Finset.card_univ, Fintype.card_fin] at h; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := cnt) (fun _ _ => Finset.mem_univ _)]
  unfold ringMultiValMix
  refine Finset.sum_congr rfl fun j _ => ?_
  have hval : ∀ bs ∈ Finset.univ.filter (fun bs : Fin q → Bool => cnt bs = j),
      (∏ d : Fin q, if bs d then pOn else 1 - pOn) *
        ringMultiVal k (fun d => if bs d then .ON_P else .MAX) =
      pOn ^ j.val * (1 - pOn) ^ (q - j.val) *
        ringMultiVal k (fun d : Fin q => if d.val < j.val then .ON_P else .MAX) := by
    intro bs hbs
    have hcnt : (Finset.univ.filter fun d : Fin q => bs d = true).card = j.val :=
      congrArg Fin.val (Finset.mem_filter.mp hbs).2
    have hprod_eq : (∏ d : Fin q, if bs d then pOn else 1 - pOn) = pOn ^ j.val * (1 - pOn) ^ (q - j.val) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcompl : (Finset.univ.filter fun d : Fin q => ¬ bs d = true).card = q - j.val := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
          (p := fun d => bs d = true)
        rw [Finset.card_univ, Fintype.card_fin, hcnt] at htot; omega
      rw [hcnt, hcompl]
    have hrmv_eq : ringMultiVal k (fun d => if bs d then .ON_P else .MAX) =
        ringMultiVal k (fun d : Fin q => if d.val < j.val then .ON_P else .MAX) := by
      let S1 : Finset (Fin q) := Finset.univ.filter fun d : Fin q => d.val < j.val
      let S2 : Finset (Fin q) := Finset.univ.filter fun d : Fin q => bs d = true
      have hS1_card : S1.card = j.val := by
        trans (Finset.univ : Finset (Fin j.val)).card
        · refine Finset.card_bij (fun d hd => (⟨d.val, (Finset.mem_filter.mp hd).2⟩ : Fin j.val))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ he => Fin.ext (by simpa using congrArg Fin.val he))
            (fun i _ => ⟨⟨i.val, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        · rw [Finset.card_univ, Fintype.card_fin]
      have hcard_eq : S1.card = S2.card := hS1_card.trans hcnt.symm
      have hcard_c : (Finset.univ \ S1).card = (Finset.univ \ S2).card := by
        rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ, hcard_eq]
      let e1 : {d : Fin q // d ∈ S1} ≃ {d : Fin q // d ∈ S2} :=
        Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard_eq])
      have hc1 : Fintype.card {d : Fin q // d ∉ S1} = (Finset.univ \ S1).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨d, hd⟩ => ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩⟩
            invFun := fun ⟨d, hd⟩ => ⟨d, (Finset.mem_sdiff.mp hd).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hc2 : Fintype.card {d : Fin q // d ∉ S2} = (Finset.univ \ S2).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨d, hd⟩ => ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩⟩
            invFun := fun ⟨d, hd⟩ => ⟨d, (Finset.mem_sdiff.mp hd).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      let e2 : {d : Fin q // d ∉ S1} ≃ {d : Fin q // d ∉ S2} :=
        Fintype.equivOfCardEq (by rw [hc1, hc2, hcard_c])
      let σ : Equiv.Perm (Fin q) :=
        { toFun := fun d => if h : d ∈ S1 then (e1 ⟨d, h⟩).val else (e2 ⟨d, h⟩).val
          invFun := fun d => if h : d ∈ S2 then (e1.symm ⟨d, h⟩).val else (e2.symm ⟨d, h⟩).val
          left_inv := fun d => by
            by_cases h : d ∈ S1
            · simp only [dif_pos h, (e1 ⟨d, h⟩).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            · simp only [dif_neg h, (e2 ⟨d, h⟩).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun d => by
            by_cases h : d ∈ S2
            · simp only [dif_pos h, (e1.symm ⟨d, h⟩).property, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
            · simp only [dif_neg h, (e2.symm ⟨d, h⟩).property, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
      have hcomp : (fun d : Fin q => if bs (σ d) then RState.ON_P else RState.MAX) =
          (fun d : Fin q => if d.val < j.val then RState.ON_P else RState.MAX) := by
        funext d
        by_cases h : d ∈ S1
        · have hd : d.val < j.val := (Finset.mem_filter.mp h).2
          have hσ : σ d ∈ S2 := by simp only [σ, Equiv.coe_fn_mk, dif_pos h]; exact (e1 ⟨d, h⟩).property
          have hbs' : bs (σ d) = true := (Finset.mem_filter.mp hσ).2
          simp [hd, hbs']
        · have hd : ¬ d.val < j.val := fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hσ : σ d ∉ S2 := by simp only [σ, Equiv.coe_fn_mk, dif_neg h]; exact (e2 ⟨d, h⟩).property
          have hbs' : bs (σ d) = false := by
            cases hbv : bs (σ d)
            · rfl
            · exact (hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩)).elim
          simp [hd, hbs']
      rw [← ringMultiVal_perm k σ (fun d => if bs d then .ON_P else .MAX)]
      exact congrArg (ringMultiVal k) hcomp
    rw [hprod_eq, hrmv_eq]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hchoose : (Finset.univ.filter fun bs : Fin q → Bool => cnt bs = j).card = Nat.choose q j.val := by
    trans (Finset.powersetCard j.val (Finset.univ : Finset (Fin q))).card
    · refine Finset.card_bij (fun bs _ => Finset.univ.filter fun d : Fin q => bs d = true)
        (fun bs hbs => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          congrArg Fin.val (Finset.mem_filter.mp hbs).2⟩)
        (fun b1 _ b2 _ he => by
          funext d
          have hd : d ∈ Finset.univ.filter (fun x : Fin q => b1 x = true) ↔
              d ∈ Finset.univ.filter (fun x : Fin q => b2 x = true) := by rw [he]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          cases h1 : b1 d <;> cases h2 : b2 d <;> simp_all)
        (fun S hS => ⟨fun d => decide (d ∈ S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
            have hfilt : (Finset.univ.filter fun d : Fin q => decide (d ∈ S) = true) = S := by
              ext d; simp
            simp only [cnt, hfilt]; exact (Finset.mem_powersetCard.mp hS).2)⟩,
          by ext d; simp⟩)
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hchoose]; ring

private theorem intraEval_onP_occ_eq :
    ∀ (k : ℕ) (u : Fin 5),
      intraEval k u (.ofR .ON_P) (fun _ stF => if stF = .ofR .ON_P then (1 : ℚ) else 0) =
        (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ k ∧
      intraEval k u (.ofR .MAX) (fun _ stF => if stF = .ofR .ON_P then (1 : ℚ) else 0) =
        (1 / 513 : ℚ) - (1 / 513 : ℚ) * (511 / 1024 : ℚ) ^ k
  | 0, _ => by
      constructor
      · dsimp only [intraEval]; rw [if_pos rfl]; norm_num
      · dsimp only [intraEval]; rw [if_neg (by decide)]; norm_num
  | k + 1, u => by
      obtain ⟨ihP, ihM⟩ := intraEval_onP_occ_eq k (nextU u)
      constructor
      · simp only [intraEval, stepEval, ihP, ihM]; ring
      · simp only [intraEval, stepEval, collapseEval, ihP, ihM, hMAX]; ring

private theorem blockProb_onP_support_loc (s : RState) (hs : s = .ON_P ∨ s = .MAX)
    (x : BlockOut) (hne : blockProb s x ≠ 0) : x.1 = .ON_P ∨ x.1 = .MAX := by
  by_contra h; push Not at h; apply hne
  unfold blockProb blockEval
  have hzero : ∀ (k : ℕ) (u : Fin 5) (st : StepState) (G : (Fin k → Bool × Bool) → StepState → ℚ),
      (st = .ofR .ON_P ∨ st = .ofR .MAX) → (∀ tr, G tr (.ofR .ON_P) = 0 ∧ G tr (.ofR .MAX) = 0) →
      intraEval k u st G = 0 := by
    intro k; induction k with
    | zero => intro _ st G hst hG; rcases hst with rfl | rfl; exact (hG _).1; exact (hG _).2
    | succ k ih =>
      intro u st G hst hG
      rcases hst with rfl | rfl
      · simp only [intraEval, stepEval,
          ih _ _ _ (Or.inl rfl) fun rest => hG (Fin.cons _ rest),
          ih _ _ _ (Or.inr rfl) fun rest => hG (Fin.cons _ rest), mul_zero, add_zero]
      · simp only [intraEval, stepEval, collapseEval,
          ih _ _ _ (Or.inl rfl) fun rest => hG (Fin.cons _ rest),
          ih _ _ _ (Or.inr rfl) fun rest => hG (Fin.cons _ rest), mul_zero, add_zero]
  refine hzero 5 0 (.ofR s) _ (hs.imp (congrArg StepState.ofR) (congrArg StepState.ofR)) fun tr => ?_
  constructor
  · have hne1 : endState (.ofR .ON_P) ≠ x.1 := fun he => h.1 he.symm
    simp [hne1]
  · have hne2 : endState (.ofR .MAX) ≠ x.1 := fun he => h.2 he.symm
    simp [hne2]

private theorem sum_blockProb_self (s : RState) : ∑ x : BlockOut, blockProb s x = 1 := by
  have h := blockEval_eq_sum_blockProb s (fun _ => (1 : ℚ))
  simp only [mul_one] at h; rw [← h]; exact blockEval_const_one s

private theorem sum_blockProb_onP_eq (s : RState) (hs : s = .ON_P ∨ s = .MAX) :
    (∑ m : Fin 32 × Fin 32, blockProb s (.ON_P, m)) =
      if s = .ON_P then (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5
      else (1 / 513 : ℚ) - (1 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5 := by
  have h := blockEval_eq_sum_blockProb s (fun x => if x.1 = .ON_P then (1 : ℚ) else 0)
  have hR : (∑ x : BlockOut, blockProb s x * (if x.1 = .ON_P then (1 : ℚ) else 0)) =
      ∑ m : Fin 32 × Fin 32, blockProb s (.ON_P, m) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single RState.ON_P]
    · simp
    · intro s' _ hne; refine Finset.sum_eq_zero fun m _ => by simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hR] at h
  rw [← h]
  unfold blockEval
  have heq : (fun tr stF => (fun _ r => if (r, packTrace5 tr).1 = RState.ON_P then (1 : ℚ) else 0) tr (endState stF)) =
      (fun _ stF => if stF = .ofR .ON_P then (1 : ℚ) else 0) := by
    funext _ stF
    cases stF with
    | ofR s' => cases s' <;> simp [endState]
    | _ => simp [endState]
  have hocc := intraEval_onP_occ_eq 5 0
  rcases hs with rfl | rfl
  · simp [heq, hocc.1]
  · simp [heq, hocc.2]

private theorem ringTailProb_cast_loc {n1 n2 : ℕ} (h : n1 = n2) (st : RState)
    (M : Fin (n1 + 1) → Fin 32 × Fin 32) :
    ringTailProb n1 st M = ringTailProb n2 st (fun j => M ⟨j.val, by omega⟩) := by
  subst h; rfl

/-- Skipping `s_skip ≥ 1` blocks from `.MAX` lands in `mixTailProb (3 / 1024)`;
skipping `s_skip ≥ 2` blocks from ANY `RState` lands in `mixTailProb (3 / 1024)`! -/
theorem ringTailProb_skip_le_mix : ∀ (s_skip k_rem : ℕ) (st : RState) (pOn : ℚ),
    ((s_skip = 0 ∧ st = .MAX ∧ 0 ≤ pOn) ∨
     (1 ≤ s_skip ∧ RStateLe st .MAX ∧ (3 / 1024 : ℚ) ≤ pOn) ∨
     (1 ≤ s_skip ∧ (17 / 512 : ℚ) ≤ pOn) ∨
     (2 ≤ s_skip ∧ (3 / 1024 : ℚ) ≤ pOn)) →
    pOn ≤ 1 →
    ∀ (G : (Fin (k_rem + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ M, 0 ≤ G M) →
      (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) →
      (∑ M : Fin (s_skip + k_rem + 1) → Fin 32 × Fin 32,
        ringTailProb (s_skip + k_rem) st M * G (fun j => M ⟨s_skip + j.val, by omega⟩)) ≤
      ∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32, mixTailProb pOn k_rem M' * G M' := by
  have h1step : ∀ (k_rem : ℕ) (st : RState) (hs : st = .ON_P ∨ st = .MAX)
      (H : (Fin (k_rem + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → H M1 ≤ H M2) →
      (∑ M : Fin (k_rem + 2) → Fin 32 × Fin 32,
        ringTailProb (k_rem + 1) st M * H (fun j => M j.succ)) =
      (if st = .ON_P then (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5
       else (1 / 513 : ℚ) - (1 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5) *
        (∑ M', ringTailProb k_rem .ON_P M' * H M') +
      (1 - (if st = .ON_P then (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5
       else (1 / 513 : ℚ) - (1 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5)) *
        (∑ M', ringTailProb k_rem .MAX M' * H M') := by
    intro k_rem st hs H _
    let e := Fin.consEquiv (fun _ : Fin (k_rem + 2) => Fin 32 × Fin 32)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ m0 : Fin 32 × Fin 32,
        (∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32,
          ringTailProb (k_rem + 1) st (e (m0, M')) * H (fun j => e (m0, M') j.succ)) =
        ∑ s' : RState, blockProb st (s', m0) * (∑ M', ringTailProb k_rem s' M' * H M') := by
      intro m0
      simp only [ringTailProb, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hsupp : ∀ s' : RState, s' ≠ .ON_P → s' ≠ .MAX →
        (∑ m0 : Fin 32 × Fin 32, blockProb st (s', m0) * (∑ M', ringTailProb k_rem s' M' * H M')) = 0 := by
      intro s' h1 h2
      refine Finset.sum_eq_zero fun m0 _ => ?_
      have hb0 : blockProb st (s', m0) = 0 := by
        by_contra hne
        rcases blockProb_onP_support_loc st hs (s', m0) hne with h | h
        · exact h1 h
        · exact h2 h
      rw [hb0, zero_mul]
    have hsum_s : (∑ s' : RState, ∑ m0 : Fin 32 × Fin 32, blockProb st (s', m0) * (∑ M', ringTailProb k_rem s' M' * H M')) =
        (∑ m0, blockProb st (.ON_P, m0)) * (∑ M', ringTailProb k_rem .ON_P M' * H M') +
        (∑ m0, blockProb st (.MAX, m0)) * (∑ M', ringTailProb k_rem .MAX M' * H M') := by
      rw [Finset.sum_eq_add RState.ON_P RState.MAX (by decide)
        (fun s' _ ⟨hne1, hne2⟩ => hsupp s' hne1 hne2)
        (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_mul, Finset.sum_mul]
    have htot1 : (∑ m0, blockProb st (.ON_P, m0)) + (∑ m0, blockProb st (.MAX, m0)) = 1 := by
      have htot := sum_blockProb_self st
      rw [Fintype.sum_prod_type] at htot
      rw [Finset.sum_eq_add RState.ON_P RState.MAX (by decide)
        (fun s' _ ⟨hne1, hne2⟩ => Finset.sum_eq_zero fun m0 _ => by
          by_contra hne; rcases blockProb_onP_support_loc st hs (s', m0) hne with h | h <;> [exact hne1 h; exact hne2 h])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)] at htot
      exact htot
    rw [hsum_s, show (∑ m0, blockProb st (.MAX, m0)) = 1 - ∑ m0, blockProb st (.ON_P, m0) by linarith,
      sum_blockProb_onP_eq st hs]
  intro s_skip
  induction s_skip with
  | zero =>
    intro k_rem st pOn hcond _ G _ hG_mono
    have hst : st = .MAX ∧ 0 ≤ pOn := by
      rcases hcond with ⟨_, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ⟨h1, h2⟩; omega; omega; omega]
    obtain ⟨rfl, hp0⟩ := hst
    let e0 : (Fin (k_rem + 1) → Fin 32 × Fin 32) ≃ (Fin (0 + k_rem + 1) → Fin 32 × Fin 32) :=
      { toFun := fun M j => M ⟨j.val, by omega⟩
        invFun := fun M' j => M' ⟨j.val, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e0.sum_comp]
    have hL : (∑ x, ringTailProb (0 + k_rem) .MAX (e0 x) * G (fun j => e0 x ⟨0 + j.val, by omega⟩)) =
        ∑ x, mixTailProb 0 k_rem x * G x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc : ringTailProb (0 + k_rem) .MAX (e0 x) = ringTailProb k_rem .MAX x := by
        rw [ringTailProb_cast_loc (Nat.zero_add k_rem)]; rfl
      have hg : (fun j : Fin (k_rem + 1) => e0 x ⟨0 + j.val, by omega⟩) = x := by funext j; simp [e0]
      rw [hc, hg]; simp [mixTailProb]
    rw [hL]
    exact mixTailProb_mono_pOn hp0 k_rem G hG_mono
  | succ s ih =>
    intro k_rem st pOn hcond hp1 G hG_nn hG_mono
    have hmon_tail : ∀ s₁ s₂, RStateLe s₁ s₂ →
        (∑ M : Fin (s + 1 + k_rem + 1) → Fin 32 × Fin 32,
          ringTailProb (s + 1 + k_rem) s₁ M * G (fun j => M ⟨s + 1 + j.val, by omega⟩)) ≤
        (∑ M : Fin (s + 1 + k_rem + 1) → Fin 32 × Fin 32,
          ringTailProb (s + 1 + k_rem) s₂ M * G (fun j => M ⟨s + 1 + j.val, by omega⟩)) := fun s₁ s₂ hle =>
      ringTailProb_dom (s + 1 + k_rem) hle (fun M => G (fun j => M ⟨s + 1 + j.val, by omega⟩))
        fun M1 M2 hM => hG_mono _ _ fun j => hM _
    have hreidx : ∀ (st' : RState),
        (∑ M : Fin (s + 1 + k_rem + 1) → Fin 32 × Fin 32,
          ringTailProb (s + 1 + k_rem) st' M * G (fun j => M ⟨s + 1 + j.val, by omega⟩)) =
        ∑ M : Fin ((s + k_rem) + 2) → Fin 32 × Fin 32,
          ringTailProb ((s + k_rem) + 1) st' M * G (fun j => M ⟨(s + j.val) + 1, by omega⟩) := by
      intro st'
      have hcast : s + 1 + k_rem = (s + k_rem) + 1 := by omega
      let eC : (Fin (s + 1 + k_rem + 1) → Fin 32 × Fin 32) ≃ (Fin ((s + k_rem) + 2) → Fin 32 × Fin 32) :=
        { toFun := fun M i => M ⟨i.val, by omega⟩
          invFun := fun M i => M ⟨i.val, by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← eC.symm.sum_comp]
      refine Finset.sum_congr rfl fun M _ => ?_
      have hrt : ringTailProb (s + 1 + k_rem) st' (eC.symm M) = ringTailProb ((s + k_rem) + 1) st' M := by
        rw [ringTailProb_cast_loc hcast]; rfl
      rw [hrt]
      congr 2; funext j; exact congrArg M (Fin.ext (by simp; omega))
    have hdom_by : ∀ (st0 : RState), st0 = .ON_P ∨ st0 = .MAX → RStateLe st st0 →
        (∑ M : Fin (s + 1 + k_rem + 1) → Fin 32 × Fin 32,
          ringTailProb (s + 1 + k_rem) st M * G (fun j => M ⟨s + 1 + j.val, by omega⟩)) ≤
        (if st0 = .ON_P then (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5
         else (1 / 513 : ℚ) - (1 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5) *
          (∑ M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb (s + k_rem) .ON_P M' * G (fun j => M' ⟨s + j.val, by omega⟩)) +
        (1 - (if st0 = .ON_P then (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5
         else (1 / 513 : ℚ) - (1 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5)) *
          (∑ M' : Fin (s + k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb (s + k_rem) .MAX M' * G (fun j => M' ⟨s + j.val, by omega⟩)) := by
      intro st0 hst0 hle
      refine (hmon_tail st st0 hle).trans (le_of_eq ?_)
      rw [hreidx st0]
      exact h1step (s + k_rem) st0 hst0 (fun M' => G (fun j => M' ⟨s + j.val, by omega⟩))
        fun M1 M2 hM => hG_mono _ _ fun j => hM _
    cases s with
    | zero =>
      have h0_eq : ∀ (st' : RState),
          (∑ M' : Fin (0 + k_rem + 1) → Fin 32 × Fin 32,
            ringTailProb (0 + k_rem) st' M' * G (fun j => M' ⟨0 + j.val, by omega⟩)) =
          ∑ M' : Fin (k_rem + 1) → Fin 32 × Fin 32, ringTailProb k_rem st' M' * G M' := by
        intro st'
        let e0 : (Fin (k_rem + 1) → Fin 32 × Fin 32) ≃ (Fin (0 + k_rem + 1) → Fin 32 × Fin 32) :=
          { toFun := fun M j => M ⟨j.val, by omega⟩
            invFun := fun M' j => M' ⟨j.val, by omega⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← e0.sum_comp]
        refine Finset.sum_congr rfl fun M' _ => ?_
        have hc : ringTailProb (0 + k_rem) st' (e0 M') = ringTailProb k_rem st' M' := by
          rw [ringTailProb_cast_loc (Nat.zero_add k_rem)]; rfl
        have hg : (fun j : Fin (k_rem + 1) => e0 M' ⟨0 + j.val, by omega⟩) = M' := by funext j; simp [e0]
        rw [hc, hg]
      rcases hcond with ⟨h, _⟩ | ⟨_, hmax, hp⟩ | ⟨_, hp⟩ | ⟨h, _⟩
      · omega
      · refine (hdom_by .MAX (Or.inr rfl) hmax).trans ?_
        rw [h0_eq .ON_P, h0_eq .MAX]
        have hrw : ∀ q : ℚ, q * (∑ M', ringTailProb k_rem .ON_P M' * G M') +
            (1 - q) * (∑ M', ringTailProb k_rem .MAX M' * G M') =
            ∑ M', mixTailProb q k_rem M' * G M' := fun q => by
          simp only [mixTailProb, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [reduceCtorEq, ↓reduceIte, hrw]
        exact mixTailProb_mono_pOn (by norm_num at hp ⊢; linarith) k_rem G hG_mono
      · refine (hdom_by .ON_P (Or.inl rfl) (rstateLe_onP st)).trans ?_
        rw [h0_eq .ON_P, h0_eq .MAX]
        have hrw : ∀ q : ℚ, q * (∑ M', ringTailProb k_rem .ON_P M' * G M') +
            (1 - q) * (∑ M', ringTailProb k_rem .MAX M' * G M') =
            ∑ M', mixTailProb q k_rem M' * G M' := fun q => by
          simp only [mixTailProb, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [↓reduceIte, hrw]
        exact mixTailProb_mono_pOn (by norm_num at hp ⊢; linarith) k_rem G hG_mono
      · omega
    | succ s' =>
      have hp3 : (3 / 1024 : ℚ) ≤ pOn := by
        rcases hcond with ⟨h, _⟩ | ⟨_, _, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
        · omega
        · exact hp
        · linarith
        · exact hp
      have hp5_nn : (0 : ℚ) ≤ (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5 := by positivity
      have hp5_le1 : (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5 ≤ 1 := by norm_num
      by_cases hs'0 : s' = 0
      · subst hs'0
        have hstep1 := hdom_by .ON_P (Or.inl rfl) (rstateLe_onP st)
        simp only [↓reduceIte] at hstep1
        have hre2 : ∀ st2 : RState,
            (∑ M' : Fin (1 + k_rem + 1) → Fin 32 × Fin 32,
              ringTailProb (1 + k_rem) st2 M' * G (fun j => M' ⟨1 + j.val, by omega⟩)) =
            ∑ M' : Fin (k_rem + 2) → Fin 32 × Fin 32,
              ringTailProb (k_rem + 1) st2 M' * G (fun j => M' j.succ) := by
          intro st2
          have hc : 1 + k_rem = k_rem + 1 := by omega
          let eC : (Fin (1 + k_rem + 1) → Fin 32 × Fin 32) ≃ (Fin (k_rem + 2) → Fin 32 × Fin 32) :=
            { toFun := fun M i => M ⟨i.val, by omega⟩
              invFun := fun M i => M ⟨i.val, by omega⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← eC.symm.sum_comp]
          refine Finset.sum_congr rfl fun M _ => ?_
          have hrt : ringTailProb (1 + k_rem) st2 (eC.symm M) = ringTailProb (k_rem + 1) st2 M := by
            rw [ringTailProb_cast_loc hc]; rfl
          rw [hrt]; congr 2; funext j; exact congrArg M (Fin.ext (by simp; omega))
        rw [hre2 .ON_P, hre2 .MAX, h1step k_rem .ON_P (Or.inl rfl) G hG_mono,
          h1step k_rem .MAX (Or.inr rfl) G hG_mono] at hstep1
        simp only [↓reduceIte, reduceCtorEq] at hstep1
        let a5 : ℚ := (1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5
        let b5 : ℚ := (1 / 513 : ℚ) - (1 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5
        let p10 : ℚ := a5 * a5 + (1 - a5) * b5
        have hcomb : a5 * (a5 * (∑ M', ringTailProb k_rem .ON_P M' * G M') +
            (1 - a5) * (∑ M', ringTailProb k_rem .MAX M' * G M')) +
          (1 - a5) * (b5 * (∑ M', ringTailProb k_rem .ON_P M' * G M') +
            (1 - b5) * (∑ M', ringTailProb k_rem .MAX M' * G M')) =
          ∑ M', mixTailProb p10 k_rem M' * G M' := by
          simp only [mixTailProb, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, p10]
          ring
        have hp10_le : p10 ≤ pOn := by
          have hnum : p10 ≤ 3 / 1024 := by dsimp only [p10, a5, b5]; norm_num
          exact hnum.trans hp3
        refine hstep1.trans ?_
        change a5 * (a5 * _ + (1 - a5) * _) + (1 - a5) * (b5 * _ + (1 - b5) * _) ≤ _
        rw [hcomb]
        exact mixTailProb_mono_pOn hp10_le k_rem G hG_mono
      · have hstep1 := hdom_by .ON_P (Or.inl rfl) (rstateLe_onP st)
        simp only [↓reduceIte] at hstep1
        have h1 := ih k_rem .ON_P pOn (Or.inr (Or.inr (Or.inr ⟨by omega, hp3⟩))) hp1 G hG_nn hG_mono
        have h2 := ih k_rem .MAX pOn (Or.inr (Or.inr (Or.inr ⟨by omega, hp3⟩))) hp1 G hG_nn hG_mono
        refine hstep1.trans ?_
        have hcomb :
            ((1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5) *
              (∑ M', mixTailProb pOn k_rem M' * G M') +
            (1 - ((1 / 513 : ℚ) + (512 / 513 : ℚ) * (511 / 1024 : ℚ) ^ 5)) *
              (∑ M', mixTailProb pOn k_rem M' * G M') =
            ∑ M', mixTailProb pOn k_rem M' * G M' := by ring
        rw [← hcomb]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hp5_nn)
          (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- **Simultaneous Prefix-Suffix Free-Donor Decoupling (`seamFullProb_pre_suf_mix_le`)**:
For ANY `b_pre`, `b_post` with `b_pre + 2 ≤ b_post` and `4 ≤ b_post ≤ 9`, for ANY non-negative `G_pre`
depending only on blocks `0 .. b_pre - 1` and ANY non-negative monotone `G_suf` on blocks `b_post .. 9`,
`seamFullProb` factorizes cleanly into prefix × `mixTailProb (3 / 1024)`! -/
theorem seamFullProb_pre_suf_mix_le {b_pre b_post : ℕ}
    (hgap : b_pre + 2 ≤ b_post) (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9)
    (G_pre : FullTrace → ℚ) (hGpre_nn : ∀ T, 0 ≤ G_pre T)
    (hGpre_dep : ∀ T1 T2, (∀ b : Fin 10, b.val < b_pre → T1 b = T2 b) → G_pre T1 = G_pre T2)
    (G_suf : (Fin (10 - b_post) → Fin 32 × Fin 32) → ℚ)
    (hGsuf_nn : ∀ M, 0 ≤ G_suf M)
    (hGsuf_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G_suf M1 ≤ G_suf M2) :
    (∑ T : FullTrace, seamFullProb T * (G_pre T * G_suf (fun j => T ⟨b_post + j.val, by omega⟩))) ≤
    (∑ T : FullTrace, seamFullProb T * G_pre T) *
      (∑ M : Fin (10 - b_post) → Fin 32 × Fin 32,
        mixTailProb (3 / 1024) (9 - b_post) (fun j => M ⟨j.val, by omega⟩) * G_suf M) := by
  let kTail := 9 - b_post
  let RHS_suf : ℚ := ∑ M : Fin (10 - b_post) → Fin 32 × Fin 32,
    mixTailProb (3 / 1024) kTail (fun j => M ⟨j.val, by omega⟩) * G_suf M
  have hring_gen : ∀ (s_pre s_skip : ℕ), 2 ≤ s_skip → ∀ (st : RState)
      (F_pre : (Fin (s_pre + s_skip + kTail + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ M, 0 ≤ F_pre M) →
      (∀ M1 M2, (∀ j : Fin (s_pre + s_skip + kTail + 1), j.val < s_pre → M1 j = M2 j) → F_pre M1 = F_pre M2) →
      (∑ M : Fin (s_pre + s_skip + kTail + 1) → Fin 32 × Fin 32,
        ringTailProb (s_pre + s_skip + kTail) st M *
          (F_pre M * G_suf (fun j => M ⟨s_pre + s_skip + j.val, by omega⟩))) ≤
      (∑ M : Fin (s_pre + s_skip + kTail + 1) → Fin 32 × Fin 32,
        ringTailProb (s_pre + s_skip + kTail) st M * F_pre M) * RHS_suf := by
    intro s_pre
    induction s_pre with
    | zero =>
      intro s_skip h2 st F_pre hF_nn hF_dep
      let m0 : Fin (0 + s_skip + kTail + 1) → Fin 32 × Fin 32 := fun _ => (0, 0)
      have hF_const : ∀ M, F_pre M = F_pre m0 := fun M => hF_dep M m0 fun _ h => (Nat.not_lt_zero _ h).elim
      simp_rw [hF_const]
      have hsum1 : ∑ M : Fin (0 + s_skip + kTail + 1) → Fin 32 × Fin 32,
          ringTailProb (0 + s_skip + kTail) st M = 1 := by
        have h := chainEval_eq_sum_ringTailProb (0 + s_skip + kTail) st (fun _ => (1 : ℚ))
        simp only [mul_one] at h; rw [← h]; exact chainEval_const_one _ 0 (.ofR st)
      rw [← Finset.sum_mul, hsum1, one_mul]
      have hL : (∑ M : Fin (0 + s_skip + kTail + 1) → Fin 32 × Fin 32,
          ringTailProb (0 + s_skip + kTail) st M *
            (F_pre m0 * G_suf (fun j => M ⟨0 + s_skip + j.val, by omega⟩))) =
          F_pre m0 * (∑ M : Fin (s_skip + kTail + 1) → Fin 32 × Fin 32,
            ringTailProb (s_skip + kTail) st M * G_suf (fun j => M ⟨s_skip + j.val, by omega⟩)) := by
        let e0 : (Fin (s_skip + kTail + 1) → Fin 32 × Fin 32) ≃ (Fin (0 + s_skip + kTail + 1) → Fin 32 × Fin 32) :=
          { toFun := fun M i => M ⟨i.val, by omega⟩
            invFun := fun M i => M ⟨i.val, by omega⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← e0.sum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        have hrt : ringTailProb (0 + s_skip + kTail) st (e0 M) = ringTailProb (s_skip + kTail) st M := by
          rw [ringTailProb_cast_loc (show 0 + s_skip + kTail = s_skip + kTail by omega)]; rfl
        have hge : (fun j : Fin (10 - b_post) => e0 M ⟨0 + s_skip + j.val, by omega⟩) =
            fun j => M ⟨s_skip + j.val, by omega⟩ := by
          funext j; exact congrArg M (Fin.ext (by simp))
        rw [hrt, hge]; ring
      rw [hL]
      refine mul_le_mul_of_nonneg_left ?_ (hF_nn m0)
      let G' : (Fin (kTail + 1) → Fin 32 × Fin 32) → ℚ := fun M' => G_suf (fun j => M' ⟨j.val, by omega⟩)
      have hskip := ringTailProb_skip_le_mix s_skip kTail st (3 / 1024)
        (Or.inr (Or.inr (Or.inr ⟨h2, le_rfl⟩))) (by norm_num) G' (fun _ => hGsuf_nn _)
        (fun M1 M2 hM => hGsuf_mono _ _ fun j => hM _)
      refine hskip.trans (le_of_eq ?_)
      let eK : (Fin (10 - b_post) → Fin 32 × Fin 32) ≃ (Fin (kTail + 1) → Fin 32 × Fin 32) :=
        { toFun := fun M j => M ⟨j.val, by omega⟩
          invFun := fun M j => M ⟨j.val, by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← eK.sum_comp]; rfl
    | succ sp ih =>
      intro s_skip h2 st F_pre hF_nn hF_dep
      have hcast : sp + 1 + s_skip + kTail = (sp + s_skip + kTail) + 1 := by omega
      let eC : (Fin 32 × Fin 32) × (Fin (sp + s_skip + kTail + 1) → Fin 32 × Fin 32) ≃
          (Fin (sp + 1 + s_skip + kTail + 1) → Fin 32 × Fin 32) :=
        { toFun := fun p i => if h0 : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
          invFun := fun M => (M ⟨0, by omega⟩, fun j => M ⟨j.val + 1, by omega⟩)
          left_inv := fun ⟨m0, M'⟩ => by apply Prod.ext; rfl; funext j; simp
          right_inv := fun M => by
            funext i; rcases i with ⟨iv, hiv⟩; cases iv with
            | zero => rfl
            | succ k => simp }
      have hrt : ∀ m0 M', ringTailProb (sp + 1 + s_skip + kTail) st (eC (m0, M')) =
          ∑ s' : RState, blockProb st (s', m0) * ringTailProb (sp + s_skip + kTail) s' M' := by
        intro m0 M'
        have h1 : ringTailProb (sp + 1 + s_skip + kTail) st (eC (m0, M')) =
            ringTailProb ((sp + s_skip + kTail) + 1) st (fun i => eC (m0, M') ⟨i.val, by omega⟩) :=
          ringTailProb_cast_loc hcast st (eC (m0, M'))
        rw [h1]; simp only [ringTailProb]
        refine Finset.sum_congr rfl fun s' _ => ?_
        have hm0 : eC (m0, M') ⟨(0 : Fin ((sp + s_skip + kTail) + 2)).val, by omega⟩ = m0 := rfl
        have htl : (fun j : Fin (sp + s_skip + kTail + 1) => eC (m0, M') ⟨j.succ.val, by omega⟩) = M' := by
          funext j; simp [eC]
        rw [hm0, htl]
      conv_lhs => rw [← eC.sum_comp, Fintype.sum_prod_type]
      conv_rhs => arg 1; rw [← eC.sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m0 _ => ?_
      simp_rw [hrt m0, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset RState))]
      refine Finset.sum_le_sum fun s' _ => ?_
      have hL : (∑ M', blockProb st (s', m0) * ringTailProb (sp + s_skip + kTail) s' M' *
          (F_pre (eC (m0, M')) * G_suf (fun j => eC (m0, M') ⟨sp + 1 + s_skip + j.val, by omega⟩))) =
          blockProb st (s', m0) * ∑ M', ringTailProb (sp + s_skip + kTail) s' M' *
            (F_pre (eC (m0, M')) * G_suf (fun j => M' ⟨sp + s_skip + j.val, by omega⟩)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M' _ => ?_
        have hidx : (fun j : Fin (10 - b_post) => eC (m0, M') ⟨sp + 1 + s_skip + j.val, by omega⟩) =
            fun j => M' ⟨sp + s_skip + j.val, by omega⟩ := by
          funext j; simp [eC, show sp + 1 + s_skip + j.val - 1 = sp + s_skip + j.val by omega]
        rw [hidx]; ring
      have hR : (∑ M', blockProb st (s', m0) * ringTailProb (sp + s_skip + kTail) s' M' * F_pre (eC (m0, M')) * RHS_suf) =
          blockProb st (s', m0) * ((∑ M', ringTailProb (sp + s_skip + kTail) s' M' * F_pre (eC (m0, M'))) * RHS_suf) := by
        rw [← Finset.sum_mul, ← mul_assoc]
        refine congrArg (· * RHS_suf) ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M' _ => by ring
      rw [hL, hR]
      refine mul_le_mul_of_nonneg_left (ih s_skip h2 s' (fun M' => F_pre (eC (m0, M'))) (fun _ => hF_nn _) ?_)
        (blockProb_nonneg st (s', m0))
      intro M1 M2 hM
      refine hF_dep (eC (m0, M1)) (eC (m0, M2)) fun j hj => ?_
      simp only [eC, Equiv.coe_fn_mk]; split_ifs with h0
      · rfl
      · exact hM ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
  rw [sum_seamFullProb, sum_seamFullProb, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (divWeight_nonneg c)
  let F_c : (Fin 8 → Fin 32 × Fin 32) → ℚ := fun M => G_pre (cons2Trace (b0Mask c) (b1Mask c) M)
  have hFc_nn : ∀ M, 0 ≤ F_c M := fun M => hGpre_nn _
  have hGeq : ∀ M : Fin 8 → Fin 32 × Fin 32,
      G_suf (fun j => cons2Trace (b0Mask c) (b1Mask c) M ⟨b_post + j.val, by omega⟩) =
      G_suf (fun j => M ⟨b_post - 2 + j.val, by omega⟩) := by
    intro M; congr 1; funext j
    dsimp only [cons2Trace]
    rw [if_neg (by omega), if_neg (by omega)]
    exact congrArg M (Fin.ext (by dsimp only; omega))
  simp_rw [hGeq]
  change (∑ M : Fin 8 → Fin 32 × Fin 32,
      seamTailProb c M * (F_c M * G_suf (fun j => M ⟨b_post - 2 + j.val, by omega⟩))) ≤
    (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * F_c M) * RHS_suf
  have hact : ∀ s0 : RState, (∀ x, b2Prob c x = blockProb s0 x) →
      (∑ M : Fin 8 → Fin 32 × Fin 32,
        seamTailProb c M * (F_c M * G_suf (fun j => M ⟨b_post - 2 + j.val, by omega⟩))) ≤
      (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * F_c M) * RHS_suf := by
    intro s0 hs0
    have hst : ∀ M, seamTailProb c M = ringTailProb 7 s0 M := fun M => by simp [seamTailProb, ringTailProb, hs0]
    simp_rw [hst]
    let s_pre := b_pre - 2
    let s_skip := b_post - (s_pre + 2)
    have h2 : 2 ≤ s_skip := by omega
    have htot : s_pre + s_skip + kTail = 7 := by omega
    let e8 : (Fin (s_pre + s_skip + kTail + 1) → Fin 32 × Fin 32) ≃ (Fin 8 → Fin 32 × Fin 32) :=
      { toFun := fun M i => M ⟨i.val, by omega⟩
        invFun := fun M i => M ⟨i.val, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e8.sum_comp, ← e8.sum_comp]
    have hrt : ∀ M, ringTailProb 7 s0 (e8 M) = ringTailProb (s_pre + s_skip + kTail) s0 M := fun M => by
      rw [ringTailProb_cast_loc htot.symm]; rfl
    simp_rw [hrt]
    have hidx : ∀ M : Fin (s_pre + s_skip + kTail + 1) → Fin 32 × Fin 32,
        (fun j : Fin (10 - b_post) => e8 M ⟨b_post - 2 + j.val, by omega⟩) =
        fun j => M ⟨s_pre + s_skip + j.val, by omega⟩ := by
      intro M; funext j; exact congrArg M (Fin.ext (by dsimp only [e8]; omega))
    simp_rw [hidx]
    refine hring_gen s_pre s_skip h2 s0 (fun M => F_c (e8 M)) (fun _ => hFc_nn _) fun M1 M2 hM => ?_
    refine hGpre_dep _ _ fun b hb => ?_
    simp only [cons2Trace]; split_ifs with h0 h1
    · rfl
    · rfl
    · exact hM ⟨b.val - 2, by omega⟩ (by dsimp only; omega)
  have hdet : ∀ s3 : RState, RStateLe s3 .MAX →
      (∀ x, b2Prob c x = if x = (s3, (0, 0)) then 1 else 0) →
      (∑ M : Fin 8 → Fin 32 × Fin 32,
        seamTailProb c M * (F_c M * G_suf (fun j => M ⟨b_post - 2 + j.val, by omega⟩))) ≤
      (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * F_c M) * RHS_suf := by
    intro s3 hmax hs3
    let e8 := Fin.consEquiv (fun _ : Fin 8 => Fin 32 × Fin 32)
    have hpeel : ∀ H : (Fin 8 → Fin 32 × Fin 32) → ℚ,
        (∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M * H M) =
        ∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 s3 Mr * H (Fin.cons (0, 0) Mr) := by
      intro H
      rw [← e8.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single ((0 : Fin 32), (0 : Fin 32))]
      · refine Finset.sum_congr rfl fun Mr _ => ?_
        have hst : seamTailProb c (e8 ((0, 0), Mr)) = ringTailProb 6 s3 Mr := by
          simp only [seamTailProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hs3]
          rw [Finset.sum_eq_single s3]; simp; intro s' _ hne; simp [hne]; intro h; exact absurd (Finset.mem_univ _) h
        rw [hst]; rfl
      · intro m2 _ hne
        refine Finset.sum_eq_zero fun Mr _ => ?_
        have hst : seamTailProb c (e8 (m2, Mr)) = 0 := by
          simp only [seamTailProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, hs3]
          refine Finset.sum_eq_zero fun s' _ => by rw [if_neg (fun h => hne (congrArg Prod.snd h)), zero_mul]
        rw [hst, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpeel, hpeel]
    have hidx : ∀ Mr : Fin 7 → Fin 32 × Fin 32,
        (fun j : Fin (10 - b_post) =>
          (Fin.cons ((0 : Fin 32), (0 : Fin 32)) Mr : Fin 8 → Fin 32 × Fin 32) ⟨b_post - 2 + j.val, by have := j.isLt; omega⟩) =
        fun (j : Fin (10 - b_post)) => Mr ⟨b_post - 3 + j.val, by have := j.isLt; omega⟩ := by
      intro Mr; funext j
      have hsucc : (⟨b_post - 2 + j.val, by have := j.isLt; omega⟩ : Fin 8) =
          Fin.succ ⟨b_post - 3 + j.val, by have := j.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hsucc, Fin.cons_succ]
    simp_rw [hidx]
    by_cases hb3 : b_pre ≤ 3
    · let mr0 : Fin 7 → Fin 32 × Fin 32 := fun _ => (0, 0)
      have hconst : ∀ Mr, F_c (Fin.cons (0, 0) Mr) = F_c (Fin.cons (0, 0) mr0) := by
        intro Mr
        refine hGpre_dep _ _ fun b hb => ?_
        simp only [cons2Trace]; split_ifs with h0 h1
        · rfl
        · rfl
        · have hb2 : b.val = 2 := by omega
          have hidx0 : (⟨b.val - 2, by omega⟩ : Fin 8) = 0 := Fin.ext (by simp [hb2])
          rw [hidx0, Fin.cons_zero, Fin.cons_zero]
      simp_rw [hconst]
      have hsum1 : ∑ Mr : Fin 7 → Fin 32 × Fin 32, ringTailProb 6 s3 Mr = 1 := by
        have h := chainEval_34_eq_ringBlocks s3 (fun _ => (1 : ℚ))
        simp only [mul_one] at h; rw [← h]; exact chainEval_const_one 34 0 (.ofR s3)
      rw [← Finset.sum_mul, hsum1, one_mul]
      have hL : (∑ Mr : Fin 7 → Fin 32 × Fin 32,
          ringTailProb 6 s3 Mr * (F_c (Fin.cons (0, 0) mr0) * G_suf (fun j => Mr ⟨b_post - 3 + j.val, by omega⟩))) =
          F_c (Fin.cons (0, 0) mr0) * ∑ Mr : Fin 7 → Fin 32 × Fin 32,
            ringTailProb 6 s3 Mr * G_suf (fun j => Mr ⟨b_post - 3 + j.val, by omega⟩) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hL]
      refine mul_le_mul_of_nonneg_left ?_ (hFc_nn _)
      let s_skip := b_post - 3
      have htot : s_skip + kTail = 6 := by omega
      let e7 : (Fin (s_skip + kTail + 1) → Fin 32 × Fin 32) ≃ (Fin 7 → Fin 32 × Fin 32) :=
        { toFun := fun M i => M ⟨i.val, by omega⟩
          invFun := fun M i => M ⟨i.val, by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← e7.sum_comp]
      have hrt : ∀ M, ringTailProb 6 s3 (e7 M) = ringTailProb (s_skip + kTail) s3 M := fun M => by
        rw [ringTailProb_cast_loc htot.symm]; rfl
      simp_rw [hrt]
      let G' : (Fin (kTail + 1) → Fin 32 × Fin 32) → ℚ := fun M' => G_suf (fun j => M' ⟨j.val, by omega⟩)
      have hskip := ringTailProb_skip_le_mix s_skip kTail s3 (3 / 1024)
        (Or.inr (Or.inl ⟨by omega, hmax, le_rfl⟩)) (by norm_num) G' (fun _ => hGsuf_nn _)
        (fun M1 M2 hM => hGsuf_mono _ _ fun j => hM _)
      refine hskip.trans (le_of_eq ?_)
      let eK : (Fin (10 - b_post) → Fin 32 × Fin 32) ≃ (Fin (kTail + 1) → Fin 32 × Fin 32) :=
        { toFun := fun M j => M ⟨j.val, by omega⟩
          invFun := fun M j => M ⟨j.val, by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← eK.sum_comp]; rfl
    · let s_pre := b_pre - 3
      let s_skip := b_post - b_pre
      have htot : s_pre + s_skip + kTail = 6 := by omega
      let e7 : (Fin (s_pre + s_skip + kTail + 1) → Fin 32 × Fin 32) ≃ (Fin 7 → Fin 32 × Fin 32) :=
        { toFun := fun M i => M ⟨i.val, by omega⟩
          invFun := fun M i => M ⟨i.val, by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← e7.sum_comp, ← e7.sum_comp]
      have hrt : ∀ M, ringTailProb 6 s3 (e7 M) = ringTailProb (s_pre + s_skip + kTail) s3 M := fun M => by
        rw [ringTailProb_cast_loc htot.symm]; rfl
      simp_rw [hrt]
      have hidx7 : ∀ M : Fin (s_pre + s_skip + kTail + 1) → Fin 32 × Fin 32,
          (fun j : Fin (10 - b_post) => e7 M ⟨b_post - 3 + j.val, by have := j.isLt; omega⟩) =
          fun j => M ⟨s_pre + s_skip + j.val, by have := j.isLt; omega⟩ := by
        intro M; funext j; exact congrArg M (Fin.ext (by dsimp only [e7]; omega))
      simp_rw [hidx7]
      refine hring_gen s_pre s_skip (by omega) s3 (fun M => F_c (Fin.cons (0, 0) (e7 M))) (fun _ => hFc_nn _)
        fun M1 M2 hM => ?_
      refine hGpre_dep _ _ fun b hb => ?_
      simp only [cons2Trace]; split_ifs with h0 h1
      · rfl
      · rfl
      · by_cases hb2 : b.val = 2
        · have hidx0 : (⟨b.val - 2, by omega⟩ : Fin 8) = 0 := Fin.ext (by simp [hb2])
          rw [hidx0, Fin.cons_zero, Fin.cons_zero]
        · have hsucc : (⟨b.val - 2, by omega⟩ : Fin 8) = Fin.succ ⟨b.val - 3, by omega⟩ := Fin.ext (by simp; omega)
          rw [hsucc, Fin.cons_succ, Fin.cons_succ]
          exact hM ⟨b.val - 3, by omega⟩ (by dsimp only; omega)
  fin_cases c
  · exact hact .W2 (fun _ => rfl)
  · exact hact .W1_a (fun _ => rfl)
  · exact hact .W1_b (fun _ => rfl)
  · exact hact .W1_b (fun _ => rfl)
  · exact hact .W1_b (fun _ => rfl)
  · exact hdet .W2 rstateLe_w2_max (fun _ => rfl)
  · exact hdet .W1_a (rstateLe_trans rstateLe_w1a_w1W rstateLe_w1W_max) (fun _ => rfl)
  · exact hdet .W1_b (rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_max) (fun _ => rfl)
  · exact hdet .W1_b (rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_max) (fun _ => rfl)
  · exact hdet .W1_b (rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_max) (fun _ => rfl)
  · exact hdet .W1_b (rstateLe_trans rstateLe_w1b_w1W rstateLe_w1W_max) (fun _ => rfl)
  · exact hact .ON_0 (fun _ => rfl)

/-! ### Section 2. `ON_0` Zero-Hit-Below-10 & `≤ hMAX` Cascade Lemma -/

private theorem code_pos_modEq_sibling (r : Route) {l : ℕ} (hl : 10 ≤ l) :
    2 ^ (l - 10 + 1) * r.sibling l ≡
      2 * (code 0 (11 + (l - 10)) r).val + (!r.branch l).toNat [MOD RING_M] := by
  let t := l - 10
  have hl_eq : l = 10 + t := by omega
  have hsib : r.sibling l = (r.index l + (!r.branch l).toNat * combRing.X l) % RING_M := by
    rw [Route.sibling, child, if_neg (by omega : ¬ l < 10), xC]
  have h1 : 2 ^ (t + 1) * r.sibling l ≡
      2 ^ (t + 1) * (r.index l + (!r.branch l).toNat * combRing.X l) [MOD RING_M] := by
    rw [hsib]; exact (Nat.mod_modEq _ _).mul_left _
  have h2 : 2 ^ (t + 1) * (r.index l + (!r.branch l).toNat * combRing.X l) =
      2 * (2 ^ t * r.index (10 + t)) + (!r.branch l).toNat * (2 ^ (t + 1) * combRing.X (10 + t)) := by
    rw [← hl_eq, pow_succ']; ring
  have hcp := (code_pos r t).mul_left 2
  have hx : 2 ^ (t + 1) * combRing.X (10 + t) ≡ 1 [MOD RING_M] := by
    rw [xC]; exact scale_x t
  have h3 : 2 * (2 ^ t * r.index (10 + t)) + (!r.branch l).toNat * (2 ^ (t + 1) * combRing.X (10 + t)) ≡
      2 * (code 0 (11 + t) r).val + (!r.branch l).toNat [MOD RING_M] := by
    simpa only [mul_one] using hcp.symm.add (hx.mul_left (!r.branch l).toNat)
  exact h1.trans (h2 ▸ h3)

/-- **`ON_0` Zero-Hit-Below-10 Theorem (`on0_no_hit_trees9`)**:
If `10 ≤ l`, `d ≤ 9`, `s ≤ 2^d`, `l + d ≤ 49`, and `h.index l = r.index l`, then `h` CANNOT hit
`slot (l + d) (r.sibling (l - 1)) s`! -/
theorem on0_no_hit_trees9 (h r : Route) {l d s : ℕ}
    (hl10 : 10 ≤ l) (hd9 : d ≤ 9) (hs : s ≤ 2 ^ d) (_hl49 : l + d ≤ 49)
    (hon : h.index l = r.index l) :
    h.index (l + d) ≠ slot (l + d) (r.sibling (l - 1)) s := by
  intro heq
  let t := l - 10
  have hl_eq : l = 10 + t := by omega
  have hld_eq : l + d = 10 + (t + d) := by omega
  have hsc := slot_code h (t + d) (r.sibling (l - 1)) s (by rwa [← hld_eq])
  let B_h := (code 0 (11 + t + d) h).val % 2 ^ d
  have hBh_lt : B_h < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hcode_h : (code 0 (11 + (t + d)) h).val = 2 ^ d * (code 0 (11 + t) h).val + B_h := by
    have ht := Nat.mod_add_div (code 0 (11 + t + d) h).val (2 ^ d)
    rw [code_trunc, add_comm] at ht
    rw [← Nat.add_assoc]; exact ht.symm
  have hcp_h : 2 * (code 0 (11 + (t + d)) h).val + 1 ≡
      2 ^ (t + d + 1) * r.index l + (2 * B_h + 1) [MOD RING_M] := by
    rw [hcode_h]
    have h1 := ((code_pos h t).mul_left (2 ^ (d + 1))).add_right (2 * B_h + 1)
    rw [← hl_eq, hon] at h1
    have hL : 2 * (2 ^ d * (code 0 (11 + t) h).val + B_h) + 1 =
        2 ^ (d + 1) * (code 0 (11 + t) h).val + (2 * B_h + 1) := by rw [pow_succ']; ring
    have hR : 2 ^ (d + 1) * (2 ^ t * r.index l) + (2 * B_h + 1) =
        2 ^ (t + d + 1) * r.index l + (2 * B_h + 1) := by
      rw [show t + d + 1 = (d + 1) + t by omega, pow_add]; ring
    rw [hL, ← hR]; exact h1
  have hrel :
      (r.branch (l - 1) = false →
        2 ^ (t + d + 1) * r.sibling (l - 1) ≡ 2 ^ (t + d + 1) * r.index l + 2 ^ (d + 1) [MOD RING_M]) ∧
      (r.branch (l - 1) = true →
        2 ^ (t + d + 1) * r.index l ≡ 2 ^ (t + d + 1) * r.sibling (l - 1) + 2 ^ (d + 1) [MOD RING_M]) := by
    have hcs := coord_sibling_sub_index_modEq r (l - 1)
    have hlm1 : l - 1 + 1 = l := by omega
    rw [hlm1, coord_eq_self_of_ge10 hl10, coord_eq_self_of_ge10 hl10] at hcs
    have hX : 2 ^ (t + 1) * X (l - 1) ≡ 2 [MOD RING_M] := by
      by_cases hl10' : l = 10
      · subst hl10'
        have ht0 : t = 0 := rfl
        have hx9 : X 9 = 1 := rfl
        rw [ht0, hx9]; rfl
      · have hxl : X (l - 1) ≡ 2 * X l [MOD RING_M] := by
          rw [← xA, ← xA, ← geom.X_halving (l - 1), hlm1]
          exact Nat.mod_modEq _ _
        have h1 := hxl.mul_left (2 ^ (t + 1))
        have h2 : 2 ^ (t + 1) * (2 * X l) = 2 * (2 ^ (t + 1) * X (10 + t)) := by rw [← hl_eq]; ring
        rw [h2] at h1
        exact h1.trans (by simpa only [mul_one] using (scale_x t).mul_left 2)
    have hXd : 2 ^ (t + d + 1) * X (l - 1) ≡ 2 ^ (d + 1) [MOD RING_M] := by
      have h1 := hX.mul_left (2 ^ d)
      have hL : 2 ^ d * (2 ^ (t + 1) * X (l - 1)) = 2 ^ (t + d + 1) * X (l - 1) := by
        rw [show t + d + 1 = d + (t + 1) by omega, pow_add]; ring
      have hR : 2 ^ d * 2 = 2 ^ (d + 1) := by rw [pow_succ]
      rwa [hL, hR] at h1
    have hcs_z : ∀ (a b : ℕ), (a : ℤ) ≡ (b : ℤ) [ZMOD (RING_M : ℤ)] → a ≡ b [MOD RING_M] := by
      intro a b hab; unfold Int.ModEq at hab
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hab; exact Int.ofNat_inj.mp hab
    constructor
    · intro hbf
      rw [hbf] at hcs; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hcs
      have hadd := hcs.add (Int.ModEq.refl (r.index l : ℤ))
      rw [sub_add_cancel, add_comm] at hadd
      have hnat : r.sibling (l - 1) ≡ r.index l + X (l - 1) [MOD RING_M] :=
        hcs_z _ _ (by push_cast; exact hadd)
      have hm := hnat.mul_left (2 ^ (t + d + 1))
      rw [mul_add] at hm
      exact hm.trans (hXd.add_left _)
    · intro hbt
      rw [hbt] at hcs; simp only [↓reduceIte] at hcs
      have hstep : (r.sibling (l - 1) : ℤ) + (X (l - 1) : ℤ) ≡ (r.index l : ℤ) [ZMOD (RING_M : ℤ)] := by
        have h1 := hcs.add (Int.ModEq.refl ((r.index l : ℤ) + (X (l - 1) : ℤ)))
        have hL1 : (r.sibling (l - 1) : ℤ) - (r.index l : ℤ) + ((r.index l : ℤ) + (X (l - 1) : ℤ)) =
            (r.sibling (l - 1) : ℤ) + (X (l - 1) : ℤ) := by ring
        have hR1 : -1 * (X (l - 1) : ℤ) + ((r.index l : ℤ) + (X (l - 1) : ℤ)) = (r.index l : ℤ) := by ring
        rwa [hL1, hR1] at h1
      have hnat : r.index l ≡ r.sibling (l - 1) + X (l - 1) [MOD RING_M] :=
        hcs_z _ _ (by push_cast; exact hstep.symm)
      have hm := hnat.mul_left (2 ^ (t + d + 1))
      rw [mul_add] at hm
      exact hm.trans (hXd.add_left _)
  have hpow9 : 2 ^ d ≤ 512 := (Nat.pow_le_pow_right (by decide) hd9).trans_eq (by decide)
  have hpow10 : 2 ^ (d + 1) ≤ 1024 := by rw [pow_succ']; omega
  have hM : RING_M = 2203 := rfl
  cases hbr : r.branch (l - 1)
  · have hr := (hrel.1 hbr).add_right (2 * s)
    have hcomb := hcp_h.symm.trans (hsc.trans hr)
    rw [Nat.add_assoc (2 ^ (t + d + 1) * r.index l)] at hcomb
    have hcan := (Nat.ModEq.refl (2 ^ (t + d + 1) * r.index l)).add_left_cancel hcomb
    have heq_nat := hcan.eq_of_lt_of_lt (by rw [hM]; omega) (by rw [hM]; omega)
    have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    omega
  · have hr := (hrel.2 hbr).add_right (2 * B_h + 1)
    have hcomb := (hcp_h.trans hr).symm.trans hsc
    rw [Nat.add_assoc (2 ^ (t + d + 1) * r.sibling (l - 1))] at hcomb
    have hcan := (Nat.ModEq.refl (2 ^ (t + d + 1) * r.sibling (l - 1))).add_left_cancel hcomb
    have heq_nat := hcan.eq_of_lt_of_lt (by rw [hM]; omega) (by rw [hM]; omega)
    have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    omega

/-- **Block-Boundary `ON_0` Zero-Hit Lemma (`on0_slot_hit_zero_le9`)**:
If `10 ≤ l₀`, `l = l₀ + u + 1`, `u + 1 + d ≤ 9`, `s ≤ 2^d`, `l + d ≤ 49`, and `h.index l₀ = r.index l₀`,
then `h` CANNOT hit `slot (l + d) (r.sibling (l - 1)) s`! -/
theorem on0_slot_hit_zero_le9 (h r : Route) {l₀ u d s : ℕ}
    (hl0 : 10 ≤ l₀) (hud9 : u + 1 + d ≤ 9) (hs : s ≤ 2 ^ d) (_hl49 : l₀ + u + 1 + d ≤ 49)
    (hon : h.index l₀ = r.index l₀) :
    h.index (l₀ + u + 1 + d) ≠ slot (l₀ + u + 1 + d) (r.sibling (l₀ + u)) s := by
  intro heq
  let t₀ := l₀ - 10
  let k := u + 1 + d
  have hl0_eq : l₀ = 10 + t₀ := by omega
  have hld_eq : l₀ + u + 1 + d = 10 + (t₀ + k) := by omega
  have hsc := slot_code h (t₀ + k) (r.sibling (l₀ + u)) s (by rwa [← hld_eq])
  let B_h := (code 0 (11 + t₀ + k) h).val % 2 ^ k
  have hBh_lt : B_h < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hcode_h : (code 0 (11 + (t₀ + k)) h).val = 2 ^ k * (code 0 (11 + t₀) h).val + B_h := by
    have ht := Nat.mod_add_div (code 0 (11 + t₀ + k) h).val (2 ^ k)
    rw [code_trunc, add_comm] at ht; rw [← Nat.add_assoc]; exact ht.symm
  have hc_eq : (code 0 (11 + t₀) h).val ≡ (code 0 (11 + t₀) r).val [MOD RING_M] := by
    have h1 := code_pos h t₀
    have h2 := code_pos r t₀
    rw [← hl0_eq, hon, hl0_eq] at h1
    exact h1.trans h2.symm
  have hLHS : 2 * (code 0 (11 + (t₀ + k)) h).val + 1 ≡
      2 ^ (k + 1) * (code 0 (11 + t₀) r).val + (2 * B_h + 1) [MOD RING_M] := by
    rw [hcode_h]
    have hL : 2 * (2 ^ k * (code 0 (11 + t₀) h).val + B_h) + 1 =
        2 ^ (k + 1) * (code 0 (11 + t₀) h).val + (2 * B_h + 1) := by rw [pow_succ']; ring
    rw [hL]
    exact (hc_eq.mul_left (2 ^ (k + 1))).add_right (2 * B_h + 1)
  let B_r := (code 0 (11 + t₀ + u) r).val % 2 ^ u
  have hBr_lt : B_r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos u)
  have hcode_r : (code 0 (11 + (t₀ + u)) r).val = 2 ^ u * (code 0 (11 + t₀) r).val + B_r := by
    have ht := Nat.mod_add_div (code 0 (11 + t₀ + u) r).val (2 ^ u)
    rw [code_trunc, add_comm] at ht; rw [← Nat.add_assoc]; exact ht.symm
  let B_s := 2 * B_r + (!r.branch (l₀ + u)).toNat
  have hBs_lt : B_s < 2 ^ (u + 1) := by
    have hb : (!r.branch (l₀ + u)).toNat ≤ 1 := by cases r.branch (l₀ + u) <;> decide
    rw [pow_succ']; omega
  have hsib_mod : 2 ^ (t₀ + u + 1) * r.sibling (l₀ + u) ≡
      2 ^ (u + 1) * (code 0 (11 + t₀) r).val + B_s [MOD RING_M] := by
    have h0 := code_pos_modEq_sibling r (l := l₀ + u) (by omega)
    have hsub : l₀ + u - 10 = t₀ + u := by omega
    rw [hsub, hcode_r] at h0
    have hR : 2 * (2 ^ u * (code 0 (11 + t₀) r).val + B_r) + (!r.branch (l₀ + u)).toNat =
        2 ^ (u + 1) * (code 0 (11 + t₀) r).val + B_s := by dsimp only [B_s]; rw [pow_succ']; ring
    rwa [hR] at h0
  have hRHS : 2 ^ (t₀ + k + 1) * r.sibling (l₀ + u) + 2 * s ≡
      2 ^ (k + 1) * (code 0 (11 + t₀) r).val + (2 ^ (d + 1) * B_s + 2 * s) [MOD RING_M] := by
    have h1 := (hsib_mod.mul_left (2 ^ (d + 1))).add_right (2 * s)
    have hL : 2 ^ (d + 1) * (2 ^ (t₀ + u + 1) * r.sibling (l₀ + u)) + 2 * s =
        2 ^ (t₀ + k + 1) * r.sibling (l₀ + u) + 2 * s := by
      rw [show t₀ + k + 1 = (d + 1) + (t₀ + u + 1) by omega, pow_add]; ring
    have hR : 2 ^ (d + 1) * (2 ^ (u + 1) * (code 0 (11 + t₀) r).val + B_s) + 2 * s =
        2 ^ (k + 1) * (code 0 (11 + t₀) r).val + (2 ^ (d + 1) * B_s + 2 * s) := by
      rw [show k + 1 = (d + 1) + (u + 1) by omega, pow_add]; ring
    rwa [hL, hR] at h1
  have hcomb := hLHS.symm.trans (hsc.trans hRHS)
  have hcan := (Nat.ModEq.refl (2 ^ (k + 1) * (code 0 (11 + t₀) r).val)).add_left_cancel hcomb
  have hpow_k : 2 ^ k ≤ 512 := (Nat.pow_le_pow_right (by decide) hud9).trans_eq (by decide)
  have hpow_k1 : 2 ^ (k + 1) ≤ 1024 := by rw [pow_succ']; omega
  have hR_le : 2 ^ (d + 1) * B_s + 2 * s ≤ 2 ^ (k + 1) := by
    have h1 : 2 ^ (d + 1) * B_s ≤ 2 ^ (d + 1) * (2 ^ (u + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * s ≤ 2 ^ (d + 1) := by rw [pow_succ']; omega
    have hprod : 2 ^ (d + 1) * (2 ^ (u + 1) - 1) + 2 ^ (d + 1) = 2 ^ (k + 1) := by
      have hp : 1 ≤ 2 ^ (u + 1) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp),
        ← pow_add, show (d + 1) + (u + 1) = k + 1 by omega]
    omega
  have hM : RING_M = 2203 := rfl
  have heq_nat := hcan.eq_of_lt_of_lt (by rw [hM]; omega) (by rw [hM]; omega)
  have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
  have hodd : (2 * B_h + 1) % 2 = 1 := by omega
  have heven : (2 ^ (d + 1) * B_s + 2 * s) % 2 = 0 := by rw [hp2, mul_assoc]; omega
  rw [heq_nat] at hodd
  omega

/-- **Block-Boundary `ON_0` Slot-Hit Bound (`on0_slot_hit_le`)**:
Conditioned on ANY `(5*b + 1)`-bit prefix event `E` with `h.index (5*b) = r.index (5*b)` (`2 ≤ b`):
- If `u + 1 + d ≤ 9`: `pCard (E ∧ pays (5*b + u + 1) (r.sibling (5*b + u)) (d, s)) = 0`!
- If `u + 1 + d ≥ 10`: `pCard (E ∧ pays ...) ≤ (1 / 1024) * pCard E ≤ hMAX * pCard E`! -/
theorem on0_slot_hit_le (p : Pos) (r : Route) {b u d s : ℕ}
    (hb : 2 ≤ b) (hs : s ≤ 2 ^ d) (hl49 : 5 * b + u + 1 + d ≤ 49)
    (E : PathID → Prop)
    (hEpre : ∀ a1 a2, (splitPath (5 * b + 1) (by omega) a1).1 = (splitPath (5 * b + 1) (by omega) a2).1 → (E a1 ↔ E a2))
    (hEon : ∀ a, E a → (pathOf p a).index (5 * b) = r.index (5 * b)) :
    (pCard (fun a => E a ∧
        (pathOf p a).index (5 * b + u + 1 + d) = slot (5 * b + u + 1 + d) (r.sibling (5 * b + u)) s) : ℚ) ≤
      (if u + 1 + d ≤ 9 then 0 else (1 / 1024 : ℚ)) * (pCard E : ℚ) := by
  by_cases hud9 : u + 1 + d ≤ 9
  · rw [if_pos hud9, zero_mul]
    have hemp : pFinset (fun a => E a ∧
        (pathOf p a).index (5 * b + u + 1 + d) = slot (5 * b + u + 1 + d) (r.sibling (5 * b + u)) s) = ∅ := by
      ext a; simp only [mem_pFinset, Finset.notMem_empty, iff_false]
      rintro ⟨hEa, hhit⟩
      exact on0_slot_hit_zero_le9 (pathOf p a) r (by omega) hud9 hs hl49 (hEon a hEa) hhit
    rw [pCard_def, hemp, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hud9]
    let M_post := 5 * b + u + 1 + d
    let v := slot M_post (r.sibling (5 * b + u)) s
    have hv : v < RING_M := prev_lt M_post _
    let y : ℤ := ((v : ℤ) - (r.index M_post : ℤ)) * (geom.Xinv M_post : ℤ)
    have heqv : pCard (fun a => E a ∧ (pathOf p a).index M_post = v) =
        pCard (fun a => E a ∧ delta (pathOf p a) r M_post = y % (RING_M : ℤ)) :=
      pCard_ext fun a => and_congr_right fun _ => index_eq_iff_delta_ring (pathOf p a) r (by omega) hv
    rw [heqv]
    exact pCard_E_and_atTarget_le_inv1024 p r (M := 5 * b) (M_post := M_post)
      (by omega) hl49 0 y E hEpre (fun a hEa => by simpa only [Int.zero_emod] using (delta_zero _ _ _).mpr (hEon a hEa))

/-! ### Section 3. First-Hit Ring Domination, Pre/Suf Decoupling, & Tight Weighted `deep` Bound -/

/-! #### 3a. Single-Donor First-Hit Ring Domination (`firstHitFactor`, `single_layer_dom_firstHit_ring_onP`) -/

private theorem uOf_add_eq (M k : ℕ) : uOf (M + k) = Nat.iterate nextU k (uOf M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M + (k + 1) = (M + k) + 1 by omega, ← nextU_uOf (M + k), ih, Function.iterate_succ_apply']

private theorem chainEval_const (rem : ℕ) (u : Fin 5) (st : StepState) (c : ℚ) :
    chainEval rem u st (fun _ _ => c) = c := by
  have h1 := chainEval_const_one rem u st
  have hmul : ∀ n u st, chainEval n u st (fun _ _ => c) = c * chainEval n u st (fun _ _ => 1) := by
    intro n; induction n with
    | zero => intro _ _ ; simp [chainEval]
    | succ n ih =>
      intro u st; simp only [chainEval]
      have hlin : ∀ (s : StepState) (G : StepState → Bool → Bool → ℚ),
          stepEval u s (fun s' a b => c * G s' a b) = c * stepEval u s G := by
        intro s G; cases s with
        | ofR r => cases r <;> simp [stepEval, collapseEval, sandwichEval] <;> ring
        | C2_0a => simp [stepEval]
        | C2_0b => simp [stepEval]
        | C2_W  => simp [stepEval, collapseEval]; ring
        | C4_0  => simp [stepEval]
        | C4_IN => simp [stepEval, collapseEval]; ring
      simp_rw [ih]; exact hlin st _
  rw [hmul, h1, mul_one]

private theorem stepLe_to_onP : ∀ st : StepState, StepLe st (.ofR .ON_P)
  | .ofR r => rstateLe_onP r
  | .C2_0a => stepLe_c20a_onP
  | .C2_0b => stepLe_c20b_onP
  | .C2_W  => stepLe_trans stepLe_c2W_max rstateLe_max_onP
  | .C4_0  => stepLe_c40_onP
  | .C4_IN => stepLe_c4IN_onP

private theorem chainEval_padFalse_le_two_pow_onP :
    ∀ (k rem : ℕ) (hk : k ≤ rem) (u : Fin 5)
      (G : (Fin rem → Bool × Bool) → Bool → ℚ), MonoG rem G →
      chainEval (rem - k) (Nat.iterate nextU k u) (.ofR .ON_P)
        (fun tr stF => G (padFalseTrace k rem hk tr) (isOn stF)) ≤
      (2 : ℚ) ^ k * chainEval rem u (.ofR .ON_P) (fun tr stF => G tr (isOn stF))
  | 0, rem, hk, u, G, _ => by
      simp only [Nat.sub_zero, Function.iterate_zero, id_eq, pow_zero, one_mul]
      refine le_of_eq (congrArg (chainEval rem u (.ofR .ON_P)) ?_)
      funext tr stF
      exact congrFun (congrArg G (funext fun i => by simp [padFalseTrace])) (isOn stF)
  | k + 1, rem, hk, u, G, hG => by
      cases rem with
      | zero => omega
      | succ rem' =>
        have hk' : k ≤ rem' := by omega
        let G' : (Fin rem' → Bool × Bool) → Bool → ℚ :=
          fun tr b => G (Fin.cons (false, false) tr) b
        have hG' : MonoG rem' G' := monoG_cons hG false false
        have hih := chainEval_padFalse_le_two_pow_onP k rem' hk' (nextU u) G' hG'
        have hiter : Nat.iterate nextU (k + 1) u = Nat.iterate nextU k (nextU u) :=
          Function.iterate_succ_apply nextU k u
        have hsub : rem' + 1 - (k + 1) = rem' - k := Nat.add_sub_add_right rem' 1 k
        have hL_eq :
            chainEval (rem' + 1 - (k + 1)) (Nat.iterate nextU (k + 1) u) (.ofR .ON_P)
              (fun tr stF => G (padFalseTrace (k + 1) (rem' + 1) hk tr) (isOn stF)) =
            chainEval (rem' - k) (Nat.iterate nextU k (nextU u)) (.ofR .ON_P)
              (fun tr stF => G' (padFalseTrace k rem' hk' tr) (isOn stF)) := by
          rw [chainEval_cast_eq hsub, hiter]
          refine congrArg (chainEval (rem' - k) (Nat.iterate nextU k (nextU u)) (.ofR .ON_P)) ?_
          funext tr stF; dsimp only [G']; congr 1; funext i
          refine Fin.cases ?_ ?_ i
          · simp [padFalseTrace]
          · intro j; simp only [Fin.cons_succ, padFalseTrace, Fin.val_succ]
            by_cases hj : j.val < k
            · rw [dif_pos (by omega), dif_pos hj]
            · rw [dif_neg (by omega), dif_neg hj]; congr 1; apply Fin.ext; dsimp only; omega
        have hstep :
            chainEval rem' (nextU u) (.ofR .ON_P) (fun tr stF => G' tr (isOn stF)) ≤
            2 * chainEval (rem' + 1) u (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by
          have hns : nextStepState u (.ofR .ON_P) = .ofR .ON_P := by
            unfold nextStepState; split <;> rfl
          have hunf : chainEval (rem' + 1) u (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) =
              (1 / 2 : ℚ) * chainEval rem' (nextU u) (.ofR .ON_P)
                (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) +
              (1 / 2 : ℚ) * chainEval rem' (nextU u) (nextStepState u (.ofR .MAX))
                (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) := by
            simp only [chainEval, stepEval, hns]
          have hnn2 : 0 ≤ chainEval rem' (nextU u) (nextStepState u (.ofR .MAX))
              (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) :=
            chainEval_nonneg rem' _ _ fun _ _ => hG.1 _ _
          have hmono1 :
              chainEval rem' (nextU u) (.ofR .ON_P) (fun rest stF => G' rest (isOn stF)) ≤
              chainEval rem' (nextU u) (.ofR .ON_P)
                (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) :=
            chainEval_mono_fun rem' _ _ fun rest stF =>
              hG.2 _ _ _ _ (traceLe_cons ⟨id, fun h => Bool.noConfusion h⟩ (traceLe_refl rest)) id
          rw [hunf]; linarith
        rw [hL_eq, pow_succ]
        calc chainEval (rem' - k) (Nat.iterate nextU k (nextU u)) (.ofR .ON_P)
                (fun tr stF => G' (padFalseTrace k rem' hk' tr) (isOn stF))
            ≤ (2 : ℚ) ^ k * chainEval rem' (nextU u) (.ofR .ON_P) (fun tr stF => G' tr (isOn stF)) := hih
          _ ≤ (2 : ℚ) ^ k * (2 * chainEval (rem' + 1) u (.ofR .ON_P) (fun tr stF => G tr (isOn stF))) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (2 : ℚ) ^ k * 2 * chainEval (rem' + 1) u (.ofR .ON_P) (fun tr stF => G tr (isOn stF)) := by ring

private theorem chainEval_padFalse_le_max_pow :
    ∀ (k rem : ℕ) (hk : k ≤ rem) (u : Fin 5)
      (G : (Fin rem → Bool × Bool) → Bool → ℚ), MonoG rem G →
      chainEval (rem - k) (Nat.iterate nextU k u) (.ofR .MAX)
        (fun tr stF => G (padFalseTrace k rem hk tr) (isOn stF)) ≤
      (256 / 255 : ℚ) ^ k * chainEval rem u (.ofR .MAX) (fun tr stF => G tr (isOn stF))
  | 0, rem, hk, u, G, _ => by
      simp only [Nat.sub_zero, Function.iterate_zero, id_eq, pow_zero, one_mul]
      refine le_of_eq (congrArg (chainEval rem u (.ofR .MAX)) ?_)
      funext tr stF
      exact congrFun (congrArg G (funext fun i => by simp [padFalseTrace])) (isOn stF)
  | k + 1, rem, hk, u, G, hG => by
      cases rem with
      | zero => omega
      | succ rem' =>
        have hk' : k ≤ rem' := by omega
        let G' : (Fin rem' → Bool × Bool) → Bool → ℚ :=
          fun tr b => G (Fin.cons (false, false) tr) b
        have hG' : MonoG rem' G' := monoG_cons hG false false
        have hih := chainEval_padFalse_le_max_pow k rem' hk' (nextU u) G' hG'
        have hiter : Nat.iterate nextU (k + 1) u = Nat.iterate nextU k (nextU u) :=
          Function.iterate_succ_apply nextU k u
        have hsub : rem' + 1 - (k + 1) = rem' - k := Nat.add_sub_add_right rem' 1 k
        have hL_eq :
            chainEval (rem' + 1 - (k + 1)) (Nat.iterate nextU (k + 1) u) (.ofR .MAX)
              (fun tr stF => G (padFalseTrace (k + 1) (rem' + 1) hk tr) (isOn stF)) =
            chainEval (rem' - k) (Nat.iterate nextU k (nextU u)) (.ofR .MAX)
              (fun tr stF => G' (padFalseTrace k rem' hk' tr) (isOn stF)) := by
          rw [chainEval_cast_eq hsub, hiter]
          refine congrArg (chainEval (rem' - k) (Nat.iterate nextU k (nextU u)) (.ofR .MAX)) ?_
          funext tr stF; dsimp only [G']; congr 1; funext i
          refine Fin.cases ?_ ?_ i
          · simp [padFalseTrace]
          · intro j; simp only [Fin.cons_succ, padFalseTrace, Fin.val_succ]
            by_cases hj : j.val < k
            · rw [dif_pos (by omega), dif_pos hj]
            · rw [dif_neg (by omega), dif_neg hj]; congr 1; apply Fin.ext; dsimp only; omega
        have hstep :
            chainEval rem' (nextU u) (.ofR .MAX) (fun tr stF => G' tr (isOn stF)) ≤
            (256 / 255 : ℚ) * chainEval (rem' + 1) u (.ofR .MAX) (fun tr stF => G tr (isOn stF)) := by
          have hns : nextStepState u (.ofR .MAX) = .ofR .MAX := by
            unfold nextStepState; split <;> rfl
          have hunf : chainEval (rem' + 1) u (.ofR .MAX) (fun tr stF => G tr (isOn stF)) =
              (hMAX / 2) * chainEval rem' (nextU u) (nextStepState u (.ofR .ON_P))
                (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) +
              (hMAX / 2) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) +
              (hMAX / 2) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) +
              (hMAX / 2) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) +
              (1 - 2 * hMAX) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) := by
            simp only [chainEval, stepEval, collapseEval, hns]
          have hnn1 : 0 ≤ chainEval rem' (nextU u) (nextStepState u (.ofR .ON_P))
              (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) :=
            chainEval_nonneg rem' _ _ fun _ _ => hG.1 _ _
          have hnn2 : 0 ≤ chainEval rem' (nextU u) (.ofR .MAX)
              (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) :=
            chainEval_nonneg rem' _ _ fun _ _ => hG.1 _ _
          have hnn3 : 0 ≤ chainEval rem' (nextU u) (.ofR .MAX)
              (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) :=
            chainEval_nonneg rem' _ _ fun _ _ => hG.1 _ _
          have hnn4 : 0 ≤ chainEval rem' (nextU u) (.ofR .MAX)
              (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) :=
            chainEval_nonneg rem' _ _ fun _ _ => hG.1 _ _
          have hhmax : 1 - 2 * hMAX = 255 / 256 := by unfold hMAX; norm_num
          have hhpos : (0 : ℚ) ≤ hMAX / 2 := by unfold hMAX; norm_num
          rw [hunf]
          have hge : (255 / 256 : ℚ) * chainEval rem' (nextU u) (.ofR .MAX)
              (fun rest stF => G' rest (isOn stF)) ≤
              (hMAX / 2) * chainEval rem' (nextU u) (nextStepState u (.ofR .ON_P))
                (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) +
              (hMAX / 2) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) +
              (hMAX / 2) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (true, false) rest) (isOn stF)) +
              (hMAX / 2) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (false, true) rest) (isOn stF)) +
              (1 - 2 * hMAX) * chainEval rem' (nextU u) (.ofR .MAX)
                (fun rest stF => G (Fin.cons (false, false) rest) (isOn stF)) := by
            rw [hhmax]
            have t1 : 0 ≤ (hMAX / 2) * _ := mul_nonneg hhpos hnn1
            have t2 : 0 ≤ (hMAX / 2) * _ := mul_nonneg hhpos hnn2
            have t3 : 0 ≤ (hMAX / 2) * _ := mul_nonneg hhpos hnn3
            have t4 : 0 ≤ (hMAX / 2) * _ := mul_nonneg hhpos hnn4
            dsimp only [G']; linarith
          linarith
        rw [hL_eq, pow_succ]
        calc chainEval (rem' - k) (Nat.iterate nextU k (nextU u)) (.ofR .MAX)
                (fun tr stF => G' (padFalseTrace k rem' hk' tr) (isOn stF))
            ≤ (256 / 255 : ℚ) ^ k * chainEval rem' (nextU u) (.ofR .MAX) (fun tr stF => G' tr (isOn stF)) := hih
          _ ≤ (256 / 255 : ℚ) ^ k * ((256 / 255 : ℚ) * chainEval (rem' + 1) u (.ofR .MAX) (fun tr stF => G tr (isOn stF))) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (256 / 255 : ℚ) ^ k * (256 / 255 : ℚ) * chainEval (rem' + 1) u (.ofR .MAX) (fun tr stF => G tr (isOn stF)) := by ring

private theorem stepEval_le_const (u : Fin 5) (st : StepState)
    (G : StepState → Bool → Bool → ℚ) (C : ℚ) (hC : ∀ s a b, G s a b ≤ C) :
    stepEval u st G ≤ C := by
  have h1 := stepEval_mono_fun u st hC
  have h2 : stepEval u st (fun _ _ _ => C) = C := by
    simpa [chainEval] using chainEval_const 1 u st C
  linarith

private theorem chainEval_skip_le_onP :
    ∀ (k m : ℕ) (u : Fin 5) (st : StepState)
      (G : (Fin m → Bool × Bool) → Bool → ℚ), MonoG m G →
      chainEval (k + m) u st
        (fun tr stF => G (fun i => tr ⟨k + i.val, by have := i.isLt; omega⟩) (isOn stF)) ≤
      chainEval m (Nat.iterate nextU k u) (.ofR .ON_P) (fun tr stF => G tr (isOn stF))
  | 0, m, u, st, G, hG => by
      rw [chainEval_cast_eq (Nat.zero_add m)]
      simp only [Function.iterate_zero, id_eq]
      have hcongr :
          chainEval m u st (fun tr stF => G (fun i => tr ⟨0 + i.val, by have := i.isLt; omega⟩) (isOn stF)) =
          chainEval m u st (fun tr stF => G tr (isOn stF)) := by
        congr 1; funext tr stF
        exact congrFun (congrArg G (funext fun i => by congr 1; apply Fin.ext; simp)) (isOn stF)
      rw [hcongr]
      exact chainEval_mono m u (fun tr stF => G tr (isOn stF)) (stepLe_to_onP st)
        fun t1 t2 st1 st2 ht hst => hG.2 t1 t2 _ _ ht (isOn_mono hst)
  | k + 1, m, u, st, G, hG => by
      have heq : k + 1 + m = (k + m) + 1 := by omega
      rw [chainEval_cast_eq heq u st]
      simp only [chainEval]
      have hiter : Nat.iterate nextU (k + 1) u = Nat.iterate nextU k (nextU u) :=
        Function.iterate_succ_apply nextU k u
      rw [hiter]
      refine stepEval_le_const u st _ _ fun st' mc mw => ?_
      have hcongr :
          chainEval (k + m) (nextU u) (nextStepState u st')
            (fun rest stF => G (fun i : Fin m =>
              Fin.cons (α := fun _ => Bool × Bool) (mc, mw) rest
                (⟨k + 1 + i.val, by have := i.isLt; omega⟩ : Fin (k + m + 1))) (isOn stF)) =
          chainEval (k + m) (nextU u) (nextStepState u st')
            (fun rest stF => G (fun i : Fin m => rest ⟨k + i.val, by have := i.isLt; omega⟩) (isOn stF)) := by
        congr 1; funext rest stF
        refine congrFun (congrArg G (funext fun i => ?_)) (isOn stF)
        have hsucc : (⟨k + 1 + i.val, by have := i.isLt; omega⟩ : Fin (k + m + 1)) =
            Fin.succ ⟨k + i.val, by have := i.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [hsucc, Fin.cons_succ]
      rw [hcongr]
      exact chainEval_skip_le_onP k m (nextU u) (nextStepState u st') G hG

private theorem pCard_firstHitEvent_le (p : Pos) (r : Route) {M : ℕ}
    {j : Fin 11} (hj10 : j.val < 10) (hMj : M + j.val ≤ 49)
    (u_M : ℤ) (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b)) :
    (pCard (firstHitEvent p r M u_M E j) : ℚ) ≤ (3 / (2 : ℚ) ^ j.val) * (pCard E : ℚ) := by
  have hL : M + 1 ≤ 50 := by omega
  let hit3 : PathID → Prop := fun a =>
    atTargetPath p r M j.val u_M 0 a ∨
    atTargetPath p r M j.val u_M (-1) a ∨
    atTargetPath p r M j.val u_M 1 a
  have hsub : pCard (firstHitEvent p r M u_M E j) ≤ pCard (fun a => E a ∧ hit3 a) := by
    refine pCard_mono fun a ha => ?_
    unfold firstHitEvent at ha; rw [if_pos hj10] at ha
    exact ⟨ha.1, ha.2.2.2⟩
  have hmul := pCard_splitPath_mul (M + 1) hL E hit3 hEpre fun a b hab =>
    or_congr (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M 0)
      (or_congr (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M (-1))
        (atTargetPath_depends_suffix p r (M + 1) hL hab le_rfl u_M 1))
  have hhit_le : pCard hit3 ≤ 3 * 2 ^ (50 - j.val) := by
    have hcov : pFinset hit3 ⊆
        pFinset (atTargetPath p r M j.val u_M 0) ∪
        pFinset (atTargetPath p r M j.val u_M (-1)) ∪
        pFinset (atTargetPath p r M j.val u_M 1) := by
      intro a ha
      rcases mem_pFinset.mp ha with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_pFinset.mpr h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_pFinset.mpr h))
      · exact Finset.mem_union_right _ (mem_pFinset.mpr h)
    have h0 := pCard_atTargetPath_le_small p r (M := M) (i := j.val) hMj (by omega) u_M 0
    have hm := pCard_atTargetPath_le_small p r (M := M) (i := j.val) hMj (by omega) u_M (-1)
    have hp := pCard_atTargetPath_le_small p r (M := M) (i := j.val) hMj (by omega) u_M 1
    simp only [pCard_def] at h0 hm hp ⊢
    have hu1 := Finset.card_union_le (pFinset (atTargetPath p r M j.val u_M 0) ∪
        pFinset (atTargetPath p r M j.val u_M (-1))) (pFinset (atTargetPath p r M j.val u_M 1))
    have hu2 := Finset.card_union_le (pFinset (atTargetPath p r M j.val u_M 0))
        (pFinset (atTargetPath p r M j.val u_M (-1)))
    have hle := Finset.card_le_card hcov
    omega
  have h250 : (2 : ℚ) ^ 50 = (2 : ℚ) ^ j.val * (2 : ℚ) ^ (50 - j.val) := by
    rw [← pow_add]; congr 1; omega
  have hmul_q : (pCard (fun a => E a ∧ hit3 a) : ℚ) * (2 : ℚ) ^ 50 =
      (pCard E : ℚ) * (pCard hit3 : ℚ) := by
    have hq : (pCard (fun a => E a ∧ hit3 a) : ℚ) * ((2 ^ 50 : ℕ) : ℚ) =
        (pCard E : ℚ) * (pCard hit3 : ℚ) := by exact_mod_cast hmul
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hq
  have hhit_q : (pCard hit3 : ℚ) ≤ 3 * (2 : ℚ) ^ (50 - j.val) := by
    have hq : (pCard hit3 : ℚ) ≤ ((3 * 2 ^ (50 - j.val) : ℕ) : ℚ) := by exact_mod_cast hhit_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq
  have hsub_q : (pCard (firstHitEvent p r M u_M E j) : ℚ) ≤ (pCard (fun a => E a ∧ hit3 a) : ℚ) := by
    exact_mod_cast hsub
  have hpos : (0 : ℚ) < (2 : ℚ) ^ 50 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc (pCard (firstHitEvent p r M u_M E j) : ℚ) * (2 : ℚ) ^ 50
      ≤ (pCard (fun a => E a ∧ hit3 a) : ℚ) * (2 : ℚ) ^ 50 :=
        mul_le_mul_of_nonneg_right hsub_q hpos.le
    _ = (pCard E : ℚ) * (pCard hit3 : ℚ) := hmul_q
    _ ≤ (pCard E : ℚ) * (3 * (2 : ℚ) ^ (50 - j.val)) :=
        mul_le_mul_of_nonneg_left hhit_q (Nat.cast_nonneg _)
    _ = (3 / (2 : ℚ) ^ j.val) * (pCard E : ℚ) * (2 : ℚ) ^ 50 := by
        rw [h250]; field_simp

/-- Closed-form multiplicative overhead factor for zero-gap / small-gap (`0 ≤ δ < 10`)
first-hit ring domination at `δ = 5 * b_post - M`. -/
def firstHitFactor (δ : ℕ) : ℚ :=
  (256 / 255 : ℚ) ^ (10 - δ) + ((33 - 3 * δ : ℕ) : ℚ) / (2 : ℚ) ^ δ

theorem firstHitFactor_pos (δ : ℕ) : 0 < firstHitFactor δ := by
  unfold firstHitFactor; positivity

theorem firstHitFactor_antitone {δ₁ δ₂ : ℕ} (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 9) :
    firstHitFactor δ₂ ≤ firstHitFactor δ₁ := by
  unfold firstHitFactor
  refine add_le_add ?_ ?_
  · exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 256 / 255) (by omega)
  · have hnum : ((33 - 3 * δ₂ : ℕ) : ℚ) ≤ ((33 - 3 * δ₁ : ℕ) : ℚ) := by
      exact_mod_cast (show 33 - 3 * δ₂ ≤ 33 - 3 * δ₁ by omega)
    have hden : (2 : ℚ) ^ δ₁ ≤ (2 : ℚ) ^ δ₂ := pow_le_pow_right₀ (by norm_num) h12
    exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-- Block-level wrapper of `single_layer_dom_after10_mix` (`M + 10 ≤ 5 * b_post`, factor `1`,
`mixTailProb (3 / 1024)`). -/
theorem single_layer_dom_after10_ring_mix (p : Pos) (pid : PathID) {M b_post : ℕ}
    (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9) (hgap : M + 10 ≤ 5 * b_post) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) (pathOf p pid) M = u_M % (RING_M : ℤ))
    (G : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ Ms, 0 ≤ G Ms)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
      (pCard E : ℚ) *
        ∑ Ms : Fin (9 - b_post + 1) → Fin 32 × Fin 32,
          mixTailProb (3 / 1024) (9 - b_post) Ms * G Ms := by
  let kTail := 9 - b_post
  let r := pathOf p pid
  have hrem : 5 * b_post + (5 * kTail + 4) = 49 := by omega
  let Gtr : (Fin (5 * kTail + 4) → Bool × Bool) → Bool → ℚ :=
    fun tr b => G (packRingTrace kTail tr b)
  have hGtr : MonoG (5 * kTail + 4) Gtr :=
    ⟨fun _ _ => hG_nn _, fun _ _ _ _ ht hb => hG_mono _ _ fun j => packRingTrace_mono kTail ht hb j⟩
  have hcongr : pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) =
      pSum E (fun a => Gtr (remTrace p r a (5 * b_post) (5 * kTail + 4)) (termOn p r a)) :=
    pSum_congr fun a _ => by
      dsimp only [Gtr]; congr 1; funext j
      exact (packRingTrace_remTrace kTail p pid a b_post (by omega) j).symm
  rw [hcongr]
  have hdom := single_layer_dom_after10_mix p r hgap hrem u_M E hEpre hEdel Gtr hGtr
  have hu0 : uOf (5 * b_post) = 0 := Fin.ext (by simp [uOf])
  rw [hu0, chainEval_eq_sum_ringTailProb kTail .ON_P G,
    chainEval_eq_sum_ringTailProb kTail .MAX G] at hdom
  refine hdom.trans (le_of_eq ?_)
  congr 1
  simp only [mixTailProb, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1021 : (1 : ℚ) - 3 / 1024 = 1021 / 1024 := by norm_num
  rw [h1021]

/-- **Single-Donor Small-Gap / Zero-Gap First-Hit Ring Domination (`single_layer_dom_firstHit_ring_onP`)**:
For ANY `M ≤ 5 * b_post < M + 10` (`δ := 5 * b_post - M < 10`, `2 ≤ b_post ≤ 9`), ANY `(M+1)`-prefix
event `E` fixing `delta M = u_M % RING_M`, and ANY non-negative monotone `G` on blocks `b_post .. 9`:
the conditional expectation of `G` is dominated by `firstHitFactor δ * ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * G Ms`! -/
theorem single_layer_dom_firstHit_ring_onP (p : Pos) (pid : PathID) {M b_post : ℕ}
    (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9) (hM : M ≤ 5 * b_post) (hδ10 : 5 * b_post - M < 10) (u_M : ℤ)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) (pathOf p pid) M = u_M % (RING_M : ℤ))
    (G : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ Ms, 0 ≤ G Ms)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
      (pCard E : ℚ) * firstHitFactor (5 * b_post - M) *
        ∑ Ms : Fin (9 - b_post + 1) → Fin 32 × Fin 32,
          ringTailProb (9 - b_post) .ON_P Ms * G Ms := by
  let r := pathOf p pid
  let kTail := 9 - b_post
  let δ := 5 * b_post - M
  let rem := 49 - M
  let remB := 5 * kTail + 4
  have hremB_eq : rem = δ + remB := by omega
  let Gb : (Fin remB → Bool × Bool) → Bool → ℚ := fun tr b => G (packRingTrace kTail tr b)
  have hGb : MonoG remB Gb :=
    ⟨fun _ _ => hG_nn _, fun _ _ _ _ ht hb => hG_mono _ _ fun j => packRingTrace_mono kTail ht hb j⟩
  let Gtr : (Fin rem → Bool × Bool) → Bool → ℚ :=
    fun tr b => Gb (fun i => tr ⟨δ + i.val, by have := i.isLt; omega⟩) b
  have hGtr : MonoG rem Gtr :=
    ⟨fun _ _ => hGb.1 _ _, fun _ _ _ _ ht hb => hGb.2 _ _ _ _ (fun i => ht _) hb⟩
  let R_onP : ℚ := ∑ Ms : Fin (kTail + 1) → Fin 32 × Fin 32, ringTailProb kTail .ON_P Ms * G Ms
  have hR_eq : R_onP = chainEval remB 0 (.ofR .ON_P) (fun tr stF => Gb tr (isOn stF)) :=
    (chainEval_eq_sum_ringTailProb kTail .ON_P G).symm
  have hR_nn : 0 ≤ R_onP :=
    Finset.sum_nonneg fun Ms _ => mul_nonneg (ringTailProb_nonneg kTail .ON_P Ms) (hG_nn Ms)
  have hcongr : pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) =
      pSum E (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) := by
    refine pSum_congr fun a _ => ?_
    dsimp only [Gtr, Gb]; congr 1; funext j
    have hpack := packRingTrace_remTrace kTail p pid a b_post (by omega) j
    have hslice : (fun i : Fin remB => remTrace p r a M rem ⟨δ + i.val, by have := i.isLt; omega⟩) =
        remTrace p r a (5 * b_post) remB := by
      funext i; unfold remTrace; congr 1; dsimp only [δ]; omega
    rw [hslice]; exact hpack.symm
  rw [hcongr]
  have hsum_part : pSum E (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) =
      ∑ j : Fin 11, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) := by
    unfold pSum
    rw [firstHitEvent_union_eq p r M u_M E, Finset.sum_biUnion]
    intro j1 _ j2 _ hne
    change Disjoint (pFinset (firstHitEvent p r M u_M E j1)) (pFinset (firstHitEvent p r M u_M E j2))
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact firstHitEvent_disjoint p r M u_M E hne a ⟨mem_pFinset.mp h1, mem_pFinset.mp h2⟩
  have h10_bound :
      pSum (firstHitEvent p r M u_M E ⟨10, by decide⟩) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) ≤
        (pCard (firstHitEvent p r M u_M E ⟨10, by decide⟩) : ℚ) *
          ((256 / 255 : ℚ) ^ (10 - δ) + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP := by
    let E10 := firstHitEvent p r M u_M E ⟨10, by decide⟩
    have hstep_zero : ∀ {m : ℕ}, m ≤ 10 → ∀ a, E a → noHitBefore p r M m u_M a →
        ∀ i < m, M + i < 49 → stepMask p r a (M + i) = (false, false) := by
      intro m _ a hEa hno i hi hlt49
      have hadv : advance M i u_M (pathOf p a) r = delta (pathOf p a) r (M + i) := by
        rw [← advance_mod, ← hEdel a hEa, advance_eq]
      have hno' := hno i hi
      simp only [atTargetPath, hadv, Int.zero_emod] at hno'
      have hm := off_step_miss (pathOf p a) r (M + i)
        (mt (delta_zero _ _ _).mpr fun h => hno' (Or.inl h))
        (fun h => hno' (Or.inr (Or.inl h))) (fun h => hno' (Or.inr (Or.inr h)))
      simp [stepMask, hm.2.1, hm.2.2]
    by_cases h10rem : 10 ≤ rem
    · have hmin : min 10 (50 - M) = 10 := by omega
      have hE10_iff : ∀ a, E10 a ↔ E a ∧ noHitBefore p r M 10 u_M a := fun a => by
        unfold E10 firstHitEvent; rw [if_neg (by decide), hmin]
      let k := 10 - δ
      have hk_le : k ≤ remB := by omega
      let G10 : (Fin (rem - 10) → Bool × Bool) → Bool → ℚ :=
        fun tr b => Gtr (padFalseTrace 10 rem h10rem tr) b
      have hG10 : MonoG (rem - 10) G10 :=
        ⟨fun _ _ => hGtr.1 _ _, fun _ _ _ _ ht hb => hGtr.2 _ _ _ _ (padFalseTrace_mono 10 rem h10rem ht) hb⟩
      have hcongr10 : pSum E10 (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) =
          pSum (fun a => E a ∧ noHitBefore p r M 10 u_M a)
            (fun a => G10 (remTrace p r a (M + 10) (rem - 10)) (termOn p r a)) := by
        rw [pSum_ext _ hE10_iff]
        refine pSum_congr fun a ha => ?_
        dsimp only [G10]
        rw [remTrace_eq_padFalse p r a M 10 rem h10rem (fun i hi => hstep_zero le_rfl a ha.1 ha.2 i hi (by omega))]
      rw [hcongr10, pCard_ext hE10_iff]
      have hmix := single_layer_dom_noHit10_mix p r (M := M) (rem := rem - 10) (by omega) u_M E hEpre hEdel G10 hG10
      have hcast_n : rem - 10 = remB - k := by omega
      have hu_eq : uOf (M + 10) = Nat.iterate nextU k 0 := by
        have h1 : M + 10 = 5 * b_post + k := by omega
        have hu0 : uOf (5 * b_post) = 0 := Fin.ext (by simp [uOf])
        rw [h1, uOf_add_eq, hu0]
      have hG10_eq : ∀ (st : RState),
          chainEval (rem - 10) (uOf (M + 10)) (.ofR st) (fun tr stF => G10 tr (isOn stF)) =
          chainEval (remB - k) (Nat.iterate nextU k 0) (.ofR st)
            (fun tr stF => Gb (padFalseTrace k remB hk_le tr) (isOn stF)) := by
        intro st
        rw [chainEval_cast_eq hcast_n, hu_eq]
        congr 1; funext tr stF
        dsimp only [G10, Gtr]; congr 1; funext i
        unfold padFalseTrace; dsimp only
        by_cases hi : i.val < k
        · rw [dif_pos (by omega), dif_pos hi]
        · rw [dif_neg (by omega), dif_neg hi]
          congr 1; apply Fin.ext; dsimp only; omega
      rw [hG10_eq .ON_P, hG10_eq .MAX] at hmix
      have honP_bd := chainEval_padFalse_le_two_pow_onP k remB hk_le 0 Gb hGb
      have hmax_bd := chainEval_padFalse_le_max_pow k remB hk_le 0 Gb hGb
      have hmax_le_onP : chainEval remB 0 (.ofR .MAX) (fun tr stF => Gb tr (isOn stF)) ≤ R_onP := by
        rw [hR_eq]
        exact chainEval_mono remB 0 _ rstateLe_max_onP fun _ _ _ _ ht hst => hGb.2 _ _ _ _ ht (isOn_mono hst)
      rw [← hR_eq] at honP_bd
      have hcomb_coeff :
          (3 / 512 : ℚ) * ((2 : ℚ) ^ k * R_onP) +
          (509 / 512 : ℚ) * ((256 / 255 : ℚ) ^ k * R_onP) ≤
          ((256 / 255 : ℚ) ^ k + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP := by
        have hpow : (3 / 512 : ℚ) * (2 : ℚ) ^ k = (6 : ℚ) / (2 : ℚ) ^ δ := by
          have h10 : (2 : ℚ) ^ δ * (2 : ℚ) ^ k = 1024 := by
            rw [← pow_add, show δ + k = 10 by omega]; norm_num
          field_simp
          linarith
        have h509 : (509 / 512 : ℚ) * (256 / 255 : ℚ) ^ k ≤ (256 / 255 : ℚ) ^ k := by
          have : (0 : ℚ) ≤ (256 / 255 : ℚ) ^ k := by positivity
          linarith
        have h1 : (3 / 512 : ℚ) * ((2 : ℚ) ^ k * R_onP) = ((6 : ℚ) / (2 : ℚ) ^ δ) * R_onP := by
          rw [← mul_assoc, hpow]
        rw [h1]
        nlinarith
      refine hmix.trans ?_
      have hinner :
          (3 / 512 : ℚ) * chainEval (remB - k) (Nat.iterate nextU k 0) (.ofR .ON_P)
              (fun tr stF => Gb (padFalseTrace k remB hk_le tr) (isOn stF)) +
          (509 / 512 : ℚ) * chainEval (remB - k) (Nat.iterate nextU k 0) (.ofR .MAX)
              (fun tr stF => Gb (padFalseTrace k remB hk_le tr) (isOn stF)) ≤
          ((256 / 255 : ℚ) ^ k + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP := by
        have h1 : (3 / 512 : ℚ) * chainEval (remB - k) (Nat.iterate nextU k 0) (.ofR .ON_P)
              (fun tr stF => Gb (padFalseTrace k remB hk_le tr) (isOn stF)) ≤
            (3 / 512 : ℚ) * ((2 : ℚ) ^ k * R_onP) :=
          mul_le_mul_of_nonneg_left honP_bd (by norm_num)
        have h2 : (509 / 512 : ℚ) * chainEval (remB - k) (Nat.iterate nextU k 0) (.ofR .MAX)
              (fun tr stF => Gb (padFalseTrace k remB hk_le tr) (isOn stF)) ≤
            (509 / 512 : ℚ) * ((256 / 255 : ℚ) ^ k * R_onP) :=
          mul_le_mul_of_nonneg_left (hmax_bd.trans (mul_le_mul_of_nonneg_left hmax_le_onP (by positivity)))
            (by norm_num)
        linarith
      calc (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) * _
          ≤ (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) *
              (((256 / 255 : ℚ) ^ k + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP) :=
            mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
        _ = (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) *
              ((256 / 255 : ℚ) ^ k + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP := by ring
    · have hmin : min 10 (50 - M) = rem + 1 := by omega
      have hcongr10 : pSum E10 (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) =
          pSum E10 (fun _ => Gb (fun _ => (false, false)) false) := by
        refine pSum_congr fun a ha => ?_
        unfold E10 firstHitEvent at ha; rw [if_neg (by decide), hmin] at ha
        have htr : remTrace p r a M rem = fun _ => (false, false) := by
          funext i; exact hstep_zero (by omega) a ha.1 ha.2 i.val (by omega) (by omega)
        have hterm : termOn p r a = false := by
          have hno49 := ha.2 rem (Nat.lt_succ_self rem)
          have hadv : advance M rem u_M (pathOf p a) r = delta (pathOf p a) r 49 := by
            rw [← advance_mod, ← hEdel a ha.1, advance_eq, show M + rem = 49 by omega]
          simp only [atTargetPath, hadv, Int.zero_emod] at hno49
          have hne49 : (pathOf p a).index 49 ≠ r.index 49 :=
            mt (delta_zero _ _ _).mpr fun h0 => hno49 (Or.inl h0)
          simp [termOn, hne49]
        rw [htr, hterm]
      rw [hcongr10, pSum_const]
      have h0_le : Gb (fun _ => (false, false)) false ≤ R_onP := by
        rw [hR_eq]
        have hconst : Gb (fun _ => (false, false)) false =
            chainEval remB 0 (.ofR .ON_P) (fun _ _ => Gb (fun _ => (false, false)) false) :=
          (chainEval_const remB 0 (.ofR .ON_P) _).symm
        rw [hconst]
        exact chainEval_mono_fun remB 0 (.ofR .ON_P) fun tr stF =>
          hGb.2 _ _ _ _ (fun _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩)
            (fun h => Bool.noConfusion h)
      have hc_ge1 : (1 : ℚ) ≤ (256 / 255 : ℚ) ^ (10 - δ) + (6 : ℚ) / (2 : ℚ) ^ δ := by
        have h1 : (1 : ℚ) ≤ (256 / 255 : ℚ) ^ (10 - δ) := one_le_pow₀ (by norm_num)
        have h2 : (0 : ℚ) ≤ (6 : ℚ) / (2 : ℚ) ^ δ := by positivity
        linarith
      calc (pCard E10 : ℚ) * Gb (fun _ => (false, false)) false
          ≤ (pCard E10 : ℚ) * R_onP := mul_le_mul_of_nonneg_left h0_le (Nat.cast_nonneg _)
        _ ≤ (pCard E10 : ℚ) * (((256 / 255 : ℚ) ^ (10 - δ) + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR_nn hc_ge1) (Nat.cast_nonneg _)
        _ = (pCard E10 : ℚ) * ((256 / 255 : ℚ) ^ (10 - δ) + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP := by ring
  have hj_lt10_bound : ∀ j : Fin 11, j.val < 10 →
      pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) ≤
        if j.val ≤ δ then (pCard (firstHitEvent p r M u_M E j) : ℚ) * R_onP
        else (3 / (2 : ℚ) ^ δ) * (pCard E : ℚ) * R_onP := by
    intro j hj10
    let Ej := firstHitEvent p r M u_M E j
    by_cases hMj : M + j.val ≤ 49
    · have hjrem : j.val ≤ rem := by omega
      have hdom_j : pSum Ej (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) ≤
          (pCard Ej : ℚ) * padZeroChainEval M rem j.val Gtr := by
        have hstep_z : ∀ a, Ej a → ∀ i < j.val, stepMask p r a (M + i) = (false, false) := by
          intro a ha i hi
          unfold Ej firstHitEvent at ha; rw [if_pos hj10] at ha
          have hadv : advance M i u_M (pathOf p a) r = delta (pathOf p a) r (M + i) := by
            rw [← advance_mod, ← hEdel a ha.1, advance_eq]
          have hno := ha.2.2.1 i hi
          simp only [atTargetPath, hadv, Int.zero_emod] at hno
          have hm := off_step_miss (pathOf p a) r (M + i)
            (mt (delta_zero _ _ _).mpr fun h => hno (Or.inl h))
            (fun h => hno (Or.inr (Or.inl h))) (fun h => hno (Or.inr (Or.inr h)))
          simp [stepMask, hm.2.1, hm.2.2]
        let Gj : (Fin (rem - j.val) → Bool × Bool) → Bool → ℚ :=
          fun tr b => Gtr (padFalseTrace j.val rem hjrem tr) b
        have hGj : MonoG (rem - j.val) Gj :=
          ⟨fun _ _ => hGtr.1 _ _, fun _ _ _ _ ht hb => hGtr.2 _ _ _ _ (padFalseTrace_mono j.val rem hjrem ht) hb⟩
        have hcongr_j : pSum Ej (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) =
            pSum Ej (fun a => Gj (remTrace p r a (M + j.val) (rem - j.val)) (termOn p r a)) :=
          pSum_congr fun a ha => by
            dsimp only [Gj]; rw [remTrace_eq_padFalse p r a M j.val rem hjrem (hstep_z a ha)]
        rw [hcongr_j]
        unfold padZeroChainEval; rw [dif_pos hjrem]
        by_cases hlast : rem - j.val = 0
        · rw [chainEval_cast_eq hlast (uOf (M + j.val)) (.ofR .ON_P) (fun tr stF => Gj tr (isOn stF))]
          refine pSum_le_const fun a _ => ?_
          have htr : remTrace p r a (M + j.val) (rem - j.val) = fun i => Fin.elim0 ⟨i.val, hlast ▸ i.isLt⟩ := by
            funext i; exact absurd i.isLt (by omega)
          rw [htr]; exact hGj.2 _ _ _ _ (traceLe_refl _) fun _ => rfl
        · let l := M + j.val
          let k := rem - j.val - 1
          have hkeq : rem - j.val = k + 1 := by omega
          have hlk : l + (k + 1) = 49 := by omega
          let Hk : (Fin (k + 1) → Bool × Bool) → Bool → ℚ :=
            fun tr b => Gj (fun i => tr ⟨i.val, hkeq ▸ i.isLt⟩) b
          have hHk : MonoG (k + 1) Hk :=
            ⟨fun _ _ => hGj.1 _ _, fun _ _ _ _ ht hb => hGj.2 _ _ _ _ (fun i => ht _) hb⟩
          have hcongr_k : pSum Ej (fun a => Gj (remTrace p r a l (rem - j.val)) (termOn p r a)) =
              pSum Ej (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) :=
            pSum_congr fun a _ => by dsimp only [Hk]; congr 1
          rw [hcongr_k, chainEval_cast_eq hkeq (uOf l) (.ofR .ON_P) (fun tr stF => Gj tr (isOn stF))]
          have hEj_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
              (Ej a ↔ Ej b) := by
            intro a b hab
            have habM : (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 := by
              apply Fin.ext
              have hv : a.val % 2 ^ (l + 1) = b.val % 2 ^ (l + 1) := congrArg Fin.val hab
              have hdiv : 2 ^ (M + 1) ∣ 2 ^ (l + 1) := Nat.pow_dvd_pow 2 (by omega)
              calc a.val % 2 ^ (M + 1) = (a.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := (Nat.mod_mod_of_dvd a.val hdiv).symm
                _ = (b.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := by rw [hv]
                _ = b.val % 2 ^ (M + 1) := Nat.mod_mod_of_dvd b.val hdiv
            unfold Ej firstHitEvent; rw [if_pos hj10, if_pos hj10]
            refine and_congr (hEpre a b habM) (and_congr Iff.rfl (and_congr ?_ ?_))
            · refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
              have hw : window (M + 1) i (pathOf p a) = window (M + 1) i (pathOf p b) := by
                funext m; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := m.isLt; omega)
              simp only [atTargetPath, advance, hw]
            · have hw : window (M + 1) j.val (pathOf p a) = window (M + 1) j.val (pathOf p b) := by
                funext m; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := m.isLt; omega)
              simp only [atTargetPath, advance, hw]
          have hEj_hit : ∀ a, Ej a →
              delta (pathOf p a) r l = 0 ∨
              delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ) ∨
              delta (pathOf p a) r l = (1 : ℤ) % (RING_M : ℤ) := by
            intro a ha
            unfold Ej firstHitEvent at ha; rw [if_pos hj10] at ha
            have hadv : advance M j.val u_M (pathOf p a) r = delta (pathOf p a) r l := by
              rw [← advance_mod, ← hEdel a ha.1, advance_eq]
            simpa only [atTargetPath, hadv, Int.zero_emod] using ha.2.2.2
          let A0 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = 0
          let Am1 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)
          let Ap1 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = (1 : ℤ) % (RING_M : ℤ)
          have hd0m : ∀ a, ¬ (A0 a ∧ Am1 a) := fun a ⟨h1, h2⟩ => by have := h1.2.symm.trans h2.2; simp [RING_M] at this
          have hd0p : ∀ a, ¬ (A0 a ∧ Ap1 a) := fun a ⟨h1, h2⟩ => by have := h1.2.symm.trans h2.2; simp [RING_M] at this
          have hdmp : ∀ a, ¬ (Am1 a ∧ Ap1 a) := fun a ⟨h1, h2⟩ => by have := h1.2.symm.trans h2.2; simp [RING_M] at this
          have hcard : pCard Ej = pCard A0 + pCard Am1 + pCard Ap1 := by
            have h1 := pCard_disj2 Ej (fun a => delta (pathOf p a) r l = 0)
            have h2 := pCard_disj2 (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0)
              (fun a => delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ))
            have hm : pCard (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
                delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) = pCard Am1 :=
              pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => hd0m a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
            have hp : pCard (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
                delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ)) = pCard Ap1 :=
              pCard_ext fun a => ⟨fun h => ⟨h.1.1, ((hEj_hit a h.1.1).resolve_left h.1.2).resolve_left h.2⟩,
                fun h => ⟨⟨h.1, fun h0 => hd0p a ⟨⟨h.1, h0⟩, h⟩⟩, fun hm1 => hdmp a ⟨⟨h.1, hm1⟩, h⟩⟩⟩
            change pCard Ej = pCard A0 + _ at h1; rw [h1, h2, hm, hp]; omega
          have hsum : pSum Ej (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) =
              pSum A0 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) +
              pSum Am1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) +
              pSum Ap1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) := by
            let fHk : PathID → ℚ := fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)
            have h1 := pSum_disj2 Ej (fun a => delta (pathOf p a) r l = 0) fHk
            have h2 := pSum_disj2 (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0)
              (fun a => delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) fHk
            have hm : pSum (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
                delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) fHk = pSum Am1 fHk :=
              pSum_ext fHk fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => hd0m a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
            have hp : pSum (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
                delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ)) fHk = pSum Ap1 fHk :=
              pSum_ext fHk fun a => ⟨fun h => ⟨h.1.1, ((hEj_hit a h.1.1).resolve_left h.1.2).resolve_left h.2⟩,
                fun h => ⟨⟨h.1, fun h0 => hd0p a ⟨⟨h.1, h0⟩, h⟩⟩, fun hm1 => hdmp a ⟨⟨h.1, hm1⟩, h⟩⟩⟩
            exact h1.trans (by rw [show pSum (fun a => Ej a ∧ ¬ delta (pathOf p a) r l = 0) fHk =
              pSum (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0) fHk from rfl, h2, hm, hp]; ring)
          have h0_le : pSum A0 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) ≤
              (pCard A0 : ℚ) * chainEval (k + 1) (uOf l) (.ofR .ON_P) (fun tr stF => Hk tr (isOn stF)) := by
            refine (single_layer_dom_on_pSum p r hlk A0
              (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
              (fun _ h => h.2) Hk hHk).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            exact chainEval_mono (k + 1) (uOf l) _ rstateLe_on0_onP fun _ _ _ _ ht hst => hHk.2 _ _ _ _ ht (isOn_mono hst)
          have hm_le := single_layer_dom_target1_le_onP p r hlk (Or.inl rfl) Am1
            (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
            (fun _ h => h.2) Hk hHk
          have hp_le := single_layer_dom_target1_le_onP p r hlk (Or.inr rfl) Ap1
            (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
            (fun _ h => h.2) Hk hHk
          have hcq : (pCard Ej : ℚ) = (pCard A0 : ℚ) + (pCard Am1 : ℚ) + (pCard Ap1 : ℚ) := by exact_mod_cast hcard
          rw [hsum, hcq]; linarith
      split_ifs with hjδ
      · refine hdom_j.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        unfold padZeroChainEval; rw [dif_pos hjrem]
        have hcast_n : rem - j.val = (δ - j.val) + remB := by omega
        rw [chainEval_cast_eq hcast_n]
        have hcongr_p :
            chainEval (δ - j.val + remB) (uOf (M + j.val)) (.ofR .ON_P)
              (fun tr stF => Gtr (padFalseTrace j.val rem hjrem (fun i => tr ⟨i.val, hcast_n ▸ i.isLt⟩)) (isOn stF)) =
            chainEval (δ - j.val + remB) (uOf (M + j.val)) (.ofR .ON_P)
              (fun tr stF => Gb (fun i => tr ⟨(δ - j.val) + i.val, by have := i.isLt; omega⟩) (isOn stF)) := by
          congr 1; funext tr stF; dsimp only [Gtr]; congr 1; funext i
          unfold padFalseTrace; dsimp only; rw [dif_neg (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hcongr_p]
        have hskip := chainEval_skip_le_onP (δ - j.val) remB (uOf (M + j.val)) (.ofR .ON_P) Gb hGb
        have hu_eq : Nat.iterate nextU (δ - j.val) (uOf (M + j.val)) = 0 := by
          rw [← uOf_add_eq, show M + j.val + (δ - j.val) = 5 * b_post by omega]
          exact Fin.ext (by simp [uOf])
        rwa [hu_eq, ← hR_eq] at hskip
      · let k := j.val - δ
        have hk_le : k ≤ remB := by omega
        have hpad_le : padZeroChainEval M rem j.val Gtr ≤ (2 : ℚ) ^ k * R_onP := by
          unfold padZeroChainEval; rw [dif_pos hjrem]
          have hcast_n : rem - j.val = remB - k := by omega
          have hu_eq : uOf (M + j.val) = Nat.iterate nextU k 0 := by
            have h1 : M + j.val = 5 * b_post + k := by omega
            have hu0 : uOf (5 * b_post) = 0 := Fin.ext (by simp [uOf])
            rw [h1, uOf_add_eq, hu0]
          rw [chainEval_cast_eq hcast_n, hu_eq]
          have hcongr_p :
              chainEval (remB - k) (Nat.iterate nextU k 0) (.ofR .ON_P)
                (fun tr stF => Gtr (padFalseTrace j.val rem hjrem (fun i => tr ⟨i.val, hcast_n ▸ i.isLt⟩)) (isOn stF)) =
              chainEval (remB - k) (Nat.iterate nextU k 0) (.ofR .ON_P)
                (fun tr stF => Gb (padFalseTrace k remB hk_le tr) (isOn stF)) := by
            congr 1; funext tr stF; dsimp only [Gtr]; congr 1; funext i
            unfold padFalseTrace; dsimp only
            by_cases hi : i.val < k
            · rw [dif_pos (by omega), dif_pos hi]
            · rw [dif_neg (by omega), dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
          rw [hcongr_p, hR_eq]
          exact chainEval_padFalse_le_two_pow_onP k remB hk_le 0 Gb hGb
        have hcard_j := pCard_firstHitEvent_le p r hj10 hMj u_M E hEpre
        have hcancel : (3 / (2 : ℚ) ^ j.val) * (2 : ℚ) ^ k = 3 / (2 : ℚ) ^ δ := by
          have hj_eq : j.val = δ + k := by omega
          rw [hj_eq, pow_add]; field_simp
        calc pSum Ej (fun a => Gtr (remTrace p r a M rem) (termOn p r a))
            ≤ (pCard Ej : ℚ) * padZeroChainEval M rem j.val Gtr := hdom_j
          _ ≤ (pCard Ej : ℚ) * ((2 : ℚ) ^ k * R_onP) := mul_le_mul_of_nonneg_left hpad_le (Nat.cast_nonneg _)
          _ ≤ ((3 / (2 : ℚ) ^ j.val) * (pCard E : ℚ)) * ((2 : ℚ) ^ k * R_onP) :=
              mul_le_mul_of_nonneg_right hcard_j (mul_nonneg (by positivity) hR_nn)
          _ = ((3 / (2 : ℚ) ^ j.val) * (2 : ℚ) ^ k) * (pCard E : ℚ) * R_onP := by ring
          _ = (3 / (2 : ℚ) ^ δ) * (pCard E : ℚ) * R_onP := by rw [hcancel]
    · have hno : ∀ a, ¬ Ej a := fun a h => by unfold Ej firstHitEvent at h; rw [if_pos hj10] at h; omega
      have hs0 : pSum Ej (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) = 0 := by
        rw [pSum_congr (g := fun _ => (0 : ℚ)) (fun a ha => (hno a ha).elim), pSum_const, mul_zero]
      rw [hs0]; split_ifs <;> positivity
  rw [hsum_part]
  let S_le : Finset (Fin 11) := Finset.univ.filter fun j : Fin 11 => j.val < 10 ∧ j.val ≤ δ
  let S_gt : Finset (Fin 11) := Finset.univ.filter fun j : Fin 11 => j.val < 10 ∧ ¬ j.val ≤ δ
  have h10_mem : (⟨10, by decide⟩ : Fin 11) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ h10_mem]
  have hsplit_er :
      (∑ j ∈ Finset.univ.erase ⟨10, by decide⟩,
        pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))) =
      (∑ j ∈ S_le, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))) +
      (∑ j ∈ S_gt, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))) := by
    have hun : Finset.univ.erase (⟨10, by decide⟩ : Fin 11) = S_le ∪ S_gt := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        S_le, S_gt, Finset.mem_filter, true_and]
      have hj11 := j.isLt
      constructor
      · intro hne
        have hlt : j.val < 10 := by
          by_contra h; exact hne (Fin.ext (by dsimp only; omega))
        by_cases hd : j.val ≤ δ <;> [exact Or.inl ⟨hlt, hd⟩; exact Or.inr ⟨hlt, hd⟩]
      · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) he <;> (rw [he] at hlt; simp at hlt)
    have hdisj : Disjoint S_le S_gt := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [hun, Finset.sum_union hdisj]
  rw [hsplit_er]
  have hSle_bd :
      (∑ j ∈ S_le, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))) ≤
      (∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ)) * R_onP := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj10, hjδ⟩ := (Finset.mem_filter.mp hj).2
    simpa only [hjδ, ↓reduceIte] using hj_lt10_bound j hj10
  have hSgt_bd :
      (∑ j ∈ S_gt, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))) ≤
      ((9 - δ : ℕ) : ℚ) * (3 / (2 : ℚ) ^ δ) * (pCard E : ℚ) * R_onP := by
    have hcard_Sgt : S_gt.card = 9 - δ := by
      trans (Finset.Ico (δ + 1) 10).card
      · refine Finset.card_bij (fun j _ => j.val)
          (fun j hj => by obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2; exact Finset.mem_Ico.mpr ⟨by omega, h1⟩)
          (fun a _ b _ h => Fin.ext h)
          (fun k hk => by
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
            refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ?_⟩, rfl⟩
            dsimp only; omega)
      · rw [Nat.card_Ico]; omega
    calc (∑ j ∈ S_gt, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)))
        ≤ ∑ _j ∈ S_gt, ((3 / (2 : ℚ) ^ δ) * (pCard E : ℚ) * R_onP) :=
          Finset.sum_le_sum fun j hj => by
            obtain ⟨hj10, hjδ⟩ := (Finset.mem_filter.mp hj).2
            simpa only [hjδ, ↓reduceIte] using hj_lt10_bound j hj10
      _ = (S_gt.card : ℚ) * ((3 / (2 : ℚ) ^ δ) * (pCard E : ℚ) * R_onP) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((9 - δ : ℕ) : ℚ) * (3 / (2 : ℚ) ^ δ) * (pCard E : ℚ) * R_onP := by rw [hcard_Sgt]; ring
  have hcard_comb :
      (pCard (firstHitEvent p r M u_M E ⟨10, by decide⟩) : ℚ) +
        ∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ) ≤ (pCard E : ℚ) := by
    have hsub : insert (⟨10, by decide⟩ : Fin 11) S_le ⊆ Finset.univ := Finset.subset_univ _
    have hnot : (⟨10, by decide⟩ : Fin 11) ∉ S_le := fun h => by
      have := (Finset.mem_filter.mp h).2.1; simp at this
    have hsum_le : ∑ j ∈ insert (⟨10, by decide⟩ : Fin 11) S_le, pCard (firstHitEvent p r M u_M E j) ≤
        ∑ j : Fin 11, pCard (firstHitEvent p r M u_M E j) :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hnot, firstHitEvent_card_sum] at hsum_le
    exact_mod_cast hsum_le
  have h10_leE : (pCard (firstHitEvent p r M u_M E ⟨10, by decide⟩) : ℚ) ≤ (pCard E : ℚ) := by
    have hsum_le := Finset.single_le_sum (f := fun j : Fin 11 => pCard (firstHitEvent p r M u_M E j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨10, by decide⟩)
    rw [firstHitEvent_card_sum] at hsum_le
    exact_mod_cast hsum_le
  have hpow_ge1 : (1 : ℚ) ≤ (256 / 255 : ℚ) ^ (10 - δ) := one_le_pow₀ (by norm_num)
  have hcoeff_eq :
      (256 / 255 : ℚ) ^ (10 - δ) + (6 : ℚ) / (2 : ℚ) ^ δ + ((9 - δ : ℕ) : ℚ) * (3 / (2 : ℚ) ^ δ) =
      firstHitFactor δ := by
    unfold firstHitFactor
    have hnat : (33 - 3 * δ : ℕ) = 6 + (9 - δ) * 3 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_mul]; ring
  have hSle_nn : 0 ≤ ∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hstep1 :
      (pCard (firstHitEvent p r M u_M E ⟨10, by decide⟩) : ℚ) *
          ((256 / 255 : ℚ) ^ (10 - δ) + (6 : ℚ) / (2 : ℚ) ^ δ) * R_onP +
      (∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ)) * R_onP +
      ((9 - δ : ℕ) : ℚ) * (3 / (2 : ℚ) ^ δ) * (pCard E : ℚ) * R_onP ≤
      (pCard E : ℚ) * firstHitFactor δ * R_onP := by
    rw [← hcoeff_eq]
    have ha : (pCard (firstHitEvent p r M u_M E ⟨10, by decide⟩) : ℚ) * (256 / 255 : ℚ) ^ (10 - δ) +
        (∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ)) ≤
        (pCard E : ℚ) * (256 / 255 : ℚ) ^ (10 - δ) := by
      have h1 : (∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ)) ≤
          (∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ)) * (256 / 255 : ℚ) ^ (10 - δ) :=
        le_mul_of_one_le_right hSle_nn hpow_ge1
      nlinarith
    have hb : (pCard (firstHitEvent p r M u_M E ⟨10, by decide⟩) : ℚ) * ((6 : ℚ) / (2 : ℚ) ^ δ) ≤
        (pCard E : ℚ) * ((6 : ℚ) / (2 : ℚ) ^ δ) :=
      mul_le_mul_of_nonneg_right h10_leE (by positivity)
    nlinarith
  linarith

/-! #### 3b. Simultaneous Prefix+Suffix Decoupling (`avgPaths_occurs_pre_suf_le`) & Hybrid Suffix Payoff -/

/-- Exact `O(q)` closed-form `q`-donor suffix payoff with `m` `.ON_P` donors and `q - m`
`mixTailProb pOn` donors on `k + 1` ring blocks (`m ≤ q`). -/
def ringMultiValHybrid (pOn : ℚ) (k m q : ℕ) : ℚ :=
  ∑ j : Fin (q - m + 1),
    (Nat.choose (q - m) j.val : ℚ) * pOn ^ j.val * (1 - pOn) ^ (q - m - j.val) *
      ringMultiVal k (fun d : Fin q => if d.val < m + j.val then .ON_P else .MAX)

theorem ringMultiValHybrid_nonneg {pOn : ℚ} (h0 : 0 ≤ pOn) (h1 : pOn ≤ 1) (k m q : ℕ) :
    0 ≤ ringMultiValHybrid pOn k m q :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
      (pow_nonneg (by linarith) _)) (ringMultiVal_nonneg k _)

theorem ringMultiValHybrid_le_onP {pOn : ℚ} (h0 : 0 ≤ pOn) (h1 : pOn ≤ 1) (k m q : ℕ) :
    ringMultiValHybrid pOn k m q ≤ ringMultiVal k (fun _ : Fin q => .ON_P) := by
  have hle : ∀ j : Fin (q - m + 1),
      ringMultiVal k (fun d : Fin q => if d.val < m + j.val then .ON_P else .MAX) ≤
      ringMultiVal k (fun _ : Fin q => .ON_P) := fun j =>
    ringMultiVal_mono k fun d => by split_ifs <;> [exact rstateLe_refl .ON_P; exact rstateLe_max_onP]
  calc ringMultiValHybrid pOn k m q
      ≤ ∑ j : Fin (q - m + 1),
          (Nat.choose (q - m) j.val : ℚ) * pOn ^ j.val * (1 - pOn) ^ (q - m - j.val) *
            ringMultiVal k (fun _ : Fin q => .ON_P) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hle j)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (pow_nonneg (by linarith) _))
    _ = (∑ j : Fin (q - m + 1),
          (Nat.choose (q - m) j.val : ℚ) * pOn ^ j.val * (1 - pOn) ^ (q - m - j.val)) *
          ringMultiVal k (fun _ : Fin q => .ON_P) := (Finset.sum_mul _ _ _).symm
    _ = ((pOn + (1 - pOn)) ^ (q - m)) * ringMultiVal k (fun _ : Fin q => .ON_P) := by
        rw [add_pow, Fin.sum_univ_eq_sum_range (fun j =>
          (Nat.choose (q - m) j : ℚ) * pOn ^ j * (1 - pOn) ^ (q - m - j))]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ringMultiVal k (fun _ : Fin q => .ON_P) := by simp

/-- Pure-suffix free-donor decoupling (`4 ≤ b_post ≤ 9`): `seamFullProb` suffix is dominated
by `mixTailProb (3 / 1024) (9 - b_post)`. -/
theorem seamFullProb_suffix_le_mix {b_post : ℕ} (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9)
    (G_suf : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ)
    (hGsuf_nn : ∀ M, 0 ≤ G_suf M)
    (hGsuf_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G_suf M1 ≤ G_suf M2) :
    (∑ T : FullTrace, seamFullProb T * G_suf (fun j => T ⟨b_post + j.val, by omega⟩)) ≤
      ∑ M : Fin (9 - b_post + 1) → Fin 32 × Fin 32,
        mixTailProb (3 / 1024) (9 - b_post) M * G_suf M := by
  let G' : (Fin (10 - b_post) → Fin 32 × Fin 32) → ℚ := fun M => G_suf (fun j => M ⟨j.val, by omega⟩)
  have h := seamFullProb_pre_suf_mix_le (b_pre := 0) (b_post := b_post) (by omega) hb4 hb9
    (fun _ => (1 : ℚ)) (fun _ => zero_le_one) (fun _ _ _ => rfl)
    G' (fun _ => hGsuf_nn _) (fun _ _ hM => hGsuf_mono _ _ fun j => hM _)
  have hsum1 : ∑ T : FullTrace, seamFullProb T * (1 : ℚ) = 1 := by
    have hs := sum_seamFullProb (fun _ => (1 : ℚ))
    rw [hs]
    have hdiv1 : ∑ c : Fin 12, divWeight c = 1 := by
      unfold divWeight
      rw [← Finset.sum_div, ← Nat.cast_sum, show (∑ c : Fin 12, divCount c) = 2048 by decide]
      norm_num
    have htail1 : ∀ c : Fin 12, ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M = 1 := by
      intro c
      have hact : ∀ s0 : RState, (∀ x, b2Prob c x = blockProb s0 x) →
          ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M = 1 := by
        intro s0 hs0
        simp_rw [show ∀ M, seamTailProb c M = ringTailProb 7 s0 M from fun M => by simp [seamTailProb, ringTailProb, hs0]]
        have he := chainEval_eq_sum_ringTailProb 7 s0 (fun _ => (1 : ℚ))
        simp only [mul_one] at he; rw [← he]; exact chainEval_const_one 39 0 (.ofR s0)
      have hdet : ∀ s3 : RState, (∀ x, b2Prob c x = if x = (s3, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0) →
          ∑ M : Fin 8 → Fin 32 × Fin 32, seamTailProb c M = 1 := by
        intro s3 hs3
        let e8 := Fin.consEquiv (fun _ : Fin 8 => Fin 32 × Fin 32)
        rw [← e8.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single ((⟨0, by decide⟩ : Fin 32), (⟨0, by decide⟩ : Fin 32))]
        · have hcongr : ∀ Mr, seamTailProb c (e8 ((⟨0, by decide⟩, ⟨0, by decide⟩), Mr)) = ringTailProb 6 s3 Mr := fun Mr => by
            simp only [seamTailProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hs3]
            rw [Finset.sum_eq_single s3]; simp; intro s' _ hne; simp [hne]; intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hcongr]
          have he := chainEval_34_eq_ringBlocks s3 (fun _ => (1 : ℚ))
          simp only [mul_one] at he; rw [← he]; exact chainEval_const_one 34 0 (.ofR s3)
        · intro m2 _ hne
          refine Finset.sum_eq_zero fun Mr _ => ?_
          simp only [seamTailProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, hs3]
          refine Finset.sum_eq_zero fun s' _ => by rw [if_neg (fun h => hne (congrArg Prod.snd h)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      cases hsr : seamRoleOf c with
      | ON_0  => exact hact .ON_0 (fun x => by simp [b2Prob, hsr])
      | CA    => exact hact .W1_a (fun x => by simp [b2Prob, hsr])
      | CB    => exact hact .W1_b (fun x => by simp [b2Prob, hsr])
      | OT    => exact hact .W2   (fun x => by simp [b2Prob, hsr])
      | W_b0  => exact hdet .W2   (fun x => by simp [b2Prob, hsr])
      | SA_b1 => exact hdet .W1_a (fun x => by simp [b2Prob, hsr])
      | SB_b1 => exact hdet .W1_b (fun x => by simp [b2Prob, hsr])
    simp only [htail1, mul_one]
    exact hdiv1
  rw [hsum1, one_mul] at h
  simp only [one_mul] at h
  refine h.trans (le_of_eq ?_)
  let eK : (Fin (10 - b_post) → Fin 32 × Fin 32) ≃ (Fin (9 - b_post + 1) → Fin 32 × Fin 32) :=
    { toFun := fun M j => M ⟨j.val, by omega⟩
      invFun := fun M j => M ⟨j.val, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eK.sum_comp]; rfl

private theorem fin32_eq_of_bitAt_loc (x y : Fin 32)
    (h : ∀ u : Fin 5, Mean.bitAt x.val u = Mean.bitAt y.val u) : x = y := by
  revert x y; decide +kernel

private theorem singleBlockMask_depends_prefix_loc (p : Pos) (pid : PathID) {b_pre : ℕ}
    (hb9 : b_pre ≤ 9) {a1 a2 : PathID}
    (hab : (splitPath (5 * b_pre + 1) (by omega) a1).1 = (splitPath (5 * b_pre + 1) (by omega) a2).1)
    {b : Fin 10} (hb : b.val < b_pre) :
    singleBlockMask p pid a1 b = singleBlockMask p pid a2 b := by
  have hmc : singleMcMask p pid a1 b = singleMcMask p pid a2 b := by
    refine fin32_eq_of_bitAt_loc _ _ fun u => ?_
    rw [bitAt_singleMcMask, bitAt_singleMcMask]
    have hstep := pathOf_step_depends_prefix p (5 * b_pre + 1) (by omega) hab
      (l := 5 * b.val + u.val) (by have := u.isLt; omega)
    simp only [hstep.1]
  have hmw : singleMwMask p pid a1 b = singleMwMask p pid a2 b := by
    refine fin32_eq_of_bitAt_loc _ _ fun u => ?_
    rw [bitAt_singleMwMask, bitAt_singleMwMask]
    have hne49 : 5 * b.val + u.val ≠ 49 := by have := u.isLt; omega
    have hstep := pathOf_step_depends_prefix p (5 * b_pre + 1) (by omega) hab
      (l := 5 * b.val + u.val) (by have := u.isLt; omega)
    simp only [hne49, ↓reduceIte, hstep.2]
  exact Prod.ext hmc hmw

private theorem avgPaths1_eq_sum_realFullProb_loc (p : Pos) (pid : PathID) (G : FullTrace → ℚ) :
    avgPaths1 (fun a => G (singleFullTrace p pid a)) =
      ∑ T : FullTrace, realFullProb p pid T * G T := by
  unfold avgPaths1 realFullProb
  rw [← Finset.sum_fiberwise_of_maps_to (g := singleFullTrace p pid) (fun _ _ => Finset.mem_univ _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [div_mul_eq_mul_div]
  refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
  have hcard : (Finset.univ.filter fun a : PathID => singleFullTrace p pid a = T).card =
      pCard (fun a => singleFullTrace p pid a = T) := by
    rw [pCard_def]
    exact congrArg Finset.card (Finset.ext fun a => by simp [mem_pFinset])
  have hsum : (∑ a ∈ Finset.univ.filter (fun a : PathID => singleFullTrace p pid a = T),
      G (singleFullTrace p pid a)) =
      ((Finset.univ.filter fun a : PathID => singleFullTrace p pid a = T).card : ℚ) * G T := by
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcard]

private theorem avgPaths_event_eq_sum_fullTrace_loc {q : ℕ} (p : Pos) (pid : PathID)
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

open Classical in
private theorem pCard_fiber_eq_sum {α : Type} [DecidableEq α] (p : Pos) (pid : PathID)
    (g : FullTrace → α) (P : PathID → Prop) (z : α) :
    pCard (fun a => P a ∧ g (singleFullTrace p pid a) = z) =
      ∑ T ∈ Finset.univ.filter (fun T : FullTrace => g T = z),
        pCard (fun a => P a ∧ singleFullTrace p pid a = T) := by
  simp only [pCard_def]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card (Finset.ext fun a => ?_)
    simp only [mem_pFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨singleFullTrace p pid a, h2, h1, rfl⟩,
      fun ⟨_, hT, h1, h2⟩ => ⟨h1, h2 ▸ hT⟩⟩
  · intro T1 _ T2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro a h1 h2
    exact hne ((mem_pFinset.mp h1).2.symm.trans (mem_pFinset.mp h2).2)

/-- Single-donor simultaneous prefix+suffix bound under a layer-`M` index hit:
combines `avgPaths1_before_index_le` (`5 * b_pre + 11 ≤ M`) with `single_layer_dom_after10_ring_mix`
(`M + 10 ≤ 5 * b_post`) or `single_layer_dom_firstHit_ring_onP` (`M ≤ 5 * b_post < M + 10`). -/
private theorem avgPaths1_pre_suf_index_hit_le (p : Pos) (pid : PathID)
    {b_pre b_post M v : ℕ} (hbpre : 1 ≤ b_pre) (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9)
    (hpreM : 5 * b_pre + 11 ≤ M) (hMpost : M ≤ 5 * b_post) (hv : v < RING_M)
    (c_suf : ℚ) (hc_nn : 0 ≤ c_suf)
    (ν_suf : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ) (hν_nn : ∀ Ms, 0 ≤ ν_suf Ms)
    (hdom_suf : ∀ (E : PathID → Prop),
      (∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b)) →
      (∀ a, E a → (pathOf p a).index M = v) →
      ∀ (Gs : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ),
        (∀ Ms, 0 ≤ Gs Ms) → (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → Gs M1 ≤ Gs M2) →
        pSum E (fun a => Gs (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
          (pCard E : ℚ) * c_suf * ∑ Ms, ν_suf Ms * Gs Ms)
    (G : (Fin b_pre → Fin 32 × Fin 32) × (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ x, 0 ≤ G x)
    (hG_mono : ∀ x1 x2, (∀ b, mask2Le (x1.1 b) (x2.1 b)) → (∀ j, mask2Le (x1.2 j) (x2.2 j)) → G x1 ≤ G x2) :
    avgPaths1 (fun a => if (pathOf p a).index M = v
        then G (fun b => singleBlockMask p pid a ⟨b.val, by omega⟩,
                fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩) else 0) ≤
      (1 / 2048 : ℚ) * c_suf *
        ∑ T : FullTrace, ∑ Ms : Fin (9 - b_post + 1) → Fin 32 × Fin 32,
          (seamFullProb T * ν_suf Ms) * G (fun b => T ⟨b.val, by omega⟩, Ms) := by
  let L := 5 * b_pre
  have hL50 : L + 1 ≤ 50 := by omega
  have hLM : L + 11 ≤ M := by omega
  have hM50 : M + 1 ≤ 50 := by omega
  let preOf (a : PathID) : Fin b_pre → Fin 32 × Fin 32 :=
    fun b => singleBlockMask p pid a ⟨b.val, by omega⟩
  let sufOf (a : PathID) : Fin (9 - b_post + 1) → Fin 32 × Fin 32 :=
    fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩
  have hpre_dep : ∀ a1 a2 : PathID,
      (splitPath (L + 1) hL50 a1).1 = (splitPath (L + 1) hL50 a2).1 → preOf a1 = preOf a2 := by
    intro a1 a2 hab; funext b
    exact singleBlockMask_depends_prefix_loc p pid (by omega) hab b.isLt
  let hpreOf_x (x : Fin (2 ^ (L + 1))) : Fin b_pre → Fin 32 × Fin 32 :=
    preOf ((splitPath (L + 1) hL50).symm (x, ⟨0, Nat.two_pow_pos _⟩))
  have hpre_eq_x : ∀ a : PathID, preOf a = hpreOf_x (splitPath (L + 1) hL50 a).1 := fun a =>
    hpre_dep a _ (by simp)
  let Ex (x : Fin (2 ^ (L + 1))) : PathID → Prop :=
    fun a => (splitPath (L + 1) hL50 a).1 = x ∧ (pathOf p a).index M = v
  have hEx_pre : ∀ x a1 a2,
      (splitPath (M + 1) hM50 a1).1 = (splitPath (M + 1) hM50 a2).1 → (Ex x a1 ↔ Ex x a2) := by
    intro x a1 a2 hab
    have habL : (splitPath (L + 1) hL50 a1).1 = (splitPath (L + 1) hL50 a2).1 := by
      apply Fin.ext
      have hv1 : a1.val % 2 ^ (M + 1) = a2.val % 2 ^ (M + 1) := congrArg Fin.val hab
      have hdiv : 2 ^ (L + 1) ∣ 2 ^ (M + 1) := Nat.pow_dvd_pow 2 (by omega)
      calc a1.val % 2 ^ (L + 1) = (a1.val % 2 ^ (M + 1)) % 2 ^ (L + 1) := (Nat.mod_mod_of_dvd a1.val hdiv).symm
        _ = (a2.val % 2 ^ (M + 1)) % 2 ^ (L + 1) := by rw [hv1]
        _ = a2.val % 2 ^ (L + 1) := Nat.mod_mod_of_dvd a2.val hdiv
    have hidx : (pathOf p a1).index M = (pathOf p a2).index M :=
      pathOf_index_depends_prefix p (M + 1) hM50 hab (Nat.lt_succ_self M)
    exact and_congr (by rw [habL]) (by rw [hidx])
  let G_inner (pre : Fin b_pre → Fin 32 × Fin 32) : ℚ :=
    ∑ Ms : Fin (9 - b_post + 1) → Fin 32 × Fin 32, ν_suf Ms * G (pre, Ms)
  have hGinner_nn : ∀ pre, 0 ≤ G_inner pre := fun pre =>
    Finset.sum_nonneg fun Ms _ => mul_nonneg (hν_nn Ms) (hG_nn (pre, Ms))
  have hGinner_mono : ∀ p1 p2, (∀ b, mask2Le (p1 b) (p2 b)) → G_inner p1 ≤ G_inner p2 := fun p1 p2 hp =>
    Finset.sum_le_sum fun Ms _ => mul_le_mul_of_nonneg_left
      (hG_mono (p1, Ms) (p2, Ms) hp fun _ => mask2Le_refl _) (hν_nn Ms)
  have hfiber_sum :
      (∑ a : PathID, if (pathOf p a).index M = v then G (preOf a, sufOf a) else 0) =
      ∑ x : Fin (2 ^ (L + 1)), pSum (Ex x) (fun a => G (hpreOf_x x, sufOf a)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PathID => (splitPath (L + 1) hL50 a).1)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold pSum
    have heq_f : pFinset (Ex x) = (Finset.univ.filter fun a : PathID => (splitPath (L + 1) hL50 a).1 = x).filter
        (fun a => (pathOf p a).index M = v) := by
      ext a; simp [mem_pFinset, Ex]
    rw [heq_f, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hx : (splitPath (L + 1) hL50 a).1 = x
    · rw [if_pos hx, if_pos hx]
      by_cases hi : (pathOf p a).index M = v
      · rw [if_pos hi, if_pos hi, hpre_eq_x a, hx]
      · rw [if_neg hi, if_neg hi]
    · rw [if_neg hx, if_neg hx]
  have hper_x : ∀ x : Fin (2 ^ (L + 1)),
      pSum (Ex x) (fun a => G (hpreOf_x x, sufOf a)) ≤
        (pCard (Ex x) : ℚ) * c_suf * G_inner (hpreOf_x x) := fun x =>
    hdom_suf (Ex x) (hEx_pre x) (fun _ h => h.2)
      (fun Ms => G (hpreOf_x x, Ms)) (fun _ => hG_nn _) (fun _ _ hM => hG_mono _ _ (fun _ => mask2Le_refl _) hM)
  have hsum_x_eq :
      (∑ x : Fin (2 ^ (L + 1)), (pCard (Ex x) : ℚ) * G_inner (hpreOf_x x)) =
      ∑ a : PathID, if (pathOf p a).index M = v then G_inner (preOf a) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PathID => (splitPath (L + 1) hL50 a).1)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq_f : pFinset (Ex x) = (Finset.univ.filter fun a : PathID => (splitPath (L + 1) hL50 a).1 = x).filter
        (fun a => (pathOf p a).index M = v) := by
      ext a; simp [mem_pFinset, Ex]
    rw [pCard_def, heq_f, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hx : (splitPath (L + 1) hL50 a).1 = x := (Finset.mem_filter.mp ha).2
    by_cases hi : (pathOf p a).index M = v
    · rw [if_pos hi, if_pos hi, Nat.cast_one, one_mul, hpre_eq_x a, hx]
    · rw [if_neg hi, if_neg hi]
  have hstep1 :
      avgPaths1 (fun a => if (pathOf p a).index M = v then G (preOf a, sufOf a) else 0) ≤
      c_suf * avgPaths1 (fun a => if (pathOf p a).index M = v then G_inner (preOf a) else 0) := by
    unfold avgPaths1
    rw [hfiber_sum, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (∑ x : Fin (2 ^ (L + 1)), pSum (Ex x) (fun a => G (hpreOf_x x, sufOf a)))
        ≤ ∑ x : Fin (2 ^ (L + 1)), (pCard (Ex x) : ℚ) * c_suf * G_inner (hpreOf_x x) :=
          Finset.sum_le_sum fun x _ => hper_x x
      _ = c_suf * ∑ x : Fin (2 ^ (L + 1)), (pCard (Ex x) : ℚ) * G_inner (hpreOf_x x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = c_suf * ∑ a : PathID, if (pathOf p a).index M = v then G_inner (preOf a) else 0 := by
          rw [hsum_x_eq]
  have hstep2 := avgPaths1_before_index_le p (L := L) (M := M) hLM (by omega) (by omega) hv
    (fun a => G_inner (preOf a)) (fun a => hGinner_nn (preOf a))
    (fun a1 a2 hab => congrArg G_inner (hpre_dep a1 a2 hab))
  have hstep3 : avgPaths1 (fun a => G_inner (preOf a)) ≤
      ∑ T : FullTrace, seamFullProb T * G_inner (fun b => T ⟨b.val, by omega⟩) := by
    have hpre_tr : (fun a => G_inner (preOf a)) =
        fun a => G_inner (fun b => singleFullTrace p pid a ⟨b.val, by omega⟩) := rfl
    rw [hpre_tr, avgPaths1_eq_sum_realFullProb_loc p pid (fun T => G_inner (fun b => T ⟨b.val, by omega⟩))]
    exact single_fullTrace_dom p pid (fun T => G_inner (fun b => T ⟨b.val, by omega⟩))
      (fun T => hGinner_nn _) fun T1 T2 hT => hGinner_mono _ _ fun b => hT _
  have hrhs_eq :
      (1 / 2048 : ℚ) * c_suf *
        ∑ T : FullTrace, ∑ Ms : Fin (9 - b_post + 1) → Fin 32 × Fin 32,
          (seamFullProb T * ν_suf Ms) * G (fun b => T ⟨b.val, by omega⟩, Ms) =
      c_suf * ((1 / 2048 : ℚ) *
        ∑ T : FullTrace, seamFullProb T * G_inner (fun b => T ⟨b.val, by omega⟩)) := by
    have h1 : ∀ T : FullTrace,
        (∑ Ms : Fin (9 - b_post + 1) → Fin 32 × Fin 32,
          (seamFullProb T * ν_suf Ms) * G (fun b => T ⟨b.val, by omega⟩, Ms)) =
        seamFullProb T * G_inner (fun b => T ⟨b.val, by omega⟩) := fun T => by
      dsimp only [G_inner]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]; ring
  rw [hrhs_eq]
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by norm_num))) hc_nn)

open Classical in
/-- **Unified Simultaneous Prefix+Suffix Multi-Donor Decoupling (`avgPaths_occurs_pre_suf_dom_le`)**:
For `1 ≤ b_pre`, `b_pre + 2 ≤ b_post`, `4 ≤ b_post ≤ 9`, `5 * b_pre + 11 ≤ 10 + t`, and every label of `c`
having `10 + t + u.1 ≤ 5 * b_post`:
- If `10 + t + (k - 1) + 10 ≤ 5 * b_post`: paying donors get `c_suf = 1`, `ν_suf = mixTailProb (3/1024)`.
- If `10 + t + (k - 1) ≤ 5 * b_post < 10 + t + (k - 1) + 10`: paying donors get `c_suf = firstHitFactor δ`,
  `ν_suf = ringTailProb (9 - b_post) .ON_P`. -/
theorem avgPaths_occurs_pre_suf_dom_le {q t v k b_pre b_post : ℕ} {xs : Row} {c : Cert}
    (p : Pos) (pid : PathID)
    (hbpre : 1 ≤ b_pre) (hgap_b : b_pre + 2 ≤ b_post) (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9)
    (ht : t + k ≤ 39) (hk1 : 1 ≤ k) (hk10 : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (hpre_gap : 5 * b_pre + 11 ≤ 10 + t) (hpost_gap : 10 + t + (k - 1) ≤ 5 * b_post)
    (hc : c ∈ trees k 0 xs)
    (c_suf : ℚ) (hc_nn : 0 ≤ c_suf) (pOnPay : ℚ) (hp0 : 0 ≤ pOnPay) (hp1 : pOnPay ≤ 1)
    (hpay_dom : ∀ u (hu : u ∈ c), ∀ (E : PathID → Prop),
      (∀ a b, (splitPath (10 + t + u.1 + 1) (by
        have hbd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu; omega) a).1 =
        (splitPath (10 + t + u.1 + 1) (by
          have hbd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu; omega) b).1 → (E a ↔ E b)) →
      (∀ a, E a → (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2) →
      ∀ (Gs : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ),
        (∀ Ms, 0 ≤ Gs Ms) → (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → Gs M1 ≤ Gs M2) →
        pSum E (fun a => Gs (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
          (pCard E : ℚ) * c_suf *
            ∑ Ms, mixTailProb pOnPay (9 - b_post) Ms * Gs Ms)
    (M_suf : ℚ)
    (hMsuf_ge : (∑ Ms : Fin q → Fin (9 - b_post + 1) → Fin 32 × Fin 32,
      (∏ i : Fin q, mixTailProb (if i.val < c.length then pOnPay else 3 / 1024) (9 - b_post) (Ms i)) *
        (∏ j : Fin (9 - b_post + 1), blockCovExact (fun d => Ms d j))) ≤ M_suf) :
    avgPaths q (fun ps =>
        if occurs (pathSet p ps) (10 + t) v c then
          (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b.val < b_pre ∨ b_post ≤ b.val),
            blockPayoffDirect p pid ps b)
        else 0) ≤
      (q.descFactorial c.length : ℚ) * ((1 / 2048 : ℚ) * c_suf) ^ c.length *
        (seamPrefixBlocksExact q b_pre * M_suf) := by
  let m := c.length
  let kTail := 9 - b_post
  let PreT := Fin b_pre → Fin 32 × Fin 32
  let SufT := Fin (kTail + 1) → Fin 32 × Fin 32
  let PairT := PreT × SufT
  let pairLe (x y : PairT) : Prop :=
    (∀ b : Fin b_pre, mask2Le (x.1 b) (y.1 b)) ∧ (∀ j : Fin (kTail + 1), mask2Le (x.2 j) (y.2 j))
  have hpairLe_refl : ∀ x : PairT, pairLe x x := fun _ => ⟨fun _ => mask2Le_refl _, fun _ => mask2Le_refl _⟩
  let pairOf (T : FullTrace) : PairT :=
    (fun b => T ⟨b.val, by omega⟩, fun j => T ⟨b_post + j.val, by omega⟩)
  let Fpre : (Fin q → PreT) → ℚ := fun Xs => ∏ b : Fin b_pre, blockCovExact (fun d => Xs d b)
  let Fsuf : (Fin q → SufT) → ℚ := fun Ys => ∏ j : Fin (kTail + 1), blockCovExact (fun d => Ys d j)
  let Fpair : (Fin q → PairT) → ℚ := fun Zs => Fpre (fun d => (Zs d).1) * Fsuf (fun d => (Zs d).2)
  have hFpre_nn : ∀ Xs, 0 ≤ Fpre Xs := fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _
  have hFsuf_nn : ∀ Ys, 0 ≤ Fsuf Ys := fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _
  have hFpair_nn : ∀ Zs, 0 ≤ Fpair Zs := fun Zs => mul_nonneg (hFpre_nn _) (hFsuf_nn _)
  have hFpair_mono : ∀ Z1 Z2, (∀ d, pairLe (Z1 d) (Z2 d)) → Fpair Z1 ≤ Fpair Z2 := fun Z1 Z2 hZ =>
    mul_le_mul
      (Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun b _ => blockCovExact_mono fun d => (hZ d).1 b)
      (Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun j _ => blockCovExact_mono fun d => (hZ d).2 j)
      (hFsuf_nn _) (hFpre_nn _)
  have hprod_eq : ∀ ps : Fin q → PathID,
      (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b.val < b_pre ∨ b_post ≤ b.val),
        blockPayoffDirect p pid ps b) =
      Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) := by
    intro ps
    let S1 : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b.val < b_pre)
    let S2 : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b_post ≤ b.val)
    have hun : Finset.univ.filter (fun b : Fin 10 => b.val < b_pre ∨ b_post ≤ b.val) = S1 ∪ S2 := by
      ext b; simp [S1, S2]
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hun, Finset.prod_union hdisj]
    dsimp only [Fpair, Fpre, Fsuf, pairOf]
    congr 1
    · refine Finset.prod_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
        (fun b _ => blockPayoffDirect_eq_blockCovExact p pid ps b)
    · refine Finset.prod_bij (fun b hb => ⟨b.val - b_post, by have := b.isLt; have := (Finset.mem_filter.mp hb).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (fun j _ => ⟨⟨b_post + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩)
        (fun b hb => by
          rw [blockPayoffDirect_eq_blockCovExact p pid ps b]
          congr 1; funext d; congr 1; apply Fin.ext
          have := (Finset.mem_filter.mp hb).2; dsimp only; omega)
  simp_rw [hprod_eq]
  let P_emb (f : Fin m ↪ Fin q) (i : Fin q) (a : PathID) : Prop :=
    if h : ∃ j : Fin m, f j = i then pays (10 + t) v (pathOf p a) (c.get (Classical.choose h)) else True
  have hpt : ∀ ps : Fin q → PathID,
      (if occurs (pathSet p ps) (10 + t) v c then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0) ≤
      ∑ f : Fin m ↪ Fin q,
        if (∀ i : Fin q, P_emb f i (ps i)) then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0 := by
    intro ps
    by_cases hocc : occurs (pathSet p ps) (10 + t) v c
    · rw [if_pos hocc]
      have hex : ∀ j : Fin m, ∃ d : Fin q, pays (10 + t) v (pathOf p (ps d)) (c.get j) := fun j => by
        obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hocc (c.get j) (List.get_mem c j); exact ⟨d, hd⟩
      let fFun : Fin m → Fin q := fun j => Classical.choose (hex j)
      have hf_inj : Function.Injective fFun := by
        intro j1 j2 heq
        have hnodup := (label_bounds_gen k 0 xs.length xs (by simp) c hc).1
        have h1 := Classical.choose_spec (hex j1)
        have h2 : pays (10 + t) v (pathOf p (ps (fFun j1))) (c.get j2) := heq ▸ Classical.choose_spec (hex j2)
        have hlab := pays_unique_gen hk10 hm hc (pathOf p (ps (fFun j1))) (by omega)
          (List.get_mem c j1) (List.get_mem c j2) h1 h2
        exact (List.Nodup.get_inj_iff hnodup).mp hlab
      let f0 : Fin m ↪ Fin q := ⟨fFun, hf_inj⟩
      have hf0_sat : ∀ i : Fin q, P_emb f0 i (ps i) := fun i => by
        dsimp only [P_emb]; split_ifs with h
        let j : Fin m := Classical.choose h
        have hj : f0 j = i := Classical.choose_spec h
        have hspec : pays (10 + t) v (pathOf p (ps (f0 j))) (c.get j) := Classical.choose_spec (hex j)
        rwa [hj] at hspec
      calc Fpair (fun d => pairOf (singleFullTrace p pid (ps d)))
          = if (∀ i : Fin q, P_emb f0 i (ps i)) then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0 :=
            (if_pos hf0_sat).symm
        _ ≤ _ := Finset.single_le_sum (f := fun g : Fin m ↪ Fin q =>
            if (∀ i : Fin q, P_emb g i (ps i)) then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0)
            (fun _ _ => by split_ifs <;> [exact hFpair_nn _; exact le_rfl]) (Finset.mem_univ f0)
    · rw [if_neg hocc]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hFpair_nn _; exact le_rfl]
  -- Marginal seam prefix distribution on `PreT`:
  let νPre (x : PreT) : ℚ :=
    ∑ T ∈ Finset.univ.filter (fun T : FullTrace => (fun b : Fin b_pre => T ⟨b.val, by omega⟩) = x), seamFullProb T
  have hνPre_nn : ∀ x, 0 ≤ νPre x := fun _ => Finset.sum_nonneg fun _ _ => seamFullProb_nonneg _
  have hpush_pre : ∀ (H : PreT → ℚ),
      (∑ x : PreT, νPre x * H x) = ∑ T : FullTrace, seamFullProb T * H (fun b => T ⟨b.val, by omega⟩) := by
    intro H
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : FullTrace => fun b : Fin b_pre => T ⟨b.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [νPre]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
  have hpre_prod_eq :
      (∑ Xs : Fin q → PreT, (∏ i : Fin q, νPre (Xs i)) * Fpre Xs) = seamPrefixBlocksExact q b_pre := by
    -- Push `seamPrefixBlocksExact` from `FullTrace` to `PreT`!
    unfold seamPrefixBlocksExact
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun Ts : Fin q → FullTrace => fun d => (fun b : Fin b_pre => Ts d ⟨b.val, by omega⟩))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun Xs _ => ?_
    have hF_const : ∀ Ts : Fin q → FullTrace,
        (fun d => fun b : Fin b_pre => Ts d ⟨b.val, by omega⟩) = Xs →
        (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b.val < b_pre),
          blockCovExact (fun d => Ts d b)) = Fpre Xs := by
      intro Ts hTs
      dsimp only [Fpre]
      refine Finset.prod_bij (fun b hb => ⟨b.val, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
        (fun b hb => by
          congr 1; funext d; have := congrFun (congrFun hTs d) ⟨b.val, (Finset.mem_filter.mp hb).2⟩
          simpa using this)
    have hpull :
        (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace =>
            (fun d => fun b : Fin b_pre => Ts d ⟨b.val, by omega⟩) = Xs),
          (∏ d : Fin q, seamFullProb (Ts d)) *
            ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => b.val < b_pre), blockCovExact (fun d => Ts d b)) =
        (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace =>
            (fun d => fun b : Fin b_pre => Ts d ⟨b.val, by omega⟩) = Xs),
          ∏ d : Fin q, seamFullProb (Ts d)) * Fpre Xs := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Ts hTs => by rw [hF_const Ts (Finset.mem_filter.mp hTs).2]
    rw [hpull]; congr 1
    dsimp only [νPre]
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Ts _ => ?_
    by_cases h : (fun d => fun b : Fin b_pre => Ts d ⟨b.val, by omega⟩) = Xs
    · rw [if_pos h]; exact Finset.prod_congr rfl fun d _ => if_pos (congrFun h d)
    · rw [if_neg h]
      have hex : ∃ d : Fin q, (fun b : Fin b_pre => Ts d ⟨b.val, by omega⟩) ≠ Xs d := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨d0, hd0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ d0) (if_neg hd0)
  have hper_f : ∀ f : Fin m ↪ Fin q,
      avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
        then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0) ≤
      ((1 / 2048 : ℚ) * c_suf) ^ m * (seamPrefixBlocksExact q b_pre * M_suf) := by
    intro f
    let ν₁ : Fin q → PairT → ℚ := fun i z =>
      (pCard (fun a => P_emb f i a ∧ pairOf (singleFullTrace p pid a) = z) : ℚ) / (2 ^ 50 : ℚ)
    let ν₂ : Fin q → PairT → ℚ := fun i z =>
      if (∃ j : Fin m, f j = i) then
        ((1 / 2048 : ℚ) * c_suf) * (νPre z.1 * mixTailProb pOnPay kTail z.2)
      else
        νPre z.1 * mixTailProb (3 / 1024) kTail z.2
    have hL_eq : avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
          then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0) =
        ∑ Zs : Fin q → PairT, (∏ i : Fin q, ν₁ i (Zs i)) * Fpair Zs := by
      have hfull : avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
            then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0) =
          ∑ Ts : Fin q → FullTrace,
            (∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
              Fpair (fun d => pairOf (Ts d)) := by
        have h := avgPaths_event_eq_sum_fullTrace_loc p pid (P_emb f) (fun Ts => Fpair (fun d => pairOf (Ts d)))
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      rw [hfull, ← Finset.sum_fiberwise_of_maps_to
        (g := fun Ts : Fin q → FullTrace => fun d => pairOf (Ts d)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun Zs _ => ?_
      have hpull :
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => pairOf (Ts d)) = Zs),
            (∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
              Fpair (fun d => pairOf (Ts d))) =
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => pairOf (Ts d)) = Zs),
            ∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
            Fpair Zs := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Ts hTs => by rw [(Finset.mem_filter.mp hTs).2]
      rw [hpull]; congr 1
      have hν1_eq : ∀ i : Fin q, ν₁ i (Zs i) =
          ∑ T ∈ Finset.univ.filter (fun T : FullTrace => pairOf T = Zs i),
            (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = T) : ℚ) / (2 ^ 50 : ℚ) := by
        intro i; dsimp only [ν₁]; rw [← Finset.sum_div, ← Nat.cast_sum]
        exact congrArg (fun x : ℕ => (x : ℚ) / (2 ^ 50 : ℚ))
          (pCard_fiber_eq_sum p pid pairOf (P_emb f i) (Zs i))
      rw [Finset.sum_filter]
      simp_rw [hν1_eq, Finset.sum_filter]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun Ts _ => ?_
      by_cases h : (fun d => pairOf (Ts d)) = Zs
      · rw [if_pos h]; exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
      · rw [if_neg h]
        have hex : ∃ i : Fin q, pairOf (Ts i) ≠ Zs i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
    rw [hL_eq]
    have hdom : (∑ Zs : Fin q → PairT, (∏ i : Fin q, ν₁ i (Zs i)) * Fpair Zs) ≤
        ∑ Zs : Fin q → PairT, (∏ i : Fin q, ν₂ i (Zs i)) * Fpair Zs := by
      refine hybrid_hetero_dom_pub pairLe hpairLe_refl ν₁ ν₂
        (fun i z => div_nonneg (Nat.cast_nonneg _) (by positivity))
        (fun i z => by
          dsimp only [ν₂]; split_ifs
          · exact mul_nonneg (mul_nonneg (by norm_num) hc_nn) (mul_nonneg (hνPre_nn _) (mixTailProb_nonneg hp0 hp1 _ _))
          · exact mul_nonneg (hνPre_nn _) (mixTailProb_nonneg (by norm_num) (by norm_num) _ _))
        (fun i G hG_nn hG_mono => ?_) Fpair hFpair_nn hFpair_mono
      have hL1 : (∑ z : PairT, ν₁ i z * G z) =
          avgPaths1 (fun a => if P_emb f i a then G (pairOf (singleFullTrace p pid a)) else 0) := by
        unfold avgPaths1
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PathID => pairOf (singleFullTrace p pid a))
          (fun _ _ => Finset.mem_univ _), Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only [ν₁]; rw [div_mul_eq_mul_div]; refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
        have heq_f : pFinset (fun a => P_emb f i a ∧ pairOf (singleFullTrace p pid a) = z) =
            (Finset.univ.filter fun a : PathID => pairOf (singleFullTrace p pid a) = z).filter (P_emb f i) := by
          ext a; simp [mem_pFinset, and_comm]
        rw [pCard_def, heq_f, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hza := (Finset.mem_filter.mp ha).2
        by_cases hP : P_emb f i a
        · rw [if_pos hP, if_pos hP, Nat.cast_one, one_mul, hza]
        · rw [if_neg hP, if_neg hP]
      rw [hL1]
      dsimp only [P_emb, ν₂]
      split_ifs with h
      · let j := Classical.choose h
        let u := c.get j
        have hu_mem : u ∈ c := List.get_mem c j
        have hu_bd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu_mem
        have hhit := avgPaths1_pre_suf_index_hit_le p pid (b_pre := b_pre) (b_post := b_post)
          (M := 10 + t + u.1) (v := slot (10 + t + u.1) v u.2)
          hbpre (by omega) hb9 (by omega) (by omega) (prev_lt _ _)
          c_suf hc_nn (mixTailProb pOnPay kTail) (mixTailProb_nonneg hp0 hp1 kTail)
          (hpay_dom u hu_mem) G hG_nn (fun x1 x2 h1 h2 => hG_mono x1 x2 ⟨h1, h2⟩)
        have hif_eq : (fun a : PathID => if pays (10 + t) v (pathOf p a) u
            then G (pairOf (singleFullTrace p pid a)) else 0) =
            (fun a : PathID => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2
            then G (fun b => singleBlockMask p pid a ⟨b.val, by omega⟩,
                    fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩) else 0) :=
          funext fun a => by
            by_cases hp : (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2 <;>
              simp [pays, hp, pairOf, singleFullTrace]
        rw [hif_eq]
        refine hhit.trans (le_of_eq ?_)
        rw [Fintype.sum_prod_type]
        have hpush2 :
            (∑ x : PreT, ∑ y : SufT,
              ((1 / 2048 : ℚ) * c_suf) * (νPre x * mixTailProb pOnPay kTail y) * G (x, y)) =
            ((1 / 2048 : ℚ) * c_suf) *
              ∑ x : PreT, νPre x * ∑ y : SufT, mixTailProb pOnPay kTail y * G (x, y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [hpush2, hpush_pre]
        congr 1; refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Ms _ => by ring
      · -- Free donor: `realFullProb ≤ seamFullProb`, then `seamFullProb_pre_suf_mix_le` per prefix `x`!
        rw [avgPaths1_eq_sum_realFullProb_loc p pid (fun T => G (pairOf T))]
        have h1 := single_fullTrace_dom p pid (fun T => G (pairOf T))
          (fun _ => hG_nn _) (fun T1 T2 hT => hG_mono _ _ ⟨fun b => hT _, fun j => hT _⟩)
        -- Partition `∑ T, seamFullProb T * G (pairOf T)` by `x : PreT`, apply `seamFullProb_pre_suf_mix_le` to `1_{pre = x}`!
        have h2 : (∑ T : FullTrace, seamFullProb T * G (pairOf T)) ≤
            ∑ z : PairT, (νPre z.1 * mixTailProb (3 / 1024) kTail z.2) * G z := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : FullTrace => fun b : Fin b_pre => T ⟨b.val, by omega⟩)
            (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun x _ => ?_
          let Gx : FullTrace → ℚ := fun T => if (fun b : Fin b_pre => T ⟨b.val, by omega⟩) = x then 1 else 0
          let Gy : (Fin (10 - b_post) → Fin 32 × Fin 32) → ℚ := fun M => G (x, fun j => M ⟨j.val, by omega⟩)
          have hL_x :
              (∑ T ∈ Finset.univ.filter (fun T : FullTrace => (fun b : Fin b_pre => T ⟨b.val, by omega⟩) = x),
                seamFullProb T * G (pairOf T)) =
              ∑ T : FullTrace, seamFullProb T * (Gx T * Gy (fun j => T ⟨b_post + j.val, by omega⟩)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            dsimp only [Gx, Gy, pairOf]
            by_cases hx : (fun b : Fin b_pre => T ⟨b.val, by omega⟩) = x
            · rw [if_pos hx, if_pos hx, one_mul, hx]
            · rw [if_neg hx, if_neg hx, zero_mul, mul_zero]
          rw [hL_x]
          have hdec := seamFullProb_pre_suf_mix_le hgap_b hb4 hb9
            Gx (fun T => by dsimp only [Gx]; split_ifs <;> norm_num)
            (fun T1 T2 hT => by
              dsimp only [Gx]
              have heq : (fun b : Fin b_pre => T1 ⟨b.val, by omega⟩) = (fun b : Fin b_pre => T2 ⟨b.val, by omega⟩) :=
                funext fun b => hT ⟨b.val, by omega⟩ b.isLt
              rw [heq])
            Gy (fun _ => hG_nn _) (fun _ _ hM => hG_mono _ _ ⟨fun _ => mask2Le_refl _, fun j => hM _⟩)
          refine hdec.trans (le_of_eq ?_)
          have hpre_eq : (∑ T : FullTrace, seamFullProb T * Gx T) = νPre x := by
            dsimp only [νPre, Gx]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
          rw [hpre_eq]
          let eK : (Fin (10 - b_post) → Fin 32 × Fin 32) ≃ SufT :=
            { toFun := fun M j => M ⟨j.val, by omega⟩
              invFun := fun M j => M ⟨j.val, by omega⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← eK.symm.sum_comp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hye : (fun j : Fin (9 - b_post + 1) => eK.symm y ⟨j.val, by omega⟩) = y := funext fun _ => rfl
          dsimp only [Gy]; rw [hye]; ring
        exact h1.trans h2
    refine hdom.trans ?_
    -- Factor `((1/2048)*c_suf)^m`, `Fpre`, and `Fsuf`!
    have hcard_range : (Finset.univ.filter fun i : Fin q => ∃ j : Fin m, f j = i).card = m := by
      trans (Finset.univ : Finset (Fin m)).card
      · refine Finset.card_bij (fun i hi => Classical.choose (Finset.mem_filter.mp hi).2)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb he => by
            rw [← Classical.choose_spec (Finset.mem_filter.mp ha).2,
              ← Classical.choose_spec (Finset.mem_filter.mp hb).2, he])
          (fun j _ => ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩,
            f.injective (Classical.choose_spec (show ∃ j', f j' = f j from ⟨j, rfl⟩))⟩)
      · rw [Finset.card_univ, Fintype.card_fin]
    let ePair : (Fin q → PairT) ≃ (Fin q → PreT) × (Fin q → SufT) := Equiv.arrowProdEquivProdArrow _ _ _
    have hsplit_sum :
        (∑ Zs : Fin q → PairT, (∏ i : Fin q, ν₂ i (Zs i)) * Fpair Zs) =
        ((1 / 2048 : ℚ) * c_suf) ^ m *
          (∑ Xs : Fin q → PreT, (∏ i : Fin q, νPre (Xs i)) * Fpre Xs) *
          (∑ Ys : Fin q → SufT,
            (∏ i : Fin q, mixTailProb (if (∃ j : Fin m, f j = i) then pOnPay else 3 / 1024) kTail (Ys i)) * Fsuf Ys) := by
      rw [← ePair.symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (Xs : Fin q → PreT) (Ys : Fin q → SufT),
          (∏ i : Fin q, ν₂ i (ePair.symm (Xs, Ys) i)) * Fpair (ePair.symm (Xs, Ys)) =
          (((1 / 2048 : ℚ) * c_suf) ^ m * ((∏ i : Fin q, νPre (Xs i)) * Fpre Xs)) *
            ((∏ i : Fin q, mixTailProb (if (∃ j : Fin m, f j = i) then pOnPay else 3 / 1024) kTail (Ys i)) * Fsuf Ys) := by
        intro Xs Ys
        have hfac : ∀ i : Fin q, ν₂ i (Xs i, Ys i) =
            (if (∃ j : Fin m, f j = i) then (1 / 2048 : ℚ) * c_suf else 1) *
              (νPre (Xs i) * mixTailProb (if (∃ j : Fin m, f j = i) then pOnPay else 3 / 1024) kTail (Ys i)) := by
          intro i; dsimp only [ν₂]; split_ifs <;> simp
        change (∏ i : Fin q, ν₂ i (Xs i, Ys i)) * (Fpre Xs * Fsuf Ys) = _
        simp_rw [hfac, Finset.prod_mul_distrib]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_range]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum, mul_assoc]
    rw [hsplit_sum, hpre_prod_eq]
    -- Permute `Fin q` so `range f` maps to `{i | i.val < m}`!
    have hm_le_q : m ≤ q := by
      have := Fintype.card_le_of_injective f f.injective; simpa using this
    let ePerm : Fin q ≃ Fin q :=
      (Equiv.ofBijective (fun i : Fin q =>
        if h : i.val < m then f ⟨i.val, h⟩
        else (remEquiv f ⟨i.val - m, by omega⟩).val)
        (Finite.injective_iff_bijective.mp fun a b hab => by
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by simpa using congrArg Fin.val (f.injective hab))
          · exact ((remEquiv f ⟨b.val - m, by omega⟩).2 ⟨⟨a.val, ha⟩, hab⟩).elim
          · exact ((remEquiv f ⟨a.val - m, by omega⟩).2 ⟨⟨b.val, hb⟩, hab.symm⟩).elim
          · have heq := (remEquiv f).injective (Subtype.ext hab)
            have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)))
    have hperm_hit : ∀ i : Fin q, (∃ j : Fin m, f j = ePerm i) ↔ i.val < m := by
      intro i
      change (∃ j : Fin m, f j = if h : i.val < m then f ⟨i.val, h⟩ else (remEquiv f ⟨i.val - m, by omega⟩).val) ↔ i.val < m
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => ⟨⟨i.val, hi⟩, rfl⟩⟩
      · constructor
        · rintro ⟨j, hj⟩; exact ((remEquiv f ⟨i.val - m, by omega⟩).2 ⟨j, hj⟩).elim
        · intro h; exact (hi h).elim
    have hperm_suf :
        (∑ Ys : Fin q → SufT,
          (∏ i : Fin q, mixTailProb (if (∃ j : Fin m, f j = i) then pOnPay else 3 / 1024) kTail (Ys i)) * Fsuf Ys) =
        ∑ Ys : Fin q → SufT,
          (∏ i : Fin q, mixTailProb (if i.val < m then pOnPay else 3 / 1024) kTail (Ys i)) * Fsuf Ys := by
      let eArr : (Fin q → SufT) ≃ (Fin q → SufT) := Equiv.arrowCongr ePerm (Equiv.refl SufT)
      rw [← eArr.sum_comp]
      refine Finset.sum_congr rfl fun Ys _ => ?_
      congr 1
      · rw [← ePerm.prod_comp]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hY : eArr Ys (ePerm i) = Ys i := by simp [eArr]
        rw [hY]; simp only [hperm_hit i]
      · dsimp only [Fsuf]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact blockCovExact_perm ePerm.symm (fun d => Ys d j)
    rw [hperm_suf, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hMsuf_ge (seamPrefixBlocksExact_nonneg q b_pre))
      (pow_nonneg (mul_nonneg (by norm_num) hc_nn) m)
  calc avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c
          then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin m ↪ Fin q,
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0) := avgPaths_mono q hpt
    _ = ∑ f : Fin m ↪ Fin q, avgPaths q (fun ps =>
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fpair (fun d => pairOf (singleFullTrace p pid (ps d))) else 0) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _f : Fin m ↪ Fin q, ((1 / 2048 : ℚ) * c_suf) ^ m * (seamPrefixBlocksExact q b_pre * M_suf) :=
        Finset.sum_le_sum fun f _ => hper_f f
    _ = (q.descFactorial m : ℚ) * ((1 / 2048 : ℚ) * c_suf) ^ m * (seamPrefixBlocksExact q b_pre * M_suf) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]

open Classical in
/-- **Pure-Suffix Decoupling (`avgPaths_occurs_suffix_dom_le`)** (`b_pre = 0`, `4 ≤ b_post ≤ 9`):
supports both `mixTailProb (3 / 1024)` (`δ ≥ 10`, `c_suf = 1`) and `firstHitFactor δ` (`δ < 10`, `.ON_P`)! -/
theorem avgPaths_occurs_suffix_dom_le {q t v k b_post : ℕ} {xs : Row} {c : Cert}
    (p : Pos) (pid : PathID)
    (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9)
    (ht : t + k ≤ 39) (_hk1 : 1 ≤ k) (hk10 : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (_hpost_gap : 10 + t + (k - 1) ≤ 5 * b_post)
    (hc : c ∈ trees k 0 xs)
    (c_suf : ℚ) (hc_nn : 0 ≤ c_suf) (pOnPay : ℚ) (hp0 : 0 ≤ pOnPay) (hp1 : pOnPay ≤ 1)
    (hpay_dom : ∀ u (hu : u ∈ c), ∀ (E : PathID → Prop),
      (∀ a b, (splitPath (10 + t + u.1 + 1) (by
        have hbd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu; omega) a).1 =
        (splitPath (10 + t + u.1 + 1) (by
          have hbd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu; omega) b).1 → (E a ↔ E b)) →
      (∀ a, E a → (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2) →
      ∀ (Gs : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ),
        (∀ Ms, 0 ≤ Gs Ms) → (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → Gs M1 ≤ Gs M2) →
        pSum E (fun a => Gs (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
          (pCard E : ℚ) * c_suf *
            ∑ Ms, mixTailProb pOnPay (9 - b_post) Ms * Gs Ms)
    (M_suf : ℚ)
    (hMsuf_ge : (∑ Ms : Fin q → Fin (9 - b_post + 1) → Fin 32 × Fin 32,
      (∏ i : Fin q, mixTailProb (if i.val < c.length then pOnPay else 3 / 1024) (9 - b_post) (Ms i)) *
        (∏ j : Fin (9 - b_post + 1), blockCovExact (fun d => Ms d j))) ≤ M_suf) :
    avgPaths q (fun ps =>
        if occurs (pathSet p ps) (10 + t) v c then
          (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
            blockPayoffDirect p pid ps b)
        else 0) ≤
      (q.descFactorial c.length : ℚ) * (marginal t * c_suf) ^ c.length * M_suf := by
  let m := c.length
  let kTail := 9 - b_post
  let SufT := Fin (kTail + 1) → Fin 32 × Fin 32
  let sufLe (x y : SufT) : Prop := ∀ j : Fin (kTail + 1), mask2Le (x j) (y j)
  have hsufLe_refl : ∀ x : SufT, sufLe x x := fun _ _ => mask2Le_refl _
  let sufOf (T : FullTrace) : SufT := fun j => T ⟨b_post + j.val, by omega⟩
  let Fsuf : (Fin q → SufT) → ℚ := fun Ys => ∏ j : Fin (kTail + 1), blockCovExact (fun d => Ys d j)
  have hFsuf_nn : ∀ Ys, 0 ≤ Fsuf Ys := fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _
  have hFsuf_mono : ∀ Y1 Y2, (∀ d, sufLe (Y1 d) (Y2 d)) → Fsuf Y1 ≤ Fsuf Y2 := fun _ _ hY =>
    Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun j _ => blockCovExact_mono fun d => hY d j
  have hprod_eq : ∀ ps : Fin q → PathID,
      (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
        blockPayoffDirect p pid ps b) =
      Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) := by
    intro ps; dsimp only [Fsuf, sufOf]
    refine Finset.prod_bij (fun b hb => ⟨b.val - b_post, by have := b.isLt; have := (Finset.mem_filter.mp hb).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun j _ => ⟨⟨b_post + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩)
      (fun b hb => by
        rw [blockPayoffDirect_eq_blockCovExact p pid ps b]
        congr 1; funext d; congr 1; apply Fin.ext
        have := (Finset.mem_filter.mp hb).2; dsimp only; omega)
  simp_rw [hprod_eq]
  let P_emb (f : Fin m ↪ Fin q) (i : Fin q) (a : PathID) : Prop :=
    if h : ∃ j : Fin m, f j = i then pays (10 + t) v (pathOf p a) (c.get (Classical.choose h)) else True
  have hpt : ∀ ps : Fin q → PathID,
      (if occurs (pathSet p ps) (10 + t) v c then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) ≤
      ∑ f : Fin m ↪ Fin q,
        if (∀ i : Fin q, P_emb f i (ps i)) then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0 := by
    intro ps
    by_cases hocc : occurs (pathSet p ps) (10 + t) v c
    · rw [if_pos hocc]
      have hex : ∀ j : Fin m, ∃ d : Fin q, pays (10 + t) v (pathOf p (ps d)) (c.get j) := fun j => by
        obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hocc (c.get j) (List.get_mem c j); exact ⟨d, hd⟩
      let fFun : Fin m → Fin q := fun j => Classical.choose (hex j)
      have hf_inj : Function.Injective fFun := by
        intro j1 j2 heq
        have hnodup := (label_bounds_gen k 0 xs.length xs (by simp) c hc).1
        have h1 := Classical.choose_spec (hex j1)
        have h2 : pays (10 + t) v (pathOf p (ps (fFun j1))) (c.get j2) := heq ▸ Classical.choose_spec (hex j2)
        have hlab := pays_unique_gen hk10 hm hc (pathOf p (ps (fFun j1))) (by omega)
          (List.get_mem c j1) (List.get_mem c j2) h1 h2
        exact (List.Nodup.get_inj_iff hnodup).mp hlab
      let f0 : Fin m ↪ Fin q := ⟨fFun, hf_inj⟩
      have hf0_sat : ∀ i : Fin q, P_emb f0 i (ps i) := fun i => by
        dsimp only [P_emb]; split_ifs with h
        let j : Fin m := Classical.choose h
        have hj : f0 j = i := Classical.choose_spec h
        have hspec : pays (10 + t) v (pathOf p (ps (f0 j))) (c.get j) := Classical.choose_spec (hex j)
        rwa [hj] at hspec
      calc Fsuf (fun d => sufOf (singleFullTrace p pid (ps d)))
          = if (∀ i : Fin q, P_emb f0 i (ps i)) then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0 :=
            (if_pos hf0_sat).symm
        _ ≤ _ := Finset.single_le_sum (f := fun g : Fin m ↪ Fin q =>
            if (∀ i : Fin q, P_emb g i (ps i)) then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0)
            (fun _ _ => by split_ifs <;> [exact hFsuf_nn _; exact le_rfl]) (Finset.mem_univ f0)
    · rw [if_neg hocc]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hFsuf_nn _; exact le_rfl]
  have hper_f : ∀ f : Fin m ↪ Fin q,
      avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
        then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) ≤
      (marginal t * c_suf) ^ m * M_suf := by
    intro f
    let ν₁ : Fin q → SufT → ℚ := fun i y =>
      (pCard (fun a => P_emb f i a ∧ sufOf (singleFullTrace p pid a) = y) : ℚ) / (2 ^ 50 : ℚ)
    let ν₂ : Fin q → SufT → ℚ := fun i y =>
      if (∃ j : Fin m, f j = i) then (marginal t * c_suf) * mixTailProb pOnPay kTail y
      else mixTailProb (3 / 1024) kTail y
    have hL_eq : avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) =
        ∑ Ys : Fin q → SufT, (∏ i : Fin q, ν₁ i (Ys i)) * Fsuf Ys := by
      have hfull : avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
            then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) =
          ∑ Ts : Fin q → FullTrace,
            (∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
              Fsuf (fun d => sufOf (Ts d)) := by
        have h := avgPaths_event_eq_sum_fullTrace_loc p pid (P_emb f) (fun Ts => Fsuf (fun d => sufOf (Ts d)))
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      rw [hfull, ← Finset.sum_fiberwise_of_maps_to (g := fun Ts : Fin q → FullTrace => fun d => sufOf (Ts d))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun Ys _ => ?_
      have hpull :
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => sufOf (Ts d)) = Ys),
            (∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
              Fsuf (fun d => sufOf (Ts d))) =
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => sufOf (Ts d)) = Ys),
            ∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
            Fsuf Ys := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Ts hTs => by rw [(Finset.mem_filter.mp hTs).2]
      rw [hpull]; congr 1
      have hν1_eq : ∀ i : Fin q, ν₁ i (Ys i) =
          ∑ T ∈ Finset.univ.filter (fun T : FullTrace => sufOf T = Ys i),
            (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = T) : ℚ) / (2 ^ 50 : ℚ) := by
        intro i; dsimp only [ν₁]; rw [← Finset.sum_div, ← Nat.cast_sum]
        exact congrArg (fun x : ℕ => (x : ℚ) / (2 ^ 50 : ℚ))
          (pCard_fiber_eq_sum p pid sufOf (P_emb f i) (Ys i))
      rw [Finset.sum_filter]
      simp_rw [hν1_eq, Finset.sum_filter]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun Ts _ => ?_
      by_cases h : (fun d => sufOf (Ts d)) = Ys
      · rw [if_pos h]; exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
      · rw [if_neg h]
        have hex : ∃ i : Fin q, sufOf (Ts i) ≠ Ys i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
    rw [hL_eq]
    have hdom : (∑ Ys : Fin q → SufT, (∏ i : Fin q, ν₁ i (Ys i)) * Fsuf Ys) ≤
        ∑ Ys : Fin q → SufT, (∏ i : Fin q, ν₂ i (Ys i)) * Fsuf Ys := by
      refine hybrid_hetero_dom_pub sufLe hsufLe_refl ν₁ ν₂
        (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
        (fun i y => by
          dsimp only [ν₂]; split_ifs
          · exact mul_nonneg (mul_nonneg (marginal_nn t) hc_nn) (mixTailProb_nonneg hp0 hp1 _ _)
          · exact mixTailProb_nonneg (by norm_num) (by norm_num) _ _)
        (fun i G hG_nn hG_mono => ?_) Fsuf hFsuf_nn hFsuf_mono
      have hL1 : (∑ y : SufT, ν₁ i y * G y) =
          avgPaths1 (fun a => if P_emb f i a then G (sufOf (singleFullTrace p pid a)) else 0) := by
        unfold avgPaths1
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PathID => sufOf (singleFullTrace p pid a))
          (fun _ _ => Finset.mem_univ _), Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [ν₁]; rw [div_mul_eq_mul_div]; refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
        have heq_f : pFinset (fun a => P_emb f i a ∧ sufOf (singleFullTrace p pid a) = y) =
            (Finset.univ.filter fun a : PathID => sufOf (singleFullTrace p pid a) = y).filter (P_emb f i) := by
          ext a; simp [mem_pFinset, and_comm]
        rw [pCard_def, heq_f, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hya := (Finset.mem_filter.mp ha).2
        by_cases hP : P_emb f i a
        · rw [if_pos hP, if_pos hP, Nat.cast_one, one_mul, hya]
        · rw [if_neg hP, if_neg hP]
      rw [hL1]
      dsimp only [P_emb, ν₂]
      split_ifs with h
      · let j := Classical.choose h
        let u := c.get j
        have hu_mem : u ∈ c := List.get_mem c j
        have hu_bd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu_mem
        let E : PathID → Prop := fun a => (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2
        have hdom1 := hpay_dom u hu_mem E
          (fun a1 a2 hab => by
            have := pathOf_index_depends_prefix p (10 + t + u.1 + 1) (by omega) hab (Nat.lt_succ_self _)
            simp only [E, this])
          (fun _ hE => hE) G hG_nn hG_mono
        have hcardE : (pCard E : ℚ) / (2 ^ 50 : ℚ) ≤ marginal t := by
          have h1 := avgPaths1_index_le p (t + u.1) (slot (10 + t + u.1) v u.2) (by omega)
          have h1' : avgPaths1 (fun a => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2 then (1 : ℚ) else 0) ≤
              marginal (t + u.1) := by simpa only [Nat.add_assoc] using h1
          have hm : marginal (t + u.1) ≤ marginal t := marginal_step_rat (by omega) (by omega)
          have heq : (pCard E : ℚ) / (2 ^ 50 : ℚ) =
              avgPaths1 (fun a => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2 then 1 else 0) := by
            unfold avgPaths1
            refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
            rw [pCard_def, Finset.card_eq_sum_ones, Nat.cast_sum, pFinset, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => by by_cases hE : E a <;> simp [E, hE]
          rw [heq]; exact h1'.trans hm
        have hif_eq : avgPaths1 (fun a => if pays (10 + t) v (pathOf p a) u
            then G (sufOf (singleFullTrace p pid a)) else 0) =
            pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) / (2 ^ 50 : ℚ) := by
          unfold avgPaths1 pSum
          refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
          rw [pFinset, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by
            by_cases hE : E a <;> simp [pays, E, hE, sufOf, singleFullTrace]
        rw [hif_eq]
        have hS_nn : 0 ≤ ∑ Ms : SufT, mixTailProb pOnPay kTail Ms * G Ms :=
          Finset.sum_nonneg fun Ms _ => mul_nonneg (mixTailProb_nonneg hp0 hp1 _ _) (hG_nn Ms)
        calc pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) / (2 ^ 50 : ℚ)
            ≤ ((pCard E : ℚ) * c_suf * ∑ Ms : SufT, mixTailProb pOnPay kTail Ms * G Ms) / (2 ^ 50 : ℚ) :=
              div_le_div_of_nonneg_right hdom1 (by positivity)
          _ = ((pCard E : ℚ) / (2 ^ 50 : ℚ)) * (c_suf * ∑ Ms : SufT, mixTailProb pOnPay kTail Ms * G Ms) := by ring
          _ ≤ marginal t * (c_suf * ∑ Ms : SufT, mixTailProb pOnPay kTail Ms * G Ms) :=
              mul_le_mul_of_nonneg_right hcardE (mul_nonneg hc_nn hS_nn)
          _ = ∑ Ms : SufT, (marginal t * c_suf * mixTailProb pOnPay kTail Ms) * G Ms := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · rw [avgPaths1_eq_sum_realFullProb_loc p pid (fun T => G (sufOf T))]
        have h1 := single_fullTrace_dom p pid (fun T => G (sufOf T)) (fun _ => hG_nn _)
          (fun T1 T2 hT => hG_mono _ _ fun j => hT _)
        exact h1.trans (seamFullProb_suffix_le_mix hb4 hb9 G hG_nn hG_mono)
    refine hdom.trans ?_
    have hcard_range : (Finset.univ.filter fun i : Fin q => ∃ j : Fin m, f j = i).card = m := by
      trans (Finset.univ : Finset (Fin m)).card
      · refine Finset.card_bij (fun i hi => Classical.choose (Finset.mem_filter.mp hi).2)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb he => by
            rw [← Classical.choose_spec (Finset.mem_filter.mp ha).2,
              ← Classical.choose_spec (Finset.mem_filter.mp hb).2, he])
          (fun j _ => ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩,
            f.injective (Classical.choose_spec (show ∃ j', f j' = f j from ⟨j, rfl⟩))⟩)
      · rw [Finset.card_univ, Fintype.card_fin]
    have hfac_prod : ∀ Ys : Fin q → SufT,
        (∏ i : Fin q, ν₂ i (Ys i)) =
        (marginal t * c_suf) ^ m *
          ∏ i : Fin q, mixTailProb (if (∃ j : Fin m, f j = i) then pOnPay else 3 / 1024) kTail (Ys i) := by
      intro Ys
      have hfac : ∀ i : Fin q, ν₂ i (Ys i) =
          (if (∃ j : Fin m, f j = i) then marginal t * c_suf else 1) *
            mixTailProb (if (∃ j : Fin m, f j = i) then pOnPay else 3 / 1024) kTail (Ys i) := by
        intro i; dsimp only [ν₂]; split_ifs <;> simp
      simp_rw [hfac, Finset.prod_mul_distrib]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_range]
    simp_rw [hfac_prod, mul_assoc, ← Finset.mul_sum]
    have hm_le_q : m ≤ q := by
      have := Fintype.card_le_of_injective f f.injective; simpa using this
    let ePerm : Fin q ≃ Fin q :=
      (Equiv.ofBijective (fun i : Fin q =>
        if h : i.val < m then f ⟨i.val, h⟩
        else (remEquiv f ⟨i.val - m, by omega⟩).val)
        (Finite.injective_iff_bijective.mp fun a b hab => by
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by simpa using congrArg Fin.val (f.injective hab))
          · exact ((remEquiv f ⟨b.val - m, by omega⟩).2 ⟨⟨a.val, ha⟩, hab⟩).elim
          · exact ((remEquiv f ⟨a.val - m, by omega⟩).2 ⟨⟨b.val, hb⟩, hab.symm⟩).elim
          · have heq := (remEquiv f).injective (Subtype.ext hab)
            have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)))
    have hperm_hit : ∀ i : Fin q, (∃ j : Fin m, f j = ePerm i) ↔ i.val < m := by
      intro i
      change (∃ j : Fin m, f j = if h : i.val < m then f ⟨i.val, h⟩ else (remEquiv f ⟨i.val - m, by omega⟩).val) ↔ i.val < m
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => ⟨⟨i.val, hi⟩, rfl⟩⟩
      · constructor
        · rintro ⟨j, hj⟩; exact ((remEquiv f ⟨i.val - m, by omega⟩).2 ⟨j, hj⟩).elim
        · intro h; exact (hi h).elim
    have hperm_suf :
        (∑ Ys : Fin q → SufT,
          (∏ i : Fin q, mixTailProb (if (∃ j : Fin m, f j = i) then pOnPay else 3 / 1024) kTail (Ys i)) * Fsuf Ys) =
        ∑ Ys : Fin q → SufT,
          (∏ i : Fin q, mixTailProb (if i.val < m then pOnPay else 3 / 1024) kTail (Ys i)) * Fsuf Ys := by
      let eArr : (Fin q → SufT) ≃ (Fin q → SufT) := Equiv.arrowCongr ePerm (Equiv.refl SufT)
      rw [← eArr.sum_comp]
      refine Finset.sum_congr rfl fun Ys _ => ?_
      congr 1
      · rw [← ePerm.prod_comp]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hY : eArr Ys (ePerm i) = Ys i := by simp [eArr]
        rw [hY]; simp only [hperm_hit i]
      · dsimp only [Fsuf]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact blockCovExact_perm ePerm.symm (fun d => Ys d j)
    rw [hperm_suf]
    exact mul_le_mul_of_nonneg_left hMsuf_ge (pow_nonneg (mul_nonneg (marginal_nn t) hc_nn) m)
  calc avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin m ↪ Fin q,
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) := avgPaths_mono q hpt
    _ = ∑ f : Fin m ↪ Fin q, avgPaths q (fun ps =>
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _f : Fin m ↪ Fin q, (marginal t * c_suf) ^ m * M_suf :=
        Finset.sum_le_sum fun f _ => hper_f f
    _ = (q.descFactorial m : ℚ) * (marginal t * c_suf) ^ m * M_suf := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! #### 3c. Helper: `mixTailProb` Sum Bound & Scaled `desc11` Price -/

theorem sum_mixTailProb_hybrid_le_onP {q k m : ℕ} {pOnPay : ℚ}
    (hp0 : 0 ≤ pOnPay) (hp1 : pOnPay ≤ 1) :
    (∑ Ms : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
      (∏ i : Fin q, mixTailProb (if i.val < m then pOnPay else 3 / 1024) k (Ms i)) *
        (∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j))) ≤
      ringMultiVal k (fun _ : Fin q => .ON_P) := by
  let SufT := Fin (k + 1) → Fin 32 × Fin 32
  let sufLe (x y : SufT) : Prop := ∀ j : Fin (k + 1), mask2Le (x j) (y j)
  have hdom :
      (∑ Ms : Fin q → SufT,
        (∏ i : Fin q, mixTailProb (if i.val < m then pOnPay else 3 / 1024) k (Ms i)) *
          (∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j))) ≤
      ∑ Ms : Fin q → SufT,
        (∏ i : Fin q, ringTailProb k .ON_P (Ms i)) *
          (∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j)) := by
    refine hybrid_hetero_dom_pub sufLe (fun _ _ => mask2Le_refl _)
      (fun i y => mixTailProb (if i.val < m then pOnPay else 3 / 1024) k y)
      (fun _ y => ringTailProb k .ON_P y)
      (fun i y => by
        split_ifs
        · exact mixTailProb_nonneg hp0 hp1 _ _
        · exact mixTailProb_nonneg (by norm_num) (by norm_num) _ _)
      (fun _ y => ringTailProb_nonneg k .ON_P y)
      (fun i G _ hG_mono => by
        have hle1 : (if i.val < m then pOnPay else 3 / 1024) ≤ 1 := by split_ifs <;> linarith
        have h := mixTailProb_mono_pOn hle1 k G hG_mono
        refine h.trans (le_of_eq (Finset.sum_congr rfl fun y _ => by simp [mixTailProb])) )
      (fun Ms => ∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j))
      (fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _)
      (fun _ _ hM => Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun j _ => blockCovExact_mono fun d => hM d j)
  rwa [sum_ringTailProb_eq_ringMultiVal] at hdom

theorem desc11_long_price_scaled {q n : ℕ} {c : ℚ} (hq : 0 < q) (hQ : q ≤ 80) (hn : 11 ≤ n)
    (hc0 : 0 ≤ c) (hc5 : c ≤ 5) :
    (q.descFactorial n : ℚ) * ((1 / 2048 : ℚ) * c) ^ n ≤
      (c ^ 11 * ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) *
        (((q : ℚ) / 2048) / tilted.z) ^ 11) * tilted.z ^ n := by
  have hz : (0 : ℚ) < tilted.z := by change 0 < (9 / 40 : ℚ); norm_num
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdesc : (q.descFactorial n : ℚ) ≤ ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (q : ℚ) ^ n := by
    apply desc_count hn
    rw [div_mul_cancel₀ _ (pow_ne_zero 11 hq0)]
  let r : ℚ := (c * ((q : ℚ) / 2048)) / tilted.z
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one hz]
    have hq80 : (q : ℚ) ≤ 80 := by exact_mod_cast hQ
    change c * ((q : ℚ) / 2048) ≤ 9 / 40
    nlinarith
  have heq : (q : ℚ) * ((1 / 2048 : ℚ) * c) = r * tilted.z := by
    dsimp only [r]; rw [div_mul_cancel₀ _ hz.ne']; ring
  calc (q.descFactorial n : ℚ) * ((1 / 2048 : ℚ) * c) ^ n
      ≤ (((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (q : ℚ) ^ n) * ((1 / 2048 : ℚ) * c) ^ n :=
        mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * ((q : ℚ) * ((1 / 2048 : ℚ) * c)) ^ n := by
        rw [mul_assoc, ← mul_pow]
    _ = ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (r ^ n * tilted.z ^ n) := by
        rw [heq, mul_pow]
    _ ≤ ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (r ^ 11 * tilted.z ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_nn hr_le hn) (pow_nonneg tilted.hz _))
          (by positivity)
    _ = (c ^ 11 * ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) *
          (((q : ℚ) / 2048) / tilted.z) ^ 11) * tilted.z ^ n := by
        dsimp only [r]; rw [mul_div_assoc, mul_pow]; ring

/-! #### 3d. Tight Multi-Block Direct `deep` Bound (`deepDirectTightBound`) & `hasDeepSib` -/

open Classical in
private theorem avgPaths_cert_list_custom_le_loc {q t v m : ℕ} (p : Pos)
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
private theorem avgPaths_deep_u_pre_suf_mix_le {q u y b_pre b_post : ℕ} (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) (hu : u ≤ 29) (hy : y < RING_M)
    (hbpre : 1 ≤ b_pre) (hgap_b : b_pre + 2 ≤ b_post) (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9)
    (hpre_gap : 5 * b_pre + 11 ≤ 10 + u) (hpost_gap : 10 + u + 19 ≤ 5 * b_post) :
    avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u) y
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      desc11TailPrice q * (seamPrefixBlocksExact q b_pre * ringMultiValMix (3 / 1024) (9 - b_post) q) := by
  let S : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b.val < b_pre ∨ b_post ≤ b.val)
  let Φ : (Fin q → PathID) → ℚ := fun ps => ∏ b ∈ S, blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  have hdrop : ∀ ps, (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ Φ ps := fun ps => by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Finset.prod_le_one (fun b _ => blockPayoffDirect_nonneg p pid ps b)
        (fun b _ => blockPayoffDirect_le_one p pid ps b)) (hΦ_nn ps)
  have h1 : ∀ ps, (if deep (pathSet p ps) (10 + u) y then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + u) y c) then Φ ps else 0 := by
    intro ps; by_cases hd : deep (pathSet p ps) (10 + u) y
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) fun h9 => hd.2 ((single_ready hy 9).mp h9), hocc⟩]
      exact hdrop ps
    · rw [if_neg hd]; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
  let bCoeff : ℚ := ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (((q : ℚ) / 2048) / tilted.z) ^ 11
  have hb_nn : 0 ≤ bCoeff := by have := tilted.hz; dsimp only [bCoeff]; positivity
  let M_rem : ℚ := seamPrefixBlocksExact q b_pre * ringMultiValMix (3 / 1024) (9 - b_post) q
  have hM_nn : 0 ≤ M_rem := mul_nonneg (seamPrefixBlocksExact_nonneg q b_pre)
    (ringMultiValMix_nonneg (by norm_num) (by norm_num) _ _)
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have hlist := avgPaths_cert_list_custom_le_loc (t := u) (v := y) (m := 11) p
    tilted bCoeff M_rem hb_nn hM_nn Φ hΦ_nn (trees 10 0 [true]) fun c hc hlen => by
      have hocc := avgPaths_occurs_pre_suf_dom_le (q := q) (t := u) (v := y) (k := 10)
        (b_pre := b_pre) (b_post := b_post) p pid hbpre hgap_b hb4 hb9 (by omega) (by decide) le_rfl hm
        hpre_gap (by omega) hc 1 zero_le_one (3 / 1024) (by norm_num) (by norm_num)
        (fun ul hul E hEpre hEhit Gs hGs_nn hGs_mono => by
          have hu_bd := (label_bounds_gen 10 0 1 [true] (by simp) c hc).2 ul hul
          let w := slot (10 + u + ul.1) y ul.2
          let u_M : ℤ := ((w : ℤ) - ((pathOf p pid).index (10 + u + ul.1) : ℤ)) * (geom.Xinv (10 + u + ul.1) : ℤ)
          simpa only [mul_one] using single_layer_dom_after10_ring_mix p pid (by omega) hb9 (by omega) u_M E hEpre
            (fun a hEa => (index_eq_iff_delta_ring (pathOf p a) (pathOf p pid) (by omega) (prev_lt _ _)).mp (hEhit a hEa))
            Gs hGs_nn hGs_mono)
        (ringMultiValMix (3 / 1024) (9 - b_post) q)
        (by
          have hite : ∀ i : Fin q, (if i.val < c.length then (3 / 1024 : ℚ) else 3 / 1024) = 3 / 1024 := fun _ => by split_ifs <;> rfl
          simp_rw [hite, sum_mixTailProb_eq_ringMultiValMix]; exact le_rfl)
      simp only [mul_one] at hocc
      exact hocc.trans (mul_le_mul_of_nonneg_right (desc11_long_price_inv2048 hq hQ hlen) hM_nn)
  refine (avgPaths_mono q h1).trans (hlist.trans ?_)
  have hwt : bCoeff * series tilted.z (trees 10 0 [true]) ≤ desc11TailPrice q := by
    have ht := trees_le tilted 10 0 [true]
    have heq : bCoeff * weight tilted false [true] = desc11TailPrice q := by
      simp [bCoeff, weight, unitCost, tilted, desc11TailPrice]
    rw [← heq]; exact mul_le_mul_of_nonneg_left ht hb_nn
  exact mul_le_mul_of_nonneg_right hwt hM_nn

open Classical in
private theorem avgPaths_deep_u_pre_suf_fh_le {q u y b_pre b_post : ℕ} (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) (hu : u ≤ 29) (hy : y < RING_M)
    (hbpre : 1 ≤ b_pre) (hgap_b : b_pre + 2 ≤ b_post) (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9)
    (hpre_gap : 5 * b_pre + 11 ≤ 10 + u)
    (hpost_lo : 10 + u + 9 ≤ 5 * b_post) (hpost_hi : 5 * b_post < 10 + u + 19)
    (hδ3 : 3 ≤ 5 * b_post - (10 + u + 9)) :
    avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u) y
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      firstHitFactor (5 * b_post - (10 + u + 9)) ^ 11 * desc11TailPrice q *
        (seamPrefixBlocksExact q b_pre * ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P)) := by
  let δ := 5 * b_post - (10 + u + 9)
  have hδ9 : δ ≤ 9 := by omega
  have hcf_le5 : firstHitFactor δ ≤ 5 := by
    have h1 := firstHitFactor_antitone hδ3 hδ9
    have h3 : firstHitFactor 3 ≤ 5 := by unfold firstHitFactor; norm_num
    exact h1.trans h3
  let S : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b.val < b_pre ∨ b_post ≤ b.val)
  let Φ : (Fin q → PathID) → ℚ := fun ps => ∏ b ∈ S, blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  have hdrop : ∀ ps, (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ Φ ps := fun ps => by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Finset.prod_le_one (fun b _ => blockPayoffDirect_nonneg p pid ps b)
        (fun b _ => blockPayoffDirect_le_one p pid ps b)) (hΦ_nn ps)
  have h1 : ∀ ps, (if deep (pathSet p ps) (10 + u) y then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + u) y c) then Φ ps else 0 := by
    intro ps; by_cases hd : deep (pathSet p ps) (10 + u) y
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) fun h9 => hd.2 ((single_ready hy 9).mp h9), hocc⟩]
      exact hdrop ps
    · rw [if_neg hd]; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
  let bCoeff : ℚ := firstHitFactor δ ^ 11 * ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) *
    (((q : ℚ) / 2048) / tilted.z) ^ 11
  have hb_nn : 0 ≤ bCoeff := by have := tilted.hz; have := firstHitFactor_pos δ; dsimp only [bCoeff]; positivity
  let M_rem : ℚ := seamPrefixBlocksExact q b_pre * ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P)
  have hM_nn : 0 ≤ M_rem := mul_nonneg (seamPrefixBlocksExact_nonneg q b_pre) (ringMultiVal_nonneg _ _)
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have hlist := avgPaths_cert_list_custom_le_loc (t := u) (v := y) (m := 11) p
    tilted bCoeff M_rem hb_nn hM_nn Φ hΦ_nn (trees 10 0 [true]) fun c hc hlen => by
      have hocc := avgPaths_occurs_pre_suf_dom_le (q := q) (t := u) (v := y) (k := 10)
        (b_pre := b_pre) (b_post := b_post) p pid hbpre hgap_b hb4 hb9 (by omega) (by decide) le_rfl hm
        hpre_gap hpost_lo hc (firstHitFactor δ) (firstHitFactor_pos δ).le 1 zero_le_one le_rfl
        (fun ul hul E hEpre hEhit Gs hGs_nn hGs_mono => by
          have hu_bd := (label_bounds_gen 10 0 1 [true] (by simp) c hc).2 ul hul
          let M := 10 + u + ul.1
          let w := slot M y ul.2
          let u_M : ℤ := ((w : ℤ) - ((pathOf p pid).index M : ℤ)) * (geom.Xinv M : ℤ)
          have hEdel : ∀ a, E a → delta (pathOf p a) (pathOf p pid) M = u_M % (RING_M : ℤ) := fun a hEa =>
            (index_eq_iff_delta_ring (pathOf p a) (pathOf p pid) (by omega) (prev_lt _ _)).mp (hEhit a hEa)
          have hmix1 : ∀ Ms, mixTailProb 1 (9 - b_post) Ms = ringTailProb (9 - b_post) .ON_P Ms := fun Ms => by
            simp [mixTailProb]
          simp_rw [hmix1]
          by_cases hgap10 : M + 10 ≤ 5 * b_post
          · have h10 := single_layer_dom_after10_ring_mix p pid (by omega) hb9 hgap10 u_M E hEpre hEdel Gs hGs_nn hGs_mono
            have hle_onP : (∑ Ms, mixTailProb (3 / 1024) (9 - b_post) Ms * Gs Ms) ≤
                ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms := by
              have h := mixTailProb_mono_pOn (by norm_num : (3 / 1024 : ℚ) ≤ 1) (9 - b_post) Gs hGs_mono
              exact h.trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp [mixTailProb]))
            have hcf_ge1 : (1 : ℚ) ≤ firstHitFactor δ := by
              unfold firstHitFactor
              have h1' : (1 : ℚ) ≤ (256 / 255 : ℚ) ^ (10 - δ) := one_le_pow₀ (by norm_num)
              have h2' : (0 : ℚ) ≤ ((33 - 3 * δ : ℕ) : ℚ) / (2 : ℚ) ^ δ := by positivity
              linarith
            have hR_nn : 0 ≤ ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms :=
              Finset.sum_nonneg fun Ms _ => mul_nonneg (ringTailProb_nonneg _ _ _) (hGs_nn Ms)
            exact h10.trans (by
              calc (pCard E : ℚ) * ∑ Ms, mixTailProb (3 / 1024) (9 - b_post) Ms * Gs Ms
                  ≤ (pCard E : ℚ) * ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms :=
                    mul_le_mul_of_nonneg_left hle_onP (Nat.cast_nonneg _)
                _ ≤ (pCard E : ℚ) * (firstHitFactor δ * ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms) :=
                    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR_nn hcf_ge1) (Nat.cast_nonneg _)
                _ = (pCard E : ℚ) * firstHitFactor δ * ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms := by ring)
          · have hfh := single_layer_dom_firstHit_ring_onP p pid (by omega) hb9 (by omega) (by omega) u_M E hEpre hEdel Gs hGs_nn hGs_mono
            have hanti := firstHitFactor_antitone (show δ ≤ 5 * b_post - M by omega) (by omega)
            have hR_nn : 0 ≤ ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms :=
              Finset.sum_nonneg fun Ms _ => mul_nonneg (ringTailProb_nonneg _ _ _) (hGs_nn Ms)
            exact hfh.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg _)) hR_nn))
        (ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P))
        (sum_mixTailProb_hybrid_le_onP zero_le_one le_rfl)
      exact hocc.trans (mul_le_mul_of_nonneg_right
        (desc11_long_price_scaled hq hQ hlen (firstHitFactor_pos δ).le hcf_le5) hM_nn)
  refine (avgPaths_mono q h1).trans (hlist.trans ?_)
  have hwt : bCoeff * series tilted.z (trees 10 0 [true]) ≤ firstHitFactor δ ^ 11 * desc11TailPrice q := by
    have ht := trees_le tilted 10 0 [true]
    have heq : bCoeff * weight tilted false [true] = firstHitFactor δ ^ 11 * desc11TailPrice q := by
      simp [bCoeff, weight, unitCost, tilted, desc11TailPrice]; ring
    rw [← heq]; exact mul_le_mul_of_nonneg_left ht hb_nn
  exact mul_le_mul_of_nonneg_right hwt hM_nn

open Classical in
private theorem avgPaths_deep_u_suffix_mix_le {q u y b_post : ℕ} (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) (hu : u ≤ 29) (hy : y < RING_M)
    (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9) (hpost_gap : 10 + u + 19 ≤ 5 * b_post) :
    avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u) y
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      desc11TailPrice q * ringMultiValMix (3 / 1024) (9 - b_post) q := by
  let S : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b_post ≤ b.val)
  let Φ : (Fin q → PathID) → ℚ := fun ps => ∏ b ∈ S, blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  have hdrop : ∀ ps, (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ Φ ps := fun ps => by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Finset.prod_le_one (fun b _ => blockPayoffDirect_nonneg p pid ps b)
        (fun b _ => blockPayoffDirect_le_one p pid ps b)) (hΦ_nn ps)
  have h1 : ∀ ps, (if deep (pathSet p ps) (10 + u) y then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + u) y c) then Φ ps else 0 := by
    intro ps; by_cases hd : deep (pathSet p ps) (10 + u) y
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) fun h9 => hd.2 ((single_ready hy 9).mp h9), hocc⟩]
      exact hdrop ps
    · rw [if_neg hd]; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
  let bCoeff : ℚ := ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) * (((q : ℚ) / 2048) / tilted.z) ^ 11
  have hb_nn : 0 ≤ bCoeff := by have := tilted.hz; dsimp only [bCoeff]; positivity
  let M_rem : ℚ := ringMultiValMix (3 / 1024) (9 - b_post) q
  have hM_nn : 0 ≤ M_rem := ringMultiValMix_nonneg (by norm_num) (by norm_num) _ _
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have hlist := avgPaths_cert_list_custom_le_loc (t := u) (v := y) (m := 11) p
    tilted bCoeff M_rem hb_nn hM_nn Φ hΦ_nn (trees 10 0 [true]) fun c hc hlen => by
      have hocc := avgPaths_occurs_suffix_dom_le (q := q) (t := u) (v := y) (k := 10)
        (b_post := b_post) p pid hb4 hb9 (by omega) (by decide) le_rfl hm (by omega) hc
        1 zero_le_one (3 / 1024) (by norm_num) (by norm_num)
        (fun ul hul E hEpre hEhit Gs hGs_nn hGs_mono => by
          have hu_bd := (label_bounds_gen 10 0 1 [true] (by simp) c hc).2 ul hul
          let M := 10 + u + ul.1
          let w := slot M y ul.2
          let u_M : ℤ := ((w : ℤ) - ((pathOf p pid).index M : ℤ)) * (geom.Xinv M : ℤ)
          simpa only [mul_one] using single_layer_dom_after10_ring_mix p pid (by omega) hb9 (by omega) u_M E hEpre
            (fun a hEa => (index_eq_iff_delta_ring (pathOf p a) (pathOf p pid) (by omega) (prev_lt _ _)).mp (hEhit a hEa))
            Gs hGs_nn hGs_mono)
        M_rem
        (by
          have hite : ∀ i : Fin q, (if i.val < c.length then (3 / 1024 : ℚ) else 3 / 1024) = 3 / 1024 := fun _ => by split_ifs <;> rfl
          simp_rw [hite, sum_mixTailProb_eq_ringMultiValMix]; exact le_rfl)
      simp only [mul_one] at hocc
      exact hocc.trans (mul_le_mul_of_nonneg_right (desc11_long_price hq hQ (by omega) hlen) hM_nn)
  refine (avgPaths_mono q h1).trans (hlist.trans ?_)
  have hwt : bCoeff * series tilted.z (trees 10 0 [true]) ≤ desc11TailPrice q := by
    have ht := trees_le tilted 10 0 [true]
    have heq : bCoeff * weight tilted false [true] = desc11TailPrice q := by
      simp [bCoeff, weight, unitCost, tilted, desc11TailPrice]
    rw [← heq]; exact mul_le_mul_of_nonneg_left ht hb_nn
  exact mul_le_mul_of_nonneg_right hwt hM_nn

open Classical in
private theorem avgPaths_deep_u_suffix_fh_le {q u y b_post : ℕ} (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) (hu : u ≤ 29) (hy : y < RING_M)
    (hb4 : 4 ≤ b_post) (hb9 : b_post ≤ 9)
    (hpost_lo : 10 + u + 9 ≤ 5 * b_post) (hpost_hi : 5 * b_post < 10 + u + 19)
    (hδ3 : 3 ≤ 5 * b_post - (10 + u + 9)) :
    avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u) y
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      firstHitFactor (5 * b_post - (10 + u + 9)) ^ 11 * desc11TailPrice q *
        ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P) := by
  let δ := 5 * b_post - (10 + u + 9)
  have hδ9 : δ ≤ 9 := by omega
  have hcf_le5 : firstHitFactor δ ≤ 5 :=
    (firstHitFactor_antitone hδ3 hδ9).trans (by unfold firstHitFactor; norm_num)
  let S : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b_post ≤ b.val)
  let Φ : (Fin q → PathID) → ℚ := fun ps => ∏ b ∈ S, blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  have hdrop : ∀ ps, (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ Φ ps := fun ps => by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Finset.prod_le_one (fun b _ => blockPayoffDirect_nonneg p pid ps b)
        (fun b _ => blockPayoffDirect_le_one p pid ps b)) (hΦ_nn ps)
  have h1 : ∀ ps, (if deep (pathSet p ps) (10 + u) y then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + u) y c) then Φ ps else 0 := by
    intro ps; by_cases hd : deep (pathSet p ps) (10 + u) y
    · obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 10 (10 + u) y 0 [true] ((single_ready hy 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) fun h9 => hd.2 ((single_ready hy 9).mp h9), hocc⟩]
      exact hdrop ps
    · rw [if_neg hd]; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]
  let bCoeff : ℚ := firstHitFactor δ ^ 11 * ((q.descFactorial 11 : ℚ) / ((q : ℚ) ^ 11)) *
    (((q : ℚ) / 2048) / tilted.z) ^ 11
  have hb_nn : 0 ≤ bCoeff := by have := tilted.hz; have := firstHitFactor_pos δ; dsimp only [bCoeff]; positivity
  let M_rem : ℚ := ringMultiVal (9 - b_post) (fun _ : Fin q => .ON_P)
  have hM_nn : 0 ≤ M_rem := ringMultiVal_nonneg _ _
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have hlist := avgPaths_cert_list_custom_le_loc (t := u) (v := y) (m := 11) p
    tilted bCoeff M_rem hb_nn hM_nn Φ hΦ_nn (trees 10 0 [true]) fun c hc hlen => by
      have hocc := avgPaths_occurs_suffix_dom_le (q := q) (t := u) (v := y) (k := 10)
        (b_post := b_post) p pid hb4 hb9 (by omega) (by decide) le_rfl hm hpost_lo hc
        (firstHitFactor δ) (firstHitFactor_pos δ).le 1 zero_le_one le_rfl
        (fun ul hul E hEpre hEhit Gs hGs_nn hGs_mono => by
          have hu_bd := (label_bounds_gen 10 0 1 [true] (by simp) c hc).2 ul hul
          let M := 10 + u + ul.1
          let w := slot M y ul.2
          let u_M : ℤ := ((w : ℤ) - ((pathOf p pid).index M : ℤ)) * (geom.Xinv M : ℤ)
          have hEdel : ∀ a, E a → delta (pathOf p a) (pathOf p pid) M = u_M % (RING_M : ℤ) := fun a hEa =>
            (index_eq_iff_delta_ring (pathOf p a) (pathOf p pid) (by omega) (prev_lt _ _)).mp (hEhit a hEa)
          have hmix1 : ∀ Ms, mixTailProb 1 (9 - b_post) Ms = ringTailProb (9 - b_post) .ON_P Ms := fun Ms => by
            simp [mixTailProb]
          simp_rw [hmix1]
          by_cases hgap10 : M + 10 ≤ 5 * b_post
          · have h10 := single_layer_dom_after10_ring_mix p pid (by omega) hb9 hgap10 u_M E hEpre hEdel Gs hGs_nn hGs_mono
            have hle_onP : (∑ Ms, mixTailProb (3 / 1024) (9 - b_post) Ms * Gs Ms) ≤
                ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms := by
              have h := mixTailProb_mono_pOn (by norm_num : (3 / 1024 : ℚ) ≤ 1) (9 - b_post) Gs hGs_mono
              exact h.trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp [mixTailProb]))
            have hcf_ge1 : (1 : ℚ) ≤ firstHitFactor δ := by
              unfold firstHitFactor
              have h1' : (1 : ℚ) ≤ (256 / 255 : ℚ) ^ (10 - δ) := one_le_pow₀ (by norm_num)
              have h2' : (0 : ℚ) ≤ ((33 - 3 * δ : ℕ) : ℚ) / (2 : ℚ) ^ δ := by positivity
              linarith
            have hR_nn : 0 ≤ ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms :=
              Finset.sum_nonneg fun Ms _ => mul_nonneg (ringTailProb_nonneg _ _ _) (hGs_nn Ms)
            exact h10.trans (by
              calc (pCard E : ℚ) * ∑ Ms, mixTailProb (3 / 1024) (9 - b_post) Ms * Gs Ms
                  ≤ (pCard E : ℚ) * ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms :=
                    mul_le_mul_of_nonneg_left hle_onP (Nat.cast_nonneg _)
                _ ≤ (pCard E : ℚ) * (firstHitFactor δ * ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms) :=
                    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR_nn hcf_ge1) (Nat.cast_nonneg _)
                _ = (pCard E : ℚ) * firstHitFactor δ * ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms := by ring)
          · have hfh := single_layer_dom_firstHit_ring_onP p pid (by omega) hb9 (by omega) (by omega) u_M E hEpre hEdel Gs hGs_nn hGs_mono
            have hanti := firstHitFactor_antitone (show δ ≤ 5 * b_post - M by omega) (by omega)
            have hR_nn : 0 ≤ ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms :=
              Finset.sum_nonneg fun Ms _ => mul_nonneg (ringTailProb_nonneg _ _ _) (hGs_nn Ms)
            exact hfh.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg _)) hR_nn))
        M_rem
        (sum_mixTailProb_hybrid_le_onP zero_le_one le_rfl)
      have hmarg : marginal u * firstHitFactor δ ≤ (1 / 2048 : ℚ) * firstHitFactor δ :=
        mul_le_mul_of_nonneg_right (by rw [← marginal_zero]; exact marginal_step_rat (Nat.zero_le u) (by omega))
          (firstHitFactor_pos δ).le
      have hpow_le : (q.descFactorial c.length : ℚ) * (marginal u * firstHitFactor δ) ^ c.length ≤
          (q.descFactorial c.length : ℚ) * ((1 / 2048 : ℚ) * firstHitFactor δ) ^ c.length :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (marginal_nn u) (firstHitFactor_pos δ).le) hmarg _)
          (Nat.cast_nonneg _)
      exact hocc.trans (mul_le_mul_of_nonneg_right
        (hpow_le.trans (desc11_long_price_scaled hq hQ hlen (firstHitFactor_pos δ).le hcf_le5)) hM_nn)
  refine (avgPaths_mono q h1).trans (hlist.trans ?_)
  have hwt : bCoeff * series tilted.z (trees 10 0 [true]) ≤ firstHitFactor δ ^ 11 * desc11TailPrice q := by
    have ht := trees_le tilted 10 0 [true]
    have heq : bCoeff * weight tilted false [true] = firstHitFactor δ ^ 11 * desc11TailPrice q := by
      simp [bCoeff, weight, unitCost, tilted, desc11TailPrice]; ring
    rw [← heq]; exact mul_le_mul_of_nonneg_left ht hb_nn
  exact mul_le_mul_of_nonneg_right hwt hM_nn

/-- Per-layer `u : Fin 30` tight decoupled direct-payoff factor using 4–5 decoupled blocks
(combining prefix blocks `< b_pre`, suffix `mixTailProb (3 / 1024)` blocks, and zero- or small-gap
`firstHitFactor` suffix blocks via `min`). -/
def deepLayerDirectFactor (q : ℕ) (u : Fin 30) : ℚ :=
  if u.val ≤ 1 then
    min (ringMultiValMix (3 / 1024) 3 q)
        (firstHitFactor (25 - (19 + u.val)) ^ 11 * ringMultiVal 4 (fun _ : Fin q => .ON_P))
  else if u.val ≤ 3 then
    min (firstHitFactor (30 - (19 + u.val)) ^ 11 * ringMultiVal 3 (fun _ : Fin q => .ON_P))
        (firstHitFactor (25 - (19 + u.val)) ^ 11 * ringMultiVal 4 (fun _ : Fin q => .ON_P))
  else if u.val ≤ 5 then
    firstHitFactor (30 - (19 + u.val)) ^ 11 * ringMultiVal 3 (fun _ : Fin q => .ON_P)
  else if u.val = 6 then
    min (seamPrefixBlocksExact q 1 * ringMultiValMix (3 / 1024) 2 q)
        (firstHitFactor (30 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 1 * ringMultiVal 3 (fun _ : Fin q => .ON_P)))
  else if u.val ≤ 8 then
    min (firstHitFactor (35 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 1 * ringMultiVal 2 (fun _ : Fin q => .ON_P)))
        (firstHitFactor (30 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 1 * ringMultiVal 3 (fun _ : Fin q => .ON_P)))
  else if u.val ≤ 10 then
    firstHitFactor (35 - (19 + u.val)) ^ 11 *
      (seamPrefixBlocksExact q 1 * ringMultiVal 2 (fun _ : Fin q => .ON_P))
  else if u.val = 11 then
    min (seamPrefixBlocksExact q 2 * ringMultiValMix (3 / 1024) 1 q)
        (firstHitFactor (35 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 2 * ringMultiVal 2 (fun _ : Fin q => .ON_P)))
  else if u.val ≤ 13 then
    min (firstHitFactor (40 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 2 * ringMultiVal 1 (fun _ : Fin q => .ON_P)))
        (firstHitFactor (35 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 2 * ringMultiVal 2 (fun _ : Fin q => .ON_P)))
  else if u.val ≤ 15 then
    firstHitFactor (40 - (19 + u.val)) ^ 11 *
      (seamPrefixBlocksExact q 2 * ringMultiVal 1 (fun _ : Fin q => .ON_P))
  else if u.val = 16 then
    min (seamPrefixBlocksExact q 3 * ringMultiValMix (3 / 1024) 0 q)
        (firstHitFactor (40 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 3 * ringMultiVal 1 (fun _ : Fin q => .ON_P)))
  else if u.val ≤ 18 then
    min (firstHitFactor (45 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 3 * ringMultiVal 0 (fun _ : Fin q => .ON_P)))
        (firstHitFactor (40 - (19 + u.val)) ^ 11 *
          (seamPrefixBlocksExact q 3 * ringMultiVal 1 (fun _ : Fin q => .ON_P)))
  else if u.val ≤ 20 then
    firstHitFactor (45 - (19 + u.val)) ^ 11 *
      (seamPrefixBlocksExact q 3 * ringMultiVal 0 (fun _ : Fin q => .ON_P))
  else if u.val ≤ 23 then
    firstHitFactor (45 - (19 + u.val)) ^ 11 *
      (seamPrefixBlocksExact q 4 * ringMultiVal 0 (fun _ : Fin q => .ON_P))
  else if u.val ≤ 25 then
    seamPrefixBlocksExact q 4
  else
    seamPrefixBlocksExact q 5

/-- Tight multi-block decoupled direct-payoff `deep` bound across all 30 layers `u = 0..29`
(identically `0` for `q < 11`). -/
def deepDirectTightBound (q : ℕ) : ℚ :=
  desc11TailPrice q * ((RING_M : ℚ) * ∑ u : Fin 30, deepLayerDirectFactor q u)

theorem deepDirectTightBound_eq_zero_of_lt11 {q : ℕ} (hq : q < 11) :
    deepDirectTightBound q = 0 := by
  unfold deepDirectTightBound
  rw [desc11TailPrice_eq_zero_of_lt11 hq, zero_mul]

open Classical in
/-- **Tight Multi-Block Direct `deep` Bound (`avgPaths_deep_direct_tight_bound`)**:
For all `1 ≤ q ≤ 80`, bounds `hasDeep` weighted by `∏ b, blockPayoffDirect` using 4–5
simultaneously decoupled prefix+suffix blocks across every `u ∈ 0..29` (`= 0` for `q < 11`). -/
theorem avgPaths_deep_direct_tight_bound {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps => if hasDeep p ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      deepDirectTightBound q := by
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
        (fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact prod_blockPayoffDirect_nonneg p pid ps; exact le_rfl])
        (Finset.mem_univ u0))
    · rw [if_neg hd]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact prod_blockPayoffDirect_nonneg p pid ps; exact le_rfl]
  have hper_uy : ∀ (u : Fin 30) (y : Fin RING_M),
      avgPaths q (fun ps =>
        if deep (pathSet p ps) (10 + u.val) y.val
        then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) ≤
      desc11TailPrice q * deepLayerDirectFactor q u := by
    intro u y
    have hq0 : 0 < q := by omega
    have hu29 : u.val ≤ 29 := by have := u.isLt; omega
    have hmul_min : ∀ a b c : ℚ, 0 ≤ a → a * min b c = min (a * b) (a * c) :=
      fun a b c ha => mul_min_of_nonneg b c ha
    dsimp only [deepLayerDirectFactor]
    by_cases h1 : u.val ≤ 1
    · rw [if_pos h1, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · exact avgPaths_deep_u_suffix_mix_le (b_post := 6) p pid hq0 hQ hu29 y.isLt (by decide) (by decide) (by omega)
      · have h := avgPaths_deep_u_suffix_fh_le (b_post := 5) p pid hq0 hQ hu29 y.isLt (by decide) (by decide)
          (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 5 - (10 + u.val + 9) = 25 - (19 + u.val) by omega]; ring
    rw [if_neg h1]; by_cases h3 : u.val ≤ 3
    · rw [if_pos h3, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · have h := avgPaths_deep_u_suffix_fh_le (b_post := 6) p pid hq0 hQ hu29 y.isLt (by decide) (by decide)
          (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 6 - (10 + u.val + 9) = 30 - (19 + u.val) by omega]; ring
      · have h := avgPaths_deep_u_suffix_fh_le (b_post := 5) p pid hq0 hQ hu29 y.isLt (by decide) (by decide)
          (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 5 - (10 + u.val + 9) = 25 - (19 + u.val) by omega]; ring
    rw [if_neg h3]; by_cases h5 : u.val ≤ 5
    · rw [if_pos h5]
      have h := avgPaths_deep_u_suffix_fh_le (b_post := 6) p pid hq0 hQ hu29 y.isLt (by decide) (by decide)
        (by omega) (by omega) (by omega)
      refine h.trans (le_of_eq ?_); simp only [show 5 * 6 - (10 + u.val + 9) = 30 - (19 + u.val) by omega]; ring
    rw [if_neg h5]; by_cases h6 : u.val = 6
    · rw [if_pos h6, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · exact avgPaths_deep_u_pre_suf_mix_le (b_pre := 1) (b_post := 7) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 1) (b_post := 6) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 6 - (10 + u.val + 9) = 30 - (19 + u.val) by omega]; ring
    rw [if_neg h6]; by_cases h8 : u.val ≤ 8
    · rw [if_pos h8, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 1) (b_post := 7) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 7 - (10 + u.val + 9) = 35 - (19 + u.val) by omega]; ring
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 1) (b_post := 6) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 6 - (10 + u.val + 9) = 30 - (19 + u.val) by omega]; ring
    rw [if_neg h8]; by_cases h10 : u.val ≤ 10
    · rw [if_pos h10]
      have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 1) (b_post := 7) p pid hq0 hQ hu29 y.isLt
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
      refine h.trans (le_of_eq ?_); simp only [show 5 * 7 - (10 + u.val + 9) = 35 - (19 + u.val) by omega]; ring
    rw [if_neg h10]; by_cases h11 : u.val = 11
    · rw [if_pos h11, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · exact avgPaths_deep_u_pre_suf_mix_le (b_pre := 2) (b_post := 8) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 2) (b_post := 7) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 7 - (10 + u.val + 9) = 35 - (19 + u.val) by omega]; ring
    rw [if_neg h11]; by_cases h13 : u.val ≤ 13
    · rw [if_pos h13, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 2) (b_post := 8) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 8 - (10 + u.val + 9) = 40 - (19 + u.val) by omega]; ring
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 2) (b_post := 7) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 7 - (10 + u.val + 9) = 35 - (19 + u.val) by omega]; ring
    rw [if_neg h13]; by_cases h15 : u.val ≤ 15
    · rw [if_pos h15]
      have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 2) (b_post := 8) p pid hq0 hQ hu29 y.isLt
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
      refine h.trans (le_of_eq ?_); simp only [show 5 * 8 - (10 + u.val + 9) = 40 - (19 + u.val) by omega]; ring
    rw [if_neg h15]; by_cases h16 : u.val = 16
    · rw [if_pos h16, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · exact avgPaths_deep_u_pre_suf_mix_le (b_pre := 3) (b_post := 9) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 3) (b_post := 8) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 8 - (10 + u.val + 9) = 40 - (19 + u.val) by omega]; ring
    rw [if_neg h16]; by_cases h18 : u.val ≤ 18
    · rw [if_pos h18, hmul_min _ _ _ (desc11TailPrice_nonneg q)]
      refine le_min ?_ ?_
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 3) (b_post := 9) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 9 - (10 + u.val + 9) = 45 - (19 + u.val) by omega]; ring
      · have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 3) (b_post := 8) p pid hq0 hQ hu29 y.isLt
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
        refine h.trans (le_of_eq ?_); simp only [show 5 * 8 - (10 + u.val + 9) = 40 - (19 + u.val) by omega]; ring
    rw [if_neg h18]; by_cases h20 : u.val ≤ 20
    · rw [if_pos h20]
      have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 3) (b_post := 9) p pid hq0 hQ hu29 y.isLt
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
      refine h.trans (le_of_eq ?_); simp only [show 5 * 9 - (10 + u.val + 9) = 45 - (19 + u.val) by omega]; ring
    rw [if_neg h20]; by_cases h23 : u.val ≤ 23
    · rw [if_pos h23]
      have h := avgPaths_deep_u_pre_suf_fh_le (b_pre := 4) (b_post := 9) p pid hq0 hQ hu29 y.isLt
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
      refine h.trans (le_of_eq ?_); simp only [show 5 * 9 - (10 + u.val + 9) = 45 - (19 + u.val) by omega]; ring
    rw [if_neg h23]; by_cases h25 : u.val ≤ 25
    · rw [if_pos h25]
      exact avgPaths_deep_u_prefix_le (b_pre := 4) p pid hq0 hQ hu29 y.isLt (by decide) (by decide) (by omega)
    · rw [if_neg h25]
      exact avgPaths_deep_u_prefix_le (b_pre := 5) p pid hq0 hQ hu29 y.isLt (by decide) (by decide) (by omega)
  calc avgPaths q (fun ps => if hasDeep p ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
      ≤ avgPaths q (fun ps => ∑ u : Fin 30, ∑ y : Fin RING_M,
          if deep (pathSet p ps) (10 + u.val) y.val
          then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) := avgPaths_mono q hpt
    _ = ∑ u : Fin 30, ∑ y : Fin RING_M, avgPaths q (fun ps =>
          if deep (pathSet p ps) (10 + u.val) y.val
          then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) := by
        rw [avgPaths_sum]; refine Finset.sum_congr rfl fun _ _ => avgPaths_sum q Finset.univ _
    _ ≤ ∑ u : Fin 30, ∑ _y : Fin RING_M, desc11TailPrice q * deepLayerDirectFactor q u :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => hper_uy u y
    _ = deepDirectTightBound q := by
        unfold deepDirectTightBound
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]; ring

/-- Sibling-localized deep event: some sibling of `r = pathOf p pid` has `extra` NOT explained
by a short (`≤ 9`-step) recovery tree (`ready 9` / `recover 9`).
Implies `hasDeep p ps`, hence is identically `False` for `q < 11`. -/
def hasDeepSib {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) : Prop :=
  let r := pathOf p pid
  (∃ i : Fin 8, extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧
    ∃ j : Fin 4, ¬ recover (pathSet p ps) 9 10 (2 ^ (10 - (i.val + 1)) * r.sibling i.val + j.val)) ∨
  (extra (pathSet p ps) 9 (r.sibling 8) ∧
    (¬ recover (pathSet p ps) 9 10 (2 * r.sibling 8) ∨
     ¬ recover (pathSet p ps) 9 10 (2 * r.sibling 8 + 1))) ∨
  (∃ u : Fin 30, extra (pathSet p ps) (10 + u.val) (r.sibling (9 + u.val)) ∧
    ¬ recover (pathSet p ps) 9 (10 + u.val) (r.sibling (9 + u.val)))

theorem hasDeepSib_imp_hasDeep {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (h : hasDeepSib p pid ps) : hasDeep p ps := by
  let r := pathOf p pid
  rcases h with ⟨i, hei, j, hnr⟩ | ⟨he9, hnr⟩ | ⟨u, heu, hnr⟩
  · have hquad := prefix_extra_quad (l := i.val + 1) (i := r.sibling i.val) (by have := i.isLt; omega) hei
    have hej := hquad j.val j.isLt
    rcases deep_or_short (t := 0) (by decide) hej with hr | ⟨u, _, y, hdy⟩
    · exact (hnr (by simpa only [Nat.sub_zero, min_eq_right (by decide : 9 ≤ 39)] using hr)).elim
    · exact ⟨u, y, hdy⟩
  · obtain ⟨h0, h1⟩ := prefix_extra_pair (by decide : 9 < 10) he9
    simp only [show 10 - 9 = 1 by decide, pow_one] at h0 h1
    rcases hnr with hn0 | hn1
    · rcases deep_or_short (t := 0) (by decide) h0 with hr | ⟨u, _, y, hdy⟩
      · exact (hn0 (by simpa only [Nat.sub_zero, min_eq_right (by decide : 9 ≤ 39)] using hr)).elim
      · exact ⟨u, y, hdy⟩
    · rcases deep_or_short (t := 0) (by decide) h1 with hr | ⟨u, _, y, hdy⟩
      · exact (hn1 (by simpa only [Nat.sub_zero, min_eq_right (by decide : 9 ≤ 39)] using hr)).elim
      · exact ⟨u, y, hdy⟩
  · rcases deep_or_short (t := u.val) (by have := u.isLt; omega) heu with hr | ⟨u', _, y, hdy⟩
    · have hmin : min (39 - u.val) 9 = 9 := min_eq_right (by have := u.isLt; omega)
      rw [hmin] at hr; exact (hnr hr).elim
    · exact ⟨u', y, hdy⟩

theorem hasDeepSib_impossible_of_lt11 {q : ℕ} (hq : q < 11) (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) : ¬ hasDeepSib p pid ps := fun h => by
  obtain ⟨u, y, hdy⟩ := hasDeepSib_imp_hasDeep p pid ps h
  exact deep_impossible_of_lt11 hq p ps u.val y.val y.isLt hdy

/-- Unconditional `pid`-independent upper bound on `hasDeep` / `hasDeepSib` weighted by `∏ b, blockPayoff`
(identically `0` for `q < 11`). -/
def deepTightBound (q : ℕ) : ℚ :=
  66090 * desc11TailPrice q

theorem deepTightBound_eq_zero_of_lt11 {q : ℕ} (hq : q < 11) : deepTightBound q = 0 := by
  unfold deepTightBound; rw [desc11TailPrice_eq_zero_of_lt11 hq, mul_zero]

open Classical in
/-- Unconditional bound on `hasDeep` weighted by full `∏ b, blockPayoff p pid ps b` (`= 0` for `q < 11`). -/
theorem avgPaths_deep_tight_bound {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps => if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      deepTightBound q := by
  have h1 : ∀ ps : Fin q → PathID,
      (if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      if hasDeep p ps then (1 : ℚ) else 0 := fun ps => by
    split_ifs
    · exact prod_blockPayoff_le_one p pid ps
    · exact le_rfl
  exact (avgPaths_mono q h1).trans (avgPaths_deep_prob_le p (by omega) hQ)

open Classical in
theorem avgPaths_hasDeepSib_bound {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps => if hasDeepSib p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      deepTightBound q := by
  have h1 : ∀ ps : Fin q → PathID,
      (if hasDeepSib p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0 := fun ps => by
    by_cases h : hasDeepSib p pid ps
    · rw [if_pos h, if_pos (hasDeepSib_imp_hasDeep p pid ps h)]
    · rw [if_neg h]; split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl]
  exact (avgPaths_mono q h1).trans (avgPaths_deep_tight_bound p pid hq hQ)

/-! ### 4. Tight Weighted Prefix Combiner (`prefixCombWeightedBound` & `avgPaths_hasPrefixComb_weighted_le`) -/

/-! #### 4a. `chainEval` Linearity, `padRingTailProb`, and Zero-Multiplier `firstHitUnifMeasure` -/

private theorem stepEval_add (u : Fin 5) (st : StepState)
    (G1 G2 : StepState → Bool → Bool → ℚ) :
    stepEval u st (fun s a b => G1 s a b + G2 s a b) = stepEval u st G1 + stepEval u st G2 := by
  cases st with
  | ofR r => cases r <;> simp [stepEval, collapseEval, sandwichEval] <;> ring
  | C2_0a => simp [stepEval]
  | C2_0b => simp [stepEval]
  | C2_W  => simp [stepEval, collapseEval]; ring
  | C4_0  => simp [stepEval]
  | C4_IN => simp [stepEval, collapseEval]; ring

private theorem stepEval_mul_const (u : Fin 5) (st : StepState) (c : ℚ)
    (G : StepState → Bool → Bool → ℚ) :
    stepEval u st (fun s a b => c * G s a b) = c * stepEval u st G := by
  cases st with
  | ofR r => cases r <;> simp [stepEval, collapseEval, sandwichEval] <;> ring
  | C2_0a => simp [stepEval]
  | C2_0b => simp [stepEval]
  | C2_W  => simp [stepEval, collapseEval]; ring
  | C4_0  => simp [stepEval]
  | C4_IN => simp [stepEval, collapseEval]; ring

private theorem chainEval_add : ∀ (rem : ℕ) (u : Fin 5) (st : StepState)
    (G1 G2 : (Fin rem → Bool × Bool) → StepState → ℚ),
    chainEval rem u st (fun tr s => G1 tr s + G2 tr s) =
      chainEval rem u st G1 + chainEval rem u st G2
  | 0, _, _, _, _ => by simp [chainEval]
  | n + 1, u, st, G1, G2 => by
      simp only [chainEval]
      simp_rw [chainEval_add n]
      exact stepEval_add u st _ _

private theorem chainEval_mul_const : ∀ (rem : ℕ) (u : Fin 5) (st : StepState) (c : ℚ)
    (G : (Fin rem → Bool × Bool) → StepState → ℚ),
    chainEval rem u st (fun tr s => c * G tr s) = c * chainEval rem u st G
  | 0, _, _, _, _ => by simp [chainEval]
  | n + 1, u, st, c, G => by
      simp only [chainEval]
      simp_rw [chainEval_mul_const n]
      exact stepEval_mul_const u st c _

private theorem chainEval_zero (rem : ℕ) (u : Fin 5) (st : StepState) :
    chainEval rem u st (fun _ _ => (0 : ℚ)) = 0 := by
  simpa using chainEval_const rem u st 0

private theorem chainEval_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (rem : ℕ) (u : Fin 5) (st : StepState)
    (F : ι → (Fin rem → Bool × Bool) → StepState → ℚ) :
    chainEval rem u st (fun tr stF => ∑ i ∈ s, F i tr stF) =
      ∑ i ∈ s, chainEval rem u st (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [chainEval_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [chainEval_add, ih]

/-- Exact single-donor ring-block distribution for `pad` leading `(false, false)` steps followed
by the `chainEval` process starting at `(uOf pad, st)`. -/
def padRingTailProb (pad kTail : ℕ) (hpad : pad ≤ 5 * kTail + 4) (st : RState)
    (Ms : Fin (kTail + 1) → Fin 32 × Fin 32) : ℚ :=
  chainEval (5 * kTail + 4 - pad) (uOf pad) (.ofR st)
    (fun tr stF =>
      if packRingTrace kTail (padFalseTrace pad (5 * kTail + 4) hpad tr) (isOn stF) = Ms then 1 else 0)

theorem padRingTailProb_nonneg (pad kTail : ℕ) (hpad : pad ≤ 5 * kTail + 4) (st : RState)
    (Ms : Fin (kTail + 1) → Fin 32 × Fin 32) :
    0 ≤ padRingTailProb pad kTail hpad st Ms :=
  chainEval_nonneg _ _ _ fun _ _ => by split_ifs <;> norm_num

theorem sum_padRingTailProb_eq_chainEval (pad kTail : ℕ) (hpad : pad ≤ 5 * kTail + 4) (st : RState)
    (G : (Fin (kTail + 1) → Fin 32 × Fin 32) → ℚ) :
    (∑ Ms : Fin (kTail + 1) → Fin 32 × Fin 32, padRingTailProb pad kTail hpad st Ms * G Ms) =
      chainEval (5 * kTail + 4 - pad) (uOf pad) (.ofR st)
        (fun tr stF => G (packRingTrace kTail (padFalseTrace pad (5 * kTail + 4) hpad tr) (isOn stF))) := by
  unfold padRingTailProb
  have h1 : ∀ Ms : Fin (kTail + 1) → Fin 32 × Fin 32,
      chainEval (5 * kTail + 4 - pad) (uOf pad) (.ofR st)
          (fun tr stF =>
            if packRingTrace kTail (padFalseTrace pad (5 * kTail + 4) hpad tr) (isOn stF) = Ms
            then 1 else 0) * G Ms =
      chainEval (5 * kTail + 4 - pad) (uOf pad) (.ofR st)
          (fun tr stF =>
            G Ms * (if packRingTrace kTail (padFalseTrace pad (5 * kTail + 4) hpad tr) (isOn stF) = Ms
                    then 1 else 0)) := fun Ms => by
    rw [mul_comm, ← chainEval_mul_const]
  simp_rw [h1, ← chainEval_sum]
  congr 1; funext tr stF
  rw [Finset.sum_eq_single (packRingTrace kTail (padFalseTrace pad (5 * kTail + 4) hpad tr) (isOn stF))]
  · simp
  · intro Ms _ hne; rw [if_neg (Ne.symm hne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Zero-multiplier uniform first-hit dominating measure on blocks `b_post .. 9` (`kTail = 9 - b_post`)
for ANY layer-`M` index hit with `M + δ_min ≤ 5 * b_post` (`δ_min ≤ 9`).
Achieves `c_suf = 1` (zero exponential `firstHitFactor ^ m` blowup!) while preserving
`ringTailProb kTail .ON_P ≤ firstHitUnifMeasure δ_min kTail`! -/
def firstHitUnifMeasure (δ_min kTail : ℕ) (Ms : Fin (kTail + 1) → Fin 32 × Fin 32) : ℚ :=
  ringTailProb kTail .ON_P Ms +
  (256 / 255 : ℚ) ^ (10 - δ_min) * ringTailProb kTail .MAX Ms +
  (∑ k : Fin 10, if 1 ≤ k.val ∧ δ_min + k.val < 10 then
    (3 / (2 : ℚ) ^ (δ_min + k.val)) *
      (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
       else if Ms = (fun _ => (0, 0)) then 1 else 0)
    else 0) +
  (∑ k : Fin 11, if 1 ≤ k.val ∧ k.val ≤ 10 - δ_min then
    (3 / 512 : ℚ) *
      (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
       else if Ms = (fun _ => (0, 0)) then 1 else 0)
    else 0)

theorem firstHitUnifMeasure_nonneg (δ_min kTail : ℕ) (Ms : Fin (kTail + 1) → Fin 32 × Fin 32) :
    0 ≤ firstHitUnifMeasure δ_min kTail Ms := by
  unfold firstHitUnifMeasure
  have h1 : 0 ≤ ringTailProb kTail .ON_P Ms := ringTailProb_nonneg kTail .ON_P Ms
  have h2 : 0 ≤ (256 / 255 : ℚ) ^ (10 - δ_min) * ringTailProb kTail .MAX Ms :=
    mul_nonneg (by positivity) (ringTailProb_nonneg kTail .MAX Ms)
  have h3 : 0 ≤ ∑ k : Fin 10, if 1 ≤ k.val ∧ δ_min + k.val < 10 then
      (3 / (2 : ℚ) ^ (δ_min + k.val)) *
        (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
         else if Ms = (fun _ => (0, 0)) then 1 else 0)
      else 0 := Finset.sum_nonneg fun k _ => by
    split_ifs with h1' h2' h3'
    · exact mul_nonneg (by positivity) (padRingTailProb_nonneg k.val kTail h2' .ON_P Ms)
    · positivity
    · exact mul_nonneg (by positivity) le_rfl
    · exact le_rfl
  have h4 : 0 ≤ ∑ k : Fin 11, if 1 ≤ k.val ∧ k.val ≤ 10 - δ_min then
      (3 / 512 : ℚ) *
        (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
         else if Ms = (fun _ => (0, 0)) then 1 else 0)
      else 0 := Finset.sum_nonneg fun k _ => by
    split_ifs with h1' h2' h3'
    · exact mul_nonneg (by norm_num) (padRingTailProb_nonneg k.val kTail h2' .ON_P Ms)
    · norm_num
    · norm_num
    · exact le_rfl
  linarith

theorem ringTailProb_onP_le_firstHitUnif (δ_min kTail : ℕ)
    (Ms : Fin (kTail + 1) → Fin 32 × Fin 32) :
    ringTailProb kTail .ON_P Ms ≤ firstHitUnifMeasure δ_min kTail Ms := by
  unfold firstHitUnifMeasure
  have h2 : 0 ≤ (256 / 255 : ℚ) ^ (10 - δ_min) * ringTailProb kTail .MAX Ms :=
    mul_nonneg (by positivity) (ringTailProb_nonneg kTail .MAX Ms)
  have h3 : 0 ≤ ∑ k : Fin 10, if 1 ≤ k.val ∧ δ_min + k.val < 10 then
      (3 / (2 : ℚ) ^ (δ_min + k.val)) *
        (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
         else if Ms = (fun _ => (0, 0)) then 1 else 0)
      else 0 := Finset.sum_nonneg fun k _ => by
    split_ifs with h1' h2' h3'
    · exact mul_nonneg (by positivity) (padRingTailProb_nonneg k.val kTail h2' .ON_P Ms)
    · positivity
    · exact mul_nonneg (by positivity) le_rfl
    · exact le_rfl
  have h4 : 0 ≤ ∑ k : Fin 11, if 1 ≤ k.val ∧ k.val ≤ 10 - δ_min then
      (3 / 512 : ℚ) *
        (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
         else if Ms = (fun _ => (0, 0)) then 1 else 0)
      else 0 := Finset.sum_nonneg fun k _ => by
    split_ifs with h1' h2' h3'
    · exact mul_nonneg (by norm_num) (padRingTailProb_nonneg k.val kTail h2' .ON_P Ms)
    · norm_num
    · norm_num
    · exact le_rfl
  linarith

open Classical in
private theorem single_layer_dom_firstHit_branch_j (p : Pos) (r : Route) {M rem : ℕ}
    (hl : M + rem = 49) (u_M : ℤ) (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) r M = u_M % (RING_M : ℤ))
    (j : Fin 11) (hj10 : j.val < 10)
    (G : (Fin rem → Bool × Bool) → Bool → ℚ) (hG : MonoG rem G) :
    pSum (firstHitEvent p r M u_M E j) (fun a => G (remTrace p r a M rem) (termOn p r a)) ≤
      (pCard (firstHitEvent p r M u_M E j) : ℚ) * padZeroChainEval M rem j.val G := by
  let Ej := firstHitEvent p r M u_M E j
  by_cases hMj : M + j.val ≤ 49
  · have hjrem : j.val ≤ rem := by omega
    have hstep_z : ∀ a, Ej a → ∀ i < j.val, stepMask p r a (M + i) = (false, false) := by
      intro a ha i hi
      unfold Ej firstHitEvent at ha; rw [if_pos hj10] at ha
      have hadv : advance M i u_M (pathOf p a) r = delta (pathOf p a) r (M + i) := by
        rw [← advance_mod, ← hEdel a ha.1, advance_eq]
      have hno := ha.2.2.1 i hi
      simp only [atTargetPath, hadv, Int.zero_emod] at hno
      have hm := off_step_miss (pathOf p a) r (M + i)
        (mt (delta_zero _ _ _).mpr fun h => hno (Or.inl h))
        (fun h => hno (Or.inr (Or.inl h))) (fun h => hno (Or.inr (Or.inr h)))
      simp [stepMask, hm.2.1, hm.2.2]
    let Gj : (Fin (rem - j.val) → Bool × Bool) → Bool → ℚ :=
      fun tr b => G (padFalseTrace j.val rem hjrem tr) b
    have hGj : MonoG (rem - j.val) Gj :=
      ⟨fun _ _ => hG.1 _ _, fun _ _ _ _ ht hb => hG.2 _ _ _ _ (padFalseTrace_mono j.val rem hjrem ht) hb⟩
    have hcongr_j : pSum Ej (fun a => G (remTrace p r a M rem) (termOn p r a)) =
        pSum Ej (fun a => Gj (remTrace p r a (M + j.val) (rem - j.val)) (termOn p r a)) :=
      pSum_congr fun a ha => by
        dsimp only [Gj]; rw [remTrace_eq_padFalse p r a M j.val rem hjrem (hstep_z a ha)]
    rw [hcongr_j]
    unfold padZeroChainEval; rw [dif_pos hjrem]
    by_cases hlast : rem - j.val = 0
    · rw [chainEval_cast_eq hlast (uOf (M + j.val)) (.ofR .ON_P) (fun tr stF => Gj tr (isOn stF))]
      refine pSum_le_const fun a _ => ?_
      have htr : remTrace p r a (M + j.val) (rem - j.val) = fun i => Fin.elim0 ⟨i.val, hlast ▸ i.isLt⟩ := by
        funext i; exact absurd i.isLt (by omega)
      rw [htr]; exact hGj.2 _ _ _ _ (traceLe_refl _) fun _ => rfl
    · let l := M + j.val
      let k := rem - j.val - 1
      have hkeq : rem - j.val = k + 1 := by omega
      have hlk : l + (k + 1) = 49 := by omega
      let Hk : (Fin (k + 1) → Bool × Bool) → Bool → ℚ :=
        fun tr b => Gj (fun i => tr ⟨i.val, hkeq ▸ i.isLt⟩) b
      have hHk : MonoG (k + 1) Hk :=
        ⟨fun _ _ => hGj.1 _ _, fun _ _ _ _ ht hb => hGj.2 _ _ _ _ (fun i => ht _) hb⟩
      have hcongr_k : pSum Ej (fun a => Gj (remTrace p r a l (rem - j.val)) (termOn p r a)) =
          pSum Ej (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) :=
        pSum_congr fun a _ => by dsimp only [Hk]; congr 1
      rw [hcongr_k, chainEval_cast_eq hkeq (uOf l) (.ofR .ON_P) (fun tr stF => Gj tr (isOn stF))]
      have hEj_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 →
          (Ej a ↔ Ej b) := by
        intro a b hab
        have habM : (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 := by
          apply Fin.ext
          have hv : a.val % 2 ^ (l + 1) = b.val % 2 ^ (l + 1) := congrArg Fin.val hab
          have hdiv : 2 ^ (M + 1) ∣ 2 ^ (l + 1) := Nat.pow_dvd_pow 2 (by omega)
          calc a.val % 2 ^ (M + 1) = (a.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := (Nat.mod_mod_of_dvd a.val hdiv).symm
            _ = (b.val % 2 ^ (l + 1)) % 2 ^ (M + 1) := by rw [hv]
            _ = b.val % 2 ^ (M + 1) := Nat.mod_mod_of_dvd b.val hdiv
        unfold Ej firstHitEvent; rw [if_pos hj10, if_pos hj10]
        refine and_congr (hEpre a b habM) (and_congr Iff.rfl (and_congr ?_ ?_))
        · refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
          have hw : window (M + 1) i (pathOf p a) = window (M + 1) i (pathOf p b) := by
            funext m; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := m.isLt; omega)
          simp only [atTargetPath, advance, hw]
        · have hw : window (M + 1) j.val (pathOf p a) = window (M + 1) j.val (pathOf p b) := by
            funext m; exact pathBit_depends_prefix p (l + 1) (by omega) hab (by have := m.isLt; omega)
          simp only [atTargetPath, advance, hw]
      have hEj_hit : ∀ a, Ej a →
          delta (pathOf p a) r l = 0 ∨
          delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ) ∨
          delta (pathOf p a) r l = (1 : ℤ) % (RING_M : ℤ) := by
        intro a ha
        unfold Ej firstHitEvent at ha; rw [if_pos hj10] at ha
        have hadv : advance M j.val u_M (pathOf p a) r = delta (pathOf p a) r l := by
          rw [← advance_mod, ← hEdel a ha.1, advance_eq]
        simpa only [atTargetPath, hadv, Int.zero_emod] using ha.2.2.2
      let A0 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = 0
      let Am1 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)
      let Ap1 : PathID → Prop := fun a => Ej a ∧ delta (pathOf p a) r l = (1 : ℤ) % (RING_M : ℤ)
      have hd0m : ∀ a, ¬ (A0 a ∧ Am1 a) := fun a ⟨h1, h2⟩ => by have := h1.2.symm.trans h2.2; simp [RING_M] at this
      have hd0p : ∀ a, ¬ (A0 a ∧ Ap1 a) := fun a ⟨h1, h2⟩ => by have := h1.2.symm.trans h2.2; simp [RING_M] at this
      have hdmp : ∀ a, ¬ (Am1 a ∧ Ap1 a) := fun a ⟨h1, h2⟩ => by have := h1.2.symm.trans h2.2; simp [RING_M] at this
      have hcard : pCard Ej = pCard A0 + pCard Am1 + pCard Ap1 := by
        have h1 := pCard_disj2 Ej (fun a => delta (pathOf p a) r l = 0)
        have h2 := pCard_disj2 (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0)
          (fun a => delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ))
        have hm : pCard (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
            delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) = pCard Am1 :=
          pCard_ext fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => hd0m a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
        have hp : pCard (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
            delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ)) = pCard Ap1 :=
          pCard_ext fun a => ⟨fun h => ⟨h.1.1, ((hEj_hit a h.1.1).resolve_left h.1.2).resolve_left h.2⟩,
            fun h => ⟨⟨h.1, fun h0 => hd0p a ⟨⟨h.1, h0⟩, h⟩⟩, fun hm1 => hdmp a ⟨⟨h.1, hm1⟩, h⟩⟩⟩
        change pCard Ej = pCard A0 + _ at h1; rw [h1, h2, hm, hp]; omega
      have hsum : pSum Ej (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) =
          pSum A0 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) +
          pSum Am1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) +
          pSum Ap1 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) := by
        let fHk : PathID → ℚ := fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)
        have h1 := pSum_disj2 Ej (fun a => delta (pathOf p a) r l = 0) fHk
        have h2 := pSum_disj2 (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0)
          (fun a => delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) fHk
        have hm : pSum (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
            delta (pathOf p a) r l = (-1 : ℤ) % (RING_M : ℤ)) fHk = pSum Am1 fHk :=
          pSum_ext fHk fun a => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h0 => hd0m a ⟨⟨h.1, h0⟩, h⟩⟩, h.2⟩⟩
        have hp : pSum (fun a => (Ej a ∧ delta (pathOf p a) r l ≠ 0) ∧
            delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ)) fHk = pSum Ap1 fHk :=
          pSum_ext fHk fun a => ⟨fun h => ⟨h.1.1, ((hEj_hit a h.1.1).resolve_left h.1.2).resolve_left h.2⟩,
            fun h => ⟨⟨h.1, fun h0 => hd0p a ⟨⟨h.1, h0⟩, h⟩⟩, fun hm1 => hdmp a ⟨⟨h.1, hm1⟩, h⟩⟩⟩
        exact h1.trans (by rw [show pSum (fun a => Ej a ∧ ¬ delta (pathOf p a) r l = 0) fHk =
          pSum (fun a => Ej a ∧ delta (pathOf p a) r l ≠ 0) fHk from rfl, h2, hm, hp]; ring)
      have h0_le : pSum A0 (fun a => Hk (remTrace p r a l (k + 1)) (termOn p r a)) ≤
          (pCard A0 : ℚ) * chainEval (k + 1) (uOf l) (.ofR .ON_P) (fun tr stF => Hk tr (isOn stF)) := by
        refine (single_layer_dom_on_pSum p r hlk A0
          (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
          (fun _ h => h.2) Hk hHk).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact chainEval_mono (k + 1) (uOf l) _ rstateLe_on0_onP fun _ _ _ _ ht hst => hHk.2 _ _ _ _ ht (isOn_mono hst)
      have hm_le := single_layer_dom_target1_le_onP p r hlk (Or.inl rfl) Am1
        (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
        (fun _ h => h.2) Hk hHk
      have hp_le := single_layer_dom_target1_le_onP p r hlk (Or.inr rfl) Ap1
        (fun a b hab => and_congr (hEj_pre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (Nat.lt_succ_self l)]))
        (fun _ h => h.2) Hk hHk
      have hcq : (pCard Ej : ℚ) = (pCard A0 : ℚ) + (pCard Am1 : ℚ) + (pCard Ap1 : ℚ) := by exact_mod_cast hcard
      rw [hsum, hcq]; linarith
  · have hemp : pFinset Ej = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have ha' := mem_pFinset.mp ha; unfold Ej firstHitEvent at ha'; rw [if_pos hj10] at ha'; omega
    have h0 : pCard Ej = 0 := by rw [pCard_def, hemp, Finset.card_empty]
    have hs0 : pSum Ej (fun a => G (remTrace p r a M rem) (termOn p r a)) = 0 := by
      unfold pSum; rw [hemp, Finset.sum_empty]
    rw [hs0, h0, Nat.cast_zero, zero_mul]

open Classical in
/-- **Zero-Multiplier Uniform First-Hit Domination (`single_layer_dom_firstHit_unif`)**:
For ANY `2 ≤ b_post ≤ 9`, `δ_min ≤ 9`, and ANY layer `M` with `M + δ_min ≤ 5 * b_post`,
dominates `singleBlockMask` on blocks `b_post .. 9` by `firstHitUnifMeasure δ_min (9 - b_post)`
with **unit multiplier (`c_suf = 1`)**! -/
theorem single_layer_dom_firstHit_unif (p : Pos) (pid : PathID)
    {M b_post δ_min : ℕ} (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9)
    (hδ9 : δ_min ≤ 9) (hMδ : M + δ_min ≤ 5 * b_post)
    (u_M : ℤ) (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath (M + 1) (by omega) a).1 = (splitPath (M + 1) (by omega) b).1 → (E a ↔ E b))
    (hEdel : ∀ a, E a → delta (pathOf p a) (pathOf p pid) M = u_M % (RING_M : ℤ))
    (G : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ Ms, 0 ≤ G Ms)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
      (pCard E : ℚ) * ∑ Ms, firstHitUnifMeasure δ_min (9 - b_post) Ms * G Ms := by
  let r := pathOf p pid
  let kTail := 9 - b_post
  let remB := 5 * kTail + 4
  let Gb : (Fin remB → Bool × Bool) → Bool → ℚ := fun tr b => G (packRingTrace kTail tr b)
  have hGb : MonoG remB Gb :=
    ⟨fun _ _ => hG_nn _, fun _ _ _ _ ht hb => hG_mono _ _ fun j => packRingTrace_mono kTail ht hb j⟩
  have hR_onP_eq : (∑ Ms, ringTailProb kTail .ON_P Ms * G Ms) =
      chainEval remB 0 (.ofR .ON_P) (fun tr stF => Gb tr (isOn stF)) :=
    (chainEval_eq_sum_ringTailProb kTail .ON_P G).symm
  have hR_max_eq : (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) =
      chainEval remB 0 (.ofR .MAX) (fun tr stF => Gb tr (isOn stF)) :=
    (chainEval_eq_sum_ringTailProb kTail .MAX G).symm
  have hsum_unif :
      (∑ Ms, firstHitUnifMeasure δ_min kTail Ms * G Ms) =
      (∑ Ms, ringTailProb kTail .ON_P Ms * G Ms) +
      (256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) +
      (∑ k : Fin 10, if 1 ≤ k.val ∧ δ_min + k.val < 10 then
        (3 / (2 : ℚ) ^ (δ_min + k.val)) *
          (if hpad : k.val ≤ remB then
            chainEval (remB - k.val) (uOf k.val) (.ofR .ON_P)
              (fun tr stF => Gb (padFalseTrace k.val remB hpad tr) (isOn stF))
           else G (fun _ => (0, 0)))
        else 0) +
      (∑ k : Fin 11, if 1 ≤ k.val ∧ k.val ≤ 10 - δ_min then
        (3 / 512 : ℚ) *
          (if hpad : k.val ≤ remB then
            chainEval (remB - k.val) (uOf k.val) (.ofR .ON_P)
              (fun tr stF => Gb (padFalseTrace k.val remB hpad tr) (isOn stF))
           else G (fun _ => (0, 0)))
        else 0) := by
    unfold firstHitUnifMeasure
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    · congr 1
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 1 ≤ k.val ∧ δ_min + k.val < 10
        · rw [if_pos hk]
          simp_rw [if_pos hk, mul_assoc, ← Finset.mul_sum]
          congr 1
          by_cases hpad : k.val ≤ remB
          · rw [dif_pos hpad]
            have hpad' : k.val ≤ 5 * kTail + 4 := hpad
            simp_rw [dif_pos hpad']
            exact sum_padRingTailProb_eq_chainEval k.val kTail hpad' .ON_P G
          · rw [dif_neg hpad]
            have hpad' : ¬ k.val ≤ 5 * kTail + 4 := hpad
            simp_rw [dif_neg hpad']
            rw [Finset.sum_eq_single (fun _ => ((0 : Fin 32), (0 : Fin 32)))]
            · rw [if_pos rfl, one_mul]
            · intro Ms _ hne; rw [if_neg hne, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hk]; simp [if_neg hk]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ 10 - δ_min
      · rw [if_pos hk]
        simp_rw [if_pos hk, mul_assoc, ← Finset.mul_sum]
        congr 1
        by_cases hpad : k.val ≤ remB
        · rw [dif_pos hpad]
          have hpad' : k.val ≤ 5 * kTail + 4 := hpad
          simp_rw [dif_pos hpad']
          exact sum_padRingTailProb_eq_chainEval k.val kTail hpad' .ON_P G
        · rw [dif_neg hpad]
          have hpad' : ¬ k.val ≤ 5 * kTail + 4 := hpad
          simp_rw [dif_neg hpad']
          rw [Finset.sum_eq_single (fun _ => ((0 : Fin 32), (0 : Fin 32)))]
          · rw [if_pos rfl, one_mul]
          · intro Ms _ hne; rw [if_neg hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hk]; simp [if_neg hk]
  by_cases hgap10 : M + 10 ≤ 5 * b_post
  · have hmix := single_layer_dom_after10_ring_mix p pid hb2 hb9 hgap10 u_M E hEpre hEdel G hG_nn hG_mono
    refine hmix.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine Finset.sum_le_sum fun Ms _ => mul_le_mul_of_nonneg_right ?_ (hG_nn Ms)
    unfold mixTailProb firstHitUnifMeasure
    have h1 : (3 / 1024 : ℚ) * ringTailProb kTail .ON_P Ms ≤ ringTailProb kTail .ON_P Ms := by
      have := ringTailProb_nonneg kTail .ON_P Ms; linarith
    have h2 : (1 - 3 / 1024 : ℚ) * ringTailProb kTail .MAX Ms ≤
        (256 / 255 : ℚ) ^ (10 - δ_min) * ringTailProb kTail .MAX Ms := by
      have hge1 : (1 : ℚ) ≤ (256 / 255 : ℚ) ^ (10 - δ_min) := one_le_pow₀ (by norm_num)
      have := ringTailProb_nonneg kTail .MAX Ms; nlinarith
    have h3 : 0 ≤ ∑ k : Fin 10, if 1 ≤ k.val ∧ δ_min + k.val < 10 then
        (3 / (2 : ℚ) ^ (δ_min + k.val)) *
          (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
           else if Ms = (fun _ => (0, 0)) then 1 else 0) else 0 := Finset.sum_nonneg fun k _ => by
      split_ifs with ha hb hc
      · exact mul_nonneg (by positivity) (padRingTailProb_nonneg k.val kTail hb .ON_P Ms)
      · positivity
      · exact mul_nonneg (by positivity) le_rfl
      · exact le_rfl
    have h4 : 0 ≤ ∑ k : Fin 11, if 1 ≤ k.val ∧ k.val ≤ 10 - δ_min then
        (3 / 512 : ℚ) *
          (if hpad : k.val ≤ 5 * kTail + 4 then padRingTailProb k.val kTail hpad .ON_P Ms
           else if Ms = (fun _ => (0, 0)) then 1 else 0) else 0 := Finset.sum_nonneg fun k _ => by
      split_ifs with ha hb hc
      · exact mul_nonneg (by norm_num) (padRingTailProb_nonneg k.val kTail hb .ON_P Ms)
      · norm_num
      · norm_num
      · exact le_rfl
    linarith
  · -- `5 * b_post - M < 10` (`δ_min ≤ δ ≤ 9`): partition `E` into the 11 `firstHitEvent`s!
    let δ := 5 * b_post - M
    have hδ_ge : δ_min ≤ δ := by omega
    have hδ10 : δ < 10 := by omega
    let rem := 49 - M
    have hremB_eq : rem = δ + remB := by omega
    let Gtr : (Fin rem → Bool × Bool) → Bool → ℚ :=
      fun tr b => Gb (fun i => tr ⟨δ + i.val, by have := i.isLt; omega⟩) b
    have hGtr : MonoG rem Gtr :=
      ⟨fun _ _ => hGb.1 _ _, fun _ _ _ _ ht hb => hGb.2 _ _ _ _ (fun i => ht _) hb⟩
    have hcongr : pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) =
        pSum E (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) := by
      refine pSum_congr fun a _ => ?_
      dsimp only [Gtr, Gb]; congr 1; funext j
      have hpack := packRingTrace_remTrace kTail p pid a b_post (by omega) j
      have hslice : (fun i : Fin remB => remTrace p r a M rem ⟨δ + i.val, by have := i.isLt; omega⟩) =
          remTrace p r a (5 * b_post) remB := by
        funext i; unfold remTrace; congr 1; dsimp only [δ]; omega
      rw [hslice]; exact hpack.symm
    rw [hcongr]
    have hsum_part : pSum E (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) =
        ∑ j : Fin 11, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) := by
      unfold pSum
      rw [firstHitEvent_union_eq p r M u_M E, Finset.sum_biUnion]
      intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro a h1 h2
      exact firstHitEvent_disjoint p r M u_M E hne a ⟨mem_pFinset.mp h1, mem_pFinset.mp h2⟩
    have hstep_zero : ∀ {m : ℕ}, m ≤ 10 → ∀ a, E a → noHitBefore p r M m u_M a →
        ∀ i < m, M + i < 49 → stepMask p r a (M + i) = (false, false) := by
      intro m _ a hEa hno i hi hlt49
      have hadv : advance M i u_M (pathOf p a) r = delta (pathOf p a) r (M + i) := by
        rw [← advance_mod, ← hEdel a hEa, advance_eq]
      have hno' := hno i hi
      simp only [atTargetPath, hadv, Int.zero_emod] at hno'
      have hm := off_step_miss (pathOf p a) r (M + i)
        (mt (delta_zero _ _ _).mpr fun h => hno' (Or.inl h))
        (fun h => hno' (Or.inr (Or.inl h))) (fun h => hno' (Or.inr (Or.inr h)))
      simp [stepMask, hm.2.1, hm.2.2]
    have hcard_le_E : ∀ j : Fin 11, (pCard (firstHitEvent p r M u_M E j) : ℚ) ≤ (pCard E : ℚ) := fun j => by
      exact_mod_cast pCard_mono fun a ha => by
        unfold firstHitEvent at ha; split_ifs at ha with h <;> exact ha.1
    -- Split `Fin 11` into `S_le := {j | j.val ≤ δ}`, `S_gt := {j | δ < j.val ∧ j.val < 10}`, `{10}`!
    let S_le : Finset (Fin 11) := Finset.univ.filter (fun j : Fin 11 => j.val ≤ δ)
    let S_gt : Finset (Fin 11) := Finset.univ.filter (fun j : Fin 11 => δ < j.val ∧ j.val < 10)
    -- Bound on `j ∈ S_le`: `≤ pCard (firstHitEvent j) * R_onP`!
    have hbd_le : ∀ j ∈ S_le,
        pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) ≤
          (pCard (firstHitEvent p r M u_M E j) : ℚ) * (∑ Ms, ringTailProb kTail .ON_P Ms * G Ms) := by
      intro j hj
      have hjδ : j.val ≤ δ := (Finset.mem_filter.mp hj).2
      have hj10 : j.val < 10 := by omega
      have hdom_j := single_layer_dom_firstHit_branch_j p r (M := M) (rem := rem) (by omega)
        u_M E hEpre hEdel j hj10 Gtr hGtr
      refine hdom_j.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have hjrem : j.val ≤ rem := by omega
      unfold padZeroChainEval
      rw [dif_pos hjrem]
      let gap := δ - j.val
      have hcast_eq : rem - j.val = gap + remB := by omega
      have hu_iter : Nat.iterate nextU gap (uOf (M + j.val)) = 0 := by
        rw [← uOf_add_eq (M + j.val) gap, show M + j.val + gap = 5 * b_post by omega]
        exact Fin.ext (by simp [uOf])
      rw [chainEval_cast_eq hcast_eq]
      have hcongr_j :
          chainEval (gap + remB) (uOf (M + j.val)) (.ofR .ON_P)
            (fun tr stF => Gtr (padFalseTrace j.val rem hjrem (fun i => tr ⟨i.val, hcast_eq ▸ i.isLt⟩)) (isOn stF)) =
          chainEval (gap + remB) (uOf (M + j.val)) (.ofR .ON_P)
            (fun tr stF => Gb (fun i => tr ⟨gap + i.val, by have := i.isLt; omega⟩) (isOn stF)) := by
        congr 1; funext tr stF; dsimp only [Gtr]; congr 1; funext i
        unfold padFalseTrace; dsimp only
        rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
      rw [hcongr_j, hR_onP_eq]
      simpa only [hu_iter] using chainEval_skip_le_onP gap remB (uOf (M + j.val)) (.ofR .ON_P) Gb hGb
    -- Sum over `S_le`: `≤ pCard E * R_onP`!
    have hsum_le_bd :
        (∑ j ∈ S_le, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))) ≤
          (pCard E : ℚ) * (∑ Ms, ringTailProb kTail .ON_P Ms * G Ms) := by
      have hcard_S : (∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ)) ≤ (pCard E : ℚ) := by
        rw [← Nat.cast_sum]
        have hnat : ∑ j ∈ S_le, pCard (firstHitEvent p r M u_M E j) ≤ pCard E := by
          simp only [pCard_def]
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun a ha => ?_
            rw [Finset.mem_biUnion] at ha
            obtain ⟨j, _, hj⟩ := ha
            have ha' := mem_pFinset.mp hj
            unfold firstHitEvent at ha'; split_ifs at ha' with h <;> exact mem_pFinset.mpr ha'.1
          · intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a h1 h2
            exact firstHitEvent_disjoint p r M u_M E hne a ⟨mem_pFinset.mp h1, mem_pFinset.mp h2⟩
        exact_mod_cast hnat
      have hR_nn : 0 ≤ ∑ Ms, ringTailProb kTail .ON_P Ms * G Ms :=
        Finset.sum_nonneg fun Ms _ => mul_nonneg (ringTailProb_nonneg kTail .ON_P Ms) (hG_nn Ms)
      calc (∑ j ∈ S_le, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)))
          ≤ ∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ) * (∑ Ms, ringTailProb kTail .ON_P Ms * G Ms) :=
            Finset.sum_le_sum hbd_le
        _ = (∑ j ∈ S_le, (pCard (firstHitEvent p r M u_M E j) : ℚ)) * (∑ Ms, ringTailProb kTail .ON_P Ms * G Ms) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (pCard E : ℚ) * (∑ Ms, ringTailProb kTail .ON_P Ms * G Ms) :=
            mul_le_mul_of_nonneg_right hcard_S hR_nn
    -- Bound on `j ∈ S_gt` (`k = j - δ ∈ 1..9 - δ`):
    have hsum_gt_bd :
        (∑ j ∈ S_gt, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))) ≤
          (pCard E : ℚ) * ∑ k : Fin 10, if 1 ≤ k.val ∧ δ_min + k.val < 10 then
            (3 / (2 : ℚ) ^ (δ_min + k.val)) *
              (if hpad : k.val ≤ remB then
                chainEval (remB - k.val) (uOf k.val) (.ofR .ON_P)
                  (fun tr stF => Gb (padFalseTrace k.val remB hpad tr) (isOn stF))
               else G (fun _ => (0, 0)))
            else 0 := by
      let termK (k : Fin 10) : ℚ :=
        if 1 ≤ k.val ∧ δ_min + k.val < 10 then
          (3 / (2 : ℚ) ^ (δ_min + k.val)) *
            (if hpad : k.val ≤ remB then
              chainEval (remB - k.val) (uOf k.val) (.ofR .ON_P)
                (fun tr stF => Gb (padFalseTrace k.val remB hpad tr) (isOn stF))
             else G (fun _ => (0, 0)))
        else 0
      have htermK_nn : ∀ k : Fin 10, 0 ≤ termK k := fun k => by
        dsimp only [termK]; split_ifs with ha hb
        · exact mul_nonneg (by positivity) (chainEval_nonneg _ _ _ fun _ _ => hGb.1 _ _)
        · exact mul_nonneg (by positivity) (hG_nn _)
        · exact le_rfl
      have hper_j : ∀ j (hj : j ∈ S_gt),
          pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) ≤
            (pCard E : ℚ) * termK ⟨j.val - δ, by have := (Finset.mem_filter.mp hj).2; omega⟩ := by
        intro j hj
        obtain ⟨hδj, hj10⟩ := (Finset.mem_filter.mp hj).2
        let k : ℕ := j.val - δ
        have hk_cond : 1 ≤ k ∧ δ_min + k < 10 := by omega
        have hdom_j := single_layer_dom_firstHit_branch_j p r (M := M) (rem := rem) (by omega)
          u_M E hEpre hEdel j hj10 Gtr hGtr
        by_cases hMj49 : M + j.val ≤ 49
        · have hcard_j := pCard_firstHitEvent_le p r hj10 hMj49 u_M E hEpre
          have hpow_le : (3 / (2 : ℚ) ^ j.val) ≤ 3 / (2 : ℚ) ^ (δ_min + k) := by
            have h2le : (2 : ℚ) ^ (δ_min + k) ≤ (2 : ℚ) ^ j.val :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2le
          have hjrem : j.val ≤ rem := by omega
          have hpad : k ≤ remB := by omega
          unfold padZeroChainEval at hdom_j
          rw [dif_pos hjrem] at hdom_j
          have hcast_n : rem - j.val = remB - k := by omega
          have hu_eq : uOf (M + j.val) = uOf k := by
            apply Fin.ext; simp only [uOf]; have : M + j.val = 5 * b_post + k := by omega
            rw [this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
          have hcongr_k :
              chainEval (rem - j.val) (uOf (M + j.val)) (.ofR .ON_P)
                (fun tr stF => Gtr (padFalseTrace j.val rem hjrem tr) (isOn stF)) =
              chainEval (remB - k) (uOf k) (.ofR .ON_P)
                (fun tr stF => Gb (padFalseTrace k remB hpad tr) (isOn stF)) := by
            rw [chainEval_cast_eq hcast_n, hu_eq]
            congr 1; funext tr stF; dsimp only [Gtr]; congr 1; funext i
            unfold padFalseTrace; dsimp only
            by_cases hi : i.val < k
            · rw [dif_pos (by omega), dif_pos hi]
            · rw [dif_neg (by omega), dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
          rw [hcongr_k] at hdom_j
          have hc_nn : 0 ≤ chainEval (remB - k) (uOf k) (.ofR .ON_P)
              (fun tr stF => Gb (padFalseTrace k remB hpad tr) (isOn stF)) :=
            chainEval_nonneg _ _ _ fun _ _ => hGb.1 _ _
          dsimp only [termK]; rw [if_pos hk_cond, dif_pos hpad]
          calc pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a))
              ≤ (pCard (firstHitEvent p r M u_M E j) : ℚ) *
                  chainEval (remB - k) (uOf k) (.ofR .ON_P)
                    (fun tr stF => Gb (padFalseTrace k remB hpad tr) (isOn stF)) := hdom_j
            _ ≤ ((3 / (2 : ℚ) ^ j.val) * (pCard E : ℚ)) *
                  chainEval (remB - k) (uOf k) (.ofR .ON_P)
                    (fun tr stF => Gb (padFalseTrace k remB hpad tr) (isOn stF)) :=
                mul_le_mul_of_nonneg_right hcard_j hc_nn
            _ ≤ ((3 / (2 : ℚ) ^ (δ_min + k)) * (pCard E : ℚ)) *
                  chainEval (remB - k) (uOf k) (.ofR .ON_P)
                    (fun tr stF => Gb (padFalseTrace k remB hpad tr) (isOn stF)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hc_nn
            _ = (pCard E : ℚ) * ((3 / (2 : ℚ) ^ (δ_min + k)) *
                  chainEval (remB - k) (uOf k) (.ofR .ON_P)
                    (fun tr stF => Gb (padFalseTrace k remB hpad tr) (isOn stF))) := by ring
        · -- `M + j > 49` (`j > rem`, `k > remB`): `firstHitEvent j` is empty (`M + j < 50` fails)!
          have h0 : pCard (firstHitEvent p r M u_M E j) = 0 := by
            rw [pCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro a ha; have ha' := mem_pFinset.mp ha
            unfold firstHitEvent at ha'; rw [if_pos hj10] at ha'; omega
          have hsum0 : pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) = 0 := by
            unfold pSum
            have hemp : pFinset (firstHitEvent p r M u_M E j) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
              have ha' := mem_pFinset.mp ha; unfold firstHitEvent at ha'; rw [if_pos hj10] at ha'; omega
            rw [hemp, Finset.sum_empty]
          rw [hsum0]
          exact mul_nonneg (Nat.cast_nonneg _) (htermK_nn _)
      let fK : Fin 11 → Fin 10 := fun j => ⟨(j.val - δ) % 10, Nat.mod_lt _ (by decide)⟩
      have hfK_eq : ∀ j ∈ S_gt, (fK j).val = j.val - δ := fun j hj => by
        obtain ⟨hδj, hj10⟩ := (Finset.mem_filter.mp hj).2
        dsimp only [fK]; exact Nat.mod_eq_of_lt (by omega)
      have hfK_inj : Set.InjOn fK S_gt := fun j1 hj1 j2 hj2 heq => by
        have h1 := hfK_eq j1 hj1; have h2 := hfK_eq j2 hj2
        have hv : (fK j1).val = (fK j2).val := congrArg Fin.val heq
        obtain ⟨hδ1, _⟩ := (Finset.mem_filter.mp hj1).2
        obtain ⟨hδ2, _⟩ := (Finset.mem_filter.mp hj2).2
        exact Fin.ext (by omega)
      rw [Finset.mul_sum]
      calc (∑ j ∈ S_gt, pSum (firstHitEvent p r M u_M E j) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)))
          ≤ ∑ j ∈ S_gt, (pCard E : ℚ) * termK (fK j) := Finset.sum_le_sum fun j hj => by
            have hfe : fK j = ⟨j.val - δ, by have := (Finset.mem_filter.mp hj).2; omega⟩ :=
              Fin.ext (hfK_eq j hj)
            rw [hfe]; exact hper_j j hj
        _ = ∑ k ∈ S_gt.image fK, (pCard E : ℚ) * termK k :=
            (Finset.sum_image (f := fun k : Fin 10 => (pCard E : ℚ) * termK k)
              fun a ha b hb h => hfK_inj ha hb h).symm
        _ ≤ ∑ k : Fin 10, (pCard E : ℚ) * termK k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (htermK_nn k)
    -- Bound on `j = 10` (`noHitBefore 10`):
    have h10_bd :
        pSum (firstHitEvent p r M u_M E ⟨10, by decide⟩) (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) ≤
          (pCard E : ℚ) *
            ((256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) +
             ∑ k : Fin 11, if 1 ≤ k.val ∧ k.val ≤ 10 - δ_min then
               (3 / 512 : ℚ) *
                 (if hpad : k.val ≤ remB then
                   chainEval (remB - k.val) (uOf k.val) (.ofR .ON_P)
                     (fun tr stF => Gb (padFalseTrace k.val remB hpad tr) (isOn stF))
                  else G (fun _ => (0, 0)))
               else 0) := by
      let E10 := firstHitEvent p r M u_M E ⟨10, by decide⟩
      let k10 : Fin 11 := ⟨10 - δ, by omega⟩
      have hk10_cond : 1 ≤ k10.val ∧ k10.val ≤ 10 - δ_min := by dsimp only [k10]; omega
      let term10 (k : Fin 11) : ℚ :=
        if 1 ≤ k.val ∧ k.val ≤ 10 - δ_min then
          (3 / 512 : ℚ) *
            (if hpad : k.val ≤ remB then
              chainEval (remB - k.val) (uOf k.val) (.ofR .ON_P)
                (fun tr stF => Gb (padFalseTrace k.val remB hpad tr) (isOn stF))
             else G (fun _ => (0, 0)))
        else 0
      have hterm10_nn : ∀ k : Fin 11, 0 ≤ term10 k := fun k => by
        dsimp only [term10]; split_ifs with ha hb
        · exact mul_nonneg (by norm_num) (chainEval_nonneg _ _ _ fun _ _ => hGb.1 _ _)
        · exact mul_nonneg (by norm_num) (hG_nn _)
        · exact le_rfl
      have hsingle10 : term10 k10 ≤ ∑ k : Fin 11, term10 k :=
        Finset.single_le_sum (f := term10) (fun k _ => hterm10_nn k) (Finset.mem_univ k10)
      have hRmax_nn : 0 ≤ ∑ Ms, ringTailProb kTail .MAX Ms * G Ms :=
        Finset.sum_nonneg fun Ms _ => mul_nonneg (ringTailProb_nonneg kTail .MAX Ms) (hG_nn Ms)
      by_cases h10rem : 10 ≤ rem
      · have hmin : min 10 (50 - M) = 10 := by omega
        have hE10_iff : ∀ a, E10 a ↔ E a ∧ noHitBefore p r M 10 u_M a := fun a => by
          unfold E10 firstHitEvent; rw [if_neg (by decide), hmin]
        have hk_le : k10.val ≤ remB := by dsimp only [k10]; omega
        let G10 : (Fin (rem - 10) → Bool × Bool) → Bool → ℚ :=
          fun tr b => Gtr (padFalseTrace 10 rem h10rem tr) b
        have hG10 : MonoG (rem - 10) G10 :=
          ⟨fun _ _ => hGtr.1 _ _, fun _ _ _ _ ht hb => hGtr.2 _ _ _ _ (padFalseTrace_mono 10 rem h10rem ht) hb⟩
        have hcongr10 : pSum E10 (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) =
            pSum (fun a => E a ∧ noHitBefore p r M 10 u_M a)
              (fun a => G10 (remTrace p r a (M + 10) (rem - 10)) (termOn p r a)) := by
          rw [pSum_ext _ hE10_iff]
          refine pSum_congr fun a ha => ?_
          dsimp only [G10]
          rw [remTrace_eq_padFalse p r a M 10 rem h10rem (fun i hi => hstep_zero le_rfl a ha.1 ha.2 i hi (by omega))]
        rw [hcongr10]
        have hmix := single_layer_dom_noHit10_mix p r (M := M) (rem := rem - 10) (by omega) u_M E hEpre hEdel G10 hG10
        have hcast_n : rem - 10 = remB - k10.val := by dsimp only [k10]; omega
        have hu_eq : uOf (M + 10) = uOf k10.val := by
          apply Fin.ext; simp only [uOf]; have : M + 10 = 5 * b_post + k10.val := by dsimp only [k10]; omega
          rw [this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
        have hu_iter : uOf k10.val = Nat.iterate nextU k10.val 0 := by
          have := uOf_add_eq (5 * b_post) k10.val
          have hu0 : uOf (5 * b_post) = 0 := Fin.ext (by simp [uOf])
          have h5 : uOf (5 * b_post + k10.val) = uOf k10.val := by
            apply Fin.ext; simp [uOf, Nat.add_mod]
          rw [h5, hu0] at this; exact this
        have hG10_eq : ∀ (st : RState),
            chainEval (rem - 10) (uOf (M + 10)) (.ofR st) (fun tr stF => G10 tr (isOn stF)) =
            chainEval (remB - k10.val) (uOf k10.val) (.ofR st)
              (fun tr stF => Gb (padFalseTrace k10.val remB hk_le tr) (isOn stF)) := fun st => by
          rw [chainEval_cast_eq hcast_n, hu_eq]
          congr 1; funext tr stF; dsimp only [G10, Gtr]; congr 1; funext i
          unfold padFalseTrace; dsimp only
          by_cases hi : i.val < k10.val
          · rw [dif_pos (by omega), dif_pos hi]
          · rw [dif_neg (by omega), dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
        rw [hG10_eq .ON_P, hG10_eq .MAX] at hmix
        have hmax_bd :
            chainEval (remB - k10.val) (uOf k10.val) (.ofR .MAX)
              (fun tr stF => Gb (padFalseTrace k10.val remB hk_le tr) (isOn stF)) ≤
            (256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) := by
          rw [hu_iter, hR_max_eq]
          have h1 := chainEval_padFalse_le_max_pow k10.val remB hk_le 0 Gb hGb
          have hpow : (256 / 255 : ℚ) ^ k10.val ≤ (256 / 255 : ℚ) ^ (10 - δ_min) :=
            pow_le_pow_right₀ (by norm_num) (by dsimp only [k10]; omega)
          exact h1.trans (mul_le_mul_of_nonneg_right hpow (chainEval_nonneg _ _ _ fun _ _ => hGb.1 _ _))
        have hcard10 : (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) ≤ (pCard E : ℚ) := by
          rw [← pCard_ext hE10_iff]; exact hcard_le_E ⟨10, by decide⟩
        have hterm_eq : term10 k10 = (3 / 512 : ℚ) *
            chainEval (remB - k10.val) (uOf k10.val) (.ofR .ON_P)
              (fun tr stF => Gb (padFalseTrace k10.val remB hk_le tr) (isOn stF)) := by
          dsimp only [term10]; simp only [hk10_cond, and_self, ↓reduceIte, hk_le, ↓reduceDIte]
        have h509_le : (509 / 512 : ℚ) *
            chainEval (remB - k10.val) (uOf k10.val) (.ofR .MAX)
              (fun tr stF => Gb (padFalseTrace k10.val remB hk_le tr) (isOn stF)) ≤
            (256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) := by
          have hnn := chainEval_nonneg (remB - k10.val) (uOf k10.val) (.ofR .MAX)
            (G := fun tr stF => Gb (padFalseTrace k10.val remB hk_le tr) (isOn stF))
            (fun _ _ => hGb.1 _ _)
          linarith
        have hinner_nn : 0 ≤ (256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) +
            ∑ k : Fin 11, term10 k :=
          add_nonneg (mul_nonneg (by positivity) hRmax_nn) (Finset.sum_nonneg fun k _ => hterm10_nn k)
        refine hmix.trans ?_
        calc (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) * _
            ≤ (pCard (fun a => E a ∧ noHitBefore p r M 10 u_M a) : ℚ) *
                ((256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) +
                  ∑ k : Fin 11, term10 k) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ ≤ (pCard E : ℚ) *
                ((256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) +
                  ∑ k : Fin 11, term10 k) :=
              mul_le_mul_of_nonneg_right hcard10 hinner_nn
      · -- `rem < 10`: all steps through layer 49 are `(false, false)` and `termOn = false`!
        have hmin : min 10 (50 - M) = rem + 1 := by omega
        have hcongr10 : pSum E10 (fun a => Gtr (remTrace p r a M rem) (termOn p r a)) =
            pSum E10 (fun _ => Gb (fun _ => (false, false)) false) := by
          refine pSum_congr fun a ha => ?_
          unfold E10 firstHitEvent at ha; rw [if_neg (by decide), hmin] at ha
          have htr : remTrace p r a M rem = fun _ => (false, false) := by
            funext i; exact hstep_zero (by omega) a ha.1 ha.2 i.val (by omega) (by omega)
          have hterm : termOn p r a = false := by
            have hno49 := ha.2 rem (Nat.lt_succ_self rem)
            have hadv : advance M rem u_M (pathOf p a) r = delta (pathOf p a) r 49 := by
              rw [← advance_mod, ← hEdel a ha.1, advance_eq, show M + rem = 49 by omega]
            simp only [atTargetPath, hadv, Int.zero_emod] at hno49
            have hne49 : (pathOf p a).index 49 ≠ r.index 49 :=
              mt (delta_zero _ _ _).mpr fun h0 => hno49 (Or.inl h0)
            simp [termOn, hne49]
          rw [htr, hterm]
        rw [hcongr10, pSum_const]
        have h0_le : Gb (fun _ => (false, false)) false ≤ ∑ Ms, ringTailProb kTail .MAX Ms * G Ms := by
          rw [hR_max_eq]
          have hconst : Gb (fun _ => (false, false)) false =
              chainEval remB 0 (.ofR .MAX) (fun _ _ => Gb (fun _ => (false, false)) false) :=
            (chainEval_const remB 0 (.ofR .MAX) _).symm
          rw [hconst]
          exact chainEval_mono_fun remB 0 (.ofR .MAX) fun tr stF =>
            hGb.2 _ _ _ _ (fun _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩)
              (fun h => Bool.noConfusion h)
        have hpow_ge1 : (1 : ℚ) ≤ (256 / 255 : ℚ) ^ (10 - δ_min) := one_le_pow₀ (by norm_num)
        have hsum_nn : 0 ≤ ∑ k : Fin 11, term10 k := Finset.sum_nonneg fun k _ => hterm10_nn k
        have hcard10 : (pCard E10 : ℚ) ≤ (pCard E : ℚ) := hcard_le_E ⟨10, by decide⟩
        calc (pCard E10 : ℚ) * Gb (fun _ => (false, false)) false
            ≤ (pCard E10 : ℚ) * ((256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) +
                ∑ k : Fin 11, term10 k) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
          _ ≤ (pCard E : ℚ) * ((256 / 255 : ℚ) ^ (10 - δ_min) * (∑ Ms, ringTailProb kTail .MAX Ms * G Ms) +
                ∑ k : Fin 11, term10 k) :=
              mul_le_mul_of_nonneg_right hcard10 (add_nonneg (mul_nonneg (by positivity) hRmax_nn) hsum_nn)
    -- Combine the 3 disjoint subsets `S_le`, `S_gt`, `{10}` of `Fin 11`!
    have hunion11 : (Finset.univ : Finset (Fin 11)) = S_le ∪ S_gt ∪ {⟨10, by decide⟩} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff, S_le, S_gt, Fin.ext_iff]
      have := j.isLt; omega
    have hdisj1 : Disjoint S_le S_gt := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint (S_le ∪ S_gt) {⟨10, by decide⟩} := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have hj10 : j.val = 10 := congrArg Fin.val (Finset.mem_singleton.mp h2)
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).2; omega
      · have := (Finset.mem_filter.mp hb).2; omega
    rw [hsum_part, hunion11, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, hsum_unif]
    linarith

/-- Leading-`mc` padded ring-tail distribution on all 8 ring blocks `b = 2..9` (`kTail = 7`):
sets `stepMask 10 = (true, false)`, followed by `pad` zero steps `(false, false)` and `chainEval`.
Used for layer-11 (`M = 11`) donors in `l = 10` length-3 cascades (`c_suf = 1` on all 8 ring blocks!). -/
def padMc1RingTailProb (pad : ℕ) (hpad : pad ≤ 38) (st : RState)
    (Ms : Fin 8 → Fin 32 × Fin 32) : ℚ :=
  chainEval (38 - pad) (uOf (1 + pad)) (.ofR st)
    (fun tr stF =>
      if packRingTrace 7 (Fin.cons (true, false) (padFalseTrace pad 38 hpad tr)) (isOn stF) = Ms
      then 1 else 0)

theorem padMc1RingTailProb_nonneg (pad : ℕ) (hpad : pad ≤ 38) (st : RState)
    (Ms : Fin 8 → Fin 32 × Fin 32) :
    0 ≤ padMc1RingTailProb pad hpad st Ms :=
  chainEval_nonneg _ _ _ fun _ _ => by split_ifs <;> norm_num

theorem sum_padMc1RingTailProb_eq_chainEval (pad : ℕ) (hpad : pad ≤ 38) (st : RState)
    (G : (Fin 8 → Fin 32 × Fin 32) → ℚ) :
    (∑ Ms : Fin 8 → Fin 32 × Fin 32, padMc1RingTailProb pad hpad st Ms * G Ms) =
      chainEval (38 - pad) (uOf (1 + pad)) (.ofR st)
        (fun tr stF => G (packRingTrace 7 (Fin.cons (true, false) (padFalseTrace pad 38 hpad tr)) (isOn stF))) := by
  unfold padMc1RingTailProb
  have h1 : ∀ Ms : Fin 8 → Fin 32 × Fin 32,
      chainEval (38 - pad) (uOf (1 + pad)) (.ofR st)
          (fun tr stF =>
            if packRingTrace 7 (Fin.cons (true, false) (padFalseTrace pad 38 hpad tr)) (isOn stF) = Ms
            then 1 else 0) * G Ms =
      chainEval (38 - pad) (uOf (1 + pad)) (.ofR st)
          (fun tr stF =>
            G Ms * (if packRingTrace 7 (Fin.cons (true, false) (padFalseTrace pad 38 hpad tr)) (isOn stF) = Ms
                    then 1 else 0)) := fun Ms => by rw [mul_comm, ← chainEval_mul_const]
  simp_rw [h1, ← chainEval_sum]
  congr 1; funext tr stF
  rw [Finset.sum_eq_single (packRingTrace 7 (Fin.cons (true, false) (padFalseTrace pad 38 hpad tr)) (isOn stF))]
  · simp
  · intro Ms _ hne; rw [if_neg (Ne.symm hne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Zero-multiplier dominating measure on ALL 8 ring blocks `b = 2..9` covering BOTH `M = 10`
(`delta 10 ∈ {±1, ±3}`) and `M = 11` (`slot 11 (r.sibling 9) s` with `s ≤ 2`, `mwBit 10 = false`)! -/
def ring2Len3Measure (Ms : Fin 8 → Fin 32 × Fin 32) : ℚ :=
  firstHitUnifMeasure 0 7 Ms +
  padMc1RingTailProb 0 (by decide) .ON_P Ms +
  (∑ j : Fin 10, if 1 ≤ j.val then
    (3 / (2 : ℚ) ^ j.val) * padMc1RingTailProb j.val (by have := j.isLt; omega) .ON_P Ms
    else 0) +
  (3 / 512 : ℚ) * padMc1RingTailProb 10 (by decide) .ON_P Ms +
  (509 / 512 : ℚ) * padMc1RingTailProb 10 (by decide) .MAX Ms

theorem ring2Len3Measure_nonneg (Ms : Fin 8 → Fin 32 × Fin 32) :
    0 ≤ ring2Len3Measure Ms := by
  unfold ring2Len3Measure
  have h1 := firstHitUnifMeasure_nonneg 0 7 Ms
  have h2 := padMc1RingTailProb_nonneg 0 (by decide) .ON_P Ms
  have h3 : 0 ≤ ∑ j : Fin 10, if 1 ≤ j.val then
      (3 / (2 : ℚ) ^ j.val) * padMc1RingTailProb j.val (by have := j.isLt; omega) .ON_P Ms else 0 :=
    Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (by positivity) (padMc1RingTailProb_nonneg _ _ _ _)
      · exact le_rfl
  have h4 := mul_nonneg (by norm_num : (0 : ℚ) ≤ 3 / 512) (padMc1RingTailProb_nonneg 10 (by decide) .ON_P Ms)
  have h5 := mul_nonneg (by norm_num : (0 : ℚ) ≤ 509 / 512) (padMc1RingTailProb_nonneg 10 (by decide) .MAX Ms)
  linarith

open Classical in
/-- Exact domination on ALL 8 ring blocks `b = 2..9` (`c_suf = 1`) for a layer-11 hit
`h.index 11 = slot 11 (r.sibling 9) s` (`s ≤ 2`). -/
theorem single_layer_dom_slot11_ring2 (p : Pos) (pid : PathID) {s : ℕ} (hs : s ≤ 2)
    (E : PathID → Prop)
    (hEpre : ∀ a b, (splitPath 12 (by decide) a).1 = (splitPath 12 (by decide) b).1 → (E a ↔ E b))
    (hEhit : ∀ a, E a → (pathOf p a).index 11 = slot 11 ((pathOf p pid).sibling 9) s)
    (G : (Fin 8 → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ Ms, 0 ≤ G Ms)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨2 + j.val, by omega⟩)) ≤
      (pCard E : ℚ) * ∑ Ms, ring2Len3Measure Ms * G Ms := by
  let r := pathOf p pid
  let w := slot 11 (r.sibling 9) s
  let u_11 : ℤ := ((w : ℤ) - (r.index 11 : ℤ)) * (geom.Xinv 11 : ℤ)
  have hEdel : ∀ a, E a → delta (pathOf p a) r 11 = u_11 % (RING_M : ℤ) := fun a hEa =>
    (index_eq_iff_delta_ring (pathOf p a) r (by decide) (prev_lt _ _)).mp (hEhit a hEa)
  have hmw10 : ∀ a, E a → maskPairLe (stepMask p r a 10) (true, false) := fun a hEa => by
    have hnsib : (pathOf p a).sibling 10 ≠ r.sibling 10 := by
      intro hsib
      let h := pathOf p a
      have hsc := slot_code h 1 (r.sibling 9) s (by simpa using hEhit a hEa)
      have hsh := code_pos_modEq_sibling h (l := 10) le_rfl
      have hsr := code_pos_modEq_sibling r (l := 10) le_rfl
      simp only [Nat.sub_self] at hsh hsr
      have hcode11 : 2 * (code 0 11 h).val + (!h.branch 10).toNat ≡
          2 * (code 0 11 r).val + (!r.branch 10).toNat [MOD RING_M] :=
        hsh.symm.trans ((by rw [hsib] : 2 * h.sibling 10 = 2 * r.sibling 10) ▸ hsr)
      let bh : ℕ := (code 0 12 h).val % 2
      have hbh_lt : bh < 2 := Nat.mod_lt _ (by decide)
      have hcode12 : (code 0 12 h).val = 2 * (code 0 11 h).val + bh := by
        have ht := Nat.mod_add_div (code 0 12 h).val 2
        have htr : (code 0 12 h).val / 2 = (code 0 11 h).val := by
          simpa using code_trunc h 0 11 1
        rw [htr] at ht; omega
      let br : ℕ := (code 0 11 r).val % 2
      have hbr_lt : br < 2 := Nat.mod_lt _ (by decide)
      have hcode11r : (code 0 11 r).val = 2 * (code 0 10 r).val + br := by
        have ht := Nat.mod_add_div (code 0 11 r).val 2
        have htr : (code 0 11 r).val / 2 = (code 0 10 r).val := by
          simpa using code_trunc r 0 10 1
        rw [htr] at ht; omega
      have hrsib9 : r.sibling 9 = 2 * (code 0 10 r).val + (!r.branch 9).toNat := by
        have hr9 : r.index 9 = (code 0 10 r).val := by
          have h10 : r.index 10 = 2 * r.index 9 + (r.branch 9).toNat := by
            rw [Route.index, child, if_pos (by decide : 9 < 10)]
          have hcp' : (code 0 11 r).val = r.index 10 := by
            have hlt1 : (code 0 11 r).val < 2203 := (code 0 11 r).isLt.trans (by decide)
            have hlt2 : r.index 10 < 2203 := by
              have := coord_lt r 10; rwa [coord_eq_self_of_ge10 le_rfl] at this
            have hcp0 := code_pos r 0
            simp only [Nat.add_zero, pow_zero, one_mul] at hcp0
            exact hcp0.eq_of_lt_of_lt hlt1 hlt2
          have hb9_lt : (r.branch 9).toNat < 2 := by cases r.branch 9 <;> decide
          omega
        rw [Route.sibling, child, if_pos (by decide : 9 < 10), hr9]
      have hmul2 := hcode11.mul_left 2
      have h1 : (2 * (code 0 12 h).val + 1) + 2 * (!h.branch 10).toNat =
          2 * (2 * (code 0 11 h).val + (!h.branch 10).toNat) + 2 * bh + 1 := by
        rw [hcode12]; ring
      have h2 := hsc.add_right (2 * (!h.branch 10).toNat)
      rw [h1] at h2
      have h3 : 2 * (2 * (code 0 11 h).val + (!h.branch 10).toNat) + 2 * bh + 1 ≡
          2 * (2 * (code 0 11 r).val + (!r.branch 10).toNat) + 2 * bh + 1 [MOD RING_M] :=
        (hmul2.add_right _).add_right 1
      have h4 := h3.symm.trans h2
      rw [hcode11r, hrsib9] at h4
      have hM : RING_M = 2203 := rfl
      have h4' : 8 * (code 0 10 r).val + (4 * br + 2 * (!r.branch 10).toNat + 2 * bh + 1) ≡
          8 * (code 0 10 r).val + (4 * (!r.branch 9).toNat + 2 * s + 2 * (!h.branch 10).toNat) [MOD RING_M] := by
        convert h4 using 1 <;> ring
      have hcan := (Nat.ModEq.refl (8 * (code 0 10 r).val)).add_left_cancel h4'
      have hb9 : (!r.branch 9).toNat ≤ 1 := by cases r.branch 9 <;> decide
      have hb10 : (!r.branch 10).toNat ≤ 1 := by cases r.branch 10 <;> decide
      have hh10 : (!h.branch 10).toNat ≤ 1 := by cases h.branch 10 <;> decide
      have heq := hcan.eq_of_lt_of_lt (by rw [hM]; omega) (by rw [hM]; omega)
      omega
    have hmw : (stepMask p r a 10).2 = false := by
      unfold stepMask; simp [hnsib]
    exact ⟨fun _ => rfl, fun h => by rw [hmw] at h; exact Bool.noConfusion h⟩
  let G11 : (Fin 38 → Bool × Bool) → Bool → ℚ :=
    fun tr b => G (packRingTrace 7 (Fin.cons (true, false) tr) b)
  have hG11 : MonoG 38 G11 :=
    ⟨fun _ _ => hG_nn _, fun _ _ _ _ ht hb =>
      hG_mono _ _ fun j => packRingTrace_mono 7 (traceLe_cons (maskPairLe_refl _) ht) hb j⟩
  have hle_G11 : pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨2 + j.val, by omega⟩)) ≤
      pSum E (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) := by
    unfold pSum
    refine Finset.sum_le_sum fun a ha => ?_
    have hEa : E a := mem_pFinset.mp ha
    have hpack : (fun j : Fin 8 => singleBlockMask p pid a ⟨2 + j.val, by omega⟩) =
        packRingTrace 7 (remTrace p r a 10 39) (termOn p r a) :=
      funext fun j => (packRingTrace_remTrace 7 p pid a 2 (by decide) j).symm
    rw [hpack, remTrace_succ p r a 10 38]
    exact hG_mono _ _ fun j => packRingTrace_mono 7 (traceLe_cons (hmw10 a hEa) (traceLe_refl _)) id j
  -- Partition `E` into the 11 `firstHitEvent`s at `M = 11`, `rem = 38`:
  have hpart : pSum E (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) =
      ∑ j : Fin 11, pSum (firstHitEvent p r 11 u_11 E j) (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) := by
    unfold pSum
    rw [firstHitEvent_union_eq p r 11 u_11 E, Finset.sum_biUnion]
    intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro a h1 h2
    exact firstHitEvent_disjoint p r 11 u_11 E hne a ⟨mem_pFinset.mp h1, mem_pFinset.mp h2⟩
  have hcard_le : ∀ j : Fin 11, (pCard (firstHitEvent p r 11 u_11 E j) : ℚ) ≤ (pCard E : ℚ) := fun j => by
    exact_mod_cast pCard_mono fun a ha => by unfold firstHitEvent at ha; split_ifs at ha with h <;> exact ha.1
  have h0_bd :
      pSum (firstHitEvent p r 11 u_11 E ⟨0, by decide⟩) (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) ≤
        (pCard E : ℚ) * (∑ Ms, padMc1RingTailProb 0 (by decide) .ON_P Ms * G Ms) := by
    have hdom := single_layer_dom_firstHit_branch_j p r (M := 11) (rem := 38) (by decide)
      u_11 E hEpre hEdel ⟨0, by decide⟩ (by decide) G11 hG11
    unfold padZeroChainEval at hdom
    rw [dif_pos (by decide)] at hdom
    rw [sum_padMc1RingTailProb_eq_chainEval 0 (by decide) .ON_P G]
    have hu : uOf (11 + 0) = uOf (1 + 0) := rfl
    rw [hu] at hdom
    exact hdom.trans (mul_le_mul_of_nonneg_right (hcard_le _) (chainEval_nonneg _ _ _ fun _ _ => hG11.1 _ _))
  have h19_bd : ∀ j : Fin 10, 1 ≤ j.val →
      pSum (firstHitEvent p r 11 u_11 E ⟨j.val, by omega⟩) (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) ≤
        (pCard E : ℚ) * ((3 / (2 : ℚ) ^ j.val) *
          ∑ Ms, padMc1RingTailProb j.val (by have := j.isLt; omega) .ON_P Ms * G Ms) := by
    intro j hj1
    have hj10 : j.val < 10 := j.isLt
    have hdom := single_layer_dom_firstHit_branch_j p r (M := 11) (rem := 38) (by decide)
      u_11 E hEpre hEdel ⟨j.val, by omega⟩ hj10 G11 hG11
    unfold padZeroChainEval at hdom
    rw [dif_pos (by omega)] at hdom
    have hcard := pCard_firstHitEvent_le p r (j := ⟨j.val, by omega⟩) hj10 (by omega) u_11 E hEpre
    have hu : uOf (11 + j.val) = uOf (1 + j.val) := by
      apply Fin.ext; simp [uOf, Nat.add_mod]
    rw [hu] at hdom
    rw [sum_padMc1RingTailProb_eq_chainEval j.val (by omega) .ON_P G]
    have hc_nn : 0 ≤ chainEval (38 - j.val) (uOf (1 + j.val)) (.ofR .ON_P)
        (fun tr stF => G11 (padFalseTrace j.val 38 (by omega) tr) (isOn stF)) :=
      chainEval_nonneg _ _ _ fun _ _ => hG11.1 _ _
    exact hdom.trans (by
      calc (pCard (firstHitEvent p r 11 u_11 E ⟨j.val, by omega⟩) : ℚ) * _
          ≤ ((3 / (2 : ℚ) ^ j.val) * (pCard E : ℚ)) * _ := mul_le_mul_of_nonneg_right hcard hc_nn
        _ = (pCard E : ℚ) * ((3 / (2 : ℚ) ^ j.val) * _) := by ring)
  have h10_bd :
      pSum (firstHitEvent p r 11 u_11 E ⟨10, by decide⟩) (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) ≤
        (pCard E : ℚ) *
          ((3 / 512 : ℚ) * (∑ Ms, padMc1RingTailProb 10 (by decide) .ON_P Ms * G Ms) +
           (509 / 512 : ℚ) * (∑ Ms, padMc1RingTailProb 10 (by decide) .MAX Ms * G Ms)) := by
    let E10 := firstHitEvent p r 11 u_11 E ⟨10, by decide⟩
    have hE10_iff : ∀ a, E10 a ↔ E a ∧ noHitBefore p r 11 10 u_11 a := fun a => by
      unfold E10 firstHitEvent; rw [if_neg (by decide)]; rfl
    let G10 : (Fin 28 → Bool × Bool) → Bool → ℚ := fun tr b => G11 (padFalseTrace 10 38 (by decide) tr) b
    have hG10 : MonoG 28 G10 :=
      ⟨fun _ _ => hG11.1 _ _, fun _ _ _ _ ht hb => hG11.2 _ _ _ _ (padFalseTrace_mono 10 38 (by decide) ht) hb⟩
    have hcongr10 : pSum E10 (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) =
        pSum (fun a => E a ∧ noHitBefore p r 11 10 u_11 a)
          (fun a => G10 (remTrace p r a 21 28) (termOn p r a)) := by
      rw [pSum_ext _ hE10_iff]
      refine pSum_congr fun a ha => ?_
      dsimp only [G10]
      rw [remTrace_eq_padFalse p r a 11 10 38 (by decide) fun i hi => by
        have hadv : advance 11 i u_11 (pathOf p a) r = delta (pathOf p a) r (11 + i) := by
          rw [← advance_mod, ← hEdel a ha.1, advance_eq]
        have hno' := ha.2 i hi
        simp only [atTargetPath, hadv, Int.zero_emod] at hno'
        have hm := off_step_miss (pathOf p a) r (11 + i)
          (mt (delta_zero _ _ _).mpr fun h => hno' (Or.inl h))
          (fun h => hno' (Or.inr (Or.inl h))) (fun h => hno' (Or.inr (Or.inr h)))
        simp [stepMask, hm.2.1, hm.2.2]]
    rw [hcongr10]
    have hmix := single_layer_dom_noHit10_mix p r (M := 11) (rem := 28) (by decide) u_11 E hEpre hEdel G10 hG10
    have hcard10 : (pCard (fun a => E a ∧ noHitBefore p r 11 10 u_11 a) : ℚ) ≤ (pCard E : ℚ) := by
      rw [← pCard_ext hE10_iff]; exact hcard_le ⟨10, by decide⟩
    rw [sum_padMc1RingTailProb_eq_chainEval 10 (by decide) .ON_P G,
      sum_padMc1RingTailProb_eq_chainEval 10 (by decide) .MAX G]
    have hu21 : uOf (11 + 10) = uOf (1 + 10) := rfl
    rw [hu21] at hmix
    have hnn : 0 ≤ (3 / 512 : ℚ) * chainEval 28 (uOf (1 + 10)) (.ofR .ON_P) (fun tr stF => G10 tr (isOn stF)) +
        (509 / 512 : ℚ) * chainEval 28 (uOf (1 + 10)) (.ofR .MAX) (fun tr stF => G10 tr (isOn stF)) :=
      add_nonneg (mul_nonneg (by norm_num) (chainEval_nonneg _ _ _ fun _ _ => hG10.1 _ _))
        (mul_nonneg (by norm_num) (chainEval_nonneg _ _ _ fun _ _ => hG10.1 _ _))
    exact hmix.trans (mul_le_mul_of_nonneg_right hcard10 hnn)
  -- Sum over `j : Fin 11`: split `{0}`, `{1..9}`, `{10}`!
  have hsum_11 :
      (∑ j : Fin 11, pSum (firstHitEvent p r 11 u_11 E j) (fun a => G11 (remTrace p r a 11 38) (termOn p r a))) =
      pSum (firstHitEvent p r 11 u_11 E ⟨0, by decide⟩) (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) +
      (∑ j : Fin 10, if 1 ≤ j.val then
        pSum (firstHitEvent p r 11 u_11 E ⟨j.val, by omega⟩) (fun a => G11 (remTrace p r a 11 38) (termOn p r a))
       else 0) +
      pSum (firstHitEvent p r 11 u_11 E ⟨10, by decide⟩) (fun a => G11 (remTrace p r a 11 38) (termOn p r a)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.val_zero, Nat.not_le_of_lt (Nat.zero_lt_one), ↓reduceIte, zero_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Fin.val_succ, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]; rfl
  have h19_sum :
      (∑ j : Fin 10, if 1 ≤ j.val then
        pSum (firstHitEvent p r 11 u_11 E ⟨j.val, by omega⟩) (fun a => G11 (remTrace p r a 11 38) (termOn p r a))
       else 0) ≤
      (pCard E : ℚ) * ∑ j : Fin 10, if 1 ≤ j.val then
        (3 / (2 : ℚ) ^ j.val) * ∑ Ms, padMc1RingTailProb j.val (by have := j.isLt; omega) .ON_P Ms * G Ms
      else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1
    · exact h19_bd j h1
    · simp
  have hrhs_expand :
      (∑ Ms, ring2Len3Measure Ms * G Ms) =
      (∑ Ms, firstHitUnifMeasure 0 7 Ms * G Ms) +
      (∑ Ms, padMc1RingTailProb 0 (by decide) .ON_P Ms * G Ms) +
      (∑ j : Fin 10, if 1 ≤ j.val then
        (3 / (2 : ℚ) ^ j.val) * ∑ Ms, padMc1RingTailProb j.val (by have := j.isLt; omega) .ON_P Ms * G Ms
       else 0) +
      (3 / 512 : ℚ) * (∑ Ms, padMc1RingTailProb 10 (by decide) .ON_P Ms * G Ms) +
      (509 / 512 : ℚ) * (∑ Ms, padMc1RingTailProb 10 (by decide) .MAX Ms * G Ms) := by
    unfold ring2Len3Measure
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1; congr 1; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_assoc, ← Finset.mul_sum]
  have hfh_nn : 0 ≤ ∑ Ms, firstHitUnifMeasure 0 7 Ms * G Ms :=
    Finset.sum_nonneg fun Ms _ => mul_nonneg (firstHitUnifMeasure_nonneg 0 7 Ms) (hG_nn Ms)
  refine hle_G11.trans ?_
  rw [hpart, hsum_11, hrhs_expand]
  nlinarith [Nat.cast_nonneg (α := ℚ) (pCard E)]

/-! #### 4b. Exact Free-Donor Marginals `seamRing2Prob`, `seamRing3Prob` & Unified `avgPaths_occurs_ring_gen_le` -/

/-- Exact single-donor marginal of `seamFullProb` on all 8 ring blocks `b = 2..9`. -/
def seamRing2Prob (Ms : Fin 8 → Fin 32 × Fin 32) : ℚ :=
  ∑ c : Fin 12, divWeight c * seamTailProb c Ms

/-- Exact single-donor marginal of `seamFullProb` on the 7 ring blocks `b = 3..9`. -/
def seamRing3Prob (Ms : Fin 7 → Fin 32 × Fin 32) : ℚ :=
  ∑ m2 : Fin 32 × Fin 32, seamRing2Prob (Fin.cons m2 Ms)

theorem seamRing2Prob_nonneg (Ms : Fin 8 → Fin 32 × Fin 32) : 0 ≤ seamRing2Prob Ms :=
  Finset.sum_nonneg fun c _ => mul_nonneg (divWeight_nonneg c) (seamTailProb_nonneg c Ms)

theorem seamRing3Prob_nonneg (Ms : Fin 7 → Fin 32 × Fin 32) : 0 ≤ seamRing3Prob Ms :=
  Finset.sum_nonneg fun m2 _ => seamRing2Prob_nonneg (Fin.cons m2 Ms)

theorem seamFullProb_ring2_eq (G : (Fin 8 → Fin 32 × Fin 32) → ℚ) :
    (∑ T : FullTrace, seamFullProb T * G (fun j : Fin 8 => T ⟨2 + j.val, by omega⟩)) =
      ∑ Ms : Fin 8 → Fin 32 × Fin 32, seamRing2Prob Ms * G Ms := by
  have h := sum_seamFullProb (fun T => G (fun j : Fin 8 => T ⟨2 + j.val, by omega⟩))
  rw [h]
  unfold seamRing2Prob
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Ms _ => Finset.sum_congr rfl fun c _ => ?_
  have harg : (fun j : Fin 8 => cons2Trace (b0Mask c) (b1Mask c) Ms ⟨2 + j.val, by omega⟩) = Ms := by
    funext j; simp [cons2Trace, show 2 + j.val ≠ 1 by omega]
  rw [harg]

theorem seamFullProb_ring3_eq (G : (Fin 7 → Fin 32 × Fin 32) → ℚ) :
    (∑ T : FullTrace, seamFullProb T * G (fun j : Fin 7 => T ⟨3 + j.val, by omega⟩)) =
      ∑ Ms : Fin 7 → Fin 32 × Fin 32, seamRing3Prob Ms * G Ms := by
  have h2 := seamFullProb_ring2_eq (fun M8 => G (fun j : Fin 7 => M8 ⟨1 + j.val, by omega⟩))
  have hL : (∑ T : FullTrace, seamFullProb T * G (fun j : Fin 7 => T ⟨3 + j.val, by omega⟩)) =
      ∑ T : FullTrace, seamFullProb T * G (fun j : Fin 7 => T ⟨2 + (1 + j.val), by omega⟩) :=
    Finset.sum_congr rfl fun T _ => by congr 2; funext j; congr 1; apply Fin.ext; dsimp only; omega
  rw [hL, h2]
  let e8 := Fin.consEquiv (fun _ : Fin 8 => Fin 32 × Fin 32)
  rw [← e8.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Ms _ => ?_
  unfold seamRing3Prob; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m2 _ => ?_
  have htail : (fun j : Fin 7 => e8 (m2, Ms) ⟨1 + j.val, by omega⟩) = Ms := by
    funext j
    have hidx : (⟨1 + j.val, by omega⟩ : Fin 8) = Fin.succ j := Fin.ext (by simp; omega)
    rw [hidx]; exact Fin.cons_succ (α := fun _ => Fin 32 × Fin 32) m2 Ms j
  rw [htail]; rfl

theorem seamRing2Prob_le_onP (G : (Fin 8 → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ Ms, 0 ≤ G Ms)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    (∑ Ms, seamRing2Prob Ms * G Ms) ≤ ∑ Ms, ringTailProb 7 .ON_P Ms * G Ms := by
  rw [← seamFullProb_ring2_eq G]
  exact seamFullProb_suffix_le_onP (b_post := 2) (by decide) (by decide) G hG_nn hG_mono

theorem seamRing3Prob_le_onP (G : (Fin 7 → Fin 32 × Fin 32) → ℚ)
    (hG_nn : ∀ Ms, 0 ≤ G Ms)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    (∑ Ms, seamRing3Prob Ms * G Ms) ≤ ∑ Ms, ringTailProb 6 .ON_P Ms * G Ms := by
  rw [← seamFullProb_ring3_eq G]
  exact seamFullProb_suffix_le_onP (b_post := 3) (by decide) (by decide) G hG_nn hG_mono

/-- Generic `pid`-independent multi-block expectation with `m` paying donors (`ν_pay`) and
`q - m` free donors (`ν_free`) on `k + 1` consecutive ring blocks. -/
def ringMultiValGen {k : ℕ} (q m : ℕ)
    (ν_free ν_pay : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ) : ℚ :=
  ∑ Ms : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
    (∏ i : Fin q, if i.val < m then ν_pay (Ms i) else ν_free (Ms i)) *
      (∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j))

theorem ringMultiValGen_nonneg {k : ℕ} (q m : ℕ)
    {ν_free ν_pay : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ}
    (hf : ∀ x, 0 ≤ ν_free x) (hp : ∀ x, 0 ≤ ν_pay x) :
    0 ≤ ringMultiValGen q m ν_free ν_pay :=
  Finset.sum_nonneg fun Ms _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => by split_ifs <;> [exact hp _; exact hf _])
    (Finset.prod_nonneg fun j _ => blockCovExact_nonneg _)

/-- Monotonicity of `ringMultiValGen` in the number of paying donors `m` whenever `ν_pay`
stochastically dominates `ν_free` on monotone non-negative functions! -/
theorem ringMultiValGen_mono_m {k : ℕ} (q : ℕ) {m1 m2 : ℕ} (hm : m1 ≤ m2)
    {ν_free ν_pay : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ}
    (hf : ∀ x, 0 ≤ ν_free x) (hp : ∀ x, 0 ≤ ν_pay x)
    (hdom : ∀ (G : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ x, 0 ≤ G x) → (∀ x y, (∀ j, mask2Le (x j) (y j)) → G x ≤ G y) →
      (∑ x, ν_free x * G x) ≤ ∑ x, ν_pay x * G x) :
    ringMultiValGen q m1 ν_free ν_pay ≤ ringMultiValGen q m2 ν_free ν_pay := by
  let SufT := Fin (k + 1) → Fin 32 × Fin 32
  let sufLe (x y : SufT) : Prop := ∀ j, mask2Le (x j) (y j)
  refine hybrid_hetero_dom_pub sufLe (fun _ _ => mask2Le_refl _)
    (fun i x => if i.val < m1 then ν_pay x else ν_free x)
    (fun i x => if i.val < m2 then ν_pay x else ν_free x)
    (fun i x => by split_ifs <;> [exact hp _; exact hf _])
    (fun i x => by split_ifs <;> [exact hp _; exact hf _])
    (fun i G hG_nn hG_mono => by
      by_cases h1 : i.val < m1
      · simp only [h1, show i.val < m2 by omega, ↓reduceIte]; exact le_rfl
      · by_cases h2 : i.val < m2
        · simp only [h1, h2, ↓reduceIte]; exact hdom G hG_nn hG_mono
        · simp only [h1, h2, ↓reduceIte]; exact le_rfl)
    (fun Ms => ∏ j : Fin (k + 1), blockCovExact (fun d => Ms d j))
    (fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _)
    (fun _ _ hM => Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _)
      fun j _ => blockCovExact_mono fun d => hM d j)

open Classical in
/-- **Unified Suffix-Block Decoupling (`avgPaths_occurs_ring_gen_le`)** for ANY `2 ≤ b_post ≤ 9`,
arbitrary free-donor measure `ν_free`, arbitrary paying-donor measure `ν_pay`, and arbitrary `c_suf ≥ 0`! -/
theorem avgPaths_occurs_ring_gen_le {q t v k b_post : ℕ} {xs : Row} {c : Cert}
    (p : Pos) (pid : PathID)
    (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9)
    (ht : t + k ≤ 39) (hk10 : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (hc : c ∈ trees k 0 xs)
    (c_suf : ℚ) (hc_nn : 0 ≤ c_suf)
    (ν_free ν_pay : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ)
    (hfree_nn : ∀ Ms, 0 ≤ ν_free Ms) (hpay_nn : ∀ Ms, 0 ≤ ν_pay Ms)
    (hfree_dom : ∀ (Gs : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ Ms, 0 ≤ Gs Ms) → (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → Gs M1 ≤ Gs M2) →
      (∑ T : FullTrace, seamFullProb T * Gs (fun j => T ⟨b_post + j.val, by omega⟩)) ≤
        ∑ Ms, ν_free Ms * Gs Ms)
    (hpay_dom : ∀ u (hu : u ∈ c), ∀ (E : PathID → Prop),
      (∀ a b, (splitPath (10 + t + u.1 + 1) (by
        have hbd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu; omega) a).1 =
        (splitPath (10 + t + u.1 + 1) (by
          have hbd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu; omega) b).1 → (E a ↔ E b)) →
      (∀ a, E a → (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2) →
      ∀ (Gs : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ),
        (∀ Ms, 0 ≤ Gs Ms) → (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → Gs M1 ≤ Gs M2) →
        pSum E (fun a => Gs (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) ≤
          (pCard E : ℚ) * c_suf * ∑ Ms, ν_pay Ms * Gs Ms)
    (M_suf : ℚ) (hMsuf_ge : ringMultiValGen q c.length ν_free ν_pay ≤ M_suf) :
    avgPaths q (fun ps =>
        if occurs (pathSet p ps) (10 + t) v c
        then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
          blockPayoffDirect p pid ps b
        else 0) ≤
      (q.descFactorial c.length : ℚ) * (marginal t * c_suf) ^ c.length * M_suf := by
  let m := c.length
  let kTail := 9 - b_post
  let SufT := Fin (kTail + 1) → Fin 32 × Fin 32
  let sufLe (x y : SufT) : Prop := ∀ j : Fin (kTail + 1), mask2Le (x j) (y j)
  have hsufLe_refl : ∀ x : SufT, sufLe x x := fun _ _ => mask2Le_refl _
  let sufOf (T : FullTrace) : SufT := fun j => T ⟨b_post + j.val, by omega⟩
  let Fsuf (Ys : Fin q → SufT) : ℚ := ∏ j : Fin (kTail + 1), blockCovExact (fun d => Ys d j)
  have hFsuf_nn : ∀ Ys, 0 ≤ Fsuf Ys := fun _ => Finset.prod_nonneg fun _ _ => blockCovExact_nonneg _
  have hFsuf_mono : ∀ Y1 Y2, (∀ d, sufLe (Y1 d) (Y2 d)) → Fsuf Y1 ≤ Fsuf Y2 := fun _ _ hY =>
    Finset.prod_le_prod (fun _ _ => blockCovExact_nonneg _) fun j _ => blockCovExact_mono fun d => hY d j
  have hprod_eq : ∀ ps : Fin q → PathID,
      (∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
        blockPayoffDirect p pid ps b) = Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) := by
    intro ps
    dsimp only [Fsuf, sufOf]
    refine Finset.prod_bij (fun b hb => ⟨b.val - b_post, by have := (Finset.mem_filter.mp hb).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Fin.ext (by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun j _ => ⟨⟨b_post + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show b_post ≤ b_post + j.val by omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun b hb => by
        have hb' := (Finset.mem_filter.mp hb).2
        rw [blockPayoffDirect_eq_blockCovExact]; congr 1; funext d; congr 1; apply Fin.ext; dsimp only; omega)
  simp_rw [hprod_eq]
  let P_emb (f : Fin m ↪ Fin q) (i : Fin q) (a : PathID) : Prop :=
    if h : ∃ j : Fin m, f j = i then pays (10 + t) v (pathOf p a) (c.get (Classical.choose h)) else True
  have hpt : ∀ ps : Fin q → PathID,
      (if occurs (pathSet p ps) (10 + t) v c then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) ≤
      ∑ f : Fin m ↪ Fin q,
        if (∀ i : Fin q, P_emb f i (ps i)) then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0 := by
    intro ps; by_cases hocc : occurs (pathSet p ps) (10 + t) v c
    · rw [if_pos hocc]
      have hex : ∀ j : Fin m, ∃ d : Fin q, pays (10 + t) v (pathOf p (ps d)) (c.get j) := fun j => by
        obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hocc (c.get j) (List.get_mem c j); exact ⟨d, hd⟩
      let fFun : Fin m → Fin q := fun j => Classical.choose (hex j)
      have hf_inj : Function.Injective fFun := by
        intro j1 j2 heq
        have hnodup := (label_bounds_gen k 0 xs.length xs (by simp) c hc).1
        have h1 := Classical.choose_spec (hex j1)
        have h2 : pays (10 + t) v (pathOf p (ps (fFun j1))) (c.get j2) := heq ▸ Classical.choose_spec (hex j2)
        exact (List.Nodup.get_inj_iff hnodup).mp
          (pays_unique_gen hk10 hm hc (pathOf p (ps (fFun j1))) (by omega) (List.get_mem c j1) (List.get_mem c j2) h1 h2)
      let f0 : Fin m ↪ Fin q := ⟨fFun, hf_inj⟩
      have hf0_sat : ∀ i : Fin q, P_emb f0 i (ps i) := fun i => by
        dsimp only [P_emb]; split_ifs with h
        let j : Fin m := Classical.choose h
        have hj : f0 j = i := Classical.choose_spec h
        have hspec : pays (10 + t) v (pathOf p (ps (f0 j))) (c.get j) := Classical.choose_spec (hex j)
        rwa [hj] at hspec
      calc Fsuf (fun d => sufOf (singleFullTrace p pid (ps d)))
          = if (∀ i : Fin q, P_emb f0 i (ps i)) then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0 :=
            (if_pos hf0_sat).symm
        _ ≤ _ := Finset.single_le_sum (f := fun g : Fin m ↪ Fin q =>
            if (∀ i : Fin q, P_emb g i (ps i)) then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0)
            (fun _ _ => by split_ifs <;> [exact hFsuf_nn _; exact le_rfl]) (Finset.mem_univ f0)
    · rw [if_neg hocc]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hFsuf_nn _; exact le_rfl]
  have hper_f : ∀ f : Fin m ↪ Fin q,
      avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
        then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) ≤
      (marginal t * c_suf) ^ m * M_suf := by
    intro f
    let ν₁ : Fin q → SufT → ℚ := fun i y =>
      (pCard (fun a => P_emb f i a ∧ sufOf (singleFullTrace p pid a) = y) : ℚ) / (2 ^ 50 : ℚ)
    let ν₂ : Fin q → SufT → ℚ := fun i y =>
      if (∃ j : Fin m, f j = i) then (marginal t * c_suf) * ν_pay y else ν_free y
    have hL_eq : avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) =
        ∑ Ys : Fin q → SufT, (∏ i : Fin q, ν₁ i (Ys i)) * Fsuf Ys := by
      have hfull : avgPaths q (fun ps => if (∀ i : Fin q, P_emb f i (ps i))
            then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) =
          ∑ Ts : Fin q → FullTrace,
            (∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
              Fsuf (fun d => sufOf (Ts d)) := by
        have h := avgPaths_event_eq_sum_fullTrace_loc p pid (P_emb f) (fun Ts => Fsuf (fun d => sufOf (Ts d)))
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      rw [hfull, ← Finset.sum_fiberwise_of_maps_to (g := fun Ts : Fin q → FullTrace => fun d => sufOf (Ts d))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun Ys _ => ?_
      have hpull :
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => sufOf (Ts d)) = Ys),
            (∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
              Fsuf (fun d => sufOf (Ts d))) =
          (∑ Ts ∈ Finset.univ.filter (fun Ts : Fin q → FullTrace => (fun d => sufOf (Ts d)) = Ys),
            ∏ i : Fin q, (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = Ts i) : ℚ) / (2 ^ 50 : ℚ)) *
            Fsuf Ys := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Ts hTs => by rw [(Finset.mem_filter.mp hTs).2]
      rw [hpull]; congr 1
      have hν1_eq : ∀ i : Fin q, ν₁ i (Ys i) =
          ∑ T ∈ Finset.univ.filter (fun T : FullTrace => sufOf T = Ys i),
            (pCard (fun a => P_emb f i a ∧ singleFullTrace p pid a = T) : ℚ) / (2 ^ 50 : ℚ) := by
        intro i; dsimp only [ν₁]; rw [← Finset.sum_div, ← Nat.cast_sum]
        exact congrArg (fun x : ℕ => (x : ℚ) / (2 ^ 50 : ℚ))
          (pCard_fiber_eq_sum p pid sufOf (P_emb f i) (Ys i))
      rw [Finset.sum_filter]; simp_rw [hν1_eq, Finset.sum_filter]; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun Ts _ => ?_
      by_cases h : (fun d => sufOf (Ts d)) = Ys
      · rw [if_pos h]; exact Finset.prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
      · rw [if_neg h]
        have hex : ∃ i : Fin q, sufOf (Ts i) ≠ Ys i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
    rw [hL_eq]
    have hdom : (∑ Ys : Fin q → SufT, (∏ i : Fin q, ν₁ i (Ys i)) * Fsuf Ys) ≤
        ∑ Ys : Fin q → SufT, (∏ i : Fin q, ν₂ i (Ys i)) * Fsuf Ys := by
      refine hybrid_hetero_dom_pub sufLe hsufLe_refl ν₁ ν₂
        (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
        (fun i y => by dsimp only [ν₂]; split_ifs <;> [exact mul_nonneg (mul_nonneg (marginal_nn t) hc_nn) (hpay_nn _); exact hfree_nn _])
        (fun i G hG_nn hG_mono => ?_) Fsuf hFsuf_nn hFsuf_mono
      have hL1 : (∑ y : SufT, ν₁ i y * G y) =
          avgPaths1 (fun a => if P_emb f i a then G (sufOf (singleFullTrace p pid a)) else 0) := by
        unfold avgPaths1
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : PathID => sufOf (singleFullTrace p pid a))
          (fun _ _ => Finset.mem_univ _), Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [ν₁]; rw [div_mul_eq_mul_div]; refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
        have heq_f : pFinset (fun a => P_emb f i a ∧ sufOf (singleFullTrace p pid a) = y) =
            (Finset.univ.filter fun a : PathID => sufOf (singleFullTrace p pid a) = y).filter (P_emb f i) := by
          ext a; simp [mem_pFinset, and_comm]
        rw [pCard_def, heq_f, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hya := (Finset.mem_filter.mp ha).2
        by_cases hP : P_emb f i a
        · rw [if_pos hP, if_pos hP, Nat.cast_one, one_mul, hya]
        · rw [if_neg hP, if_neg hP]
      rw [hL1]; dsimp only [P_emb, ν₂]
      split_ifs with h
      · let j := Classical.choose h
        let u := c.get j
        have hu_mem : u ∈ c := List.get_mem c j
        have hu_bd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2 u hu_mem
        let E : PathID → Prop := fun a => (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2
        have hdom1 := hpay_dom u hu_mem E
          (fun a1 a2 hab => by
            have := pathOf_index_depends_prefix p (10 + t + u.1 + 1) (by omega) hab (Nat.lt_succ_self _)
            simp only [E, this])
          (fun _ hE => hE) G hG_nn hG_mono
        have hcardE : (pCard E : ℚ) / (2 ^ 50 : ℚ) ≤ marginal t := by
          have h1 := avgPaths1_index_le p (t + u.1) (slot (10 + t + u.1) v u.2) (by omega)
          have h1' : avgPaths1 (fun a => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2 then (1 : ℚ) else 0) ≤
              marginal (t + u.1) := by simpa only [Nat.add_assoc] using h1
          have hm : marginal (t + u.1) ≤ marginal t := marginal_step_rat (by omega) (by omega)
          have heq : (pCard E : ℚ) / (2 ^ 50 : ℚ) =
              avgPaths1 (fun a => if (pathOf p a).index (10 + t + u.1) = slot (10 + t + u.1) v u.2 then 1 else 0) := by
            unfold avgPaths1; refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
            rw [pCard_def, Finset.card_eq_sum_ones, Nat.cast_sum, pFinset, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => by by_cases hE : E a <;> simp [E, hE]
          rw [heq]; exact h1'.trans hm
        have hif_eq : avgPaths1 (fun a => if pays (10 + t) v (pathOf p a) u
            then G (sufOf (singleFullTrace p pid a)) else 0) =
            pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) / (2 ^ 50 : ℚ) := by
          unfold avgPaths1 pSum; refine congrArg (fun x => x / (2 ^ 50 : ℚ)) ?_
          rw [pFinset, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by by_cases hE : E a <;> simp [pays, E, hE, sufOf, singleFullTrace]
        rw [hif_eq]
        have hS_nn : 0 ≤ ∑ Ms : SufT, ν_pay Ms * G Ms :=
          Finset.sum_nonneg fun Ms _ => mul_nonneg (hpay_nn _) (hG_nn Ms)
        calc pSum E (fun a => G (fun j => singleBlockMask p pid a ⟨b_post + j.val, by omega⟩)) / (2 ^ 50 : ℚ)
            ≤ ((pCard E : ℚ) * c_suf * ∑ Ms : SufT, ν_pay Ms * G Ms) / (2 ^ 50 : ℚ) :=
              div_le_div_of_nonneg_right hdom1 (by positivity)
          _ = ((pCard E : ℚ) / (2 ^ 50 : ℚ)) * (c_suf * ∑ Ms : SufT, ν_pay Ms * G Ms) := by ring
          _ ≤ marginal t * (c_suf * ∑ Ms : SufT, ν_pay Ms * G Ms) :=
              mul_le_mul_of_nonneg_right hcardE (mul_nonneg hc_nn hS_nn)
          _ = ∑ Ms : SufT, (marginal t * c_suf * ν_pay Ms) * G Ms := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · rw [avgPaths1_eq_sum_realFullProb_loc p pid (fun T => G (sufOf T))]
        have h1 := single_fullTrace_dom p pid (fun T => G (sufOf T)) (fun _ => hG_nn _)
          (fun T1 T2 hT => hG_mono _ _ fun j => hT _)
        exact h1.trans (hfree_dom G hG_nn hG_mono)
    refine hdom.trans ?_
    have hcard_range : (Finset.univ.filter fun i : Fin q => ∃ j : Fin m, f j = i).card = m := by
      trans (Finset.univ : Finset (Fin m)).card
      · refine Finset.card_bij (fun i hi => Classical.choose (Finset.mem_filter.mp hi).2)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb he => by
            rw [← Classical.choose_spec (Finset.mem_filter.mp ha).2,
              ← Classical.choose_spec (Finset.mem_filter.mp hb).2, he])
          (fun j _ => ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩,
            f.injective (Classical.choose_spec (show ∃ j', f j' = f j from ⟨j, rfl⟩))⟩)
      · rw [Finset.card_univ, Fintype.card_fin]
    have hfac_prod : ∀ Ys : Fin q → SufT,
        (∏ i : Fin q, ν₂ i (Ys i)) =
        (marginal t * c_suf) ^ m *
          ∏ i : Fin q, if (∃ j : Fin m, f j = i) then ν_pay (Ys i) else ν_free (Ys i) := by
      intro Ys
      have hfac : ∀ i : Fin q, ν₂ i (Ys i) =
          (if (∃ j : Fin m, f j = i) then marginal t * c_suf else 1) *
            (if (∃ j : Fin m, f j = i) then ν_pay (Ys i) else ν_free (Ys i)) := fun i => by
        dsimp only [ν₂]; split_ifs <;> simp
      simp_rw [hfac, Finset.prod_mul_distrib]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_range]
    simp_rw [hfac_prod, mul_assoc, ← Finset.mul_sum]
    have hm_le_q : m ≤ q := by have := Fintype.card_le_of_injective f f.injective; simpa using this
    let ePerm : Fin q ≃ Fin q :=
      (Equiv.ofBijective (fun i : Fin q =>
        if h : i.val < m then f ⟨i.val, h⟩
        else (remEquiv f ⟨i.val - m, by omega⟩).val)
        (Finite.injective_iff_bijective.mp fun a b hab => by
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by simpa using congrArg Fin.val (f.injective hab))
          · exact ((remEquiv f ⟨b.val - m, by omega⟩).2 ⟨⟨a.val, ha⟩, hab⟩).elim
          · exact ((remEquiv f ⟨a.val - m, by omega⟩).2 ⟨⟨b.val, hb⟩, hab.symm⟩).elim
          · have heq := (remEquiv f).injective (Subtype.ext hab)
            have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)))
    have hperm_hit : ∀ i : Fin q, (∃ j : Fin m, f j = ePerm i) ↔ i.val < m := fun i => by
      change (∃ j : Fin m, f j = if h : i.val < m then f ⟨i.val, h⟩ else (remEquiv f ⟨i.val - m, by omega⟩).val) ↔ i.val < m
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => ⟨⟨i.val, hi⟩, rfl⟩⟩
      · exact ⟨fun ⟨j, hj⟩ => ((remEquiv f ⟨i.val - m, by omega⟩).2 ⟨j, hj⟩).elim, fun h => (hi h).elim⟩
    have hperm_suf :
        (∑ Ys : Fin q → SufT,
          (∏ i : Fin q, if (∃ j : Fin m, f j = i) then ν_pay (Ys i) else ν_free (Ys i)) * Fsuf Ys) =
        ringMultiValGen q m ν_free ν_pay := by
      let eArr : (Fin q → SufT) ≃ (Fin q → SufT) := Equiv.arrowCongr ePerm (Equiv.refl SufT)
      rw [← eArr.sum_comp]
      unfold ringMultiValGen
      refine Finset.sum_congr rfl fun Ys _ => ?_
      congr 1
      · rw [← ePerm.prod_comp]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hY : eArr Ys (ePerm i) = Ys i := by simp [eArr]
        rw [hY]; simp only [hperm_hit i]
      · dsimp only [Fsuf]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact blockCovExact_perm ePerm.symm (fun d => Ys d j)
    rw [hperm_suf]
    exact mul_le_mul_of_nonneg_left hMsuf_ge (pow_nonneg (mul_nonneg (marginal_nn t) hc_nn) m)
  calc avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin m ↪ Fin q,
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) := avgPaths_mono q hpt
    _ = ∑ f : Fin m ↪ Fin q, avgPaths q (fun ps =>
          if (∀ i : Fin q, P_emb f i (ps i))
          then Fsuf (fun d => sufOf (singleFullTrace p pid (ps d))) else 0) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _f : Fin m ↪ Fin q, (marginal t * c_suf) ^ m * M_suf :=
        Finset.sum_le_sum fun f _ => hper_f f
    _ = (q.descFactorial m : ℚ) * (marginal t * c_suf) ^ m * M_suf := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! #### 4c. Certificate Depth Bound, Bucketed Prices & `avgPaths_hasPrefixComb_weighted_le` -/

private theorem scan_nil_of_not_true : ∀ (i : ℕ) (ys : Row), true ∉ ys →
    ∀ s ∈ scan i false ys, s.hits = [] ∧ true ∉ s.next
  | _, [], _, s, hs => by simp [scan] at hs; subst hs; simp
  | i, y :: ys, hys, s, hs => by
      cases y
      · have hfirst : first ys = false := by
          cases ys with
          | nil => rfl
          | cons z zs =>
            cases z
            · rfl
            · exact (hys (List.mem_cons_of_mem _ List.mem_cons_self)).elim
        rw [scan, hfirst, Bool.false_or, opts] at hs
        simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_map] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        obtain ⟨hh, hn⟩ := scan_nil_of_not_true (i + 1) ys (fun h => hys (List.mem_cons_of_mem _ h)) t ht
        exact ⟨by simp [extend, mark, hh], by simp [extend, hn]⟩
      · exact (hys List.mem_cons_self).elim

private theorem trees_eq_nil_of_not_true : ∀ (k d : ℕ) (xs : Row) (c : Cert),
    c ∈ trees k d xs → true ∉ xs → c = []
  | 0, _, xs, c, hc, hx => by simp [trees, hx] at hc; exact hc
  | k + 1, d, xs, c, hc, hx => by
      rw [trees, List.mem_flatMap] at hc
      obtain ⟨s, hs, hc'⟩ := hc
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hc'
      have hfirst : first xs = false := by
        cases xs with
        | nil => rfl
        | cons z zs => cases z; rfl; exact (hx List.mem_cons_self).elim
      rw [row, hfirst, opts] at hs
      simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_map] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨hh, hn⟩ := scan_nil_of_not_true 0 xs hx t ht
      have htail0 := trees_eq_nil_of_not_true k (d + 1) (start 0 false t).next tail htail (by simpa [start] using hn)
      simp [attach, start, mark, hh, htail0]

/-- Exact depth-vs-length inequality for every recovery certificate in `trees k d xs`:
if `0 < active xs`, every label `u ∈ c` satisfies `u.1 + active xs ≤ d + c.length - 1`. -/
theorem trees_label_depth_le_length : ∀ (k d : ℕ) (xs : Row) (c : Cert),
    c ∈ trees k d xs → 0 < active xs → ∀ u ∈ c, u.1 + active xs ≤ d + c.length - 1
  | 0, _, xs, c, hc, hact => by
      have hmem : true ∈ xs := by
        by_contra h; have := (active_empty xs).mpr h; omega
      simp [trees, hmem] at hc
  | k + 1, d, xs, c, hc, hact => by
      rw [trees, List.mem_flatMap] at hc
      obtain ⟨s, hs, hc'⟩ := hc
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hc'
      have hdem := row_demand xs s hs hact
      intro u hu
      rw [attach, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨j, _, rfl⟩ | hut
      · have hlen := trees_length_ge_active (k + 1) d xs (attach d s tail)
          (by rw [trees, List.mem_flatMap]; exact ⟨s, hs, List.mem_map.mpr ⟨tail, htail, rfl⟩⟩) hact
        dsimp only; omega
      · by_cases ha : 0 < active s.next
        · have ih := trees_label_depth_le_length k (d + 1) s.next tail htail ha u hut
          simp only [attach, List.length_append, List.length_map]
          omega
        · have hnot : true ∉ s.next := (active_empty s.next).mp (by omega)
          have hnil := trees_eq_nil_of_not_true k (d + 1) s.next tail htail hnot
          subst hnil; simp at hut

private theorem row_true_eq_loc :
    row [true] = [⟨[], [true, true]⟩, ⟨[1], [true, false]⟩, ⟨[0], [false, true]⟩, ⟨[0, 1], [false, false]⟩] := rfl

private theorem row_tt_eq_loc :
    row [true, true] =
      [⟨[], [true, true, true, true]⟩, ⟨[2], [true, true, true, false]⟩,
       ⟨[1], [true, false, false, true]⟩, ⟨[1, 2], [true, false, false, false]⟩,
       ⟨[0], [false, true, true, true]⟩, ⟨[0, 2], [false, true, true, false]⟩,
       ⟨[0, 1], [false, false, false, true]⟩, ⟨[0, 1, 2], [false, false, false, false]⟩] := rfl

private theorem row_tf_eq_loc :
    row [true, false] =
      [⟨[], [true, true, false, false]⟩, ⟨[1], [true, false, false, false]⟩,
       ⟨[0], [false, true, false, false]⟩, ⟨[0, 1], [false, false, false, false]⟩] := rfl

private theorem row_ft_eq_loc :
    row [false, true] =
      [⟨[], [false, false, true, true]⟩, ⟨[2], [false, false, true, false]⟩,
       ⟨[1], [false, false, false, true]⟩, ⟨[1, 2], [false, false, false, false]⟩] := rfl

private theorem row_tt_mem_check (s : Step) (hs : s ∈ row [true, true]) :
    0 < active s.next ∨ s = ⟨[0, 1, 2], [false, false, false, false]⟩ := by
  rw [row_tt_eq_loc] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [active]

private theorem row_tf_mem_check (s : Step) (hs : s ∈ row [true, false]) :
    0 < active s.next ∨ s = ⟨[0, 1], [false, false, false, false]⟩ := by
  rw [row_tf_eq_loc] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp [active]

private theorem row_ft_mem_check (s : Step) (hs : s ∈ row [false, true]) :
    0 < active s.next ∨ s = ⟨[1, 2], [false, false, false, false]⟩ := by
  rw [row_ft_eq_loc] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp [active]

private theorem mem_row_tt_012 : (⟨[0, 1, 2], [false, false, false, false]⟩ : Step) ∈ row [true, true] := by
  rw [row_tt_eq_loc]; simp

private theorem mem_row_tf_01 : (⟨[0, 1], [false, false, false, false]⟩ : Step) ∈ row [true, false] := by
  rw [row_tf_eq_loc]; simp

private theorem mem_row_ft_12 : (⟨[1, 2], [false, false, false, false]⟩ : Step) ∈ row [false, true] := by
  rw [row_ft_eq_loc]; simp

private theorem len3_certs_single {k : ℕ} (c : Cert) (hc : c ∈ trees k 0 [true]) (hlen : c.length = 3) :
    c = [(0, 0), (1, 1), (1, 2)] ∨ c = [(0, 1), (1, 0), (1, 1)] ∨ c = [(1, 0), (1, 1), (1, 2)] := by
  cases k with
  | zero => simp [trees] at hc
  | succ k1 =>
    rw [trees, List.mem_flatMap] at hc
    obtain ⟨s0, hs0, hc0⟩ := hc
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp hc0
    rw [row_true_eq_loc] at hs0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl | rfl | rfl
    · cases k1 with
      | zero => simp [trees] at ht0
      | succ k2 =>
        rw [trees, List.mem_flatMap] at ht0
        obtain ⟨s1, hs1, hc1⟩ := ht0
        obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp hc1
        rcases row_tt_mem_check s1 hs1 with ha | rfl
        · have hdem := row_demand [true, true] s1 hs1 (by decide)
          have hlen_t1 := trees_length_ge_active k2 2 s1.next t1 ht1 ha
          simp only [attach, List.length_append, List.length_map, List.length_nil, zero_add] at hlen
          simp only [active, Bool.toNat_true] at hdem
          omega
        · have hnil := trees_eq_nil_of_not_true k2 2 [false, false, false, false] t1 ht1 (by decide)
          subst hnil; right; right; rfl
    · cases k1 with
      | zero => simp [trees] at ht0
      | succ k2 =>
        rw [trees, List.mem_flatMap] at ht0
        obtain ⟨s1, hs1, hc1⟩ := ht0
        obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp hc1
        rcases row_tf_mem_check s1 hs1 with ha | rfl
        · have hdem := row_demand [true, false] s1 hs1 (by decide)
          have hlen_t1 := trees_length_ge_active k2 2 s1.next t1 ht1 ha
          simp only [attach, List.length_append, List.length_map, List.length_singleton] at hlen
          simp only [active, Bool.toNat_true, Bool.toNat_false] at hdem
          omega
        · have hnil := trees_eq_nil_of_not_true k2 2 [false, false, false, false] t1 ht1 (by decide)
          subst hnil; right; left; rfl
    · cases k1 with
      | zero => simp [trees] at ht0
      | succ k2 =>
        rw [trees, List.mem_flatMap] at ht0
        obtain ⟨s1, hs1, hc1⟩ := ht0
        obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp hc1
        rcases row_ft_mem_check s1 hs1 with ha | rfl
        · have hdem := row_demand [false, true] s1 hs1 (by decide)
          have hlen_t1 := trees_length_ge_active k2 2 s1.next t1 ht1 ha
          simp only [attach, List.length_append, List.length_map, List.length_singleton] at hlen
          simp only [active, Bool.toNat_true, Bool.toNat_false] at hdem
          omega
        · have hnil := trees_eq_nil_of_not_true k2 2 [false, false, false, false] t1 ht1 (by decide)
          subst hnil; left; rfl
    · have hnil := trees_eq_nil_of_not_true k1 1 [false, false] t0 ht0 (by decide)
      subst hnil; simp [attach] at hlen

private theorem len3_cert_pair {k : ℕ} (c : Cert) (hc : c ∈ trees k 0 [true, true]) (hlen : c.length = 3) :
    c = [(0, 0), (0, 1), (0, 2)] := by
  cases k with
  | zero => simp [trees] at hc
  | succ k1 =>
    rw [trees, List.mem_flatMap] at hc
    obtain ⟨s0, hs0, hc0⟩ := hc
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp hc0
    rcases row_tt_mem_check s0 hs0 with ha | rfl
    · have hdem := row_demand [true, true] s0 hs0 (by decide)
      have hlen_t0 := trees_length_ge_active k1 1 s0.next t0 ht0 ha
      simp only [attach, List.length_append, List.length_map] at hlen
      simp only [active, Bool.toNat_true] at hdem
      omega
    · have hnil := trees_eq_nil_of_not_true k1 1 [false, false, false, false] t0 ht0 (by decide)
      subst hnil; rfl

private theorem series_sub_list_ge {z : ℚ} (hz : 0 ≤ z) (P : Cert → Bool) :
    ∀ (cs : List Cert) (ds : List Cert), ds.Nodup → (∀ d ∈ ds, d ∈ cs ∧ P d = false) →
      series z ds + series z (cs.filter P) ≤ series z cs := by
  intro cs ds hnd hmem
  have hsum_map : ∀ (u : List Cert), series z u = ∑ x ∈ u.toFinset, (u.count x : ℚ) * z ^ x.length := by
    intro u; induction u with
    | nil => simp [series]
    | cons x xs ih =>
      unfold series at ih ⊢
      simp only [List.map_cons, List.sum_cons, ih, List.toFinset_cons]
      by_cases hx : x ∈ xs.toFinset
      · rw [Finset.insert_eq_of_mem hx, ← Finset.add_sum_erase _ _ hx,
          ← Finset.add_sum_erase _ (fun y => ((x :: xs).count y : ℚ) * z ^ y.length) hx]
        have hrest : ∑ y ∈ xs.toFinset.erase x, ((x :: xs).count y : ℚ) * z ^ y.length =
            ∑ y ∈ xs.toFinset.erase x, (xs.count y : ℚ) * z ^ y.length :=
          Finset.sum_congr rfl fun y hy => by
            rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hy).1)]
        rw [hrest, List.count_cons_self, Nat.cast_add, Nat.cast_one]; ring
      · rw [Finset.sum_insert hx]
        have h0 : xs.count x = 0 := List.count_eq_zero.mpr (by simpa using hx)
        have hrest : ∑ y ∈ xs.toFinset, ((x :: xs).count y : ℚ) * z ^ y.length =
            ∑ y ∈ xs.toFinset, (xs.count y : ℚ) * z ^ y.length :=
          Finset.sum_congr rfl fun y hy => by
            rw [List.count_cons_of_ne (fun h => hx (by rwa [← h] at hy))]
        rw [hrest, List.count_cons_self, h0, Nat.zero_add, Nat.cast_one, one_mul]
  have h1 : series z ds ≤ series z (cs.filter (fun c => !(P c))) := by
    rw [hsum_map ds, hsum_map (cs.filter (fun c => !(P c)))]
    have ha_sub : ∀ x ∈ ds, x ∈ cs.filter (fun c => !(P c)) := fun x hx =>
      List.mem_filter.mpr ⟨(hmem x hx).1, by simp [(hmem x hx).2]⟩
    have hsub_fin : ds.toFinset ⊆ (cs.filter (fun c => !(P c))).toFinset := fun x hx =>
      List.mem_toFinset.mpr (ha_sub x (List.mem_toFinset.mp hx))
    calc (∑ x ∈ ds.toFinset, (ds.count x : ℚ) * z ^ x.length)
        ≤ ∑ x ∈ ds.toFinset, (((cs.filter (fun c => !(P c))).count x : ℕ) : ℚ) * z ^ x.length := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz _)
          have ha1 : ds.count x = 1 := by rw [List.Nodup.count hnd, if_pos (List.mem_toFinset.mp hx)]
          have hc1 : 1 ≤ (cs.filter (fun c => !(P c))).count x :=
            List.count_pos_iff.mpr (ha_sub x (List.mem_toFinset.mp hx))
          exact_mod_cast (ha1.le.trans hc1)
      _ ≤ ∑ x ∈ (cs.filter (fun c => !(P c))).toFinset,
            (((cs.filter (fun c => !(P c))).count x : ℕ) : ℚ) * z ^ x.length :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun x _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz _)
  have hpart : ∀ l : List Cert, series z (l.filter (fun c => !(P c))) + series z (l.filter P) = series z l := by
    intro l
    induction l with
    | nil => simp [series]
    | cons c l ih =>
      unfold series at ih ⊢
      cases hPc : P c
      · simp only [List.filter_cons, hPc, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons] at ih ⊢; linarith
      · simp only [List.filter_cons, hPc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons] at ih ⊢; linarith
  have hpcs := hpart cs
  linarith

private theorem nil_mem_trees_loc : ∀ (k d : ℕ) (xs : Row),
    true ∉ xs → ([] : Cert) ∈ trees k d xs
  | 0, _, xs, hx => by simp [trees, hx]
  | k + 1, d, xs, hx => by
      have hscan : ∀ (i : ℕ) (ys : Row), true ∉ ys →
          ∃ s ∈ scan i false ys, s.hits = [] ∧ true ∉ s.next := by
        intro i ys
        induction ys generalizing i with
        | nil => intro _; exact ⟨⟨[], []⟩, by simp [scan], rfl, by simp⟩
        | cons y ys ih =>
          intro hys; cases y
          · obtain ⟨t, ht, hh, hn⟩ := ih (i + 1) (by simpa using hys)
            refine ⟨extend i false false false t, ?_, by simp [extend, mark, hh], by simp [extend, hn]⟩
            rw [scan, List.mem_flatMap]
            exact ⟨false, by cases first ys <;> simp [opts], List.mem_map.mpr ⟨t, ht, rfl⟩⟩
          · exact (hys List.mem_cons_self).elim
      obtain ⟨t, ht, hh, hn⟩ := hscan 0 xs hx
      have hs_mem : start 0 false t ∈ row xs := by
        rw [row, List.mem_flatMap]
        exact ⟨false, by cases first xs <;> simp [opts], List.mem_map.mpr ⟨t, ht, rfl⟩⟩
      rw [trees, List.mem_flatMap]
      exact ⟨start 0 false t, hs_mem, List.mem_map.mpr
        ⟨[], nil_mem_trees_loc k (d + 1) _ (by simpa [start] using hn), by simp [attach, start, mark, hh]⟩⟩

private theorem series_filter_ge4_single_le (w : Law) {k : ℕ} (hk : 2 ≤ k) :
    series w.z ((trees k 0 [true]).filter (fun c => decide (4 ≤ c.length))) ≤ w.c - w.z ^ 2 - 3 * w.z ^ 3 := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ k2 =>
      let ds : List Cert :=
        [[(0, 0), (0, 1)], [(0, 0), (1, 1), (1, 2)], [(0, 1), (1, 0), (1, 1)], [(1, 0), (1, 1), (1, 2)]]
      have hnil3 : ([] : Cert) ∈ trees k2 2 [false, false, false, false] := nil_mem_trees_loc k2 2 _ (by decide)
      have hmem_ds : ∀ d ∈ ds, d ∈ trees (k2 + 2) 0 [true] ∧ decide (4 ≤ d.length) = false := by
        intro d hd
        simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨direct_cert_mem_trees (by omega), by decide⟩
        · refine ⟨?_, by decide⟩
          rw [trees, List.mem_flatMap]
          refine ⟨⟨[0], [false, true]⟩, by rw [row_true_eq_loc]; simp, List.mem_map.mpr ⟨[(1, 1), (1, 2)], ?_, by simp [attach]⟩⟩
          rw [trees, List.mem_flatMap]
          exact ⟨⟨[1, 2], [false, false, false, false]⟩, mem_row_ft_12, List.mem_map.mpr ⟨[], hnil3, by simp [attach]⟩⟩
        · refine ⟨?_, by decide⟩
          rw [trees, List.mem_flatMap]
          refine ⟨⟨[1], [true, false]⟩, by rw [row_true_eq_loc]; simp, List.mem_map.mpr ⟨[(1, 0), (1, 1)], ?_, by simp [attach]⟩⟩
          rw [trees, List.mem_flatMap]
          exact ⟨⟨[0, 1], [false, false, false, false]⟩, mem_row_tf_01, List.mem_map.mpr ⟨[], hnil3, by simp [attach]⟩⟩
        · refine ⟨?_, by decide⟩
          rw [trees, List.mem_flatMap]
          refine ⟨⟨[], [true, true]⟩, by rw [row_true_eq_loc]; simp, List.mem_map.mpr ⟨[(1, 0), (1, 1), (1, 2)], ?_, by simp [attach]⟩⟩
          rw [trees, List.mem_flatMap]
          exact ⟨⟨[0, 1, 2], [false, false, false, false]⟩, mem_row_tt_012, List.mem_map.mpr ⟨[], hnil3, by simp [attach]⟩⟩
      have hsub := series_sub_list_ge w.hz (fun c => decide (4 ≤ c.length)) (trees (k2 + 2) 0 [true])
        ds (by decide) hmem_ds
      have htot := trees_le w (k2 + 2) 0 [true]
      have hwt : weight w false [true] = w.c := by simp [weight, unitCost]
      have hds : series w.z ds = w.z ^ 2 + 3 * w.z ^ 3 := by simp [ds, series]; ring
      rw [hwt] at htot; rw [hds] at hsub; linarith

private theorem series_filter_ge4_pair_le (w : Law) {k : ℕ} (hk : 1 ≤ k) :
    series w.z ((trees k 0 [true, true]).filter (fun c => decide (4 ≤ c.length))) ≤ w.c * w.a - w.z ^ 3 := by
  cases k with
  | zero => omega
  | succ k1 =>
    have hnil3 : ([] : Cert) ∈ trees k1 1 [false, false, false, false] := nil_mem_trees_loc k1 1 _ (by decide)
    have hmem : ([(0, 0), (0, 1), (0, 2)] : Cert) ∈ trees (k1 + 1) 0 [true, true] := by
      rw [trees, List.mem_flatMap]
      exact ⟨⟨[0, 1, 2], [false, false, false, false]⟩, mem_row_tt_012, List.mem_map.mpr ⟨[], hnil3, by simp [attach]⟩⟩
    have hsub := series_sub_list_ge w.hz (fun c => decide (4 ≤ c.length)) (trees (k1 + 1) 0 [true, true])
      [[(0, 0), (0, 1), (0, 2)]] (by decide) (fun d hd => by
        simp only [List.mem_singleton] at hd; subst hd; exact ⟨hmem, by decide⟩)
    have htot := trees_le w (k1 + 1) 0 [true, true]
    have hwt : weight w false [true, true] = w.c * w.a := by simp [weight, unitCost]
    have hds : series w.z [[(0, 0), (0, 1), (0, 2)]] = w.z ^ 3 := by simp [series]
    rw [hwt] at htot; rw [hds] at hsub; linarith

/-- General `m`-th-order falling-factorial tail price (`= 0` for `q < m`). -/
def descMTailPrice (m q : ℕ) : ℚ :=
  ((q.descFactorial m : ℚ) / ((q : ℚ) ^ m)) * (((q : ℚ) / 2048) / (9 / 40)) ^ m

theorem descMTailPrice_nonneg (m q : ℕ) : 0 ≤ descMTailPrice m q := by
  unfold descMTailPrice; positivity

theorem descMTailPrice_eq_zero_of_lt {m q : ℕ} (hq : q < m) : descMTailPrice m q = 0 := by
  unfold descMTailPrice
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hq]; simp

theorem descM_long_price_inv2048 {m q n : ℕ} (hq : 0 < q) (hQ : q ≤ 80) (hn : m ≤ n) :
    (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n ≤ descMTailPrice m q * tilted.z ^ n := by
  have hz : (0 : ℚ) < tilted.z := by change 0 < (9 / 40 : ℚ); norm_num
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdesc : (q.descFactorial n : ℚ) ≤ ((q.descFactorial m : ℚ) / ((q : ℚ) ^ m)) * (q : ℚ) ^ n := by
    apply desc_count hn
    rw [div_mul_cancel₀ _ (pow_ne_zero m hq0)]
  let r : ℚ := ((q : ℚ) / 2048) / tilted.z
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one hz]
    have hq80 : (q : ℚ) ≤ 80 := by exact_mod_cast hQ
    change (q : ℚ) / 2048 ≤ 9 / 40; linarith
  have heq : (q : ℚ) * (1 / 2048 : ℚ) = r * tilted.z := by
    dsimp only [r]; rw [div_mul_cancel₀ _ hz.ne']; ring
  calc (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n
      ≤ (((q.descFactorial m : ℚ) / ((q : ℚ) ^ m)) * (q : ℚ) ^ n) * (1 / 2048 : ℚ) ^ n :=
        mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = ((q.descFactorial m : ℚ) / ((q : ℚ) ^ m)) * ((q : ℚ) * (1 / 2048 : ℚ)) ^ n := by
        rw [mul_assoc, ← mul_pow]
    _ = ((q.descFactorial m : ℚ) / ((q : ℚ) ^ m)) * (r ^ n * tilted.z ^ n) := by rw [heq, mul_pow]
    _ ≤ ((q.descFactorial m : ℚ) / ((q : ℚ) ^ m)) * (r ^ m * tilted.z ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_nn hr_le hn) (pow_nonneg tilted.hz _))
          (by positivity)
    _ = descMTailPrice m q * tilted.z ^ n := by unfold descMTailPrice; dsimp only [r, tilted]; ring

/-- Fourth-order falling-factorial discount factor (`0` for `q ≤ 3`). -/
def discount4 (q : ℕ) : ℚ :=
  ((q - 1 : ℕ) : ℚ) * ((q - 2 : ℕ) : ℚ) * ((q - 3 : ℕ) : ℚ) / ((q : ℚ) ^ 3)

theorem disc4_nn (q : ℕ) : 0 ≤ discount4 q := by unfold discount4; positivity

theorem desc4_ordinary_price {q n : ℕ} (hq : 0 < q) (hn : 4 ≤ n) :
    (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n ≤ discount4 q * ((q : ℚ) / 2048) ^ n := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdesc : (q.descFactorial n : ℚ) ≤ discount4 q * (q : ℚ) ^ n := by
    apply desc_count hn
    unfold discount4
    have h4 : (q.descFactorial 4 : ℚ) = (q : ℚ) * ((q - 1 : ℕ) : ℚ) * ((q - 2 : ℕ) : ℚ) * ((q - 3 : ℕ) : ℚ) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_mul]; ring
    rw [h4]; exact le_of_eq (by field_simp)
  calc (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n
      ≤ (discount4 q * (q : ℚ) ^ n) * (1 / 2048 : ℚ) ^ n :=
        mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = discount4 q * ((q : ℚ) / 2048) ^ n := by rw [mul_assoc, ← mul_pow]; congr 2; ring

private theorem pair_ready_of_recover {S : Set Route} {w k : ℕ} (hw : w + 1 < RING_M)
    (h0 : recover S k 10 w) (h1 : recover S k 10 (w + 1)) :
    ready S k 10 w 0 [true, true] := by
  simp only [ready, true_implies, center_10_lt_ringM (by omega : w + 0 < RING_M),
    center_10_lt_ringM hw, add_zero]
  exact ⟨h0, h1, trivial⟩

/-- **Tight Remaining-Block Weighted Prefix Combiner Bound (`prefixCombWeightedBound q`)**:
Replaces every unweighted `(1 : ℚ)` term in `CodeWMeanPrefixComb.prefixCombBound` with
6–8 decoupled ring blocks (`ringMultiValGen` with `c_suf = 1` via `firstHitUnifMeasure` /
`ring2Len3Measure` / `ringMultiValMix`), giving `≪ cap` across ALL `1 ≤ q ≤ 80`! -/
def prefixCombWeightedBound (q : ℕ) : ℚ :=
  -- (1) l = 10 bothDirect (exact 10-block renewal expectation)
  ((q * (q - 1) : ℕ) : ℚ) * (1 / 2048 : ℚ) ^ 2 * seamLayer10BothDirectExact q +
  -- (2) l = 10 cascade (len = 3 on b = 2..9; len 4..6 on b = 3..9; len 7..14 on b = 4..9; len ≥ 15 on b = 6..9)
  (3 * (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob ring2Len3Measure +
   discount4 q * ((1 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 3) * ringMultiValGen q 6 seamRing3Prob (firstHitUnifMeasure 1 6) +
   descMTailPrice 7 q * (107 / 500 : ℚ) * ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
   descMTailPrice 15 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q) +
  -- (3) l = 9 pair (len = 3 on b = 2..9; len 4..6 on b = 3..9; len 7..14 on b = 4..9; len ≥ 15 on b = 6..9)
  ((q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob (firstHitUnifMeasure 0 7) +
   discount4 q * ((9 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 4 + (7 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 5) *
     ringMultiValGen q 6 seamRing3Prob (firstHitUnifMeasure 2 6) +
   descMTailPrice 7 q * ((107 / 500 : ℚ) * (31 / 100)) *
     ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
   descMTailPrice 15 q * ((107 / 500 : ℚ) * (31 / 100)) * ringMultiValMix (3 / 1024) 3 q) +
  -- (4) l = 1..8 quad (8 layers × (ready 8 [5..8 / 9..14 / ≥ 15] + 4 * deep9 [10..15 / ≥ 16]))
  8 * (regularQuadPrice q 0 * ringMultiValGen q 8 seamRing3Prob (firstHitUnifMeasure 2 6) +
       descMTailPrice 9 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) *
         ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 3 5) +
       descMTailPrice 15 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) * ringMultiValMix (3 / 1024) 3 q +
       4 * (descMTailPrice 10 q * (107 / 500 : ℚ) *
              ringMultiValGen q 15 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
            descMTailPrice 16 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q))

private theorem drop_to_suffix_direct {q b_post : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (hb2 : 2 ≤ b_post) (hnr : ¬ hasRingComb p pid ps) :
    (∏ b : Fin 10, blockPayoff p pid ps b) ≤
      ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
        blockPayoffDirect p pid ps b := by
  let S : Finset (Fin 10) := Finset.univ.filter (fun b : Fin 10 => b_post ≤ b.val)
  have hsub : S ⊆ Finset.univ := Finset.subset_univ S
  have h1 : (∏ b : Fin 10, blockPayoff p pid ps b) ≤ ∏ b ∈ S, blockPayoff p pid ps b := by
    rw [← Finset.prod_sdiff hsub]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Finset.prod_le_one (fun b _ => blockPayoff_nonneg p pid ps b) (fun b _ => blockPayoff_le_one p pid ps b))
      (Finset.prod_nonneg fun b _ => blockPayoff_nonneg p pid ps b)
  refine h1.trans (le_of_eq (Finset.prod_congr rfl fun b hb => ?_))
  have hb_ge2 : 2 ≤ b.val := by have := (Finset.mem_filter.mp hb).2; omega
  refine blockPayoff_eq_direct_of_no_combMask p pid ps b fun u => ?_
  unfold combMaskAt
  rw [decide_eq_false_iff_not]
  rintro ⟨hlt49, hex⟩
  by_cases hlt48 : 5 * b.val + u.val < 48
  · exact hnr ⟨⟨5 * b.val + u.val - 10, by omega⟩, by
      simpa only [show 11 + (5 * b.val + u.val - 10) = 5 * b.val + u.val + 1 by omega,
        show 10 + (5 * b.val + u.val - 10) = 5 * b.val + u.val by omega] using hex⟩
  · have h48 : 5 * b.val + u.val = 48 := by omega
    rw [h48] at hex
    exact not_extra_49 (pathSet p ps) ((pathOf p pid).sibling 48) hex

open Classical in
/-- Helper: generic length-bucketed certificate list bound on `b_post .. 9` using `avgPaths_occurs_ring_gen_le`
(`c_suf = 1`, `t = 0`). -/
private theorem avgPaths_cert_bucket_ring_le {q v k b_post δ_min m_lo m_hi : ℕ} {xs : Row}
    (p : Pos) (pid : PathID)
    (hb2 : 2 ≤ b_post) (hb9 : b_post ≤ 9) (hk10 : k ≤ 10) (hδ9 : δ_min ≤ 9)
    (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (w : Law) (bCoeff : ℚ) (hb_nn : 0 ≤ bCoeff)
    (hprice : ∀ n, m_lo ≤ n → (q.descFactorial n : ℚ) * (1 / 2048 : ℚ) ^ n ≤ bCoeff * w.z ^ n)
    (ν_free : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ)
    (hfree_nn : ∀ Ms, 0 ≤ ν_free Ms)
    (hfree_dom : ∀ (Gs : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ Ms, 0 ≤ Gs Ms) → (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → Gs M1 ≤ Gs M2) →
      (∑ T : FullTrace, seamFullProb T * Gs (fun j => T ⟨b_post + j.val, by omega⟩)) ≤
        ∑ Ms, ν_free Ms * Gs Ms)
    (hfree_le_onP : ∀ (Gs : (Fin (9 - b_post + 1) → Fin 32 × Fin 32) → ℚ),
      (∀ Ms, 0 ≤ Gs Ms) → (∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → Gs M1 ≤ Gs M2) →
      (∑ Ms, ν_free Ms * Gs Ms) ≤ ∑ Ms, ringTailProb (9 - b_post) .ON_P Ms * Gs Ms)
    (cs : List Cert)
    (hcs_sub : ∀ c ∈ cs, c ∈ trees k 0 xs ∧ m_lo ≤ c.length ∧ c.length ≤ m_hi ∧
      ∀ u ∈ c, 10 + u.1 + δ_min ≤ 5 * b_post) :
    avgPaths q (fun ps =>
      if (∃ c ∈ cs, m_lo ≤ c.length ∧ occurs (pathSet p ps) 10 v c)
      then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
        blockPayoffDirect p pid ps b
      else 0) ≤
      bCoeff * series w.z cs * ringMultiValGen q m_hi ν_free (firstHitUnifMeasure δ_min (9 - b_post)) := by
  let M_suf := ringMultiValGen q m_hi ν_free (firstHitUnifMeasure δ_min (9 - b_post))
  have hM_nn : 0 ≤ M_suf := ringMultiValGen_nonneg q m_hi hfree_nn (firstHitUnifMeasure_nonneg _ _)
  let Φ : (Fin q → PathID) → ℚ := fun ps =>
    ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => b_post ≤ b.val),
      blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  refine avgPaths_cert_list_custom_le_loc (t := 0) (v := v) (m := m_lo) p
    w bCoeff M_suf hb_nn hM_nn Φ hΦ_nn cs fun c hc _ => ?_
  obtain ⟨hct, hlo, hhi, hdepth⟩ := hcs_sub c hc
  have hdom_m : ringMultiValGen q c.length ν_free (firstHitUnifMeasure δ_min (9 - b_post)) ≤ M_suf :=
    ringMultiValGen_mono_m q hhi hfree_nn (firstHitUnifMeasure_nonneg _ _) fun G hG_nn hG_mono =>
      (hfree_le_onP G hG_nn hG_mono).trans (Finset.sum_le_sum fun Ms _ =>
        mul_le_mul_of_nonneg_right (ringTailProb_onP_le_firstHitUnif δ_min (9 - b_post) Ms) (hG_nn Ms))
  have hocc := avgPaths_occurs_ring_gen_le (q := q) (t := 0) (v := v) (k := k) (b_post := b_post)
    p pid hb2 hb9 (by omega) hk10 hm hct 1 zero_le_one ν_free (firstHitUnifMeasure δ_min (9 - b_post))
    hfree_nn (firstHitUnifMeasure_nonneg _ _) hfree_dom
    (fun u hu E hEpre hEhit Gs hGs_nn hGs_mono => by
      have hu_dep := hdepth u hu
      let M := 10 + u.1
      have hslot_lt : slot M v u.2 < RING_M := prev_lt _ _
      let u_M : ℤ := ((slot M v u.2 : ℤ) - ((pathOf p pid).index M : ℤ)) * (geom.Xinv M : ℤ)
      simpa only [mul_one, Nat.add_zero] using single_layer_dom_firstHit_unif p pid hb2 hb9 hδ9
        (show M + δ_min ≤ 5 * b_post by omega) u_M E (by simpa only [Nat.add_zero] using hEpre)
        (fun a hEa => (index_eq_iff_delta_ring (pathOf p a) (pathOf p pid) (by omega) hslot_lt).mp
          (by simpa only [Nat.add_zero] using hEhit a hEa))
        Gs hGs_nn hGs_mono)
    M_suf hdom_m
  simp only [Nat.add_zero, marginal_zero, mul_one] at hocc
  exact hocc.trans (mul_le_mul_of_nonneg_right (hprice c.length hlo) hM_nn)

open Classical in
/-- Helper: high-length tail bucket (`m_lo ≤ c.length`) on `b = 6..9` with `mixTailProb (3 / 1024) 3`! -/
private theorem avgPaths_cert_tail_mix6_le {q v k m_lo : ℕ} {xs : Row}
    (p : Pos) (pid : PathID)
    (hq : 0 < q) (hQ : q ≤ 80) (hk9 : k ≤ 9) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (cs : List Cert) (hcs_sub : ∀ c ∈ cs, c ∈ trees k 0 xs) :
    avgPaths q (fun ps =>
      if (∃ c ∈ cs, m_lo ≤ c.length ∧ occurs (pathSet p ps) 10 v c)
      then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 6 ≤ b.val),
        blockPayoffDirect p pid ps b
      else 0) ≤
      descMTailPrice m_lo q * series tilted.z cs * ringMultiValMix (3 / 1024) 3 q := by
  let M_suf := ringMultiValMix (3 / 1024) 3 q
  have hM_nn : 0 ≤ M_suf := ringMultiValMix_nonneg (by norm_num) (by norm_num) 3 q
  let Φ : (Fin q → PathID) → ℚ := fun ps =>
    ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 6 ≤ b.val),
      blockPayoffDirect p pid ps b
  have hΦ_nn : ∀ ps, 0 ≤ Φ ps := fun ps => Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
  refine avgPaths_cert_list_custom_le_loc (t := 0) (v := v) (m := m_lo) p
    tilted (descMTailPrice m_lo q) M_suf (descMTailPrice_nonneg m_lo q) hM_nn Φ hΦ_nn cs fun c hc hlen => ?_
  have hct := hcs_sub c hc
  have hocc := avgPaths_occurs_ring_gen_le (q := q) (t := 0) (v := v) (k := k) (b_post := 6)
    p pid (by decide) (by decide) (by omega) (by omega) hm hct 1 zero_le_one
    (mixTailProb (3 / 1024) 3) (mixTailProb (3 / 1024) 3)
    (mixTailProb_nonneg (by norm_num) (by norm_num) 3)
    (mixTailProb_nonneg (by norm_num) (by norm_num) 3)
    (seamFullProb_suffix_le_mix (b_post := 6) (by decide) (by decide))
    (fun u hu E hEpre hEhit Gs hGs_nn hGs_mono => by
      have hu_bd := (label_bounds_gen k 0 xs.length xs (by simp) c hct).2 u hu
      let M := 10 + u.1
      have hslot_lt : slot M v u.2 < RING_M := prev_lt _ _
      let u_M : ℤ := ((slot M v u.2 : ℤ) - ((pathOf p pid).index M : ℤ)) * (geom.Xinv M : ℤ)
      simpa only [mul_one, Nat.add_zero] using single_layer_dom_after10_ring_mix p pid (b_post := 6)
        (by decide) (by decide) (by omega) u_M E (by simpa only [Nat.add_zero] using hEpre)
        (fun a hEa => (index_eq_iff_delta_ring (pathOf p a) (pathOf p pid) (by omega) hslot_lt).mp
          (by simpa only [Nat.add_zero] using hEhit a hEa))
        Gs hGs_nn hGs_mono)
    M_suf (by
      unfold ringMultiValGen M_suf
      have hite : ∀ i : Fin q, ∀ x, (if i.val < c.length then mixTailProb (3 / 1024) 3 x else mixTailProb (3 / 1024) 3 x) =
          mixTailProb (3 / 1024) 3 x := fun _ _ => by split_ifs <;> rfl
      simp_rw [hite, sum_mixTailProb_eq_ringMultiValMix]; exact le_rfl)
  simp only [Nat.add_zero, marginal_zero, mul_one] at hocc
  exact hocc.trans (mul_le_mul_of_nonneg_right (descM_long_price_inv2048 hq hQ hlen) hM_nn)

private theorem series_filter_le {z : ℚ} (hz : 0 ≤ z) (P : Cert → Bool) :
    ∀ cs : List Cert, series z (cs.filter P) ≤ series z cs
  | [] => by simp [series]
  | c :: cs => by
      have ih := series_filter_le hz P cs
      unfold series at ih ⊢
      cases hP : P c
      · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        linarith [pow_nonneg hz c.length]
      · simp only [List.filter_cons, hP, ↓reduceIte, List.map_cons, List.sum_cons]
        linarith

private theorem series_filter_imp_le {z : ℚ} (hz : 0 ≤ z) (P Q : Cert → Bool)
    (himp : ∀ c, P c = true → Q c = true) :
    ∀ cs : List Cert, series z (cs.filter P) ≤ series z (cs.filter Q)
  | [] => by simp [series]
  | c :: cs => by
      have ih := series_filter_imp_le hz P Q himp cs
      unfold series at ih ⊢
      cases hP : P c
      · cases hQ : Q c
        · simp only [List.filter_cons, hP, hQ, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
        · simp only [List.filter_cons, hP, hQ, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at ih ⊢
          linarith [pow_nonneg hz c.length]
      · have hQ : Q c = true := himp c hP
        simp only [List.filter_cons, hP, hQ, ↓reduceIte, List.map_cons, List.sum_cons] at ih ⊢
        linarith

private theorem mixTailProb_le_onP {k : ℕ} (G : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ)
    (hG_mono : ∀ M1 M2, (∀ j, mask2Le (M1 j) (M2 j)) → G M1 ≤ G M2) :
    (∑ Ms, mixTailProb (3 / 1024) k Ms * G Ms) ≤ ∑ Ms, ringTailProb k .ON_P Ms * G Ms :=
  (mixTailProb_mono_pOn (by norm_num : (3 / 1024 : ℚ) ≤ 1) k G hG_mono).trans
    (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp [mixTailProb]))

private theorem le_add4_1 {x a b c d : ℚ} (hx : x ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    x ≤ a + b + c + d := by linarith

private theorem le_add4_2 {x a b c d : ℚ} (hx : x ≤ b) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    x ≤ a + b + c + d := by linarith

private theorem le_add4_3 {x a b c d : ℚ} (hx : x ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    x ≤ a + b + c + d := by linarith

private theorem le_add4_4 {x a b c d : ℚ} (hx : x ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    x ≤ a + b + c + d := by linarith

private theorem zero_le_add4 {a b c d : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a + b + c + d := by linarith

open Classical in
private theorem avgPaths_l10_cascade_weighted_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
      if recover (pathSet p ps) 9 10 ((pathOf p pid).sibling 9) ∧
         ¬ bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9) ∧
         ¬ hasRingComb p pid ps
      then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
    3 * (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob ring2Len3Measure +
    discount4 q * ((1 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 3) * ringMultiValGen q 6 seamRing3Prob (firstHitUnifMeasure 1 6) +
    descMTailPrice 7 q * (107 / 500 : ℚ) * ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
    descMTailPrice 15 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q := by
  let r := pathOf p pid
  have hq0 : 0 < q := by omega
  let wReg := regular ((q : ℚ) * marginal 0) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn 0))
    (load_le hQ (by decide))
  have hwReg_z : wReg.z = (q : ℚ) / 2048 := by simp only [wReg, regular, marginal_zero]; ring
  have hv10 : r.sibling 9 < RING_M := by
    have hlt := r.sibling_lt 9
    have hw : width (9 + 1) = 2048 := by decide
    have hM : 2048 < RING_M := by decide
    omega
  let cs3 : List Cert := [[(0, 0), (1, 1), (1, 2)], [(0, 1), (1, 0), (1, 1)], [(1, 0), (1, 1), (1, 2)]]
  let cs46 : List Cert := (trees 9 0 [true]).filter (fun c => decide (4 ≤ c.length ∧ c.length ≤ 6))
  let cs714 : List Cert := (trees 9 0 [true]).filter (fun c => decide (7 ≤ c.length ∧ c.length ≤ 14))
  let cs15 : List Cert := (trees 9 0 [true]).filter (fun c => decide (15 ≤ c.length))
  have hsplit2 : ∀ ps : Fin q → PathID,
      (if recover (pathSet p ps) 9 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
          ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      (∑ c ∈ cs3.toFinset, if occurs (pathSet p ps) 10 (r.sibling 9) c
        then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 2 ≤ b.val),
          blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 3 ≤ b.val),
          blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 4 ≤ b.val),
          blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ (Finset.univ : Finset (Fin 10)).filter (fun b : Fin 10 => 6 ≤ b.val),
          blockPayoffDirect p pid ps b else 0) := by
    intro ps
    have hnnA : 0 ≤ ∑ c ∈ cs3.toFinset, if occurs (pathSet p ps) 10 (r.sibling 9) c
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    have hnnB : 0 ≤ (if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
      split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    have hnnC : 0 ≤ (if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
      split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    have hnnD : 0 ≤ (if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
      split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    by_cases h : recover (pathSet p ps) 9 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
        ¬ hasRingComb p pid ps
    · rw [if_pos h]
      obtain ⟨c, hc, hocc, _, _⟩ := actual_tree _ 9 10 (r.sibling 9) 0 [true] ((single_ready hv10 9).mpr h.1)
      have hlen3 := cascade_cert_len_ge3 (by decide) hv10 hc hocc h.2.1
      by_cases h3 : c.length = 3
      · have hmem3 : c ∈ cs3.toFinset := by
          rw [List.mem_toFinset]; dsimp only [cs3]
          rcases len3_certs_single c hc h3 with rfl | rfl | rfl <;> simp
        have hA : (∏ b : Fin 10, blockPayoff p pid ps b) ≤ ∑ c' ∈ cs3.toFinset,
            if occurs (pathSet p ps) 10 (r.sibling 9) c'
            then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
          refine (drop_to_suffix_direct (b_post := 2) p pid ps (by decide) h.2.2).trans ?_
          calc _ = if occurs (pathSet p ps) 10 (r.sibling 9) c
                  then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0 :=
                  (if_pos hocc).symm
            _ ≤ _ := Finset.single_le_sum (f := fun c' =>
                  if occurs (pathSet p ps) 10 (r.sibling 9) c'
                  then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0)
                  (fun _ _ => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl])
                  hmem3
        exact le_add4_1 hA hnnB hnnC hnnD
      · by_cases h6 : c.length ≤ 6
        · have hmem46 : c ∈ cs46 := List.mem_filter.mpr ⟨hc, decide_eq_true ⟨by omega, h6⟩⟩
          have hB : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
              if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
              then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
            rw [if_pos ⟨c, hmem46, by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 3) p pid ps (by decide) h.2.2
          exact le_add4_2 hB hnnA hnnC hnnD
        · by_cases h14 : c.length ≤ 14
          · have hmem714 : c ∈ cs714 := List.mem_filter.mpr ⟨hc, decide_eq_true ⟨by omega, h14⟩⟩
            have hC : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
                if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
                then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
              rw [if_pos ⟨c, hmem714, by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 4) p pid ps (by decide) h.2.2
            exact le_add4_3 hC hnnA hnnB hnnD
          · have hmem15 : c ∈ cs15 := List.mem_filter.mpr ⟨hc, decide_eq_true (by omega)⟩
            have hD : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
                if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
                then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
              rw [if_pos ⟨c, hmem15, by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 6) p pid ps (by decide) h.2.2
            exact le_add4_4 hD hnnA hnnB hnnC
    · rw [if_neg h]; exact zero_le_add4 hnnA hnnB hnnC hnnD
  have hA_le :
      (∑ c ∈ cs3.toFinset, avgPaths q (fun ps =>
        if occurs (pathSet p ps) 10 (r.sibling 9) c
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0)) ≤
      3 * (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob ring2Len3Measure := by
    have hnil3 : ([] : Cert) ∈ trees 7 2 [false, false, false, false] := nil_mem_trees_loc 7 2 _ (by decide)
    have hper3 : ∀ c ∈ cs3.toFinset,
        avgPaths q (fun ps =>
          if occurs (pathSet p ps) 10 (r.sibling 9) c
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
        (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob ring2Len3Measure := by
      intro c hc3
      rw [List.mem_toFinset] at hc3
      have hct : c ∈ trees 9 0 [true] ∧ c.length = 3 ∧ ∀ u ∈ c, (u.1 = 0 ∨ (u.1 = 1 ∧ u.2 ≤ 2)) := by
        simp only [cs3, List.mem_cons, List.not_mem_nil, or_false] at hc3
        rcases hc3 with rfl | rfl | rfl
        · refine ⟨?_, rfl, by decide⟩
          rw [trees, List.mem_flatMap]
          refine ⟨⟨[0], [false, true]⟩, by rw [row_true_eq_loc]; simp, List.mem_map.mpr ⟨[(1, 1), (1, 2)], ?_, by simp [attach]⟩⟩
          rw [trees, List.mem_flatMap]
          exact ⟨⟨[1, 2], [false, false, false, false]⟩, mem_row_ft_12, List.mem_map.mpr ⟨[], hnil3, by simp [attach]⟩⟩
        · refine ⟨?_, rfl, by decide⟩
          rw [trees, List.mem_flatMap]
          refine ⟨⟨[1], [true, false]⟩, by rw [row_true_eq_loc]; simp, List.mem_map.mpr ⟨[(1, 0), (1, 1)], ?_, by simp [attach]⟩⟩
          rw [trees, List.mem_flatMap]
          exact ⟨⟨[0, 1], [false, false, false, false]⟩, mem_row_tf_01, List.mem_map.mpr ⟨[], hnil3, by simp [attach]⟩⟩
        · refine ⟨?_, rfl, by decide⟩
          rw [trees, List.mem_flatMap]
          refine ⟨⟨[], [true, true]⟩, by rw [row_true_eq_loc]; simp, List.mem_map.mpr ⟨[(1, 0), (1, 1), (1, 2)], ?_, by simp [attach]⟩⟩
          rw [trees, List.mem_flatMap]
          exact ⟨⟨[0, 1, 2], [false, false, false, false]⟩, mem_row_tt_012, List.mem_map.mpr ⟨[], hnil3, by simp [attach]⟩⟩
      have hocc := avgPaths_occurs_ring_gen_le (q := q) (t := 0) (v := r.sibling 9) (k := 9) (b_post := 2)
        p pid (by decide) (by decide) (by decide) (by decide) (by decide) hct.1 1 zero_le_one
        seamRing2Prob ring2Len3Measure seamRing2Prob_nonneg ring2Len3Measure_nonneg
        (fun Gs _ _ => le_of_eq (seamFullProb_ring2_eq Gs))
        (fun u hu E hEpre hEhit Gs hGs_nn hGs_mono => by
          rcases u with ⟨u1, u2⟩
          rcases hct.2.2 (u1, u2) hu with hu0 | ⟨hu1, hs2⟩
          · dsimp only at hu0; subst hu0
            have hslot_lt : slot 10 (r.sibling 9) u2 < RING_M := prev_lt _ _
            let u_10 : ℤ := ((slot 10 (r.sibling 9) u2 : ℤ) - (r.index 10 : ℤ)) * (geom.Xinv 10 : ℤ)
            have h10 := single_layer_dom_firstHit_unif p pid (M := 10) (b_post := 2) (δ_min := 0)
              (by decide) (by decide) (by decide) (by decide) u_10 E hEpre
              (fun a hEa => (index_eq_iff_delta_ring (pathOf p a) r (by decide) hslot_lt).mp (hEhit a hEa))
              Gs hGs_nn hGs_mono
            refine h10.trans (by
              rw [mul_one]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Ms _ => mul_le_mul_of_nonneg_right ?_ (hGs_nn Ms))
                (Nat.cast_nonneg _)
              unfold ring2Len3Measure
              have h2 := padMc1RingTailProb_nonneg 0 (by decide) .ON_P Ms
              have h3 : 0 ≤ ∑ j : Fin 10, if 1 ≤ j.val then (3 / (2 : ℚ) ^ j.val) *
                  padMc1RingTailProb j.val (by have := j.isLt; omega) .ON_P Ms else 0 :=
                Finset.sum_nonneg fun j _ => by split_ifs <;> [exact mul_nonneg (by positivity) (padMc1RingTailProb_nonneg _ _ _ _); exact le_rfl]
              have h4 := mul_nonneg (by norm_num : (0 : ℚ) ≤ 3 / 512) (padMc1RingTailProb_nonneg 10 (by decide) .ON_P Ms)
              have h5 := mul_nonneg (by norm_num : (0 : ℚ) ≤ 509 / 512) (padMc1RingTailProb_nonneg 10 (by decide) .MAX Ms)
              linarith)
          · dsimp only at hu1 hs2; subst hu1
            simpa only [mul_one] using single_layer_dom_slot11_ring2 p pid hs2 E hEpre hEhit Gs hGs_nn hGs_mono)
        (ringMultiValGen q 3 seamRing2Prob ring2Len3Measure) (by rw [hct.2.1])
      simpa only [Nat.add_zero, marginal_zero, mul_one, hct.2.1] using hocc
    have hcard3 : cs3.toFinset.card = 3 := by decide
    calc (∑ c ∈ cs3.toFinset, avgPaths q (fun ps =>
            if occurs (pathSet p ps) 10 (r.sibling 9) c
            then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0))
        ≤ ∑ _c ∈ cs3.toFinset,
            (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob ring2Len3Measure :=
          Finset.sum_le_sum hper3
      _ = 3 * (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob ring2Len3Measure := by
          rw [Finset.sum_const, hcard3, nsmul_eq_mul]; ring
  have hB_le :
      avgPaths q (fun ps =>
        if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      discount4 q * ((1 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 3) * ringMultiValGen q 6 seamRing3Prob (firstHitUnifMeasure 1 6) := by
    have hb := avgPaths_cert_bucket_ring_le (q := q) (v := r.sibling 9) (k := 9) (b_post := 3)
      (δ_min := 1) (m_lo := 4) (m_hi := 6) (xs := [true]) p pid (by decide) (by decide) (by decide) (by decide) (by decide)
      wReg (discount4 q) (disc4_nn q) (fun n hn => by rw [hwReg_z]; exact desc4_ordinary_price hq0 hn)
      seamRing3Prob seamRing3Prob_nonneg (fun Gs _ _ => le_of_eq (seamFullProb_ring3_eq Gs))
      seamRing3Prob_le_onP cs46 fun c hc => by
        have ⟨hct, h46⟩ := List.mem_filter.mp hc
        have ⟨h4, h6⟩ := of_decide_eq_true h46
        refine ⟨hct, h4, h6, fun u hu => ?_⟩
        have hd := trees_label_depth_le_length 9 0 [true] c hct (by decide) u hu
        simp [active] at hd; omega
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (disc4_nn q))
      (ringMultiValGen_nonneg _ _ seamRing3Prob_nonneg (firstHitUnifMeasure_nonneg _ _)))
    have hsub_ser : series wReg.z cs46 ≤ series wReg.z ((trees 9 0 [true]).filter (fun c => decide (4 ≤ c.length))) :=
      series_filter_imp_le wReg.hz _ _ (fun c hc => decide_eq_true (of_decide_eq_true hc).1) (trees 9 0 [true])
    have hge4 := series_filter_ge4_single_le wReg (k := 9) (by decide)
    have hdiff : wReg.c - wReg.z ^ 2 - 3 * wReg.z ^ 3 = (1 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 3 := by
      simp only [wReg, regular, marginal_zero]; ring
    rw [hdiff] at hge4; exact hsub_ser.trans hge4
  have hC_le :
      avgPaths q (fun ps =>
        if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      descMTailPrice 7 q * (107 / 500 : ℚ) * ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) := by
    have hb := avgPaths_cert_bucket_ring_le (q := q) (v := r.sibling 9) (k := 9) (b_post := 4)
      (δ_min := 2) (m_lo := 7) (m_hi := 14) (xs := [true]) p pid (by decide) (by decide) (by decide) (by decide) (by decide)
      tilted (descMTailPrice 7 q) (descMTailPrice_nonneg 7 q) (fun n hn => descM_long_price_inv2048 hq0 hQ hn)
      (mixTailProb (3 / 1024) 5) (mixTailProb_nonneg (by norm_num) (by norm_num) 5)
      (seamFullProb_suffix_le_mix (b_post := 4) (by decide) (by decide))
      (fun Gs _ hGs_mono => mixTailProb_le_onP Gs hGs_mono)
      cs714 fun c hc => by
        have ⟨hct, h714⟩ := List.mem_filter.mp hc
        have ⟨h7, h14⟩ := of_decide_eq_true h714
        refine ⟨hct, h7, h14, fun u hu => ?_⟩
        have hu_bd := (label_bounds_gen 9 0 1 [true] (by simp) c hct).2 u hu; omega
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 7 q))
      (ringMultiValGen_nonneg _ _ (mixTailProb_nonneg (by norm_num) (by norm_num) 5) (firstHitUnifMeasure_nonneg _ _)))
    have htr := trees_le tilted 9 0 [true]
    have hwt : weight tilted false [true] = (107 / 500 : ℚ) := by simp [weight, unitCost, tilted]
    rw [hwt] at htr; exact (series_filter_le tilted.hz _ _).trans htr
  have hD_le :
      avgPaths q (fun ps =>
        if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 (r.sibling 9) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      descMTailPrice 15 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q := by
    have hb := avgPaths_cert_tail_mix6_le (q := q) (v := r.sibling 9) (k := 9) (m_lo := 15) (xs := [true])
      p pid hq0 hQ le_rfl (by decide) cs15 fun c hc => (List.mem_filter.mp hc).1
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 15 q))
      (ringMultiValMix_nonneg (by norm_num) (by norm_num) 3 q))
    have htr := trees_le tilted 9 0 [true]
    have hwt : weight tilted false [true] = (107 / 500 : ℚ) := by simp [weight, unitCost, tilted]
    rw [hwt] at htr; exact (series_filter_le tilted.hz _ _).trans htr
  calc avgPaths q (fun ps =>
          if recover (pathSet p ps) 9 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
             ¬ hasRingComb p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0)
      ≤ _ := avgPaths_mono q hsplit2
    _ = _ := by rw [avgPaths_add, avgPaths_add, avgPaths_add, avgPaths_sum]
    _ ≤ _ := add_le_add (add_le_add (add_le_add hA_le hB_le) hC_le) hD_le

open Classical in
private theorem avgPaths_l9_pair_weighted_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
      if ready (pathSet p ps) 9 10 (2 * (pathOf p pid).sibling 8) 0 [true, true] ∧ ¬ hasRingComb p pid ps
      then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
    (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob (firstHitUnifMeasure 0 7) +
    discount4 q * ((9 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 4 + (7 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 5) *
      ringMultiValGen q 6 seamRing3Prob (firstHitUnifMeasure 2 6) +
    descMTailPrice 7 q * ((107 / 500 : ℚ) * (31 / 100)) *
      ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
    descMTailPrice 15 q * ((107 / 500 : ℚ) * (31 / 100)) * ringMultiValMix (3 / 1024) 3 q := by
  let r := pathOf p pid
  have hq0 : 0 < q := by omega
  let wReg := regular ((q : ℚ) * marginal 0) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn 0))
    (load_le hQ (by decide))
  have hwReg_z : wReg.z = (q : ℚ) / 2048 := by simp only [wReg, regular, marginal_zero]; ring
  let v9 := 2 * r.sibling 8
  let c3p : Cert := [(0, 0), (0, 1), (0, 2)]
  let cs46 : List Cert := (trees 9 0 [true, true]).filter (fun c => decide (4 ≤ c.length ∧ c.length ≤ 6))
  let cs714 : List Cert := (trees 9 0 [true, true]).filter (fun c => decide (7 ≤ c.length ∧ c.length ≤ 14))
  let cs15 : List Cert := (trees 9 0 [true, true]).filter (fun c => decide (15 ≤ c.length))
  have hsplit3 : ∀ ps : Fin q → PathID,
      (if ready (pathSet p ps) 9 10 v9 0 [true, true] ∧ ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      (if occurs (pathSet p ps) 10 v9 c3p
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
    intro ps
    have hnnA : 0 ≤ (if occurs (pathSet p ps) 10 v9 c3p
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
      split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    have hnnB : 0 ≤ (if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
      split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    have hnnC : 0 ≤ (if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
      split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    have hnnD : 0 ≤ (if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
      split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
    by_cases h : ready (pathSet p ps) 9 10 v9 0 [true, true] ∧ ¬ hasRingComb p pid ps
    · rw [if_pos h]
      obtain ⟨c, hc, hocc, hlen, _⟩ := actual_tree _ 9 10 v9 0 [true, true] h.1
      have hlen3 : 3 ≤ c.length := hlen (by decide)
      by_cases h3 : c.length = 3
      · have heq3 : c = c3p := len3_cert_pair c hc h3
        subst heq3
        have hA : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
            if occurs (pathSet p ps) 10 v9 c3p
            then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
          rw [if_pos hocc]; exact drop_to_suffix_direct (b_post := 2) p pid ps (by decide) h.2
        exact le_add4_1 hA hnnB hnnC hnnD
      · by_cases h6 : c.length ≤ 6
        · have hmem46 : c ∈ cs46 := List.mem_filter.mpr ⟨hc, decide_eq_true ⟨by omega, h6⟩⟩
          have hB : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
              if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
              then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
            rw [if_pos ⟨c, hmem46, by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 3) p pid ps (by decide) h.2
          exact le_add4_2 hB hnnA hnnC hnnD
        · by_cases h14 : c.length ≤ 14
          · have hmem714 : c ∈ cs714 := List.mem_filter.mpr ⟨hc, decide_eq_true ⟨by omega, h14⟩⟩
            have hC : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
                if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
                then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
              rw [if_pos ⟨c, hmem714, by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 4) p pid ps (by decide) h.2
            exact le_add4_3 hC hnnA hnnB hnnD
          · have hmem15 : c ∈ cs15 := List.mem_filter.mpr ⟨hc, decide_eq_true (by omega)⟩
            have hD : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
                if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
                then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
              rw [if_pos ⟨c, hmem15, by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 6) p pid ps (by decide) h.2
            exact le_add4_4 hD hnnA hnnB hnnC
    · rw [if_neg h]; exact zero_le_add4 hnnA hnnB hnnC hnnD
  have hA_le :
      avgPaths q (fun ps => if occurs (pathSet p ps) 10 v9 c3p
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 2 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      (q.descFactorial 3 : ℚ) * (1 / 2048 : ℚ) ^ 3 * ringMultiValGen q 3 seamRing2Prob (firstHitUnifMeasure 0 7) := by
    have hc3_mem : c3p ∈ trees 9 0 [true, true] := by
      have hnil3 : ([] : Cert) ∈ trees 8 1 [false, false, false, false] := nil_mem_trees_loc 8 1 _ (by decide)
      rw [trees, List.mem_flatMap]
      exact ⟨⟨[0, 1, 2], [false, false, false, false]⟩, mem_row_tt_012, List.mem_map.mpr ⟨[], hnil3, by simp [attach, c3p]⟩⟩
    have hocc := avgPaths_occurs_ring_gen_le (q := q) (t := 0) (v := v9) (k := 9) (b_post := 2)
      p pid (by decide) (by decide) (by decide) (by decide) (by decide) hc3_mem 1 zero_le_one
      seamRing2Prob (firstHitUnifMeasure 0 7) seamRing2Prob_nonneg (firstHitUnifMeasure_nonneg 0 7)
      (fun Gs _ _ => le_of_eq (seamFullProb_ring2_eq Gs))
      (fun u hu E hEpre hEhit Gs hGs_nn hGs_mono => by
        rcases u with ⟨u1, u2⟩
        have hu0 : u1 = 0 := by simp only [c3p, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with h | h | h <;> exact congrArg Prod.fst h
        subst hu0
        have hslot_lt : slot 10 v9 u2 < RING_M := prev_lt _ _
        let u_10 : ℤ := ((slot 10 v9 u2 : ℤ) - (r.index 10 : ℤ)) * (geom.Xinv 10 : ℤ)
        simpa only [mul_one, Nat.add_zero] using single_layer_dom_firstHit_unif p pid (M := 10)
          (b_post := 2) (δ_min := 0) (by decide) (by decide) (by decide) (by decide) u_10 E hEpre
          (fun a hEa => (index_eq_iff_delta_ring (pathOf p a) r (by decide) hslot_lt).mp (hEhit a hEa))
          Gs hGs_nn hGs_mono)
      (ringMultiValGen q 3 seamRing2Prob (firstHitUnifMeasure 0 7)) le_rfl
    simpa only [Nat.add_zero, marginal_zero, mul_one, c3p, List.length_cons, List.length_nil] using hocc
  have hB_le :
      avgPaths q (fun ps => if (∃ c ∈ cs46, 4 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      discount4 q * ((9 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 4 + (7 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 5) *
        ringMultiValGen q 6 seamRing3Prob (firstHitUnifMeasure 2 6) := by
    have hb := avgPaths_cert_bucket_ring_le (q := q) (v := v9) (k := 9) (b_post := 3)
      (δ_min := 2) (m_lo := 4) (m_hi := 6) (xs := [true, true]) p pid (by decide) (by decide) (by decide) (by decide) (by decide)
      wReg (discount4 q) (disc4_nn q) (fun n hn => by rw [hwReg_z]; exact desc4_ordinary_price hq0 hn)
      seamRing3Prob seamRing3Prob_nonneg (fun Gs _ _ => le_of_eq (seamFullProb_ring3_eq Gs))
      seamRing3Prob_le_onP cs46 fun c hc => by
        have ⟨hct, h46⟩ := List.mem_filter.mp hc
        have ⟨h4, h6⟩ := of_decide_eq_true h46
        refine ⟨hct, h4, h6, fun u hu => ?_⟩
        have hd := trees_label_depth_le_length 9 0 [true, true] c hct (by decide) u hu
        simp [active] at hd; omega
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (disc4_nn q))
      (ringMultiValGen_nonneg _ _ seamRing3Prob_nonneg (firstHitUnifMeasure_nonneg _ _)))
    have hsub_ser : series wReg.z cs46 ≤ series wReg.z ((trees 9 0 [true, true]).filter (fun c => decide (4 ≤ c.length))) :=
      series_filter_imp_le wReg.hz _ _ (fun c hc => decide_eq_true (of_decide_eq_true hc).1) (trees 9 0 [true, true])
    have hge4 := series_filter_ge4_pair_le wReg (k := 9) (by decide)
    have hdiff : wReg.c * wReg.a - wReg.z ^ 3 =
        (9 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 4 + (7 / 2 : ℚ) * ((q : ℚ) / 2048) ^ 5 := by
      simp only [wReg, regular, marginal_zero]; ring
    rw [hdiff] at hge4; exact hsub_ser.trans hge4
  have hC_le :
      avgPaths q (fun ps => if (∃ c ∈ cs714, 7 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      descMTailPrice 7 q * ((107 / 500 : ℚ) * (31 / 100)) *
        ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) := by
    have hb := avgPaths_cert_bucket_ring_le (q := q) (v := v9) (k := 9) (b_post := 4)
      (δ_min := 2) (m_lo := 7) (m_hi := 14) (xs := [true, true]) p pid (by decide) (by decide) (by decide) (by decide) (by decide)
      tilted (descMTailPrice 7 q) (descMTailPrice_nonneg 7 q) (fun n hn => descM_long_price_inv2048 hq0 hQ hn)
      (mixTailProb (3 / 1024) 5) (mixTailProb_nonneg (by norm_num) (by norm_num) 5)
      (seamFullProb_suffix_le_mix (b_post := 4) (by decide) (by decide))
      (fun Gs _ hGs_mono => mixTailProb_le_onP Gs hGs_mono)
      cs714 fun c hc => by
        have ⟨hct, h714⟩ := List.mem_filter.mp hc
        have ⟨h7, h14⟩ := of_decide_eq_true h714
        refine ⟨hct, h7, h14, fun u hu => ?_⟩
        have hu_bd := (label_bounds_gen 9 0 2 [true, true] (by simp) c hct).2 u hu; omega
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 7 q))
      (ringMultiValGen_nonneg _ _ (mixTailProb_nonneg (by norm_num) (by norm_num) 5) (firstHitUnifMeasure_nonneg _ _)))
    have htr := trees_le tilted 9 0 [true, true]
    have hwt : weight tilted false [true, true] = (107 / 500 : ℚ) * (31 / 100) := by simp [weight, unitCost, tilted]
    rw [hwt] at htr; exact (series_filter_le tilted.hz _ _).trans htr
  have hD_le :
      avgPaths q (fun ps => if (∃ c ∈ cs15, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 v9 c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      descMTailPrice 15 q * ((107 / 500 : ℚ) * (31 / 100)) * ringMultiValMix (3 / 1024) 3 q := by
    have hb := avgPaths_cert_tail_mix6_le (q := q) (v := v9) (k := 9) (m_lo := 15) (xs := [true, true])
      p pid hq0 hQ le_rfl (by decide) cs15 fun c hc => (List.mem_filter.mp hc).1
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 15 q))
      (ringMultiValMix_nonneg (by norm_num) (by norm_num) 3 q))
    have htr := trees_le tilted 9 0 [true, true]
    have hwt : weight tilted false [true, true] = (107 / 500 : ℚ) * (31 / 100) := by simp [weight, unitCost, tilted]
    rw [hwt] at htr; exact (series_filter_le tilted.hz _ _).trans htr
  calc avgPaths q (fun ps =>
          if ready (pathSet p ps) 9 10 v9 0 [true, true] ∧ ¬ hasRingComb p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0)
      ≤ _ := avgPaths_mono q hsplit3
    _ = _ := by rw [avgPaths_add, avgPaths_add, avgPaths_add]
    _ ≤ _ := add_le_add (add_le_add (add_le_add hA_le hB_le) hC_le) hD_le

open Classical in
private theorem quad_i_pointwise_split {q : ℕ} (p : Pos) (pid : PathID) (i : Fin 8)
    (hw3 : 2 ^ (10 - (i.val + 1)) * (pathOf p pid).sibling i.val + 3 < RING_M)
    (cs58 cs914 cs15q cs1015 cs16 : List Cert)
    (h58 : ∀ c, c ∈ trees 8 0 [true, true, true, true] → 5 ≤ c.length → c.length ≤ 8 → c ∈ cs58)
    (h914 : ∀ c, c ∈ trees 8 0 [true, true, true, true] → 9 ≤ c.length → c.length ≤ 14 → c ∈ cs914)
    (h15q : ∀ c, c ∈ trees 8 0 [true, true, true, true] → 15 ≤ c.length → c ∈ cs15q)
    (h1015 : ∀ c, c ∈ trees 9 0 [true] → 10 ≤ c.length → c.length ≤ 15 → c ∈ cs1015)
    (h16 : ∀ c, c ∈ trees 9 0 [true] → 16 ≤ c.length → c ∈ cs16)
    (ps : Fin q → PathID) :
    (if extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val) ∧
        ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
      then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
    (if (∃ c ∈ cs58, 5 ≤ c.length ∧ occurs (pathSet p ps) 10 (2 ^ (10 - (i.val + 1)) * (pathOf p pid).sibling i.val) c)
      then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
    (if (∃ c ∈ cs914, 9 ≤ c.length ∧ occurs (pathSet p ps) 10 (2 ^ (10 - (i.val + 1)) * (pathOf p pid).sibling i.val) c)
      then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
    (if (∃ c ∈ cs15q, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 (2 ^ (10 - (i.val + 1)) * (pathOf p pid).sibling i.val) c)
      then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
    ∑ j : Fin 4,
      ((if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (2 ^ (10 - (i.val + 1)) * (pathOf p pid).sibling i.val + j.val) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
       (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (2 ^ (10 - (i.val + 1)) * (pathOf p pid).sibling i.val + j.val) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0)) := by
  let r := pathOf p pid
  let l := i.val + 1
  let w := 2 ^ (10 - l) * r.sibling i.val
  have hnnA : 0 ≤ (if (∃ c ∈ cs58, 5 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
      then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
    split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
  have hnnB : 0 ≤ (if (∃ c ∈ cs914, 9 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
      then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
    split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
  have hnnC : 0 ≤ (if (∃ c ∈ cs15q, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
      then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
    split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
  have hnnD : ∀ j : Fin 4, 0 ≤
      ((if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
       (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0)) := fun j =>
    add_nonneg
      (by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl])
      (by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl])
  have hnnDsum : 0 ≤ ∑ j : Fin 4,
      ((if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
       (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0)) :=
    Finset.sum_nonneg fun j _ => hnnD j
  by_cases h : extra (pathSet p ps) l (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
  · rw [if_pos h]
    have hrec9 : ∀ j : Fin 4, recover (pathSet p ps) 9 10 (w + j.val) := fun j => by
      by_contra hnr; exact h.2.2 (Or.inl ⟨i, h.1, j, hnr⟩)
    by_cases hall8 : ∀ j : Fin 4, recover (pathSet p ps) 8 10 (w + j.val)
    · have hq8 := quad_ready_of_extra hw3
        (by simpa only [Fin.val_zero, add_zero] using hall8 0) (hall8 1) (hall8 2) (hall8 3)
      obtain ⟨c, hc, hocc, hlen, _⟩ := actual_tree _ 8 10 w 0 [true, true, true, true] hq8
      have hlen5 : 5 ≤ c.length := hlen (by decide)
      by_cases h8 : c.length ≤ 8
      · have hA : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
            if (∃ c ∈ cs58, 5 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
            then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
          rw [if_pos ⟨c, h58 c hc hlen5 h8, hlen5, hocc⟩]; exact drop_to_suffix_direct (b_post := 3) p pid ps (by decide) h.2.1
        exact le_add4_1 hA hnnB hnnC hnnDsum
      · by_cases h14 : c.length ≤ 14
        · have hB : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
              if (∃ c ∈ cs914, 9 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
              then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
            rw [if_pos ⟨c, h914 c hc (by omega) h14, by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 4) p pid ps (by decide) h.2.1
          exact le_add4_2 hB hnnA hnnC hnnDsum
        · have hC : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
              if (∃ c ∈ cs15q, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
              then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0 := by
            rw [if_pos ⟨c, h15q c hc (by omega), by omega, hocc⟩]; exact drop_to_suffix_direct (b_post := 6) p pid ps (by decide) h.2.1
          exact le_add4_3 hC hnnA hnnB hnnDsum
    · push Not at hall8
      obtain ⟨j0, hj0⟩ := hall8
      have hwj : w + j0.val < RING_M := by have := j0.isLt; dsimp only [w, l, r]; omega
      obtain ⟨c, hc, hocc, _, hlen⟩ := actual_tree _ 9 10 (w + j0.val) 0 [true] ((single_ready hwj 9).mpr (hrec9 j0))
      have hlen10 : 10 ≤ c.length := hlen (by decide) fun h8 => hj0 ((single_ready hwj 8).mp h8)
      have hDj0 : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
          (if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j0.val) c)
            then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
          (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j0.val) c)
            then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
        by_cases h15 : c.length ≤ 15
        · have h4 := drop_to_suffix_direct (b_post := 4) p pid ps (by decide) h.2.1
          have hnn' : 0 ≤ (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j0.val) c)
              then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
            split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
          exact le_add_of_le_of_nonneg (by rw [if_pos ⟨c, h1015 c hc hlen10 h15, hlen10, hocc⟩]; exact h4) hnn'
        · have h6 := drop_to_suffix_direct (b_post := 6) p pid ps (by decide) h.2.1
          have hnn' : 0 ≤ (if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j0.val) c)
              then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) := by
            split_ifs <;> [exact Finset.prod_nonneg fun _ _ => blockPayoffDirect_nonneg p pid ps _; exact le_rfl]
          exact le_add_of_nonneg_of_le hnn' (by rw [if_pos ⟨c, h16 c hc (by omega), by omega, hocc⟩]; exact h6)
      have hsum_ge := hDj0.trans (Finset.single_le_sum (f := fun j : Fin 4 =>
        (if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
        (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0))
        (fun j _ => hnnD j) (Finset.mem_univ j0))
      exact le_add4_4 hsum_ge hnnA hnnB hnnC
  · rw [if_neg h]; exact zero_le_add4 hnnA hnnB hnnC hnnDsum

open Classical in
private theorem avgPaths_quad_i_weighted_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) (i : Fin 8) :
    avgPaths q (fun ps =>
      if extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val) ∧
         ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
      then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
    regularQuadPrice q 0 * ringMultiValGen q 8 seamRing3Prob (firstHitUnifMeasure 2 6) +
    descMTailPrice 9 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) *
      ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 3 5) +
    descMTailPrice 15 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) * ringMultiValMix (3 / 1024) 3 q +
    4 * (descMTailPrice 10 q * (107 / 500 : ℚ) *
           ringMultiValGen q 15 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
         descMTailPrice 16 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q) := by
  let r := pathOf p pid
  have hq0 : 0 < q := by omega
  let wReg := regular ((q : ℚ) * marginal 0) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn 0))
    (load_le hQ (by decide))
  let l := i.val + 1
  let w := 2 ^ (10 - l) * r.sibling i.val
  have hw3 : w + 3 < RING_M := by
    have hi := r.sibling_lt i.val
    have hwl : width l = 2 ^ (l + 1) := by simp [width, show l ≤ 10 by have := i.isLt; omega]
    rw [show i.val + 1 = l from rfl] at hi; rw [hwl] at hi
    have hmul : 2 ^ (10 - l) * (r.sibling i.val + 1) ≤ 2048 := by
      calc 2 ^ (10 - l) * (r.sibling i.val + 1) ≤ 2 ^ (10 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_left _ hi
        _ = 2 ^ ((10 - l) + (l + 1)) := (pow_add 2 _ _).symm
        _ = 2048 := by rw [show (10 - l) + (l + 1) = 11 by have := i.isLt; omega]; decide
    have hpow4 : 4 ≤ 2 ^ (10 - l) :=
      (show 4 = 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega))
    have hM : RING_M = 2203 := rfl
    dsimp only [w]; nlinarith
  let xs4 : Row := [true, true, true, true]
  let cs58 : List Cert := (trees 8 0 xs4).filter (fun c => decide (5 ≤ c.length ∧ c.length ≤ 8))
  let cs914 : List Cert := (trees 8 0 xs4).filter (fun c => decide (9 ≤ c.length ∧ c.length ≤ 14))
  let cs15q : List Cert := (trees 8 0 xs4).filter (fun c => decide (15 ≤ c.length))
  let cs1015 : List Cert := (trees 9 0 [true]).filter (fun c => decide (10 ≤ c.length ∧ c.length ≤ 15))
  let cs16 : List Cert := (trees 9 0 [true]).filter (fun c => decide (16 ≤ c.length))
  have hsplit4 : ∀ ps : Fin q → PathID,
      (if extra (pathSet p ps) l (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      (if (∃ c ∈ cs58, 5 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs914, 9 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
      (if (∃ c ∈ cs15q, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
      ∑ j : Fin 4,
        ((if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
         (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0)) :=
    quad_i_pointwise_split p pid i hw3 cs58 cs914 cs15q cs1015 cs16
      (fun c hc h5 h8 => List.mem_filter.mpr ⟨hc, decide_eq_true ⟨h5, h8⟩⟩)
      (fun c hc h9 h14 => List.mem_filter.mpr ⟨hc, decide_eq_true ⟨h9, h14⟩⟩)
      (fun c hc h15 => List.mem_filter.mpr ⟨hc, decide_eq_true h15⟩)
      (fun c hc h10 h15 => List.mem_filter.mpr ⟨hc, decide_eq_true ⟨h10, h15⟩⟩)
      (fun c hc h16 => List.mem_filter.mpr ⟨hc, decide_eq_true h16⟩)
  have hA_le :
      avgPaths q (fun ps => if (∃ c ∈ cs58, 5 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 3 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      regularQuadPrice q 0 * ringMultiValGen q 8 seamRing3Prob (firstHitUnifMeasure 2 6) := by
    have hb := avgPaths_cert_bucket_ring_le (q := q) (v := w) (k := 8) (b_post := 3)
      (δ_min := 2) (m_lo := 5) (m_hi := 8) (xs := xs4) p pid (by decide) (by decide) (by decide) (by decide) (by decide)
      wReg (discount5 q) (disc5_nn q) (fun n hn => by
        simpa only [wReg, regular, marginal_zero] using quad_ordinary_price (t := 0) hq0 hn)
      seamRing3Prob seamRing3Prob_nonneg (fun Gs _ _ => le_of_eq (seamFullProb_ring3_eq Gs))
      seamRing3Prob_le_onP cs58 fun c hc => by
        have ⟨hct, h58⟩ := List.mem_filter.mp hc
        have ⟨h5, h8⟩ := of_decide_eq_true h58
        refine ⟨hct, h5, h8, fun u hu => ?_⟩
        have hd := trees_label_depth_le_length 8 0 xs4 c hct (by decide) u hu
        simp [xs4, active] at hd; omega
    refine hb.trans (mul_le_mul_of_nonneg_right ?_
      (ringMultiValGen_nonneg _ _ seamRing3Prob_nonneg (firstHitUnifMeasure_nonneg _ _)))
    have hser : series wReg.z cs58 ≤ weight wReg false xs4 :=
      (series_filter_le wReg.hz _ _).trans (trees_le wReg 8 0 xs4)
    have hwt : discount5 q * weight wReg false xs4 = regularQuadPrice q 0 := by
      simp only [weight, unitCost, xs4, wReg, regular, regularQuadPrice, ↓reduceIte, Bool.false_eq_true]; ring
    rw [← hwt]; exact mul_le_mul_of_nonneg_left hser (disc5_nn q)
  have hB_le :
      avgPaths q (fun ps => if (∃ c ∈ cs914, 9 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      descMTailPrice 9 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) *
        ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 3 5) := by
    have hb := avgPaths_cert_bucket_ring_le (q := q) (v := w) (k := 8) (b_post := 4)
      (δ_min := 3) (m_lo := 9) (m_hi := 14) (xs := xs4) p pid (by decide) (by decide) (by decide) (by decide) (by decide)
      tilted (descMTailPrice 9 q) (descMTailPrice_nonneg 9 q) (fun n hn => descM_long_price_inv2048 hq0 hQ hn)
      (mixTailProb (3 / 1024) 5) (mixTailProb_nonneg (by norm_num) (by norm_num) 5)
      (seamFullProb_suffix_le_mix (b_post := 4) (by decide) (by decide))
      (fun Gs _ hGs_mono => mixTailProb_le_onP Gs hGs_mono)
      cs914 fun c hc => by
        have ⟨hct, h914⟩ := List.mem_filter.mp hc
        have ⟨h9, h14⟩ := of_decide_eq_true h914
        refine ⟨hct, h9, h14, fun u hu => ?_⟩
        have hu_bd := (label_bounds_gen 8 0 4 xs4 (by simp [xs4]) c hct).2 u hu; omega
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 9 q))
      (ringMultiValGen_nonneg _ _ (mixTailProb_nonneg (by norm_num) (by norm_num) 5) (firstHitUnifMeasure_nonneg _ _)))
    have hser : series tilted.z cs914 ≤ weight tilted false xs4 :=
      (series_filter_le tilted.hz _ _).trans (trees_le tilted 8 0 xs4)
    have hwt : weight tilted false xs4 = (107 / 500 : ℚ) * (31 / 100) ^ 3 := by
      simp [weight, unitCost, xs4, tilted]; ring
    rwa [hwt] at hser
  have hC_le :
      avgPaths q (fun ps => if (∃ c ∈ cs15q, 15 ≤ c.length ∧ occurs (pathSet p ps) 10 w c)
        then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0) ≤
      descMTailPrice 15 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) * ringMultiValMix (3 / 1024) 3 q := by
    have hb := avgPaths_cert_tail_mix6_le (q := q) (v := w) (k := 8) (m_lo := 15) (xs := xs4)
      p pid hq0 hQ (by decide) (by decide) cs15q fun c hc => (List.mem_filter.mp hc).1
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 15 q))
      (ringMultiValMix_nonneg (by norm_num) (by norm_num) 3 q))
    have hser : series tilted.z cs15q ≤ weight tilted false xs4 :=
      (series_filter_le tilted.hz _ _).trans (trees_le tilted 8 0 xs4)
    have hwt : weight tilted false xs4 = (107 / 500 : ℚ) * (31 / 100) ^ 3 := by
      simp [weight, unitCost, xs4, tilted]; ring
    rwa [hwt] at hser
  have hD_per : ∀ j : Fin 4,
      avgPaths q (fun ps =>
        (if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
        (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0)) ≤
      descMTailPrice 10 q * (107 / 500 : ℚ) *
        ringMultiValGen q 15 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
      descMTailPrice 16 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q := by
    intro j; rw [avgPaths_add]; refine add_le_add ?_ ?_
    · have hb := avgPaths_cert_bucket_ring_le (q := q) (v := w + j.val) (k := 9) (b_post := 4)
        (δ_min := 2) (m_lo := 10) (m_hi := 15) (xs := [true]) p pid (by decide) (by decide) (by decide) (by decide) (by decide)
        tilted (descMTailPrice 10 q) (descMTailPrice_nonneg 10 q) (fun n hn => descM_long_price_inv2048 hq0 hQ hn)
        (mixTailProb (3 / 1024) 5) (mixTailProb_nonneg (by norm_num) (by norm_num) 5)
        (seamFullProb_suffix_le_mix (b_post := 4) (by decide) (by decide))
        (fun Gs _ hGs_mono => mixTailProb_le_onP Gs hGs_mono)
        cs1015 fun c hc => by
          have ⟨hct, h1015⟩ := List.mem_filter.mp hc
          have ⟨h10, h15⟩ := of_decide_eq_true h1015
          refine ⟨hct, h10, h15, fun u hu => ?_⟩
          have hu_bd := (label_bounds_gen 9 0 1 [true] (by simp) c hct).2 u hu; omega
      refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 10 q))
        (ringMultiValGen_nonneg _ _ (mixTailProb_nonneg (by norm_num) (by norm_num) 5) (firstHitUnifMeasure_nonneg _ _)))
      have htr := trees_le tilted 9 0 [true]
      have hwt : weight tilted false [true] = (107 / 500 : ℚ) := by simp [weight, unitCost, tilted]
      rw [hwt] at htr; exact (series_filter_le tilted.hz _ _).trans htr
    · have hb := avgPaths_cert_tail_mix6_le (q := q) (v := w + j.val) (k := 9) (m_lo := 16) (xs := [true])
        p pid hq0 hQ le_rfl (by decide) cs16 fun c hc => (List.mem_filter.mp hc).1
      refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (descMTailPrice_nonneg 16 q))
        (ringMultiValMix_nonneg (by norm_num) (by norm_num) 3 q))
      have htr := trees_le tilted 9 0 [true]
      have hwt : weight tilted false [true] = (107 / 500 : ℚ) := by simp [weight, unitCost, tilted]
      rw [hwt] at htr; exact (series_filter_le tilted.hz _ _).trans htr
  have hsum4 :
      (∑ j : Fin 4, avgPaths q (fun ps =>
        (if (∃ c ∈ cs1015, 10 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 4 ≤ b.val), blockPayoffDirect p pid ps b else 0) +
        (if (∃ c ∈ cs16, 16 ≤ c.length ∧ occurs (pathSet p ps) 10 (w + j.val) c)
          then ∏ b ∈ Finset.univ.filter (fun b : Fin 10 => 6 ≤ b.val), blockPayoffDirect p pid ps b else 0))) ≤
      4 * (descMTailPrice 10 q * (107 / 500 : ℚ) *
             ringMultiValGen q 15 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
           descMTailPrice 16 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q) := by
    calc _ ≤ ∑ _j : Fin 4, _ := Finset.sum_le_sum fun j _ => hD_per j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc avgPaths q (fun ps =>
          if extra (pathSet p ps) l (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0)
      ≤ _ := avgPaths_mono q hsplit4
    _ = _ := by rw [avgPaths_add, avgPaths_add, avgPaths_add, avgPaths_sum]
    _ ≤ _ := add_le_add (add_le_add (add_le_add hA_le hB_le) hC_le) hsum4

open Classical in
/-- **Master Tight Weighted Prefix Combiner Theorem (`avgPaths_hasPrefixComb_weighted_le`)**:
For ALL `1 ≤ q ≤ 80`, bounds `hasPrefixComb ∧ ¬ hasRingComb ∧ ¬ hasDeepSib` weighted by
`∏ b, blockPayoff p pid ps b` by the `pid`-independent `prefixCombWeightedBound q`. -/
theorem avgPaths_hasPrefixComb_weighted_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
        if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      prefixCombWeightedBound q := by
  let r := pathOf p pid
  have hpt : ∀ ps : Fin q → PathID,
      (if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      (if bothDirect (pathSet p ps) 10 (r.sibling 9)
        then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) +
      (if recover (pathSet p ps) 9 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
          ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      (if ready (pathSet p ps) 9 10 (2 * r.sibling 8) 0 [true, true] ∧ ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      (∑ i : Fin 8,
        if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
    intro ps
    have hnn1 : 0 ≤ (if bothDirect (pathSet p ps) 10 (r.sibling 9)
        then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0) := by
      split_ifs
      · refine Finset.prod_nonneg fun b _ => ?_
        rw [blockPayoffDirectWithBit1_4_eq]; split_ifs
        · exact blockCovExactBit4_nonneg _
        · exact blockCovExact_nonneg _
      · exact le_rfl
    have hnn2 : 0 ≤ (if recover (pathSet p ps) 9 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
        ¬ hasRingComb p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
      split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl]
    have hnn3 : 0 ≤ (if ready (pathSet p ps) 9 10 (2 * r.sibling 8) 0 [true, true] ∧ ¬ hasRingComb p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
      split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl]
    have hnn4 : 0 ≤ ∑ i : Fin 8,
        if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl]
    by_cases hpr : hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
    · rw [if_pos hpr]
      by_cases hlt8 : ∃ i : Fin 8, extra (pathSet p ps) (i.val + 1) (r.sibling i.val)
      · obtain ⟨i0, hi0⟩ := hlt8
        have h4ge : (∏ b : Fin 10, blockPayoff p pid ps b) ≤ ∑ i : Fin 8,
            if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
            then ∏ b : Fin 10, blockPayoff p pid ps b else 0 := by
          calc (∏ b : Fin 10, blockPayoff p pid ps b)
              = if extra (pathSet p ps) (i0.val + 1) (r.sibling i0.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
                then ∏ b : Fin 10, blockPayoff p pid ps b else 0 := (if_pos ⟨hi0, hpr.2.1, hpr.2.2⟩).symm
            _ ≤ _ := Finset.single_le_sum (f := fun i : Fin 8 =>
                  if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
                  then ∏ b : Fin 10, blockPayoff p pid ps b else 0)
                  (fun _ _ => by split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl])
                  (Finset.mem_univ i0)
        exact le_add4_4 h4ge hnn1 hnn2 hnn3
      · by_cases he9 : extra (pathSet p ps) 9 (r.sibling 8)
        · have hrec9 : recover (pathSet p ps) 9 10 (2 * r.sibling 8) ∧
              recover (pathSet p ps) 9 10 (2 * r.sibling 8 + 1) := by
            by_contra hnot; apply hpr.2.2
            right; left; refine ⟨he9, ?_⟩
            by_cases h0 : recover (pathSet p ps) 9 10 (2 * r.sibling 8)
            · exact Or.inr fun h1 => hnot ⟨h0, h1⟩
            · exact Or.inl h0
          have hw9 : 2 * r.sibling 8 + 1 < RING_M := by
            have := prefix_layer10_pair_lt_ringM (l := 9) (by decide) (r.sibling_lt 8)
            simpa only [show 10 - 9 = 1 by decide, pow_one] using this
          have hrdy9 : ready (pathSet p ps) 9 10 (2 * r.sibling 8) 0 [true, true] :=
            pair_ready_of_recover hw9 hrec9.1 hrec9.2
          have h3ge : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
              if ready (pathSet p ps) 9 10 (2 * r.sibling 8) 0 [true, true] ∧ ¬ hasRingComb p pid ps
              then ∏ b : Fin 10, blockPayoff p pid ps b else 0 := by rw [if_pos ⟨hrdy9, hpr.2.1⟩]
          exact le_add4_3 h3ge hnn1 hnn2 hnn4
        · have he10 : extra (pathSet p ps) 10 (r.sibling 9) := by
            obtain ⟨i, hi⟩ := hpr.1
            by_cases h8 : i.val < 8
            · exact (hlt8 ⟨⟨i.val, h8⟩, hi⟩).elim
            · by_cases h9 : i.val = 8
              · rw [h9] at hi; exact (he9 hi).elim
              · have h9' : i.val = 9 := by have := i.isLt; omega
                simpa only [h9'] using hi
          by_cases hbd : bothDirect (pathSet p ps) 10 (r.sibling 9)
          · have hprod_eq : (∏ b : Fin 10, blockPayoff p pid ps b) =
                ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b := by
              refine Finset.prod_congr rfl fun b _ => ?_
              have hmc_eq : mcOf p pid ps b = mcDirectWithBit1_4 p pid ps b := by
                funext u; rw [mcOf_eq_mcDirect_or_combMaskAt]
                unfold mcDirectWithBit1_4 combMaskAt; apply Bool.eq_iff_iff.mpr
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
                          · exfalso; apply hpr.2.1
                            exact ⟨⟨5 * b.val + u.val - 10, by omega⟩, by
                              simpa only [show 11 + (5 * b.val + u.val - 10) = 5 * b.val + u.val + 1 by omega,
                                show 10 + (5 * b.val + u.val - 10) = 5 * b.val + u.val by omega] using hex⟩
                          · have h48 : 5 * b.val + u.val = 48 := by omega
                            rw [h48] at hex; exact (not_extra_49 (pathSet p ps) (r.sibling 48) hex).elim
                · rintro (hdir | ⟨hb1, hu4⟩)
                  · exact Or.inl hdir
                  · right; rw [hb1, hu4]; exact ⟨by decide, he10⟩
              unfold blockPayoff blockPayoffDirectWithBit1_4; rw [hmc_eq]
            have h1ge : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
                if bothDirect (pathSet p ps) 10 (r.sibling 9)
                then ∏ b : Fin 10, blockPayoffDirectWithBit1_4 p pid ps b else 0 := by
              rw [if_pos hbd, ← hprod_eq]
            exact le_add4_1 h1ge hnn2 hnn3 hnn4
          · have hrec10 : recover (pathSet p ps) 9 10 (r.sibling 9) := by
              by_contra hnr10; apply hpr.2.2; right; right
              exact ⟨⟨0, by decide⟩, by simpa using he10, by simpa using hnr10⟩
            have h2ge : (∏ b : Fin 10, blockPayoff p pid ps b) ≤
                if recover (pathSet p ps) 9 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
                   ¬ hasRingComb p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0 := by
              rw [if_pos ⟨hrec10, hbd, hpr.2.1⟩]
            exact le_add4_2 h2ge hnn1 hnn3 hnn4
    · rw [if_neg hpr]; exact zero_le_add4 hnn1 hnn2 hnn3 hnn4
  have hT1 := avgPaths_layer10_bothDirect_le (q := q) p pid
  have hT2 := avgPaths_l10_cascade_weighted_le (q := q) p pid hq hQ
  have hT3 := avgPaths_l9_pair_weighted_le (q := q) p pid hq hQ
  have hT4 :
      (∑ i : Fin 8, avgPaths q (fun ps =>
        if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0)) ≤
      8 * (regularQuadPrice q 0 * ringMultiValGen q 8 seamRing3Prob (firstHitUnifMeasure 2 6) +
           descMTailPrice 9 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) *
             ringMultiValGen q 14 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 3 5) +
           descMTailPrice 15 q * ((107 / 500 : ℚ) * (31 / 100) ^ 3) * ringMultiValMix (3 / 1024) 3 q +
           4 * (descMTailPrice 10 q * (107 / 500 : ℚ) *
                  ringMultiValGen q 15 (mixTailProb (3 / 1024) 5) (firstHitUnifMeasure 2 5) +
                descMTailPrice 16 q * (107 / 500 : ℚ) * ringMultiValMix (3 / 1024) 3 q)) := by
    calc _ ≤ ∑ _i : Fin 8, _ := Finset.sum_le_sum fun i _ => avgPaths_quad_i_weighted_le p pid hq hQ i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc avgPaths q (fun ps =>
          if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0)
      ≤ _ := avgPaths_mono q hpt
    _ = _ := by rw [avgPaths_add, avgPaths_add, avgPaths_add, avgPaths_sum]
    _ ≤ prefixCombWeightedBound q := by
        unfold prefixCombWeightedBound
        exact add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4

/-! ### Section 5. Per-Block Ring Combiner Domination (`avgPaths_hasRingComb_le`) -/

/-! #### 5a. Marked Single-Donor Renewal Chain (`chainMarksEval` & `single_fullTrace_marks_dom`) -/

/-- Exact pointwise upper hazard schedule for marked single-donor ring transitions
(`0` on cooldown/ON_0 states, exact `w1aHi/w1bHi/w2lHi/w2Hi/hFAR` on active states, `hMAX` on `.C4_2/.MAX/.ON_P`). -/
def hitHaz (u : Fin 5) : StepState → ℚ
  | .C2_0a      => 0
  | .C2_0b      => 0
  | .C4_0       => 0
  | .ofR .S1_a  => 0
  | .ofR .S1_b  => 0
  | .ofR .C4_1  => 0
  | .ofR .ON_0  => 0
  | .ofR .W1_a  => w1aHi u
  | .ofR .W1_b  => w1bHi u
  | .ofR .W2L   => w2lHi u
  | .ofR .W2    => w2Hi u
  | .ofR .FAR   => hFAR
  | .ofR .C4_2  => hMAX
  | .ofR .MAX   => hMAX
  | .ofR .ON_P  => hMAX
  | _           => hMAX

theorem hitHaz_nonneg (u : Fin 5) (st : StepState) : 0 ≤ hitHaz u st := by
  cases st with
  | ofR r =>
    cases r <;> fin_cases u <;>
      norm_num [hitHaz, w1aHi, w1bHi, w2lHi, w2Hi, hFAR, hW2, hW10, hMAX]
  | _ => norm_num [hitHaz, hMAX]

theorem hitHaz_le_hMAX (u : Fin 5) (st : StepState) : hitHaz u st ≤ hMAX := by
  cases st with
  | ofR r =>
    cases r <;> fin_cases u <;>
      norm_num [hitHaz, w1aHi, w1bHi, w2lHi, w2Hi, hFAR, hW2, hW10, hMAX]
  | _ => norm_num [hitHaz, hMAX]

private theorem two_mul_hMAX_le_one : (2 : ℚ) * hMAX ≤ 1 := by
  norm_num [hMAX]

private theorem realHazard_le_hW2_m {wide : Bool} {d : ℕ} (hd : 11 ≤ d) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hW2 := by
  rw [hW2_eq_champ]
  apply rate_mono
  cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
    split_ifs <;> first | omega | decide

private theorem realHazard_le_hW10_m {wide : Bool} {d : ℕ} (hd : 10 ≤ d) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hW10 := by
  rw [hW10_eq_champ]
  apply rate_mono
  cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
    split_ifs <;> first | omega | decide

private theorem realHazard_le_hW10_c2_m (d : ℕ) :
    Closure.rate (realHazard champHazardParams (.rC2 d)) ≤ hW10 := by
  rw [hW10_eq_champ]
  exact rate_mono (realHazard_rC2_le_hW10 champHazardParams d)

private theorem realHazard_le_hFAR_m {wide : Bool} {d : ℕ} (hd : 15 ≤ d) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hFAR := by
  rw [hFAR_eq_champ]
  apply rate_mono
  cases wide <;> simp only [age, Bool.false_eq_true, if_false, if_true, realHazard] <;>
    split_ifs <;> first | omega | decide

private theorem realHazard_le_hMAX_m (wide : Bool) (d : ℕ) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hMAX := by
  rw [hMAX_eq_champ]
  exact rate_mono (realHazard_bounds champHazardParams (age wide d)).2

private theorem realHazard_zero_c2_m {d : ℕ} (hd : d ≤ 9) :
    Closure.rate (realHazard champHazardParams (.rC2 d)) = 0 := by
  simp [realHazard, hd, Closure.rate, GateC.Renewal.Q.zero, GateC.Renewal.Q.ofNat]

private theorem realHazard_zero_c4_m {d : ℕ} (hd : d ≤ 8) :
    Closure.rate (realHazard champHazardParams (.rC4 d)) = 0 := by
  simp [realHazard, hd, Closure.rate, GateC.Renewal.Q.zero, GateC.Renewal.Q.ofNat]

theorem offDom_realHazard_le_hitHaz {wide : Bool} {d : ℕ} {u : Fin 5} {st : StepState}
    (hdom : offDom wide d u st) :
    Closure.rate (realHazard champHazardParams (age wide d)) ≤ hitHaz u st := by
  cases st with
  | C2_0a => obtain ⟨rfl, hd⟩ := hdom; rw [age, if_neg Bool.false_ne_true, realHazard_zero_c2_m (by omega)]; rfl
  | C2_0b => obtain ⟨rfl, hd⟩ := hdom; rw [age, if_neg Bool.false_ne_true, realHazard_zero_c2_m (by omega)]; rfl
  | C4_0  => obtain ⟨rfl, hd⟩ := hdom; rw [age, if_pos rfl, realHazard_zero_c4_m (by omega)]; rfl
  | C2_W | C4_IN => exact False.elim hdom
  | ofR r =>
    cases r with
    | S1_a => obtain ⟨rfl, hd⟩ := hdom; rw [age, if_neg Bool.false_ne_true, realHazard_zero_c2_m (by omega)]; rfl
    | S1_b => obtain ⟨rfl, _, hd⟩ := hdom; rw [age, if_neg Bool.false_ne_true, realHazard_zero_c2_m (by omega)]; rfl
    | C4_1 => obtain ⟨rfl, _, hd⟩ := hdom; rw [age, if_pos rfl, realHazard_zero_c4_m (by omega)]; rfl
    | W1_a =>
      obtain ⟨rfl, hd⟩ := hdom
      rcases u with ⟨u, hu⟩; interval_cases u <;> simp only [hitHaz, w1aHi, age, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      · rw [realHazard_zero_c2_m (by omega)]
      · exact realHazard_le_hW10_c2_m d
      · exact realHazard_le_hW2_m (wide := false) (by omega)
      · exact realHazard_le_hW2_m (wide := false) (by omega)
      · exact realHazard_le_hW2_m (wide := false) (by omega)
    | W1_b =>
      obtain ⟨rfl, _, hd2⟩ := hdom
      rcases u with ⟨u, hu⟩; interval_cases u <;> simp only [hitHaz, w1bHi, age, Bool.false_eq_true, ↓reduceIte] at hd2 ⊢
      · rw [realHazard_zero_c2_m (by omega)]
      · rw [realHazard_zero_c2_m (by omega)]
      · exact realHazard_le_hW10_c2_m d
      · exact realHazard_le_hW10_c2_m d
      · exact realHazard_le_hW10_c2_m d
    | W2L =>
      dsimp only [offDom] at hdom
      rcases u with ⟨u, hu⟩; interval_cases u <;> simp only [hitHaz, w2lHi] at hdom ⊢
      · exact realHazard_le_hW2_m (by omega)
      · exact realHazard_le_hW2_m (by omega)
      · exact realHazard_le_hW2_m (by omega)
      · exact realHazard_le_hW2_m (by omega)
      · exact realHazard_le_hFAR_m (by omega)
    | W2 =>
      dsimp only [offDom] at hdom
      rcases u with ⟨u, hu⟩; interval_cases u <;> simp only [hitHaz, w2Hi] at hdom ⊢
      · exact realHazard_le_hW10_m (by omega)
      · exact realHazard_le_hW2_m (by omega)
      · exact realHazard_le_hW2_m (by omega)
      · exact realHazard_le_hW2_m (by omega)
      · exact realHazard_le_hW2_m (by omega)
    | FAR => exact realHazard_le_hFAR_m hdom
    | C4_2 => exact realHazard_le_hMAX_m wide d
    | ON_0 | ON_W | S1_W | W1_W | MAX | ON_P | ADJ1 | C4_1W => exact False.elim hdom

/-- Predicate identifying the 13 off-path `StepState`s closed under `nextStepState` and dominated by `.ofR .MAX`. -/
def isOffStep : StepState → Prop
  | .C2_0a | .C2_0b | .C4_0 => True
  | .ofR .S1_a | .ofR .S1_b | .ofR .C4_1 | .ofR .W1_a | .ofR .W1_b
  | .ofR .W2L | .ofR .W2 | .ofR .FAR | .ofR .C4_2 | .ofR .MAX => True
  | _ => False

theorem isOffStep_nextStepState (u : Fin 5) {st : StepState} (h : isOffStep st) :
    isOffStep (nextStepState u st) := by
  cases st with
  | C2_0a | C2_0b | C4_0 => fin_cases u <;> simp [nextStepState, endState, isOffStep]
  | ofR r =>
    cases r <;> first | exact False.elim h | (fin_cases u <;> simp [nextStepState, endState, isOffStep])
  | C2_W | C4_IN => exact False.elim h

theorem offDom_imp_isOffStep {wide : Bool} {d : ℕ} {u : Fin 5} {st : StepState}
    (h : offDom wide d u st) : isOffStep st := by
  cases st with
  | C2_0a | C2_0b | C4_0 => trivial
  | C2_W | C4_IN => exact False.elim h
  | ofR r => cases r <;> first | exact False.elim h | trivial

theorem isOffStep_bktOf (u : Fin 5) : isOffStep (bktOf u) := by
  fin_cases u <;> simp [bktOf, isOffStep]

theorem isOffStep_reset3State (u : Fin 5) : isOffStep (reset3State u) := by
  fin_cases u <;> simp [reset3State, isOffStep]

theorem isOffStep_isOn_false {st : StepState} (h : isOffStep st) : isOn st = false := by
  cases st with
  | C2_0a | C2_0b | C4_0 => rfl
  | C2_W | C4_IN => exact False.elim h
  | ofR r => cases r <;> first | exact False.elim h | rfl

/-- Exact unmarked 1-step operator (`collapseEval (hitHaz u st) st` on off states; exact total mass `1`). -/
def stepUnmarkedEval (u : Fin 5) (st : StepState) (F : StepState → Bool → Bool → ℚ) : ℚ :=
  match st with
  | .ofR .ON_0 => (1 / 2) * F (.ofR .ON_0) false true + (1 / 2) * F (bktOf u) true false
  | .ofR .ON_P => (1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false
  | _ => collapseEval (hitHaz u st) st F

/-- Exact marked 1-step operator (`hit3 = false` for `δ = ±1`, `hit3 = true` for `δ = ±3`; `0` on `ON_0`). -/
def stepMarkedEval (u : Fin 5) (st : StepState) (hit3 : Bool) (F : StepState → Bool → Bool → ℚ) : ℚ :=
  match st with
  | .ofR .ON_0 => 0
  | _ =>
    let h := hitHaz u st
    if hit3 then h * F (reset3State u) false false
    else h * ((1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false)

/-- Boundary factorization identity at `u = 0` (`l = 5*(b + 1)`):
a mark at `u = 0` factors cleanly as `hitHaz 0 (.ofR s)` times an unmarked step from `.ON_P` (for `±1`)
or `.C4_1` (for `±3`). -/
theorem stepMarkedEval_zero_eq (s : RState) (hit3 : Bool) (F : StepState → Bool → Bool → ℚ) :
    stepMarkedEval 0 (.ofR s) hit3 F =
      hitHaz 0 (.ofR s) *
        stepUnmarkedEval 0 (if hit3 then .ofR .C4_1 else .ofR .ON_P) F := by
  cases s <;> cases hit3 <;>
    simp [stepMarkedEval, stepUnmarkedEval, hitHaz, reset3State, collapseEval]

/-- Multi-step marked single-donor renewal chain evaluator over `rem` steps with per-step mark
`mk : Fin rem → Option Bool` (`none` = unmarked, `some false` = `±1`, `some true` = `±3`). -/
def chainMarksEval : (rem : ℕ) → Fin 5 → (Fin rem → Option Bool) → StepState →
    ((Fin rem → Bool × Bool) → StepState → ℚ) → ℚ
  | 0, _, _, st, G => G Fin.elim0 st
  | rem + 1, u, mk, st, G =>
      let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
        chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u st')
          (fun rest stF => G (Fin.cons (mc, mw) rest) stF)
      match mk 0 with
      | none => stepUnmarkedEval u st F
      | some hit3 => stepMarkedEval u st hit3 F

theorem chainMarksEval_cast {n m : ℕ} (h : n = m) (u : Fin 5) (mk1 : Fin n → Option Bool)
    (mk2 : Fin m → Option Bool) (hmk : ∀ i : Fin n, mk1 i = mk2 ⟨i.val, h ▸ i.isLt⟩)
    (st : StepState)
    (G1 : (Fin n → Bool × Bool) → StepState → ℚ)
    (G2 : (Fin m → Bool × Bool) → StepState → ℚ)
    (hG : ∀ tr stF, G1 tr stF = G2 (fun i => tr ⟨i.val, h.symm ▸ i.isLt⟩) stF) :
    chainMarksEval n u mk1 st G1 = chainMarksEval m u mk2 st G2 := by
  subst h
  have hmk' : mk1 = mk2 := funext hmk
  have hG' : G1 = G2 := funext fun tr => funext fun stF => hG tr stF
  rw [hmk', hG']

private theorem stepUnmarkedEval_nonneg (u : Fin 5) (st : StepState)
    {F : StepState → Bool → Bool → ℚ} (hF : ∀ s a b, 0 ≤ F s a b) :
    0 ≤ stepUnmarkedEval u st F := by
  have hh_nn := hitHaz_nonneg u st
  have hh_le := (hitHaz_le_hMAX u st).trans (by norm_num [hMAX] : hMAX ≤ 1 / 2)
  have hcol : 0 ≤ collapseEval (hitHaz u st) st F := by
    unfold collapseEval
    have h1 := hF (.ofR .ON_P) false false
    have h2 := hF (.ofR .MAX) false false
    have h3 := hF (.ofR .MAX) true false
    have h4 := hF (.ofR .MAX) false true
    have h5 := hF st false false
    nlinarith
  cases st with
  | ofR r =>
    cases r <;> first | exact hcol | (simp only [stepUnmarkedEval]; linarith [hF (.ofR .ON_0) false true, hF (bktOf u) true false, hF (.ofR .ON_P) false true, hF (.ofR .MAX) true false])
  | _ => exact hcol

private theorem stepMarkedEval_nonneg (u : Fin 5) (st : StepState) (hit3 : Bool)
    {F : StepState → Bool → Bool → ℚ} (hF : ∀ s a b, 0 ≤ F s a b) :
    0 ≤ stepMarkedEval u st hit3 F := by
  have hh_nn := hitHaz_nonneg u st
  have hbody : 0 ≤ (if hit3 then hitHaz u st * F (reset3State u) false false
      else hitHaz u st * ((1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false)) := by
    cases hit3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_nonneg hh_nn (by linarith [hF (.ofR .ON_P) false true, hF (.ofR .MAX) true false])
    · simp only [↓reduceIte]
      exact mul_nonneg hh_nn (hF (reset3State u) false false)
  cases st with
  | ofR r => cases r <;> first | exact le_rfl | exact hbody
  | _ => exact hbody

theorem chainMarksEval_nonneg : ∀ (rem : ℕ) (u : Fin 5) (mk : Fin rem → Option Bool)
    (st : StepState) (G : (Fin rem → Bool × Bool) → StepState → ℚ),
    (∀ tr stF, 0 ≤ G tr stF) → 0 ≤ chainMarksEval rem u mk st G
  | 0, _, _, st, G, hG => hG Fin.elim0 st
  | rem + 1, u, mk, st, G, hG => by
      dsimp only [chainMarksEval]
      have hF : ∀ s a b, 0 ≤ chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
          (fun rest stF => G (Fin.cons (a, b) rest) stF) :=
        fun s a b => chainMarksEval_nonneg rem _ _ _ _ fun _ _ => hG _ _
      cases mk 0 with
      | none => exact stepUnmarkedEval_nonneg u st hF
      | some hit3 => exact stepMarkedEval_nonneg u st hit3 hF

private theorem stepUnmarkedEval_mono_fun (u : Fin 5) (st : StepState)
    {F1 F2 : StepState → Bool → Bool → ℚ} (hF : ∀ s a b, F1 s a b ≤ F2 s a b) :
    stepUnmarkedEval u st F1 ≤ stepUnmarkedEval u st F2 := by
  have hh_nn := hitHaz_nonneg u st
  have hh_le := (hitHaz_le_hMAX u st).trans (by norm_num [hMAX] : hMAX ≤ 1 / 2)
  have hcol : collapseEval (hitHaz u st) st F1 ≤ collapseEval (hitHaz u st) st F2 := by
    unfold collapseEval
    have h1 := hF (.ofR .ON_P) false false
    have h2 := hF (.ofR .MAX) false false
    have h3 := hF (.ofR .MAX) true false
    have h4 := hF (.ofR .MAX) false true
    have h5 := hF st false false
    nlinarith
  cases st with
  | ofR r =>
    cases r <;> first | exact hcol | (simp only [stepUnmarkedEval]; linarith [hF (.ofR .ON_0) false true, hF (bktOf u) true false, hF (.ofR .ON_P) false true, hF (.ofR .MAX) true false])
  | _ => exact hcol

private theorem stepMarkedEval_mono_fun (u : Fin 5) (st : StepState) (hit3 : Bool)
    {F1 F2 : StepState → Bool → Bool → ℚ} (hF : ∀ s a b, F1 s a b ≤ F2 s a b) :
    stepMarkedEval u st hit3 F1 ≤ stepMarkedEval u st hit3 F2 := by
  have hh_nn := hitHaz_nonneg u st
  have hbody : (if hit3 then hitHaz u st * F1 (reset3State u) false false
      else hitHaz u st * ((1 / 2) * F1 (.ofR .ON_P) false true + (1 / 2) * F1 (.ofR .MAX) true false)) ≤
      (if hit3 then hitHaz u st * F2 (reset3State u) false false
      else hitHaz u st * ((1 / 2) * F2 (.ofR .ON_P) false true + (1 / 2) * F2 (.ofR .MAX) true false)) := by
    cases hit3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (by linarith [hF (.ofR .ON_P) false true, hF (.ofR .MAX) true false]) hh_nn
    · simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hF (reset3State u) false false) hh_nn
  cases st with
  | ofR r => cases r <;> first | exact le_rfl | exact hbody
  | _ => exact hbody

theorem chainMarksEval_mono_fun : ∀ (rem : ℕ) (u : Fin 5) (mk : Fin rem → Option Bool)
    (st : StepState) {G1 G2 : (Fin rem → Bool × Bool) → StepState → ℚ},
    (∀ tr stF, G1 tr stF ≤ G2 tr stF) →
    chainMarksEval rem u mk st G1 ≤ chainMarksEval rem u mk st G2
  | 0, _, _, st, _, _, hG => hG Fin.elim0 st
  | rem + 1, u, mk, st, G1, G2, hG => by
      dsimp only [chainMarksEval]
      have hF : ∀ s a b,
          chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
            (fun rest stF => G1 (Fin.cons (a, b) rest) stF) ≤
          chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
            (fun rest stF => G2 (Fin.cons (a, b) rest) stF) :=
        fun s a b => chainMarksEval_mono_fun rem _ _ _ fun _ _ => hG _ _
      cases mk 0 with
      | none => exact stepUnmarkedEval_mono_fun u st hF
      | some hit3 => exact stepMarkedEval_mono_fun u st hit3 hF

theorem chainMarksEval_add : ∀ (rem : ℕ) (u : Fin 5) (mk : Fin rem → Option Bool)
    (st : StepState) (G1 G2 : (Fin rem → Bool × Bool) → StepState → ℚ),
    chainMarksEval rem u mk st (fun tr stF => G1 tr stF + G2 tr stF) =
      chainMarksEval rem u mk st G1 + chainMarksEval rem u mk st G2
  | 0, _, _, _, _, _ => rfl
  | rem + 1, u, mk, st, G1, G2 => by
      dsimp only [chainMarksEval]
      have hF : ∀ s a b,
          chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
            (fun rest stF => G1 (Fin.cons (a, b) rest) stF + G2 (Fin.cons (a, b) rest) stF) =
          chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
            (fun rest stF => G1 (Fin.cons (a, b) rest) stF) +
          chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
            (fun rest stF => G2 (Fin.cons (a, b) rest) stF) :=
        fun s a b => chainMarksEval_add rem _ _ _ _ _
      cases mk 0 with
      | none =>
        cases st with
        | ofR r => cases r <;> simp only [stepUnmarkedEval, collapseEval, hF] <;> ring
        | _ => simp only [stepUnmarkedEval, collapseEval, hF]; ring
      | some hit3 =>
        cases st with
        | ofR r => cases r <;> cases hit3 <;> simp only [stepMarkedEval, Bool.false_eq_true, ↓reduceIte, hF] <;> ring
        | _ => cases hit3 <;> simp only [stepMarkedEval, Bool.false_eq_true, ↓reduceIte, hF] <;> ring

theorem chainMarksEval_mul_const : ∀ (rem : ℕ) (u : Fin 5) (mk : Fin rem → Option Bool)
    (st : StepState) (c : ℚ) (G : (Fin rem → Bool × Bool) → StepState → ℚ),
    chainMarksEval rem u mk st (fun tr stF => c * G tr stF) =
      c * chainMarksEval rem u mk st G
  | 0, _, _, _, _, _ => rfl
  | rem + 1, u, mk, st, c, G => by
      dsimp only [chainMarksEval]
      have hF : ∀ s a b,
          chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
            (fun rest stF => c * G (Fin.cons (a, b) rest) stF) =
          c * chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u s)
            (fun rest stF => G (Fin.cons (a, b) rest) stF) :=
        fun s a b => chainMarksEval_mul_const rem _ _ _ c _
      cases mk 0 with
      | none =>
        cases st with
        | ofR r => cases r <;> simp only [stepUnmarkedEval, collapseEval, hF] <;> ring
        | _ => simp only [stepUnmarkedEval, collapseEval, hF]; ring
      | some hit3 =>
        cases st with
        | ofR r => cases r <;> cases hit3 <;> simp only [stepMarkedEval, Bool.false_eq_true, ↓reduceIte, hF] <;> ring
        | _ => cases hit3 <;> simp only [stepMarkedEval, Bool.false_eq_true, ↓reduceIte, hF] <;> ring

theorem chainMarksEval_zero : ∀ (rem : ℕ) (u : Fin 5) (mk : Fin rem → Option Bool) (st : StepState),
    chainMarksEval rem u mk st (fun _ _ => 0) = 0 := fun rem u mk st => by
  have h := chainMarksEval_mul_const rem u mk st 0 (fun _ _ => 0)
  simpa using h

theorem chainMarksEval_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (rem : ℕ) (u : Fin 5)
    (mk : Fin rem → Option Bool) (st : StepState)
    (G : ι → (Fin rem → Bool × Bool) → StepState → ℚ) :
    chainMarksEval rem u mk st (fun tr stF => ∑ i ∈ s, G i tr stF) =
      ∑ i ∈ s, chainMarksEval rem u mk st (G i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, chainMarksEval_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [chainMarksEval_add, ih]

/-- Core 3-inequality monotonicity invariant preserved by `chainMarksEval` at EVERY layer
(marked or unmarked): `isOffStep st ≤ MAX ≤ ON_P` and `ON_0 ≤ ON_P`. -/
theorem chainMarksEval_le_max_onP :
    ∀ (rem : ℕ) (u : Fin 5) (mk : Fin rem → Option Bool)
      (G : (Fin rem → Bool × Bool) → Bool → ℚ), MonoG rem G →
      (∀ st, isOffStep st →
        chainMarksEval rem u mk st (fun tr stF => G tr (isOn stF)) ≤
        chainMarksEval rem u mk (.ofR .MAX) (fun tr stF => G tr (isOn stF))) ∧
      (chainMarksEval rem u mk (.ofR .MAX) (fun tr stF => G tr (isOn stF)) ≤
        chainMarksEval rem u mk (.ofR .ON_P) (fun tr stF => G tr (isOn stF))) ∧
      (chainMarksEval rem u mk (.ofR .ON_0) (fun tr stF => G tr (isOn stF)) ≤
        chainMarksEval rem u mk (.ofR .ON_P) (fun tr stF => G tr (isOn stF)))
  | 0, _, _, G, hG => by
      refine ⟨fun st hst => ?_, ?_, ?_⟩
      · simp only [chainMarksEval]; rw [isOffStep_isOn_false hst]; exact le_rfl
      · simp only [chainMarksEval, isOn]; exact hG.2 _ _ false true (traceLe_refl _) (by simp)
      · simp only [chainMarksEval, isOn]; exact le_rfl
  | rem + 1, u, mk, G, hG => by
      let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
        chainMarksEval rem (nextU u) (fun i => mk i.succ) (nextStepState u st')
          (fun rest stF => G (Fin.cons (mc, mw) rest) (isOn stF))
      have hF_nn : ∀ s a b, 0 ≤ F s a b := fun s a b =>
        chainMarksEval_nonneg rem _ _ _ _ fun _ _ => hG.1 _ _
      have hF_mask : ∀ s {a1 a2 b1 b2}, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
          F s a1 b1 ≤ F s a2 b2 := fun s {a1 a2 b1 b2} ha hb =>
        chainMarksEval_mono_fun rem _ _ _ fun rest stF =>
          hG.2 _ _ _ _ (traceLe_cons ⟨ha, hb⟩ (traceLe_refl rest)) id
      have hnext_max : nextStepState u (.ofR .MAX) = .ofR .MAX := by
        unfold nextStepState; split_ifs <;> rfl
      have hnext_onP : nextStepState u (.ofR .ON_P) = .ofR .ON_P := by
        unfold nextStepState; split_ifs <;> rfl
      have hnext_on0 : nextStepState u (.ofR .ON_0) = .ofR .ON_0 := by
        unfold nextStepState; split_ifs <;> rfl
      have hIH := fun a b => chainMarksEval_le_max_onP rem (nextU u) (fun i => mk i.succ)
        (fun rest stF => G (Fin.cons (a, b) rest) stF) (monoG_cons hG a b)
      have hF_off : ∀ s, isOffStep s → ∀ a b, F s a b ≤ F (.ofR .MAX) a b := fun s hs a b => by
        dsimp only [F]; rw [hnext_max]; exact (hIH a b).1 (nextStepState u s) (isOffStep_nextStepState u hs)
      have hF_mP : ∀ a b, F (.ofR .MAX) a b ≤ F (.ofR .ON_P) a b := fun a b => by
        dsimp only [F]; rw [hnext_max, hnext_onP]; exact (hIH a b).2.1
      have hF_0P : ∀ a b, F (.ofR .ON_0) a b ≤ F (.ofR .ON_P) a b := fun a b => by
        dsimp only [F]; rw [hnext_on0, hnext_onP]; exact (hIH a b).2.2
      have hhM_nn : (0 : ℚ) ≤ hMAX := by norm_num [hMAX]
      have hhM_half : hMAX ≤ 1 / 2 := by norm_num [hMAX]
      cases hmk0 : mk 0 with
      | none =>
        have hstep_eq : ∀ st, chainMarksEval (rem + 1) u mk st (fun tr stF => G tr (isOn stF)) =
            stepUnmarkedEval u st F := fun st => by simp only [chainMarksEval, hmk0, F]
        simp_rw [hstep_eq]
        have hmax_eq : stepUnmarkedEval u (.ofR .MAX) F = collapseEval hMAX (.ofR .MAX) F := rfl
        have honP_eq : stepUnmarkedEval u (.ofR .ON_P) F =
            (1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false := rfl
        have hon0_eq : stepUnmarkedEval u (.ofR .ON_0) F =
            (1 / 2) * F (.ofR .ON_0) false true + (1 / 2) * F (bktOf u) true false := rfl
        have hM_P : F (.ofR .MAX) false false ≤ F (.ofR .ON_P) false false := hF_mP false false
        have hM_tf : F (.ofR .MAX) false false ≤ F (.ofR .MAX) true false := hF_mask _ (by simp) id
        have hM_ft : F (.ofR .MAX) false false ≤ F (.ofR .MAX) false true := hF_mask _ id (by simp)
        refine ⟨fun st hst => ?_, ?_, ?_⟩
        · have hst_eq : stepUnmarkedEval u st F = collapseEval (hitHaz u st) st F := by
            cases st with
            | C2_0a | C2_0b | C4_0 => rfl
            | C2_W | C4_IN => exact False.elim hst
            | ofR r => cases r <;> first | exact False.elim hst | rfl
          rw [hst_eq, hmax_eq]
          unfold collapseEval
          have hh_nn := hitHaz_nonneg u st
          have hh_le := hitHaz_le_hMAX u st
          have hst_M := hF_off st hst false false
          nlinarith
        · rw [hmax_eq, honP_eq]
          unfold collapseEval
          have hP_ft : F (.ofR .ON_P) false false ≤ F (.ofR .ON_P) false true := hF_mask _ id (by simp)
          have hM_Pft : F (.ofR .MAX) false true ≤ F (.ofR .ON_P) false true := hF_mP false true
          nlinarith
        · rw [hon0_eq, honP_eq]
          have h1 := hF_0P false true
          have h2 := hF_off (bktOf u) (isOffStep_bktOf u) true false
          linarith
      | some hit3 =>
        have hstep_eq : ∀ st, chainMarksEval (rem + 1) u mk st (fun tr stF => G tr (isOn stF)) =
            stepMarkedEval u st hit3 F := fun st => by simp only [chainMarksEval, hmk0, F]
        simp_rw [hstep_eq]
        have hmax_eq : stepMarkedEval u (.ofR .MAX) hit3 F =
            if hit3 then hMAX * F (reset3State u) false false
            else hMAX * ((1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false) := rfl
        have honP_eq : stepMarkedEval u (.ofR .ON_P) hit3 F =
            if hit3 then hMAX * F (reset3State u) false false
            else hMAX * ((1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false) := rfl
        have hon0_eq : stepMarkedEval u (.ofR .ON_0) hit3 F = 0 := rfl
        have hbody_nn : 0 ≤ (if hit3 then F (reset3State u) false false
            else (1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false) := by
          cases hit3
          · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hF_nn (.ofR .ON_P) false true, hF_nn (.ofR .MAX) true false]
          · simp only [↓reduceIte]; exact hF_nn (reset3State u) false false
        refine ⟨fun st hst => ?_, ?_, ?_⟩
        · have hst_eq : stepMarkedEval u st hit3 F =
              hitHaz u st * (if hit3 then F (reset3State u) false false
                else (1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false) := by
            cases st with
            | C2_0a | C2_0b | C4_0 => cases hit3 <;> rfl
            | C2_W | C4_IN => exact False.elim hst
            | ofR r => cases r <;> first | exact False.elim hst | (cases hit3 <;> rfl)
          rw [hst_eq, hmax_eq]
          have hmax_fac : (if hit3 then hMAX * F (reset3State u) false false
              else hMAX * ((1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false)) =
              hMAX * (if hit3 then F (reset3State u) false false
                else (1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false) := by
            cases hit3 <;> rfl
          rw [hmax_fac]
          exact mul_le_mul_of_nonneg_right (hitHaz_le_hMAX u st) hbody_nn
        · rw [hmax_eq, honP_eq]
        · rw [hon0_eq, honP_eq]
          cases hit3
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact mul_nonneg hhM_nn (by linarith [hF_nn (.ofR .ON_P) false true, hF_nn (.ofR .MAX) true false])
          · simp only [↓reduceIte]; exact mul_nonneg hhM_nn (hF_nn (reset3State u) false false)

/-- Exact target residue at layer `l ≥ 1` for a ring mark (`hit3 = false`: `±1`, `hit3 = true`: `±3`). -/
def markTarget (r : Route) (l : ℕ) (hit3 : Bool) : ℤ :=
  if hit3 then (if r.branch (l - 1) then (-3 : ℤ) else 3)
  else (if r.branch (l - 1) then (-1 : ℤ) else 1)

/-- Event that donor `a` satisfies all marks in `mk : Fin rem → Option Bool` starting at layer `l`. -/
def matchesMarks (p : Pos) (r : Route) (l : ℕ) {rem : ℕ} (mk : Fin rem → Option Bool) (a : PathID) : Prop :=
  ∀ i : Fin rem, ∀ hit3 : Bool, mk i = some hit3 →
    delta (pathOf p a) r (l + i.val) = markTarget r (l + i.val) hit3 % (RING_M : ℤ)

private theorem matchesMarks_zero (p : Pos) (r : Route) (l : ℕ) (mk : Fin 0 → Option Bool) (a : PathID) :
    matchesMarks p r l mk a := fun i => Fin.elim0 i

private theorem matchesMarks_succ_none (p : Pos) (r : Route) (l : ℕ) {rem : ℕ}
    {mk : Fin (rem + 1) → Option Bool} (h0 : mk 0 = none) (a : PathID) :
    matchesMarks p r l mk a ↔ matchesMarks p r (l + 1) (fun i => mk i.succ) a := by
  constructor
  · intro h i hit3 hi
    have h' := h i.succ hit3 hi
    simpa only [Fin.val_succ, show l + (i.val + 1) = (l + 1) + i.val by omega] using h'
  · intro h i hit3 hi
    cases i using Fin.cases with
    | zero => rw [h0] at hi; cases hi
    | succ j =>
      have h' := h j hit3 hi
      simpa only [Fin.val_succ, show (l + 1) + j.val = l + (j.val + 1) by omega] using h'

private theorem matchesMarks_succ_some (p : Pos) (r : Route) (l : ℕ) {rem : ℕ}
    {mk : Fin (rem + 1) → Option Bool} {hit3 : Bool} (h0 : mk 0 = some hit3) (a : PathID) :
    matchesMarks p r l mk a ↔
      delta (pathOf p a) r l = markTarget r l hit3 % (RING_M : ℤ) ∧
      matchesMarks p r (l + 1) (fun i => mk i.succ) a := by
  constructor
  · intro h
    refine ⟨by simpa only [Fin.val_zero, add_zero] using h 0 hit3 h0, fun i ht hi => ?_⟩
    have h' := h i.succ ht hi
    simpa only [Fin.val_succ, show l + (i.val + 1) = (l + 1) + i.val by omega] using h'
  · rintro ⟨hd0, hrest⟩ i ht hi
    cases i using Fin.cases with
    | zero =>
      rw [h0] at hi; cases hi; simpa only [Fin.val_zero, add_zero] using hd0
    | succ j =>
      have h' := hrest j ht hi
      simpa only [Fin.val_succ, show (l + 1) + j.val = l + (j.val + 1) by omega] using h'

private theorem offDom_unmarked_step_le {wide : Bool} {d : ℕ} {u : Fin 5} {st : StepState}
    (hdom : offDom wide d u st)
    (F : StepState → Bool → Bool → ℚ)
    (hF_off : ∀ s, isOffStep s → ∀ a b, F s a b ≤ F (.ofR .MAX) a b)
    (hF_mP : ∀ a b, F (.ofR .MAX) a b ≤ F (.ofR .ON_P) a b)
    (hF_0P : ∀ a b, F (.ofR .ON_0) a b ≤ F (.ofR .ON_P) a b)
    (hF_mask : ∀ s {a1 a2 b1 b2}, (a1 = true → a2 = true) → (b1 = true → b2 = true) → F s a1 b1 ≤ F s a2 b2)
    {z₁ z₂ : ℚ} (hz1_nn : 0 ≤ z₁) (hz1_hi : z₁ ≤ Closure.rate (realHazard champHazardParams (age wide d)))
    (hz2_nn : 0 ≤ z₂) (hz2_hi : z₂ ≤ Closure.rate (realHazard champHazardParams (age wide d))) :
    (z₁ / 2) * F (.ofR .ON_0) false false + (z₁ / 2) * F (bktOf u) false false +
    (z₂ / 2) * F (bktOf u) true false + (z₂ / 2) * F .C4_0 false true +
    (1 - z₁ - z₂) * F st false false ≤
    stepUnmarkedEval u st F := by
  have hst_off := offDom_imp_isOffStep hdom
  have hst_eq : stepUnmarkedEval u st F = collapseEval (hitHaz u st) st F := by
    cases st with
    | C2_0a | C2_0b | C4_0 => rfl
    | C2_W | C4_IN => exact False.elim hdom
    | ofR r => cases r <;> first | exact False.elim hdom | rfl
  rw [hst_eq]
  unfold collapseEval
  have hh_ge1 : z₁ ≤ hitHaz u st := hz1_hi.trans (offDom_realHazard_le_hitHaz hdom)
  have hh_ge2 : z₂ ≤ hitHaz u st := hz2_hi.trans (offDom_realHazard_le_hitHaz hdom)
  have h1 := hF_0P false false
  have h2 := hF_off (bktOf u) (isOffStep_bktOf u) false false
  have h3 := hF_off (bktOf u) (isOffStep_bktOf u) true false
  have h4 := hF_off .C4_0 trivial false true
  have hstM := hF_off st hst_off false false
  have hMP := hF_mP false false
  have hMtf := hF_mask (.ofR .MAX) (a1 := false) (a2 := true) (b1 := false) (b2 := false) (by simp) id
  have hMft := hF_mask (.ofR .MAX) (a1 := false) (a2 := false) (b1 := false) (b2 := true) id (by simp)
  nlinarith

private theorem markTarget_targets (r : Route) (l : ℕ) : targets (markTarget r l false) := by
  unfold markTarget targets; cases r.branch (l - 1) <;> simp

private theorem markTarget_targets3 (r : Route) (l : ℕ) : targets3 (markTarget r l true) := by
  unfold markTarget targets3; cases r.branch (l - 1) <;> simp

private theorem markTarget_ne_zero (r : Route) (l : ℕ) (hit3 : Bool) :
    markTarget r l hit3 % (RING_M : ℤ) ≠ 0 := by
  unfold markTarget; cases hit3 <;> cases r.branch (l - 1) <;> decide

private theorem targets3_ne_targets {u : ℤ} (hu : targets3 u) {y : ℤ} (hy : targets y) :
    u % (RING_M : ℤ) ≠ y % (RING_M : ℤ) := by
  rcases hu with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem reset_ite_pm2_m (b : Bool) : reset false (if b then (-2 : ℤ) else 2) := by
  cases b <;> simp [reset]

private theorem reset_ite_mp2_m (b : Bool) : reset false (if b then (2 : ℤ) else -2) := by
  cases b <;> simp [reset]

private theorem reset_ite_pm4_m (b : Bool) : reset true (if b then (-4 : ℤ) else 4) := by
  cases b <;> simp [reset]

private theorem pJoin_same_delta_m (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ))
    (hb : h.branch l = r.branch l) :
    delta h r (l + 1) = (if r.branch l then (2 : ℤ) else -2) % (RING_M : ℤ) := by
  rw [delta_step, hd, bits, bits, hb]
  cases ha : r.branch l
  · simp only [bit, Bool.toNat_false, GateA.PrimeRing.pJoin, Bool.false_eq_true, ↓reduceIte]; decide +kernel
  · simp only [bit, Bool.toNat_true, GateA.PrimeRing.pJoin, ↓reduceIte]; decide +kernel

private theorem other_same_delta_m (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
    (hb : h.branch l = r.branch l) :
    delta h r (l + 1) = (if r.branch l then (-2 : ℤ) else 2) % (RING_M : ℤ) := by
  rw [delta_step, hd, bits, bits, hb]
  cases ha : r.branch l
  · simp only [bit, Bool.not_false, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin, Bool.false_eq_true, ↓reduceIte]; decide +kernel
  · simp only [bit, Bool.not_true, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin, ↓reduceIte]; decide +kernel

private theorem other_diff_delta_m (h r : Route) (l : ℕ)
    (hd : delta h r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ))
    (hb : h.branch l ≠ r.branch l) :
    delta h r (l + 1) = (if r.branch l then (-4 : ℤ) else 4) % (RING_M : ℤ) := by
  rw [delta_step, hd, bits, bits]
  cases ha : r.branch l <;> cases hc : h.branch l
  · exact (hb (hc.trans ha.symm)).elim
  · simp only [bit, Bool.not_false, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin, Bool.false_eq_true, ↓reduceIte]; decide +kernel
  · simp only [bit, Bool.not_true, Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin, ↓reduceIte]; decide +kernel
  · exact (hb (hc.trans ha.symm)).elim

private theorem on_step_diff_delta_m (h r : Route) (l : ℕ)
    (hi : h.index l = r.index l) (hb : h.branch l ≠ r.branch l) :
    delta h r (l + 1) = (if r.branch l then (-2 : ℤ) else 2) % (RING_M : ℤ) := by
  rw [delta_step, (delta_zero h r l).mpr hi]
  cases ha : r.branch l <;> cases hc : h.branch l
  · exact (hb (hc.trans ha.symm)).elim
  · simp only [bits, ha, hc, Bool.false_eq_true, ↓reduceIte]
    exact (by decide +kernel : geom.stepU 0 (bit true) (bit false) = 2 % (RING_M : ℤ))
  · simp only [bits, ha, hc, ↓reduceIte]
    exact (by decide +kernel : geom.stepU 0 (bit false) (bit true) = (-2 : ℤ) % (RING_M : ℤ))
  · exact (hb (hc.trans ha.symm)).elim

private theorem pJoin_targets_m (b : Bool) : targets (GateA.PrimeRing.pJoin (bit b)) := by
  cases b <;> simp [targets, GateA.PrimeRing.pJoin, bit]

private theorem pJoin_ne_other_m (b : Bool) :
    GateA.PrimeRing.pJoin (bit b) % (RING_M : ℤ) ≠
      GateA.PrimeRing.pJoin (bit (!b)) % (RING_M : ℤ) := by
  cases b <;> decide

private theorem alivePath_depends_prefix_m (p : Pos) (r : Route) {l j : ℕ} (hl : l + j < 50)
    (u : ℤ) {a b : PathID}
    (he : (splitPath (l + j + 1) (by omega) a).1 = (splitPath (l + j + 1) (by omega) b).1) :
    alivePath p r l j u a ↔ alivePath p r l j u b := by
  refine forall_congr' fun k => forall_congr' fun hk => not_congr ?_
  have hw : window (l + 1) k (pathOf p a) = window (l + 1) k (pathOf p b) := by
    funext i; exact pathBit_depends_prefix p (l + j + 1) (by omega) he (by omega)
  simp only [atTargetPath, advance, hw]

/-- **Marked Single-Donor Renewal Domination (`single_layer_dom_marks`)**:
Simultaneous `ON`/`OFF` backward induction bounding marked single-donor traces (with arbitrary `±1` / `±3`
marks `mk : Fin rem → Option Bool`) by `chainMarksEval`! -/
theorem single_layer_dom_marks (p : Pos) (r : Route) :
    ∀ (rem : ℕ) (l : ℕ) (_hl : l + rem = 49) (mk : Fin rem → Option Bool)
      (G : (Fin rem → Bool × Bool) → Bool → ℚ) (_hG : MonoG rem G),
      (∀ (E : PathID → Prop),
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (E a ↔ E b)) →
        (∀ a, E a → delta (pathOf p a) r l = 0) →
        pSum (fun a => E a ∧ matchesMarks p r l mk a)
          (fun a => G (remTrace p r a l rem) (termOn p r a)) ≤
          (pCard E : ℚ) *
            chainMarksEval rem (uOf l) mk (.ofR .ON_0) (fun tr stF => G tr (isOn stF))) ∧
      (∀ (l₀ : ℕ) (_hl₀ : l₀ ≤ l) (wide : Bool) (u₀ : ℤ) (_hu₀ : reset wide u₀)
        (_hno3 : wide = true → l = l₀ → ¬ targets3 u₀)
        (E : PathID → Prop),
        (∀ a b, (splitPath (l₀ + 1) (by omega) a).1 = (splitPath (l₀ + 1) (by omega) b).1 → (E a ↔ E b)) →
        (∀ a, E a → delta (pathOf p a) r l₀ = u₀ % (RING_M : ℤ)) →
        ∀ (st : StepState), offDom wide (l - l₀) (uOf l) st →
        pSum (fun a => (E a ∧ alivePath p r l₀ (l - l₀) u₀ a) ∧ matchesMarks p r l mk a)
          (fun a => G (remTrace p r a l rem) (termOn p r a)) ≤
          (pCard (fun a => E a ∧ alivePath p r l₀ (l - l₀) u₀ a) : ℚ) *
            chainMarksEval rem (uOf l) mk st (fun tr stF => G tr (isOn stF))) := by
  intro rem
  induction rem with
  | zero =>
    intro l hl mk G hG
    have hl49 : l = 49 := by omega
    subst hl49
    constructor
    · intro E _ hEon
      simp only [chainMarksEval, isOn]
      have heqv : ∀ a, (E a ∧ matchesMarks p r 49 mk a) ↔ E a := fun a =>
        ⟨And.left, fun h => ⟨h, matchesMarks_zero p r 49 mk a⟩⟩
      rw [pSum_ext _ heqv, pSum_congr (fun a hEa => by
        have hon : (pathOf p a).index 49 = r.index 49 := (delta_zero (pathOf p a) r 49).mp (hEon a hEa)
        rw [remTrace_zero, termOn, decide_eq_true hon]), pSum_const]
    · intro l₀ hl₀ wide u₀ hu₀ _ E _ hEdel st _
      simp only [chainMarksEval]
      have heqv : ∀ a, ((E a ∧ alivePath p r l₀ (49 - l₀) u₀ a) ∧ matchesMarks p r 49 mk a) ↔
          (E a ∧ alivePath p r l₀ (49 - l₀) u₀ a) := fun a =>
        ⟨And.left, fun h => ⟨h, matchesMarks_zero p r 49 mk a⟩⟩
      rw [pSum_ext _ heqv]
      refine pSum_le_const fun a ⟨hEa, hal⟩ => ?_
      have hne := alivePath_ne_zero p r hu₀ a (hEdel a hEa) hal
      rw [Nat.add_sub_of_le hl₀] at hne
      have hidx : (pathOf p a).index 49 ≠ r.index 49 := mt (delta_zero _ _ _).mpr hne
      rw [remTrace_zero, termOn, decide_eq_false hidx]
      exact hG.2 _ _ false (isOn st) (traceLe_refl _) (by simp)
  | succ rem ih =>
    intro l hl mk G hG
    let mk' : Fin rem → Option Bool := fun i => mk i.succ
    let F : StepState → Bool → Bool → ℚ := fun st' mc mw =>
      chainMarksEval rem (uOf (l + 1)) mk' (nextStepState (uOf l) st')
        (fun rest stF => G (Fin.cons (mc, mw) rest) (isOn stF))
    have hF_nn : ∀ s a b, 0 ≤ F s a b := fun s a b =>
      chainMarksEval_nonneg rem _ _ _ _ fun _ _ => hG.1 _ _
    have hF_mask : ∀ s {a1 a2 b1 b2}, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
        F s a1 b1 ≤ F s a2 b2 := fun s {a1 a2 b1 b2} ha hb =>
      chainMarksEval_mono_fun rem _ _ _ fun rest stF =>
        hG.2 _ _ _ _ (traceLe_cons ⟨ha, hb⟩ (traceLe_refl rest)) id
    have hnext_max : nextStepState (uOf l) (.ofR .MAX) = .ofR .MAX := by
      unfold nextStepState; split_ifs <;> rfl
    have hnext_onP : nextStepState (uOf l) (.ofR .ON_P) = .ofR .ON_P := by
      unfold nextStepState; split_ifs <;> rfl
    have hnext_on0 : nextStepState (uOf l) (.ofR .ON_0) = .ofR .ON_0 := by
      unfold nextStepState; split_ifs <;> rfl
    have hF_inv := fun a b => chainMarksEval_le_max_onP rem (uOf (l + 1)) mk'
      (fun rest stF => G (Fin.cons (a, b) rest) stF) (monoG_cons hG a b)
    have hF_off : ∀ s, isOffStep s → ∀ a b, F s a b ≤ F (.ofR .MAX) a b := fun s hs a b => by
      dsimp only [F]; rw [hnext_max]; exact (hF_inv a b).1 (nextStepState (uOf l) s) (isOffStep_nextStepState (uOf l) hs)
    have hF_mP : ∀ a b, F (.ofR .MAX) a b ≤ F (.ofR .ON_P) a b := fun a b => by
      dsimp only [F]; rw [hnext_max, hnext_onP]; exact (hF_inv a b).2.1
    have hF_0P : ∀ a b, F (.ofR .ON_0) a b ≤ F (.ofR .ON_P) a b := fun a b => by
      dsimp only [F]; rw [hnext_on0, hnext_onP]; exact (hF_inv a b).2.2
    have hih_on := fun mc mw => (ih (l + 1) (by omega) mk' _ (monoG_cons hG mc mw)).1
    have hih_off := fun mc mw => (ih (l + 1) (by omega) mk' _ (monoG_cons hG mc mw)).2
    have hprefix_ext : ∀ {m : ℕ} (hm : m ≤ l + 1) (P : PathID → Prop),
        (∀ a b, (splitPath m (by omega) a).1 = (splitPath m (by omega) b).1 → (P a ↔ P b)) →
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (P a ↔ P b)) := by
      intro m hm P hP a b hab
      refine hP a b ?_; apply Fin.ext
      have hval : a.val % 2 ^ (l + 1) = b.val % 2 ^ (l + 1) := congrArg Fin.val hab
      have hpow : 2 ^ m ∣ 2 ^ (l + 1) := Nat.pow_dvd_pow 2 hm
      calc a.val % 2 ^ m = (a.val % 2 ^ (l + 1)) % 2 ^ m := (Nat.mod_mod_of_dvd _ hpow).symm
        _ = (b.val % 2 ^ (l + 1)) % 2 ^ m := by rw [hval]
        _ = b.val % 2 ^ m := Nat.mod_mod_of_dvd _ hpow
    have hprefix_ext2 : ∀ (P : PathID → Prop),
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (P a ↔ P b)) →
        ∀ (c : Bool),
        (∀ a b, (splitPath (l + 2) (by omega) a).1 = (splitPath (l + 2) (by omega) b).1 →
          ((P a ∧ (pathOf p a).branch l = c) ↔ (P b ∧ (pathOf p b).branch l = c))) := by
      intro P hP c a b hab
      have h1 : (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 := by
        apply Fin.ext
        have hval : a.val % 2 ^ (l + 2) = b.val % 2 ^ (l + 2) := congrArg Fin.val hab
        have hpow : 2 ^ (l + 1) ∣ 2 ^ (l + 2) := Nat.pow_dvd_pow 2 (by omega)
        calc a.val % 2 ^ (l + 1) = (a.val % 2 ^ (l + 2)) % 2 ^ (l + 1) := (Nat.mod_mod_of_dvd _ hpow).symm
          _ = (b.val % 2 ^ (l + 2)) % 2 ^ (l + 1) := by rw [hval]
          _ = b.val % 2 ^ (l + 1) := Nat.mod_mod_of_dvd _ hpow
      have hbr := pathOf_branch_depends_prefix p (l + 2) (by omega) hab (l := l) (by omega)
      exact and_congr (hP a b h1) (by rw [hbr])
    -- Helper bounding a single `δ = pJoin` or `δ = other` event `B` using `hih_on`/`hih_off`!
    have hdom_pJoin : ∀ (B : PathID → Prop),
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (B a ↔ B b)) →
        (∀ a, B a → delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bits r l) % (RING_M : ℤ)) →
        pSum (fun a => B a ∧ matchesMarks p r (l + 1) mk' a)
          (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
          (pCard B : ℚ) * ((1 / 2) * F (.ofR .ON_0) false false + (1 / 2) * F (bktOf (uOf l)) false false) := by
      intro B hBpre hBdel
      let Bdiff : PathID → Prop := fun a => B a ∧ (pathOf p a).branch l = !r.branch l
      let Bsame : PathID → Prop := fun a => B a ∧ (pathOf p a).branch l = r.branch l
      have hpart : pSum (fun a => B a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
          pSum (fun a => Bsame a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
          pSum (fun a => Bdiff a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
        rw [pSum_disj2 _ (fun a => (pathOf p a).branch l = r.branch l)]
        congr 1
        · exact pSum_ext _ fun a => by simp only [Bsame]; tauto
        · exact pSum_ext _ fun a => by
            simp only [Bdiff]
            constructor
            · rintro ⟨⟨hB, hm⟩, hne⟩; exact ⟨⟨hB, by revert hne; cases (pathOf p a).branch l <;> cases r.branch l <;> decide⟩, hm⟩
            · rintro ⟨⟨hB, hba⟩, hm⟩; exact ⟨⟨hB, hm⟩, by rw [hba]; cases r.branch l <;> decide⟩
      have hdiff_le : pSum (fun a => Bdiff a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
          (pCard Bdiff : ℚ) * F (.ofR .ON_0) false false := by
        have htr : ∀ a, (Bdiff a ∧ matchesMarks p r (l + 1) mk' a) →
            G (remTrace p r a l (rem + 1)) (termOn p r a) =
              G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
          intro a ⟨⟨hBa, hba⟩, _⟩
          have hpj := off_step_pJoin_diff (pathOf p a) r l (hBdel a hBa) (by rw [hba]; cases r.branch l <;> decide)
          rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hpj.2.1, hpj.2.2]
        rw [pSum_congr htr]
        simpa only [F, hnext_on0] using hih_on false false Bdiff (hprefix_ext2 B hBpre (!r.branch l))
          (fun a ⟨hBa, hba⟩ => (delta_zero _ _ _).mpr
            (off_step_pJoin_diff (pathOf p a) r l (hBdel a hBa) (by rw [hba]; cases r.branch l <;> decide)).1)
      have hsame_le : pSum (fun a => Bsame a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
          (pCard Bsame : ℚ) * F (bktOf (uOf l)) false false := by
        let u1 : ℤ := if r.branch l then 2 else -2
        have htr : ∀ a, (Bsame a ∧ matchesMarks p r (l + 1) mk' a) →
            G (remTrace p r a l (rem + 1)) (termOn p r a) =
              G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
          intro a ⟨⟨hBa, hba⟩, _⟩
          have hpj := off_step_pJoin_same (pathOf p a) r l (hBdel a hBa) hba
          rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hpj.2.1, hpj.2.2.1]
        rw [pSum_congr htr]
        have hdom1 : offDom false 0 (uOf (l + 1)) (nextStepState (uOf l) (bktOf (uOf l))) := by
          rw [← nextU_uOf]; exact offDom_reset_c2 (uOf l)
        have h0 := hih_off false false (l + 1) le_rfl false u1 (reset_ite_mp2_m (r.branch l))
          (fun h => by cases h) Bsame (hprefix_ext2 B hBpre (r.branch l))
          (fun a ⟨hBa, hba⟩ => pJoin_same_delta_m (pathOf p a) r l (hBdel a hBa) hba)
          (nextStepState (uOf l) (bktOf (uOf l))) (by simpa only [Nat.sub_self] using hdom1)
        have hal0 : ∀ a, (Bsame a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Bsame a := fun a => by simp [alivePath]
        have hal0' : ∀ a, ((Bsame a ∧ alivePath p r (l + 1) 0 u1 a) ∧ matchesMarks p r (l + 1) mk' a) ↔
            (Bsame a ∧ matchesMarks p r (l + 1) mk' a) := fun a => and_congr_left' (hal0 a)
        simp only [Nat.sub_self, F] at h0 ⊢
        rw [pSum_ext _ hal0', pCard_ext hal0] at h0; exact h0
      have hc1 := split_half_branch_pCard p (by omega) (r.branch l) B hBpre
      have hc2 := split_half_branch_pCard p (by omega) (!r.branch l) B hBpre
      rw [hpart]
      calc _ ≤ (pCard Bsame : ℚ) * F (bktOf (uOf l)) false false + (pCard Bdiff : ℚ) * F (.ofR .ON_0) false false :=
              add_le_add hsame_le hdiff_le
        _ = (pCard B : ℚ) * ((1 / 2) * F (.ofR .ON_0) false false + (1 / 2) * F (bktOf (uOf l)) false false) := by
              simp only [Bsame, Bdiff]; rw [hc1, hc2]; ring
    have hdom_other : ∀ (B : PathID → Prop),
        (∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (B a ↔ B b)) →
        (∀ a, B a → delta (pathOf p a) r l = GateA.PrimeRing.pJoin (bit (!r.branch l)) % (RING_M : ℤ)) →
        pSum (fun a => B a ∧ matchesMarks p r (l + 1) mk' a)
          (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
          (pCard B : ℚ) * ((1 / 2) * F (bktOf (uOf l)) true false + (1 / 2) * F .C4_0 false true) := by
      intro B hBpre hBdel
      let Bdiff : PathID → Prop := fun a => B a ∧ (pathOf p a).branch l = !r.branch l
      let Bsame : PathID → Prop := fun a => B a ∧ (pathOf p a).branch l = r.branch l
      have hpart : pSum (fun a => B a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
          pSum (fun a => Bsame a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
          pSum (fun a => Bdiff a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
        rw [pSum_disj2 _ (fun a => (pathOf p a).branch l = r.branch l)]
        congr 1
        · exact pSum_ext _ fun a => by simp only [Bsame]; tauto
        · exact pSum_ext _ fun a => by
            simp only [Bdiff]
            constructor
            · rintro ⟨⟨hB, hm⟩, hne⟩; exact ⟨⟨hB, by revert hne; cases (pathOf p a).branch l <;> cases r.branch l <;> decide⟩, hm⟩
            · rintro ⟨⟨hB, hba⟩, hm⟩; exact ⟨⟨hB, hm⟩, by rw [hba]; cases r.branch l <;> decide⟩
      have hsame_le : pSum (fun a => Bsame a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
          (pCard Bsame : ℚ) * F (bktOf (uOf l)) true false := by
        let u1 : ℤ := if r.branch l then -2 else 2
        have htr : ∀ a, (Bsame a ∧ matchesMarks p r (l + 1) mk' a) →
            G (remTrace p r a l (rem + 1)) (termOn p r a) =
              G (Fin.cons (true, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
          intro a ⟨⟨hBa, hba⟩, _⟩
          have ho := off_step_other_same (pathOf p a) r l (hBdel a hBa) hba
          rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, ho.1, ho.2.2.1]
        rw [pSum_congr htr]
        have hdom1 : offDom false 0 (uOf (l + 1)) (nextStepState (uOf l) (bktOf (uOf l))) := by
          rw [← nextU_uOf]; exact offDom_reset_c2 (uOf l)
        have h0 := hih_off true false (l + 1) le_rfl false u1 (reset_ite_pm2_m (r.branch l))
          (fun h => by cases h) Bsame (hprefix_ext2 B hBpre (r.branch l))
          (fun a ⟨hBa, hba⟩ => other_same_delta_m (pathOf p a) r l (hBdel a hBa) hba)
          (nextStepState (uOf l) (bktOf (uOf l))) (by simpa only [Nat.sub_self] using hdom1)
        have hal0 : ∀ a, (Bsame a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Bsame a := fun a => by simp [alivePath]
        have hal0' : ∀ a, ((Bsame a ∧ alivePath p r (l + 1) 0 u1 a) ∧ matchesMarks p r (l + 1) mk' a) ↔
            (Bsame a ∧ matchesMarks p r (l + 1) mk' a) := fun a => and_congr_left' (hal0 a)
        simp only [Nat.sub_self, F] at h0 ⊢
        rw [pSum_ext _ hal0', pCard_ext hal0] at h0; exact h0
      have hdiff_le : pSum (fun a => Bdiff a ∧ matchesMarks p r (l + 1) mk' a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
          (pCard Bdiff : ℚ) * F .C4_0 false true := by
        let u1 : ℤ := if r.branch l then -4 else 4
        have htr : ∀ a, (Bdiff a ∧ matchesMarks p r (l + 1) mk' a) →
            G (remTrace p r a l (rem + 1)) (termOn p r a) =
              G (Fin.cons (false, true) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
          intro a ⟨⟨hBa, hba⟩, _⟩
          have ho := off_step_other_diff (pathOf p a) r l (hBdel a hBa) (by rw [hba]; cases r.branch l <;> decide)
          rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, ho.1, ho.2.2.1]
        rw [pSum_congr htr]
        have hdom1 : offDom true 0 (uOf (l + 1)) (nextStepState (uOf l) .C4_0) := by
          rw [← nextU_uOf]; exact offDom_reset_c4 (uOf l)
        have hno3' : true = true → l + 1 = l + 1 → ¬ targets3 u1 := fun _ _ ht3 => by
          dsimp only [u1] at ht3
          cases hbr : r.branch l <;> rw [hbr] at ht3 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, targets3] at ht3 <;>
            rcases ht3 with h | h <;> norm_num at h
        have h0 := hih_off false true (l + 1) le_rfl true u1 (reset_ite_pm4_m (r.branch l))
          hno3' Bdiff (hprefix_ext2 B hBpre (!r.branch l))
          (fun a ⟨hBa, hba⟩ => other_diff_delta_m (pathOf p a) r l (hBdel a hBa) (by rw [hba]; cases r.branch l <;> decide))
          (nextStepState (uOf l) .C4_0) (by simpa only [Nat.sub_self] using hdom1)
        have hal0 : ∀ a, (Bdiff a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Bdiff a := fun a => by simp [alivePath]
        have hal0' : ∀ a, ((Bdiff a ∧ alivePath p r (l + 1) 0 u1 a) ∧ matchesMarks p r (l + 1) mk' a) ↔
            (Bdiff a ∧ matchesMarks p r (l + 1) mk' a) := fun a => and_congr_left' (hal0 a)
        simp only [Nat.sub_self, F] at h0 ⊢
        rw [pSum_ext _ hal0', pCard_ext hal0] at h0; exact h0
      have hc1 := split_half_branch_pCard p (by omega) (r.branch l) B hBpre
      have hc2 := split_half_branch_pCard p (by omega) (!r.branch l) B hBpre
      rw [hpart]
      calc _ ≤ (pCard Bsame : ℚ) * F (bktOf (uOf l)) true false + (pCard Bdiff : ℚ) * F .C4_0 false true :=
              add_le_add hsame_le hdiff_le
        _ = (pCard B : ℚ) * ((1 / 2) * F (bktOf (uOf l)) true false + (1 / 2) * F .C4_0 false true) := by
              simp only [Bsame, Bdiff]; rw [hc1, hc2]; ring
    cases hmk0 : mk 0 with
    | none =>
      have hchain_eq : ∀ st, chainMarksEval (rem + 1) (uOf l) mk st (fun tr stF => G tr (isOn stF)) =
          stepUnmarkedEval (uOf l) st F := fun st => by simp only [chainMarksEval, hmk0, nextU_uOf, F, mk']
      constructor
      -- (1) ON unmarked step
      · intro E hEpre hEon
        rw [hchain_eq, stepUnmarkedEval]
        rw [pSum_ext _ fun a => and_congr_right fun _ => matchesMarks_succ_none p r l hmk0 a]
        let Esame : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l = r.branch l
        let Ediff : PathID → Prop := fun a => E a ∧ (pathOf p a).branch l = !r.branch l
        have hpart : pSum (fun a => E a ∧ matchesMarks p r (l + 1) mk' a)
              (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
            pSum (fun a => Esame a ∧ matchesMarks p r (l + 1) mk' a)
              (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
            pSum (fun a => Ediff a ∧ matchesMarks p r (l + 1) mk' a)
              (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
          rw [pSum_disj2 _ (fun a => (pathOf p a).branch l = r.branch l)]
          congr 1
          · exact pSum_ext _ fun a => by simp only [Esame]; tauto
          · exact pSum_ext _ fun a => by
              simp only [Ediff]
              constructor
              · rintro ⟨⟨hE, hm⟩, hne⟩; exact ⟨⟨hE, by revert hne; cases (pathOf p a).branch l <;> cases r.branch l <;> decide⟩, hm⟩
              · rintro ⟨⟨hE, hba⟩, hm⟩; exact ⟨⟨hE, hm⟩, by rw [hba]; cases r.branch l <;> decide⟩
        have hsame_le : pSum (fun a => Esame a ∧ matchesMarks p r (l + 1) mk' a)
              (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Esame : ℚ) * F (.ofR .ON_0) false true := by
          have htr : ∀ a, (Esame a ∧ matchesMarks p r (l + 1) mk' a) →
              G (remTrace p r a l (rem + 1)) (termOn p r a) =
                G (Fin.cons (false, true) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
            intro a ⟨⟨hEa, hba⟩, _⟩
            obtain ⟨_, hsib, hne⟩ := on_step_same (pathOf p a) r l ((delta_zero _ _ _).mp (hEon a hEa)) hba
            rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hne, hsib]
          rw [pSum_congr htr]
          simpa only [F, hnext_on0] using hih_on false true Esame (hprefix_ext2 E hEpre (r.branch l))
            (fun a ⟨hEa, hba⟩ => (delta_zero _ _ _).mpr
              (on_step_same (pathOf p a) r l ((delta_zero _ _ _).mp (hEon a hEa)) hba).1)
        have hdiff_le : pSum (fun a => Ediff a ∧ matchesMarks p r (l + 1) mk' a)
              (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Ediff : ℚ) * F (bktOf (uOf l)) true false := by
          let u1 : ℤ := if r.branch l then -2 else 2
          have htr : ∀ a, (Ediff a ∧ matchesMarks p r (l + 1) mk' a) →
              G (remTrace p r a l (rem + 1)) (termOn p r a) =
                G (Fin.cons (true, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
            intro a ⟨⟨hEa, hba⟩, _⟩
            obtain ⟨hcut, hsib, _⟩ := on_step_diff (pathOf p a) r l ((delta_zero _ _ _).mp (hEon a hEa))
              (by rw [hba]; cases r.branch l <;> decide)
            rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hcut, hsib]
          rw [pSum_congr htr]
          have hdom1 : offDom false 0 (uOf (l + 1)) (nextStepState (uOf l) (bktOf (uOf l))) := by
            rw [← nextU_uOf]; exact offDom_reset_c2 (uOf l)
          have h0 := hih_off true false (l + 1) le_rfl false u1 (reset_ite_pm2_m (r.branch l))
            (fun h => by cases h) Ediff (hprefix_ext2 E hEpre (!r.branch l))
            (fun a ⟨hEa, hba⟩ => on_step_diff_delta_m (pathOf p a) r l ((delta_zero _ _ _).mp (hEon a hEa))
              (by rw [hba]; cases r.branch l <;> decide))
            (nextStepState (uOf l) (bktOf (uOf l))) (by simpa only [Nat.sub_self] using hdom1)
          have hal0 : ∀ a, (Ediff a ∧ alivePath p r (l + 1) 0 u1 a) ↔ Ediff a := fun a => by simp [alivePath]
          have hal0' : ∀ a, ((Ediff a ∧ alivePath p r (l + 1) 0 u1 a) ∧ matchesMarks p r (l + 1) mk' a) ↔
              (Ediff a ∧ matchesMarks p r (l + 1) mk' a) := fun a => and_congr_left' (hal0 a)
          simp only [Nat.sub_self, F] at h0 ⊢
          rw [pSum_ext _ hal0', pCard_ext hal0] at h0; exact h0
        have hc1 := split_half_branch_pCard p (by omega) (r.branch l) E hEpre
        have hc2 := split_half_branch_pCard p (by omega) (!r.branch l) E hEpre
        rw [hpart]
        have hsum := add_le_add hsame_le hdiff_le
        simp only [Esame, Ediff] at hsum; rw [hc1, hc2] at hsum; linarith
      -- (2) OFF unmarked step
      · intro l₀ hl₀ wide u₀ hu₀ _ E hEpre hEdel st hdom
        rw [hchain_eq]
        let d := l - l₀
        have hd_eq : l₀ + d = l := Nat.add_sub_of_le hl₀
        let A : PathID → Prop := fun a => E a ∧ alivePath p r l₀ d u₀ a
        have hApre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (A a ↔ A b) := by
          intro a b hab
          refine and_congr (hprefix_ext (by omega) E hEpre a b hab) ?_
          have hab' : (splitPath (l₀ + d + 1) (by omega) a).1 = (splitPath (l₀ + d + 1) (by omega) b).1 := by
            apply Fin.ext; simpa only [splitPath, Equiv.coe_fn_mk, hd_eq] using congrArg Fin.val hab
          exact alivePath_depends_prefix_m p r (l := l₀) (j := d) (by omega) u₀ hab'
        let y1 : ℤ := GateA.PrimeRing.pJoin (bits r l)
        let y2 : ℤ := GateA.PrimeRing.pJoin (bit (!r.branch l))
        let Ajoin : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = y1 % (RING_M : ℤ)
        let Aoth  : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = y2 % (RING_M : ℤ)
        let Amiss : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ) ∧
            delta (pathOf p a) r l ≠ y2 % (RING_M : ℤ)
        have hAjoin_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (Ajoin a ↔ Ajoin b) :=
          fun a b hab => and_congr (hApre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (by omega)])
        have hAoth_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (Aoth a ↔ Aoth b) :=
          fun a b hab => and_congr (hApre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (by omega)])
        have hy_ne : y1 % (RING_M : ℤ) ≠ y2 % (RING_M : ℤ) := pJoin_ne_other_m (r.branch l)
        have hpart_sum :
            pSum (fun a => A a ∧ matchesMarks p r l mk a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) =
            pSum (fun a => Ajoin a ∧ matchesMarks p r (l + 1) mk' a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
            pSum (fun a => Aoth a ∧ matchesMarks p r (l + 1) mk' a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
            pSum (fun a => Amiss a ∧ matchesMarks p r (l + 1) mk' a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := by
          rw [pSum_ext _ fun a => and_congr_right fun _ => matchesMarks_succ_none p r l hmk0 a]
          rw [pSum_disj2 _ (fun a => delta (pathOf p a) r l = y1 % (RING_M : ℤ)),
            pSum_disj2 (fun a => (A a ∧ matchesMarks p r (l + 1) mk' a) ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ))
              (fun a => delta (pathOf p a) r l = y2 % (RING_M : ℤ)), ← add_assoc]
          congr 1
          · congr 1
            · exact pSum_ext _ fun a => by simp only [Ajoin]; tauto
            · exact pSum_ext _ fun a => by
                simp only [Aoth]
                constructor
                · rintro ⟨⟨⟨hA, hm⟩, _⟩, h2⟩; exact ⟨⟨hA, h2⟩, hm⟩
                · rintro ⟨⟨hA, h2⟩, hm⟩; exact ⟨⟨⟨hA, hm⟩, h2.symm ▸ hy_ne.symm⟩, h2⟩
          · exact pSum_ext _ fun a => by simp only [Amiss]; tauto
        have hpart_card : (pCard A : ℚ) = (pCard Ajoin : ℚ) + (pCard Aoth : ℚ) + (pCard Amiss : ℚ) := by
          have hnat : pCard A = pCard Ajoin + pCard Aoth + pCard Amiss := by
            rw [pCard_disj2 A (fun a => delta (pathOf p a) r l = y1 % (RING_M : ℤ)),
              pCard_disj2 (fun a => A a ∧ delta (pathOf p a) r l ≠ y1 % (RING_M : ℤ))
                (fun a => delta (pathOf p a) r l = y2 % (RING_M : ℤ)), ← add_assoc]
            congr 1
            · congr 1
              exact pCard_ext fun a => ⟨fun ⟨⟨hA, _⟩, h2⟩ => ⟨hA, h2⟩, fun ⟨hA, h2⟩ => ⟨⟨hA, h2.symm ▸ hy_ne.symm⟩, h2⟩⟩
            · exact pCard_ext fun a => by simp only [Amiss, and_assoc]
          exact_mod_cast hnat
        have hjoin_le := hdom_pJoin Ajoin hAjoin_pre (fun _ h => h.2)
        have hoth_le := hdom_other Aoth hAoth_pre (fun _ h => h.2)
        have hmiss_iff : ∀ a, Amiss a ↔ E a ∧ alivePath p r l₀ (l + 1 - l₀) u₀ a := by
          intro a
          have hsub : l + 1 - l₀ = d + 1 := by omega
          rw [hsub]
          constructor
          · rintro ⟨⟨hEa, hal⟩, hne1, hne2⟩
            refine ⟨hEa, (alivePath_iff_delta p r l₀ (d + 1) u₀ a (hEdel a hEa)).mpr fun j hj => ?_⟩
            by_cases hjd : j < d
            · exact (alivePath_iff_delta p r l₀ d u₀ a (hEdel a hEa)).mp hal j hjd
            · have hjeq : j = d := by omega
              subst hjeq; rw [hd_eq]
              cases hb : r.branch l <;> simp only [y1, y2, bits, bit, hb, Bool.not_false, Bool.not_true,
                Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at hne1 hne2
              · exact ⟨hne1, hne2⟩
              · exact ⟨hne2, hne1⟩
          · rintro ⟨hEa, hal1⟩
            have hal : alivePath p r l₀ d u₀ a := fun j hj => hal1 j (by omega)
            have hnot := (alivePath_iff_delta p r l₀ (d + 1) u₀ a (hEdel a hEa)).mp hal1 d (Nat.lt_succ_self d)
            rw [hd_eq] at hnot
            refine ⟨⟨hEa, hal⟩, ?_, ?_⟩ <;> (
              cases hb : r.branch l <;> simp only [y1, y2, bits, bit, hb, Bool.not_false, Bool.not_true,
                Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin])
            · exact hnot.1
            · exact hnot.2
            · exact hnot.2
            · exact hnot.1
        have hmiss_le : pSum (fun a => Amiss a ∧ matchesMarks p r (l + 1) mk' a)
              (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
            (pCard Amiss : ℚ) * F st false false := by
          have htr : ∀ a, (Amiss a ∧ matchesMarks p r (l + 1) mk' a) →
              G (remTrace p r a l (rem + 1)) (termOn p r a) =
                G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
            intro a ⟨⟨⟨hEa, hal⟩, hne1, hne2⟩, _⟩
            have hne0 := alivePath_ne_zero p r hu₀ a (hEdel a hEa) hal
            rw [hd_eq] at hne0
            have hidx : (pathOf p a).index l ≠ r.index l := mt (delta_zero _ _ _).mpr hne0
            have hm1 : delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ) ∧
                delta (pathOf p a) r l ≠ (1 : ℤ) % (RING_M : ℤ) := by
              cases hb : r.branch l <;> simp only [y1, y2, bits, bit, hb, Bool.not_false, Bool.not_true,
                Bool.toNat_false, Bool.toNat_true, GateA.PrimeRing.pJoin] at hne1 hne2
              · exact ⟨hne1, hne2⟩
              · exact ⟨hne2, hne1⟩
            have hmiss := off_step_miss (pathOf p a) r l hidx hm1.1 hm1.2
            rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hmiss.2.1, hmiss.2.2]
          rw [pSum_congr htr]
          have hdom_next : offDom wide (l + 1 - l₀) (uOf (l + 1)) (nextStepState (uOf l) st) := by
            rw [show l + 1 - l₀ = d + 1 by omega, ← nextU_uOf]; exact offDom_stay hdom
          have h0 := hih_off false false l₀ (by omega) wide u₀ hu₀ (fun _ heq => by omega)
            E hEpre hEdel (nextStepState (uOf l) st) hdom_next
          rw [pSum_ext _ (fun a => and_congr_left' (hmiss_iff a)), pCard_ext hmiss_iff]
          exact h0
        obtain ⟨z₁, hz1_eq, hz1_lo, hz1_hi⟩ := conditional_pwLo_sandwich_pCard_all p r
          (l₀ := l₀) (d := d) (by omega) (by omega) hu₀ (pJoin_targets_m (r.branch l)) E hEpre hEdel
        obtain ⟨z₂, hz2_eq, hz2_lo, hz2_hi⟩ := conditional_pwLo_sandwich_pCard_all p r
          (l₀ := l₀) (d := d) (by omega) (by omega) hu₀ (pJoin_targets_m (!r.branch l)) E hEpre hEdel
        have hc_join : (pCard Ajoin : ℚ) = (pCard A : ℚ) * z₁ := by
          have he : pCard Ajoin = pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧ delta (pathOf p a) r (l₀ + d) = y1 % (RING_M : ℤ)) :=
            pCard_ext fun a => by simp only [Ajoin, A, hd_eq, and_assoc]
          rw [he]; exact hz1_eq
        have hc_oth : (pCard Aoth : ℚ) = (pCard A : ℚ) * z₂ := by
          have he : pCard Aoth = pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧ delta (pathOf p a) r (l₀ + d) = y2 % (RING_M : ℤ)) :=
            pCard_ext fun a => by simp only [Aoth, A, hd_eq, and_assoc]
          rw [he]; exact hz2_eq
        have hc_miss : (pCard Amiss : ℚ) = (pCard A : ℚ) * (1 - z₁ - z₂) := by linarith
        have hstep := offDom_unmarked_step_le hdom F hF_off hF_mP hF_0P hF_mask
          ((pwLoQ_rate_nonneg d).trans hz1_lo) hz1_hi ((pwLoQ_rate_nonneg d).trans hz2_lo) hz2_hi
        calc pSum (fun a => A a ∧ matchesMarks p r l mk a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a))
            = pSum (fun a => Ajoin a ∧ matchesMarks p r (l + 1) mk' a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
              pSum (fun a => Aoth a ∧ matchesMarks p r (l + 1) mk' a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) +
              pSum (fun a => Amiss a ∧ matchesMarks p r (l + 1) mk' a) (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) := hpart_sum
          _ ≤ (pCard Ajoin : ℚ) * ((1 / 2) * F (.ofR .ON_0) false false + (1 / 2) * F (bktOf (uOf l)) false false) +
              (pCard Aoth : ℚ) * ((1 / 2) * F (bktOf (uOf l)) true false + (1 / 2) * F .C4_0 false true) +
              (pCard Amiss : ℚ) * F st false false := by linarith
          _ = (pCard A : ℚ) * ((z₁ / 2) * F (.ofR .ON_0) false false + (z₁ / 2) * F (bktOf (uOf l)) false false +
              (z₂ / 2) * F (bktOf (uOf l)) true false + (z₂ / 2) * F .C4_0 false true + (1 - z₁ - z₂) * F st false false) := by
              rw [hc_join, hc_oth, hc_miss]; ring
          _ ≤ (pCard A : ℚ) * stepUnmarkedEval (uOf l) st F := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
    | some hit3 =>
      have hchain_eq : ∀ st, chainMarksEval (rem + 1) (uOf l) mk st (fun tr stF => G tr (isOn stF)) =
          stepMarkedEval (uOf l) st hit3 F := fun st => by simp only [chainMarksEval, hmk0, nextU_uOf, F, mk']
      constructor
      -- (1) ON marked step: impossible (delta = 0 ≠ ±1, ±3 mod 2203)!
      · intro E _ hEon
        rw [hchain_eq, stepMarkedEval, mul_zero]
        have hempty : ∀ a, ¬ (E a ∧ matchesMarks p r l mk a) := fun a ⟨hEa, hm⟩ =>
          markTarget_ne_zero r l hit3 (((matchesMarks_succ_some p r l hmk0 a).mp hm).1.symm.trans (hEon a hEa))
        have h0 : pSum (fun a => E a ∧ matchesMarks p r l mk a)
            (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) = 0 := by
          rw [pSum_ext _ (fun a => iff_false_intro (hempty a))]
          unfold pSum pFinset; simp
        rw [h0]
      -- (2) OFF marked step
      · intro l₀ hl₀ wide u₀ hu₀ hno3 E hEpre hEdel st hdom
        rw [hchain_eq]
        let d := l - l₀
        have hd_eq : l₀ + d = l := Nat.add_sub_of_le hl₀
        let A : PathID → Prop := fun a => E a ∧ alivePath p r l₀ d u₀ a
        let y : ℤ := markTarget r l hit3
        let Ahit : PathID → Prop := fun a => A a ∧ delta (pathOf p a) r l = y % (RING_M : ℤ)
        have hApre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (A a ↔ A b) := by
          intro a b hab
          refine and_congr (hprefix_ext (by omega) E hEpre a b hab) ?_
          have hab' : (splitPath (l₀ + d + 1) (by omega) a).1 = (splitPath (l₀ + d + 1) (by omega) b).1 := by
            apply Fin.ext; simpa only [splitPath, Equiv.coe_fn_mk, hd_eq] using congrArg Fin.val hab
          exact alivePath_depends_prefix_m p r (l := l₀) (j := d) (by omega) u₀ hab'
        have hAhit_pre : ∀ a b, (splitPath (l + 1) (by omega) a).1 = (splitPath (l + 1) (by omega) b).1 → (Ahit a ↔ Ahit b) :=
          fun a b hab => and_congr (hApre a b hab) (by rw [pathOf_delta_depends_prefix p r (l + 1) (by omega) hab (by omega)])
        have heqv_sum : ∀ a, (A a ∧ matchesMarks p r l mk a) ↔ (Ahit a ∧ matchesMarks p r (l + 1) mk' a) := fun a => by
          rw [matchesMarks_succ_some p r l hmk0 a]
          exact ⟨fun ⟨hA, hd, hm⟩ => ⟨⟨hA, hd⟩, hm⟩, fun ⟨⟨hA, hd⟩, hm⟩ => ⟨hA, hd, hm⟩⟩
        rw [pSum_ext _ heqv_sum]
        have hst_eq : stepMarkedEval (uOf l) st hit3 F =
            hitHaz (uOf l) st * (if hit3 then F (reset3State (uOf l)) false false
              else (1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false) := by
          cases st with
          | C2_0a | C2_0b | C4_0 => cases hit3 <;> rfl
          | C2_W | C4_IN => exact False.elim hdom
          | ofR r => cases r <;> first | exact False.elim hdom | (cases hit3 <;> rfl)
        rw [hst_eq]
        cases hit3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hy1 : targets y := markTarget_targets r l
          obtain ⟨z, hz_eq, _, hz_hi⟩ := conditional_pwLo_sandwich_pCard_all p r
            (l₀ := l₀) (d := d) (by omega) (by omega) hu₀ hy1 E hEpre hEdel
          have hcard_le : (pCard Ahit : ℚ) ≤ (pCard A : ℚ) * hitHaz (uOf l) st := by
            have he : pCard Ahit = pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧ delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) :=
              pCard_ext fun a => by simp only [Ahit, A, hd_eq, and_assoc]
            rw [he, hz_eq]
            exact mul_le_mul_of_nonneg_left (hz_hi.trans (offDom_realHazard_le_hitHaz hdom)) (Nat.cast_nonneg _)
          have hsplit : y = GateA.PrimeRing.pJoin (bits r l) ∨ y = GateA.PrimeRing.pJoin (bit (!r.branch l)) := by
            unfold bits bit GateA.PrimeRing.pJoin
            cases r.branch l <;> rcases hy1 with h | h <;> simp [h]
          have hbody_le : pSum (fun a => Ahit a ∧ matchesMarks p r (l + 1) mk' a)
                (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
              (pCard Ahit : ℚ) * ((1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false) := by
            rcases hsplit with hyj | hyo
            · refine (hdom_pJoin Ahit hAhit_pre (fun a ha => hyj ▸ ha.2)).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have h1 : F (.ofR .ON_0) false false ≤ F (.ofR .ON_P) false true :=
                (hF_0P false false).trans (hF_mask (.ofR .ON_P) id (by simp))
              have h2 : F (bktOf (uOf l)) false false ≤ F (.ofR .MAX) true false :=
                (hF_off (bktOf (uOf l)) (isOffStep_bktOf (uOf l)) false false).trans
                  (hF_mask (.ofR .MAX) (by simp) id)
              linarith
            · refine (hdom_other Ahit hAhit_pre (fun a ha => hyo ▸ ha.2)).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have h1 := hF_off (bktOf (uOf l)) (isOffStep_bktOf (uOf l)) true false
              have h2 := (hF_off .C4_0 trivial false true).trans (hF_mP false true)
              linarith
          have hval_nn : 0 ≤ (1 / 2) * F (.ofR .ON_P) false true + (1 / 2) * F (.ofR .MAX) true false := by
            linarith [hF_nn (.ofR .ON_P) false true, hF_nn (.ofR .MAX) true false]
          exact hbody_le.trans (by
            have := mul_le_mul_of_nonneg_right hcard_le hval_nn
            linarith)
        | true =>
          simp only [↓reduceIte]
          have hy3 : targets3 y := markTarget_targets3 r l
          have hcard_le : (pCard Ahit : ℚ) ≤ (pCard A : ℚ) * hitHaz (uOf l) st := by
            have he : pCard Ahit = pCard (fun a => E a ∧ alivePath p r l₀ d u₀ a ∧ delta (pathOf p a) r (l₀ + d) = y % (RING_M : ℤ)) :=
              pCard_ext fun a => by simp only [Ahit, A, hd_eq, and_assoc]
            rw [he]
            have h3 := conditional_hit3_pCard_all p r (l₀ := l₀) (d := d) (by omega) (by omega) hu₀ hy3
              (fun hw hd0 heq => hno3 hw (by omega) (heq ▸ hy3)) E hEpre hEdel
            exact h3.trans (mul_le_mul_of_nonneg_left (offDom_realHazard_le_hitHaz hdom) (Nat.cast_nonneg _))
          have hbody_le : pSum (fun a => Ahit a ∧ matchesMarks p r (l + 1) mk' a)
                (fun a => G (remTrace p r a l (rem + 1)) (termOn p r a)) ≤
              (pCard Ahit : ℚ) * F (reset3State (uOf l)) false false := by
            have htr : ∀ a, (Ahit a ∧ matchesMarks p r (l + 1) mk' a) →
                G (remTrace p r a l (rem + 1)) (termOn p r a) =
                  G (Fin.cons (false, false) (remTrace p r a (l + 1) rem)) (termOn p r a) := by
              intro a ⟨ha, _⟩
              have hne0 : delta (pathOf p a) r l ≠ 0 := by rw [ha.2]; exact markTarget_ne_zero r l true
              have hidx : (pathOf p a).index l ≠ r.index l := mt (delta_zero _ _ _).mpr hne0
              have hm1 : delta (pathOf p a) r l ≠ (-1 : ℤ) % (RING_M : ℤ) := by
                rw [ha.2]; exact targets3_ne_targets hy3 (Or.inl rfl)
              have hp1 : delta (pathOf p a) r l ≠ (1 : ℤ) % (RING_M : ℤ) := by
                rw [ha.2]; exact targets3_ne_targets hy3 (Or.inr rfl)
              have hmiss := off_step_miss (pathOf p a) r l hidx hm1 hp1
              rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hmiss.2.1, hmiss.2.2]
            rw [pSum_congr htr]
            have hdom1 : offDom true (l + 1 - l) (uOf (l + 1)) (nextStepState (uOf l) (reset3State (uOf l))) := by
              rw [show l + 1 - l = 1 by omega, ← nextU_uOf]; exact offDom_stay (offDom_reset3 (uOf l))
            have h0 := hih_off false false l (by omega) true y (targets3_imp_reset_true hy3)
              (fun _ heq => by omega) Ahit hAhit_pre (fun _ h => h.2)
              (nextStepState (uOf l) (reset3State (uOf l))) hdom1
            have hal1 : ∀ a, (Ahit a ∧ alivePath p r l (l + 1 - l) y a) ↔ Ahit a := fun a => by
              rw [show l + 1 - l = 1 by omega]
              exact ⟨And.left, fun ha => ⟨ha, reset3_alive_le_9 p r (by decide) hy3 a⟩⟩
            have hal1' : ∀ a, ((Ahit a ∧ alivePath p r l (l + 1 - l) y a) ∧ matchesMarks p r (l + 1) mk' a) ↔
                (Ahit a ∧ matchesMarks p r (l + 1) mk' a) := fun a => and_congr_left' (hal1 a)
            rw [pSum_ext _ hal1', pCard_ext hal1] at h0
            exact h0
          exact hbody_le.trans (by
            have := mul_le_mul_of_nonneg_right hcard_le (hF_nn (reset3State (uOf l)) false false)
            linarith)

/-! #### 5b. Per-Block Marked Renewal Kernels & `single_fullTrace_marks_dom` -/

/-- Per-block single-donor ring mark (`none`, `hit1 u` for `δ = ±1` at `5*b+u+1`, `hit3 u` for `δ = ±3`). -/
inductive BlockMark where
  | none : BlockMark
  | hit1 (u : Fin 5) : BlockMark
  | hit3 (u : Fin 5) : BlockMark
  deriving DecidableEq, Repr

instance : Fintype BlockMark :=
  let e : BlockMark ≃ Unit ⊕ Fin 5 ⊕ Fin 5 :=
    { toFun := fun
        | .none => Sum.inl ()
        | .hit1 u => Sum.inr (Sum.inl u)
        | .hit3 u => Sum.inr (Sum.inr u)
      invFun := fun
        | Sum.inl () => .none
        | Sum.inr (Sum.inl u) => .hit1 u
        | Sum.inr (Sum.inr u) => .hit3 u
      left_inv := fun m => by cases m <;> rfl
      right_inv := fun s => by rcases s with ⟨⟩ | u | u <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Validity predicate for a `BlockMark` (`isLast = true` restricts to `u < 3` since `l ≤ 48`). -/
def validBlockMark (isLast : Bool) : BlockMark → Prop
  | .none => True
  | .hit1 u => if isLast then u.val < 3 else True
  | .hit3 u => if isLast then u.val < 3 else True

/-- Step-level mark profile inside a 5-step ring block (steps `1..4` correspond to `u = 0..3`;
step `0` is always `none`; `u = 4` is handled via the `u = 0` boundary identity!). -/
def intraBlockMk (bm : BlockMark) : Fin 5 → Option Bool := fun i =>
  if i.val = 0 then none
  else match bm with
    | .none => none
    | .hit1 u => if u.val + 1 = i.val then some false else none
    | .hit3 u => if u.val + 1 = i.val then some true else none

/-- Step-level mark profile inside the 4-step last block (`b = 9`, `l = 45..48`, `u < 3`). -/
def lastBlockMk (bm : BlockMark) : Fin 4 → Option Bool := fun i =>
  if i.val = 0 then none
  else match bm with
    | .none => none
    | .hit1 u => if u.val + 1 = i.val then some false else none
    | .hit3 u => if u.val + 1 = i.val then some true else none

/-- Full `(5 * k + 4)`-step mark vector for `k + 1` consecutive ring blocks (`b = 9 - k .. 9`). -/
def mkOfBlockMarks : (k : ℕ) → (Fin (k + 1) → BlockMark) → (Fin (5 * k + 4) → Option Bool)
  | 0, M => lastBlockMk (M 0)
  | k + 1, M => fun i =>
      if hi : i.val < 5 then intraBlockMk (M 0) ⟨i.val, hi⟩
      else if i.val = 5 then
        match M 0 with
        | .hit1 u => if u.val = 4 then some false else none
        | .hit3 u => if u.val = 4 then some true else none
        | .none => none
      else mkOfBlockMarks k (fun j => M j.succ) ⟨i.val - 5, by have := i.isLt; omega⟩

/-- Extract `Option Bool` carried across the block boundary from `M 0` (`u = 4` mark). -/
def carryU4 : BlockMark → Option Bool
  | .hit1 u => if u.val = 4 then some false else none
  | .hit3 u => if u.val = 4 then some true else none
  | .none => none

/-- Update index `0` of a mark vector `Fin (m + 1) → Option Bool`. -/
def setMk0 {m : ℕ} (v : Option Bool) (mk : Fin (m + 1) → Option Bool) : Fin (m + 1) → Option Bool :=
  fun i => if i.val = 0 then v else mk i

private theorem mkOfBlockMarks_zero_eq_none : ∀ (k : ℕ) (M : Fin (k + 1) → BlockMark),
    mkOfBlockMarks k M ⟨0, by omega⟩ = none
  | 0, M => by simp [mkOfBlockMarks, lastBlockMk]
  | k + 1, M => by simp [mkOfBlockMarks, intraBlockMk]

private theorem setMk0_none_mkOfBlockMarks (k : ℕ) (M : Fin (k + 1) → BlockMark) :
    setMk0 none (mkOfBlockMarks k M) = mkOfBlockMarks k M := by
  funext i; unfold setMk0; split_ifs with h0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi, mkOfBlockMarks_zero_eq_none]
  · rfl

/-- Raw 5-step marked block transition kernel (`u < 4` or `.none`; ignores `u = 4` boundary). -/
def rawBlockMarksProb (s : RState) (bm : BlockMark) (x : BlockOut) : ℚ :=
  chainMarksEval 5 0 (intraBlockMk bm) (.ofR s)
    (fun t5 stF => if stF = .ofR x.1 ∧ packTrace5 t5 = x.2 then 1 else 0)

theorem rawBlockMarksProb_nonneg (s : RState) (bm : BlockMark) (x : BlockOut) :
    0 ≤ rawBlockMarksProb s bm x :=
  chainMarksEval_nonneg 5 0 _ _ _ fun _ _ => by split_ifs <;> norm_num

/-- Exact 1-block marked transition kernel (including the `u = 4` boundary factorization!). -/
def blockMarksProb (s : RState) (bm : BlockMark) (x : BlockOut) : ℚ :=
  match carryU4 bm with
  | none => rawBlockMarksProb s bm x
  | some false => if x.1 = .ON_P then ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, x.2) * hitHaz 0 (.ofR s_mid) else 0
  | some true  => if x.1 = .C4_1 then ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, x.2) * hitHaz 0 (.ofR s_mid) else 0

theorem blockMarksProb_nonneg (s : RState) (bm : BlockMark) (x : BlockOut) :
    0 ≤ blockMarksProb s bm x := by
  unfold blockMarksProb
  cases hcu : carryU4 bm with
  | none => exact rawBlockMarksProb_nonneg s bm x
  | some b =>
    cases b
    · dsimp only; split_ifs
      · exact Finset.sum_nonneg fun s' _ => mul_nonneg (rawBlockMarksProb_nonneg s .none (s', x.2)) (hitHaz_nonneg 0 (.ofR s'))
      · exact le_rfl
    · dsimp only; split_ifs
      · exact Finset.sum_nonneg fun s' _ => mul_nonneg (rawBlockMarksProb_nonneg s .none (s', x.2)) (hitHaz_nonneg 0 (.ofR s'))
      · exact le_rfl

/-- Exact 4-step last-block (`b = 9`) marked transition kernel. -/
def lastBlockMarksProb (s : RState) (bm : BlockMark) (m : Fin 32 × Fin 32) : ℚ :=
  chainMarksEval 4 0 (lastBlockMk bm) (.ofR s)
    (fun t4 stF => if packTraceLast t4 (isOn stF) = m then 1 else 0)

theorem lastBlockMarksProb_nonneg (s : RState) (bm : BlockMark) (m : Fin 32 × Fin 32) :
    0 ≤ lastBlockMarksProb s bm m :=
  chainMarksEval_nonneg 4 0 _ _ _ fun _ _ => by split_ifs <;> norm_num

private theorem chainMarksEval_step5_endR (rem : ℕ) (s : RState)
    (mk : Fin (rem + 5) → Option Bool)
    (G : (Fin (rem + 5) → Bool × Bool) → StepState → ℚ) :
    chainMarksEval (rem + 5) 0 mk (.ofR s) G =
      chainMarksEval 5 0 (fun i => mk ⟨i.val, by omega⟩) (.ofR s)
        (fun t5 st5 =>
          chainMarksEval rem 0 (fun i => mk ⟨i.val + 5, by omega⟩) st5
            (fun tR stF => G (appendTrace5 t5 tR) stF)) := by
  simp only [chainMarksEval, nextU, Fin.val_zero, Fin.val_succ]
  rfl

private theorem stepUnmarkedEval_eq_zero (u : Fin 5) (st : StepState)
    {F : StepState → Bool → Bool → ℚ} (hF : ∀ s a b, F s a b = 0) :
    stepUnmarkedEval u st F = 0 := by
  cases st with
  | ofR r => cases r <;> simp only [stepUnmarkedEval, collapseEval, hF] <;> ring
  | _ => simp only [stepUnmarkedEval, collapseEval, hF]; ring

private theorem stepMarkedEval_eq_zero (u : Fin 5) (st : StepState) (hit3 : Bool)
    {F : StepState → Bool → Bool → ℚ} (hF : ∀ s a b, F s a b = 0) :
    stepMarkedEval u st hit3 F = 0 := by
  cases st with
  | ofR r => cases r <;> cases hit3 <;> simp only [stepMarkedEval, Bool.false_eq_true, ↓reduceIte, hF] <;> ring
  | _ => cases hit3 <;> simp only [stepMarkedEval, Bool.false_eq_true, ↓reduceIte, hF] <;> ring

private theorem chainMarksEval_eq_zero_of_all {rem : ℕ} (u : Fin 5) (mk : Fin rem → Option Bool)
    (st : StepState) {G : (Fin rem → Bool × Bool) → StepState → ℚ}
    (hG : ∀ tr stF, G tr stF = 0) :
    chainMarksEval rem u mk st G = 0 := by
  have h : G = fun _ _ => 0 := funext fun tr => funext fun stF => hG tr stF
  rw [h, chainMarksEval_zero]

private theorem chainMarksEval_5_isOfR (s : RState) (mk5 : Fin 5 → Option Bool)
    (H : (Fin 5 → Bool × Bool) → StepState → ℚ) :
    chainMarksEval 5 0 mk5 (.ofR s) H =
      ∑ x : BlockOut,
        chainMarksEval 5 0 mk5 (.ofR s) (fun t5 stF => if stF = .ofR x.1 ∧ packTrace5 t5 = x.2 then 1 else 0) *
          H (fun i => ((Mean.bitAt x.2.1.val i, Mean.bitAt x.2.2.val i))) (.ofR x.1) := by
  have hgen : ∀ (H' : (Fin 5 → Bool × Bool) → StepState → ℚ),
      (∀ t5 stF, (∃ r', stF = .ofR r') → H' t5 stF = 0) →
      chainMarksEval 5 0 mk5 (.ofR s) H' = 0 := by
    intro H' hH'
    have hstep0 : ∀ (u : Fin 5) (m : Option Bool) (st : StepState) (F : StepState → Bool → Bool → ℚ),
        (∀ s' a b, F s' a b = 0) →
        (match m with | none => stepUnmarkedEval u st F | some b => stepMarkedEval u st b F) = 0 := by
      intro u m st F hF; cases m with
      | none => exact stepUnmarkedEval_eq_zero u st hF
      | some b => exact stepMarkedEval_eq_zero u st b hF
    have h4 : ∀ (st4 : StepState) (t0 t1 t2 t3 : Bool × Bool),
        chainMarksEval 1 ⟨4, by decide⟩ (fun _ => mk5 ⟨4, by decide⟩) st4
          (fun t4 stF => H' (Fin.cons t0 (Fin.cons t1 (Fin.cons t2 (Fin.cons t3 t4)))) stF) = 0 := by
      intro st4 t0 t1 t2 t3
      dsimp only [chainMarksEval]
      exact hstep0 ⟨4, by decide⟩ (mk5 ⟨4, by decide⟩) st4 _ fun s' a b => hH' _ _ ⟨endState s', rfl⟩
    have h3 : ∀ (st3 : StepState) (t0 t1 t2 : Bool × Bool),
        chainMarksEval 2 ⟨3, by decide⟩ (fun i => mk5 ⟨3 + i.val, by omega⟩) st3
          (fun tr stF => H' (Fin.cons t0 (Fin.cons t1 (Fin.cons t2 tr))) stF) = 0 := by
      intro st3 t0 t1 t2
      dsimp only [chainMarksEval]
      exact hstep0 ⟨3, by decide⟩ (mk5 ⟨3, by decide⟩) st3 _ fun s' a b => h4 _ t0 t1 t2 (a, b)
    have h2 : ∀ (st2 : StepState) (t0 t1 : Bool × Bool),
        chainMarksEval 3 ⟨2, by decide⟩ (fun i => mk5 ⟨2 + i.val, by omega⟩) st2
          (fun tr stF => H' (Fin.cons t0 (Fin.cons t1 tr)) stF) = 0 := by
      intro st2 t0 t1
      dsimp only [chainMarksEval]
      exact hstep0 ⟨2, by decide⟩ (mk5 ⟨2, by decide⟩) st2 _ fun s' a b => h3 _ t0 t1 (a, b)
    have h1 : ∀ (st1 : StepState) (t0 : Bool × Bool),
        chainMarksEval 4 ⟨1, by decide⟩ (fun i => mk5 ⟨1 + i.val, by omega⟩) st1
          (fun tr stF => H' (Fin.cons t0 tr) stF) = 0 := by
      intro st1 t0
      dsimp only [chainMarksEval]
      exact hstep0 ⟨1, by decide⟩ (mk5 ⟨1, by decide⟩) st1 _ fun s' a b => h2 _ t0 (a, b)
    dsimp only [chainMarksEval]
    exact hstep0 0 (mk5 0) (.ofR s) _ fun s' a b => h1 _ (a, b)
  have hbit5 : ∀ (b0 b1 b2 b3 b4 : Bool) (j : Fin 5),
      Mean.bitAt (packBits5 (Fin.cons (α := fun _ => Bool) b0 (Fin.cons (α := fun _ => Bool) b1
        (Fin.cons (α := fun _ => Bool) b2 (Fin.cons (α := fun _ => Bool) b3
          (Fin.cons (α := fun _ => Bool) b4 Fin.elim0)))))).val j =
      (Fin.cons (α := fun _ => Bool) b0 (Fin.cons (α := fun _ => Bool) b1
        (Fin.cons (α := fun _ => Bool) b2 (Fin.cons (α := fun _ => Bool) b3
          (Fin.cons (α := fun _ => Bool) b4 Fin.elim0))))) j := by
    decide +kernel
  have hunpack : ∀ t5 : Fin 5 → Bool × Bool,
      (fun i : Fin 5 => (Mean.bitAt (packTrace5 t5).1.val i, Mean.bitAt (packTrace5 t5).2.val i)) = t5 := by
    intro t5; funext i
    have h1 : (fun u => (t5 u).1) = Fin.cons (α := fun _ => Bool) (t5 0).1 (Fin.cons (α := fun _ => Bool) (t5 1).1
        (Fin.cons (α := fun _ => Bool) (t5 2).1 (Fin.cons (α := fun _ => Bool) (t5 3).1
          (Fin.cons (α := fun _ => Bool) (t5 4).1 Fin.elim0)))) := by
      funext u; fin_cases u <;> rfl
    have h2 : (fun u => (t5 u).2) = Fin.cons (α := fun _ => Bool) (t5 0).2 (Fin.cons (α := fun _ => Bool) (t5 1).2
        (Fin.cons (α := fun _ => Bool) (t5 2).2 (Fin.cons (α := fun _ => Bool) (t5 3).2
          (Fin.cons (α := fun _ => Bool) (t5 4).2 Fin.elim0)))) := by
      funext u; fin_cases u <;> rfl
    simp only [packTrace5]
    rw [h1, h2, hbit5, hbit5]
    fin_cases i <;> rfl
  have hdiff : chainMarksEval 5 0 mk5 (.ofR s)
      (fun t5 stF => H t5 stF + (-1 : ℚ) * ∑ x : BlockOut,
        (if stF = .ofR x.1 ∧ packTrace5 t5 = x.2 then 1 else 0) *
          H (fun i => (Mean.bitAt x.2.1.val i, Mean.bitAt x.2.2.val i)) (.ofR x.1)) = 0 := by
    apply hgen
    rintro t5 stF ⟨r', rfl⟩
    rw [Finset.sum_eq_single (r', packTrace5 t5)]
    · simp [hunpack]
    · intro x _ hne
      have hnot : ¬ (StepState.ofR r' = StepState.ofR x.1 ∧ packTrace5 t5 = x.2) := by
        rintro ⟨h1, h2⟩; cases h1; exact hne (Prod.ext rfl h2.symm)
      rw [if_neg hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [chainMarksEval_add, chainMarksEval_mul_const, chainMarksEval_sum] at hdiff
  have hrhs : ∑ x : BlockOut,
        chainMarksEval 5 0 mk5 (.ofR s)
          (fun t5 stF => (if stF = .ofR x.1 ∧ packTrace5 t5 = x.2 then 1 else 0) *
            H (fun i => (Mean.bitAt x.2.1.val i, Mean.bitAt x.2.2.val i)) (.ofR x.1)) =
      ∑ x : BlockOut,
        chainMarksEval 5 0 mk5 (.ofR s)
          (fun t5 stF => if stF = .ofR x.1 ∧ packTrace5 t5 = x.2 then 1 else 0) *
          H (fun i => (Mean.bitAt x.2.1.val i, Mean.bitAt x.2.2.val i)) (.ofR x.1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := chainMarksEval_mul_const 5 0 mk5 (.ofR s)
      (H (fun i => (Mean.bitAt x.2.1.val i, Mean.bitAt x.2.2.val i)) (.ofR x.1))
      (fun t5 stF => if stF = .ofR x.1 ∧ packTrace5 t5 = x.2 then 1 else 0)
    rw [mul_comm, ← h]; congr 1; funext t5 stF; ring
  rw [hrhs] at hdiff; linarith

private theorem chainMarksEval_5_eq_sum_raw (s : RState) (bm : BlockMark)
    (H : BlockOut → ℚ) :
    chainMarksEval 5 0 (intraBlockMk bm) (.ofR s)
      (fun t5 stF => match stF with | .ofR r' => H (r', packTrace5 t5) | _ => 0) =
      ∑ x : BlockOut, rawBlockMarksProb s bm x * H x := by
  rw [chainMarksEval_5_isOfR]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [rawBlockMarksProb]
  have hpack : packTrace5 (fun i : Fin 5 => (Mean.bitAt x.2.1.val i, Mean.bitAt x.2.2.val i)) = x.2 := by
    have h : ∀ (a : Fin 32), packBits5 (fun i : Fin 5 => Mean.bitAt a.val i) = a := by decide +kernel
    exact Prod.ext (h x.2.1) (h x.2.2)
  rw [hpack]

private theorem chainMarksEval_4_eq_sum_last (s : RState) (bm : BlockMark)
    (H : Fin 32 × Fin 32 → ℚ) :
    chainMarksEval 4 0 (lastBlockMk bm) (.ofR s) (fun t4 stF => H (packTraceLast t4 (isOn stF))) =
      ∑ m : Fin 32 × Fin 32, lastBlockMarksProb s bm m * H m := by
  have heq : (fun (t4 : Fin 4 → Bool × Bool) (stF : StepState) => H (packTraceLast t4 (isOn stF))) =
      (fun t4 stF => ∑ m : Fin 32 × Fin 32, (if packTraceLast t4 (isOn stF) = m then 1 else 0) * H m) := by
    funext t4 stF
    rw [Finset.sum_eq_single (packTraceLast t4 (isOn stF))]
    · simp
    · intro m _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq, chainMarksEval_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := chainMarksEval_mul_const 4 0 (lastBlockMk bm) (.ofR s) (H m)
    (fun t4 stF => if packTraceLast t4 (isOn stF) = m then 1 else 0)
  rw [lastBlockMarksProb, mul_comm, ← h]; congr 1; funext t4 stF; ring

/-- Exact `(k + 1)`-block marked single-donor renewal probability `ringTailMarksProb`. -/
def ringTailMarksProb : (k : ℕ) → RState → (Fin (k + 1) → BlockMark) →
    (Fin (k + 1) → Fin 32 × Fin 32) → ℚ
  | 0, s, M, X => lastBlockMarksProb s (M 0) (X 0)
  | k + 1, s, M, X =>
      ∑ s' : RState, blockMarksProb s (M 0) (s', X 0) * ringTailMarksProb k s' (fun j => M j.succ) (fun j => X j.succ)

theorem ringTailMarksProb_nonneg : ∀ (k : ℕ) (s : RState) (M : Fin (k + 1) → BlockMark)
    (X : Fin (k + 1) → Fin 32 × Fin 32), 0 ≤ ringTailMarksProb k s M X
  | 0, s, M, X => lastBlockMarksProb_nonneg s (M 0) (X 0)
  | k + 1, s, M, X => Finset.sum_nonneg fun s' _ =>
      mul_nonneg (blockMarksProb_nonneg s (M 0) (s', X 0)) (ringTailMarksProb_nonneg k s' _ _)

theorem chainMarksEval_eq_sum_ringTailMarksProb :
    ∀ (k : ℕ) (s : RState) (M : Fin (k + 1) → BlockMark)
      (H : (Fin (k + 1) → Fin 32 × Fin 32) → ℚ),
      chainMarksEval (5 * k + 4) 0 (mkOfBlockMarks k M) (.ofR s)
        (fun tr stF => H (packRingTrace k tr (isOn stF))) =
        ∑ X : Fin (k + 1) → Fin 32 × Fin 32, ringTailMarksProb k s M X * H X
  | 0, s, M, H => by
      have h4 := chainMarksEval_4_eq_sum_last s (M 0) (fun m => H (fun _ => m))
      have hl : chainMarksEval 4 0 (mkOfBlockMarks 0 M) (.ofR s)
          (fun tr stF => H (packRingTrace 0 tr (isOn stF))) =
          chainMarksEval 4 0 (lastBlockMk (M 0)) (.ofR s)
            (fun t4 stF => H (fun _ => packTraceLast t4 (isOn stF))) := rfl
      rw [hl, h4]
      let e : (Fin 1 → Fin 32 × Fin 32) ≃ Fin 32 × Fin 32 := Equiv.funUnique (Fin 1) _
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun X _ => ?_
      have heq : (fun _ : Fin 1 => e X) = X := funext fun i => by fin_cases i; rfl
      rw [heq]; rfl
  | k + 1, s, M, H => by
      let Mr : Fin (k + 1) → BlockMark := fun j => M j.succ
      have heq_len : 5 * (k + 1) + 4 = (5 * k + 4) + 5 := by omega
      let mkCast : Fin ((5 * k + 4) + 5) → Option Bool := fun i =>
        mkOfBlockMarks (k + 1) M ⟨i.val, by have := i.isLt; omega⟩
      have hcast :
          chainMarksEval (5 * (k + 1) + 4) 0 (mkOfBlockMarks (k + 1) M) (.ofR s)
            (fun tr stF => H (packRingTrace (k + 1) tr (isOn stF))) =
          chainMarksEval ((5 * k + 4) + 5) 0 mkCast (.ofR s)
            (fun tr stF => H (Fin.cons (packTrace5 (head5Trace tr))
              (packRingTrace k (tail5Trace tr) (isOn stF)))) :=
        chainMarksEval_cast heq_len 0 _ _ (fun _ => rfl) (.ofR s) _ _ (fun _ _ => rfl)
      rw [hcast, chainMarksEval_step5_endR]
      have hmk_head : (fun i : Fin 5 => mkCast ⟨i.val, by omega⟩) = intraBlockMk (M 0) := by
        funext i; simp only [mkCast, mkOfBlockMarks, i.isLt, ↓reduceDIte]
      have hmk_tail : (fun i : Fin (5 * k + 4) => mkCast ⟨i.val + 5, by omega⟩) =
          setMk0 (carryU4 (M 0)) (mkOfBlockMarks k Mr) := by
        funext i
        dsimp only [mkCast, mkOfBlockMarks, setMk0, carryU4, Mr]
        rw [dif_neg (by omega)]
        by_cases hi0 : i.val = 0
        · simp only [hi0, zero_add, ↓reduceIte]
        · rw [if_neg (by omega), if_neg hi0]
          exact congrArg (mkOfBlockMarks k Mr) (Fin.ext (Nat.add_sub_cancel i.val 5))
      rw [hmk_head, hmk_tail]
      -- Evaluate inner tail chain for each `.ofR s_mid`
      have htail_val : ∀ (t5 : Fin 5 → Bool × Bool) (s_mid : RState),
          chainMarksEval (5 * k + 4) 0 (setMk0 (carryU4 (M 0)) (mkOfBlockMarks k Mr)) (.ofR s_mid)
            (fun tR stF => H (Fin.cons (packTrace5 (head5Trace (appendTrace5 t5 tR)))
              (packRingTrace k (tail5Trace (appendTrace5 t5 tR)) (isOn stF)))) =
          match carryU4 (M 0) with
          | none => ∑ Xr, ringTailMarksProb k s_mid Mr Xr * H (Fin.cons (packTrace5 t5) Xr)
          | some false => hitHaz 0 (.ofR s_mid) * ∑ Xr, ringTailMarksProb k .ON_P Mr Xr * H (Fin.cons (packTrace5 t5) Xr)
          | some true  => hitHaz 0 (.ofR s_mid) * ∑ Xr, ringTailMarksProb k .C4_1 Mr Xr * H (Fin.cons (packTrace5 t5) Xr) := by
        intro t5 s_mid
        simp only [head5Trace_append, tail5Trace_append]
        cases hcu : carryU4 (M 0) with
        | none =>
          rw [setMk0_none_mkOfBlockMarks]
          exact chainMarksEval_eq_sum_ringTailMarksProb k s_mid Mr (fun Xr => H (Fin.cons (packTrace5 t5) Xr))
        | some hit3 =>
          have hlen_succ : 5 * k + 4 = (5 * k + 3) + 1 := by omega
          have hstep0 :
              chainMarksEval (5 * k + 4) 0 (setMk0 (some hit3) (mkOfBlockMarks k Mr)) (.ofR s_mid)
                (fun tR stF => H (Fin.cons (packTrace5 t5) (packRingTrace k tR (isOn stF)))) =
              hitHaz 0 (.ofR s_mid) *
                chainMarksEval (5 * k + 4) 0 (mkOfBlockMarks k Mr)
                  (if hit3 then .ofR .C4_1 else .ofR .ON_P)
                  (fun tR stF => H (Fin.cons (packTrace5 t5) (packRingTrace k tR (isOn stF)))) := by
            have h1 : ∀ (n : ℕ) (mk : Fin (n + 1) → Option Bool) (hmk0 : mk 0 = none)
                (G : (Fin (n + 1) → Bool × Bool) → StepState → ℚ),
                chainMarksEval (n + 1) 0 (setMk0 (some hit3) mk) (.ofR s_mid) G =
                  hitHaz 0 (.ofR s_mid) * chainMarksEval (n + 1) 0 mk (if hit3 then .ofR .C4_1 else .ofR .ON_P) G := by
              intro n mk hmk0 G
              have hs0 : setMk0 (some hit3) mk 0 = some hit3 := rfl
              have hstail : (fun i : Fin n => setMk0 (some hit3) mk i.succ) = (fun i : Fin n => mk i.succ) := by
                funext i; simp [setMk0]
              dsimp only [chainMarksEval]
              rw [hs0, hmk0, hstail]
              exact stepMarkedEval_zero_eq s_mid hit3 _
            exact h1 (5 * k + 3) (mkOfBlockMarks k Mr) (mkOfBlockMarks_zero_eq_none k Mr) _
          rw [hstep0]
          cases hit3
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [chainMarksEval_eq_sum_ringTailMarksProb k .ON_P Mr (fun Xr => H (Fin.cons (packTrace5 t5) Xr))]
          · simp only [↓reduceIte]
            rw [chainMarksEval_eq_sum_ringTailMarksProb k .C4_1 Mr (fun Xr => H (Fin.cons (packTrace5 t5) Xr))]
      -- Replace outer 5-step evaluator by sum over `BlockOut` using `chainMarksEval_5_isOfR`
      have houter :
          chainMarksEval 5 0 (intraBlockMk (M 0)) (.ofR s)
            (fun t5 st5 =>
              chainMarksEval (5 * k + 4) 0 (setMk0 (carryU4 (M 0)) (mkOfBlockMarks k Mr)) st5
                (fun tR stF => H (Fin.cons (packTrace5 (head5Trace (appendTrace5 t5 tR)))
                  (packRingTrace k (tail5Trace (appendTrace5 t5 tR)) (isOn stF))))) =
          ∑ x : BlockOut, rawBlockMarksProb s (M 0) x *
            (match carryU4 (M 0) with
             | none => ∑ Xr, ringTailMarksProb k x.1 Mr Xr * H (Fin.cons x.2 Xr)
             | some false => hitHaz 0 (.ofR x.1) * ∑ Xr, ringTailMarksProb k .ON_P Mr Xr * H (Fin.cons x.2 Xr)
             | some true  => hitHaz 0 (.ofR x.1) * ∑ Xr, ringTailMarksProb k .C4_1 Mr Xr * H (Fin.cons x.2 Xr)) := by
        rw [chainMarksEval_5_isOfR]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [rawBlockMarksProb]
        rw [htail_val]
        have hpack : packTrace5 (fun i : Fin 5 => (Mean.bitAt x.2.1.val i, Mean.bitAt x.2.2.val i)) = x.2 := by
          have h : ∀ (a : Fin 32), packBits5 (fun i : Fin 5 => Mean.bitAt a.val i) = a := by decide +kernel
          exact Prod.ext (h x.2.1) (h x.2.2)
        rw [hpack]
      rw [houter]
      let e : (Fin 32 × Fin 32) × (Fin (k + 1) → Fin 32 × Fin 32) ≃ (Fin (k + 2) → Fin 32 × Fin 32) :=
        Fin.consEquiv (fun _ : Fin (k + 2) => Fin 32 × Fin 32)
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, ringTailMarksProb, Fin.cons_zero, Fin.cons_succ]
      cases hcu : carryU4 (M 0) with
      | none =>
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m0 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Xr _ => ?_
        simp only [blockMarksProb, hcu, Finset.sum_mul, mul_assoc]; rfl
      | some hit3 =>
        have hbm_none : intraBlockMk (M 0) = intraBlockMk .none := by
          cases hM0 : M 0 with
          | none => rfl
          | hit1 u =>
            rw [hM0] at hcu; dsimp only [carryU4] at hcu
            have hu4 : u.val = 4 := by by_contra hne; rw [if_neg hne] at hcu; cases hcu
            funext i; simp only [intraBlockMk, hu4]; split_ifs with h0 h5 <;> [rfl; omega; rfl]
          | hit3 u =>
            rw [hM0] at hcu; dsimp only [carryU4] at hcu
            have hu4 : u.val = 4 := by by_contra hne; rw [if_neg hne] at hcu; cases hcu
            funext i; simp only [intraBlockMk, hu4]; split_ifs with h0 h5 <;> [rfl; omega; rfl]
        have hraw_eq : ∀ x, rawBlockMarksProb s (M 0) x = rawBlockMarksProb s .none x := fun x => by
          simp only [rawBlockMarksProb, hbm_none]
        simp_rw [hraw_eq]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m0 _ => ?_
        cases hit3
        · -- `some false` → `.ON_P`
          simp only [blockMarksProb, hcu]
          have hrhs : ∀ Xr, (∑ s' : RState,
                (if s' = .ON_P then ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) * hitHaz 0 (.ofR s_mid) else 0) *
                  ringTailMarksProb k s' Mr Xr) * H (Fin.cons m0 Xr) =
              (∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) * hitHaz 0 (.ofR s_mid)) *
                (ringTailMarksProb k .ON_P Mr Xr * H (Fin.cons m0 Xr)) := fun Xr => by
            rw [Finset.sum_eq_single RState.ON_P]
            · simp [mul_assoc]
            · intro s' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hrhs_sum :
              (∑ Xr, (∑ s' : RState,
                (if s' = .ON_P then ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) * hitHaz 0 (.ofR s_mid) else 0) *
                  ringTailMarksProb k s' Mr Xr) * H (Fin.cons m0 Xr)) =
              ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) *
                (hitHaz 0 (.ofR s_mid) * ∑ Xr, ringTailMarksProb k .ON_P Mr Xr * H (Fin.cons m0 Xr)) := by
            simp_rw [hrhs, ← Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          exact hrhs_sum.symm
        · -- `some true` → `.C4_1`
          simp only [blockMarksProb, hcu]
          have hrhs : ∀ Xr, (∑ s' : RState,
                (if s' = .C4_1 then ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) * hitHaz 0 (.ofR s_mid) else 0) *
                  ringTailMarksProb k s' Mr Xr) * H (Fin.cons m0 Xr) =
              (∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) * hitHaz 0 (.ofR s_mid)) *
                (ringTailMarksProb k .C4_1 Mr Xr * H (Fin.cons m0 Xr)) := fun Xr => by
            rw [Finset.sum_eq_single RState.C4_1]
            · simp [mul_assoc]
            · intro s' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hrhs_sum :
              (∑ Xr, (∑ s' : RState,
                (if s' = .C4_1 then ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) * hitHaz 0 (.ofR s_mid) else 0) *
                  ringTailMarksProb k s' Mr Xr) * H (Fin.cons m0 Xr)) =
              ∑ s_mid : RState, rawBlockMarksProb s .none (s_mid, m0) *
                (hitHaz 0 (.ofR s_mid) * ∑ Xr, ringTailMarksProb k .C4_1 Mr Xr * H (Fin.cons m0 Xr)) := by
            simp_rw [hrhs, ← Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          exact hrhs_sum.symm

/-- Divergence-class-indexed block-2 marked transition kernel (`b = 2`, `l = 10..14` + `u = 4` at `l = 15`).
For `c ∈ 5..10`, cooldown excludes marks at `11..14`, while `u = 4` (`l = 15`) hits with `hitHaz 0 (.ofR s3)`. -/
def b2MarksProb (c : Fin 12) (bm : BlockMark) (x : BlockOut) : ℚ :=
  match c.val with
  | 0  => blockMarksProb .W2 bm x
  | 1  => blockMarksProb .W1_a bm x
  | 2  => blockMarksProb .W1_b bm x
  | 3  => blockMarksProb .W1_b bm x
  | 4  => blockMarksProb .W1_b bm x
  | 5  =>
    match bm with
    | .none => if x = (.W2, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
    | .hit1 u => if u.val = 4 ∧ x = (.ON_P, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W2) else 0
    | .hit3 u => if u.val = 4 ∧ x = (.C4_1, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W2) else 0
  | 6  =>
    match bm with
    | .none => if x = (.W1_a, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
    | .hit1 u => if u.val = 4 ∧ x = (.ON_P, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_a) else 0
    | .hit3 u => if u.val = 4 ∧ x = (.C4_1, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_a) else 0
  | 7  =>
    match bm with
    | .none => if x = (.W1_b, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
    | .hit1 u => if u.val = 4 ∧ x = (.ON_P, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
    | .hit3 u => if u.val = 4 ∧ x = (.C4_1, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
  | 8  =>
    match bm with
    | .none => if x = (.W1_b, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
    | .hit1 u => if u.val = 4 ∧ x = (.ON_P, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
    | .hit3 u => if u.val = 4 ∧ x = (.C4_1, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
  | 9  =>
    match bm with
    | .none => if x = (.W1_b, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
    | .hit1 u => if u.val = 4 ∧ x = (.ON_P, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
    | .hit3 u => if u.val = 4 ∧ x = (.C4_1, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
  | 10 =>
    match bm with
    | .none => if x = (.W1_b, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
    | .hit1 u => if u.val = 4 ∧ x = (.ON_P, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
    | .hit3 u => if u.val = 4 ∧ x = (.C4_1, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR .W1_b) else 0
  | _  => blockMarksProb .ON_0 bm x

theorem b2MarksProb_nonneg (c : Fin 12) (bm : BlockMark) (x : BlockOut) : 0 ≤ b2MarksProb c bm x := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;> simp only [b2MarksProb] <;> first
    | exact blockMarksProb_nonneg _ _ _
    | (cases bm <;> dsimp only <;> split_ifs <;> first | exact zero_le_one | exact le_rfl | exact hitHaz_nonneg 0 _)

/-- Exact 1-donor 8-ring-block marked measure for divergence class `c : Fin 12`. -/
def seamTailMarksProb (c : Fin 12) (M : Fin 8 → BlockMark) (X : Fin 8 → Fin 32 × Fin 32) : ℚ :=
  ∑ s3 : RState, b2MarksProb c (M 0) (s3, X 0) * ringTailMarksProb 6 s3 (fun j => M j.succ) (fun j => X j.succ)

theorem seamTailMarksProb_nonneg (c : Fin 12) (M : Fin 8 → BlockMark) (X : Fin 8 → Fin 32 × Fin 32) :
    0 ≤ seamTailMarksProb c M X :=
  Finset.sum_nonneg fun s3 _ => mul_nonneg (b2MarksProb_nonneg c _ _) (ringTailMarksProb_nonneg 6 s3 _ _)

/-- Abstract `pid`-independent 1-donor full 10-block marked measure on `FullTrace`. -/
def seamFullMarksProb (M : Fin 8 → BlockMark) (T : FullTrace) : ℚ :=
  ∑ c : Fin 12,
    if T ⟨0, by decide⟩ = b0Mask c ∧ T ⟨1, by decide⟩ = b1Mask c then
      divWeight c * seamTailMarksProb c M (fun j : Fin 8 => T ⟨j.val + 2, by omega⟩)
    else 0

theorem seamFullMarksProb_nonneg (M : Fin 8 → BlockMark) (T : FullTrace) : 0 ≤ seamFullMarksProb M T :=
  Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact mul_nonneg (divWeight_nonneg c) (seamTailMarksProb_nonneg c M _)
    · exact le_rfl

/-- Real 1-donor full 10-block marked measure on `FullTrace` for block-mark vector `M : Fin 8 → BlockMark`. -/
noncomputable def realFullMarksProb (p : Pos) (pid : PathID) (M : Fin 8 → BlockMark) (T : FullTrace) : ℚ :=
  (pCard (fun a => matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M) a ∧ singleFullTrace p pid a = T) : ℚ) /
    ((2 ^ 50 : ℕ) : ℚ)

theorem realFullMarksProb_nonneg (p : Pos) (pid : PathID) (M : Fin 8 → BlockMark) (T : FullTrace) :
    0 ≤ realFullMarksProb p pid M T :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_realFullMarksProb (p : Pos) (pid : PathID) (M : Fin 8 → BlockMark) (G : FullTrace → ℚ) :
    ∑ T : FullTrace, realFullMarksProb p pid M T * G T =
      pSum (matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M)) (fun a => G (singleFullTrace p pid a)) /
        ((2 ^ 50 : ℕ) : ℚ) := by
  unfold realFullMarksProb
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  refine congrArg (· / ((2 ^ 50 : ℕ) : ℚ)) ?_
  have hfib : ∀ T : FullTrace,
      (pCard (fun a => matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M) a ∧ singleFullTrace p pid a = T) : ℚ) * G T =
      ∑ a ∈ (pFinset (matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M))).filter (fun a => singleFullTrace p pid a = T),
        G (singleFullTrace p pid a) := by
    intro T
    have hset : pFinset (fun a => matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M) a ∧ singleFullTrace p pid a = T) =
        (pFinset (matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M))).filter (fun a => singleFullTrace p pid a = T) := by
      ext a; simp [mem_pFinset]
    rw [pCard_def, hset, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  simp_rw [hfib]
  rw [Finset.sum_fiberwise_of_maps_to (g := singleFullTrace p pid) (fun _ _ => Finset.mem_univ _)]
  unfold pSum; rfl

theorem sum_seamFullMarksProb (M : Fin 8 → BlockMark) (G : FullTrace → ℚ) :
    ∑ T : FullTrace, seamFullMarksProb M T * G T =
      ∑ c : Fin 12, divWeight c *
        ∑ X : Fin 8 → Fin 32 × Fin 32, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) := by
  unfold seamFullMarksProb
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  let e : ((Fin 32 × Fin 32) × (Fin 32 × Fin 32) × (Fin 8 → Fin 32 × Fin 32)) ≃ FullTrace :=
    { toFun := fun p => cons2Trace p.1 p.2.1 p.2.2
      invFun := fun T => (T ⟨0, by decide⟩, T ⟨1, by decide⟩, fun j => T ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨_, _, _⟩ => by
        apply Prod.ext; · rfl
        apply Prod.ext; · rfl
        funext j; simp [cons2Trace]
      right_inv := fun T => by
        funext b; simp only [cons2Trace]; split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; apply Fin.ext; dsimp only; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have h0 : ∀ m0 : Fin 32 × Fin 32,
      (∑ p : (Fin 32 × Fin 32) × (Fin 8 → Fin 32 × Fin 32),
        (if e (m0, p) ⟨0, by decide⟩ = b0Mask c ∧ e (m0, p) ⟨1, by decide⟩ = b1Mask c then
          divWeight c * seamTailMarksProb c M (fun j : Fin 8 => e (m0, p) ⟨j.val + 2, by omega⟩)
        else 0) * G (e (m0, p))) =
      if m0 = b0Mask c then
        divWeight c * ∑ X : Fin 8 → Fin 32 × Fin 32, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X)
      else 0 := by
    intro m0
    rw [Fintype.sum_prod_type]
    have h0_eq : ∀ m1 X, e (m0, m1, X) ⟨0, by decide⟩ = m0 := fun _ _ => rfl
    have h1_eq : ∀ m1 X, e (m0, m1, X) ⟨1, by decide⟩ = m1 := fun _ _ => rfl
    have h2_eq : ∀ m1 X, (fun j : Fin 8 => e (m0, m1, X) ⟨j.val + 2, by omega⟩) = X := fun _ _ => by
      funext j; simp [e, cons2Trace]
    simp_rw [h0_eq, h1_eq, h2_eq]
    by_cases hm0 : m0 = b0Mask c
    · subst hm0; simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (b1Mask c)]
      · simp only [↓reduceIte, mul_assoc, Finset.mul_sum]; rfl
      · intro m1 _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hm0, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  trans (∑ m0 : Fin 32 × Fin 32,
    if m0 = b0Mask c then
      divWeight c * ∑ X : Fin 8 → Fin 32 × Fin 32, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X)
    else 0)
  · exact Finset.sum_congr rfl fun m0 _ => h0 m0
  · rw [Finset.sum_eq_single (b0Mask c)]
    · simp
    · intro m0 _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem divClass_delta_loc (p : Pos) (pid a : PathID) (c : Fin 12)
    (hc : divClass pid a = c) :
    (c.val = 11 → delta (pathOf p a) (pathOf p pid) 10 = 0) ∧
    (c.val = 0 → delta (pathOf p a) (pathOf p pid) 0 =
      (if (pathOf p pid).root then (-2 : ℤ) else 2) % (RING_M : ℤ)) ∧
    (1 ≤ c.val → c.val < 11 →
      delta (pathOf p a) (pathOf p pid) c.val =
        (if (pathOf p pid).branch (c.val - 1) then (-2 : ℤ) else 2) % (RING_M : ℤ)) := by
  obtain ⟨hlo, hhi⟩ := (divClass_iff_bits pid a c).mp hc
  have hroot : 0 < c.val → (pathOf p a).root = (pathOf p pid).root := fun h0 => by
    have h1 := pathBit_pathOf p a (i := 0) (by decide)
    have h2 := pathBit_pathOf p pid (i := 0) (by decide)
    simp only [pathBit] at h1 h2
    exact bit_inj (h1.trans ((congrArg bit (hlo 0 h0)).trans h2.symm))
  have hbr_eq : ∀ j, j + 1 < c.val → (pathOf p a).branch j = (pathOf p pid).branch j := fun j hj =>
    bit_inj (by
      have hj50 : j + 1 < 50 := by have := c.isLt; omega
      have h1 := pathBit_pathOf p a hj50
      have h2 := pathBit_pathOf p pid hj50
      simp only [pathBit, bits] at h1 h2
      rw [h1, h2, hlo (j + 1) hj])
  have hidx_eq : ∀ l, l < c.val → (pathOf p a).index l = (pathOf p pid).index l := by
    intro l; induction l with
    | zero => intro h0; rw [Route.index, Route.index, hroot h0]
    | succ j ih => intro hj; rw [Route.index, Route.index, ih (by omega), hbr_eq j hj]
  refine ⟨fun h11 => (delta_zero _ _ 10).mpr (hidx_eq 10 (by omega)), fun h0 => ?_, fun hk hk11 => ?_⟩
  · have hne : (pathOf p a).root ≠ (pathOf p pid).root := by
      intro heq
      have h1 := pathBit_pathOf p a (i := 0) (by decide)
      have h2 := pathBit_pathOf p pid (i := 0) (by decide)
      simp only [pathBit] at h1 h2
      exact (hhi (by omega)) (by simpa [h0] using bit_inj (h1.symm.trans ((congrArg bit heq).trans h2)))
    cases ha : (pathOf p a).root <;> cases hp : (pathOf p pid).root
    · exact (hne (ha.trans hp.symm)).elim
    · simp only [delta, GateA.PrimeRing.relU, GateA.PrimeRing.walkPosInt, ha, hp, ↓reduceIte]; decide +kernel
    · simp only [delta, GateA.PrimeRing.relU, GateA.PrimeRing.walkPosInt, ha, hp, Bool.false_eq_true, ↓reduceIte]; decide +kernel
    · exact (hne (ha.trans hp.symm)).elim
  · let k := c.val - 1
    have hck : k + 1 = c.val := by omega
    have hbr_ne : (pathOf p a).branch k ≠ (pathOf p pid).branch k := by
      intro he
      have h1 := pathBit_pathOf p a (i := k + 1) (by omega)
      have h2 := pathBit_pathOf p pid (i := k + 1) (by omega)
      simp only [pathBit, bits] at h1 h2
      exact (hhi hk11) (by simpa [hck] using bit_inj (h1.symm.trans ((congrArg bit he).trans h2)))
    rw [← hck]; exact on_step_diff_delta_m (pathOf p a) (pathOf p pid) k (hidx_eq k (by omega)) hbr_ne

private theorem mkOfBlockMarks_succ_lt5 {k : ℕ} (M : Fin (k + 2) → BlockMark) (i : Fin (5 * (k + 1) + 4))
    (hi : i.val < 5) :
    mkOfBlockMarks (k + 1) M i = intraBlockMk (M 0) ⟨i.val, hi⟩ := by
  simp only [mkOfBlockMarks, hi, ↓reduceDIte]

private theorem mkOfBlockMarks_succ_eq5 {k : ℕ} (M : Fin (k + 2) → BlockMark) (i : Fin (5 * (k + 1) + 4))
    (hi : i.val = 5) :
    mkOfBlockMarks (k + 1) M i = carryU4 (M 0) := by
  unfold mkOfBlockMarks
  rw [dif_neg (by omega), if_pos hi]
  cases M 0 <;> rfl

private theorem mkOfBlockMarks_succ_gt5 {k : ℕ} (M : Fin (k + 2) → BlockMark) (i : Fin (5 * (k + 1) + 4))
    (hi : 5 < i.val) :
    mkOfBlockMarks (k + 1) M i = mkOfBlockMarks k (fun j => M j.succ) ⟨i.val - 5, by have := i.isLt; omega⟩ := by
  conv_lhs => unfold mkOfBlockMarks
  rw [dif_neg (by omega), if_neg (by omega)]

private theorem matchesMarks_shift5 (p : Pos) (r : Route) (M : Fin 8 → BlockMark)
    (hno4 : ∀ i : Fin 5, intraBlockMk (M 0) i = none) (a : PathID) :
    matchesMarks p r 10 (mkOfBlockMarks 7 M) a ↔
      matchesMarks p r 15 (setMk0 (carryU4 (M 0)) (mkOfBlockMarks 6 (fun j => M j.succ))) a := by
  constructor
  · intro hm i ht hi
    have hi_lt := i.isLt
    have hi5 : mkOfBlockMarks 7 M ⟨i.val + 5, by omega⟩ = some ht := by
      by_cases hi0 : i.val = 0
      · rw [mkOfBlockMarks_succ_eq5 M ⟨i.val + 5, by omega⟩ (by dsimp only; omega)]
        simpa only [setMk0, hi0, ↓reduceIte] using hi
      · rw [mkOfBlockMarks_succ_gt5 M ⟨i.val + 5, by omega⟩ (by dsimp only; omega)]
        simp only [setMk0, hi0, ↓reduceIte] at hi
        simpa only [Nat.add_sub_cancel] using hi
    simpa only [show 10 + (i.val + 5) = 15 + i.val by omega] using hm ⟨i.val + 5, by omega⟩ ht hi5
  · intro hm i ht hi
    have hi_lt := i.isLt
    by_cases hi5 : i.val < 5
    · rw [mkOfBlockMarks_succ_lt5 M i hi5, hno4 ⟨i.val, hi5⟩] at hi; cases hi
    · have htail : setMk0 (carryU4 (M 0)) (mkOfBlockMarks 6 (fun j => M j.succ)) ⟨i.val - 5, by omega⟩ = some ht := by
        by_cases h5' : i.val = 5
        · simp only [setMk0, show i.val - 5 = 0 by omega, ↓reduceIte]
          rwa [mkOfBlockMarks_succ_eq5 M i h5'] at hi
        · simp only [setMk0, show i.val - 5 ≠ 0 by omega, ↓reduceIte]
          rwa [mkOfBlockMarks_succ_gt5 M i (by omega)] at hi
      simpa only [show 15 + (i.val - 5) = 10 + i.val by omega] using hm ⟨i.val - 5, by omega⟩ ht htail

private theorem chainMarksEval_setMk0 (n : ℕ) (s : RState) (hit3 : Bool)
    (mk : Fin (n + 1) → Option Bool) (hmk0 : mk 0 = none)
    (G : (Fin (n + 1) → Bool × Bool) → StepState → ℚ) :
    chainMarksEval (n + 1) 0 (setMk0 (some hit3) mk) (.ofR s) G =
      hitHaz 0 (.ofR s) * chainMarksEval (n + 1) 0 mk (if hit3 then .ofR .C4_1 else .ofR .ON_P) G := by
  have hs0 : setMk0 (some hit3) mk 0 = some hit3 := rfl
  have hst : (fun i : Fin n => setMk0 (some hit3) mk i.succ) = (fun i : Fin n => mk i.succ) :=
    funext fun i => by simp [setMk0]
  dsimp only [chainMarksEval]
  rw [hs0, hmk0, hst]
  exact stepMarkedEval_zero_eq s hit3 _

/-- **1-Donor Marked Full-Trace Stochastic Domination (`single_fullTrace_marks_dom`)**:
For ANY target `pid`, ANY block-mark vector `M : Fin 8 → BlockMark`, and ANY nonneg monotone
`G : FullTrace → ℚ`, the real marked 1-donor expectation is dominated by `seamFullMarksProb M`! -/
theorem single_fullTrace_marks_dom (p : Pos) (pid : PathID) (M : Fin 8 → BlockMark)
    (G : FullTrace → ℚ) (hG_nn : ∀ T, 0 ≤ G T)
    (hG_mono : ∀ T1 T2, fullTraceLe T1 T2 → G T1 ≤ G T2) :
    ∑ T : FullTrace, realFullMarksProb p pid M T * G T ≤
      ∑ T : FullTrace, seamFullMarksProb M T * G T := by
  rw [sum_realFullMarksProb, sum_seamFullMarksProb]
  let r := pathOf p pid
  let mk39 := mkOfBlockMarks 7 M
  have hpart :
      pSum (matchesMarks p r 10 mk39) (fun a => G (singleFullTrace p pid a)) =
      ∑ c : Fin 12, pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a)
        (fun a => G (singleFullTrace p pid a)) := by
    unfold pSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := divClass pid) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; ext a; simp [mem_pFinset, and_comm]
  rw [hpart, Finset.sum_div]
  refine Finset.sum_le_sum fun c _ => ?_
  have h250_pos : (0 : ℚ) < ((2 ^ 50 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.two_pow_pos 50)
  rw [← divClass_card_div pid c, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ h250_pos.le
  rw [← pCard_eq_card (fun a : PathID => divClass pid a = c)]
  have hmono8 : MonoG 39 (fun tr on49 => G (cons2Trace (b0Mask c) (b1Mask c) (packRingTrace 7 tr on49))) :=
    ⟨fun _ _ => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => by
      simp only [cons2Trace]; split_ifs <;> [exact mask2Le_refl _; exact mask2Le_refl _; exact packRingTrace_mono 7 ht hb _]⟩
  have hmono7 : MonoG 34 (fun tr on49 =>
      G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) (packRingTrace 6 tr on49)))) :=
    ⟨fun _ _ => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => by
      simp only [cons2Trace]; split_ifs
      · exact mask2Le_refl _
      · exact mask2Le_refl _
      · by_cases h2 : b.val = 2
        · simp [h2, mask2Le_refl]
        · have hs : (⟨b.val - 2, by omega⟩ : Fin 8) = Fin.succ ⟨b.val - 3, by omega⟩ := Fin.ext (by simp; omega)
          rw [hs, Fin.cons_succ, Fin.cons_succ]; exact packRingTrace_mono 6 ht hb _⟩
  have hft8 : ∀ a, divClass pid a = c →
      singleFullTrace p pid a = cons2Trace (b0Mask c) (b1Mask c) (packRingTrace 7 (remTrace p r a 10 39) (termOn p r a)) := by
    intro a ha; obtain ⟨hb0, hb1⟩ := divClass_b0_b1_masks p pid a c ha
    funext b; simp only [singleFullTrace, cons2Trace]; split_ifs with h0 h1
    · rw [show b = ⟨0, by decide⟩ from Fin.ext h0, hb0]
    · rw [show b = ⟨1, by decide⟩ from Fin.ext h1, hb1]
    · have hp := packRingTrace_remTrace 7 p pid a 2 (by decide) ⟨b.val - 2, by omega⟩
      rw [show (⟨2 + (b.val - 2), by omega⟩ : Fin 10) = b from Fin.ext (by dsimp only; omega)] at hp; exact hp.symm
  have hft7 : ∀ a, divClass pid a = c → 5 ≤ c.val → c.val ≤ 10 →
      singleFullTrace p pid a =
        cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) (packRingTrace 6 (remTrace p r a 15 34) (termOn p r a))) := by
    intro a ha h5 h10; obtain ⟨hb0, hb1⟩ := divClass_b0_b1_masks p pid a c ha
    have hb2 := (divClass_b2_zero_and_alive p pid a c ha h5 h10).1
    funext b; simp only [singleFullTrace, cons2Trace]; split_ifs with h0 h1
    · rw [show b = ⟨0, by decide⟩ from Fin.ext h0, hb0]
    · rw [show b = ⟨1, by decide⟩ from Fin.ext h1, hb1]
    · by_cases h2 : b.val = 2
      · rw [show (⟨b.val - 2, by omega⟩ : Fin 8) = 0 from Fin.ext (by dsimp only; omega), Fin.cons_zero,
          show b = ⟨2, by decide⟩ from Fin.ext h2, hb2]
      · rw [show (⟨b.val - 2, by omega⟩ : Fin 8) = Fin.succ ⟨b.val - 3, by omega⟩ from Fin.ext (by simp; omega), Fin.cons_succ]
        have hp := packRingTrace_remTrace 6 p pid a 3 (by decide) ⟨b.val - 3, by omega⟩
        rw [show (⟨3 + (b.val - 3), by omega⟩ : Fin 10) = b from Fin.ext (by dsimp only; omega)] at hp; exact hp.symm
  have hactive : ∀ (s0 : RState), (∀ x, b2MarksProb c (M 0) x = blockMarksProb s0 (M 0) x) →
      chainMarksEval 39 (uOf 10) mk39 (.ofR s0)
        (fun tr stF => G (cons2Trace (b0Mask c) (b1Mask c) (packRingTrace 7 tr (isOn stF)))) =
      ∑ X : Fin 8 → Fin 32 × Fin 32, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) := by
    intro s0 hb2eq
    change chainMarksEval (5 * 7 + 4) 0 (mkOfBlockMarks 7 M) (.ofR s0) _ = _
    rw [chainMarksEval_eq_sum_ringTailMarksProb 7 s0 M (fun X => G (cons2Trace (b0Mask c) (b1Mask c) X))]
    refine Finset.sum_congr rfl fun X _ => congrArg (· * _) ?_
    simp only [ringTailMarksProb, seamTailMarksProb, hb2eq]
  -- Dispatch by class: c = 0, c ∈ 1..4, c ∈ 5..10, c = 11
  have hcase_act14 : ∀ (h1 : 1 ≤ c.val) (h4 : c.val ≤ 4) (s0 : RState)
      (hb2 : ∀ x, b2MarksProb c (M 0) x = blockMarksProb s0 (M 0) x)
      (hdom0 : offDom false (10 - c.val) (uOf 10) (.ofR s0)),
      pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ X, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) := by
    intro h1 h4 s0 hb2 hdom0
    rw [pSum_congr (fun a ha => congrArg G (hft8 a ha.1)), ← hactive s0 hb2]
    let u₀ : ℤ := if r.branch (c.val - 1) then -2 else 2
    have hal : ∀ a, (divClass pid a = c ∧ alivePath p r c.val (10 - c.val) u₀ a) ↔ divClass pid a = c := fun a =>
      ⟨And.left, fun ha => ⟨ha, by simpa [u₀, show c.val ≠ 0 by omega] using divClass_alive_to_10 p pid a c ha h4⟩⟩
    have hdom := (single_layer_dom_marks p r 39 10 (by decide) mk39 _ hmono8).2 c.val (by omega)
      false u₀ (reset_ite_pm2_m (r.branch (c.val - 1))) (fun h => by cases h)
      (fun a => divClass pid a = c)
      (fun a b hab => divClass_depends_prefix pid c (by omega) (Or.inl le_rfl) hab)
      (fun a ha => (divClass_delta_loc p pid a c ha).2.2 h1 (by omega))
      (.ofR s0) hdom0
    rw [pSum_ext _ (fun a => and_congr_left' (hal a)), pCard_ext hal] at hdom; exact hdom
  have hcase_0 : c.val = 0 → (∀ x, b2MarksProb c (M 0) x = blockMarksProb .W2 (M 0) x) →
      pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ X, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) := by
    intro hc0 hb2
    rw [pSum_congr (fun a ha => congrArg G (hft8 a ha.1)), ← hactive .W2 hb2]
    let u₀ : ℤ := if r.root then -2 else 2
    have hal : ∀ a, (divClass pid a = c ∧ alivePath p r 0 (10 - 0) u₀ a) ↔ divClass pid a = c := fun a =>
      ⟨And.left, fun ha => ⟨ha, by simpa only [hc0, ↓reduceIte] using divClass_alive_to_10 p pid a c ha (by omega)⟩⟩
    have hdom := (single_layer_dom_marks p r 39 10 (by decide) mk39 _ hmono8).2 0 (by decide)
      false u₀ (reset_ite_pm2_m r.root) (fun h => by cases h)
      (fun a => divClass pid a = c)
      (fun a b hab => divClass_depends_prefix pid c (by decide) (Or.inl (by omega)) hab)
      (fun a ha => (divClass_delta_loc p pid a c ha).2.1 hc0)
      (.ofR .W2) (by simp [offDom, uOf])
    rw [pSum_ext _ (fun a => and_congr_left' (hal a)), pCard_ext hal] at hdom; exact hdom
  have hcase_11 : c.val = 11 → (∀ x, b2MarksProb c (M 0) x = blockMarksProb .ON_0 (M 0) x) →
      pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ X, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) := by
    intro hc11 hb2
    rw [pSum_congr (fun a ha => congrArg G (hft8 a ha.1)), ← hactive .ON_0 hb2]
    exact (single_layer_dom_marks p r 39 10 (by decide) mk39 _ hmono8).1
      (fun a => divClass pid a = c)
      (fun a b hab => divClass_depends_prefix pid c (by decide) (Or.inr ⟨hc11, le_rfl⟩) hab)
      (fun a ha => (divClass_delta_loc p pid a c ha).1 hc11)
  have hcase_z510 : ∀ (h5 : 5 ≤ c.val) (h10 : c.val ≤ 10) (s3 : RState)
      (hb2 : ∀ x, b2MarksProb c (M 0) x = match M 0 with
        | .none => if x = (s3, (⟨0, by decide⟩, ⟨0, by decide⟩)) then 1 else 0
        | .hit1 u => if u.val = 4 ∧ x = (.ON_P, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR s3) else 0
        | .hit3 u => if u.val = 4 ∧ x = (.C4_1, (⟨0, by decide⟩, ⟨0, by decide⟩)) then hitHaz 0 (.ofR s3) else 0)
      (hdom0 : offDom false (15 - c.val) (uOf 15) (.ofR s3)),
      pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) ≤
        (pCard (fun a => divClass pid a = c) : ℚ) *
          ∑ X, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) := by
    intro h5 h10 s3 hb2 hdom0
    let u₀ : ℤ := if r.branch (c.val - 1) then -2 else 2
    let Mr : Fin 7 → BlockMark := fun j => M j.succ
    have hcool_kill : ∀ (u : Fin 5) (hit3 : Bool), u.val < 4 →
        mk39 ⟨u.val + 1, by omega⟩ = some hit3 →
        ∀ a, ¬ (divClass pid a = c ∧ matchesMarks p r 10 mk39 a) := by
      intro u hit3 hu4 hmk a ⟨ha, hm⟩
      have hdel_c := (divClass_delta_loc p pid a c ha).2.2 (by omega) (by omega)
      have hdel_hit := hm ⟨u.val + 1, by omega⟩ hit3 hmk
      dsimp only at hdel_hit
      have hgap : 10 + (u.val + 1) - c.val ≤ 9 := by omega
      have hsum : c.val + (10 + (u.val + 1) - c.val) = 10 + (u.val + 1) := by omega
      cases hit3
      · have hcd := cooldown (pathOf p a) r c.val (10 + (u.val + 1) - c.val) hgap u₀
          (by cases r.branch (c.val - 1) <;> simp [u₀]) hdel_c (markTarget r (10 + (u.val + 1)) false)
          (by unfold markTarget; cases r.branch (10 + (u.val + 1) - 1) <;> simp)
        rw [hsum] at hcd; exact hcd hdel_hit
      · have hcd := cooldown_hit3_c2 (pathOf p a) r (l₀ := c.val) (d := 10 + (u.val + 1) - c.val) hgap
          (reset_ite_pm2_m (r.branch (c.val - 1))) (markTarget_targets3 r (10 + (u.val + 1)))
        have hadv : advance c.val (10 + (u.val + 1) - c.val) u₀ (pathOf p a) r = delta (pathOf p a) r (10 + (u.val + 1)) := by
          rw [← advance_mod, ← hdel_c, advance_eq, hsum]
        rw [hadv] at hcd; exact hcd hdel_hit
    have hsum_nonneg : 0 ≤ (pCard (fun a => divClass pid a = c) : ℚ) *
        ∑ X, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun X _ => mul_nonneg (seamTailMarksProb_nonneg c M X) (hG_nn _))
    have hfinish15 :
        (∀ a, matchesMarks p r 10 mk39 a ↔ matchesMarks p r 15 (setMk0 (carryU4 (M 0)) (mkOfBlockMarks 6 Mr)) a) →
        pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) ≤
          (pCard (fun a => divClass pid a = c) : ℚ) *
            chainMarksEval 34 (uOf 15) (setMk0 (carryU4 (M 0)) (mkOfBlockMarks 6 Mr)) (.ofR s3)
              (fun tr stF => G (cons2Trace (b0Mask c) (b1Mask c)
                (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) (packRingTrace 6 tr (isOn stF))))) := by
      intro hm15
      rw [pSum_congr (fun a ha => congrArg G (hft7 a ha.1 h5 h10)),
        pSum_ext _ (fun a => and_congr_right fun _ => hm15 a)]
      have hal : ∀ a, (divClass pid a = c ∧ alivePath p r c.val (15 - c.val) u₀ a) ↔ divClass pid a = c := fun a =>
        ⟨And.left, fun ha => ⟨ha, (divClass_b2_zero_and_alive p pid a c ha h5 h10).2⟩⟩
      have hdom := (single_layer_dom_marks p r 34 15 (by decide) (setMk0 (carryU4 (M 0)) (mkOfBlockMarks 6 Mr))
        _ hmono7).2 c.val (by omega) false u₀ (reset_ite_pm2_m (r.branch (c.val - 1))) (fun h => by cases h)
        (fun a => divClass pid a = c)
        (fun a b hab => divClass_depends_prefix pid c (by omega) (Or.inl le_rfl) hab)
        (fun a ha => (divClass_delta_loc p pid a c ha).2.2 (by omega) (by omega))
        (.ofR s3) hdom0
      rw [pSum_ext _ (fun a => and_congr_left' (hal a)), pCard_ext hal] at hdom
      exact hdom
    have hrhs_m2 :
        ∑ X, seamTailMarksProb c M X * G (cons2Trace (b0Mask c) (b1Mask c) X) =
        ∑ Xr : Fin 7 → Fin 32 × Fin 32,
          seamTailMarksProb c M (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) Xr) *
            G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) Xr)) := by
      let e8 : (Fin 32 × Fin 32) × (Fin 7 → Fin 32 × Fin 32) ≃ (Fin 8 → Fin 32 × Fin 32) :=
        Fin.consEquiv (fun _ : Fin 8 => Fin 32 × Fin 32)
      rw [← e8.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_eq_single ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 32 × Fin 32) ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro m2 _ hne
      refine Finset.sum_eq_zero fun Xr _ => ?_
      have hs0 : seamTailMarksProb c M (e8 (m2, Xr)) = 0 := by
        simp only [seamTailMarksProb, e8, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
        refine Finset.sum_eq_zero fun s' _ => ?_
        rw [hb2]
        cases hM : M 0 with
        | none => dsimp only; rw [if_neg (fun h => hne (congrArg Prod.snd h)), zero_mul]
        | hit1 u => dsimp only; rw [if_neg (fun h => hne (congrArg Prod.snd h.2)), zero_mul]
        | hit3 u => dsimp only; rw [if_neg (fun h => hne (congrArg Prod.snd h.2)), zero_mul]
      rw [hs0, zero_mul]
    have hstep0_gen : ∀ hit3 : Bool,
        chainMarksEval 34 (uOf 15) (setMk0 (some hit3) (mkOfBlockMarks 6 Mr)) (.ofR s3)
          (fun tr stF => G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) (packRingTrace 6 tr (isOn stF))))) =
        hitHaz 0 (.ofR s3) *
          chainMarksEval 34 0 (mkOfBlockMarks 6 Mr) (if hit3 then .ofR .C4_1 else .ofR .ON_P)
            (fun tr stF => G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) (packRingTrace 6 tr (isOn stF))))) :=
      fun hit3 => chainMarksEval_setMk0 33 s3 hit3 (mkOfBlockMarks 6 Mr) (mkOfBlockMarks_zero_eq_none 6 Mr) _
    cases hM0 : M 0 with
    | none =>
      have hm15 := matchesMarks_shift5 p r M (fun i => by simp [hM0, intraBlockMk])
      refine (hfinish15 hm15).trans (le_of_eq (congrArg ((pCard (fun a => divClass pid a = c) : ℚ) * ·) ?_))
      rw [hrhs_m2, show carryU4 (M 0) = none by simp [hM0, carryU4], setMk0_none_mkOfBlockMarks]
      change chainMarksEval (5 * 6 + 4) 0 (mkOfBlockMarks 6 Mr) (.ofR s3) _ = _
      rw [chainMarksEval_eq_sum_ringTailMarksProb 6 s3 Mr
        (fun Xr => G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) Xr)))]
      refine Finset.sum_congr rfl fun Xr _ => congrArg (· * _) ?_
      simp only [seamTailMarksProb, Fin.cons_zero, Fin.cons_succ]
      simp_rw [hb2, hM0]
      rw [Finset.sum_eq_single s3] <;> [simp [Mr]; (intro s' _ hne; rw [if_neg (fun h => hne (congrArg Prod.fst h)), zero_mul]); (intro h; exact absurd (Finset.mem_univ _) h)]
    | hit1 u =>
      by_cases hu4 : u.val < 4
      · have hmk : mk39 ⟨u.val + 1, by omega⟩ = some false := by
          rw [show mk39 = mkOfBlockMarks 7 M from rfl, mkOfBlockMarks_succ_lt5 M _ (by dsimp only; omega), hM0]; simp [intraBlockMk]
        have hz : pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) = 0 := by
          rw [pSum_ext _ fun a => iff_false_intro (hcool_kill u false hu4 hmk a)]; unfold pSum pFinset; simp
        rw [hz]; exact hsum_nonneg
      · have hu4eq : u.val = 4 := by have := u.isLt; omega
        have hm15 := matchesMarks_shift5 p r M (fun i => by simp only [hM0, intraBlockMk, hu4eq]; split_ifs <;> [rfl; omega; rfl])
        refine (hfinish15 hm15).trans (le_of_eq (congrArg ((pCard (fun a => divClass pid a = c) : ℚ) * ·) ?_))
        rw [hrhs_m2, show carryU4 (M 0) = some false by simp [hM0, carryU4, hu4eq], hstep0_gen false, if_neg Bool.false_ne_true]
        change hitHaz 0 (.ofR s3) * chainMarksEval (5 * 6 + 4) 0 (mkOfBlockMarks 6 Mr) (.ofR .ON_P) _ = _
        rw [chainMarksEval_eq_sum_ringTailMarksProb 6 .ON_P Mr
          (fun Xr => G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) Xr))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun Xr _ => by
          rw [← mul_assoc]; refine congrArg (· * _) ?_
          simp only [seamTailMarksProb, Fin.cons_zero, Fin.cons_succ]
          simp_rw [hb2, hM0, hu4eq, true_and]
          rw [Finset.sum_eq_single RState.ON_P] <;> [simp [Mr]; (intro s' _ hne; rw [if_neg (fun h => hne (congrArg Prod.fst h)), zero_mul]); (intro h; exact absurd (Finset.mem_univ _) h)]
    | hit3 u =>
      by_cases hu4 : u.val < 4
      · have hmk : mk39 ⟨u.val + 1, by omega⟩ = some true := by
          rw [show mk39 = mkOfBlockMarks 7 M from rfl, mkOfBlockMarks_succ_lt5 M _ (by dsimp only; omega), hM0]; simp [intraBlockMk]
        have hz : pSum (fun a => divClass pid a = c ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) = 0 := by
          rw [pSum_ext _ fun a => iff_false_intro (hcool_kill u true hu4 hmk a)]; unfold pSum pFinset; simp
        rw [hz]; exact hsum_nonneg
      · have hu4eq : u.val = 4 := by have := u.isLt; omega
        have hm15 := matchesMarks_shift5 p r M (fun i => by simp only [hM0, intraBlockMk, hu4eq]; split_ifs <;> [rfl; omega; rfl])
        refine (hfinish15 hm15).trans (le_of_eq (congrArg ((pCard (fun a => divClass pid a = c) : ℚ) * ·) ?_))
        rw [hrhs_m2, show carryU4 (M 0) = some true by simp [hM0, carryU4, hu4eq], hstep0_gen true, if_pos rfl]
        change hitHaz 0 (.ofR s3) * chainMarksEval (5 * 6 + 4) 0 (mkOfBlockMarks 6 Mr) (.ofR .C4_1) _ = _
        rw [chainMarksEval_eq_sum_ringTailMarksProb 6 .C4_1 Mr
          (fun Xr => G (cons2Trace (b0Mask c) (b1Mask c) (Fin.cons (⟨0, by decide⟩, ⟨0, by decide⟩) Xr))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun Xr _ => by
          rw [← mul_assoc]; refine congrArg (· * _) ?_
          simp only [seamTailMarksProb, Fin.cons_zero, Fin.cons_succ]
          simp_rw [hb2, hM0, hu4eq, true_and]
          rw [Finset.sum_eq_single RState.C4_1] <;> [simp [Mr]; (intro s' _ hne; rw [if_neg (fun h => hne (congrArg Prod.fst h)), zero_mul]); (intro h; exact absurd (Finset.mem_univ _) h)]
  fin_cases c
  · exact hcase_0 rfl (fun _ => rfl)
  · exact hcase_act14 (by decide) (by decide) .W1_a (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_act14 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_act14 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_act14 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W2 (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_a (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_z510 (by decide) (by decide) .W1_b (fun _ => rfl) (by simp [offDom, uOf])
  · exact hcase_11 rfl (fun _ => rfl)

/-! #### 5c. Exact 8-Block `bothDirect` DP (`ringCombBothDirectExact`, `avgPaths_ringBDOnly_excess_le`) -/

/-- Exact 1-block coverage expectation with arbitrary bit `u : Fin 5` of `mc` forced to `true`. -/
def blockCovExactBit {q : ℕ} (u : Fin 5) (ms : Fin q → Fin 32 × Fin 32) : ℚ :=
  Mean.avgK q (fun X => (cdf5 (Mean.blockHeight
    (fun v => donorsMc (fun d => (ms d).1) v || decide (v = u))
    (donorsD (fun d => (ms d).2)) X) : ℚ) / (rankCount : ℚ))

theorem blockCovExactBit_nonneg {q : ℕ} (u : Fin 5) (ms : Fin q → Fin 32 × Fin 32) :
    0 ≤ blockCovExactBit u ms := by
  unfold blockCovExactBit Mean.avgK
  exact div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)

theorem blockCovExactBit_mono {q : ℕ} (u : Fin 5) {ms1 ms2 : Fin q → Fin 32 × Fin 32}
    (h : ∀ d, mask2Le (ms1 d) (ms2 d)) :
    blockCovExactBit u ms1 ≤ blockCovExactBit u ms2 := by
  unfold blockCovExactBit
  refine Mean.cdf5_avgK_mono _ _ _ _ ?_ ?_
  · intro v hv
    rw [Bool.or_eq_true] at hv ⊢
    rcases hv with hd | hu
    · left; rw [donorsMc, decide_eq_true_eq] at hd ⊢
      obtain ⟨d, hdd⟩ := hd; exact ⟨d, (h d).1 v hdd⟩
    · exact Or.inr hu
  · intro v _ d hd
    rw [donorsD, Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_univ _, (h d).2 v hd.2⟩

open Classical in
/-- Direct cut mask with single bit `u : Fin 5` forced on block `b`. -/
noncomputable def mcDirectWithBit {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u v : Fin 5) : Bool :=
  mcDirect p pid ps b v || decide (v = u)

/-- Direct block payoff with single bit `u : Fin 5` forced on block `b`. -/
noncomputable def blockPayoffDirectWithBit {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) : ℚ :=
  avgK q (fun X => (cdf5 (blockHeight (mcDirectWithBit p pid ps b u) (dOf p pid ps b) X) : ℚ) / (rankCount : ℚ))

theorem blockPayoffDirectWithBit_eq {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) :
    blockPayoffDirectWithBit p pid ps b u =
      blockCovExactBit u (fun d => singleBlockMask p pid (ps d) b) := by
  unfold blockPayoffDirectWithBit blockCovExactBit
  have hd : dOf p pid ps b = donorsD (fun d => (singleBlockMask p pid (ps d) b).2) :=
    (donorsD_eq_dOf p pid ps b).symm
  have hmc0 : mcDirect p pid ps b = donorsMc (fun d => (singleBlockMask p pid (ps d) b).1) :=
    (donorsMc_eq_mcDirect p pid ps b).symm
  have hmc : mcDirectWithBit p pid ps b u =
      fun v => donorsMc (fun d => (singleBlockMask p pid (ps d) b).1) v || decide (v = u) := by
    funext v; simp [mcDirectWithBit, hmc0]
  rw [hd, hmc]; rfl

open Classical in
/-- Ring `bothDirect` indicator bit at block `b : Fin 10`, offset `u : Fin 5` (`2 ≤ b`, `5*b+u < 48`). -/
noncomputable def bdBit {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) : Bool :=
  decide (2 ≤ b.val ∧ 5 * b.val + u.val < 48 ∧
    bothDirect (pathSet p ps) (5 * b.val + u.val + 1) ((pathOf p pid).sibling (5 * b.val + u.val)))

/-- Cut mask activating direct cuts plus ring `bothDirect` cuts (no cascades, no prefix combiners). -/
noncomputable def mcBDOnly {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) : Bool :=
  mcDirect p pid ps b u || bdBit p pid ps b u

/-- Block payoff using `mcBDOnly`. -/
noncomputable def blockPayoffBDOnly {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) : ℚ :=
  avgK q (fun X => (cdf5 (blockHeight (mcBDOnly p pid ps b) (dOf p pid ps b) X) : ℚ) / (rankCount : ℚ))

theorem blockPayoffDirect_le_bdOnly {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) (b : Fin 10) :
    blockPayoffDirect p pid ps b ≤ blockPayoffBDOnly p pid ps b := by
  unfold blockPayoffDirect blockPayoffBDOnly
  exact Mean.cdf5_avgK_mono _ _ _ _ (fun u hu => by simp [mcBDOnly, hu]) (fun _ _ _ hd => hd)

theorem blockPayoffBDOnly_nonneg {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) (b : Fin 10) :
    0 ≤ blockPayoffBDOnly p pid ps b :=
  (blockPayoffDirect_nonneg p pid ps b).trans (blockPayoffDirect_le_bdOnly p pid ps b)

open Classical in
theorem blockPayoffBDOnly_eq_direct_of_lt2 {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    {b : Fin 10} (hb : b.val < 2) :
    blockPayoffBDOnly p pid ps b = blockPayoffDirect p pid ps b := by
  have hmc : mcBDOnly p pid ps b = mcDirect p pid ps b := by
    funext u; unfold mcBDOnly bdBit; rw [decide_eq_false (by omega), Bool.or_false]
  unfold blockPayoffBDOnly blockPayoffDirect; rw [hmc]

theorem bothDirect_imp_known {S : Set Route} {l i : ℕ}
    (hl : 10 ≤ l) (hl49 : l < 49) (hi : i < width l) (hbd : bothDirect S l i) :
    known S l i := by
  rw [known_step hl49]
  right
  refine ⟨hi, fun b => ?_⟩
  rcases hbd with ⟨⟨h1, hh1, hidx1⟩, ⟨h2, hh2, hidx2⟩⟩
  have hiM : i < RING_M := lt_of_lt_of_le hi (width_le l)
  have hcr := child_ring hl hiM
  have hon_k : ∀ v, onPath S (l + 1) v → known S (l + 1) v := fun v hv => by
    by_cases h48 : l + 1 < 49
    · exact (known_step h48).mpr (Or.inl hv)
    · have h49 : l + 1 = 49 := by omega
      rw [h49] at hv ⊢
      exact hv
  cases b
  · rw [hcr.1]
    have hcr1 := child_ring hl (prev_lt l i)
    cases hbr : h1.branch l
    · right; refine ⟨h1, hh1, ?_, Fin.zero_le _⟩
      change child l (h1.index l) (!h1.branch l) = i
      rw [hidx1, hbr, Bool.not_false, hcr1.2]
      exact jump_prev hiM l
    · left; refine hon_k i ⟨h1, hh1, ?_⟩
      change child l (h1.index l) (h1.branch l) = i
      rw [hidx1, hbr, hcr1.2]
      exact jump_prev hiM l
  · rw [hcr.2]
    have hcr2 := child_ring hl (jump_lt l i)
    cases hbr : h2.branch l
    · left; refine hon_k (jump l i) ⟨h2, hh2, ?_⟩
      change child l (h2.index l) (h2.branch l) = jump l i
      rw [hidx2, hbr, hcr2.1]
    · right; refine ⟨h2, hh2, ?_, Fin.zero_le _⟩
      change child l (h2.index l) (!h2.branch l) = jump l i
      rw [hidx2, hbr, Bool.not_true, hcr2.1]

open Classical in
theorem blockPayoffBDOnly_le_blockPayoff {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) :
    blockPayoffBDOnly p pid ps b ≤ blockPayoff p pid ps b := by
  unfold blockPayoffBDOnly blockPayoff
  refine Mean.cdf5_avgK_mono _ _ _ _ (fun u hu => ?_) (fun _ _ _ hd => hd)
  rw [mcOf_eq_mcDirect_or_combMaskAt]
  simp only [mcBDOnly, Bool.or_eq_true] at hu ⊢
  rcases hu with hd | hbd
  · exact Or.inl hd
  · simp only [bdBit, decide_eq_true_eq] at hbd
    by_cases hon : onPath (pathSet p ps) (5 * b.val + u.val + 1) ((pathOf p pid).sibling (5 * b.val + u.val))
    · exact Or.inl (by unfold mcDirect; exact decide_eq_true ⟨by omega, hon⟩)
    · right
      unfold combMaskAt
      exact decide_eq_true ⟨by omega,
        ⟨bothDirect_imp_known (by omega) (by omega) ((pathOf p pid).sibling_lt (5 * b.val + u.val)) hbd.2.2, hon⟩⟩

theorem blockPayoffBDOnly_le_one {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) (b : Fin 10) :
    blockPayoffBDOnly p pid ps b ≤ 1 :=
  (blockPayoffBDOnly_le_blockPayoff p pid ps b).trans (blockPayoff_le_one p pid ps b)

/-- **Same-block double-`bothDirect` 4-donor disjointness (`same_block_two_bothDirect_disjoint`)**:
If `11 ≤ l₁ < l₂ ≤ 48` with `l₂ - l₁ ≤ 4`, any 4 donors witnessing `(±1, ±3)` at `l₁` and `(±1, ±3)` at `l₂`
are pairwise distinct! -/
theorem same_block_two_bothDirect_disjoint (p : Pos) (r : Route) {l₁ l₂ : ℕ}
    (_hl1 : 11 ≤ l₁) (hl12 : l₁ < l₂) (hgap : l₂ - l₁ ≤ 4) (_hl2 : l₂ ≤ 48)
    {a₁ a₂ a₃ a₄ : PathID}
    (h1 : delta (pathOf p a₁) r l₁ = markTarget r l₁ false % (RING_M : ℤ))
    (h2 : delta (pathOf p a₂) r l₁ = markTarget r l₁ true % (RING_M : ℤ))
    (h3 : delta (pathOf p a₃) r l₂ = markTarget r l₂ false % (RING_M : ℤ))
    (h4 : delta (pathOf p a₄) r l₂ = markTarget r l₂ true % (RING_M : ℤ)) :
    a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄ := by
  have h1ne2 : a₁ ≠ a₂ := fun he => by
    subst he; exact targets3_ne_targets (markTarget_targets3 r l₁) (markTarget_targets r l₁) (h2.symm.trans h1)
  have h3ne4 : a₃ ≠ a₄ := fun he => by
    subst he; exact targets3_ne_targets (markTarget_targets3 r l₂) (markTarget_targets r l₂) (h4.symm.trans h3)
  have hno_from_1 : ∀ (a : PathID) (hit3_2 : Bool),
      delta (pathOf p a) r l₁ = markTarget r l₁ false % (RING_M : ℤ) →
      delta (pathOf p a) r l₂ ≠ markTarget r l₂ hit3_2 % (RING_M : ℤ) := by
    intro a hit3_2 ha1 ha2
    have hy1 : targets (markTarget r l₁ false) := markTarget_targets r l₁
    have hsplit : markTarget r l₁ false = GateA.PrimeRing.pJoin (bits r l₁) ∨
        markTarget r l₁ false = GateA.PrimeRing.pJoin (bit (!r.branch l₁)) := by
      unfold bits bit GateA.PrimeRing.pJoin
      cases r.branch l₁ <;> rcases hy1 with h | h <;> simp [h]
    have hcool_c2 : ∀ (k : ℕ) (u : ℤ), l₁ + 1 ≤ k → k ≤ l₂ → l₂ - k ≤ 9 → reset false u →
        delta (pathOf p a) r k = u % (RING_M : ℤ) → False := by
      intro k u hk1 hk2 hdk hu hdk_eq
      cases hit3_2
      · have hcd := cooldown (pathOf p a) r k (l₂ - k) hdk u hu hdk_eq (markTarget r l₂ false)
          (by have := markTarget_targets r l₂; unfold targets at this; rcases this with h | h <;> simp [h])
        rw [Nat.add_sub_cancel' hk2] at hcd; exact hcd ha2
      · have hcd := cooldown_hit3_c2 (pathOf p a) r (l₀ := k) (d := l₂ - k) hdk hu (markTarget_targets3 r l₂)
        have hadv : advance k (l₂ - k) u (pathOf p a) r = delta (pathOf p a) r l₂ := by
          rw [← advance_mod, ← hdk_eq, advance_eq, Nat.add_sub_cancel' hk2]
        rw [hadv] at hcd; exact hcd ha2
    rcases hsplit with hj | ho
    · rw [hj] at ha1
      by_cases hbr : (pathOf p a).branch l₁ = r.branch l₁
      · exact hcool_c2 (l₁ + 1) (if r.branch l₁ then 2 else -2) le_rfl (by omega) (by omega)
          (reset_ite_mp2_m (r.branch l₁)) (pJoin_same_delta_m (pathOf p a) r l₁ ha1 hbr)
      · have hon1 : (pathOf p a).index (l₁ + 1) = r.index (l₁ + 1) :=
          (off_step_pJoin_diff (pathOf p a) r l₁ ha1 hbr).1
        -- Either stays ON all the way to `l₂` (`delta = 0 ≠ ±1, ±3`), or branches off at first `k ∈ l₁+1..l₂-1` (`±2` cooldown!)
        by_cases hall : ∀ k, l₁ + 1 ≤ k → k < l₂ → (pathOf p a).branch k = r.branch k
        · have hon2 : (pathOf p a).index l₂ = r.index l₂ := by
            have hstep : ∀ m, l₁ + 1 + m ≤ l₂ → (pathOf p a).index (l₁ + 1 + m) = r.index (l₁ + 1 + m) := by
              intro m; induction m with
              | zero => intro _; simpa using hon1
              | succ m ih =>
                intro hm
                have hprev := ih (by omega)
                have hbm := hall (l₁ + 1 + m) (by omega) (by omega)
                exact (on_step_same (pathOf p a) r (l₁ + 1 + m) hprev hbm).1
            simpa only [Nat.add_sub_cancel' (show l₁ + 1 ≤ l₂ by omega)] using hstep (l₂ - (l₁ + 1)) (by omega)
          exact markTarget_ne_zero r l₂ hit3_2 (ha2.symm.trans ((delta_zero _ _ _).mpr hon2))
        · push Not at hall
          classical
          let k0 := Nat.find (show ∃ j, l₁ + 1 + j < l₂ ∧ (pathOf p a).branch (l₁ + 1 + j) ≠ r.branch (l₁ + 1 + j) by
            obtain ⟨k, hk1, hk2, hne⟩ := hall; exact ⟨k - (l₁ + 1), by omega, by simpa [Nat.add_sub_cancel' hk1] using hne⟩)
          have hk0 := Nat.find_spec (show ∃ j, l₁ + 1 + j < l₂ ∧ (pathOf p a).branch (l₁ + 1 + j) ≠ r.branch (l₁ + 1 + j) by
            obtain ⟨k, hk1, hk2, hne⟩ := hall; exact ⟨k - (l₁ + 1), by omega, by simpa [Nat.add_sub_cancel' hk1] using hne⟩)
          have hon_k0 : (pathOf p a).index (l₁ + 1 + k0) = r.index (l₁ + 1 + k0) := by
            have hstep : ∀ m ≤ k0, (pathOf p a).index (l₁ + 1 + m) = r.index (l₁ + 1 + m) := by
              intro m; induction m with
              | zero => intro _; simpa using hon1
              | succ m ih =>
                intro hm
                have hmin : ¬ (l₁ + 1 + m < l₂ ∧ (pathOf p a).branch (l₁ + 1 + m) ≠ r.branch (l₁ + 1 + m)) :=
                  Nat.find_min _ (show m < k0 by omega)
                have hbm : (pathOf p a).branch (l₁ + 1 + m) = r.branch (l₁ + 1 + m) := by
                  by_contra hne; exact hmin ⟨by omega, hne⟩
                exact (on_step_same (pathOf p a) r (l₁ + 1 + m) (ih (by omega)) hbm).1
            exact hstep k0 le_rfl
          have hdel_k0 := on_step_diff_delta_m (pathOf p a) r (l₁ + 1 + k0) hon_k0 hk0.2
          exact hcool_c2 (l₁ + 1 + k0 + 1) (if r.branch (l₁ + 1 + k0) then -2 else 2)
            (by omega) (by omega) (by omega) (reset_ite_pm2_m _) hdel_k0
    · rw [ho] at ha1
      by_cases hbr : (pathOf p a).branch l₁ = r.branch l₁
      · exact hcool_c2 (l₁ + 1) (if r.branch l₁ then -2 else 2) le_rfl (by omega) (by omega)
          (reset_ite_pm2_m (r.branch l₁)) (other_same_delta_m (pathOf p a) r l₁ ha1 hbr)
      · have hdel4 := other_diff_delta_m (pathOf p a) r l₁ ha1 hbr
        let u4 : ℤ := if r.branch l₁ then -4 else 4
        have hu4 : resetWide46 u4 := by cases r.branch l₁ <;> simp [u4, resetWide46]
        have hadv : advance (l₁ + 1) (l₂ - (l₁ + 1)) u4 (pathOf p a) r = delta (pathOf p a) r l₂ := by
          rw [← advance_mod, ← hdel4, advance_eq, Nat.add_sub_cancel' (by omega)]
        cases hit3_2
        · have hpm4 : u4 = 4 ∨ u4 = -4 := by cases r.branch l₁ <;> simp [u4]
          have hcd := advance_ne_of_hitCount_zero (pathOf p a) r
            (geom.zero_cooldown_pm4 (l₂ - (l₁ + 1)) (by omega) u4 hpm4
              (code (l₁ + 1 + 1) (l₂ - (l₁ + 1)) r).val (code (l₁ + 1 + 1) (l₂ - (l₁ + 1)) r).isLt
              (markTarget r l₂ false)
              (by have := markTarget_targets r l₂; unfold targets at this; rcases this with h | h <;> omega))
          exact hcd (hadv.trans ha2)
        · have hcd := cooldown_hit3_c4 (pathOf p a) r (l₀ := l₁ + 1) (d := l₂ - (l₁ + 1)) (by omega)
            hu4 (markTarget_targets3 r l₂)
          rw [hadv] at hcd; exact hcd ha2
  have hno_from_3 : ∀ (a : PathID) (hit3_2 : Bool),
      delta (pathOf p a) r l₁ = markTarget r l₁ true % (RING_M : ℤ) →
      delta (pathOf p a) r l₂ ≠ markTarget r l₂ hit3_2 % (RING_M : ℤ) := by
    intro a hit3_2 ha1 ha2
    have hu3 : targets3 (markTarget r l₁ true) := markTarget_targets3 r l₁
    have hadv : advance l₁ (l₂ - l₁) (markTarget r l₁ true) (pathOf p a) r = delta (pathOf p a) r l₂ := by
      rw [← advance_mod, ← ha1, advance_eq, Nat.add_sub_cancel' (by omega)]
    cases hit3_2
    · exact reset3_cooldown (pathOf p a) r (l₀ := l₁) (d := l₂ - l₁) (by omega) hu3 (markTarget_targets r l₂) (hadv.trans ha2)
    · exact cooldown_hit3_wide (pathOf p a) r (l₀ := l₁) (d := l₂ - l₁) (by omega) (by omega)
        (targets3_imp_reset_true hu3) (markTarget_targets3 r l₂) (hadv.trans ha2)
  exact ⟨h1ne2,
    fun he => hno_from_1 a₁ false h1 (he ▸ h3),
    fun he => hno_from_1 a₁ true h1 (he ▸ h4),
    fun he => hno_from_3 a₂ false h2 (he ▸ h3),
    fun he => hno_from_3 a₂ true h2 (he ▸ h4),
    h3ne4⟩

/-- Exact ring-block `bothDirect` mode (`none`, single `bothDirect` at `u`, or double `bothDirect` at `u₁ < u₂`). -/
inductive RingBlockMode where
  | none : RingBlockMode
  | one (u : Fin 5) : RingBlockMode
  | two (u₁ u₂ : Fin 5) : RingBlockMode
  deriving DecidableEq, Repr

instance : Fintype RingBlockMode :=
  let e : RingBlockMode ≃ Unit ⊕ Fin 5 ⊕ (Fin 5 × Fin 5) :=
    { toFun := fun
        | .none => Sum.inl ()
        | .one u => Sum.inr (Sum.inl u)
        | .two u₁ u₂ => Sum.inr (Sum.inr (u₁, u₂))
      invFun := fun
        | Sum.inl () => .none
        | Sum.inr (Sum.inl u) => .one u
        | Sum.inr (Sum.inr p) => .two p.1 p.2
      left_inv := fun m => by cases m <;> rfl
      right_inv := fun s => by rcases s with ⟨⟩ | u | ⟨u₁, u₂⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

def validRingMode (isLast : Bool) : RingBlockMode → Bool
  | .none => true
  | .one u => if isLast then decide (u.val < 3) else true
  | .two u₁ u₂ => decide (u₁.val < u₂.val) && (if isLast then decide (u₂.val < 3) else true)

def modeCov {q : ℕ} (m : RingBlockMode) (ms : Fin q → Fin 32 × Fin 32) : ℚ :=
  match m with
  | .none => blockCovExact ms
  | .one u => blockCovExactBit u ms
  | .two _ _ => 1

theorem modeCov_nonneg {q : ℕ} (m : RingBlockMode) (ms : Fin q → Fin 32 × Fin 32) :
    0 ≤ modeCov m ms := by
  cases m
  · exact blockCovExact_nonneg ms
  · exact blockCovExactBit_nonneg _ ms
  · exact zero_le_one

theorem modeCov_mono {q : ℕ} (m : RingBlockMode) {ms1 ms2 : Fin q → Fin 32 × Fin 32}
    (h : ∀ d, mask2Le (ms1 d) (ms2 d)) :
    modeCov m ms1 ≤ modeCov m ms2 := by
  cases m
  · exact blockCovExact_mono h
  · exact blockCovExactBit_mono _ h
  · exact le_rfl

/-- Explicit finite index type of distinct donor tuples compatible with `RingBlockMode`. -/
def CompatIdx (q : ℕ) : RingBlockMode → Type
  | .none => Unit
  | .one _ => { p : Fin q × Fin q // p.1 ≠ p.2 }
  | .two _ _ => { t : Fin q × Fin q × Fin q × Fin q //
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 }

instance (q : ℕ) (m : RingBlockMode) : Fintype (CompatIdx q m) := by
  cases m <;> dsimp only [CompatIdx] <;> infer_instance

/-- Donor-to-`BlockMark` assignment determined by `(m, idx)`. -/
def assignOf {q : ℕ} : {m : RingBlockMode} → CompatIdx q m → Fin q → BlockMark
  | .none, _, _ => .none
  | .one u, idx, d => if d = idx.1.1 then .hit1 u else if d = idx.1.2 then .hit3 u else .none
  | .two u₁ u₂, idx, d =>
      if d = idx.1.1 then .hit1 u₁
      else if d = idx.1.2.1 then .hit3 u₁
      else if d = idx.1.2.2.1 then .hit1 u₂
      else if d = idx.1.2.2.2 then .hit3 u₂
      else .none

/-- Exact `(k + 1)`-block `bothDirect` combiner Markov DP over `RState` vectors. -/
def ringMultiValComb : (k : ℕ) → {q : ℕ} → (Fin q → RState) → ℚ
  | 0, q, sts =>
      ∑ m ∈ Finset.univ.filter (fun m => validRingMode true m = true),
        ∑ idx : CompatIdx q m,
          ∑ xs : Fin q → Fin 32 × Fin 32,
            (∏ d : Fin q, lastBlockMarksProb (sts d) (assignOf idx d) (xs d)) * modeCov m xs
  | k + 1, q, sts =>
      ∑ m ∈ Finset.univ.filter (fun m => validRingMode false m = true),
        ∑ idx : CompatIdx q m,
          ∑ xs : Fin q → BlockOut,
            (∏ d : Fin q, blockMarksProb (sts d) (assignOf idx d) (xs d)) *
              (modeCov m (fun d => (xs d).2) * ringMultiValComb k (fun d => (xs d).1))

/-- Exact `(k + 1)`-block unmarked (`m = .none`) Markov DP matching `ringMultiValComb`'s base operator. -/
def ringMultiValUnmarked : (k : ℕ) → {q : ℕ} → (Fin q → RState) → ℚ
  | 0, q, sts =>
      ∑ xs : Fin q → Fin 32 × Fin 32,
        (∏ d : Fin q, lastBlockMarksProb (sts d) .none (xs d)) * blockCovExact xs
  | k + 1, q, sts =>
      ∑ xs : Fin q → BlockOut,
        (∏ d : Fin q, blockMarksProb (sts d) .none (xs d)) *
          (blockCovExact (fun d => (xs d).2) * ringMultiValUnmarked k (fun d => (xs d).1))

/-- Full 10-block `pid`-independent `bothDirect` DP (`seamCombBDExact q`). -/
def seamCombBDExact (q : ℕ) : ℚ :=
  ∑ cs : Fin q → Fin 12, (∏ d : Fin q, divWeight (cs d)) *
    (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) *
      ∑ m ∈ Finset.univ.filter (fun m => validRingMode false m = true),
        ∑ idx : CompatIdx q m,
          ∑ xs2 : Fin q → BlockOut,
            (∏ d : Fin q, b2MarksProb (cs d) (assignOf idx d) (xs2 d)) *
              (modeCov m (fun d => (xs2 d).2) * ringMultiValComb 6 (fun d => (xs2 d).1)))

/-- Full 10-block unmarked (`all .none`) DP (`seamDirectUnmarkedExact q`). -/
def seamDirectUnmarkedExact (q : ℕ) : ℚ :=
  ∑ cs : Fin q → Fin 12, (∏ d : Fin q, divWeight (cs d)) *
    (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) *
      ∑ xs2 : Fin q → BlockOut,
        (∏ d : Fin q, b2MarksProb (cs d) .none (xs2 d)) *
          (blockCovExact (fun d => (xs2 d).2) * ringMultiValUnmarked 6 (fun d => (xs2 d).1)))

/-- **Exact `pid`-independent ring `bothDirect` excess (`ringCombBothDirectExact q`)**:
equals the exact sum over all non-trivial ring `bothDirect` mode profiles `ms ≠ allNone`,
keeping ALL 10 blocks (`= 0` for `q ≤ 1`)! -/
def ringCombBothDirectExact (q : ℕ) : ℚ :=
  seamCombBDExact q - seamDirectUnmarkedExact q

/-- Full 10-block DP for simultaneous `l = 10 bothDirect` + ring `bothDirect` (`q ≥ 2`, `0` for `q ≤ 1`). -/
def seamL10BDCombTotal (q : ℕ) : ℚ :=
  if hq : 2 ≤ q then
    ∑ cs : Fin (q - 2) → Fin 12, (∏ i : Fin (q - 2), divWeight (cs i)) *
      (blockCovExact (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
       blockCovExactBit4 (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) *
       ∑ m ∈ Finset.univ.filter (fun m => validRingMode false m = true),
         ∑ idx : CompatIdx q m,
           ∑ xs2 : Fin q → BlockOut,
             (∏ d : Fin q,
               if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx d) (xs2 d)
               else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx d) (xs2 d)
               else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx d) (xs2 d)) *
             (modeCov m (fun d => (xs2 d).2) * ringMultiValComb 6 (fun d => (xs2 d).1)))
  else 0

/-- Unmarked (`all .none`) baseline for simultaneous `l = 10 bothDirect` + ring `bothDirect`. -/
def seamL10BDUnmarked (q : ℕ) : ℚ :=
  if hq : 2 ≤ q then
    ∑ cs : Fin (q - 2) → Fin 12, (∏ i : Fin (q - 2), divWeight (cs i)) *
      (blockCovExact (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
       blockCovExactBit4 (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) *
       ∑ xs2 : Fin q → BlockOut,
         (∏ d : Fin q,
           if h0 : d.val = 0 then blockMarksProb .ON_P .none (xs2 d)
           else if h1 : d.val = 1 then blockMarksProb .C4_1 .none (xs2 d)
           else b2MarksProb (cs ⟨d.val - 2, by omega⟩) .none (xs2 d)) *
         (blockCovExact (fun d => (xs2 d).2) * ringMultiValUnmarked 6 (fun d => (xs2 d).1)))
  else 0

/-- Exact `pid`-independent excess for `bothDirect 10 ∧ hasRingComb ∧ ¬ hasRingCasc` (`= 0` for `q ≤ 1`). -/
def ringCombL10AndBDExact (q : ℕ) : ℚ :=
  ((q * (q - 1) : ℕ) : ℚ) * (1 / 2048 : ℚ) ^ 2 * (seamL10BDCombTotal q - seamL10BDUnmarked q)

/-- Validity predicate for a `(k + 1)`-block ring mode vector `ms : Fin (k + 1) → RingBlockMode`. -/
def validModes {k : ℕ} (ms : Fin (k + 1) → RingBlockMode) : Bool :=
  decide (∀ j : Fin (k + 1), validRingMode (decide (j.val = k)) (ms j) = true)

private theorem validModes_iff {k : ℕ} (ms : Fin (k + 1) → RingBlockMode) :
    validModes ms = true ↔ ∀ j : Fin (k + 1), validRingMode (decide (j.val = k)) (ms j) = true := by
  unfold validModes; rw [decide_eq_true_eq]

private theorem sum_ringTailMarksProb_eq_ringMultiValComb :
    ∀ (k : ℕ) {q : ℕ} (sts : Fin q → RState),
      ∑ ms ∈ Finset.univ.filter (fun ms : Fin (k + 1) → RingBlockMode => validModes ms = true),
        ∑ idxs : (j : Fin (k + 1)) → CompatIdx q (ms j),
          ∑ Xs : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
            (∏ d : Fin q, ringTailMarksProb k (sts d) (fun j => assignOf (idxs j) d) (Xs d)) *
            (∏ j : Fin (k + 1), modeCov (ms j) (fun d => Xs d j)) =
      ringMultiValComb k sts
  | 0, q, sts => by
      unfold ringMultiValComb
      let eM : (Fin 1 → RingBlockMode) ≃ RingBlockMode := Equiv.funUnique (Fin 1) RingBlockMode
      refine Finset.sum_bij (fun ms _ => ms 0) ?_ ?_ ?_ ?_
      · intro ms hms
        have hv := (validModes_iff ms).mp (Finset.mem_filter.mp hms).2 0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩
      · intro a _ b _ he; funext j; fin_cases j; exact he
      · intro m hm
        refine ⟨fun _ => m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (validModes_iff _).mpr fun j => by
          fin_cases j; simpa using (Finset.mem_filter.mp hm).2⟩, rfl⟩
      · intro ms _
        let eI : ((j : Fin 1) → CompatIdx q (ms j)) ≃ CompatIdx q (ms 0) :=
          { toFun := fun f => f 0
            invFun := fun x j => Fin.eq_zero j ▸ x
            left_inv := fun f => funext fun j => by
              have hj : j = 0 := Fin.eq_zero j; subst hj; rfl
            right_inv := fun _ => rfl }
        rw [← eI.symm.sum_comp]
        refine Finset.sum_congr rfl fun idx _ => ?_
        let eX : (Fin q → Fin 32 × Fin 32) ≃ (Fin q → Fin 1 → Fin 32 × Fin 32) :=
          Equiv.arrowCongr (Equiv.refl (Fin q)) (Equiv.funUnique (Fin 1) _).symm
        rw [← eX.sum_comp]
        refine Finset.sum_congr rfl fun xs _ => ?_
        have h1 : (∏ d : Fin q, ringTailMarksProb 0 (sts d) (fun j => assignOf (eI.symm idx j) d) (eX xs d)) =
            ∏ d : Fin q, lastBlockMarksProb (sts d) (assignOf idx d) (xs d) :=
          Finset.prod_congr rfl fun d _ => rfl
        have h2 : (∏ j : Fin 1, modeCov (ms j) (fun d => eX xs d j)) = modeCov (ms 0) xs := by
          simp [eX, Equiv.arrowCongr]
        rw [h1, h2]
  | k + 1, q, sts => by
      unfold ringMultiValComb
      -- Factor `ms : Fin (k+2) → RingBlockMode` into `(m0, mr)`
      let eM : RingBlockMode × (Fin (k + 1) → RingBlockMode) ≃ (Fin (k + 2) → RingBlockMode) :=
        Fin.consEquiv (fun _ => RingBlockMode)
      have hsumM :
          ∑ ms ∈ Finset.univ.filter (fun ms : Fin (k + 2) → RingBlockMode => validModes ms = true),
            ∑ idxs : (j : Fin (k + 2)) → CompatIdx q (ms j),
              ∑ Xs : Fin q → Fin (k + 2) → Fin 32 × Fin 32,
                (∏ d : Fin q, ringTailMarksProb (k + 1) (sts d) (fun j => assignOf (idxs j) d) (Xs d)) *
                (∏ j : Fin (k + 2), modeCov (ms j) (fun d => Xs d j)) =
          ∑ m0 ∈ Finset.univ.filter (fun m => validRingMode false m = true),
            ∑ mr ∈ Finset.univ.filter (fun mr : Fin (k + 1) → RingBlockMode => validModes mr = true),
              ∑ idx0 : CompatIdx q m0, ∑ idxr : (j : Fin (k + 1)) → CompatIdx q (mr j),
                ∑ Xs : Fin q → Fin (k + 2) → Fin 32 × Fin 32,
                  (∏ d : Fin q, ringTailMarksProb (k + 1) (sts d) (Fin.cons (assignOf idx0 d) (fun j => assignOf (idxr j) d)) (Xs d)) *
                  (modeCov m0 (fun d => Xs d 0) * ∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xs d j.succ)) := by
        rw [Finset.sum_filter, ← eM.sum_comp, Fintype.sum_prod_type]
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m0 _ => ?_
        have hv_iff : ∀ mr, validModes (eM (m0, mr)) = true ↔ validRingMode false m0 = true ∧ validModes mr = true := by
          intro mr; rw [validModes_iff, validModes_iff]
          constructor
          · intro h
            refine ⟨by simpa [eM] using h 0, fun j => ?_⟩
            have hj := h j.succ
            simpa [eM, show (j.succ.val = k + 1) ↔ (j.val = k) by simp] using hj
          · rintro ⟨h0, hr⟩ j
            cases j using Fin.cases with
            | zero => simpa [eM] using h0
            | succ j' => simpa [eM, show (j'.succ.val = k + 1) ↔ (j'.val = k) by simp] using hr j'
        by_cases h0 : validRingMode false m0 = true
        · rw [if_pos h0]
          refine Finset.sum_congr rfl fun mr _ => ?_
          by_cases hr : validModes mr = true
          · rw [if_pos ((hv_iff mr).mpr ⟨h0, hr⟩), if_pos hr]
            let eI : (CompatIdx q m0 × ((j : Fin (k + 1)) → CompatIdx q (mr j))) ≃
                ((j : Fin (k + 2)) → CompatIdx q (eM (m0, mr) j)) :=
              { toFun := fun p j => Fin.cases p.1 p.2 j
                invFun := fun f => (f 0, fun j => f j.succ)
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun f => funext fun j => by cases j using Fin.cases <;> rfl }
            rw [← eI.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun idx0 _ => Finset.sum_congr rfl fun idxr _ =>
              Finset.sum_congr rfl fun Xs _ => ?_
            have hp1 : (fun d : Fin q => ringTailMarksProb (k + 1) (sts d) (fun j => assignOf (eI (idx0, idxr) j) d) (Xs d)) =
                (fun d : Fin q => ringTailMarksProb (k + 1) (sts d) (Fin.cons (assignOf idx0 d) (fun j => assignOf (idxr j) d)) (Xs d)) := by
              funext d; congr 1; funext j; cases j using Fin.cases <;> rfl
            have hp2 : (∏ j : Fin (k + 2), modeCov (eM (m0, mr) j) (fun d => Xs d j)) =
                modeCov m0 (fun d => Xs d 0) * ∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xs d j.succ) := by
              rw [Fin.prod_univ_succ]; rfl
            rw [hp1, hp2]
          · rw [if_neg (fun h => hr ((hv_iff mr).mp h).2), if_neg hr]
        · rw [if_neg h0]
          exact Finset.sum_eq_zero fun mr _ => if_neg (fun h => h0 ((hv_iff mr).mp h).1)
      rw [hsumM]
      refine Finset.sum_congr rfl fun m0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx0 _ => ?_
      -- Split `Xs` into `(x0, Xr)` and factor block `0` out!
      let eX : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin (k + 1) → Fin 32 × Fin 32)) ≃
          (Fin q → Fin (k + 2) → Fin 32 × Fin 32) :=
        { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
          invFun := fun Xs => (fun d => Xs d 0, fun d j => Xs d j.succ)
          left_inv := fun ⟨_, _⟩ => by
            apply Prod.ext
            · funext d; simp
            · funext d j; simp
          right_inv := fun Xs => funext fun d => funext fun j => by cases j using Fin.cases <;> simp }
      have hper_mr : ∀ (mr : Fin (k + 1) → RingBlockMode) (idxr : (j : Fin (k + 1)) → CompatIdx q (mr j)),
          (∑ Xs : Fin q → Fin (k + 2) → Fin 32 × Fin 32,
            (∏ d : Fin q, ringTailMarksProb (k + 1) (sts d) (Fin.cons (assignOf idx0 d) (fun j => assignOf (idxr j) d)) (Xs d)) *
            (modeCov m0 (fun d => Xs d 0) * ∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xs d j.succ))) =
          ∑ xs : Fin q → BlockOut,
            (∏ d : Fin q, blockMarksProb (sts d) (assignOf idx0 d) (xs d)) * modeCov m0 (fun d => (xs d).2) *
              ∑ Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
                (∏ d : Fin q, ringTailMarksProb k (xs d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                (∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xr d j)) := by
        intro mr idxr
        rw [← eX.sum_comp, Fintype.sum_prod_type]
        have hstep : ∀ (x0 : Fin q → Fin 32 × Fin 32) (Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32),
            (∏ d : Fin q, ringTailMarksProb (k + 1) (sts d) (Fin.cons (assignOf idx0 d) (fun j => assignOf (idxr j) d)) (eX (x0, Xr) d)) *
            (modeCov m0 (fun d => eX (x0, Xr) d 0) * ∏ j : Fin (k + 1), modeCov (mr j) (fun d => eX (x0, Xr) d j.succ)) =
            ∑ sts' : Fin q → RState,
              ((∏ d : Fin q, blockMarksProb (sts d) (assignOf idx0 d) (sts' d, x0 d)) * modeCov m0 x0) *
              ((∏ d : Fin q, ringTailMarksProb k (sts' d) (fun j => assignOf (idxr j) d) (Xr d)) *
               (∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xr d j))) := by
          intro x0 Xr
          have hp : (∏ d : Fin q, ringTailMarksProb (k + 1) (sts d) (Fin.cons (assignOf idx0 d) (fun j => assignOf (idxr j) d)) (eX (x0, Xr) d)) =
              ∑ sts' : Fin q → RState,
                (∏ d : Fin q, blockMarksProb (sts d) (assignOf idx0 d) (sts' d, x0 d)) *
                (∏ d : Fin q, ringTailMarksProb k (sts' d) (fun j => assignOf (idxr j) d) (Xr d)) := by
            simp only [eX, Equiv.coe_fn_mk, ringTailMarksProb, Fin.cons_zero, Fin.cons_succ]
            rw [Fintype.prod_sum]
            exact Finset.sum_congr rfl fun sts' _ => Finset.prod_mul_distrib
          rw [hp, Finset.sum_mul]
          refine Finset.sum_congr rfl fun sts' _ => ?_
          simp only [eX, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]; ring
        simp_rw [hstep]
        have hswap : ∀ x0 : Fin q → Fin 32 × Fin 32,
            (∑ Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32, ∑ sts' : Fin q → RState,
              ((∏ d : Fin q, blockMarksProb (sts d) (assignOf idx0 d) (sts' d, x0 d)) * modeCov m0 x0) *
              ((∏ d : Fin q, ringTailMarksProb k (sts' d) (fun j => assignOf (idxr j) d) (Xr d)) *
               (∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xr d j)))) =
            ∑ sts' : Fin q → RState,
              ((∏ d : Fin q, blockMarksProb (sts d) (assignOf idx0 d) (sts' d, x0 d)) * modeCov m0 x0) *
              ∑ Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
                (∏ d : Fin q, ringTailMarksProb k (sts' d) (fun j => assignOf (idxr j) d) (Xr d)) *
                (∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xr d j)) := fun x0 => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        simp_rw [hswap]
        let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
          { toFun := fun p d => (p.2 d, p.1 d)
            invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl
      simp_rw [hper_mr]
      have hcomm1 :
          (∑ mr ∈ Finset.univ.filter (fun mr : Fin (k + 1) → RingBlockMode => validModes mr = true),
            ∑ idxr : (j : Fin (k + 1)) → CompatIdx q (mr j),
              ∑ xs : Fin q → BlockOut,
                (∏ d : Fin q, blockMarksProb (sts d) (assignOf idx0 d) (xs d)) * modeCov m0 (fun d => (xs d).2) *
                  ∑ Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb k (xs d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xr d j))) =
          ∑ xs : Fin q → BlockOut,
            (∏ d : Fin q, blockMarksProb (sts d) (assignOf idx0 d) (xs d)) *
              (modeCov m0 (fun d => (xs d).2) *
                ∑ mr ∈ Finset.univ.filter (fun mr : Fin (k + 1) → RingBlockMode => validModes mr = true),
                  ∑ idxr : (j : Fin (k + 1)) → CompatIdx q (mr j),
                    ∑ Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
                      (∏ d : Fin q, ringTailMarksProb k (xs d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                      (∏ j : Fin (k + 1), modeCov (mr j) (fun d => Xr d j))) := by
        simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin q → BlockOut)))]
        refine Finset.sum_congr rfl fun xs _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mr _ => by rw [Finset.mul_sum]
      rw [hcomm1]
      refine Finset.sum_congr rfl fun xs _ => ?_
      rw [sum_ringTailMarksProb_eq_ringMultiValComb k (fun d => (xs d).1)]

private theorem sum_ringTailMarksProb_none_eq_unmarked :
    ∀ (k : ℕ) {q : ℕ} (sts : Fin q → RState),
      ∑ Xs : Fin q → Fin (k + 1) → Fin 32 × Fin 32,
        (∏ d : Fin q, ringTailMarksProb k (sts d) (fun _ => .none) (Xs d)) *
        (∏ j : Fin (k + 1), blockCovExact (fun d => Xs d j)) =
      ringMultiValUnmarked k sts
  | 0, q, sts => by
      unfold ringMultiValUnmarked
      let eX : (Fin q → Fin 32 × Fin 32) ≃ (Fin q → Fin 1 → Fin 32 × Fin 32) :=
        Equiv.arrowCongr (Equiv.refl (Fin q)) (Equiv.funUnique (Fin 1) _).symm
      rw [← eX.sum_comp]
      refine Finset.sum_congr rfl fun xs _ => ?_
      have h1 : (∏ d : Fin q, ringTailMarksProb 0 (sts d) (fun _ => .none) (eX xs d)) =
          ∏ d : Fin q, lastBlockMarksProb (sts d) .none (xs d) := Finset.prod_congr rfl fun _ _ => rfl
      have h2 : (∏ j : Fin 1, blockCovExact (fun d => eX xs d j)) = blockCovExact xs := by simp [eX, Equiv.arrowCongr]
      rw [h1, h2]
  | k + 1, q, sts => by
      unfold ringMultiValUnmarked
      let eX : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin (k + 1) → Fin 32 × Fin 32)) ≃
          (Fin q → Fin (k + 2) → Fin 32 × Fin 32) :=
        { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
          invFun := fun Xs => (fun d => Xs d 0, fun d j => Xs d j.succ)
          left_inv := fun ⟨_, _⟩ => by
            apply Prod.ext
            · funext d; simp
            · funext d j; simp
          right_inv := fun Xs => funext fun d => funext fun j => by cases j using Fin.cases <;> simp }
      rw [← eX.sum_comp, Fintype.sum_prod_type]
      have hsplit : ∀ (x0 : Fin q → Fin 32 × Fin 32) (Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32),
          (∏ d : Fin q, ringTailMarksProb (k + 1) (sts d) (fun _ => .none) (eX (x0, Xr) d)) *
          (∏ j : Fin (k + 2), blockCovExact (fun d => eX (x0, Xr) d j)) =
          ∑ sts' : Fin q → RState,
            ((∏ d : Fin q, blockMarksProb (sts d) .none (sts' d, x0 d)) * blockCovExact x0) *
            ((∏ d : Fin q, ringTailMarksProb k (sts' d) (fun _ => .none) (Xr d)) *
             (∏ j : Fin (k + 1), blockCovExact (fun d => Xr d j))) := by
        intro x0 Xr
        have hp : (∏ d : Fin q, ringTailMarksProb (k + 1) (sts d) (fun _ => .none) (eX (x0, Xr) d)) =
            ∑ sts' : Fin q → RState,
              (∏ d : Fin q, blockMarksProb (sts d) .none (sts' d, x0 d)) *
              (∏ d : Fin q, ringTailMarksProb k (sts' d) (fun _ => .none) (Xr d)) := by
          simp only [eX, Equiv.coe_fn_mk, ringTailMarksProb, Fin.cons_zero, Fin.cons_succ]
          rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
        have hc : (∏ j : Fin (k + 2), blockCovExact (fun d => eX (x0, Xr) d j)) =
            blockCovExact x0 * ∏ j : Fin (k + 1), blockCovExact (fun d => Xr d j) := by
          rw [Fin.prod_univ_succ]; rfl
        rw [hp, hc, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit]
      have hinner : ∀ x0 : Fin q → Fin 32 × Fin 32,
          (∑ Xr : Fin q → Fin (k + 1) → Fin 32 × Fin 32, ∑ sts' : Fin q → RState,
            ((∏ d : Fin q, blockMarksProb (sts d) .none (sts' d, x0 d)) * blockCovExact x0) *
            ((∏ d : Fin q, ringTailMarksProb k (sts' d) (fun _ => .none) (Xr d)) *
             (∏ j : Fin (k + 1), blockCovExact (fun d => Xr d j)))) =
          ∑ sts' : Fin q → RState,
            (∏ d : Fin q, blockMarksProb (sts d) .none (sts' d, x0 d)) *
            (blockCovExact x0 * ringMultiValUnmarked k sts') := fun x0 => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun sts' _ => ?_
        rw [← Finset.mul_sum, sum_ringTailMarksProb_none_eq_unmarked k sts', mul_assoc]
      simp_rw [hinner]
      let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
        { toFun := fun p d => (p.2 d, p.1 d)
          invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl

private theorem sum_seamFullMarksProb_all_eq_seamCombBDExact (q : ℕ) :
    ∑ ms ∈ Finset.univ.filter (fun ms : Fin 8 → RingBlockMode => validModes ms = true),
      ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
        ∑ Ts : Fin q → FullTrace,
          (∏ d : Fin q, seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
          (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
            ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)) =
    seamCombBDExact q := by
  -- Factor `Ts` into `(m0, m1, Xs)` and pull `cs : Fin q → Fin 12` to the outside (mirroring `sum_seamFullProb_prod_eq_seamDirectExact`)
  let eT : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 32 × Fin 32) × (Fin q → Fin 8 → Fin 32 × Fin 32)) ≃ (Fin q → FullTrace) :=
    { toFun := fun p d => cons2Trace (p.1 d) (p.2.1 d) (p.2.2 d)
      invFun := fun Ts => (fun d => Ts d ⟨0, by decide⟩, fun d => Ts d ⟨1, by decide⟩, fun d j => Ts d ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨_, _, _⟩ => by
        apply Prod.ext; · funext d; rfl
        apply Prod.ext; · funext d; rfl
        funext d j; simp [cons2Trace]
      right_inv := fun Ts => funext fun d => funext fun b => by
        simp only [cons2Trace]; split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; apply Fin.ext; dsimp only; omega }
  have hinner_Ts : ∀ (ms : Fin 8 → RingBlockMode) (idxs : (j : Fin 8) → CompatIdx q (ms j)),
      (∑ Ts : Fin q → FullTrace,
        (∏ d : Fin q, seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
        (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
          ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩))) =
      ∑ cs : Fin q → Fin 12, (∏ d : Fin q, divWeight (cs d)) *
        (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) *
          ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
            (∏ d : Fin q, seamTailMarksProb (cs d) (fun j => assignOf (idxs j) d) (Xs d)) *
            (∏ j : Fin 8, modeCov (ms j) (fun d => Xs d j))) := by
    intro ms idxs
    rw [← eT.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have h0_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32) (d : Fin q),
        eT (m0, m1, Xs) d ⟨0, by decide⟩ = m0 d := fun _ _ _ _ => rfl
    have h1_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32) (d : Fin q),
        eT (m0, m1, Xs) d ⟨1, by decide⟩ = m1 d := fun _ _ _ _ => rfl
    have h2_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32) (d : Fin q) (j : Fin 8),
        eT (m0, m1, Xs) d ⟨j.val + 2, by omega⟩ = Xs d j := fun _ _ _ _ _ => by simp [eT, cons2Trace]
    have hprod_seam : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32),
        (∏ d : Fin q, seamFullMarksProb (fun j => assignOf (idxs j) d) (eT (m0, m1, Xs) d)) =
        ∑ cs : Fin q → Fin 12,
          if (∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d)) then
            (∏ d : Fin q, divWeight (cs d)) * (∏ d : Fin q, seamTailMarksProb (cs d) (fun j => assignOf (idxs j) d) (Xs d))
          else 0 := by
      intro m0 m1 Xs
      simp only [seamFullMarksProb, h0_eq, h1_eq, h2_eq]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun cs _ => ?_
      by_cases h : (∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d))
      · rw [if_pos h, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun d _ => if_pos ⟨h.1 d, h.2 d⟩
      · rw [if_neg h]
        have hex : ∃ d : Fin q, ¬ (m0 d = b0Mask (cs d) ∧ m1 d = b1Mask (cs d)) := by
          by_contra hall; push Not at hall; exact h ⟨fun d => (hall d).1, fun d => (hall d).2⟩
        obtain ⟨d0, hd0⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ d0) (if_neg hd0)
    simp_rw [hprod_seam, h0_eq, h1_eq, h2_eq, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 8 → Fin 32 × Fin 32)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 32 × Fin 32))) (t := (Finset.univ : Finset (Fin q → Fin 12)))]
    refine Finset.sum_congr rfl fun cs _ => ?_
    rw [Finset.sum_eq_single (fun d => b0Mask (cs d))]
    · rw [Finset.sum_eq_single (fun d => b1Mask (cs d))]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Xs _ => by rw [if_pos ⟨fun _ => rfl, fun _ => rfl⟩]; ring
      · intro m1 _ hne; refine Finset.sum_eq_zero fun Xs _ => ?_
        rw [if_neg (fun h => hne (funext h.2)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m0 _ hne; refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun Xs _ => ?_
      rw [if_neg (fun h => hne (funext h.1)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner_Ts]
  simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin q → Fin 12)))]
  unfold seamCombBDExact
  refine Finset.sum_congr rfl fun cs _ => ?_
  simp_rw [← Finset.mul_sum]
  refine congrArg (fun x => (∏ d : Fin q, divWeight (cs d)) * (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) * x)) ?_
  -- Pull out `b = 2` (head of `Fin 8`) and apply `sum_ringTailMarksProb_eq_ringMultiValComb 6`!
  let eM : RingBlockMode × (Fin 7 → RingBlockMode) ≃ (Fin 8 → RingBlockMode) := Fin.consEquiv (fun _ => RingBlockMode)
  have hpull :
      (∑ ms ∈ Finset.univ.filter (fun ms : Fin 8 → RingBlockMode => validModes ms = true),
        ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
          ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
            (∏ d : Fin q, seamTailMarksProb (cs d) (fun j => assignOf (idxs j) d) (Xs d)) *
            (∏ j : Fin 8, modeCov (ms j) (fun d => Xs d j))) =
      ∑ m0 ∈ Finset.univ.filter (fun m => validRingMode false m = true),
        ∑ idx0 : CompatIdx q m0,
          ∑ xs2 : Fin q → BlockOut,
            (∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (xs2 d)) *
              (modeCov m0 (fun d => (xs2 d).2) *
                ∑ mr ∈ Finset.univ.filter (fun mr : Fin 7 → RingBlockMode => validModes mr = true),
                  ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                    ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                      (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                      (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))) := by
    rw [Finset.sum_filter, ← eM.sum_comp, Fintype.sum_prod_type]
    have hsplitM : ∀ m0 mr,
        (if validModes (eM (m0, mr)) = true then
          ∑ idxs : (j : Fin 8) → CompatIdx q (eM (m0, mr) j),
            ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
              (∏ d : Fin q, seamTailMarksProb (cs d) (fun j => assignOf (idxs j) d) (Xs d)) *
              (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => Xs d j))
        else 0) =
        if validRingMode false m0 = true then
          if validModes mr = true then
            ∑ idx0 : CompatIdx q m0, ∑ xs2 : Fin q → BlockOut,
              (∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))
          else 0
        else 0 := by
      intro m0 mr
      have hv_iff : validModes (eM (m0, mr)) = true ↔ validRingMode false m0 = true ∧ validModes mr = true := by
        rw [validModes_iff, validModes_iff]
        constructor
        · intro h; refine ⟨by simpa [eM] using h 0, fun j => ?_⟩
          simpa [eM, show (j.succ.val = 7) ↔ (j.val = 6) by simp] using h j.succ
        · rintro ⟨h0, hr⟩ j; cases j using Fin.cases with
          | zero => simpa [eM] using h0
          | succ j' => simpa [eM, show (j'.succ.val = 7) ↔ (j'.val = 6) by simp] using hr j'
      by_cases h0 : validRingMode false m0 = true
      · by_cases hr : validModes mr = true
        · rw [if_pos (hv_iff.mpr ⟨h0, hr⟩), if_pos h0, if_pos hr]
          let eI : (CompatIdx q m0 × ((j : Fin 7) → CompatIdx q (mr j))) ≃ ((j : Fin 8) → CompatIdx q (eM (m0, mr) j)) :=
            { toFun := fun p j => Fin.cases p.1 p.2 j
              invFun := fun f => (f 0, fun j => f j.succ)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun f => funext fun j => by cases j using Fin.cases <;> rfl }
          rw [← eI.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun idx0 _ => ?_
          let eX : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 7 → Fin 32 × Fin 32)) ≃ (Fin q → Fin 8 → Fin 32 × Fin 32) :=
            { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
              invFun := fun Xs => (fun d => Xs d 0, fun d j => Xs d j.succ)
              left_inv := fun ⟨_, _⟩ => by
                apply Prod.ext
                · funext d; simp
                · funext d j; simp
              right_inv := fun Xs => funext fun d => funext fun j => by cases j using Fin.cases <;> simp }
          have hper : ∀ idxr : (j : Fin 7) → CompatIdx q (mr j),
              (∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
                (∏ d : Fin q, seamTailMarksProb (cs d) (fun j => assignOf (eI (idx0, idxr) j) d) (Xs d)) *
                (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => Xs d j))) =
              ∑ xs2 : Fin q → BlockOut,
                (∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j)) := by
            intro idxr
            rw [← eX.sum_comp, Fintype.sum_prod_type]
            have hstep : ∀ x0 Xr,
                (∏ d : Fin q, seamTailMarksProb (cs d) (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)) *
                (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => eX (x0, Xr) d j)) =
                ∑ sts3 : Fin q → RState,
                  ((∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (sts3 d, x0 d)) * modeCov m0 x0) *
                  ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) *
                   (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))) := by
              intro x0 Xr
              have hp : (∏ d : Fin q, seamTailMarksProb (cs d) (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)) =
                  ∑ sts3 : Fin q → RState,
                    (∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (sts3 d, x0 d)) *
                    (∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) := by
                simp only [eX, eI, Equiv.coe_fn_mk, seamTailMarksProb, Fin.cons_zero, Fin.cons_succ]
                rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
              have hc : (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => eX (x0, Xr) d j)) =
                  modeCov m0 x0 * ∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j) := by
                rw [Fin.prod_univ_succ]; rfl
              rw [hp, hc, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            simp_rw [hstep]
            have hsw : ∀ x0,
                (∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32, ∑ sts3 : Fin q → RState,
                  ((∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (sts3 d, x0 d)) * modeCov m0 x0) *
                  ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) *
                   (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j)))) =
                ∑ sts3 : Fin q → RState,
                  ((∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (sts3 d, x0 d)) * modeCov m0 x0) *
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j)) := fun x0 => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
            simp_rw [hsw]
            let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
              { toFun := fun p d => (p.2 d, p.1 d)
                invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl
          simp_rw [hper]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        · rw [if_neg (fun h => hr (hv_iff.mp h).2), if_pos h0, if_neg hr]
      · rw [if_neg (fun h => h0 (hv_iff.mp h).1), if_neg h0]
    simp_rw [hsplitM]
    have hpull0 : ∀ m0 : RingBlockMode,
        (∑ mr : Fin 7 → RingBlockMode,
          if validRingMode false m0 = true then
            if validModes mr = true then
              ∑ idx0 : CompatIdx q m0, ∑ xs2 : Fin q → BlockOut,
                (∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                  ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                    ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                      (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                      (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))
            else 0
          else 0) =
        if validRingMode false m0 = true then
          ∑ mr ∈ Finset.univ.filter (fun mr : Fin 7 → RingBlockMode => validModes mr = true),
            ∑ idx0 : CompatIdx q m0, ∑ xs2 : Fin q → BlockOut,
              (∏ d : Fin q, b2MarksProb (cs d) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))
        else 0 := fun m0 => by
      by_cases h0 : validRingMode false m0 = true
      · simp only [h0, ↓reduceIte, ← Finset.sum_filter]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hpull0, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs2 _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
  rw [hpull]
  refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun idx0 _ => Finset.sum_congr rfl fun xs2 _ => ?_
  rw [sum_ringTailMarksProb_eq_ringMultiValComb 6 (fun d => (xs2 d).1)]

private theorem sum_seamFullMarksProb_none_eq_unmarked (q : ℕ) :
    ∑ Ts : Fin q → FullTrace,
      (∏ d : Fin q, seamFullMarksProb (fun _ => .none) (Ts d)) *
      (∏ b : Fin 10, blockCovExact (fun d => Ts d b)) =
    seamDirectUnmarkedExact q := by
  let eT : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 32 × Fin 32) × (Fin q → Fin 8 → Fin 32 × Fin 32)) ≃ (Fin q → FullTrace) :=
    { toFun := fun p d => cons2Trace (p.1 d) (p.2.1 d) (p.2.2 d)
      invFun := fun Ts => (fun d => Ts d ⟨0, by decide⟩, fun d => Ts d ⟨1, by decide⟩, fun d j => Ts d ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨_, _, _⟩ => by
        apply Prod.ext; · funext d; rfl
        apply Prod.ext; · funext d; rfl
        funext d j; simp [cons2Trace]
      right_inv := fun Ts => funext fun d => funext fun b => by
        simp only [cons2Trace]; split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; apply Fin.ext; dsimp only; omega }
  rw [← eT.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have h10 : ∀ m0 m1 Xs, (∏ b : Fin 10, blockCovExact (fun d => eT (m0, m1, Xs) d b)) =
      blockCovExact m0 * blockCovExact m1 * ∏ j : Fin 8, blockCovExact (fun d => Xs d j) := fun m0 m1 Xs => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    congr 1
  simp_rw [h10]
  have h0_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32) (d : Fin q),
      eT (m0, m1, Xs) d ⟨0, by decide⟩ = m0 d := fun _ _ _ _ => rfl
  have h1_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32) (d : Fin q),
      eT (m0, m1, Xs) d ⟨1, by decide⟩ = m1 d := fun _ _ _ _ => rfl
  have h2_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32) (d : Fin q) (j : Fin 8),
      eT (m0, m1, Xs) d ⟨j.val + 2, by omega⟩ = Xs d j := fun _ _ _ _ _ => by simp [eT, cons2Trace]
  have hprod_seam : ∀ m0 m1 Xs, (∏ d : Fin q, seamFullMarksProb (fun _ => .none) (eT (m0, m1, Xs) d)) =
      ∑ cs : Fin q → Fin 12,
        if (∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d)) then
          (∏ d : Fin q, divWeight (cs d)) * (∏ d : Fin q, seamTailMarksProb (cs d) (fun _ => .none) (Xs d))
        else 0 := by
    intro m0 m1 Xs
    simp only [seamFullMarksProb, h0_eq, h1_eq, h2_eq]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun cs _ => ?_
    by_cases h : (∀ d, m0 d = b0Mask (cs d)) ∧ (∀ d, m1 d = b1Mask (cs d))
    · rw [if_pos h, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun d _ => if_pos ⟨h.1 d, h.2 d⟩
    · rw [if_neg h]
      have hex : ∃ d : Fin q, ¬ (m0 d = b0Mask (cs d) ∧ m1 d = b1Mask (cs d)) := by
        by_contra hall; push Not at hall; exact h ⟨fun d => (hall d).1, fun d => (hall d).2⟩
      obtain ⟨d0, hd0⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ d0) (if_neg hd0)
  simp_rw [hprod_seam, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 8 → Fin 32 × Fin 32)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 32 × Fin 32))) (t := (Finset.univ : Finset (Fin q → Fin 12)))]
  unfold seamDirectUnmarkedExact
  refine Finset.sum_congr rfl fun cs _ => ?_
  rw [Finset.sum_eq_single (fun d => b0Mask (cs d))]
  · rw [Finset.sum_eq_single (fun d => b1Mask (cs d))]
    · have hbody : (∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
          (if (∀ d, b0Mask (cs d) = b0Mask (cs d)) ∧ (∀ d, b1Mask (cs d) = b1Mask (cs d)) then
            (∏ d : Fin q, divWeight (cs d)) * (∏ d : Fin q, seamTailMarksProb (cs d) (fun _ => .none) (Xs d)) else 0) *
            (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) *
              ∏ j : Fin 8, blockCovExact (fun d => Xs d j))) =
          (∏ d : Fin q, divWeight (cs d)) * (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) *
            ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
              (∏ d : Fin q, seamTailMarksProb (cs d) (fun _ => .none) (Xs d)) * ∏ j : Fin 8, blockCovExact (fun d => Xs d j)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Xs _ => by rw [if_pos ⟨fun _ => rfl, fun _ => rfl⟩]; ring
      rw [hbody]
      refine congrArg (fun x => (∏ d : Fin q, divWeight (cs d)) * (blockCovExact (fun d => b0Mask (cs d)) * blockCovExact (fun d => b1Mask (cs d)) * x)) ?_
      let e8 : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 7 → Fin 32 × Fin 32)) ≃ (Fin q → Fin 8 → Fin 32 × Fin 32) :=
        { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
          invFun := fun Xs => (fun d => Xs d 0, fun d j => Xs d j.succ)
          left_inv := fun ⟨_, _⟩ => by
            apply Prod.ext
            · funext d; simp
            · funext d j; simp
          right_inv := fun Xs => funext fun d => funext fun j => by cases j using Fin.cases <;> simp }
      rw [← e8.sum_comp, Fintype.sum_prod_type]
      have hsplit : ∀ m2 Mr,
          (∏ d : Fin q, seamTailMarksProb (cs d) (fun _ => .none) (e8 (m2, Mr) d)) *
          (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
          ∑ sts3 : Fin q → RState,
            ((∏ d : Fin q, b2MarksProb (cs d) .none (sts3 d, m2 d)) * blockCovExact m2) *
            ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun _ => .none) (Mr d)) *
             (∏ j : Fin 7, blockCovExact (fun d => Mr d j))) := by
        intro m2 Mr
        have hp : (∏ d : Fin q, seamTailMarksProb (cs d) (fun _ => .none) (e8 (m2, Mr) d)) =
            ∑ sts3 : Fin q → RState,
              (∏ d : Fin q, b2MarksProb (cs d) .none (sts3 d, m2 d)) *
              (∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun _ => .none) (Mr d)) := by
          simp only [e8, Equiv.coe_fn_mk, seamTailMarksProb, Fin.cons_zero, Fin.cons_succ]
          rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
        have hc : (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
            blockCovExact m2 * ∏ j : Fin 7, blockCovExact (fun d => Mr d j) := by
          rw [Fin.prod_univ_succ]; rfl
        rw [hp, hc, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit]
      have hsw : ∀ m2, (∑ Mr : Fin q → Fin 7 → Fin 32 × Fin 32, ∑ sts3 : Fin q → RState,
          ((∏ d : Fin q, b2MarksProb (cs d) .none (sts3 d, m2 d)) * blockCovExact m2) *
          ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun _ => .none) (Mr d)) *
           (∏ j : Fin 7, blockCovExact (fun d => Mr d j)))) =
          ∑ sts3 : Fin q → RState,
            (∏ d : Fin q, b2MarksProb (cs d) .none (sts3 d, m2 d)) * (blockCovExact m2 * ringMultiValUnmarked 6 sts3) := fun m2 => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun sts3 _ => ?_
        rw [← Finset.mul_sum, sum_ringTailMarksProb_none_eq_unmarked 6 sts3, mul_assoc]
      simp_rw [hsw]
      let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
        { toFun := fun p d => (p.2 d, p.1 d)
          invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl
    · intro m1 _ hne; refine Finset.sum_eq_zero fun Xs _ => by rw [if_neg (fun h => hne (funext h.2)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m0 _ hne; refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun Xs _ => by
      rw [if_neg (fun h => hne (funext h.1)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
/-- Pointwise single-block upper bound on `blockPayoffBDOnly - blockPayoffDirect` (and `blockPayoffBDOnly`
when `∃ u, bdBit b u = true`) over valid `RingBlockMode`s and compatible donor assignments! -/
private theorem blockPayoffBDOnly_sub_le_modes {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (j : Fin 8) :
    let b : Fin 10 := ⟨j.val + 2, by omega⟩
    (blockPayoffBDOnly p pid ps b - blockPayoffDirect p pid ps b) ≤
      ∑ m ∈ (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase .none,
        ∑ idx : CompatIdx q m,
          if (∀ d : Fin q,
            match assignOf idx d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) (pathOf p pid) (5 * b.val + u.val + 1) =
                markTarget (pathOf p pid) (5 * b.val + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) (pathOf p pid) (5 * b.val + u.val + 1) =
                markTarget (pathOf p pid) (5 * b.val + u.val + 1) true % (RING_M : ℤ))
          then modeCov m (fun d => singleBlockMask p pid (ps d) b) else 0 := by
  intro b
  let r := pathOf p pid
  have hterm_nn : ∀ m : RingBlockMode, ∀ idx : CompatIdx q m,
      0 ≤ (if (∀ d : Fin q,
        match assignOf idx d with
        | .none => True
        | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
        | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
      then modeCov m (fun d => singleBlockMask p pid (ps d) b) else 0) := fun m idx => by
    split_ifs <;> [exact modeCov_nonneg m _; exact le_rfl]
  have hbd_donors : ∀ u : Fin 5, bdBit p pid ps b u = true →
      ∃ d₁ d₂ : Fin q, d₁ ≠ d₂ ∧
        delta (pathOf p (ps d₁)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ) ∧
        delta (pathOf p (ps d₂)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ) := by
    intro u hbu
    simp only [bdBit, decide_eq_true_eq] at hbu
    obtain ⟨⟨_, ⟨dA, rfl⟩, hA⟩, ⟨_, ⟨dB, rfl⟩, hB⟩⟩ := hbu.2.2
    have hiff := bothDirect_delta_iff (pathOf p (ps dA)) r (l := 5 * b.val + u.val) (by omega)
    have hiffB := bothDirect_delta_iff (pathOf p (ps dB)) r (l := 5 * b.val + u.val) (by omega)
    cases hbr : r.branch (5 * b.val + u.val)
    · have h1 := (hiff.1 hbr).1.mp hA
      have h3 := (hiffB.1 hbr).2.mp hB
      have hne : dA ≠ dB := fun he => by subst he; exact absurd (h1.symm.trans h3) (by decide)
      refine ⟨dA, dB, hne, ?_, ?_⟩ <;> simp only [markTarget, show 5 * b.val + u.val + 1 - 1 = 5 * b.val + u.val by omega, hbr, Bool.false_eq_true, ↓reduceIte]
      · exact h1
      · exact h3
    · have h3 := (hiff.2 hbr).1.mp hA
      have h1 := (hiffB.2 hbr).2.mp hB
      have hne : dB ≠ dA := fun he => by subst he; exact absurd (h1.symm.trans h3) (by decide)
      refine ⟨dB, dA, hne, ?_, ?_⟩ <;> simp only [markTarget, show 5 * b.val + u.val + 1 - 1 = 5 * b.val + u.val by omega, hbr, ↓reduceIte]
      · exact h1
      · exact h3
  by_cases hnone : ∀ u : Fin 5, bdBit p pid ps b u = false
  · have heq : blockPayoffBDOnly p pid ps b = blockPayoffDirect p pid ps b := by
      unfold blockPayoffBDOnly blockPayoffDirect
      have hmc : mcBDOnly p pid ps b = mcDirect p pid ps b := funext fun u => by simp [mcBDOnly, hnone u]
      rw [hmc]
    rw [heq, sub_self]
    exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun idx _ => hterm_nn m idx
  · push Not at hnone
    obtain ⟨u0, hu0⟩ := hnone
    have hu0t : bdBit p pid ps b u0 = true := by cases h : bdBit p pid ps b u0 <;> [exact (hu0 h).elim; rfl]
    by_cases htwo : ∃ u1 : Fin 5, u1 ≠ u0 ∧ bdBit p pid ps b u1 = true
    · obtain ⟨u1, hne10, hu1t⟩ := htwo
      let uA : Fin 5 := if u0.val < u1.val then u0 else u1
      let uB : Fin 5 := if u0.val < u1.val then u1 else u0
      have hltAB : uA.val < uB.val := by
        dsimp only [uA, uB]; split_ifs with h
        · exact h
        · have : u0.val ≠ u1.val := fun he => hne10 (Fin.ext he.symm); omega
      have hAt : bdBit p pid ps b uA = true := by dsimp only [uA]; split_ifs <;> assumption
      have hBt : bdBit p pid ps b uB = true := by dsimp only [uB]; split_ifs <;> assumption
      have huB48 : 5 * b.val + uB.val < 48 := by simp only [bdBit, decide_eq_true_eq] at hBt; exact hBt.2.1
      obtain ⟨d1, d2, _, hd1, hd2⟩ := hbd_donors uA hAt
      obtain ⟨d3, d4, _, hd3, hd4⟩ := hbd_donors uB hBt
      have hdisj := same_block_two_bothDirect_disjoint p r
        (l₁ := 5 * b.val + uA.val + 1) (l₂ := 5 * b.val + uB.val + 1)
        (by dsimp only [b]; omega) (by omega) (by have := uB.isLt; omega) (by omega) hd1 hd2 hd3 hd4
      let idx0 : CompatIdx q (.two uA uB) :=
        ⟨(d1, d2, d3, d4),
          fun h => hdisj.1 (congrArg ps h),
          fun h => hdisj.2.1 (congrArg ps h),
          fun h => hdisj.2.2.1 (congrArg ps h),
          fun h => hdisj.2.2.2.1 (congrArg ps h),
          fun h => hdisj.2.2.2.2.1 (congrArg ps h),
          fun h => hdisj.2.2.2.2.2 (congrArg ps h)⟩
      have hsat : ∀ d : Fin q,
          match assignOf idx0 d with
          | .none => True
          | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
          | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ) := by
        intro d; dsimp only [assignOf, idx0]
        split_ifs with h1 h2 h3 h4
        · subst h1; exact hd1
        · subst h2; exact hd2
        · subst h3; exact hd3
        · subst h4; exact hd4
        · trivial
      have hmemM : RingBlockMode.two uA uB ∈ (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase .none := by
        refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp only [validRingMode, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hltAB, ?_⟩
        by_cases hj7 : j.val = 7
        · simp only [hj7, ↓reduceIte, decide_eq_true_eq]; dsimp only [b] at huB48; omega
        · simp [hj7]
      have hle1 : blockPayoffBDOnly p pid ps b - blockPayoffDirect p pid ps b ≤ 1 := by
        linarith [blockPayoffBDOnly_le_one p pid ps b, blockPayoffDirect_nonneg p pid ps b]
      refine hle1.trans ?_
      have h1_le : (1 : ℚ) ≤ ∑ idx : CompatIdx q (.two uA uB),
          if (∀ d : Fin q, match assignOf idx d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
          then modeCov (.two uA uB) (fun d => singleBlockMask p pid (ps d) b) else 0 := by
        calc (1 : ℚ) = if (∀ d : Fin q, match assignOf idx0 d with
              | .none => True
              | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
              | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
            then modeCov (.two uA uB) (fun d => singleBlockMask p pid (ps d) b) else 0 := by rw [if_pos hsat]; rfl
          _ ≤ _ := Finset.single_le_sum (fun idx _ => hterm_nn (.two uA uB) idx) (Finset.mem_univ idx0)
      exact h1_le.trans (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun idx _ => hterm_nn m idx) hmemM)
    · push Not at htwo
      have hmc_eq : mcBDOnly p pid ps b = mcDirectWithBit p pid ps b u0 := by
        funext v; unfold mcBDOnly mcDirectWithBit
        by_cases hv : v = u0
        · subst hv; simp [hu0t]
        · have hvf : bdBit p pid ps b v = false := by
            cases h : bdBit p pid ps b v <;> [rfl; exact (htwo v hv h).elim]
          simp [hv, hvf]
      have hbd_eq : blockPayoffBDOnly p pid ps b = blockCovExactBit u0 (fun d => singleBlockMask p pid (ps d) b) := by
        rw [← blockPayoffDirectWithBit_eq]; unfold blockPayoffBDOnly blockPayoffDirectWithBit; rw [hmc_eq]
      have hle_bit : blockPayoffBDOnly p pid ps b - blockPayoffDirect p pid ps b ≤
          blockCovExactBit u0 (fun d => singleBlockMask p pid (ps d) b) := by
        linarith [blockPayoffDirect_nonneg p pid ps b]
      have hu048 : 5 * b.val + u0.val < 48 := by simp only [bdBit, decide_eq_true_eq] at hu0t; exact hu0t.2.1
      obtain ⟨d1, d2, hne12, hd1, hd2⟩ := hbd_donors u0 hu0t
      let idx0 : CompatIdx q (.one u0) := ⟨(d1, d2), hne12⟩
      have hsat : ∀ d : Fin q,
          match assignOf idx0 d with
          | .none => True
          | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
          | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ) := by
        intro d; dsimp only [assignOf, idx0]
        split_ifs with h1 h2
        · subst h1; exact hd1
        · subst h2; exact hd2
        · trivial
      have hmemM : RingBlockMode.one u0 ∈ (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase .none := by
        refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp only [validRingMode]
        by_cases hj7 : j.val = 7
        · simp only [hj7, ↓reduceIte, decide_eq_true_eq]; dsimp only [b] at hu048; omega
        · simp [hj7]
      refine hle_bit.trans ?_
      have hbit_le : blockCovExactBit u0 (fun d => singleBlockMask p pid (ps d) b) ≤
          ∑ idx : CompatIdx q (.one u0),
            if (∀ d : Fin q, match assignOf idx d with
              | .none => True
              | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
              | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
            then modeCov (.one u0) (fun d => singleBlockMask p pid (ps d) b) else 0 := by
        calc blockCovExactBit u0 (fun d => singleBlockMask p pid (ps d) b)
            = if (∀ d : Fin q, match assignOf idx0 d with
                | .none => True
                | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
                | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
              then modeCov (.one u0) (fun d => singleBlockMask p pid (ps d) b) else 0 := by rw [if_pos hsat]; rfl
          _ ≤ _ := Finset.single_le_sum (fun idx _ => hterm_nn (.one u0) idx) (Finset.mem_univ idx0)
      exact hbit_le.trans (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun idx _ => hterm_nn m idx) hmemM)

private theorem matchesMarks_mkOfBlockMarks_iff (p : Pos) (r : Route) (M : Fin 8 → BlockMark)
    (hvalid : ∀ j : Fin 8, validBlockMark (decide (j.val = 7)) (M j)) (a : PathID) :
    matchesMarks p r 10 (mkOfBlockMarks 7 M) a ↔
      ∀ j : Fin 8,
        match M j with
        | .none => True
        | .hit1 u => delta (pathOf p a) r (5 * (j.val + 2) + u.val + 1) =
            markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
        | .hit3 u => delta (pathOf p a) r (5 * (j.val + 2) + u.val + 1) =
            markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ) := by
  have hmk_val : ∀ (k : ℕ) (Mk : Fin (k + 1) → BlockMark) (i : Fin (5 * k + 4)) (hit3 : Bool),
      mkOfBlockMarks k Mk i = some hit3 ↔
        ∃ (j : Fin (k + 1)) (u : Fin 5),
          5 * j.val + u.val + 1 = i.val ∧
          Mk j = (if hit3 then .hit3 u else .hit1 u) := by
    intro k; induction k with
    | zero =>
      intro Mk i hit3
      simp only [mkOfBlockMarks, lastBlockMk]
      constructor
      · intro h
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0] at h; cases h
        · rw [if_neg hi0] at h
          cases hM0 : Mk 0 with
          | none => rw [hM0] at h; cases h
          | hit1 u =>
            rw [hM0] at h; dsimp only at h
            by_cases hu : u.val + 1 = i.val
            · rw [if_pos hu] at h; cases h
              exact ⟨0, u, by simp [hu], by simp [hM0]⟩
            · rw [if_neg hu] at h; cases h
          | hit3 u =>
            rw [hM0] at h; dsimp only at h
            by_cases hu : u.val + 1 = i.val
            · rw [if_pos hu] at h; cases h
              exact ⟨0, u, by simp [hu], by simp [hM0]⟩
            · rw [if_neg hu] at h; cases h
      · rintro ⟨j, u, hiu, hMj⟩
        have hj0 : j = 0 := Fin.ext (by have := j.isLt; omega)
        subst hj0; simp only [Fin.val_zero, mul_zero, zero_add] at hiu
        rw [if_neg (by omega), hMj]; cases hit3 <;> simp [hiu]
    | succ k ih =>
      intro Mk i hit3
      by_cases hi5 : i.val < 5
      · rw [mkOfBlockMarks_succ_lt5 Mk i hi5]
        simp only [intraBlockMk]
        constructor
        · intro h
          by_cases hi0 : i.val = 0
          · rw [if_pos hi0] at h; cases h
          · rw [if_neg hi0] at h
            cases hM0 : Mk 0 with
            | none => rw [hM0] at h; cases h
            | hit1 u =>
              rw [hM0] at h; dsimp only at h
              by_cases hu : u.val + 1 = i.val
              · rw [if_pos hu] at h; cases h; exact ⟨0, u, by simp [hu], by simp [hM0]⟩
              · rw [if_neg hu] at h; cases h
            | hit3 u =>
              rw [hM0] at h; dsimp only at h
              by_cases hu : u.val + 1 = i.val
              · rw [if_pos hu] at h; cases h; exact ⟨0, u, by simp [hu], by simp [hM0]⟩
              · rw [if_neg hu] at h; cases h
        · rintro ⟨j, u, hiu, hMj⟩
          have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          subst hj0; simp only [Fin.val_zero, mul_zero, zero_add] at hiu
          rw [if_neg (by omega), hMj]; cases hit3 <;> simp [hiu]
      · by_cases hi5eq : i.val = 5
        · rw [mkOfBlockMarks_succ_eq5 Mk i hi5eq]
          constructor
          · intro h; cases hM0 : Mk 0 with
            | none => rw [hM0] at h; cases h
            | hit1 u =>
              rw [hM0] at h; dsimp only [carryU4] at h
              by_cases hu4 : u.val = 4
              · rw [if_pos hu4] at h; cases h; exact ⟨0, u, by simp [hu4, hi5eq], by simp [hM0]⟩
              · rw [if_neg hu4] at h; cases h
            | hit3 u =>
              rw [hM0] at h; dsimp only [carryU4] at h
              by_cases hu4 : u.val = 4
              · rw [if_pos hu4] at h; cases h; exact ⟨0, u, by simp [hu4, hi5eq], by simp [hM0]⟩
              · rw [if_neg hu4] at h; cases h
          · rintro ⟨j, u, hiu, hMj⟩
            have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            subst hj0; have hu4 : u.val = 4 := by simp only [Fin.val_zero, mul_zero, zero_add] at hiu; omega
            rw [hMj]; cases hit3 <;> simp [carryU4, hu4]
        · rw [mkOfBlockMarks_succ_gt5 Mk i (by omega), ih (fun j => Mk j.succ) ⟨i.val - 5, by have := i.isLt; omega⟩ hit3]
          constructor
          · rintro ⟨j, u, hiu, hMj⟩
            exact ⟨j.succ, u, by simp only [Fin.val_succ]; dsimp only at hiu; omega, hMj⟩
          · rintro ⟨j, u, hiu, hMj⟩
            cases j using Fin.cases with
            | zero => simp at hiu; have := u.isLt; omega
            | succ j' => exact ⟨j', u, by simp only [Fin.val_succ] at hiu; dsimp only; omega, hMj⟩
  constructor
  · intro hm j
    have hv := hvalid j
    cases hMj : M j with
    | none => trivial
    | hit1 u =>
      rw [hMj] at hv
      have hi_lt : 5 * j.val + u.val + 1 < 39 := by
        by_cases hj7 : j.val = 7
        · simp only [validBlockMark, hj7, decide_true, ↓reduceIte] at hv; omega
        · have := j.isLt; have := u.isLt; omega
      have hmk := (hmk_val 7 M ⟨5 * j.val + u.val + 1, hi_lt⟩ false).mpr ⟨j, u, rfl, by simp [hMj]⟩
      simpa only [show 10 + (5 * j.val + u.val + 1) = 5 * (j.val + 2) + u.val + 1 by omega] using
        hm ⟨5 * j.val + u.val + 1, hi_lt⟩ false hmk
    | hit3 u =>
      rw [hMj] at hv
      have hi_lt : 5 * j.val + u.val + 1 < 39 := by
        by_cases hj7 : j.val = 7
        · simp only [validBlockMark, hj7, decide_true, ↓reduceIte] at hv; omega
        · have := j.isLt; have := u.isLt; omega
      have hmk := (hmk_val 7 M ⟨5 * j.val + u.val + 1, hi_lt⟩ true).mpr ⟨j, u, rfl, by simp [hMj]⟩
      simpa only [show 10 + (5 * j.val + u.val + 1) = 5 * (j.val + 2) + u.val + 1 by omega] using
        hm ⟨5 * j.val + u.val + 1, hi_lt⟩ true hmk
  · intro h i hit3 hi
    obtain ⟨j, u, hiu, hMj⟩ := (hmk_val 7 M i hit3).mp hi
    have hj := h j
    rw [hMj] at hj
    cases hit3
    · simp only [Bool.false_eq_true, ↓reduceIte] at hj
      simpa only [show 5 * (j.val + 2) + u.val + 1 = 10 + i.val by omega] using hj
    · simp only [↓reduceIte] at hj
      simpa only [show 5 * (j.val + 2) + u.val + 1 = 10 + i.val by omega] using hj

private theorem validBlockMark_assignOf {q : ℕ} {isLast : Bool} {m : RingBlockMode}
    (hm : validRingMode isLast m = true) (idx : CompatIdx q m) (d : Fin q) :
    validBlockMark isLast (assignOf idx d) := by
  cases m with
  | none => simp [assignOf, validBlockMark]
  | one u =>
    dsimp only [assignOf]
    split_ifs <;> (cases isLast <;> simp [validBlockMark, validRingMode] at hm ⊢ <;> omega)
  | two u₁ u₂ =>
    simp only [validRingMode, Bool.and_eq_true, decide_eq_true_eq] at hm
    dsimp only [assignOf]
    split_ifs <;> (cases isLast <;> simp [validBlockMark] at hm ⊢ <;> omega)

open Classical in
/-- **Exact All-10-Block Ring `bothDirect` Excess Bound (`avgPaths_ringBDOnly_excess_le`)**:
Bounds `avgPaths q (∏ blockPayoffBDOnly - ∏ blockPayoffDirect)` by `ringCombBothDirectExact q`! -/
theorem avgPaths_ringBDOnly_excess_le {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps => (∏ b : Fin 10, blockPayoffBDOnly p pid ps b) -
        (∏ b : Fin 10, blockPayoffDirect p pid ps b)) ≤
      ringCombBothDirectExact q := by
  let r := pathOf p pid
  let validS : Finset (Fin 8 → RingBlockMode) :=
    Finset.univ.filter (fun ms : Fin 8 → RingBlockMode => validModes ms = true)
  let allNone : Fin 8 → RingBlockMode := fun _ => .none
  have hallNone_mem : allNone ∈ validS := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (validModes_iff _).mpr fun j => ?_⟩
    simp [allNone, validRingMode]
  -- Pointwise expansion: `∏ M_b - ∏ D_b ≤ ∑_{ms ∈ validS.erase allNone} ∑ idxs, 1[matches] * Ψ_ms`
  have hpt : ∀ ps : Fin q → PathID,
      (∏ b : Fin 10, blockPayoffBDOnly p pid ps b) - (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤
      ∑ ms ∈ validS.erase allNone,
        ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
          if (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
          then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
               blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
               ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
          else 0 := by
    intro ps
    -- Split blocks `0, 1` out of the 10-block product
    have hsplit10 : ∀ f : Fin 10 → ℚ,
        (∏ b : Fin 10, f b) = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ * ∏ j : Fin 8, f ⟨j.val + 2, by omega⟩ := by
      intro f; rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]; congr 1
    rw [hsplit10 (blockPayoffBDOnly p pid ps), hsplit10 (blockPayoffDirect p pid ps),
      blockPayoffBDOnly_eq_direct_of_lt2 p pid ps (by decide),
      blockPayoffBDOnly_eq_direct_of_lt2 p pid ps (by decide), ← mul_sub]
    have hD0_eq : blockPayoffDirect p pid ps ⟨0, by decide⟩ = blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) :=
      blockPayoffDirect_eq_blockCovExact p pid ps ⟨0, by decide⟩
    have hD1_eq : blockPayoffDirect p pid ps ⟨1, by decide⟩ = blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) :=
      blockPayoffDirect_eq_blockCovExact p pid ps ⟨1, by decide⟩
    have hD01_nn : 0 ≤ blockPayoffDirect p pid ps ⟨0, by decide⟩ * blockPayoffDirect p pid ps ⟨1, by decide⟩ :=
      mul_nonneg (blockPayoffDirect_nonneg p pid ps _) (blockPayoffDirect_nonneg p pid ps _)
    -- Expand `∏_{j : Fin 8} (D_j + (M_j - D_j)) - ∏ D_j` via `Fintype.prod_sum` on `m ∈ validRingMode`!
    let blockTerm (j : Fin 8) (m : RingBlockMode) : ℚ :=
      if validRingMode (decide (j.val = 7)) m = true then
        ∑ idx : CompatIdx q m,
          if (∀ d : Fin q,
            match assignOf idx d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ))
          then modeCov m (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩) else 0
      else 0
    have hbt_none : ∀ j : Fin 8, blockTerm j .none = blockPayoffDirect p pid ps ⟨j.val + 2, by omega⟩ := fun j => by
      dsimp only [blockTerm]
      rw [if_pos (by simp [validRingMode])]
      have hU : Unique (CompatIdx q .none) := inferInstanceAs (Unique Unit)
      rw [@Fintype.sum_unique _ _ _ _ hU]
      have htr : ∀ d : Fin q, match assignOf (default : CompatIdx q .none) d with
          | .none => True
          | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
          | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ) :=
        fun _ => trivial
      rw [if_pos htr]; exact (blockPayoffDirect_eq_blockCovExact p pid ps _).symm
    have hbt_sub : ∀ j : Fin 8,
        blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩ - blockPayoffDirect p pid ps ⟨j.val + 2, by omega⟩ ≤
          ∑ m ∈ Finset.univ.erase RingBlockMode.none, blockTerm j m := fun j => by
      have h1 := blockPayoffBDOnly_sub_le_modes p pid ps j
      refine h1.trans (le_of_eq ?_)
      have hset : (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase RingBlockMode.none =
          (Finset.univ.erase RingBlockMode.none).filter (fun m => validRingMode (decide (j.val = 7)) m = true) := by
        ext m; simp [and_comm]
      rw [hset, Finset.sum_filter]
    have hprod_diff :
        (∏ j : Fin 8, blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩) -
        (∏ j : Fin 8, blockPayoffDirect p pid ps ⟨j.val + 2, by omega⟩) ≤
        (∏ j : Fin 8, ∑ m : RingBlockMode, blockTerm j m) -
        (∏ j : Fin 8, blockTerm j .none) := by
      have hnone_prod : (∏ j : Fin 8, blockPayoffDirect p pid ps ⟨j.val + 2, by omega⟩) = ∏ j : Fin 8, blockTerm j .none :=
        Finset.prod_congr rfl fun j _ => (hbt_none j).symm
      rw [hnone_prod]
      refine sub_le_sub_right (Finset.prod_le_prod (fun j _ => blockPayoffBDOnly_nonneg p pid ps _) fun j _ => ?_) _
      rw [← Finset.add_sum_erase Finset.univ (blockTerm j) (Finset.mem_univ RingBlockMode.none), hbt_none j]
      linarith [hbt_sub j]
    have hprod_expand :
        (∏ j : Fin 8, ∑ m : RingBlockMode, blockTerm j m) - (∏ j : Fin 8, blockTerm j .none) =
        ∑ ms ∈ validS.erase allNone,
          ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
            if (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
            then ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
            else 0 := by
      rw [Fintype.prod_sum]
      have hsub_all : (∑ ms : Fin 8 → RingBlockMode, ∏ j : Fin 8, blockTerm j (ms j)) -
          (∏ j : Fin 8, blockTerm j (allNone j)) =
          ∑ ms ∈ Finset.univ.erase allNone, ∏ j : Fin 8, blockTerm j (ms j) := by
        have hadd := Finset.add_sum_erase Finset.univ (fun ms : Fin 8 → RingBlockMode => ∏ j : Fin 8, blockTerm j (ms j))
          (Finset.mem_univ allNone)
        linarith
      rw [show (∏ j : Fin 8, blockTerm j .none) = ∏ j : Fin 8, blockTerm j (allNone j) from rfl, hsub_all]
      have hfilter_eq : (∑ ms ∈ Finset.univ.erase allNone, ∏ j : Fin 8, blockTerm j (ms j)) =
          ∑ ms ∈ validS.erase allNone, ∏ j : Fin 8, blockTerm j (ms j) := by
        rw [Finset.sum_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))]
        intro ms hms hnot
        have hnotv : ¬ validModes ms = true := fun hv =>
          hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hms).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
        rw [validModes_iff] at hnotv; push Not at hnotv
        obtain ⟨j0, hj0⟩ := hnotv
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (by dsimp only [blockTerm]; rw [if_neg hj0])
      rw [hfilter_eq]
      refine Finset.sum_congr rfl fun ms hms => ?_
      have hvalid := (validModes_iff ms).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hms).2).2
      have hbt_pos : ∀ j : Fin 8, blockTerm j (ms j) =
          ∑ idx : CompatIdx q (ms j),
            if (∀ d : Fin q,
              match assignOf idx d with
              | .none => True
              | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                  markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
              | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                  markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ))
            then modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩) else 0 := fun j => by
        dsimp only [blockTerm]; rw [if_pos (hvalid j)]
      simp_rw [hbt_pos]; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun idxs _ => ?_
      have hvm : ∀ d : Fin q, ∀ j : Fin 8, validBlockMark (decide (j.val = 7)) (assignOf (idxs j) d) :=
        fun d j => validBlockMark_assignOf (hvalid j) (idxs j) d
      have hiff_all :
          (∀ j : Fin 8, ∀ d : Fin q,
            match assignOf (idxs j) d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ)) ↔
          (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d)) := by
        simp_rw [matchesMarks_mkOfBlockMarks_iff p r _ (hvm _)]
        exact forall_comm
      by_cases hall : ∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d)
      · rw [if_pos hall]
        have hall' := hiff_all.mpr hall
        exact Finset.prod_congr rfl fun j _ => if_pos (hall' j)
      · rw [if_neg hall]
        have hex : ∃ j : Fin 8, ¬ (∀ d : Fin q,
            match assignOf (idxs j) d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) =
                markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ)) := by
          by_contra ha; push Not at ha; exact hall (hiff_all.mp ha)
        obtain ⟨j0, hj0⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
    refine (mul_le_mul_of_nonneg_left (hprod_diff.trans_eq hprod_expand) hD01_nn).trans_eq ?_
    rw [hD0_eq, hD1_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ms _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idxs _ => by split_ifs <;> ring
  -- Take `avgPaths q`, dominate each `(ms, idxs)` term by `seamFullMarksProb`, and re-sum!
  have hper_term : ∀ (ms : Fin 8 → RingBlockMode) (idxs : (j : Fin 8) → CompatIdx q (ms j)),
      avgPaths q (fun ps =>
        if (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
        then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
             blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
             ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
        else 0) ≤
      ∑ Ts : Fin q → FullTrace,
        (∏ d : Fin q, seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
        (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
          ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)) := by
    intro ms idxs
    let Ψ : (Fin q → FullTrace) → ℚ := fun Ts =>
      blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
        ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)
    have hΨ_nn : ∀ Ts, 0 ≤ Ψ Ts := fun Ts =>
      mul_nonneg (mul_nonneg (blockCovExact_nonneg _) (blockCovExact_nonneg _))
        (Finset.prod_nonneg fun j _ => modeCov_nonneg (ms j) _)
    have hΨ_mono : ∀ Ts1 Ts2, (∀ d, fullTraceLe (Ts1 d) (Ts2 d)) → Ψ Ts1 ≤ Ψ Ts2 := fun Ts1 Ts2 hT =>
      mul_le_mul (mul_le_mul (blockCovExact_mono fun d => hT d _) (blockCovExact_mono fun d => hT d _)
          (blockCovExact_nonneg _) (blockCovExact_nonneg _))
        (Finset.prod_le_prod (fun j _ => modeCov_nonneg (ms j) _) fun j _ => modeCov_mono (ms j) fun d => hT d _)
        (Finset.prod_nonneg fun j _ => modeCov_nonneg (ms j) _)
        (mul_nonneg (blockCovExact_nonneg _) (blockCovExact_nonneg _))
    have heq_real :
        avgPaths q (fun ps =>
          if (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
          then Ψ (fun d => singleFullTrace p pid (ps d)) else 0) =
        ∑ Ts : Fin q → FullTrace,
          (∏ d : Fin q, realFullMarksProb p pid (fun j => assignOf (idxs j) d) (Ts d)) * Ψ Ts := by
      have h := avgPaths_event_eq_sum_fullTrace_loc p pid
        (fun d a => matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) a) Ψ
      simpa only [realFullMarksProb] using h
    change avgPaths q (fun ps =>
      if (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
      then Ψ (fun d => singleFullTrace p pid (ps d)) else 0) ≤ _
    rw [heq_real]
    exact hybrid_hetero_dom_pub fullTraceLe fullTraceLe_refl
      (fun d => realFullMarksProb p pid (fun j => assignOf (idxs j) d))
      (fun d => seamFullMarksProb (fun j => assignOf (idxs j) d))
      (fun d => realFullMarksProb_nonneg p pid _)
      (fun d => seamFullMarksProb_nonneg _)
      (fun d G hG_nn hG_mono => single_fullTrace_marks_dom p pid _ G hG_nn hG_mono)
      Ψ hΨ_nn hΨ_mono
  have hsum_bd :
      avgPaths q (fun ps => (∏ b : Fin 10, blockPayoffBDOnly p pid ps b) - (∏ b : Fin 10, blockPayoffDirect p pid ps b)) ≤
      ∑ ms ∈ validS.erase allNone,
        ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
          ∑ Ts : Fin q → FullTrace,
            (∏ d : Fin q, seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
            (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
              ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)) := by
    refine (avgPaths_mono q hpt).trans ?_
    rw [avgPaths_sum]
    refine Finset.sum_le_sum fun ms _ => ?_
    rw [avgPaths_sum]
    exact Finset.sum_le_sum fun idxs _ => hper_term ms idxs
  refine hsum_bd.trans (le_of_eq ?_)
  -- Exact identity: `∑_{ms ∈ validS.erase allNone} = ∑_{ms ∈ validS} - F(allNone) = seamCombBDExact q - seamDirectUnmarkedExact q`!
  unfold ringCombBothDirectExact
  rw [← sum_seamFullMarksProb_all_eq_seamCombBDExact q, ← sum_seamFullMarksProb_none_eq_unmarked q]
  have hnone_term :
      (∑ idxs : (j : Fin 8) → CompatIdx q (allNone j),
        ∑ Ts : Fin q → FullTrace,
          (∏ d : Fin q, seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
          (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
            ∏ j : Fin 8, modeCov (allNone j) (fun d => Ts d ⟨j.val + 2, by omega⟩))) =
      ∑ Ts : Fin q → FullTrace,
        (∏ d : Fin q, seamFullMarksProb (fun _ => .none) (Ts d)) *
        (∏ b : Fin 10, blockCovExact (fun d => Ts d b)) := by
    have hU : Unique ((j : Fin 8) → CompatIdx q (allNone j)) :=
      { default := fun _ => ()
        uniq := fun f => funext fun _ => rfl }
    rw [@Fintype.sum_unique _ _ _ _ hU]
    refine Finset.sum_congr rfl fun Ts _ => ?_
    have h10 : (∏ b : Fin 10, blockCovExact (fun d => Ts d b)) =
        blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
          ∏ j : Fin 8, modeCov (allNone j) (fun d => Ts d ⟨j.val + 2, by omega⟩) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]; congr 1
    rw [h10]; rfl
  rw [← hnone_term]
  have hadd := Finset.add_sum_erase validS
    (fun ms : Fin 8 → RingBlockMode =>
      ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
        ∑ Ts : Fin q → FullTrace,
          (∏ d : Fin q, seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
          (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExact (fun d => Ts d ⟨1, by decide⟩) *
            ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)))
    hallNone_mem
  linarith

/-! #### 5d. Simultaneous `l = 10 bothDirect` + Ring `bothDirect`, Ring Cascades, & Master `avgPaths_hasRingComb_le` -/

/-- Ring cascade predicate: some ring layer `11 ≤ l ≤ 48` has `extra` without `bothDirect`. -/
def hasRingCasc {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) : Prop :=
  ∃ t : Fin 38,
    extra (pathSet p ps) (11 + t.val) ((pathOf p pid).sibling (10 + t.val)) ∧
    ¬ bothDirect (pathSet p ps) (11 + t.val) ((pathOf p pid).sibling (10 + t.val))

theorem blockCovExactBit_perm {q : ℕ} (u : Fin 5) (σ : Equiv.Perm (Fin q))
    (ms : Fin q → Fin 32 × Fin 32) :
    blockCovExactBit u (ms ∘ σ) = blockCovExactBit u ms := by
  unfold blockCovExactBit Mean.avgK
  congr 1
  let e : (Fin q → Fin rankCount) ≃ (Fin q → Fin rankCount) :=
    Equiv.arrowCongr σ.symm (Equiv.refl (Fin rankCount))
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hbh : Mean.blockHeight (fun v => donorsMc (fun d => ((ms ∘ σ) d).1) v || decide (v = u))
      (donorsD (fun d => ((ms ∘ σ) d).2)) (fun d => Mean.wordVec (e x d)) =
      Mean.blockHeight (fun v => donorsMc (fun d => (ms d).1) v || decide (v = u))
        (donorsD (fun d => (ms d).2)) (fun d => Mean.wordVec (x d)) := by
    funext v
    have hmc : donorsMc (fun d => ((ms ∘ σ) d).1) v = donorsMc (fun d => (ms d).1) v := by
      simp only [donorsMc, Function.comp_apply]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨d, hd⟩ => ⟨σ d, hd⟩, fun ⟨d, hd⟩ => ⟨σ.symm d, by simpa using hd⟩⟩
    unfold Mean.blockHeight
    dsimp only
    simp only [hmc]
    have hsup : (donorsD (fun d => ((ms ∘ σ) d).2) v).sup (fun d => (Mean.wordVec (e x d) v : ℕ) + 1) =
        (donorsD (fun d => (ms d).2) v).sup (fun d => (Mean.wordVec (x d) v : ℕ) + 1) := by
      apply le_antisymm
      · refine Finset.sup_le fun d hd => ?_
        have hmem : σ d ∈ donorsD (fun d => (ms d).2) v := by
          simp only [donorsD, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hd ⊢
          exact hd
        have heq : e x d = x (σ d) := by simp [e, Equiv.arrowCongr]
        rw [heq]; exact Finset.le_sup (f := fun d => (Mean.wordVec (x d) v : ℕ) + 1) hmem
      · refine Finset.sup_le fun d hd => ?_
        have hmem : σ.symm d ∈ donorsD (fun d => ((ms ∘ σ) d).2) v := by
          simp only [donorsD, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply] at hd ⊢
          exact hd
        have heq : e x (σ.symm d) = x d := by simp [e, Equiv.arrowCongr]
        simpa [heq] using Finset.le_sup (f := fun d => (Mean.wordVec (e x d) v : ℕ) + 1) hmem
    rw [hsup]
  dsimp only
  rw [hbh]

theorem modeCov_perm {q : ℕ} (m : RingBlockMode) (σ : Equiv.Perm (Fin q))
    (ms : Fin q → Fin 32 × Fin 32) :
    modeCov m (ms ∘ σ) = modeCov m ms := by
  cases m with
  | none => exact blockCovExact_perm σ ms
  | one u => exact blockCovExactBit_perm u σ ms
  | two _ _ => rfl

private def permCompat {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    {m : RingBlockMode} → CompatIdx q m → CompatIdx q m
  | .none, _ => ()
  | .one _, ⟨(a, b), h⟩ => ⟨(σ.symm a, σ.symm b), fun he => h (σ.symm.injective he)⟩
  | .two _ _, ⟨(a, b, c, d), h⟩ =>
      ⟨(σ.symm a, σ.symm b, σ.symm c, σ.symm d),
        ⟨fun he => h.1 (σ.symm.injective he),
         fun he => h.2.1 (σ.symm.injective he),
         fun he => h.2.2.1 (σ.symm.injective he),
         fun he => h.2.2.2.1 (σ.symm.injective he),
         fun he => h.2.2.2.2.1 (σ.symm.injective he),
         fun he => h.2.2.2.2.2 (σ.symm.injective he)⟩⟩

private def permCompatEquiv {q : ℕ} (σ : Equiv.Perm (Fin q)) (m : RingBlockMode) :
    CompatIdx q m ≃ CompatIdx q m where
  toFun := permCompat σ
  invFun := permCompat σ.symm
  left_inv := fun idx => by
    cases m with
    | none => rfl
    | one _ => rcases idx with ⟨⟨a, b⟩, h⟩; apply Subtype.ext; simp [permCompat]
    | two _ _ => rcases idx with ⟨⟨a, b, c, d⟩, h⟩; apply Subtype.ext; simp [permCompat]
  right_inv := fun idx => by
    cases m with
    | none => rfl
    | one _ => rcases idx with ⟨⟨a, b⟩, h⟩; apply Subtype.ext; simp [permCompat]
    | two _ _ => rcases idx with ⟨⟨a, b, c, d⟩, h⟩; apply Subtype.ext; simp [permCompat]

private theorem assignOf_permCompat {q : ℕ} (σ : Equiv.Perm (Fin q)) {m : RingBlockMode}
    (idx : CompatIdx q m) (d : Fin q) :
    assignOf (permCompat σ idx) d = assignOf idx (σ d) := by
  have hiff : ∀ x : Fin q, (d = σ.symm x) ↔ (σ d = x) := fun x =>
    ⟨fun hd => by rw [hd, Equiv.apply_symm_apply], fun hs => by rw [← hs, Equiv.symm_apply_apply]⟩
  cases m with
  | none => rfl
  | one u =>
    rcases idx with ⟨⟨a, b⟩, h⟩
    simp only [permCompat, assignOf, hiff]
  | two u₁ u₂ =>
    rcases idx with ⟨⟨a, b, c, e⟩, h⟩
    simp only [permCompat, assignOf, hiff]

/-- Abstract 1-donor marked full-trace measure with zero prefix masks (`b = 0, 1`) and initial ring state `s`. -/
def zeroPrefixFullMarksProb (s : RState) (M : Fin 8 → BlockMark) (T : FullTrace) : ℚ :=
  if T ⟨0, by decide⟩ = b0Mask 0 ∧ T ⟨1, by decide⟩ = b1Mask 0 then
    ringTailMarksProb 7 s M (fun j : Fin 8 => T ⟨j.val + 2, by omega⟩)
  else 0

theorem zeroPrefixFullMarksProb_nonneg (s : RState) (M : Fin 8 → BlockMark) (T : FullTrace) :
    0 ≤ zeroPrefixFullMarksProb s M T := by
  unfold zeroPrefixFullMarksProb; split_ifs
  · exact ringTailMarksProb_nonneg 7 s M _
  · exact le_rfl

private theorem sum_zeroPrefixFullMarksProb (s : RState) (M : Fin 8 → BlockMark) (G : FullTrace → ℚ) :
    ∑ T : FullTrace, zeroPrefixFullMarksProb s M T * G T =
      ∑ X : Fin 8 → Fin 32 × Fin 32,
        ringTailMarksProb 7 s M X * G (cons2Trace (b0Mask 0) (b1Mask 0) X) := by
  unfold zeroPrefixFullMarksProb
  let e : ((Fin 32 × Fin 32) × (Fin 32 × Fin 32) × (Fin 8 → Fin 32 × Fin 32)) ≃ FullTrace :=
    { toFun := fun p => cons2Trace p.1 p.2.1 p.2.2
      invFun := fun T => (T ⟨0, by decide⟩, T ⟨1, by decide⟩, fun j => T ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨_, _, _⟩ => by
        apply Prod.ext; · rfl
        apply Prod.ext; · rfl
        funext j; simp [cons2Trace]
      right_inv := fun T => by
        funext b; simp only [cons2Trace]; split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; apply Fin.ext; dsimp only; omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have h0_eq : ∀ m0 m1 X, e (m0, m1, X) ⟨0, by decide⟩ = m0 := fun _ _ _ => rfl
  have h1_eq : ∀ m0 m1 X, e (m0, m1, X) ⟨1, by decide⟩ = m1 := fun _ _ _ => rfl
  have h2_eq : ∀ m0 m1 X, (fun j : Fin 8 => e (m0, m1, X) ⟨j.val + 2, by omega⟩) = X := fun _ _ _ => by
    funext j; simp [e, cons2Trace]
  rw [Finset.sum_eq_single (b0Mask 0)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (b1Mask 0)]
    · refine Finset.sum_congr rfl fun X _ => ?_
      have h0' : e (b0Mask 0, b1Mask 0, X) ⟨0, by decide⟩ = b0Mask 0 := rfl
      have h1' : e (b0Mask 0, b1Mask 0, X) ⟨1, by decide⟩ = b1Mask 0 := rfl
      rw [h0', h1', h2_eq, if_pos ⟨rfl, rfl⟩]; rfl
    · intro m1 _ hne; refine Finset.sum_eq_zero fun X _ => ?_
      have h1' : e (b0Mask 0, m1, X) ⟨1, by decide⟩ = m1 := rfl
      rw [h1', if_neg (fun h => hne h.2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m0 _ hne; rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun X _ => ?_
    have h0' : e (m0, m1, X) ⟨0, by decide⟩ = m0 := rfl
    rw [h0', if_neg (fun h => hne h.1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
/-- Marked 1-donor full-trace domination for a `δ = ±1` (`targets y`) hit at layer `10`. -/
theorem single_layer10_delta1_fullTrace_marks_dom (p : Pos) (pid : PathID) (M : Fin 8 → BlockMark)
    {w : ℕ} {y : ℤ} (hy : targets y)
    (hdel : ∀ a : PathID, (pathOf p a).index 10 = w →
      delta (pathOf p a) (pathOf p pid) 10 = y % (RING_M : ℤ))
    (G : FullTrace → ℚ) (hG_nn : ∀ T, 0 ≤ G T)
    (hG_mono : ∀ T1 T2, fullTraceLe T1 T2 → G T1 ≤ G T2) :
    pSum (fun a => (pathOf p a).index 10 = w ∧ matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M) a)
      (fun a => G (singleFullTrace p pid a)) / ((2 ^ 50 : ℕ) : ℚ) ≤
      (1 / 2048 : ℚ) * ∑ T : FullTrace, zeroPrefixFullMarksProb .ON_P M T * G T := by
  let r := pathOf p pid
  let mk39 := mkOfBlockMarks 7 M
  let E : PathID → Prop := fun a => (pathOf p a).index 10 = w
  have hEpre : ∀ a b, (splitPath 11 (by decide) a).1 = (splitPath 11 (by decide) b).1 → (E a ↔ E b) := by
    intro a b hab
    have h10 := pathOf_index_depends_prefix p 11 (by decide) hab (l := 10) (by decide)
    simp only [E, h10]
  have hdiv0 : ∀ a, E a → divClass pid a = 0 := by
    intro a hEa
    have hd := hdel a hEa
    have hne_root : (pathOf p a).root ≠ r.root :=
      layer10_delta13_diff_root (pathOf p a) r (by
        unfold targets at hy; rcases hy with rfl | rfl
        · exact Or.inr (Or.inl hd)
        · exact Or.inl hd)
    exact (divClass_iff_bits pid a 0).mpr ⟨fun _ h => by omega, fun _ => by
      intro heq
      have h1 := pathBit_pathOf p a (i := 0) (by decide)
      have h2 := pathBit_pathOf p pid (i := 0) (by decide)
      simp only [pathBit] at h1 h2
      exact hne_root (bit_inj (h1.trans ((congrArg bit heq).trans h2.symm)))⟩
  have hft8 : ∀ a, E a →
      singleFullTrace p pid a = cons2Trace (b0Mask 0) (b1Mask 0) (packRingTrace 7 (remTrace p r a 10 39) (termOn p r a)) := by
    intro a hEa
    obtain ⟨hb0, hb1⟩ := divClass_b0_b1_masks p pid a 0 (hdiv0 a hEa)
    funext b; simp only [singleFullTrace, cons2Trace]; split_ifs with h0 h1
    · rw [show b = ⟨0, by decide⟩ from Fin.ext h0, hb0]
    · rw [show b = ⟨1, by decide⟩ from Fin.ext h1, hb1]
    · have hp := packRingTrace_remTrace 7 p pid a 2 (by decide) ⟨b.val - 2, by omega⟩
      rw [show (⟨2 + (b.val - 2), by omega⟩ : Fin 10) = b from Fin.ext (by dsimp only; omega)] at hp; exact hp.symm
  let G39 : (Fin 39 → Bool × Bool) → Bool → ℚ := fun tr on49 =>
    G (cons2Trace (b0Mask 0) (b1Mask 0) (packRingTrace 7 tr on49))
  have hmono39 : MonoG 39 G39 :=
    ⟨fun _ _ => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => by
      simp only [cons2Trace]; split_ifs <;> [exact mask2Le_refl _; exact mask2Le_refl _; exact packRingTrace_mono 7 ht hb _]⟩
  have hcongr : pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) =
      pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) :=
    pSum_congr fun a ha => by rw [hft8 a ha.1]
  -- 1-step split at `l = 10` (`mk39 0 = none`) using `pJoin` / `other`!
  have hmk0 : mk39 0 = none := mkOfBlockMarks_zero_eq_none 7 M
  let mk38 : Fin 38 → Option Bool := fun i => mk39 i.succ
  have hmatches_eq : ∀ a, matchesMarks p r 10 mk39 a ↔ matchesMarks p r 11 mk38 a := fun a => by
    constructor
    · intro hm i ht hi
      simpa only [show 10 + i.succ.val = 11 + i.val by simp; omega] using hm i.succ ht hi
    · intro hm i ht hi; cases i using Fin.cases with
      | zero => rw [hmk0] at hi; cases hi
      | succ i' => simpa only [show 11 + i'.val = 10 + i'.succ.val by simp; omega] using hm i' ht hi
  have hdom_39 :
      pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) ≤
      (pCard E : ℚ) * chainMarksEval 39 0 mk39 (.ofR .ON_P) (fun tr stF => G39 tr (isOn stF)) := by
    have hsplit_y : y = GateA.PrimeRing.pJoin (bits r 10) ∨ y = GateA.PrimeRing.pJoin (bit (!r.branch 10)) := by
      unfold bits bit GateA.PrimeRing.pJoin; cases r.branch 10 <;> rcases hy with rfl | rfl <;> simp
    let E_eq : PathID → Prop := fun a => E a ∧ (pathOf p a).branch 10 = r.branch 10
    let E_ne : PathID → Prop := fun a => E a ∧ (pathOf p a).branch 10 = !r.branch 10
    have hE_eq_pre : ∀ a b, (splitPath 12 (by decide) a).1 = (splitPath 12 (by decide) b).1 → (E_eq a ↔ E_eq b) := fun a b hab =>
      and_congr (by simp only [E, pathOf_index_depends_prefix p 12 (by decide) hab (l := 10) (by decide)])
        (by rw [pathOf_branch_depends_prefix p 12 (by decide) hab (l := 10) (by decide)])
    have hE_ne_pre : ∀ a b, (splitPath 12 (by decide) a).1 = (splitPath 12 (by decide) b).1 → (E_ne a ↔ E_ne b) := fun a b hab =>
      and_congr (by simp only [E, pathOf_index_depends_prefix p 12 (by decide) hab (l := 10) (by decide)])
        (by rw [pathOf_branch_depends_prefix p 12 (by decide) hab (l := 10) (by decide)])
    have hc1 := split_half_branch_pCard p (by decide) (r.branch 10) E hEpre
    have hc2 := split_half_branch_pCard p (by decide) (!r.branch 10) E hEpre
    have hpart : pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) =
        pSum (fun a => E_eq a ∧ matchesMarks p r 11 mk38 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) +
        pSum (fun a => E_ne a ∧ matchesMarks p r 11 mk38 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) := by
      rw [pSum_ext _ (fun a => and_congr_right' (hmatches_eq a)), pSum_disj2 _ (fun a => (pathOf p a).branch 10 = r.branch 10)]
      congr 1
      · exact pSum_ext _ fun a => by simp only [E_eq]; tauto
      · exact pSum_ext _ fun a => by
          simp only [E_ne]; constructor
          · rintro ⟨⟨hEa, hm⟩, hne⟩; exact ⟨⟨hEa, by revert hne; cases (pathOf p a).branch 10 <;> cases r.branch 10 <;> decide⟩, hm⟩
          · rintro ⟨⟨hEa, hba⟩, hm⟩; exact ⟨⟨hEa, hm⟩, by rw [hba]; cases r.branch 10 <;> decide⟩
    rw [hpart]
    have hih := single_layer_dom_marks p r 38 11 (by decide) mk38
    have hmono38 : ∀ a0 b0, MonoG 38 (fun tr on49 => G39 (Fin.cons (a0, b0) tr) on49) := fun a0 b0 =>
      ⟨fun _ _ => hmono39.1 _ _, fun t1 t2 x1 x2 ht hx => hmono39.2 _ _ _ _ (fun i => by
        cases i using Fin.cases with | zero => exact maskPairLe_refl _ | succ i' => simpa using ht i') hx⟩
    have hstep_onP : chainMarksEval 39 0 mk39 (.ofR .ON_P) (fun tr stF => G39 tr (isOn stF)) =
        (1 / 2 : ℚ) * chainMarksEval 38 1 mk38 (.ofR .ON_P) (fun tr stF => G39 (Fin.cons (false, true) tr) (isOn stF)) +
        (1 / 2 : ℚ) * chainMarksEval 38 1 mk38 (.ofR .MAX) (fun tr stF => G39 (Fin.cons (true, false) tr) (isOn stF)) := by
      conv_lhs => unfold chainMarksEval
      rw [hmk0]; simp only [stepUnmarkedEval, nextU, mk38]; rfl
    rw [hstep_onP]
    have hmono_b : ∀ (a1 a2 b1 b2 : Bool) (st : StepState), maskPairLe (a1, b1) (a2, b2) →
        chainMarksEval 38 1 mk38 st (fun tr stF => G39 (Fin.cons (a1, b1) tr) (isOn stF)) ≤
        chainMarksEval 38 1 mk38 st (fun tr stF => G39 (Fin.cons (a2, b2) tr) (isOn stF)) := fun a1 a2 b1 b2 st hp =>
      chainMarksEval_mono_fun 38 1 mk38 st fun tr stF =>
        hmono39.2 _ _ _ _ (fun i => by cases i using Fin.cases with | zero => simpa using hp | succ i' => exact maskPairLe_refl _) (by simp)
    rcases hsplit_y with hyj | hyo
    · have htr_eq : ∀ a, E_eq a ∧ matchesMarks p r 11 mk38 a →
          G39 (remTrace p r a 10 39) (termOn p r a) = G39 (Fin.cons (false, false) (remTrace p r a 11 38)) (termOn p r a) := by
        intro a ha
        have hstep := off_step_pJoin_same (pathOf p a) r 10 (by rw [← hyj]; exact hdel a ha.1.1) ha.1.2
        rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hstep.2.1, hstep.2.2.1]
      have htr_ne : ∀ a, E_ne a ∧ matchesMarks p r 11 mk38 a →
          G39 (remTrace p r a 10 39) (termOn p r a) = G39 (Fin.cons (false, false) (remTrace p r a 11 38)) (termOn p r a) := by
        intro a ha
        have hne : (pathOf p a).branch 10 ≠ r.branch 10 := by rw [ha.1.2]; cases r.branch 10 <;> decide
        have hstep := off_step_pJoin_diff (pathOf p a) r 10 (by rw [← hyj]; exact hdel a ha.1.1) hne
        rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hstep.2.1, hstep.2.2]
      rw [pSum_congr htr_eq, pSum_congr htr_ne]
      have h1_raw := (hih (fun tr on49 => G39 (Fin.cons (false, false) tr) on49) (hmono38 false false)).2
        11 le_rfl false (if r.branch 10 then 2 else -2) (reset_ite_mp2_m (r.branch 10)) (by intro h; cases h)
        E_eq hE_eq_pre (fun a ha => pJoin_same_delta_m (pathOf p a) r 10 (by rw [← hyj]; exact hdel a ha.1) ha.2)
        (nextStepState 0 (bktOf 0)) (by rw [Nat.sub_self, show uOf 11 = nextU 0 from rfl]; exact offDom_reset_c2 0)
      have hal_eq : ∀ a, (E_eq a ∧ alivePath p r 11 (11 - 11) (if r.branch 10 then 2 else -2) a) ↔ E_eq a := fun a => by
        rw [Nat.sub_self]; simp [alivePath]
      rw [pSum_ext _ (fun a => and_congr_left' (hal_eq a)), pCard_ext hal_eq] at h1_raw
      have h1 : pSum (fun a => E_eq a ∧ matchesMarks p r 11 mk38 a)
          (fun a => G39 (Fin.cons (false, false) (remTrace p r a 11 38)) (termOn p r a)) ≤
          ((pCard E : ℚ) * (1 / 2)) *
            chainMarksEval 38 1 mk38 (.ofR .MAX) (fun tr stF => G39 (Fin.cons (true, false) tr) (isOn stF)) := by
        refine h1_raw.trans ?_
        have hc1' : (pCard E_eq : ℚ) = (pCard E : ℚ) * (1 / 2) := by simpa only [E_eq] using (by rw [hc1]; ring : (pCard (fun a => E a ∧ (pathOf p a).branch 10 = r.branch 10) : ℚ) = (pCard E : ℚ) * (1 / 2))
        rw [hc1']; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((chainMarksEval_le_max_onP 38 1 mk38 _ (hmono38 false false)).1 _ (isOffStep_nextStepState 0 (isOffStep_bktOf 0))).trans
          (hmono_b false true false false (.ofR .MAX) (by simp [maskPairLe]))
      have h2_raw := (hih (fun tr on49 => G39 (Fin.cons (false, false) tr) on49) (hmono38 false false)).1
        E_ne hE_ne_pre (fun a ha => (delta_zero _ _ 11).mpr
          (off_step_pJoin_diff (pathOf p a) r 10 (by rw [← hyj]; exact hdel a ha.1) (by rw [ha.2]; cases r.branch 10 <;> decide)).1)
      have h2 : pSum (fun a => E_ne a ∧ matchesMarks p r 11 mk38 a)
          (fun a => G39 (Fin.cons (false, false) (remTrace p r a 11 38)) (termOn p r a)) ≤
          ((pCard E : ℚ) * (1 / 2)) *
            chainMarksEval 38 1 mk38 (.ofR .ON_P) (fun tr stF => G39 (Fin.cons (false, true) tr) (isOn stF)) := by
        refine h2_raw.trans ?_
        have hc2' : (pCard E_ne : ℚ) = (pCard E : ℚ) * (1 / 2) := by simpa only [E_ne] using (by rw [hc2]; ring : (pCard (fun a => E a ∧ (pathOf p a).branch 10 = !r.branch 10) : ℚ) = (pCard E : ℚ) * (1 / 2))
        rw [hc2']; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((chainMarksEval_le_max_onP 38 1 mk38 _ (hmono38 false false)).2.2).trans
          (hmono_b false false false true (.ofR .ON_P) (by simp [maskPairLe]))
      linarith
    · have htr_eq : ∀ a, E_eq a ∧ matchesMarks p r 11 mk38 a →
          G39 (remTrace p r a 10 39) (termOn p r a) = G39 (Fin.cons (true, false) (remTrace p r a 11 38)) (termOn p r a) := by
        intro a ha
        have hstep := off_step_other_same (pathOf p a) r 10 (by rw [← hyo]; exact hdel a ha.1.1) ha.1.2
        rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hstep.1, hstep.2.2.1]
      have htr_ne : ∀ a, E_ne a ∧ matchesMarks p r 11 mk38 a →
          G39 (remTrace p r a 10 39) (termOn p r a) = G39 (Fin.cons (false, true) (remTrace p r a 11 38)) (termOn p r a) := by
        intro a ha
        have hne : (pathOf p a).branch 10 ≠ r.branch 10 := by rw [ha.1.2]; cases r.branch 10 <;> decide
        have hstep := off_step_other_diff (pathOf p a) r 10 (by rw [← hyo]; exact hdel a ha.1.1) hne
        rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hstep.1, hstep.2.2.1]
      rw [pSum_congr htr_eq, pSum_congr htr_ne]
      have h1_raw := (hih (fun tr on49 => G39 (Fin.cons (true, false) tr) on49) (hmono38 true false)).2
        11 le_rfl false (if r.branch 10 then -2 else 2) (reset_ite_pm2_m (r.branch 10)) (by intro h; cases h)
        E_eq hE_eq_pre (fun a ha => other_same_delta_m (pathOf p a) r 10 (by rw [← hyo]; exact hdel a ha.1) ha.2)
        (nextStepState 0 (bktOf 0)) (by rw [Nat.sub_self, show uOf 11 = nextU 0 from rfl]; exact offDom_reset_c2 0)
      have hal_eq : ∀ a, (E_eq a ∧ alivePath p r 11 (11 - 11) (if r.branch 10 then -2 else 2) a) ↔ E_eq a := fun a => by
        rw [Nat.sub_self]; simp [alivePath]
      rw [pSum_ext _ (fun a => and_congr_left' (hal_eq a)), pCard_ext hal_eq] at h1_raw
      have h1 : pSum (fun a => E_eq a ∧ matchesMarks p r 11 mk38 a)
          (fun a => G39 (Fin.cons (true, false) (remTrace p r a 11 38)) (termOn p r a)) ≤
          ((pCard E : ℚ) * (1 / 2)) *
            chainMarksEval 38 1 mk38 (.ofR .MAX) (fun tr stF => G39 (Fin.cons (true, false) tr) (isOn stF)) := by
        refine h1_raw.trans ?_
        have hc1' : (pCard E_eq : ℚ) = (pCard E : ℚ) * (1 / 2) := by simpa only [E_eq] using (by rw [hc1]; ring : (pCard (fun a => E a ∧ (pathOf p a).branch 10 = r.branch 10) : ℚ) = (pCard E : ℚ) * (1 / 2))
        rw [hc1']; exact mul_le_mul_of_nonneg_left
          ((chainMarksEval_le_max_onP 38 1 mk38 _ (hmono38 true false)).1 _ (isOffStep_nextStepState 0 (isOffStep_bktOf 0))) (by positivity)
      have hno3_pm4 : ¬ targets3 (if r.branch 10 then (-4 : ℤ) else 4) := by
        cases r.branch 10 <;> simp [targets3]
      have h2_raw := (hih (fun tr on49 => G39 (Fin.cons (false, true) tr) on49) (hmono38 false true)).2
        11 le_rfl true (if r.branch 10 then -4 else 4) (reset_ite_pm4_m (r.branch 10)) (fun _ _ => hno3_pm4)
        E_ne hE_ne_pre (fun a ha => other_diff_delta_m (pathOf p a) r 10 (by rw [← hyo]; exact hdel a ha.1) (by rw [ha.2]; cases r.branch 10 <;> decide))
        (nextStepState 0 .C4_0) (by rw [Nat.sub_self, show uOf 11 = nextU 0 from rfl]; exact offDom_reset_c4 0)
      have hal_ne : ∀ a, (E_ne a ∧ alivePath p r 11 (11 - 11) (if r.branch 10 then -4 else 4) a) ↔ E_ne a := fun a => by
        rw [Nat.sub_self]; simp [alivePath]
      rw [pSum_ext _ (fun a => and_congr_left' (hal_ne a)), pCard_ext hal_ne] at h2_raw
      have h2 : pSum (fun a => E_ne a ∧ matchesMarks p r 11 mk38 a)
          (fun a => G39 (Fin.cons (false, true) (remTrace p r a 11 38)) (termOn p r a)) ≤
          ((pCard E : ℚ) * (1 / 2)) *
            chainMarksEval 38 1 mk38 (.ofR .ON_P) (fun tr stF => G39 (Fin.cons (false, true) tr) (isOn stF)) := by
        refine h2_raw.trans ?_
        have hc2' : (pCard E_ne : ℚ) = (pCard E : ℚ) * (1 / 2) := by simpa only [E_ne] using (by rw [hc2]; ring : (pCard (fun a => E a ∧ (pathOf p a).branch 10 = !r.branch 10) : ℚ) = (pCard E : ℚ) * (1 / 2))
        rw [hc2']; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha := (chainMarksEval_le_max_onP 38 1 mk38 _ (hmono38 false true)).1 _ (isOffStep_nextStepState 0 (st := .C4_0) trivial)
        have hb := (chainMarksEval_le_max_onP 38 1 mk38 _ (hmono38 false true)).2.1
        exact ha.trans hb
      linarith
  have hcard_le : (pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ) ≤ (1 / 2048 : ℚ) := by
    have h := avgPaths1_index_le p 0 w (by decide)
    rw [marginal_zero, Nat.add_zero] at h
    have heq : avgPaths1 (fun a => if (pathOf p a).index 10 = w then (1 : ℚ) else 0) =
        (pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ) := by
      unfold avgPaths1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, pCard_eq_card]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      congr 1
    rwa [heq] at h
  have hchain_eq : chainMarksEval 39 0 mk39 (.ofR .ON_P) (fun tr stF => G39 tr (isOn stF)) =
      ∑ T : FullTrace, zeroPrefixFullMarksProb .ON_P M T * G T := by
    rw [sum_zeroPrefixFullMarksProb]
    exact chainMarksEval_eq_sum_ringTailMarksProb 7 .ON_P M (fun X => G (cons2Trace (b0Mask 0) (b1Mask 0) X))
  have hrhs_nn : 0 ≤ ∑ T : FullTrace, zeroPrefixFullMarksProb .ON_P M T * G T :=
    Finset.sum_nonneg fun T _ => mul_nonneg (zeroPrefixFullMarksProb_nonneg .ON_P M T) (hG_nn T)
  rw [hcongr]
  calc pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) / ((2 ^ 50 : ℕ) : ℚ)
      ≤ ((pCard E : ℚ) * chainMarksEval 39 0 mk39 (.ofR .ON_P) (fun tr stF => G39 tr (isOn stF))) / ((2 ^ 50 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right hdom_39 (by positivity)
    _ = ((pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) * ∑ T : FullTrace, zeroPrefixFullMarksProb .ON_P M T * G T := by
        rw [hchain_eq, mul_div_right_comm]
    _ ≤ (1 / 2048 : ℚ) * ∑ T : FullTrace, zeroPrefixFullMarksProb .ON_P M T * G T :=
        mul_le_mul_of_nonneg_right hcard_le hrhs_nn

open Classical in
/-- Marked 1-donor full-trace domination for a `δ = ±3` (`targets3 y`) hit at layer `10`. -/
theorem single_layer10_delta3_fullTrace_marks_dom (p : Pos) (pid : PathID) (M : Fin 8 → BlockMark)
    {w : ℕ} {y : ℤ} (hy : targets3 y)
    (hdel : ∀ a : PathID, (pathOf p a).index 10 = w →
      delta (pathOf p a) (pathOf p pid) 10 = y % (RING_M : ℤ))
    (G : FullTrace → ℚ) (hG_nn : ∀ T, 0 ≤ G T)
    (hG_mono : ∀ T1 T2, fullTraceLe T1 T2 → G T1 ≤ G T2) :
    pSum (fun a => (pathOf p a).index 10 = w ∧ matchesMarks p (pathOf p pid) 10 (mkOfBlockMarks 7 M) a)
      (fun a => G (singleFullTrace p pid a)) / ((2 ^ 50 : ℕ) : ℚ) ≤
      (1 / 2048 : ℚ) * ∑ T : FullTrace, zeroPrefixFullMarksProb .C4_1 M T * G T := by
  let r := pathOf p pid
  let mk39 := mkOfBlockMarks 7 M
  let E : PathID → Prop := fun a => (pathOf p a).index 10 = w
  have hEpre : ∀ a b, (splitPath 11 (by decide) a).1 = (splitPath 11 (by decide) b).1 → (E a ↔ E b) := by
    intro a b hab
    have h10 := pathOf_index_depends_prefix p 11 (by decide) hab (l := 10) (by decide)
    simp only [E, h10]
  have hdiv0 : ∀ a, E a → divClass pid a = 0 := by
    intro a hEa
    have hd := hdel a hEa
    have hne_root : (pathOf p a).root ≠ r.root :=
      layer10_delta13_diff_root (pathOf p a) r (by
        unfold targets3 at hy; rcases hy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hd))
        · exact Or.inr (Or.inr (Or.inr hd)))
    exact (divClass_iff_bits pid a 0).mpr ⟨fun _ h => by omega, fun _ => by
      intro heq
      have h1 := pathBit_pathOf p a (i := 0) (by decide)
      have h2 := pathBit_pathOf p pid (i := 0) (by decide)
      simp only [pathBit] at h1 h2
      exact hne_root (bit_inj (h1.trans ((congrArg bit heq).trans h2.symm)))⟩
  have hft8 : ∀ a, E a →
      singleFullTrace p pid a = cons2Trace (b0Mask 0) (b1Mask 0) (packRingTrace 7 (remTrace p r a 10 39) (termOn p r a)) := by
    intro a hEa
    obtain ⟨hb0, hb1⟩ := divClass_b0_b1_masks p pid a 0 (hdiv0 a hEa)
    funext b; simp only [singleFullTrace, cons2Trace]; split_ifs with h0 h1
    · rw [show b = ⟨0, by decide⟩ from Fin.ext h0, hb0]
    · rw [show b = ⟨1, by decide⟩ from Fin.ext h1, hb1]
    · have hp := packRingTrace_remTrace 7 p pid a 2 (by decide) ⟨b.val - 2, by omega⟩
      rw [show (⟨2 + (b.val - 2), by omega⟩ : Fin 10) = b from Fin.ext (by dsimp only; omega)] at hp; exact hp.symm
  let G39 : (Fin 39 → Bool × Bool) → Bool → ℚ := fun tr on49 =>
    G (cons2Trace (b0Mask 0) (b1Mask 0) (packRingTrace 7 tr on49))
  have hmono39 : MonoG 39 G39 :=
    ⟨fun _ _ => hG_nn _, fun t1 t2 b1 b2 ht hb => hG_mono _ _ fun b => by
      simp only [cons2Trace]; split_ifs <;> [exact mask2Le_refl _; exact mask2Le_refl _; exact packRingTrace_mono 7 ht hb _]⟩
  have hcongr : pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G (singleFullTrace p pid a)) =
      pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) :=
    pSum_congr fun a ha => by rw [hft8 a ha.1]
  have hmk0 : mk39 0 = none := mkOfBlockMarks_zero_eq_none 7 M
  let mk38 : Fin 38 → Option Bool := fun i => mk39 i.succ
  have hmatches_eq : ∀ a, matchesMarks p r 10 mk39 a ↔ matchesMarks p r 11 mk38 a := fun a => by
    constructor
    · intro hm i ht hi
      simpa only [show 10 + i.succ.val = 11 + i.val by simp; omega] using hm i.succ ht hi
    · intro hm i ht hi; cases i using Fin.cases with
      | zero => rw [hmk0] at hi; cases hi
      | succ i' => simpa only [show 11 + i'.val = 10 + i'.succ.val by simp; omega] using hm i' ht hi
  have htr_miss : ∀ a, E a ∧ matchesMarks p r 10 mk39 a →
      G39 (remTrace p r a 10 39) (termOn p r a) = G39 (Fin.cons (false, false) (remTrace p r a 11 38)) (termOn p r a) := by
    intro a ha
    have hidx : (pathOf p a).index 10 ≠ r.index 10 := mt (delta_zero _ _ 10).mpr (by
      rw [hdel a ha.1]; unfold targets3 at hy; rcases hy with rfl | rfl <;> decide)
    have hm1 : delta (pathOf p a) r 10 ≠ (-1 : ℤ) % (RING_M : ℤ) := by
      rw [hdel a ha.1]; exact targets3_ne_targets hy (Or.inl rfl)
    have hp1 : delta (pathOf p a) r 10 ≠ (1 : ℤ) % (RING_M : ℤ) := by
      rw [hdel a ha.1]; exact targets3_ne_targets hy (Or.inr rfl)
    have hmiss := off_step_miss (pathOf p a) r 10 hidx hm1 hp1
    rw [remTrace_succ]; congr 1; congr 1; simp [stepMask, hmiss.2.1, hmiss.2.2]
  have hmono38 : MonoG 38 (fun tr on49 => G39 (Fin.cons (false, false) tr) on49) :=
    ⟨fun _ _ => hmono39.1 _ _, fun t1 t2 x1 x2 ht hx => hmono39.2 _ _ _ _ (fun i => by
      cases i using Fin.cases with | zero => exact maskPairLe_refl _ | succ i' => simpa using ht i') hx⟩
  have hdom_38 := (single_layer_dom_marks p r 38 11 (by decide) mk38 _ hmono38).2
    10 (by decide) true y (targets3_imp_reset_true hy) (fun _ h => by omega)
    E hEpre hdel (nextStepState 0 (.ofR .C4_1)) (by simp [offDom, uOf, nextStepState])
  have hal1 : ∀ a, (E a ∧ alivePath p r 10 (11 - 10) y a) ↔ E a := fun a => by
    rw [show 11 - 10 = 1 by decide]
    exact ⟨And.left, fun ha => ⟨ha, reset3_alive_le_9 p r (by decide) hy a⟩⟩
  rw [pSum_ext _ (fun a => and_congr_left' (hal1 a)), pCard_ext hal1] at hdom_38
  have hstep_c4 : chainMarksEval 39 0 mk39 (.ofR .C4_1) (fun tr stF => G39 tr (isOn stF)) =
      chainMarksEval 38 1 mk38 (nextStepState 0 (.ofR .C4_1)) (fun tr stF => G39 (Fin.cons (false, false) tr) (isOn stF)) := by
    conv_lhs => unfold chainMarksEval
    rw [hmk0]; simp only [stepUnmarkedEval, collapseEval, hitHaz, nextU, mk38, zero_div, zero_mul, mul_zero, sub_zero, one_mul, zero_add]; rfl
  have hdom_39 :
      pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) ≤
      (pCard E : ℚ) * chainMarksEval 39 0 mk39 (.ofR .C4_1) (fun tr stF => G39 tr (isOn stF)) := by
    rw [pSum_congr htr_miss, pSum_ext _ (fun a => and_congr_right' (hmatches_eq a)), hstep_c4]
    exact hdom_38
  have hcard_le : (pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ) ≤ (1 / 2048 : ℚ) := by
    have h := avgPaths1_index_le p 0 w (by decide)
    rw [marginal_zero, Nat.add_zero] at h
    have heq : avgPaths1 (fun a => if (pathOf p a).index 10 = w then (1 : ℚ) else 0) =
        (pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ) := by
      unfold avgPaths1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, pCard_eq_card]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      congr 1
    rwa [heq] at h
  have hchain_eq : chainMarksEval 39 0 mk39 (.ofR .C4_1) (fun tr stF => G39 tr (isOn stF)) =
      ∑ T : FullTrace, zeroPrefixFullMarksProb .C4_1 M T * G T := by
    rw [sum_zeroPrefixFullMarksProb]
    exact chainMarksEval_eq_sum_ringTailMarksProb 7 .C4_1 M (fun X => G (cons2Trace (b0Mask 0) (b1Mask 0) X))
  have hrhs_nn : 0 ≤ ∑ T : FullTrace, zeroPrefixFullMarksProb .C4_1 M T * G T :=
    Finset.sum_nonneg fun T _ => mul_nonneg (zeroPrefixFullMarksProb_nonneg .C4_1 M T) (hG_nn T)
  rw [hcongr]
  calc pSum (fun a => E a ∧ matchesMarks p r 10 mk39 a) (fun a => G39 (remTrace p r a 10 39) (termOn p r a)) / ((2 ^ 50 : ℕ) : ℚ)
      ≤ ((pCard E : ℚ) * chainMarksEval 39 0 mk39 (.ofR .C4_1) (fun tr stF => G39 tr (isOn stF))) / ((2 ^ 50 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right hdom_39 (by positivity)
    _ = ((pCard E : ℚ) / ((2 ^ 50 : ℕ) : ℚ)) * ∑ T : FullTrace, zeroPrefixFullMarksProb .C4_1 M T * G T := by
        rw [hchain_eq, mul_div_right_comm]
    _ ≤ (1 / 2048 : ℚ) * ∑ T : FullTrace, zeroPrefixFullMarksProb .C4_1 M T * G T :=
        mul_le_mul_of_nonneg_right hcard_le hrhs_nn

open Classical in
/-- Single-block upper bound on `blockPayoffBDOnly` (without subtracting `blockPayoffDirect`) when `∃ u, bdBit b u = true`. -/
private theorem blockPayoffBDOnly_le_modes_of_exists {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (j : Fin 8) (hex : ∃ u : Fin 5, bdBit p pid ps ⟨j.val + 2, by omega⟩ u = true) :
    let b : Fin 10 := ⟨j.val + 2, by omega⟩
    blockPayoffBDOnly p pid ps b ≤
      ∑ m ∈ (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase .none,
        ∑ idx : CompatIdx q m,
          if (∀ d : Fin q,
            match assignOf idx d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) (pathOf p pid) (5 * b.val + u.val + 1) =
                markTarget (pathOf p pid) (5 * b.val + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) (pathOf p pid) (5 * b.val + u.val + 1) =
                markTarget (pathOf p pid) (5 * b.val + u.val + 1) true % (RING_M : ℤ))
          then modeCov m (fun d => singleBlockMask p pid (ps d) b) else 0 := by
  intro b
  let r := pathOf p pid
  have hterm_nn : ∀ m : RingBlockMode, ∀ idx : CompatIdx q m,
      0 ≤ (if (∀ d : Fin q,
        match assignOf idx d with
        | .none => True
        | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
        | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
      then modeCov m (fun d => singleBlockMask p pid (ps d) b) else 0) := fun m idx => by
    split_ifs <;> [exact modeCov_nonneg m _; exact le_rfl]
  have hbd_donors : ∀ u : Fin 5, bdBit p pid ps b u = true →
      ∃ d₁ d₂ : Fin q, d₁ ≠ d₂ ∧
        delta (pathOf p (ps d₁)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ) ∧
        delta (pathOf p (ps d₂)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ) := by
    intro u hbu; simp only [bdBit, decide_eq_true_eq] at hbu
    obtain ⟨⟨_, ⟨dA, rfl⟩, hA⟩, ⟨_, ⟨dB, rfl⟩, hB⟩⟩ := hbu.2.2
    have hiff := bothDirect_delta_iff (pathOf p (ps dA)) r (l := 5 * b.val + u.val) (by omega)
    have hiffB := bothDirect_delta_iff (pathOf p (ps dB)) r (l := 5 * b.val + u.val) (by omega)
    cases hbr : r.branch (5 * b.val + u.val)
    · have h1 := (hiff.1 hbr).1.mp hA; have h3 := (hiffB.1 hbr).2.mp hB
      have hne : dA ≠ dB := fun he => by subst he; exact absurd (h1.symm.trans h3) (by decide)
      refine ⟨dA, dB, hne, ?_, ?_⟩ <;> simp only [markTarget, show 5 * b.val + u.val + 1 - 1 = 5 * b.val + u.val by omega, hbr, Bool.false_eq_true, ↓reduceIte] <;> assumption
    · have h3 := (hiff.2 hbr).1.mp hA; have h1 := (hiffB.2 hbr).2.mp hB
      have hne : dB ≠ dA := fun he => by subst he; exact absurd (h1.symm.trans h3) (by decide)
      refine ⟨dB, dA, hne, ?_, ?_⟩ <;> simp only [markTarget, show 5 * b.val + u.val + 1 - 1 = 5 * b.val + u.val by omega, hbr, ↓reduceIte] <;> assumption
  obtain ⟨u0, hu0t⟩ := hex
  by_cases htwo : ∃ u1 : Fin 5, u1 ≠ u0 ∧ bdBit p pid ps b u1 = true
  · obtain ⟨u1, hne10, hu1t⟩ := htwo
    let uA : Fin 5 := if u0.val < u1.val then u0 else u1
    let uB : Fin 5 := if u0.val < u1.val then u1 else u0
    have hltAB : uA.val < uB.val := by
      dsimp only [uA, uB]; split_ifs with h
      · exact h
      · have : u0.val ≠ u1.val := fun he => hne10 (Fin.ext he.symm); omega
    have hAt : bdBit p pid ps b uA = true := by dsimp only [uA]; split_ifs <;> assumption
    have hBt : bdBit p pid ps b uB = true := by dsimp only [uB]; split_ifs <;> assumption
    have huB48 : 5 * b.val + uB.val < 48 := by simp only [bdBit, decide_eq_true_eq] at hBt; exact hBt.2.1
    obtain ⟨d1, d2, _, hd1, hd2⟩ := hbd_donors uA hAt
    obtain ⟨d3, d4, _, hd3, hd4⟩ := hbd_donors uB hBt
    have hdisj := same_block_two_bothDirect_disjoint p r
      (l₁ := 5 * b.val + uA.val + 1) (l₂ := 5 * b.val + uB.val + 1)
      (by dsimp only [b]; omega) (by omega) (by have := uB.isLt; omega) (by omega) hd1 hd2 hd3 hd4
    let idx0 : CompatIdx q (.two uA uB) :=
      ⟨(d1, d2, d3, d4), fun h => hdisj.1 (congrArg ps h), fun h => hdisj.2.1 (congrArg ps h),
        fun h => hdisj.2.2.1 (congrArg ps h), fun h => hdisj.2.2.2.1 (congrArg ps h),
        fun h => hdisj.2.2.2.2.1 (congrArg ps h), fun h => hdisj.2.2.2.2.2 (congrArg ps h)⟩
    have hsat : ∀ d : Fin q, match assignOf idx0 d with
        | .none => True
        | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
        | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ) := by
      intro d; dsimp only [assignOf, idx0]; split_ifs with h1 h2 h3 h4 <;> [subst h1; subst h2; subst h3; subst h4; trivial] <;> assumption
    have hmemM : RingBlockMode.two uA uB ∈ (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase .none := by
      refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [validRingMode, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hltAB, ?_⟩
      by_cases hj7 : j.val = 7
      · simp only [hj7, ↓reduceIte, decide_eq_true_eq]; dsimp only [b] at huB48; omega
      · simp [hj7]
    refine (blockPayoffBDOnly_le_one p pid ps b).trans ?_
    have h1_le : (1 : ℚ) ≤ ∑ idx : CompatIdx q (.two uA uB),
        if (∀ d : Fin q, match assignOf idx d with
          | .none => True
          | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
          | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
        then modeCov (.two uA uB) (fun d => singleBlockMask p pid (ps d) b) else 0 := by
      calc (1 : ℚ) = if (∀ d : Fin q, match assignOf idx0 d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
          then modeCov (.two uA uB) (fun d => singleBlockMask p pid (ps d) b) else 0 := by rw [if_pos hsat]; rfl
        _ ≤ _ := Finset.single_le_sum (fun idx _ => hterm_nn (.two uA uB) idx) (Finset.mem_univ idx0)
    exact h1_le.trans (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun idx _ => hterm_nn m idx) hmemM)
  · push Not at htwo
    have hmc_eq : mcBDOnly p pid ps b = mcDirectWithBit p pid ps b u0 := by
      funext v; unfold mcBDOnly mcDirectWithBit
      by_cases hv : v = u0
      · subst hv; dsimp only [b]; simp [hu0t]
      · have hvf : bdBit p pid ps b v = false := by cases h : bdBit p pid ps b v <;> [rfl; exact (htwo v hv h).elim]
        simp [hv, hvf]
    have hbd_eq : blockPayoffBDOnly p pid ps b = blockCovExactBit u0 (fun d => singleBlockMask p pid (ps d) b) := by
      rw [← blockPayoffDirectWithBit_eq]; unfold blockPayoffBDOnly blockPayoffDirectWithBit; rw [hmc_eq]
    have hu048 : 5 * b.val + u0.val < 48 := by simp only [bdBit, decide_eq_true_eq] at hu0t; exact hu0t.2.1
    obtain ⟨d1, d2, hne12, hd1, hd2⟩ := hbd_donors u0 hu0t
    let idx0 : CompatIdx q (.one u0) := ⟨(d1, d2), hne12⟩
    have hsat : ∀ d : Fin q, match assignOf idx0 d with
        | .none => True
        | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
        | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ) := by
      intro d; dsimp only [assignOf, idx0]; split_ifs with h1 h2 <;> [subst h1; subst h2; trivial] <;> assumption
    have hmemM : RingBlockMode.one u0 ∈ (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase .none := by
      refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [validRingMode]; by_cases hj7 : j.val = 7
      · simp only [hj7, ↓reduceIte, decide_eq_true_eq]; dsimp only [b] at hu048; omega
      · simp [hj7]
    rw [hbd_eq]
    have hbit_le : blockCovExactBit u0 (fun d => singleBlockMask p pid (ps d) b) ≤
        ∑ idx : CompatIdx q (.one u0),
          if (∀ d : Fin q, match assignOf idx d with
            | .none => True
            | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
            | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
          then modeCov (.one u0) (fun d => singleBlockMask p pid (ps d) b) else 0 := by
      calc blockCovExactBit u0 (fun d => singleBlockMask p pid (ps d) b)
          = if (∀ d : Fin q, match assignOf idx0 d with
              | .none => True
              | .hit1 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) false % (RING_M : ℤ)
              | .hit3 u => delta (pathOf p (ps d)) r (5 * b.val + u.val + 1) = markTarget r (5 * b.val + u.val + 1) true % (RING_M : ℤ))
            then modeCov (.one u0) (fun d => singleBlockMask p pid (ps d) b) else 0 := by rw [if_pos hsat]; rfl
        _ ≤ _ := Finset.single_le_sum (fun idx _ => hterm_nn (.one u0) idx) (Finset.mem_univ idx0)
    exact hbit_le.trans (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun idx _ => hterm_nn m idx) hmemM)

private theorem sum_seamL10BD_all_eq {q : ℕ} (hq2 : 2 ≤ q) :
    ∑ ms ∈ Finset.univ.filter (fun ms : Fin 8 → RingBlockMode => validModes ms = true),
      ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
        ∑ Ts : Fin q → FullTrace,
          (∏ d : Fin q,
            if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
            else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
            else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
          (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
            ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)) =
    seamL10BDCombTotal q := by
  let eT : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 32 × Fin 32) × (Fin q → Fin 8 → Fin 32 × Fin 32)) ≃ (Fin q → FullTrace) :=
    { toFun := fun p d => cons2Trace (p.1 d) (p.2.1 d) (p.2.2 d)
      invFun := fun Ts => (fun d => Ts d ⟨0, by decide⟩, fun d => Ts d ⟨1, by decide⟩, fun d j => Ts d ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨_, _, _⟩ => by
        apply Prod.ext; · funext d; rfl
        apply Prod.ext; · funext d; rfl
        funext d j; simp [cons2Trace]
      right_inv := fun Ts => funext fun d => funext fun b => by
        simp only [cons2Trace]; split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; apply Fin.ext; dsimp only; omega }
  have hinner_Ts : ∀ (ms : Fin 8 → RingBlockMode) (idxs : (j : Fin 8) → CompatIdx q (ms j)),
      (∑ Ts : Fin q → FullTrace,
        (∏ d : Fin q,
          if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
          else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
          else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
        (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
          ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩))) =
      ∑ cs : Fin (q - 2) → Fin 12, (∏ i : Fin (q - 2), divWeight (cs i)) *
        (blockCovExact (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
         blockCovExactBit4 (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) *
         ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
           (∏ d : Fin q,
             if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (idxs j) d) (Xs d)
             else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (idxs j) d) (Xs d)
             else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (idxs j) d) (Xs d)) *
           (∏ j : Fin 8, modeCov (ms j) (fun d => Xs d j))) := by
    intro ms idxs
    rw [← eT.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have h0_eq : ∀ m0 m1 Xs d, eT (m0, m1, Xs) d ⟨0, by decide⟩ = m0 d := fun _ _ _ _ => rfl
    have h1_eq : ∀ m0 m1 Xs d, eT (m0, m1, Xs) d ⟨1, by decide⟩ = m1 d := fun _ _ _ _ => rfl
    have h2_eq : ∀ m0 m1 Xs d (j : Fin 8), eT (m0, m1, Xs) d ⟨j.val + 2, by omega⟩ = Xs d j := fun _ _ _ _ _ => by simp [eT, cons2Trace]
    have hprod_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32),
        (∏ d : Fin q,
          if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (eT (m0, m1, Xs) d)
          else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (eT (m0, m1, Xs) d)
          else seamFullMarksProb (fun j => assignOf (idxs j) d) (eT (m0, m1, Xs) d)) =
        ∑ cs : Fin (q - 2) → Fin 12,
          if (∀ d : Fin q, m0 d = if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
             (∀ d : Fin q, m1 d = if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) then
            (∏ i : Fin (q - 2), divWeight (cs i)) *
            (∏ d : Fin q,
              if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (idxs j) d) (Xs d)
              else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (idxs j) d) (Xs d)
              else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (idxs j) d) (Xs d))
          else 0 := by
      intro m0 m1 Xs
      let i0 : Fin q := ⟨0, by omega⟩
      let i1 : Fin q := ⟨1, by omega⟩
      have hne01 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      have hpeel : ∀ f : Fin q → ℚ, (∏ d : Fin q, f d) = f i0 * f i1 * ∏ j : Fin (q - 2), f ⟨j.val + 2, by omega⟩ := by
        intro f
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0),
          ← Finset.mul_prod_erase (Finset.univ.erase i0) f (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i1⟩), ← mul_assoc]
        congr 1
        refine Finset.prod_bij (fun d hd => ⟨d.val - 2, by
            have h1 := (Finset.mem_erase.mp hd).1; have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
            have : d.val ≠ 1 := fun h => h1 (Fin.ext h); have : d.val ≠ 0 := fun h => h0 (Fin.ext h); omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb he => by
            have ha1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
            have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
            have hb1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
            have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
            have hv := congrArg Fin.val he; simp only at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.val + 2, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only [i1] at this; omega,
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only [i0] at this; omega, Finset.mem_univ _⟩⟩,
            Fin.ext (by simp)⟩)
          (fun d hd => by
            have h1 : d.val ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Fin.ext h)
            have h0 : d.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 (Fin.ext h)
            exact congrArg f (Fin.ext (by simp; omega)))
      rw [hpeel]
      simp only [i0, i1, zeroPrefixFullMarksProb, seamFullMarksProb, h0_eq, h1_eq, h2_eq, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show ∀ j : Fin (q - 2), j.val + 2 ≠ 0 by intro j; omega,
        show ∀ j : Fin (q - 2), j.val + 2 ≠ 1 by intro j; omega]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cs _ => ?_
      by_cases hcond : (∀ d : Fin q, m0 d = if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
                       (∀ d : Fin q, m1 d = if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩))
      · rw [if_pos hcond, hpeel]
        have hm00 : m0 ⟨0, by omega⟩ = b0Mask 0 := by simpa using hcond.1 ⟨0, by omega⟩
        have hm10 : m1 ⟨0, by omega⟩ = b1Mask 0 := by simpa using hcond.2 ⟨0, by omega⟩
        have hm01 : m0 ⟨1, by omega⟩ = b0Mask 0 := by simpa using hcond.1 ⟨1, by omega⟩
        have hm11 : m1 ⟨1, by omega⟩ = b1Mask 0 := by simpa using hcond.2 ⟨1, by omega⟩
        rw [if_pos ⟨hm00, hm10⟩, if_pos ⟨hm01, hm11⟩]
        have hpr : (∏ j : Fin (q - 2),
            if m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j) then
              divWeight (cs j) * seamTailMarksProb (cs j) (fun k => assignOf (idxs k) ⟨j.val + 2, by omega⟩) (Xs ⟨j.val + 2, by omega⟩)
            else 0) =
            (∏ j : Fin (q - 2), divWeight (cs j)) *
            (∏ j : Fin (q - 2), seamTailMarksProb (cs j) (fun k => assignOf (idxs k) ⟨j.val + 2, by omega⟩) (Xs ⟨j.val + 2, by omega⟩)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h0j : m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) := by
            have := hcond.1 ⟨j.val + 2, by omega⟩; simp only [show ¬ (j.val + 2 < 2) by omega, ↓reduceDIte, Nat.add_sub_cancel] at this; exact this
          have h1j : m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j) := by
            have := hcond.2 ⟨j.val + 2, by omega⟩; simp only [show ¬ (j.val + 2 < 2) by omega, ↓reduceDIte, Nat.add_sub_cancel] at this; exact this
          rw [if_pos ⟨h0j, h1j⟩]
        rw [hpr]
        simp only [i0, i1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide,
          show ∀ j : Fin (q - 2), j.val + 2 ≠ 0 by intro j; omega,
          show ∀ j : Fin (q - 2), j.val + 2 ≠ 1 by intro j; omega, Nat.add_sub_cancel]
        ring
      · rw [if_neg hcond]
        by_cases h00 : m0 ⟨0, by omega⟩ = b0Mask 0 ∧ m1 ⟨0, by omega⟩ = b1Mask 0
        · by_cases h01 : m0 ⟨1, by omega⟩ = b0Mask 0 ∧ m1 ⟨1, by omega⟩ = b1Mask 0
          · have hex : ∃ j : Fin (q - 2), ¬ (m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j)) := by
              by_contra hall; push Not at hall; apply hcond; constructor <;> intro d
              · by_cases hd0 : d.val = 0
                · simp [show d = ⟨0, by omega⟩ from Fin.ext hd0, h00.1]
                · by_cases hd1 : d.val = 1
                  · simp [show d = ⟨1, by omega⟩ from Fin.ext hd1, h01.1]
                  · have hj := (hall ⟨d.val - 2, by omega⟩).1
                    simp only [show ¬ d.val < 2 by omega, ↓reduceDIte]
                    simpa only [show (⟨d.val - 2 + 2, by omega⟩ : Fin q) = d from Fin.ext (by simp; omega)] using hj
              · by_cases hd0 : d.val = 0
                · simp [show d = ⟨0, by omega⟩ from Fin.ext hd0, h00.2]
                · by_cases hd1 : d.val = 1
                  · simp [show d = ⟨1, by omega⟩ from Fin.ext hd1, h01.2]
                  · have hj := (hall ⟨d.val - 2, by omega⟩).2
                    simp only [show ¬ d.val < 2 by omega, ↓reduceDIte]
                    simpa only [show (⟨d.val - 2 + 2, by omega⟩ : Fin q) = d from Fin.ext (by simp; omega)] using hj
            obtain ⟨j0, hj0⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0), mul_zero]
          · rw [if_neg h01, mul_zero, zero_mul]
        · rw [if_neg h00, zero_mul, zero_mul]
    simp_rw [hprod_eq, h0_eq, h1_eq, h2_eq, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 8 → Fin 32 × Fin 32)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 32 × Fin 32))) (t := (Finset.univ : Finset (Fin (q - 2) → Fin 12)))]
    refine Finset.sum_congr rfl fun cs _ => ?_
    rw [Finset.sum_eq_single (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩))]
    · rw [Finset.sum_eq_single (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩))]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Xs _ => by rw [if_pos ⟨fun _ => rfl, fun _ => rfl⟩]; ring
      · intro m1 _ hne; refine Finset.sum_eq_zero fun Xs _ => by rw [if_neg (fun h => hne (funext h.2)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m0 _ hne; refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun Xs _ => by rw [if_neg (fun h => hne (funext h.1)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner_Ts]
  simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin (q - 2) → Fin 12)))]
  unfold seamL10BDCombTotal; rw [dif_pos hq2]
  refine Finset.sum_congr rfl fun cs _ => ?_
  simp_rw [← Finset.mul_sum]
  refine congrArg (fun x => (∏ i : Fin (q - 2), divWeight (cs i)) *
    (blockCovExact (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
     blockCovExactBit4 (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) * x)) ?_
  let eM : RingBlockMode × (Fin 7 → RingBlockMode) ≃ (Fin 8 → RingBlockMode) := Fin.consEquiv (fun _ => RingBlockMode)
  have hpull :
      (∑ ms ∈ Finset.univ.filter (fun ms : Fin 8 → RingBlockMode => validModes ms = true),
        ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
          ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
            (∏ d : Fin q,
              if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (idxs j) d) (Xs d)
              else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (idxs j) d) (Xs d)
              else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (idxs j) d) (Xs d)) *
            (∏ j : Fin 8, modeCov (ms j) (fun d => Xs d j))) =
      ∑ m0 ∈ Finset.univ.filter (fun m => validRingMode false m = true),
        ∑ idx0 : CompatIdx q m0,
          ∑ xs2 : Fin q → BlockOut,
            (∏ d : Fin q,
              if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (xs2 d)
              else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (xs2 d)
              else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (xs2 d)) *
              (modeCov m0 (fun d => (xs2 d).2) *
                ∑ mr ∈ Finset.univ.filter (fun mr : Fin 7 → RingBlockMode => validModes mr = true),
                  ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                    ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                      (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                      (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))) := by
    rw [Finset.sum_filter, ← eM.sum_comp, Fintype.sum_prod_type]
    have hsplitM : ∀ m0 mr,
        (if validModes (eM (m0, mr)) = true then
          ∑ idxs : (j : Fin 8) → CompatIdx q (eM (m0, mr) j),
            ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
              (∏ d : Fin q,
                if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (idxs j) d) (Xs d)
                else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (idxs j) d) (Xs d)
                else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (idxs j) d) (Xs d)) *
              (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => Xs d j))
        else 0) =
        if validRingMode false m0 = true then
          if validModes mr = true then
            ∑ idx0 : CompatIdx q m0, ∑ xs2 : Fin q → BlockOut,
              (∏ d : Fin q,
                if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (xs2 d)
                else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (xs2 d)
                else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))
          else 0
        else 0 := by
      intro m0 mr
      have hv_iff : validModes (eM (m0, mr)) = true ↔ validRingMode false m0 = true ∧ validModes mr = true := by
        rw [validModes_iff, validModes_iff]
        constructor
        · intro h; refine ⟨by simpa [eM] using h 0, fun j => ?_⟩
          simpa [eM, show (j.succ.val = 7) ↔ (j.val = 6) by simp] using h j.succ
        · rintro ⟨h0, hr⟩ j; cases j using Fin.cases with
          | zero => simpa [eM] using h0
          | succ j' => simpa [eM, show (j'.succ.val = 7) ↔ (j'.val = 6) by simp] using hr j'
      by_cases h0 : validRingMode false m0 = true
      · by_cases hr : validModes mr = true
        · rw [if_pos (hv_iff.mpr ⟨h0, hr⟩), if_pos h0, if_pos hr]
          let eI : (CompatIdx q m0 × ((j : Fin 7) → CompatIdx q (mr j))) ≃ ((j : Fin 8) → CompatIdx q (eM (m0, mr) j)) :=
            { toFun := fun p j => Fin.cases p.1 p.2 j
              invFun := fun f => (f 0, fun j => f j.succ)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun f => funext fun j => by cases j using Fin.cases <;> rfl }
          rw [← eI.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun idx0 _ => ?_
          let eX : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 7 → Fin 32 × Fin 32)) ≃ (Fin q → Fin 8 → Fin 32 × Fin 32) :=
            { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
              invFun := fun Xs => (fun d => Xs d 0, fun d j => Xs d j.succ)
              left_inv := fun ⟨_, _⟩ => by
                apply Prod.ext
                · funext d; simp
                · funext d j; simp
              right_inv := fun Xs => funext fun d => funext fun j => by cases j using Fin.cases <;> simp }
          have hper : ∀ idxr : (j : Fin 7) → CompatIdx q (mr j),
              (∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
                (∏ d : Fin q,
                  if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (eI (idx0, idxr) j) d) (Xs d)
                  else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (eI (idx0, idxr) j) d) (Xs d)
                  else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (eI (idx0, idxr) j) d) (Xs d)) *
                (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => Xs d j))) =
              ∑ xs2 : Fin q → BlockOut,
                (∏ d : Fin q,
                  if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (xs2 d)
                  else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (xs2 d)
                  else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j)) := by
            intro idxr
            rw [← eX.sum_comp, Fintype.sum_prod_type]
            have hstep : ∀ x0 Xr,
                (∏ d : Fin q,
                  if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)
                  else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)
                  else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)) *
                (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => eX (x0, Xr) d j)) =
                ∑ sts3 : Fin q → RState,
                  ((∏ d : Fin q,
                    if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (sts3 d, x0 d)
                    else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (sts3 d, x0 d)
                    else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (sts3 d, x0 d)) * modeCov m0 x0) *
                  ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) *
                   (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))) := by
              intro x0 Xr
              have hp : (∏ d : Fin q,
                  if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)
                  else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)
                  else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)) =
                  ∑ sts3 : Fin q → RState,
                    (∏ d : Fin q,
                      if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (sts3 d, x0 d)
                      else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (sts3 d, x0 d)
                      else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (sts3 d, x0 d)) *
                    (∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) := by
                have hfac : ∀ d : Fin q,
                    (if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)
                     else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)
                     else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun j => assignOf (eI (idx0, idxr) j) d) (eX (x0, Xr) d)) =
                    ∑ s3 : RState,
                      (if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (s3, x0 d)
                       else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (s3, x0 d)
                       else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (s3, x0 d)) *
                      ringTailMarksProb 6 s3 (fun j => assignOf (idxr j) d) (Xr d) := fun d => by
                  split_ifs <;> simp only [eX, eI, Equiv.coe_fn_mk, ringTailMarksProb, seamTailMarksProb, Fin.cons_zero, Fin.cons_succ] <;> rfl
                simp_rw [hfac]; rw [Fintype.prod_sum]
                exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
              have hc : (∏ j : Fin 8, modeCov (eM (m0, mr) j) (fun d => eX (x0, Xr) d j)) =
                  modeCov m0 x0 * ∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j) := by
                rw [Fin.prod_univ_succ]; rfl
              rw [hp, hc, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            simp_rw [hstep]
            have hsw : ∀ x0,
                (∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32, ∑ sts3 : Fin q → RState,
                  ((∏ d : Fin q,
                    if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (sts3 d, x0 d)
                    else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (sts3 d, x0 d)
                    else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (sts3 d, x0 d)) * modeCov m0 x0) *
                  ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) *
                   (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j)))) =
                ∑ sts3 : Fin q → RState,
                  ((∏ d : Fin q,
                    if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (sts3 d, x0 d)
                    else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (sts3 d, x0 d)
                    else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (sts3 d, x0 d)) * modeCov m0 x0) *
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j)) := fun x0 => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
            simp_rw [hsw]
            let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
              { toFun := fun p d => (p.2 d, p.1 d)
                invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl
          simp_rw [hper]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        · rw [if_neg (fun h => hr (hv_iff.mp h).2), if_pos h0, if_neg hr]
      · rw [if_neg (fun h => h0 (hv_iff.mp h).1), if_neg h0]
    simp_rw [hsplitM]
    have hpull0 : ∀ m0 : RingBlockMode,
        (∑ mr : Fin 7 → RingBlockMode,
          if validRingMode false m0 = true then
            if validModes mr = true then
              ∑ idx0 : CompatIdx q m0, ∑ xs2 : Fin q → BlockOut,
                (∏ d : Fin q,
                  if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (xs2 d)
                  else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (xs2 d)
                  else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                  ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                    ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                      (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                      (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))
            else 0
          else 0) =
        if validRingMode false m0 = true then
          ∑ mr ∈ Finset.univ.filter (fun mr : Fin 7 → RingBlockMode => validModes mr = true),
            ∑ idx0 : CompatIdx q m0, ∑ xs2 : Fin q → BlockOut,
              (∏ d : Fin q,
                if h0 : d.val = 0 then blockMarksProb .ON_P (assignOf idx0 d) (xs2 d)
                else if h1 : d.val = 1 then blockMarksProb .C4_1 (assignOf idx0 d) (xs2 d)
                else b2MarksProb (cs ⟨d.val - 2, by omega⟩) (assignOf idx0 d) (xs2 d)) * modeCov m0 (fun d => (xs2 d).2) *
                ∑ idxr : (j : Fin 7) → CompatIdx q (mr j),
                  ∑ Xr : Fin q → Fin 7 → Fin 32 × Fin 32,
                    (∏ d : Fin q, ringTailMarksProb 6 (xs2 d).1 (fun j => assignOf (idxr j) d) (Xr d)) *
                    (∏ j : Fin 7, modeCov (mr j) (fun d => Xr d j))
        else 0 := fun m0 => by
      by_cases h0 : validRingMode false m0 = true
      · simp only [h0, ↓reduceIte, ← Finset.sum_filter]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hpull0, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs2 _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
  rw [hpull]
  refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun idx0 _ => Finset.sum_congr rfl fun xs2 _ => ?_
  rw [sum_ringTailMarksProb_eq_ringMultiValComb 6 (fun d => (xs2 d).1)]

private theorem sum_seamL10BD_none_eq {q : ℕ} (hq2 : 2 ≤ q) :
    ∑ Ts : Fin q → FullTrace,
      (∏ d : Fin q,
        if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun _ => .none) (Ts d)
        else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun _ => .none) (Ts d)
        else seamFullMarksProb (fun _ => .none) (Ts d)) *
      (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
        ∏ j : Fin 8, blockCovExact (fun d => Ts d ⟨j.val + 2, by omega⟩)) =
    seamL10BDUnmarked q := by
  let eT : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 32 × Fin 32) × (Fin q → Fin 8 → Fin 32 × Fin 32)) ≃ (Fin q → FullTrace) :=
    { toFun := fun p d => cons2Trace (p.1 d) (p.2.1 d) (p.2.2 d)
      invFun := fun Ts => (fun d => Ts d ⟨0, by decide⟩, fun d => Ts d ⟨1, by decide⟩, fun d j => Ts d ⟨j.val + 2, by omega⟩)
      left_inv := fun ⟨_, _, _⟩ => by
        apply Prod.ext; · funext d; rfl
        apply Prod.ext; · funext d; rfl
        funext d j; simp [cons2Trace]
      right_inv := fun Ts => funext fun d => funext fun b => by
        simp only [cons2Trace]; split_ifs with h0 h1
        · congr 1; exact Fin.ext h0.symm
        · congr 1; exact Fin.ext h1.symm
        · congr 1; apply Fin.ext; dsimp only; omega }
  rw [← eT.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have h0_eq : ∀ m0 m1 Xs d, eT (m0, m1, Xs) d ⟨0, by decide⟩ = m0 d := fun _ _ _ _ => rfl
  have h1_eq : ∀ m0 m1 Xs d, eT (m0, m1, Xs) d ⟨1, by decide⟩ = m1 d := fun _ _ _ _ => rfl
  have h2_eq : ∀ m0 m1 Xs d (j : Fin 8), eT (m0, m1, Xs) d ⟨j.val + 2, by omega⟩ = Xs d j := fun _ _ _ _ _ => by simp [eT, cons2Trace]
  have hprod_eq : ∀ (m0 m1 : Fin q → Fin 32 × Fin 32) (Xs : Fin q → Fin 8 → Fin 32 × Fin 32),
      (∏ d : Fin q,
        if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun _ => .none) (eT (m0, m1, Xs) d)
        else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun _ => .none) (eT (m0, m1, Xs) d)
        else seamFullMarksProb (fun _ => .none) (eT (m0, m1, Xs) d)) =
      ∑ cs : Fin (q - 2) → Fin 12,
        if (∀ d : Fin q, m0 d = if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
           (∀ d : Fin q, m1 d = if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) then
          (∏ i : Fin (q - 2), divWeight (cs i)) *
          (∏ d : Fin q,
            if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun _ => .none) (Xs d)
            else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun _ => .none) (Xs d)
            else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun _ => .none) (Xs d))
        else 0 := by
    intro m0 m1 Xs
    let i0 : Fin q := ⟨0, by omega⟩
    let i1 : Fin q := ⟨1, by omega⟩
    have hne01 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have hpeel : ∀ f : Fin q → ℚ, (∏ d : Fin q, f d) = f i0 * f i1 * ∏ j : Fin (q - 2), f ⟨j.val + 2, by omega⟩ := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0),
        ← Finset.mul_prod_erase (Finset.univ.erase i0) f (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ i1⟩), ← mul_assoc]
      congr 1
      refine Finset.prod_bij (fun d hd => ⟨d.val - 2, by
          have h1 := (Finset.mem_erase.mp hd).1; have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
          have : d.val ≠ 1 := fun h => h1 (Fin.ext h); have : d.val ≠ 0 := fun h => h0 (Fin.ext h); omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb he => by
          have ha1 : a.val ≠ 1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
          have hb1 : b.val ≠ 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
          have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
          have hv := congrArg Fin.val he; simp only at hv; exact Fin.ext (by omega))
        (fun j _ => ⟨⟨j.val + 2, by omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only [i1] at this; omega,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only [i0] at this; omega, Finset.mem_univ _⟩⟩,
          Fin.ext (by simp)⟩)
        (fun d hd => by
          have h1 : d.val ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Fin.ext h)
          have h0 : d.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 (Fin.ext h)
          exact congrArg f (Fin.ext (by simp; omega)))
    rw [hpeel]
    simp only [i0, i1, zeroPrefixFullMarksProb, seamFullMarksProb, h0_eq, h1_eq, h2_eq, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show ∀ j : Fin (q - 2), j.val + 2 ≠ 0 by intro j; omega,
      show ∀ j : Fin (q - 2), j.val + 2 ≠ 1 by intro j; omega]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cs _ => ?_
    by_cases hcond : (∀ d : Fin q, m0 d = if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
                     (∀ d : Fin q, m1 d = if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩))
    · rw [if_pos hcond, hpeel]
      have hm00 : m0 ⟨0, by omega⟩ = b0Mask 0 := by simpa using hcond.1 ⟨0, by omega⟩
      have hm10 : m1 ⟨0, by omega⟩ = b1Mask 0 := by simpa using hcond.2 ⟨0, by omega⟩
      have hm01 : m0 ⟨1, by omega⟩ = b0Mask 0 := by simpa using hcond.1 ⟨1, by omega⟩
      have hm11 : m1 ⟨1, by omega⟩ = b1Mask 0 := by simpa using hcond.2 ⟨1, by omega⟩
      rw [if_pos ⟨hm00, hm10⟩, if_pos ⟨hm01, hm11⟩]
      have hpr : (∏ j : Fin (q - 2),
          if m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j) then
            divWeight (cs j) * seamTailMarksProb (cs j) (fun _ => .none) (Xs ⟨j.val + 2, by omega⟩)
          else 0) =
          (∏ j : Fin (q - 2), divWeight (cs j)) *
          (∏ j : Fin (q - 2), seamTailMarksProb (cs j) (fun _ => .none) (Xs ⟨j.val + 2, by omega⟩)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h0j : m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) := by
          have := hcond.1 ⟨j.val + 2, by omega⟩; simp only [show ¬ (j.val + 2 < 2) by omega, ↓reduceDIte, Nat.add_sub_cancel] at this; exact this
        have h1j : m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j) := by
          have := hcond.2 ⟨j.val + 2, by omega⟩; simp only [show ¬ (j.val + 2 < 2) by omega, ↓reduceDIte, Nat.add_sub_cancel] at this; exact this
        rw [if_pos ⟨h0j, h1j⟩]
      rw [hpr]
      simp only [i0, i1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide,
        show ∀ j : Fin (q - 2), j.val + 2 ≠ 0 by intro j; omega,
        show ∀ j : Fin (q - 2), j.val + 2 ≠ 1 by intro j; omega, Nat.add_sub_cancel]
      ring
    · rw [if_neg hcond]
      by_cases h00 : m0 ⟨0, by omega⟩ = b0Mask 0 ∧ m1 ⟨0, by omega⟩ = b1Mask 0
      · by_cases h01 : m0 ⟨1, by omega⟩ = b0Mask 0 ∧ m1 ⟨1, by omega⟩ = b1Mask 0
        · have hex : ∃ j : Fin (q - 2), ¬ (m0 ⟨j.val + 2, by omega⟩ = b0Mask (cs j) ∧ m1 ⟨j.val + 2, by omega⟩ = b1Mask (cs j)) := by
            by_contra hall; push Not at hall; apply hcond; constructor <;> intro d
            · by_cases hd0 : d.val = 0
              · simp [show d = ⟨0, by omega⟩ from Fin.ext hd0, h00.1]
              · by_cases hd1 : d.val = 1
                · simp [show d = ⟨1, by omega⟩ from Fin.ext hd1, h01.1]
                · have hj := (hall ⟨d.val - 2, by omega⟩).1
                  simp only [show ¬ d.val < 2 by omega, ↓reduceDIte]
                  simpa only [show (⟨d.val - 2 + 2, by omega⟩ : Fin q) = d from Fin.ext (by simp; omega)] using hj
            · by_cases hd0 : d.val = 0
              · simp [show d = ⟨0, by omega⟩ from Fin.ext hd0, h00.2]
              · by_cases hd1 : d.val = 1
                · simp [show d = ⟨1, by omega⟩ from Fin.ext hd1, h01.2]
                · have hj := (hall ⟨d.val - 2, by omega⟩).2
                  simp only [show ¬ d.val < 2 by omega, ↓reduceDIte]
                  simpa only [show (⟨d.val - 2 + 2, by omega⟩ : Fin q) = d from Fin.ext (by simp; omega)] using hj
          obtain ⟨j0, hj0⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0), mul_zero]
        · rw [if_neg h01, mul_zero, zero_mul]
      · rw [if_neg h00, zero_mul, zero_mul]
  simp_rw [hprod_eq, h0_eq, h1_eq, h2_eq, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 8 → Fin 32 × Fin 32)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 32 × Fin 32))) (t := (Finset.univ : Finset (Fin (q - 2) → Fin 12)))]
  unfold seamL10BDUnmarked; rw [dif_pos hq2]
  refine Finset.sum_congr rfl fun cs _ => ?_
  rw [Finset.sum_eq_single (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩))]
  · rw [Finset.sum_eq_single (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩))]
    · have hbody :
          (∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
            (if (∀ d : Fin q, (if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) =
                  if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) ∧
                (∀ d : Fin q, (if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) =
                  if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) then
              (∏ i : Fin (q - 2), divWeight (cs i)) *
              (∏ d : Fin q,
                if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun _ => .none) (Xs d)
                else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun _ => .none) (Xs d)
                else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun _ => .none) (Xs d))
            else 0) *
            (blockCovExact (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
             blockCovExactBit4 (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) *
             ∏ j : Fin 8, blockCovExact (fun d => Xs d j))) =
          (∏ i : Fin (q - 2), divWeight (cs i)) *
            (blockCovExact (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
             blockCovExactBit4 (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) *
             ∑ Xs : Fin q → Fin 8 → Fin 32 × Fin 32,
               (∏ d : Fin q,
                 if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun _ => .none) (Xs d)
                 else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun _ => .none) (Xs d)
                 else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun _ => .none) (Xs d)) *
               ∏ j : Fin 8, blockCovExact (fun d => Xs d j)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Xs _ => by rw [if_pos ⟨fun _ => rfl, fun _ => rfl⟩]; ring
      rw [hbody]
      refine congrArg (fun x => (∏ i : Fin (q - 2), divWeight (cs i)) *
        (blockCovExact (fun d : Fin q => if h : d.val < 2 then b0Mask 0 else b0Mask (cs ⟨d.val - 2, by omega⟩)) *
         blockCovExactBit4 (fun d : Fin q => if h : d.val < 2 then b1Mask 0 else b1Mask (cs ⟨d.val - 2, by omega⟩)) * x)) ?_
      let e8 : ((Fin q → Fin 32 × Fin 32) × (Fin q → Fin 7 → Fin 32 × Fin 32)) ≃ (Fin q → Fin 8 → Fin 32 × Fin 32) :=
        { toFun := fun p d => Fin.cons (p.1 d) (p.2 d)
          invFun := fun Xs => (fun d => Xs d 0, fun d j => Xs d j.succ)
          left_inv := fun ⟨_, _⟩ => by
            apply Prod.ext
            · funext d; simp
            · funext d j; simp
          right_inv := fun Xs => funext fun d => funext fun j => by cases j using Fin.cases <;> simp }
      rw [← e8.sum_comp, Fintype.sum_prod_type]
      have hsplit : ∀ m2 Mr,
          (∏ d : Fin q,
            if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun _ => .none) (e8 (m2, Mr) d)
            else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun _ => .none) (e8 (m2, Mr) d)
            else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun _ => .none) (e8 (m2, Mr) d)) *
          (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
          ∑ sts3 : Fin q → RState,
            ((∏ d : Fin q,
              if h0 : d.val = 0 then blockMarksProb .ON_P .none (sts3 d, m2 d)
              else if h1 : d.val = 1 then blockMarksProb .C4_1 .none (sts3 d, m2 d)
              else b2MarksProb (cs ⟨d.val - 2, by omega⟩) .none (sts3 d, m2 d)) * blockCovExact m2) *
            ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun _ => .none) (Mr d)) *
             (∏ j : Fin 7, blockCovExact (fun d => Mr d j))) := by
        intro m2 Mr
        have hp : (∏ d : Fin q,
            if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun _ => .none) (e8 (m2, Mr) d)
            else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun _ => .none) (e8 (m2, Mr) d)
            else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun _ => .none) (e8 (m2, Mr) d)) =
            ∑ sts3 : Fin q → RState,
              (∏ d : Fin q,
                if h0 : d.val = 0 then blockMarksProb .ON_P .none (sts3 d, m2 d)
                else if h1 : d.val = 1 then blockMarksProb .C4_1 .none (sts3 d, m2 d)
                else b2MarksProb (cs ⟨d.val - 2, by omega⟩) .none (sts3 d, m2 d)) *
              (∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun _ => .none) (Mr d)) := by
          have hfac : ∀ d : Fin q,
              (if h0 : d.val = 0 then ringTailMarksProb 7 .ON_P (fun _ => .none) (e8 (m2, Mr) d)
               else if h1 : d.val = 1 then ringTailMarksProb 7 .C4_1 (fun _ => .none) (e8 (m2, Mr) d)
               else seamTailMarksProb (cs ⟨d.val - 2, by omega⟩) (fun _ => .none) (e8 (m2, Mr) d)) =
              ∑ s3 : RState,
                (if h0 : d.val = 0 then blockMarksProb .ON_P .none (s3, m2 d)
                 else if h1 : d.val = 1 then blockMarksProb .C4_1 .none (s3, m2 d)
                 else b2MarksProb (cs ⟨d.val - 2, by omega⟩) .none (s3, m2 d)) *
                ringTailMarksProb 6 s3 (fun _ => .none) (Mr d) := fun d => by
            split_ifs <;> simp only [e8, Equiv.coe_fn_mk, ringTailMarksProb, seamTailMarksProb, Fin.cons_zero, Fin.cons_succ]
          simp_rw [hfac]; rw [Fintype.prod_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
        have hc : (∏ j : Fin 8, blockCovExact (fun d => e8 (m2, Mr) d j)) =
            blockCovExact m2 * ∏ j : Fin 7, blockCovExact (fun d => Mr d j) := by
          rw [Fin.prod_univ_succ]; rfl
        rw [hp, hc, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit]
      have hsw : ∀ m2, (∑ Mr : Fin q → Fin 7 → Fin 32 × Fin 32, ∑ sts3 : Fin q → RState,
          ((∏ d : Fin q,
            if h0 : d.val = 0 then blockMarksProb .ON_P .none (sts3 d, m2 d)
            else if h1 : d.val = 1 then blockMarksProb .C4_1 .none (sts3 d, m2 d)
            else b2MarksProb (cs ⟨d.val - 2, by omega⟩) .none (sts3 d, m2 d)) * blockCovExact m2) *
          ((∏ d : Fin q, ringTailMarksProb 6 (sts3 d) (fun _ => .none) (Mr d)) *
           (∏ j : Fin 7, blockCovExact (fun d => Mr d j)))) =
          ∑ sts3 : Fin q → RState,
            (∏ d : Fin q,
              if h0 : d.val = 0 then blockMarksProb .ON_P .none (sts3 d, m2 d)
              else if h1 : d.val = 1 then blockMarksProb .C4_1 .none (sts3 d, m2 d)
              else b2MarksProb (cs ⟨d.val - 2, by omega⟩) .none (sts3 d, m2 d)) *
            (blockCovExact m2 * ringMultiValUnmarked 6 sts3) := fun m2 => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun sts3 _ => ?_
        rw [← Finset.mul_sum, sum_ringTailMarksProb_none_eq_unmarked 6 sts3, mul_assoc]
      simp_rw [hsw]
      let e2 : (Fin q → Fin 32 × Fin 32) × (Fin q → RState) ≃ (Fin q → BlockOut) :=
        { toFun := fun p d => (p.2 d, p.1 d)
          invFun := fun xs => (fun d => (xs d).2, fun d => (xs d).1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv e2 _ _ fun ⟨_, _⟩ => rfl
    · intro m1 _ hne; refine Finset.sum_eq_zero fun Xs _ => by rw [if_neg (fun h => hne (funext h.2)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m0 _ hne; refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun Xs _ => by rw [if_neg (fun h => hne (funext h.1)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
/-- **Exact 10-Block Simultaneous `l = 10 bothDirect` + Ring `bothDirect` Bound (`avgPaths_l10_bd_and_ringBD_le`)**. -/
theorem avgPaths_l10_bd_and_ringBD_le {q : ℕ} (p : Pos) (pid : PathID) :
    avgPaths q (fun ps =>
      if bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9) ∧
         (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)) ∧
         hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps
      then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
    ringCombL10AndBDExact q := by
  let r := pathOf p pid
  by_cases hq2 : 2 ≤ q
  · let validS : Finset (Fin 8 → RingBlockMode) :=
      Finset.univ.filter (fun ms : Fin 8 → RingBlockMode => validModes ms = true)
    let allNone : Fin 8 → RingBlockMode := fun _ => .none
    have hallNone_mem : allNone ∈ validS :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (validModes_iff _).mpr fun _ => by simp [allNone, validRingMode]⟩
    -- Determine the two layer-10 `bothDirect` target indices `w1` (`±1`) and `w3` (`±3`)
    let w1 : ℕ := if r.branch 9 then jump 10 (r.sibling 9) else prev 10 (r.sibling 9)
    let w3 : ℕ := if r.branch 9 then prev 10 (r.sibling 9) else jump 10 (r.sibling 9)
    have hw1_del : ∀ a : PathID, (pathOf p a).index 10 = w1 →
        delta (pathOf p a) r 10 = markTarget r 10 false % (RING_M : ℤ) := by
      intro a ha
      have hiff := bothDirect_delta_iff (pathOf p a) r (l := 9) le_rfl
      cases hbr : r.branch 9
      · simp only [w1, hbr, Bool.false_eq_true, ↓reduceIte] at ha
        simpa [markTarget, hbr] using (hiff.1 hbr).1.mp ha
      · simp only [w1, hbr, ↓reduceIte] at ha
        simpa [markTarget, hbr] using (hiff.2 hbr).2.mp ha
    have hw3_del : ∀ a : PathID, (pathOf p a).index 10 = w3 →
        delta (pathOf p a) r 10 = markTarget r 10 true % (RING_M : ℤ) := by
      intro a ha
      have hiff := bothDirect_delta_iff (pathOf p a) r (l := 9) le_rfl
      cases hbr : r.branch 9
      · simp only [w3, hbr, Bool.false_eq_true, ↓reduceIte] at ha
        simpa [markTarget, hbr] using (hiff.1 hbr).2.mp ha
      · simp only [w3, hbr, ↓reduceIte] at ha
        simpa [markTarget, hbr] using (hiff.2 hbr).1.mp ha
    let pairs : Finset (Fin q × Fin q) := Finset.univ.filter fun pr => pr.1 ≠ pr.2
    have hpt : ∀ ps : Fin q → PathID,
        (if bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
            (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
            hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
        ∑ pr ∈ pairs,
          ∑ ms ∈ validS.erase allNone,
            ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
              if (pathOf p (ps pr.1)).index 10 = w1 ∧ (pathOf p (ps pr.2)).index 10 = w3 ∧
                 (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
              then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                   blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                   ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
              else 0 := by
      intro ps
      have hrhs_nn : ∀ pr : Fin q × Fin q, ∀ ms : Fin 8 → RingBlockMode, ∀ idxs : (j : Fin 8) → CompatIdx q (ms j),
          0 ≤ (if (pathOf p (ps pr.1)).index 10 = w1 ∧ (pathOf p (ps pr.2)).index 10 = w3 ∧
                  (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
               then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                    blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                    ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
               else 0) := fun _ ms _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (blockCovExact_nonneg _) (blockCovExactBit4_nonneg _))
            (Finset.prod_nonneg fun j _ => modeCov_nonneg (ms j) _)
        · exact le_rfl
      by_cases hcond : bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
          (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
          hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps
      · rw [if_pos hcond]
        -- Extract distinct pair `pr0 = (d1, d3)` witnessing `bothDirect 10`
        obtain ⟨⟨_, ⟨dA, rfl⟩, hA⟩, ⟨_, ⟨dB, rfl⟩, hB⟩⟩ := hcond.1
        have hpair : ∃ pr0 ∈ pairs, (pathOf p (ps pr0.1)).index 10 = w1 ∧ (pathOf p (ps pr0.2)).index 10 = w3 := by
          have hv10 : r.sibling 9 < RING_M := by
            have h1 := r.sibling_lt 9
            have h2 : width (9 + 1) = 2048 := by decide
            have h3 : 2048 < RING_M := by decide
            omega
          have hneAB : dA ≠ dB := fun he => by subst he; exact combRing.external_parents_ne 10 hv10 (hA.symm.trans hB)
          cases hbr : r.branch 9
          · exact ⟨(dA, dB), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneAB⟩, by simp [w1, hbr, hA], by simp [w3, hbr, hB]⟩
          · exact ⟨(dB, dA), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneAB.symm⟩, by simp [w1, hbr, hB], by simp [w3, hbr, hA]⟩
        obtain ⟨pr0, hpr0_mem, hw1_0, hw3_0⟩ := hpair
        -- On `b = 0`: `blockPayoffDirect`, on `b = 1`: `blockPayoffDirectWithBit1_4`, on `b = 2..9`: `blockPayoffBDOnly`
        have hb0_eq : blockPayoff p pid ps ⟨0, by decide⟩ = blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) := by
          rw [← blockPayoffDirect_eq_blockCovExact]
          refine blockPayoff_eq_direct_of_no_combMask p pid ps ⟨0, by decide⟩ fun u => ?_
          unfold combMaskAt; rw [decide_eq_false_iff_not]; rintro ⟨_, hex⟩
          exact hcond.2.1 ⟨u.val, by have := u.isLt; omega⟩ (by simpa using hex)
        have hb1_eq : blockPayoff p pid ps ⟨1, by decide⟩ = blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) := by
          have hmc : mcOf p pid ps ⟨1, by decide⟩ = mcDirectWithBit1_4 p pid ps ⟨1, by decide⟩ := by
            funext u; rw [mcOf_eq_mcDirect_or_combMaskAt]
            unfold mcDirectWithBit1_4 combMaskAt; apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (hd | ⟨_, hex⟩)
              · exact Or.inl hd
              · by_cases hu4 : u.val = 4
                · exact Or.inr ⟨by simp, hu4⟩
                · exact (hcond.2.1 ⟨5 + u.val, by have := u.isLt; omega⟩ (by simpa only [show 5 + u.val + 1 = 5 * 1 + u.val + 1 by omega] using hex)).elim
            · rintro (hd | ⟨_, hu4⟩)
              · exact Or.inl hd
              · by_cases hon : onPath (pathSet p ps) 10 (r.sibling 9)
                · exact Or.inl (by unfold mcDirect; rw [hu4]; exact decide_eq_true ⟨by decide, hon⟩)
                · right; rw [hu4]
                  exact ⟨by decide, ⟨bothDirect_imp_known (by decide) (by decide) (r.sibling_lt 9) hcond.1, hon⟩⟩
          have heq := blockPayoffDirectWithBit1_4_eq p pid ps ⟨1, by decide⟩
          simp only [↓reduceIte] at heq
          rw [← heq]; unfold blockPayoff blockPayoffDirectWithBit1_4; rw [hmc]
        have hbring_eq : ∀ j : Fin 8, blockPayoff p pid ps ⟨j.val + 2, by omega⟩ = blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩ := fun j => by
          have hmc : mcOf p pid ps ⟨j.val + 2, by omega⟩ = mcBDOnly p pid ps ⟨j.val + 2, by omega⟩ := by
            funext u
            rw [mcOf_eq_mcDirect_or_combMaskAt]; unfold mcBDOnly bdBit combMaskAt
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (hd | ⟨hlt49, hex⟩)
              · exact Or.inl hd
              · by_cases hlt48 : 5 * (j.val + 2) + u.val < 48
                · right; refine ⟨by omega, hlt48, ?_⟩
                  by_contra hnbd
                  exact hcond.2.2.2 ⟨⟨5 * (j.val + 2) + u.val - 10, by omega⟩,
                    by simpa only [show 11 + (5 * (j.val + 2) + u.val - 10) = 5 * (j.val + 2) + u.val + 1 by omega,
                      show 10 + (5 * (j.val + 2) + u.val - 10) = 5 * (j.val + 2) + u.val by omega] using hex,
                    by simpa only [show 11 + (5 * (j.val + 2) + u.val - 10) = 5 * (j.val + 2) + u.val + 1 by omega,
                      show 10 + (5 * (j.val + 2) + u.val - 10) = 5 * (j.val + 2) + u.val by omega] using hnbd⟩
                · have h48 : 5 * (j.val + 2) + u.val = 48 := by omega
                  rw [h48] at hex; exact (not_extra_49 (pathSet p ps) (r.sibling 48) hex).elim
            · rintro (hd | ⟨_, hlt48, hbd⟩)
              · exact Or.inl hd
              · by_cases hon : onPath (pathSet p ps) (5 * (j.val + 2) + u.val + 1) (r.sibling (5 * (j.val + 2) + u.val))
                · exact Or.inl (by unfold mcDirect; dsimp only; exact decide_eq_true ⟨by omega, hon⟩)
                · exact Or.inr ⟨by omega, ⟨bothDirect_imp_known (by omega) (by omega) (r.sibling_lt _) hbd, hon⟩⟩
          unfold blockPayoff blockPayoffBDOnly; rw [hmc]
        -- Extract a witness ring block `j0` with `∃ u, bdBit (j0 + 2) u = true`
        have hex_bd : ∃ j0 : Fin 8, ∃ u0 : Fin 5, bdBit p pid ps ⟨j0.val + 2, by omega⟩ u0 = true := by
          obtain ⟨t, ht⟩ := hcond.2.2.1
          have hbd_t : bothDirect (pathSet p ps) (11 + t.val) (r.sibling (10 + t.val)) := by
            by_contra hnbd; exact hcond.2.2.2 ⟨t, ht, hnbd⟩
          refine ⟨⟨t.val / 5, by have := t.isLt; omega⟩, ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
          unfold bdBit; dsimp only; exact decide_eq_true ⟨by omega, by have := t.isLt; omega,
            by simpa only [show 5 * (t.val / 5 + 2) + t.val % 5 = 10 + t.val by omega,
              show 10 + t.val + 1 = 11 + t.val by omega] using hbd_t⟩
        obtain ⟨j0, hj0⟩ := hex_bd
        -- Expand `∏_{j : Fin 8} blockPayoffBDOnly (j + 2) ≤ (∏ ∑ m, blockTerm) - (∏ blockTerm .none)`!
        let blockTerm (j : Fin 8) (m : RingBlockMode) : ℚ :=
          if validRingMode (decide (j.val = 7)) m = true then
            ∑ idx : CompatIdx q m,
              if (∀ d : Fin q,
                match assignOf idx d with
                | .none => True
                | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
                | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ))
              then modeCov m (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩) else 0
          else 0
        have hbt_nn : ∀ j m, 0 ≤ blockTerm j m := fun j m => by
          dsimp only [blockTerm]; split_ifs
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact modeCov_nonneg m _; exact le_rfl]
          · exact le_rfl
        have hbt_none : ∀ j : Fin 8, blockTerm j .none = blockPayoffDirect p pid ps ⟨j.val + 2, by omega⟩ := fun j => by
          dsimp only [blockTerm]; rw [if_pos (by simp [validRingMode])]
          have hU : Unique (CompatIdx q .none) := inferInstanceAs (Unique Unit)
          rw [@Fintype.sum_unique _ _ _ _ hU]
          have htr : ∀ d : Fin q, match assignOf (default : CompatIdx q .none) d with
              | .none => True
              | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
              | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ) :=
            fun _ => trivial
          rw [if_pos htr]; exact (blockPayoffDirect_eq_blockCovExact p pid ps _).symm
        have hbt_j0 : blockPayoffBDOnly p pid ps ⟨j0.val + 2, by omega⟩ ≤ ∑ m ∈ Finset.univ.erase RingBlockMode.none, blockTerm j0 m := by
          refine (blockPayoffBDOnly_le_modes_of_exists p pid ps j0 hj0).trans (le_of_eq ?_)
          have hset : (Finset.univ.filter (fun m => validRingMode (decide (j0.val = 7)) m = true)).erase RingBlockMode.none =
              (Finset.univ.erase RingBlockMode.none).filter (fun m => validRingMode (decide (j0.val = 7)) m = true) := by
            ext m; simp [and_comm]
          rw [hset, Finset.sum_filter]
        have hbt_all : ∀ j : Fin 8, blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩ ≤ ∑ m : RingBlockMode, blockTerm j m := fun j => by
          rw [← Finset.add_sum_erase Finset.univ (blockTerm j) (Finset.mem_univ RingBlockMode.none), hbt_none j]
          have hsub := blockPayoffBDOnly_sub_le_modes p pid ps j
          have heq : (∑ m ∈ (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase .none,
              ∑ idx : CompatIdx q m,
                if (∀ d : Fin q, match assignOf idx d with
                  | .none => True
                  | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
                  | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ))
                then modeCov m (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩) else 0) =
              ∑ m ∈ Finset.univ.erase RingBlockMode.none, blockTerm j m := by
            have hset : (Finset.univ.filter (fun m => validRingMode (decide (j.val = 7)) m = true)).erase RingBlockMode.none =
                (Finset.univ.erase RingBlockMode.none).filter (fun m => validRingMode (decide (j.val = 7)) m = true) := by
              ext m; simp [and_comm]
            rw [hset, Finset.sum_filter]
          linarith
        have hprod_ring : (∏ j : Fin 8, blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩) ≤
            (∏ j : Fin 8, ∑ m : RingBlockMode, blockTerm j m) - (∏ j : Fin 8, blockTerm j .none) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 8 => blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩) (Finset.mem_univ j0)]
          have h1 : blockPayoffBDOnly p pid ps ⟨j0.val + 2, by omega⟩ *
              ∏ j ∈ Finset.univ.erase j0, blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩ ≤
              (∑ m ∈ Finset.univ.erase RingBlockMode.none, blockTerm j0 m) *
              ∏ j ∈ Finset.univ.erase j0, ∑ m : RingBlockMode, blockTerm j m :=
            mul_le_mul hbt_j0
              (Finset.prod_le_prod (fun j _ => blockPayoffBDOnly_nonneg p pid ps _) fun j _ => hbt_all j)
              (Finset.prod_nonneg fun j _ => blockPayoffBDOnly_nonneg p pid ps _)
              (Finset.sum_nonneg fun m _ => hbt_nn j0 m)
          have h2 : (∑ m ∈ Finset.univ.erase RingBlockMode.none, blockTerm j0 m) *
              (∏ j ∈ Finset.univ.erase j0, ∑ m : RingBlockMode, blockTerm j m) =
              (∏ j : Fin 8, ∑ m : RingBlockMode, blockTerm j m) -
              blockTerm j0 .none * ∏ j ∈ Finset.univ.erase j0, ∑ m : RingBlockMode, blockTerm j m := by
            have hsum_j0 := Finset.add_sum_erase Finset.univ (blockTerm j0) (Finset.mem_univ RingBlockMode.none)
            rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 8 => ∑ m : RingBlockMode, blockTerm j m) (Finset.mem_univ j0)]
            rw [← hsum_j0]; ring
          have h3 : ∏ j : Fin 8, blockTerm j .none ≤
              blockTerm j0 .none * ∏ j ∈ Finset.univ.erase j0, ∑ m : RingBlockMode, blockTerm j m := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 8 => blockTerm j .none) (Finset.mem_univ j0)]
            exact mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod (fun j _ => hbt_nn j .none) fun j _ =>
                Finset.single_le_sum (fun m _ => hbt_nn j m) (Finset.mem_univ RingBlockMode.none))
              (hbt_nn j0 .none)
          linarith
        have hprod_expand :
            (∏ j : Fin 8, ∑ m : RingBlockMode, blockTerm j m) - (∏ j : Fin 8, blockTerm j .none) =
            ∑ ms ∈ validS.erase allNone,
              ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
                if (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
                then ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
                else 0 := by
          rw [Fintype.prod_sum]
          have hsub_all : (∑ ms : Fin 8 → RingBlockMode, ∏ j : Fin 8, blockTerm j (ms j)) -
              (∏ j : Fin 8, blockTerm j (allNone j)) =
              ∑ ms ∈ Finset.univ.erase allNone, ∏ j : Fin 8, blockTerm j (ms j) := by
            have hadd := Finset.add_sum_erase Finset.univ (fun ms : Fin 8 → RingBlockMode => ∏ j : Fin 8, blockTerm j (ms j))
              (Finset.mem_univ allNone)
            linarith
          rw [show (∏ j : Fin 8, blockTerm j .none) = ∏ j : Fin 8, blockTerm j (allNone j) from rfl, hsub_all]
          have hfilter_eq : (∑ ms ∈ Finset.univ.erase allNone, ∏ j : Fin 8, blockTerm j (ms j)) =
              ∑ ms ∈ validS.erase allNone, ∏ j : Fin 8, blockTerm j (ms j) := by
            rw [Finset.sum_subset (Finset.erase_subset_erase _ (Finset.filter_subset _ _))]
            intro ms hms hnot
            have hnotv : ¬ validModes ms = true := fun hv =>
              hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hms).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
            rw [validModes_iff] at hnotv; push Not at hnotv
            obtain ⟨j1, hj1⟩ := hnotv
            exact Finset.prod_eq_zero (Finset.mem_univ j1) (by dsimp only [blockTerm]; rw [if_neg hj1])
          rw [hfilter_eq]
          refine Finset.sum_congr rfl fun ms hms => ?_
          have hvalid := (validModes_iff ms).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hms).2).2
          have hbt_pos : ∀ j : Fin 8, blockTerm j (ms j) =
              ∑ idx : CompatIdx q (ms j),
                if (∀ d : Fin q, match assignOf idx d with
                  | .none => True
                  | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
                  | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ))
                then modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩) else 0 := fun j => by
            dsimp only [blockTerm]; rw [if_pos (hvalid j)]
          simp_rw [hbt_pos]; rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun idxs _ => ?_
          have hvm : ∀ d : Fin q, ∀ j : Fin 8, validBlockMark (decide (j.val = 7)) (assignOf (idxs j) d) :=
            fun d j => validBlockMark_assignOf (hvalid j) (idxs j) d
          have hiff_all :
              (∀ j : Fin 8, ∀ d : Fin q, match assignOf (idxs j) d with
                | .none => True
                | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
                | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ)) ↔
              (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d)) := by
            simp_rw [matchesMarks_mkOfBlockMarks_iff p r _ (hvm _)]; exact forall_comm
          by_cases hall : ∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d)
          · rw [if_pos hall]; exact Finset.prod_congr rfl fun j _ => if_pos (hiff_all.mpr hall j)
          · rw [if_neg hall]
            have hex : ∃ j : Fin 8, ¬ (∀ d : Fin q, match assignOf (idxs j) d with
                | .none => True
                | .hit1 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) false % (RING_M : ℤ)
                | .hit3 u => delta (pathOf p (ps d)) r (5 * (j.val + 2) + u.val + 1) = markTarget r (5 * (j.val + 2) + u.val + 1) true % (RING_M : ℤ)) := by
              by_contra ha; push Not at ha; exact hall (hiff_all.mp ha)
            obtain ⟨j1, hj1⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ j1) (if_neg hj1)
        have hsplit10 : (∏ b : Fin 10, blockPayoff p pid ps b) =
            blockPayoff p pid ps ⟨0, by decide⟩ * blockPayoff p pid ps ⟨1, by decide⟩ *
              ∏ j : Fin 8, blockPayoffBDOnly p pid ps ⟨j.val + 2, by omega⟩ := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
          congr 1; exact Finset.prod_congr rfl fun j _ => hbring_eq j
        have hpr0_le :
            (∏ b : Fin 10, blockPayoff p pid ps b) ≤
            ∑ ms ∈ validS.erase allNone, ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
              if (pathOf p (ps pr0.1)).index 10 = w1 ∧ (pathOf p (ps pr0.2)).index 10 = w3 ∧
                 (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
              then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                   blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                   ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
              else 0 := by
          rw [hsplit10, hb0_eq, hb1_eq]
          refine (mul_le_mul_of_nonneg_left (hprod_ring.trans_eq hprod_expand)
            (mul_nonneg (blockCovExact_nonneg _) (blockCovExactBit4_nonneg _))).trans_eq ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ms _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idxs _ => ?_
          simp only [hw1_0, hw3_0, true_and]; split_ifs <;> ring
        exact hpr0_le.trans (Finset.single_le_sum
          (fun pr _ => Finset.sum_nonneg fun ms _ => Finset.sum_nonneg fun idxs _ => hrhs_nn pr ms idxs) hpr0_mem)
      · rw [if_neg hcond]
        exact Finset.sum_nonneg fun pr _ => Finset.sum_nonneg fun ms _ => Finset.sum_nonneg fun idxs _ => hrhs_nn pr ms idxs
    -- For each `pr ∈ pairs`, permute `pr.1 ↦ 0`, `pr.2 ↦ 1` and dominate by `zeroPrefixFullMarksProb` + `seamFullMarksProb`!
    have hper_pair : ∀ pr ∈ pairs,
        (∑ ms ∈ validS.erase allNone, ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
          avgPaths q (fun ps =>
            if (pathOf p (ps pr.1)).index 10 = w1 ∧ (pathOf p (ps pr.2)).index 10 = w3 ∧
               (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
            then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                 blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                 ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
            else 0)) ≤
        (1 / 2048 : ℚ) ^ 2 * (seamL10BDCombTotal q - seamL10BDUnmarked q) := by
      intro pr hpr
      have hne_pr : pr.1 ≠ pr.2 := (Finset.mem_filter.mp hpr).2
      let i0 : Fin q := ⟨0, by omega⟩
      let i1 : Fin q := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      -- Construct permutation `σ : Equiv.Perm (Fin q)` with `σ i0 = pr.1` and `σ i1 = pr.2`
      let τ1 : Equiv.Perm (Fin q) := Equiv.swap i0 pr.1
      let τ2 : Equiv.Perm (Fin q) := Equiv.swap (τ1 i1) pr.2
      let σ : Equiv.Perm (Fin q) := τ1.trans τ2
      have hσ0 : σ i0 = pr.1 := by
        dsimp only [σ, τ2, τ1]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
        have h1 : pr.1 ≠ Equiv.swap i0 pr.1 i1 := fun he =>
          hne01 ((Equiv.swap i0 pr.1).injective (by rw [Equiv.swap_apply_left]; exact he))
        exact Equiv.swap_apply_of_ne_of_ne h1 hne_pr
      have hσ1 : σ i1 = pr.2 := by
        dsimp only [σ, τ2, τ1]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
      -- First, permute `ps ↦ ps ∘ σ.symm` and `idxs ↦ fun j => permCompat σ.symm (idxs j)` to reduce `pr` to `(i0, i1)`!
      have hreidx_pr : ∀ (ms : Fin 8 → RingBlockMode),
          (∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
            avgPaths q (fun ps =>
              if (pathOf p (ps pr.1)).index 10 = w1 ∧ (pathOf p (ps pr.2)).index 10 = w3 ∧
                 (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
              then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                   blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                   ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
              else 0)) =
          ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
            avgPaths q (fun ps =>
              if (pathOf p (ps i0)).index 10 = w1 ∧ (pathOf p (ps i1)).index 10 = w3 ∧
                 (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
              then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                   blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                   ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
              else 0) := by
        intro ms
        let eIdx : ((j : Fin 8) → CompatIdx q (ms j)) ≃ ((j : Fin 8) → CompatIdx q (ms j)) :=
          Equiv.piCongrRight fun j => permCompatEquiv σ (ms j)
        rw [← eIdx.symm.sum_comp]
        refine Finset.sum_congr rfl fun idxs _ => ?_
        let ePs : (Fin q → PathID) ≃ (Fin q → PathID) := Equiv.arrowCongr σ (Equiv.refl PathID)
        unfold avgPaths; congr 1
        rw [← ePs.sum_comp]
        refine Finset.sum_congr rfl fun ps _ => ?_
        have hps_eq : ∀ d, ePs ps d = ps (σ.symm d) := fun d => by simp [ePs, Equiv.arrowCongr]
        have h1 : (pathOf p (ePs ps pr.1)).index 10 = (pathOf p (ps i0)).index 10 := by
          rw [hps_eq, ← hσ0, Equiv.symm_apply_apply]
        have h2 : (pathOf p (ePs ps pr.2)).index 10 = (pathOf p (ps i1)).index 10 := by
          rw [hps_eq, ← hσ1, Equiv.symm_apply_apply]
        have h3 : (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (eIdx.symm idxs j) d)) (ePs ps d)) ↔
            (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d)) := by
          constructor
          · intro h d
            have hd := h (σ d)
            have he1 : (fun j : Fin 8 => assignOf (eIdx.symm idxs j) (σ d)) = (fun j => assignOf (idxs j) d) := by
              funext j; simp [eIdx, permCompatEquiv, assignOf_permCompat]
            have he2 : ePs ps (σ d) = ps d := by rw [hps_eq, Equiv.symm_apply_apply]
            rwa [he1, he2] at hd
          · intro h d
            have hd := h (σ.symm d)
            have he1 : (fun j : Fin 8 => assignOf (eIdx.symm idxs j) d) = (fun j => assignOf (idxs j) (σ.symm d)) := by
              funext j; simp [eIdx, permCompatEquiv, assignOf_permCompat]
            have he2 : ePs ps d = ps (σ.symm d) := hps_eq d
            rwa [he1, he2]
        have h4 : blockCovExact (fun d => singleBlockMask p pid (ePs ps d) ⟨0, by decide⟩) =
            blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) := by
          simp_rw [hps_eq]; exact blockCovExact_perm σ.symm (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩)
        have h5 : blockCovExactBit4 (fun d => singleBlockMask p pid (ePs ps d) ⟨1, by decide⟩) =
            blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) := by
          simp_rw [hps_eq]; exact blockCovExactBit4_perm σ.symm (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩)
        have h6 : (∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ePs ps d) ⟨j.val + 2, by omega⟩)) =
            ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩) :=
          Finset.prod_congr rfl fun j _ => by
            simp_rw [hps_eq]; exact modeCov_perm (ms j) σ.symm (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
        dsimp only; rw [h1, h2, h4, h5, h6]; by_cases ha : (pathOf p (ps i0)).index 10 = w1 ∧ (pathOf p (ps i1)).index 10 = w3 ∧
            (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
        · rw [if_pos ⟨ha.1, ha.2.1, h3.mpr ha.2.2⟩, if_pos ha]
        · rw [if_neg (fun h => ha ⟨h.1, h.2.1, h3.mp h.2.2⟩), if_neg ha]
      simp_rw [hreidx_pr]
      -- Dominate each `(ms, idxs)` term via `hybrid_hetero_dom_pub`!
      have hterm_dom : ∀ (ms : Fin 8 → RingBlockMode) (idxs : (j : Fin 8) → CompatIdx q (ms j)),
          avgPaths q (fun ps =>
            if (pathOf p (ps i0)).index 10 = w1 ∧ (pathOf p (ps i1)).index 10 = w3 ∧
               (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
            then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                 blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                 ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
            else 0) ≤
          (1 / 2048 : ℚ) ^ 2 * ∑ Ts : Fin q → FullTrace,
            (∏ d : Fin q,
              if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
              else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
              else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
            (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
              ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)) := by
        intro ms idxs
        let Ψ : (Fin q → FullTrace) → ℚ := fun Ts =>
          blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
            ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)
        have hΨ_nn : ∀ Ts, 0 ≤ Ψ Ts := fun Ts =>
          mul_nonneg (mul_nonneg (blockCovExact_nonneg _) (blockCovExactBit4_nonneg _))
            (Finset.prod_nonneg fun j _ => modeCov_nonneg (ms j) _)
        have hΨ_mono : ∀ Ts1 Ts2, (∀ d, fullTraceLe (Ts1 d) (Ts2 d)) → Ψ Ts1 ≤ Ψ Ts2 := fun Ts1 Ts2 hT =>
          mul_le_mul (mul_le_mul (blockCovExact_mono fun d => hT d _) (blockCovExactBit4_mono fun d => hT d _)
              (blockCovExactBit4_nonneg _) (blockCovExact_nonneg _))
            (Finset.prod_le_prod (fun j _ => modeCov_nonneg (ms j) _) fun j _ => modeCov_mono (ms j) fun d => hT d _)
            (Finset.prod_nonneg fun j _ => modeCov_nonneg (ms j) _)
            (mul_nonneg (blockCovExact_nonneg _) (blockCovExactBit4_nonneg _))
        let Ev : Fin q → PathID → Prop := fun d a =>
          (if d.val = 0 then (pathOf p a).index 10 = w1
           else if d.val = 1 then (pathOf p a).index 10 = w3 else True) ∧
          matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) a
        have hev_iff : ∀ ps : Fin q → PathID,
            ((pathOf p (ps i0)).index 10 = w1 ∧ (pathOf p (ps i1)).index 10 = w3 ∧
             (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))) ↔
            (∀ d : Fin q, Ev d (ps d)) := fun ps => by
          constructor
          · intro ⟨h1, h2, h3⟩ d; refine ⟨?_, h3 d⟩
            by_cases hd0 : d.val = 0
            · rw [if_pos hd0, show d = i0 from Fin.ext hd0]; exact h1
            · rw [if_neg hd0]; by_cases hd1 : d.val = 1
              · rw [if_pos hd1, show d = i1 from Fin.ext hd1]; exact h2
              · rw [if_neg hd1]; trivial
          · intro h; refine ⟨by simpa [Ev, i0] using (h i0).1, by simpa [Ev, i1] using (h i1).1, fun d => (h d).2⟩
        let μ : Fin q → FullTrace → ℚ := fun d T =>
          (pCard (fun a => Ev d a ∧ singleFullTrace p pid a = T) : ℚ) / ((2 ^ 50 : ℕ) : ℚ)
        let ν : Fin q → FullTrace → ℚ := fun d T =>
          if d.val = 0 then (1 / 2048 : ℚ) * zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) T
          else if d.val = 1 then (1 / 2048 : ℚ) * zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) T
          else seamFullMarksProb (fun j => assignOf (idxs j) d) T
        have heq_real :
            avgPaths q (fun ps =>
              if (pathOf p (ps i0)).index 10 = w1 ∧ (pathOf p (ps i1)).index 10 = w3 ∧
                 (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
              then Ψ (fun d => singleFullTrace p pid (ps d)) else 0) =
            ∑ Ts : Fin q → FullTrace, (∏ d : Fin q, μ d (Ts d)) * Ψ Ts := by
          have h1 : (fun ps : Fin q → PathID =>
              if (pathOf p (ps i0)).index 10 = w1 ∧ (pathOf p (ps i1)).index 10 = w3 ∧
                 (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
              then Ψ (fun d => singleFullTrace p pid (ps d)) else 0) =
              (fun ps => if (∀ d : Fin q, Ev d (ps d)) then Ψ (fun d => singleFullTrace p pid (ps d)) else 0) :=
            funext fun ps => by by_cases h : ∀ d, Ev d (ps d) <;> [rw [if_pos ((hev_iff ps).mpr h), if_pos h]; rw [if_neg (fun hh => h ((hev_iff ps).mp hh)), if_neg h]]
          rw [h1]; exact avgPaths_event_eq_sum_fullTrace_loc p pid Ev Ψ
        have hdom_d : ∀ d : Fin q, ∀ G : FullTrace → ℚ, (∀ T, 0 ≤ G T) →
            (∀ T1 T2, fullTraceLe T1 T2 → G T1 ≤ G T2) →
            (∑ T : FullTrace, μ d T * G T) ≤ ∑ T : FullTrace, ν d T * G T := by
          intro d G hG_nn hG_mono
          have hsum_μ : ∑ T : FullTrace, μ d T * G T = pSum (Ev d) (fun a => G (singleFullTrace p pid a)) / ((2 ^ 50 : ℕ) : ℚ) := by
            unfold μ; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
            have hfib : ∀ T : FullTrace, (pCard (fun a => Ev d a ∧ singleFullTrace p pid a = T) : ℚ) * G T =
                ∑ a ∈ (pFinset (Ev d)).filter (fun a => singleFullTrace p pid a = T), G (singleFullTrace p pid a) := by
              intro T; have hs : pFinset (fun a => Ev d a ∧ singleFullTrace p pid a = T) = (pFinset (Ev d)).filter (fun a => singleFullTrace p pid a = T) := by
                ext a; simp [mem_pFinset]
              rw [pCard_def, hs, ← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
            simp_rw [hfib]; rw [Finset.sum_fiberwise_of_maps_to (g := singleFullTrace p pid) (fun _ _ => Finset.mem_univ _)]; unfold pSum; rfl
          rw [hsum_μ]
          by_cases hd0 : d.val = 0
          · simp only [ν, hd0, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
            have hEv0 : Ev d = fun a => (pathOf p a).index 10 = w1 ∧ matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) a := by
              funext a; simp [Ev, hd0]
            rw [hEv0]
            exact single_layer10_delta1_fullTrace_marks_dom p pid _ (markTarget_targets r 10) hw1_del G hG_nn hG_mono
          · by_cases hd1 : d.val = 1
            · simp only [ν, hd1, one_ne_zero, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
              have hEv1 : Ev d = fun a => (pathOf p a).index 10 = w3 ∧ matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) a := by
                funext a; simp [Ev, hd1]
              rw [hEv1]
              exact single_layer10_delta3_fullTrace_marks_dom p pid _ (markTarget_targets3 r 10) hw3_del G hG_nn hG_mono
            · simp only [ν, hd0, hd1, ↓reduceIte]
              have hEv2 : Ev d = fun a => matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) a := by
                funext a; simp [Ev, hd0, hd1]
              rw [hEv2, ← sum_realFullMarksProb]
              exact single_fullTrace_marks_dom p pid _ G hG_nn hG_mono
        have hhyb := hybrid_hetero_dom_pub fullTraceLe fullTraceLe_refl μ ν
          (fun d T => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (fun d T => by dsimp only [ν]; split_ifs <;> [exact mul_nonneg (by positivity) (zeroPrefixFullMarksProb_nonneg _ _ _); exact mul_nonneg (by positivity) (zeroPrefixFullMarksProb_nonneg _ _ _); exact seamFullMarksProb_nonneg _ _])
          hdom_d Ψ hΨ_nn hΨ_mono
        change avgPaths q (fun ps =>
          if (pathOf p (ps i0)).index 10 = w1 ∧ (pathOf p (ps i1)).index 10 = w3 ∧
             (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
          then Ψ (fun d => singleFullTrace p pid (ps d)) else 0) ≤ _
        rw [heq_real]
        refine hhyb.trans (le_of_eq ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Ts _ => ?_
        have hprod_ν : (∏ d : Fin q, ν d (Ts d)) =
            (∏ d : Fin q, if d.val = 0 ∨ d.val = 1 then (1 / 2048 : ℚ) else 1) *
            (∏ d : Fin q,
              if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
              else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
              else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun d _ => by
            dsimp only [ν]; by_cases hd0 : d.val = 0
            · simp [hd0]
            · by_cases hd1 : d.val = 1 <;> simp [hd0, hd1]
        have hc2 : (∏ d : Fin q, if d.val = 0 ∨ d.val = 1 then (1 / 2048 : ℚ) else 1) = (1 / 2048 : ℚ) ^ 2 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
          have hr1 : (∏ d ∈ (Finset.univ.erase i0).erase i1, if d.val = 0 ∨ d.val = 1 then (1 / 2048 : ℚ) else 1) = 1 :=
            Finset.prod_eq_one fun d hd => by
              have h1 : d.val ≠ 1 := fun h => (Finset.mem_erase.mp hd).1 (Fin.ext h)
              have h0 : d.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 (Fin.ext h)
              simp [h0, h1]
          rw [hr1]; simp [i0, i1, sq]
        simp only [Ψ]; rw [hprod_ν, hc2]; ring
      calc (∑ ms ∈ validS.erase allNone, ∑ idxs : (j : Fin 8) → CompatIdx q (ms j), _)
          ≤ ∑ ms ∈ validS.erase allNone, ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
              (1 / 2048 : ℚ) ^ 2 * ∑ Ts : Fin q → FullTrace,
                (∏ d : Fin q,
                  if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
                  else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
                  else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
                (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
                  ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)) :=
            Finset.sum_le_sum fun ms _ => Finset.sum_le_sum fun idxs _ => hterm_dom ms idxs
        _ = (1 / 2048 : ℚ) ^ 2 * ∑ ms ∈ validS.erase allNone, ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
              ∑ Ts : Fin q → FullTrace,
                (∏ d : Fin q,
                  if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
                  else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
                  else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
                (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
                  ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)) := by
            simp_rw [← Finset.mul_sum]
        _ = (1 / 2048 : ℚ) ^ 2 * (seamL10BDCombTotal q - seamL10BDUnmarked q) := by
            congr 1
            rw [← sum_seamL10BD_all_eq hq2, ← sum_seamL10BD_none_eq hq2]
            have hnone_eq :
                (∑ idxs : (j : Fin 8) → CompatIdx q (allNone j),
                  ∑ Ts : Fin q → FullTrace,
                    (∏ d : Fin q,
                      if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
                      else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
                      else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
                    (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
                      ∏ j : Fin 8, modeCov (allNone j) (fun d => Ts d ⟨j.val + 2, by omega⟩))) =
                ∑ Ts : Fin q → FullTrace,
                  (∏ d : Fin q,
                    if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun _ => .none) (Ts d)
                    else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun _ => .none) (Ts d)
                    else seamFullMarksProb (fun _ => .none) (Ts d)) *
                  (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
                    ∏ j : Fin 8, blockCovExact (fun d => Ts d ⟨j.val + 2, by omega⟩)) := by
              have hU : Unique ((j : Fin 8) → CompatIdx q (allNone j)) :=
                { default := fun _ => ()
                  uniq := fun f => funext fun _ => rfl }
              rw [@Fintype.sum_unique _ _ _ _ hU]; rfl
            rw [← hnone_eq]
            have hadd := Finset.add_sum_erase validS
              (fun ms : Fin 8 → RingBlockMode =>
                ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
                  ∑ Ts : Fin q → FullTrace,
                    (∏ d : Fin q,
                      if d.val = 0 then zeroPrefixFullMarksProb .ON_P (fun j => assignOf (idxs j) d) (Ts d)
                      else if d.val = 1 then zeroPrefixFullMarksProb .C4_1 (fun j => assignOf (idxs j) d) (Ts d)
                      else seamFullMarksProb (fun j => assignOf (idxs j) d) (Ts d)) *
                    (blockCovExact (fun d => Ts d ⟨0, by decide⟩) * blockCovExactBit4 (fun d => Ts d ⟨1, by decide⟩) *
                      ∏ j : Fin 8, modeCov (ms j) (fun d => Ts d ⟨j.val + 2, by omega⟩)))
              hallNone_mem
            linarith
    have hcard_pairs : pairs.card = q * (q - 1) := by
      have hcard_all : (Finset.univ : Finset (Fin q × Fin q)).card = q * q := by simp
      have hdiag : (Finset.univ.filter fun pr : Fin q × Fin q => pr.1 = pr.2).card = q := by
        rw [Finset.card_eq_of_bijective (fun i hi => (⟨i, hi⟩, ⟨i, hi⟩))
          (fun a ha => ⟨a.1.val, a.1.isLt, Prod.ext rfl (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h => congrArg (fun p => p.1.val) h)]
      have hsplit_c : pairs.card + (Finset.univ.filter fun pr : Fin q × Fin q => pr.1 = pr.2).card =
          (Finset.univ : Finset (Fin q × Fin q)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        congr 1; ext pr; simp; tauto
      have hmul : q * (q - 1) + q = q * q := by
        cases q with
        | zero => rfl
        | succ n => simp only [Nat.add_sub_cancel]; ring
      omega
    calc avgPaths q (fun ps =>
            if bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
               (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
               hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps
            then ∏ b : Fin 10, blockPayoff p pid ps b else 0)
        ≤ avgPaths q (fun ps => ∑ pr ∈ pairs, ∑ ms ∈ validS.erase allNone, ∑ idxs : (j : Fin 8) → CompatIdx q (ms j),
            if (pathOf p (ps pr.1)).index 10 = w1 ∧ (pathOf p (ps pr.2)).index 10 = w3 ∧
               (∀ d : Fin q, matchesMarks p r 10 (mkOfBlockMarks 7 (fun j => assignOf (idxs j) d)) (ps d))
            then blockCovExact (fun d => singleBlockMask p pid (ps d) ⟨0, by decide⟩) *
                 blockCovExactBit4 (fun d => singleBlockMask p pid (ps d) ⟨1, by decide⟩) *
                 ∏ j : Fin 8, modeCov (ms j) (fun d => singleBlockMask p pid (ps d) ⟨j.val + 2, by omega⟩)
            else 0) := avgPaths_mono q hpt
      _ = ∑ pr ∈ pairs, ∑ ms ∈ validS.erase allNone, ∑ idxs : (j : Fin 8) → CompatIdx q (ms j), _ := by
            rw [avgPaths_sum]; refine Finset.sum_congr rfl fun pr _ => ?_
            rw [avgPaths_sum]; refine Finset.sum_congr rfl fun ms _ => avgPaths_sum q _ _
      _ ≤ ∑ _pr ∈ pairs, (1 / 2048 : ℚ) ^ 2 * (seamL10BDCombTotal q - seamL10BDUnmarked q) :=
            Finset.sum_le_sum hper_pair
      _ = ringCombL10AndBDExact q := by
            rw [Finset.sum_const, hcard_pairs, nsmul_eq_mul]; unfold ringCombL10AndBDExact; ring
  · have hno : ∀ ps : Fin q → PathID, ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) := by
      intro ps ⟨⟨_, ⟨d0, rfl⟩, h0⟩, ⟨_, ⟨d1, rfl⟩, h1⟩⟩
      have hv : r.sibling 9 < RING_M := by
        have hlt1 := r.sibling_lt 9
        have hlt2 : width (9 + 1) = 2048 := by decide
        have hlt3 : 2048 < RING_M := by decide
        omega
      have hne : d0 ≠ d1 := fun he => by subst he; exact combRing.external_parents_ne 10 hv (h0.symm.trans h1)
      exact hne (Fin.ext (by have := d0.isLt; have := d1.isLt; omega))
    have h0 : avgPaths q (fun ps =>
        if bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
           (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
           hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) = 0 := by
      unfold avgPaths
      have hz : ∀ ps, (if bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
          (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
          hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0) = 0 := fun ps => if_neg (fun h => hno ps h.1)
      simp [hz]
    rw [h0]; unfold ringCombL10AndBDExact seamL10BDCombTotal seamL10BDUnmarked
    rw [dif_neg hq2, dif_neg hq2, sub_self, mul_zero]

/-- `pid`-independent bound on non-`bothDirect 10` prefix combiners coinciding with ring combiners (`¬ hasDeep`). -/
def ringCombNonBD10PrefExact (q : ℕ) : ℚ :=
  regularCascadePrice q 0 + regularPairPrice q 0 +
    8 * (regularQuadPrice q 0 + 4 * desc10TailPrice q)

/-- `pid`-independent bound on ring cascades (`c.length ≥ 3`, `11 ≤ l ≤ 47`, `¬ hasDeep`). -/
def ringCombCascadeExact (q : ℕ) : ℚ :=
  ∑ t : Fin 37, regularCascadePrice q (t.val + 1)

/-- **Master `pid`-independent Ring Combiner Bound (`ringCombExact q`)**:
combines the 10-block exact `bothDirect` excess, the 10-block exact `bothDirect 10 + ring bothDirect`
excess, non-`bothDirect 10` prefix+ring coincidence, and ring cascades (`c.length ≥ 3`). -/
def ringCombExact (q : ℕ) : ℚ :=
  ringCombBothDirectExact q + ringCombL10AndBDExact q +
    ringCombNonBD10PrefExact q + ringCombCascadeExact q

open Classical in
private theorem avgPaths_nonBD10Pref_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
      if hasPrefixComb p pid ps ∧
         ¬ (bothDirect (pathSet p ps) 10 ((pathOf p pid).sibling 9) ∧
            ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)) ∧
         ¬ hasDeep p ps
      then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
    ringCombNonBD10PrefExact q := by
  let r := pathOf p pid
  have hpt : ∀ ps : Fin q → PathID,
      (if hasPrefixComb p pid ps ∧
          ¬ (bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
             ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
          ¬ hasDeep p ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      (if extra (pathSet p ps) 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧ ¬ hasDeep p ps
        then (1 : ℚ) else 0) +
      (if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) +
      (∑ i : Fin 8, if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) := by
    intro ps
    have hnn1 : 0 ≤ (if extra (pathSet p ps) 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ (if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) := by split_ifs <;> norm_num
    have hnn3 : 0 ≤ ∑ i : Fin 8, if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases h : hasPrefixComb p pid ps ∧
        ¬ (bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
           ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
        ¬ hasDeep p ps
    · rw [if_pos h]
      have h1le := prod_blockPayoff_le_one p pid ps
      by_cases h8 : ∃ i : Fin 8, extra (pathSet p ps) (i.val + 1) (r.sibling i.val)
      · obtain ⟨i0, hi0⟩ := h8
        have hs : (1 : ℚ) ≤ ∑ i : Fin 8, if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0 := by
          calc (1 : ℚ) = if extra (pathSet p ps) (i0.val + 1) (r.sibling i0.val) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0 := (if_pos ⟨hi0, h.2.2⟩).symm
            _ ≤ _ := Finset.single_le_sum
                  (f := fun i : Fin 8 => if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i0)
        linarith
      · by_cases h9 : extra (pathSet p ps) 9 (r.sibling 8)
        · have hs : (if extra (pathSet p ps) 9 (r.sibling 8) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) = 1 := if_pos ⟨h9, h.2.2⟩
          linarith
        · have hno9 : ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val) := fun i hi => by
            by_cases hi8 : i.val < 8
            · exact h8 ⟨⟨i.val, hi8⟩, hi⟩
            · have hi8' : i.val = 8 := by have := i.isLt; omega
              rw [hi8'] at hi; exact h9 hi
          have he10 : extra (pathSet p ps) 10 (r.sibling 9) := by
            obtain ⟨i, hi⟩ := h.1
            by_cases hi9 : i.val < 9
            · exact (hno9 ⟨i.val, hi9⟩ hi).elim
            · have hi9' : i.val = 9 := by have := i.isLt; omega
              simpa [hi9'] using hi
          have hnbd10 : ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) := fun hbd => h.2.1 ⟨hbd, hno9⟩
          have hs : (if extra (pathSet p ps) 10 (r.sibling 9) ∧ ¬ bothDirect (pathSet p ps) 10 (r.sibling 9) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0) = 1 :=
            if_pos ⟨he10, hnbd10, h.2.2⟩
          linarith
    · rw [if_neg h]; linarith
  have h1 := avgPaths_layer10_cascade_le (q := q) p pid (by omega) hQ
  have h2 := avgPaths_prefix_l9_le (q := q) p (by omega) hQ (r.sibling_lt 8)
  have h3 : (∑ i : Fin 8, avgPaths q (fun ps => if extra (pathSet p ps) (i.val + 1) (r.sibling i.val) ∧ ¬ hasDeep p ps then (1 : ℚ) else 0)) ≤
      8 * (regularQuadPrice q 0 + 4 * desc10TailPrice q) := by
    calc _ ≤ ∑ _i : Fin 8, (regularQuadPrice q 0 + 4 * desc10TailPrice q) :=
          Finset.sum_le_sum fun i _ => avgPaths_prefix_le8_quad_le p (by omega) hQ (by have := i.isLt; omega) (r.sibling_lt i.val)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc avgPaths q _ ≤ _ := avgPaths_mono q hpt
    _ = _ := by rw [avgPaths_add, avgPaths_add, avgPaths_sum]
    _ ≤ ringCombNonBD10PrefExact q := by unfold ringCombNonBD10PrefExact; linarith

open Classical in
private theorem avgPaths_ringCasc_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
      if hasRingCasc p pid ps ∧ ¬ hasDeep p ps
      then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
    ringCombCascadeExact q := by
  let r := pathOf p pid
  have hpt : ∀ ps : Fin q → PathID,
      (if hasRingCasc p pid ps ∧ ¬ hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) ≤
      ∑ t : Fin 37,
        if recover (pathSet p ps) (min (38 - t.val) 9) (11 + t.val) (r.sibling (10 + t.val)) ∧
           ¬ bothDirect (pathSet p ps) (11 + t.val) (r.sibling (10 + t.val))
        then (1 : ℚ) else 0 := by
    intro ps
    by_cases h : hasRingCasc p pid ps ∧ ¬ hasDeep p ps
    · rw [if_pos h]
      obtain ⟨t, ht_ex, ht_nbd⟩ := h.1
      have ht37 : t.val < 37 := by
        by_contra hge
        have ht37' : t.val = 37 := by have := t.isLt; omega
        rw [ht37'] at ht_ex ht_nbd
        exact ht_nbd (last_direct ht_ex)
      have hrec : recover (pathSet p ps) (min (38 - t.val) 9) (11 + t.val) (r.sibling (10 + t.val)) := by
        have hds := deep_or_short (t := t.val + 1) (by omega)
          (by simpa only [show 10 + (t.val + 1) = 11 + t.val by omega] using ht_ex)
        rcases hds with hrec' | ⟨u, _, y, hdy⟩
        · simpa only [show 39 - (t.val + 1) = 38 - t.val by omega, show 10 + (t.val + 1) = 11 + t.val by omega] using hrec'
        · exact (h.2 ⟨u, y, hdy⟩).elim
      have h1 : (∏ b : Fin 10, blockPayoff p pid ps b) ≤ 1 := prod_blockPayoff_le_one p pid ps
      calc (∏ b : Fin 10, blockPayoff p pid ps b)
          ≤ (if recover (pathSet p ps) (min (38 - t.val) 9) (11 + t.val) (r.sibling (10 + t.val)) ∧
                ¬ bothDirect (pathSet p ps) (11 + t.val) (r.sibling (10 + t.val)) then (1 : ℚ) else 0) := by
              rw [if_pos ⟨hrec, ht_nbd⟩]; exact h1
        _ ≤ _ := Finset.single_le_sum (f := fun t' : Fin 37 =>
              if recover (pathSet p ps) (min (38 - t'.val) 9) (11 + t'.val) (r.sibling (10 + t'.val)) ∧
                 ¬ bothDirect (pathSet p ps) (11 + t'.val) (r.sibling (10 + t'.val)) then (1 : ℚ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ⟨t.val, ht37⟩)
    · rw [if_neg h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc avgPaths q _ ≤ _ := avgPaths_mono q hpt
    _ = ∑ t : Fin 37, avgPaths q (fun ps =>
          if recover (pathSet p ps) (min (38 - t.val) 9) (11 + t.val) (r.sibling (10 + t.val)) ∧
             ¬ bothDirect (pathSet p ps) (11 + t.val) (r.sibling (10 + t.val)) then (1 : ℚ) else 0) :=
        avgPaths_sum q _ _
    _ ≤ ∑ t : Fin 37, regularCascadePrice q (t.val + 1) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hv : r.sibling (10 + t.val) < RING_M := lt_of_lt_of_le (r.sibling_lt (10 + t.val)) (width_le _)
        have hc := avgPaths_cascade_weighted_le (q := q) (k := min (38 - t.val) 9) (t := t.val + 1)
          (v := r.sibling (10 + t.val)) p (by omega) hQ (by have := t.isLt; omega) hv
          (by have := t.isLt; omega) (by omega) 1 zero_le_one (fun _ => (1 : ℚ)) (fun _ => zero_le_one)
          (fun c _ _ => ⟨fun _ => (1 : ℚ), fun _ => zero_le_one, by
            unfold avgPaths
            have hsum : (∑ _ : Fin (q - c.length) → PathID, (1 : ℚ)) = (2 ^ 50 : ℚ) ^ (q - c.length) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
            rw [hsum, div_self (by positivity)], fun _ _ _ => le_rfl⟩)
        simpa only [show 10 + (t.val + 1) = 11 + t.val by omega, mul_one] using hc

open Classical in
/-- **Master Ring Combiner Theorem (`avgPaths_hasRingComb_le`)**:
For ALL `1 ≤ q ≤ 80`, bounds the ring combiner excess (`hasRingComb ∧ ¬ hasDeep`) by `ringCombExact q`. -/
theorem avgPaths_hasRingComb_le {q : ℕ} (p : Pos) (pid : PathID)
    (hq : 1 ≤ q) (hQ : q ≤ 80) :
    avgPaths q (fun ps =>
      if hasRingComb p pid ps ∧ ¬ hasDeep p ps
      then (∏ b : Fin 10, blockPayoff p pid ps b) -
           (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
      else 0) ≤
    ringCombExact q := by
  let r := pathOf p pid
  have hpt : ∀ ps : Fin q → PathID,
      (if hasRingComb p pid ps ∧ ¬ hasDeep p ps
        then (∏ b : Fin 10, blockPayoff p pid ps b) -
             (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
        else 0) ≤
      ((∏ b : Fin 10, blockPayoffBDOnly p pid ps b) - (∏ b : Fin 10, blockPayoffDirect p pid ps b)) +
      (if bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
          (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
          hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      (if hasPrefixComb p pid ps ∧
          ¬ (bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
             ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
          ¬ hasDeep p ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      (if hasRingCasc p pid ps ∧ ¬ hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
    intro ps
    have hnn1 : 0 ≤ (∏ b : Fin 10, blockPayoffBDOnly p pid ps b) - (∏ b : Fin 10, blockPayoffDirect p pid ps b) :=
      sub_nonneg.mpr (Finset.prod_le_prod (fun b _ => blockPayoffDirect_nonneg p pid ps b) fun b _ => blockPayoffDirect_le_bdOnly p pid ps b)
    have hnn2 : 0 ≤ (if bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
        (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
        hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
      split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl]
    have hnn3 : 0 ≤ (if hasPrefixComb p pid ps ∧
        ¬ (bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
           ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
        ¬ hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
      split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl]
    have hnn4 : 0 ≤ (if hasRingCasc p pid ps ∧ ¬ hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
      split_ifs <;> [exact prod_blockPayoff_nonneg p pid ps; exact le_rfl]
    by_cases hrc : hasRingComb p pid ps ∧ ¬ hasDeep p ps
    · rw [if_pos hrc]
      have hsub_nn : 0 ≤ (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0) := by
        split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b]
      by_cases hcasc : hasRingCasc p pid ps
      · have h4 : (if hasRingCasc p pid ps ∧ ¬ hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) =
            ∏ b : Fin 10, blockPayoff p pid ps b := if_pos ⟨hcasc, hrc.2⟩
        linarith
      · by_cases hpref : hasPrefixComb p pid ps
        · rw [if_neg (not_not.mpr hpref), sub_zero]
          by_cases hbd10 : bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
              ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)
          · have h2 : (if bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
                (∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
                hasRingComb p pid ps ∧ ¬ hasRingCasc p pid ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) =
                ∏ b : Fin 10, blockPayoff p pid ps b := if_pos ⟨hbd10.1, hbd10.2, hrc.1, hcasc⟩
            linarith
          · have h3 : (if hasPrefixComb p pid ps ∧
                ¬ (bothDirect (pathSet p ps) 10 (r.sibling 9) ∧
                   ∀ i : Fin 9, ¬ extra (pathSet p ps) (i.val + 1) (r.sibling i.val)) ∧
                ¬ hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) =
                ∏ b : Fin 10, blockPayoff p pid ps b := if_pos ⟨hpref, hbd10, hrc.2⟩
            linarith
        · rw [if_pos hpref]
          have hprod_eq : (∏ b : Fin 10, blockPayoff p pid ps b) = ∏ b : Fin 10, blockPayoffBDOnly p pid ps b := by
            refine Finset.prod_congr rfl fun b _ => ?_
            have hmc : mcOf p pid ps b = mcBDOnly p pid ps b := by
              funext u
              rw [mcOf_eq_mcDirect_or_combMaskAt]; unfold mcBDOnly bdBit combMaskAt
              apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro (hd | ⟨hlt49, hex⟩)
                · exact Or.inl hd
                · by_cases hb2 : b.val < 2
                  · exact (hpref ⟨⟨5 * b.val + u.val, by have := u.isLt; omega⟩, hex⟩).elim
                  · by_cases hlt48 : 5 * b.val + u.val < 48
                    · right; refine ⟨by omega, hlt48, ?_⟩
                      by_contra hnbd
                      exact hcasc ⟨⟨5 * b.val + u.val - 10, by omega⟩,
                        by simpa only [show 11 + (5 * b.val + u.val - 10) = 5 * b.val + u.val + 1 by omega,
                          show 10 + (5 * b.val + u.val - 10) = 5 * b.val + u.val by omega] using hex,
                        by simpa only [show 11 + (5 * b.val + u.val - 10) = 5 * b.val + u.val + 1 by omega,
                          show 10 + (5 * b.val + u.val - 10) = 5 * b.val + u.val by omega] using hnbd⟩
                    · have h48 : 5 * b.val + u.val = 48 := by omega
                      rw [h48] at hex; exact (not_extra_49 (pathSet p ps) (r.sibling 48) hex).elim
              · rintro (hd | ⟨hb2, hlt48, hbd⟩)
                · exact Or.inl hd
                · by_cases hon : onPath (pathSet p ps) (5 * b.val + u.val + 1) (r.sibling (5 * b.val + u.val))
                  · exact Or.inl (by unfold mcDirect; exact decide_eq_true ⟨by omega, hon⟩)
                  · exact Or.inr ⟨by omega, ⟨bothDirect_imp_known (by omega) (by omega) (r.sibling_lt _) hbd, hon⟩⟩
            unfold blockPayoff blockPayoffBDOnly; rw [hmc]
          linarith [hprod_eq]
    · rw [if_neg hrc]; linarith
  have h1 := avgPaths_ringBDOnly_excess_le (q := q) p pid
  have h2 := avgPaths_l10_bd_and_ringBD_le (q := q) p pid
  have h3 := avgPaths_nonBD10Pref_le (q := q) p pid hq hQ
  have h4 := avgPaths_ringCasc_le (q := q) p pid hq hQ
  calc avgPaths q _ ≤ _ := avgPaths_mono q hpt
    _ = _ := by rw [avgPaths_add, avgPaths_add, avgPaths_add]
    _ ≤ ringCombExact q := by unfold ringCombExact; linarith

/-! ### Section 6. Master `RowMean` Theorem (`rowMean_of_bounds`) -/

open Classical in
/-- **Master Theoretical Bridge Theorem (`rowMean_of_bounds`)**:
Reduces `RowMean p (q - 1)` for ANY position `p : Pos` and load `1 ≤ q ≤ 80` to purely
`pid`-independent rational inequalities on `seamDirectExact q`, `prefixCombWeightedBound q`,
`ringCombExact q`, and `deepTightBound q`. -/
theorem rowMean_of_bounds (p : Pos) (q : ℕ) (hq : 1 ≤ q) (hQ : q ≤ 80)
    (B_dir B_pref B_ring B_deep : ℚ)
    (hdir  : seamDirectExact q ≤ B_dir)
    (hpref : prefixCombWeightedBound q ≤ B_pref)
    (hring : ringCombExact q ≤ B_ring)
    (hdeep : deepTightBound q ≤ B_deep)
    (htot  : B_dir + B_pref + B_ring + B_deep ≤
      (GateC.Renewal.activeCaps.getD (q - 1) 0 : ℚ) / (10 : ℚ) ^ 42) :
    RowMean p (q - 1) := by
  refine MeanFactor.rowMean_of_avgPaths_le p q hq fun pid => ?_
  have hpt : ∀ ps : Fin q → PathID,
      (∏ b : Fin 10, blockPayoff p pid ps b) ≤
      (∏ b : Fin 10, blockPayoffDirect p pid ps b) +
      (if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
      (if hasRingComb p pid ps ∧ ¬ hasDeep p ps
        then (∏ b : Fin 10, blockPayoff p pid ps b) -
             (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
        else 0) +
      (if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
    intro ps
    have hD_nn : 0 ≤ ∏ b : Fin 10, blockPayoffDirect p pid ps b :=
      Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b
    have hP_nn : 0 ≤ ∏ b : Fin 10, blockPayoff p pid ps b := prod_blockPayoff_nonneg p pid ps
    have hD_le_P : (∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ ∏ b : Fin 10, blockPayoff p pid ps b :=
      Finset.prod_le_prod (fun b _ => blockPayoffDirect_nonneg p pid ps b) fun b _ =>
        (blockPayoffDirect_le_bdOnly p pid ps b).trans (blockPayoffBDOnly_le_blockPayoff p pid ps b)
    have hT2_nn : 0 ≤ (if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
        then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by split_ifs <;> [exact hP_nn; exact le_rfl]
    have hT3_nn : 0 ≤ (if hasRingComb p pid ps ∧ ¬ hasDeep p ps
        then (∏ b : Fin 10, blockPayoff p pid ps b) -
             (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
        else 0) := by
      split_ifs <;> linarith
    have hT4_nn : 0 ≤ (if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
      split_ifs <;> [exact hP_nn; exact le_rfl]
    by_cases hdp : hasDeep p ps
    · have hT4 : (if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) =
          ∏ b : Fin 10, blockPayoff p pid ps b := if_pos hdp
      linarith
    · by_cases hrc : hasRingComb p pid ps
      · by_cases hpr : hasPrefixComb p pid ps
        · have hT3 : (if hasRingComb p pid ps ∧ ¬ hasDeep p ps
              then (∏ b : Fin 10, blockPayoff p pid ps b) -
                   (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
              else 0) = ∏ b : Fin 10, blockPayoff p pid ps b := by
            rw [if_pos ⟨hrc, hdp⟩, if_neg (not_not.mpr hpr), sub_zero]
          linarith
        · have hT3 : (if hasRingComb p pid ps ∧ ¬ hasDeep p ps
              then (∏ b : Fin 10, blockPayoff p pid ps b) -
                   (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
              else 0) = (∏ b : Fin 10, blockPayoff p pid ps b) - (∏ b : Fin 10, blockPayoffDirect p pid ps b) := by
            rw [if_pos ⟨hrc, hdp⟩, if_pos hpr]
          linarith
      · by_cases hpr : hasPrefixComb p pid ps
        · have hndsib : ¬ hasDeepSib p pid ps := fun hs => hdp (hasDeepSib_imp_hasDeep p pid ps hs)
          have hT2 : (if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
              then ∏ b : Fin 10, blockPayoff p pid ps b else 0) =
              ∏ b : Fin 10, blockPayoff p pid ps b := if_pos ⟨hpr, hrc, hndsib⟩
          linarith
        · have heq : (∏ b : Fin 10, blockPayoff p pid ps b) = ∏ b : Fin 10, blockPayoffDirect p pid ps b := by
            refine Finset.prod_congr rfl fun b _ => blockPayoff_eq_direct_of_no_combMask p pid ps b fun u => ?_
            unfold combMaskAt; rw [decide_eq_false_iff_not]; rintro ⟨hlt49, hex⟩
            by_cases h10 : 5 * b.val + u.val < 10
            · exact hpr ⟨⟨5 * b.val + u.val, h10⟩, hex⟩
            · by_cases h48 : 5 * b.val + u.val < 48
              · exact hrc ⟨⟨5 * b.val + u.val - 10, by omega⟩,
                  by simpa only [show 11 + (5 * b.val + u.val - 10) = 5 * b.val + u.val + 1 by omega,
                    show 10 + (5 * b.val + u.val - 10) = 5 * b.val + u.val by omega] using hex⟩
              · have h48' : 5 * b.val + u.val = 48 := by omega
                rw [h48'] at hex; exact not_extra_49 (pathSet p ps) ((pathOf p pid).sibling 48) hex
          linarith
  have h1 : avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) ≤ seamDirectExact q :=
    MeanSingleDom.direct_avgPaths_le_seam p pid q
  have h2 := avgPaths_hasPrefixComb_weighted_le (q := q) p pid hq hQ
  have h3 := avgPaths_hasRingComb_le (q := q) p pid hq hQ
  have h4 := avgPaths_deep_tight_bound (q := q) p pid hq hQ
  calc avgPaths q (fun ps => ∏ b : Fin 10, avgK q (fun X =>
          (cdf5 (blockHeight (mcOf p pid ps b) (dOf p pid ps b) X) : ℚ) / (rankCount : ℚ)))
      = avgPaths q (fun ps => ∏ b : Fin 10, blockPayoff p pid ps b) := rfl
    _ ≤ avgPaths q (fun ps =>
          (∏ b : Fin 10, blockPayoffDirect p pid ps b) +
          (if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
            then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
          (if hasRingComb p pid ps ∧ ¬ hasDeep p ps
            then (∏ b : Fin 10, blockPayoff p pid ps b) -
                 (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
            else 0) +
          (if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0)) := avgPaths_mono q hpt
    _ = avgPaths q (fun ps => ∏ b : Fin 10, blockPayoffDirect p pid ps b) +
        avgPaths q (fun ps => if hasPrefixComb p pid ps ∧ ¬ hasRingComb p pid ps ∧ ¬ hasDeepSib p pid ps
          then ∏ b : Fin 10, blockPayoff p pid ps b else 0) +
        avgPaths q (fun ps => if hasRingComb p pid ps ∧ ¬ hasDeep p ps
          then (∏ b : Fin 10, blockPayoff p pid ps b) -
               (if ¬ hasPrefixComb p pid ps then ∏ b : Fin 10, blockPayoffDirect p pid ps b else 0)
          else 0) +
        avgPaths q (fun ps => if hasDeep p ps then ∏ b : Fin 10, blockPayoff p pid ps b else 0) := by
          rw [avgPaths_add, avgPaths_add, avgPaths_add]
    _ ≤ seamDirectExact q + prefixCombWeightedBound q + ringCombExact q + deepTightBound q := by linarith
    _ ≤ B_dir + B_pref + B_ring + B_deep := by linarith
    _ ≤ (GateC.Renewal.activeCaps.getD (q - 1) 0 : ℚ) / (10 : ℚ) ^ 42 := htot

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanBridge
