import Track2WExDef
import Track2ParityDisjoint

/-!
# Track2WExBridge: Route-Level Soundness Bridge for `GOLD v7` Weight Primitives

Connects the ultra-lightweight pure-`Nat` `DyN` primitives in `Track2WExDef` directly to `Route`:
1. **`halfPos_ne_target_of_k_le_9`**: `halfPos i k (t.sibling (i - 1)) a ≠ t.index (i + k)` (`11 ≤ i`, `k ≤ 9`, `a ≤ 2^k`).
2. **`pairPossibleExact_sound_halfPos`** & **`pairPossibleExact_sound_direct`**:
   If `Track2WExDef.pairPossibleExact (i₂ - i₁) k₁ k₂s = false` (`11 ≤ i₁ < i₂`, `k₁ ≤ 9`, `k₂s ≤ 10`),
   no route `r` hits both the `(i₁, k₁)` `IsGateEdge` witness and the `(i₂, k₂s)` witness!
3. **`preimgRateDyN_route_sound`**:
   Lifting `Track2PairGap.preimg_halfPos_count_le` to `Track2WExDef.preimgRateDyN`:
   `((Ico a_lo (a_lo + wa) ×ˢ range (2^g)).filter (dest (i+k) g p.2 (halfPos i k v₀ p.1) = target)).card / 2^g ≤ (preimgRateDyN wa g).toRat`.
4. **`atomDyN_route_sound`**:
   Lifting `Track2EventB.dest_hit_count_le` to `Track2EventBDP.atomDyN`:
   `((range (2^g)).filter (dest l g u v₀ = target)).card / 2^g ≤ (atomDyN g).toRat`.
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExBridge

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2NatDyadic
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBDP
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExDef
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingGeom
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Witness
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventB
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingSil
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2PairGap
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RouteGap
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2ParityDisjoint

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-- For `11 ≤ i`, `k ≤ 9`, `a ≤ 2^k`, `halfPos i k (t.sibling (i - 1)) a ≠ t.index (i + k)`.
    Immediate corollary of `Track2RingSil.onpath_past_zero_of_k_le_9` applied to `r = t`! -/
theorem halfPos_ne_target_of_k_le_9 (t : Route) {i k a : ℕ}
    (hi : 11 ≤ i) (hk : k ≤ 9) (ha : a ≤ 2 ^ k) :
    halfPos i k (t.sibling (i - 1)) a ≠ t.index (i + k) :=
  (onpath_past_zero_of_k_le_9 t t hi hk ha rfl).symm

/-- Same-layer (`L₁ = L₂`) disjointness of `IsGateEdge` `halfPos` from `IsDirectHit`! -/
theorem halfPos_not_isDirectHit_same_layer (t : Route) {i k a : ℕ}
    (hi : 11 ≤ i) (hk : k ≤ 9) (ha : IsGateEdge (t.branch (i - 1)) k a) :
    ¬ IsDirectHit t (i + k) (halfPos i k (t.sibling (i - 1)) a) := by
  have ha_le : a ≤ 2 ^ k := by
    unfold IsGateEdge at ha
    cases hbr : t.branch (i - 1) <;> rw [hbr] at ha <;> simp at ha <;> omega
  have hne_t := halfPos_ne_target_of_k_le_9 t hi hk ha_le
  have hsub : (i + k) - k = i := by omega
  have ha' : IsGateEdge (t.branch ((i + k) - k - 1)) k a := by rwa [hsub]
  have hdisj := gate_edges_disjoint_direct t (L := i + k) (k := k) (a := a)
    (by omega) (by omega) hk ha'
  rw [hsub] at hdisj
  intro hdir
  rcases hdir with h0 | h1 | h2
  · exact hne_t h0
  · unfold ptParent stParent at hdisj
    cases hbr : t.branch (i + k) <;> rw [hbr] at hdisj <;> simp at hdisj
    · exact hdisj.2 h1
    · exact hdisj.1 h1
  · unfold ptParent stParent at hdisj
    cases hbr : t.branch (i + k) <;> rw [hbr] at hdisj <;> simp at hdisj
    · exact hdisj.1 h2
    · exact hdisj.2 h2

/-- **Route-Level Soundness of `pairPossibleExact` (`halfPos` × `halfPos`)**:
    If `pairPossibleExact (i₂ - i₁) k₁ (k₂ + 1) = false`, NO route `r` hits both `IsGateEdge` witnesses! -/
theorem pairPossibleExact_sound_halfPos (r t : Route) {i₁ i₂ k₁ k₂ a₁ a₂ : ℕ}
    (hi₁ : 11 ≤ i₁) (hlt : i₁ < i₂) (hk₁ : k₁ ≤ 9) (hk₂ : k₂ ≤ 9)
    (ha₁ : IsGateEdge (t.branch (i₁ - 1)) k₁ a₁)
    (ha₂ : IsGateEdge (t.branch (i₂ - 1)) k₂ a₂)
    (hr₁ : r.index (i₁ + k₁) = halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁)
    (hr₂ : r.index (i₂ + k₂) = halfPos i₂ k₂ (t.sibling (i₂ - 1)) a₂)
    (hfalse : pairPossibleExact (i₂ - i₁) k₁ (k₂ + 1) = false) :
    False := by
  by_cases heqL : i₁ + k₁ = i₂ + k₂
  · -- Same layer `L = i₁ + k₁ = i₂ + k₂`: `gate_edges_disjoint_slots`!
    have hne_k : k₁ ≠ k₂ := by omega
    let L := i₁ + k₁
    have h1 : L - k₁ = i₁ := by omega
    have h2 : L - k₂ = i₂ := by omega
    have hdisj := gate_edges_disjoint_slots t (L := L) (k₁ := k₁) (k₂ := k₂) (a₁ := a₁) (a₂ := a₂)
      (by omega) (by omega) (by omega) hk₁ hk₂ hne_k (by rwa [h1]) (by rwa [h2])
    rw [h1, h2] at hdisj
    rw [← heqL] at hr₂
    exact hdisj (hr₁.symm.trans hr₂)
  · -- Distinct layers `L₁ ≠ L₂`: `pair_parity_disjoint_halfPos`!
    unfold pairPossibleExact at hfalse
    dsimp only at hfalse
    have hl2 : i₂ - i₁ + (if (k₂ + 1 == 0) = true then 0 else k₂ + 1 - 1) = (i₂ + k₂) - i₁ := by
      simp; omega
    rw [hl2] at hfalse
    have hne_rel : (k₁ == i₂ + k₂ - i₁) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [hne_rel] at hfalse
    simp only [Bool.false_eq_true, ↓reduceIte] at hfalse
    apply pair_parity_disjoint_halfPos r t hi₁ hlt heqL ha₁ ha₂ hr₁ hr₂
    split_ifs with hltL
    · have hlt_rel : k₁ < i₂ + k₂ - i₁ := by omega
      rw [if_pos hlt_rel] at hfalse
      have hnot : ¬ (M_RING ≤ 2 ^ (k₁ + (i₂ + k₂ - i₁ - k₁) + 2) + 2 ^ (i₂ + k₂ - i₁ - k₁) - 1) := by
        intro hle; exact Bool.noConfusion ((Nat.ble_eq.mpr hle).symm.trans hfalse)
      have hsub : i₂ + k₂ - i₁ - k₁ = i₂ + k₂ - (i₁ + k₁) := by omega
      rw [hsub] at hnot
      have hpos : 1 ≤ 2 ^ (k₁ + (i₂ + k₂ - (i₁ + k₁)) + 2) := Nat.one_le_two_pow
      have hlt_nat : 2 ^ (k₁ + (i₂ + k₂ - (i₁ + k₁)) + 2) + 2 ^ (i₂ + k₂ - (i₁ + k₁)) < RING_M + 1 := by
        change _ < M_RING + 1; omega
      have hlt_z : ((2 ^ (k₁ + (i₂ + k₂ - (i₁ + k₁)) + 2) + 2 ^ (i₂ + k₂ - (i₁ + k₁)) : ℕ) : ℤ) <
          ((RING_M + 1 : ℕ) : ℤ) := by exact_mod_cast hlt_nat
      push_cast at hlt_z; linarith
    · have hnot_rel : ¬ (k₁ < i₂ + k₂ - i₁) := by omega
      rw [if_neg hnot_rel] at hfalse
      have hnot : ¬ (M_RING ≤ 2 ^ (k₁ + 2) + 2 ^ (k₁ - (i₂ + k₂ - i₁)) - 1) := by
        intro hle; exact Bool.noConfusion ((Nat.ble_eq.mpr hle).symm.trans hfalse)
      have hsub : k₁ - (i₂ + k₂ - i₁) = (i₁ + k₁) - (i₂ + k₂) := by omega
      rw [hsub] at hnot
      have hpos : 1 ≤ 2 ^ (k₁ + 2) := Nat.one_le_two_pow
      have hlt_nat : 2 ^ (k₁ + 2) + 2 ^ ((i₁ + k₁) - (i₂ + k₂)) < RING_M + 1 := by
        change _ < M_RING + 1; omega
      have hlt_z : ((2 ^ (k₁ + 2) + 2 ^ ((i₁ + k₁) - (i₂ + k₂)) : ℕ) : ℤ) <
          ((RING_M + 1 : ℕ) : ℤ) := by exact_mod_cast hlt_nat
      push_cast at hlt_z; linarith

/-- **Route-Level Soundness of `pairPossibleExact` (`halfPos` × `IsDirectHit`)**:
    If `pairPossibleExact (i₂ - i₁) k₁ 0 = false`, NO route `r` hits both `(i₁, k₁)` and direct `i₂`! -/
theorem pairPossibleExact_sound_direct (r t : Route) {i₁ i₂ k₁ a₁ : ℕ}
    (hi₁ : 11 ≤ i₁) (hlt : i₁ < i₂) (hk₁ : k₁ ≤ 9)
    (ha₁ : IsGateEdge (t.branch (i₁ - 1)) k₁ a₁)
    (hr₁ : r.index (i₁ + k₁) = halfPos i₁ k₁ (t.sibling (i₁ - 1)) a₁)
    (hr₂ : IsDirectHit t i₂ (r.index i₂))
    (hfalse : pairPossibleExact (i₂ - i₁) k₁ 0 = false) :
    False := by
  by_cases heqL : i₁ + k₁ = i₂
  · rw [← heqL, hr₁] at hr₂
    exact halfPos_not_isDirectHit_same_layer t hi₁ hk₁ ha₁ hr₂
  · unfold pairPossibleExact at hfalse
    dsimp only at hfalse
    simp only [beq_self_eq_true, ↓reduceIte, add_zero] at hfalse
    have hne_rel : (k₁ == i₂ - i₁) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [hne_rel] at hfalse
    simp only [Bool.false_eq_true, ↓reduceIte] at hfalse
    apply pair_parity_disjoint_direct r t hi₁ hlt heqL ha₁ hr₁ hr₂
    split_ifs with hltL
    · have hlt_rel : k₁ < i₂ - i₁ := by omega
      rw [if_pos hlt_rel] at hfalse
      have hnot : ¬ (M_RING ≤ 2 ^ (k₁ + (i₂ - i₁ - k₁) + 2) + 2 ^ (i₂ - i₁ - k₁) - 1) := by
        intro hle; exact Bool.noConfusion ((Nat.ble_eq.mpr hle).symm.trans hfalse)
      have hsub : i₂ - i₁ - k₁ = i₂ - (i₁ + k₁) := by omega
      rw [hsub] at hnot
      have hpos : 1 ≤ 2 ^ (k₁ + (i₂ - (i₁ + k₁)) + 2) := Nat.one_le_two_pow
      have hlt_nat : 2 ^ (k₁ + (i₂ - (i₁ + k₁)) + 2) + 2 ^ (i₂ - (i₁ + k₁)) < RING_M + 1 := by
        change _ < M_RING + 1; omega
      have hlt_z : ((2 ^ (k₁ + (i₂ - (i₁ + k₁)) + 2) + 2 ^ (i₂ - (i₁ + k₁)) : ℕ) : ℤ) <
          ((RING_M + 1 : ℕ) : ℤ) := by exact_mod_cast hlt_nat
      push_cast at hlt_z; linarith
    · have hnot_rel : ¬ (k₁ < i₂ - i₁) := by omega
      rw [if_neg hnot_rel] at hfalse
      have hnot : ¬ (M_RING ≤ 2 ^ (k₁ + 2) + 2 ^ (k₁ - (i₂ - i₁)) - 1) := by
        intro hle; exact Bool.noConfusion ((Nat.ble_eq.mpr hle).symm.trans hfalse)
      have hsub : k₁ - (i₂ - i₁) = (i₁ + k₁) - i₂ := by omega
      rw [hsub] at hnot
      have hpos : 1 ≤ 2 ^ (k₁ + 2) := Nat.one_le_two_pow
      have hlt_nat : 2 ^ (k₁ + 2) + 2 ^ ((i₁ + k₁) - i₂) < RING_M + 1 := by
        change _ < M_RING + 1; omega
      have hlt_z : ((2 ^ (k₁ + 2) + 2 ^ ((i₁ + k₁) - i₂) : ℕ) : ℤ) <
          ((RING_M + 1 : ℕ) : ℤ) := by exact_mod_cast hlt_nat
      push_cast at hlt_z; linarith

/-- Lifting `Track2EventB.dest_hit_count_le` directly to `Track2EventBDP.atomDyN`. -/
theorem atomDyN_route_sound (l g v₀ target : ℕ) (hg : 1 ≤ g) (ht : target < RING_M) :
    (((Finset.range (2 ^ g)).filter (fun u => dest l g u v₀ = target)).card : ℚ) / (2 ^ g : ℚ) ≤
      (atomDyN g).toRat := by
  have hcard := dest_hit_count_le l g v₀ target ht
  have hrat : (((Finset.range (2 ^ g)).filter (fun u => dest l g u v₀ = target)).card : ℚ) / (2 ^ g : ℚ) ≤
      (((2 ^ g + 2202) / 2203 : ℕ) : ℚ) / (2 ^ g : ℚ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hcard
  exact hrat.trans (atomDyN_sound g hg)

/-- Lifting `Track2PairGap.preimg_halfPos_count_le` directly to `Track2WExDef.preimgRateDyN`. -/
theorem preimgRateDyN_route_sound (i k g v₀ a_lo wa target : ℕ)
    (hg : 1 ≤ g) (ht : target < RING_M) :
    min 1 (((((Finset.Ico a_lo (a_lo + wa)) ×ˢ (Finset.range (2 ^ g))).filter
      (fun p => dest (i + k) g p.2 (halfPos i k v₀ p.1) = target)).card : ℚ) / (2 ^ g : ℚ)) ≤
      (preimgRateDyN wa g).toRat := by
  have hcard := preimg_halfPos_count_le i k g v₀ a_lo wa target hg ht
  have h1 : (((((Finset.Ico a_lo (a_lo + wa)) ×ˢ (Finset.range (2 ^ g))).filter
      (fun p => dest (i + k) g p.2 (halfPos i k v₀ p.1) = target)).card : ℚ) / (2 ^ g : ℚ)) ≤
      preimgRateRat wa g := by
    unfold preimgRateRat M_RING
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hcard
  exact (min_le_min_left 1 h1).trans (preimgRateDyN_sound wa g)

#print axioms halfPos_ne_target_of_k_le_9
#print axioms halfPos_not_isDirectHit_same_layer
#print axioms pairPossibleExact_sound_halfPos
#print axioms pairPossibleExact_sound_direct
#print axioms atomDyN_route_sound
#print axioms preimgRateDyN_route_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExBridge
