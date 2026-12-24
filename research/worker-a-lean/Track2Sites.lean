import RingWindows

/-!
# Track2Sites: Universal Deterministic Ring Site-Count Bound (`sites_card_le_siteBound`)

Proves for EVERY donor family `S ⊆ B` (`B.card ≤ q`) and EVERY ring layer `10 ≤ i ≤ 49`:
  `(sites S i).card ≤ siteBound q i`
where `siteBound q i` matches `water_windows.py:sites(q)[i]` bit-for-bit via
`Spread.terminal`, `Spread.back`, and `Spread.spread_wide`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Sites

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread

set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

/-- One `(n, j)` refinement step of `water_windows.py:sites(q)` using `Spread.spread_wide`. -/
def siteRefineJ (q n k_next : ℕ) : ℕ → ℕ → ℕ
  | 0, best =>
    let pow_n := 2 ^ n
    if k_next < pow_n then min best ((pow_n * (n * q)) / (pow_n - k_next)) else best
  | j + 1, best =>
    let best' := siteRefineJ q n k_next j best
    let pow_n := 2 ^ n
    let sub := k_next + (2 ^ (j + 1) - 1) * q
    if sub < pow_n then
      min best' ((pow_n * ((n - (j + 1)) * q)) / (pow_n - sub))
    else best'

/-- Sweep `n = 1 .. nMax` using precomputed suffix list `acc` (head = `i + 1`). -/
def siteRefineN (q : ℕ) (acc : List ℕ) : ℕ → ℕ → ℕ
  | 0, best => best
  | n + 1, best =>
    let best' := siteRefineN q acc n best
    let k_next := acc.getD n RING_M
    siteRefineJ q (n + 1) k_next (n + 1) best'

/-- Build `[siteBound q i, siteBound q (i+1), ..., siteBound q 49]` bottom-up (`rem = 49 - i`). -/
def siteBoundList (q : ℕ) : ℕ → List ℕ
  | 0 => [min RING_M q]
  | rem + 1 =>
    let acc := siteBoundList q rem
    let prev := acc.getD 0 RING_M
    let init := min RING_M (prev + q)
    let nMax := min 11 (rem + 1)
    let val := siteRefineN q acc nMax init
    val :: acc

/-- Exact executable deterministic upper bound on `(sites S i).card` for `10 ≤ i ≤ 49`. -/
def siteBound (q i : ℕ) : ℕ :=
  if i ≤ 49 then (siteBoundList q (49 - i)).getD 0 RING_M else RING_M

theorem siteBoundList_getD_succ (q rem k : ℕ) :
    (siteBoundList q (rem + 1)).getD (k + 1) RING_M = (siteBoundList q rem).getD k RING_M :=
  rfl

private theorem card_le_of_spread_wide {S : Set Route} (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)
    {q i n j k_next : ℕ} (hi : 10 ≤ i) (hu : i + n ≤ 49) (hn : n ≤ 11) (hj : j ≤ n)
    (hq : B.card ≤ q) (hk : (sites S (i + n)).card ≤ k_next)
    (hsub : k_next + (2 ^ j - 1) * q < 2 ^ n) :
    (sites S i).card ≤ (2 ^ n * ((n - j) * q)) / (2 ^ n - (k_next + (2 ^ j - 1) * q)) := by
  have hd : n - j + j = n := Nat.sub_add_cancel hj
  have hsw := spread_wide B hs hi (by omega : i + (n - j) + j ≤ 49) (by omega : n - j + j ≤ 11)
  rw [hd] at hsw
  have harr : (arrival B S (i + (n - j)) j).card ≤ k_next + (2 ^ j - 1) * q := by
    have h1 := arrival_size B S (i + (n - j)) j
    rw [show i + (n - j) + j = i + n by omega] at h1
    exact h1.trans (Nat.add_le_add hk (Nat.mul_le_mul_left _ hq))
  have h2 : 2 ^ n * (sites S i).card ≤
      (sites S i).card * (k_next + (2 ^ j - 1) * q) + 2 ^ n * ((n - j) * q) :=
    hsw.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ harr)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)))
  have hmul : (2 ^ n - (k_next + (2 ^ j - 1) * q)) * (sites S i).card ≤ 2 ^ n * ((n - j) * q) := by
    rw [Nat.sub_mul, Nat.mul_comm (k_next + (2 ^ j - 1) * q)]
    omega
  rw [Nat.mul_comm] at hmul
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hsub)).mpr hmul

private theorem card_le_siteRefineJ {S : Set Route} (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)
    {q i n k_next : ℕ} (hi : 10 ≤ i) (hu : i + n ≤ 49) (hn : n ≤ 11)
    (hq : B.card ≤ q) (hk : (sites S (i + n)).card ≤ k_next)
    (j : ℕ) (hj : j ≤ n) (best : ℕ) (hbest : (sites S i).card ≤ best) :
    (sites S i).card ≤ siteRefineJ q n k_next j best := by
  induction j with
  | zero =>
    unfold siteRefineJ
    dsimp only
    split_ifs with hlt
    · refine le_min hbest ?_
      have h0 := card_le_of_spread_wide B hs hi hu hn (Nat.zero_le n) hq hk
        (by simpa using hlt)
      simpa using h0
    · exact hbest
  | succ j ih =>
    unfold siteRefineJ
    dsimp only
    have hprev := ih (by omega)
    split_ifs with hlt
    · exact le_min hprev (card_le_of_spread_wide B hs hi hu hn hj hq hk hlt)
    · exact hprev

private theorem card_le_siteRefineN {S : Set Route} (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)
    {q rem : ℕ} (hr : rem + 1 ≤ 39) (hq : B.card ≤ q)
    (hacc : ∀ k ≤ rem, (sites S (49 - rem + k)).card ≤ (siteBoundList q rem).getD k RING_M)
    (n : ℕ) (hn1 : n ≤ 11) (hn2 : n ≤ rem + 1) (best : ℕ)
    (hbest : (sites S (49 - (rem + 1))).card ≤ best) :
    (sites S (49 - (rem + 1))).card ≤ siteRefineN q (siteBoundList q rem) n best := by
  induction n with
  | zero => exact hbest
  | succ n ih =>
    unfold siteRefineN
    dsimp only
    have hprev := ih (by omega) (by omega)
    have hk : (sites S (49 - (rem + 1) + (n + 1))).card ≤ (siteBoundList q rem).getD n RING_M := by
      have h1 := hacc n (by omega)
      rwa [show 49 - rem + n = 49 - (rem + 1) + (n + 1) by omega] at h1
    exact card_le_siteRefineJ B hs (by omega) (by omega) hn1 hq hk (n + 1) le_rfl _ hprev

private theorem sites_card_le_list {S : Set Route} (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)
    {q : ℕ} (hq : B.card ≤ q) :
    ∀ rem ≤ 39, ∀ k ≤ rem,
      (sites S (49 - rem + k)).card ≤ (siteBoundList q rem).getD k RING_M := by
  intro rem
  induction rem with
  | zero =>
    intro _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.sub_zero, add_zero, siteBoundList, List.getD_cons_zero]
    refine le_min ?_ ((Spread.terminal B hs).trans hq)
    exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_range])
  | succ rem ih =>
    intro hr k hk
    cases k with
    | zero =>
      simp only [add_zero, siteBoundList, List.getD_cons_zero]
      have hacc := ih (by omega)
      have hprev : (sites S (49 - (rem + 1) + 1)).card ≤ (siteBoundList q rem).getD 0 RING_M := by
        have h0 := hacc 0 (Nat.zero_le rem)
        rwa [show 49 - rem + 0 = 49 - (rem + 1) + 1 by omega] at h0
      have hinit : (sites S (49 - (rem + 1))).card ≤
          min RING_M ((siteBoundList q rem).getD 0 RING_M + q) := by
        refine le_min ((Finset.card_filter_le _ _).trans (by simp [Finset.card_range])) ?_
        have hb := Spread.back B hs (by omega : 10 ≤ 49 - (rem + 1)) (by omega : 49 - (rem + 1) < 49)
        exact hb.trans (Nat.add_le_add hprev hq)
      exact card_le_siteRefineN B hs hr hq hacc (min 11 (rem + 1))
        (Nat.min_le_left _ _) (Nat.min_le_right _ _) _ hinit
    | succ k =>
      rw [siteBoundList_getD_succ]
      have h1 := ih (by omega) k (by omega)
      rwa [show 49 - rem + k = 49 - (rem + 1) + (k + 1) by omega] at h1

/-- **Main Deterministic Ring Site-Count Theorem**:
    For any `S ⊆ B` with `B.card ≤ q` and any `10 ≤ i ≤ 49`, `(sites S i).card ≤ siteBound q i`. -/
theorem sites_card_le_siteBound {S : Set Route} (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)
    {q i : ℕ} (hq : B.card ≤ q) (hi : 10 ≤ i) (hu : i ≤ 49) :
    (sites S i).card ≤ siteBound q i := by
  have h := sites_card_le_list B hs hq (49 - i) (by omega) 0 (Nat.zero_le _)
  rw [show 49 - (49 - i) + 0 = i by omega] at h
  simpa only [siteBound, hu, ↓reduceIte] using h

/-- Exact sanity check matching `water_windows.py:sites(11)` (`[11, 79, 83, 83, 83]`). -/
theorem siteBound_11_check :
    siteBound 11 49 = 11 ∧ siteBound 11 38 = 79 ∧ siteBound 11 27 = 83 ∧
    siteBound 11 16 = 83 ∧ siteBound 11 10 = 83 := by
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Sites
