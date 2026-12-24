import Track2EventBDP

/-!
# Track2WExDef: Pure-`Nat` `DyN` Weight-Table Primitives (`GOLD v6`)

Ultra-lightweight pure-`Nat` module (zero heavy `CodeWCovFrontier` / `Route` imports -> `< 1.6 GiB` RSS).
Defines exact upward `DyN` evaluators and proves rational upper-bound soundness for all weight primitives
shared by `MeanTable` and `Water` (`GOLD v6` exact `Z/2203Z` parity-interval engine):
1. `preimgRateDyN wa g`: `⌈wa * 2^g / 2203⌉ / 2^g` (`preimg_halfPos_count_le`)
2. `revTotDyN wa g`: `((2^g / 2203) * wa + min wa (2^g % 2203)) / 2^g` (`rev_arc_count_le`)
3. `pairPossibleExact di k1 k2s`: exact `Z/2203Z` parity-interval pair predicate (`Track2ParityDisjoint`)
4. `gapNecN rHi rLo g`: necessary odd-vs-even gap predicate (`Track2EventB.odd_even_gap_ineq`)
5. `rootInitDyN`, `block0InnerInitDyN`, `block1InitDyN`, `wSilDyN`, `wsOnDyN`: exact silent-hit rates!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExDef

open Track2NatDyadic
open Track2EventBDP
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-- Prime ring modulus `2203`. -/
def M_RING : ℕ := 2203

/-- Exact rational `preimgRateRat wa g = ⌈wa * 2^g / 2203⌉ / 2^g`. -/
def preimgRateRat (wa g : ℕ) : ℚ :=
  (((wa * 2 ^ g + M_RING - 1) / M_RING : ℕ) : ℚ) / (2 ^ g : ℚ)

/-- Pure-`Nat` upward `DyN` for `preimgRateRat wa g` (clamped to `1`). -/
def preimgRateDyN (wa g : ℕ) : DyN :=
  let num := (wa * 2 ^ g + M_RING - 1) / M_RING
  let den := 2 ^ g
  if den ≤ num then DyN.one else DyN.ofFracUp num den

theorem preimgRateDyN_sound (wa g : ℕ) :
    min 1 (preimgRateRat wa g) ≤ (preimgRateDyN wa g).toRat := by
  unfold preimgRateDyN preimgRateRat
  dsimp only
  split_ifs with hge
  · rw [DyN.toRat_one]; exact min_le_left _ _
  · refine le_trans (min_le_right _ _) ?_
    simpa using DyN.toRat_ofFracUp (num := (wa * 2 ^ g + M_RING - 1) / M_RING) (den := 2 ^ g) (Nat.two_pow_pos g)

/-- Exact rational `revTotRat wa g = ((2^g / 2203) * wa + min wa (2^g % 2203)) / 2^g`. -/
def revTotRat (wa g : ℕ) : ℚ :=
  ((((2 ^ g / M_RING) * wa + min wa (2 ^ g % M_RING) : ℕ) : ℚ)) / (2 ^ g : ℚ)

/-- Pure-`Nat` upward `DyN` for `revTotRat wa g` (clamped to `1`). -/
def revTotDyN (wa g : ℕ) : DyN :=
  let num := (2 ^ g / M_RING) * wa + min wa (2 ^ g % M_RING)
  let den := 2 ^ g
  if den ≤ num then DyN.one else DyN.ofFracUp num den

theorem revTotDyN_sound (wa g : ℕ) :
    min 1 (revTotRat wa g) ≤ (revTotDyN wa g).toRat := by
  unfold revTotDyN revTotRat
  dsimp only
  split_ifs with hge
  · rw [DyN.toRat_one]; exact min_le_left _ _
  · refine le_trans (min_le_right _ _) ?_
    simpa using DyN.toRat_ofFracUp (num := (2 ^ g / M_RING) * wa + min wa (2 ^ g % M_RING)) (den := 2 ^ g) (Nat.two_pow_pos g)

/-- Witness radius `radShift`: `0 ↦ 0` (direct `k = -1`), `k + 1 ↦ 2^(k+1) - 1`. -/
def radShiftN : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (k + 1) - 1

/-- Necessary odd-vs-even gap test (`Track2EventB.odd_even_gap_ineq`). -/
def gapNecN (rHi rLo g : ℕ) : Bool :=
  Nat.ble (2 * (1101 - rLo) + 2) ((2 * rHi + 3) * (2 ^ g))

/-- Exact `Z/2203Z` parity-interval pair possibility test (`Track2ParityDisjoint`):
    `di = i₂ - i₁ ≥ 1`, `k₁ ∈ 0..9`, `k₂s = 0` (direct `k₂ = -1`) or `k₂s = k₂ + 1` (`k₂ ∈ 0..9`). -/
def pairPossibleExact (di k1 k2s : ℕ) : Bool :=
  let l2Rel := di + (if k2s == 0 then 0 else k2s - 1)
  if k1 == l2Rel then false
  else if k1 < l2Rel then
    let g := l2Rel - k1
    Nat.ble M_RING (2 ^ (k1 + g + 2) + 2 ^ g - 1)
  else
    let g := k1 - l2Rel
    Nat.ble M_RING (2 ^ (k1 + 2) + 2 ^ g - 1)

/-- Exact rational silent-hit init bounds for early departures (`e < 10`). -/
def rootInitRat (j : ℕ) : ℚ :=
  if j ≤ 10 then 0
  else
    let L := 512 * 2 ^ (j - 10)
    (((L + M_RING - 1) / M_RING : ℕ) : ℚ) / (L : ℚ)

def rootInitDyN (j : ℕ) : DyN :=
  if j ≤ 10 then DyN.zero
  else
    let L := 512 * 2 ^ (j - 10)
    DyN.ofFracUp ((L + M_RING - 1) / M_RING) L

theorem rootInitDyN_sound (j : ℕ) : rootInitRat j ≤ (rootInitDyN j).toRat := by
  unfold rootInitRat rootInitDyN
  split_ifs with h
  · simp [DyN.toRat_zero]
  · exact DyN.toRat_ofFracUp (by positivity)

def block0InnerInitRat (j : ℕ) : ℚ :=
  if j ≤ 11 then 0
  else
    let sh := 2 ^ (j - 10)
    (((512 * sh + M_RING - 1) / M_RING : ℕ) : ℚ) / ((480 * sh : ℕ) : ℚ)

def block0InnerInitDyN (j : ℕ) : DyN :=
  if j ≤ 11 then DyN.zero
  else
    let sh := 2 ^ (j - 10)
    DyN.ofFracUp ((512 * sh + M_RING - 1) / M_RING) (480 * sh)

theorem block0InnerInitDyN_sound (j : ℕ) :
    block0InnerInitRat j ≤ (block0InnerInitDyN j).toRat := by
  unfold block0InnerInitRat block0InnerInitDyN
  split_ifs with h
  · simp [DyN.toRat_zero]
  · exact DyN.toRat_ofFracUp (by positivity)

def block1InitRat (j : ℕ) : ℚ :=
  if j ≤ 15 then 0
  else
    let sh := 2 ^ (j - 10)
    (((32 * sh + M_RING - 1) / M_RING : ℕ) : ℚ) / ((31 * sh : ℕ) : ℚ)

def block1InitDyN (j : ℕ) : DyN :=
  if j ≤ 15 then DyN.zero
  else
    let sh := 2 ^ (j - 10)
    DyN.ofFracUp ((32 * sh + M_RING - 1) / M_RING) (31 * sh)

theorem block1InitDyN_sound (j : ℕ) :
    block1InitRat j ≤ (block1InitDyN j).toRat := by
  unfold block1InitRat block1InitDyN
  split_ifs with h
  · simp [DyN.toRat_zero]
  · exact DyN.toRat_ofFracUp (by positivity)

/-- Exact rational atom probability `⌈2^g / 2203⌉ / 2^g` (`1` for `g = 0`). -/
def atomRatN (g : ℕ) : ℚ :=
  if g = 0 then 1 else (((2 ^ g + M_RING - 1) / M_RING : ℕ) : ℚ) / (2 ^ g : ℚ)

theorem atomDyN_sound_all (g : ℕ) : atomRatN g ≤ (atomDyN g).toRat := by
  unfold atomRatN
  split_ifs with h0
  · subst h0; simp [atomDyN, DyN.toRat_one]
  · exact atomDyN_sound g (by omega)

/-- Exact silent-hit rate `wSilRat b gCoh L1` for cohort `gCoh ∈ {0: age 1, 1: age 2, 2: age ≥ 3}`
    at block `b ∈ 1..9`, calendar layer `L1 ∈ 10..48`! -/
def wSilSingleRat (e L1 : ℕ) : ℚ :=
  if e = 0 then rootInitRat L1
  else if e < 5 then block0InnerInitRat L1
  else if e < 10 then block1InitRat L1
  else if L1 ≤ e + 10 then 0
  else atomRatN (L1 - (e + 1))

def wSilSingleDyN (e L1 : ℕ) : DyN :=
  if e = 0 then rootInitDyN L1
  else if e < 5 then block0InnerInitDyN L1
  else if e < 10 then block1InitDyN L1
  else if L1 ≤ e + 10 then DyN.zero
  else atomDyN (L1 - (e + 1))

theorem wSilSingleDyN_sound (e L1 : ℕ) : wSilSingleRat e L1 ≤ (wSilSingleDyN e L1).toRat := by
  unfold wSilSingleRat wSilSingleDyN
  split_ifs
  · exact rootInitDyN_sound L1
  · exact block0InnerInitDyN_sound L1
  · exact block1InitDyN_sound L1
  · simp [DyN.toRat_zero]
  · exact atomDyN_sound_all _

/-- Maximum of `f e` over `e ∈ [lo, hi]` (inclusive, `0` if `hi < lo`). -/
def maxRangeRat (lo hi : ℕ) (f : ℕ → ℚ) : ℚ :=
  if hi < lo then 0
  else (List.range (hi - lo + 1)).foldl (fun acc d => max acc (f (lo + d))) 0

def maxRangeDyN (lo hi : ℕ) (f : ℕ → DyN) : DyN :=
  if hi < lo then DyN.zero
  else (List.range (hi - lo + 1)).foldl (fun acc d => DyN.maxUp acc (f (lo + d))) DyN.zero

private theorem foldl_max_le {α : Type} (xs : List α) (f : α → ℚ) (g : α → DyN)
    (hfg : ∀ x ∈ xs, f x ≤ (g x).toRat) (accR : ℚ) (accD : DyN) (hacc : accR ≤ accD.toRat) :
    xs.foldl (fun a x => max a (f x)) accR ≤ (xs.foldl (fun a x => DyN.maxUp a (g x)) accD).toRat := by
  induction xs generalizing accR accD with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih (fun y hy => hfg y (List.mem_cons_of_mem x hy)) _ _ ?_
    exact le_trans (max_le_max hacc (hfg x List.mem_cons_self)) (DyN.toRat_maxUp _ _)

theorem maxRangeDyN_sound (lo hi : ℕ) (f : ℕ → ℚ) (g : ℕ → DyN)
    (hfg : ∀ e, lo ≤ e → e ≤ hi → f e ≤ (g e).toRat) :
    maxRangeRat lo hi f ≤ (maxRangeDyN lo hi g).toRat := by
  unfold maxRangeRat maxRangeDyN
  split_ifs with hlt
  · simp [DyN.toRat_zero]
  · refine foldl_max_le _ _ _ ?_ 0 DyN.zero (by simp [DyN.toRat_zero])
    intro d hd
    rw [List.mem_range] at hd
    exact hfg (lo + d) (by omega) (by omega)

#print axioms preimgRateDyN_sound
#print axioms revTotDyN_sound
#print axioms rootInitDyN_sound
#print axioms block0InnerInitDyN_sound
#print axioms block1InitDyN_sound
#print axioms wSilSingleDyN_sound
#print axioms maxRangeDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2WExDef
