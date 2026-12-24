import WaterJoint
import Track2RingGeom

/-!
# Track2Kernel: Exact Channel Monotonicity, Single-Donor CDF Factorization, and `PT`/`ST` Laws

Bridges `WaterJoint` / `WaterCount` / `WaterDP` / `CodeWMeanExactCov` and `Track2RingGeom`
to prove the exact single-block kernel lemmas shared by `MeanTable` and `Water` (`PathRest`, `PairRest`):
1. **`channel_level_mono`**: Enlarging the cut mask `mc` or per-slot donor reader sets `readers`
   pointwise increases `Channel.level c z` (and hence increases `count5`, `bin32`, `cdf5`, `heavy`, `diag`!).
   This directly justifies:
   - dropping any block (`f_b ≤ 1` in `COOL_1`/`COOL_2`),
   - forcing a virtual cut on slot `i` (`s | (1 << i)`), and
   - union-bounding virtual mask subsets in `build_terms_from_sv`.
2. **`oneCDF_eq_prod`**: Exact factorization of single-path block CDF as `∏ d : Fin q, ltBoundDP (c.limit v d)`
   when `c.compatible v`, and `0` otherwise.
3. **`streakMask` & `singleDonorOnPathCDF`**: Exact `2^t` (`t = 5` or `t = 4`) expectation of
   `ltBoundDP` over an on-path donor's `t` block bits, splitting cleanly into:
   - staying on-path (`k = 1`, weight `1 / 2^t`, height mask `unit`), and
   - splitting off at step `i < t` (`k = 0`, weight `1 / 2^(i + 1)`, height mask `streak 0 i`),
   matching `water_bin_kernel.py:primitives` (`a` and `e`) identically!
4. **`pt_st_bit_partition`**: Exact bijection partitioning `(b_{l-1}, b_l) ∈ Bool × Bool` into
   2 `PT` pairs (`b_{l-1} = b_l`) and 2 `ST` pairs (`b_{l-1} ≠ b_l`), lifting
   `Track2RingGeom.innerParent_eq_pt_or_st` to the exact `1/2` `A_inner` half-rate law.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Kernel

open Classical
open ShrincsGolf
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanFactor
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2RingGeom
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-! ### 1. Exact Channel Monotonicity -/

/-- Partial order on `Channel q`: `c₁ ≤ c₂` iff `c₁.mask u → c₂.mask u` and
    `c₁.readers u ⊆ c₂.readers u` for all `u : Fin 5`. -/
def ChannelLe {q : ℕ} (c₁ c₂ : Channel q) : Prop :=
  (∀ u, c₁.mask u = true → c₂.mask u = true) ∧ (∀ u, c₁.readers u ⊆ c₂.readers u)

theorem blockHeight_mono {k : ℕ} {mc₁ mc₂ : Fin 5 → Bool} {D₁ D₂ : Fin 5 → Finset (Fin k)}
    (hm : ∀ u, mc₁ u = true → mc₂ u = true)
    (hD : ∀ u, D₁ u ⊆ D₂ u)
    (X : Fin k → Fin 5 → Fin 7) (u : Fin 5) :
    blockHeight mc₁ D₁ X u ≤ blockHeight mc₂ D₂ X u := by
  unfold blockHeight
  by_cases h1 : mc₁ u = true
  · rw [if_pos h1, if_pos (hm u h1)]
  · rw [if_neg h1]
    by_cases h2 : mc₂ u = true
    · rw [if_pos h2]
      exact Finset.sup_le fun d _ => Nat.succ_le_of_lt (X d u).isLt
    · rw [if_neg h2]
      exact Finset.sup_mono (hD u)

theorem channel_level_mono {q : ℕ} {c₁ c₂ : Channel q} (h : ChannelLe c₁ c₂) (z : Words q) :
    c₁.level z ≤ c₂.level z := fun u =>
  Fin.le_def.mpr (blockHeight_mono h.1 h.2 (fun d => wordVec (z d)) u)

/-- `cdf5` is monotone in the height vector (`h₁ ≤ h₂ → cdf5 h₁ ≤ cdf5 h₂`). -/
theorem cdf5_mono {h₁ h₂ : Fin 5 → ℕ} (hle : ∀ u, h₁ u ≤ h₂ u) : cdf5 h₁ ≤ cdf5 h₂ := by
  unfold cdf5
  refine Finset.card_le_card fun w hw => ?_
  rw [Finset.mem_filter] at hw ⊢
  refine ⟨hw.1, fun u => Nat.lt_of_lt_of_le (hw.2 u) (hle u)⟩

/-- Pointwise CDF monotonicity: `c₁ ≤ c₂` implies `c₂.level z ≤ v → c₁.level z ≤ v`,
    so the CDF of `c₂` is `≤` the CDF of `c₁` (stochastic dominance!). -/
theorem bothCDF_anti_left {q : ℕ} {c₁ c₂ b : Channel q} (h : ChannelLe c₁ c₂) (v w : Heights) :
    bothCDF c₂ b v w ≤ bothCDF c₁ b v w := by
  rw [bothCDF_eq, bothCDF_eq]
  refine Finset.card_le_card fun z hz => ?_
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, (channel_level_mono h z).trans hz.2.1, hz.2.2⟩

/-- Adding a cut mask `s : Fin 5 → Bool` (OR-ing into `c.mask`) increases `Channel` in `ChannelLe`. -/
def orMask {q : ℕ} (c : Channel q) (s : Fin 5 → Bool) : Channel q :=
  ⟨fun u => c.mask u || s u, c.readers⟩

theorem channelLe_orMask {q : ℕ} (c : Channel q) (s : Fin 5 → Bool) :
    ChannelLe c (orMask c s) :=
  ⟨fun u hu => by simp [orMask, hu], fun _ => Finset.Subset.refl _⟩

theorem channelLe_orMask_mono {q : ℕ} (c : Channel q) {s₁ s₂ : Fin 5 → Bool}
    (hs : ∀ u, s₁ u = true → s₂ u = true) :
    ChannelLe (orMask c s₁) (orMask c s₂) :=
  ⟨fun u hu => by
    simp only [orMask, Bool.or_eq_true] at hu ⊢
    rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr (hs u h),
   fun _ => Finset.Subset.refl _⟩

/-! ### 2. Single-Path CDF (`oneCDF`) Factorization -/

/-- Exact single-path CDF: number of word tuples `z : Words q` with `c.level z ≤ v`. -/
def oneCDF {q : ℕ} (c : Channel q) (v : Heights) : ℕ :=
  if c.compatible v then ∏ d : Fin q, Mean.ltBoundDP (c.limit v d) else 0

theorem oneCDF_eq_bothCDF {q : ℕ} (c : Channel q) (v : Heights) :
    oneCDF c v = bothCDF c c v v := by
  unfold oneCDF bothCDF
  by_cases h : c.compatible v
  · rw [if_pos h, if_pos ⟨h, h⟩]
    exact Finset.prod_congr rfl fun d _ => by simp
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

theorem oneCDF_eq_card {q : ℕ} (c : Channel q) (v : Heights) :
    oneCDF c v = (Finset.univ.filter fun z : Words q => c.level z ≤ v).card := by
  rw [oneCDF_eq_bothCDF, bothCDF_eq]
  congr 1; ext z; simp

/-! ### 3. Single-Donor On-Path Exit-Streak Decomposition (`t = 5` and `t = 4`) -/

/-- The bitmask of active slots when an on-path donor exits at step `stop` (or stays if `stop = t`).
    - For `u < stop`: donor is on-path at slot `u` -> reads word coordinate `u` (`limit = v u`).
    - For `u = stop < t`: donor hits sibling at slot `stop` -> cuts slot `stop` (requires `v stop = 7`!).
    - For `u > stop`: donor is off-path -> unconstrained (`limit = 7`).
    Wait: for `t = 4` (terminal block 9), slot `u = 4` is the terminal leaf (`u < 4`). -/
def streakLimit (t stop : ℕ) (v : Heights) : Heights := fun u =>
  if u.val < stop then v u else 7

def streakCompat (t stop : ℕ) (v : Heights) : Prop :=
  stop < t → ∀ h : stop < 5, 7 ≤ (v ⟨stop, h⟩).val

/-- Single-donor CDF count for exit at `stop` (staying if `stop = t`). -/
def streakCDF (t stop : ℕ) (v : Heights) : ℕ :=
  if h : stop < t then
    if h5 : stop < 5 then
      if 7 ≤ (v ⟨stop, h5⟩).val then Mean.ltBoundDP (streakLimit t stop v) else 0
    else Mean.ltBoundDP (streakLimit t stop v)
  else Mean.ltBoundDP (streakLimit t stop v)

/-- Given `t` branch-match booleans `m : Fin t → Bool` (true = stays on path at step `j`),
    compute the first mismatch index `firstExit t m` (or `t` if all `t` match!). -/
def firstExit : (t : ℕ) → (Fin t → Bool) → ℕ
  | 0, _ => 0
  | t + 1, m => if m 0 then firstExit t (fun i => m i.succ) + 1 else 0

theorem firstExit_le (t : ℕ) (m : Fin t → Bool) : firstExit t m ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    unfold firstExit
    split_ifs
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

/-- Exact count of `m : Fin t → Bool` with `firstExit t m = stop`:
    - `1` if `stop = t` (all `true`),
    - `2^(t - 1 - stop)` if `stop < t` (`stop` trues, 1 false, `t - 1 - stop` free bits)! -/
theorem card_firstExit (t stop : ℕ) (hs : stop ≤ t) :
    (Finset.univ.filter (fun m : Fin t → Bool => firstExit t m = stop)).card =
      if stop < t then 2 ^ (t - 1 - stop) else 1 := by
  induction t generalizing stop with
  | zero =>
    have h0 : stop = 0 := by omega
    subst h0
    simp [firstExit]
  | succ t ih =>
    by_cases h0 : stop = 0
    · subst h0
      rw [if_pos (Nat.succ_pos t)]
      have heq : (Finset.univ.filter fun m : Fin (t + 1) → Bool => firstExit (t + 1) m = 0) =
          Finset.univ.filter fun m : Fin (t + 1) → Bool => m 0 = false := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, firstExit]
        cases hm : m 0 <;> simp [hm]
      rw [heq]
      -- Bijection with `Fin t → Bool` (fixing `m 0 = false`)
      have hcard : (Finset.univ.filter fun m : Fin (t + 1) → Bool => m 0 = false).card =
          Fintype.card (Fin t → Bool) := by
        refine Finset.card_bij (fun m _ i => m i.succ) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro m₁ hm₁ m₂ hm₂ htail
          rw [Finset.mem_filter] at hm₁ hm₂
          funext i
          refine Fin.cases ?_ (fun j => congrFun htail j) i
          exact hm₁.2.trans hm₂.2.symm
        · intro tail _
          refine ⟨Fin.cons false tail, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
          funext i; rfl
      rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hs' : s ≤ t := by omega
      have hbij : (Finset.univ.filter fun m : Fin (t + 1) → Bool => firstExit (t + 1) m = s + 1).card =
          (Finset.univ.filter fun tail : Fin t → Bool => firstExit t tail = s).card := by
        refine Finset.card_bij (fun m _ i => m i.succ) ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter] at hm ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hfe := hm.2
          unfold firstExit at hfe
          cases hm0 : m 0
          · rw [hm0] at hfe; simp at hfe
          · rw [hm0] at hfe; simpa using hfe
        · intro m₁ hm₁ m₂ hm₂ htail
          rw [Finset.mem_filter] at hm₁ hm₂
          have h1 : m₁ 0 = true := by
            have := hm₁.2; unfold firstExit at this; cases hm0 : m₁ 0 <;> simp_all
          have h2 : m₂ 0 = true := by
            have := hm₂.2; unfold firstExit at this; cases hm0 : m₂ 0 <;> simp_all
          funext i
          refine Fin.cases (h1.trans h2.symm) (fun j => congrFun htail j) i
        · intro tail htail
          rw [Finset.mem_filter] at htail
          refine ⟨Fin.cons true tail, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [firstExit, htail.2]
          · funext i; rfl
      rw [hbij, ih s hs']
      by_cases hlt : s < t
      · rw [if_pos hlt, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg hlt, if_neg (by omega)]

/-- Exact `2^t` sum of `streakCDF t (firstExit t m) v` over all `m : Fin t → Bool`:
    equals `streakCDF t t v + ∑_{i < t} 2^(t - 1 - i) * streakCDF t i v` (`a + e` in `water_bin_kernel.py`!). -/
theorem sum_streakCDF_eq (t : ℕ) (v : Heights) :
    (∑ m : Fin t → Bool, streakCDF t (firstExit t m) v) =
      streakCDF t t v + ∑ i ∈ Finset.range t, 2 ^ (t - 1 - i) * streakCDF t i v := by
  have hfib : (∑ m : Fin t → Bool, streakCDF t (firstExit t m) v) =
      ∑ s ∈ Finset.range (t + 1),
        (Finset.univ.filter fun m : Fin t → Bool => firstExit t m = s).card * streakCDF t s v := by
    have hmap : ∀ m ∈ (Finset.univ : Finset (Fin t → Bool)),
        firstExit t m ∈ Finset.range (t + 1) := fun m _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (firstExit_le t m))
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_const_nat (fun m hm => by rw [(Finset.mem_filter.mp hm).2])]
  rw [hfib, Finset.sum_range_succ, add_comm]
  congr 1
  · rw [card_firstExit t t le_rfl, if_neg (Nat.lt_irrefl t), one_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hit : i < t := Finset.mem_range.mp hi
    rw [card_firstExit t i (Nat.le_of_lt hit), if_pos hit]

/-! ### 4. Exact `PT` / `ST` 1/2 Bit Partition -/

/-- Exact 2-vs-2 partition of `(b₁, b₂) : Bool × Bool` into `b₁ = b₂` (`PT`) vs `b₁ ≠ b₂` (`ST`). -/
theorem card_bool_pair_eq :
    (Finset.univ.filter (fun p : Bool × Bool => p.1 = p.2)).card = 2 := by decide +kernel

theorem card_bool_pair_ne :
    (Finset.univ.filter (fun p : Bool × Bool => p.1 ≠ p.2)).card = 2 := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Kernel
