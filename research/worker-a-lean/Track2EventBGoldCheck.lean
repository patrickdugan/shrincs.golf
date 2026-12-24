import Track2WExFrSound

/-!
# Track2EventBGoldCheck: Pure-`Nat` `DyN` Verifier Primitives for Calendar-Block `GOLD` Event B (`Water` & `MeanTable`)

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` / `CodeWCovFrontier` imports).
Provides kernel-fast pure-`Nat` `DyN` verification primitives and their exact rational soundness proofs:
1. `siteBoundN`: pure-`Nat` mirror of `Track2Sites.siteBound` (proved equal by `rfl` in `Track2EventBGoldSound`).
2. `poissonBinomUpN` & `poissonBinomUpN_sound` (plus `binomUpN_sound`): exact upward `DyN` Poisson-Binomial
   PMF with tail absorption at `maxU`, proved directly by induction on the donor list!
3. `tailMonotonizeN`, `tailBinsToPmfN`, & `tailBinsToPmfN_sound`: exact 1D Abel-summation + `subUp`
   soundness for grouped bins (`V3_BINS = {0, 2, 4, 8, 80}`, `U1_BINS = {0, 1, 2, 3, 4, 6, 8, 12, 16, 80}`).
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldCheck

open Track2NatDyadic
open Track2EventBDP
open Track2CoolTrans
open Track2WExDef
open Track2EventBGold
open Track2WExTable
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Pure-`Nat` `siteBoundN` (exact mirror of `Track2Sites.siteBound`) -/

def RING_M_N : ℕ := 2203

def siteRefineJN (q n k_next : ℕ) : ℕ → ℕ → ℕ
  | 0, best =>
    let pow_n := 2 ^ n
    if k_next < pow_n then min best ((pow_n * (n * q)) / (pow_n - k_next)) else best
  | j + 1, best =>
    let best' := siteRefineJN q n k_next j best
    let pow_n := 2 ^ n
    let sub := k_next + (2 ^ (j + 1) - 1) * q
    if sub < pow_n then
      min best' ((pow_n * ((n - (j + 1)) * q)) / (pow_n - sub))
    else best'

def siteRefineNN (q : ℕ) (acc : List ℕ) : ℕ → ℕ → ℕ
  | 0, best => best
  | n + 1, best =>
    let best' := siteRefineNN q acc n best
    let k_next := acc.getD n RING_M_N
    siteRefineJN q (n + 1) k_next (n + 1) best'

def siteBoundListN (q : ℕ) : ℕ → List ℕ
  | 0 => [min RING_M_N q]
  | rem + 1 =>
    let acc := siteBoundListN q rem
    let prev := acc.getD 0 RING_M_N
    let init := min RING_M_N (prev + q)
    let nMax := min 11 (rem + 1)
    let val := siteRefineNN q acc nMax init
    val :: acc

def siteBoundN (q i : ℕ) : ℕ :=
  if i ≤ 49 then (siteBoundListN q (49 - i)).getD 0 RING_M_N else RING_M_N

/-! ### 2. Exact Upward `DyN` Poisson-Binomial with Tail Absorption (`poissonBinomUpN`) -/

/-- Exact rational Poisson-Binomial expectation of `f (min maxU (base + U))` over independent
    Bernoulli probabilities `ps : List ℚ`. -/
def pbExpect (maxU : ℕ) (f : ℕ → ℚ) : List ℚ → ℕ → ℚ
  | [], base => f (min maxU base)
  | p :: ps, base => (1 - p) * pbExpect maxU f ps base + p * pbExpect maxU f ps (base + 1)

theorem pbExpect_min (maxU : ℕ) (f : ℕ → ℚ) :
    ∀ (ps : List ℚ) (base : ℕ), pbExpect maxU f ps (min maxU base) = pbExpect maxU f ps base
  | [], base => by simp [pbExpect]
  | p :: ps, base => by
    simp only [pbExpect]
    have h0 := pbExpect_min maxU f ps base
    have h1 : pbExpect maxU f ps (min maxU base + 1) = pbExpect maxU f ps (base + 1) := by
      rw [← pbExpect_min maxU f ps (min maxU base + 1), ← pbExpect_min maxU f ps (base + 1)]
      congr 1; omega
    rw [h0, h1]

theorem pbExpect_nonneg {maxU : ℕ} {f : ℕ → ℚ} (hf : ∀ u ≤ maxU, 0 ≤ f u)
    {ps : List ℚ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (base : ℕ) :
    0 ≤ pbExpect maxU f ps base := by
  induction ps generalizing base with
  | nil => exact hf _ (Nat.min_le_left maxU base)
  | cons p ps ih =>
    have hp := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
    simp only [pbExpect]
    have h1 : 0 ≤ (1 - p) * pbExpect maxU f ps base := mul_nonneg (by linarith) (ih hps' base)
    have h2 : 0 ≤ p * pbExpect maxU f ps (base + 1) := mul_nonneg hp.1 (ih hps' (base + 1))
    linarith

theorem pbExpect_mono_base {maxU : ℕ} {f : ℕ → ℚ} (hf : Monotone f)
    {ps : List ℚ} (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    Monotone (pbExpect maxU f ps) := by
  induction ps with
  | nil =>
    intro a b hab
    exact hf (by omega : min maxU a ≤ min maxU b)
  | cons p ps ih =>
    have hp := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hmono := ih hps'
    intro a b hab
    simp only [pbExpect]
    have h1 : (1 - p) * pbExpect maxU f ps a ≤ (1 - p) * pbExpect maxU f ps b :=
      mul_le_mul_of_nonneg_left (hmono hab) (by linarith)
    have h2 : p * pbExpect maxU f ps (a + 1) ≤ p * pbExpect maxU f ps (b + 1) :=
      mul_le_mul_of_nonneg_left (hmono (Nat.add_le_add_right hab 1)) hp.1
    linarith

/-- Monotonicity of `pbExpect` in probability upper bounds (`pᵢ ≤ qᵢ`). -/
theorem pbExpect_mono_probs {maxU : ℕ} {f : ℕ → ℚ} (hf : Monotone f) :
    ∀ {ps qs : List ℚ},
      ps.length = qs.length →
      (∀ i (h1 : i < ps.length) (h2 : i < qs.length), 0 ≤ ps[i] ∧ ps[i] ≤ qs[i] ∧ qs[i] ≤ 1) →
      ∀ base, pbExpect maxU f ps base ≤ pbExpect maxU f qs base
  | [], [], _, _, _ => le_rfl
  | p :: ps, q :: qs, hlen, hbd, base => by
    simp only [pbExpect]
    have h0 := hbd 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have htail : ∀ i (h1 : i < ps.length) (h2 : i < qs.length),
        0 ≤ ps[i] ∧ ps[i] ≤ qs[i] ∧ qs[i] ≤ 1 := fun i h1 h2 => by
      have hi := hbd (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
      simpa only [List.getElem_cons_succ] using hi
    have hq_ok : ∀ r ∈ qs, 0 ≤ r ∧ r ≤ 1 := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hlen' : ps.length = qs.length := by simpa using hlen
      have h := htail i (by omega) hi
      exact ⟨le_trans h.1 h.2.1, h.2.2⟩
    have hrec0 := pbExpect_mono_probs (maxU := maxU) hf (by simpa using hlen) htail base
    have hrec1 := pbExpect_mono_probs (maxU := maxU) hf (by simpa using hlen) htail (base + 1)
    have hmono := pbExpect_mono_base (maxU := maxU) hf hq_ok (Nat.le_succ base)
    have hstep1 :
        (1 - p) * pbExpect maxU f ps base + p * pbExpect maxU f ps (base + 1) ≤
        (1 - p) * pbExpect maxU f qs base + p * pbExpect maxU f qs (base + 1) := by
      have hp1 : 0 ≤ 1 - p := by linarith
      linarith [mul_le_mul_of_nonneg_left hrec0 hp1, mul_le_mul_of_nonneg_left hrec1 h0.1]
    have hstep2 :
        (1 - p) * pbExpect maxU f qs base + p * pbExpect maxU f qs (base + 1) ≤
        (1 - q) * pbExpect maxU f qs base + q * pbExpect maxU f qs (base + 1) := by
      have hdiff : 0 ≤ (q - p) * (pbExpect maxU f qs (base + 1) - pbExpect maxU f qs base) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    exact le_trans hstep1 hstep2

/-- Single upward `DyN` Bernoulli convolution step on a length-`(maxU + 1)` PMF list with absorption at `maxU`. -/
def pbStepDyN (maxU : ℕ) (pUp : DyN) (pmf : List DyN) : List DyN :=
  let p := clamp1DyN pUp
  if maxU = 0 ∨ p.m = 0 then pmf
  else
    let q := oneMinusUp p
    List.ofFn fun u : Fin (maxU + 1) =>
      if u.val = 0 then
        DyN.mulUp q (pmf.getD 0 DyN.zero)
      else if u.val = maxU then
        DyN.addUp (pmf.getD maxU DyN.zero) (DyN.mulUp p (pmf.getD (maxU - 1) DyN.zero))
      else
        DyN.addUp (DyN.mulUp q (pmf.getD u.val DyN.zero)) (DyN.mulUp p (pmf.getD (u.val - 1) DyN.zero))

/-- Upward `DyN` Poisson-Binomial PMF of length `maxU + 1` with tail absorption at `maxU`. -/
def poissonBinomUpN (maxU : ℕ) (ps : List DyN) : List DyN :=
  let init : List DyN := DyN.one :: List.replicate maxU DyN.zero
  ps.foldl (fun pmf p => pbStepDyN maxU p pmf) init

/-- Upward `DyN` Binomial PMF (`cnt` identical trials with cap `pUp`) of length `maxU + 1`. -/
def binomUpN (cnt : ℕ) (pUp : DyN) (maxU : ℕ) : List DyN :=
  poissonBinomUpN maxU (List.replicate cnt pUp)

private theorem getD_ofFn_dyN {n i : ℕ} (f : Fin n → DyN) (hi : i < n) :
    (List.ofFn f).getD i DyN.zero = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Key one-step dominance: for any nonnegative `g : ℕ → ℚ`, `pbStepDyN` dominates the
    exact rational Bernoulli shift `(1 - p) * g(u) + p * g(min maxU (u + 1))`. -/
theorem pbStepDyN_sound {maxU : ℕ} (pUp : DyN) (pmf : List DyN)
    {g : ℕ → ℚ} (hg0 : ∀ u ≤ maxU, 0 ≤ g u) :
    let p := (clamp1DyN pUp).toRat
    (∑ u ∈ Finset.range (maxU + 1),
        (pmf.getD u DyN.zero).toRat * ((1 - p) * g u + p * g (min maxU (u + 1)))) ≤
      ∑ u ∈ Finset.range (maxU + 1),
        ((pbStepDyN maxU pUp pmf).getD u DyN.zero).toRat * g u := by
  intro p
  have hp0 : 0 ≤ p := DyN.toRat_nonneg _
  have hp1 : p ≤ 1 := by dsimp only [p]; rw [toRat_clamp1DyN]; exact min_le_right _ _
  unfold pbStepDyN
  dsimp only
  by_cases htriv : maxU = 0 ∨ (clamp1DyN pUp).m = 0
  · rw [if_pos htriv]
    rcases htriv with rfl | hm0
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      rw [show min 0 (0 + 1) = 0 by omega]
      linarith
    · have hpz : p = 0 := by dsimp only [p]; simp [DyN.toRat, hm0]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [hpz]; ring_nf; exact le_rfl
  · rw [if_neg htriv]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => htriv (Or.inl h))
    have hq_ge : 1 - p ≤ (oneMinusUp (clamp1DyN pUp)).toRat := toRat_oneMinusUp _
    -- Rewrite LHS by splitting the `p`-sum into `u < m + 1` (shifted to `v = u + 1`) and `u = m + 1`!
    have hlhs :
        (∑ u ∈ Finset.range (m + 1 + 1),
            (pmf.getD u DyN.zero).toRat * ((1 - p) * g u + p * g (min (m + 1) (u + 1)))) =
        (pmf.getD 0 DyN.zero).toRat * (1 - p) * g 0 +
        (∑ v ∈ Finset.range m,
            ((pmf.getD (v + 1) DyN.zero).toRat * (1 - p) + (pmf.getD v DyN.zero).toRat * p) * g (v + 1)) +
        ((pmf.getD (m + 1) DyN.zero).toRat + (pmf.getD m DyN.zero).toRat * p) * g (m + 1) := by
      have hsplit :
          (∑ u ∈ Finset.range (m + 1 + 1),
              (pmf.getD u DyN.zero).toRat * ((1 - p) * g u + p * g (min (m + 1) (u + 1)))) =
          (∑ u ∈ Finset.range (m + 1 + 1), (pmf.getD u DyN.zero).toRat * (1 - p) * g u) +
          (∑ u ∈ Finset.range (m + 1 + 1), (pmf.getD u DyN.zero).toRat * p * g (min (m + 1) (u + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hsplit]
      -- Peel `u = m + 1` off both sums, and `u = 0` off the first, `u = m` off the second!
      rw [Finset.sum_range_succ (fun u => (pmf.getD u DyN.zero).toRat * (1 - p) * g u)]
      rw [Finset.sum_range_succ' (fun u => (pmf.getD u DyN.zero).toRat * (1 - p) * g u)]
      rw [Finset.sum_range_succ (fun u => (pmf.getD u DyN.zero).toRat * p * g (min (m + 1) (u + 1)))]
      rw [Finset.sum_range_succ (fun u => (pmf.getD u DyN.zero).toRat * p * g (min (m + 1) (u + 1)))]
      have hm1 : min (m + 1) (m + 1 + 1) = m + 1 := by omega
      have hm0 : min (m + 1) (m + 1) = m + 1 := Nat.min_self _
      rw [hm1, hm0]
      have hmid :
          (∑ v ∈ Finset.range m, (pmf.getD (v + 1) DyN.zero).toRat * (1 - p) * g (v + 1)) +
          (∑ v ∈ Finset.range m, (pmf.getD v DyN.zero).toRat * p * g (min (m + 1) (v + 1))) =
          ∑ v ∈ Finset.range m,
            ((pmf.getD (v + 1) DyN.zero).toRat * (1 - p) + (pmf.getD v DyN.zero).toRat * p) * g (v + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hlt : v < m := Finset.mem_range.mp hv
        rw [show min (m + 1) (v + 1) = v + 1 by omega]
        ring
      linarith
    -- Match RHS by peeling `u = m + 1` and `u = 0` off `Finset.range (m + 1 + 1)`!
    let fOut : Fin (m + 1 + 1) → DyN := fun u =>
      if u.val = 0 then DyN.mulUp (oneMinusUp (clamp1DyN pUp)) (pmf.getD 0 DyN.zero)
      else if u.val = m + 1 then
        DyN.addUp (pmf.getD (m + 1) DyN.zero) (DyN.mulUp (clamp1DyN pUp) (pmf.getD (m + 1 - 1) DyN.zero))
      else
        DyN.addUp (DyN.mulUp (oneMinusUp (clamp1DyN pUp)) (pmf.getD u.val DyN.zero))
                  (DyN.mulUp (clamp1DyN pUp) (pmf.getD (u.val - 1) DyN.zero))
    have hrhs :
        (∑ u ∈ Finset.range (m + 1 + 1), ((List.ofFn fOut).getD u DyN.zero).toRat * g u) =
        (fOut ⟨0, by omega⟩).toRat * g 0 +
        (∑ v ∈ Finset.range m, ((List.ofFn fOut).getD (v + 1) DyN.zero).toRat * g (v + 1)) +
        (fOut ⟨m + 1, by omega⟩).toRat * g (m + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ',
          getD_ofFn_dyN fOut (by omega : m + 1 < m + 1 + 1),
          getD_ofFn_dyN fOut (by omega : 0 < m + 1 + 1)]
      ring
    rw [hlhs]
    change _ ≤ ∑ u ∈ Finset.range (m + 1 + 1), ((List.ofFn fOut).getD u DyN.zero).toRat * g u
    rw [hrhs]
    -- Compare the 3 pieces term-by-term!
    have h0 : (pmf.getD 0 DyN.zero).toRat * (1 - p) * g 0 ≤ (fOut ⟨0, by omega⟩).toRat * g 0 := by
      refine mul_le_mul_of_nonneg_right ?_ (hg0 0 (Nat.zero_le _))
      dsimp only [fOut]
      rw [if_pos rfl]
      refine le_trans ?_ (DyN.toRat_mulUp _ _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hq_ge (DyN.toRat_nonneg _)
    have hlast :
        ((pmf.getD (m + 1) DyN.zero).toRat + (pmf.getD m DyN.zero).toRat * p) * g (m + 1) ≤
        (fOut ⟨m + 1, by omega⟩).toRat * g (m + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (hg0 (m + 1) le_rfl)
      dsimp only [fOut]
      rw [if_neg (by omega), if_pos rfl, Nat.add_sub_cancel]
      refine le_trans ?_ (DyN.toRat_addUp _ _)
      have hmul : (pmf.getD m DyN.zero).toRat * p ≤ (DyN.mulUp (clamp1DyN pUp) (pmf.getD m DyN.zero)).toRat := by
        rw [mul_comm]; exact DyN.toRat_mulUp _ _
      linarith
    have hmid :
        (∑ v ∈ Finset.range m,
            ((pmf.getD (v + 1) DyN.zero).toRat * (1 - p) + (pmf.getD v DyN.zero).toRat * p) * g (v + 1)) ≤
        ∑ v ∈ Finset.range m, ((List.ofFn fOut).getD (v + 1) DyN.zero).toRat * g (v + 1) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hlt : v < m := Finset.mem_range.mp hv
      rw [getD_ofFn_dyN fOut (by omega : v + 1 < m + 1 + 1)]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 (v + 1) (by omega))
      dsimp only [fOut]
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
      refine le_trans ?_ (DyN.toRat_addUp _ _)
      have h1 : (pmf.getD (v + 1) DyN.zero).toRat * (1 - p) ≤
          (DyN.mulUp (oneMinusUp (clamp1DyN pUp)) (pmf.getD (v + 1) DyN.zero)).toRat := by
        refine le_trans ?_ (DyN.toRat_mulUp _ _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hq_ge (DyN.toRat_nonneg _)
      have h2 : (pmf.getD v DyN.zero).toRat * p ≤
          (DyN.mulUp (clamp1DyN pUp) (pmf.getD v DyN.zero)).toRat := by
        rw [mul_comm]; exact DyN.toRat_mulUp _ _
      linarith
    linarith

private theorem pbExpect_foldl_le {maxU : ℕ} {f : ℕ → ℚ} (hf0 : ∀ u ≤ maxU, 0 ≤ f u) :
    ∀ (ps : List DyN) (pmf : List DyN),
      (∑ u ∈ Finset.range (maxU + 1),
          (pmf.getD u DyN.zero).toRat * pbExpect maxU f (ps.map fun d => (clamp1DyN d).toRat) u) ≤
        ∑ u ∈ Finset.range (maxU + 1),
          ((ps.foldl (fun a p => pbStepDyN maxU p a) pmf).getD u DyN.zero).toRat * f u
  | [], pmf => by
    refine Finset.sum_le_sum fun u hu => ?_
    have hle : u ≤ maxU := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    simp only [List.map_nil, pbExpect, List.foldl_nil, Nat.min_eq_right hle, le_rfl]
  | p :: ps, pmf => by
    simp only [List.map_cons, pbExpect, List.foldl_cons]
    let g : ℕ → ℚ := fun u => pbExpect maxU f (ps.map fun d => (clamp1DyN d).toRat) u
    have hps_ok : ∀ q ∈ ps.map (fun d => (clamp1DyN d).toRat), 0 ≤ q ∧ q ≤ 1 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨d, _, rfl⟩
      exact ⟨DyN.toRat_nonneg _, by rw [toRat_clamp1DyN]; exact min_le_right _ _⟩
    have hg0 : ∀ u ≤ maxU, 0 ≤ g u := fun u _ => pbExpect_nonneg hf0 hps_ok u
    have hrewrite :
        (∑ u ∈ Finset.range (maxU + 1),
            (pmf.getD u DyN.zero).toRat * ((1 - (clamp1DyN p).toRat) * g u + (clamp1DyN p).toRat * g (u + 1))) =
        ∑ u ∈ Finset.range (maxU + 1),
            (pmf.getD u DyN.zero).toRat * ((1 - (clamp1DyN p).toRat) * g u + (clamp1DyN p).toRat * g (min maxU (u + 1))) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [g]
      rw [pbExpect_min]
    rw [show (∑ u ∈ Finset.range (maxU + 1),
            (pmf.getD u DyN.zero).toRat *
              ((1 - (clamp1DyN p).toRat) * pbExpect maxU f (ps.map fun d => (clamp1DyN d).toRat) u +
               (clamp1DyN p).toRat * pbExpect maxU f (ps.map fun d => (clamp1DyN d).toRat) (u + 1))) =
            ∑ u ∈ Finset.range (maxU + 1),
            (pmf.getD u DyN.zero).toRat * ((1 - (clamp1DyN p).toRat) * g u + (clamp1DyN p).toRat * g (u + 1)) from rfl,
        hrewrite]
    exact le_trans (pbStepDyN_sound p pmf hg0) (pbExpect_foldl_le hf0 ps (pbStepDyN maxU p pmf))

/-- **Main Upward `DyN` Poisson-Binomial Soundness Theorem**:
    For ANY true probabilities `psRat` bounded by `psDyN` (`0 ≤ psRat[i] ≤ min 1 psDyN[i]`) and ANY
    monotone nonnegative `f : ℕ → ℚ`, the exact expectation `pbExpect maxU f psRat 0` is bounded above by
    `∑_{u ≤ maxU} (poissonBinomUpN maxU psDyN)[u].toRat * f u`! -/
theorem poissonBinomUpN_sound {maxU : ℕ} {f : ℕ → ℚ}
    (hf0 : ∀ u ≤ maxU, 0 ≤ f u) (hf : Monotone f)
    {psRat : List ℚ} {psDyN : List DyN}
    (hlen : psRat.length = psDyN.length)
    (hbd : ∀ i (h1 : i < psRat.length) (h2 : i < psDyN.length),
      0 ≤ psRat[i] ∧ psRat[i] ≤ psDyN[i].toRat ∧ psRat[i] ≤ 1) :
    pbExpect maxU f psRat 0 ≤
      ∑ u ∈ Finset.range (maxU + 1),
        ((poissonBinomUpN maxU psDyN).getD u DyN.zero).toRat * f u := by
  have h1 : pbExpect maxU f psRat 0 ≤
      pbExpect maxU f (psDyN.map fun d => (clamp1DyN d).toRat) 0 := by
    refine pbExpect_mono_probs hf (by simp [hlen]) ?_ 0
    intro i h1 h2
    have h2' : i < psDyN.length := by simpa using h2
    have hi := hbd i h1 h2'
    simp only [List.getElem_map, toRat_clamp1DyN]
    exact ⟨hi.1, le_min hi.2.1 hi.2.2, min_le_right _ _⟩
  refine le_trans h1 ?_
  let init : List DyN := DyN.one :: List.replicate maxU DyN.zero
  have hinit :
      pbExpect maxU f (psDyN.map fun d => (clamp1DyN d).toRat) 0 =
      ∑ u ∈ Finset.range (maxU + 1),
        (init.getD u DyN.zero).toRat * pbExpect maxU f (psDyN.map fun d => (clamp1DyN d).toRat) u := by
    rw [Finset.sum_range_succ']
    have h0 : (init.getD 0 DyN.zero).toRat = 1 := by simp [init, DyN.toRat_one]
    have hrest : (∑ k ∈ Finset.range maxU,
        (init.getD (k + 1) DyN.zero).toRat *
          pbExpect maxU f (psDyN.map fun d => (clamp1DyN d).toRat) (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k < maxU := Finset.mem_range.mp hk
      have hz : init.getD (k + 1) DyN.zero = DyN.zero := by
        simp [init, List.getD_eq_getElem?_getD, hklt]
      rw [hz, DyN.toRat_zero, zero_mul]
    rw [h0, one_mul, hrest, zero_add]
  rw [hinit]
  exact pbExpect_foldl_le hf0 psDyN init

/-! ### 3. 1D Grouped-Bin Tail-to-PMF Abel Summation Soundness (`tailBinsToPmfN`) -/

/-- Backward monotonize a tail `T` of length `L`: `T'[u] = max(T[u], T'[u+1])`. -/
def tailMonotonizeN : List DyN → List DyN
  | [] => []
  | [x] => [x]
  | x :: xs =>
    let ys := tailMonotonizeN xs
    DyN.maxUp x (ys.headD DyN.zero) :: ys

/-- Convert a monotonized tail `t` into a grouped-bin PMF for threshold list `ths` (e.g. `[0, 1, 3, 5, 9]`
    for `V3_BINS = {0, 2, 4, 8, 80}`, or `[0, 1, 2, 3, 4, 5, 7, 9, 13, 16]` for `U1_BINS`) via `subUp`. -/
def tailBinsToPmfN (t : List DyN) : List ℕ → List DyN
  | [] => []
  | [th] => [t.getD th DyN.zero]
  | th₁ :: th₂ :: rest =>
    subUp (t.getD th₁ DyN.zero) (t.getD th₂ DyN.zero) :: tailBinsToPmfN t (th₂ :: rest)

/-- **Exact 1D Grouped-Bin Abel Summation Theorem (`tailBinsToPmfN_sound`)**:
    For ANY non-decreasing threshold sequence `th₀, th₁, ..., th_{m-1}`, ANY tail `t : List DyN`
    that is antitone on `ths` (`t[th_{j+1}] ≤ t[th_j]`), and ANY non-decreasing nonnegative
    payoff values `vals : List ℚ` (`0 ≤ vals[0] ≤ vals[1] ≤ ... ≤ vals[m-1]`):
      `t[th₀] * vals[0] + ∑_{j=1}^{m-1} t[th_j] * (vals[j] - vals[j-1])
       ≤ ∑_{j=0}^{m-1} (tailBinsToPmfN t ths)[j] * vals[j]`! -/
theorem tailBinsToPmfN_sound (t : List DyN) :
    ∀ (ths : List ℕ) (vals : List ℚ),
      ths.length = vals.length →
      (∀ v ∈ vals, 0 ≤ v) →
      (∀ i (h : i + 1 < vals.length), vals[i] ≤ vals[i + 1]) →
      match ths, vals with
      | [], [] => True
      | th₀ :: ths', v₀ :: vals' =>
        (t.getD th₀ DyN.zero).toRat * v₀ +
          (List.zipWith (fun th d => (t.getD th DyN.zero).toRat * d)
            ths' (List.zipWith (· - ·) vals' (v₀ :: vals'))).sum ≤
        (List.zipWith (fun p v => p.toRat * v) (tailBinsToPmfN t (th₀ :: ths')) (v₀ :: vals')).sum
      | _, _ => True
  | [], [], _, _, _ => trivial
  | [th₀], [v₀], _, _, _ => by
    simp [tailBinsToPmfN]
  | th₀ :: th₁ :: ths', v₀ :: v₁ :: vals', hlen, hnn, hmono => by
    have hnn_tail : ∀ v ∈ v₁ :: vals', 0 ≤ v := fun v hv => hnn v (List.mem_cons_of_mem v₀ hv)
    have hmono_tail : ∀ i (h : i + 1 < (v₁ :: vals').length), (v₁ :: vals')[i] ≤ (v₁ :: vals')[i + 1] := by
      intro i hi
      have := hmono (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa only [List.getElem_cons_succ] using this
    have ih := tailBinsToPmfN_sound t (th₁ :: ths') (v₁ :: vals') (by simpa using hlen) hnn_tail hmono_tail
    simp only [tailBinsToPmfN, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    have hv0 : 0 ≤ v₀ := hnn v₀ (List.mem_cons_self ..)
    have hsub : ((t.getD th₀ DyN.zero).toRat - (t.getD th₁ DyN.zero).toRat) * v₀ ≤
        (subUp (t.getD th₀ DyN.zero) (t.getD th₁ DyN.zero)).toRat * v₀ :=
      mul_le_mul_of_nonneg_right (toRat_subUp _ _) hv0
    linarith

#print axioms poissonBinomUpN_sound
#print axioms tailBinsToPmfN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldCheck
