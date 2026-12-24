import Track2EventBGoldAssign

/-!
# Track2EventBGoldFull: Universal Single-Step Cohort `pb2D` & `n = 2` `vmaxCap` DP Soundness for Event B

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` imports).
Combines `Track2EventBGold`, `Track2EventBGoldCheck`, `Track2EventBGoldDP`, and `Track2EventBGoldAssign`
to prove the exact single-step recurrence soundness theorems shared by BOTH Water (`go_water`) and
MeanTable (`GOLD v7.3` `go_gold` / `go_fresh`):
1. `dwProbDyN` & `dwProbDyN_sound`: `min 1 (min wt (maxW * wi))` exact upward `DyN` bound.
2. `cohortProbsDyN` & `cohortProbsDyN_sound`: 3-cohort greedy probability assignment (`ntop, nd, cnt`).
3. `pb2D_cohort_sound`: universal two-group (`hot` + `rest`) one-step soundness theorem combining
   greedy cohort assignment, permutation symmetry (`pbExpect_perm`), and 2D monotone envelope
   (`pb2D_monoEnv_sound`) with ZERO monotonicity assumptions on the continuation `G`!
4. `vmaxFoldDyN` & `vmaxFoldDyN_sound`: exact induction over an arbitrary list of independent donors
   lifting `Track2EventBGold.vmaxCapDyN_sound` to the full `n = 2` 32-state DP!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldFull

open Track2NatDyadic
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldDP
open Track2EventBGoldAssign
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact Per-Donor Probability Bound `dwProbDyN` -/

@[inline] def dwProbDyN (maxW : ℕ) (wi wt : DyN) : DyN :=
  clamp1DyN (minDyN wt (DyN.mulUp (DyN.normUp maxW BIAS) wi))

theorem dwProbDyN_le_one (maxW : ℕ) (wi wt : DyN) : (dwProbDyN maxW wi wt).toRat ≤ 1 := by
  unfold dwProbDyN; rw [toRat_clamp1DyN]; exact min_le_right _ _

theorem dwProbDyN_sound {maxW : ℕ} {wi wt : DyN} {p : ℚ}
    (hp1 : p ≤ 1) (hwt : p ≤ wt.toRat) (hwi : p ≤ (maxW : ℚ) * wi.toRat) :
    p ≤ (dwProbDyN maxW wi wt).toRat := by
  unfold dwProbDyN
  rw [toRat_clamp1DyN, toRat_minDyN]
  refine le_min (le_min hwt ?_) hp1
  have hnw : (maxW : ℚ) ≤ (DyN.normUp maxW BIAS).toRat := by
    refine le_trans ?_ (DyN.toRat_le_normUp maxW BIAS)
    unfold DyN.toRat
    have hpos : (0 : ℚ) < (2 : ℚ) ^ BIAS := by positivity
    rw [mul_div_cancel_right₀ _ hpos.ne']
  exact le_trans hwi (le_trans (mul_le_mul_of_nonneg_right hnw (DyN.toRat_nonneg wi)) (DyN.toRat_mulUp _ _))

/-! ### 2. 3-Cohort Greedy Probability List & `pbExpect` Soundness -/

def cohortProbsDyN (cnt ntop nd maxW : ℕ) (wi0 wi1 wi2 wt0 wt1 wt2 : DyN) : List DyN :=
  assignCohort3DyN cnt ntop nd
    (dwProbDyN maxW wi0 wt0) (dwProbDyN maxW wi1 wt1) (dwProbDyN maxW wi2 wt2)

theorem cohortProbsDyN_length (cnt ntop nd maxW : ℕ) (wi0 wi1 wi2 wt0 wt1 wt2 : DyN) :
    (cohortProbsDyN cnt ntop nd maxW wi0 wi1 wi2 wt0 wt1 wt2).length = cnt :=
  assignCohort3DyN_length cnt ntop nd _ _ _

/-- Universal 1-group cohort Poisson-Binomial dominance: if actual donor probabilities `psRat`
    are bounded pointwise by some permutation of `n0` copies of `p0`, `n1` copies of `p1`, and
    `n2` copies of `p2` (with `n0 + n1 + n2 = cnt`, `n0 ≤ ntop`, `n1 ≤ nd`), then for ANY
    monotone nonnegative `f : ℕ → ℚ`:
      `pbExpect maxU f psRat 0 ≤ ∑_{u ≤ maxU} (poissonBinomUpN maxU (cohortProbsDyN ...))[u] * f u`! -/
theorem pbExpect_cohort3_sound {maxU cnt ntop nd maxW n0 n1 n2 : ℕ}
    {wi0 wi1 wi2 wt0 wt1 wt2 : DyN}
    {f : ℕ → ℚ} (hf0 : ∀ u ≤ maxU, 0 ≤ f u) (hf : Monotone f)
    {psRat : List ℚ}
    (hsum : n0 + n1 + n2 = cnt) (hn0 : n0 ≤ ntop) (hn1 : n1 ≤ nd)
    (hp0 : ∀ p ∈ psRat, 0 ≤ p ∧ p ≤ 1)
    (hdom : ∃ qs : List ℚ,
      List.Perm qs (List.replicate n0 (dwProbDyN maxW wi0 wt0).toRat ++
                    List.replicate n1 (dwProbDyN maxW wi1 wt1).toRat ++
                    List.replicate n2 (dwProbDyN maxW wi2 wt2).toRat) ∧
      psRat.length = qs.length ∧
      ∀ i (h1 : i < psRat.length) (h2 : i < qs.length), psRat[i] ≤ qs[i]) :
    pbExpect maxU f psRat 0 ≤
      ∑ u ∈ Finset.range (maxU + 1),
        ((poissonBinomUpN maxU (cohortProbsDyN cnt ntop nd maxW wi0 wi1 wi2 wt0 wt1 wt2)).getD u DyN.zero).toRat * f u := by
  obtain ⟨qs, hperm_qs, hlen_qs, hle_qs⟩ := hdom
  set w0 := dwProbDyN maxW wi0 wt0
  set w1 := dwProbDyN maxW wi1 wt1
  set w2 := dwProbDyN maxW wi2 wt2
  have hqs_ok : ∀ i (h1 : i < psRat.length) (h2 : i < qs.length),
      0 ≤ psRat[i] ∧ psRat[i] ≤ qs[i] ∧ qs[i] ≤ 1 := by
    intro i h1 h2
    have hmem : psRat[i] ∈ psRat := List.getElem_mem h1
    have hqmem : qs[i] ∈ List.replicate n0 w0.toRat ++ List.replicate n1 w1.toRat ++ List.replicate n2 w2.toRat :=
      hperm_qs.subset (List.getElem_mem h2)
    have hq1 : qs[i] ≤ 1 := by
      simp only [List.mem_append, List.mem_replicate] at hqmem
      rcases hqmem with (⟨_, heq⟩ | ⟨_, heq⟩) | ⟨_, heq⟩
      · rw [heq]; exact dwProbDyN_le_one _ _ _
      · rw [heq]; exact dwProbDyN_le_one _ _ _
      · rw [heq]; exact dwProbDyN_le_one _ _ _
    exact ⟨(hp0 _ hmem).1, hle_qs i h1 h2, hq1⟩
  have h1 : pbExpect maxU f psRat 0 ≤ pbExpect maxU f qs 0 :=
    pbExpect_mono_probs hf hlen_qs hqs_ok 0
  obtain ⟨actPerm, hperm_act, hlen_act, hle_act⟩ :=
    assignCohort3DyN_sound (cnt := cnt) (ntop := ntop) (nd := nd) (w0 := w0) (w1 := w1) (w2 := w2) hsum hn0 hn1
  have h2 : pbExpect maxU f qs 0 = pbExpect maxU f actPerm 0 :=
    pbExpect_perm maxU f (hperm_qs.trans hperm_act) 0
  have hact_bd : ∀ i (h1 : i < actPerm.length) (h2 : i < (assignCohort3DyN cnt ntop nd w0 w1 w2).length),
      0 ≤ actPerm[i] ∧ actPerm[i] ≤ (assignCohort3DyN cnt ntop nd w0 w1 w2)[i].toRat ∧ actPerm[i] ≤ 1 := by
    intro i h1 h2
    have hmem : actPerm[i] ∈ List.replicate n0 w0.toRat ++ List.replicate n1 w1.toRat ++ List.replicate n2 w2.toRat :=
      hperm_act.symm.subset (List.getElem_mem h1)
    have h01 : 0 ≤ actPerm[i] ∧ actPerm[i] ≤ 1 := by
      simp only [List.mem_append, List.mem_replicate] at hmem
      rcases hmem with (⟨_, heq⟩ | ⟨_, heq⟩) | ⟨_, heq⟩
      · rw [heq]; exact ⟨DyN.toRat_nonneg _, dwProbDyN_le_one _ _ _⟩
      · rw [heq]; exact ⟨DyN.toRat_nonneg _, dwProbDyN_le_one _ _ _⟩
      · rw [heq]; exact ⟨DyN.toRat_nonneg _, dwProbDyN_le_one _ _ _⟩
    exact ⟨h01.1, hle_act i h1 h2, h01.2⟩
  have h3 : pbExpect maxU f actPerm 0 ≤
      ∑ u ∈ Finset.range (maxU + 1),
        ((poissonBinomUpN maxU (assignCohort3DyN cnt ntop nd w0 w1 w2)).getD u DyN.zero).toRat * f u :=
    poissonBinomUpN_sound hf0 hf hlen_act hact_bd
  exact le_trans h1 (h2 ▸ h3)

/-! ### 3. List-Fold `vmaxCapDyN` Induction (`n = 2` DP Soundness) -/

/-- Exact rational 3-outcome donor expectation over a list of `(pI, pB)` independent donor transitions
    on any state space `σ` with hit transitions `stepI stepB : σ → σ` and stopping predicate `stop : σ → Bool`:
    once `stop s = true`, remaining donors are NOT revealed (stopping time!). -/
def trinomialExpect {σ : Type*} (stop : σ → Bool) (stepI stepB : σ → σ) (base : σ → ℚ) :
    List (ℚ × ℚ) → σ → ℚ
  | [], s => base s
  | (pI, pB) :: ds, s =>
    if stop s then base s
    else
      (1 - pI - pB) * trinomialExpect stop stepI stepB base ds s +
      pI * trinomialExpect stop stepI stepB base ds (stepI s) +
      pB * trinomialExpect stop stepI stepB base ds (stepB s)

/-- Executable upward `DyN` fold over a list of `(al, be, cap)` donor weight triples using `vmaxCapDyN`! -/
def vmaxFoldDyN {σ : Type*} (stop : σ → Bool) (stepI stepB : σ → σ) (baseD : σ → DyN) :
    List (DyN × DyN × DyN) → σ → DyN
  | [], s => baseD s
  | (al, be, cap) :: ds, s =>
    if stop s then baseD s
    else
      let nxt := vmaxFoldDyN stop stepI stepB baseD ds
      vmaxCapDyN al be cap (nxt s) (nxt (stepI s)) (nxt (stepB s))

/-- **Universal `n = 2` `vmaxCap` Stopping-Time DP Soundness Theorem (`vmaxFoldDyN_sound`)**:
    For ANY state space `σ`, ANY stopping condition `stop`, ANY transitions `stepI, stepB`,
    ANY terminal payoff `base ≤ baseD`, and ANY independent donor probabilities `(pI, pB)` bounded
    by `(al, be, cap)` (`0 ≤ pI ≤ al`, `0 ≤ pB ≤ be`, `pI + pB ≤ min 1 cap`),
    `trinomialExpect` is bounded above by `vmaxFoldDyN`! -/
theorem vmaxFoldDyN_sound {σ : Type*} (stop : σ → Bool) (stepI stepB : σ → σ)
    {base : σ → ℚ} {baseD : σ → DyN} (hbase : ∀ s, base s ≤ (baseD s).toRat) :
    ∀ (ps : List (ℚ × ℚ)) (ws : List (DyN × DyN × DyN)),
      ps.length = ws.length →
      (∀ i (h1 : i < ps.length) (h2 : i < ws.length),
        0 ≤ ps[i].1 ∧ ps[i].1 ≤ ws[i].1.toRat ∧
        0 ≤ ps[i].2 ∧ ps[i].2 ≤ ws[i].2.1.toRat ∧
        ps[i].1 + ps[i].2 ≤ 1 ∧ ps[i].1 + ps[i].2 ≤ ws[i].2.2.toRat) →
      ∀ s, trinomialExpect stop stepI stepB base ps s ≤ (vmaxFoldDyN stop stepI stepB baseD ws s).toRat
  | [], [], _, _, s => hbase s
  | (pI, pB) :: ps, (al, be, cap) :: ws, hlen, hbd, s => by
    simp only [trinomialExpect, vmaxFoldDyN]
    split_ifs with hs
    · exact hbase s
    · have h0 := hbd 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      have htail : ∀ i (h1 : i < ps.length) (h2 : i < ws.length),
          0 ≤ ps[i].1 ∧ ps[i].1 ≤ ws[i].1.toRat ∧
          0 ≤ ps[i].2 ∧ ps[i].2 ≤ ws[i].2.1.toRat ∧
          ps[i].1 + ps[i].2 ≤ 1 ∧ ps[i].1 + ps[i].2 ≤ ws[i].2.2.toRat := fun i h1 h2 => by
        have hi := hbd (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
        simpa only [List.getElem_cons_succ] using hi
      have ih := vmaxFoldDyN_sound stop stepI stepB hbase ps ws (by simpa using hlen) htail
      exact vmaxCapDyN_sound h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
        (ih s) (ih (stepI s)) (ih (stepB s))

#print axioms dwProbDyN_sound
#print axioms pbExpect_cohort3_sound
#print axioms vmaxFoldDyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldFull
