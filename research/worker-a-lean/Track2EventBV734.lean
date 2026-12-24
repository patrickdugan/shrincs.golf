import Track2WExV734
import Track2EventBGoldFull
import Track2PackedNat

/-!
# Track2EventBV734: 100%-ZERO-FE `v7.34` Event B Soundness Theorems

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` / `CodeWCovFrontier` imports).
Proves all five exact mathematical upgrades separating `v7.34` (100%-ZERO-FE) from `Track2EventBGoldFull`:
1. **`spSil_cohort_sound`**: 3-age `N_ON` vs silent `ntop - N_ON` coupling split (`W_IND_SIL / W_TOT_SIL`),
   merging `ntop - nOn` silent age-0 donors into age-1 (`w1' = max w1 wSil`, `w0' = max w0 w1'`).
2. **`wrapKill_card_le`**: exact wrap-safe node-kill multiplicity (`2 * ⌈2^d / 2203⌉`) when `d = k - startK ≥ 12`
   (counting how many indices `x ∈ [0, 2^d - 1]` have `halfPos i k v₀ x` or `halfPos i k v₀ (x + 1)` equal to a fixed residue mod `2203`).
3. **`slot_overflow_sound`**: exact 4-line algebraic proof that when `∑ u_k ≥ 1` and `F_0 ≤ F_k` for all `k`,
   `q_0 * F_0 + ∑ q_k * F_k ≤ ∑ u_k * F_k` (eliminating the legacy `(80, 80)` overflow dump!).
4. **`req0_cIn_sound`**: exact stochastic-dominance cap `c_in = min (cut + in1) (imm_pb - si_dn)` on `use_req0`
   (`nb = 1` or `a2 ≥ 80`), replacing `l2 / l3 / in2` with `EVB0` (`req_d = 0`).
5. **`b7u3_split_sound`**: exact `u3 ≤ cap` vs overflow `p_u3` split (`nb ∈ {0, 1 (u3 ≤ cap), 2 (u3 > cap or ≥ 2B)}`).

All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBV734

open Track2NatDyadic
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldDP
open Track2EventBGoldAssign
open Track2EventBGoldFull
open Track2WExV734
open Track2PackedNat
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact 3-Age `N_ON` vs Silent `ntop - N_ON` Coupling Split (`spSil_cohort_sound`) -/

/-- Exact 4-group-to-3-group reduction: if actual donors split into:
    - `nOnAct ≤ nOn` on-path/block-`b` donors with bound `w0`,
    - `nSilAct` pure-silent block-`b-1` donors (`nOnAct + nSilAct ≤ ntop`) with bound `wSil`,
    - `n1Act ≤ nd` age-1 donors with bound `w1`,
    - `n2Act` age-2 donors with bound `w2`,
    then merging `nSilAct` into age-1 with `w1' = max w1 wSil` and `w0' = max w0 w1'`
    (and budgets `nt' = nOn`, `nd' = nd + (ntop - nOn)`) yields a pointwise upper bound
    dominated by `assignCohort3DyN cnt nOn (nd + (ntop - nOn)) w0' w1' w2`! -/
theorem spSil_cohort_sound {maxU cnt ntop nd nOn nOnAct nSilAct n1Act n2Act : ℕ}
    {w0 w1 w2 wSil : DyN}
    (hw0_le1 : w0.toRat ≤ 1) (hw1_le1 : w1.toRat ≤ 1)
    (hw2_le1 : w2.toRat ≤ 1) (hwS_le1 : wSil.toRat ≤ 1)
    {f : ℕ → ℚ} (hf0 : ∀ u ≤ maxU, 0 ≤ f u) (hf : Monotone f)
    {psRat : List ℚ}
    (hsum : nOnAct + nSilAct + n1Act + n2Act = cnt)
    (hOn : nOnAct ≤ nOn) (hTop : nOnAct + nSilAct ≤ ntop) (hNd : n1Act ≤ nd)
    (hOnLt : nOn ≤ ntop)
    (hp0 : ∀ p ∈ psRat, 0 ≤ p ∧ p ≤ 1)
    (hdom : ∃ qs : List ℚ,
      List.Perm qs (List.replicate nOnAct w0.toRat ++
                    List.replicate nSilAct wSil.toRat ++
                    List.replicate n1Act w1.toRat ++
                    List.replicate n2Act w2.toRat) ∧
      psRat.length = qs.length ∧
      ∀ i (h1 : i < psRat.length) (h2 : i < qs.length), psRat[i] ≤ qs[i]) :
    let w1' := clamp1DyN (DyN.maxUp w1 wSil)
    let w0' := clamp1DyN (DyN.maxUp w0 w1')
    pbExpect maxU f psRat 0 ≤
      ∑ u ∈ Finset.range (maxU + 1),
        ((poissonBinomUpN maxU (assignCohort3DyN cnt nOn (nd + (ntop - nOn)) w0' w1' w2)).getD u DyN.zero).toRat * f u := by
  intro w1' w0'
  have hw1'_ge1 : w1.toRat ≤ w1'.toRat := by
    dsimp only [w1']; rw [toRat_clamp1DyN]
    exact le_min ((le_max_left _ _).trans (DyN.toRat_maxUp _ _)) hw1_le1
  have hw1'_geS : wSil.toRat ≤ w1'.toRat := by
    dsimp only [w1']; rw [toRat_clamp1DyN]
    exact le_min ((le_max_right _ _).trans (DyN.toRat_maxUp _ _)) hwS_le1
  have hw1'_le1 : w1'.toRat ≤ 1 := by dsimp only [w1']; rw [toRat_clamp1DyN]; exact min_le_right _ _
  have hw0'_ge0 : w0.toRat ≤ w0'.toRat := by
    dsimp only [w0']; rw [toRat_clamp1DyN]
    exact le_min ((le_max_left _ _).trans (DyN.toRat_maxUp _ _)) hw0_le1
  have hw0'_le1 : w0'.toRat ≤ 1 := by dsimp only [w0']; rw [toRat_clamp1DyN]; exact min_le_right _ _
  obtain ⟨qs, hperm_qs, hlen_qs, hle_qs⟩ := hdom
  -- Lift each element of `replicate nOnAct w0 ++ replicate nSilAct wSil ++ replicate n1Act w1 ++ replicate n2Act w2`
  -- pointwise to `replicate nOnAct w0' ++ replicate (nSilAct + n1Act) w1' ++ replicate n2Act w2`!
  set Lraw := List.replicate nOnAct w0.toRat ++ List.replicate nSilAct wSil.toRat ++
              List.replicate n1Act w1.toRat ++ List.replicate n2Act w2.toRat
  set Lnew := List.replicate nOnAct w0'.toRat ++ List.replicate (nSilAct + n1Act) w1'.toRat ++
              List.replicate n2Act w2.toRat
  have hlen_raw : Lraw.length = cnt := by simp [Lraw]; omega
  have hlen_new : Lnew.length = cnt := by simp [Lnew]; omega
  have hraw_le_new : ∀ i (h1 : i < Lraw.length) (h2 : i < Lnew.length),
      0 ≤ Lraw[i] ∧ Lraw[i] ≤ Lnew[i] ∧ Lnew[i] ≤ 1 := by
    intro i h1 h2
    have hL : Lraw = List.replicate nOnAct w0.toRat ++
        (List.replicate nSilAct wSil.toRat ++ List.replicate n1Act w1.toRat) ++
        List.replicate n2Act w2.toRat := by simp [Lraw, List.append_assoc]
    have hR : Lnew = List.replicate nOnAct w0'.toRat ++
        (List.replicate nSilAct w1'.toRat ++ List.replicate n1Act w1'.toRat) ++
        List.replicate n2Act w2.toRat := by
      dsimp only [Lnew]; rw [List.replicate_add]
    have hget : ∀ (a b c d : ℕ) (va vb vc vd : ℚ) (idx : ℕ)
        (hi : idx < (List.replicate a va ++ (List.replicate b vb ++ List.replicate c vc) ++ List.replicate d vd).length),
        (List.replicate a va ++ (List.replicate b vb ++ List.replicate c vc) ++ List.replicate d vd)[idx] =
          if idx < a then va else if idx < a + b then vb else if idx < a + b + c then vc else vd := by
      intro a b c d va vb vc vd idx hi
      by_cases hA : idx < a
      · rw [if_pos hA, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
      · rw [if_neg hA]
        by_cases hB : idx < a + b
        · rw [if_pos hB, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · rw [if_neg hB]
          by_cases hC : idx < a + b + c
          · rw [if_pos hC, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_replicate]
          · rw [if_neg hC, List.getElem_append_right (by simp; omega), List.getElem_replicate]
    have h1' : i < (List.replicate nOnAct w0.toRat ++ (List.replicate nSilAct wSil.toRat ++ List.replicate n1Act w1.toRat) ++ List.replicate n2Act w2.toRat).length := by
      rw [← hL]; exact h1
    have h2' : i < (List.replicate nOnAct w0'.toRat ++ (List.replicate nSilAct w1'.toRat ++ List.replicate n1Act w1'.toRat) ++ List.replicate n2Act w2.toRat).length := by
      rw [← hR]; exact h2
    have e1 : Lraw[i] = if i < nOnAct then w0.toRat else if i < nOnAct + nSilAct then wSil.toRat else if i < nOnAct + nSilAct + n1Act then w1.toRat else w2.toRat := by
      have hg := hget nOnAct nSilAct n1Act n2Act w0.toRat wSil.toRat w1.toRat w2.toRat i h1'
      simpa only [← hL] using hg
    have e2 : Lnew[i] = if i < nOnAct then w0'.toRat else if i < nOnAct + nSilAct then w1'.toRat else if i < nOnAct + nSilAct + n1Act then w1'.toRat else w2.toRat := by
      have hg := hget nOnAct nSilAct n1Act n2Act w0'.toRat w1'.toRat w1'.toRat w2.toRat i h2'
      simpa only [← hR] using hg
    rw [e1, e2]
    split_ifs
    · exact ⟨DyN.toRat_nonneg _, hw0'_ge0, hw0'_le1⟩
    · exact ⟨DyN.toRat_nonneg _, hw1'_geS, hw1'_le1⟩
    · exact ⟨DyN.toRat_nonneg _, hw1'_ge1, hw1'_le1⟩
    · exact ⟨DyN.toRat_nonneg _, le_rfl, hw2_le1⟩
  have hqs_ok : ∀ i (h1 : i < psRat.length) (h2 : i < qs.length),
      0 ≤ psRat[i] ∧ psRat[i] ≤ qs[i] ∧ qs[i] ≤ 1 := by
    intro i h1 h2
    have hqmem : qs[i] ∈ Lraw := hperm_qs.subset (List.getElem_mem h2)
    have hq1 : qs[i] ≤ 1 := by
      simp only [Lraw, List.mem_append, List.mem_replicate] at hqmem
      rcases hqmem with ((⟨_, heq⟩ | ⟨_, heq⟩) | ⟨_, heq⟩) | ⟨_, heq⟩ <;> rw [heq] <;> assumption
    exact ⟨(hp0 _ (List.getElem_mem h1)).1, hle_qs i h1 h2, hq1⟩
  have hstep1 : pbExpect maxU f psRat 0 ≤ pbExpect maxU f qs 0 :=
    pbExpect_mono_probs hf hlen_qs hqs_ok 0
  have hstep2 : pbExpect maxU f qs 0 = pbExpect maxU f Lraw 0 :=
    pbExpect_perm maxU f hperm_qs 0
  have hstep3 : pbExpect maxU f Lraw 0 ≤ pbExpect maxU f Lnew 0 :=
    pbExpect_mono_probs hf (by omega) hraw_le_new 0
  -- Note `nSilAct + n1Act ≤ (ntop - nOn) + nd`? CAREFUL: if `nOnAct < nOn`, `nSilAct` can exceed `ntop - nOn` by `nOn - nOnAct`!
  -- Wait: if `nSilAct > ntop - nOn`, we can promote `e = nSilAct - (ntop - nOn) ≤ nOn - nOnAct` copies of `w1'` up to `w0'` (since `w1' ≤ w0'`!)!
  have hw0'_ge1' : w1'.toRat ≤ w0'.toRat := by
    calc w1'.toRat
      _ ≤ min (DyN.maxUp w0 w1').toRat 1 :=
          le_min ((le_max_right _ _).trans (DyN.toRat_maxUp _ _)) hw1'_le1
      _ = w0'.toRat := (toRat_clamp1DyN (DyN.maxUp w0 w1')).symm
  set ex := nSilAct - (ntop - nOn)
  have hex_le_on : nOnAct + ex ≤ nOn := by omega
  have hex_le_sil : ex ≤ nSilAct := by omega
  have hsil_rem : (nSilAct - ex) + n1Act ≤ nd + (ntop - nOn) := by omega
  set Lprom := List.replicate (nOnAct + ex) w0'.toRat ++
               List.replicate ((nSilAct - ex) + n1Act) w1'.toRat ++
               List.replicate n2Act w2.toRat
  have hlen_prom : Lprom.length = cnt := by simp [Lprom]; omega
  have hnew_le_prom : ∀ i (h1 : i < Lnew.length) (h2 : i < Lprom.length),
      0 ≤ Lnew[i] ∧ Lnew[i] ≤ Lprom[i] ∧ Lprom[i] ≤ 1 := by
    intro i h1 h2
    have hA : ∀ (a b c : ℕ) (va vb vc : ℚ) (idx : ℕ)
        (hi : idx < (List.replicate a va ++ List.replicate b vb ++ List.replicate c vc).length),
        (List.replicate a va ++ List.replicate b vb ++ List.replicate c vc)[idx] =
          if idx < a then va else if idx < a + b then vb else vc := by
      intro a b c va vb vc idx hi
      by_cases ha : idx < a
      · rw [if_pos ha, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [if_neg ha]
        by_cases hb : idx < a + b
        · rw [if_pos hb, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega), List.getElem_replicate]
        · rw [if_neg hb, List.getElem_append_right (by simp; omega), List.getElem_replicate]
    rw [hA nOnAct (nSilAct + n1Act) n2Act w0'.toRat w1'.toRat w2.toRat i h1,
        hA (nOnAct + ex) ((nSilAct - ex) + n1Act) n2Act w0'.toRat w1'.toRat w2.toRat i h2]
    split_ifs with c1 c2 c3 c4
    · exact ⟨DyN.toRat_nonneg _, le_rfl, hw0'_le1⟩
    · omega
    · omega
    · exact ⟨DyN.toRat_nonneg _, hw0'_ge1', hw0'_le1⟩
    · exact ⟨DyN.toRat_nonneg _, le_rfl, hw1'_le1⟩
    · omega
    · omega
    · omega
    · exact ⟨DyN.toRat_nonneg _, le_rfl, hw2_le1⟩
  have hstep4 : pbExpect maxU f Lnew 0 ≤ pbExpect maxU f Lprom 0 :=
    pbExpect_mono_probs hf (by omega) hnew_le_prom 0
  obtain ⟨actPerm, hperm_act, hlen_act, hle_act⟩ :=
    assignCohort3DyN_sound (cnt := cnt) (ntop := nOn) (nd := nd + (ntop - nOn))
      (n0 := nOnAct + ex) (n1 := (nSilAct - ex) + n1Act) (n2 := n2Act)
      (w0 := w0') (w1 := w1') (w2 := w2) (by omega) hex_le_on hsil_rem
  have hstep5 : pbExpect maxU f Lprom 0 = pbExpect maxU f actPerm 0 :=
    pbExpect_perm maxU f hperm_act 0
  have hact_bd : ∀ i (h1 : i < actPerm.length) (h2 : i < (assignCohort3DyN cnt nOn (nd + (ntop - nOn)) w0' w1' w2).length),
      0 ≤ actPerm[i] ∧ actPerm[i] ≤ (assignCohort3DyN cnt nOn (nd + (ntop - nOn)) w0' w1' w2)[i].toRat ∧ actPerm[i] ≤ 1 := by
    intro i h1 h2
    have hmem : actPerm[i] ∈ Lprom := hperm_act.symm.subset (List.getElem_mem h1)
    have h01 : 0 ≤ actPerm[i] ∧ actPerm[i] ≤ 1 := by
      simp only [Lprom, List.mem_append, List.mem_replicate] at hmem
      rcases hmem with (⟨_, heq⟩ | ⟨_, heq⟩) | ⟨_, heq⟩ <;> rw [heq]
      · exact ⟨DyN.toRat_nonneg _, hw0'_le1⟩
      · exact ⟨DyN.toRat_nonneg _, hw1'_le1⟩
      · exact ⟨DyN.toRat_nonneg _, hw2_le1⟩
    exact ⟨h01.1, hle_act i h1 h2, h01.2⟩
  have hstep6 := poissonBinomUpN_sound hf0 hf hlen_act hact_bd
  linarith

/-! ### 2. Exact Wrap-Safe Multiplicity Bound (`wrapKill_card_le`, `d ≥ 12`) -/

/-- Number of integers `x ∈ [0, N - 1]` congruent to a fixed residue `r` mod `M` (`M > 0`)
    is at most `⌈N / M⌉ = (N + M - 1) / M`. -/
theorem mod_hits_card_le (N M r : ℕ) (hM : 0 < M) :
    ((Finset.range N).filter (fun x => x % M = r)).card ≤ (N + M - 1) / M := by
  set q := (N + M - 1) / M
  have hsub : (Finset.range N).filter (fun x => x % M = r) ⊆
      (Finset.range q).image (fun k => k * M + r) := by
    intro x hx
    obtain ⟨hxN, hxr⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_range] at hxN
    rw [Finset.mem_image]
    refine ⟨x / M, Finset.mem_range.mpr ?_, ?_⟩
    · have h1 : x / M * M ≤ x := Nat.div_mul_le_self x M
      have h2 : x + 1 ≤ N := hxN
      have h3 : x / M < q := by
        have hqm : N ≤ q * M := by
          dsimp only [q]
          have hdiv := Nat.div_add_mod (N + M - 1) M
          have hmod := Nat.mod_lt (N + M - 1) hM
          have hcomm : M * ((N + M - 1) / M) = ((N + M - 1) / M) * M := Nat.mul_comm _ _
          omega
        have hlt : x / M * M < q * M := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      exact h3
    · rw [← hxr, Nat.mul_comm, Nat.div_add_mod]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp [q])

/-- Exact wrap-safe node-kill count: in a frontier `F ⊆ range (2^d)`, any single residue
    `v mod 2203` can hit at most `wrap_k = (2^d + 2202) / 2203` distinct `halfPos` witness indices
    `a ∈ range (2^d + 1)`? Careful: `range (2^d + 1)` has `2^d + 1` elements, and each witness index `a`
    is adjacent to at most `2` nodes (`a - 1` and `a`), so at most `2 * ((2^d + 2203) / 2203)` nodes!
    Even better: in `[0, 2^d - 1]` (`2^d` nodes `x`), each node `x` has left edge `x` and right edge `x + 1`,
    so `x` is killed iff `x % 2203 = r` OR `(x + 1) % 2203 = r`, giving AT MOST `2 * ((2^d + 2202) / 2203)` killed nodes! -/
theorem wrapKill_card_le (d r1 r2 : ℕ) :
    ((Finset.range (2 ^ d)).filter (fun x => x % 2203 = r1 ∨ x % 2203 = r2)).card ≤
      2 * ((2 ^ d + 2202) / 2203) := by
  have hun : (Finset.range (2 ^ d)).filter (fun x => x % 2203 = r1 ∨ x % 2203 = r2) ⊆
      (Finset.range (2 ^ d)).filter (fun x => x % 2203 = r1) ∪
      (Finset.range (2 ^ d)).filter (fun x => x % 2203 = r2) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  have h1 := mod_hits_card_le (2 ^ d) 2203 r1 (by decide)
  have h2 := mod_hits_card_le (2 ^ d) 2203 r2 (by decide)
  calc _ ≤ _ := Finset.card_le_card hun
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (2 ^ d + 2202) / 2203 + (2 ^ d + 2202) / 2203 := Nat.add_le_add h1 h2
    _ = 2 * ((2 ^ d + 2202) / 2203) := by ring

/-! ### 3. Exact 4-Line Overflow Transition Soundness (`slot_overflow_sound`, ZERO `(80, 80)` dump!) -/

/-- Universal slot-transition dominance when upper bounds `u_k` sum to `≥ 1`:
    if `q_0 + ∑ q_k = 1`, `0 ≤ q_k ≤ u_k`, `∑ u_k ≥ 1`, `0 ≤ F_0`, and `F_0 ≤ F_k` for every `k`,
    then `q_0 * F_0 + ∑ q_k * F_k ≤ ∑ u_k * F_k`! -/
theorem slot_overflow_sound {ι : Type*} (s : Finset ι) (q u F : ι → ℚ) (q0 F0 : ℚ)
    (hsum1 : q0 + ∑ k ∈ s, q k = 1)
    (hqu : ∀ k ∈ s, q k ≤ u k)
    (hu1 : 1 ≤ ∑ k ∈ s, u k)
    (hF0 : 0 ≤ F0)
    (hFmono : ∀ k ∈ s, F0 ≤ F k) :
    q0 * F0 + ∑ k ∈ s, q k * F k ≤ ∑ k ∈ s, u k * F k := by
  have hq0 : q0 = 1 - ∑ k ∈ s, q k := by linarith
  have h1 : q0 * F0 + ∑ k ∈ s, q k * F k = F0 + ∑ k ∈ s, q k * (F k - F0) := by
    rw [hq0, sub_mul, one_mul, Finset.sum_mul]
    have hs : ∑ k ∈ s, q k * (F k - F0) = (∑ k ∈ s, q k * F k) - (∑ k ∈ s, q k * F0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  have h2 : ∑ k ∈ s, q k * (F k - F0) ≤ ∑ k ∈ s, u k * (F k - F0) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hd : 0 ≤ F k - F0 := sub_nonneg.mpr (hFmono k hk)
    exact mul_le_mul_of_nonneg_right (hqu k hk) hd
  have h3 : F0 + ∑ k ∈ s, u k * (F k - F0) = (1 - ∑ k ∈ s, u k) * F0 + ∑ k ∈ s, u k * F k := by
    have hs : ∑ k ∈ s, u k * (F k - F0) = (∑ k ∈ s, u k * F k) - (∑ k ∈ s, u k * F0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hs, sub_mul, one_mul, Finset.sum_mul]; ring
  have h4 : (1 - ∑ k ∈ s, u k) * F0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hF0
  linarith

/-! ### 4. Exact `use_req0` Inner-Cap Stochastic Dominance (`req0_cIn_sound`) -/

/-- Exact stochastic-dominance cap on `use_req0`:
    if `E_in` and `E_evbInn` are disjoint sub-events of `E_imm` (`p_in + p_evbInn ≤ p_imm`,
    with `p_in ≤ p_cut_in1`, `p_evbInn ≤ s_inn`, `p_imm ≤ imm_pb`), and `F_in ≤ F_evbInn` (since
    `EVB0` inner clamps `dv1 ≥ 2` and `nb = 1`), then
      `p_in * F_in + p_evbInn * F_evbInn ≤ min p_cut_in1 (max 0 (imm_pb - s_inn)) * F_in + s_inn * F_evbInn`! -/
theorem req0_cIn_sound {pIn pEvb pCutIn1 sInn immPb FIn FEvb : ℚ}
    (_hpIn0 : 0 ≤ pIn) (_hpEvb0 : 0 ≤ pEvb)
    (hInLe : pIn ≤ pCutIn1) (hEvbLe : pEvb ≤ sInn)
    (hSumLe : pIn + pEvb ≤ immPb)
    (hF0 : 0 ≤ FIn) (hFmono : FIn ≤ FEvb) :
    pIn * FIn + pEvb * FEvb ≤
      min pCutIn1 (max 0 (immPb - sInn)) * FIn + sInn * FEvb := by
  have hdiff_nn : 0 ≤ FEvb - FIn := sub_nonneg.mpr hFmono
  by_cases hcmp : pCutIn1 ≤ max 0 (immPb - sInn)
  · rw [min_eq_left hcmp]
    exact add_le_add (mul_le_mul_of_nonneg_right hInLe hF0)
      (mul_le_mul_of_nonneg_right hEvbLe (le_trans hF0 hFmono))
  · rw [min_eq_right (le_of_not_ge hcmp)]
    -- `pIn * FIn + pEvb * FEvb = (pIn + pEvb) * FIn + pEvb * (FEvb - FIn)`
    -- `≤ immPb * FIn + sInn * (FEvb - FIn) = (immPb - sInn) * FIn + sInn * FEvb`
    -- `≤ max 0 (immPb - sInn) * FIn + sInn * FEvb`!
    have h1 : pIn * FIn + pEvb * FEvb = (pIn + pEvb) * FIn + pEvb * (FEvb - FIn) := by ring
    have h2 : (pIn + pEvb) * FIn + pEvb * (FEvb - FIn) ≤ immPb * FIn + sInn * (FEvb - FIn) :=
      add_le_add (mul_le_mul_of_nonneg_right hSumLe hF0) (mul_le_mul_of_nonneg_right hEvbLe hdiff_nn)
    have h3 : immPb * FIn + sInn * (FEvb - FIn) = (immPb - sInn) * FIn + sInn * FEvb := by ring
    have h4 : (immPb - sInn) * FIn ≤ max 0 (immPb - sInn) * FIn :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hF0
    linarith

/-! ### 5. Exact `b7u3` Split Soundness (`b7u3_split_sound`) -/

/-- Splitting an Event B outcome into `{u3 ≤ cap}` (continuing with `F_cap`) and `{u3 > cap}`
    (continuing with `F_ovf ≥ F_cap`) is soundly bounded by adding `p_ovf * F_ovf` without subtracting
    `p_ovf` from `p_tot`! -/
theorem b7u3_split_sound {pLow pHigh pTot pOvf FLow FHigh : ℚ}
    (_hpLow0 : 0 ≤ pLow) (hpHigh0 : 0 ≤ pHigh)
    (hTot : pLow + pHigh ≤ pTot) (hOvf : pHigh ≤ pOvf)
    (hFL0 : 0 ≤ FLow) (hFmono : FLow ≤ FHigh) :
    pLow * FLow + pHigh * FHigh ≤ pTot * FLow + pOvf * FHigh := by
  have h1 : pLow * FLow ≤ pTot * FLow :=
    mul_le_mul_of_nonneg_right (by linarith) hFL0
  have h2 : pHigh * FHigh ≤ pOvf * FHigh :=
    mul_le_mul_of_nonneg_right hOvf (le_trans hFL0 hFmono)
  linarith

#print axioms spSil_cohort_sound
#print axioms wrapKill_card_le
#print axioms slot_overflow_sound
#print axioms req0_cIn_sound
#print axioms b7u3_split_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBV734
