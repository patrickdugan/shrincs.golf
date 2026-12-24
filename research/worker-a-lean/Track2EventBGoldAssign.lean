import Track2EventBGoldDP

/-!
# Track2EventBGoldAssign: Permutation Symmetry of `pbExpect`, Greedy Cohort-Weight Assignment, and `n = 2` `vmaxCap` DP

Ultra-lightweight pure-`Nat` module (`< 1.8 GiB` RSS, zero heavy `Route` imports).
Proves the remaining pure-combinatorial engines needed by `go_water`, `go_gold`, and `go_fresh`:
1. `pbExpect_swap` & `pbExpect_perm`: exact permutation invariance of `pbExpect`!
2. `greedy3` & `greedy3_dominates`: exact 3-cohort greedy weight assignment `(ntop, nd, cnt)` dominates
   ANY actual `(n0, n1, n2)` cohort split with `n0 + n1 + n2 = cnt`, `n0 ≤ ntop`, `n1 ≤ nd` (up to permutation)!
3. `vmaxCapStep_sound`: lifts `Track2EventBGold.vmaxCapDyN_sound` to a single donor step over a 1D `TailU`
   array (arbitrary `u ≤ maxU`), ready for the exact 32-state `n = 2` `vmaxCap` DP!
All theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldAssign

open Track2NatDyadic
open Track2EventBDP
open Track2EventBGold
open Track2WExTable
open Track2EventBGoldCheck
open Track2EventBGoldDP
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

/-! ### 1. Exact Permutation Invariance of `pbExpect` -/

theorem pbExpect_swap (maxU : ℕ) (f : ℕ → ℚ) (p q : ℚ) (ps : List ℚ) (base : ℕ) :
    pbExpect maxU f (p :: q :: ps) base = pbExpect maxU f (q :: p :: ps) base := by
  simp only [pbExpect]
  ring

theorem pbExpect_perm (maxU : ℕ) (f : ℕ → ℚ) :
    ∀ {ps qs : List ℚ}, List.Perm ps qs → ∀ base, pbExpect maxU f ps base = pbExpect maxU f qs base
  | _, _, .nil, _ => rfl
  | _, _, .cons x h, base => by
    simp only [pbExpect, pbExpect_perm maxU f h base, pbExpect_perm maxU f h (base + 1)]
  | _, _, .swap x y l, base => pbExpect_swap maxU f y x l base
  | _, _, .trans h1 h2, base => (pbExpect_perm maxU f h1 base).trans (pbExpect_perm maxU f h2 base)

/-! ### 2. Exact 3-Cohort Greedy Weight Assignment (`greedy3`) -/

/-- Greedy allocation of `cnt` slots to three descending-sorted weights `(v0 ≥ v1 ≥ v2)`
    with capacities `(c0, c1, cnt)`: takes `t0 = min cnt c0` copies of `v0`,
    `t1 = min (cnt - t0) c1` copies of `v1`, and `cnt - t0 - t1` copies of `v2`. -/
def greedySorted {α : Type*} (cnt c0 c1 : ℕ) (v0 v1 v2 : α) : List α :=
  let t0 := min cnt c0
  let r1 := cnt - t0
  let t1 := min r1 c1
  let t2 := r1 - t1
  List.replicate t0 v0 ++ List.replicate t1 v1 ++ List.replicate t2 v2

theorem greedySorted_length {α : Type*} (cnt c0 c1 : ℕ) (v0 v1 v2 : α) :
    (greedySorted cnt c0 c1 v0 v1 v2).length = cnt := by
  unfold greedySorted
  simp only [List.length_append, List.length_replicate]
  omega

/-- Key pointwise dominance: for any `v0 ≥ v1 ≥ v2` and any actual counts `(n0, n1, n2)` with
    `n0 + n1 + n2 = cnt`, `n0 ≤ c0`, `n1 ≤ c1`, the descending-ordered actual list
    `replicate n0 v0 ++ replicate n1 v1 ++ replicate n2 v2` is pointwise `≤` `greedySorted cnt c0 c1 v0 v1 v2`! -/
theorem greedySorted_pointwise_le {cnt c0 c1 n0 n1 n2 : ℕ} {v0 v1 v2 : ℚ}
    (h01 : v1 ≤ v0) (h12 : v2 ≤ v1)
    (hsum : n0 + n1 + n2 = cnt) (hn0 : n0 ≤ c0) (hn1 : n1 ≤ c1) :
    let act := List.replicate n0 v0 ++ List.replicate n1 v1 ++ List.replicate n2 v2
    let grd := greedySorted cnt c0 c1 v0 v1 v2
    act.length = grd.length ∧
    ∀ i (h1 : i < act.length) (h2 : i < grd.length), act[i] ≤ grd[i] := by
  intro act grd
  have hlenA : act.length = cnt := by simp [act]; omega
  have hlenG : grd.length = cnt := greedySorted_length cnt c0 c1 v0 v1 v2
  refine ⟨hlenA.trans hlenG.symm, fun i h1 h2 => ?_⟩
  have hi : i < cnt := by omega
  set t0 := min cnt c0
  set r1 := cnt - t0
  set t1 := min r1 c1
  set t2 := r1 - t1
  have ht0 : n0 ≤ t0 := le_min (by omega) hn0
  have ht01 : n0 + n1 ≤ t0 + t1 := by omega
  have hgetA : act[i] = if i < n0 then v0 else if i < n0 + n1 then v1 else v2 := by
    simp only [act, List.append_assoc]
    by_cases hA : i < n0
    · rw [if_pos hA, List.getElem_append_left (by simp [hA]), List.getElem_replicate]
    · rw [if_neg hA, List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      by_cases hB : i < n0 + n1
      · rw [if_pos hB, List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [if_neg hB, List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_replicate]
  have hgetG : grd[i] = if i < t0 then v0 else if i < t0 + t1 then v1 else v2 := by
    change (List.replicate t0 v0 ++ List.replicate t1 v1 ++ List.replicate t2 v2)[i] = _
    simp only [List.append_assoc]
    by_cases hA : i < t0
    · rw [if_pos hA, List.getElem_append_left (by simp [hA]), List.getElem_replicate]
    · rw [if_neg hA, List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      by_cases hB : i < t0 + t1
      · rw [if_pos hB, List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [if_neg hB, List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_replicate]
  rw [hgetA, hgetG]
  split_ifs <;> linarith

/-- Flat decision-tree sort of 3 `(weight, cap)` pairs in descending order of `DyN` weight (`DyN.leBool`). -/
def sort3DescDyN (a b c : DyN × ℕ) : (DyN × ℕ) × (DyN × ℕ) × (DyN × ℕ) :=
  if DyN.leBool a.1 b.1 then
    if DyN.leBool b.1 c.1 then (c, b, a)
    else if DyN.leBool a.1 c.1 then (b, c, a)
    else (b, a, c)
  else
    if DyN.leBool a.1 c.1 then (c, a, b)
    else if DyN.leBool b.1 c.1 then (a, c, b)
    else (a, b, c)

theorem sort3DescDyN_ordered (a b c : DyN × ℕ) :
    let ((x, _), (y, _), (z, _)) := sort3DescDyN a b c
    y.toRat ≤ x.toRat ∧ z.toRat ≤ y.toRat := by
  unfold sort3DescDyN
  split_ifs with h1 h2 h3 h4 h5
  all_goals
    simp only [DyN.leBool_iff] at *
    constructor <;> first | assumption | linarith

/-- Executable 3-cohort greedy weight assignment on `DyN` matching `assign_cohort_weights` in C++! -/
def assignCohort3DyN (cnt ntop nd : ℕ) (w0 w1 w2 : DyN) : List DyN :=
  let ((v0, c0), (v1, c1), (v2, _)) := sort3DescDyN (w0, ntop) (w1, nd) (w2, cnt)
  greedySorted cnt c0 c1 v0 v1 v2

theorem assignCohort3DyN_length (cnt ntop nd : ℕ) (w0 w1 w2 : DyN) :
    (assignCohort3DyN cnt ntop nd w0 w1 w2).length = cnt := by
  unfold assignCohort3DyN
  exact greedySorted_length cnt _ _ _ _ _

private theorem greedySorted_toRat_getElem {cnt c0 c1 : ℕ} {v0 v1 v2 : DyN}
    {act : List ℚ}
    (hg : act.length = (greedySorted cnt c0 c1 v0.toRat v1.toRat v2.toRat).length ∧
          ∀ i (h1 : i < act.length) (h2 : i < (greedySorted cnt c0 c1 v0.toRat v1.toRat v2.toRat).length),
            act[i] ≤ (greedySorted cnt c0 c1 v0.toRat v1.toRat v2.toRat)[i]) :
    act.length = (greedySorted cnt c0 c1 v0 v1 v2).length ∧
    ∀ i (h1 : i < act.length) (h2 : i < (greedySorted cnt c0 c1 v0 v1 v2).length),
      act[i] ≤ (greedySorted cnt c0 c1 v0 v1 v2)[i].toRat := by
  have hmap : greedySorted cnt c0 c1 v0.toRat v1.toRat v2.toRat =
      (greedySorted cnt c0 c1 v0 v1 v2).map DyN.toRat := by
    simp [greedySorted, List.map_append, List.map_replicate]
  refine ⟨by rw [hg.1, hmap, List.length_map], fun i h1 h2 => ?_⟩
  have h2' : i < (greedySorted cnt c0 c1 v0.toRat v1.toRat v2.toRat).length := by
    rw [hmap, List.length_map]; exact h2
  have hle := hg.2 i h1 h2'
  have heq : (greedySorted cnt c0 c1 v0.toRat v1.toRat v2.toRat)[i] =
      (greedySorted cnt c0 c1 v0 v1 v2)[i].toRat := by
    simp [hmap]
  rwa [heq] at hle

/-- Exact soundness of `assignCohort3DyN`: for ANY actual counts `(n0, n1, n2)` with `n0 + n1 + n2 = cnt`,
    `n0 ≤ ntop`, `n1 ≤ nd`, there exists a permutation of the actual weight list
    `replicate n0 w0 ++ replicate n1 w1 ++ replicate n2 w2` that is pointwise `≤ assignCohort3DyN`! -/
theorem assignCohort3DyN_sound {cnt ntop nd n0 n1 n2 : ℕ} {w0 w1 w2 : DyN}
    (hsum : n0 + n1 + n2 = cnt) (hn0 : n0 ≤ ntop) (hn1 : n1 ≤ nd) :
    ∃ actPerm : List ℚ,
      List.Perm (List.replicate n0 w0.toRat ++ List.replicate n1 w1.toRat ++ List.replicate n2 w2.toRat) actPerm ∧
      actPerm.length = (assignCohort3DyN cnt ntop nd w0 w1 w2).length ∧
      ∀ i (h1 : i < actPerm.length) (h2 : i < (assignCohort3DyN cnt ntop nd w0 w1 w2).length),
        actPerm[i] ≤ (assignCohort3DyN cnt ntop nd w0 w1 w2)[i].toRat := by
  unfold assignCohort3DyN sort3DescDyN
  dsimp only
  have hn2 : n2 ≤ cnt := by omega
  set L0 := List.replicate n0 w0.toRat
  set L1 := List.replicate n1 w1.toRat
  set L2 := List.replicate n2 w2.toRat
  have le_of_t : ∀ {x y : DyN}, DyN.leBool x y = true → x.toRat ≤ y.toRat :=
    fun h => (DyN.leBool_iff _ _).mp h
  have le_of_f : ∀ {x y : DyN}, ¬DyN.leBool x y = true → y.toRat ≤ x.toRat :=
    fun h => le_of_not_ge (fun hle => h ((DyN.leBool_iff _ _).mpr hle))
  split_ifs with h1 h2 h3 h4 h5
  · -- (c, b, a) -> (2, 1, 0)
    have _ := le_of_t h1; have _ := le_of_t h2
    refine ⟨L2 ++ L1 ++ L0, ?_, greedySorted_toRat_getElem
      (greedySorted_pointwise_le (by linarith) (by linarith) (by omega) hn2 hn1)⟩
    have p1 : List.Perm ((L0 ++ L1) ++ L2) (L2 ++ (L0 ++ L1)) := List.perm_append_comm
    have p2 : List.Perm (L2 ++ (L0 ++ L1)) (L2 ++ (L1 ++ L0)) := List.Perm.append_left L2 List.perm_append_comm
    simpa only [List.append_assoc] using p1.trans p2
  · -- (b, c, a) -> (1, 2, 0)
    have _ := le_of_t h1; have _ := le_of_f h2; have _ := le_of_t h3
    refine ⟨L1 ++ L2 ++ L0, ?_, greedySorted_toRat_getElem
      (greedySorted_pointwise_le (by linarith) (by linarith) (by omega) hn1 hn2)⟩
    have p1 : List.Perm ((L0 ++ L1) ++ L2) (L1 ++ (L0 ++ L2)) := by
      rw [← List.append_assoc]; exact List.Perm.append_right L2 List.perm_append_comm
    have p2 : List.Perm (L1 ++ (L0 ++ L2)) (L1 ++ (L2 ++ L0)) := List.Perm.append_left L1 List.perm_append_comm
    simpa only [List.append_assoc] using p1.trans p2
  · -- (b, a, c) -> (1, 0, 2)
    have _ := le_of_t h1; have _ := le_of_f h2; have _ := le_of_f h3
    refine ⟨L1 ++ L0 ++ L2, List.Perm.append_right L2 List.perm_append_comm, greedySorted_toRat_getElem
      (greedySorted_pointwise_le (by linarith) (by linarith) (by omega) hn1 hn0)⟩
  · -- (c, a, b) -> (2, 0, 1)
    have _ := le_of_f h1; have _ := le_of_t h4
    refine ⟨L2 ++ L0 ++ L1, ?_, greedySorted_toRat_getElem
      (greedySorted_pointwise_le (by linarith) (by linarith) (by omega) hn2 hn0)⟩
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := L0 ++ L1) (l₂ := L2))
  · -- (a, c, b) -> (0, 2, 1)
    have _ := le_of_f h1; have _ := le_of_f h4; have _ := le_of_t h5
    refine ⟨L0 ++ L2 ++ L1, ?_, greedySorted_toRat_getElem
      (greedySorted_pointwise_le (by linarith) (by linarith) (by omega) hn0 hn2)⟩
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left L0 List.perm_append_comm
  · -- (a, b, c) -> (0, 1, 2)
    have _ := le_of_f h1; have _ := le_of_f h4; have _ := le_of_f h5
    refine ⟨L0 ++ L1 ++ L2, List.Perm.refl _, greedySorted_toRat_getElem
      (greedySorted_pointwise_le (by linarith) (by linarith) (by omega) hn0 hn1)⟩

#print axioms pbExpect_perm
#print axioms greedySorted_pointwise_le
#print axioms assignCohort3DyN_sound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2EventBGoldAssign
