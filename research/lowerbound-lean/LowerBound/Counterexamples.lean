/-
  SHRINCS-LOWERBOUND-01 — Module 6: Tightness & Separation Counterexamples

  Small, concrete, kernel-checked counterexamples demonstrating why EVERY key
  assumption in our theorems is strictly necessary, and why restricted-family
  impossibility does NOT establish impossibility across all proof architectures:

  1. `cex_tree_bound_fails_under_sharing` & `diamondChain_exponential_gap`:
     Naive unshared call-tree lower bounds fail when DAG sharing/memoization is allowed.
  2. `cex_warm_cache_breaks_work_bound`:
     Dropping `cache_init` (allowing precomputed warm cache) breaks the work lower bound.
  3. `cex_dropped_dep_breaks_work_and_span`:
     Dropping dependency availability breaks both work and span bounds.
  4. `cex_parallel_task_breaks_work_span`:
     Dropping `dur = work` (allowing internally parallel tasks) breaks `chainWork ≤ horizon`.
  5. `cex_recomputation_breaks_frontier_mem`:
     Dropping `NoRecomputation` breaks the persistent-frontier cut memory bound (exact
     4-node space-time tradeoff: no-recomp requires `peakMem ≥ 9`, while eviction +
     recomputation achieves `peakMem = 6` at `totalWork = 5`).
  6. `cex_work_fits_span_fails`, `cex_span_fits_work_fails`, `cex_wall_fits_cpu_budget_fails`:
     Explicit three-way separation between total CPU work and elapsed wall time.
  7. `cex_architecture_escape` & `cex_witness_collapses_span_not_work`:
     A different proof architecture outside the restricted family certifies the exact same
     semantic claim well within budget; and oracle-supplied intermediate witnesses collapse
     dependency depth (span) without reducing mandatory Bellman-check work.
-/
import LowerBound.Budget

set_option autoImplicit false

namespace LowerBound

/-! ### Verified Decidable Schedule Constructor -/

/-- Verified boolean checker constructor for finite `AdmissibleSchedule` instances. -/
def mkAdmissibleSchedule {n : Nat} (W : Workload n)
    (horizon cores : Nat) (runs : List (Run W horizon))
    (cache : Fin (horizon + 1) → Fin n → Bool)
    (hcap : (List.finRange horizon).all
      (fun t => decide ((runs.map (fun r => r.alloc t)).sum ≤ cores)) = true)
    (hinit : (List.finRange n).all (fun v => !cache ⟨0, Nat.zero_lt_succ horizon⟩ v) = true)
    (hsound : (List.finRange horizon).all (fun t =>
      (List.finRange n).all (fun v =>
        !cache ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ v ||
        cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ v ||
        runs.any (fun r => r.node == v && r.finishTick == t.val + 1))) = true)
    (hready : runs.all (fun r =>
      (W.deps r.node).all (fun u =>
        cache ⟨r.startTick, Nat.lt_succ_of_le (Nat.le_trans r.start_le_finish r.finish_le_horizon)⟩ u)) = true)
    (hactive : runs.all (fun r =>
      (W.deps r.node).all (fun u =>
        (List.finRange horizon).all (fun t =>
          !(decide (0 < r.alloc t)) || cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ u))) = true)
    (htarg : W.targets.all (fun target =>
      (List.finRange (horizon + 1)).any (fun t => cache t target)) = true) :
    AdmissibleSchedule W where
  horizon := horizon
  cores := cores
  runs := runs
  cache := cache
  cap_ok t := of_decide_eq_true (List.all_eq_true.mp hcap t (List.mem_finRange t))
  cache_init v := by
    have h := List.all_eq_true.mp hinit v (List.mem_finRange v)
    revert h
    cases cache ⟨0, Nat.zero_lt_succ horizon⟩ v <;> decide
  cache_sound t v hnext := by
    have h1 := List.all_eq_true.mp hsound t (List.mem_finRange t)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [hnext, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
    cases h2 with
    | inl hprev => exact Or.inl hprev
    | inr hany =>
      rcases List.any_eq_true.mp hany with ⟨r, hr_mem, hpair⟩
      rcases Bool.and_eq_true_iff.mp hpair with ⟨hnode, hfin⟩
      exact Or.inr ⟨r, hr_mem, beq_iff_eq.mp hnode, beq_iff_eq.mp hfin⟩
  deps_ready_at_start r hr u hu :=
    List.all_eq_true.mp (List.all_eq_true.mp hready r hr) u hu
  deps_cached_while_active r hr u hu t hpos := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hactive r hr) u hu)
      t (List.mem_finRange t)
    simp only [decide_eq_true hpos, Bool.not_true, Bool.false_or] at h1
    exact h1
  targets_produced target ht := by
    have h1 := List.all_eq_true.mp htarg target ht
    rcases List.any_eq_true.mp h1 with ⟨t, _, hct⟩
    exact ⟨t, hct⟩

/-- Helper constructor for a single-tick 1-core run at tick `k`. -/
def unitRun {n : Nat} (W : Workload n) (horizon : Nat) (v : Fin n)
    (k : Nat) (hk : k < horizon) (hw : W.work v ≤ 1) : Run W horizon where
  node := v
  alloc t := if t.val == k then 1 else 0
  startTick := k
  finishTick := k + 1
  start_le_finish := Nat.le_succ k
  finish_le_horizon := hk
  active_bounds t ht := by
    by_cases heq : t.val = k
    · subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · have hfalse : (t.val == k) = false := beq_false_of_ne heq
      simp [hfalse] at ht
  work_complete := by
    have hind : ((List.finRange horizon).map
        (fun t : Fin horizon => if (⟨k, hk⟩ : Fin horizon) == t then 1 else 0)).sum = 1 :=
      sum_map_indicator_eq (List.finRange horizon) (List.nodup_finRange horizon)
        ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩) 1
    have hEq : ((List.finRange horizon).map (fun t : Fin horizon => if t.val == k then 1 else 0)) =
        ((List.finRange horizon).map
          (fun t : Fin horizon => if (⟨k, hk⟩ : Fin horizon) == t then 1 else 0)) := by
      apply List.map_congr_left
      intro t _
      by_cases h : t.val = k
      · have hf : (⟨k, hk⟩ : Fin horizon) = t := Fin.ext h.symm
        simp [h, hf]
      · have h1 : (t.val == k) = false := beq_false_of_ne h
        have h2 : ((⟨k, hk⟩ : Fin horizon) == t) = false := by
          apply beq_false_of_ne
          intro heq
          exact h (congrArg Fin.val heq).symm
        simp [h1, h2]
    rw [hEq, hind]
    exact hw

/-! ### Counterexample 1: DAG Sharing / Memoization Defeats Unshared Tree Bounds -/

/-- 4-node diamond DAG: `0` feeds both `1` and `2`, both feed target `3`. -/
def diamondDAG : Workload 4 where
  deps v := match v.val with
    | 0 => []
    | 1 => [⟨0, by decide⟩]
    | 2 => [⟨0, by decide⟩]
    | _ => [⟨1, by decide⟩, ⟨2, by decide⟩]
  targets := [⟨3, by decide⟩]
  work _ := 1
  dur _ := 1
  mem _ := 1
  scratch _ := 0

/-- Admissible memoizing schedule for `diamondDAG`: `0` runs once at tick 0 and is reused
    by both `1` and `2` concurrently at tick 1, then `3` runs at tick 2. Total work = 4. -/
def diamondSchedule : AdmissibleSchedule diamondDAG :=
  mkAdmissibleSchedule diamondDAG 3 2
    [ unitRun diamondDAG 3 ⟨0, by decide⟩ 0 (by decide) (by decide),
      unitRun diamondDAG 3 ⟨1, by decide⟩ 1 (by decide) (by decide),
      unitRun diamondDAG 3 ⟨2, by decide⟩ 1 (by decide) (by decide),
      unitRun diamondDAG 3 ⟨3, by decide⟩ 2 (by decide) (by decide) ]
    (fun t v => match t.val, v.val with
      | 0, _ => false
      | 1, 0 => true
      | 2, 1 => true
      | 2, 2 => true
      | 3, 3 => true
      | _, _ => false)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_tree_bound_fails_under_sharing :
    let B : ResourceBudget := ⟨2, 3, 4, 4⟩
    treeWorkFuel diamondDAG 4 ⟨3, by decide⟩ = 5 ∧
    minMandatoryWork diamondDAG = 4 ∧
    totalWork diamondSchedule = 4 ∧
    Qualifies diamondDAG B diamondSchedule :=
  ⟨by decide, by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Parametric `k`-stage diamond chain on `3k + 1` nodes:
    Stage `i` has two parallel copies `3i+1` and `3i+2` both depending on `3i`,
    merged at `3i+3`. Shared mandatory DAG work is `≤ 3k + 1`, while unshared
    call-tree work grows at least exponentially (`≥ 2^k`). -/
def diamondChain (k : Nat) : Workload (3 * k + 1) where
  deps v :=
    if h0 : v.val = 0 then []
    else if h1 : v.val % 3 = 1 then [⟨v.val - 1, by omega⟩]
    else if h2 : v.val % 3 = 2 then [⟨v.val - 2, by omega⟩]
    else [⟨v.val - 2, by omega⟩, ⟨v.val - 1, by omega⟩]
  targets := [⟨3 * k, by omega⟩]
  work _ := 1
  dur _ := 1
  mem _ := 1
  scratch _ := 0

theorem diamondChain_dag_work_le (k : Nat) :
    minMandatoryWork (diamondChain k) ≤ 3 * k + 1 := by
  unfold minMandatoryWork sumFin
  have h1 : ((List.finRange (3 * k + 1)).map
      (fun v => if mandatoryBool (diamondChain k) v then (diamondChain k).work v else 0)).sum ≤
      ((List.finRange (3 * k + 1)).map (fun _ => 1)).sum := by
    apply sum_map_le_of_forall_le
    intro v _
    cases mandatoryBool (diamondChain k) v <;> simp [diamondChain]
  have hconst : ∀ (xs : List (Fin (3 * k + 1))), (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ tl ih => simp [ih]; omega
  rw [hconst, List.length_finRange] at h1
  exact h1

theorem diamondChain_tree_work_ge_pow (k : Nat) :
    ∀ (j : Nat) (hle : j ≤ k),
      2 ^ j ≤ treeWorkFuel (diamondChain k) (2 * j + 1) ⟨3 * j, by omega⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [treeWorkFuel, diamondChain]
  | succ j ih =>
    intro hle
    have h3j_ne0 : 3 * (j + 1) ≠ 0 := by omega
    have h3j_m1 : (3 * (j + 1)) % 3 ≠ 1 := by omega
    have h3j_m2 : (3 * (j + 1)) % 3 ≠ 2 := by omega
    have h1_m1 : (3 * j + 1) % 3 = 1 := by omega
    have h2_m2 : (3 * j + 2) % 3 = 2 := by omega
    have hsub1 : (⟨3 * (j + 1) - 2, by omega⟩ : Fin (3 * k + 1)) = ⟨3 * j + 1, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    have hsub2 : (⟨3 * (j + 1) - 1, by omega⟩ : Fin (3 * k + 1)) = ⟨3 * j + 2, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    have hdtop : (diamondChain k).deps ⟨3 * (j + 1), by omega⟩ =
        [⟨3 * j + 1, by omega⟩, ⟨3 * j + 2, by omega⟩] := by
      unfold diamondChain
      dsimp only
      rw [dif_neg h3j_ne0, dif_neg h3j_m1, dif_neg h3j_m2, hsub1, hsub2]
    have hd1 : (diamondChain k).deps ⟨3 * j + 1, by omega⟩ = [⟨3 * j, by omega⟩] := by
      unfold diamondChain
      dsimp only
      rw [dif_neg (by omega), dif_pos h1_m1]
      rfl
    have hd2 : (diamondChain k).deps ⟨3 * j + 2, by omega⟩ = [⟨3 * j, by omega⟩] := by
      unfold diamondChain
      dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos h2_m2]
      rfl
    have ht1 : treeWorkFuel (diamondChain k) (2 * j + 2) ⟨3 * j + 1, by omega⟩ =
        1 + treeWorkFuel (diamondChain k) (2 * j + 1) ⟨3 * j, by omega⟩ := by
      show 1 + ((diamondChain k).deps ⟨3 * j + 1, by omega⟩ |>.map
        (treeWorkFuel (diamondChain k) (2 * j + 1))).sum = _
      rw [hd1]; simp
    have ht2 : treeWorkFuel (diamondChain k) (2 * j + 2) ⟨3 * j + 2, by omega⟩ =
        1 + treeWorkFuel (diamondChain k) (2 * j + 1) ⟨3 * j, by omega⟩ := by
      show 1 + ((diamondChain k).deps ⟨3 * j + 2, by omega⟩ |>.map
        (treeWorkFuel (diamondChain k) (2 * j + 1))).sum = _
      rw [hd2]; simp
    have hstep : treeWorkFuel (diamondChain k) (2 * (j + 1) + 1) ⟨3 * (j + 1), by omega⟩ =
        1 + (1 + treeWorkFuel (diamondChain k) (2 * j + 1) ⟨3 * j, by omega⟩) +
            (1 + treeWorkFuel (diamondChain k) (2 * j + 1) ⟨3 * j, by omega⟩) := by
      show 1 + ((diamondChain k).deps ⟨3 * (j + 1), by omega⟩ |>.map
        (treeWorkFuel (diamondChain k) (2 * j + 2))).sum = _
      rw [hdtop]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ht1, ht2]
      omega
    have hih := ih (by omega)
    rw [hstep, Nat.pow_succ]
    omega

theorem diamondChain_exponential_gap (k : Nat) :
    minMandatoryWork (diamondChain k) ≤ 3 * k + 1 ∧
    2 ^ k ≤ treeWorkFuel (diamondChain k) (2 * k + 1) ⟨3 * k, by omega⟩ :=
  ⟨diamondChain_dag_work_le k, diamondChain_tree_work_ge_pow k k (Nat.le_refl k)⟩

/-! ### Counterexample 2: Dropping `cache_init` (Warm Cache) Breaks the Work Lower Bound -/

/-- 2-node chain `0 → 1`: task `0` is expensive (`work = 100`), target `1` is cheap (`work = 1`). -/
def chain2 : Workload 2 where
  deps v := if v.val == 1 then [⟨0, by decide⟩] else []
  targets := [⟨1, by decide⟩]
  work v := if v.val == 0 then 100 else 1
  dur v := if v.val == 0 then 100 else 1
  mem _ := 1
  scratch _ := 0

/-- Weakened schedule model dropping ONLY `cache_init` (allowing pre-cached artifacts at `t = 0`). -/
structure WarmCacheSchedule {n : Nat} (W : Workload n) where
  horizon : Nat
  cores : Nat
  runs : List (Run W horizon)
  cache : Fin (horizon + 1) → Fin n → Bool
  cap_ok : ∀ t : Fin horizon, (runs.map (fun r => r.alloc t)).sum ≤ cores
  cache_sound : ∀ (t : Fin horizon) (v : Fin n),
    cache ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ v = true →
    cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ v = true ∨
      ∃ r ∈ runs, r.node = v ∧ r.finishTick = t.val + 1
  deps_ready_at_start : ∀ r ∈ runs, ∀ u ∈ W.deps r.node,
    cache ⟨r.startTick, Nat.lt_succ_of_le (Nat.le_trans r.start_le_finish r.finish_le_horizon)⟩ u = true
  deps_cached_while_active : ∀ r ∈ runs, ∀ u ∈ W.deps r.node, ∀ t : Fin horizon,
    0 < r.alloc t → cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ u = true
  targets_produced : ∀ target ∈ W.targets, ∃ t : Fin (horizon + 1), cache t target = true

def WarmCacheSchedule.totalWork {n : Nat} {W : Workload n} (S : WarmCacheSchedule W) : Nat :=
  ((List.finRange S.horizon).map (fun t => (S.runs.map (fun r => r.alloc t)).sum)).sum

def mkWarmCacheSchedule {n : Nat} (W : Workload n)
    (horizon cores : Nat) (runs : List (Run W horizon))
    (cache : Fin (horizon + 1) → Fin n → Bool)
    (hcap : (List.finRange horizon).all
      (fun t => decide ((runs.map (fun r => r.alloc t)).sum ≤ cores)) = true)
    (hsound : (List.finRange horizon).all (fun t =>
      (List.finRange n).all (fun v =>
        !cache ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ v ||
        cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ v ||
        runs.any (fun r => r.node == v && r.finishTick == t.val + 1))) = true)
    (hready : runs.all (fun r =>
      (W.deps r.node).all (fun u =>
        cache ⟨r.startTick, Nat.lt_succ_of_le (Nat.le_trans r.start_le_finish r.finish_le_horizon)⟩ u)) = true)
    (hactive : runs.all (fun r =>
      (W.deps r.node).all (fun u =>
        (List.finRange horizon).all (fun t =>
          !(decide (0 < r.alloc t)) || cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ u))) = true)
    (htarg : W.targets.all (fun target =>
      (List.finRange (horizon + 1)).any (fun t => cache t target)) = true) :
    WarmCacheSchedule W where
  horizon := horizon
  cores := cores
  runs := runs
  cache := cache
  cap_ok t := of_decide_eq_true (List.all_eq_true.mp hcap t (List.mem_finRange t))
  cache_sound t v hnext := by
    have h1 := List.all_eq_true.mp hsound t (List.mem_finRange t)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [hnext, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
    cases h2 with
    | inl hprev => exact Or.inl hprev
    | inr hany =>
      rcases List.any_eq_true.mp hany with ⟨r, hr_mem, hpair⟩
      rcases Bool.and_eq_true_iff.mp hpair with ⟨hnode, hfin⟩
      exact Or.inr ⟨r, hr_mem, beq_iff_eq.mp hnode, beq_iff_eq.mp hfin⟩
  deps_ready_at_start r hr u hu :=
    List.all_eq_true.mp (List.all_eq_true.mp hready r hr) u hu
  deps_cached_while_active r hr u hu t hpos := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hactive r hr) u hu)
      t (List.mem_finRange t)
    simp only [decide_eq_true hpos, Bool.not_true, Bool.false_or] at h1
    exact h1
  targets_produced target ht := by
    have h1 := List.all_eq_true.mp htarg target ht
    rcases List.any_eq_true.mp h1 with ⟨t, _, hct⟩
    exact ⟨t, hct⟩

def warmChain2Schedule : WarmCacheSchedule chain2 :=
  mkWarmCacheSchedule chain2 1 1
    [unitRun chain2 1 ⟨1, by decide⟩ 0 (by decide) (by decide)]
    (fun t v => match t.val, v.val with
      | 0, 0 => true   -- Pre-populated warm cache!
      | 1, 1 => true
      | _, _ => false)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_warm_cache_breaks_work_bound :
    minMandatoryWork chain2 = 101 ∧
    (∀ S : AdmissibleSchedule chain2, 101 ≤ totalWork S) ∧
    warmChain2Schedule.totalWork = 1 := by
  refine ⟨by decide, ?_, by decide⟩
  intro S
  have h := work_lower_bound chain2 S
  have hm : minMandatoryWork chain2 = 101 := by decide
  omega

/-! ### Counterexample 3: Dropping Dependency Availability Breaks Both Work and Span -/

/-- Weakened schedule model dropping ONLY dependency availability (`deps_ready_at_start` and
    `deps_cached_while_active`), while keeping `cache_init`, `cache_sound`, and `targets_produced`. -/
structure UncheckedDepSchedule {n : Nat} (W : Workload n) where
  horizon : Nat
  cores : Nat
  runs : List (Run W horizon)
  cache : Fin (horizon + 1) → Fin n → Bool
  cap_ok : ∀ t : Fin horizon, (runs.map (fun r => r.alloc t)).sum ≤ cores
  cache_init : ∀ v : Fin n, cache ⟨0, Nat.zero_lt_succ horizon⟩ v = false
  cache_sound : ∀ (t : Fin horizon) (v : Fin n),
    cache ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ v = true →
    cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ v = true ∨
      ∃ r ∈ runs, r.node = v ∧ r.finishTick = t.val + 1
  targets_produced : ∀ target ∈ W.targets, ∃ t : Fin (horizon + 1), cache t target = true

def UncheckedDepSchedule.totalWork {n : Nat} {W : Workload n} (S : UncheckedDepSchedule W) : Nat :=
  ((List.finRange S.horizon).map (fun t => (S.runs.map (fun r => r.alloc t)).sum)).sum

def mkUncheckedDepSchedule {n : Nat} (W : Workload n)
    (horizon cores : Nat) (runs : List (Run W horizon))
    (cache : Fin (horizon + 1) → Fin n → Bool)
    (hcap : (List.finRange horizon).all
      (fun t => decide ((runs.map (fun r => r.alloc t)).sum ≤ cores)) = true)
    (hinit : (List.finRange n).all (fun v => !cache ⟨0, Nat.zero_lt_succ horizon⟩ v) = true)
    (hsound : (List.finRange horizon).all (fun t =>
      (List.finRange n).all (fun v =>
        !cache ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ v ||
        cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ v ||
        runs.any (fun r => r.node == v && r.finishTick == t.val + 1))) = true)
    (htarg : W.targets.all (fun target =>
      (List.finRange (horizon + 1)).any (fun t => cache t target)) = true) :
    UncheckedDepSchedule W where
  horizon := horizon
  cores := cores
  runs := runs
  cache := cache
  cap_ok t := of_decide_eq_true (List.all_eq_true.mp hcap t (List.mem_finRange t))
  cache_init v := by
    have h := List.all_eq_true.mp hinit v (List.mem_finRange v)
    revert h
    cases cache ⟨0, Nat.zero_lt_succ horizon⟩ v <;> decide
  cache_sound t v hnext := by
    have h1 := List.all_eq_true.mp hsound t (List.mem_finRange t)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [hnext, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
    cases h2 with
    | inl hprev => exact Or.inl hprev
    | inr hany =>
      rcases List.any_eq_true.mp hany with ⟨r, hr_mem, hpair⟩
      rcases Bool.and_eq_true_iff.mp hpair with ⟨hnode, hfin⟩
      exact Or.inr ⟨r, hr_mem, beq_iff_eq.mp hnode, beq_iff_eq.mp hfin⟩
  targets_produced target ht := by
    have h1 := List.all_eq_true.mp htarg target ht
    rcases List.any_eq_true.mp h1 with ⟨t, _, hct⟩
    exact ⟨t, hct⟩

def uncheckedChain2Schedule : UncheckedDepSchedule chain2 :=
  mkUncheckedDepSchedule chain2 1 1
    [unitRun chain2 1 ⟨1, by decide⟩ 0 (by decide) (by decide)]
    (fun t v => match t.val, v.val with
      | 1, 1 => true
      | _, _ => false)
    (by decide) (by decide) (by decide) (by decide)

theorem cex_dropped_dep_breaks_work_and_span :
    minMandatoryWork chain2 = 101 ∧
    chainDur chain2 [⟨1, by decide⟩, ⟨0, by decide⟩] = 101 ∧
    DepChain chain2 [⟨1, by decide⟩, ⟨0, by decide⟩] ∧
    uncheckedChain2Schedule.totalWork = 1 ∧
    uncheckedChain2Schedule.horizon = 1 := by
  refine ⟨by decide, by decide, ?_, by decide, rfl⟩
  refine ⟨⟨1, by decide⟩, by decide, ?_⟩
  exact DepPath.step (DepPath.single ⟨0, by decide⟩) (by decide)

/-! ### Counterexample 4: Internally Parallel Tasks Break Naive Work-as-Span Bound -/

/-- 2-node chain where each task has `work = 4` but internal parallelizability `dur = 2`. -/
def parChain2 : Workload 2 where
  deps v := if v.val == 1 then [⟨0, by decide⟩] else []
  targets := [⟨1, by decide⟩]
  work _ := 4
  dur _ := 2
  mem _ := 1
  scratch _ := 0

def parRun2 (v : Fin 2) (t0 : Nat) (ht : t0 + 2 ≤ 4) : Run parChain2 4 where
  node := v
  alloc t := if t.val == t0 || t.val == t0 + 1 then 2 else 0
  startTick := t0
  finishTick := t0 + 2
  start_le_finish := by omega
  finish_le_horizon := ht
  active_bounds t hpos := by
    by_cases h1 : t.val = t0
    · omega
    · by_cases h2 : t.val = t0 + 1
      · omega
      · have hb1 : (t.val == t0) = false := beq_false_of_ne h1
        have hb2 : (t.val == t0 + 1) = false := beq_false_of_ne h2
        simp [hb1, hb2] at hpos
  work_complete := by
    change 4 ≤ ((List.finRange 4).map (fun t => if t.val == t0 || t.val == t0 + 1 then 2 else 0)).sum
    have hcases : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide

def parChain2Schedule : AdmissibleSchedule parChain2 :=
  mkAdmissibleSchedule parChain2 4 2
    [parRun2 ⟨0, by decide⟩ 0 (by decide), parRun2 ⟨1, by decide⟩ 2 (by decide)]
    (fun t v => match t.val, v.val with
      | 2, 0 => true
      | 3, 0 => true
      | 4, 1 => true
      | _, _ => false)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_parallel_task_breaks_work_span :
    let c : List (Fin 2) := [⟨1, by decide⟩, ⟨0, by decide⟩]
    DepChain parChain2 c ∧
    RespectsDuration parChain2 parChain2Schedule ∧
    chainWork parChain2 c = 8 ∧
    chainDur parChain2 c = 4 ∧
    parChain2Schedule.horizon = 4 := by
  refine ⟨⟨⟨1, by decide⟩, by decide, DepPath.step (DepPath.single ⟨0, by decide⟩) (by decide)⟩,
          ?_, by decide, by decide, rfl⟩
  intro r hr
  have hcheck : parChain2Schedule.runs.all
      (fun x => decide (x.startTick + parChain2.dur x.node ≤ x.finishTick)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hcheck r hr)

/-! ### Counterexample 5: Eviction + Recomputation Beats Persistent-Frontier Cut Memory Bound -/

/-- 4-node space-time tradeoff DAG:
    - `0` (`mem = 3, scratch = 0`) feeds `1` and `3`
    - `1` (`mem = 3, scratch = 0`) feeds `2`
    - `2` (`mem = 1, scratch = 3`) feeds `3`
    - `3` (`mem = 1, scratch = 0`) is the target.
    Without recomputation, `0` and `1` must BOTH remain cached while `2` runs (`peakMem ≥ 9`).
    With eviction + recomputation of `0`, `peakMem = 6` at `totalWork = 5 > 4`. -/
def pebblingDAG : Workload 4 where
  deps v := match v.val with
    | 0 => []
    | 1 => [⟨0, by decide⟩]
    | 2 => [⟨1, by decide⟩]
    | _ => [⟨0, by decide⟩, ⟨2, by decide⟩]
  targets := [⟨3, by decide⟩]
  work _ := 1
  dur _ := 1
  mem v := match v.val with
    | 0 => 3
    | 1 => 3
    | 2 => 1
    | _ => 1
  scratch v := if v.val == 2 then 3 else 0

/-- Under `NoRecomputation`, EVERY admissible schedule of `pebblingDAG` has `peakMem ≥ 9`. -/
theorem pebblingDAG_no_recomp_mem_ge_9 (S : AdmissibleSchedule pebblingDAG)
    (hnr : NoRecomputation pebblingDAG S) : 9 ≤ peakMem S := by
  have hm3 : Mandatory pebblingDAG ⟨3, by decide⟩ :=
    ⟨⟨3, by decide⟩, by decide, Reachable.refl _⟩
  rcases mandatory_executed S hm3 with ⟨r3, hr3_mem, hr3_node⟩
  have hcache2 := S.deps_ready_at_start r3 hr3_mem ⟨2, by decide⟩ (by rw [hr3_node]; decide)
  rcases exists_run_of_cache S r3.startTick
    (Nat.lt_succ_of_le (Nat.le_trans r3.start_le_finish r3.finish_le_horizon))
    ⟨2, by decide⟩ hcache2 with ⟨r2, hr2_mem, hr2_node, hr2_le_r3⟩
  have hcache1 := S.deps_ready_at_start r2 hr2_mem ⟨1, by decide⟩ (by rw [hr2_node]; decide)
  rcases exists_run_of_cache S r2.startTick
    (Nat.lt_succ_of_le (Nat.le_trans r2.start_le_finish r2.finish_le_horizon))
    ⟨1, by decide⟩ hcache1 with ⟨r1, hr1_mem, hr1_node, hr1_le_r2⟩
  have hcache0 := S.deps_ready_at_start r1 hr1_mem ⟨0, by decide⟩ (by rw [hr1_node]; decide)
  rcases exists_run_of_cache S r1.startTick
    (Nat.lt_succ_of_le (Nat.le_trans r1.start_le_finish r1.finish_le_horizon))
    ⟨0, by decide⟩ hcache0 with ⟨r0, hr0_mem, hr0_node, hr0_le_r1⟩
  rcases r2.exists_active_tick (by rw [hr2_node]; decide) with ⟨t, ht_pos⟩
  have ht_bds := r2.active_bounds t ht_pos
  have hc1_t : S.cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ⟨1, by decide⟩ = true :=
    S.deps_cached_while_active r2 hr2_mem ⟨1, by decide⟩ (by rw [hr2_node]; decide) t ht_pos
  have hr0_le_t : r0.finishTick ≤ t.val := by
    have h1 := r1.start_le_finish
    omega
  have ht_le_r3 : t.val ≤ r3.startTick := by omega
  have hc0_t : S.cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ⟨0, by decide⟩ = true :=
    no_recomp_cached_between S hnr hr0_mem hr0_node hr3_mem
      (by rw [hr3_node]; decide) t.val (Nat.lt_succ_of_lt t.isLt) hr0_le_t ht_le_r3
  have hcm : 6 ≤ cacheMem S ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ := by
    have hp := sumFin_pair (P := S.cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
      (f := pebblingDAG.mem) (u := ⟨0, by decide⟩) (v := ⟨1, by decide⟩)
      (by decide) hc0_t hc1_t
    simpa [pebblingDAG, cacheMem] using hp
  have hsc : 3 ≤ scratchAt S t := by
    unfold scratchAt activeRunsAt
    have hr2_act : r2 ∈ S.runs.filter (fun x => decide (0 < x.alloc t)) :=
      List.mem_filter.mpr ⟨hr2_mem, decide_eq_true ht_pos⟩
    have h1 := sum_map_single_le _ (fun x : Run pebblingDAG S.horizon => pebblingDAG.scratch x.node) hr2_act
    simpa [hr2_node, pebblingDAG] using h1
  have hpeak := memAt_le_peakMem S t
  unfold memAt at hpeak
  omega

/-- Explicit admissible schedule of `pebblingDAG` WITH eviction + recomputation of node `0`:
    Tick 0: compute `0`; Tick 1: compute `1` and evict `0`; Tick 2: compute `2` (peak mem = 6!)
    and evict `1`; Tick 3: recompute `0`; Tick 4: compute `3`. -/
def pebblingRecompSchedule : AdmissibleSchedule pebblingDAG :=
  mkAdmissibleSchedule pebblingDAG 5 1
    [ unitRun pebblingDAG 5 ⟨0, by decide⟩ 0 (by decide) (by decide),
      unitRun pebblingDAG 5 ⟨1, by decide⟩ 1 (by decide) (by decide),
      unitRun pebblingDAG 5 ⟨2, by decide⟩ 2 (by decide) (by decide),
      unitRun pebblingDAG 5 ⟨0, by decide⟩ 3 (by decide) (by decide),
      unitRun pebblingDAG 5 ⟨3, by decide⟩ 4 (by decide) (by decide) ]
    (fun t v => match t.val, v.val with
      | 1, 0 => true
      | 2, 1 => true   -- Evict 0 before running 2!
      | 3, 2 => true   -- Evict 1 after running 2!
      | 4, 0 => true   -- Recomputed 0!
      | 4, 2 => true
      | 5, 3 => true
      | _, _ => false)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_recomputation_breaks_frontier_mem :
    (∀ S : AdmissibleSchedule pebblingDAG, NoRecomputation pebblingDAG S → 9 ≤ peakMem S) ∧
    minMandatoryWork pebblingDAG = 4 ∧
    peakMem pebblingRecompSchedule = 6 ∧
    totalWork pebblingRecompSchedule = 5 :=
  ⟨pebblingDAG_no_recomp_mem_ge_9, by decide, by decide, by decide⟩

/-! ### Counterexample 6: Three-Way Separation Between Total CPU Work and Elapsed Wall Time -/

/-- 6a: Total CPU work fits `maxCpuWork = 20`, yet dependency span `11 > 10 = maxWall` fails. -/
def longSpanWorkload : Workload 1 where
  deps _ := []
  targets := [⟨0, by decide⟩]
  work _ := 12
  dur _ := 11
  mem _ := 1
  scratch _ := 0

theorem cex_work_fits_span_fails :
    let B : ResourceBudget := ⟨2, 10, 20, 10⟩
    minMandatoryWork longSpanWorkload = 12 ∧
    minMandatoryWork longSpanWorkload ≤ B.maxCpuWork ∧
    (∀ S : AdmissibleSchedule longSpanWorkload,
      RespectsDuration longSpanWorkload S → ¬ Qualifies longSpanWorkload B S) := by
  refine ⟨by decide, by decide, ?_⟩
  exact infeasible_of_span_exceeded longSpanWorkload ⟨2, 10, 20, 10⟩ [⟨0, by decide⟩]
    ⟨⟨0, by decide⟩, by decide, DepPath.single _⟩ (by decide)

/-- 6b: Span `5 ≤ 10 = maxWall` fits easily, yet mandatory work `21 > 2 * 10` fails on 2 cores
    (while succeeding on 3 cores). -/
def wideWorkWorkload : Workload 3 where
  deps _ := []
  targets := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  work _ := 7
  dur _ := 5
  mem _ := 1
  scratch _ := 0

def wideRun (v : Fin 3) : Run wideWorkWorkload 7 where
  node := v
  alloc _ := 1
  startTick := 0
  finishTick := 7
  start_le_finish := by decide
  finish_le_horizon := by decide
  active_bounds t _ := ⟨Nat.zero_le _, t.isLt⟩
  work_complete := by
    change 7 ≤ ((List.finRange 7).map (fun _ => 1)).sum
    decide

def wideSchedule3Cores : AdmissibleSchedule wideWorkWorkload :=
  mkAdmissibleSchedule wideWorkWorkload 7 3
    [wideRun ⟨0, by decide⟩, wideRun ⟨1, by decide⟩, wideRun ⟨2, by decide⟩]
    (fun t _ => decide (t.val = 7))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_span_fits_work_fails :
    let B2 : ResourceBudget := ⟨2, 10, 21, 10⟩
    let B3 : ResourceBudget := ⟨3, 10, 21, 10⟩
    minMandatoryWork wideWorkWorkload = 21 ∧
    (∀ S : AdmissibleSchedule wideWorkWorkload, ¬ Qualifies wideWorkWorkload B2 S) ∧
    Qualifies wideWorkWorkload B3 wideSchedule3Cores := by
  refine ⟨by decide, ?_, ⟨by decide, by decide, by decide, by decide⟩⟩
  intro S hqual
  have hpar := mandatory_work_le_cores_mul_horizon wideWorkWorkload S
  have hm : minMandatoryWork wideWorkWorkload = 21 := by decide
  have hmul : S.cores * S.horizon ≤ 2 * 10 := Nat.mul_le_mul hqual.1 hqual.2.1
  omega

/-- 6c: Schedule beats wall time (`horizon = 8 ≤ 10`) on 2 cores, yet total CPU work
    (`16`) strictly exceeds elapsed wall time and violates `maxCpuWork = 12`. -/
def dual8Workload : Workload 2 where
  deps _ := []
  targets := [⟨0, by decide⟩, ⟨1, by decide⟩]
  work _ := 8
  dur _ := 8
  mem _ := 1
  scratch _ := 0

def dual8Run (v : Fin 2) : Run dual8Workload 8 where
  node := v
  alloc _ := 1
  startTick := 0
  finishTick := 8
  start_le_finish := by decide
  finish_le_horizon := by decide
  active_bounds t _ := ⟨Nat.zero_le _, t.isLt⟩
  work_complete := by
    change 8 ≤ ((List.finRange 8).map (fun _ => 1)).sum
    decide

def dual8Schedule : AdmissibleSchedule dual8Workload :=
  mkAdmissibleSchedule dual8Workload 8 2
    [dual8Run ⟨0, by decide⟩, dual8Run ⟨1, by decide⟩]
    (fun t _ => decide (t.val = 8))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_wall_fits_cpu_budget_fails :
    let B : ResourceBudget := ⟨2, 10, 12, 10⟩
    dual8Schedule.horizon = 8 ∧
    dual8Schedule.horizon ≤ B.maxWall ∧
    totalWork dual8Schedule = 16 ∧
    ¬ Qualifies dual8Workload B dual8Schedule := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  intro hq
  have h1 : totalWork dual8Schedule = 16 := by decide
  have h2 : totalWork dual8Schedule ≤ 12 := hq.2.2.1
  omega

/-! ### Counterexample 7: Restricted-Family Impossibility Does NOT Rule Out Other Architectures -/

def sampleSpec : Prop := 2 + 2 = 4

/-- A restricted verifier family whose members all have `minMandatoryWork ≥ 25`. -/
def heavyRestrictedFamily : RestrictedVerifierFamily sampleSpec where
  member inst := inst.semanticClaim = sampleSpec ∧ 25 ≤ minMandatoryWork inst.workload
  certifies_spec _ h := h.1
  workFloor := 25
  mandatory_floor _ h := h.2

/-- An alternative proof architecture outside `heavyRestrictedFamily` certifying the EXACT
    same semantic statement `sampleSpec` via `diamondDAG` (`minMandatoryWork = 4`). -/
def lightArchitectureInstance : VerifierInstance where
  numTasks := 4
  workload := diamondDAG
  semanticClaim := sampleSpec

theorem cex_architecture_escape :
    let B : ResourceBudget := ⟨2, 10, 20, 10⟩
    (∀ inst, heavyRestrictedFamily.member inst →
      ∀ S : AdmissibleSchedule inst.workload, ¬ Qualifies inst.workload B S) ∧
    lightArchitectureInstance.semanticClaim = sampleSpec ∧
    Qualifies lightArchitectureInstance.workload B diamondSchedule := by
  refine ⟨family_infeasible_of_cpu_budget heavyRestrictedFamily ⟨2, 10, 20, 10⟩ (by decide),
          rfl, ⟨by decide, by decide, by decide, by decide⟩⟩

/-! ### Counterexample 8: Oracle-Supplied Intermediate Witnesses Collapse Span, NOT Mandatory Work -/

/-- 4-stage sequential DP chain (`0 → 1 → 2 → 3`): `minMandatoryWork = 4`, `span = 4`. -/
def seqDP4 : Workload 4 where
  deps v := match v.val with
    | 0 => []
    | 1 => [⟨0, by decide⟩]
    | 2 => [⟨1, by decide⟩]
    | _ => [⟨2, by decide⟩]
  targets := [⟨3, by decide⟩]
  work _ := 1
  dur _ := 1
  mem _ := 1
  scratch _ := 0

/-- Witness-assisted parallel Bellman-check workload (e.g., supplying `V_b` literals in `.lean`
    so each layer check `T_b(V_{b+1}) ≤ V_b` runs independently): `minMandatoryWork` stays `4`,
    while dependency span collapses from `4` down to `1`! -/
def parallelWitnessCheck4 : Workload 4 where
  deps _ := []
  targets := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  work _ := 1
  dur _ := 1
  mem _ := 1
  scratch _ := 0

def parallelWitnessSchedule4 : AdmissibleSchedule parallelWitnessCheck4 :=
  mkAdmissibleSchedule parallelWitnessCheck4 1 4
    [ unitRun parallelWitnessCheck4 1 ⟨0, by decide⟩ 0 (by decide) (by decide),
      unitRun parallelWitnessCheck4 1 ⟨1, by decide⟩ 0 (by decide) (by decide),
      unitRun parallelWitnessCheck4 1 ⟨2, by decide⟩ 0 (by decide) (by decide),
      unitRun parallelWitnessCheck4 1 ⟨3, by decide⟩ 0 (by decide) (by decide) ]
    (fun t _ => decide (t.val = 1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_witness_collapses_span_not_work :
    minMandatoryWork seqDP4 = 4 ∧
    (∀ S : AdmissibleSchedule seqDP4, RespectsDuration seqDP4 S → 4 ≤ S.horizon) ∧
    minMandatoryWork parallelWitnessCheck4 = 4 ∧
    (∀ S : AdmissibleSchedule parallelWitnessCheck4, 4 ≤ totalWork S) ∧
    parallelWitnessSchedule4.horizon = 1 ∧
    totalWork parallelWitnessSchedule4 = 4 := by
  refine ⟨by decide, ?_, by decide, ?_, rfl, by decide⟩
  · intro S hdur
    have h := span_lower_bound seqDP4 S hdur
      [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
      ⟨⟨3, by decide⟩, by decide,
        DepPath.step (DepPath.step (DepPath.step (DepPath.single _) (by decide)) (by decide)) (by decide)⟩
    have hc : chainDur seqDP4 [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] = 4 := by decide
    omega
  · intro S
    have h := work_lower_bound parallelWitnessCheck4 S
    have hm : minMandatoryWork parallelWitnessCheck4 = 4 := by decide
    omega


/-! ### Counterexample 9: Unreachable (Dead) Tasks Are Excluded From Mandatory Work -/

/-- 2-node workload where node `0` is expensive (`work = 100`) but UNREACHABLE from target `1`.
    Proves why `minMandatoryWork` must restrict to `Mandatory W` rather than summing all `Fin n`. -/
def deadTaskWorkload : Workload 2 where
  deps _ := []
  targets := [⟨1, by decide⟩]
  work v := if v.val == 0 then 100 else 1
  dur _ := 1
  mem _ := 1
  scratch _ := 0

def deadTaskSchedule : AdmissibleSchedule deadTaskWorkload :=
  mkAdmissibleSchedule deadTaskWorkload 1 1
    [unitRun deadTaskWorkload 1 ⟨1, by decide⟩ 0 (by decide) (by decide)]
    (fun t v => decide (t.val = 1 ∧ v.val = 1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_dead_task_not_billed :
    sumFin 2 (fun _ => true) deadTaskWorkload.work = 101 ∧
    minMandatoryWork deadTaskWorkload = 1 ∧
    totalWork deadTaskSchedule = 1 :=
  ⟨by decide, by decide, by decide⟩

/-! ### Counterexample 10: Dropping `0 < W.work v` Allows Bypassing `W.scratch v` -/

/-- 1-node zero-work workload with large scratch (`scratch = 50`): a zero-work run completes
    with `alloc = 0` at every tick (`startTick = finishTick = 1`), so it never incurs `scratch`,
    showing why `unconditional_mem_lower_bound` explicitly requires `0 < W.work v`. -/
def zeroWorkScratchWorkload : Workload 1 where
  deps _ := []
  targets := [⟨0, by decide⟩]
  work _ := 0
  dur _ := 0
  mem _ := 1
  scratch _ := 50

def zeroWorkRun : Run zeroWorkScratchWorkload 1 where
  node := ⟨0, by decide⟩
  alloc _ := 0
  startTick := 1
  finishTick := 1
  start_le_finish := by decide
  finish_le_horizon := by decide
  active_bounds _ ht := absurd ht (by decide)
  work_complete := by decide

def zeroWorkSchedule : AdmissibleSchedule zeroWorkScratchWorkload :=
  mkAdmissibleSchedule zeroWorkScratchWorkload 1 1
    [zeroWorkRun]
    (fun t _ => decide (t.val = 1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cex_zero_work_skips_scratch :
    Mandatory zeroWorkScratchWorkload ⟨0, by decide⟩ ∧
    depsMem zeroWorkScratchWorkload ⟨0, by decide⟩ +
      zeroWorkScratchWorkload.scratch ⟨0, by decide⟩ = 50 ∧
    peakMem zeroWorkSchedule = 1 :=
  ⟨⟨⟨0, by decide⟩, by decide, Reachable.refl _⟩, by decide, by decide⟩

end LowerBound
