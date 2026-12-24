/-
  SHRINCS-LOWERBOUND-01 — Module 3: Schedule-Independent Work Lower Bound & Acyclicity

  Main results:
  1. `work_lower_bound`: For EVERY admissible schedule `S` of `W` (regardless of
     parallelism, scheduling order, DAG sharing, memoization, cache eviction,
     recomputation, duration, or memory), `minMandatoryWork W ≤ totalWork S`.
  2. `mandatory_work_le_cores_mul_horizon` and `wall_time_lower_bound_of_work`:
     Connects total mandatory work to `cores * horizon` (parallel throughput law).
  3. `no_schedule_of_positive_mandatory_cycle`: Any mandatory dependency cycle
     containing a positive-work task makes `W` completely unschedulable.
-/
import LowerBound.Schedule

set_option autoImplicit false

namespace LowerBound

/-- If `v` is present in `S.cache t`, then some run of `v` completed at or before tick `t`. -/
theorem exists_run_of_cache {n : Nat} {W : Workload n} (S : AdmissibleSchedule W) :
    ∀ (k : Nat) (hk : k < S.horizon + 1) (v : Fin n),
      S.cache ⟨k, hk⟩ v = true →
      ∃ r ∈ S.runs, r.node = v ∧ r.finishTick ≤ k := by
  intro k
  induction k with
  | zero =>
    intro hk v hcache
    have h0 := S.cache_init v
    have hfin : (⟨0, hk⟩ : Fin (S.horizon + 1)) = ⟨0, Nat.zero_lt_succ S.horizon⟩ := rfl
    rw [hfin, h0] at hcache
    cases hcache
  | succ k ih =>
    intro hk v hcache
    have hlt : k < S.horizon := Nat.lt_of_succ_lt_succ hk
    have hstep := S.cache_sound ⟨k, hlt⟩ v hcache
    cases hstep with
    | inl hprev =>
      rcases ih (Nat.lt_succ_of_lt hlt) v hprev with ⟨r, hr, hnode, hfin⟩
      exact ⟨r, hr, hnode, Nat.le_trans hfin (Nat.le_succ k)⟩
    | inr hcomp =>
      rcases hcomp with ⟨r, hr, hnode, hfin⟩
      exact ⟨r, hr, hnode, Nat.le_of_eq hfin⟩

/-- Reachability transports completed runs backward in time. -/
theorem exists_run_of_reachable {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    {u v : Fin n} (hreach : Reachable W u v) :
    ∀ (t : Fin (S.horizon + 1)), S.cache t v = true →
      ∃ r ∈ S.runs, r.node = u ∧ r.finishTick ≤ t.val := by
  induction hreach with
  | refl v =>
    intro t ht
    exact exists_run_of_cache S t.val t.isLt v ht
  | @step u w v hdep _ ih =>
    intro t ht
    rcases ih t ht with ⟨rw, hrw_mem, hrw_node, hrw_fin⟩
    have hdep' : u ∈ W.deps rw.node := hrw_node ▸ hdep
    have hcache_u := S.deps_ready_at_start rw hrw_mem u hdep'
    rcases exists_run_of_cache S rw.startTick
      (Nat.lt_succ_of_le (Nat.le_trans rw.start_le_finish rw.finish_le_horizon)) u hcache_u
      with ⟨ru, hru_mem, hru_node, hru_fin⟩
    exact ⟨ru, hru_mem, hru_node, Nat.le_trans hru_fin (Nat.le_trans rw.start_le_finish hrw_fin)⟩

/-- Every mandatory task is executed by at least one completed run in any admissible schedule. -/
theorem mandatory_executed {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    {v : Fin n} (hm : Mandatory W v) :
    ∃ r ∈ S.runs, r.node = v := by
  rcases hm with ⟨target, ht_mem, hreach⟩
  rcases S.targets_produced target ht_mem with ⟨tau, htau⟩
  rcases exists_run_of_reachable S hreach tau htau with ⟨r, hr, hnode, _⟩
  exact ⟨r, hr, hnode⟩

/-- Finite Fubini exchange: summing per-tick CPU allocations across ticks equals
    summing per-run work across all runs. -/
theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp [sum_map_zero]
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

theorem totalWork_eq_sum_runs {n : Nat} {W : Workload n} (S : AdmissibleSchedule W) :
    totalWork S = (S.runs.map Run.runWork).sum := by
  unfold totalWork cpuAt Run.runWork
  exact sum_swap (List.finRange S.horizon) S.runs (fun t r => r.alloc t)

/-- Main Theorem 1: Schedule-Independent Work Lower Bound.
    Even with arbitrary DAG sharing, unrestricted memoization, arbitrary parallelism,
    preemption, eviction, and recomputation, total CPU work cannot be less than the
    unique-node sum over the mandatory dependency closure of `W.targets`. -/
theorem work_lower_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W) :
    minMandatoryWork W ≤ totalWork S := by
  rw [totalWork_eq_sum_runs]
  rw [← sumFin_partition S.runs (fun r => r.node) Run.runWork]
  unfold minMandatoryWork
  apply sumFin_mono
  · intro _ _; rfl
  · intro v hv
    have hm : Mandatory W v := (mandatoryBool_iff W v).mp hv
    rcases mandatory_executed S hm with ⟨r, hr_mem, hr_node⟩
    have hr_filt : r ∈ S.runs.filter (fun x => x.node == v) :=
      List.mem_filter.mpr ⟨hr_mem, beq_iff_eq.mpr hr_node⟩
    have h1 : W.work v ≤ r.runWork := hr_node ▸ r.work_complete
    have h2 : r.runWork ≤ ((S.runs.filter (fun x => x.node == v)).map Run.runWork).sum :=
      sum_map_single_le _ Run.runWork hr_filt
    exact Nat.le_trans h1 h2

/-- Parallel capacity law: total CPU work cannot exceed `cores * horizon`. -/
theorem totalWork_le_cores_mul_horizon {n : Nat} {W : Workload n} (S : AdmissibleSchedule W) :
    totalWork S ≤ S.cores * S.horizon := by
  unfold totalWork
  have h1 : ((List.finRange S.horizon).map (cpuAt S)).sum ≤
      ((List.finRange S.horizon).map (fun _ => S.cores)).sum :=
    sum_map_le_of_forall_le _ _ _ (fun t _ => S.cap_ok t)
  have hconst : ∀ (xs : List (Fin S.horizon)) (c : Nat),
      (xs.map (fun _ => c)).sum = c * xs.length := by
    intro xs c
    induction xs with
    | nil => simp
    | cons _ tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Nat.mul_succ, Nat.add_comm]
  rw [hconst, List.length_finRange] at h1
  exact h1

/-- Combined work/parallelism bound: `minMandatoryWork W ≤ cores * horizon`. -/
theorem mandatory_work_le_cores_mul_horizon {n : Nat} (W : Workload n)
    (S : AdmissibleSchedule W) :
    minMandatoryWork W ≤ S.cores * S.horizon :=
  Nat.le_trans (work_lower_bound W S) (totalWork_le_cores_mul_horizon S)

/-- Ceiling-division wall-time lower bound from mandatory work on `cores > 0` processors. -/
theorem wall_time_lower_bound_of_work {n : Nat} (W : Workload n)
    (S : AdmissibleSchedule W) (hc : 0 < S.cores) :
    (minMandatoryWork W + S.cores - 1) / S.cores ≤ S.horizon := by
  have h := mandatory_work_le_cores_mul_horizon W S
  -- Equivalent in `Nat`: `a ≤ c * b → (a + c - 1) / c ≤ b` when `c > 0`.
  have hlt : minMandatoryWork W + S.cores - 1 < S.cores * (S.horizon + 1) := by
    rw [Nat.mul_succ]
    omega
  have hdiv : (minMandatoryWork W + S.cores - 1) / S.cores < S.horizon + 1 :=
    (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_comm]; exact hlt)
  omega

/-- Helper: every non-empty list of runs has a run with minimum `finishTick`. -/
theorem exists_min_finishTick {n : Nat} {W : Workload n} {T : Nat}
    (rs : List (Run W T)) (hne : rs ≠ []) :
    ∃ r ∈ rs, ∀ r' ∈ rs, r.finishTick ≤ r'.finishTick := by
  induction rs with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      exact ⟨a, List.mem_cons_self .., fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'; exact Nat.le_refl _⟩
    | cons b tl' =>
      rcases ih (by simp) with ⟨m, hm_mem, hm_min⟩
      by_cases h : a.finishTick ≤ m.finishTick
      · refine ⟨a, List.mem_cons_self .., fun r' hr' => ?_⟩
        cases hr' with
        | head => exact Nat.le_refl _
        | tail _ hmem => exact Nat.le_trans h (hm_min r' hmem)
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun r' hr' => ?_⟩
        cases hr' with
        | head => omega
        | tail _ hmem => exact hm_min r' hmem

/-- Acyclicity necessity: any workload containing a positive-work mandatory node on
    a directed dependency cycle admits NO admissible schedule. -/
theorem no_schedule_of_positive_mandatory_cycle {n : Nat} (W : Workload n)
    (v : Fin n) (hm : Mandatory W v) (hw : 0 < W.work v)
    (u : Fin n) (hdep : u ∈ W.deps v) (hback : Reachable W v u) :
    AdmissibleSchedule W → False := by
  intro S
  rcases mandatory_executed S hm with ⟨r0, hr0_mem, hr0_node⟩
  let rs := S.runs.filter (fun r => r.node == v)
  have hr0_rs : r0 ∈ rs := List.mem_filter.mpr ⟨hr0_mem, beq_iff_eq.mpr hr0_node⟩
  have hne : rs ≠ [] := by
    intro hemp
    rw [hemp] at hr0_rs
    cases hr0_rs
  rcases exists_min_finishTick rs hne with ⟨rmin, hrmin_rs, hrmin_le⟩
  have hrmin_mem : rmin ∈ S.runs := (List.mem_filter.mp hrmin_rs).1
  have hrmin_node : rmin.node = v := beq_iff_eq.mp (List.mem_filter.mp hrmin_rs).2
  have hlt : rmin.startTick < rmin.finishTick :=
    rmin.start_lt_finish_of_pos_work (hrmin_node ▸ hw)
  have hcache_u := S.deps_ready_at_start rmin hrmin_mem u (hrmin_node ▸ hdep)
  rcases exists_run_of_reachable S hback
    ⟨rmin.startTick, Nat.lt_succ_of_le (Nat.le_trans rmin.start_le_finish rmin.finish_le_horizon)⟩
    hcache_u with ⟨rprev, hrprev_mem, hrprev_node, hrprev_fin⟩
  have hrprev_rs : rprev ∈ rs := List.mem_filter.mpr ⟨hrprev_mem, beq_iff_eq.mpr hrprev_node⟩
  have hge := hrmin_le rprev hrprev_rs
  dsimp only at hrprev_fin
  omega

end LowerBound
