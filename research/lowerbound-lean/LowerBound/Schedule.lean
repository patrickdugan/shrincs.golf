/-
  SHRINCS-LOWERBOUND-01 — Module 2: Admissible Parallel Memoizing Schedules

  Models discrete-time multi-core execution traces with:
  - explicit shared subcomputations & unrestricted memoization (`cache`),
  - arbitrary cache eviction and recomputation (`runs` may contain multiple
    executions of the same node),
  - strict dependency availability in cache prior to start and throughout execution,
  - explicit parallel core capacity `cores` per tick,
  - explicit separation between total CPU work, elapsed wall-clock horizon,
    and peak live memory (cached artifacts + active working-set scratch).
-/
import LowerBound.Workload

set_option autoImplicit false

namespace LowerBound

/-- A single execution instance of task `node` inside a schedule of wall horizon `horizon`.
    Allows preemption, pauses, and arbitrary per-tick CPU allocation `alloc`. -/
structure Run {n : Nat} (W : Workload n) (horizon : Nat) where
  node : Fin n
  alloc : Fin horizon → Nat
  startTick : Nat
  finishTick : Nat
  start_le_finish : startTick ≤ finishTick
  finish_le_horizon : finishTick ≤ horizon
  active_bounds : ∀ t : Fin horizon, 0 < alloc t → startTick ≤ t.val ∧ t.val < finishTick
  work_complete : W.work node ≤ ((List.finRange horizon).map alloc).sum

/-- Total CPU-work units consumed by a single execution instance `r`. -/
def Run.runWork {n : Nat} {W : Workload n} {horizon : Nat} (r : Run W horizon) : Nat :=
  ((List.finRange horizon).map r.alloc).sum

theorem sum_pos_exists {α : Type} (xs : List α) (f : α → Nat)
    (h : 0 < (xs.map f).sum) : ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp at h
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : 0 < f a
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · have htl : 0 < (tl.map f).sum := by omega
      rcases ih htl with ⟨x, hx, hfx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- Every execution of a positive-work task has at least one active tick. -/
theorem Run.exists_active_tick {n : Nat} {W : Workload n} {horizon : Nat}
    (r : Run W horizon) (hw : 0 < W.work r.node) :
    ∃ t : Fin horizon, 0 < r.alloc t := by
  have hsum : 0 < ((List.finRange horizon).map r.alloc).sum :=
    Nat.lt_of_lt_of_le hw r.work_complete
  rcases sum_pos_exists (List.finRange horizon) r.alloc hsum with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

theorem Run.start_lt_finish_of_pos_work {n : Nat} {W : Workload n} {horizon : Nat}
    (r : Run W horizon) (hw : 0 < W.work r.node) :
    r.startTick < r.finishTick := by
  rcases r.exists_active_tick hw with ⟨t, ht⟩
  have hb := r.active_bounds t ht
  omega

/-- An admissible parallel schedule for `W` with explicit memoization cache.
    - `cache_init`: starts empty (no unaccounted precomputed artifacts).
    - `cache_sound`: a node enters cache at tick `t+1` only if already cached at `t`
      or completed by a run finishing at `t+1`. Eviction is unrestricted.
    - `deps_ready_at_start` / `deps_cached_while_active`: all direct dependencies
      of `r.node` must be cached when `r` starts and on every active tick of `r`.
    - `targets_produced`: every target appears in cache at some tick `≤ horizon`. -/
structure AdmissibleSchedule {n : Nat} (W : Workload n) where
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
  deps_ready_at_start : ∀ r ∈ runs, ∀ u ∈ W.deps r.node,
    cache ⟨r.startTick, Nat.lt_succ_of_le (Nat.le_trans r.start_le_finish r.finish_le_horizon)⟩ u = true
  deps_cached_while_active : ∀ r ∈ runs, ∀ u ∈ W.deps r.node, ∀ t : Fin horizon,
    0 < r.alloc t → cache ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ u = true
  targets_produced : ∀ target ∈ W.targets, ∃ t : Fin (horizon + 1), cache t target = true

/-- CPU work-units consumed across all concurrent runs at wall tick `t`. -/
def cpuAt {n : Nat} {W : Workload n} (S : AdmissibleSchedule W) (t : Fin S.horizon) : Nat :=
  (S.runs.map (fun r => r.alloc t)).sum

/-- Total CPU work consumed across all cores and all wall ticks. -/
def totalWork {n : Nat} {W : Workload n} (S : AdmissibleSchedule W) : Nat :=
  ((List.finRange S.horizon).map (cpuAt S)).sum

/-- Total persistent memory footprint of all artifacts resident in cache at tick `t`. -/
def cacheMem {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (t : Fin (S.horizon + 1)) : Nat :=
  sumFin n (S.cache t) W.mem

/-- Runs actively executing at tick `t`. -/
def activeRunsAt {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (t : Fin S.horizon) : List (Run W S.horizon) :=
  S.runs.filter (fun r => decide (0 < r.alloc t))

/-- Combined active working-set scratchpad memory of all runs executing at tick `t`. -/
def scratchAt {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (t : Fin S.horizon) : Nat :=
  ((activeRunsAt S t).map (fun r => W.scratch r.node)).sum

/-- Live memory at active tick `t`: cached artifacts plus active working-set scratch. -/
def memAt {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (t : Fin S.horizon) : Nat :=
  cacheMem S ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ + scratchAt S t

/-- Maximum element of a list of natural numbers (0 for empty). -/
def listMax (xs : List Nat) : Nat :=
  xs.foldl max 0

theorem listMax_le_of_init {xs : List Nat} {acc : Nat} :
    acc ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left acc a) ih

theorem mem_le_foldl_max {xs : List Nat} {x acc : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head => exact Nat.le_trans (Nat.le_max_right acc x) listMax_le_of_init
    | tail _ hxt => exact ih hxt

theorem mem_le_listMax {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ≤ listMax xs :=
  mem_le_foldl_max hx

/-- Peak live memory over the entire schedule horizon (including final cache state). -/
def peakMem {n : Nat} {W : Workload n} (S : AdmissibleSchedule W) : Nat :=
  max
    (listMax ((List.finRange S.horizon).map (memAt S)))
    (listMax ((List.finRange (S.horizon + 1)).map (cacheMem S)))

theorem memAt_le_peakMem {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (t : Fin S.horizon) : memAt S t ≤ peakMem S := by
  unfold peakMem
  have hmem : memAt S t ∈ (List.finRange S.horizon).map (memAt S) :=
    List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
  exact Nat.le_trans (mem_le_listMax hmem) (Nat.le_max_left _ _)

theorem cacheMem_le_peakMem {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (t : Fin (S.horizon + 1)) : cacheMem S t ≤ peakMem S := by
  unfold peakMem
  have hmem : cacheMem S t ∈ (List.finRange (S.horizon + 1)).map (cacheMem S) :=
    List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
  exact Nat.le_trans (mem_le_listMax hmem) (Nat.le_max_right _ _)

/-- Explicit optional hypothesis: every run's wall interval is at least its intrinsic duration `W.dur`.
    Needed ONLY for dependency-depth (span) lower bounds; NOT needed for work or memory bounds. -/
def RespectsDuration {n : Nat} (W : Workload n) (S : AdmissibleSchedule W) : Prop :=
  ∀ r ∈ S.runs, r.startTick + W.dur r.node ≤ r.finishTick

/-- Explicit optional hypothesis: each task is executed at most once (no eviction-and-recomputation).
    Needed ONLY for persistent-frontier cut memory bounds; NOT needed for work, span, or
    unconditional activation memory bounds. -/
def NoRecomputation {n : Nat} (W : Workload n) (S : AdmissibleSchedule W) : Prop :=
  ∀ v : Fin n, (S.runs.filter (fun r => r.node == v)).length ≤ 1

end LowerBound
