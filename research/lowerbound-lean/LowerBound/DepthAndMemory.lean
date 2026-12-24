/-
  SHRINCS-LOWERBOUND-01 — Module 4: Dependency-Depth (Span) and Memory Lower Bounds

  Strictly separates unconditional bounds from bounds requiring extra assumptions:
  1. `span_lower_bound`: Requires `RespectsDuration W S`; holds for ALL `S.cores`.
  2. `work_span_wall_lower_bound`: Combined Brent/Graham work + span wall bound.
  3. `unconditional_mem_lower_bound`: Holds WITHOUT `NoRecomputation` and WITHOUT
     `RespectsDuration` (even under arbitrary eviction/recomputation and parallelism).
  4. `concurrent_scratch_mem_lower_bound`: Captures parallelism-memory coupling.
  5. `no_recomp_frontier_mem_bound`: Requires `NoRecomputation W S`; bounds live
     persistent-frontier cut memory at every tick.
-/
import LowerBound.WorkBound

set_option autoImplicit false

namespace LowerBound

/-! ### 1. Dependency-Depth (Critical-Path Span) Lower Bounds -/

theorem depPath_finish_lower_bound {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (hdur : RespectsDuration W S) :
    ∀ {v : Fin n} {c : List (Fin n)}, DepPath W v c →
      ∀ r ∈ S.runs, r.node = v → chainDur W c ≤ r.finishTick := by
  intro v c hpath
  induction hpath with
  | single v =>
    intro r hr hnode
    have h1 := hdur r hr
    unfold chainDur
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← hnode]
    omega
  | @step u v c hsub hdep ih =>
    intro r hr hnode
    have hcache_u := S.deps_ready_at_start r hr u (hnode ▸ hdep)
    rcases exists_run_of_cache S r.startTick
      (Nat.lt_succ_of_le (Nat.le_trans r.start_le_finish r.finish_le_horizon)) u hcache_u
      with ⟨ru, hru_mem, hru_node, hru_fin⟩
    have hc_le : chainDur W c ≤ ru.finishTick := ih ru hru_mem hru_node
    have hrv : r.startTick + W.dur v ≤ r.finishTick := hnode ▸ hdur r hr
    unfold chainDur at hc_le ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Main Theorem 2 (Span Bound): Under `RespectsDuration W S`, elapsed wall time is
    at least the cumulative duration of any mandatory dependency chain, regardless
    of how many parallel cores `S.cores` are available. -/
theorem span_lower_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (hdur : RespectsDuration W S) (c : List (Fin n)) (hc : DepChain W c) :
    chainDur W c ≤ S.horizon := by
  rcases hc with ⟨target, ht_mem, hpath⟩
  rcases S.targets_produced target ht_mem with ⟨tau, htau⟩
  rcases exists_run_of_cache S tau.val tau.isLt target htau with ⟨r, hr_mem, hr_node, _⟩
  exact Nat.le_trans (depPath_finish_lower_bound S hdur hpath r hr_mem hr_node) r.finish_le_horizon

/-- Combined Work + Span wall-time lower bound on `S.cores > 0` processors. -/
theorem work_span_wall_lower_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (hcores : 0 < S.cores) (hdur : RespectsDuration W S)
    (c : List (Fin n)) (hc : DepChain W c) :
    max ((minMandatoryWork W + S.cores - 1) / S.cores) (chainDur W c) ≤ S.horizon :=
  Nat.max_le.mpr ⟨wall_time_lower_bound_of_work W S hcores, span_lower_bound W S hdur c hc⟩

/-! ### 2. Unconditional Peak-Memory Lower Bounds (Valid Even With Recomputation) -/

/-- Main Theorem 3a (Unconditional Single-Node Activation Memory Bound):
    For any positive-work mandatory task `v`, even if the scheduler freely evicts
    and recomputes arbitrary intermediate values, at the tick when `v` executes its
    direct inputs `W.deps v` must be resident in cache simultaneously with `W.scratch v`. -/
theorem unconditional_mem_lower_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (v : Fin n) (hm : Mandatory W v) (hw : 0 < W.work v) :
    depsMem W v + W.scratch v ≤ peakMem S := by
  rcases mandatory_executed S hm with ⟨r, hr_mem, hr_node⟩
  rcases r.exists_active_tick (hr_node ▸ hw) with ⟨t, ht_pos⟩
  have hcache_le : depsMem W v ≤ cacheMem S ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ := by
    unfold depsMem cacheMem
    apply sumFin_mono
    · intro u hu
      have hdep : u ∈ W.deps r.node := hr_node.symm ▸ (depsMask_iff W v u).mp hu
      exact S.deps_cached_while_active r hr_mem u hdep t ht_pos
    · intro _ _; exact Nat.le_refl _
  have hscratch_le : W.scratch v ≤ scratchAt S t := by
    unfold scratchAt activeRunsAt
    have hr_act : r ∈ S.runs.filter (fun x => decide (0 < x.alloc t)) :=
      List.mem_filter.mpr ⟨hr_mem, decide_eq_true ht_pos⟩
    have h1 := sum_map_single_le _ (fun x : Run W S.horizon => W.scratch x.node) hr_act
    simpa [hr_node] using h1
  have hsum : depsMem W v + W.scratch v ≤ memAt S t := Nat.add_le_add hcache_le hscratch_le
  exact Nat.le_trans hsum (memAt_le_peakMem S t)

/-- Even for zero-work mandatory nodes, all direct inputs must be cached at startTick. -/
theorem unconditional_deps_mem_lower_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (v : Fin n) (hm : Mandatory W v) :
    depsMem W v ≤ peakMem S := by
  rcases mandatory_executed S hm with ⟨r, hr_mem, hr_node⟩
  let tau : Fin (S.horizon + 1) :=
    ⟨r.startTick, Nat.lt_succ_of_le (Nat.le_trans r.start_le_finish r.finish_le_horizon)⟩
  have hcache_le : depsMem W v ≤ cacheMem S tau := by
    unfold depsMem cacheMem
    apply sumFin_mono
    · intro u hu
      have hdep : u ∈ W.deps r.node := hr_node.symm ▸ (depsMask_iff W v u).mp hu
      exact S.deps_ready_at_start r hr_mem u hdep
    · intro _ _; exact Nat.le_refl _
  exact Nat.le_trans hcache_le (cacheMem_le_peakMem S tau)

/-- Every target artifact appears in cache at some tick, so its storage footprint fits in `peakMem`. -/
theorem target_output_mem_lower_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (target : Fin n) (ht : target ∈ W.targets) :
    W.mem target ≤ peakMem S := by
  rcases S.targets_produced target ht with ⟨tau, htau⟩
  have h1 : W.mem target ≤ cacheMem S tau := sumFin_single htau
  exact Nat.le_trans h1 (cacheMem_le_peakMem S tau)

/-- Parallelism-Memory Coupling: any pair of distinct runs concurrently active at tick `t`
    must pay the sum of BOTH scratch footprints on top of the live cache at tick `t`. -/
theorem concurrent_pair_scratch_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (t : Fin S.horizon) (r₁ r₂ : Run W S.horizon)
    (hnd : S.runs.Nodup) (hr₁ : r₁ ∈ S.runs) (hr₂ : r₂ ∈ S.runs) (hne : r₁ ≠ r₂)
    (ha₁ : 0 < r₁.alloc t) (ha₂ : 0 < r₂.alloc t) :
    cacheMem S ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ + (W.scratch r₁.node + W.scratch r₂.node) ≤
      peakMem S := by
  have hact_nd : (activeRunsAt S t).Nodup := hnd.sublist (List.filter_sublist)
  have hm₁ : r₁ ∈ activeRunsAt S t := List.mem_filter.mpr ⟨hr₁, decide_eq_true ha₁⟩
  have hm₂ : r₂ ∈ activeRunsAt S t := List.mem_filter.mpr ⟨hr₂, decide_eq_true ha₂⟩
  have hpair := sum_map_pair_le (activeRunsAt S t) (fun r => W.scratch r.node)
    hact_nd hm₁ hm₂ hne
  exact Nat.le_trans (Nat.add_le_add_left hpair _) (memAt_le_peakMem S t)

/-! ### 3. Persistent-Frontier Cut Memory Bound (Requires `NoRecomputation W S`) -/

theorem eq_of_length_le_one {α : Type} {xs : List α} (hlen : xs.length ≤ 1)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => cases ha
  | cons x tl =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact ha.trans hb.symm
    | cons _ _ =>
      simp at hlen

/-- Under `NoRecomputation`, once a node `u` completes at `r₁.finishTick`, it cannot be
    evicted prior to any downstream consumer `r₂`'s `startTick` (because no second run of `u`
    exists to reload it into cache). -/
theorem no_recomp_cached_between {n : Nat} {W : Workload n} (S : AdmissibleSchedule W)
    (hnr : NoRecomputation W S) {u : Fin n}
    {r₁ r₂ : Run W S.horizon} (hr₁ : r₁ ∈ S.runs) (hnode₁ : r₁.node = u)
    (hr₂ : r₂ ∈ S.runs) (hdep : u ∈ W.deps r₂.node) :
    ∀ (k : Nat) (hk : k < S.horizon + 1),
      r₁.finishTick ≤ k → k ≤ r₂.startTick → S.cache ⟨k, hk⟩ u = true := by
  -- Descending induction on `d = r₂.startTick - k`.
  have hdesc : ∀ (d k : Nat) (hk : k < S.horizon + 1),
      k + d = r₂.startTick → r₁.finishTick ≤ k → S.cache ⟨k, hk⟩ u = true := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd _
      have heq : k = r₂.startTick := by omega
      have hstart := S.deps_ready_at_start r₂ hr₂ u hdep
      have hfin : (⟨k, hk⟩ : Fin (S.horizon + 1)) =
          ⟨r₂.startTick, Nat.lt_succ_of_le (Nat.le_trans r₂.start_le_finish r₂.finish_le_horizon)⟩ := by
        exact Fin.ext heq
      rw [hfin]
      exact hstart
    | succ d ih =>
      intro k hk hkd hge
      have hk1_lt : k + 1 < S.horizon + 1 := by
        have hsr : r₂.startTick ≤ S.horizon := Nat.le_trans r₂.start_le_finish r₂.finish_le_horizon
        omega
      have hnext : S.cache ⟨k + 1, hk1_lt⟩ u = true :=
        ih (k + 1) hk1_lt (by omega) (by omega)
      have hk_lt_h : k < S.horizon := Nat.lt_of_succ_lt_succ hk1_lt
      cases S.cache_sound ⟨k, hk_lt_h⟩ u hnext with
      | inl hprev => exact hprev
      | inr hcomp =>
        rcases hcomp with ⟨r', hr'_mem, hr'_node, hr'_fin⟩
        have hlen := hnr u
        have h1_in : r₁ ∈ S.runs.filter (fun r => r.node == u) :=
          List.mem_filter.mpr ⟨hr₁, beq_iff_eq.mpr hnode₁⟩
        have h2_in : r' ∈ S.runs.filter (fun r => r.node == u) :=
          List.mem_filter.mpr ⟨hr'_mem, beq_iff_eq.mpr hr'_node⟩
        have heq : r₁ = r' := eq_of_length_le_one hlen h1_in h2_in
        subst heq
        dsimp only at hr'_fin
        omega
  intro k hk hge hle
  exact hdesc (r₂.startTick - k) k hk (by omega) hge

/-- Computable live-frontier mask at tick `t`: nodes that have already completed by `t`
    and still have a consumer starting at or after `t`. -/
def liveFrontierAt {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (t : Fin (S.horizon + 1)) (u : Fin n) : Bool :=
  S.runs.any (fun r₁ => r₁.node == u && decide (r₁.finishTick ≤ t.val)) &&
  S.runs.any (fun r₂ => (W.deps r₂.node).any (fun d => d == u) && decide (t.val ≤ r₂.startTick))

/-- Main Theorem 3b (Persistent-Frontier Cut Memory Bound):
    Under `NoRecomputation W S`, every node in the live frontier at tick `t` MUST remain
    resident in `S.cache t`, so `cacheMem S t` is at least the frontier's total storage size. -/
theorem no_recomp_frontier_mem_bound {n : Nat} (W : Workload n) (S : AdmissibleSchedule W)
    (hnr : NoRecomputation W S) (t : Fin (S.horizon + 1)) :
    sumFin n (liveFrontierAt W S t) W.mem ≤ cacheMem S t := by
  unfold cacheMem
  apply sumFin_mono
  · intro u hu
    unfold liveFrontierAt at hu
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hu
    rcases hu with ⟨⟨r₁, hr₁_mem, hr₁_node, hr₁_fin⟩, ⟨r₂, hr₂_mem, hdep_any, hr₂_start⟩⟩
    rcases hdep_any with ⟨d, hd_mem, hdu⟩
    have hdu_eq : d = u := beq_iff_eq.mp hdu
    have hdep : u ∈ W.deps r₂.node := hdu_eq ▸ hd_mem
    exact no_recomp_cached_between S hnr hr₁_mem (beq_iff_eq.mp hr₁_node)
      hr₂_mem hdep t.val t.isLt hr₁_fin hr₂_start
  · intro _ _; exact Nat.le_refl _

/-- Frontier cut plus active scratch bound at any active tick `t` under `NoRecomputation`. -/
theorem no_recomp_frontier_plus_scratch_bound {n : Nat} (W : Workload n)
    (S : AdmissibleSchedule W) (hnr : NoRecomputation W S) (t : Fin S.horizon) :
    sumFin n (liveFrontierAt W S ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) W.mem + scratchAt S t ≤
      peakMem S := by
  have h1 := no_recomp_frontier_mem_bound W S hnr ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
  exact Nat.le_trans (Nat.add_le_add_right h1 (scratchAt S t)) (memAt_le_peakMem S t)

end LowerBound
