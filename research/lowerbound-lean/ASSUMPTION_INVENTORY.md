# SHRINCS-LOWERBOUND-01 — Assumption & Quantifier Inventory

Every theorem in `research/lowerbound-lean/LowerBound/` is compiled under `set_option autoImplicit false` in Lean `v4.33.1` using **only Lean 4 core (`Init`)**, with **zero `sorry`**, **zero `native_decide`**, **zero `debug.skipKernelTC`**, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

This inventory records:
1. Every model assumption (field/hypothesis), its exact mathematical role, and the Lean counterexample demonstrating what fails if it is dropped.
2. The exact quantifier prefix and hypothesis set of every exported theorem across all modules.

---

## 1. Model Assumptions & Tightness Counterexamples

| Assumption / Field | Module & Definition | Required By | NOT Required By | Tightness Counterexample (`LowerBound/Counterexamples.lean`) |
|---|---|---|---|---|
| **DAG sharing / canonical node identity** (`Fin n` + `mandatoryBool W`) | `Workload.lean`: `Workload`, `minMandatoryWork` | `work_lower_bound`, `mandatory_work_le_cores_mul_horizon` | `span_lower_bound`, `unconditional_mem_lower_bound` | `cex_tree_bound_fails_under_sharing` (`treeWork = 5 > 4 = totalWork`), `diamondChain_exponential_gap` (`minMandatoryWork ≤ 3k+1` vs `treeWork ≥ 2^k`) |
| **Mandatory restriction** (`Mandatory W v`, reachable from `W.targets`) | `Workload.lean`: `Mandatory`, `mandatoryBool_iff` | `work_lower_bound`, `unconditional_mem_lower_bound` | — | `cex_dead_task_not_billed` (unreachable task of work `100` skipped; `totalWork = 1 < 101`) |
| **Empty initial cache** (`cache_init : ∀ v, cache 0 v = false`) | `Schedule.lean`: `AdmissibleSchedule.cache_init` | `exists_run_of_cache`, `work_lower_bound`, `span_lower_bound`, `unconditional_mem_lower_bound`, `no_recomp_frontier_mem_bound` | — | `cex_warm_cache_breaks_work_bound` (`WarmCacheSchedule` drops only `cache_init` → `totalWork = 1 < 101`) |
| **Sound cache transitions** (`cache_sound`) | `Schedule.lean`: `AdmissibleSchedule.cache_sound` | All schedule lower bounds (`exists_run_of_cache`, `no_recomp_cached_between`) | — | Dropping `cache_sound` trivially allows arbitrary targets to appear in `cache` with `runs = []` (`totalWork = 0`) |
| **Dependency availability at start & active ticks** (`deps_ready_at_start`, `deps_cached_while_active`) | `Schedule.lean`: `AdmissibleSchedule` | `mandatory_executed`, `work_lower_bound`, `span_lower_bound`, `unconditional_mem_lower_bound`, `no_recomp_frontier_mem_bound` | — | `cex_dropped_dep_breaks_work_and_span` (`UncheckedDepSchedule` drops only dep checks → `totalWork = 1`, `horizon = 1 < 101`) |
| **Per-run work completeness** (`work_complete : W.work node ≤ runWork r`) | `Schedule.lean`: `Run.work_complete` | `work_lower_bound`, `Run.exists_active_tick`, `unconditional_mem_lower_bound`, `no_schedule_of_positive_mandatory_cycle` | `span_lower_bound`, `no_recomp_frontier_mem_bound` | Immediate: allowing `runWork < W.work` permits `totalWork = 0` |
| **Per-tick core capacity** (`cap_ok : cpuAt S t ≤ S.cores`) | `Schedule.lean`: `AdmissibleSchedule.cap_ok` | `totalWork_le_cores_mul_horizon`, `mandatory_work_le_cores_mul_horizon`, `wall_time_lower_bound_of_work`, `infeasible_of_wall_work_exceeded` | `work_lower_bound`, `span_lower_bound`, `unconditional_mem_lower_bound`, `no_recomp_frontier_mem_bound` | `cex_span_fits_work_fails` (infeasible at `cores = 2`, feasible at `cores = 3`) |
| **Duration respect** (`RespectsDuration W S : ∀ r ∈ S.runs, start + dur ≤ finish`) | `Schedule.lean`: `RespectsDuration` | `span_lower_bound`, `work_span_wall_lower_bound`, `infeasible_of_span_exceeded` | `work_lower_bound`, `mandatory_work_le_cores_mul_horizon`, `unconditional_mem_lower_bound`, `no_recomp_frontier_mem_bound`, `infeasible_of_cpu_budget_exceeded`, `infeasible_of_wall_work_exceeded`, `infeasible_of_memory_exceeded` | `cex_parallel_task_breaks_work_span` (`chainWork = 8`, `chainDur = 4`, admissible 2-core schedule finishes in `horizon = 4 < 8`) |
| **Positive work for active scratch** (`0 < W.work v`) | `DepthAndMemory.lean`: `unconditional_mem_lower_bound`, `infeasible_of_memory_exceeded` | `unconditional_mem_lower_bound`, `no_schedule_of_positive_mandatory_cycle` | `unconditional_deps_mem_lower_bound`, `target_output_mem_lower_bound`, `work_lower_bound` | `cex_zero_work_skips_scratch` (`depsMem + scratch = 50`, zero-work schedule has `peakMem = 1`) |
| **No recomputation** (`NoRecomputation W S : ∀ v, count(runs, v) ≤ 1`) | `Schedule.lean`: `NoRecomputation` | `no_recomp_cached_between`, `no_recomp_frontier_mem_bound`, `no_recomp_frontier_plus_scratch_bound` | `work_lower_bound`, `span_lower_bound`, `unconditional_mem_lower_bound`, all `infeasible_of_*` theorems | `cex_recomputation_breaks_frontier_mem` (`pebblingDAG`: every no-recomp schedule has `peakMem ≥ 9`; recomputation schedule achieves `peakMem = 6` at `totalWork = 5`) |
| **Distinct run list** (`S.runs.Nodup`) | `DepthAndMemory.lean`: `concurrent_pair_scratch_bound` | `concurrent_pair_scratch_bound` | All other theorems | Prevents two distinct references from aliasing the same list element |
| **Cost-model soundness** (`CostSound W ops unitCost` / `hcost`) | `Budget.lean`: `CostSound`, `op_family_infeasible_of_wall_work` | `infeasible_of_cpu_budget_exceeded`, `infeasible_of_wall_work_exceeded`, `op_family_infeasible_of_wall_work`, `yukon_*_corollary` | `work_lower_bound`, `span_lower_bound`, `unconditional_mem_lower_bound` | External calibration boundary — NOT assumed as an axiom; audited as **OPEN** for historical Yukon receipts (`REPORT.md` §4) |
| **Restricted family membership** (`RestrictedVerifierFamily.member`, `mandatory_floor`) | `Budget.lean`: `RestrictedVerifierFamily`, `RestrictedOpFamily` | `family_infeasible_*`, `op_family_infeasible_*`, `yukon_family_*` | Single-workload bounds | `cex_architecture_escape` (alternative architecture outside `heavyRestrictedFamily` proves the exact same `Spec` within budget `B`) |

---

## 2. Theorem-by-Theorem Quantifier & Axiom Inventory

All 36 exported theorems verified in `LowerBound/AxiomAudit.lean` and replayed via `lean4export` + `comparator`:

| # | Theorem | Quantifiers & Exact Hypotheses | Conclusion | Axioms |
|---:|---|---|---|---|
| 1 | `mandatoryBool_iff` | `∀ {n} (W : Workload n) (v : Fin n)` | `mandatoryBool W v = true ↔ Mandatory W v` | `propext, Classical.choice, Quot.sound` |
| 2 | `work_lower_bound` | `∀ {n} (W : Workload n) (S : AdmissibleSchedule W)` | `minMandatoryWork W ≤ totalWork S` | `propext, Classical.choice, Quot.sound` |
| 3 | `mandatory_work_le_cores_mul_horizon` | `∀ {n} (W : Workload n) (S : AdmissibleSchedule W)` | `minMandatoryWork W ≤ S.cores * S.horizon` | `propext, Classical.choice, Quot.sound` |
| 4 | `wall_time_lower_bound_of_work` | `∀ {n} (W) (S : AdmissibleSchedule W), 0 < S.cores →` | `(minMandatoryWork W + S.cores - 1) / S.cores ≤ S.horizon` | `propext, Classical.choice, Quot.sound` |
| 5 | `no_schedule_of_positive_mandatory_cycle` | `∀ {n} (W) (v), Mandatory W v → 0 < W.work v → ∀ u ∈ W.deps v, Reachable W v u →` | `AdmissibleSchedule W → False` | `propext, Quot.sound` |
| 6 | `span_lower_bound` | `∀ {n} (W) (S : AdmissibleSchedule W), RespectsDuration W S → ∀ c, DepChain W c →` | `chainDur W c ≤ S.horizon` | `propext, Quot.sound` |
| 7 | `work_span_wall_lower_bound` | `∀ {n} (W) (S), 0 < S.cores → RespectsDuration W S → ∀ c, DepChain W c →` | `max ((minMandatoryWork W + S.cores - 1) / S.cores) (chainDur W c) ≤ S.horizon` | `propext, Classical.choice, Quot.sound` |
| 8 | `unconditional_mem_lower_bound` | `∀ {n} (W) (S : AdmissibleSchedule W) (v), Mandatory W v → 0 < W.work v →` | `depsMem W v + W.scratch v ≤ peakMem S` | `propext, Classical.choice, Quot.sound` |
| 9 | `concurrent_pair_scratch_bound` | `∀ {n} (W) (S) (t) (r₁ r₂), S.runs.Nodup → r₁ ∈ S.runs → r₂ ∈ S.runs → r₁ ≠ r₂ → 0 < r₁.alloc t → 0 < r₂.alloc t →` | `cacheMem S t + (W.scratch r₁.node + W.scratch r₂.node) ≤ peakMem S` | `propext, Quot.sound` |
| 10 | `no_recomp_frontier_mem_bound` | `∀ {n} (W) (S : AdmissibleSchedule W), NoRecomputation W S → ∀ t : Fin (S.horizon + 1)` | `sumFin n (liveFrontierAt W S t) W.mem ≤ cacheMem S t` | `propext, Quot.sound` |
| 11 | `infeasible_of_cpu_budget_exceeded` | `∀ {n k} (W) (B) (ops) (unitCost), CostSound W ops unitCost → B.maxCpuWork < certifiedMandatoryWork W ops unitCost →` | `∀ S : AdmissibleSchedule W, ¬ Qualifies W B S` | `propext, Classical.choice, Quot.sound` |
| 12 | `infeasible_of_wall_work_exceeded` | `∀ {n k} (W) (B) (ops) (unitCost), CostSound W ops unitCost → B.maxCores * B.maxWall < certifiedMandatoryWork W ops unitCost →` | `∀ S : AdmissibleSchedule W, ¬ Qualifies W B S` | `propext, Classical.choice, Quot.sound` |
| 13 | `infeasible_of_span_exceeded` | `∀ {n} (W) (B) (c), DepChain W c → B.maxWall < chainDur W c →` | `∀ S : AdmissibleSchedule W, RespectsDuration W S → ¬ Qualifies W B S` | `propext, Quot.sound` |
| 14 | `infeasible_of_memory_exceeded` | `∀ {n} (W) (B) (v), Mandatory W v → 0 < W.work v → B.maxMem < depsMem W v + W.scratch v →` | `∀ S : AdmissibleSchedule W, ¬ Qualifies W B S` | `propext, Classical.choice, Quot.sound` |
| 15 | `family_infeasible_of_cpu_budget` | `∀ {Spec} (F : RestrictedVerifierFamily Spec) (B), B.maxCpuWork < F.workFloor →` | `∀ inst, F.member inst → ∀ S, ¬ Qualifies inst.workload B S` | `propext, Classical.choice, Quot.sound` |
| 16 | `family_infeasible_of_wall_work` | `∀ {Spec} (F : RestrictedVerifierFamily Spec) (B), B.maxCores * B.maxWall < F.workFloor →` | `∀ inst, F.member inst → ∀ S, ¬ Qualifies inst.workload B S` | `propext, Classical.choice, Quot.sound` |
| 17 | `op_family_infeasible_of_wall_work` | `∀ {Spec} (F : RestrictedOpFamily Spec) (B) (c_lb), B.maxCores * B.maxWall < F.opFloor * c_lb → ∀ inst, F.member inst → (∀ v, Mandatory v → opCount v * c_lb ≤ work v) →` | `∀ S, ¬ Qualifies inst.workload B S` | `propext, Classical.choice, Quot.sound` |
| 18 | `cex_tree_bound_fails_under_sharing` | Concrete `diamondDAG` (`n = 4`), `B = ⟨2,3,4,4⟩`, witness `diamondSchedule` | `treeWork = 5 ∧ minMandatoryWork = 4 ∧ totalWork = 4 ∧ Qualifies` | `propext, Classical.choice, Quot.sound` |
| 19 | `diamondChain_exponential_gap` | `∀ k : Nat` on `diamondChain k` (`n = 3k + 1`) | `minMandatoryWork ≤ 3k + 1 ∧ 2^k ≤ treeWorkFuel` | `propext, Quot.sound` |
| 20 | `cex_warm_cache_breaks_work_bound` | Concrete `chain2` (`n = 2`), `∀ S : AdmissibleSchedule chain2` + witness `warmChain2Schedule` | `minMandatoryWork = 101 ∧ (∀ S, 101 ≤ totalWork S) ∧ warm.totalWork = 1` | `propext, Classical.choice, Quot.sound` |
| 21 | `cex_dropped_dep_breaks_work_and_span` | Concrete `chain2` (`n = 2`), witness `uncheckedChain2Schedule` | `minMandatoryWork = 101 ∧ chainDur = 101 ∧ unchecked.totalWork = 1 ∧ horizon = 1` | `propext, Classical.choice, Quot.sound` |
| 22 | `cex_parallel_task_breaks_work_span` | Concrete `parChain2` (`n = 2`), witness `parChain2Schedule` | `DepChain ∧ RespectsDuration ∧ chainWork = 8 ∧ chainDur = 4 ∧ horizon = 4` | `propext, Classical.choice, Quot.sound` |
| 23 | `cex_recomputation_breaks_frontier_mem` | Concrete `pebblingDAG` (`n = 4`), `∀ S, NoRecomputation → ...` + witness `pebblingRecompSchedule` | `(∀ S, NoRecomp → 9 ≤ peakMem S) ∧ minWork = 4 ∧ peakMem S_rec = 6 ∧ totalWork S_rec = 5` | `propext, Classical.choice, Quot.sound` |
| 24 | `cex_work_fits_span_fails` | Concrete `longSpanWorkload` (`n = 1`), `B = ⟨2,10,20,10⟩`, `∀ S, RespectsDuration →` | `minWork = 12 ≤ maxCpuWork ∧ (∀ S, RespectsDuration → ¬ Qualifies)` | `propext, Quot.sound` |
| 25 | `cex_span_fits_work_fails` | Concrete `wideWorkWorkload` (`n = 3`), `B2 = ⟨2,10,21,10⟩`, `B3 = ⟨3,10,21,10⟩` | `minWork = 21 ∧ (∀ S, ¬ Qualifies B2 S) ∧ Qualifies B3 wideSchedule3Cores` | `propext, Classical.choice, Quot.sound` |
| 26 | `cex_wall_fits_cpu_budget_fails` | Concrete `dual8Workload` (`n = 2`), `B = ⟨2,10,12,10⟩`, witness `dual8Schedule` | `horizon = 8 ≤ maxWall ∧ totalWork = 16 ∧ ¬ Qualifies` | `propext, Quot.sound` |
| 27 | `cex_architecture_escape` | `sampleSpec`, `B = ⟨2,10,20,10⟩`, `heavyRestrictedFamily` vs `lightArchitectureInstance` | `(∀ inst ∈ F, ∀ S, ¬ Qualifies) ∧ light.semanticClaim = sampleSpec ∧ Qualifies light B diamondSchedule` | `propext, Classical.choice, Quot.sound` |
| 28 | `cex_witness_collapses_span_not_work` | `seqDP4` vs `parallelWitnessCheck4` (`n = 4`), witness `parallelWitnessSchedule4` | `seqDP4: work = 4, span ≥ 4; witCheck4: work = 4, ∀ S, 4 ≤ totalWork S, horizon = 1` | `propext, Classical.choice, Quot.sound` |
| 29 | `yukon_infeasible_of_cpu_seconds_gt_72000` | `∀ {n} (W : Workload n), 72000 < minMandatoryWork W →` | `∀ S : AdmissibleSchedule W, ¬ Qualifies W yukonBudgetSeconds S` | `propext, Classical.choice, Quot.sound` |
| 30 | `yukon_family_infeasible_of_op_micros` | `∀ {Spec} (F : RestrictedOpFamily Spec) (c_lb), 72000000000 < F.opFloor * c_lb → ∀ inst ∈ F, hcost →` | `∀ S, ¬ Qualifies inst.workload yukonBudgetMicros S` | `propext, Classical.choice, Quot.sound` |
| 31 | `yukon_conv_threshold_corollary` | `∀ {Spec} (F) (c_lb), 378800000 ≤ F.opFloor → 191 ≤ c_lb → ∀ inst ∈ F, hcost →` | `∀ S, ¬ Qualifies inst.workload yukonBudgetMicros S` | `propext, Classical.choice, Quot.sound` |
| 32 | `yukon_mpset_threshold_corollary` | `∀ {Spec} (F) (c_lb), 102517947 ≤ F.opFloor → 703 ≤ c_lb → ∀ inst ∈ F, hcost →` | `∀ S, ¬ Qualifies inst.workload yukonBudgetMicros S` | `propext, Classical.choice, Quot.sound` |
| 33 | `yukon_infeasible_of_span_gt_36000` | `∀ {n} (W) (c), DepChain W c → 36000 < chainDur W c →` | `∀ S, RespectsDuration W S → ¬ Qualifies W yukonBudgetSeconds S` | `propext, Quot.sound` |
| 34 | `yukon_infeasible_of_mem_gt_24gib` | `∀ {n} (W) (v), Mandatory W v → 0 < W.work v → 25769803776 < depsMem W v + W.scratch v →` | `∀ S, ¬ Qualifies W yukonBudgetSeconds S` | `propext, Classical.choice, Quot.sound` |
| 35 | `cex_dead_task_not_billed` | Concrete `deadTaskWorkload` (`n = 2`), witness `deadTaskSchedule` | `sumAll = 101 ∧ minMandatoryWork = 1 ∧ totalWork = 1` | `propext, Classical.choice, Quot.sound` |
| 36 | `cex_zero_work_skips_scratch` | Concrete `zeroWorkScratchWorkload` (`n = 1`), witness `zeroWorkSchedule` | `Mandatory 0 ∧ depsMem + scratch = 50 ∧ peakMem = 1` | `propext, Quot.sound` |

---

## 3. Where `Classical.choice` Enters (Audit Note)

Ten of the 36 exported theorems depend ONLY on `[propext, Quot.sound]` (completely choice-free). The remaining 26 pick up `Classical.choice` solely via `Init`'s `by_cases` / `Classical.em` or standard `Init` list/arithmetic lemmas (`omega` / `Decidable` coercions). Zero theorems use `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
