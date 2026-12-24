/-
  SHRINCS-LOWERBOUND-01 — Module 8: Exhaustive Axiom Audit
  Prints the exact axiom dependencies of every major theorem in the study.
  Acceptance requires every axiom list to be a subset of
  `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).
-/
import LowerBound

#print axioms LowerBound.mandatoryBool_iff
#print axioms LowerBound.work_lower_bound
#print axioms LowerBound.mandatory_work_le_cores_mul_horizon
#print axioms LowerBound.wall_time_lower_bound_of_work
#print axioms LowerBound.no_schedule_of_positive_mandatory_cycle
#print axioms LowerBound.span_lower_bound
#print axioms LowerBound.work_span_wall_lower_bound
#print axioms LowerBound.unconditional_mem_lower_bound
#print axioms LowerBound.concurrent_pair_scratch_bound
#print axioms LowerBound.no_recomp_frontier_mem_bound
#print axioms LowerBound.infeasible_of_cpu_budget_exceeded
#print axioms LowerBound.infeasible_of_wall_work_exceeded
#print axioms LowerBound.infeasible_of_span_exceeded
#print axioms LowerBound.infeasible_of_memory_exceeded
#print axioms LowerBound.family_infeasible_of_cpu_budget
#print axioms LowerBound.family_infeasible_of_wall_work
#print axioms LowerBound.op_family_infeasible_of_wall_work
#print axioms LowerBound.cex_tree_bound_fails_under_sharing
#print axioms LowerBound.diamondChain_exponential_gap
#print axioms LowerBound.cex_warm_cache_breaks_work_bound
#print axioms LowerBound.cex_dropped_dep_breaks_work_and_span
#print axioms LowerBound.cex_parallel_task_breaks_work_span
#print axioms LowerBound.cex_recomputation_breaks_frontier_mem
#print axioms LowerBound.cex_work_fits_span_fails
#print axioms LowerBound.cex_span_fits_work_fails
#print axioms LowerBound.cex_wall_fits_cpu_budget_fails
#print axioms LowerBound.cex_architecture_escape
#print axioms LowerBound.cex_witness_collapses_span_not_work
#print axioms LowerBound.yukon_infeasible_of_cpu_seconds_gt_72000
#print axioms LowerBound.yukon_family_infeasible_of_op_micros
#print axioms LowerBound.yukon_conv_threshold_corollary
#print axioms LowerBound.yukon_mpset_threshold_corollary
#print axioms LowerBound.yukon_infeasible_of_span_gt_36000
#print axioms LowerBound.yukon_infeasible_of_mem_gt_24gib
#print axioms LowerBound.cex_dead_task_not_billed
#print axioms LowerBound.cex_zero_work_skips_scratch
