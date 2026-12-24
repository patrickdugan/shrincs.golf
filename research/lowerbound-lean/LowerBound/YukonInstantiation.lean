/-
  SHRINCS-LOWERBOUND-01 — Module 7: Parameterized Yukon Budget Instantiation

  STRICT SCIENTIFIC BOUNDARY:
  - The budget constants below transcribe ONLY the verbatim integer limits from
    `verifier/verify.py` (commit-pinned `1a9c2f8b`):
      `CPUAffinity = 2`, `WALL_SECONDS = 36_000`, `MEMORY_BYTES = 24 * 1024^3`.
  - Every infeasibility theorem below is STRICTLY CONDITIONAL on explicit
    mathematical hypotheses:
      (H1) mandatory-core operation count floor `opFloor`, and
      (H2) sound per-operation work lower bound `c_lb` (in microseconds/op or CPU-s).
  - NO empirical benchmark throughput, hardware calibration, or unformalized bridge
    from historical C++/WSL runs is assumed as an axiom or embedded as a proven fact.
    All empirical bridges are audited externally in `REPORT.md` and marked OPEN where
    unsupported.
-/
import LowerBound.Budget

set_option autoImplicit false

namespace LowerBound

/-- Exact Yukon verifier resource ceilings from `verifier/verify.py` (seconds / bytes).
    - `maxCores = 2` (`cpus = sorted(os.sched_getaffinity(0))[:2]`)
    - `maxWall = 36_000 s` (`WALL_SECONDS = 600 * 60`)
    - `maxCpuWork = 72_000 CPU-s` (`2 * 36_000 = 20 CPU-hours`)
    - `maxMem = 24 GiB` (`24 * 1024^3 = 25_769_803_776 B`, `MemorySwapMax = 0`) -/
def yukonBudgetSeconds : ResourceBudget where
  maxCores := 2
  maxWall := 36000
  maxCpuWork := 72000
  maxMem := 25769803776

/-- Exact Yukon verifier resource ceilings expressed in integer microseconds (`1 s = 10^6 µs`). -/
def yukonBudgetMicros : ResourceBudget where
  maxCores := 2
  maxWall := 36000000000
  maxCpuWork := 72000000000
  maxMem := 25769803776

/-- Pure conditional CPU-second threshold: any workload whose mandatory work exceeds
    `72,000` CPU-seconds (`20` CPU-hours) has NO qualifying admissible schedule under Yukon. -/
theorem yukon_infeasible_of_cpu_seconds_gt_72000 {n : Nat} (W : Workload n)
    (hexceed : 72000 < minMandatoryWork W) :
    ∀ S : AdmissibleSchedule W, ¬ Qualifies W yukonBudgetSeconds S := by
  intro S hqual
  have hwk := work_lower_bound W S
  have hcpu : totalWork S ≤ 72000 := hqual.2.2.1
  omega

/-- Pure conditional operation-product threshold in microseconds:
    For ANY restricted verifier family `F` with certified mandatory operation floor `F.opFloor`,
    and ANY member `inst` whose cost model satisfies `∀ v, Mandatory v → opCount v * c_lb ≤ work v`,
    if `72_000_000_000 < F.opFloor * c_lb`, NO admissible schedule qualifies under `yukonBudgetMicros`. -/
theorem yukon_family_infeasible_of_op_micros {Spec : Prop}
    (F : RestrictedOpFamily Spec) (c_lb : Nat)
    (hexceed : 72000000000 < F.opFloor * c_lb)
    (inst : VerifierInstance) (hmem : F.member inst)
    (hcost : ∀ v : Fin inst.numTasks, Mandatory inst.workload v →
      F.opCount inst v * c_lb ≤ inst.workload.work v) :
    ∀ S : AdmissibleSchedule inst.workload, ¬ Qualifies inst.workload yukonBudgetMicros S :=
  op_family_infeasible_of_wall_work F yukonBudgetMicros c_lb hexceed inst hmem hcost

/-- Conditional arithmetic threshold corollary (Convolution scale `378,800,000`):
    IF a restricted family certifies `opFloor ≥ 378_800_000` mandatory convolutions AND
    a kernel cost model certifies `c_lb ≥ 191 µs/conv`, then `opFloor * c_lb > 72_000_000_000 µs`
    (`20 CPU-h`), so no admissible schedule qualifies under `yukonBudgetMicros`.
    NOTE: Whether the historical `v7.34` benchmark satisfies these two hypotheses on Yukon
    is NOT proved here; see `REPORT.md` Section 4 (both bridges audited as OPEN). -/
theorem yukon_conv_threshold_corollary {Spec : Prop}
    (F : RestrictedOpFamily Spec) (c_lb : Nat)
    (hop : 378800000 ≤ F.opFloor) (hc : 191 ≤ c_lb)
    (inst : VerifierInstance) (hmem : F.member inst)
    (hcost : ∀ v : Fin inst.numTasks, Mandatory inst.workload v →
      F.opCount inst v * c_lb ≤ inst.workload.work v) :
    ∀ S : AdmissibleSchedule inst.workload, ¬ Qualifies inst.workload yukonBudgetMicros S := by
  have hexceed : 72000000000 < F.opFloor * c_lb := by
    have hmul : 378800000 * 191 ≤ F.opFloor * c_lb := Nat.mul_le_mul hop hc
    omega
  exact yukon_family_infeasible_of_op_micros F c_lb hexceed inst hmem hcost

/-- Conditional arithmetic threshold corollary (`mpset` scale `102,517,947`):
    IF a restricted family certifies `opFloor ≥ 102_517_947` mandatory `mpset` calls AND
    a kernel cost model certifies `c_lb ≥ 703 µs/mpset`, then `opFloor * c_lb > 72_000_000_000 µs`
    (`20 CPU-h`), so no admissible schedule qualifies under `yukonBudgetMicros`.
    NOTE: Both hypotheses remain external/OPEN for historical receipts; see `REPORT.md`. -/
theorem yukon_mpset_threshold_corollary {Spec : Prop}
    (F : RestrictedOpFamily Spec) (c_lb : Nat)
    (hop : 102517947 ≤ F.opFloor) (hc : 703 ≤ c_lb)
    (inst : VerifierInstance) (hmem : F.member inst)
    (hcost : ∀ v : Fin inst.numTasks, Mandatory inst.workload v →
      F.opCount inst v * c_lb ≤ inst.workload.work v) :
    ∀ S : AdmissibleSchedule inst.workload, ¬ Qualifies inst.workload yukonBudgetMicros S := by
  have hexceed : 72000000000 < F.opFloor * c_lb := by
    have hmul : 102517947 * 703 ≤ F.opFloor * c_lb := Nat.mul_le_mul hop hc
    omega
  exact yukon_family_infeasible_of_op_micros F c_lb hexceed inst hmem hcost

/-- Conditional wall-time span threshold: any duration-respecting schedule of a workload
    with a mandatory dependency chain exceeding `36,000 s` fails Yukon regardless of core count. -/
theorem yukon_infeasible_of_span_gt_36000 {n : Nat} (W : Workload n)
    (c : List (Fin n)) (hc : DepChain W c) (hexceed : 36000 < chainDur W c) :
    ∀ S : AdmissibleSchedule W, RespectsDuration W S → ¬ Qualifies W yukonBudgetSeconds S :=
  infeasible_of_span_exceeded W yukonBudgetSeconds c hc hexceed

/-- Conditional peak-memory threshold: any workload with a positive-work mandatory task
    requiring `depsMem + scratch > 24 GiB` fails Yukon regardless of schedule or recomputation. -/
theorem yukon_infeasible_of_mem_gt_24gib {n : Nat} (W : Workload n)
    (v : Fin n) (hm : Mandatory W v) (hw : 0 < W.work v)
    (hexceed : 25769803776 < depsMem W v + W.scratch v) :
    ∀ S : AdmissibleSchedule W, ¬ Qualifies W yukonBudgetSeconds S :=
  infeasible_of_memory_exceeded W yukonBudgetSeconds v hm hw hexceed

end LowerBound
