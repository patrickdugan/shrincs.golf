/-
  SHRINCS-LOWERBOUND-01 — Module 5: Cost Models, Restricted Verifier Families,
  and Conditional Budget-Infeasibility Theorems

  Explicitly distinguishes:
  - total CPU-work budget (`maxCpuWork`),
  - elapsed wall-clock limit (`maxWall`),
  - core concurrency limit (`maxCores`), and
  - peak memory limit (`maxMem`).

  All operation-to-work cost bounds are explicit parameterized hypotheses (`CostSound`);
  no empirical throughput or hardware calibration is hardcoded here.
-/
import LowerBound.DepthAndMemory

set_option autoImplicit false

namespace LowerBound

/-- Resource budget for proof-verification qualification.
    Explicitly separates `maxCpuWork` (total CPU-time / work budget) from `maxWall`
    (elapsed wall-clock deadline) and `maxCores` (parallelism cap). -/
structure ResourceBudget where
  maxCores : Nat
  maxWall : Nat
  maxCpuWork : Nat
  maxMem : Nat

/-- A schedule qualifies under `B` iff it respects core cap, wall deadline,
    total CPU-work budget, and peak live memory limit. -/
def Qualifies {n : Nat} (W : Workload n) (B : ResourceBudget)
    (S : AdmissibleSchedule W) : Prop :=
  S.cores ≤ B.maxCores ∧
  S.horizon ≤ B.maxWall ∧
  totalWork S ≤ B.maxCpuWork ∧
  peakMem S ≤ B.maxMem

/-- Certified per-node operation work under `k` operation kinds with abstract unit costs. -/
def opWork {n k : Nat} (ops : Fin n → Fin k → Nat) (unitCost : Fin k → Nat)
    (v : Fin n) : Nat :=
  sumFin k (fun _ => true) (fun i => ops v i * unitCost i)

/-- Explicit cost-model soundness hypothesis: for every mandatory task `v`,
    its intrinsic work `W.work v` is at least its certified operation cost.
    Empirical calibration of `unitCost` lies strictly outside this kernel claim. -/
def CostSound {n k : Nat} (W : Workload n) (ops : Fin n → Fin k → Nat)
    (unitCost : Fin k → Nat) : Prop :=
  ∀ v : Fin n, Mandatory W v → opWork ops unitCost v ≤ W.work v

/-- Total certified mandatory work across the unique-node mandatory closure of `W`. -/
def certifiedMandatoryWork {n k : Nat} (W : Workload n)
    (ops : Fin n → Fin k → Nat) (unitCost : Fin k → Nat) : Nat :=
  sumFin n (mandatoryBool W) (opWork ops unitCost)

theorem certifiedMandatoryWork_le_minMandatoryWork {n k : Nat} (W : Workload n)
    (ops : Fin n → Fin k → Nat) (unitCost : Fin k → Nat)
    (hsound : CostSound W ops unitCost) :
    certifiedMandatoryWork W ops unitCost ≤ minMandatoryWork W := by
  unfold certifiedMandatoryWork minMandatoryWork
  apply sumFin_mono
  · intro _ h; exact h
  · intro v hv
    exact hsound v ((mandatoryBool_iff W v).mp hv)

/-- Conditional Budget-Infeasibility Theorem 1 (Total CPU-Work Budget):
    If certified mandatory work exceeds `B.maxCpuWork` under a sound cost model,
    NO admissible schedule of `W` qualifies under `B` — regardless of scheduling,
    DAG sharing, memoization, eviction/recomputation, or parallelism. -/
theorem infeasible_of_cpu_budget_exceeded {n k : Nat} (W : Workload n)
    (B : ResourceBudget) (ops : Fin n → Fin k → Nat) (unitCost : Fin k → Nat)
    (hsound : CostSound W ops unitCost)
    (hexceed : B.maxCpuWork < certifiedMandatoryWork W ops unitCost) :
    ∀ S : AdmissibleSchedule W, ¬ Qualifies W B S := by
  intro S hqual
  have hcert := certifiedMandatoryWork_le_minMandatoryWork W ops unitCost hsound
  have hwork := work_lower_bound W S
  have hcpu : totalWork S ≤ B.maxCpuWork := hqual.2.2.1
  omega

/-- Conditional Budget-Infeasibility Theorem 2 (Core × Wall-Time Throughput Ceiling):
    If certified mandatory work exceeds `B.maxCores * B.maxWall`, NO admissible
    schedule qualifies under `B`, even if `B.maxCpuWork` were unconstrained. -/
theorem infeasible_of_wall_work_exceeded {n k : Nat} (W : Workload n)
    (B : ResourceBudget) (ops : Fin n → Fin k → Nat) (unitCost : Fin k → Nat)
    (hsound : CostSound W ops unitCost)
    (hexceed : B.maxCores * B.maxWall < certifiedMandatoryWork W ops unitCost) :
    ∀ S : AdmissibleSchedule W, ¬ Qualifies W B S := by
  intro S hqual
  have hcert := certifiedMandatoryWork_le_minMandatoryWork W ops unitCost hsound
  have hpar := mandatory_work_le_cores_mul_horizon W S
  have hcores : S.cores ≤ B.maxCores := hqual.1
  have hwall : S.horizon ≤ B.maxWall := hqual.2.1
  have hmul : S.cores * S.horizon ≤ B.maxCores * B.maxWall := Nat.mul_le_mul hcores hwall
  omega

/-- Conditional Budget-Infeasibility Theorem 3 (Dependency-Depth / Elapsed Wall Time):
    If any mandatory dependency chain has duration strictly exceeding `B.maxWall`,
    NO duration-respecting admissible schedule qualifies under `B`, regardless of
    how large `B.maxCores` and `B.maxCpuWork` are. -/
theorem infeasible_of_span_exceeded {n : Nat} (W : Workload n)
    (B : ResourceBudget) (c : List (Fin n)) (hc : DepChain W c)
    (hexceed : B.maxWall < chainDur W c) :
    ∀ S : AdmissibleSchedule W, RespectsDuration W S → ¬ Qualifies W B S := by
  intro S hdur hqual
  have hspan := span_lower_bound W S hdur c hc
  have hwall : S.horizon ≤ B.maxWall := hqual.2.1
  omega

/-- Conditional Budget-Infeasibility Theorem 4 (Unconditional Peak Memory):
    If some positive-work mandatory task requires `depsMem + scratch > B.maxMem`,
    NO admissible schedule qualifies under `B` — even with arbitrary eviction/recomputation,
    unlimited wall time, and unlimited CPU work. -/
theorem infeasible_of_memory_exceeded {n : Nat} (W : Workload n)
    (B : ResourceBudget) (v : Fin n) (hm : Mandatory W v) (hw : 0 < W.work v)
    (hexceed : B.maxMem < depsMem W v + W.scratch v) :
    ∀ S : AdmissibleSchedule W, ¬ Qualifies W B S := by
  intro S hqual
  have hmem := unconditional_mem_lower_bound W S v hm hw
  have hcap : peakMem S ≤ B.maxMem := hqual.2.2.2
  omega

/-- A concrete verifier instance pairing a finite workload with the semantic claim it certifies. -/
structure VerifierInstance where
  numTasks : Nat
  workload : Workload numTasks
  semanticClaim : Prop

/-- A restricted verifier family targeting `Spec : Prop` whose members share a
    certified mandatory work floor `workFloor` (for example, all schedules and DAG
    encodings constrained to replay a fixed DP transition core). -/
structure RestrictedVerifierFamily (Spec : Prop) where
  member : VerifierInstance → Prop
  certifies_spec : ∀ inst, member inst → inst.semanticClaim = Spec
  workFloor : Nat
  mandatory_floor : ∀ inst, member inst → workFloor ≤ minMandatoryWork inst.workload

/-- Family-level Conditional Budget Infeasibility (CPU-work budget). -/
theorem family_infeasible_of_cpu_budget {Spec : Prop}
    (F : RestrictedVerifierFamily Spec) (B : ResourceBudget)
    (hexceed : B.maxCpuWork < F.workFloor) :
    ∀ inst, F.member inst → ∀ S : AdmissibleSchedule inst.workload,
      ¬ Qualifies inst.workload B S := by
  intro inst hmem S hqual
  have hfl := F.mandatory_floor inst hmem
  have hwk := work_lower_bound inst.workload S
  have hcpu := hqual.2.2.1
  omega

/-- Family-level Conditional Budget Infeasibility (cores × wall ceiling). -/
theorem family_infeasible_of_wall_work {Spec : Prop}
    (F : RestrictedVerifierFamily Spec) (B : ResourceBudget)
    (hexceed : B.maxCores * B.maxWall < F.workFloor) :
    ∀ inst, F.member inst → ∀ S : AdmissibleSchedule inst.workload,
      ¬ Qualifies inst.workload B S := by
  intro inst hmem S hqual
  have hfl := F.mandatory_floor inst hmem
  have hpar := mandatory_work_le_cores_mul_horizon inst.workload S
  have hmul : S.cores * S.horizon ≤ B.maxCores * B.maxWall := Nat.mul_le_mul hqual.1 hqual.2.1
  omega

/-- A restricted family parameterized by a certified mandatory operation-count floor `opFloor`
    (single dominant op kind) and an external unit-cost lower bound `unitCostFloor`. -/
structure RestrictedOpFamily (Spec : Prop) where
  member : VerifierInstance → Prop
  certifies_spec : ∀ inst, member inst → inst.semanticClaim = Spec
  opCount : (inst : VerifierInstance) → Fin inst.numTasks → Nat
  opFloor : Nat
  mandatory_op_floor : ∀ inst, member inst →
    opFloor ≤ sumFin inst.numTasks (mandatoryBool inst.workload) (opCount inst)

/-- Uniform family-level lifting with an explicit cost-model hypothesis:
    for any unit-cost lower bound `c_lb` sound on `inst`, if `B.maxCores * B.maxWall < opFloor * c_lb`
    (or `B.maxCpuWork < opFloor * c_lb`), then no schedule of `inst` qualifies under `B`. -/
theorem op_family_infeasible_of_wall_work {Spec : Prop}
    (F : RestrictedOpFamily Spec) (B : ResourceBudget) (c_lb : Nat)
    (hexceed : B.maxCores * B.maxWall < F.opFloor * c_lb)
    (inst : VerifierInstance) (hmem : F.member inst)
    (hcost : ∀ v : Fin inst.numTasks, Mandatory inst.workload v →
      F.opCount inst v * c_lb ≤ inst.workload.work v) :
    ∀ S : AdmissibleSchedule inst.workload, ¬ Qualifies inst.workload B S := by
  intro S hqual
  have hsum_mul : ∀ (xs : List (Fin inst.numTasks)) (P : Fin inst.numTasks → Bool)
      (f : Fin inst.numTasks → Nat),
      (xs.map (fun v => if P v then f v * c_lb else 0)).sum =
      (xs.map (fun v => if P v then f v else 0)).sum * c_lb := by
    intro xs P f
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      cases P a <;> simp [Nat.add_mul]
  have hprod_le : F.opFloor * c_lb ≤ minMandatoryWork inst.workload := by
    have hfl := Nat.mul_le_mul_right c_lb (F.mandatory_op_floor inst hmem)
    unfold sumFin at hfl
    rw [← hsum_mul] at hfl
    have hmono : sumFin inst.numTasks (mandatoryBool inst.workload)
        (fun v => F.opCount inst v * c_lb) ≤ minMandatoryWork inst.workload := by
      unfold minMandatoryWork
      apply sumFin_mono
      · intro _ h; exact h
      · intro v hv; exact hcost v ((mandatoryBool_iff inst.workload v).mp hv)
    exact Nat.le_trans hfl hmono
  have hpar := mandatory_work_le_cores_mul_horizon inst.workload S
  have hmul : S.cores * S.horizon ≤ B.maxCores * B.maxWall := Nat.mul_le_mul hqual.1 hqual.2.1
  omega

end LowerBound
