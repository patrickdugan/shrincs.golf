# SHRINCS-LOWERBOUND-01 — Verified Resource Impossibility for a Restricted Verifier Family

**Repository:** `patrickdugan/shrincs.golf`  
**Research Branch:** `research/shrincs-lowerbound-01`  
**Preserved Historical Evidence Commits (Untouched):**
- Track 1 (`Comparison.comparison_proved`, Gate 4 verifier proofs): `work-below@12c57bbd6b475588018de64a0ef612a0d0ebbeee` (`refs/heads/research/frameup-05-comparison-proved`)
- Track 2 (`v7.34/v7.35` Gate 2 exact-rational pass & Yukon feasibility audit): `work-track2@1a9c2f8bfdb968ce22a109dab09352dc51478ef6` (`refs/heads/research/frameup-05-gate2-v734-audit`, parent `2b962c0fbbb3f94e23ebd75dfcf8f963fd948d6e`)
- Upstream contest reference (`Layr-Labs/shrincs.golf`, `#1` `2,753 B` `CodeW` + `Paired2753`): `eab8f72c0836db8a74e54014047563794a34064c`
- Protected submission files (`submission/claim.json`, `submission/Solution.lean`, `submission/ShrincsGolfCandidate/**`): **100% untouched** (`git diff 1a9c2f8b -- submission/` is empty).

---

## 1. Executive Summary & Exact Scope

This study converts the failed Yukon qualification of the `2,748 B` (`M = 2203`) FRAMEUP-05 Gate 2 proof into a kernel-checked Lean `v4.33.1` formalization of **resource-constrained proof verification**, while strictly separating:
1. **What IS mathematically proved in the Lean kernel** (Modules `LowerBound.Workload` through `LowerBound.YukonInstantiation`, 36 exported theorems, zero `sorry`, zero unapproved axioms, independently replayed via `lean4export` + `comparator`):
   - An abstract finite verification DAG model (`Workload n`) and discrete-time parallel memoizing schedule model (`AdmissibleSchedule W`) explicitly accounting for **shared subcomputations, dependencies, memoization, cache eviction/recomputation, and multi-core parallelism**.
   - A **schedule-independent work lower bound** (`work_lower_bound`: `minMandatoryWork W ≤ totalWork S`) and **parallel throughput law** (`minMandatoryWork W ≤ S.cores * S.horizon`), plus **acyclicity necessity** (`no_schedule_of_positive_mandatory_cycle`).
   - Separate **dependency-depth (span)** (`span_lower_bound`, requiring `RespectsDuration`) and **memory** bounds — carefully distinguishing **unconditional activation memory** (`unconditional_mem_lower_bound`, valid even with arbitrary eviction and recomputation) from **persistent-frontier cut memory** (`no_recomp_frontier_mem_bound`, requiring `NoRecomputation`), plus **parallelism-memory scratch coupling** (`concurrent_pair_scratch_bound`).
   - **Conditional budget-infeasibility theorems** (`infeasible_of_cpu_budget_exceeded`, `infeasible_of_wall_work_exceeded`, `infeasible_of_span_exceeded`, `infeasible_of_memory_exceeded`) lifted to **restricted verifier families** (`RestrictedVerifierFamily`, `RestrictedOpFamily`), explicitly distinguishing **total CPU work** (`maxCpuWork`) from **elapsed wall time** (`maxWall`).
   - **Ten kernel-verified tightness and separation counterexamples** (`Counterexamples.lean`), including an exact 4-node space-time tradeoff (`pebblingDAG`), an exponential DAG-vs-tree sharing gap (`diamondChain k`), three-way CPU-work vs. wall-time separations, an oracle-witness span-vs-work separation, and a formal proof-architecture escape theorem (`cex_architecture_escape`).
2. **Negative Applicability Result on Historical Benchmark Receipts (Section 4):**
   - Auditing commit-pinned receipts at `1a9c2f8b` (`GATE2_V734_AND_YUKON_FEASIBILITY.md`, `audit/gate2_v734_complete.json`, `verifier/verify.py`, `verifier/check_submission.py`) shows that **two critical bridges remain `OPEN`**:
     - **Bridge 3 (Mandatory-Core Containment):** Historical operation counts (`378.8M` convolutions, `102.5M` `build_mpset` calls) characterize a specific C++/Lean DP trace, not a formally certified lower bound over all implementations in a broader `M = 2203` verifier family.
     - **Bridge 4 (Kernel Cost-Model Calibration `CostSound`):** Empirical Lean `v4.33.1` throughput measurements were collected on a local WSL2 host and remain outside the Lean kernel; moreover, isolated SWAR convolution microbenchmarks (`56–91 µs/conv`) lie below the single-op convolution-only threshold (`191 µs/conv`), meaning empirical infeasibility relies on combined multi-op work (`mpset` + `EARLY` + `MeanTable` + `EVB`) rather than raw convolutions alone.
   - Accordingly, we **bank the abstract Lean theorems and this explicit negative applicability result** rather than overclaiming an unconditional formal impossibility proof for `M = 2203` on Yukon.
3. **Strict Non-Conflation with All Proof Architectures (Section 5):**
   - Even if Bridges 3 and 4 were closed for a restricted DP-replay family, `cex_architecture_escape` formally proves that **impossibility for a restricted verifier family does NOT establish impossibility across all proof architectures** certifying the same theorem. Proving that *every* Lean proof of the `2,748 B` security theorem fails Yukon remains completely **UNESTABLISHED**.

---

## 2. Formal Model & Core Theorems

All Lean modules live under `research/lowerbound-lean/` with zero external dependencies (pure Lean `v4.33.1` `Init`):

| Module | Role | Core Declarations |
|---|---|---|
| `LowerBound/Workload.lean` | Finite computation DAGs with canonical node sharing | `Workload`, `Mandatory`, `mandatoryBool`, `mandatoryBool_iff`, `minMandatoryWork`, `depsMem`, `DepChain`, `chainDur`, `treeWorkFuel` |
| `LowerBound/Schedule.lean` | Parallel memoizing/evicting execution traces | `Run`, `AdmissibleSchedule`, `totalWork`, `cacheMem`, `scratchAt`, `memAt`, `peakMem`, `RespectsDuration`, `NoRecomputation` |
| `LowerBound/WorkBound.lean` | Schedule-independent work & throughput bounds | `work_lower_bound`, `totalWork_le_cores_mul_horizon`, `mandatory_work_le_cores_mul_horizon`, `wall_time_lower_bound_of_work`, `no_schedule_of_positive_mandatory_cycle` |
| `LowerBound/DepthAndMemory.lean` | Critical-path span & unconditional/cut memory bounds | `span_lower_bound`, `work_span_wall_lower_bound`, `unconditional_mem_lower_bound`, `concurrent_pair_scratch_bound`, `no_recomp_frontier_mem_bound` |
| `LowerBound/Budget.lean` | Budgets, cost models & restricted verifier families | `ResourceBudget`, `Qualifies`, `CostSound`, `infeasible_of_*`, `RestrictedVerifierFamily`, `RestrictedOpFamily`, `family_infeasible_*`, `op_family_infeasible_of_wall_work` |
| `LowerBound/Counterexamples.lean` | 10 tightness, tradeoff & separation counterexamples | `mkAdmissibleSchedule`, `diamondChain_exponential_gap`, `cex_recomputation_breaks_frontier_mem`, `cex_architecture_escape`, `cex_witness_collapses_span_not_work`, etc. |
| `LowerBound/YukonInstantiation.lean` | Exact `verify.py` budget constants & conditional thresholds | `yukonBudgetSeconds`, `yukonBudgetMicros`, `yukon_infeasible_of_cpu_seconds_gt_72000`, `yukon_conv_threshold_corollary`, `yukon_mpset_threshold_corollary`, `yukon_infeasible_of_span_gt_36000`, `yukon_infeasible_of_mem_gt_24gib` |
| `LowerBound/AxiomAudit.lean` | Exhaustive `#print axioms` check | Audits all 36 exported theorems |

### Key Modeling Choices
- **Shared Subcomputations & Memoization (`Workload` + `cache`):** Canonical node IDs `v : Fin n` represent unique subcomputations. Once a run of `v` finishes at tick `t`, `v` may remain in `cache` across arbitrarily many future ticks and concurrent consumers at zero extra work (`minMandatoryWork` counts every mandatory node exactly once via `sumFin`, proven exact in `mandatoryBool_iff`).
- **Eviction & Recomputation (`runs` + `cache_sound`):** `cache` is free to drop any cached node at any tick to stay within RAM limits, and `runs` may contain multiple executions of the same node `v` to reload it later. `work_lower_bound` holds unconditionally across all such schedules via `sumFin_partition` (exact partitioning of runs by `r.node`).
- **Parallelism & Wall-vs-CPU Separation:** At each tick `t < horizon`, concurrent runs share `cores` work slots (`cap_ok`). Total CPU work `totalWork S = ∑_t cpuAt S t` equals `∑_r runWork r` (`totalWork_eq_sum_runs`) and obeys `totalWork S ≤ S.cores * S.horizon`. `ResourceBudget` keeps `maxCpuWork`, `maxWall`, `maxCores`, and `maxMem` as distinct fields so total CPU work and elapsed wall time are never conflated.
- **Unconditional vs. Conditional Memory Bounds:**
  - `unconditional_mem_lower_bound` proves `depsMem W v + W.scratch v ≤ peakMem S` for every positive-work mandatory task `v`, even under arbitrary cache eviction and recomputation.
  - `no_recomp_frontier_mem_bound` proves `sumFin n (liveFrontierAt W S t) W.mem ≤ cacheMem S t` ONLY under `NoRecomputation W S` — capturing live cut memory when values cannot be recomputed.
  - `concurrent_pair_scratch_bound` proves that concurrently active tasks add their scratchpad footprints on top of the live cache — directly formalizing the mechanism noted in `verifier/verify.py` (line 66) for capping `CPUAffinity` to 2 of 8 host CPUs under a 24 GiB cgroup ceiling.

See [`ASSUMPTION_INVENTORY.md`](ASSUMPTION_INVENTORY.md) for the complete hypothesis-to-theorem matrix and quantifier signatures.

---

## 3. Summary of Synthetic Counterexamples (`Counterexamples.lean`)

Every major assumption is accompanied by a small, kernel-checked counterexample proving it cannot be dropped without invalidating the bound:

| # | Theorem | Dropped Assumption / Phenomenon | Exact Kernel-Verified Witness |
|---:|---|---|---|
| 1 | `cex_tree_bound_fails_under_sharing`, `diamondChain_exponential_gap` | Replacing DAG sharing with unshared tree-expansion cost | 4-node diamond: `treeWork = 5 > 4 = totalWork`; parametric `diamondChain k`: `minMandatoryWork ≤ 3k + 1` while `treeWork ≥ 2^k` (exact Python check: `4·2^k - 3` for `k = 0..15`) |
| 2 | `cex_warm_cache_breaks_work_bound` | Dropping `cache_init` (warm pre-populated cache) | 2-node `0 → 1` (`work = [100, 1]`): `minMandatoryWork = 101`, `WarmCacheSchedule` achieves `totalWork = 1` |
| 3 | `cex_dropped_dep_breaks_work_and_span` | Dropping dependency availability | Same `chain2`: `UncheckedDepSchedule` achieves `totalWork = 1`, `horizon = 1` vs mandatory `101` |
| 4 | `cex_parallel_task_breaks_work_span` | Treating `chainWork` as span without `dur = work` | `parChain2` (`work = [4, 4]`, `dur = [2, 2]`, `cores = 2`): finishes in `horizon = 4 < 8 = chainWork` |
| 5 | `cex_recomputation_breaks_frontier_mem` | Dropping `NoRecomputation` on frontier cut memory | 4-node `pebblingDAG`: **every** no-recomp schedule has `peakMem ≥ 9`, while evicting & recomputing node `0` achieves **`peakMem = 6`** at `totalWork = 5 > 4` |
| 6a | `cex_work_fits_span_fails` | Confusing CPU-work budget with wall deadline | `minMandatoryWork = 12 ≤ 20 = maxCpuWork`, yet `chainDur = 11 > 10 = maxWall` → infeasible |
| 6b | `cex_span_fits_work_fails` | Confusing span with parallel throughput | `chainDur = 5 ≤ 10`, yet `minMandatoryWork = 21 > 2 × 10` → infeasible on 2 cores, qualifies on 3 cores |
| 6c | `cex_wall_fits_cpu_budget_fails` | Confusing elapsed wall time with total CPU work | 2-core schedule beats `maxWall = 10` (`horizon = 8`), yet consumes `totalWork = 16 > 12 = maxCpuWork` |
| 7 | `cex_architecture_escape` | Conflating restricted-family impossibility with all architectures | `heavyRestrictedFamily` (`workFloor = 25`) fails `B = (2, 10, 20, 10)`, yet `lightArchitectureInstance` proves the exact same `Spec` (`2 + 2 = 4`) within `B` (`totalWork = 4, horizon = 2`) |
| 8 | `cex_witness_collapses_span_not_work` | Assuming precomputed witnesses cut total Bellman-check work | `seqDP4` (`work = 4, span = 4`) vs `parallelWitnessCheck4` (`work = 4, span = 1`): intermediate witnesses parallelize layers without lowering `minMandatoryWork` |
| 9 | `cex_dead_task_not_billed` | Summing work over all `Fin n` instead of `Mandatory W` | Unreachable node of work `100` skipped; `totalWork = 1 < 101` |
| 10 | `cex_zero_work_skips_scratch` | Dropping `0 < W.work v` in `unconditional_mem_lower_bound` | Zero-work task with `scratch = 50` completes without an active tick (`peakMem = 1 < 50`) |

---

## 4. Audit of Historical Negative Benchmark Receipts Against Theorem Assumptions

We audit the commit-pinned historical evidence from `work-below@12c57bbd` and `work-track2@1a9c2f8b` (and `verifier/verify.py`, `verifier/check_submission.py`) strictly against the formal hypotheses of `LowerBound.Budget` and `LowerBound.YukonInstantiation`.

### 4.1 Commit-Pinned Evidence Inventory

| Artifact | Commit Pin | Verification Status | Exact Recorded Values |
|---|---|---|---|
| `verifier/verify.py` | `1a9c2f8b` (and `12c57bbd`) | Verbatim verifier code (re-checked by `run_tests.py`) | `WALL_SECONDS = 36,000 s` (`10 h`), `CPUAffinity = 2 CPUs` → `72,000 CPU-s` (`20 CPU-h`), `MEMORY_BYTES = 24 GiB` (`25,769,803,776 B`), `MemorySwapMax = 0`, deletes candidate `.olean`s before running `comparator` |
| `verifier/check_submission.py` | `1a9c2f8b` (and `12c57bbd`) | Verbatim verifier code (re-checked by `run_tests.py`) | `MAX_FILES = 1,000`, `MAX_FILE_BYTES = 8 MiB`, `MAX_TOTAL_BYTES = 32 MiB` |
| `research/worker-a-lean/audit/gate2_v734_complete.json` | `1a9c2f8b` (`2b962c0f`) | Commit-pinned exact rational JSON (re-checked by `run_tests.py`) | `K = 27`, `gate2_pass = true`, `ok_mean = true`, `main_p_u = 0.999709 ≤ 0.99987`, `P_tot = 1.433211` (`P_lo = 1.138837`), `Q_tot = 1.138803` (`+0.816%` PATH / `+0.778%` Pair max slack) |
| `research/below-root-lean/Comparison*.lean` & Gate 4 `Machine*.lean` | `12c57bbd` | Lean `v4.33.1` kernel-checked Track 1 & Gate 4 (`2,748 B`, `549,600` cycles, `2,254` comps) | Proves Track 1 (`Comparison.comparison_proved`) and Gate 4 worst-case verifier bounds; Gate 2 remains hypothesis |
| `research/worker-a-lean/GATE2_V734_AND_YUKON_FEASIBILITY.md` | `1a9c2f8b` | Commit-pinned **empirical prose audit** (NOT kernel-checked) | Native `-O3` C++ `v7.34/v7.35`: `~200.2 CPU-h` total (`39.0` EVB + `39.0` Mean + `15.3` PATH + `31.9` D+L + `75.0` EARLY); `> 2.5 GiB` raw tables; PDL op counts: `1,264,730` NJD triples, `34,172,649` `build_mpset`/pass (`102.5M` across P/D/L), `~378.8M` `Val<P>` convs; local WSL2 Lean `v4.33.1` microbenchmarks: `11k–18k` 192-bin SWAR convs/s (`56–91 µs`), `11,430` 49-lane MACs/s (`~88 µs`), `10,300` 16-lane EVB steps/s (`~97 µs`); `v8.0-b1` NO-EVB optimistic floor: `78.66M` convs / `1.15 CPU-h` C++ |
| Local uncommitted `A = 153` (`2,752 B`) ablations & scratch logs | *Uncommitted* | **Excluded from commit-pinned evidence** | Stored only in local scratch/untracked logs; not relied upon for any formal or commit-pinned claim |

### 4.2 Bridge-by-Bridge Applicability Audit

To instantiate `yukon_family_infeasible_of_op_micros` (or `infeasible_of_wall_work_exceeded`) on the historical `M = 2203` (`2,748 B`) Gate 2 failure, five bridges are required:

| Bridge | Formal Hypothesis Required | Audit Status | Detailed Assessment |
|---|---|---|---|
| **B1. Yukon Budget Parameters** | `B = yukonBudgetMicros` (`2` CPUs, `36,000 s`, `72,000 CPU-s`, `24 GiB`, cold cache) | **CLOSED** (verbatim spec) | Directly verified against `verifier/verify.py` (`WALL_SECONDS = 600*60`, `CPUAffinity[:2]`, `MEMORY_BYTES = 24*1024**3`, `MemorySwapMax = 0`, and lines 163–169 purging candidate `.olean`/`.ilean` caches prior to `comparator`, justifying `cache_init`). Note: `verify.py` shares this budget across `lake build` + `lean4export` + `comparator`, so `20 CPU-h` is an *upper* bound on available Gate 2 kernel time. |
| **B2. Restricted Family Definition & Mandatory Op Floor** | `F.mandatory_op_floor : opFloor ≤ sumFin (mandatoryBool W) (opCount inst)` | **OPEN** | The op counts in `1a9c2f8b:GATE2_V734_AND_YUKON_FEASIBILITY.md` (`378.8M` convs, `102.5M` `build_mpset` calls across P/D/L) describe the specific `v7.34/v7.35` C++ DP execution trace (and its generator scripts are not committed in `1a9c2f8b`). They are **not** kernel-checked as a mandatory lower bound over all verifiers in a broader family: e.g., algebraic batching/FFT convolutions, coarser-grid variants with different invariants, or compact dual LP/supermartingale witnesses are not formally excluded by a trace count. |
| **B3. Kernel Cost-Model Soundness (`CostSound`)** | `∀ v, Mandatory v → opCount v * c_lb ≤ W.work v` on Yukon hardware | **OPEN** (strictly outside kernel) | Empirical microbenchmarks (`56–91 µs/conv`, `~88 µs/MAC`, `~97 µs/EVB step`) were measured on a local WSL2 machine, not Yukon's production evaluation CPU, and depend on the chosen Lean/GMP encoding rather than a machine-checked kernel complexity lower bound. Crucially, our Lean threshold theorems sharpen the exact numerical gap: `yukon_conv_threshold_corollary` requires `c_lb ≥ 191 µs/conv` for `378.8M` convolutions alone to exceed `72 × 10^9 µs`, whereas the raw 192-bin SWAR conv microbenchmark is `56–91 µs/conv` (`~5.9–9.6 CPU-h`). Thus, even empirically, crossing `20 CPU-h` relies on the *composite* cost of `mpset` (`102.5M` calls; single-op threshold `703 µs/mpset`), `EARLY` (`75 CPU-h` C++), `MeanTable` (`39 CPU-h` C++), and `EVB` (`39 CPU-h` C++), none of which have a formal `CostSound` proof. |
| **B4. Witness / Table-Precomputation Escape** | Fixed Bellman-check work + `MAX_TOTAL_BYTES = 32 MiB` | **OPEN** (for compressed witnesses) | `cex_witness_collapses_span_not_work` proves abstractly that supplying intermediate `V_b` tables collapses span without reducing fixed-operator Bellman-check work, and `1a9c2f8b` notes verbatim `v7.34` tables (`> 1.14 GiB` EVB + `> 1.43 GiB` Water kernels) far exceed `check_submission.py`'s `32 MiB` ceiling. However, ruling out *all* compressed or symbolically parameterized witness representations remains **OPEN**. |
| **B5. Parallelism & `skipKernelTC` Interaction** | Single-pass kernel replay inside `comparator` | **CLOSED** (structural note) | Upstream `#1` (`eab8f72c`) sets `set_option debug.skipKernelTC true` across candidate modules so `lake build` skips kernel TC and `comparator` replays kernel proofs once; this improves the constant factor by at most `~2×` (avoiding double checking) and cannot bypass a `mandatory_work > B_cpu` lower bound for the single `comparator` pass. |

### 4.3 Formal Negative Applicability Result

Because **Bridges B2 and B3 are `OPEN`**, the existing negative benchmark receipts at `1a9c2f8b` **cannot** currently be linked soundly to `yukon_family_infeasible_of_op_micros` to produce an unconditional kernel-checked impossibility proof for `M = 2203` on Yukon. What we rigorously establish instead is:
1. **A banked, independently kernel-verified abstract impossibility theory** (`LowerBound/*.lean`) establishing exact schedule-independent work, span, memory, and conditional budget-infeasibility theorems for any restricted verifier family whose mandatory core and cost model satisfy explicit hypotheses; and
2. **A precise negative applicability audit** isolating the exact two unformalized bridges (`mandatory_op_floor` and `CostSound`) separating empirical disqualification of the `v7.34/v7.35` DP implementation from a formally verified family lower bound.

---

## 5. Restricted-Family Impossibility vs. All Proof Architectures

It is essential not to conflate three strictly nested levels of claims:

| Claim Level | Formal Statement | Status for `2,748 B` (`M = 2203`) |
|---|---|---|
| **Level 1 — Specific Implementation Failure** | A concrete implementation (`v7.34/v7.35` backward DP) exceeds Yukon's `20 CPU-h` / `32 MiB` limits under measured native C++ (`~200 CPU-h`) and Lean `v4.33.1` SWAR throughput. | **Empirically documented** (`1a9c2f8b`, outside Lean kernel). |
| **Level 2 — Restricted Verifier Family Impossibility** | Every admissible schedule (arbitrary DAG sharing, memoization, eviction/recomputation, and parallelism) of every verifier `inst ∈ F` carrying a certified mandatory core `workFloor > B.maxCores * B.maxWall` (or `opFloor * c_lb > B.maxCpuWork` under `CostSound`) fails qualification. | **Formally proved abstractly in Lean** (`Budget.lean`, `YukonInstantiation.lean`); instantiation to `v7.34` remains **conditional on OPEN Bridges B2 & B3**. |
| **Level 3 — All Proof Architectures Fail** | *Every* valid Lean `v4.33.1` proof of `ShrincsGolf.Certificate` for the fixed `2,748 B` (`M = 2203`) construction exceeds Yukon's budget under every possible mathematical proof technique. | **UNESTABLISHED / OPEN.** Not implied by Level 1 or Level 2. |

`LowerBound.cex_architecture_escape` formally witnesses the strict gap between Level 2 and Level 3 inside the Lean kernel: fixing a semantic claim `Spec` and resource budget `B`, `heavyRestrictedFamily` is provably infeasible under every admissible schedule, yet `lightArchitectureInstance` certifies the exact same `Spec` well within `B`.

Real-world contest evidence reinforces this distinction without optimizing the signature construction:
- In `1a9c2f8b`, `v7.34/v7.35` fails Yukon primarily because prime-ring wrap-around coupling (`M = 2203`) combined with `+0.8%` security slack drives an enormous multi-block `EVB`/DP state space.
- By contrast, upstream `#1` (`Layr-Labs/shrincs.golf@eab8f72c`, `2,753 B`, `CodeW` + `Paired2753`) uses a zero-`Event B` FTS architecture whose Gate 2 proof clears Yukon well inside `20 CPU-h` (while sitting near the file/byte walls: `980/1,000` files, `30.40/32 MiB`).
- Neither fact proves that no clever analytic/algebraic proof architecture exists for `M = 2203` — proving a Level 3 lower bound would require an unconditional proof-complexity lower bound over all dependent-type derivations in Lean `v4.33.1`.
- **Addendum ([`ARCH3_POTENTIAL_AUDIT.md`](ARCH3_POTENTIAL_AUDIT.md)):** A subsequent self-contained analytic and empirical audit ([`arch3_audit.py`](arch3_audit.py), [`arch3_audit_results.json`](arch3_audit_results.json)) tests compact potential, Beurling–Selberg Fourier–Laplace, Collatz–Wielandt, and `N_PAIRS = 1` Forward Radon–Nikodym (`w_RN(k) = min(1, 2^(k-11))`) relaxations on `M = 2203`, finding a sharp supercritical phase transition at `q · 2^(k-11) > 1` (`q ≥ 14`, `EVB = 8.49 × 10^-7` at `q = 10` vs `184.5` at `q = 18`) and `1.22×–1.54×` 10-block `(d, c)` potential inflation.

---

## 6. Relevance to EvalMath's Three-Dimensional Contest Design

Formal verification contests such as SHRINCS+ (`sig.golf` / EvalMath) are often discussed as one-dimensional optimization problems ("minimize signature size `S`"), with security (`127`-bit / `2^-128` failure) and verification (`verify.py`) treated as background pass/fail filters. The `SHRINCS-LOWERBOUND-01` analysis shows that EvalMath contests actually operate on a coupled **three-dimensional frontier**:

$$\text{Signature Size } (S, C, N_{\text{verify}}) \;\times\; \text{Security Margin } (\varepsilon_{\text{slack}}) \;\times\; \text{Verification Resources } (P, T_{\max}, B_{\text{cpu}}, M_{\max}, \text{Bytes}_{\max}, \text{Files}_{\max}).$$

Four concrete design lessons follow directly from our formal model and audit:

1. **Knife-Edge Security Margins Induce Steep Verification-Work Phase Transitions:**
   At `S = 2,748 B`, the fixed ideal-signer baseline consumes `94.81%` of the `2^-127` budget, leaving `+0.78%–+0.82%` slack for Gate 2 (`1a9c2f8b`). Any finite-state proof architecture whose discretization error scales inversely with state-space resolution experiences a sharp blowup in `minMandatoryWork` as `ε_slack → 0`. Evaluating contest designs solely on `S` hides how close a candidate sits to a verification-work cliff.
2. **Parallel Core Caps Couple Memory Safety to Total CPU Work:**
   In `verifier/verify.py`, the host has 8 CPUs but the verifier pins `CPUAffinity` to `2` CPUs specifically to prevent concurrent Lean module builds from exceeding `MemoryMax = 24 GiB` (`MemorySwapMax = 0`). Our `concurrent_pair_scratch_bound` and `mandatory_work_le_cores_mul_horizon` theorems formalize this exact tradeoff: bounding concurrent scratch memory by reducing `P` proportionally shrinks the total CPU-work budget `B_cpu = P * T_max` (`20 CPU-h`), turning a wall-time limit into a hard throughput ceiling.
3. **Cold-Cache Enforcement & Submission Size Caps Define the Legal Proof Boundary:**
   Purging candidate `.olean`s in `verify.py` enforces `cache_init` (`cex_warm_cache_breaks_work_bound`), preventing external precomputation from bypassing the work budget, while `MAX_TOTAL_BYTES = 32 MiB` and `MAX_FILES = 1,000` constrain witness-assisted span compression (`cex_witness_collapses_span_not_work`). Meanwhile, internal DAG memoization (`cex_tree_bound_fails_under_sharing`) remains completely legal — so meaningful verifier lower bounds must always be DAG-aware (`minMandatoryWork`), never call-tree counts.
4. **Separating Empirical Telemetry from Formal Impossibility in Benchmark Reporting:**
   EvalMath benchmarks should report verification telemetry (`CPU-seconds`, `wall-seconds`, `peak RSS`, `source bytes`, `file count`, `comparator replay time`) alongside `S` and `A` as first-class scorecard dimensions — and should maintain a crisp epistemic boundary between *empirically exceeding a verifier's budget* and *formally proving mathematical impossibility*.

---

## 7. Reproducibility & Independent Kernel Replay

All checks run CPU-only on Linux/WSL2 with Lean `v4.33.1` (`leanprover/lean4:v4.33.1`) and zero GPU/network/compute purchases:

```bash
cd research/lowerbound-lean
python3 run_tests.py
```

Verified outputs (recorded in [`audit_results.json`](audit_results.json)):
1. **Source Hygiene:** `9` Lean files scanned; `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `debug.skipKernelTC`, `unsafe`, `implemented_by`, or `extern`.
2. **Clean From-Scratch Kernel Build (`lean -j1`, zero `.olean` cache, zero `skipKernelTC`):** `9` modules compiled cleanly in **`6.61 s`**, peak RSS **`556.71 MiB`**, **`0` swap**, **`0` warnings**.
3. **Exhaustive `#print axioms` Audit (`LowerBound/AxiomAudit.lean`):** **`36/36`** exported theorems verified strictly within `[propext, Classical.choice, Quot.sound]` (`10` completely choice-free).
4. **Independent External Kernel Replay (`lean4export` + `landrun` + `comparator`):** **`36` theorems + `5` definitions** exported and re-typechecked from scratch in **`5.05 s`** → **`Your solution is okay!`**.
5. **Independent Python Model Verification & Receipt Cross-Check:** `diamondChain(0..15)`, `pebblingDAG` recomputation tradeoff, `200` seeded random DAGs × `5` schedules = **`1,000`** checked admissible parallel/memoizing/evicting schedules (`0` violations), verbatim `verify.py`/`check_submission.py` constant checks, exact rational `gate2_v734_complete.json` check, and verification that `submission/` is 100% untouched relative to `1a9c2f8b`.
