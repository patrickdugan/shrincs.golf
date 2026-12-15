# Worker A · Milestone 2

The numerical premises of [the pinned bridge](https://github.com/patrickdugan/shrincs.golf/blob/1ac9424bdae43288fdb2a98ee8e241dbab2dc462/research/worker-a-lean/CodeWMeanBridge.lean#L14059-L14066) are impossible for all 30 required loads. The underlying RowMean statement remains open. This checkpoint contains research changes only. The q = 11 inequality, the 30-load witness and the final MeanTable proof are still outstanding.

## Where the budget fails

[MeanBridgeBudget.bridge_infeasible](MeanBridgeBudget.lean) imports the pinned definitions. It proves that the four individual upper bounds and their total budget imply False. In particular, the ring differences have nonnegative lower bounds from the existing event inequalities. No negative correction can cancel the offending summand.

At q = 11 the whole budget is 73,377,005 / 10⁴². [The first term](https://github.com/patrickdugan/shrincs.golf/blob/1ac9424bdae43288fdb2a98ee8e241dbab2dc462/research/worker-a-lean/CodeWMeanBridge.lean#L13806-L13819) in ringCombNonBD10PrefExact is regularCascadePrice 11 0 = 6930 / 17179869184. It consumes about 5.49735 × 10²⁷ times the whole budget. The price bounds an event without retaining the coverage costs for the other blocks.

[MeanBridgeBudget.separate_floors](MeanBudgetFloor.lean) also proves two independent ring lower bounds. Both regularCascadePrice q 0 and ringCombCascadeExact q exceed 10¹⁵ times the budget at every requested load. For every requested q ≥ 11 the deep term exceeds 10¹⁴ times the budget. [Exact fractions for all 30 rows](audit/bridge_obstruction_30.json) were computed separately in Python. The Lean proofs use no Python data.

## Alternative bound

[MeanMarginal.lean](MeanMarginal.lean) retains the direct and ring bothDirect baseline and removes each additional cut in coordinate order, telescoping the product. Each increment factors into a single block difference times the other nine block payoffs on the same target and donors. Only positions 0 through 46 can contribute. This accounts for prefix, ring and deep cuts without adding standalone event probabilities.

[MeanGainIE.lean](MeanGainIE.lean) proves the exact local difference by retaining the 16 inclusion–exclusion subsets containing the specified coordinate. [MeanSupport.lean](MeanSupport.lean) removes inactive donors. [MeanGainNum.lean](MeanGainNum.lean) gives the integer numerator before division and proves its nonnegativity. A three-donor instance has denominator 1190⁴ = 2,005,339,210,000. Subtracting rounded upper estimates would have no such guarantee.

[MeanPivotal.lean](MeanPivotal.lean) proves that the difference counts words failing exactly the marked coordinate. Its theorem gain_le_three permits any triple of donors. For the distinguished coordinate the retained donors must miss. For any other coordinate touched by an omitted donor we may count automatic success. This inequality holds pointwise and preserves the other nine factors. Each triple provides an upper bound, so minimizing over a subset of triples is safe.

## Joint probability bounds

[MeanJoint.lean](MeanJoint.lean) proves that relabeling donors preserves the gain. For a fixed tree certificate, each label has a set of paths that pay it. The probability of one assignment is the product of those set sizes divided by the corresponding powers of 2⁵⁰. The expected gain on that assignment equals this probability times the conditional average over the paying paths and all remaining free paths. This equality also handles empty sets. Distinct labels require distinct donors, so weighted_occurs bounds the event by one canonical assignment times the falling factorial. The conditional average still includes all the other nine block payoffs.

[MeanFamilies.lean](MeanFamilies.lean) sums these charges over distinct certificates of admissible lengths. A deep event with 11 donors requires a bijection, leaving zero free donors. [MeanCases.lean](MeanCases.lean) proves that every nonzero correction is covered by the stated prefix, ring or deep alternatives. This gives a replacement for the pinned budget test. It uses neither an independent-target assumption nor a unit payoff for the other blocks.

[MeanZero.lean](MeanZero.lean) and [MeanWindow.lean](MeanWindow.lean) prove a cardinality bound on the number of adjacent extra vertices by tracking their two children and the donors available to supply each level. Inside a 512-slot window a donor cannot supply two different levels. This removes 119 of the 1,410 load-position pairs, including all six positions 0 through 5 at q = 11.

### Certificate computation

[MeanCapped.lean](MeanCapped.lean) proves that discarding a row when its minimum donor requirement exceeds the remaining budget preserves the eligible certificates. The bound_family theorem uses a separate marginal at the actual depth of each paying label. The factor multiplying the conditional gain is the falling factorial times the product of those marginals. It is an upper bound on assignment mass, so it can exceed the probability of the union.

A deep tree now has to contain a label in its tenth layer. A late prefix tree has to reach its ninth layer. The proof follows the actual recovery steps and the failure one layer earlier. The [Python check](checks/family_counts.py) counted 9,136 deep tree shapes per root at q = 11, down from 47,580 with the length filter alone. The analogous late prefix count fell from 51,376 to 15,752. These counts and the [rational coefficients](audit/families11.json) are numerical diagnostics. Lean verifies the pruning lemmas independently.

[MeanExtent.lean](MeanExtent.lean) permits truncation at the final occupied depth of the certificate. [MeanSeparated.lean](MeanSeparated.lean) uses this depth to select the prefix and suffix for avgPaths_occurs_pre_suf_dom_le and single_layer_dom_after10_ring_mix. When their hypotheses hold, cutCost takes the smaller of the original conditional bound and a second bound. The latter pays for direct coverage of the separated blocks plus the exact joint gain on the event that another cut increases a payoff there. The collision term remains in the same path average. It cannot be discarded or factored into independent probabilities. The inequality rowPrice_le proves that this choice never increases the previous upper bound.

The [enumeration log](audit/family_counts.log) gives the number of ring shapes eligible for the second bound. It counts each depth offset separately and excludes the conditional payoffs.

### Numerical obligation

The remaining q = 11 inequality in eleven_of_split is

```
seamDirectExact 11 + ringCombBothDirectExact 11
  + ∑ i ∈ Finset.Ico 6 47, splitPrice origin 11 i ≤ 73377005 / 10^42
```

The theorem table_of_split requires the analogous inequality at each requested load. No numerical solution is implied by the reduction. In particular, the pre-existing direct search estimates do not certify either the direct term or the bothDirect excess. For the remaining 41 gains, evaluation must retain the same target and other nine block payoffs when conditioning on the payer labels. A direct sum over the target and 11 paths starts with 2⁶⁰⁰ choices. The label filters reduce the outer sum but leave these path averages as the main unresolved calculation.

## Water filling at bin 764

[WaterBudget.lean](WaterBudget.lean) proves exact residual budgets at the fixed cutoff. The path terms for q = 33 through 80 plus the reserved tail above 80 consume 10.895364634624% of the path allowance. The q = 1 pair contribution is positive and is subtracted exactly. The proofs of path_residual and pair_residual run both ways.

[WaterScores.lean](WaterScores.lean) converts uniform donor expectations at q = 2 through 32 to sums of natural numbers. A q-row is scaled by routes^(32-q) to put every row over the same denominator. Both paths in the pair term use the same local tape, including the early and late terms.

[WaterRoots.lean](WaterRoots.lean) kernel-checks 32 path brackets and 16 pair brackets. [WaterEdges.lean](WaterEdges.lean) proves that shifting a bin by the exponent divides its integer endpoint by two with Euclidean rounding. This recovers every endpoint. Only the first 764 path bins have positive excess. The pair diagonal still uses all 3,270 bins. The independent [integer check](audit/water.log) verifies all 3,597 brackets against the defining powers.

The open inequalities in fast_path_iff and fast_pair_iff are sums over actual donor histories. Evaluating them directly would require routes^q tuples per row. No bound for those sums is claimed here.

### Integrating out the donor words

[WaterJoint.lean](WaterJoint.lean) fixes the donor paths, one block and two target paths. Each donor has one word. To constrain that word simultaneously on both targets, take the minimum of the two upper bounds at each coordinate, with 7 for an unconstrained coordinate. A full disclosure forces the corresponding height to be 7. The theorem bothCDF_eq counts the allowed words with the five-step sum-12 recurrence, then multiplies only across distinct donors.

[WaterDiff.lean](WaterDiff.lean) takes differences of these cumulative counts. Its proof uses a partition of a finite set, so the natural-number subtractions are exact. [WaterCount.lean](WaterCount.lean) applies this operation twice to recover the joint count of a pair of height vectors. The two vectors retain the same donor assignments. [WaterTen.lean](WaterTen.lean) proves this count applies to the actual local tape through eDonors. [WaterTotals.lean](WaterTotals.lean) sums over targets, keeping the diagonal, late and early terms separate.

[WaterChain.lean](WaterChain.lean) and [WaterDP.lean](WaterDP.lean) group each block by its 327 possible positive-count bins. Starting with the terminal price function, tabulate the suffix contribution at each incoming bin and propagate it back over the ten blocks. The recurrence uses 764 entries for the path excess and 3,270 for the pair diagonal. A zero CDF contributes zero. A bin beyond the table also contributes zero. The theorem tabulate_eq proves both truncations preserve the sum.

[WaterPair.lean](WaterPair.lean) handles distinct targets. It caps two running prefix products after each block and processes the final block separately. For paths sharing the first 46 bits, the last step uses the shared prefix squared and the exact pair endpoint. For other pairs it uses the product of the individually capped counts. The identity cap_square includes the case where the last factor is zero.

[WaterCutoff.lean](WaterCutoff.lean) proves that any path with mass at most 304588695686998619639380 contributes zero excess, even allowing for rounding in all ten bins. [WaterRepeated.lean](WaterRepeated.lean) verifies a special case on real paths. For eleven donors following the target path, exactly 780^11 word assignments per block have all five heights at most six. This is a conditional count for one class of paths.

[Independent tests](audit/shared.log) enumerate 1,416,100 two-word assignments for one pair of channels, then check 26 cumulative counts and 26 exact counts. They also test an eleven-donor example and compare four small ten-block recurrences to exhaustive sums. These are regression tests.

### Remaining inequalities

Theorems path_dp_iff and shared_iff convert PathRest and PairRest at waterCut exactly to

```
weighted pathDP   * pathD           ≤ pathRoom * denom routes
weighted sharedDP * (pairD * 10^59) ≤ pairRoom * denom (routes^2)
```

These expressions remove the explicit sum over 1190^(10q) donor word assignments for fixed paths. They still sum over 2^(50q) ordered donor paths and over the targets. The joint recurrence also needs a sparse representation to make large cases practical. A certified aggregation or upper bound across these paths is still required. Neither inequality has been discharged. The mean and lower-layer obligations remain separate.


A separate [integration check](integration/Conditional.lean) uses the [Gate 4 pin](https://github.com/patrickdugan/shrincs.golf/tree/cdd599f474b8172a03273c382eb3035523e3bac2) with the research imports. Its [audit](integration/Conditional.log) covers a conditional certificate for Native.candidate at 549,600 cycles. It assumes BelowRoot, the 30 mean inequalities, and the two residual inequalities above. It used 4,723,724 KiB with the machine modules imported, above the 3.8 GiB Worker A target. This check does not establish IdealSecure or produce a submission.

To repeat the integration check, put the Gate 4 candidate oleans and the ten pinned CodeWMean dependencies of CodeWMeanBridge (including the bridge) in one Lean import tree. Put the replay output directory on LEAN_PATH alongside that tree and the standard contest dependencies. Then run this command from the Worker A repository root.

```bash
LEAN_NUM_THREADS=1 lean -j1 -M6800 -DautoImplicit=false research/worker-a-lean/integration/Conditional.lean
```

## Replay results

* [Lean run](audit/replay.log) used Lean 4.33.1 with one thread, prebuilt pinned Bridge prerequisites and a fresh build of CodeWMeanExactCov and the thirty research modules. Peak RSS was 3,951,004 KiB, or 3.768 GiB. The cgroup reported zero swap at the start and end of each command. This measurement excludes building the pre-existing heavy imports. The numeric endpoint table used 505,924 KiB. No per-load mean shards were built.
* [Axiom audit](audit/Audit.log) checked 329 declarations including the fourteen histogram modules. Only propext, Classical.choice and Quot.sound occurred. The private price lemma is used by the audited obstruction proof.
* [Three-donor checks](audit/check_marginal.log) matched signed and direct positive calculations on 562 marked orbits. The [lookup rows](audit/gain_e3.json) contain the marked three-bit pattern, seven counts of other uncut patterns 1 through 7, then the numerator. An uncovered other coordinate without donors forces zero. [Four-donor checks](audit/check_projection.log) verified all 248,064 projections in the test. The [lookup helper](checks/marginal_lut.py) tried at most 16 triples per case and matched exhaustive minima in [441 additional examples](audit/marginal_lut.log). Numerical tables and the search heuristic were tested outside Lean.
* [Submission layout](audit/submission.log) passed at the unmodified Worker A pin with 1,000 files and 23,039,279 bytes. The submission directory was compared with a clean archive. Its existing metadata says 2,756 bytes. No change to the 2,748-byte target was made. Yukon and comparator have not been run for this checkpoint.

## Reproduce

The research files build against the pinned ShrincsGolfCandidate.Match.Tapered.CodeWMeanBridge and its dependencies. Set LEAN_PATH to include these compiled modules. From the repository root, use Lean 4.33.1, Python 3 and NumPy. The replay directory must be new.

```bash
python3 research/worker-a-lean/replay.py "$PWD" /tmp/worker-a-replay
```

The replay writes all generated output to that directory. For the exact price table alone, run `python3 -B research/worker-a-lean/checks/bridge_obstruction.py` from a scratch directory using the script's absolute path.
