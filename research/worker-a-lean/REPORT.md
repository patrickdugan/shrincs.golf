# Worker A · Milestone 2

The numerical premises of [the pinned bridge](https://github.com/patrickdugan/shrincs.golf/blob/1ac9424bdae43288fdb2a98ee8e241dbab2dc462/research/worker-a-lean/CodeWMeanBridge.lean#L14059-L14066) are impossible for all 30 required loads. The underlying RowMean statement remains open. This checkpoint contains research changes only. It supplies no passing 30-load witness, q = 11 checkpoint, MeanTable proof or contest result.

## Where the budget fails

[MeanBridgeBudget.bridge_infeasible](MeanBridgeBudget.lean) imports the pinned definitions. It proves that the four individual upper bounds and their total budget imply False. In particular, the ring differences have nonnegative lower bounds from the existing event inequalities. No negative correction can cancel the offending summand.

At q = 11 the whole budget is 73,377,005 / 10⁴². [The first term](https://github.com/patrickdugan/shrincs.golf/blob/1ac9424bdae43288fdb2a98ee8e241dbab2dc462/research/worker-a-lean/CodeWMeanBridge.lean#L13806-L13819) in ringCombNonBD10PrefExact is regularCascadePrice 11 0 = 6930 / 17179869184. It consumes about 5.49735 × 10²⁷ times the whole budget. The price bounds an event without retaining the coverage costs for the other blocks.

[MeanBridgeBudget.separate_floors](MeanBudgetFloor.lean) also proves two independent ring lower bounds. Both regularCascadePrice q 0 and ringCombCascadeExact q exceed 10¹⁵ times the budget at every requested load. For every requested q ≥ 11 the deep term exceeds 10¹⁴ times the budget. [Exact fractions for all 30 rows](audit/bridge_obstruction_30.json) were computed separately in Python. The Lean proofs use no Python data.

## Alternative bound

[MeanMarginal.lean](MeanMarginal.lean) retains the direct and ring bothDirect baseline and removes each additional cut in coordinate order, telescoping the product. Each increment factors into a single block difference times the other nine block payoffs on the same target and donors. Only positions 0 through 46 can contribute. This accounts for prefix, ring and deep cuts without adding standalone event probabilities.

[MeanGainIE.lean](MeanGainIE.lean) proves the exact local difference by retaining the 16 inclusion–exclusion subsets containing the specified coordinate. [MeanSupport.lean](MeanSupport.lean) removes inactive donors. [MeanGainNum.lean](MeanGainNum.lean) gives the integer numerator before division and proves its nonnegativity. A three-donor instance has denominator 1190⁴ = 2,005,339,210,000. Subtracting rounded upper estimates would have no such guarantee.

[MeanPivotal.lean](MeanPivotal.lean) proves that the difference counts words failing exactly the marked coordinate. Its theorem gain_le_three permits any triple of donors. For the distinguished coordinate the retained donors must miss. For any other coordinate touched by an omitted donor we may count automatic success. This inequality holds pointwise and preserves the other nine factors. Each triple provides an upper bound, so minimizing over a subset of triples is safe.

The remaining numerical obligation in MeanMarginal.Witness is to bound seamDirectExact, ringCombBothDirectExact and each of the 47 target-averaged increments, with the total below the cap. Even exact local numerators do not determine the joint distribution over paths. A sound evaluation still needs the probability of the extra cut together with those other nine payoffs. The pinned state compression and the earlier floating-point combiner diagnostics have no such proof. The conditional theorems rowMean_of_marginals and meanTable_of_marginals make this gap explicit.

## Replay results

* [Lean run](audit/replay.log) used Lean 4.33.1 with one thread, prebuilt pinned Bridge prerequisites and a fresh build of CodeWMeanExactCov and the eight research modules. Peak RSS was 3,951,444 KiB, or 3.768 GiB. The cgroup reported zero swap at the start and end of each command. This measurement excludes building the pre-existing heavy imports. No numerical shards were built.
* [Axiom audit](audit/Audit.log) checked all 65 public declarations in those eight modules. Only propext, Classical.choice and Quot.sound occurred. The private price lemma is used by the audited obstruction proof.
* [Three-donor checks](audit/check_marginal.log) matched signed and direct positive calculations on 562 marked orbits. The [lookup rows](audit/gain_e3.json) contain the marked three-bit pattern, seven counts of other uncut patterns 1 through 7, then the numerator. An uncovered other coordinate without donors forces zero. [Four-donor checks](audit/check_projection.log) verified all 248,064 projections in the test. The [lookup helper](checks/marginal_lut.py) tried at most 16 triples per case and matched exhaustive minima in [441 additional examples](audit/marginal_lut.log). Numerical tables and the search heuristic were tested outside Lean.
* [Submission layout](audit/submission.log) passed at the unmodified Worker A pin with 1,000 files and 23,039,279 bytes. The submission directory was compared with a clean archive. Its existing metadata says 2,756 bytes. No change to the 2,748-byte target was made. Yukon and comparator have not been run for this checkpoint.

## Reproduce

The research files build against the pinned ShrincsGolfCandidate.Match.Tapered.CodeWMeanBridge and its dependencies. Set LEAN_PATH to include these compiled modules. From the repository root, use Lean 4.33.1, Python 3 and NumPy. The replay directory must be new.

```bash
python3 research/worker-a-lean/replay.py "$PWD" /tmp/worker-a-replay
```

The replay writes all generated output to that directory. For the exact price table alone, run `python3 -B research/worker-a-lean/checks/bridge_obstruction.py` from a scratch directory using the script's absolute path.
