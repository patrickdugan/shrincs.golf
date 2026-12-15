# Water bounds at the Worker A pin

This is a partial Gate 2 proof on d9d47ff3287e7aafbba99b8d39b94713cd7f7566.
The two inequalities in Conditional.lean remain open. The submission tree is unchanged.

## What the kernel verifies

* WaterSquare bounds the full shared-history score by 1543/1000 times the
  square of the covered mass. It handles the diagonal, same-prefix and
  different-prefix contributions separately.
* WaterSmall, WaterLone, WaterTwins, WaterFlat and WaterCharge bound the
  aggregate contributions of small covered mass and histories with one
  distinct path. This includes the exact sum 146734400^10 over the
  two-donor depth tapes at a fixed repeated path. WaterFlatNum checks the
  integer charges including the pinned load weights.
* WaterEnvelope and WaterRisk identify targets with a possible reader or
  a known sibling at every slot. An unmasked block with only one possible
  donor permits at most one rank, since all five-coordinate words sum to
  12. Path excess needs at least eight unrestricted blocks. A sum of
  per-target upper bounds on rank counts gives a separate pair test.
* WaterClear and WaterSeparation exclude histories whose donor positions
  avoid equality and offsets ±X and ±2X at every ring layer 10 through 48.
  Each new donor loses at most 195 × 2^39 paths for each previous donor
  by a union bound using MeanComb.pos_le_path. WaterClearCount counts
  ordered extensions. WaterClearNum and WaterCovered prove that at least
  44081/1000000 of the total weighted histories at loads 2 through 32
  are excluded from both sums. This is a measure of histories. The score
  of an individual history can vary.
* WaterAt and WaterPairAt exactly sum the ten shared word blocks for each
  retained path tuple. The off-diagonal terms use the same tape on both
  sides and vanish if either target is absent. WaterResidual transfers
  the resulting restricted sums to the original pathDP and sharedDP.

## Exact histogram transfer

WaterHistogram records a histogram of ordered five-slot chunks separately
for each of the ten blocks. Each slot remembers a visited vertex and its
sibling. Equal frequencies give a bijection of donors inside each block.
WaterAlign proves that the same bijection works for both targets in that
block. This preserves the joint CDF and thus both finite differences.
WaterInvariant proves invariance of the two risk tests and both scores.

WaterTransfer starts from the empty histogram. Adding a single path
increments one bin in each block. The multiplicity of a transition is
the number of single paths realizing that increment. The resulting
weights count ordered donor histories exactly. The total weight at n
donors is (2^50)^n. WaterMixed reconstructs one representative via
predecessors and proves pathMix_eq and pairMix_eq for the retained sums.
These are mathematical finite sums, with no claim that evaluating their
entire supports is feasible.

WaterCompression bounds the number of reachable states by the number
of multisets of n paths. At n = 11 the count is at most 2^550 / 39916799.
This is an upper bound on state count, with no runtime guarantee.
WaterPotential proves that a local upper bound on each one-donor
transition suffices to cover all 31 load weights simultaneously.

WaterSuffix proves that separation on layers 35 through 48 alone
forces blocks 7, 8 and 9 on every eligible target. WaterTailNum and
WaterTailBound show that at least 229426/1000000 of weighted histories
are excluded from the retained path sum. This includes the earlier
44081/1000000 fraction. The fractions cannot be added.
WaterPayoff also bounds how many one-donor extensions of a separated
history can have a positive immediate price. An extension with zero
immediate price can still have a positive continuation.

## Remaining proof obligations

In the Water namespace, path_difference and pair_difference bound the
original scaled numerators by their restricted counterparts plus at
most 1/200000000 of pathFund and 7/3000000 of pairFund, respectively.
The following two estimates would suffice via path_of_remaining and
pair_of_remaining.

```lean
200000000 * (weighted (restricted @pathRisk @pathAt) * pathD)
  ≤ 199999999 * pathFund
3000000 * (weighted (restricted @pairRisk @pairAt) * (pairD * 10^59))
  ≤ 2999993 * pairFund
```

Equivalently, replace the two restricted functions by pathMix and
pairMix. An alternative sufficient condition is to construct functions
v and w satisfying Majorizes v pathPrice and Majorizes w pairPrice.
For each reachable histogram s at step n, a majorant must pay the
current weighted price and the sum of its values on the one-donor
successors. Then path_of_majorant and pair_of_majorant need only the
two inequalities above with the weighted sums replaced by v 0 0 and
w 0 0. No numerical majorant meeting those budgets is certified here.

## Replay

Use Lean 4.33.1 with the parent replay.py output, the pinned
ShrincsGolfCandidate.Match.Tapered.CodeWMeanComb and the parent import
paths on LEAN_PATH. Supply a fresh output directory.

```sh
LEAN_NUM_THREADS=1 python3 -B research/worker-a-lean/replay_water.py "$PWD" /tmp/water-replay
```

The script checks warnings, peak RSS, cgroup swap readings and the
#print axioms results. See audit/WaterReplay.log and audit/WaterBounds.log.
Exploratory versions of WaterResidual and WaterHistogram exceeded the memory target. The
checked version passes explicit predicates to partition_paths and avoids
expanding the finite sums during kernel conversion.
