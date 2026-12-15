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

These sums still range over ordered donor path tuples. Their direct
enumeration is impractical. No bound on the omitted histories is
applied to the retained ones.

## Replay

Use Lean 4.33.1 with the parent replay.py output, the pinned
ShrincsGolfCandidate.Match.Tapered.CodeWMeanComb and the parent import
paths on LEAN_PATH. Supply a fresh output directory.

```sh
LEAN_NUM_THREADS=1 python3 -B research/worker-a-lean/replay_water.py "$PWD" /tmp/water-replay
```

The script checks warnings, peak RSS, cgroup swap readings and the
#print axioms results. See audit/WaterReplay.log and audit/WaterBounds.log.
Exploratory versions of WaterResidual exceeded the memory target. The
checked version passes explicit predicates to partition_paths and avoids
expanding the finite sums during kernel conversion.
