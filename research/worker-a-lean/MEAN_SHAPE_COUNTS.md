# Certified terminal counts and the eleven-donor deep probability

This extends [the size reduction](MEAN_QUOTAS.md). Three terminal counts
used by the arithmetic diagnostic now have independent Lean upper bounds.

| Family | Number of donors | Upper bound on distinct accepted certificates |
|---|---:|---:|
| Deep | 11 | 9,136 |
| Late | 10 | 3,344 |
| Late | 11 | 12,408 |

`MeanShapeBound.size_card_le` holds for every family and every donor
count. The numerical specializations are `deep_card_eleven`,
`late_card_ten`, and `late_card_eleven` in the `MeanJoint` namespace.

For eleven donors, `deep_mass_eleven` and `deep_hit_eleven` bound the sum
of deep mass coefficients and the sum of probabilities of successful
scans, respectively, by

```
66,090 * 9,136 * 11! / 2048^11
= 2,942,101,267,875 / 324,518,553,658,426,726,783,156,020,576,256.
```

`deep_profile_avg_eleven` proves the unconditional bound on the weighted
average deep profile of less than 9.06605e-21. This step uses only the
unit upper bound on the conditional endpoint difference. The bound
remains too large for the example deep budget in `MeanQuotaRooms`,
which needs a further factor of 2e16. The direct and local numerical
inequalities also remain open. No row or table is claimed.

## Counting proof

* `MeanShapeCounts` computes row transition sums without storing labels.
  The state keeps active vertices, remaining depth and remaining labels.
  The first and last inactive padding are discarded.
* `MeanPad` proves that padding does not change the counts.
  `MeanShapeBridge` proves that the transition sums agree with the real
  row generator. An active row of width w with a label in the last of k
  remaining layers must spend at least w + k labels.
* `MeanShapeBound` bounds the filtered finset cardinality by the
  corresponding list sum, then by the transition recursion.
* `MeanShape1` through `MeanShape9` store checked partial memo tables.
  Every cache miss uses the original recursion. Every stored answer is
  checked by kernel reduction against the preceding level, so the
  correctness theorem needs no assumption that all states were tabulated.

## Replay

After building [the quota modules](MEAN_QUOTAS.md), run in this directory
using Lean 4.33.1 and the previous dependency search path.

```bash
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for name in MeanShapeCounts MeanShape{1..9} MeanPad MeanShapeBridge MeanShapeBound MeanDeepScale MeanDeepMass MeanShapeAudit
do
  lean -j1 -M4300 -DautoImplicit=false -o "$name.olean" "$name.lean" || exit 1
done
```

[The audit](audit/MeanShape.log) covers all 82 new declarations.
The numerical modules peaked at 683,572 KiB on the recorded runs.

## Sharper weighted bound from the final leaf

`MeanJoint.miss_final_zero` in `MeanLastGain` proves the full
ten-block value vanishes unless at least one donor matches the target
leaf index at level 49. The last coordinate cannot be masked. Its empty
donor set forces a zero five-dimensional CDF payoff. For any fixed donor
history and any endpoint difference starting at or before level 49,
`gain_avg_final` bounds its average over targets by q times the marginal
probability of a specified leaf.

`MeanLastAverage` moves this bound through the conditional quota average
without any independence assumption between donors. The conditioning
event depends only on the donor history. In particular, the unconditional
theorem `deep_gain_numeric` gives

```
avgPaths1 (fun y => deepProfile p y 11) < 49 / 10^24
```

This improves the previous unit-gain estimate by a factor above 185.
The example deep allocation is about 4.53e-37 and still needs a
substantially stronger estimate. The local families depend on the target
sibling, so the same conditioning argument cannot directly apply there.

Continue the previous replay with `MeanLastGain`, `MeanLastAverage`,
and `MeanLastAudit` in that order. The [audit](audit/MeanLast.log)
covers the eight additional declarations.

## Four target indices

The unconditional theorem `MeanJoint.deep_gain_four_numeric` strengthens
the bound on the same average to **less than 71 / 10^27**. The following
steps are proved in Lean.

1. A nonzero payoff forces the target index at every relevant level to
   be known. If a known index at level i is absent from direct donor
   paths, follow the left child through the extra-node recursion until
   a donor supplies its external parent. It must occur by level 48.
   Hence a list of at most q(50 − i) positions covers all possibilities.
2. For fixed donors, test levels 16, 27, 38 and 49 in order. Earlier
   tests depend only on the prefix preceding the next eleven-bit
   interval. `avgPaths1_before_index_le` bounds the chance of each
   specific next index by 1/2048 conditionally on the earlier prefix.
   No independence assumption about the donor paths or the tests is
   required.
3. For eleven donors the product is
   `(374 * 253 * 132 * 11) / 2048^4`, approximately 7.810e-6.
   Apply the product inside the conditional expectation for every
   fixed donor event, then multiply by the certified deep mass ceiling.

This still exceeds the illustrative deep allocation by about eleven
orders of magnitude. There is also a formal obstruction to reducing
this particular upper bound far enough merely by testing more indices.
For **any** set of levels, choosing a target path identical to the first
donor passes all tests. Thus `screen_floor` and
`screen_exceeds_deep_allocation` show that even the exact test
probability is at least 2^−50, strictly above the allocated conditional
factor of 5e-17. This is a floor on the test probability only. The
weighted gain can vanish on such histories or be suppressed by the
word-depth payoff. Closing the inequality needs a bound using that
additional structure or a different allocation.

Replay `MeanKnownIndices`, `MeanScreens`, `MeanFourGain` and
`MeanFourAudit` after the previous modules. The [audit](audit/MeanFour.log)
covers 23 additional declarations.
