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
