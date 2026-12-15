# Exact deep-family reduction at load eleven

This checkpoint proves an equality for `MeanJoint.rowPrice p 11`. The upper
bound `73377005 / 10^42`, `RowMean origin 10` and the 30-load table remain
open. The equality keeps the joint path distribution throughout.

* In `MeanSaturated`, a valid family with `q ≤ a.lo` can only succeed by
  using every donor. Each donor can pay just one label in the family.
  Strict label order makes the entire certificate unique. The upper and
  lower bounds for `cutCost` coincide, so `saturated` replaces the full
  sum over certificates and assignments with one event indicator times
  the original weighted gain.
* `MeanDeepDelta` separates the deep and local cases. At load eleven the
  live levels are 6 through 46. A deep family starting at level `a.l`
  occurs exactly at levels `6 ≤ i < a.l`. Its total gain telescopes to
  `value p x ps 6 - value p x ps a.l` for that same donor history.
* `MeanForced` implements a deterministic scan. For a supplied slot
  occupancy function, `pick_mem` proves every output is a tree and
  `pick_eq` proves recovery of a tree with exactly those occupied slots.
* `MeanJoint.hasCert` in `MeanDeterministic` tests the
  real donor paths. Full use of the donors makes every occupied slot a
  label in a successful certificate. Thus `hasCert_iff` identifies the
  Boolean test with `Family.hit` under the saturation hypothesis.
  `rowPrice_eleven` combines the reductions. `eleven_of_scan` is conditional
  on the remaining arithmetic bound.

There are still 50 bits for the target and 550 bits for the eleven donors.
The equality avoids enumerating certificate shapes for each deep family.
A direct enumeration of the outer average is still infeasible. The
remaining bound must also account for the local families, direct seam
and ring combiner. For loads above eleven a deep family may leave donors
unused, so the forced-label implication cannot simply be reused.

## Replay

With Lean 4.33.1 and the pinned `MeanSeparated` dependency closure on
`LEAN_PATH`, from this directory run

```bash
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for name in MeanSaturated MeanDeepDelta MeanForced MeanDeterministic MeanSaturationAudit
do
  lean -j1 -M4300 -DautoImplicit=false -o "$name.olean" "$name.lean" || exit 1
done
```

The 43 declaration checks and module peaks are in
[`audit/MeanSaturation.log`](audit/MeanSaturation.log).
