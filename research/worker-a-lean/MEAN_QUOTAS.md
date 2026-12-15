# Weighted bounds by number of paying donors

This extends [the load-eleven scan](MEAN_SATURATION.md) to arbitrary loads.
The numerical assumptions of `eleven_aggregate` and `table_of_profile` remain
open. The development has no submission changes.

## Result in Lean

1. `MeanBySize.total_eq_quotaPrice` groups certificates by size m. By
   exchangeability the chosen m donors can be the first m donors, with
   multiplier `q.choose m`. The m! possible assignments inside that set
   collapse to a single scan with the minimum size set to m. The gain
   still sees **all q donors**, including any duplicates in the remaining
   q − m. For valid families this is an equality for `total` and hence
   an upper bound for `splitTotal`. The minimum in `cutCost` can be
   strictly better.
2. `MeanQuota.rowPrice_le_quotaBound` telescopes the deep terms across
   every live layer for every load. Each deep family is now charged a
   single endpoint difference per size. For loads below eleven the
   deep size interval is empty.
3. `MeanQuotaMass.hasCert_mass` bounds the probability of a successful
   prefix scan times the binomial multiplier by
   `sizeMass a q m = N(a,m) * q.descFactorial m / 2048^m`.
   Here N counts accepted distinct certificates of size m.
   `onQuota_eq` factors the weighted expectation exactly as event
   probability times conditional mean, including zero-probability events.
4. `MeanQuotaBound.rowPrice_le_profileBound` combines the probability
   bound with these conditional means. The weighted profiles retain the
   original dependence between the specified slots and the block payoffs.
   `profile_le_of_bounds` accepts a different conditional bound at each
   size. `table_of_profile` is the conditional interface for all 30 loads.

## Arithmetic diagnostics

[The Python recurrence](checks/quota_profiles.py) enumerates integer
counts by active run width, remaining depth and label count through 80.
It uses the distances between consecutive chosen boundaries to split
the next row into independent runs. The counts agree with direct
bit-level enumeration for every shape through size eleven. The complete
[diagnostic output](audit/quota_profiles.json) includes exact fractions.
These counts have **not** been certified in Lean.

| Load | First live layer | Local mass envelope | Deep mass envelope |
|---:|---:|---:|---:|
| 4 | 7 | 3.182736e-6 | 0 |
| 8 | 6 | 1.787837e-5 | 0 |
| 11 | 6 | 3.961562e-5 | 9.066049e-21 |
| 16 | 5 | 1.029579e-4 | 4.001246e-17 |
| 32 | 3 | 6.502441e-4 | 1.222330e-12 |
| 80 | 0 | 8.839235e-3 | 1.103611e-7 |

These are coefficients before the conditional gains. They do not bound
the entire row tightly enough on their own. For example, at load eleven,
the local mass envelope times 5e-32 and the deep mass envelope times
5e-17 leave 70,942,921 / 10^42 for the direct terms. This is one possible
budget allocation. It makes no assumption that every size or family has the
same conditional gain.

`MeanQuotaRooms.room_check` kernel-checks only the arithmetic sum of that
allocation. `MeanQuotaJoint.eleven_aggregate` still needs three proofs
that the direct terms, averaged local profile and averaged deep profile
fit those respective budgets. The aggregate estimates may also be used
with a different allocation via `rowPrice_le_profileBound`.

## Replay

After building the dependencies listed in [MEAN_SATURATION.md](MEAN_SATURATION.md),
with Lean 4.33.1 and the same search path, run from this directory

```bash
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for name in MeanBySize MeanQuota MeanQuotaMass MeanQuotaBound MeanQuotaRooms MeanQuotaJoint MeanQuotaAudit
do
  lean -j1 -M4300 -DautoImplicit=false -o "$name.olean" "$name.lean" || exit 1
done
python3 -B checks/quota_profiles.py
```

[The audit log](audit/MeanQuota.log) contains 53 declaration checks and
the successful peak RSS measurements. The numerical shard imports
`Init.Data.Rat` and peaked at 492,920 KiB.
