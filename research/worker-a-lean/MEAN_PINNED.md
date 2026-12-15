# Direct coverage mean

Run `python3 -B checks/mean_pinned.py --write`, followed by
`python3 -B checks/mean_pinned_check.py --write`. The [thirty upper ratios](audit/mean_pinned.json)
are for the product of ten direct word ranks divided by 1190^10.
The largest ratio is below 0.747. The row at eleven is below 0.706.
These are bounds for the underlying direct path experiment. The Lean
row separately prices seamDirectExact, ringCombBothDirectExact and
splitPrice. An upper estimate on the underlying direct coverage need
not bound the renewal majorant or the other terms in that row.

## Arithmetic

At each inclusion-exclusion corner the one-label CDF is a linear
polynomial in the outgoing on count. The constant and linear terms
come from the same joint 1190-word CDF as the water histograms. Form
the integer products first and apply signed corner weights before
division. Integrating the rank itself avoids bin loss. Distinguishing
the slot of one activation gives a separate polynomial per slot.
The five numerators sum to the unpinned numerator, with the analogous
identity for the four-step terminal block. The native kernel checks
both identities through 80 labels.

The scalar recursion has the same positive expansion and retained
ages as WATER_PHASE.md. It omits no block or high-count term. It
does drop blank exclusions and uses maxima on other selected labels
after pinning the youngest. Thus the computed number is an upper
endpoint. The C++ recursion uses outward dyadic arithmetic throughout,
with integer input brackets. One independent Fraction implementation
enumerates subsets by all three cohort counts for loads 4, 8 and 11.
The [check](audit/mean_pinned_check.log) compares the exact rational
expansion to the native upper endpoint. Their relative difference
is below 0.000001 on each checked load.

The [unrounded rational expansions](audit/mean_pinned_exact.json)
include each exact check value, the corresponding cap ratio and
the relative error from outward rounding in the native recurrence.
