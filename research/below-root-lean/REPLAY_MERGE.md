# Isolated merge paid in the actual replay experiment

ZeroMerge.isolated_paid in ZeroPaid.lean proves

```lean
theorem isolated_paid (hd : Covers adv D) (hl : 381547 ≤ n) (hq : n ≤ 2^127) :
    total adv n D isolatedFee + ENNReal.ofReal (1 / (2 : ℝ)^160) ≤
      ENNReal.ofReal ((n : ℝ) / (60000 * 2^127))
```

The event requires a successful replay and the existence of **any**
digest for which the index-zero field is unavailable at depth zero
while all subsequent fields are available. There is no prior choice
of the digest. The price includes the additional pool term in
below_of_split and uses one third of its additive budget.

## From the tape to the original tables

* ZeroSynced follows both budgets by induction on the actual script,
  including the final point query. It retains Synced for the final log.
  Repeated signing requests need only preserve membership.
* ZeroDistinct counts **distinct** digests. Membership in a larger
  list preserves the event after deduplication. ZeroReplay proves
  missing_or_dense on the actual transcript, giving the consuming
  query with its funded marginal price whenever the exceptional
  detached event is absent.
* ZeroStreams uses the blind game invariant. On the capped run,
  every listed digest belongs to the concatenation of the base and
  early streams. The all-load bound from WINDOW.md therefore applies
  without an assumption that the log was sampled independently.
* ZeroDetached prices early overflow via the existing factorial moment
  bound. The resulting estimate for the detached game is transferred
  by adaptive_law to the actual salt and value tables for each fixed
  translated script.
* ZeroTotal averages the independent fibers and strategy draws, then
  applies the small-pool bound over the key distribution. ZeroBill
  shows that the isolated event implies the priced event. ZeroMargin
  absorbs both pool terms and early overflow at the smallest allowed
  query budget.

The result covers this particular merge exception. Upper binding and
the joint adaptive price of the remaining funded queries are open.
The theorem does not assert Replay.BelowRoot.

## Replay

Use the Lean 4.33.1 environment in WINDOW.md after ZeroGlobal. Set
LEAN_NUM_THREADS=1 and include this directory in LEAN_PATH.

```sh
for f in ZeroSynced ZeroDistinct ZeroReplay ZeroStreams ZeroDetached ZeroTotal ZeroBill ZeroMargin ZeroPaid ReplayAudit
do
  lean -j1 -M4050 -DautoImplicit=false -o "$f.olean" "$f.lean" || exit 1
done
```

The 22 axiom checks are in ReplayAudit.log. Successful runs reached
3,885,424 KiB RSS with zero swap. An earlier development run reached
the local memory guard before specializing the equality instance.

## Removing the paid fee before averaging

`ResidualSplit.lean` proves the budget calculation for any monotone
additive total under the signatures of `below_of_split` and
`ZeroMerge.isolated_paid`. Its residual is pointwise truncated
subtraction. On a history charged by both unit indicators it is zero.
The constant 30000 is exact since 1/30000 + 1/60000 = 1/20000.
The proof never subtracts expected values. It uses the same finite
table set for the two estimates.

The specialization is now checked in [CodeWLowerAdaptive.lean](CodeWLowerAdaptive.lean)
as Ring.below_of_residual. Ring.withoutIsolated performs the subtraction
pointwise on all nine arguments. The proof supplies the pointwise
operations to residual_split locally. It then uses total_mono, total_add
and isolated_paid. See the [linked checks](RedrawLinked.log) and
[verification scope](ADAPTIVE.md#verification-scope).

Ring.Adaptive.below_of_plans reduces the residual inequality to a
distribution of valid redraws for each seed. visitPlans now constructs a valid
distribution for each target assignment. below_of_excess reduces the
remaining budget to missed upper events and unseen successful pairs.
See the [current conditions](ADAPTIVE.md#concrete-plans-and-outstanding-excess).
