# The coupled stopping time

[Stopped.lean](Stopped.lean) works with the existing Joint model. For
every fixed script, signer, site plan and replacement, it proves
`stop_coupled` by induction over `Replay.others`. The two lists agree
through the first charged visit, including that visit. Consequently
`planted_hit_iff` gives equality of the events in both directions.
The replacement may depend on the pair of sampled functions.

The new budget result is `stopped_global`. Its left side is the
probability of any hit in the planted transcript **plus** the expected
credit for distinct salt probes and root pairs recorded on the stopped
planted transcript. The sum is at most `rate * rem`. To prove it,
`joint_room` first bounds the sum of the independent remaining credit and
the planted reserved credit pointwise. Both reserved sets embed into
the independent full transcript. Apply the earlier probability bound
only after that comparison. This avoids using a fresh, unconditioned
probability at every surviving visit.

## Scope

The ledger equality concerns stopped queries. It gives no inequality
between the expected lengths of the two full runs. It does not identify
the independent source table and the fixed signer with the actual
oracle-dependent signer or its decoding and binding events.
`Replay.BelowRoot` still needs that identification, the upper-layer
binding including failed attempts, and the missing-cut cases including
the depth-zero merge. The old certificate inputs are unchanged.

## Replay

After the modules listed in [REPORT.md](REPORT.md), use Lean 4.33.1
with the same import path and `LEAN_NUM_THREADS=1`.

```sh
lean -j1 -M4060 -DautoImplicit=false -o Stopped.olean Stopped.lean
lean -j1 -M4060 -DautoImplicit=false StoppedAudit.lean
```

Peak RSS was 3,896,948 KiB for the proof and 3,850,280 KiB for its
[audit](StoppedAudit.log), with zero observed swap. The constructor-name
style linter hit its recursion limit on `roots_mono` and is disabled
locally on that lemma. Kernel checking and the axiom audit include it.
