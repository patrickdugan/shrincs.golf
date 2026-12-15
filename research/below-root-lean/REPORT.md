# Partial lower-layer reduction for Tapered Ring

Base commit `cdd599f474b8172a03273c382eb3035523e3bac2`. This research checkpoint leaves `Replay.BelowRoot` open. It does not provide `hb` for the conditional certificate.

## Proved

* `witness_read` locates the external query using an unavailable cut in a genuine opening, including the zero-depth case where the value goes directly into a merge or a bottom node.
* `Free`, `win_rejoin` and `binding_debit` charge an altered ring opening that rejoins the genuine path. The refresh excludes wires used by the honest signer or the genuine verifier. The charge leaves those wires available for the missing-cut analysis. `missing_consumed` proves strict slack of at least one query after the disjoint charges.
* `split_schedule`, `saving_price` and `split_paid` reserve a separate amount for input guesses on non-root wires, within the original per-query rate. The first terminal step reserves the probability of guessing a 128-bit half. The other non-root steps reserve the chain reduction bound. A layer-zero merge uses the full allowance for its output.
* `missing_fresh` exhibits the actual source query, its output function, the consuming block, and a marginal bound for a fresh uniform source answer and a fixed guess. It preserves the downstream disclosure condition. The only exception to the equality between the reserved amount and the marginal bound is the step at index zero with depth zero.
* `below_of_split` reduces the original goal to a single inequality for `outstanding` and `allowance`, retaining the original additive terms. The residual event is a higher-layer discrepancy or a missing cut on a trace with no charged ring rejoin.

## Still required

1. Prove higher-layer binding for `Upper`, including failed attempts and discrepancies in the counter or HT fields.
2. For missing cuts, couple the view up to the first relevant guess under a change to the hidden source. The fixed-guess marginal alone does not justify conditioning on an adaptive transcript or on the selected source. Control the index-zero, depth-zero merge separately.
3. Prove the resulting joint bound against `allowance` in the hypothesis of `below_of_split` for every adversary and query limit. A spare query in the counting lemma is insufficient by itself for a probability estimate.

## Reproduction

Use Lean 4.33.1 in a workspace whose Lean search path includes compiled Gate 4 modules through `ShrincsGolfCandidate.Match.Tapered.CodeWLower`. From this directory run

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -M4070 -DautoImplicit=false -o CodeWLowerSplit.olean CodeWLowerSplit.lean
lean -j1 -M4070 -DautoImplicit=false Audit.lean
```

Both checks succeeded without diagnostics. Peak RSS measured via Linux `ru_maxrss` was 3,916,572 KiB for the module and 3,855,264 KiB for its audit. The cgroup swap counter was zero before and after. The 43 declarations in `Audit.lean` depend only on subsets of `[propext, Classical.choice, Quot.sound]`. The output is in `Audit.log`.
