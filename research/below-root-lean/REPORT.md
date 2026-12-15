# Lower-layer bounds for the 2,748-byte Tapered Ring

The contest base for this research is Gate 4 commit `cdd599f474b8172a03273c382eb3035523e3bac2`. **`Replay.BelowRoot` remains open.** This directory contains no proof of `hb` or of contest eligibility.

## HT word and carry

* `SmallRank.lean` replays the packed-coefficient and prefix-sum lemmas from `MachineHT.lean` without importing the native images. The three kernel calculations cover the four layers because layers 1 and 3 have identical parameters.
* `WordMass.lean` proves injectivity of the actual `HT.unrank` on admissible ranks. For every `l < 4`, `one_word` bounds the chance that `HT.decodeWord l` on a uniform 256-bit answer gives specified digits and carry by `KH / 2^144`.
* `LayerPrice.lean` proves that a successful `HT.layerM` decodes digits with carry equal to the sibling modulo `CT l`. The sibling also determines the field quotient. The fresh-answer probability of obtaining a specified word and sibling is at most `rate`, even with arbitrary HT fields chosen after seeing the answer. Applying this result to a transcript still requires proving the target fixed before the answer.

## Ring accounting

* In `CodeWLowerSplit.lean`, `witness_read` locates the external query using an unavailable cut, including zero depth where the field goes directly into a merge or bottom node.
* `Free`, `win_rejoin` and `binding_debit` charge altered ring openings that rejoin the genuine path. The refresh excludes wires used by the genuine signer or verifier. `missing_consumed` proves at least one query remains after these disjoint charges.
* `split_paid` reserves part of the per-query rate for input guesses on non-root wires. A first terminal step reserves the probability of guessing a 128-bit half. Other non-root steps reserve the chain reduction bound. A layer-zero merge uses the full allowance for its output.
* `missing_fresh` identifies the actual source query, its output function, the consuming block and the marginal probability bound for a fresh answer and fixed guess. It preserves the downstream disclosure condition.
* `below_of_split` reduces `Replay.BelowRoot` to an inequality for `outstanding` and `allowance`. The residual event is a higher-layer discrepancy or a missing cut on a trace with no charged ring rejoin.

## Adaptive inspection of one hidden source

`CodeWLowerAdaptive.lean` treats a fixed target and one uniformly sampled source answer. The same answer is retained throughout the experiment. On each new input the process stops at a genuine input or at a matching reduction of an independent answer. The full answer at each nonmatch can determine which input to try next or whether to stop.

| Theorem | Maximum prior distinct exclusions | Bound on stopping probability |
|---|---:|---|
| `Inspection.terminal` | 2^118 | `rate` times expected visits |
| `Inspection.chain` | 2^113 | `rate + 1 / (40000 * 2^127)` times expected visits |

`conditional_gap` proves the unconditional input fee alone underestimates the cost of a second visit after a nonmatch. `no_uniform_step` shows a stronger obstruction. With `31 * 2^122` excluded low-half values and the next value outside the excluded set, the mass reaching that visit is `33/64`. Its genuine-input event has mass `1/2^128`, strictly larger than `(rate + 1/(20000 * 2^127)) * (33/64)`. Thus the induction hypothesis of `Inspection.adaptive` fails at the full requested range, even granting the full per-query residual. This is a statement about the proposed local induction. It does not establish failure of the original game inequality.

## Remaining work

1. Bind the rest of the HT computation, including attempts that failed, changed digits, changed counters, and the actual adaptive targets at path and chain sites.
2. Couple replay to the single-source calculation, accounting for shared answers, disclosures, and adaptive target selection. Handle the depth-zero merge at index zero separately.
3. Supply an aggregate argument across long histories that does not depend on a uniform next-visit inequality. Prove the joint budget in `below_of_split` through `q = 2^127`.

## Reproduce

Use Lean 4.33.1 in a workspace whose Lean search path includes compiled Gate 4 modules through `ShrincsGolfCandidate.Match.Tapered.CodeWLower`. From this directory run

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for m in CodeWLowerSplit SmallRank WordMass LayerPrice CodeWLowerAdaptive; do
  lean -j1 -M4070 -DautoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
lean -j1 -M4070 -DautoImplicit=false Audit.lean
```

All 107 named declarations passed the axiom audit. Their dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. See [Audit.log](Audit.log). The following are measured Linux maximum resident sizes for successful single-threaded checks. Observed swap use was zero.

| Module | Peak RSS in KiB |
|---|---:|
| `CodeWLowerSplit` | 3,916,572 |
| `SmallRank` | 2,786,412 |
| `WordMass` | 3,191,036 |
| `LayerPrice` | 3,889,304 |
| `CodeWLowerAdaptive` | 3,922,348 |
| `Audit` | 3,855,996 |
