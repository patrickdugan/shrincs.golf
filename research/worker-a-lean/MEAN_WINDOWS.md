# Load eleven with exact known-index sets

The three Ring modules are identical to the ones on the below-root
branch at 428686e4. They can share one module search path.

For each fixed list of eleven donors the number K(i) of known indices
satisfies

    2048 K(i) ≤ 2048 · 6 · 11 + K(i) (K(i+11) + 31 · 11).

Each fixed six-bit suffix prefix loses at most eleven starting sites
per step. A cut on any of the last five steps gives at most 16, 8, 4,
2 or 1 possible endpoints per donor. From one start the 2048 suffixes
have distinct endpoints. This uses no distributional assumptions on
the donor list or independence between index tests.

The bounds at levels 49, 38, 27 and 16 fall from 11, 132, 253, 374
to 11, 79, 83, 83. The new screen probability is at most
11 · 79 · 83² / 2048⁴, about 3.403e-7.

Window.paid_bound applies this estimate to the actual deepQuota
average. It pays all histories with rankProduct at most 1 / 10^10
and both existing distant-meeting events, leaving 141 / 10^39 for
the residual. The old thresholds were 1 / 200,000,000,000 and
31 / 10^39. These are alternative decompositions and their costs
must not be added.

Still required for this deep allocation is

```lean
avgPaths1 (fun y => Window.quotaRemainder origin y) ≤ 141 / 10^39
```

The second word_history.py example still exceeds the new product
threshold. The local and direct terms and the full row remain open.

After MeanRemoval, with the same Lean 4.33.1 dependency path, replay
with LEAN_NUM_THREADS=1 and the current directory in LEAN_PATH.

```sh
for f in RingSpread RingCount RingWindows MeanWindowSize MeanWindowScreen MeanWindowRank MeanWindowJoint MeanWindowGain MeanWindowDelta MeanWindowNum MeanWindowBound MeanWindowAudit
do
  lean -j1 -M4050 -DautoImplicit=false -o "$f.olean" "$f.lean" || exit 1
done
```

The 53 checks in audit/MeanWindow.log include the shared declarations.
The standalone numerical check used 490,924 KiB RSS. Peak successful
module RSS was 3,943,800 KiB with zero swap. A combined development
module reached the local guard before splitting.

## Additional necessary conditions for the residual

For a product above 1/10^10 the following tests hold simultaneously.

* At least seven blocks fail the unmasked, single common reader test.
* At least fifteen coordinates are masked or have two or more readers.
* Counting each unmasked two-reader site once and each mask or site
  with at least three readers three times gives a total of at least 42.

MeanOverlapDP bounds the rounded five-coordinate convolution in all
32 ordinary-site patterns. MeanDoubleDP keeps the two-reader row in
all 243 patterns. With s equal to three times the number of ordinary
sites plus twice the number of unmasked double readings in one block,
the bound is (157/50) (91/125)^s. Across ten blocks a score sum of 109
would give a product below 1/10^10. An unmasked empty site makes the
whole price zero. Both estimates allow the reader identity to change.

## Seven collision classes

MeanOverlapCount verifies the numerical sum for the following subset
of the residual. Use the indicated bound on a positive endpoint
difference. Either the full value or its rank product suffices to
certify that bound.

| Distant meetings | Maximum difference |
| --- | ---: |
| 3 donors | 1/10^8 |
| 4 donors | 1/10^5 |
| 5 donors | 1/100 |
| Two groups totaling 4 | 1/10^9 |
| Two groups totaling 5 | 1/10^7 |
| Two groups totaling 6 | 1/10^4 |
| Two groups totaling 7 | 1/10 |

Each group in the last four rows has size 2 through 5. The two dates
are separated by at least 11 steps. They may use the same donors.
For each fixed starting layer l, use only dates i with i+11 ≤ l or
l+20 ≤ i. The 30 starts give 400 individual dates and 450 ordered
earlier/later pairs. For each starting residue and date, sum
`cert_meet_bound` over 2203 meeting sites and choose(11,k) teams.
For two dates, sum `cert_both` over 2203² sites and both team choices.
Use `deep_mass_single` per family. With donors fixed, a positive value
passes the four-index test, so its target average costs at most the
indicated limit times `windowCost`. This order keeps the donor
events separate from the target average.

The resulting seven terms total about 139.03 / 10^39. Lean checks the
date counts and the final arithmetic. The event decomposition and
application of the meeting bounds to quotaRemainder still need to be
formalized. Other histories still need a bound. The second example in
[the diagnostic](checks/word_history.py) has two meetings of three
at 10 and 21 with its full payoff below 1/10^4.

## Rechecking the overlap results

Use the pinned Lean environment with Mathlib and SkelParams built.
The [45 declaration checks](audit/MeanOverlap.log) are separate from
the specialization to the current rate tables.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for m in MeanOverlapDP MeanOverlap MeanOverlapRate MeanDoubleDP MeanDoubleRate MeanOverlapCount
do
  lean -j1 -M2920 -DautoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
lean -j1 -M2920 -DautoImplicit=false MeanOverlapAudit.lean
python3 -B checks/mean_overlap.py > /tmp/OverlapSpec.lean
lean -j1 -M2920 -DautoImplicit=false /tmp/OverlapSpec.lean
python3 -B checks/word_history.py
```

The default specialization copies the relevant definitions directly
from CodeWMean, CodeWMeanExactCov and MeanRankRate. It proves the
integer price identity by reflexivity and checks the three thresholds
on rankRate for arbitrary masks and donor sets. The optional
`--linked` version imports the full MeanRankRate chain and has yet to
be tested.
