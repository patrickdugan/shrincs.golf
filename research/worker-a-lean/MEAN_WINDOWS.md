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
