# Counting the merge exception over the whole detached tape

ZeroGlobal.missing_or_heavy (in the ZeroMerge namespace) strengthens
missing_or_saturated on the actual trace. The exceptional alternative
requires at least 69 visits with the same pair of position and root bit.
The ordinary alternative records the consuming query and its funding.

ZeroGlobal.any_sublist_cost bounds the probability of **any sublist**
with that many matches in the detached liveDraw tape of length
1,101,660,160,000. For at least 105,832,283,641 usable positions the
bound is 35 / 10^39, including all positions and both bits, without
truncation at 80 or any independence assumption on sublist selection.
This supersedes the 50-route per-position estimate for this application.

## Proof

Write K(i) for the number of known indices, q for the number of distinct
donor routes. Fix d+j = 11 in the ring. Each of the first d prescribed
steps loses at most q starting indices, since translation by a fixed
offset is injective. In the last j steps allow every continuation of
each sibling cut. This adds at most (2^j−1)q endpoints. For a fixed
start the 2048 suffixes have distinct endpoints modulo 2203. Summing
first over suffixes and then over starts proves

    2048 K(i) ≤ 2048 d q + K(i) (K(i+11) + (2^j−1) q).

At q ≤ 68 the terminal and four backward steps give K(45) ≤ 340.
Using j = 2, 1, 1 gives successive bounds of 833, 1214 and 1818 at
layers 34, 23 and 12. The exceptional binary subtree requires at least
2048−3q ≥ 1844 at layer 12. This proves the 69-route minimum.

For each position and bit, the single-draw probability is at most
1/(2 times the usable-position count). The binomial union bound
over sets of 69 slots gives 16 / 10^50. Taking a union over 214,278,602,752
position-bit pairs proves the stated aggregate bound.

## Replay

After building the previous ZeroLoad and its dependencies, use Lean
4.33.1 with LEAN_NUM_THREADS=1 and this directory on LEAN_PATH.

```sh
for f in RingSpread RingCount RingWindows ZeroWindow ZeroTrials ZeroHit ZeroSingle ZeroUnion ZeroMath ZeroChoice ZeroGlobal WindowAudit
do
  lean -j1 -M4050 -DautoImplicit=false -o "$f.olean" "$f.lean" || exit 1
done
```

WindowAudit.log records all 42 checks. The largest successful module
used 3,894,324 KiB. Swap stayed at zero. Earlier combined builds hit
the local guard and were split before the successful runs.

The actual transcript still needs a distributional transfer to the
detached tape. The upper-layer binding and adaptive stopped-view
argument also remain open. This does not prove Replay.BelowRoot.
