# q=5: delayed support flag for a joint transfer

[Python prototype](https://github.com/patrickdugan/shrincs.golf/blob/81ebe6639140b383dded31d2aae1469c9d9907c6/research/worker-a-lean/checks/track2_q5_stream.py).
The native Water bound is unchanged. This checks a streaming position counter
and performs complete joint averaging only on a finite toy ring.

## State and flag

Carry a count v(z) of geometric bit prefixes ending at each ring residue z.
To advance, send v(z) to each child that is known and whose sibling is
available on the current donor history. Counts add when prefixes coalesce.
At the final layer only occupied residues contribute. This counts the same
position relaxation as the full backward/forward replay.

For the event G>625, keep each entry at most 626 and also saturate the terminal
sum at 626. This preserves the flag exactly: for nonnegative integer counts,
capping each summand before a sum has the same capped result as capping the
sum. The prefix advances need one child layer plus the lookahead for its
known-set recursion. With a four-layer height certificate the queue contains
at most six consecutive rows of labelled donor positions. The prototype
agreed with the full native-size geometry on every tested fixture. Use the
height result only where it covers that exact known-set definition and the
terminal boundary. An unresolved future can instead be initialized with all
allowed residues to get a safe upper flag. The result is very loose in this
fallback, even after intersecting it with the old 15,625 total cap.

## Coupling to the clipped moment

The exact joint state at a layer contains the saturated support vector,
the delayed donor queue, and the scored target's position, unfinished
block constraints and completed bin. Any donor depth-word information
already drawn for a block must remain attached to its original label until
the block closes. States can be merged by equality of these data, with a
simultaneous relabelling symmetry if checked. The target can be averaged
as a separate coordinate and the donor fields are shared, not resampled.
At the terminal apply the support flag and then integrate the clipped
diagonal on just the flagged states. If an approximation coarsens the
support state, charge unclassified histories as exceptional until a valid
upper bound excludes them.

This is a specification for adapting the transfer, not a claim that adding
one output column to the existing aggregate histogram suffices. That
histogram has already collapsed spatial donor positions and cannot reconstruct
the flag. A native run still needs a tractable state quotient or certified
pruning, then a bound on exceptional diagonal below the existing q=5
threshold (6.31148044158e-5 at G>625).

## Replay

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B research/worker-a-lean/checks/track2_q5_stream.py
```

```text
toy joint histories 4096 distinct support bins 6 joint 1131/128 product of marginals 979/128
native-size geometry fixtures 289 max rows buffered 6 largest relaxed support 625 largest no-height upper (9 fixtures) 159711176075
```

The toy enumerates 4,096 labelled path/word draws and checks the short-window
lower/upper bracket and every support threshold from 0 to 16. Its joint
moment is 1,131/128; the product of the marginals is 979/128, about 15.5%
smaller in the sense that the joint is 15.5% higher. No native donor-history
integral, C++ rebuild, Lean compilation or submission change.
