# Exact single-word block payoffs

In `MeanOneWord`, `pay_oneWord` proves that one unmasked block with
the same unique donor at all five coordinates pays exactly 1/1190.
Every word has total depth 12, so one word lying coordinatewise below
another must equal it. Different blocks may use different donors.

In `MeanWordPay`, `deep_many_numeric` gives the unconditional estimate

```
avgPaths1 (fun y => deepWordPart p y 11) < 36 / 10^39.
```

This includes the [four-index estimate](MEAN_SHAPE_COUNTS.md) and
four depth-word factors. It consumes less than one twelfth of the
illustrative deep allocation. The exact decomposition in
`MeanWordSplit.deep_parts` (namespace `MeanJoint`) keeps a separate
`deepFewPart` for fewer than four such blocks. That term remains open.
`solo_change_zero` also shows that the changing block itself cannot
be a single unmasked donor block when the local gain is positive.

## Why the residual term is needed

[An exact-arithmetic diagnostic](checks/word_history.py) constructs a
history of eleven paying donors at levels 39 through 48. The sibling
at layer nine is known by reconstruction and missing from the direct
set. Its target has one fully unmasked single-donor block. Direct
32-subset inclusion-exclusion with integer word counts gives a positive
endpoint difference of approximately 1.00555e-7 on this history.
The diagnostic demonstrates why a pointwise requirement of four blocks
would be too strong. A single history does not give a lower bound of
that magnitude on the average. The witness is a Python calculation
and is separate from the Lean proofs.

## Replay

After building the four-index modules, use the same Lean 4.33.1
dependency path from this directory.

```bash
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for name in MeanOneWord MeanWordPay MeanWordSplit MeanWordAudit
do
  lean -j1 -M4300 -DautoImplicit=false -o "$name.olean" "$name.lean" || exit 1
done
python3 -B checks/word_history.py
```

See the [audit of 24 declarations](audit/MeanWord.log) and
[diagnostic log](audit/word_history.log).

## Partial and multi-donor blocks

`MeanRankRate` evaluates every ordered pair of candidate donors in
each block. It keeps the unmasked coordinates paid by a nonempty
subset of that pair. All remaining coordinates get free coverage.
The one- and two-donor rank-count formulas give exact payoffs for
these relaxations. The final bound takes the minimum of all pair
rates, the extended five-coordinate negative-association bound and one.

`MeanPartialBlock` proves that even four coordinates paid by the same
unique donor suffice to bound a block by 44,319 / 1,416,100. The fifth
coordinate may be masked or shared. Each such block earns one unit
in `credit` and a fully single-word block earns two. Eight units
force the ten-block product below 1 / 200,000,000,000, even if there
are no fully single-word blocks. The test on the actual rank bounds
also covers other mixed cases.

`MeanPartialRank.deep_partial_numeric` bounds the **entire** contribution
of histories with product at or below that threshold. With the four
target-index checks, it consumes less than `deepRoom - 99 / 10^39`.
This includes the earlier four-block class, so the two estimates must
not be added. It remains to prove

```lean
avgPaths1 (fun y => deepResidual origin y 11) ≤ 99 / 10^39
```

Every history in this residual with nonzero gain has fewer than
eight units and fewer than four fully single-word blocks. The
diagnostic above has endpoint difference above 1e-7, so even its
true product exceeds the threshold. Its probability under the joint
donor conditioning matters.

Replay `MeanRankRate`, `MeanPartialBlock`, `MeanPartialRank` and
`MeanPartialAudit` after the previous modules. The
[audit](audit/MeanPartial.log) covers all 29 new declarations.

## Six donors sharing a distant index

For the actual `deepQuota` expectation, a further independent estimate
is available. At load eleven each donor pays one label in the ten-layer
certificate. At a level i from 10 to 49 at least eleven layers from
that entire window, requiring one specified donor to visit a second
specified index costs at most (1/2048)² for the two requirements
together. This follows by conditioning the later index on the earlier
prefix. The product formula in `MeanDistantMass` uses independence of
the eleven donor paths before imposing either requirement.

`MeanMeet` and `MeanCrowd` sum over the assignments and certificates,
the 462 possible six-donor subsets, 2,203 indices and at most 40
levels. Relative to the deep mass envelope the additional factor is
at most `40 * 2203 * 462 / 2048^6`. This covers the high-multiplicity
example above. The crowd event is independent of the target, so the
four-index estimate still applies after imposing it.

`MeanCrowdGain` combines that estimate with the rank-product bound on
the actual donor event. Its theorem `quota_remainder_numeric` leaves
the following sufficient inequality for this deep term

```lean
avgPaths1 (fun y => quotaRemainder origin y) ≤ 60 / 10^39
```

This uses `quotaBound`, which bounds the original `rowPrice` and
keeps the true event mass. It does not assume a lower bound on the
normalizing probability in the other, conditional `profileBound`.
The remaining histories fail the rank threshold and avoid all the
specified six-way coincidences. Their weight, the local terms and the
direct terms are still open.

Replay `MeanDistantMass`, `MeanMeet`, `MeanCrowd`, `MeanCrowdGain` and
`MeanFarAudit`. The [audit](audit/MeanFar.log) covers 30 declarations.

## Two donor meetings at separate levels

The second union bound uses two levels at least eleven layers apart,
each distant from the entire paid window. It covers a three-donor and
a five-donor coincidence in either order, or two four-donor coincidences.
The donor subsets may overlap. A donor present in both groups has
three specified positions including its certificate payment.
`triple_payment` bounds all three by 2048^−3 through two successive
prefix conditionings. There are at most 100 eligible level pairs
per family and at most 261,360 ordered pairs of such donor subsets.

`two_crowds_bound` leaves a sufficient budget of 31 / 10^39 for the
average of `afterRemoving origin y (doubleCrowd origin)`. It combines
the previous rank threshold with both probability bounds, without
assuming that the three classes are disjoint.

The second case in [the diagnostic](checks/word_history.py) has maximum
multiplicity three at each distant level. Its exact endpoint
difference is approximately 6.01008e-10. It passes neither of the
two crowd tests and exceeds the rank-product threshold even using
the actual payoff. The retained set is nonempty. Its joint weight must
still be bounded.

Replay `MeanTripleIndex`, `MeanTwoMeets`, `MeanDoubleCrowd`,
`MeanRemoval` and `MeanDoubleAudit`. The [audit](audit/MeanDouble.log)
covers 27 new declarations.
