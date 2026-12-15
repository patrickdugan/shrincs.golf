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
