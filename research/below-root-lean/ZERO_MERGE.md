# Zero-depth merge at index zero

[ZeroMerge.missing_or_saturated](ZeroMerge.lean) is an unconditional
alternative for `MissingCut` on an actual replay trace. There is either a
field with its actual consuming query, a hidden source, downstream
disclosures and the full `savedFee = fieldFee` marginal price, or a
position with at least 50 **distinct** routes, all using the opposite
root bit. It is permissible to choose a different missing field from
the first one found. This removes the unpaid merge exception when the
load is at most 49.

## Geometry

Suppose the only unavailable field is at index zero with depth zero.
The remaining fields imply that the selected child at layer 1 is known.
No donor follows the target root, since either branch from it would
make the missing sibling available at depth zero. Thus the known child
is virtual. In the binary prefix both children of every such node are
virtual too. This forces 512 consecutive known indices at layer 10.

[ZeroGeometry](ZeroGeometry.lean) considers both choices for each of
the next two steps. The resulting 2,048 possible indices at layer 12
are distinct. In actual ring coordinates the added offsets are
0, 551, 1102 and 1653 modulo 2203. Each possibility is accounted for
by a layer-10 sibling cut with two possible continuations, a layer-11
cut with one, or a known layer-12 node. For the latter, following
zero bits preserves the index until a cut or a terminal donor is
encountered. That gives 37 possible cuts at layers 12 through 48 and
one terminal per donor. Hence each distinct donor route can account
for at most 41 of the 2,048 indices. The inequality 2,048 ≤ 41q forces
q ≥ 50. [ZeroSelect](ZeroSelect.lean) applies the count to the filtered
digest list and rules out any donor with the target root bit.

## Uniform local price

[ZeroLoad](ZeroLoad.lean) bounds the cardinality of local donor lists
admitting any such exceptional target by zero below load 50, and by
twice (routes/2)^q at higher loads. Each fixed root bit can be deleted
injectively by dividing each rank by two. Both possible bit values
are counted.

[ZeroPrice.price_total](ZeroPrice.lean) applies this bound with the
two `massTable` vectors and the 1001/1000 factor. For loads 0 through
80 the weighted local probability is at most 90 / 10^35 for the main
table and 146 / 10^35 for the weak table. The numeric sum is checked
by the kernel. These bounds are per position for uniform local donors.
They do not include larger loads, selection across positions or the
adaptive game.

The remaining work includes transferring these prices to the global
game, coupling the oracle-dependent signer and test plan, and paying
the higher-layer binding cases. `Replay.BelowRoot` remains open.

## Replay

Use the Lean 4.33.1 environment of [REPORT.md](REPORT.md), after
building CodeWLowerSplit.

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for m in ZeroGeometry ZeroSelect ZeroMerge ZeroLoad ZeroPrice; do
  lean -j1 -M4050 -DautoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
lean -j1 -M4050 -DautoImplicit=false ZeroAudit.lean
```

All 35 declarations in the [audit](ZeroAudit.log) use only the permitted
axioms. Peak RSS on the successful builds was 3,916,240 KiB with zero
observed swap. An earlier combined module reached the local RSS guard
and was split before replay.
