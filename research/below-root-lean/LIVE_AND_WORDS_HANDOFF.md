# Live PairRoom and ReferenceWords: next compile gate

- [LiveFibreExact at 2706d91](https://github.com/patrickdugan/shrincs.golf/blob/2706d91ba888318935a8fa57487f82a6dfaca95b/research/below-root-lean/LiveFibreExact.lean) gives a pinned-prefix cylinder and a native pair rate conditional on freshness of every charged producer coordinate. It does not identify all chargeable leaves or close their total bill.
- [ReferenceWordsExact at 94536c4](https://github.com/patrickdugan/shrincs.golf/blob/94536c42339b3fae9ce7366ea00c7ea5faeb37d0/research/below-root-lean/ReferenceWordsExact.lean) separates three obligations: layer consistency, erased word agreement, and clearance.

## ReferenceWords findings from the pinned definitions

[SkelCodec: block and wordBlock](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/submission/ShrincsGolfCandidate/Match/Tapered/SkelCodec.lean#L496-L521) packs the tag in the low byte and a valid layer in the next two bits. A tag-8 word address shared by two actual witnesses from [upper_words](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean#L2406-L2428) therefore cannot disagree on the layer. That theorem supplies an external word visit and a successful decode, not clearance. A generic tree address may instead carry tags 5–7; do not conflate these results.

[LayerPrice.leaf_carry](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/LayerPrice.lean#L27-L42) recovers the carry from an already equal **local** sibling. It provides no digit equality. In [layerM and pathM](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/submission/ShrincsGolfCandidate/Match/Tapered/SkelCodec.lean#L555-L588), that sibling is an input to the first parent call; equality higher in the tree alone does not invert that oracle transition. The top-level carry from `carry_of_ascent` concerns the top suffix, not the tag-8 decoded carry. And if an exact word-address match is justified by finding it in the realized reference attempt, [Clear](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean#L2616-L2622) excludes that address. These are precise limits on the proposed inference, not a verified counterexample on a complete supported Upper row. The next obligation is an independent erased-evaluator argument that recovers the same digits and local sibling at a clear address, or a fully supported row showing that this proposed choice rule fails.

Finite checks: 100 exact-integer packing cases passed (four layers, five inner addresses and five payload values including 512-bit wrap). See [LIVE_FIBRE_EXACT.md](LIVE_FIBRE_EXACT.md) for ordered prefix and conditional marginal fixture results. These are not Lean tests.

## First compile after reset

From the research branch root in a warm Linux checkout, with the already compiled candidate and its Lake dependencies:

```bash
export LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.33.1
lake env python3 -B - <<'PY'
import pathlib, re, sys, tempfile
base = pathlib.Path("research/below-root-lean")
sys.path.insert(0, str(base / "checks"))
from read_linked import audit
done = set()
with tempfile.TemporaryDirectory() as tmp:
    def build(name):
        src = base / f"{name}.lean"
        if name in done or not src.is_file():
            return
        code = src.read_text()
        for imported in re.findall(r"^import (\S+)", code, flags=re.MULTILINE):
            build(imported)
        print("Checking", name, flush=True)
        audit(pathlib.Path(tmp), name, code)
        done.add(name)
    build("LiveFibreExact")
    build("ReferenceWordsExact")
    assert {"CodeWLowerSplit", "CodeWLowerAdaptive", "InputBudgetExact",
            "LiveFibreExact", "LayerPrice", "ReferenceWordsExact"} <= done
PY
```

Retain the exact-pin compile output, first error if any, and axiom receipts. Do not treat compilation as empirical completeness, the final BelowRoot proof, or contest acceptance. Track 2 was not started because neither native obligation has closed.
