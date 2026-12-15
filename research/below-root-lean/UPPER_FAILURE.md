# Undisclosed layers and the counter transcript

`unissued_levels` (in the UpperTree namespace) uses the
four-level verifier run with the same table as the signing comparison.
For any four good pairs and any accepted run, either the root queries
differ with equal output, or some reachable layer has a parent rejoin,
a leaf or chain collision, or an earlier opening. The comparison words
used to build the references are synthetic valid digit vectors.
They are never issued. No successful counter search is needed.

Above layer zero the word input differs from the comparison input for
every allowed counter. At layer zero, if the sibling agrees and the
actual search did not select these digits at this counter, changing
only this word response preserves both the ordered query list and the
result of counterM. This includes a search returning none. The theorem
does not produce good pairs from an arbitrary failed run, price the
disjunction, or identify the finite-table law of the adaptive signer.

## Checking the imports

After UpperReference, the two generated modules must be compiled
against the same declarations. With the pinned Lean on PATH and
LEAN_PATH including the compiled dependencies and standalone modules,
run from this directory with LEAN_NUM_THREADS=1.

```sh
PYTHONPATH=checks python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
from upper_signer import check, parts, PROOF
from upper_counter import PROOF as counter
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    for name, src in parts():
        check(d, name, src)
    check(d, "UpperSigner", "import SignerSlice\n" + PROOF)
    check(d, "UpperCounterM", "import SignerSlice\n" + counter)
    check(d, "UpperFailure", Path("UpperFailure.lean").read_text())
PY
```

This check used extracted declarations, splitting the lane enumeration
over the four layers. The imports peaked at 3,183,708 KiB and the
final module at 2,094,024 KiB with zero swap. The final axiom report
listed propext, Classical.choice and Quot.sound. For full imports,
generate UpperSigner.lean and UpperCounterM.lean in a temporary directory
using the respective scripts with --emit, then compile those modules
and UpperFailure.lean with the complete project import path. This
second check is pending the full dependency build.
