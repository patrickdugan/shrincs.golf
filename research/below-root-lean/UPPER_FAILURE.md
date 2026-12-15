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

## Building the complete SkelSign declarations

The original Shape.words_nodup enumeration and the original verifier
proof reached Lean's internal -M3750 limit. The alternative builds
below retain all public definitions and theorem statements. The Shape
proof uses induction on the list of caps. SkelSign checks all 2,428
paths in groups of at most 64 and factors verify_payload through
the generic Run interface. The temporary module boundary comes after
the honest signing steps. No project sources need to be overwritten.

Set OUT to an absolute standalone Lean output directory on LEAN_PATH
containing the other compiled prerequisites. Run from this directory.
Build Shape before the intervening modules, including Pos, Scheme,
Bind2Fts, SkelSearch and Infra. Then run the second group.

```sh
set -e
tmp=$(mktemp -d)
base=ShrincsGolfCandidate
t=$base/Match/Tapered
mkdir -p "$tmp/$base/S2795" "$tmp/$t" "$OUT/$base/S2795" "$OUT/$t"
build_part() {
  lean --root="$tmp" -j1 -M3750 -DautoImplicit=false -o "$OUT/$1.olean" "$tmp/$1.lean"
}
python3 -B checks/shape.py --emit > "$tmp/$base/S2795/Shape.lean"
build_part "$base/S2795/Shape"

# After building the intervening modules
python3 -B checks/signer_parts.py --head > "$tmp/$t/SkelSignData.lean"
python3 -B checks/signer_parts.py > "$tmp/$t/SkelSign.lean"
build_part "$t/SkelSignData"
build_part "$t/SkelSign"
```

SkelSignData checked at 3,399,380 KiB RSS and SkelSign at
3,172,024 KiB with zero swap.

## Linked audit

After building SkelSign as above, run `python3 -B checks/upper_linked.py`.
The counter, signer and failure modules all passed using the compiled
signer. The only extracted definition in this mode is the ordered list
of queries, `asked`, copied verbatim from RedFts.lean. The 12 axiom
reports used only propext, Classical.choice and Quot.sound. Peak RSS
was 3,152,072 KiB with zero swap. The separate --full mode imports
RedFts in its entirety and remains unchecked.

## Successful attempts

`UpperSuccess.lean` imports the generated UpperSigner module alone.
It uses the compiled signer including the cached tree search.
`issued_of_success` recovers the four reference witnesses and ties
the packed fields to the actual encoded signature. With a successful
makeTopM, `successful_change` reduces verification from any different
starting pair to a root collision or reachable layer evidence. Neither
theorem requires externally supplied layer witnesses. Both passed the
three-axiom audit at 3,151,948 KiB RSS with zero swap.

```sh
python3 -B checks/upper_signer.py --emit > "$tmp/UpperSigner.lean"
build_part UpperSigner
lean -j1 -M3750 -DautoImplicit=false UpperSuccess.lean
```

## Top without lower search results

`UpperTop.lean` uses the same UpperSigner import. Run
`lean -j1 -M3750 -DautoImplicit=false UpperTop.lean` with the same paths.
The top pair supplied by makeTopM suffices for top_only. Lower fields
in the comparison are padded with zeroes of the required lengths.
The proof needs no lower good pairs or successful attempt. Its
earlier-opening conclusion compares against no disclosed top word.
Using that conclusion to price a transcript still requires checking
whether that top site was previously disclosed. Both axiom reports
passed at 3,145,696 KiB with zero swap.

## Random-table counter charge

The linked audit also runs TableCharge and UpperTable. The former moves
each possible witness query into an independent inner answer draw using
the actual S2795.Budgets.tableDraw law. It sums the resulting charges on
a common reference table. This permits an adaptive visit set provided
the sum on each reference table fits the chosen bill.

UpperTree.counter_bill applies this law at the verifier word query.
For a different pair of roots, or a decoded word with the right sibling
that the counter did not select, changing that answer back preserves the
counter result and the ordered counter queries. The test of the answer
can depend on both pieces of this history. It cannot yet depend on other
parts of a signing transcript unless their invariance is proved too.

The default audit used compiled SkelSign and the extracted definition
of asked. Its peak was 3,112,452 KiB with zero swaps. The printed axioms
are contained in propext, Classical.choice and Quot.sound. The transfer
to the entire adaptive signing transcript and the residual in
REPLAY_MERGE.md are open.

## Full imports and remaining credit

The subsequent run with `python3 -B checks/upper_linked.py --full`
checked the actual RedFts import too. See [the log](UpperLinkedFull.log).
The highest observed RSS was 3,235,284 KiB, with zero swap.

`TableVisits.lean` derives the rate times remaining-query bound on
the finite table, including the expected reserved charge. It suffices
to send each hit after changing one cell back to a visit on the
reference run with a fresh test of cost at most the rate, and to fit
the visit count and reserved charges into the pointwise budget.
Only membership on successful resamplings is required. This does
not supply that membership for the whole signer.

The full audit now includes `UpperVisits.lean`.
`counter_list` allows a finite list of sites with different word
queries, reference roots, and tests. Each test sees its site's actual
counter history and the word response. `counter_room` prices their
union with a reserve under a pointwise cap on the summed fresh tests.
It leaves open the construction of this list for a full adaptive run.
