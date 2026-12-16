# BelowRoot: compilation handoff and open proof obligations

Source pin: `bc929854164f5a631b98147655b214b912cbbeb6`, branch
`research/frameup-05-below-root`. This branch adds an opt-in standalone research lemma and audit entry point. It does not change the original conditional assembly, submission files, verifier, workflow, or pins. No compilation or contest
verification was performed when preparing this handoff.

## Restore the verification environment

Use a Linux checkout with the exact Lean v4.33.1 binary and Lake dependencies.
Native Windows Python lacks the POSIX `resource` module used by the checker.
The attempted Windows session could not access WSL; the Linux fallback had
no toolchain or compiled dependencies and timed out fetching GitHub and Lean.

Reuse the previous build if possible. You need the compiled candidate and
Mathlib on Lake's LEAN_PATH and the VCVio sources under `.lake/packages/VCVio`.
The [older cache manifest](https://github.com/patrickdugan/shrincs.golf/blob/bd173aa55909676dfcaf8543f40aae9b8e968ea5/research/shrincs-frameup-05/OLEAN_CACHE_MANIFEST.md)
is a cold-start reference, not proof that its candidate objects match this
checkout. If using cached objects, check the archive SHA-256s and rebuild
candidate modules whose sources or dependencies differ. Do not apply the old
patch over the pinned tree as part of this audit. Read AGENTS.md and preserve
the submission and verifier.

## Capture the first real error

Run from the repository root, on the pinned source or this research handoff branch:

```bash
set -euo pipefail
git rev-parse HEAD
git diff --exit-code bc929854164f5a631b98147655b214b912cbbeb6 -- \
  . ':!research/below-root-lean/COMPILE_HANDOFF.md' \
    ':!research/below-root-lean/REFERENCE_WORDS_REDUCTION.md' \
    ':!research/below-root-lean/InputBudgetExact.lean' \
    ':!research/below-root-lean/checks/adaptive_full.py'
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
test -f .lake/packages/VCVio/VCVio/OracleComp/SimSemantics/SimulateQ.lean
export LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lake env lean --version
lake env python3 -B -c 'import resource'
log="$(mktemp /tmp/shrincs-below-root.XXXXXX.log)"
printf 'Audit log: %s\n' "$log"
set +e
lake env python3 -B research/below-root-lean/checks/adaptive_full.py 2>&1 | tee "$log"
status=${PIPESTATUS[0]}
set -e
printf 'audit_exit=%s\n' "$status"
exit "$status"
```

Record the first failing module, first error, exact commit, Lean version, exit
status, and the peak RSS/swap lines the checker prints. An import error is a
build prerequisite failure; diagnose that before changing a theorem. The
checker compiles local dependencies in a temporary directory and requires the
full `CodeWLowerSplit` route. It uses one Lean thread, a 3,750 MiB Lean cap,
and rejects RSS at or above 3.8 GiB or any recorded swap. Do not weaken the gates.
The optional `--obstructions` run only checks two intermediate counterexamples.

## What is still open even if the audit passes

[Conditional assembly and exact statements](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean#L2770-L2898).
`below_of_screened_words` is conditional on two obligations for the same
reference assignment chosen per seed before draws. Compiling it does not
supply either premise.

1. **ReferenceWords (coverage).** For each supported residual Upper outcome
   outside the isolated contribution, the fixed reference needs at least one
   clear, externally visited tree word whose decoded digits **and carry** agree
   with the erased-table reference. The matching layer may vary by outcome, but
   the assignment cannot. `upper_no_input` gives a downstream option result;
   it does not give clearance or reference agreement. `two_word_residues`
   shows why preserving digits alone is insufficient. Start here after the
   audit: account for these two requirements separately on the same witness.
2. **InputBudget (counting).** For each supported tape and reference table,
   bound the distinct unpaid, unseen selected addresses across all eligible
   exchanges by the allowance in the formal statement. Per-replay uniqueness
   does not bound the union over different replay tables. `varying_selection`
   witnesses the gap in that inference; it is not a refutation of BelowRoot.
   Require a separate uniform counting argument. If this strong pointwise
   premise is not justified, the existing `below_of_excess` route is a
   separate averaged alternative, not a proved substitute.

The repository records successful narrower Lean checks, including two local
counterexamples, but no full audit of the conditional assembly, no unconditional
`belowRoot_proved` audit, and no acceptance receipt for the 7-byte save. Keep
all three statuses separate. Do not stage a contest submission from this note.

See [ReferenceWords: fixed-reference consistency](REFERENCE_WORDS_REDUCTION.md) for the abstract reduction and finite replay.

After the baseline audit, repeat the same command with `--exact-count` to include `InputBudgetExact.lean`. The new file audits the exact-count interface, abstract mask-fibre count, ReadExchange specialization, native pair regrouping, and within-fibre success invariance. It is pending compilation. It proves an equivalent gate if accepted by Lean; it does not establish the inequality on any native tape. The original source pin does not have the optional `--exact-count` flag.
