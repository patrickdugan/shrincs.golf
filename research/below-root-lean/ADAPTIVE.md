# Adaptive finite tables

Run `python3 -B checks/adaptive_linked.py` with LEAN_PATH pointing
at the compiled candidate and its dependencies. The [audit](AdaptiveLinked.log)
compiles the actual SkelSign and RedFts imports with definitions extracted
from CodeWReplay and CodeWCovFrontier. The extraction is a temporary
module for the audit. This does not compile the full BelowRoot chain.

* AdaptiveTrace transports an external visit across a changed table
  cell when no earlier signing query reads it.
* AdaptiveTable bounds the probability of an adaptive hit by the rate
  times the external budget on one finite uniform table.
* AdaptiveIdeal uses makeTopM to choose the strategy, uses signIdeal
  for all signing responses and admits a table-dependent reserve.
* AdaptiveVisible stops on the tested query and only compares earlier
  returned signatures. An internal read that leaves the answer unchanged
  is allowed. Key generation needs only to leave the script unchanged.
* AdaptiveResidual permits arbitrary earlier reads. The fresh benchmark
  sees a table with the tested answer erased. The extra event requires
  both a successful trial and some replacement changing the script or
  an earlier returned signature.

The pointwise rate bound on the erased-table tests and the probability
of the extra event must still be established for the actual witness
families. The generic cap spends the entire external budget. Applying
the split requires counting eligible visits after excluding probes and
root pairs, combining the ghost and upper charges with the isolated
fee, and lifting through the remaining draws in total. These obligations
are open. There is no declaration of belowRoot_proved here.

## Pricing observable changes on the original table

AdaptiveSensitivity reverses the observable prefix comparison, including
a change of the script chosen from makeTopM. A visit newly created by
a redraw requires the original trace to have read the cell in makeTopM
or in a signing call before that external query. The latter list stops
at the tested query and respects both budgets.

AdaptiveBudget.changed_budget replaces the probability of the affected
event with a sum of one-cell transition prices on the reference table.
A previously visited cell never enters the extra sum. A non-visited
cell enters only when a redraw can succeed and the prefix depends on
its answer. Each entry then pays the joint fresh probability of a visit
and a passing test. This can be smaller than the fresh test price.

Bounding this residual sum still requires the concrete replay tests.
A universally small cost for arbitrary erased-table tests does not
follow from a per-cell rate. The application must also leave room for
the other debits in the split.

## Adaptive counters

The audit now generates UpperCounterM with the compiled RedFts import
and checks UpperTable, UpperVisits and AdaptiveCounter in the same
temporary directory. In counter_redraw, successful changes to a counter
word preserve the ordered reference history by changed_counter_trace
or fresh_counter_trace. The latter uses the failed or mismatched opening
conditions carried by CounterSite.hit. This transports tests that depend
on the whole counter history, beyond the erased-cell tests of
changed_budget.

In counter_budget an external visit incurred after a fresh trial either
already occurs on the reference run or belongs to the sensitive set.
Only entries with a matching site address are billed. The result sums
fresh fees over the union once, even for repeated visits. The choice of
a site for each query is fixed before drawing the table. This theorem
does not build the site assignment for every outstanding replay event
or bound the sum of these fees by allowance.

## Joint reference-table debit

AdaptiveUnion prices the erased-table and history tests on one fresh
answer. The payable set keeps precisely those cells that can win under
some redraw. The same cell can trigger both tests and is billed once.

AdaptiveAllowance proves the rational inequality for the query charge
in CodeWCovFrontier. After the isolated slice, q/(30000·2^127) covers
one full extra fee per 28445 queries. Thus even at q = 381547 there
is room for thirteen such fees. The proof also allows any number of
fees already paid from the reserved saving.

AdaptiveDebit.adaptive_debit applies this to the table expectation.
Subtract funded cells, then intersect the remaining payable set with
the actual observed set. Unused ordinary debits can pay unseen cells
before applying the 28445 test. Every unseen cell must have a changed
observable prefix and a reference read by makeTopM or the prior signer.

The hypotheses full, paid, external and sensitiveCap must still be
proved for a choice of concrete tests, site assignment, free count and
savings. In particular no bound of thirteen changed cells follows just
from a signing trace. A specialization must cover the outstanding
Upper or MissingCut event outside the isolated fee and transport the
bound to total with the actual externalQueries and all its deductions.
The audit checks the table lemmas against the extracted Replay
definitions. It does not check a specialization of below_of_split.

AdaptivePlain.observed_count supplies the external count for
adaptive_debit when the observed list is the replay list. It takes
the signatures of plain_count and reserved_plain from CodeWLowerSplit
and one eligible, unreserved plain block per payable observed cell
outside the funded set. The block choices are injective because each
encodes its own query. This leaves the eligibility proof and transport
from signIdeal to the actual tableSign list to the application.

## Packed input tests under simultaneous redraws

From the repository root with the pinned toolchain and packages run

```sh
export LEAN_NUM_THREADS=1
lake build Mathlib.Data.Finset.Card Mathlib.Data.Nat.Notation \
  Mathlib.Data.Finset.Prod Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset
lake env python3 -B research/below-root-lean/checks/read_linked.py
```

The [linked audit](ReadLinked.log) compiles SkelParams, SkelScheme and
SkelCodec verbatim, then extracts the query, packing, replay field and
Consumes declarations. ReadCharge uses the actual mathlib import.
The audit substitutes this slice only for the CodeWLowerSplit import in
ReadSite. The remaining read modules are unchanged. The optional
`--full` mode needs a prebuilt CodeWLowerSplit on LEAN_PATH. This log
covers the slice, without a full replay build.

* ReadSite and ReadSource recover the layer, depth and input positions
  from a consuming wire. The two orientations can disagree only for
  a merge at depth zero. The producer is strictly earlier in the
  computation, even when the chain length is zero.
* ReadField, ReadStages and ReadRedraw identify the precise producing
  query on the original signer. Redrawing its answer leaves its inputs
  unchanged. ReadPair also permits changing the consuming answer.
  A consuming-only redraw preserves the packed field.
* ReadTest, ReadRate and ReadUnion fix one answer test for a query
  across all routes. The integer preimage count covers either half
  of a seed pair, either reduction alphabet, and both possible merge
  inputs together at the full non-root rate.
* ReadCount and ReadBudget apply genuine_count to distinct external
  addresses. For a set W of winning (cell, fresh answer) pairs satisfying
  the hypotheses of packed_budget, the checked inequality is

      |W| · 135 · 2^179 ≤
        (length − probes − roots − reserved) · (2^59+135) · 2^256.

The fresh answer here is one common variable. Choosing a route as a
function of that variable is allowed. Sampling different producer
answers independently and then picking a successful route is a different
experiment. Also, the observed consuming-redraw read in `seen` cannot
be deduced just from a read after a source change. The replay still
needs a transport argument, a joint price for the remaining upper and
input events, and a bound on sensitive unseen cells. The isolated
merge payment alone does not discharge the hypothesis of below_of_split.

## Joint redraw on two finite tables

The audit runs through ReadUniform, including the exchange, the upper
prices and the mixed cardinality bound. The ordinary audit replaces
the ReadSite import with the extracted slice. Use the same script with
`--full` for a separately built CodeWLowerSplit on LEAN_PATH.

For each original table u and auxiliary table v, select a successful
address a. Exchange the answers at a and at every possible producer
for a. The two resulting tables have the same exchange set. The
involution maps the corresponding reference row back to (u,v).
Summing the row sizes over all first tables therefore covers every
successful u once for each auxiliary v. The lemma exchange_union
cancels the number of auxiliary draws.

Tags 5 through 8 exclude an input wire, whose low byte is 64.
Consequently the exchange at a tree address changes only that cell.
The lemma upper_shape_price counts answers mapping to a fixed chain
value, folded leaf, parent or packed word residue. In the parent case
the injection retains the discarded 8 and 64 bits and the quotient of
the reduced 64-bit slice. For a word it retains the high 112 bits and
the quotient by CT times NX. The word test requires one fixed residue
including carry. A different choice for each answer would invalidate
this cardinality bound.

For mixed_average the reference table can choose its own upper targets,
visible set and free count. Each distinct observed query spends at most
one full rate. The lemma mixed_observed counts these queries after
deducting probes, root pairs and reserved wires, using their query images.
It allows tag 8 and non-root tag 7 even though Budget.Plain excludes both.
The unseen term counts successful (address, auxiliary table) pairs. It
can use the remaining free count and floor(rem / 28445) extra charges.

## Paying proper redraws from saved input fees

In reserved_projection fix any route and slot consuming the external
wire. On each successful redraw, take the genuine verifier read for
that fixed route. Its site agrees with the external site. If both
queries are proper, uniqueness at that site forces equality of the
two input pairs. This fixes one projection even when the winning
witness changes merge orientation. The corresponding producer wire
is unchanged under the exchange. Its answer therefore costs at most
2^128 preimages for a terminal half or chainCount otherwise. This is
the numerator over 2^256, without doubling the merge fee.

The premises on correct wires correspond to source and to field_read
followed by verifier. They are required on the exchanged table. A
reservation on the reference table is compatible with a proper wire
on the exchanged table. reserved_rows sums over the reserved queries,
including ones with no successes. billed_union then permits the
reference bill to depend on the entire first table.

funded_average combines this calculation with the upper tests and
unreserved input tests. In units of 1/(135 * 2^256) the bill is

    135 * sum(saved numerators)
      + (free + floor(rem / 28445)) * (2^59 + 135) * 2^77.

## Full split and the remaining obligation

[CodeWLowerAdaptive](CodeWLowerAdaptive.lean) imports ReadUniform, ZeroPaid
and ResidualSplit. In the Ring namespace, withoutIsolated subtracts the
isolated unit charge before averaging. The checked below_of_residual uses
isolated_paid on the same domain. This leaves q/(30000·2^127).

In Ring.Adaptive, residual_contact gives either Upper or an external
proper input with a genuine field, Downstream and the exact saved fee.
If the unavailable field is the unpaid zero-depth merge at index zero,
there must be a later unavailable field. Otherwise isolatedFee would
have paid the transcript. This choice is made on the successful table.

Redraw.funded_draw instantiates funded_average with the replay oracle.
It derives locality and lookup from Full and the table extension. It
applies Ring.source, field_read and verifier on the exchanged table.
draw_bill converts the resulting integer inequality to a probability
bound on drawHash. plan_price interchanges the hash and plan draws and
cancels only the finite hit probability. below_of_plans then averages
over the real secret keys and applies below_of_residual.

The open premise is PlanBound for every seed on a common covering domain
at every allowed load. One must construct a distribution of valid plans
for which the live residual plus the expected bill is covered by the
live allowance, the hit probability and the remaining margin. In
particular, a choice of upper target must survive an answer update.
The reference table must fund the reserved queries and bound successful
unseen pairs when a source change alters a previous signature or strategy.
The successful-table contact alone does not establish these properties.
There is no proof of BelowRoot in this audit.

## Verification scope

[ReadFull.log](ReadFull.log) records 65 checks with the complete
CodeWLowerSplit import. [RedrawLinked.log](RedrawLinked.log) records nine
additional checks, including both conditional reductions. With the
prerequisites on LEAN_PATH, run from this directory

```sh
export LEAN_NUM_THREADS=1
python3 -B checks/read_linked.py --full
lean -j1 -M3750 -DautoImplicit=false CodeWLowerAdaptive.lean
```

The second command also needs the Read modules and ZeroPaid and
ResidualSplit built on LEAN_PATH. The first command uses a temporary
directory for the Read modules. Lean 4.33.1 checked CodeWCovFrontier,
CodeWReplay, CodeWLower and CodeWLowerSplit verbatim. To fit memory,
the temporary dependency build narrowed imports, split large modules
and numerical certificates and used alternative kernel-checked proofs.
It omitted unrelated signer-cost results in UnsentBud60Gen and its
prerequisites, and compBlocks_verifyIdeal_le in S2795.Counts.
This audit does not establish a clean build of the complete submission.
