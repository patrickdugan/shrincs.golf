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

## Concrete plans and outstanding excess

The definitions and proofs below are in
[CodeWLowerAdaptive.lean](CodeWLowerAdaptive.lean). The two ways of
using the constructed plans have different budget obligations.

* For an address a, fibre keeps the requested successes when a single
  UpperShape covers the answer line. requests_fit proves this for
  every assignment T of targets on erased hashes. fibre_stable proves
  the hit criterion across every update of a. Choosing T still matters
  for the number of actual upper events missed.
* visits records the entire external list even on a losing strategy
  run. visits_cover uses residual_contact and the savedFee identity.
  Every nonzero residual gives a contact or is an upper success with
  no external query passing the selected target. The latter indicator
  is called missed.
* visitPlans samples deterministic functions on the finite table
  domain before the hash draw. Each function retains the strategy,
  fibre, salts and values and reruns the external trace on its hash.
  slot_same shares the same coordinate for identical laws. replay_event
  and replay_value prove the required marginal identities.
  tape_active identifies the actual top and parameters on live
  tables. same_tape proves equality of the tape samplers if the active
  top, pool and public key agree. The external queries and success flags
  can still change when executing the same tape.
* Redraw.units is the smallest whole number of rate units covering
  the cardinality of the successful unseen pairs in the auxiliary
  experiment. The count is rounded once per reference table.
  Redraw.settle_room proves the budget condition for this choice.
  Redraw.unseen_le bounds the charge by the number of distinct
  addresses in those pairs. This alone gives no small bound on the
  number of addresses across all successful auxiliary tables.
* Trace.valid and visitPlans_valid discharge the structural validity
  conditions. available_count excludes probes, root queries and the
  reserved wires. paid_cost injects paid cells into the reserved blocks
  at their saved fees. sample_credit pays for the observed and reserved
  terms from the actual live allowance. bill_split and charge_le keep
  the extra successful pairs in the bound.

plans_of_charge supplies PlanBound for the pointwise budget route.
below_of_visit_charge needs the budget only on average. In particular
below_of_excess proves a sufficient condition over the full requested
range. For each adversary and 381547 ≤ q ≤ 2^127, find a full covering
domain D and a target assignment T for each seed such that

    onKeys D (fun g i => excess g i a q (T i)) ≤
      ENNReal.ofReal ((q : ℝ) / (30000 * 2^127))

Here excess adds the live missed upper indicator to the expected
rate times Redraw.deficit. Each distinct credited visit without an
observed success releases one unit. Subtract these unused visits from
the rounded unseen charge on that table, with subtraction truncated
at zero. Redraw.deficit_le gives the equivalent integer comparison.

## Reference reads and the remaining certificate

The proof now couples the strategy tape at all tables of the same
law. On tables with common top, pool and public key, shared_script
uses the same supported script, salts, fibres and values. prior stops
on the tested query and respects both budgets. If that query appears
only after an exchange, new_read traces a changed response to an
actual earlier external visit or a reference signing read. The latter
may involve a producer in an input exchange. For a tree exchange
tree_prior_read identifies the address itself inside an attempt on
a message preceding the new query.

unseen_reference includes inactive references and changes of top,
pool and public key. It finds a reference read at the tested address
or a producer. The allowed sources are the replay list, makeTopM,
a probe on the original top, and, for live tables, the public key
and signing attempts. In particular an inactive reference needs no
signing trace. The reference-only filter in room_of_reads is a
sufficient count test. It can include many reads that never succeed.

The pointwise route below_of_witnesses fixes the covering domain by
full_domain and feeds selectTargets and visitPlans through
below_of_pairs and below_of_plans. Two inputs are missing.

1. For every supported residual Upper event, identify a visited tree
   address and a family of successful answers that agree on a passing
   shape across replacements (Witnesses). read_fits proves stability
   when the reference calculation avoids the address. coherent_fits
   permits changing the reference on answers outside the requested
   fibre. The actual upper-tree families still need that proof.
2. Prove PairRoom for the selected targets. For each reference and
   supported tape, multiply the number of successful unseen pairs by
   135·2^179. The allowed bound is the number of auxiliary tables
   times (2^59+135) times the sum of unused visits and floor(q/28445).
   The minimum large-query budget admits thirteen additional units.
   The source classification alone gives no such cardinality bound.

The averaged below_of_excess route remains available if either
pointwise test is too strong. The reductions cover 381547 ≤ q ≤ 2^127
and use the existing small-query result. There is no unconditional
belowRoot_proved declaration.

## Verification scope

[ReadFull.log](ReadFull.log) records 65 checks with the complete
CodeWLowerSplit import. [RedrawLinked.log](RedrawLinked.log) records 81
additional checks, including the conditional reductions. With the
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

## Screened requests and the two remaining implications

The proposed assembly in CodeWLowerAdaptive.lean is conditional.
`below_of_screened_words` uses `plans_of_pairs` and `below_of_plans`
with one reference specification per seed. Two inputs remain.

* `InputBudget` bounds the number of different unpaid, unseen choices
  across all relevant exchanges at a fixed reference table and tape.
  In `other_selected` the argument to the replay is the first component
  of `exchange runTable seed x.val (u,z)`. It depends on both x and z.
  The option in `selectInput` enforces uniqueness on one hash. The
  proposed `screened_room_of_choices` combines the cross-table bound with
  `screened_mass` and `room_of_tree_mass`. An alternative is to price
  the successful pairs directly, retaining their multiplicities.
* `ReferenceWords` asks for a clear external tree visit and equality
  of the decoded digits **and carry** with the fixed reference evaluated
  on the erased hash. The proposed `missed_layer` describes what must
  go wrong at each of the four layers if no screened opportunity exists.
  `upper_no_input` only determines the downstream option. It supplies
  neither clearance nor equality with the reference.

Two smaller results isolate why the suggested implications need more
information. `varying_selection` realizes all m choices on m different
one-coordinate changes from the all-zero table. `two_word_residues`
uses the actual codec to produce different packed residues for the same
valid digit list by changing the carry. These examples concern the
intermediate inferences only. Neither constructs an adversary or refutes
BelowRoot.

With the compiled candidate on LEAN_PATH and LEAN_NUM_THREADS=1, run

```sh
python3 -B checks/adaptive_full.py --obstructions
python3 -B checks/adaptive_full.py
```

The first command extracts only these two results and imports the real
SkelCodec. Lean 4.33.1 checked both under -j1 -M3750 with no axioms
outside propext, Classical.choice and Quot.sound. The second builds
the local dependency closure in a temporary directory and checks
the printed axioms, using the complete CodeWLowerSplit source. It
requires the compiled CodeWLower and Mathlib dependencies. The
conditional assembly has not passed that audit. There is no
unconditional `belowRoot_proved` axiom report.
