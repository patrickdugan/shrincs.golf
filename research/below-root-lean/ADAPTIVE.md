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
