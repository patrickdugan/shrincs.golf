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
