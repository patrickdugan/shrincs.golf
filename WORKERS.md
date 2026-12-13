# Parallel Gate 2 work

Start from the checkpoint specified in READ_ME.md. Read the pinned handoff in full. The branch at 30536db alone lacks the 97-bit variant and the Gate 2 interface. Apply the two later patches when starting from that branch. Keep repo edits inside submission/. Use Lean 4.33.1, two threads for normal builds and one for large proofs. The submission already contains 1,000 entries. Reserve file slots by merging single-consumer source files when necessary. Coordinate the file moves before combining changes. Keep numerical shards below 150 KB each and under 3 GiB peak RSS. Keep the full source below 25 MiB if possible and strictly below 32 MiB. Use only propext, Classical.choice and Quot.sound. Run the submission checker and print the axioms of every new entry point. Do not begin native images, change the score claim or submit.

## Worker A — Prove the expected coverage at 11 donors

Work in the namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier. Target the Lean statement `RowMean origin 10` in CodeWCovFrontier.lean. The row uses zero-based indexing. It asks for a bound on the expectation of actual path coverage over 11 independent uniform route ranks at one position. The required upper bound is 73377005 / 10^42. The all-load monotonicity proof already covers q = 9 and 10 once q = 11 is proved. Preserve the endpoint probability of 1 and the zero-firewall construction.

Read the actual probability definitions and the existing `crec_sampled`, `cascade_all`, `dom_hit`, `far_sandwich` and `GateC.Renewal.evalChain_le_of_potentials` interfaces. Establish the connection from the sampled histories to a computable upper estimate. The supplied Python matrices are exploratory. Prove outward bounds on the exact transition weights before using integer replay. A raw full-state table per load will exceed the source limit. Aim for a transferable recurrence or shared coefficients and a small per-load witness. Return a commit, axiom log, memory and byte counts and a precise account of any remaining hypotheses.

## Worker B — Prove the shared-history histogram estimates

Work against `PathRest d t` and `PairRest d t` in CodeWCovFrontier.lean with the same positive denominator d and threshold t in both. The constants are in depth-count units. Start with d = 1 and t = waterCut, the proved integer upper bin edge at 23.875 bits. See `at_waterCut` for the specialized inequalities. The q = 0 and 1 contributions are already resolved by `short_row`. The mean table and high-load tail are handled separately. Start with the exact Block-9 pair term at q = 2 and generalize to the finite low-load sum.

Use the tables defined by `H_path`, `H_la_pair`, `hist9_exact`, `clippedBins` and `earlyPair`. Retain the common donor history and the PT, PC1, PC2 and PA transitions. Both diagonal and off-diagonal terms must be accounted for. Check lines 293–355 of the original gate_b_unified_closure.py before using its results. Those sampled branches cannot serve as exact proof inputs. Return the Lean source, the chosen threshold, the checked rows and remaining premises, the axiom log and memory and byte counts.

The integration task remaining on the main checkout is the proof of `TreeSimulation` for the actual planted game or a separate proof of `PlantedReduction`. The joint leaf-failure bound for a lazy-oracle sweep is available in `tree_law`.
