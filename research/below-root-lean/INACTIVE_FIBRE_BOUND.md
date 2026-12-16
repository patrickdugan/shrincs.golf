# BelowRoot: bill inactive fibres address by address

Source checkpoint: [972a33c](https://github.com/patrickdugan/shrincs.golf/commit/972a33cec86daba999d78ddf047c5baf06fc034e). This is a paper reduction and a finite arithmetic check. No new Lean declaration, compilation, native bound, or submission change.

## Avoid the union-of-masks penalty

Fix the same supported tape, reference table and reference specification used by the exact PairRoom gate. Let C be the non-tree reference candidates, D the auxiliary coordinates, A the answer alphabet size, M = A^|D| and P the number of successful non-tree pairs. For x in C let S_x be its frozen redraw mask. If the reference is inactive, set K_x to the intersection of S_x with the top reads and, when a top exists, its probe reads. Write J = union_x K_x.

The pointwise missing-top and empty-pool exclusions in InputBudgetExact apply separately to each candidate. They require agreement only for the reads that its own exchange can change. Exactly A^(|D|-|K_x|) auxiliary tables match the reference on K_x, so they contribute zero to the count for x. Thus

    P <= sum_{x in C} (M - A^(|D|-|K_x|))
      <= |C| * (M - A^(|D|-|J|)).

The second inequality follows term by term from K_x ⊆ J; for A > 1 and C nonempty it is strict if at least one K_x is a proper subset of J. If K_x is empty its entire fibre is excluded. The sum counts pairs, so exclusions belonging to different x need not be disjoint. Applying auxiliary union cardinality instead of pair count can miss multiplicity.

Smallest useful illustration: D has two binary coordinates, and two candidates each pin a different singleton. The shared zero cylinder leaves a cap of six pairs. Each singleton excludes two auxiliaries for its own candidate, yielding a cap of four. The same auxiliary can still supply two pairs. With the native A = 2^256, a nonempty equality pin alone has normalized mass at most 2^-256; this improvement does not justify a native budget claim.

## Extend beyond reference-valued pins

For each x separately, consider a decision tree evaluating only the necessary conditions “top exists” and “its pool is nonempty” on the first exchanged table. Freeze x and S_x before the auxiliary draw. A read outside S_x gets the fixed reference answer; a read inside S_x queries the corresponding auxiliary coordinate once and reuses its answer. A partially evaluated node may instead stop with an unknown label.

Each root-to-leaf assignment on J_l ⊆ S_x has exactly A^(|D|-|J_l|) auxiliary extensions. Children split their parent's cylinder into disjoint cylinders indexed by every answer to a fresh coordinate. Within a completed leaf the queried answers are sufficient to preserve its outcome, including on adaptive read paths: induction over deterministic evaluation preserves each next query and its answer. Missing-top and empty-pool leaves are excluded by the existing live requirement. Sum just the volumes of live and unknown leaves for each x. This gives an upper bound on P, exact for the relaxed top/pool condition when no leaf is unknown. A live leaf is not necessarily a successful event. A finite certificate need only refine the expensive unknown leaves if it can prove the original integer gate with the rest charged in full.

The next native obligation is one such proved partition or symbolic volume bound closing the original scaled PairRoom inequality for every supported tape and reference assignment. Compile the existing opt-in exact-count file first. Keep ReferenceWords separate: closing PairRoom supplies no coverage witness. Do not upgrade an equality-pin bound or a one-tape observation into a uniform result.

## Independent finite check

Exhausted all 64 triples of masks on two binary coordinates and all 4,096 Boolean incidence tables on three addresses and four auxiliaries. Retained the tables that obey each address's own reference-equality exclusion (reference 00). Among the 4,913 admissible cases, both inequalities held throughout; 3,505 included overlapping successful addresses, and 60 of 64 mask triples gave a strictly tighter local cap. This checks the counting logic only, not native replay or the decision tree.
