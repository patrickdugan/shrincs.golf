# Exact-arithmetic screen for all thirty mean loads

Run `python3 -B research/worker-a-lean/checks/mean_all30.py --write` with NumPy.
Exit status 1 and OPEN mean that these **upper bounds are insufficient**.
The exact rational charges and caps are in `audit/mean_all30.json`. All 30 rows
are open. At load 11 the direct, local and deep bounds are approximately
248601, 1.61842e28 and 3.94172e7 times the full cap. These are ratios of
relaxed bounds to the cap. They give no lower bound on the row.

The script follows the three summands of `MeanJoint.profileBound` in
`MeanQuotaBound.lean`. It evaluates explicit majorants with integer arithmetic.
It does not evaluate the full Lean sums or discharge a Lean theorem. None of
the illustrative allocations in `MeanQuotaRooms` enter this screen.

## Direct

Use the all-unmarked term of `seamDirectExact` once and sum the nonempty
mark profiles of `ringCombBothDirectExact` once. For the first ten slots the
initial match and successive fair stays or exits reproduce `divWeight`,
`b0Mask`, and `b1Mask`. At the seam allow even the cooled classes to
emit. Collapse the reachable states in `stepPMF` and `stepUnmarkedEval`
to on and off, bounding all off hazards by `hMAX = 1/512`. An on donor
stays and reads or exits and cuts with equal probability. An off donor
joins without emitting, cuts, or reads with probability 1/1024 each,
otherwise staying blank and off. The first ten slots have zero off hazard.
The terminal slot reads only on donors.

Increasing an off hazard replaces blanks. On dominates off by assigning
off joins and reads to on stays, off cuts to exits and blanks to whatever
remains. This preserves the subset of on donors and domination of both
masks at every step, with words coupled by donor identity. ADJ1 is absent
at the seam and never introduced. In the marked kernel only ON_0 and ON_P
are reachable on states. At a mark at slot u, bound each of the two
`hitHaz` weights by 1/512. Promote one donor after u to dominate the hit1
transition at u+1, including at block boundaries. The hit3 reset is blank
and off. If the promoted identity is already on, another promotion is
harmless. One mark covers its slot. Two marks cover the whole block.
The respective multiplicities are (q)₂ and (q)₄ for ordered distinct donors.
The last block only allows marks at 0, 1, 2.

For each output count, subtract the no-cut, all-readers-below-digit
kernel from the unrestricted kernel. This implements the coordinate
factors of `Mean.Fna` after averaging the masks. Multiply the resulting
matrices while accumulating target digit sums up to 12. Retain coefficient
12 and divide by 1190. For one on donor staying throughout, with every
other donor blank and off, replace Fna by the exact 1/1190 since a
dominating word of identical sum must equal the target word. The rebate
is rounded down, all other amounts up on a 2^-200 grid. The rebate acts
on the same incoming vector as the positive part of the block, and the
corrected block is entrywise nonnegative. The direct bound loses the
actual cooldown schedule and most within-word correlations.

## Local and deep

`quota_profiles.build` supplies the certificate shape counts, checked
against the bit generator through size eleven. Price each by the
`sizeMass` formula. For fixed donor paths, a positive gain requires the
target index to be known at every later level by `nonzero_known`.
Use `RingWindows.spread_wide` for every admissible suffix and the
one-step cardinality bound. For d fresh bits ending at i ≥ 10, each
index has probability at most ceil(2^d / 2203) / 2^d since scaling by
the inverse final stride maps the suffix to consecutive residues.
Minimize the resulting product over checkpoint lists ending at 49.

The deep family is independent of the target. For local gain at i,
freeze the target bits through i+1, which determine the sibling and
thus the conditional donor event. Apply the same screen to the
remaining fresh target bits for each fixed donor history. A zero-mass
condition has zero conditional quota. This step uses only the support
of a positive gain, discarding its word magnitude. In particular the
screen has little leverage on late local terms. A sharper proof needs
to price the already covered prefix as well. The paid part of the
load-eleven `Window` decomposition alone cannot replace the deep charge
while its remainder is open.

