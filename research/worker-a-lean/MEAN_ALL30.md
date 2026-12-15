# Exact-arithmetic screen for all thirty mean loads

Run `python3 -B research/worker-a-lean/checks/mean_all30.py --write` with NumPy.
Exit status 1 and OPEN mean that these **upper bounds are insufficient**.
The exact rational charges and caps are in `audit/mean_all30.json`. All 30 rows
are open. At load 11 the direct, local and deep bounds are approximately
25.4493, 3.47683e20 and 3.46061e6 times the full cap. These are ratios of
relaxed bounds to the cap. They give no lower bound on the row.
The [joint mask audit](MASK_COUNTS.md) includes the separate pinned comparison.
The renewal direct part alone fits at loads 40, 48, 64 and 80. The local and
deep bounds keep even those four full rows open.

The script bounds `MeanJoint.quotaBound` in `MeanQuota.lean`. It takes
the cheaper of two estimates of the same nonnegative quota terms. The
first uses the larger `profileBound` via `MeanQuotaBound.lean`. The
second prices simultaneous events before dividing by the event mass.
All arithmetic used to decide the inequalities is integer or rational.
It does not evaluate the full Lean sums or discharge a Lean theorem. None of
the illustrative allocations in `MeanQuotaRooms` enter this screen.

## Direct

### Earlier uniform-hazard bound

The previous calculation is retained as `uniform_direct(q)` for cross-checks.
The current screen takes the smaller estimate at each boundary from
`ring_price(q, cap, False)` and `ring_price(q, cap, True)`. The latter
retains the prefix dependence of singleton activations as detailed below.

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
12 and divide by 1190. For the unmarked part we correct all histories with
at most five non-silent donors. A silent donor starts off and takes
only blank off steps. A join is counted even if it emits nothing.

For each target word and each subset of its five coordinates, require
failure on that subset. A cut there makes failure impossible. Each
reader imposes a strict bound on its digit. Grouping identical bounds
leaves 10,536 signed corners. For one donor use a linear polynomial
whose degree counts whether it finishes on. Multiply the polynomials
for the initial on donors and the selected non-silent off donors,
then sum with the signed coefficients. This keeps the final count
and the dependence on the common target word.

The calculation runs twice, first with the joint count from the
five-dimensional cumulative sum and then with the product of five
marginal counts. Both use denominator 1190^5 per donor. The second
evaluation computes exactly the Fna charge on the selected histories.
Subtract their difference, weighted by the choices of non-silent donors
and the probability of all remaining blanks, from the original upper
bound. Round this refund down and the positive terms up on the same
2^-200 grid. Both terms use the same incoming vector. The corrected
block is entrywise nonnegative, so previous upper rounding remains
valid. Marked histories and histories with more than five non-silent
donors still use the previous relaxations. The cooldown schedule is
still discarded.

### Seam and age calculation

The current estimate keeps the actual prefix word correlations. At
each signed corner let A be the number of first-block words strictly
below the chosen target on the required coordinates, and U the sum
of the five counts for first exit. At exit j only earlier reads matter,
a required failure at j disallows the exit, and there are 2^(4-j)
unused suffixes. The one-donor polynomial is U + A z in units 32·1190.
For the first block, add 32·1190 to the constant and double the
denominator for initial mismatch. The coefficients after taking the
nth power and summing the 1,541 grouped signed corners give the joint
price and survivor count. Apply the second block to those survivors.
Thus the first two blocks are exact before upward conversion to the
grid. The donors that exit in the second block all remain dormant in
the first ring block, including the possible boundary mark.

At ring entry, track on donors, those using the maximum hazard and
those still following the seam schedule. This gives an upper bound
on both chains used to price the direct summand. A donor promoted to
the maximum hazard uses ON_P on path or MAX off path. It stays there
until the end. This covers the possible states following the first
interaction in the renewal chain. The `StepCov` edges in
`CodeWMeanChain` justify the promotions for the ordinary chain. In
the marked chain an increase of the off hazard converts blanks to
interactions. Before any off activation or mark, keep original ON_0 donors in a
separate state. Their ordinary, nonterminal no-activation word uses
the exact prefix polynomial at every count. A departure goes to
C2_0a or C2_0b, then S1_a or S1_b. Both states have zero hazard and
the entire next block is silent. At its final boundary both possible
W1 successors have zero slot-zero mark hazard. The transfer retains
these exits for that sleeping block, then promotes them to hot as
they wake. The original seam sleepers wake in the cold group.
On a mark, an off interaction or a previous non-seam cohort waking,
the calculation returns to the general hot and cold bound. The
terminal word keeps the hot upper bound for on donors. This change
reduces the load-eleven direct ratio from 43.6569 to 39.0631.

Without an interaction the other donors follow
`MeanSingleDom.b2Prob` and `MeanChain.endState`. In the first ring
block the active seam roles have schedules W2, W1_a or W1_b. W_b0 is
allowed the same upper hazard, covering the possible boundary mark.
All these and the second-block exits are in FAR within three ring
blocks. Use hW10 while the classes can still be mixed and hFAR once
all are in FAR. An increase of the hazard only adds first interactions.
For a donor with per-event probability p, retain (1-4p)^k for a blank
block of k steps and charge p for each possible step and type of first
interaction, dropping the preceding blank factors. The resulting mass
can exceed one.

The four interaction types are join, blank reset, cut and read.
After that first interaction, sample the rest of the block with the
maximum-hazard kernel. For each signed corner keep a polynomial in
the number of donors finishing on path. The zero-degree and degree-one
terms are computed from exact joint counts of the same 1,190 words.
Starting-on and newly activated donors use separate polynomials.
For up to five of each, multiply the polynomials first and sum signed
corners last, including the terminal read at slot 49. Above either
limit grant coverage and retain the exact unrestricted endpoint counts.

For a mark, expose an ordinary history for the designated donors up to
the mark. Extend it independently past the mark and keep its emissions.
An additional independent ON_P continuation from the next step
supplies the near donor's marked suffix. A far reset is silent for
the rest of this block. Force the marked coordinate, include the
extra on count, and allow both selected donors to use the maximum
hazard thereafter. This dominates the actual masks and final counts.
For two marks the Lean definition of modeCov pays one for the word.
For each u < v, add two near continuations beginning at u+1 and v+1.
The probability of finishing on starts at one and updates at each
remaining step by p ↦ p/2 + (1−p)/1024. A boundary mark has no remaining
step. Convolve the two Bernoulli laws with the unrestricted count of
ordinary survivors. Sum over the ten allowed pairs, or three in the
last block. This replaces the earlier assumption of two certain
survivors. At load 11 it lowers direct/cap from 63.3967 to 43.6569.
Bound each assignment weight by the ending group's hazard, paying
hMAX even for a donor first activated after the mark. Sum over ordered
distinct donors by how many lie in each group.

Use these same prefix bounds in the local calculation. To keep the
unprojected state space manageable, any cohort below one trillionth
of the cap (or a single grid unit) is paid in full before taking the
next step. Carry the omitted mass explicitly and multiply by 5/4
per remaining block, rounded up. The bound follows by dropping word
tests and counting ordered mark assignments at hMAX. The script checks
1 + 5·(q)₂/512² + 10·(q)₄/512⁴ ≤ 5/4 on every load. The same calculation
bounds the marked sum within a cohort of fixed first interactions,
since its individual traces have been normalized. No small positive
cohort is replaced by zero.

### Interpreting the earlier 0.92453 figure

The handoff's load-eleven figure is for a direct-only experiment in
`../worker-a-python/test_exact_seam_true_ages.py`. The script uses
floating-point arithmetic, skips small masses and replaces the first
four exit classes by a fixed 8:4:2:1 mixture. Its two alternatives put
exit 9 in S1_a or W1_b at the next boundary. The Lean `b2Prob` uses
W1_b for exit 9, W1_a for exit 0 and W1_b for exits 1 through 3.
The script also imports `tapered_ring_audit` and `gate_a_pareto_sweep`,
absent here. The historical ratio supplies no certificate for the
current direct sum, local quota or deep quota.

## Known-index bounds for local and deep gains

`quota_profiles.build` supplies the certificate shape counts, checked
against the bit generator through size eleven. Price each by the
`sizeMass` formula. For fixed donor paths, a positive gain requires the
target index to be known at all levels. Indeed `pay_step` and nonnegative
factors imply `value 0` is positive, so apply `nonzero_known` at zero.
Use `RingWindows.spread_wide` for every admissible suffix and the
one-step cardinality bound. Below level 10, a known vertex requires
both children known or cut, and distinct parents have disjoint child
pairs. Thus 2 K(i) ≤ K(i+1) + q. At levels 1 through `firstLive`,
the contradiction in `blocked_zero` works for any extra index, giving
K(i) ≤ q. In particular at load 11 we may add checkpoint 5 to the
list 16, 27, 38, 49 at an extra factor 11/64. For d fresh bits ending
at i ≥ 10, each
index has probability at most ceil(2^d / 2203) / 2^d since scaling by
the inverse final stride maps the suffix to consecutive residues.
For i < 10 the suffix is injective. Minimize the resulting product over checkpoint lists ending at 49.

The deep family is independent of the target. For local gain at i,
fix the sibling v at level i+1. This fixes the conditional donor event.
The last-bit flip determining the sibling preserves the fresh-bit bound.
For each fixed donor history optimize the checkpoint product before
and after this mandatory singleton checkpoint, sum over the possible
siblings, then cap the prefix factor at one using the tail-only bound. A zero-mass
condition has zero conditional quota. This step uses only the support
of a positive gain, discarding its word magnitude. A sharper proof needs to
price the word factors on the already covered prefix as well. The paid part of the
load-eleven `Window` decomposition alone cannot replace the deep charge
while its remainder is open.

## Conditional bounds after an assignment

Fix the target. Let H(l) bound the expected product of full block payoffs
with full masks and starting slot **strictly greater** than l, for every
choice of donor histories through layer l. Only later donor bits are
averaged. The restriction l ≥ 10 keeps the calculation inside the ring.
One can drop any initial blocks at cost one, so optimize over a first
retained block starting at s > l. For a specified index at layer t > l
the conditional probability is at most 2^(-min(11,t-l)), by fixing all
bits except the last min(11,t-l) fresh bits.

* If no sibling in this block is extra, all masks are direct. Drop
  this condition when averaging the direct payoff. This payoff depends
  only on donors through e = min(s+5,49). The conditional continuation
  costs at most H(e). This discards the block starting exactly at e.
* Otherwise apply `deep_or_short` to an extra sibling at t. A short
  certificate of height k uses its last label at t+k-1. Count these
  by differencing successive depth limits, including the two-label
  height-one case. A deep certificate anywhere from s+1 through 39
  consumes ten layers. Charge it once per possible root. For n labels
  the distinct payers give a factor (q)ₙ times the nth power of the
  fresh bound at the root. Discard the tested block and resume at H
  of the last label. Products on skipped blocks cost at most one.

Both branches condition only on the donor bits exposed up to the
resumption layer. The extra event itself need never be decided at that
layer. Its replacement by a particular certificate is measurable there.
Minimize with one and round H upwards on the 2^-200 grid.

### Direct block after a gap

Normalize the donor offset z by the preceding stride. At one step with
donor bit b and target bit a the offset becomes 2z+b-a modulo 2203.
A donor already on at s has probability at most 2^(-min(11,s-l)).
While on, a fair stay reads and an exit masks. An off donor can first
join, read or mask at slot j. Each event requires a specific off index
and one fresh bit, so its mass is at most 2^(-1-min(11,j-l)). Ignore
any restriction on the previous off history in each such estimate.
A join continues on with no immediate emission. After a mask the offset
is ±1, and after an off read it is ±2. Neither can produce another
interaction in the rest of the five-slot block. Indeed, each subsequent
step doubles the offset and adds at most one in magnitude, keeping it
nonzero and too small to wrap or touch a half-ring neighbor.

Give each possible nonempty trace its upper mass and put the balance on
silence. This dominates every actual one-donor distribution by turning
some silent histories into active ones. Use cost one if the balance
would be negative. These replacements are independent by donor.
The same signed corners as above, now with the joint word counts raised
to the qth power after averaging one trace, give the direct price.
At slot 49 only an on donor reads. As a check, for one donor and
g = min(11,s-l) ≥ 2 the last block costs 1/(1190·2^(g+4)).
An earlier block costs (1/1190 + P)/2^(g+5), where P is the fraction
of ordered word pairs with the first four target digits covered.

### Applying the continuation

A local assignment starting at t = i+1 ends at i+k for a certificate
of height k. Retain any whole prefix of s ≤ i slots ending before i.
Its masks are direct plus both-direct. The direct calculation above
stopped at s gives a prefix bill and exposes donor indices only through
layer s. Charge n distinct assignments at the fresh bound for t-s and
apply H(i+k). Optimize s separately for every size. At i < 9, all labels
are exposed by layer 18, so use the original mass estimate times H(18).
A deep assignment starting at t permits H(t+9). Take the minimum with
the original known-index estimate separately per local layer or deep
start. The two estimates may involve the same bits and are never
multiplied. In particular this does not bound the load-eleven residual
within the remaining 141 / 10^39 budget.

## Small-count checks

Run `python3 -B research/worker-a-lean/checks/mean_age_check.py` to
compare the hazard constants and silent transitions with `CodeWMeanChain`.
The script independently expands the first bit for q up to nine and
checks the ordinary and terminal activation bounds through five donors
against the history enumeration. A separate one-mark check uses all
1,190² ordered word pairs and enumerates the remaining single-donor
steps after the mark.

## Consecutive direct blocks after an exposure

The restart calculation now examines every contiguous segment of
complete blocks starting at s > l. The one-block option above remains
available. If the segment has an extra sibling, take the first such t.
Every full block of the segment ending at d < t has only direct masks.
Use any such prefix and the fresh bound from d to t to pay a short
certificate. A deep certificate may have a later root, so its whole
union is charged without this discount. If there are no extras, pay the
joint direct segment followed by H at its endpoint.

For an initial on set of size a charge 2^(-a min(11,s-l)) per choice
of labels. For each off donor retain the first useful contact (join,
read or cut) of each block. Before its first contact the point mass is
bounded by fixing all but the last min(11,j-l) bits. After departure
or a shared read use the displacement ±1 or ±2. With d ≤ 8 intervening
bits the absolute displacement is at least one and at most
3·2^d−1 < 1101, excluding both half-ring neighbors. For d ≥ 9 retain
the last nine fresh bits. Each contact also costs a fair bit. No second
off contact is possible within a block, even after a join and departure.
Silent off stretches have weight one. These are joint trace bounds
obtained by dropping restrictions between contacts. They make no
independence assumption conditional on silence.

The matrix uses the signed corners with these cooled traces, grouped
by the number of donors ending on. Larger activation counts use the
unrestricted endpoint distribution. Products and ceilings occur after
inclusion-exclusion, preserving nonnegativity. Each block uses fresh
donor words. The minimum across segment lengths improved the local
charge at load 4 by about 3.04%. The other 29 totals are unchanged,
including load 11. The costly union over first extras remains.

## First activation at the seam

The new estimate distinguishes the six departure classes from the
initial bit through the end of the first word. For a corner of the
prefix word test let a be the survival weight and b the sum of the
six exit weights bᵢ, including 32·1190 for the opposite initial bit.
To count one specified type of interacting donor among q−n exits,
replace b^(q−n) in the binomial coefficient by
(q−n) bᵢ b^(q−n−1). Sum over signed corners only after forming the
product. This retains the dependence of the exit counts on the word
test. For each survivor count the program checks nonnegativity and
the sum of these six derivatives against the ordinary prefix kernel.

Apply the exact second-prefix word test to the n remaining labels.
At the first ring block the singleton term uses W2, W1_a, W1_b,
W1_b, W1_b or zero in order of exit. The five slot weights in each
schedule are the upper entries from CodeWMeanChain. The boundary mark
on W_b0 is still covered by the separate mark charge. No other label
is charged the selected donor's schedule. The ordinary and one-mark
kernels use the joint depth words and the same weighted slot mixture.
The two-mark term uses that mixture for its final on count.

The new estimate drops the other blank restrictions in this block.
For two or more active labels it still uses the uniform WARM rate.
Subsequent blocks still use the earlier hot and cold groups. The new
estimate improves 17 direct bounds. See [the display](audit/mean_all30.log)
and [exact ratios](audit/mean_all30.json). All 30 full rows remain open.

## Multi-block restrictions of local and deep profiles

Run `python3 -B checks/mean_word_rows.py --write` after the main gate.
For each load the [exact table](audit/mean_word_rows.json) bounds the
two parts restricted to histories with at least k single-word blocks,
for k from 0 to 10. These restrictions are nested. Do not add them.

Use the left endpoint in MeanMarginal.gain for a local term, and
firstLive for the deep term. Each difference is at most its left
value, which vanishes off the known-index screen. On the screen it
is at most 1190^(−k) by MeanOneWord.value_le_words. This factor
therefore multiplies the corresponding screen mass without any
assumption of independence. For local terms keep the screen of each
sibling layer separately. The case k=0 also checks the unrestricted
bounds in the main gate against both screen sums.

The [summary](audit/mean_word_rows.log) gives k=4 and the least k
at which this estimate for the restricted local plus deep contribution
fits the cap before direct costs. At load 11 the k=4 deep term fits
36/10^39, while the k=4 local upper bound is still 2.316e12 times
the cap. The sum first fits at k=9. Dropping the fewer-word terms
would invalidate the gate. The full rows in mean_all30.json retain them.

## Second and third ring blocks

The current check also uses W1_a, W1_b and W2 after the first ring
block. For a single cold activation without hot activations, sum all
five slots of each possible schedule against the full correlated word
kernel before taking an entrywise maximum. The W2 schedule covers
W2L and FAR. In the following block all surviving cold schedules are
bounded by W2, so the same kernel works for several cold activations.
On these two blocks drop all exclusions on untouched cold labels.
Simultaneous hot and cold activations retain a uniform upper bound.
A hot departure can still enter MAX in the Lean transition.

The [new run](audit/mean_all30.log) gives 25.4493 times the direct
cap at load eleven. Every [exact row](audit/mean_all30.json) includes
the eleven nested word restrictions from the RingWindows calculation,
intersected with the unconditional bound by taking the lesser estimate.
The unconditional local and deep charges still include fewer-word cases.

## Reference calculation and conditional exit law

The [reference run](audit/mean_true_ages_reference.log) used the
unchanged worker-a-python/test_exact_seam_true_ages.py and its Python
dependencies from research/shrincs-frameup-04 at 2ce0360c, with one
OpenBLAS thread. It reproduces 0.92453 at load eleven for the W1_b
variant and 0.92649 for the other variant. Those figures use floating
point, cutoffs on small masses and a projection of the donor states.
The transition products there also do not evaluate the separate
ringCombBothDirectExact term in MeanQuota.quotaBound.

Run `python3 -B checks/mean_seam_audit.py --write` to reproduce the
[exact comparison](audit/mean_seam_audit.json). Fix a labelled donor
and restrict its departure to slots 0 through 3. Under the uniform
path law its four probabilities are 8/15, 4/15, 2/15 and 1/15. The
reference uses these coefficients in T_c_avg. After weighting by both
covered prefix words, the corresponding probabilities at load eleven
are approximately 0.488674, 0.265941, 0.153865 and 0.091520.

For every first-block survivor count n, use the derivative of the
joint prefix word polynomial to mark one exit. Multiply by the second
word probability for n donors and sum before normalizing. The factor
q for the choice of the distinguished donor cancels. The two laws
differ for each of the thirty loads. This discrepancy alone does not
determine the sign of the error in a final row price. Using that
mixture as an upper estimate needs an additional comparison argument.
