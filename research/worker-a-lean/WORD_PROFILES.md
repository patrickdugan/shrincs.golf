# Depth words under path conditioning

## Reproduce the checks

From research/worker-a-lean, run the commands in order. The phase
calculation supplies the direct water rows. The ranked mean calculation
regenerates polynomial kernels from source. An open gate writes its
report and exits with status one.

```sh
python3 -B checks/word_profiles.py
python3 -B checks/mean_rank.py
python3 -B checks/mean_pinned.py --write
python3 -B checks/mean_pinned_check.py --write
python3 -B checks/mean_profile_screen.py --write
python3 -B checks/mask_kernel.py
python3 -B checks/mask_counts.py --write
python3 -B checks/mean_all30.py --write
python3 -B checks/mask_audit.py --write
python3 -B checks/water_bin_dp.py --direct-only --write
python3 -B checks/water_word_rays.py --write
python3 -B checks/water_caps.py --write
python3 -B checks/ray_grant_check.py
python3 -B checks/leaf_witness.py
python3 -B checks/leaf_bridge.py
python3 -B checks/leaf_gate.py
python3 -B checks/gate_bridge.py
python3 -B checks/coverage_transfer.py --check --write
python3 -B checks/virtual_height.py
python3 -B checks/activation_bridge.py
python3 -B checks/activation_check.py
python3 -B checks/activation_sites.py
python3 -B checks/activation_transfer.py --write
python3 -B checks/completion_floor.py
python3 -B checks/joint_rooms.py --write
```

The [fraction table](audit/joint_ratios.csv) gives the exact numerator
and denominator of every reported upper ratio. The [mask audit](MASK_COUNTS.md)
explains the joint contact bound and why the reader sets matter.

The [exact joint report](audit/joint_rooms.json) contains all thirty
mean ratios, all thirty coverage ratios, and all thirty-two
water contributions for each calculation. The [log](audit/joint_rooms.log)
shows rounded values. The [direct coverage calculation](MEAN_PINNED.md)
has thirty upper estimates below their caps. The full mean table and
the water rooms remain open.

## Why two active readers can miss a mask

For a fixed list of paths, the known indices, masks and reader sets
are deterministic. For one block, multiply the joint CDF of each
donor on precisely the coordinates it reads, together with the
deterministic mask CDF. Take five finite differences to obtain the
rank law. A donor used twice in a block has only one word. The ten
blocks have independent word draws. Distinct targets share the same
word draws, so the product of their separate expectations is generally
unjustified. The fixed-path pair test uses Cauchy-Schwarz on the
two conditional second moments in each block.

The [exact example](audit/word_profiles.log) uses target zero. Its
eleven donors, written as integers with the first bit most significant,
are zero, the eight values 2^(48-i) for i in 5 through 14 except 9
and 10, and the two witnesses 1102·2^39 and 1103·2^39 + 2^38.
The sibling at layer ten has index one. Neither witness visits it.
Their other children supply indices two and three, so it is known.
The first witness also visits index one at layer eleven. This masks
the next slot directly.

Keep all nine other donors, mask slot nine and add both witnesses
as readers throughout blocks one and two. This gives only 0.917127
of the actual conditional mean, rounded to six decimals. The actual
second block has every slot masked. The replacement still requires a
digit test at slot ten. The example disproves a pointwise upper bound
for this replacement. It does not preclude a different averaged
coupling that pays for the additional masks.

## Aggregate word and endpoint bounds

For each block, enlarge the reader sets on all unmasked coordinates
to all q donors. At the terminal slot a donor must occupy the target
endpoint. Take a union over its possible labels, and inside each term
use that label alone at the terminal coordinate. The remaining four
coordinates may still use that same word. Exchangeability makes the
exact conditional upper factor depend only on the number of masks.
The [screen check](audit/mean_profile_screen.json) maximizes the product
of all ten factors at each mask count by finite convolution. Thirty-three
small cases also agree with direct CDF differences.

The unrestricted endpoint at forty-nine masks is about 0.578062 per
terminal occupant. The current calculation integrates the full sequence
of fifty profile values against joint upper tails. It also retains the
earlier unrestricted comparison because of upward rounding.

After fixing donor paths, target bits after a prescribed prefix are
independent fair bits. At each later checkpoint with d new bits the
mass of one prescribed residue is at most ceil(2^d/2203)/2^d. Use
RingWindows counts at intermediate checkpoints. At the terminal
checkpoint sum over q labels including repetitions. Do not truncate
this sum to one before applying the terminal word factor. The mean
calculation uses this bound for deep certificates and for local
certificates fixing a sibling, including after a direct prefix.

## Two targets and virtual siblings

The [ray calculation](audit/water_word_rays.json) retains a common
prefix through the split and prices the two suffixes separately.
For each possible first virtual sibling it charges both rays, including
the possibility of one label serving both. A tested direct prefix
ends before the first ray. Its exact rank polynomial is integrated
before applying the witness charge. All suffix word costs are bounded
by the conditional mask envelope above. The calculation sums over
possible first virtual siblings. It does not assume that later siblings
remain direct.

For an early split use the inequality min(c,u) min(c,v) ≤ c √(uv).
Apply Cauchy-Schwarz to the shared depth words. For each terminal
multiplicity n use √n ≤ n. Once both split bits are fixed and opposite,
the two sets of subsequent target bits are independent given the
donor paths. The shared prefix pays once. For a witness after the
split use the two possible orientations and take a square root of the
direct prefix estimate when it applies to just one side. The report
contains 46 contributions per load. Late pairs retain the diagonal
comparison in WATER_BIN.md.

The raw word-weighted estimates and the older independent comparison
via the mean and positive-partner counts are both included in the
joint report. The latter still gives the smaller total. None of these
upper estimates shows a violation by the actual experiment.

## Checking the three-block grant

[ray_grant_check.py](checks/ray_grant_check.py) tests one term of the
suggested two-ray bound. Fix the target and two labelled donors. For
the sibling at slot 34 require the left hit at layer 35 and the right
hit at 40. Give full ranks to the three blocks covering slots 30–44.
For all other slots impose direct word coverage. The resulting charge
already exceeds the entire cap at loads 4 and 11.

The lower calculation retires each of the other q−2 paths at its
first binary mismatch through slot 29, retaining the exit mask.
The signed corner calculation is checked against the unmarked native
kernel. The two ray positions each have at least floor(2^d/2203)
preimages on d bits, with d equal to 36 and 41 respectively. From
every layer-30 endpoint there are at least 14 of the 32,768 suffixes
that reach the target at layer 45. A designated path can then stay for
all four bits and supply an identical last word at cost 1/(16·1190).
This yields lower ratios 5.09396 and 1.08305, rounded down.

Requiring an unoccupied sibling and first hits still gives lower
ratios 5.28460 and 2.56784 using disjoint choices of the unique
layer-45 match. These are lower bounds for the relaxed charge alone.
The two rays do not force the other descendants to be supplied. A
certificate retaining those extra tests or an exact virtual-count
restriction may give a smaller charge.

## Exact failed sets and completion depths

[coverage_transfer.json](audit/coverage_transfer.json) gives 48 slot
prices per load. Sibling 49 is terminal and coordinate 50 is a read.
For each eligible slot the file records the ten completion bounds, the
nonempty frontier bound and a joint bound allowing earlier truncation.
Use the smaller of the joint estimate and the sum of the separate
bounds. An unfinished frontier must still fit the known-site bound
at its actual stopping layer. At the terminal it must be empty.

For a single target, simultaneous certificates use the disjoint outer
children checked by leaf_witness.outer_geometry. The near parent can
already supply a direct action. In the example in leaf_return it also
masks slot 29. Charging two unconditional independent hits for that
sibling would require a new argument. The immediate outer obligation
uses one site and contributes one mask at the requested coordinate.
The donor keeps all its direct actions in the age recursion.

For a witness at layer j and relative depth k use potential p(j,k).
The recurrence in timed_bridges starts at layer 48, where a donor
cannot have a later direct action. If a later action is possible after
g bits, require p(j,k) atom(g) ≤ 15/32768. If another witness is
possible, require p(j,k) atom(g) ≤ p(j+g,h) w(j+g,h) for its depth h.
The backward pass establishes feasibility using the old uniform prices.
The forward pass takes the maximal incoming requirement divided by the
new potential. Along a donor segment all intermediate potentials cancel.
A segment ending without an action can discard its last potential since
it is at most one. No independence between that segment and its suffix
is assumed.

For each starting count, activation count, pin and outgoing count,
let C(S) count target words covered after granting exactly S. If H(F)
counts the words whose directly failed coordinates are exactly F, then
C(S) = ∑_{F ⊆ S} H(F). A word failing an ineligible coordinate never
contributes. Integer subset inversion recovers H before outward rounding.
The transfer evaluates ∑ H(F) ∏_{i ∈ F} w(i). Within a block and across
all ten blocks each required mask pays its own factor. At common price
1/B the product for m masks is B^(-m). The former four buckets also
weighted masks before grouping. The active computation no longer reads
coverage_prior.json or uses the exponential debt tilt.

The marked estimate bounds the rank on histories with at least one
virtual sibling. Split at the first such block. On directly successful
words in that block union-bound one mark by min(1,∑ w(i)). On the
other words charge every failed coordinate. Earlier blocks pay direct
rank and later blocks pay the entire transfer. The word kernels retain
every active count through 80. All thirty unmarked endpoints must
equal the independent pinned report.
The native loop rounds positive arithmetic upward to dyadic rationals.
The independent Fraction check compares zero, 1/8 and the gated
weights at load 4. It also repeats a load to test table reuse.

## Which immediate contacts emit an action?

The [exhaustive check](audit/leaf_gate.log) shifts the target to zero.
The two near parents 1102 and 1101 have children {1,2} and {-1,0}
modulo 2203. For a positive sibling the target/donor bits 00, 01, 10,
11 give mask, read, join, target cut respectively. For a negative
sibling the order reverses. In a target cut the donor's other child is
the target. There is no off-path emission. At slot 9 each sign admits
both absolute parents in 946 of its 1024 prefixes, neither in 77 and
only the outer parent in one. The logged four-donor example has a
virtual grant at 9, no off action at 10 and a positive change in mean.

The single outer charge requires a next-slot action. Without one, an
immediate pair must pay for two distinct occupied parents, including
the silent cut. If only the outer parent is present, the inner child
must be virtual. Follow its outer half with one fewer label. If the
outer parent is absent, follow the original outer frontier. A completed
outer frontier at depth d uses at least d distinct witnesses by the
run-count inequality in leaf_witness.py. An unfinished frontier has
its own bound and need not have that many hits. At loads 8 and 11
the unfinished bound reaches one in 26 and 33 slots respectively.
All these tests use the same timed potentials as the direct suffix.

For each failed coordinate use off + (on - off) I, where I records
an action in the following slot. The last such indicator of a full
block becomes a requirement on the first slot of its successor.
At degree up to eight, joint inversion in the allowed action and
granted coordinate sets retains the action mask. A single activation
is pinned exactly at every degree. For larger unpinned multiple
activations the nonnegative expansion requiring r distinct slots
uses the smaller of the failed-set mass and (j)_r/t^r. The latter
counts injections from r slots to j uniform activation labels in a
word of length t. This bound does not factor the word and action laws.

## Conditioning on the total number of actions

The [activation table](audit/activation_transfer.json) refines loads
2 through 11. Partition labelled histories by the number A of positive
off actions. In the last bucket A ≥ min(16,2q), allow all q labels to
have acted twice. The transfer adds activation counts across every
block, including the final one, and only then selects the desired
coefficient. All higher coefficients remain in the last bucket.
Within a bucket each donor is silent, acts once or acts repeatedly.
A silent donor starts its off segment at distance at most one and
owes no return. A singleton can start at distance two only after
its action, so it cannot also owe a return on that segment. A repeated
donor may have both. The backward and forward potential checks above
apply simultaneously to every selected date on each such segment.

For a fixed assignment of these classes, all site weights have the
same label order. For m distinct required sites use the falling
factorial (q)ₘ times the product of the column means. To see the
inequality, expand each column in nonnegative increments of its
superlevel sets. These sets are nested. Order their sizes sᵢ from
smallest to largest starting at i = 0. There are at most
∏ max(0,sᵢ−i) injections, bounded by (q)ₘ ∏ (sᵢ/q). The transfer
maximizes each column mean over r repeaters and at most
min(q−r,A−2r) singletons. This argument operates within a root.
Across roots the same label may recur, so the common segment
potentials and the distinct simultaneous site checks are essential.

For q ≤ 10, [virtual_height.py](checks/virtual_height.py) bounds the
actual height before dropping the inner child. If a virtual subtree
has height at least q, take a deepest branch and descend to height
exactly q. At each level the occupied alternate parents are distinct.
The complete descendant intervals admit no reuse of a donor between
these q levels, as checked over all binary continuations modulo 2203.
Earlier binary dates can only remove possible hits. If n required
nodes leave n′ on the next level, the run count gives at least
1+n−n′ hits. Summing from one to zero requires q+1 donors.
Thus no level k ≥ q−1 needs a witness. The disjointness test fails
for eleven levels and the previous unfinished bound is retained there.

At load eight [activation_sites.py](checks/activation_sites.py) counts
injections by the three remaining class sizes, restoring no selected
donor within a root. It also holds back the n on labels and j positive
off labels of the current block through relative depth three. From
the start of the block to the last such site there are at most eight
bits. Even from distance two the maximum displacement is 767, less
than the required 1086. In the opposite order there are at most four
bits from a selected witness to an action in this block, too few to
reach a near parent. At equal dates the tested outer positions exclude
both near parents. The extra near test is used only on a silent slot.
At depth four the withheld donors become eligible again. The near
cut and the middle boundary of the next pair have radii zero and two
respectively. The recurrence separately sums neither, either or both
of the two boundary hits, preserving the remaining labels in each case.

## Gate status

The [floor calculation](audit/completion_floor.log) restricts the
transfer to histories with no off activations. At load four the
historical 15.4243 caps fall to 0.1206 with the single outer gate,
0.1253 including target cuts and 0.1632 with every silent branch.
The activation refinement costs 0.1232 caps on the quiet histories.
The independent [Fraction recurrence](audit/activation_check.log)
gives 0.9649899930 across all buckets, against an outward endpoint
of 0.9649902217 or less. Load eight costs 1.42789008 caps, including
0.01230057 for its zero-action bucket. At eleven
the quiet coefficient alone still exceeds 10^11 caps. At sixteen
even the pinned direct mean costs over 5.83 pair rooms under the
late partner envelope. These are estimates of upper bounds.

One of thirty coverage bounds clears its cap. The renewal part of
Lean rowPrice alone has an upper estimate of 7.0377651 caps at four,
before the separate split terms. None of the thirty rowPrice bounds
clears its cap. The Water path and pair totals are approximately
9.42715×10^21 and 7.29354×10^24 rooms respectively. The exact fractions
for all rows and both sums are in [joint_ratios.csv](audit/joint_ratios.csv).

For each early split and fixed donor history, form the two sets of
positive suffixes under the same prefix. Let L,R be their sizes and
X,Y their sums of clipped full ten-word ranks. Both orientations cost
2XY ≤ c sqrt(LR) (X+Y), where c is the cutoff. Bound sqrt(LR) by the
individual support bound and half the parent's support bound. Summing
X+Y over prefixes recovers the full path sum. This argument preserves
both suffixes until applying the inequality, then bounds the sum by
the single-target transfer. It does not compute the exact joint
two-target transition kernel. The report records the 46 separate
bounds before the additional all-splits minimum for loads 4 through 32.
