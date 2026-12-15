# Counting virtual masks along a single target

The current default and exact results are described in [WORD_PROFILES.md](WORD_PROFILES.md).

Fix the entire target before sampling q independent donors. Let V count
siblings that are known but unvisited. There are at most 48 because the
last sibling is terminal. For q = 1 there are none, by downward induction
since a single occupied parent supplies just its own pair of children.

## A simultaneous charge

Take each virtual sibling at layer i and follow its descendants for
min(10,49−i) steps. Each required vertex is virtual. A child supplied by
a different occupied parent costs one witness. Any remaining child is
known and unvisited, so it enters the next required set. Parent pairs
are disjoint in the binary prefix. In the ring the two parents sharing
a child differ by ±1/2 modulo 2203. All the descendants at distance d
lie in a cyclic interval of length 2^d and are distinct for d ≤ 10.

Give the root 1024 units, halving the weight at every split. A witness
at distance r pays 1024/2^(r+1) per supplied child. If the expansion
ends at 49 no debt remains, since all terminal known nodes are visited.
Otherwise there are at most K = max(sites(q)) remaining known nodes,
each of weight one, by the RingWindows size bound in water_windows.py.
Thus each virtual sibling requires at least 1024−K units.

At any one layer j, all active sibling subtrees are disjoint within
the last ten binary steps of the target. The parent at offset t from
the target can occur in at most one such subtree. Its cyclic distance
is at most 2^(r+1)−1, and t cannot be zero. Hence part(t) upper bounds
the per-child cost. A donor at offset x supplies at most one child at
each of the two parents x±1/2. Sum over all donor labels and layers
10 through 48 to obtain

    (1024−K) V ≤ sum score(x).

## Exponential moments

For a single donor expand the product of the factors
2^(r score(x)/1024) as products of one plus a nonnegative increment.
Group nonempty products by last selected date and position. The first
position has point mass at most ceil(2^(j+1)/2203)/2^(j+1). For a gap
d ≤ 10, the new offset equals 2^d times the old offset plus the
difference of two d-bit suffixes. Each possible endpoint has at most
one preimage. The cyclic interval in move includes all possible
differences for any target. For larger gaps use the unconditional
atom bound on d fresh bits. There is no conditioning on avoidance of
other contacts. Independence across donors raises the resulting moment
to the qth power. Markov's inequality gives tail(q,k).

Run `python3 -B checks/water_virtual_tail.py` for the geometry,
transition, monotonicity and all-load checks. The [log](audit/water_virtual_tail.log)
reports probabilities of mask counts. Neither room is tested by these
probabilities alone.

## Historical ten-block calculation

For the older calculation run `cd checks && python3 -B -c "import water_bin_dp as w; w.archived_tail_check()"` on a 64-bit Linux system with
NumPy, g++ and GMP development headers. The [log](audit/water_bin_dp.log)
reports ratios, so 1 is the entire available room. Decisions use exact
integers and fractions, including the comparison after summing the load
weights. Decimal displays are for scale. The program returns 1 when
the estimates leave either room open. The lines from importing water.py
check the fixed charges and the integer root brackets.

### Direct histories

Fix a target before choosing independent donors. In units where a ring
step sends z to 2z + donor bit − target bit, the root match count is
binomial with parameter 1/2. Before the ring a departing donor cannot
return. A match reads on a stay and masks on departure. A donor staying
to the seam therefore has unconditioned probability 1/2048. In the ring,
an off donor can first join without emitting, read or mask. Each requires
a particular half-ring neighbor and a fair bit. Ignore any restriction
of silence before that event. A mask leaves displacement of magnitude
one and an off read leaves displacement of magnitude two.

After d fresh bits from a nonzero displacement of magnitude r the
absolute unreduced displacement is at most (r+1)·2^d−1 and at least one.
A contact is impossible below 1101. Otherwise each residue has at most
ceil(2^d/2203) preimages. Thus the scaled atom for r=1 vanishes at ages
0 through 9, is 32 at 10, 16 at 11 through 14 and at most 15 from 15
onward, in units of 1/32768. For r=2 include 64 at age 9. These bounds
price successive **positive** contacts by dropping exclusions on the
bits between them. A conditional density after observing a long series
of misses could be larger.

At most one off activation can occur within a block. Keep three blocks
of flags for possible departures and shared reads, and take the largest
atom over compatible positions and the root. Older resets have at least
15 fresh bits. This loses the individual ages of the donors. The on
count is rounded up within the listed groups and q potential off donors
are allowed in addition. Extra on donors give independent word draws
and can only increase a coordinate. Extra off donors can follow the
unit-weight silent trajectory. After each block the next count need
only dominate the real count, which never exceeds q. A new block uses
fresh independent words. For the estimates at a smaller load add
independent donors to reach the endpoint of the group. The actual
direct masks and reads only increase. The virtual masks used in this
comparison remain those of the smaller sample.

### Depth words and virtual siblings

At each of 48 eligible coordinates independently **sum** two terms in
the CDF. The first uses just the direct history. The second inserts a
full mask, at weight 1/64. There is no such term at the terminal sibling
or at the final read. All five coordinates use one joint donor word
chosen from the 1,190 allowed words. Multiply the five-dimensional CDFs
of the donors before taking finite differences. Convert the resulting
maximum vector to a count of covered words and then a bin. A zero count
can be discarded. Across blocks convolve these distributions into 3,261
bins. The packed integer products use 480 bits per coefficient and
upward rounding to multiples of 2^(-200). Rounding to a log bin only
occurs after the signed differences within a block.

Let T(j) be the cumulative weighted mass through bin j. A real history
with V virtual masks appears among the summands at weight at least
64^(-V). For any k the probability of a positive rank in bins through j
is therefore bounded by

    64^k T(j) + Pr[V > k].

For the second summand take the cheaper of the moment bound and the
union over single virtual siblings. Before the ring, a virtual sibling
requires a specific virtual descendant at the seam. The known-index
screen also bounds the positive-rank probability and its intersection
with the tail event. Minimize over k and integrate the resulting bounds
against the exact jumps of excess and of squared clipped price.
No independence between the virtual masks and direct contacts is used.

### Shared histories

Write U for the clipped single-target bin price divided by 1190^10.
For early pairs use 2 U(x) U(y) ≤ U(x)^2 + U(y)^2 on pairs with both
prices positive. For each fixed donor history the fraction of possible
positive partners is at most screen(q). For a diagonal pair there is
one partner among 2^50. For the 15 other late partners, the last
joint bin rounds up by a factor at most 21/20 since 2·20^16 ≤ 21^16.
If one endpoint saturates, its square pays the clipped pair. Otherwise
use the sum of both squares. This bounds the pair contribution by

    E[U²] · (screen(q) + (1 + 2·15·21/20)/2^50).

The same-history condition matters. Squaring the unconditional
single-target mean would omit the correlation. The screen here loses
information about the split layer and individual shared words.

## Result

The uniform check is **OPEN**. The aggregate estimates use about
9.85·10^26 path rooms and 9.82·10^29 pair rooms. These upper estimates
are weaker than the previous age test despite retaining ten blocks.
They do not establish a violation of either inequality. In particular,
the upper endpoint for each group can overwhelm the smaller loads.

For a diagnostic, set the bonus to zero using `transfer(11,0)`.
The unweighted excess divided by 1190^10 is already about 4.699·10^(-33)
or 37.49 path rooms after weighting. This diagnostic omits virtual
masks entirely. With bonus 64 the tilted excess costs 549.73 rooms
before paying the tail and removing the tilt. The full estimate at 11
is 2.56·10^22 rooms. Most of the loss thus occurs when treating the
count of virtual siblings separately from the direct contact history.
The 2^(-200) grid also loses precision when multiplied by large powers
of 64. A joint charge for the witnesses and the emitted word coordinates
is still needed. Neither hp nor hs follows.

### Sensitivity to donor counts

For any load, `transfer(q, z, exact_counts=True)` retains every outgoing
on count through q and uses exactly q−n possible off donors at input n.
This keeps the same three-block age flags and the same 3,261 bins.
At load 11 the direct-only diagnostic decreases from 37.49 to 6.788
path rooms. The diagonal estimate alone is still 2.896 pair rooms.
This demonstrates another source of loss independent of virtual masks.
The full all-load log above uses grouped counts throughout.

To reproduce the sensitivity test from the checks directory, run

```sh
python3 -B - <<'PY'
from water_bin_dp import transfer, path, cut, weight, R, N, S, P_ROOM, S_ROOM
q = 11
w = transfer(q, 0, exact_counts=True)
x = sum(n*max(path[j]-cut,0) for j,n in enumerate(w))
y = sum(n*min(path[j],cut)**2 for j,n in enumerate(w))
print(float(weight(q)*x/(S*R**10*P_ROOM)))
print(float(weight(q)*y/(S*R**20*N*S_ROOM)))
PY
```

## Separated direct cohorts

Run `python3 -B checks/water_cohorts.py --write` from this directory.
[Exact fractions](audit/water_cohorts.json) and [rounded displays](audit/water_cohorts.log)
cover the direct path excess and the same-target diagonal alone. Load 1
has already been accounted for in the room definitions. The two sums are
6.01118 and 3.69789 times the rooms. These upper estimates leave the
gate open even before considering virtual siblings and different targets.

At a block boundary the state records on labels, departures one and two
blocks ago, and an upper count for departures three blocks ago. The
initial mismatch is a departure in slot −1. The first two blocks have no
off contacts. The youngest exits are dormant. For a two-block exit the
largest possible atom in units of 1/32768 is 32, or 64 if the exit could
have been an off read. At three blocks use 32 and after that use 15.
These maxima still forget the individual slots within the recent cohorts.
Through load 12 at most min(interactions, exits) can be new off reads.
For larger loads retain that possibility on all recent ring exits.

For n on labels and j interacting off labels with k on at the end, there
are exactly n+j−k exits. The previous dormant cohort is unchanged. Of the
two-block exits at most min(previous size, q−n−j−dormant) can survive.
Overcounting the three-block exits only promotes cooled labels to a higher
rate, with the same subsequent evolution. Choose interacting labels by
the coefficients of the product of (1 + 3 t h X / 65536), one factor per
eligible donor at its own rate h for t slots. The selected kernel averages
over the 3 t choices of slot and action independently per label. Exclusions
before a positive contact are dropped.

For t = power/8 and b a 1/32-bit bin, weight each block by 2^(−bt/32).
This evaluates a moment of the ten-block bin distribution. For a normalized
product r and cutoff c, use (r−c)₊ ≤ (t−1)^(t−1) r^t c^(1−t)/t^t
and min(r,c)^2 ≤ r^t c^(2−t). The first follows by maximizing (r−c)/r^t.
Use the minimum of the separately valid estimates for each payoff.
All rounding is upward on a 200-bit grid. Any group dropped before the
next block is charged its whole weight since the remaining factors are
at most one on the actual histories. No conclusion about the full pair
or virtual contribution follows from these moments.

## Historical calculation with virtual marks and partner splits

Run `python3 -B checks/water_marked.py --precompute --write` from this
directory. Precomputation uses three threads to prepare the integer word
kernels. Omitting the flag builds the same tables as needed. Exit 1 means
at least one sum is open. The [exact fractions](audit/water_marked.json)
are per-load contributions to each room. The [log](audit/water_marked.log)
also reports the diagonal part of the pair column. Load 1 is reserved.
The current direct-only calculation is described in WATER_PHASE.md.

### Charging marks on the same donor paths

Let H be the sum of the witness scores in the simultaneous charge above.
For every realization with V virtual siblings, 4 H ≥ 4 (1024−K) V.
For each load the script checks 6^1024 ≤ 2^(4 (1024−K)). Consequently
the product 2^(4 H/1024) 6^(−V) is at least one. Expand the optional
mask terms of weight 1/6 at each eligible coordinate in the word CDF.
Among these terms is the actual set of virtual siblings. Its weighted
mass covers that history once the score factors are included. The
expansion also counts many other masks. There is no independence claim
for the witness events. No standalone tail probability enters the sum.

To charge the score factors, start an off segment at displacement of
magnitude 1 or 2. Reflection permits both signs. At fresh age d expand
the product of earlier factors as products of one plus nonnegative
increments. Classify a nonempty product by its last increment. The
unweighted atom at each destination is bounded by the interval of
possible suffix differences through ten fresh bits, and by the residue
count thereafter. Add the propagated increments by the same rule.
Multiply the resulting masses by the current increment to obtain
the new terms. This is the calculation in `intervals`. It also applies
before the ring by reducing the binary offsets modulo 2203 and granting
extra nonnegative increments. On-target positions have zero score.

For every age the sum with no required endpoint is at most
(1034/1000)^(d+1), checked directly. Divide the weighted atoms at a
required half-ring neighbor by that same power. The resulting upper
rates in units of 1/32768 are 57 for old exits, 92 for recent radius-one
exits and 190 when a recent off read is possible. These are weighted
coefficients. The underlying unweighted cooled rate remains 15.
Slot counts for successive segments are disjoint. Each next contact
requires the neighbor before its new independent bit. Ignore all
exclusions between contacts, and reset after the step. Charge at most
49 slots per donor, rounding the final growth factor upward. The
transfer retains the sleeping and recent counts from the direct run
and takes the 13/8 moment of the ten word bins. Pruned groups pay the
full remaining activation and optional-mask sums.

### Shared history of unequal partners

Fix all donor paths and words. If two positive targets first differ
at bit h in 1 through 45, the child opposite the first target is known
because the second target is positive. Thus slot h−1 of the first
target has maximum depth. Five additional CDF marginals per block
record these possibilities. They can also include depth-six reads.
For a split at the initial bit no preceding slot is required.

With the split bit fixed, the possible suffix count T(h) is bounded
by 2^(49−h) and by K(j) ceil(2^(j−h)/2203) T(j) at each later ring
checkpoint j. Here K(j) is the RingWindows bound for the same donor
family and T(49)=1. Apply 2xy ≤ x²+y² on the positive ordered early
pairs. Carry the partner multiplicity as a second column through the
same transitions. A saturated slot adds T(h) times its restricted
bin moment. For the fifteen other final suffixes use the late-pair
factor 2·21/20 as above. No second donor sample is drawn.

The joint estimate is very loose. At load 32 the global allowance for
all silent stretches alone is (1034/1000)^1568. A small number of
actual masks can receive many extra terms in the optional-mask sum.
The calculation does not retain the full geometry of each realized
witness subtree or the last contact slot within each recent cohort.

## Combined report

Once both inputs have been regenerated, run
`python3 -B checks/joint_rooms.py --write`. The [exact report](audit/joint_rooms.json)
contains all 30 mean ratios, all 32 water contributions to each room,
and both room totals. The [display](audit/joint_rooms.log) rounds only
for printing. The combined test returns 1 while any gate is open.

The marked calculation gives sums of 7.80521e34 and 3.05645e45.
A separate comparison with the mean estimates improves these to
1.33586e22 and 1.12860e31. Both are inconclusive.

For fixed donor paths and words let r be the exact normalized rank
product for one target, and c the normalized water cutoff. The ten
rounded bins together have value at most 5r/4. Thus path excess costs
at most (5/4−c)r and the clipped diagonal square costs at most 5cr/4.
An early product is at most cr when the partner is positive. Sum the
split counts T(h) above. For late partners with exact ranks r and s,
the clipped pair bin is at most min(c²,21rs/20), hence at most
(21/20)c(r+s)/2. Each target occurs fifteen times on each side.

The mean of r is precisely the coverage probability averaged over
donor histories and targets as in MeanWeighted and MeanSeparated.
It can only increase on adding independent donors. Use the cheapest
mean upper bound at a load at least q, retaining q for the weight
and partner multiplicities. Take the lesser of this comparison and
the joint transfer per load and room. No mean row is assumed to meet
its requested cap.

## Historical two-ray restart calculation

Run `python3 -B checks/water_bin_dp.py --direct-only --write` followed by
`python3 -B checks/water_renewal.py --write`. See [exact contributions](audit/water_renewal.json)
and [output](audit/water_renewal.log). The latter command returns 1.
Neither room closes. The direct calculation in WATER_PHASE.md passes
both of its separate tests.

The new default has no exponential multiplier on silent slots.
Split at the first virtual sibling in a retained sequence of blocks.
Before its block the direct histories give an upper bound on the
prefix moment. All exclusions of earlier virtual events can be dropped
once these direct words are used. Choose a prefix ending before the
virtual node. Conditional on any fixed history through that endpoint,
fresh bits of distinct donors are independent.

For each required child follow the corresponding outside ray. A known
unvisited binary node first requires a known unvisited descendant at
the seam. In the ring, charge both ray endpoints. For distinct labels
use the product of the two atom upper bounds. For a repeated label
use the earlier atom times the exact conditional transition to the
later endpoint. The latter charge can be positive with sufficiently
long rays. Weight each term by the continuation bound after its last
exposure. A separate eleven-layer necessary test can be cheaper and
uses its own continuation date. Discard any block overlapping the
exposure interval and restart on complete blocks strictly afterward.
This last relaxation is expensive.

The direct segment after a restart has g fresh bits at entry. Select n
on labels with factor 2^(-gn) for g capped at eleven. The off labels
pay for a first contact with no charge for silence. Use at most eleven
bits before a possible reset and nine thereafter. At the binary root
use the actual binomial law. Through six active labels retain all five
split marginals of the word histogram. For larger counts keep the
outgoing count polynomial and bound the block moment by one.

The partner column uses T(h) from the common-history bound above.
In a direct prefix it retains the required saturated coordinate for
each split. When a virtual certificate interrupts that prefix it uses
all remaining partner counts, with the same witness and suffix price.
It does not propagate two exact post-split target histories. This
limits the strength of the pair estimate. The resulting two-ray
upper sums are 2.554e31 and 3.248e40 rounded upward.
