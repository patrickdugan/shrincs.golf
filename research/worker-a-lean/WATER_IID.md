# A layer-zero transfer using bounds on the coverage of donor cuts

**Both aggregate inequalities remain open.** Run `python3 -B checks/water_age_iid.py`
from this directory with NumPy and assertions enabled. The [log](audit/water_age_iid.log)
records all loads. Load 1 has already been accounted for in the rooms.
Integer and rational comparisons give upper bounds of about 3.578 × 10²²
path rooms and 1.794 × 10²⁵ shared rooms. These bounds are too large to
support a Lean proof. They do not imply that either exact price misses its cap.

## Conditional ages

Fix target zero and start with independent uniform binary prefixes including
the root. The 11-bit donor prefix at layer 10 is uniform on 0 through 2047.
The number matching the target is binomial with parameter 1/2048. A donor
outside that prefix can rejoin at layer 11 with unconditional mass 1/4096.
At layer 22, the mass of initially off donors that last left the target
eleven steps ago is 1/8192.

Keep the residue while tracking the time since departure, counting departure
as step one and pooling ages at least 16. At layer 15, conditioned on
never being on target since layer 10, the largest atom is 30/65427.
At layer 27, conditioned on being initially off and currently in the pooled
class, the largest atom is 15/32722. Both exceed 15/32768. The unrestricted
fresh-bit estimate cannot be applied after these additional filters.
Also, the two pairs (0, 2²⁴) and (0, 2²⁴ + 832) split at the same bit and
give different exact shared-word CDF corners at layer 49.

## The two-donor row

[water_two.py](checks/water_two.py) bounds the entire load-two row
below 2 × 10⁻⁹ of the path room and 1.7 × 10⁻⁹ of the pair room.
Translate the first donor to zero and let d be the second position.
At the terminal the only known positions are the donors. At a ring
step, the union of known children and cuts contains both child pairs.
When the next donor positions differ by one there can also be a
midpoint, halfway between them modulo 2203. The code checks all 2203
offsets and four bit pairs. This extra point is outside both child
pairs and creates no additional adjacent pair. The only possible
non-donor parent is again a midpoint when d is ±1. Above the seam
there are too few virtual children to supply both children of a
virtual parent. Thus every positive target starts on a donor and stays
on a donor at every step, including when it switches between donors.

The transfer counts positive target candidates by summing over their
allowed bits. Each fork assigns equal probabilities to its children.
For fixed donor paths the product L of branch counts along a target
has reciprocal equal to that target's probability. By Cauchy–Schwarz,
the square of the sum of unrounded masses is at most the sum of L
times each squared mass. This handles all ordered pairs with shared
words. The squared mass uses the five differences of the two-donor
CDF in every block. Diagonal and late rounding cost at most 25/16
and the early product is only clipped. For the path price use
max(0, z−C) ≤ z²/(4C) on the rounded edge.

## The three-donor row

[water_three.py](checks/water_three.py) uses the same second-moment
inequality and all ten joint word CDFs. The entire load-three charge
uses less than 0.000283 of the path room and 0.000236 of the pair room.
The larger-load transfer below still leaves both totals open.

A virtual position is known and has no donor. At layers 10 through
48, if a virtual position has one donor at distance 1 through 4,
the other two must occupy its offsets ±1/2 modulo 2203. To check this,
first use the capacity bound below to restrict each of those two
offsets, granting the other its maximum nonzero-offset capacity.
For each remaining triple, enumerate two levels of donor bits. Each
child must be supplied by a donor parent or recursively pass this
same necessary test, using the capacity bound at the final level.
Terminal positions require a donor.

Four consecutive virtual seam nodes cannot be paid by three donors
even if each donor maximizes its total capacity over the four nodes.
Thus no virtual node occurs in the binary prefix through layer 8.
At layer 9, a virtual child of a visited parent would require two
consecutive virtual seam nodes with a donor within three of both.
The other two donors cannot be at offsets ±1/2 from both nodes.
Consequently, start at a visited root and follow visited children,
allowing the following two-step exception beginning at layer 9.

If a visited parent has a virtual child, exactly one donor is at that
parent. It goes to the sibling. The other two donors must be at the
prescribed ±1/2 offsets from the virtual child. Sum over both witness
assignments. Allow both target bits, full masks and fork factors of two
for each of two steps. At every possible grandchild the three donor
offsets are now integers of magnitude at most four, so the grandchild
cannot be virtual. Charge every nonempty subset of at most two donors
at that position. This exception also covers following the visited
child when its sibling is virtual.

For each fixed target and labelled history of contacts, retain the
positive requirements on the donor bits and drop all exclusions of
intervening contacts. Each off-target donor starts its fresh bits
at a nonzero offset of magnitude at most four. After d fresh bits
the absolute difference before reduction lies between 1 and
5 × 2^d − 1. For d below 8 it cannot reach the adjacent-parent
offsets ±1/2 or witness offsets ±1/2 and ±3/2 from the visited child.
For d at least 8 each prescribed residue costs at most 1/256 because
the fresh suffix is uniform on a cyclic interval with multiplicities.
The two-step exception tests witnesses at the child, one bit later
than an ordinary parent test. The saturated age permits both tests
after seven fresh bits, overpaying the impossible ordinary test there.

These estimates apply successively to each labelled history. Each
test uses fresh bits since that donor's last required event. An
ignored donor contributes unit mass and its bits remain free up to
the next required event. When a test succeeds, condition on the newly
exposed bits and apply the bound afresh. Thus the calculation does
not impose a density bound conditional on surviving earlier exclusions.
A direct step records the exact sibling reader subset or a mask.
The terminal uses the matching donors. Coordinate and label symmetry
reduce the number of distinct five-dimensional CDFs before differencing.

## A necessary condition for a positive target

Use the normalized coordinates of [WATER_TARGETS.md](WATER_TARGETS.md).
The child of position v has position 2v+b modulo 2203. From a known
node at layer i each continuation must eventually meet a donor sibling cut
or end at a known node, by repeated application of Spread.known_edge.
Take d = min(11, 49−i). At every depth j up to d, the 2ʲ descendants
are distinct because 2ʲ < 2203. Relative to the all-zero continuation,
they have offsets 0 through 2ʲ−1.

For a single donor with current relative offset v and next bit b, its
sibling has offset 2v+1−b modulo 2203. If this lies among the descendants
at depth j, assign that cut capacity 2^(d−j), the number of endpoints it
can account for. Add one for a donor endpoint inside the cone when
i+d = 49. Maximize the sum for this donor over its suffix by backward
induction in `capacities`. Overlaps are paid repeatedly. For i+d < 49
use the deterministic bound B = sites(q)[i+d] for all known endpoints
from [WATER_WINDOWS.md](WATER_WINDOWS.md). At the terminal take B = 0
because every known endpoint is already charged to a donor.

* If no donor matches the checkpoint, the sum of capacities plus B must
  be at least 2^d. Setting the capacity of a matching offset to zero in
  this test is safe since the no-match case never uses it.
* Pick a matching donor and let W sum the capacities of the others.
  If W+B < 2^(d−k), each of the first k siblings of that donor is unknown.
  Otherwise all endpoints below such a sibling would have to be covered
  by later cuts or known endpoints. The matching donor's own later cuts
  and endpoint are outside that subtree by distinctness. Its incoming
  sibling cut alone does not make the sibling known. A second donor
  reading that same sibling would already contribute at least 2^(d−k)
  to W. Thus a positive target must follow the matching donor for k steps
  and each of the k coordinates is read only from its word.

The second condition costs 2^−k for the donor bits, then the exact
average compatible-word fraction on the forced coordinates, with all
other coordinates granted full coverage. The checkpoints align with
five-slot word boundaries. No constrained word is used twice.

## Summation from root to terminal

For each fixed target, condition only on the donor prefixes at the previous
checkpoint and any k bits forced on one donor by the test above. The
surrogate tests discard all other restrictions on the suffix. For r
remaining fresh bits (at most 11), that donor has uniform offset on a
cyclic interval of length 2^r. The donors are independent given these
prefixes. At the first checkpoint all bits including the root are fresh.

For every score threshold, `atoms` maximizes the tail over cyclic intervals.
These nested upper tails define a dominating distribution. Convolve
independent copies, allowing one shorter interval, and carry the cost
backwards from the terminal presence test. A donor with a previously forced
prefix starts its remaining bits on the target. Its interval contains
zero. Give it priority if it matches. In the other cases, remove the
one matching suffix and retain the original denominator. This includes
the case of zero free bits, when the entire nonmatch contribution
vanishes. At the first test use the empty prefix for donor zero.
For each remaining possible matching donor charge at most 2^−r for
its match, overcounting ties. When the last window reaches layer 49
and W is zero, no other donor can read the terminal coordinate.
Include that coordinate in the forced word count. The upper cost with k forced bits is replaced by its maximum
over k and larger values to make it nondecreasing in W. Its expectation
then uses only positive increments times upper tail probabilities.
Minimize over 32 checkpoint schedules, once with word charges and once
without. This bounds the expected normalized mass u and the probability
of a positive target v, respectively. Both may also be capped by screen(q).

## Shared history

Let C be the normalized cutoff and N = 2^50. The path edge is bounded
by 5/4 of the mass because the ten rounding errors sum to less than
10/32 bits. For different 46-bit prefixes, condition on the entire
shared donor family and the first target. The independent second target
has positive probability at most screen(q) and contributes at most C.
The diagonal costs at most 5/4 times C times the first mass, with weight
1/N. The 15 other partners sharing the prefix have the same first nine
word counts. When the first mass is positive, the partner's mass is at
most 1190 times as large. The last pair bin costs at most 21/20 times
its unrounded value. Applying the square cutoff and using
(21/20) × 1190 ≤ 36² gives a bound of 36 times C times the first mass.
All terms separately are at most C² and require a positive first target.
Thus the combined estimate is

    C × min(u, C v) × (screen(q) + (5/4 + 15 × 36)/N).

The main losses are paying for a maximal suffix independently per donor,
forgetting the earlier positions between tests, and granting free word
coordinates outside the forced runs. No scalar conditional rate or
independence of the two targets' donor histories is used.
