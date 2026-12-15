# Bounding a virtual sibling by its required descendants

Run `python3 -B checks/water_virtual.py` with assertions enabled. For
every load from 1 through 32 the script checks the same recurrence.
At the seam the upper bounds for loads 11, 16 and 32 are 26.58,
58.63 and 1892.33 parts per million respectively. These are absolute
probabilities per virtual node before any earlier path tests. The two
water room inequalities still require separate calculations.

## Inputs and reuse

For a specified node at layer i, call `price(q, i, atom, fresh)`.
Use i = slot + 1 when pricing a sibling mask. In normalized coordinates
each donor position at i must have mass at most `atom` at each site,
independently across labels. Its next `fresh` bits must be independent
uniform bits. The fixed target may have arbitrary bits. The price is
a Fraction. Integer operations round each table entry upwards on the
grid of mesh 2⁻¹⁶⁰. The displayed decimals play no role in the proof.

The test consumes positions through i + min(11, fresh, 49 − i). The
event it prices is necessary for the specified node to be virtual
(known but unvisited). In particular there is no charge for requiring
the true virtual status at the stopping layer. This matters when
combining several tests. To use the next test after d more independent
bits, condition on all prefixes through the previous stopping layer.
Each donor now has atom bound ceil(2ᵈ/2203)/2ᵈ. Intervening exclusions
must be dropped or priced separately. Products of these estimates
for tests with overlapping bit ranges have no such justification.

## A deterministic recursion

Use the binary prefix modulo 2203 and subtract the all-zero
continuation of the specified position. At distance k from the root
of the test, the required virtual positions S lie in [0, 2ᵏ). Begin
with S = {0}. In the binary prefix every child of every required
position must also be virtual. In the ring, each child of x in S is
known or receives a cut by Spread.known_edge. For the left child the
only possible donor parent is x − 1/2 modulo 2203, since x itself is
unvisited. For the right child the corresponding parent is x + 1/2.
A donor at either such parent supplies both its own children, one by
a visit and one by a cut. If the required child has no such parent,
it has to be virtual.

Thus for X the occupied positions among S ± 1/2, require all children
of S except the children of X. The function `frontier` returns this
set and a list of labelled positive position conditions, one witness
per occupied position. Earlier exclusions can be dropped as soon as
the next required set has been specified. Every depth in the test has
at most 2048 possible descendants, all distinct modulo 2203.

For n required positions forming r runs there are n − r possible
witness positions eliminating two children each and 2r eliminating
one each. The eliminations are disjoint. For a double and b single
witnesses there are binom(n − r,a) binom(2r,b) choices, each leaving
2n − 2a − b required positions. Take the largest sum over r. For
widths above ten, allow any j out of 2n possible witnesses and retain
only max(0,2n − 2j) required children, choosing a deterministic subset.
This reduces the cost of the arithmetic. The script checks the exact
run formula on every shape of width at most six and every hit subset.

## Label costs and stopping

For the first ten witness layers each hit must use a new label. Indeed
the possible witness positions at level k are x − 1/2 for integer x
from 0 through 2ᵏ. For each earlier level j the code enumerates every
position attainable from its witness set by all k − j suffix bits.
Only when k = 10 is intersection possible, and then only for j ≤ 2.
At most ten prior labels qualify since the first three witness sets
have sizes 2, 3 and 5. Reuse at k = 10 costs at most 1/256 per specified
site, because at least eight and at most ten independent bits remain
from that label's prior hit.

Each unused donor has per-site bound `atom` throughout. The transition
averages two permutations of the residue space and thus preserves the
bound. For j prescribed positions sum over injections of positions into
the available labels. If r are reused, the price is bounded by

    binom(j,r) × (reusable)ᵣ × (unused)ⱼ₋ᵣ × atom^(j−r) × 256^(−r)

where the parentheses with subscripts denote falling factorials.
Only the positive earlier constraints on specified labels are retained.
This is why donor bits following a hit are still independent. Every
actual history is included under its exact occupied sets, with possible
overcount when several labels occupy the same position.

At the terminal there can be no virtual nodes. Earlier, use the
deterministic upper bound B on all known sites from
[WATER_WINDOWS.md](WATER_WINDOWS.md), maximized over ring layers.
If there are t steps left, accept immediately when n × 2ᵗ ≤ B.
Conversely, m unused witnesses can remove at most m × 2ᵗ descendants,
and only at the last step of an eleven-step test may there be up to
2q extra removals from recycled labels. Exceeding B even after those
removals makes the event impossible. These two shortcuts depend only
on the past positive labels and required positions.
