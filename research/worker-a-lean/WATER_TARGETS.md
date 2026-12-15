# Target-first averaging at the water cutoff

The exact arithmetic covers the synchronized histories from
[WATER_CONTACT.md](WATER_CONTACT.md). It also gives a fixed-target
calculation for one or two CDF corners. **The aggregate path and
pair inequalities are open.** The numerical gate for the remaining
histories failed, so this checkpoint contains no new Lean statements.

## Reproduce

Run from this directory with Python 3.10 or newer, with assertions on.
These two calculations use the standard library.

```sh
python3 -B checks/water_fixed.py
python3 -B checks/water_age.py
```

The [run log](audit/water_age.log) includes all load weights through
their contributions to the bounds. Load 1 has no path excess and its
pair charge is already deducted from the available room. The code uses
integers and rational numbers for all comparisons. Floats show scale.

## Fixed target or target pair

First extend the sum in `Water.row_excess` by zero for targets that
fail the mass cutoff. Exchange the two finite sums. Each branch of
`sharedDP` admits the same exchange, using the diagonal, the 46-bit
common prefix with two distinct four-bit tails, or different prefixes.
The two-target calculation samples each donor once. There is no product
of marginal probabilities for the two sides.

Write the position in coordinates given by the binary prefix modulo
2203, including the root bit. This equals the actual index up to layer
10. Thereafter multiply the actual index by 2^(i−10) modulo 2203. The
child recursion then has the same form 2z+b at all layers. Given a
position and d unconstrained steps, the number of paths to any specified
position is the count of representatives of one residue among the
integers 0 through 2^d−1. The conditional law depends on the residue.
The condition of surviving previous steps matters as well.

[water_fixed.py](checks/water_fixed.py) implements two computations.

1. `first_contacts` subtracts all earlier first contacts, propagated by
   the exact free-bit kernel. Contact is equality in the binary prefix
   or at the terminal. At ring branching slots it also includes both
   adjacent parents. The code cross-checks all 50 layers against a
   forward filter that removes mass on first contact.
2. `one_direct` keeps the conditional position distribution and the
   depth restrictions in the current five-slot word. A direct visit to
   a requested sibling forces height 7. A matching cut restricts that
   slot of the donor word. At the terminal only an equal terminal
   position reads the word. The two targets constrain the same five
   coordinates. A bounded-composition count sums the 1,190 possible
   words before the next block. The resulting numerator has denominator
   2^50 × 1190^10. Taking its q-th power is exact for the event that
   all *direct* heights meet the requested ceilings. Tests include a
   complete first-block enumeration and an independent last-block
   enumeration over positions, suffixes and words.

### Combinations

A known sibling that no donor visits can invalidate the direct CDF.
For such a virtual node both children must be supplied. Follow its
leftmost and rightmost descendants separately. Until a direct source
appears the current node is virtual. The first direct source along the
left ray must visit the other parent of its left child. The right ray
gives the opposite condition. At the terminal every known node is
visited. In the binary prefix, a virtual node requires both children
to be virtual, so descending to the seam is safe.

`ray_price` sums the necessary witness probabilities. For two different
donors, use the product of position masses. For the same donor, use
the exact two-time transition, including coincident times. Each other
donor must still pass the direct test. Subtract this union bound from
the direct CDF to get a lower bound on the true CDF. At q = 11 for
the suffix test on 975 and 974 the joint CDF lies between 0.97588 and
0.97620. This is one corner. Using its upper endpoint for every term
of a signed finite difference would be unsound.

## Aggregate prices of synchronized histories

For a fixed donor list, a positive target visits a known index at each
layer. At layer i ≥ 10 there are at most q(50−i) such indices. A donor
can supply its position, or a virtual node needs the first witness
on the left ray at one of layers i through 48. Each such witness
determines one original position because multiplication by two is
invertible. This is also the argument of `MeanJoint.known_mem_candidates`
on the mean-table branch.

[water_age.py](checks/water_age.py) chooses the cheapest sequence of
index tests by dynamic programming. After d new bits, a set of size s
has conditional probability at most min(1, s ceil(2^d/2203)/2^d).
If an index is forced, the sequence must include its layer with s = 1.

For k specified donors with specified offsets from the target at layer
i, fix the first donor. This forces the target index. By independence
the other k−1 positions each have mass at most
ceil(2^(i+1)/2203)/2^(i+1). If another donor must be on the target,
pay for its choice and its position as well. The forced-index target
test holds uniformly after all donors are fixed. A second target shares
those donors but is a separate uniform target in the complete ordered
pair sum. Apply the ordinary target test to it and allow either order.
All path prices are at most one after normalization. Each of the three
pair prices is at most (waterCut/1190^10)^2 and requires both targets
to be positive. These prices allow all combinations and all depth words.

The first row below includes every prior q ≥ 11 witness at layer 35,
with either sign of the common offset and no restriction on the future
bits. The second row covers that row plus two families at every layer
10 through 49, with offsets in the convention of WATER_CONTACT. One
family has at least 14 donors at the same offset in {±2, ±4}. The other
has at least 16 in any mixture of these offsets. For q ≥ 15, the
first row is already included in the common-offset family.

| Histories charged | Path room fraction at most | Pair room fraction at most |
|---|---:|---:|
| q−1 at +2 or q−1 at −2, one on target at 35 | 0.00000475 | 0.00107 |
| Union including the larger families | 0.000005 | 0.0028 |

## What is missing

For the complement the program currently applies the known-index tests
alone. The resulting bounds exceed the path and pair rooms by factors
of about 6.32 × 10^29 and 2.40 × 10^32. These are loose upper bounds.
The missing calculation is an aggregate of the weighted block payoffs
over the remaining targets, respecting shared donor words and the signs
of the joint finite differences. No extrapolation from the sample corner
or from a mean contact rate is used in the budget check.
