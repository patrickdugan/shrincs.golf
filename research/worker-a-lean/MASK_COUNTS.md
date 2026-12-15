# Joint mask and terminal bounds

[Exact ratios](audit/joint_ratios.csv) · [Joint report](audit/joint_rooms.json) ·
[Reproduction](WORD_PROFILES.md) · [Mask tails](audit/mask_counts.json) ·
[Atom bounds](audit/mask_audit.json)

Both numerical tests remain open. The full water estimates use about
1.33536 × 10²² path rooms and 7.29593 × 10²⁴ pair rooms. No full mean
estimate clears its cap. These numbers are upper bounds.

## Fixed-target counting

Index the siblings by their layers 1 through 49. For a fixed target,
let M_b count all known siblings at layers strictly above b in numerical
order. Let n count the donors at the target endpoint. Each direct hit
contributes 1024 units to a donor score. For a virtual sibling, charge
the two child subtrees as in [WATER_BIN.md](WATER_BIN.md). Each missing
child needs its own supply or a further expansion. Stop after ten levels
or at the terminal layer. For siblings after b at most

    K = max({sites(q)[j] for b+11 ≤ j < 49} ∪ {0})

units per sibling remain unpaid. The combined score dominates
max(0,1024−K) M_b. A single donor can supply a child and later visit
another sibling. Both contributions enter that donor's score. This
subtree bound allows excess supplies. The water calculation also prices
both individual rays for the first virtual sibling.

For a single donor, expand the product of exponential rewards as a sum
of products of nonnegative increments. No factor accrues at an unselected
date. For a short gap g put d = 2^g. Orient the target's last bit to zero
by complementing both suffixes when necessary. For oriented destination
t, the compatible predecessor positions multiplied by d are a cyclic
interval of length d ending at t+z or d−1−t−z. The target suffix z is
even and lies between 0 and d−2. Take the maximum interval mass divided
by d. For longer gaps the bound per endpoint is ceil(d/2203)/d. These
are upper bounds uniform in the fixed target. The maximizers at different
dates need not describe a single target.

Write a for the one-donor moment and c for the same moment restricted
to a terminal match. The matching position has zero last increment.
Independence of donors conditional on the target gives moment bounds
a^q and q c a^(q−1) with terminal multiplicity. Apply Markov with the
combined score, rounding the denominator exponent down. A later start
can omit at most one mask per skipped slot. Minimize over starts and
powers, also using the necessary distinct last sibling occupant when
every remaining slot is masked.

The kernel uses upward dyadic arithmetic, then the tables use rational
arithmetic with upward conversion to a common denominator 2^240.
The independent audit enumerates subsets of the ten disjoint binary
first-difference classes to bound P(M_0 ≤ m). The smaller of that
bound and the upper tail at m bounds P(M_0 = m). The audit also
checks both orientations of a shared virtual and direct witness.

## How the tables enter the estimates

Let z[m] be the ten-word envelope. If B[m] bounds P(M_0 ≥ m), then

    E[z[M_0]] ≤ z[0] + sum_{m=1..49} (z[m] − z[m−1]) B[m].

This is integration against a dominating distribution. Differences of
tail bounds are not individual atom bounds. For each certificate
assignment, replace B by the terminal-weighted tail intersected with
the terminal mass cap for that assignment, including at zero. The
assignment and mask events may depend on the same donors.

For a suffix starting at i, use z[i+m] for m further masks. Earlier
positions may already have been charged by a direct prefix. For a pair
use the two square-root profiles after applying Cauchy-Schwarz to the
shared words. For a fixed donor family and target prefix, let H_i bound
the mean terminal multiplicity over eligible suffixes. Let T_i[a] bound
the terminal-weighted tail at a for fixed targets and random donors.
Given a common mass bound U, the two-dimensional tail is at most

    min(U, H_j T_i[a], H_i T_j[b]).

For the second term drop the prefix and witness restrictions, integrate
the other target's suffix first, then use the first marginal. Exchange
targets for the third term. This uses independence of suffix bits after
the split, with both split bits fixed, and never independence of donor
histories. A monotone sweep sums the product of profile increments
against this minimum. At load two a literal double sum checks the sweep.

The joint report intersects these estimates with the full two- and
three-donor calculations and the [checkpoint bounds](WATER_IID.md).
For larger loads the clipped first-target mean is at most its raw mean
and at most the clip times its support probability. The second target
must have a terminal occupant in its split class. Sum the smaller of
the two-suffix price and the clipped support bound for each early split,
then also cap the union by the full terminal count. Late pairs retain
their common-word rounding allowance.

## Why the gate remains open

At load eleven z[0] is 0.0418258361, the integrated upper factor is
0.0771443431 and z[49] is 0.5780615776. The envelope lets every label
read every nonterminal unmasked position. For a single reader the
unmasked block costs 1/1190. Two unrestricted readers already cost
about 0.087075. Thus the ratio 1190^(1/5) is not a uniform per-mask
factor for this table.

With the assignment and checkpoint bounds fixed, each cost in the
minimum for a gain contains at most one such profile factor. Replacing
every profile by its smallest value can reduce these estimates by
at most z[49]/z[0]. The same comparison survives sums and minima.
Even this optimistic substitution leaves the load-eleven gain estimate
above 2.51 × 10¹⁹ caps. The calculation in mask_audit.py checks the
corresponding limit for all thirty rows. This is a limitation of the
all-reader estimate. It gives no lower bound on any actual gain.

The pinned direct experiment passes thirty direct comparisons. Both
MeanSeparated.rowPrice and MeanQuota.quotaBound retain seamDirectExact
plus ringCombBothDirectExact. The pinned upper endpoint is below the
computed renewal upper endpoint on every load. Comparing two upper
endpoints does not determine the ordering of the underlying expressions.
The joint report therefore keeps both totals separate. Even substituting
the pinned endpoint leaves zero passing rows with the present gain bounds.
