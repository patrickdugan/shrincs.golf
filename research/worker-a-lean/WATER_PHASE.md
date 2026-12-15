# Direct water bounds

Run `python3 -B checks/water_phase.py --write` with NumPy, GMP and a
C++17 compiler. See [exact ratios](audit/water_phase.json) and
[display](audit/water_phase.log). The path sum is 0.678912 or less
and the diagonal sum is 0.307215 or less. Both exclude virtual siblings
and unequal targets. The single donor is already accounted for in
the fixed charges.

## Finite transfer

Use the positive contact expansion of WATER_BIN.md. At each block
retain the on count, sleeping exits, exits two blocks ago and an
upper count of exits three blocks ago. Initially the opposite root
counts as a sleeping exit. In the first two blocks only on donors
can act. Every selected off label later contributes three possible
actions with half the point mass each. Silent labels have multiplier
one. Outgoing on count k leaves n+j−k exits, where n began on and j
activated. The oldest retained count is bounded by both the previous
two-block count and the number of remaining eligible labels. Its
schedule includes the cold option, so it can stand for a cold label.

Order the eligible labels from youngest to oldest. For every singleton
and every selected subset of size at most four with n+j at most eight,
pin its first label to each possible slot. For this label sum the whole
schedule against the continued CDF before maximizing over its possible
departure offsets. The suffix of that subset uses elementary symmetric
coefficients of the per-label maxima. Larger subsets use those maxima
on all labels. The older class allows the maximum of cold and recent
schedules. Every label beyond it has at least fifteen fresh bits.
Shared reads first contribute a radius-two schedule in block four,
numbering blocks from zero.

## Interpolation certificate

For bin h weight the transition by 2^(-13h/256). Divide the final
excess and squared clipped payoffs by a lower bound on the accumulated
weight. At each residue modulo 768 take the maximum over every possible
total through 3260. Interpolate each block onto the two nearest multiples
of eight with linear weights. This is an exact finite mixture.

For an arbitrary fixed list of ten bins, the last rounding is determined
by the total residue after nine roundings. Each earlier rounding has one
of eight possible offsets. Taking the minimum over those offsets at each
of nine backward steps gives a lower bound on the mixture payout.
`guarantee` verifies both constructed grids pointwise before use.
No smoothness assumption on the payoff is needed.

The native loop uses upward dyadic endpoints with shared exponents.
A convolution accumulates at most 96 products of integers at most 2^24.
For large states the continuation is bounded by its maximum over
residues for one transition. The next state still keeps its counts.
The Python kernel audit compares pinned laws with a separate exact
integer CDF and recombines the pins to recover the uniform law within
the stated rounding error.
