# q=5 exceptional clipped-diagonal audit

[Exact Python calculation](https://github.com/patrickdugan/shrincs.golf/blob/c992643f5c9d749adb370613f29501ba8d81ed76/research/worker-a-lean/checks/track2_q5_exceptional.py).
The archived full-load q=5 figures are unchanged. No Lean or contest check.

For integer geometry count G and nonnegative per-history normalized
clipped-diagonal Q, the target is E[GQ]+L < 1. Exactly,

    E[GQ] = Σ_{t=0}^{15624} E[Q · 1{G>t}].

Thus independent certificates at several support cutoffs can all be used:
between adjacent cutoffs take the running minimum of available upper bounds
on restricted diagonal mass, then multiply by the width of the interval.
The finite tests reproduce direct weighted sums with all cutoffs and upper
bound them when cutoffs are dropped.

At cutoff 625, one sufficient check is E[Q · 1{G>625}] strictly below
6.31148044158e−5 (rounded display). The archived diagonal margin measures
E[Q], not the restriction. With only G and Q marginals, their association
can change the accounting decision: two abstract assignments with identical
marginals give 0.0532779337626 or 1.32393971697. These are non-identification
witnesses for the marginal summaries, not claims about native histories.
Using only the per-history clipping ceiling would need a probability below
1.49579159652e−19 at this cutoff to suffice. That is a sufficient threshold
for the probability-only route, not a measured event probability or a
necessary condition for a sharper certificate.

## Fixed-history integration

For fixed donor paths and each geometrically eligible target, take the
pinned per-block depth-rank laws, convolve the integer weights of their bins,
and integrate the squared clipped rank. The donor words are independent
between blocks conditional on that fixed geometry; donor sharing within a
block stays in the rank law. The prototype uses exact integer convolution
and rational accumulation. Conditional outputs stay on the per-history
Water scale; they have not been averaged over the donor-path measure.

The conditional moment need not rise with geometry count: the one-path
fixture exceeds the 25-path fixture, while the 625-path fixture gives about
0.00300558 conditional diagonal. None of these three fixtures is exceptional
at the strict cutoff G>625. They demonstrate why partitioning and then
certifying the **joint** tail mass is the next step, while pooled summaries
and unweighted support samples do not lower the current bound.

## Replay

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B research/worker-a-lean/checks/track2_q5_exceptional.py
```

```text
exact tail-integral fixtures 1728
max exceptional diagonal (strict) 6.31148044158e-05
max exceptional probability using only per-history clip (strict) 1.49579159652e-19
refinement grid: cutoff and exceptional moment target, holding all other terms fixed
625 6.31148044158e-05
2500 6.00296642542e-05
5000 5.42223415969e-05
10000 2.71215025297e-05
11250 1.06674216675e-05
indistinguishable marginal receipts allow 0.0532779337626 or 1.32393971697
repeat-rejoin geometric support 625 distinct rank laws 128 conditional diagonal 0.00300557747156
```
