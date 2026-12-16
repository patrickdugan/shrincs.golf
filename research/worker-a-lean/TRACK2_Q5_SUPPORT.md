# Track 2: exact fixed-history geometry for q=5

[Python audit](https://github.com/patrickdugan/shrincs.golf/blob/f7ee06d7872db56a9b24e7b0409d0de06e1d570f/research/worker-a-lean/checks/track2_q5_support.py).
This counts supports in a relaxation of the rank problem that keeps exact
position geometry and discards word constraints. It gives an exact count for
that relaxation at *fixed* donor paths and an upper bound on actual positive
rank support. It is not a uniform 11,800 cap.

## Count complete prefixes, not distinct residues

At the terminal assign one continuation to each occupied residue and zero
elsewhere. At layer i, each of a parent's two bit choices contributes its
child's continuation count if the opposite child can supply its sibling,
either from the native known set or a donor's immediate sibling. Sum the two
branches. The arbitrary-target profile in word_profiles supplies the same
condition: each slot must have either a mask or at least one reader, and
the terminal slot needs a reader. Backward induction counts these strings
once for each distinct bit prefix. Two prefixes can have the same residue,
in which case they contribute the same suffix count twice.

The old 15,625 cap pays for five continuations at each of six checkpoints.
One minimizing chain is -1 → 6 → 14 → 22 → 30 → 38 → 49. A cheap partial
certificate can count actual landings at the first two checkpoints: each
occupied prefix at 6 contributes its number of known landings at 14 in the
translated 256-position interval. Multiply their sum by 625 for the remaining
tail. This uses the existing no-extra-site condition at 6; it is checked on
the fixtures. The full geometric recurrence is tighter for each known family.

## Exact fixture replay

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B research/worker-a-lean/checks/track2_q5_support.py
```

```text
independent exhaustive small-ring families 2264
uniform_positions fixtures 256 peak 9 at or below 11800 256 top counts [5, 6, 7, 8, 9]
clustered_prefix fixtures 128 peak 7 at or below 11800 128 top counts [5, 6, 7]
repeated fixtures 32 peak 1 at or below 11800 32 top counts [1]
repeated_modular_rejoin fixtures 1 peak 625 at or below 11800 1 top counts [625]
```

In the repeated-rejoin fixture five donor paths support 625 distinct strings
in the geometric relaxation. Counting only the terminal residues or using
five as the path bound would therefore fail even on a small structured case.
The fixtures are not evidence for a worst-case cap or for the weighted mass
carried by high-support histories.

## What would move the q=5 gate

Let G be the exact geometric path count for a fixed history, Q its clipped
diagonal mass in Water room units, and D an upper bound on E[Q]. The previous
early-moment bound with the diagonal included is E[GQ] + L, with L the
unchanged late estimate. For a threshold g, let D_bad be an upper bound on
E[Q · 1{G>g}]. Using the known G≤15,625 gives a sufficient inequality:

    g D + (15625-g) D_bad + L < 1.

At g=625, the existing q=5 receipts require D_bad < about 6.31148044e−5
(about 74.51% of the current D bound). At g=10,000, the target is
D_bad < about 2.71215025e−5. The comparison remains strict and should use
exact fractions when integrated. A future transfer must track or upper-bound
this **clipped-diagonal mass** on the exceptional histories. Counting their
frequency, or extrapolating the fixture distribution, is not enough.
No new certified Water bound follows from this audit. No C++ or Lean run and
no submission changes.
