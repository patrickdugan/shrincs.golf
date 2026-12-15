# A distinct-offset test and bounds on portions of the water sums

**The aggregate numerical gate is open.** Reproduce with Python 3.10+
and NumPy, without optimization flags. The inequalities use integer or
rational arithmetic. Decimal output is for readability.

```sh
python3 -B checks/water_distinct.py
python3 -B checks/water_windows.py
```

The existing checks/water_contact.py is now importable without running
its full benchmark on import. Its standalone stdout was replayed and
compared with the previous log.

## Why removing synchronized clusters does not justify the scalar rate

At load 11 fix a zero target prefix and suffix 975. The first three
donors follow the target for 46, 35 and 30 bits, including its root
bit. The second and third donors leave at layers 34 and 29. The
remaining eight start at the other root. The ten off-target offsets
at layer 35 in the contact calculation are

    2, 66, 6, 10, 14, 27, 28, 31, 35, 39.

The first seven blocks can have full coverage. Three words suffice for
the first six blocks. Two words with their sixes on the first four
coordinates suffice in block seven since the exit supplies the fifth.
None of the ten off-target donors can contact the target at layers
35 through 44. Keeping only the continuing donor gives two forced
words and a starting bin of 652 for the direct calculation.

The program checks the actual prefixes, then enumerates each off-target
donor's 16,384 suffixes separately. All ten give the same last-block
mask distribution. Among the nine donors other than the +2 donor, at
most one is allowed to enter {±2, ±4} at **any** subsequent layer.
Counting the +2 donor and the continuing donor still permits at most
three simultaneous small offsets at every layer. The tagged CDF product
retains only degrees zero and one and restores the original denominator
after taking finite differences. Every discarded suffix has zero cost.

Even with that restriction the direct path and diagonal charges are
respectively 1.1532 and 1.1812 times the previous 525 ppm proxy upper
bounds. This rules out that conditional comparison even after a cutoff
of four. It does not imply failure of the aggregate budgets, and does
not rule out a transfer retaining the actual offsets or ages.

## Accounting for the prefix and other classes

The eleven-step argument in RingWindows.lean at 04841f3b also works
for shorter windows. With n ≤ 11 and j ≤ n, each deterministic donor
family satisfies

    2^n K(i) ≤ 2^n (n−j) q + K(i) (K(i+n) + (2^j−1)q).

Here K(i) counts known indices. The script minimizes over n and j
before applying the conditional index tests from WATER_TARGETS.md.
This gives an upper bound of 89798115 / 281474976710656 on the
positive target fraction at load 11.

For each ordered triple matching 30, 35 and 46 target bits, the path
prefix probability is 2^−111. Compute the compatible-word count from
the maximum of the three donor words in each of the first five blocks.
Cubing the integer CDF before taking all five differences gives its
exact histogram. Independent blocks then give a probability below
71 / 10^9 of total bin at most 111. This cutoff covers every positive
path excess when these five blocks read just that triple without
masking and two other blocks are forced. We pay the larger event based
solely on the three prefixes and their five words, including the
distinct-offset example above. No restriction on other donors is used.
The partner target uses the same fixed donors and an independent target
draw. The pair estimate permits either order.

A forced block contributes at least 326 to the path bin when positive.
Three such blocks therefore pay zero path excess. For diagonal terms
use the path edge at bin 6 × 326. For two different four-bit tails of
one 46-bit prefix, six forced prefix blocks bound the squared prefix
factor by 1190^−12 after normalization, with at most 15 possible partners.
For different prefixes, fifteen forced blocks across the pair give an
upper bound of 1190^−15. These are separate restrictions on the
corresponding summands. The screen for independent ordered targets
is valid after fixing their shared donors.

| Paid class | Path room fraction | Pair room fraction |
|---|---:|---:|
| Tightened clusters, including nine equal offsets at load 11 | 0.006203 | 0.072047 |
| Triple prefix and word test | 0.002036 | 0.081501 |
| Forced block portions above | 0 | 0.234114 |

Values are rounded up and overlaps are charged repeatedly. The all-layer
thresholds are 13 common or 15 mixed offsets. Thresholds 4 through 8
are too expensive for the present cluster upper bound. Load 1 is already
handled by the budget constants. Loads 2 through 32 are included.

For the remaining histories, no minimum number of forced blocks has
been established. Allowing zero still costs up to about 3.36 × 10^28
path rooms and 9.83 × 10^29 pair rooms. These are loose upper bounds.
No Lean water module was added.
