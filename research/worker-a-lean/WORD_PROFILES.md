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
python3 -B checks/water_bin_dp.py --write
python3 -B checks/water_caps.py --write
python3 -B checks/joint_rooms.py --write
```

The [fraction table](audit/joint_ratios.csv) gives the exact numerator
and denominator of every reported upper ratio. The [mask audit](MASK_COUNTS.md)
explains the joint contact bound and why the reader sets matter.

The [exact joint report](audit/joint_rooms.json) contains all thirty
mean ratios, all thirty direct coverage ratios, and all thirty-two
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
