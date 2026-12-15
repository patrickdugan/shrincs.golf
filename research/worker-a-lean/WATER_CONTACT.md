# What a single per-load contact rate misses

The two aggregate Lean inequalities remain open. This is an exact-arithmetic
test of a proposed way of bounding them. It checks a family of transition
laws and does not evaluate the actual aggregate game.

Run `python3 checks/water_contact.py` from this directory with NumPy installed
and assertions enabled. The captured run in [audit/water_contact.log](audit/water_contact.log)
also ran [checks/water.py](checks/water.py) and checked the embedded weights and
path room against the branch's Lean constants. Floating point is used only to
display ratios. The Python results have no Lean axiom audit.

## Scope

The reference is the [FRAMEUP-04 PathLe engine](https://github.com/patrickdugan/shrincs.golf/blob/2ce0360c6e4f2eef8d7fee5969b5ef20b9861c65/research/shrincs-frameup-04/gate_a_pareto_sweep.py)
at the 2,203 prime. Consider its mathematical block law with a single
off-path rate h per load, between 0 and 1,954 parts per million, and
a final-block combiner rate at most q(q−1)(1.003h)² times the cascade
factor. Require the last step to upper-bound both charges for every
reachable conditional prefix and fixed target. The test rules out this
combination of requirements. The original calibration matches a mean
and need not satisfy that pointwise requirement. An estimate that averages
over the histories leading to each state could still work.

## Reachable prefix

Choose target bits zero through layer 34. Six donors follow that path.
At layer 34 five of those six choose one. The remaining donor continues
through layer 44. Each other donor takes the opposite root, then ten zero
bits, the 24-bit encoding of 509 at layers 10 through 33, and zero at
layer 34. Those donors have relative position +1 at layer 34. All q−1
departed donors have relative position +2 at layer 35. The script checks
the prefix with the actual binary and modular child rules. The on-target
count never exceeds six.

At each of the first seven blocks the words (6,6,0,0,0), (0,0,6,6,0),
and (6,0,0,0,6) give full coordinatewise coverage. The exit also exposes
the sibling at layer 34. In the next ten slots, after r additional bits,
the departed donors have positive even offsets at most 2^(r+2)−2 for
0 ≤ r ≤ 9. None makes contact. The single continuing donor thus allows
one word per block for direct coverage, since every word sums to 12.
These two blocks contribute bin 652. Extra coverage can only increase
the charges. This calculation conditions on the prefix and does not
assign it unit probability in the full sum.

For target suffix 16i+r a departed donor starts layer 45 at
2(1024+j−i) modulo 2203 with j uniform in 0 through 1023. Enumerating
the last four choices and terminal equality gives 13 distinct mask
laws over the 16,384 target suffixes. Conditional on the target, donor
suffixes are independent. Each donor uses one shared depth word within
the block. Multiplication of five-dimensional CDFs followed by finite
differences gives the exact compatible-word distribution. The direct
charges are normalized by 1190^10 and 1190^20 respectively.

## Results

* At q = 11, even averaging over all suffixes, direct excess is at
  least 1.0928 times the rounded-up model estimate and the diagonal
  charge is at least 1.1150 times its estimate. The model uses 525 ppm
  instead of the calibrated 524.7423 ppm and 32 ppm per combiner slot.
  The script charges every overflow and higher combiner term at the
  maximum. A separate age-dependent law covers the nonempty direct
  masks of all 13 classes locally.
* Each ring slot 10 through 48 admits both first-contact sides with
  probability 1/1024 each after ten free bits. At this constant rate
  q = 18 alone consumes at least 4.011 times the remaining path room
  and 1.470 times the whole pair budget from its diagonal alone.
* For every q from 13 through 23, target suffix 975 belongs to a
  class of 6,710 suffixes. Its direct diagonal cost exceeds the
  model upper estimate at 620 ppm by at least 0.5%. This estimate
  also bounds all lower rates. A smaller rate replaces some marks
  with blanks, while both overflow charges and combiner coefficients
  are bounded at the larger rate. This comparison only concerns the
  last step, so no monotonicity of future states is assumed.
* If each of those loads instead uses a rate from 620 to 1,954 ppm,
  their combined model path excess is **at least 120.68%** of the
  remaining path room. This permits a different constant for each
  load. Combiner terms are entirely omitted in this lower bound.

## Lower bound calculation

For a block with s branching slots, the three active outcomes per slot
each have probability h/2. The total probability of joining and staying
is (1−2^(−s))h. Keep the outcomes at the lower rate a. Drop surplus
joins that stay. Count each other surplus mark as a blank, leaving the
outgoing donor status unchanged. Given j retained non-staying marks,
allow at most 5−j surplus marks. For each remaining donor the blank
mass is 1−3sh/2 and the surplus mass is
(3s/2−1+2^(−s))(h−a). Their sum decreases with h and the conditional
surplus fraction increases. The partial binomial mass is therefore
smallest at the upper endpoint. This proves the lower comparison
without assuming that a donor on the target dominates an off-path donor.

Keep at most four continuing donors at block boundaries, dropping
larger counts. Drop bins at or above 980. Round all nonnegative
transition entries and convolutions down to multiples of 2^(−220).
The resulting sum is a submeasure of the idealized transfer with
marks possibly weakened. No floating-point rounding, sampling or
implementation-specific probability thresholds enter this comparison.

The witnesses give no lower bound near the budget for the actual game.
A successful bound must justify how the rare exits are weighted, retain
more information about them, or use a different comparison.
