# Track 2: simultaneous early-partner bound

This combines the [archived support cap and diagonal receipts](https://github.com/patrickdugan/shrincs.golf/blob/08140be8d7527a40eaa48a4d3bedb00855cf256d/research/worker-a-lean/audit/joint_rooms.json) with the clipped-product inequality already used for early pairs in [Water's shared-history accounting](https://github.com/patrickdugan/shrincs.golf/blob/08140be8d7527a40eaa48a4d3bedb00855cf256d/research/worker-a-lean/WATER_BIN.md#shared-histories). It is an independent post-processing bound; it does not recompute the underlying coverage or diagonal estimates.

## Same-history bound

For a single donor history let U(x) be the nonnegative clipped single-target bin price, let E contain eligible ordered early pairs of distinct positive endpoints, and let K be the deterministic cap on the total number of positive endpoints from interval_support. The early term is bounded by the ordered sum of U(x)U(y) over E. On each unordered edge apply 2U(x)U(y) ≤ U(x)²+U(y)². The sum is thus at most

    Σ_x degree_E(x) U(x)^2 ≤ (K-1) Σ_x U(x)^2.

Averaging over histories and using the same Water room normalization, the early bound is at most (K−1)D, where D is the current certified upper estimate on the diagonal. No factorization across partners or histories is needed. Keep the old late bound L and intersect the old reported total with K·D+L. There is no extra factor of two: the arithmetic-geometric-mean inequality already counts both orders.

The bound is sharp given only K and the clipped second moment: equal positive prices on a complete early-pair graph attain it. This is not an assertion that such a graph can be attained by the native donor geometry.

## Exact arithmetic outcome

| q | Previous pair / room | New upper bound |
|---:|---:|---:|
| 4 | 0.0664956712 | 0.0251786746 |
| 5 | 2.4543191274 | 1.3239397170 |
| 6 | 77.3083098376 | 54.2514387323 |
| 7 | 1,375.54451665 | 1,222.09102341 |
| 8 | 9,956.04883546 | 4,536.16142003 |

No previously open row passes. The aggregate is unchanged at printed precision (~4.21e24). For q=5, holding the current late charge fixed, a sufficient next target is either a support cap of **11,800** instead of 15,625 at the current D, or D strictly below **6.39786436611e−5** (rounded display of (1−L)/K) at the current support. At q=6–8, the *existing estimate* for the direct diagonal alone exceeds the corresponding diagonal target. Consequently tightening only the virtual diagonal term in this particular budget cannot certify those loads unless the direct estimate, the support cap, or the coupling changes too.

## Replay

`python3 -B research/worker-a-lean/checks/track2_early_moment.py`

The Python replay uses Fraction arithmetic on the pinned fields and checks all 16,384 small weighted-graph cases, with 675 nonzero equality cases. No C++ regeneration, Lean build, or submission changes.

```text
graph fixtures 16384 nonzero equality cases 675
q; old; revised; moment-only early; strict diagonal target; direct diagonal; largest support cap allowing pass
4 0.0664956711736 0.0251786746265 0.0251506718363 0.000244135287844 5.91259847319e-07 162815
5 2.45431912743 1.32393971697 1.32352131339 6.39786436611e-05 5.38587750755e-06 11800
6 77.3083098376 54.2514387323 54.2474023466 1.34528645191e-05 3.21602039148e-05 1361
7 1375.54451665 1222.09102341 1222.0609219 3.89841044505e-06 0.000140335008033 199
8 9956.04883546 4536.16142003 4536.12506742 1.03357906257e-06 0.000477503123265 200
9 124255373.849 124255373.849 155318746.817 0 0.00132258730133 0
10 2.31602482332e+12 2.31602482332e+12 2.89502740763e+12 0 0.00307444216028 0
11 1.96938186931e+21 1.96938186931e+21 2.46172607675e+21 0 0.00613598256187 0
loads improved 5
aggregate before 4.21097885062e+24 after 4.21097885062e+24
```
