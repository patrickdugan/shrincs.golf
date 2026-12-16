# Track 2: q=11 bucket audit and Split 0 factorization

Source pin: [08140be8](https://github.com/patrickdugan/shrincs.golf/commit/08140be8d7527a40eaa48a4d3bedb00855cf256d).
[Replay script](https://github.com/patrickdugan/shrincs.golf/blob/108fd0a5f121fbbc259e45cff0622a9660b89c81/research/worker-a-lean/checks/track2_split0_audit.py).
Python 3.12.16, NumPy 2.3.5, single-threaded. Tested pinned Python geometry and rank kernels with exact integer and rational arithmetic. The q=11 C++ output was read from its pinned receipt and the endpoint selection recomputed independently; C++ was not rerun.

## What the q=11 transfer bills

The seven fields of the archived row are the unconditioned direct control, then direct/transfer/marked for quiet and active roots. The selected bound is the minimum of the **sum** of transfer buckets, the unconditioned direct control plus both marked buckets, and the cohort upper. The marked envelopes in the raw row can exceed the transfer envelopes; they are bounds, not a measured partition of transfer mass.

| Field | Quiet, in coverage caps | Active, in coverage caps |
|---|---:|---:|
| Direct | 0.00297121291 | 0.702511995 |
| Transfer | 107,164.539542 | 5.18235390878e20 |
| Marked | 122,762.921744 | 5.28530291437e20 |

Control direct: 0.705121977 caps. Transfer sum wins the intersection. The active share of this selected sum is exactly 3234942034473295907127296/3234942034473296576072489. None of these bounds is evidence that the native coverage violates the cap.

## Split 0: valid factorization and why it cannot close Water alone

At fixed **complete donor paths**, masks and reader identities are constants. For a block whose two unmasked-reader sets are disjoint, the ranks are functions of disjoint independent donor words (and each rank counts its own admissible target words). Therefore the joint raw-rank moment factors in that block. This does not justify multiplying separately path-averaged means: geometry, masks and the donor split counts can still be shared random variables. Nor does the raw moment identity commute with clipping the full product.

For opposite first bits, blocks 0 and 1 are before wrap: each sibling is at depth at most 11, and flipping its final bit preserves the leading bit. The exact scan checks all 4,092 sibling positions through those depths. Direct and virtual-mask fixtures at q=5–8 have positive rank on both sides and disjoint early reader sets. At a later block, two distinct opposite-prefix targets can have the same normalized prefix; the fixtures then have two shared readers. Direct enumeration of 1,416,100 donor-word pairs per fixture gives joint rank moment / product of marginals = 17712628519271/10765492071680 (about 1.6453). Unconditional factorization across ring blocks is therefore not valid. Use a joint kernel or keep a safe bound when potential readers overlap.

Separately, setting the entire Split 0 term to **zero** in the current receipt changes no selected Water pair bound. If E = min(sum of all split estimates, union cap), removing term h changes E to min(E, sum of estimates other than h). At each of the four loads, the remaining terms still sum above E. This is an exact negative result about the current accounting, not a lower bound on true Water.

| q | Current pair / room | If Split 0 is free | Minimum split terms to change in the current split sum, even if each became zero |
|---:|---:|---:|---:|
| 5 | 2.45431912743 | 2.45431912743 | 11 |
| 6 | 77.3083098376 | 77.3083098376 | 23 |
| 7 | 1375.54451665 | 1375.54451665 | 32 |
| 8 | 9956.04883546 | 9956.04883546 | 36 |

The last column holds all other branches of the bound and the diagonal/late charges fixed. It takes the largest split bounds to zero first and stops where the remaining split sum plus diagonal and late would be strictly below one. It measures how little leverage a single-term improvement has, not how many true cases must be removed.

**Decision:** stop optimizing Split 0 in isolation. To move the reported bound, replace the all-partner union cap with a joint clipped-rank bound across the early splits, or tighten enough of the per-split sum to make it beat the cap. If retaining blockwise independence, condition on fixed geometry, use disjoint-reader factors, and charge collided-reader blocks jointly. For q=11 coverage, focus on the active bucket; quiet-only refinements leave the selected estimate essentially unchanged. No Lean or submission files touched.

## Replay

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B research/worker-a-lean/checks/track2_split0_audit.py
```

```text
q=11 archived bucket endpoints (exact; in cap units)
control 288458683/5575186299632655785383929568162090376495104 cap units 0.705121976799
quiet_direct 311166693/1427247692705959881058285969449495136382746624 cap units 0.00297121290962
quiet_total 668945193/85070591730234615865843651857942052864 cap units 107164.539542
quiet_marked 47894613/5316911983139663491615228241121378304 cap units 122762.921744
active_direct 574781929/11150372599265311570767859136324180752990208 cap units 0.702511995461
active_total 359150713/9444732965739290427392 cap units 5.18235390878e+20
active_marked 366285349/9444732965739290427392 cap units 5.28530291437e+20
selected sum_totals active share 3234942034473295907127296/3234942034473296576072489
intersections in cap units {'sum_totals': '5.18235390878e+20', 'control_plus_marks': '5.28530291437e+20', 'cohort_upper': '2.83206088094e+22'}
q; original; after replacing only split 0 with zero; slack in early min; minimum zeroed split caps
5 2.45431912743 2.45431912743 4.10130588094 11
6 77.3083098376 77.3083098376 114.683763982 23
7 1375.54451665 1375.54451665 1616.46799614 32
8 9956.04883546 9956.04883546 9683.73085329 36
no-wrap sibling checks 4092
q; early products by block; shared readers at later convergent block
5 ['2607/70', '1'] [0, 1] joint/marginal-product 17712628519271/10765492071680
6 ['2607/70', '1'] [0, 1] joint/marginal-product 17712628519271/10765492071680
7 ['2607/70', '1'] [0, 1] joint/marginal-product 17712628519271/10765492071680
8 ['2607/70', '1'] [0, 1] joint/marginal-product 17712628519271/10765492071680
```
