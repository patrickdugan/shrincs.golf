# Worker A (MeanTable) Lean Proof Stack — Verified Checkpoint

Base branch/commit: esearch/frameup-05-gate2 @ 12506a47fc04f59e2ea84aef1e4b8d848bb295a3.
submission/ is completely untouched (1,000 entries preserved; no claim or native edits).

## Verified, .olean-Built, Axiom-Clean Modules (10 files, 22,215 lines, 0 warnings, 0 sorries)
All 10 modules build cleanly under Lean 4.33.1 when copied into ShrincsGolfCandidate/Match/Tapered/ and depend ONLY on [propext, Classical.choice, Quot.sound] (0 sorryAx, 0 
ative_decide):

1. CodeWMean.lean (5,580 lines): Negative association + FnaTab (126 sorted 5-tuples), exact E0/E1/E2 (all 34 symmetry classes), sign-free CovSummary monoid (covAddMask, covMerge, covEval), cdf5_avgK_le_covEval, CovSummary.Sound.zero/addFresh/merge. (Note: split checkAllE2_le4_true by c to drop single-thread peak RSS from 5.49 GiB to < 3.5 GiB before final submission/ integration.)
2. CodeWMeanFactor.lean (487 lines): Measure-level reduction owMean_of_avgPaths_le from RowMean p (q - 1) in ENNReal to pure rational expectations over Fin q -> PathID and 10 independent 5-step depth blocks.
3. CodeWMeanSingle.lean (1,097 lines): Single-donor delta-to-renewal geometry (delta_zero_root, on/off_step_*), two-sided pointwise hazard sandwich (pwLoQ, pwLo_sandwich_path), splitPath prefix/suffix independence, conditional_pwLo_sandwich_path.
4. CodeWMeanChain.lean (1,267 lines): 17-state RState / 22-state StepState abstract renewal chain, RStateLe/StepLe poset, hybrid_iid_dom, sandwich_step_le, hazard_step_mono, lockEval_mono, lastBlockEval_mono, chainEval_mono.
5. CodeWMeanComb.lean (1,031 lines): mcDirect vs mcOf, hasComb, prefix_extra_to_layer10, pair_ready_of_extra, pays_unique_row, vgPaths_occurs/short/deep/pair_short/bothDirect_weighted_le.
6. CodeWMeanDP.lean (810 lines): Exact finite-support lockProb/lastBlockProb, exact multi-donor ingMultiVal (monotone under VecLe, permutation-invariant), oldCovSummary_sound, dp_backward_sound (requires zero monotonicity on y!).
7. CodeWMeanSingleDom.lean (3,325 lines): Full-horizon (d < 49) two-sided hazard sandwich, simultaneous backward induction single_layer_dom, 12-divergence-class seam reduction, and main direct domination theorem **direct_avgPaths_le_seam**.
8. CodeWMeanKernel.lean (1,879 lines): Executable stepPMF/lockPMFList/lastBlockPMFList, integer-ceiling pmfLeScaled_of_check, computable VecLe checker (ecLe_of_projCheck), disjoint group convolution, FAR stay/leave binomial split + jump-cap tail (ar_split_le_jumpCap), and covEval_le_covEvalNat (denominator 10^9).
9. CodeWMeanRingComb.lean (1,978 lines): Exact +-3 geometry (othDirect_delta_iff), cooldown_hit3, conditional_hit3_pCard_all, single_layer_dom_reset3 (proving u0 = +-3 matches C4_0 -> C4_1 -> C4_2 -> W2 -> FAR), single_layer_dom_pJoin/other, and per-block ring telescoping (vgPaths_blockPayoff_telescope_le).
10. CodeWMeanPrefixComb.lean (4,761 lines): layer10_delta13_diff_root, vgPaths_layer10_bothDirect_le, splitPath_index_cond_le, single_layer_dom_after10_onP (resolving the M=47, u_47=1102 zero-gap counterexample), deep_impossible_of_lt11, vgPaths_deep_bound, vgPaths_prefix_l9/le8/cascade_le.

## Remaining Work to Close MeanTable (30 loads)
1. **Weighted combiner bridge (CodeWMeanBridge.lean)**: Add 11-way first-hit-block suffix domination (zero gap), on0_no_hit_trees9 (exact 0 hits for d = 0..9 from ON_0), tighten prefix/cascade/deep weights with remaining-block payloads, and wire per-block ring combiner into owMean_of_bounds : RowMean p (q - 1).
2. **Certified integer-ceiling tables & decide +kernel checker (CodeWMeanTables.lean)**: Certify the 17 q-independent lockPMFNat/lastBlockPMFNat tables via pmfLeScaled_of_check + executable pure-Nat dpCheckNat/seamCheckNat (with Tier-3 MAX/ON_P fast-path).
3. **30-load witness generation & replay**: Fix the high-q (q >= 11) quotient projection (cap_pure/cap_mix overflow at q >= 8; q = 4 already verified < 1.0 at atio = 0.98503), emit compact y_0..y_6 witness tables, verify q = 11 (RowMean origin 10) first, then all 30 loads, consolidate into <= 1,000 submission/ entries, and re-run single-thread RSS + submission checker.
