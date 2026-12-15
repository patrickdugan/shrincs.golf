# Layer-0 iid kernel diagnostics

The aggregate path and pair room inequalities remain open. This checkpoint checks only the finite residue kernels at the beginning of the proposed calculation.

## Exact results

The layer convention agrees with `checks/water_fixed.py`: layer i contains i+1 bits, including the root bit. Before depth-word constraints, the number of labelled donors sharing the target's 11-bit seam prefix is Binomial(q, 1/2048). All 32 mixture normalizations and first moments pass.

At layer 10 the OffPrefix conditional atom bound is 1/2047. For layers 14 and 15 the maximum conditional residue mass, over every excluded seam prefix and every residue, is 15/32752. The unnormalized OffPrefix submass bound is 15/32768. The latter includes the factor 2047/2048 and cannot be used as a conditional density with an additional OffPrefix mixture weight.

After a fixed divergence bit, age 15 (counting that bit as age 1) contains 14 independent bits, so the maximum residue atom is 1/2048. Fifteen fresh bits suffice for 15/32768. The cooldown exclusion of equality and either adjacent-parent offset holds for ages 1 through 10.

Two target pairs with the same split layer can have different subsequent residue geometry. At layer 11, the pairs of prefixes (0,2204) and (0,2203) split at the root but their exact union masses are 1/1024 and 1/2048. A calculation grouped by split layer must average the remaining relative residue configurations.

## Receipt

Script commit: `5cbd6cc147cf35e81ff976df34275ee98f1fce7a`.

```sh
python3 -B research/worker-a-lean/checks/water_age_iid_kernel.py
```

Python 3.13.5, assertions enabled. Exit status 0. Linux maximum RSS 95,644 KiB; process swaps 0; cgroup memory.swap.current and memory.swap.peak both 0. SHA-256 of the tested script:

`4cb38cac2ab35b6f1ecc6822bbdcc93e378587baf7d625b5009d6bdfd1f9c59b`

```text
binomial seam mixture: all 32 loads PASS
layer 10: conditional=1/2047; submass=1/2048
layer 14: conditional=15/32752; submass=15/32768
layer 15: conditional=15/32752; submass=15/32768
age 15 (14 free bits): conditional=1/2048
15 fresh bits after divergence: density cap PASS
cooldown ages 1..10: equality/adjacent-parent exclusion PASS
same-split pair union masses: 1/1024 and 1/2048
KERNEL_DIAGNOSTICS_PASS; PATH_ROOM_OPEN; PAIR_ROOM_OPEN
```

The full ten-block shared-word CDF and weighted signed finite differences have not been aggregated. In particular this script does not establish either room inequality, and no Lean declaration or submission change is included. Lean and Lake were absent from the execution environment; direct git network access failed to resolve github.com. The tested text was committed through the authorized GitHub connector and the returned blob SHA matched the locally tested script.
