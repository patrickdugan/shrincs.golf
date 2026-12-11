# COMPACT-SF-01: stateful CompactSHRINCS mathematics

Date: 2026-12-11. Research base: `fe281f4f52a2a28e3776505ec6498cceaea702cc`.
Official SHRINCS source: `4a01ad55578d83931ffa4b29f6a8931691725a12`.

## Result

An exact 20-chain construction reaches a **320-byte WOTS+C payload**, giving
**404 bytes with a full height-4 authentication path** and **436 bytes with a
height-6 path**. Its digest search takes **65.663766618989 trials on average**
in the fresh-trial model. The official 32-chain codebook takes
65.675840287792 trials in the same model.

The construction uses radix 92. Every accepted word has 835 remaining
verification steps. Signing from chain starts uses 985 steps, and generating
the chain endpoints uses 1,820 steps per leaf. This establishes a precise
size/work candidate and an executable decoder. A security proof for the
complete signature construction remains open.

The same search reaches the requested payload range of 288 to 336 bytes:

| Chains | Radix | Verification links | Signing links | Payload | Full signature, 16 slots | Full signature, 64 slots | Mean digest trials |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 32, official baseline | 16 | 240 | 240 | 512 B | 596 B | 628 B | 65.675840 |
| 18 | 155 | 1,314 | 1,458 | 288 B | 372 B | 404 B | 65.645803 |
| 19 | 117 | 1,069 | 1,135 | 304 B | 388 B | 420 B | 65.672403 |
| **20** | **92** | **835** | **985** | **320 B** | **404 B** | **436 B** | **65.663767** |
| 21 | 73 | 721 | 791 | 336 B | 420 B | 452 B | 65.586334 |
| 22 | 60 | 596 | 702 | 352 B | 436 B | 468 B | 65.224111 |

The 20-chain row saves 192 bytes. Its payload is 37.5% smaller; the complete
16-slot signature shrinks by 32.2148%. Verification chain work rises by
595 links. The 21-chain row saves 176 bytes and needs 721 verification links.

These are logical chain counts. Digest trials, PRFs, public-key compression,
Merkle hashing and rank-decoder arithmetic need separate cost accounting.
No CPU timing or SHA-256 compression benchmark is inferred from the table.

## Exact count and decoder

Let `ell` be the number of chains, `w` the radix, and `v` the sum of remaining
verification steps. The valid vectors are

\[
C_{\ell,w,v}=\{x\in\{0,\ldots,w-1\}^{\ell}:\sum_i x_i=v\}.
\]

Their count is

\[
N_{\ell,w}(v)
=[z^v](1+z+\cdots+z^{w-1})^{\ell}
=\sum_{j=0}^{\min(\ell,\lfloor v/w\rfloor)}
(-1)^j{\ell\choose j}{v-jw+\ell-1\choose\ell-1}.
\]

Independent integer convolution and inclusion-exclusion agree on every
reported row and every retained frontier point. For the main candidate,

```text
N(20,92,835) = 5182193840560693000439807710448615436
N(32,16,240) = 5181241160064611531897369560287267312
2^128       = 340282366920938463463374607431768211456
```

Interpret a 128-bit grind digest as an integer `u`. Accept when `u<N`, then
unrank `u` into the codebook. All larger labels reject. Each accepted word
has exactly one digest preimage. Thus

\[
p=N/2^{128},\qquad G=1/p=2^{128}/N,
\qquad\Pr[\text{one fresh query hits a specified word}]=2^{-128}.
\]

The acceptance-conditioned codeword entropy is about 121.963 bits in this
candidate. The per-raw-query target probability uses the full 128-bit
domain because the verifier checks the rejection condition.

`compact_wots.py` implements exact counts, lexicographic ranking and
unranking. The receipt includes five explicit rank witnesses at the ends
and center of the 20-chain codebook.

### Porting convention

The current SHRINCS signer uses forward chain indexes. This study's digits
count remaining verification steps, so a port must set

```text
forward_index[i] = (radix - 1) - remaining_steps[i]
```

For `(20,92,835)`, the sum of forward indexes is 985. The official baseline
has equal signing and verification sums of 240, which hides this distinction.

### Search objective

Each table row minimizes **uniform radix first**, then the verification sum,
subject to `N >= N_baseline`. The second objective chooses the smallest sum
in the increasing half of the coefficient sequence. The preceding radix's
central coefficient and the preceding sum both fail the required count.

The complete two-resource frontier under the baseline mean-trial bound is
in `frontier.csv`: **281 nondominated verifier/keygen points**, over five
chain counts and uniform radices 2 through 256. The explicit radix limit
defines the search's scope. Different choices along the frontier can spend
more keygen work to lower verification work further.

![Exact verifier and keygen frontier at the original mean digest budget](frontier.svg)

## Capacity theorem and an obstruction

The written proof in `THEORY.md` establishes the following resource bound.
For chain caps `a_i`, total chain work `K=sum_i a_i`, and verification ceiling
`V`, the largest allowed antichain has size

\[
W(\boldsymbol a,V)
=[z^{\min(V,\lfloor K/2\rfloor)}]
\prod_i(1+z+\cdots+z^{a_i}).
\]

A symmetric-chain decomposition proves this formula. Balancing the caps
maximizes every rank coefficient at fixed `K`; the pairwise identity is

\[
P_{a+1}P_{b-1}-P_aP_b=z^{a+1}+\cdots+z^{b-1},\qquad a\leq b-2.
\]

This covers unequal chain lengths and codebooks using several ranks. The
underlying maximal-antichain result for uniform Winternitz chains appears
in Zhang, Cui and Yu's CRYPTO 2023 work. Our contribution here is the
resource-constrained derivation and its concrete use for this candidate;
see `SOURCES.md` for primary references.

A simpler bound allows chain lengths to grow arbitrarily:

\[
|C|\leq {V+\ell-1\choose\ell-1}.
\]

Project a codeword onto its first `ell-1` coordinates and pad the final
coordinate to total `V`. Equal images force two codewords to be comparable,
so the map is injective on an antichain. Stars and bars counts the images.

If a `b`-bit decoder permits at most `r` preimages per word, then

\[
\boxed{G\geq\max\left(1,
\frac{2^b}{r{V+\ell-1\choose\ell-1}}\right).}
\]

For **20 chains, a 128-bit digest, singleton fibers, and 240 verification
steps**, this gives **at least 2^33.412136 trials**, about 11.4 billion.
Holding total chain work to the official baseline's 480 links strengthens
the bound to **2^41.470744 trials**, about 3.05 trillion.

The 20-chain candidate therefore spends additional verification work. The
bound applies to the specified independent-chain forward-computation model.

The note also covers a biased decoder. If its acceptance probability is
`p=1/G` over `N` codewords, a fresh trial's average probability of matching
an honest accepted word is at least `1/(GN)`. This follows from
Cauchy-Schwarz and gives the necessary condition `log2 N + log2 G >= lambda`
for an average replay exponent `lambda`.

## Finite counter accounting

The pinned draft tries 65,536 counter values and serializes the counter in
two bytes. For a fixed message with fresh independent trials,

\[
P_{\rm fail}=(1-p)^{65536}.
\]

The proposed main candidate's decimal log evaluation is approximately
`P_fail = 2^-1450.964588`. An integer certificate gives the conservative
bound `P_fail <= 2^-998`, since `floor(65536*N/2^128)=998` and
`(1-p)^B <= exp(-Bp) <= 2^(-Bp)`.

The earlier golf parameters require a counter change when transported
into this specific stateful 128-bit singleton-fiber model:

| Chain tuple `(ell,w,v)` | Unbounded mean trials | Failure with 16-bit counter |
|---|---:|---:|
| `(20,66,512)` | 108,072.825406 | 54.5306% |
| `(22,43,397)` | 106,536.920625 | 54.0559% |
| `(21,54,441)` | 92,510.125477 | 49.2420% |

These projections change the decoder and context. They assess an attempted
stateful transplant; they make no claim about the original golf construction's
completeness, which uses its own 144-bit decoder, carries and retry budgets.

For a fixed 20-chain payload, a wider counter supplies another work tradeoff:

| Radix | Verification links | Unbounded mean trials | Counter bytes for conservative per-message `2^-134` bound | 16-slot wire bytes |
|---:|---:|---:|---:|---:|
| 92 | 835 | 65.663767 | 2 | 404 |
| 85 | 805 | 255.619316 | 2 | 404 |
| 74 | 671 | 4,075.829675 | 3 | 405 |
| 64 | 577 | 65,245.581229 | 3 | 405 |
| 55 | 509 | 1,043,240.356064 | 4 | 406 |

The integer certificate checks `floor(B*N/2^128)>=134`. Under the required
conditional freshness assumptions, a union bound over 64 signing events
then gives `2^-128`. The table concerns this declared completeness target.
Its counter-width choices include byte alignment and the stated conservative
bound.

With a finite cap `B`, the expected number of executed trials through
success or exhaustion is `(1-(1-p)^B)/p`. The tables label `1/p` as the
unbounded mean. The receipt records both values.

## Security and protocol scope

The work establishes exact codebook sizes and a digest-match calculation.
The official draft describes targets of 128 classical and 64 quantum
security bits. A concrete reduction for the new parameters must cover the
hash chains and the rest of the signature construction.

The proposed encoding keeps the secret-derived 16-byte randomizer and the
leaf binding in message hashing and grinding. It requires a separate
protocol suite identifier or equivalent public parameter binding. The wire
tables assume those suite parameters are fixed by the scheme and therefore
charge the existing fields. Per-signature suite bytes, if introduced, add
to the displayed sizes.

Each one-time leaf must be allocated safely. Earlier adversarial queries
need their own argument. A public predictable replacement for the randomizer
permits a birthday precomputation attack against the accepted codewords;
`THEORY.md` gives the attack and its assumptions. Leaf-specific hash inputs
also mean that a signing-lifetime multiplier in the fresh-query term needs
a reduction that supplies multiple targets to a single query.

The full proof must handle hash-chain preimages and merges, secret-PRF
randomization, Merkle binding, parser rules, state reuse and the selected
unforgeability game. A quantum-oracle proof remains a separate obligation.
The current classical finite-query lemma does not cover superposition queries.

The stateless recovery layer remains a separate research path. This branch
adds stateful math under `research/`; the solver submission and contract
files retain their starting bytes.

## Verification and deliverables

The Python replay performs **315 independent integer DP/formula comparisons**,
covering 34 candidate rows and 281 frontier points. The **15 test groups**
include literal small-codebook enumeration, exhaustive rank/unrank checks,
maximum matching for truncated mixed-cap posets, balancing checks, decoder
fiber checks and counter-exhaustion cases. Four generated artifacts replay
byte for byte.

**23 theorem declarations compile under pinned Lean 4.33.1.** The generic
proofs establish constant-sum incomparability, a finite decoder partition,
the `A<=N*r` fiber bound, and the exact threshold construction. Numeric
certificates evaluate four inclusion-exclusion expressions and check the
main candidate's arithmetic inequalities. The general counting identity
and its relation to the multiplicative binomial evaluator remain written
mathematics with independent Python checks. `LEAN_STATUS.md` records the
formal scope and axiom audit.

Reproduce from the repository root with Python's standard library and the
pinned Lean executable:

```sh
python research/compactshrincs-math-01/run_math.py
LEAN_BIN=/path/to/lean-4.33.1/bin/lean python research/compactshrincs-math-01/verify.py
```

`verify.py --python-only` selects the Python scope explicitly. The full
verification receipt is `verification.json`. `reproducibility.zip` contains
the research sources, proofs, reports and receipts, with `SHA256SUMS` for
the included files. The archive is committed beside this report.

The next mathematical task is a stateful reduction for the enumerative
decoder under the retained PRF/randomizer and leaf domains. The main row
`(20,92,835)` and the 21-chain alternative supply exact parameters for that
proof. An implementation benchmark can then price ranking, cached chain
work and authentication separately.
