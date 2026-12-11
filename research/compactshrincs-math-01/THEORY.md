# CompactSHRINCs: exact capacity and work bounds

Date: 2026-12-11. This note studies the stateful one-time layer. The starting
repository commit is `fe281f4f52a2a28e3776505ec6498cceaea702cc`.

## 1. Model and scope

There are `ell >= 1` independently addressed hash chains. Chain `i` has `a_i`
steps, with positions `0,...,a_i`. A signature carries one `n`-byte value from
each chain. Write `x_i` for the number of remaining steps that verification
must perform. The signer releases the value at position `a_i - x_i`.

The codebook `C` is a subset of `product_i {0,...,a_i}`. Its payload occupies
`n * ell` bytes. A disclosed vector `x` lets an attacker compute every vector
`y <= x` coordinatewise. Therefore an encoding that excludes these direct
derivations uses an antichain: distinct codewords are incomparable. This
statement models forward computation on distinct, addressed chains. Hash
collisions, preimages and reuse of a one-time key require further arguments.

Define the full chain work and verification work by

\[
K=\sum_{i=1}^{\ell}a_i,\qquad V(x)=\sum_{i=1}^{\ell}x_i.
\]

Generating all chain endpoints uses `K` chain steps. Signing the exposed
values from their starts uses `K - V(x)` steps. These counts exclude seed
derivation, endpoint compression and authentication of the leaf. They measure
logical hash-chain steps. An implementation's compression and cycle counts
need separate measurement.

A fresh digest query returns a uniform value in `Omega = {0,...,2^b-1}`.
A deterministic partial decoder

\[
D:\Omega\longrightarrow C\cup\{\bot\}
\]

rejects some answers. Let `N=|C|`, `M=2^b`, `m_c=|D^{-1}(c)|`,
`p_c=m_c/M`, and `p=sum_c p_c`. Independent trials continue until acceptance,
so their expected count is `G=1/p` when `p>0`.

The current SHRINCS randomizer and leaf binding remain assumptions of this
model. The pinned draft derives `R` through a secret PRF and binds the leaf to
both message hashing and grinding. A public predictable replacement for `R`
would need a different security argument.

## 2. Decoder capacity theorem

**Theorem 1.** Suppose every codeword has at most `r` digest preimages. Then

\[
p\leq\min\{1,rN/2^b\},\qquad
G\geq\max\{1,2^b/(rN)\}.
\]

For a fixed set `T subseteq C`, an independent digest trial satisfies

\[
\Pr[D(U)\in T]\leq \min\{1,r|T|/2^b\}.
\]

**Proof.** The accepted fibers are disjoint, so their union contains
`sum_c m_c <= rN` elements. Restricting the same sum to `T` gives the target
bound. The mean of a geometric variable with success probability `p` is
`1/p`. This proves both statements.

For `N <= 2^b`, choose a bijection `unrank:{0,...,N-1}->C` and define

\[
D(u)=\begin{cases}\operatorname{unrank}(u),&u<N,\\
\bot,&u\geq N.\end{cases}
\]

Every accepted word has one digest preimage. The construction attains
`p=N/2^b` and `G=2^b/N`; each specified codeword has unconditional probability
`2^{-b}` per raw digest trial. Given acceptance, its probability is `1/N`.
These are different experiments and both quantities enter the analysis.

Using `u mod N` on all digest answers instead assigns roughly `2^b/N`
preimages to each word. A fixed target then receives probability about `1/N`
per raw trial. The rejection test is part of the verifier's security logic.

### A bound that also covers biased decoders

**Theorem 2.** Let `C_h` be the result of the signer's first accepted trial,
and let `U_f` be an independent fresh digest trial under the same decoder.
Then

\[
\Pr[D(U_f)=C_h]
=\frac{\sum_c p_c^2}{p}
\geq\frac pN
=\frac1{GN}.
\]

**Proof.** The first accepted output has distribution `Pr[C_h=c]=p_c/p`.
Independence gives the equality. Cauchy--Schwarz gives
`(sum_c p_c)^2 <= N sum_c p_c^2`.

Equality holds when the positive fibers all have the same size and occupy
all `N` codewords. Thus a requirement that this average replay probability be
at most `2^{-lambda}` imposes the necessary condition

\[
\boxed{\log_2 N+\log_2 G\geq\lambda.}
\]

This is a lower bound on a particular attack experiment. It also covers a
decoder with uneven fibers; choosing a biased map cannot evade it. The
statement assumes the signing trials and final trial are fresh and have the
specified distribution. Message-dependent decoders require the corresponding
cross-distribution calculation.

## 3. Exact codebook counts

For equal caps `a_i=w-1` and exact remaining work `v`, the constant-sum
codebook has size

\[
N_{\ell,w}(v)=[z^v](1+z+\cdots+z^{w-1})^\ell.
\]

It is an antichain: coordinatewise comparison and equal sums force equality
in every coordinate. Counts follow the integer recurrence

\[
N_{0,w}(0)=1,\quad N_{0,w}(v)=0\ (v\ne0),\qquad
N_{\ell,w}(v)=\sum_{j=0}^{w-1}N_{\ell-1,w}(v-j),
\]

where counts at negative indices are zero. An independent formula is

\[
N_{\ell,w}(v)=\sum_{j=0}^{\min(\ell,\lfloor v/w\rfloor)}
(-1)^j {\ell\choose j}{v-jw+\ell-1\choose\ell-1}.
\]

For unequal caps,

\[
N_{\boldsymbol a}(v)=[z^v]\prod_i(1+z+\cdots+z^{a_i}).
\]

Each recurrence counts integer vectors exactly. A rank/unrank pair provides
the bijection needed in Theorem 1 without materializing the codebook.

The maximal-antichain result for equal chains is established in Zhang, Cui
and Yu, *Revisiting the Constant-sum Winternitz One-time Signature with
Applications to SPHINCS+ and XMSS*, Theorems 3 and 4. That paper also gives
enumerative encoding. The present note uses that result and proves the
resource-constrained versions below.

## 4. Capacity under a verification ceiling

**Theorem 3.** Fix chain caps `a_i`, put `K=sum_i a_i`, and require every
codeword to satisfy `V(x)<=V`. The largest possible antichain has size

\[
\boxed{
W(\boldsymbol a,V)
=[z^{\min(V,\lfloor K/2\rfloor)}]
\prod_i(1+z+\cdots+z^{a_i}).}
\]

**Proof.** A product of finite chains admits a decomposition into saturated
symmetric chains. Here is a construction. The rectangle
`{0,...,a} x {0,...,b}`, with `a<=b`, decomposes into chains indexed by
`j=0,...,a`:

\[
(j,0),(j,1),\ldots,(j,b-j),
(j+1,b-j),\ldots,(a,b-j).
\]

The first and last ranks are `j` and `a+b-j`. Every point belongs to exactly
one chain: its index is `min(x,b-y)`. If `a>b`, exchange the coordinates.
Inductively multiply each symmetric chain in the first `ell-1` factors by
the final factor and apply this rectangle construction. The resulting
chains are saturated and their endpoint ranks sum to `K`.

For `V<=floor(K/2)`, a symmetric chain intersects ranks at most `V` precisely
when it meets rank `V`. Each such chain contains one rank-`V` point. An
antichain takes at most one point from each chain, giving the coefficient
at `V` as an upper bound. The complete rank-`V` layer attains it. When
`V>=floor(K/2)`, all symmetric chains meet the middle layer, which attains
the upper bound for the whole product.

This proves optimality over all codebooks that exclude direct forward
derivations. It covers codebooks assembled from several ranks.

### An upper bound independent of chain lengths

**Theorem 4.** Any antichain of nonnegative integer vectors of length `ell`
with coordinate sum at most `V` satisfies

\[
\boxed{|C|\leq {V+\ell-1\choose\ell-1}.}
\]

**Proof.** Map a vector `x` to

\[
f(x)=(x_1,\ldots,x_{\ell-1},V-\sum_{i<\ell}x_i).
\]

The image is a nonnegative vector of sum `V`. If two codewords have the same
image, their first `ell-1` coordinates agree. They are comparable because
only their final coordinate can differ. The antichain condition forces them
to coincide. Thus `f` is injective. Stars and bars counts its possible
images as the displayed binomial coefficient. For `ell=1`, both sides are
one.

Combining this with Theorem 1 yields

\[
G\geq\frac{2^b}{r{V+\ell-1\choose\ell-1}},
\]

with the additional trivial bound `G>=1`. Combining it with Theorem 2 gives
the same necessary inequality with `b-log2(r)` replaced by a demanded
average replay exponent `lambda`.

At `V=240`, `b=128` and `r=1`, the lower bounds are:

| Chains | Payload at 16 bytes/chain | log2 capacity upper bound | log2 mean trials lower bound |
|---:|---:|---:|---:|
| 18 | 288 B | 86.977681 | 41.022319 |
| 19 | 304 B | 90.818983 | 37.181017 |
| 20 | 320 B | 94.587864 | 33.412136 |
| 21 | 336 B | 98.288304 | 29.711696 |
| 22 | 352 B | 101.923892 | 26.076108 |

For 20 chains this permits fewer than `2^94.588` codewords at 240 chain
steps, even when chain lengths can grow without limit. A singleton-fiber
128-bit decoder therefore needs at least `2^33.412` trials on average.

The same inequality gives a simple necessary verification floor for bounded
grinding. These numbers grant arbitrarily long chains:

| Chains | Minimum V allowing mean trials <= 2^16 | Minimum V allowing mean trials <= 2^20 |
|---:|---:|---:|
| 18 | 682 | 578 |
| 19 | 555 | 474 |
| 20 | 462 | 398 |
| 21 | 393 | 341 |
| 22 | 339 | 296 |

For example, the 20-chain first-column threshold is the smallest integer
`V` satisfying `binom(V+19,19)>=2^112`. A finite key-generation budget can
raise these floors.

## 5. Balanced lengths maximize capacity at fixed total chain work

Let `P_a(z)=1+z+...+z^a`. For `0<=a<=b-2`, direct subtraction gives

\[
P_{a+1}(z)P_{b-1}(z)-P_a(z)P_b(z)
=z^{a+1}+z^{a+2}+\cdots+z^{b-1}.
\]

All coefficients on the right are nonnegative. Multiplying by the other
chain polynomials preserves the coefficientwise inequality. Repeatedly
moving one unit from a longest cap to a shortest cap terminates when all
caps differ by at most one. At each step, every rank count weakly increases.

**Corollary 5.** Among `ell` chains with total cap `K`, balanced caps maximize
the capacity in Theorem 3 for every verification ceiling. If
`K=ell*a+t`, `0<=t<ell`, the optimal polynomial is

\[
P_a(z)^{\ell-t}P_{a+1}(z)^t.
\]

Allowing a budget `sum_i a_i<=K` gives the same optimum, since extending a
cap only adds nonnegative polynomial coefficients and enlarges the allowed
poset. Consequently, searching arbitrary unequal caps adds no capacity
within this model. Mixed lengths remain useful for spending a total budget
that is indivisible by `ell` or for implementation constraints.

For `ell=20`, `K=480` and `V=240`, the optimal caps are all 24, giving

\[
N=[z^{240}](1+z+\cdots+z^{24})^{20}
=111661007250517885803364475.
\]

This is `86.5292559424` bits of codebook capacity. With `b=128,r=1`, the
mean trial count is at least `2^41.4707440576`, about `3.04746e12`.
This fixed-work calculation strengthens the unrestricted-chain bound.

## 6. Fresh adaptive-query accounting

Consider a classical random oracle and the complete transcript `F_t` before
a fresh oracle query. The next input, decoder and target set may depend on
`F_t`. Assume the decoder's fibers have size at most `r`, and its target set
`T_t` is fixed before that answer is sampled. Conditional on `F_t`, the
fresh answer is uniform, so

\[
\Pr[D_t(U_t)\in T_t\mid F_t]\leq r|T_t|/2^b.
\]

Summing these conditional bounds gives a union bound of
`sum_t r|T_t|/2^b`, capped at one. Independence between success events is
unnecessary.

The number of signed leaves affects `|T_t|` according to the actual input
encoding. When a hash input commits to one leaf and that leaf has released
one codeword, each query addresses one target. The digest-replay term is
then at most `Qr/2^b` for `Q` fresh trials. Charging `Q` to total work
already counts the trials spent across different leaves. A message hash
shared by many selectable leaves can expose several targets to one answer;
the appropriate bound uses that target-set size. The domain separator and
leaf serialization determine which case applies.

This argument concerns answers sampled after their targets were fixed.
Earlier queries and targets selected from those earlier answers need their
own term. Secret-derived randomization is relevant at this boundary.

### Public deterministic grinding: a counterexample

Suppose a signer uses a predictable leaf, only public hash inputs, and a
public rule that returns the first accepted counter for each message.
Assume its accepted codewords are independent and uniform over `N` words
for distinct messages. An adversary can evaluate the same rule before
requesting a signature. After about `sqrt(N)` accepted messages, a birthday
collision yields distinct messages with the same codeword. The adversary
requests a signature on one and places its chain values alongside the
other message's public counter to forge the other.

The preprocessing costs on the order of `G*sqrt(N)` raw trials. For the
injective rejection construction, this is `2^b/sqrt(N)`. This attack fits
the stated public deterministic variant. The pinned SHRINCS draft instead
derives its message randomizer from a secret PRF, so the argument does not
transfer to that construction. Retaining the secret-derived randomizer is
an explicit condition of the proposed compact decoder.

## 7. Finite grinding and remaining proof obligations

For `B` fresh attempts, independent success probability `p` gives

\[
\Pr[\text{all attempts reject}]=(1-p)^B\leq e^{-pB}.
\]

The exact integer expression is available when `p=N/2^b`. Across `L`
signing events, the union bound is `L(1-p)^B` provided each attempt has the
claimed conditional freshness property. Across every `m`-bit message under
one fixed key it is `2^m(1-p)^B`; this is a different completeness
requirement. A counter wrap changes freshness and must be specified.

The preceding results justify capacity and digest-search statements. A
full security theorem still has to establish:

* The concrete hash-chain construction's preimage and merge bounds, with
  every chain address and step encoded unambiguously.
* Security of the secret PRF and the randomizer's behavior against queries
  made before a signing request, including retries and repeated messages.
* The Merkle-root binding reduction and the effect of every published node
  in a cached authentication path.
* A state transition that spends each one-time key once, including failure
  and rollback behavior. Coordinatewise combinations of multiple disclosed
  words require a different codebook analysis.
* Canonical signature parsing and a precise choice between ordinary and
  strong unforgeability. A second accepted encoding of an already signed
  message is relevant to the latter game.
* A quantum-oracle proof for any quantum security claim. The conditional
  fresh classical-query argument above does not apply to superposition
  queries. Generic search against a marked fraction `2^{-b}` has the
  `2^{b/2}` query scale, and the 16-byte chain values need their own quantum
  analysis.

The stateless SHRINCS.golf contract also counts honest signing work in its
adversary budget and allows `2^40` signing requests. Its theorem cannot be
imported into a stateful wallet through a parameter substitution. The
stateful game must explicitly specify its leaf allocation and lifetime.

## Sources

1. Kaiyi Zhang, Hongrui Cui and Yu Yu, *Revisiting the Constant-sum Winternitz
   One-time Signature with Applications to SPHINCS+ and XMSS*, CRYPTO 2023,
   Theorems 3 and 4 and Section 3. [Author institute PDF](https://www.sqz.ac.cn/Public/Uploads/uploadfile/files/20240117/2023yuchengguolunwen1.pdf).
2. Andreas Hülsing, Mikhail Kudinov, Eyal Ronen and Eylon Yogev,
   *SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost*, 2022, Section 3.
   [NIST-hosted paper](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf).
3. SHRINCS specification, commit `4a01ad55578d83931ffa4b29f6a8931691725a12`.
   [Pinned source tree](https://github.com/SHRINCS/shrincs-bip/tree/4a01ad55578d83931ffa4b29f6a8931691725a12).
4. The local stateless research starting point and its stated proof gaps:
   [FRAMEUP-03 report](https://github.com/patrickdugan/shrincs.golf/blob/fe281f4f52a2a28e3776505ec6498cceaea702cc/research/shrincs-frameup-03/REPORT.md).

Theorems 1, 2, 4 and the balancing identity have direct proofs above. The
product-chain decomposition in Theorem 3 is included to make its mixed-cap
and verification-ceiling extension explicit. Formal verification status is
recorded separately by the accompanying build receipt.
