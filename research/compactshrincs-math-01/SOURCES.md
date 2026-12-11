# Sources and cryptographic scope

Research date: 2026-12-11. This note records primary sources used for
`compactshrincs-math-01`. Arithmetic in the accompanying report concerns the
stateful WOTS+C core.

## Pinned upstream specification

[SHRINCS version 0.2.0](https://github.com/SHRINCS/shrincs-bip/blob/4a01ad55578d83931ffa4b29f6a8931691725a12/SHRINCS.md),
commit `4a01ad55578d83931ffa4b29f6a8931691725a12`, dated 2026-12-10.
The fetched document has Git blob SHA
`1fb1f2a88ff66f0932928de3b6bf37f8b3409f61`.
Relevant sections are “Stateful Parameters”, “Stateful Constants”, “WOTS+C”,
“Stateful ADRS Format”, “Message Digest Functions”, and the algorithms
`shrincs_sign` and `shrincs_verify`.

| Quantity | Pinned value |
| --- | ---: |
| Hash-chain node size | 16 bytes |
| Chain count | 32 |
| Digit radix | 16 |
| Accepted digit sum | 240 |
| Chain payload | 512 bytes |
| WOTS+C grinding counter | 2 bytes |
| Per-message randomizer | 16 bytes |
| Composite public key | 48 bytes |
| Minimum stateful signature | 548 bytes |
| Maximum stateful signature | 4,619 bytes |
| Stateless signature | 5,777 bytes |

The abstract states a category-1 target of 128 classical security bits and
64 quantum security bits. The upstream security analysis remains a research
draft. This target supplies the screening threshold used here. Establishing it
for a modified construction requires that construction's security reduction.

### Exact stateful wire-size calculation

For leaf depth \(d\), the specification's fields give

\[
S(d)=1+16+\left\lceil\frac{\min(d,64)}8\right\rceil
       +2+32\cdot16+16d.
\]

The terms describe the height indicator, randomizer, leaf index, grinding
counter, chain values, and authentication nodes. A balanced tree with 16 slots
has \(d=4\) and \(S=596\) bytes. With 64 slots, \(d=6\) and \(S=628\) bytes.
These are signature bytes. The separately encoded public key adds 48 bytes.

For a hypothetical core with \(\ell\) chain values and the same envelope,

\[
S_\ell(4)=84+16\ell,\qquad S_\ell(6)=116+16\ell.
\]

Both formulas assume the same two-byte counter. A larger counter changes them.
The admissible depth and address format also remain construction constraints.

### Digest binding

All integer byte strings below use fixed-width big-endian encoding. Let

\[
\begin{aligned}
B&=\mathtt{00}\,\|\,|ctx|_1\,\|\,ctx\,\|\,sl\_root\,\|\,message,\\
L&=leaf\_height_1\,\|\,leaf\_index_8 .
\end{aligned}
\]

Here \(|ctx|\le255\). The stateful signer derives

\[
R=\operatorname{Trunc}_{128}\operatorname{HMAC}_{sk\_prf\|\mathtt{FF}^{48}}
     (pk\_seed\|L\|B),
\]

then computes

\[
D=\operatorname{SHA256}\bigl(
R\|pk\_seed\|
\operatorname{SHA256}(R\|pk\_seed\|sf\_root\|L\|B)
\|L\bigr).
\]

Thus \(D\) is 256 bits; \(R\) is 128 bits. Stateful signing uses deterministic
\(R\). The caller's optional extra randomness applies to the stateless path.

The grind output is

\[
Y_c=\operatorname{Trunc}_{128}\operatorname{SHA256}
 \bigl(pk\_seed\|0^{48}\|L\|\mathtt{16}\|D\|0^8\|c_2\bigr),
\]

where \(\mathtt{16}\) denotes one byte in hexadecimal, the decimal address type
22. The powers on zero and FF in these formulas denote byte repetitions.
The first 64 bytes support a cached SHA-256 midstate.

The signer tests counters \(0\le c<2^{16}\) in increasing order. It returns the
first output whose 32 radix-16 digits sum to 240. The verifier checks the
submitted counter and that sum. Every acceptable counter is accepted by the
verifier. Repeating a signing call safely depends on deterministic behavior and
unchanged key state.

Exhausting all 65,536 trials returns `Err(WotsCGrindExhausted)` through
`wots_c_sign`, `fxmss_sign`, and `shrincs_sign`. Automatic stateless fallback
occurs only through the separate leaf-selection rule. The exhaustion path
returns an error. If each fresh candidate succeeds with probability `p`, the
ideal-oracle failure probability for this fixed counter is `(1-p)^65536`.
A proposed encoder with mean search near 65,536 therefore has failure near
`exp(-1)` with the original wire format. A larger counter needs explicit byte
accounting and a fresh failure analysis.

Chain hashing includes the public seed and the leaf address together with the
chain number and step number. The common address prefix contains a one-byte
height and an eight-byte index; its next byte selects the hash role.
Secret-chain derivation additionally binds the chosen tree shape and depth.

### Multiple targets and oracle queries

A direct same-signature reuse calculation must keep the leaf and public-key
domain fixed. In this specification, one fresh grind query has one leaf address.
Outputs belonging to signatures from other leaves are therefore in other
domains. A factor equal to the number of exposed leaves cannot be inserted
merely by counting those signatures.

For the simplified post-signing experiment, partition fresh adversarial trials
by their queried leaf. If a leaf has one signed target and a trial in that
domain matches it with probability \(2^{-128}\), a union bound over \(Q\)
such trials gives \(Q/2^{128}\). This calculation assumes fresh independent
oracle outputs in each queried domain and a fixed target in that domain.
Adaptive signing, transcript-dependent targets, key derivation, tree
authentication, and quantum oracle access need the corresponding reductions.
The statement above supplies no complete EUF-CMA or SUF-CMA bound.

The accepted central layer has about \(2^{121.9627}\) words. Under uniform
128-bit raw grind outputs, a fixed accepted word still has probability
\(2^{-128}\) per fresh raw trial. A direct uniform encoding into that layer
changes this probability to the reciprocal of the layer size.
Any proposed rank/unrank replacement must account for that change.

## Prior constant-sum optimality theorem

Kaiyi Zhang, Hongrui Cui, and Yu Yu, *Revisiting the Constant-sum Winternitz
One-time Signature with Applications to SPHINCS+ and XMSS*, CRYPTO 2023,
[ePrint 2023/850](https://eprint.iacr.org/2023/850).
A readable primary copy is hosted by an author's institute:
[Shanghai Qizhi Institute PDF](https://www.sqz.ac.cn/Public/Uploads/uploadfile/files/20240117/2023yuchengguolunwen1.pdf).

Section 3.1, Theorems 3 and 4 prove that the central constant-sum layer has
maximum size among antichains in the product of equal finite chains.
The paper constructs a symmetric chain decomposition and gives a dynamic
program for counting and ranking codewords. Those facts are established prior
work. Our exact parameter screen applies them to the requested compactSHRINCS
budget. The broader tree-based optimality theorem has its own model and
resource definitions; it should not be cited as an unrestricted lower bound on
all hash-based signatures.

## Original grinding construction

Andreas Hülsing, Mikhail Kudinov, Eyal Ronen, and Eylon Yogev,
*SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost*,
[ePrint 2022/778](https://eprint.iacr.org/2022/778).
The [NIST conference paper](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf)
is dated 2022-09-14. Section 3 develops WOTS+C; later sections analyze the
grinding cost and the security reduction.

This source motivates rejection sampling into useful message subsets and
shows why signer search, encoded message space, and verification work need
separate accounting. Its full SPHINCS+C theorem uses the construction and
assumptions specified there. Applying it to a changed stateful encoder requires
a new correspondence argument.

## Current upstream security-analysis documents

[SHRINCS/Security-Analysis](https://github.com/SHRINCS/Security-Analysis/tree/1507370cb408d53e527c4411de88079adf7f2972),
commit `1507370cb408d53e527c4411de88079adf7f2972`, dated 2026-12-08,
contains the main analysis plus notes on classical ITSR, undetectability, and
adaptive quantum reprogramming. The repository README was read for scope and
provenance. The mathematical statements inside these PDFs were not audited in
this pass. No theorem or numerical security claim from them is used as a
verified premise here.

## Local competition contract

The local contract at
[`fe281f4f52a2a28e3776505ec6498cceaea702cc`](https://github.com/patrickdugan/shrincs.golf/tree/fe281f4f52a2a28e3776505ec6498cceaea702cc)
requires stateless signing and classical strong unforgeability with bound
\(Q/2^{127}\), counting all hash calls in the experiment, including honest
work. It admits up to \(2^{40}\) signing requests and has a 16-byte public key.

Compact stateful WOTS+C research requires a separate stateless construction
before it can address that contract. The byte arithmetic here measures the upstream composite
signature envelope, whose public key is 48 bytes. The two settings must retain
their respective security games and object formats.
