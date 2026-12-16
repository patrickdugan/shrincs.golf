# ReferenceWords: fixed-reference consistency reduction

Source: `bc929854164f5a631b98147655b214b912cbbeb6`, [ReferenceWords and conditional assembly](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean#L2860-L2898).
Status: abstract reduction proved below; not formalized in Lean and not applied to the native supported rows. No closure of BelowRoot is claimed.

## Separate witness availability from consistency

Fix the adversary, budget and seed as in the assembly. A row means a supported
table and replay tuple satisfying the existing premises of ReferenceWords.
List each clear external tree visit x whose table answer decodes at a layer
l < 4 as (digits, carry). Record the candidate label

    (address x, layer l, erased table E_x(h), decoded pair d).

Use actual equality of erased oracle inputs in the proof (not equality of a
fingerprint unless injectivity has been proved on the domain). The candidate
comes with the original answer as a witness that d has a representative at l.

**Relaxed selection lemma.** An abstract fixed assignment consisting of one
layer L(x) per address and one decoded pair V(x,e) per address/erased-input
bucket covers all rows iff one can select a candidate in every row satisfying:

1. Selected candidates sharing x agree on l, even when erased inputs differ.
2. Selected candidates sharing x and e agree on the full decoded pair.

Proof. Given an assignment, take any covered candidate in each row. The two
equalities follow from the functions. Conversely, assign L(x) from any
selected candidate at x and V(x,e) from any selected candidate at (x,e).
The equalities make both definitions independent of the selection of
representative; assign arbitrary defaults on unused addresses and buckets.
Every selected row is then covered. For occupied buckets, the recorded
original answers provide actual representatives of the decoded pair. This
does not itself exhibit an OracleComp that returns those representatives
under all the required erased inputs.

## Two minimal obstructions

- **Erased-input conflict:** Two singleton rows force the same address and
  same erased input but different decoded pairs. Both rows have a witness
  individually. No deterministic fixed reference can cover both.
- **Global-layer conflict:** Two singleton rows force different layers at
  the same address, even with different erased inputs. Bucket-by-bucket
  consistency misses this obstruction because the layer is fixed by address.

Singleton rows are illustrations in an abstract model. There is no claim
that either pair occurs in the actual SHRINCS replay.

## Finite check

Exhaustively compared assignment enumeration with compatible witness selection
for 32,768 ordered triples of clauses (all subsets of five abstract candidates):
28,177 satisfiable and 4,591 unsatisfiable, with no mismatches. Candidate and
checker below use no project code or cryptographic inputs.

```js
const opts = [["x",0,"e",0],["x",0,"e",1],["x",1,"e",0],
              ["y",0,"f",0],["y",0,"f",1]];
const clauses = Array.from({length:32}, (_,m) =>
  opts.filter((_,i) => (m >> i) & 1));
const models = [];
for (let l=0;l<2;l++) for (let x=0;x<2;x++) for (let y=0;y<2;y++)
  models.push({l,x,y});
const sat = cs => models.some(a => cs.every(c =>
  c.some(([x,l,e,v]) => (x==="y" || a.l===l) && a[x]===v)));
const compatible = (a,b) => a[0]!==b[0] ||
  (a[1]===b[1] && (a[2]!==b[2] || a[3]===b[3]));
let n=0, yes=0;
for (const a of clauses) for (const b of clauses) for (const c of clauses) {
  const m = sat([a,b,c]);
  const witness = a.some(x => b.some(y => compatible(x,y) &&
    c.some(z => compatible(x,z) && compatible(y,z))));
  if (m!==witness) throw Error("Mismatch");
  n++; yes+=Number(m);
}
console.log({n,yes,no:n-yes});
```

## Next proof obligation

After compiling the existing conditional assembly, attempt a structural
witness argument: prove every supported row has an eligible candidate under
one fixed layer map, then prove that a selected candidate's decoded pair is
invariant under changing the erased answer, even when comparing different
supported replay tuples. A useful sufficient condition is one fixed
computable reference on the erased input plus a coverage lemma; do not choose
the reference separately for each tuple. An abstract compatible selection is
a checkpoint. To obtain ReferenceWords, still exhibit a single oracle
computation per address and prove its output decodes to the selected value.
InputBudget still needs its separate count for the same specification.

## InputBudget: bypass the oversized menu premise, retain the exact gate

Read [PairRoom](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean#L1918-L1929),
[the unseen split](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean#L2534-L2587),
and [screened_mass](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean#L2694-L2711).

For a fixed supported tape and reference table, let c be the existing
**screened** request set. Put U = card(unseen), P = card(otherPairs),
M = card(all auxiliary tables), and B = floor(n/28445) plus the existing
spare seen-minus-observed allowance (Nat subtraction). The existing split
gives U*2^256 = M*treeMass + P*2^256. The existing screened_mass gives
treeMass = 0 for these very same requests. Cancelling the positive 2^256
gives U = P. Consequently, under screening the pointwise PairRoom check
is **exactly**

    135 * 2^179 * P <= B * M * (2^59 + 135).

This is a source-level derivation using already stated lemmas. It is not a
new compiled theorem and does not show this inequality holds on native inputs.
It preserves every original constant, every supported tape, and the same
reference specification used for coverage. Without screening the reduction
does not follow: the tree term must still be paid.

The proposed InputBudget bounds a menu of addresses over arbitrary exchanges.
The existing screened_room_of_choices then bounds the image of successful
pairs, effectively billing every selected address at a full uniform upper
rate. Neither step is needed if we can bound P directly. A feasible proof
target is a checked partition of the **actual successful, unpaid, unseen
non-tree pairs** with counts whose sum satisfies the displayed inequality.
For instance, partition by the first coordinate and add proved fibre bounds,
preserving multiplicity. Do not deduplicate pairs by address, or invoke
per-replay uniqueness across different exchanged tables. No artificial
rounding up of separate fibres is needed: compare integers once after summing.

Illustration only, in units where a full four-slot fibre costs one budget
unit: among all 4,096 Boolean incidence matrices with 3 address rows and
4 auxiliary slots, budget 1 admits 46 matrices under a one-address menu
cap, but 794 under the exact four-pair cap. The difference (748) illustrates
why failing the menu argument does not establish failure of the pair bound.
This is not evidence of sparsity in actual SHRINCS replays.

Next Lean milestone: prove and audit the screened equality U = P by
rewrite and positive-factor cancellation, then expose a sibling interface
accepting the exact pair inequality for the same spec as ReferenceWords.
Only after that, seek a native counting certificate. Existing
below_of_screened_words remains conditional and no claim is ready for submission.

### Next reduction: count projected outcomes on the frozen redraw masks

The single-cell exchange formula in `tree_unseen_iff` applies only to tree
addresses, so it cannot count the remaining non-tree pairs. Instead use the
actual [ReadExchange definition](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/ReadExchange.lean#L15-L66).
For fixed reference table u and unpaid, unseen non-tree address x, the
exchange mask S_x consists of coordinates satisfying redrawAt for u and x.
The mask may have several coordinates, but is fixed for this x and this u,
before the auxiliary table z is varied. Use the entire mask including any
producer coordinates.

Set A = card(Answer)=2^256, d = card(D), and m_x = card(S_x).
Let G_x consist of tables g agreeing with u off S_x such that the original
request event c.event (hashAt g) x holds. For this count, keep the original
filters defining c.unseen and otherPairs: if x is paid, seen, or a tree
address, take G_x empty. The first exchanged table is u off S_x and z on
S_x. For each g in G_x, z must match g on S_x and is arbitrary off it,
giving exactly A^(d-m_x) choices. The sets for distinct g are disjoint
within the fibre for x. Therefore

    P = sum_x card(G_x) * A^(d-m_x)
    P / A^d = sum_x card(G_x) / A^m_x.

These are exact integer and rational identities, respectively. Combine the
integer identity with the existing scaled PairRoom inequality; do not round
per mask or count distinct addresses. This is a source-level counting
argument and still needs its Lean proof.

Since the original event implies selection of x on the resulting table,
input_unique makes G_x disjoint across distinct non-tree x. This does **not**
allow dropping the weights A^(d-m_x): the mass of a table depends on its
selected address's mask size. It also does not, by itself, prove the budget.
The native obligation is a bound on the accepted outcomes per frozen
mask (or a joint bound on their weighted sum), not a bound on the number of
possible selectors across all auxiliary tables.

**Lean seam to implement:** first prove the set bijection from auxiliary
tables mapping to g to functions on the complement of S_x. Do it for
arbitrary finite tables, detached from the replay. Then instantiate it with
the exact ReadExchange and referenceRow definitions, and sum over x.
Keep the non-tree filter and both original-table eligibility filters in
the specialization. No need to assume the mask has one coordinate.

**Independent toy check:** exhaustively tested two binary coordinates,
all four pairs of masks containing their respective selected address,
all four reference tables, all 81 selector functions and all four exclusion
sets. Direct pair enumeration matched the weighted projected-table count
in all 5,184 cases (6,912 pairs across the panel). The toy predicate used
the selector alone; the algebra applies to any predicate of the first
exchanged table and the fixed address. This is not native evidence.

### A checkable budget certificate for the weighted sum

Projected-table uniqueness does not make the auxiliary fibres disjoint.
In a two-bit toy example with reference 00, select address x on projected 10 and
address y on projected 01, using masks {x} and {y} respectively. Each projected
output selects only one address. Auxiliary 11 nevertheless belongs to both
fibres. Counting the auxiliary union once would undercount.

A concrete sufficient certificate partitions the original auxiliary tables
by a complete finite coordinate decision tree. On a path do not query a
coordinate twice. A leaf with assignments on J contains exactly A^(d-|J|)
tables. For each leaf l, prove an upper bound b_l on the number of successful
occupied classes over every auxiliary table in that leaf. By double counting,

    P = sum_z number of compatible successful classes
      <= sum_l b_l * A^(d-|J_l|).

The certificate must close the original exact scaled PairRoom inequality
with this upper bound for each supported tape and reference table.
A constant nonzero b_l on all leaves is unlikely to be sharp enough;
the useful certificate is one proving zero or sufficiently small
multiplicity in most of the auxiliary mass.

There is an exact hybrid version: an established class (x,g) contributes
nothing to a leaf inconsistent on J intersect S_x, and contributes
A^(d-|J union S_x|) to a compatible leaf. Sum those established contributions
exactly, then upper-bound only the remaining classes; do not also include
them in the leaf envelope. Use the full redraw mask and preserve multiplicity
of overlapping classes. No native leaf bound has been proved, and this
section does not constitute a certificate for a real supported tape.
