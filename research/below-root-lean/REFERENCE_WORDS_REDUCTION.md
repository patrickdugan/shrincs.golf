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
