# BelowRoot: bill inactive fibres address by address

Source checkpoint: [972a33c](https://github.com/patrickdugan/shrincs.golf/commit/972a33cec86daba999d78ddf047c5baf06fc034e). This is a paper reduction and a finite arithmetic check. No new Lean declaration, compilation, native bound, or submission change.

## Avoid the union-of-masks penalty

Fix the same supported tape, reference table and reference specification used by the exact PairRoom gate. Let C be the non-tree reference candidates, D the auxiliary coordinates, A the answer alphabet size, M = A^|D| and P the number of successful non-tree pairs. For x in C let S_x be its frozen redraw mask. If the reference is inactive, set K_x to the intersection of S_x with the top reads and, when a top exists, its probe reads. Write J = union_x K_x.

The pointwise missing-top and empty-pool exclusions in InputBudgetExact apply separately to each candidate. They require agreement only for the reads that its own exchange can change. Exactly A^(|D|-|K_x|) auxiliary tables match the reference on K_x, so they contribute zero to the count for x. Thus

    P <= sum_{x in C} (M - A^(|D|-|K_x|))
      <= |C| * (M - A^(|D|-|J|)).

The second inequality follows term by term from K_x ⊆ J; for A > 1 and C nonempty it is strict if at least one K_x is a proper subset of J. If K_x is empty its entire fibre is excluded. The sum counts pairs, so exclusions belonging to different x need not be disjoint. Applying auxiliary union cardinality instead of pair count can miss multiplicity.

Smallest useful illustration: D has two binary coordinates, and two candidates each pin a different singleton. The shared zero cylinder leaves a cap of six pairs. Each singleton excludes two auxiliaries for its own candidate, yielding a cap of four. The same auxiliary can still supply two pairs. With the native A = 2^256, a nonempty equality pin alone has normalized mass at most 2^-256; this improvement does not justify a native budget claim.

## Extend beyond reference-valued pins

For each x separately, consider a decision tree evaluating only the necessary conditions “top exists” and “its pool is nonempty” on the first exchanged table. Freeze x and S_x before the auxiliary draw. A read outside S_x gets the fixed reference answer; a read inside S_x queries the corresponding auxiliary coordinate once and reuses its answer. A partially evaluated node may instead stop with an unknown label.

Each root-to-leaf assignment on J_l ⊆ S_x has exactly A^(|D|-|J_l|) auxiliary extensions. Children split their parent's cylinder into disjoint cylinders indexed by every answer to a fresh coordinate. Within a completed leaf the queried answers are sufficient to preserve its outcome, including on adaptive read paths: induction over deterministic evaluation preserves each next query and its answer. Missing-top and empty-pool leaves are excluded by the existing live requirement. Sum just the volumes of live and unknown leaves for each x. This gives an upper bound on P, exact for the relaxed top/pool condition when no leaf is unknown. A live leaf is not necessarily a successful event. A finite certificate need only refine the expensive unknown leaves if it can prove the original integer gate with the rest charged in full.

The next native obligation is one such proved partition or symbolic volume bound closing the original scaled PairRoom inequality for every supported tape and reference assignment. Compile the existing opt-in exact-count file first. Keep ReferenceWords separate: closing PairRoom supplies no coverage witness. Do not upgrade an equality-pin bound or a one-tape observation into a uniform result.

## Independent finite check

Exhausted all 64 triples of masks on two binary coordinates and all 4,096 Boolean incidence tables on three addresses and four auxiliaries. Retained the tables that obey each address's own reference-equality exclusion (reference 00). Among the 4,913 admissible cases, both inequalities held throughout; 3,505 included overlapping successful addresses, and 60 of 64 mask triples gave a strictly tighter local cap. This checks the counting logic only, not native replay or the decision tree.

## Bounded certificate replay

A checker can stop early without reporting an unsound bound. Maintain three
integer volumes for each candidate: excluded, live for the relaxed gate, and
unknown. Store path assignments only for fresh coordinates in its frozen mask.
An accepted split covers **every** answer at that coordinate, either enumerated
or represented by a proved disjoint partition with exact class sizes. Prove any
terminal classification on its whole cylinder; if that proof is missing, label
it unknown. A semantic label attached to an example is not a certificate.

The three volumes sum to M on each candidate. Count live plus unknown as the
upper bound on that candidate's contribution. Refinement of an unknown leaf
preserves total volume and cannot increase this upper bound. Sum the bounds
over candidates and substitute once into the original scaled integer inequality.
Stop when that inequality passes; a bound that still exceeds the threshold is
inconclusive. A live leaf is a lower bound only for the relaxed predicate, never
for the original pair count. To claim a native lower bound would require
certificates for the full pair predicate, including selection and eligibility.

The following stand-alone JavaScript fixture treats Boolean leaves as trusted
toy labels. It checks 6,144 cases (all three-bit functions, all six coordinate
orders, all four depth limits), including conservation, monotone upper bounds,
and exact volume at full depth. It executes no native verification.

```js
const assert = (ok) => { if (!ok) throw Error("count mismatch"); };
// An inspectable tree for an inert Boolean function on three bits.
// A leaf is 0, 1, or null (unexplored). Internal nodes name a fresh bit.
function tree(mask, order, bits = 0) {
  if (order.length === 0) return (mask >> bits) & 1;
  const [bit, ...rest] = order;
  const kids = [tree(mask, rest, bits), tree(mask, rest, bits | (1 << bit))];
  return (kids[0] === 0 || kids[0] === 1) && kids[0] === kids[1]
    ? kids[0] : { bit, kids };
}
function truncate(t, remaining) {
  if (typeof t !== "object" || t === null) return t;
  return remaining === 0 ? null : { bit: t.bit, kids: t.kids.map(k => truncate(k, remaining - 1)) };
}
function count(t, left, seen = 0) {
  const mass = 2 ** left;
  if (t === 0) return [mass, 0, 0];
  if (t === 1) return [0, mass, 0];
  if (t === null) return [0, 0, mass];
  assert(left > 0 && Number.isInteger(t.bit) && t.bit >= 0 && t.bit < 3 &&
    (seen & (1 << t.bit)) === 0 && t.kids.length === 2);
  const [a, b] = t.kids.map(k => count(k, left - 1, seen | (1 << t.bit)));
  return a.map((v, i) => v + b[i]);
}
let checks = 0;
for (let mask = 0; mask < 256; mask++) {
  let actual = 0;
  for (let z = 0; z < 8; z++) actual += (mask >> z) & 1;
  for (const order of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]) {
    const t = tree(mask, order);
    let prev = 8;
    for (let d = 0; d <= 3; d++) {
      const [no, yes, unknown] = count(truncate(t, d), 3);
      assert(no + yes + unknown === 8 && yes <= actual && actual <= yes + unknown);
      assert(yes + unknown <= prev);
      if (d === 3) assert(yes === actual && unknown === 0);
      prev = yes + unknown;
      checks++;
    }
  }
}
console.log({ checks });
```
