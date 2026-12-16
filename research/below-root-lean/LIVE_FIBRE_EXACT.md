# Live fibres: what a prefix certificate buys

Native source: [CodeWLowerAdaptive at bc92985](https://github.com/patrickdugan/shrincs.golf/blob/bc929854164f5a631b98147655b214b912cbbeb6/research/below-root-lean/CodeWLowerAdaptive.lean).
Draft Lean: [LiveFibreExact at 0134dfa](https://github.com/patrickdugan/shrincs.golf/blob/0134dfafb878deed3ba355f15b263b6e9f411e04/research/below-root-lean/LiveFibreExact.lean).
No Lean build or native proof acceptance yet.

* **Prefix.** Pin the intersection of the frozen redraw mask with the anchor's top, probe, and root-key reads; use the pinned key summary to reuse its tape slot. For a fixed supported script and response data at that slot, pin external hash reads before the first test and the hidden attempt reads used to answer preceding sign requests. Internal base replies already agree with the same response data. The result preserves the ordered prefix under both budgets and the reach indication for an external test. It does not preserve later activity or the selected input. The final tested reply is not pinned merely because it is tested.
* **Per-query rate.** Native non-tree pair membership gives the consuming witness. Use the multi-source `ReadVector.vector_rate` rather than identifying all producer draws with the shared-answer `ReadUnion.all_routes_rate`. `ReadUniform.table_marginal` needs update closure only at the single producer being charged; the new lemma asks this for every relevant producer. `ReadTest` and `ReadRate` support the earlier vector bound. `ReadBudget.packed_budget` requires its own observed-query and accounting assumptions; it does not account for a live query merely because it was reached after an exchange.
* **The unresolved bridge.** A prefix leaf may have pinned the very producer whose marginal needs charging. Do not apply the fresh cap on such a leaf. A full-mass fallback is sound; an amortized bound needs a disjoint allocation or a certificate that charges that producer before revealing its answer. The globally valid single-address bound on the unconditioned auxiliary space is not itself a proof that the sum fits the original allowance. Pinning changed-prefix branches or the address menu does not establish the aggregate native PairRoom inequality. The earlier inactive cylinder is likewise an exclusion region, not a bound for every inactive-related exchange.

## Small finite check

The toy test exercises ordered prefixes, including a hidden sign dependency, and
exhausts all four-bit cylinder masks and anchors for the marginal condition. It
does not exercise native tape, read codecs, or cryptographic verification.

```js
const get=(z,i)=>(z>>i)&1;
function prefix(z, q) {
  const trace=[], reads=[];
  for(const op of [["hash",0],["sign",1],["hash",2],["hash",3]]) {
    const [kind,i]=op;
    if(kind==="hash" && i===q) return {trace,reads,reached:true};
    trace.push(op);
    reads.push(i);
    if(kind==="sign" && get(z,i)===0) break;
  }
  return {trace,reads,reached:false};
}
function check(x) { if(!x) throw Error("fixture mismatch"); }
let prefixes=0, continuationsDiffer=0, marginals=0, pinnedFailures=0;
for(let b=0;b<16;b++) for(let g=0;g<16;g++) for(let q=0;q<4;q++){
  const p=prefix(b,q);if(!p.reads.every(i=>get(b,i)===get(g,i)))continue;
  const r=prefix(g,q);
  check(JSON.stringify(p.trace)===JSON.stringify(r.trace)&&p.reached===r.reached);
  if(p.reached&&get(b,q)!==get(g,q)) continuationsDiffer++;
  prefixes++;
}
for(let mask=0;mask<16;mask++)for(let ref=0;ref<16;ref++)for(let source=0;source<4;source++){
  const space=Array.from({length:16},(_,z)=>z).filter(z=>(z&mask)===(ref&mask));
  for(let answer=0;answer<2;answer++){
    const mass=space.filter(z=>get(z,source)===answer).length;
    if(!get(mask,source)){check(mass*2===space.length);marginals++}
    else if(answer===get(ref,source)){check(mass===space.length);pinnedFailures++}
  }
}
check(continuationsDiffer>0&&pinnedFailures>0);
console.log({prefixes,continuationsDiffer,marginals,pinnedFailures});
```

All 408 pinned prefixes agreed; 152 of those reached the same tested query with
different replies there. All 1,024 unpinned answer marginals were uniform; the
512 pinned matching values had the full leaf mass, providing a direct check of
why the fresh marginal cannot be charged after pinning a producer.
