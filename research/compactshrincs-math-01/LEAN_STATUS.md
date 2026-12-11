# Lean verification

`CompactWots.lean` was checked with the repository's pinned Lean 4.33.1 release
(compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). It imports `Std` only.
The 23 theorem declarations compile with exit 0 and zero warnings. The recorded
run took 0.600586 seconds and reached 814,808 KiB maximum RSS.

Set `LEAN_BIN` to the pinned Lean executable and run from the repository root:

```sh
"$LEAN_BIN" --version
"$LEAN_BIN" research/compactshrincs-math-01/CompactWots.lean
```

The source SHA-256 at this verification is:

```text
b4ef2583144f8c84a5af9036988c4f80c4f5b4188200a6c8b7cb63c710df6312
```

## What the file proves

- Coordinatewise forward movement between equal-sum lists forces equality.
- For a finite partial decoder into `n` codewords, counting accepted inputs by
  input labels agrees with counting by output fibers.
- A per-fiber cap `r` implies at most `n*r` accepted inputs.
- Rejecting all ranks at least `n` realizes exactly `n` accepted inputs and
  singleton fibers whenever the input-space size is at least `n`.
- The stated 16-byte-node wire model gives 404 bytes for 20 chains with a
  height-4 path, 436 bytes with a height-6 path, and 596 bytes for the baseline.
- Four inclusion-exclusion expressions evaluate to the specified integer
  coefficients for `(chains, radix, sum) = (32,16,240), (20,92,835),
  (20,66,512), (20,64,577)`.
- The specified `(20,92,835)` integer exceeds the baseline integer and
  satisfies `66 * compactCount >= 2^128`.

The printed axiom dependencies of the main combinatorial theorems are
`propext` and `Quot.sound`. All printed numeric certificates use no axioms.
The file contains no `sorry`, additional axiom declaration, or `native_decide`.

These are finite combinatorial and arithmetic proofs. The numeric certificates
establish arithmetic evaluations of an inclusion-exclusion expression; the
identity connecting that expression to bounded-composition counts and the
multiplicative binomial recurrence's general correctness are established in the
mathematical report and independently checked by Python, outside this Lean
module. The file does not instantiate the repository's signature security
game, establish a quantum security bound, or prove contest acceptance.
See `lean_verify.log` for the compiler output.
