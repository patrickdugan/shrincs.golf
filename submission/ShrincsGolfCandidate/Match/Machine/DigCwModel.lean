import ShrincsGolfCandidate.Match.Machine.Defs

/-! # Lane D, part 1: what `unrank_cw` (25w) computes, as a function on numbers, checked on every input -/

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Img

/-- Byte `a` of the data section. -/
def rob (a : Nat) : Nat := (roWords.getD (a / 8) 0).toNat / 2 ^ (8 * (a % 8)) % 256

/-- Inner loop: next digit `d` of word number `k` among the words with digit sum `e` whose counts are in row `q`. Gives the rest of `k`, the digit and the steps. -/
def cwIn (q e : Nat) : Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _ => none
  | f + 1, k, d =>
    if d ≤ e ∧ 832 + 32 * q + (e - d) < 1424 then
      if k < rob (832 + 32 * q + (e - d)) then some (k, d, 2)
      else (cwIn q e f (k - rob (832 + 32 * q + (e - d))) (d + 1)).map fun x => (x.1, x.2.1, x.2.2 + 6)
    else none

/-- Outer loop: the digits from number `i` on, and the steps. -/
def cwOut (r n q : Nat) : Nat → Nat → Nat → Nat → Option (List Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, i, e, k =>
    if i < 4 ∧ e < 256 ∧ k < 256 then
      match cwIn (q + i) e 20 k 0 with
      | none => none
      | some (k', d, st) =>
        if d ≤ e then
          if i + 1 < n then (cwOut r n q f (i + 1) (e - d) k').map fun x => (d :: x.1, x.2 + (st + 8))
          else some ([d], st + 8)
        else none
    else none

/-- The whole routine. -/
def cwRun (r k : Nat) : Option (List Nat × Nat) := cwOut r (rob (712 + 8 * r + 4)) (rob (712 + 8 * r + 6)) 4 0 (rob (712 + 8 * r + 5)) k

/-- Result and step count are right for all 1047 words. -/
def cwCheck (r : Nat) : Bool :=
  (rob (712 + 8 * r + 4) == (S2795.caps r).length) &&
  (List.range (S2795.roundN r)).map (fun k => match cwRun r k with | some (ds, st) => if st ≤ 280 then some ds else none | none => none) == (S2795.words r).map some

theorem cwCheck_all : ∀ r < 15, cwCheck r = true := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine.Dig
