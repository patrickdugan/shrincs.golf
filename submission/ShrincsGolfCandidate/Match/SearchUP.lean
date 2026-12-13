import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.Match.SearchShape
import ShrincsGolfCandidate.Match.SkelSearch

section E1SearchP

/-!
# The search as the program runs it (`SearchP.lean`)

`searchP` makes the calls of `ms_search` (`match.s`) in the same order, repeats included. Definitions only. Differences from `searchM`:

* entries are named by their index in the list of their node, not by their value;
* the lazy phase does not stop at a twin. When it has found a pair of the whole tree, all lists are searched for twins; any twin starts the second phase;
* the second phase goes on with the lazy reads (`moreP`) and asks again if two index pairs have the same values.

To prove, for every hash: same result as `searchM`; every input of `searchM` is asked; at most `Tr.hard` calls; as many calls as `searchM` if no node has a
twin. Names in brackets are labels of `match.s`.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-- Entry of a node: its value, and the indices of its two inputs in the lists of the children. A nonce node has `0, 0`; there the index is the nonce. -/
structure PEnt where
  v : Node
  li : Nat
  ri : Nat
  deriving DecidableEq, Inhabited

/-- Memory of a node. `es`: entries, oldest first; `s`: half-steps made (even: a left entry is read, odd: a right one); `q`: pairs that wait. -/
inductive PSt
  | tip (es : List PEnt)
  | join (es : List PEnt) (l r : PSt) (s : Nat) (q : List (Nat × Nat))

namespace PSt
def es : PSt → List PEnt
  | tip es => es
  | join es _ _ _ _ => es
def init : Tr → PSt
  | .tip _ => .tip []
  | .join _ _ l r => .join [] (init l) (init r) 0 []
/-- Value of entry `j`. -/
def at' (st : PSt) (j : Nat) : Node := (st.es.getD j default).v
/-- Some list has two equal values [`m1_found`, `ms_twins`]. -/
def twins : PSt → Bool
  | tip es => !decide (es.map PEnt.v).Nodup
  | join es l r _ _ => !decide (es.map PEnt.v).Nodup || twins l || twins r
/-- The chosen tree below entry `j` [`ms_pick`]. -/
def pick : PSt → Nat → VT
  | tip es, j => .low (es.getD j default).v j
  | join es l r _ _, j => .up (es.getD j default).v (pick l (es.getD j default).li) (pick r (es.getD j default).ri)
end PSt

/-- Pairs found by half-step `s` over the lists `X`, `Y` of the children [`ms_read`]. Partners are older reads, oldest first. -/
def newP (b : Nat) (X Y : List PEnt) (s : Nat) : List (Nat × Nat) :=
  if s % 2 = 0 then
    match X[s / 2]? with
    | none => []
    | some x => ((List.range (min (s / 2) Y.length)).filter fun j => agree b x.v (Y.getD j default).v).map fun j => (s / 2, j)
  else
    match Y[s / 2]? with
    | none => []
    | some y => ((List.range (min (s / 2 + 1) X.length)).filter fun j => agree b (X.getD j default).v y.v).map fun j => (j, s / 2)

/-! ### Lazy phase -/

/-- The part of a `join` memory that reading changes. -/
structure HalfP where
  l : PSt
  r : PSt
  s : Nat
  q : List (Nat × Nat)

/-- Read until a pair waits [`m1_look`]; `false` if a child has no entry left. -/
def fillP (b : Nat) (nl nr : PSt → OracleComp HashSpec (Bool × PSt)) : Nat → HalfP → OracleComp HashSpec (Bool × HalfP)
  | 0, h => pure (!h.q.isEmpty, h)
  | fuel + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.s % 2 = 0 then do
      let (ok, l') ← nl h.l
      if ok then fillP b nl nr fuel ⟨l', h.r, h.s + 1, newP b l'.es h.r.es h.s⟩ else pure (false, { h with l := l' })
    else do
      let (ok, r') ← nr h.r
      if ok then fillP b nl nr fuel ⟨h.l, r', h.s + 1, newP b h.l.es r'.es h.s⟩ else pure (false, { h with r := r' })

/-- Hash the pair `p` of entries [`ms_hjoin`]. -/
def askP (c : Ctx) (k i : Nat) (l r : PSt) (p : Nat × Nat) : OracleComp HashSpec PEnt := do
  let a ← hQuery (c.ask k i 0 (l.at' p.1) (r.at' p.2))
  pure ⟨merkleNodeOf a, p.1, p.2⟩

/-- Hash nonce `n` of a nonce node [`ms_htip`]. -/
def tipP (c : Ctx) (k i n : Nat) : OracleComp HashSpec PEnt := do
  let a ← hQuery (c.ask k i n (c.lv k i).1 (c.lv k i).2)
  pure ⟨merkleNodeOf a, 0, 0⟩

/-- Node `(k, i)` makes one more entry [`m1_ask`]; `false` if it cannot. -/
def nextP (c : Ctx) : Tr → Nat → Nat → PSt → OracleComp HashSpec (Bool × PSt)
  | .tip r, k, i, .tip es =>
    if es.length < r then do
      let e ← tipP c k i es.length
      pure (true, .tip (es ++ [e]))
    else pure (false, .tip es)
  | .join b n tl tr, k, i, .join es l r s q =>
    if es.length < n then do
      let (ok, h) ← fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, s, q⟩
      match ok, h.q with
      | true, p :: q' => do
          let e ← askP c k i h.l h.r p
          pure (true, .join (es ++ [e]) h.l h.r h.s q')
      | _, _ => pure (false, .join es h.l h.r h.s h.q)
    else pure (false, .join es l r s q)
  | _, _, _, st => pure (false, st)

/-! ### Second phase: children before parents, left before right -/

/-- The nonces that are left [`m2_nonce`]. -/
def tipsP (c : Ctx) (k i : Nat) : Nat → List PEnt → OracleComp HashSpec (List PEnt)
  | 0, es => pure es
  | m + 1, es => do
      let e ← tipP c k i es.length
      tipsP c k i m (es ++ [e])

/-- Complete list of a node [`m2_more`]: the lazy reads go on over the complete lists `X`, `Y` of the children. -/
def moreP (c : Ctx) (b n k i : Nat) (l r : PSt) (X Y : List PEnt) : Nat → List PEnt → Nat → List (Nat × Nat) → OracleComp HashSpec (List PEnt)
  | 0, es, _, _ => pure es
  | fuel + 1, es, s, q =>
    if n ≤ es.length then pure es
    else match q with
      | p :: q' => do
          let e ← askP c k i l r p
          moreP c b n k i l r X Y fuel (es ++ [e]) s q'
      | [] => if s < X.length + Y.length then moreP c b n k i l r X Y fuel es (s + 1) (newP b X Y s) else pure es

/-- Pairs of usable entries `L`, `R` that match, in the order of `L`, then of `R` [`m2_x`, `m2_y`, `m2_root`]. -/
def pairsP (b : Nat) (l r : PSt) (L R : List Nat) : List (Nat × Nat) :=
  L.flatMap fun x => (R.filter fun y => agree b (l.at' x) (r.at' y)).map fun y => (x, y)

/-- Entries of the pairs `ps`: one of the complete list `F` if it has the same indices [`ms_mark`], else a new one, added to `es`. Their indices go to `out`. -/
def useP (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : List (Nat × Nat) → List PEnt → List Nat → OracleComp HashSpec (List PEnt × List Nat)
  | [], es, out => pure (es, out)
  | p :: ps, es, out =>
    match F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
    | some j => useP c k i l r F ps es (out ++ [j])
    | none => do
        let e ← askP c k i l r p
        useP c k i l r F ps (es ++ [e]) (out ++ [es.length])

/-- Entries of `out` whose value occurs once in `es` [`ms_twins`, `m2_use`]. -/
def loneP (es : List PEnt) (out : List Nat) : List Nat := out.filter fun j => (es.map PEnt.v).count (es.getD j default).v == 1

/-- Second phase at node `(k, i)`: its memory, the length of its complete list, and its usable entries. -/
def batchP (c : Ctx) : Tr → Nat → Nat → PSt → OracleComp HashSpec (PSt × Nat × List Nat)
  | .tip r, k, i, .tip es => do
      let es ← tipsP c k i (r - es.length) es
      pure (.tip es, es.length, loneP es (List.range es.length))
  | .join b n tl tr, k, i, .join es l r s q => do
      let (l, nl, ul) ← batchP c tl (k - 1) (2 * i) l
      let (r, nr, ur) ← batchP c tr (k - 1) (2 * i + 1) r
      let F ← moreP c b n k i l r (l.es.take nl) (r.es.take nr) (n + nl + nr) es s q
      let (es, out) ← useP c k i l r F ((pairsP b l r ul ur).take n) F []
      pure (.join es l r s q, F.length, loneP es out)
  | _, _, _, st => pure (st, 0, [])

/-- **The search of the program.** -/
def searchP (c : Ctx) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b _ tl tr, k => do
      let (_, h) ← fillP b (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩
      match h.q, h.l.twins || h.r.twins with
      | p :: _, false => pure (some (h.l.pick p.1, h.r.pick p.2))
      | _, _ => do
          let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
          let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
          pure ((pairsP b l r ul ur).head?.map fun p => (l.pick p.1, r.pick p.2))

end ShrincsGolfCandidate.S2769

end E1SearchP

section E1SearchUP

/-!
# The search of trees 0 to 2 as the program runs it (`SearchUP.lean`)

`fullUP` makes the calls of `ms_search` with `match_u.s` in the same order. Definitions only. Differences from `fullU` (`SkelSearch.lean`):

* the first phase goes on after a twin. All lists are checked when a pair is accepted or a list is full; a twin then fails the search;
* the second phase skips old pairs by index (`newI`), not by value;
* it returns the accepted pair **with the answer** of its message call, so nobody asks that call again (`Bud.askU` asks it again).

To prove, for every hash: same result as `Bud.askU fullU`; every input of `fullU` is asked; at most `mTop + Tr.hard` calls; as many calls as `fullU` if no node has a twin.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-- Offer the pairs of a list [`u_offer`]; `n` offers left (at least 1), `j` refused words left. `inl (some _)`: accepted; `inl none`: failed; `inr (n, j)`: go on. -/
def offP (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) : List (Nat × Nat) → Nat → Nat → OracleComp HashSpec (Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat))
  | [], n, j => pure (.inr (n, j))
  | p :: ps, n, j => do
    let a ← hQuery (c.ask k 0 0 (l.at' p.1) (r.at' p.2))
    if A a then pure (.inl (some (p, a))) else if A.stop j a || n == 1 then pure (.inl none) else offP c A k l r ps (n - 1) (A.left j a)

/-- The first phase has not offered the pair [`u2_y`]. `s`: half-steps of the root. -/
def newI (s : Nat) (p : Nat × Nat) : Bool := !(decide (p.1 < (s + 1) / 2) && decide (p.2 < s / 2))

/-- A list is full [`u_stop`, `u_clean`, `u2_root`]: nothing if there is a twin, else the second phase. -/
def restUP (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k n j : Nat) (h : HalfP) : OracleComp HashSpec (Option ((VT × VT) × BitVec 256)) :=
  if h.l.twins || h.r.twins then pure none else do
    let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
    let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
    match ← offP c A k l r ((pairsP b l r ul ur).filter (newI h.s)) n j with
    | .inl (some (p, a)) => pure (some ((l.pick p.1, r.pick p.2), a))
    | _ => pure none

/-- First phase [`u1_offers`]: one round per read that finds partners. -/
def tryP (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : Nat → Nat → Nat → HalfP → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | 0, _, _, _ => pure none
  | f + 1, n, j, h => do
    let (ok, h) ← fillP b (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) h
    if ok then
      match ← offP c A k h.l h.r h.q n j with
      | .inl (some (p, a)) => pure (if h.l.twins || h.r.twins then none else some ((h.l.pick p.1, h.r.pick p.2), a))
      | .inl none => pure none
      | .inr (n, j) => tryP c A b tl tr k f n j { h with q := [] }
    else restUP c A b tl tr k n j h

/-- **`ms_search` for trees 0 to 2.** -/
def fullUP (c : Ctx) (A : Judge) : Tr → Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | .tip _, _ => pure none
  | .join b n tl tr, k => tryP c A b tl tr k (tl.cap + tr.cap + 1) n SKIP_K ⟨PSt.init tl, PSt.init tr, 0, []⟩

end ShrincsGolfCandidate.S2769

end E1SearchUP
