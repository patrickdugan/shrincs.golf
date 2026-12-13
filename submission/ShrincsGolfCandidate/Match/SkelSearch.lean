import ShrincsGolfCandidate.Match.NumParam
import ShrincsGolfCandidate.S2795.Scheme

/-!
# The matched search (`SkelSearch.lean`)

`Tr` is the shape of a matched tree, as `Match.Shp` of `SearchShape.lean`: `tip r` is a node that hashes two fixed values with a nonce below `r`;
`join b n l r` hashes pairs of child values that agree in their low `b` bits, at most `n` of them. The whole tree is `join b 1 l r`: one pair, not hashed.

* **Lazy phase** (`nextM`): a node finds its pairs by reading one new entry of the left and of the right child in turn, and hashes a pair only when its
  parent asks for an entry. The phase ends at the first pair of the whole tree, or at the first twin (a node with two equal values), or at a cap.
* **Second phase** (`batchM`), only then: every node first completes the list that the lazy phase reads from, and drops a value if any input that the
  node has examined has the same value. What a node examines depends only on the hashes strictly below it. Answers are reused, so no input is hashed twice.

Both phases are total functions of the oracle. Calls per tree: at most `Tr.hard`, for every oracle. The twin scan compares each new value with at most the
examined values of its node, at most `2 n` of them.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.Match (disc)

export ShrincsGolfCandidate.S2795 (Node SKIP_K)

/-! Shared leaf groups and search parameters. The executable search is
independent of the weighted digest and the probability model. -/
def htN : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
abbrev L_MAX : Nat := 22
/-- Top pairs of a tree that the signer offers to the message hash of the leaf above. Tree `l` takes the place of the counter of layer `l + 1`: `CR (l + 1)` of the
sheet plus 100 (`mT`), which leaves room for a tree that runs out of pairs. The few-time top (kind 4) takes the place of the counter of layer 0:
`CR 0 + 100` (`mF`). Tree 3 still takes its first pair. -/
def mTop : Nat → Nat | 0 => 908393 | 1 => 953929 | 2 => 1342794 | 3 => 1 | _ => 647341
/-! ### Matched trees. Tree kinds 0 to 3: the layers; 4: the few-time top, whose lowest level (round-0 owner roots) depends on the route -/

/-- Equal low bits of two siblings at depth 1, 2, ... Trees 0 to 2 and the few-time top match only 6, 6, 5 and 6 bits at depth 1: their top pairs are offered
to the message hash above. Tree 4 also matches `mBitTip 4 = 7` bits at the bottom tip-join (`Skel.shape`). -/
def mBits : Nat → List Nat
  | 0 => [6, 8, 9, 7, 6, 5, 5] | 1 => [6, 8, 9, 7, 6, 5, 4, 4] | 2 => [6, 9, 9, 7, 6, 5, 5] | 3 => [19, 8, 7, 6, 4, 4, 4] | _ => [6, 9, 9, 4, 4]
/-- Matched bits at the bottom tip-join (`m = 0` in `shape`): 7 on Tree 4 (few-time top), 0 on HT Trees 0..3. -/
def mBitTip : Nat → Nat | 4 => 7 | _ => 0
/-- List caps at depth 1, 2, ...; the few-time tops with 16 and 32 owners use the first caps. A search in trees 0 to 2 may fail, so their lists are short. -/
def mCaps : Nat → List Nat
  | 0 => [7668, 1473, 966, 404, 201, 112, 92] | 1 => [7860, 1495, 979, 411, 206, 116, 72, 63] | 2 => [9318, 2294, 1193, 450, 216, 120, 99] | 3 => [7183, 1492, 543, 274, 134, 115, 112] | _ => [6477, 1915, 1083, 156, 75]
/-- Nonce ranges. The hypertree nonce sits in the 7-bit `step` field. Trees 0 to 2: the least `R` with `R * R` at least the tip-join caps (`jt_zero_tw`). -/
def mNonce : Nat → Nat | 0 => 10 | 1 => 9 | 2 => 10 | 3 => 12 | _ => 422
/-- Hypertree nonces stay below 128 (step field); the few-time top's below 512 (in `idx1`). -/
theorem mNonce_lt : ∀ t < 4, mNonce t < 128 := by decide
theorem mNonce_lt4 : mNonce 4 < 512 := by decide

/-- Low bits that two siblings at depth `d` share, if they are not nonce nodes. -/
def mBit (t d : Nat) : Nat := (mBits t).getD (d - 1) 0
def mCap (t d : Nat) : Nat := (mCaps t).getD (d - 1) 1
abbrev HI_A : Nat := 135
def merkleNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120)
abbrev P_F : Nat := 135 * 2 ^ 121 - 7
def grpLeaves (l g : Nat) : Nat := min 12 (htN l - 12 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
def nGrps (l : Nat) : Nat := (htN l + 11) / 12
def coefsOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, X => X % P_F :: coefsOf n (X / P_F)
def polyAt (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyAt x cs) % P_F
def startOf (coefs : List Nat) (lf ch : Nat) : Node := BitVec.ofNat 129 (polyAt (L_MAX * (lf % 12) + ch + 1) coefs)

inductive Tr
  | tip (r : Nat)
  | join (b n : Nat) (l r : Tr)
  deriving Repr, DecidableEq

namespace Tr
/-- Longest list at the node. -/
def cap : Tr → Nat
  | tip r => r
  | join _ n _ _ => n
/-- Calls below the top pair, and at the node itself, for every oracle. -/
def hardAt : Tr → Nat
  | tip r => r
  | join _ n l r => 2 * n + hardAt l + hardAt r
def hard : Tr → Nat
  | tip _ => 0
  | join _ _ l r => hardAt l + hardAt r
end Tr

/-- Shape of a tree of kind `t` with `nd` deep nonce nodes. The node has depth `d` and index `i`, and deep nonce nodes lie `m` levels below it; shallow
ones lie `m - 1` levels below and follow the deep ones. Two nonce nodes never match, so a nonce node's sibling is sent whole. -/
def shape (t nd : Nat) : Nat → Nat → Nat → Tr
  | 0, _, _ => .tip (mNonce t)
  | m + 1, d, i =>
    if m = 0 ∧ nd ≤ 2 * i then .tip (mNonce t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then mBitTip t else mBit t (d + 1)) (if d = 0 then mTop t else mCap t d)
      (shape t nd m (d + 1) (2 * i)) (shape t nd m (d + 1) (2 * i + 1))

/-- A chosen node: its value and how it was made. -/
inductive VT
  | low (v : Node) (nonce : Nat)
  | up (v : Node) (l r : VT)
  deriving DecidableEq

instance : Inhabited VT := ⟨.low 0 0⟩

namespace VT
def val : VT → Node
  | low v _ => v
  | up v _ _ => v
/-- Way down to the nonce node on the route `bs` (top first, `true` is right): siblings, lowest first, and the nonce. -/
def path : VT → List Bool → List Node × Nat
  | low _ n, _ => ([], n)
  | up _ _ _, [] => ([], 0)
  | up _ l r, b :: bs => let p := (if b then r else l).path bs; (p.1 ++ [(if b then l else r).val], p.2)
end VT

/-- The hash of a tree. Node `(k, i)`: height and index; `ask k i nonce a b` is its query, and `lv k i` are the two values below a nonce node. -/
structure Ctx where
  ask : Nat → Nat → Nat → Node → Node → Query
  lv : Nat → Nat → Node × Node

def agree (b : Nat) (x y : Node) : Bool := x.toNat % 2 ^ b == y.toNat % 2 ^ b

/-- What the lazy phase knows at a node. `seen`: examined inputs with their values, oldest first. `xs`, `ys`: entries read from the children, oldest first;
`q`: pairs found and not yet hashed. -/
inductive St
  | tip (seen : List Node)
  | join (seen : List ((Node × Node) × Node)) (l r : St) (xs ys : List VT) (q : List (VT × VT))

def St.init : Tr → St
  | .tip _ => .tip []
  | .join _ _ l r => .join [] (init l) (init r) [] [] []

/-- The part of a `join` state that the search for pairs changes. -/
structure Half where
  l : St
  r : St
  xs : List VT
  ys : List VT
  q : List (VT × VT)

/-- Read entries, left and right in turn, until a pair is found. -/
def fillM (b : Nat) (nl nr : St → OracleComp HashSpec (Option VT × St)) : Nat → Half → OracleComp HashSpec (Bool × Half)
  | 0, h => pure (!h.q.isEmpty, h)
  | fuel + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.xs.length = h.ys.length then do
      let (x, l') ← nl h.l
      match x with
      | none => pure (false, { h with l := l' })
      | some x => fillM b nl nr fuel { h with l := l', xs := h.xs ++ [x], q := (h.ys.filter fun y => agree b x.val y.val).map fun y => (x, y) }
    else do
      let (y, r') ← nr h.r
      match y with
      | none => pure (false, { h with r := r' })
      | some y => fillM b nl nr fuel { h with r := r', ys := h.ys ++ [y], q := (h.xs.filter fun x => agree b x.val y.val).map fun x => (x, y) }

/-- The next entry of node `(k, i)`; `none` if the list is full or the new value has a twin. -/
def nextM (c : Ctx) : Tr → Nat → Nat → St → OracleComp HashSpec (Option VT × St)
  | .tip r, k, i, .tip seen =>
    if seen.length < r then do
      let a ← hQuery (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)
      let v := merkleNodeOf a
      pure (if seen.contains v then none else some (.low v seen.length), .tip (seen ++ [v]))
    else pure (none, .tip seen)
  | .join b n tl tr, k, i, .join seen l r xs ys q =>
    if seen.length < n then do
      let (ok, h) ← fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩
      match ok, h.q with
      | true, p :: q' => do
          let a ← hQuery (c.ask k i 0 p.1.val p.2.val)
          let v := merkleNodeOf a
          pure (if (seen.map Prod.snd).contains v then none else some (.up v p.1 p.2), .join (seen ++ [((p.1.val, p.2.val), v)]) h.l h.r h.xs h.ys q')
      | _, _ => pure (none, .join seen h.l h.r h.xs h.ys h.q)
    else pure (none, .join seen l r xs ys q)
  | _, _, _, s => pure (none, s)

/-- Run `f` over a list. -/
def forL {α β : Type} (f : α → OracleComp HashSpec β) : List α → OracleComp HashSpec (List β)
  | [] => pure []
  | a :: as => do
      let b ← f a
      let bs ← forL f as
      pure (b :: bs)

/-- All pairs of two lists that agree in `b` bits. -/
def pairs (b : Nat) (L R : List VT) : List (VT × VT) := L.flatMap fun x => (R.filter fun y => agree b x.val y.val).map fun y => (x, y)

/-- Entries whose value occurs once among the examined values `ex`. -/
def lone (ex : List Node) (l : List VT) : List VT := l.filter fun x => ex.count x.val == 1

/-- The first `n` pairs of two lists, in the order in which the lazy phase finds them. -/
def dl (b n : Nat) (X Y : List Node) : List (Node × Node) := (disc (agree b) X Y (X.length + Y.length)).take n

/-- Hash the inputs that are not in the memory `m`, and add them. -/
def addM (c : Ctx) (k i : Nat) : List (Node × Node) → List ((Node × Node) × Node) → OracleComp HashSpec (List ((Node × Node) × Node))
  | [], m => pure m
  | p :: ps, m =>
    if (m.lookup p).isSome then addM c k i ps m
    else do
      let a ← hQuery (c.ask k i 0 p.1 p.2)
      addM c k i ps (m ++ [(p, merkleNodeOf a)])

/-- Complete list and usable entries of node `(k, i)`, after a lazy phase that ended in the given state. -/
def batchM (c : Ctx) : Tr → Nat → Nat → St → OracleComp HashSpec (List Node × List VT)
  | .tip r, k, i, .tip seen => do
      let new ← forL (fun n => do
        let a ← hQuery (c.ask k i n (c.lv k i).1 (c.lv k i).2)
        pure (merkleNodeOf a)) ((List.range r).drop seen.length)
      let vs := seen ++ new
      pure (vs, lone vs ((List.range r).map fun n => .low (vs.getD n 0) n))
  | .join b n tl tr, k, i, .join seen l r _ _ _ => do
      let L ← batchM c tl (k - 1) (2 * i) l
      let R ← batchM c tr (k - 1) (2 * i + 1) r
      let F := dl b n L.1 R.1
      let C := (pairs b L.2 R.2).take n
      let m ← addM c k i (F ++ C.map fun p => (p.1.val, p.2.val)) seen
      let g := fun p : Node × Node => (m.lookup p).getD 0
      pure (F.map g, lone (m.map Prod.snd) (C.map fun p => .up (g (p.1.val, p.2.val)) p.1 p.2))
  | _, _, _, _ => pure ([], [])

/-- **The search**: the two matched nodes below the root `(k, 0)`. -/
def searchM (c : Ctx) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b _ tl tr, k => do
      let (_, h) ← fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩
      match h.q with
      | p :: _ => pure (some p)
      | [] => do
          let L ← batchM c tl (k - 1) 0 h.l
          let R ← batchM c tr (k - 1) 1 h.r
          pure (pairs b L.2 R.2).head?

/-! ### A tree whose top pair is found with the message hash above it (no counter is sent)

`fullU` offers the top pairs in order of discovery to the root call `c.ask k 0 0`, which is the message hash of the leaf above, until an answer is accepted.
Three things end it without a result: `n` offers, refused word number `SKIP_K + 1` (as in `searchSkipM`; both phases share this budget), and a twin in the first phase.
A short list without a twin starts the second phase. -/

/-- What an answer means: an accepted word, or a word that is refused. -/
structure Judge where
  ok : BitVec 256 → Bool
  bad : BitVec 256 → Bool
instance : CoeFun Judge fun _ => BitVec 256 → Bool := ⟨Judge.ok⟩
instance : Coe Judge (BitVec 256 → Bool) := ⟨Judge.ok⟩
/-- No refused word is left (`j` of them were). -/
def Judge.stop (A : Judge) (j : Nat) (a : BitVec 256) : Bool := A.bad a && j == 0
def Judge.left (A : Judge) (j : Nat) (a : BitVec 256) : Nat := if A.bad a then j - 1 else j

/-- The first phase met no twin: every node has examined different values. -/
def St.clean : St → Bool
  | .tip seen => decide seen.Nodup
  | .join seen l r _ _ _ => decide (seen.map Prod.snd).Nodup && clean l && clean r

/-- Offer at most `n` pairs, one message call each, with `j` refused words to spare. `rest` goes on when no pair comes. -/
def tryM (c : Ctx) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) (b : Nat) (tl tr : Tr) (k : Nat) : Nat → Nat → Half → OracleComp HashSpec (Option (VT × VT))
  | 0, _, _ => pure none
  | n + 1, j, H => do
    let x ← fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H
    match x.2.q with
    | [] => rest j x.2
    | p :: q => do
      let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
      if A a then pure (some p) else if A.stop j a then pure none else tryM c A rest b tl tr k n (A.left j a) { x.2 with q := q }

def searchU (c : Ctx) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b n tl tr, k => tryM c A rest b tl tr k n SKIP_K ⟨St.init tl, St.init tr, [], [], []⟩

/-- Offer the pairs of a list. -/
def lastM (c : Ctx) (A : Judge) (k : Nat) : Nat → List (VT × VT) → OracleComp HashSpec (Option (VT × VT))
  | _, [] => pure none
  | j, p :: ps => do
    let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
    if A a then pure (some p) else if A.stop j a then pure none else lastM c A k (A.left j a) ps

/-- The lazy phase has not offered the pair: one side is new. -/
def newPair (h : Half) (p : VT × VT) : Bool := !(decide (p.1.val ∈ h.xs.map VT.val) && decide (p.2.val ∈ h.ys.map VT.val))

/-- After the first phase: nothing if it met a twin. Else full lists, then new pairs. Both phases together offer at most `n`: the lazy phase has offered all pairs of `h.xs` and `h.ys`. -/
def restU (c : Ctx) (A : Judge) (b n : Nat) (tl tr : Tr) (k j : Nat) (h : Half) : OracleComp HashSpec (Option (VT × VT)) :=
  if h.l.clean && h.r.clean then do
    let L ← batchM c tl (k - 1) 0 h.l
    let R ← batchM c tr (k - 1) 1 h.r
    lastM c A k j (((pairs b L.2 R.2).filter (newPair h)).take (n - (pairs b h.xs h.ys).length))
  else pure none

/-- **The search of a tree whose counter is not sent.** -/
def fullU (c : Ctx) (A : Judge) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b n tl tr, k => searchU c A (restU c A b n tl tr k) (.join b n tl tr) k

/-- Honest choice at every node: matched siblings, and every value is the hash of what lies below it. -/
def VT.Good (h : Hash) (c : Ctx) : Tr → Nat → Nat → VT → Prop
  | .tip r, k, i, .low v n => n < r ∧ v = merkleNodeOf (h (c.ask k i n (c.lv k i).1 (c.lv k i).2))
  | .join b _ tl tr, k, i, .up v x y => agree b x.val y.val = true ∧ v = merkleNodeOf (h (c.ask k i 0 x.val y.val)) ∧
      Good h c tl (k - 1) (2 * i) x ∧ Good h c tr (k - 1) (2 * i + 1) y
  | _, _, _, _ => False

/-- Result of a whole search. -/
def PairGood (h : Hash) (c : Ctx) : Tr → Nat → VT × VT → Prop
  | .join b _ tl tr, k, p => agree b p.1.val p.2.val = true ∧ p.1.Good h c tl (k - 1) 0 ∧ p.2.Good h c tr (k - 1) 1
  | _, _, _ => False

end ShrincsGolfCandidate.S2769
