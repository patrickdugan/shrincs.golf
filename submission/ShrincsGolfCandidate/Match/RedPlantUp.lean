import ShrincsGolfCandidate.Match.RedPlantSite1

/-! # `PlantTree.lean`, part 1 (`RedPlantTree1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

/-- Result and calls of `p`, from call number `i` on, if call number `j` is answered by `f j`. -/
noncomputable def runS (f : Nat → BitVec 256) {α : Type} : OracleComp HashSpec α → Nat → α × List Query :=
  OracleComp.construct (fun a _ => (a, [])) fun q _ next i => ((next (f i) (i + 1)).1, q :: (next (f i) (i + 1)).2)

/-- A tree with a search: a hypertree tree, or the top of a few-time instance. -/
inductive STree
  | ht (l : Fin 4) (tree : TreeN l.val)
  | fts (pos : PosN)
  deriving DecidableEq

/-- More than the calls of any search: at most `mTop` message calls (1,412,468) and `Tr.hard` node calls (251,540) in one tree, 1,664,008 together. -/
abbrev TIMES : Nat := 2 ^ 21

abbrev TimeN : Type := Fin TIMES

abbrev SrchTab : Type := STree → TimeN → BitVec 256

def stream (f : TimeN → BitVec 256) (i : Nat) : BitVec 256 := f ⟨i % TIMES, Nat.mod_lt _ (by decide)⟩

namespace STree

def shape : STree → Tr
  | ht l _ => htShape l.val
  | fts pos => ftsShape (posULog pos.val)

def height : STree → Nat
  | ht l _ => htHeight l.val
  | fts pos => posULog pos.val

/-- Query of node `(k, i)`. -/
def ask : STree → Nat → Nat → Nat → Node → Node → Query
  | ht l tree => (htCtx l.val tree.val []).ask
  | fts pos => (ftsCtx pos.val []).ask

/-- The two hidden inputs of a nonce node; `none` at other nodes. -/
def inputs : STree → Nat → Nat → Option (Label × Label)
  | ht l tree, k, i =>
    let a := leafAtIdx l.val (k - 1) (2 * i)
    let b := leafAtIdx l.val (k - 1) (2 * i + 1)
    if h : ((k = 1 ∧ 2 * i + 1 < htDeep l.val) ∨ (k = 2 ∧ htDeep l.val / 2 ≤ 2 * i)) ∧ a < htN l.val ∧ b < htN l.val then
      some (.inr (.htLeaf l tree ⟨a, h.2.1⟩), .inr (.htLeaf l tree ⟨b, h.2.2⟩)) else none
  | fts pos, k, i => if h : k = 0 ∧ i < posU pos.val then some (topEdge pos 0 ⟨i, h.2⟩ 0, topEdge pos 0 ⟨i, h.2⟩ 1) else none

/-- Node `(k, i)` lies below the root and not below a nonce node. -/
def HasNode : STree → Nat → Nat → Prop
  | ht l _, k, i => k < htHeight l.val ∧ i < 2 ^ (htHeight l.val - k) ∧ (2 ≤ k ∨ k = 1 ∧ 2 * i + 1 < htDeep l.val)
  | fts pos, k, i => k < posULog pos.val ∧ i < 2 ^ (posULog pos.val - k)

/-- Bound of a nonce: the `step` field (7 bits) at a hypertree, the `idx1` field (9 bits used) at a few-time top. -/
def nCap : STree → Nat
  | ht _ _ => 128
  | fts _ => 512

theorem nCap_pos (t : STree) : 0 < t.nCap := by cases t <;> simp [nCap]

end STree

def leafVals (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) : List Node := (List.finRange (htN l.val)).map fun lf => labelNode v (.inr (.htLeaf l tree lf))

def ownerTops (v : CircuitVals) (pos : PosN) : List (Node × Node) :=
  (List.finRange (nOwners (posU pos.val) 0)).map fun o => (labelNode v (topEdge pos 0 o 0), labelNode v (topEdge pos 0 o 1))

/-- The hash of the tree on the honest circuit: the context that the signer gives to `searchM`. -/
def ctxOf (v : CircuitVals) : STree → Ctx
  | .ht l tree => htCtx l.val tree.val (leafVals v l tree)
  | .fts pos => ftsCtx pos.val (ownerTops v pos)

def srchM (c : Ctx) (t : STree) : OracleComp HashSpec (Option (VT × VT)) := searchM c t.shape t.height

/-- Calls of the search in `t`, in order. -/
noncomputable def srchCalls (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : List Query := (runS (stream f) (srchM (ctxOf v t) t) 0).2

/-- The chosen top pair of `t`, with everything below it. -/
noncomputable def pairOf (f : TimeN → BitVec 256) (t : STree) : Option (VT × VT) := (runS (stream f) (srchM ⟨t.ask, fun _ _ => 0⟩ t) 0).1

/-- A call at a matched tree. Only a nonce node has a nonce. -/
structure NodeCall where
  t : STree
  k : Nat
  i : Nat
  n : Nat
  a : Node
  b : Node

def NodeCall.q (c : NodeCall) : Query := c.t.ask c.k c.i c.n c.a c.b

def NodeCall.Ok (c : NodeCall) : Prop := c.t.HasNode c.k c.i ∧ c.n < c.t.nCap ∧ (c.t.inputs c.k c.i = none → c.n = 0)

/-- The chosen node below `x` on a route, top first. -/
def VT.sub : VT → List Bool → Option VT
  | x, [] => some x
  | .up _ l r, b :: bs => sub (if b then r else l) bs
  | .low _ _, _ :: _ => none

/-- The chosen node `(k, i)` of a tree of height `H`. -/
def subAt (H : Nat) (p : VT × VT) (k i : Nat) : Option VT :=
  match route (H - k) i with
  | [] => none
  | b :: bs => VT.sub (if b then p.2 else p.1) bs

/-- Chosen node `(k, i)` of `t`; `none` if the search failed or there is no such node. -/
noncomputable def chosen (f : TimeN → BitVec 256) (t : STree) (k i : Nat) : Option VT := (pairOf f t).bind fun p => subAt t.height p k i

noncomputable def topPair (f : TimeN → BitVec 256) (t : STree) : Option (Node × Node) := (pairOf f t).map nodesOf

/-- Children and nonce of a chosen node. -/
def madeOf (v : CircuitVals) (t : STree) (k i : Nat) : VT → Option (Nat × Node × Node)
  | .low _ n => (t.inputs k i).map fun u => (n, labelNode v u.1, labelNode v u.2)
  | .up _ l r => some (0, l.val, r.val)

open ShrincsGolfCandidate.S2795.Red (decodeBy)

/-- Only physical addresses decode. A virtual lane has no query of its own. -/
noncomputable def frame : Query → Option (Site × List Node) :=
  decodeBy (fun a => a.2.length = (parents a.1).length ∧ a.1.virtual = false)
    fun a => siteQuery a.1 a.2

/-- Tree, node, nonce and children of a call at a matched tree. -/
noncomputable def nodeFrame : Query → Option NodeCall := decodeBy NodeCall.Ok NodeCall.q

/-- The call above the top pair of the top tree. -/
def rootQuery (a b : Node) : Query := wireHN 3 0 0 8 0 a b

noncomputable def rootFrame : Query → Option (Node × Node) := decodeBy (fun _ => True) fun a => rootQuery a.1 a.2

/-- The two repetitions use distinct steps of the height-eight root domain. -/
def rootRepQuery (j : Fin 2) (x : BitVec 256) : Query := S2795.Wire.wireHRep 3 0 0 8 j.val x

noncomputable def rootRepFrame : Query → Option (Fin 2 × BitVec 256) :=
  decodeBy (fun _ => True) fun a => rootRepQuery a.1 a.2

theorem rootRepQuery_inj {i j : Fin 2} {x y : BitVec 256}
    (h : rootRepQuery i x = rootRepQuery j y) : i = j ∧ x = y := by
  unfold rootRepQuery at h
  obtain ⟨_, _, _, _, e, ex⟩ := S2795.Wire.wireHRep_inj (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) h
  exact ⟨Fin.ext e, ex⟩

def wotsQuery (w : WotsLeaf) (ctr : Nat) (lt rt : Node) : Query := S2795.Wire.wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt

noncomputable def wotsFrame : Query → Option (WotsLeaf × Nat × Node × Node) := decodeBy (fun a => a.2.1 < 2 ^ 24) fun a => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2

end ShrincsGolfCandidate.S2769.Red

/-!
# Trees whose top pair depends on the message hash above (`RedPlantUp.lean`)

Definitions. `t.up` is the leaf above a tree of layers 0 to 2 or a few-time top; no counter is sent. `callsOf`, `pairA`, `chosenA`, `topA` are the calls and the result of the signer's
search in any tree: `callsU`, `pairU` of the leaf above if there is one, else `srchCalls`, `pairOf`. All of them, and the word `wordU` of that leaf, depend on
the tree's own stream only (`Unsent4.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

/-- The tree that leaf `w` signs. -/
def WotsLeaf.sub (w : WotsLeaf) : STree :=
  if h0 : w.l.val = 0 then .fts ⟨w.below, lt_of_lt_of_eq w.below_lt (by rw [h0]; rfl)⟩
  else .ht ⟨w.l.val - 1, by omega⟩ ⟨w.below, lt_of_lt_of_eq w.below_lt (by
    have := w.l.isLt
    rw [htTreeBits_succ (w.l.val - 1) (by omega), Nat.sub_add_cancel (by omega), Nat.add_comm])⟩

/-- The leaf of layer 0 above the few-time top `pos`. -/
def ftsLeaf (pos : PosN) : WotsLeaf :=
  ⟨0, ⟨pos.val / 512, by have := pos.isLt; show pos.val / 512 < 2 ^ 28; omega⟩, ⟨pos.val % 512, (Nat.mod_lt _ (by decide)).trans_eq (by decide)⟩⟩

theorem ftsLeaf_sub (pos : PosN) : (ftsLeaf pos).sub = .fts pos :=
  (dif_pos rfl).trans (congrArg STree.fts (Fin.ext (show pos.val / 512 * 2 ^ 9 + pos.val % 512 = pos.val by omega)))

def msgQ (w : WotsLeaf) (a b : Node) : Query := wotsQuery w 0 a b

/-- The context `c` of the tree below `w`, with the message hash as its root call. -/
def ctxU (w : WotsLeaf) (c : Ctx) : Ctx := ⟨fun k i n a b => if k = w.sub.height then msgQ w a b else c.ask k i n a b, c.lv⟩

/-- The signer's search below `w`: an answer must have the carry of `w`. -/
def realU (ok : List Nat → Bool) (v : CircuitVals) (w : WotsLeaf) : OracleComp HashSpec (Option (VT × VT)) :=
  fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val (auth0CarryOf v w)) w.sub.shape w.sub.height

/-- The same search for carry 0, on a stream: its calls and its result. -/
noncomputable def callsU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) : List Query :=
  (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).2
noncomputable def pairU (ok : List Nat → Bool) (f : Nat → BitVec 256) (w : WotsLeaf) : Option (VT × VT) :=
  (runS f (fullU ⟨w.sub.ask, fun _ _ => 0⟩ (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).1
noncomputable def chosenU (ok : List Nat → Bool) (f : Nat → BitVec 256) (w : WotsLeaf) (k i : Nat) : Option VT := (pairU ok f w).bind fun p => subAt w.sub.height p k i

/-- The word of `w`: the last call of a successful search is the accepted message call. -/
noncomputable def wordU (ok : List Nat → Bool) (f : Nat → BitVec 256) (w : WotsLeaf) : Option (List Nat) := (pairU ok f w).bind fun _ =>
  decodeHWotsTarget w.l.val 0 (f ((runS f (fullU ⟨w.sub.ask, fun _ _ => 0⟩ (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).2.length - 1))

open Classical in
/-- The leaf above `t`; only the top tree has none. -/
noncomputable def STree.up (t : STree) : Option WotsLeaf := if h : ∃ w : WotsLeaf, w.sub = t then some h.choose else none

/-- Calls of the signer's search in `t`, in order, for carry 0. -/
noncomputable def callsOf (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : List Query :=
  match t.up with
  | some w => callsU (skipOK w.l.val) v (stream f) w
  | none => srchCalls v f t
/-- Its result. -/
noncomputable def pairA (f : TimeN → BitVec 256) (t : STree) : Option (VT × VT) :=
  match t.up with
  | some w => pairU (skipOK w.l.val) (stream f) w
  | none => pairOf f t
noncomputable def chosenA (f : TimeN → BitVec 256) (t : STree) (k i : Nat) : Option VT := (pairA f t).bind fun p => subAt t.height p k i
noncomputable def topA (f : TimeN → BitVec 256) (t : STree) : Option (Node × Node) := (pairA f t).map nodesOf

end ShrincsGolfCandidate.S2769.Red
