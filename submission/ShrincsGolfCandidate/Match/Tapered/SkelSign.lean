import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.Tapered.Bind2Fts
import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.S2795.Infra

/-! The 12-leaf PRF, sparse top tree, matched search and signing loop.
Only the lowest WOTS+C layer has a transmitted counter. -/
namespace ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (seqM searchSkipM)
open ShrincsGolfCandidate.S2795 (joinAns skSeedOf skPrfOf SKIP_K REJ_CAP)
open ShrincsGolfCandidate.S2769 (Tr VT Ctx Judge grpLeaves grpCalls grpCoefs nGrps coefsOf
  startOf searchM fullU merkleNodeOf)

set_option Elab.async false

theorem parent_eq (a : Answer) : HT.parentNode a = merkleNodeOf a := rfl

def shape (l nd : Nat) : Nat → Nat → Nat → Tr
  | 0, _, _ => .tip (R_nonce l)
  | m+1, d, i => if m = 0 ∧ nd ≤ 2*i then .tip (R_nonce l)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4*i then 0 else (mb.getD l []).getD d 0)
      (if d = 0 then (if l < 3 then mT l else 1) else (ls.getD l []).getD (d-1) 1)
      (shape l nd m (d+1) (2*i)) (shape l nd m (d+1) (2*i+1))

def treeShape (l : Nat) : Tr := shape l (deep l / 2) (ht l - 1) 0 0

theorem shape_cost :
    (List.range 4).all (fun l => (treeShape l).hard == HB l) = true := by decide +kernel

def leafAt (l k i : Nat) := if k = 0 then i else deep l + (i - deep l / 2)

def context (p : Pos) (l : Nat) (leaves : List Node) : Ctx where
  ask k i n a b := asQuery (HT.parent l (HT.tree p l) i (k-1) n (a,b))
  lv k i := (leaves.getD (leafAt l (k-1) (2*i)) 0, leaves.getD (leafAt l (k-1) (2*i+1)) 0)

def up (c : Ctx) (p : Pos) (l : Nat) : Ctx where
  ask k i n a b := if k = ht l then asQuery (HT.wordBlock p (l+1) 0 (a,b)) else c.ask k i n a b
  lv := c.lv

def atLeaf (p : Pos) (l i : Nat) : Pos :=
  ⟨((HT.tree p l * N l + i) * HT.span l) % positions, Nat.mod_lt _ (by decide)⟩

theorem atLeaf_spec (p : Pos) (l i : Nat) (hl : l < 4) (hi : i < N l) :
    HT.leaf (atLeaf p l i) l = i ∧ HT.tree (atLeaf p l i) l = HT.tree p l := by
  have hs := (HT.span_mul l hl).1
  have hn := (HT.span_mul l hl).2.1
  have hv : (atLeaf p l i).val / HT.span l = HT.tree p l * N l + i := by
    simp only [atLeaf, Nat.mod_eq_of_lt (HT.span_bound p l i hl hi), Nat.mul_div_cancel _ hs]
  constructor
  · rw [HT.leaf, hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · conv => lhs; unfold HT.tree
    rw [HT.span, ← Nat.div_div_eq_div_mul, hv, Nat.mul_comm, Nat.mul_add_div hn,
      Nat.div_eq_of_lt hi, Nat.add_zero]

def coeffsM (seed : Seed) (p : Pos) (l g : Nat) : OracleComp HashSpec (List Nat) := do
  let xs ← seqM (fun k => ask (HT.block 9 l (HT.tree p l) g k 0 0 (seed.setWidth 129) 0 0))
    (grpCalls l g) 0
  pure (coefsOf (grpCoefs l g) (joinAns xs))

structure Chain where
  last : Node
  cut : Node
  checkpoints : List Node
  deriving Inhabited

/-- Checkpoints at 0, 8, 16, 24, 32, 40, 42. Reopening any digit of
the top layer spends at most seven more calls. -/
def sparseM (walk : Nat → Nat → Node → OracleComp HashSpec Node) (x : Node) :
    OracleComp HashSpec Chain := do
  let a ← walk 8 0 x
  let b ← walk 8 8 a
  let c ← walk 8 16 b
  let d ← walk 8 24 c
  let e ← walk 8 32 d
  let y ← walk 2 40 e
  pure ⟨y,x,[x,a,b,c,d,e,y]⟩

def chainM (p : Pos) (l : Nat) (co ds : List Nat) (es : List Node) (c : Nat) :
    OracleComp HashSpec Chain := do
  let x := startOf co (HT.leaf p l) c
  let walk := HT.walkM ask p l c es
  if l = 3 then sparseM walk x else
    let d := ds.getD c 0
    let y ← walk (w l - 1 - d) 0 x
    let z ← walk d (w l - 1 - d) y
    pure ⟨z,y,[]⟩

structure Leaf where
  node : Node
  chains : List Chain
  deriving Inhabited

def buildLeafM (p : Pos) (l : Nat) (co ds : List Nat) : OracleComp HashSpec Leaf := do
  let a := L l - 3
  let xs ← seqM (chainM p l co ds []) a 0
  let ts ← seqM (chainM p l co ds (xs.map Chain.last)) 3 a
  let ans ← ask (HT.leafBlock p l (ts.map Chain.last))
  pure ⟨reduce merkleRadix ans, xs ++ ts⟩

def leavesM (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat) :
    OracleComp HashSpec (List Leaf) := do
  let groups ← seqM (fun g => do
    let co ← coeffsM seed p l g
    seqM (fun j => do
      let i := 12*g+j
      buildLeafM (atLeaf p l i) l co (if i = HT.leaf p l then ds else []))
      (grpLeaves l g) 0) (nGrps l) 0
  pure groups.flatten

structure Top where
  leaves : List Leaf
  pair : VT × VT

def makeTopM (seed : Seed) : OracleComp HashSpec (Option Top) := do
  let p : Pos := ⟨0,by decide⟩
  let leaves ← leavesM seed p 3 []
  let t ← searchM (context p 3 (leaves.map Leaf.node)) (treeShape 3) (ht 3)
  pure (t.map fun pair => ⟨leaves,pair⟩)

def nodes (t : VT × VT) := (t.1.val, t.2.val)

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← makeTopM (skSeedOf sk)
  HT.rootM ask ((t.map fun v => nodes v.pair).getD (0,0))

def topPath (p : Pos) (l : Nat) (pair : VT × VT) : List Node × Nat :=
  let n := HT.pathLen p l - 1
  let i := HT.index p l / 2
  let bits := (List.range (n-1)).reverse.map i.testBit
  let left := !(i.testBit (n-1))
  let o := (if left then pair.1 else pair.2).path bits
  (o.1 ++ [if left then pair.2.val else pair.1.val],o.2)

def topStrip (x : Node) : Nat × Carry :=
  let y := x.toNat / 2^19
  (y / HMSG_T, ⟨y % HMSG_T,Nat.mod_lt _ (by decide)⟩)

def topTarget (t : Top) (p : Pos) := (topStrip ((topPath p 3 t.pair).1.getLastD 0)).2

def siblingM (seed : Seed) (t : Top) (p : Pos) (l : Nat) : OracleComp HashSpec Node := do
  let i := HT.leaf p l ^^^ 1
  if l = 3 then pure (t.leaves.getD i default).node else
    let co ← coeffsM seed p l (i/12)
    let x ← buildLeafM (atLeaf p l i) l co []
    pure x.node

/-- A hit with a disallowed word uses one of the thirteen skipped
hits. A miss or a different carry only consumes a trial. -/
def hit (l target : Nat) (a : Answer) : Option (List Nat) :=
  let x := a.toNat % 2^144
  if x < KH * CT l * NX l ∧ x / NX l % CT l = target then
    some (HT.unrank (w l) (L l) (V l) (x % NX l)) else none

def judge (l target : Nat) : Judge where
  ok a := (hit l target a).any (HT.validDigits l)
  bad a := (hit l target a).any fun ds => !HT.validDigits l ds

def counterM (p : Pos) (sib : Node) (roots : Node × Node) :
    OracleComp HashSpec (Option (Nat × List Nat)) :=
  searchSkipM (fun ctr => asQuery (HT.wordBlock p 0 ctr roots))
    (hit 0 (sib.toNat % CT 0)) (HT.validDigits 0) (CR 0) 0 SKIP_K

structure OpenLayer where
  sibling : Node
  path : List Node
  salt : Nat
  cuts : List Node

def signTreeM (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat) (above : Node) :
    OracleComp HashSpec (Option (OpenLayer × List Nat)) := do
  let leaves ← leavesM seed p l ds
  let ctx := context p l (leaves.map Leaf.node)
  let t := above.toNat % CT (l+1)
  let pair ← fullU (up ctx p l) (judge (l+1) t) (treeShape l) (ht l)
  match pair with
  | none => pure none
  | some q =>
    let ans ← ask (HT.wordBlock p (l+1) 0 (nodes q))
    let i := HT.leaf p l
    let path := topPath p l q
    let o := OpenLayer.mk (leaves.getD (i ^^^ 1) default).node path.1 path.2
      ((leaves.getD i default).chains.map Chain.cut)
    pure (some (o,(hit (l+1) t ans).getD []))

def openTopM (t : Top) (p : Pos) (ds : List Nat) : OracleComp HashSpec OpenLayer := do
  let i := HT.leaf p 3
  let cs := (t.leaves.getD i default).chains
  let es := (cs.take (L 3 - 3)).map Chain.last
  let cuts ← seqM (fun c => do
    let st := w 3 - 1 - ds.getD c 0
    let x := (cs.getD c default).checkpoints.getD (st/8) 0
    HT.walkM ask p 3 c es (st%8) (8*(st/8)) x) (L 3) 0
  let path := topPath p 3 t.pair
  pure ⟨(t.leaves.getD (i ^^^ 1) default).node, path.1, path.2, cuts⟩

def low (r x : Nat) (hr : 0 < r := by decide) : Fin r := ⟨x % r,Nat.mod_lt _ hr⟩

def packFts (s : Signed) : FtsFields :=
  (low merkleRadix s.other.toNat, low guardRadix s.proof.privateCut.toNat,
   fun j => low chainRadix (s.proof.edge j.val).toNat)

theorem pack_fts_eq (s : Signed) (h : s.Encodable) : packFts s = s.toFields h := by
  apply Prod.ext
  · exact Fin.ext (Nat.mod_eq_of_lt h.1)
  apply Prod.ext
  · exact Fin.ext (Nat.mod_eq_of_lt h.2.1)
  funext j
  exact Fin.ext (Nat.mod_eq_of_lt (h.2.2 _ j.isLt))

def streamOf (p : Pos) (xs : List Node) :=
  ((List.range authSlots).map fun j =>
    (xs.getD j 0).toNat % 2^120 / 2^((HT.slotBits p).getD j 0) * 2^(HT.streamOff p j)).sum

def packHT (p : Pos) (a b c d : OpenLayer) : HTFields :=
  let path := a.path ++ b.path ++ c.path ++ d.path.dropLast
  let cuts := a.cuts ++ b.cuts ++ c.cuts ++ d.cuts
  ((low (R_nonce 0) a.salt, low (R_nonce 1) b.salt,
    low (R_nonce 2) c.salt, low (R_nonce 3) d.salt),
   (low (authRadix 0) (a.sibling.toNat / CT 0), low (authRadix 1) (b.sibling.toNat / CT 1),
    low (authRadix 2) (c.sibling.toNat / CT 2), low (authRadix 3) (d.sibling.toNat / CT 3)),
   low (THI * 2^TLO) (topStrip (d.path.getLastD 0)).1,
   fun i => low chainRadix (cuts.getD i.val 0).toNat,
   fun i => low A ((path.getD i.val 0).toNat / 2^120),
   low (2^streamBits) (streamOf p path) (Nat.two_pow_pos _))

/-- The sibling and its PRF coefficients are needed before we have
the word for this layer. Save both for the subsequent tree search. -/
structure Saved where
  co : List Nat
  leaf : Leaf

def sibIndex (p : Pos) (l : Nat) := HT.leaf p l ^^^ 1

def saveM (seed : Seed) (p : Pos) (l : Nat) : OracleComp HashSpec Saved := do
  let i := sibIndex p l
  let co ← coeffsM seed p l (i / 12)
  let x ← buildLeafM (atLeaf p l i) l co []
  pure ⟨co,x⟩

def remainingM (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat) (s : Saved) :
    OracleComp HashSpec (List Leaf) := do
  let groups ← seqM (fun g => do
    let co ← (if sibIndex p l / 12 = g then pure s.co else coeffsM seed p l g)
    seqM (fun j => do
      let i := 12*g+j
      if sibIndex p l = i then pure s.leaf else
        buildLeafM (atLeaf p l i) l co (if i = HT.leaf p l then ds else []))
      (grpLeaves l g) 0) (nGrps l) 0
  pure groups.flatten

def cachedTreeM (seed : Seed) (p : Pos) (l : Nat) (s : Saved) (ds : List Nat) (above : Node) :
    OracleComp HashSpec (Option (OpenLayer × List Nat)) := do
  let leaves ← remainingM seed p l ds s
  let ctx := context p l (leaves.map Leaf.node)
  let t := above.toNat % CT (l+1)
  let pair ← fullU (up ctx p l) (judge (l+1) t) (treeShape l) (ht l)
  match pair with
  | none => pure none
  | some q =>
    let ans ← ask (HT.wordBlock p (l+1) 0 (nodes q))
    let i := HT.leaf p l
    let path := topPath p l q
    let o := OpenLayer.mk (leaves.getD (i ^^^ 1) default).node path.1 path.2
      ((leaves.getD i default).chains.map Chain.cut)
    pure (some (o,(hit (l+1) t ans).getD []))

def attemptM (seed : Seed) (t : Top) (n : Nonce) (d : Digest) :
    OracleComp HashSpec (Nat ⊕ Sig) := do
  let p := d.1
  let s0 ← saveM seed p 0
  let f ← ftsSignM ask d.route seed
  match ← counterM p s0.leaf.node f.roots with
  | none => pure (.inl 0)
  | some (ctr,ds) =>
    let s1 ← saveM seed p 1
    match ← cachedTreeM seed p 0 s0 ds s1.leaf.node with
    | none => pure (.inl 1)
    | some (a,u) =>
      let s2 ← saveM seed p 2
      match ← cachedTreeM seed p 1 s1 u s2.leaf.node with
      | none => pure (.inl 2)
      | some (b,v) =>
        let s3 ← siblingM seed t p 3
        match ← cachedTreeM seed p 2 s2 v s3 with
        | none => pure (.inl 3)
        | some (c,z) =>
          let o ← openTopM t p z
          let hd : Header := (n.1,n.2,low (2^24) ctr)
          pure (.inr (encode (hd,packFts f,packHT p a b c o)))

def retryCharge (l : ℕ) : ℕ := if l = 3 then 4 else if l = 2 then 3 else 2

def stopRetry (left a b l : ℕ) : Prop := 2 * left < b + 2 * a + retryCharge l

instance (left a b l : ℕ) : Decidable (stopRetry left a b l) := by
  unfold stopRetry
  infer_instance

/-- The total fuel includes misses and previously failed subtrees.
A failed layer 3 or 2 is excluded from subsequent attempts. -/
def signLoopM (seed : Seed) (msg : Message) (t : Top) (r : Salt) :
    Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option Sig)
  | 0, _, _, _ => pure none
  | fuel+1, left, bad3, bad2 => do
    let trial : Trial := ⟨(2^CAP_POW - (fuel+1)) % 2^CAP_POW, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let n := trialNonce r trial
    let ans ← ask (msgBlock n msg)
    match decodeHMsgTarget (topTarget t) ans with
    | none => signLoopM seed msg t r fuel left bad3 bad2
    | some d =>
      let i := HT.leaf d.1 3
      let j := HT.leaf d.1 2
      if bad3.contains i || bad2.contains (i,j) then signLoopM seed msg t r fuel left bad3 bad2
      else
        match ← attemptM seed t n d with
        | .inr sig => pure (some sig)
        | .inl l =>
          if stopRetry left bad3.length bad2.length l then pure none
          else
            signLoopM seed msg t r fuel (left-1) (if l = 3 then i::bad3 else bad3)
              (if l = 2 then (i,j)::bad2 else bad2)

def saltBlock (prf : Seed) (msg : Message) : Block :=
  BitVec.ofNat 512 (2 + 2^64 * (prf.toNat + 2^128 * msg.toNat))

def signIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let seed := skSeedOf sk
  match ← makeTopM seed with
  | none => pure none
  | some t =>
    let a ← ask (saltBlock (skPrfOf sk) msg)
    let r := low (2^SALT_BITS) a.toNat
    signLoopM seed msg t r (2^CAP_POW) REJ_CAP [] []


/-! All three ideal programs use the contest input and output types. -/
abbrev sizes : Sizes := ⟨SZ⟩

def idealProgram : (p : Program) → Input sizes p → OracleComp HashSpec (Option (Output sizes p))
  | .keygen, sk => some <$> keygenIdeal sk
  | .sign, (sk,msg) => signIdeal sk msg
  | .verify, (msg,pk,sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig

open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure)
attribute [local irreducible] verifyIdeal keygenIdeal signIdeal

private theorem map_cost (h : Hash) {α β : Type} (g : α → β) (x : OracleComp HashSpec α) :
    compBlocks h (g <$> x) = compBlocks h x := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]
  simp only [Function.comp_apply, compBlocks_pure, Nat.add_zero]

theorem verify_comps_le_limit (h : Hash) (input : Input sizes .verify) :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * compBlocks h (idealProgram .verify input) ≤
    VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * sizes.signature := by
  obtain ⟨msg,pk,sig⟩ := input
  rw [idealProgram, map_cost]
  exact verify_comps_limit h pk msg sig

/-! Connect the fixed leaf and sibling terms on the budget sheet to the
actual signer's calls, including partial coefficient groups and the sparse
top cache. Only the chain cut index depends on the requested digits. -/
open ShrincsGolfCandidate.S2795.Scheme (compBlocks_seqM evalWithAnswerFn_hQuery)
open scoped BigOperators

private theorem ask_cost (h : Hash) (b : Block) : compBlocks h (ask b) = 1 :=
  (run h).one b

private theorem walk_cost (h : Hash) (p : Pos) (l c : Nat) (es : List Node)
    (n st : Nat) (x : Node) :
    compBlocks h (HT.walkM ask p l c es n st x) = n :=
  (run h).ht_walk_charge p l c es n st x

theorem sparse_cost (h : Hash) (p : Pos) (c : Nat) (es : List Node) (x : Node) :
    compBlocks h (sparseM (HT.walkM ask p 3 c es) x) = 42 := by
  simp only [sparseM, compBlocks_bind, walk_cost, compBlocks_pure]

def DigitsLt (l : Nat) (ds : List Nat) : Prop := ∀ i, ds.getD i 0 < w l

theorem empty_digits (l : Nat) : DigitsLt l [] := by
  intro i
  change 0 < w l
  unfold w
  split <;> decide

theorem valid_digits_lt {l : Nat} {ds : List Nat} (hd : HT.validDigits l ds = true) :
    DigitsLt l ds := by
  simp only [HT.validDigits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
  intro i
  by_cases hi : i < ds.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hd.1.1.2 _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    exact empty_digits l i

theorem chain_cost (h : Hash) (p : Pos) (l : Nat) (co ds : List Nat) (es : List Node)
    (c : Nat) (hd : DigitsLt l ds) :
    compBlocks h (chainM p l co ds es c) = w l - 1 := by
  unfold chainM
  dsimp only
  split
  · subst l
    rw [sparse_cost]
    rfl
  · simp only [compBlocks_bind, walk_cost, compBlocks_pure]
    have := hd c
    omega

theorem buildLeaf_cost (h : Hash) (p : Pos) (l : Nat) (co ds : List Nat) (hd : DigitsLt l ds) :
    compBlocks h (buildLeafM p l co ds) = L l * (w l - 1) + 1 := by
  have hl : 3 ≤ L l := by unfold L; split <;> decide
  simp only [buildLeafM, compBlocks_bind, compBlocks_seqM, chain_cost h p l co ds _ _ hd,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ask_cost, compBlocks_pure, Nat.add_zero]
  rw [← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hl]

theorem coeffs_cost (h : Hash) (seed : Seed) (p : Pos) (l g : Nat) :
    compBlocks h (coeffsM seed p l g) = grpCalls l g := by
  simp only [coeffsM, compBlocks_bind, compBlocks_seqM, ask_cost, Finset.sum_const,
    Finset.card_range, smul_eq_mul, Nat.mul_one, compBlocks_pure, Nat.add_zero]

theorem openTop_cost (h : Hash) (t : Top) (p : Pos) (ds : List Nat) :
    compBlocks h (openTopM t p ds) ≤ 154 := by
  simp only [openTopM, compBlocks_bind, compBlocks_seqM, walk_cost, compBlocks_pure, Nat.add_zero]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (7 : Nat)) ?_) ?_
  · intro i _
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 8))
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    decide

theorem sibling_cost (h : Hash) (seed : Seed) (t : Top) (p : Pos) (l : Nat) (hl : l < 3) :
    compBlocks h (siblingM seed t p l) ≤ L l * (w l - 1) + 1 + 13 := by
  simp only [siblingM, if_neg (Nat.ne_of_lt hl), compBlocks_bind, coeffs_cost,
    buildLeaf_cost h _ _ _ _ (empty_digits _), compBlocks_pure, Nat.add_zero, grpCalls, grpLeaves]
  omega

theorem sibling_top_cost (h : Hash) (seed : Seed) (t : Top) (p : Pos) :
    compBlocks h (siblingM seed t p 3) = 0 := by
  rw [siblingM, if_pos rfl, compBlocks_pure]

private theorem group_sums (l : Nat) (hl : l < 4) :
    (∑ g ∈ Finset.range (nGrps l), grpCalls l g) = prfCalls (N l) ∧
    (∑ g ∈ Finset.range (nGrps l), grpLeaves l g) = N l := by
  have hr (f : Nat → Nat) (n : Nat) :
      (∑ j ∈ Finset.range n, f j) = ((List.range n).map f).sum := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, List.sum_range_succ, ih]
  rw [hr, hr]
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide +kernel

theorem leaves_cost (h : Hash) (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat)
    (hl : l < 4) (hd : DigitsLt l ds) :
    compBlocks h (leavesM seed p l ds) =
      N l * (L l * (w l - 1) + 1) + prfCalls (N l) := by
  have hleaf (q : Pos) (co : List Nat) (i : Nat) :
      compBlocks h (buildLeafM q l co (if i = HT.leaf p l then ds else [])) =
        L l * (w l - 1) + 1 := by
    apply buildLeaf_cost
    split
    · exact hd
    · exact empty_digits _
  simp only [leavesM, compBlocks_bind, compBlocks_seqM, coeffs_cost, hleaf, Nat.zero_add,
    Finset.sum_const, Finset.card_range, smul_eq_mul, compBlocks_pure, Nat.add_zero]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (group_sums l hl).1, (group_sums l hl).2,
    Nat.add_comm]

attribute [local irreducible] leavesM searchM makeTopM treeShape

theorem makeTop_cost (h : Hash) (seed : Seed) :
    let p : Pos := ⟨0, by decide⟩
    let leaves := evalWithAnswerFn h (leavesM seed p 3 [])
    compBlocks h (makeTopM seed) =
      N 3 * (L 3 * (w 3 - 1) + 1) + prfCalls (N 3) +
      compBlocks h (searchM (context p 3 (leaves.map Leaf.node)) (treeShape 3) (ht 3)) := by
  dsimp only
  rw [makeTopM, compBlocks_bind, compBlocks_bind, compBlocks_pure, Nat.add_zero,
    leaves_cost h seed _ 3 [] (by decide) (empty_digits 3)]

theorem keygen_cost (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = compBlocks h (makeTopM (skSeedOf sk)) + 1 := by
  have hr (q : Node × Node) : compBlocks h (HT.rootM ask q) = 1 := (run h).root_charge q
  rw [keygenIdeal, compBlocks_bind, hr]

/-! Successful counter search returns the same digits and carry used by
the verifier. Skipped words still consume trials, including the final one. -/

theorem hit_decode {l t : Nat} {a : Answer} {ds : List Nat}
    (e : hit l t a = some ds) (hd : HT.validDigits l ds = true) :
    HT.decodeWord l a = some (ds,t) := by
  unfold hit at e
  dsimp only at e
  split at e
  · rename_i he
    obtain rfl := Option.some.inj e
    simp only [HT.decodeWord, if_pos he.1, if_pos hd, he.2]
  · contradiction

private theorem accepted_spec (h : Hash) (inp : Nat → Query) (l target : Nat) :
    ∀ fuel start k ctr ds, evalWithAnswerFn h
       (searchSkipM inp (hit l target) (HT.validDigits l) fuel start k) = some (ctr,ds) →
       start ≤ ctr ∧ ctr < start + fuel ∧ HT.validDigits l ds = true ∧
       HT.decodeWord l (h (inp ctr)) = some (ds,target)
  | 0, _, _, _, _, e => by rw [searchSkipM, evalWithAnswerFn_pure] at e; cases e
  | fuel+1, start, k, ctr, ds, e => by
    rw [searchSkipM.eq_def] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    have next : ∀ k', evalWithAnswerFn h
        (searchSkipM inp (hit l target) (HT.validDigits l) fuel (start+1) k') = some (ctr,ds) →
        start ≤ ctr ∧ ctr < start + (fuel+1) ∧ HT.validDigits l ds = true ∧
        HT.decodeWord l (h (inp ctr)) = some (ds,target) := by
      intro k' he
      obtain ⟨ha,hb,hc⟩ := accepted_spec h inp l target fuel (start+1) k' ctr ds he
      exact ⟨by omega,by omega,hc⟩
    cases hh : hit l target (h (inp start)) with
    | none => rw [hh] at e; exact next k e
    | some word =>
      rw [hh] at e
      dsimp only at e
      split at e
      · rename_i hv
        rw [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨le_rfl,by omega,hv,hit_decode hh hv⟩
      · cases k with
        | zero => rw [evalWithAnswerFn_pure] at e; cases e
        | succ k => exact next k e

theorem counter_spec (h : Hash) (p : Pos) (sib : Node) (roots : Node × Node)
    {ctr : Nat} {ds : List Nat} (e : evalWithAnswerFn h (counterM p sib roots) = some (ctr,ds)) :
    ctr < 2^24 ∧ HT.validDigits 0 ds = true ∧
    HT.decodeWord 0 (h (asQuery (HT.wordBlock p 0 ctr roots))) = some (ds,sib.toNat % CT 0) := by
  unfold counterM at e
  obtain ⟨_,hc,hd⟩ := accepted_spec h _ _ _ _ _ _ _ _ e
  exact ⟨lt_of_lt_of_le hc (by decide), hd⟩

/-- The only call after an accepted pair repeats its word hash.
The search moments can therefore use the one-call allowance in ask60. -/
theorem signTree_cost (h : Hash) (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat)
    (above : Node) (hl : l < 3) (hd : DigitsLt l ds) :
    let leaves := evalWithAnswerFn h (leavesM seed p l ds)
    let ctx := context p l (leaves.map Leaf.node)
    let t := above.toNat % CT (l+1)
    let search := fullU (up ctx p l) (judge (l+1) t) (treeShape l) (ht l)
    compBlocks h (signTreeM seed p l ds above) ≤
      N l * (L l * (w l - 1) + 1) + prfCalls (N l) + (compBlocks h search + 1) := by
  dsimp only
  rw [signTreeM, compBlocks_bind, compBlocks_bind, leaves_cost h seed p l ds (by omega) hd]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  split
  · rw [compBlocks_pure]; decide
  · rw [compBlocks_bind, ask_cost, compBlocks_pure]

/-! Variable-width matched siblings. At a short path the unused high
digits are zero and the stream ends at the last occupied slot. -/
section Stream
open HT

private def widthAt (p : Pos) (i : Nat) := 120 - (slotBits p).getD i 0
private def payload (p : Pos) (xs : List Node) (i : Nat) :=
  (xs.getD i 0).toNat % 2^120 / 2^((slotBits p).getD i 0)

private def prefixValue (p : Pos) (xs : List Node) (n : Nat) :=
  ((List.range n).map fun i => payload p xs i * 2^(streamOff p i)).sum

private theorem prefix_succ (p : Pos) (xs : List Node) (n : Nat) :
    prefixValue p xs (n+1) = prefixValue p xs n + payload p xs n * 2^(streamOff p n) :=
  List.sum_range_succ _ _

private theorem payload_lt (p : Pos) (xs : List Node) (i : Nat) :
    payload p xs i < 2^(widthAt p i) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by unfold widthAt; omega))

private theorem off_succ (p : Pos) (i : Nat) (hi : i < (slotBits p).length) :
    streamOff p (i+1) = streamOff p i + widthAt p i := by
  rw [streamOff, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    widthAt, List.getD_eq_getElem _ _ hi]
  rfl

private theorem off_mono (p : Pos) {i j : Nat} (h : i ≤ j) :
    streamOff p i ≤ streamOff p j := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih =>
    by_cases hj : j < (slotBits p).length
    · rw [off_succ p j hj]; exact Nat.le_add_right_of_le ih
    · refine ih.trans (le_of_eq ?_)
      rw [streamOff, streamOff, List.take_of_length_le (show (slotBits p).length ≤ j by omega),
        List.take_of_length_le (show (slotBits p).length ≤ j+1 by omega)]

private theorem prefix_lt (p : Pos) (xs : List Node) (hx : xs.length ≤ (slotBits p).length)
    (n : Nat) : prefixValue p xs n < 2^(streamOff p n) := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    rw [prefix_succ]
    by_cases hn : n < (slotBits p).length
    · rw [off_succ p n hn, Nat.pow_add, Nat.mul_comm (2^(streamOff p n))]
      have h := Nat.mul_le_mul_right (2^(streamOff p n)) (payload_lt p xs n)
      rw [Nat.succ_mul] at h
      omega
    · rw [payload, List.getD_eq_default _ _ (by omega)]
      rw [show (0 : Node).toNat = 0 by rfl, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.add_zero]
      exact ih.trans_le (Nat.pow_le_pow_right (by decide) (off_mono p (Nat.le_succ n)))

private theorem read_after (x a j w t : Nat) (h : j + w ≤ t) :
    (x + a * 2^t) / 2^j % 2^w = x / 2^j % 2^w := by
  obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 h
  rw [hu, Nat.pow_add, Nat.mul_comm (2^j), Nat.mul_comm _ u, ← Nat.mul_assoc,
    ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

theorem stream_bounds (p : Pos) (xs : List Node) (hx : xs.length ≤ (slotBits p).length) :
    streamOf p xs < 2^(streamOff p authSlots) :=
  prefix_lt p xs hx authSlots

theorem stream_read (p : Pos) (xs : List Node) (hx : xs.length ≤ (slotBits p).length)
    {i : Nat} (hi : i < (slotBits p).length) (ha : i < authSlots) :
    streamOf p xs / 2^(streamOff p i) % 2^(120 - (slotBits p).getD i 0) =
      (xs.getD i 0).toNat % 2^120 / 2^((slotBits p).getD i 0) := by
  suffices h : ∀ n, i + 1 ≤ n →
      prefixValue p xs n / 2^(streamOff p i) % 2^(widthAt p i) = payload p xs i from h _ ha
  intro n hn
  induction hn with
  | refl =>
    rw [prefix_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (prefix_lt p xs hx i), Nat.zero_add, Nat.mod_eq_of_lt (payload_lt p xs i)]
  | @step n h ih =>
    rw [prefix_succ, read_after _ _ _ _ _ (by rw [← off_succ p i hi]; exact off_mono p h)]
    exact ih

end Stream

section SlotLayout
open HT

private theorem joined_length {α : Type} (xs : Nat → List α) (len off : Nat → Nat)
    (h0 : off 0 = 0) (ho : ∀ i, off (i+1) = off i + len i)
    (n : Nat) (hx : ∀ i < n, (xs i).length = len i) :
    ((List.range n).flatMap xs).length = off n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun i hi => hx i (by omega)), ho]
    simp [hx n (by omega)]

private theorem joined_get {α : Type} (z : α) (xs : Nat → List α) (len off : Nat → Nat)
    (h0 : off 0 = 0) (ho : ∀ i, off (i+1) = off i + len i)
    (n : Nat) (hx : ∀ i < n, (xs i).length = len i)
    {i j : Nat} (hi : i < n) (hj : j < len i) :
    off i + j < off n ∧
    ((List.range n).flatMap xs).getD (off i+j) z = (xs i).getD j z := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hy := fun k (hk : k < n) => hx k (by omega)
    have hl := joined_length xs len off h0 ho n hy
    rw [List.range_succ, List.flatMap_append, ho]
    by_cases h : i = n
    · subst i
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
      simp [hj]
    · obtain ⟨ha,hb⟩ := ih hy (by omega)
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ⟨by omega,hb⟩

theorem slots_len (p : Pos) : (slotBits p).length = startSlot p 4 :=
  joined_length _ (slotCount p) (startSlot p) rfl (fun _ => rfl) 4
    (fun i _ => by rw [List.length_map, List.length_range])

theorem slot_at (p : Pos) {l j : Nat} (hl : l < 4) (hj : j < slotCount p l) :
    startSlot p l + j < (slotBits p).length ∧
    (slotBits p).getD (startSlot p l + j) 0 = skip p l j := by
  rw [slots_len]
  obtain ⟨h,e⟩ := joined_get 0 (fun i => (List.range (slotCount p i)).map (skip p i))
    (slotCount p) (startSlot p) rfl (fun _ => rfl) 4
    (fun i _ => by rw [List.length_map, List.length_range]) hl hj
  refine ⟨h,e.trans ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]

private def slotRow (l shallowBit : Nat) : List Nat :=
  let n := ht l - shallowBit
  (List.range (n - 1 - if l = 3 then 1 else 0)).map (fun j =>
    if j = 0 then 0 else (mb.getD l []).getD (n - j - 2) 0)

private def SlotBounds (xs : List Nat) : Prop :=
  xs.length ≤ authSlots ∧ ((xs.take authSlots).map (120 - ·)).sum ≤ streamBits ∧
    xs.all (fun b => decide (b ≤ 120)) = true

private theorem slot_versions : ∀ a b c d : Fin 2,
    SlotBounds (slotRow 0 a ++ slotRow 1 b ++ slotRow 2 c ++ slotRow 3 d) := by
  unfold SlotBounds
  decide +kernel

private theorem slots_fit (p : Pos) : SlotBounds (slotBits p) := by
  have hs (l : Nat) : shallow p l < 2 := by unfold shallow; split <;> decide
  have h := slot_versions ⟨_,hs 0⟩ ⟨_,hs 1⟩ ⟨_,hs 2⟩ ⟨_,hs 3⟩
  have e : slotBits p = slotRow 0 (shallow p 0) ++ slotRow 1 (shallow p 1) ++
      slotRow 2 (shallow p 2) ++ slotRow 3 (shallow p 3) := by
    simp only [slotBits, show List.range 4 = [0,1,2,3] by decide,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  rw [e]
  exact h

theorem skip_le (p : Pos) {l j : Nat} (hl : l < 4) (hj : j < slotCount p l) :
    skip p l j ≤ 120 := by
  obtain ⟨ha,hb⟩ := slot_at p hl hj
  rw [← hb, List.getD_eq_getElem _ _ ha]
  exact of_decide_eq_true ((List.all_eq_true.mp (slots_fit p).2.2) _ (List.getElem_mem ha))

theorem slot_bounds (p : Pos) :
    (slotBits p).length ≤ authSlots ∧ streamOff p authSlots ≤ streamBits :=
  ⟨(slots_fit p).1,(slots_fit p).2.1⟩

end SlotLayout

section Packed
open HT

def sentPath (o : Nat → OpenLayer) (l : Nat) : List Node :=
  if l = 3 then (o l).path.dropLast else (o l).path

def allPaths (o : Nat → OpenLayer) : List Node := (List.range 4).flatMap (sentPath o)
def allCuts (o : Nat → OpenLayer) : List Node := (List.range 4).flatMap (fun i => (o i).cuts)

structure FitsLayer (p : Pos) (l : Nat) (o : OpenLayer) : Prop where
  salt : o.salt < R_nonce l
  sibling : o.sibling.toNat < merkleRadix
  length : o.path.length = pathLen p l - 1
  nodes : ∀ x ∈ o.path, x.toNat < merkleRadix
  chains : o.cuts.length = L l
  cuts : ∀ x ∈ o.cuts, x.toNat < chainRadix

abbrev FitsLayers (p : Pos) (o : Nat → OpenLayer) := ∀ i < 4, FitsLayer p i (o i)

variable {p : Pos} {o : Nat → OpenLayer}

theorem sent_length (f : FitsLayers p o) (l : Nat) (hl : l < 4) :
    (sentPath o l).length = slotCount p l := by
  unfold sentPath slotCount
  split <;> simp only [List.length_dropLast, (f l hl).length, Nat.sub_zero]

theorem allPaths_length (f : FitsLayers p o) : (allPaths o).length = (slotBits p).length :=
  (joined_length _ _ _ rfl (fun _ => rfl) 4 (sent_length f)).trans (slots_len p).symm

private theorem path_at (f : FitsLayers p o) {l j : Nat} (hl : l < 4) (hj : j < slotCount p l) :
    (allPaths o).getD (startSlot p l+j) 0 = (o l).path.getD j 0 := by
  refine (joined_get 0 _ _ _ rfl (fun _ => rfl) 4 (sent_length f) hl hj).2.trans ?_
  rw [← sent_length f l hl] at hj
  unfold sentPath at hj ⊢
  by_cases he : l = 3
  · rw [if_pos he] at hj ⊢
    have hx := hj
    rw [List.length_dropLast] at hx
    rw [List.getD_eq_getElem _ _ hj, List.getElem_dropLast, List.getD_eq_getElem _ _ (by omega)]
  · rw [if_neg he]

private theorem path_pack (o : Nat → OpenLayer) :
    (o 0).path ++ (o 1).path ++ (o 2).path ++ (o 3).path.dropLast = allPaths o := by
  simp only [allPaths, show List.range 4 = [0,1,2,3] by decide,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

private theorem cut_pack (o : Nat → OpenLayer) :
    (o 0).cuts ++ (o 1).cuts ++ (o 2).cuts ++ (o 3).cuts = allCuts o := by
  simp only [allCuts, show List.range 4 = [0,1,2,3] by decide,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

def packed (p : Pos) (o : Nat → OpenLayer) := packHT p (o 0) (o 1) (o 2) (o 3)

theorem packed_stream (f : FitsLayers p o) :
    stream (packed p o) = streamOf p (allPaths o) := by
  have h := (stream_bounds p (allPaths o) (allPaths_length f).le).trans_le
    (Nat.pow_le_pow_right (by decide) (slot_bounds p).2)
  simp only [stream, packed, packHT, path_pack, low, Nat.mod_eq_of_lt h]

private theorem packed_hi (p : Pos) (o : Nat → OpenLayer) (k : Nat) (hk : k < authSlots) :
    hi (packed p o) k = ((allPaths o).getD k 0).toNat / 2^120 % A := by
  simp only [hi, dif_pos hk, packed, packHT, path_pack, low]

theorem packed_padding (f : FitsLayers p o) : padOK p (packed p o) = true := by
  have hx := allPaths_length f
  simp only [padOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, packed_stream f]
  refine ⟨⟨⟨(slot_bounds p).1,(slot_bounds p).2⟩,stream_bounds p _ hx.le⟩,?_⟩
  intro k hk
  by_cases hh : k < (slotBits p).length
  · exact .inl hh
  · right
    rw [packed_hi p o k hk, List.getD_eq_default _ _ (by omega)]
    rfl

theorem packed_header (f : FitsLayers p o) {l : Nat} (hl : l < 4) :
    nonce (packed p o) l = (o l).salt ∧
    joinLeaf (packed p o) l ((o l).sibling.toNat % CT l) = some (o l).sibling := by
  have h1 := Nat.mod_eq_of_lt (f l hl).salt
  have h2 := Nat.mod_eq_of_lt (rem0_fits l hl _ (f l hl).sibling)
  refine ⟨?_,rem0_restore _ _ _ (f l hl).sibling ?_⟩ <;>
    have h : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  · rcases h with rfl | rfl | rfl | rfl <;> exact h1
  · rcases h with rfl | rfl | rfl | rfl <;> exact h2

private theorem node_id (x : Node) : BitVec.ofNat 129 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem packed_cut (f : FitsLayers p o) {l c : Nat} (hl : l < 4) (hc : c < L l) :
    cut (packed p o) l c = (o l).cuts.getD c 0 := by
  obtain ⟨hb,he⟩ := joined_get (0 : Node) (fun i => (o i).cuts) L chainOff rfl
    (fun _ => rfl) 4 (fun i hi => (f i hi).chains) hl hc
  have hcut : ((o l).cuts.getD c 0).toNat < chainRadix := by
    rw [List.getD_eq_getElem _ _ (by rw [(f l hl).chains]; exact hc)]
    exact (f l hl).cuts _ (List.getElem_mem _)
  change chainOff l + c < htChains at hb
  change (allCuts o).getD _ _ = _ at he
  simp only [cut, dif_pos hb, packed, packHT, cut_pack, he, low, Nat.mod_eq_of_lt hcut, node_id]

private theorem restore_middle (x y : Nat) {b : Nat} (hb : b ≤ 120)
    (e : x % 2^b = y % 2^b) :
    x / 2^120 * 2^120 + x % 2^120 / 2^b * 2^b + y % 2^b = x := by
  rw [← e, ← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hb),
    Nat.add_assoc, Nat.mul_comm _ (2^b), Nat.div_add_mod, Nat.mul_comm, Nat.div_add_mod]

theorem packed_sibling (f : FitsLayers p o) {l j : Nat} (hl : l < 4) (hj : j < slotCount p l)
    (cur : Node) (e : ((o l).path.getD j 0).toNat % 2^(skip p l j) =
      cur.toNat % 2^(skip p l j)) :
    sibling p (packed p o) l j cur = (o l).path.getD j 0 := by
  obtain ⟨hk,hs⟩ := slot_at p hl hj
  have ha := hk.trans_le (slot_bounds p).1
  have hj' : j < (o l).path.length := by rw [(f l hl).length]; unfold slotCount at hj; omega
  have hhi : ((o l).path.getD j 0).toNat / 2^120 < A := by
    rw [List.getD_eq_getElem _ _ hj']
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ((f l hl).nodes _ (List.getElem_mem _))
  have hm := stream_read p (allPaths o) (allPaths_length f).le hk ha
  rw [hs,path_at f hl hj] at hm
  simp only [sibling, packed_stream f, packed_hi p o _ ha, path_at f hl hj,
    Nat.mod_eq_of_lt hhi, hm, restore_middle _ _ (skip_le p hl hj) e, node_id]

theorem packed_top (f : FitsLayers p o) :
    let x := (o 3).path.getLastD 0
    joinTop (packed p o) (topStrip x).2 = some (x.toNat / 2^19) := by
  have hx : ((o 3).path.getLastD 0).toNat < merkleRadix := by
    rcases List.mem_cons.mp (List.getLastD_mem_cons (l := (o 3).path) (a := (0 : Node))) with h|h
    · rw [h]; decide
    · exact (f 3 (by decide)).nodes _ h
  exact top_join _ _ _ hx (Nat.mod_eq_of_lt (top_fits _ hx)) rfl

end Packed

/-! Reconstruction of a matched pair. The subtree recursion follows the
base tree proof in Match.SkelCorrFts. The top sibling carries all of its
remaining bits in the digest and stream. -/
namespace Path
open ShrincsGolfCandidate.S2769 (Tr VT Ctx agree PairGood merkleNodeOf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery order evalWithAnswerFn_hQuery)

def InMerkle (x : Node) := x.toNat < merkleRadix
def route (n i : Nat) : List Bool := (List.range n).reverse.map i.testBit
/-- Siblings on the way down from the top pair, lowest first, and the nonce. -/
def openPair (p : VT × VT) : List Bool → List Node × Nat
  | [] => ([], 0)
  | b :: bs => let q := (if b then p.2 else p.1).path bs; (q.1 ++ [(if b then p.1 else p.2).val], q.2)
def nodesOf (p : VT × VT) : Node × Node := (p.1.val, p.2.val)
def climbM (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) : Nat → Nat → Nat → Node → OracleComp HashSpec Node
  | 0, _, _, cur => pure cur
  | n + 1, k, idx, cur => do
      let q := order idx cur (sib k cur)
      let ans ← hQuery (ask k (idx / 2) q.1 q.2)
      climbM ask sib n (k + 1) (idx / 2) (merkleNodeOf ans)
/-- Nonce range at the end of a route, and the matched bits on the way, lowest first. -/
def bitsOn : Tr → List Bool → Option (Nat × List Nat)
  | .tip r, [] => some (r, [])
  | .join b _ l r, x :: bs => (bitsOn (if x then r else l) bs).map fun q => (q.1, q.2 ++ [b])
  | _, _ => none

theorem route_succ (m i : Nat) : route (m + 1) i = i.testBit m :: route m i := by
  simp [route, List.range_succ]

theorem climb_snoc (h : Hash) (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) : ∀ n k idx cur,
    evalWithAnswerFn h (climbM ask sib (n + 1) k idx cur) =
      let x := evalWithAnswerFn h (climbM ask sib n k idx cur)
      let q := order (idx / 2 ^ n) x (sib (k + n) x)
      merkleNodeOf (h (ask (k + n) (idx / 2 ^ (n + 1)) q.1 q.2))
  | 0, k, idx, cur => by
    simp only [climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, Nat.add_zero]
    rw [show idx / 2 ^ 0 = idx from Nat.div_one idx]; rfl
  | n + 1, k, idx, cur => by
    have e := climb_snoc h ask sib n (k + 1) (idx / 2)
    rw [climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have d (a : Nat) : idx / 2 / 2 ^ a = idx / 2 ^ (a + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    dsimp only
    rw [d, d, show k + 1 + n = k + (n + 1) by omega]

theorem order_bit {i j : Nat} {b : Bool} (hb : i = 2 * j + b.toNat) (x y : Node) : order i (if b then y else x) (if b then x else y) = (x, y) := by
  subst hb; cases b <;> simp [order]

theorem bit_div (idx m : Nat) : idx / 2 ^ m = 2 * (idx / 2 ^ (m + 1)) + (idx.testBit m).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ m) with e | e <;> simp [e] <;> omega

theorem red_lt {H lo hi e : Nat} (hl : lo < 2 ^ e) (hh : hi < H) : lo + hi * 2 ^ e < H * 2 ^ e :=
  calc _ < 2 ^ e + hi * 2 ^ e := Nat.add_lt_add_right hl _
    _ = (hi + 1) * 2 ^ e := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hh
theorem inMerkle_merkleNodeOf (a : BitVec 256) : InMerkle (merkleNodeOf a) := by
  have e := red_lt (a.extractLsb' 0 120).isLt (Nat.mod_lt (a.extractLsb' 128 64).toNat (show ShrincsGolfCandidate.S2769.HI_A > 0 by decide))
  unfold InMerkle merkleNodeOf; rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans_lt e
variable (h : Hash) (c : Ctx)

theorem good_in {t : Tr} {k i : Nat} {v : VT} (hv : v.Good h c t k i) : InMerkle v.val := by
  rcases t with _ | _ <;> rcases v with _ | _
  · rw [VT.val, hv.2]; exact inMerkle_merkleNodeOf _
  · exact hv.elim
  · exact hv.elim
  · rw [VT.val, hv.2.1]; exact inMerkle_merkleNodeOf _

/-- What a sibling function must do on a path with siblings `S` and matched bits `B`. -/
def SibOk (sib : Nat → Node → Node) (kk m : Nat) (S : List Node) (B : List Nat) : Prop :=
  ∀ j < m, ∀ cur, agree (B.getD j 0) cur (S.getD j 0) = true → sib (kk + j) cur = S.getD j 0

theorem val_side (s : Bool) (x y : VT) : (if s then x else y).val = if s then x.val else y.val := by cases s <;> rfl
theorem agree_symm {b : Nat} {x y : Node} (e : agree b x y = true) : agree b y x = true := by
  unfold agree at *; rw [beq_iff_eq] at *; exact e.symm
theorem agree_side {b : Nat} {x y : Node} (e : agree b x y = true) (s : Bool) : agree b (if s then y else x) (if s then x else y) = true := by
  cases s
  · exact e
  · exact agree_symm e

theorem sib_init {sib : Nat → Node → Node} {kk m : Nat} {S : List Node} {B : List Nat} {x : Node} {b : Nat} (hS : S.length = m) (hB : B.length = m)
    (hs : SibOk sib kk (m + 1) (S ++ [x]) (B ++ [b])) : SibOk sib kk m S B ∧ ∀ cur, agree b cur x = true → sib (kk + m) cur = x := by
  constructor
  · intro j hj cur ha
    have := hs j (by omega) cur
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at this
    exact this ha
  · intro cur ha
    have := hs m (by omega) cur
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hS, hB, Nat.sub_self] at this
    exact this ha

/-- One subtree. -/
theorem node_fwd {r idx kk : Nat} : ∀ m t i v B, VT.Good h c t (kk + m) i v → bitsOn t (route m idx) = some (r, B) → idx / 2 ^ m = i →
    (v.path (route m idx)).1.length = m ∧ B.length = m ∧ (v.path (route m idx)).2 < r ∧ (∀ x ∈ (v.path (route m idx)).1, InMerkle x) ∧
    ∀ sib, SibOk sib kk m (v.path (route m idx)).1 B →
      evalWithAnswerFn h (climbM (fun k i => c.ask (k + 1) i 0) sib m kk idx
        (merkleNodeOf (h (c.ask kk idx (v.path (route m idx)).2 (c.lv kk idx).1 (c.lv kk idx).2)))) = v.val := by
  intro m
  induction m with
  | zero =>
    intro t i v B hv hb hi
    rw [pow_zero, Nat.div_one] at hi
    subst hi
    rcases t with r' | _
    · rcases v with ⟨x, n⟩ | _
      · cases hb
        exact ⟨rfl, rfl, hv.1, by simp [route, VT.path], fun _ _ => hv.2.symm⟩
      · exact hv.elim
    · cases hb
  | succ m ih =>
    intro t i v B hv hb hi
    rw [route_succ] at hb ⊢
    rcases t with _ | ⟨b, n, tl, tr⟩
    · cases hb
    rcases v with _ | ⟨x, l, r'⟩
    · exact hv.elim
    obtain ⟨ag, hx, g1, g2⟩ := hv
    rw [bitsOn] at hb
    obtain ⟨⟨r0, B0⟩, hb0, e⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hg : VT.Good h c (if idx.testBit m then tr else tl) (kk + m) (idx / 2 ^ m) (if idx.testBit m then r' else l) := by
      rw [bit_div, hi]
      cases idx.testBit m
      · exact g1
      · exact g2
    obtain ⟨p1, p2, p3, p4, p6⟩ := ih _ _ _ _ hg hb0 rfl
    have hv2 : InMerkle (if idx.testBit m then l else r').val := by
      cases idx.testBit m
      · exact good_in h c g2
      · exact good_in h c g1
    simp only [VT.path]
    refine ⟨by rw [List.length_append, p1]; rfl, by rw [List.length_append, p2]; rfl, p3, ?_, fun sib hs => ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact p4 y hy
      · rw [List.mem_singleton.1 hy]; exact hv2
    · obtain ⟨s1, s2⟩ := sib_init p1 p2 hs
      have hc := p6 sib s1
      rw [climb_snoc]
      dsimp only
      rw [hc, hi]
      have ha := agree_side ag (idx.testBit m)
      rw [val_side] at s2 ⊢
      rw [s2 _ ha, order_bit (bit_div idx m)]
      exact hx.symm

/-- **The whole tree**: `m + 1` siblings above a nonce node at height `kk`. -/
theorem tree_fwd {t : Tr} {r idx kk m : Nat} {p : VT × VT} {B : List Nat} (hp : PairGood h c t (kk + m + 1) p)
    (hb : bitsOn t (route (m + 1) idx) = some (r, B)) (hi : idx < 2 ^ (m + 1)) :
    (openPair p (route (m + 1) idx)).1.length = m + 1 ∧ (openPair p (route (m + 1) idx)).2 < r ∧ (∀ x ∈ (openPair p (route (m + 1) idx)).1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j < m + 1, ∀ cur,
      let x := (openPair p (route (m + 1) idx)).1.getD j 0
      agree (B.getD j 0) cur x = true →
      sib (kk + j) cur = x) →
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => c.ask (k + 1) i 0) sib m kk idx
        (merkleNodeOf (h (c.ask kk idx (openPair p (route (m + 1) idx)).2 (c.lv kk idx).1 (c.lv kk idx).2)))) = nd ∧
        order (idx / 2 ^ m) nd (sib (kk + m) nd) = nodesOf p := by
  rw [route_succ] at hb ⊢
  rcases t with _ | ⟨b, n, tl, tr⟩
  · exact hp.elim
  obtain ⟨ag, g1, g2⟩ := hp
  rw [Nat.add_sub_cancel] at g1 g2
  rw [bitsOn] at hb
  obtain ⟨⟨r0, B0⟩, hb0, e⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hd := bit_div idx m
  have hg : VT.Good h c (if idx.testBit m then tr else tl) (kk + m) (idx / 2 ^ m) (if idx.testBit m then p.2 else p.1) := by
    rw [hd, Nat.div_eq_of_lt hi]
    cases idx.testBit m
    · exact g1
    · exact g2
  obtain ⟨p1, p2, p3, p4, p6⟩ := node_fwd h c _ _ _ _ _ hg hb0 rfl
  have hv2 : InMerkle (if idx.testBit m then p.1 else p.2).val := by
    cases idx.testBit m
    · exact good_in h c g2
    · exact good_in h c g1
  simp only [openPair]
  refine ⟨by rw [List.length_append, p1]; rfl, p3, ?_, fun sib hs => ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact p4 y hy
    · rw [List.mem_singleton.1 hy]; exact hv2
  · refine ⟨_, p6 sib ?_, ?_⟩
    · intro j hj cur ha
      have e := hs j (by omega) cur
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at e
      exact e ha
    have s2 := hs m (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), p1, p2, Nat.sub_self] at s2
    have ha := agree_side ag (idx.testBit m)
    rw [val_side] at s2 ⊢
    rw [s2 _ ha, List.getD_cons_zero, order_bit hd]; rfl

end Path

namespace Path
open ShrincsGolfCandidate.S2769 (Tr VT Ctx agree PairGood merkleNodeOf)
open ShrincsGolfCandidate.S2795.Scheme (order)
open HT (leaf shallow skip pathLen index)

private def lane (l x : Nat) : Prop :=
  let s := if deep l ≤ x then 1 else 0
  let i := if deep l ≤ x then deep l / 2 + (x - deep l) else x
  let len := ht l - s
  let m := len - 2
  leafAt l s i = x ∧ leafAt l s (i ^^^ 1) = x ^^^ 1 ∧ x ^^^ 1 < N l ∧
    len - 1 = m+1 ∧ ht l = s+1+m+1 ∧ i / 2 < 2^(m+1) ∧
    (l = 3 → (if m = 0 then 0 else (mb.getD l []).getD (len - m - 2) 0) = 19) ∧
    bitsOn (treeShape l) (route (m+1) (i/2)) =
      some (R_nonce l, (List.range (m+1)).map fun j =>
        if j = 0 then 0 else (mb.getD l []).getD (len - j - 2) 0)

set_option maxRecDepth 100000 in
private theorem lane_ok : ∀ l : Fin 4, ∀ x : Fin (N l), lane l x := by
  simp only [lane]
  decide +kernel

theorem leaf_lt (p : Pos) (l : Nat) : leaf p l < N l := by
  apply Nat.mod_lt
  unfold N
  split <;> decide

theorem lane_spec (p : Pos) {l : Nat} (hl : l < 4) :
    let i := index p l
    let m := pathLen p l - 2
    leafAt l (shallow p l) i = leaf p l ∧
      leafAt l (shallow p l) (i ^^^ 1) = leaf p l ^^^ 1 ∧ leaf p l ^^^ 1 < N l ∧
      pathLen p l - 1 = m+1 ∧ ht l = shallow p l+1+m+1 ∧ i / 2 < 2^(m+1) ∧
      (l = 3 → skip p l m = 19) ∧
      bitsOn (treeShape l) (route (m+1) (i/2)) =
        some (R_nonce l, (List.range (m+1)).map (skip p l)) :=
  lane_ok ⟨l,hl⟩ ⟨_,leaf_lt p l⟩

end Path

namespace Path
open ShrincsGolfCandidate.S2769 (Tr VT Ctx agree PairGood merkleNodeOf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery order evalWithAnswerFn_hQuery)
open HT (leaf index pathLen shallow skip)

private theorem orient_order (i : Nat) (x y : Node) :
    orient (i.testBit 0) x y = order i x y := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
  rcases Nat.mod_two_eq_zero_or_one i with h|h <;> simp [orient, order, h]

def readSibling (p : Pos) (s : HTFields) (l top k : Nat) (cur : Node) : Node :=
  let j := k - (shallow p l+1)
  if l = 3 ∧ j = pathLen p l-2 then HT.topSibling top cur else HT.sibling p s l j cur

private def call (p : Pos) (l k i : Nat) (x y : Node) :=
  asQuery (HT.parent l (HT.tree p l) i k 0 (x,y))

theorem climb_eval (h : Hash) (p : Pos) (s : HTFields) (l top n j i : Nat) (cur : Node)
    (hn : j+n = pathLen p l-2) :
    evalWithAnswerFn h (HT.climbM ask p s l top n j i cur) =
      let k := shallow p l + 1 + j
      let v := evalWithAnswerFn h (climbM (call p l) (readSibling p s l top) n k i cur)
      order (i / 2^n) v (readSibling p s l top (k+n) v) := by
  induction n generalizing j i cur with
  | zero =>
    simp only [HT.climbM, climbM, evalWithAnswerFn_pure, Nat.add_zero, pow_zero, Nat.div_one,
      orient_order, readSibling, Nat.add_sub_cancel_left, and_iff_left (show j = _ from hn)]
  | succ n ih =>
    have he : readSibling p s l top (shallow p l+1+j) cur = HT.sibling p s l j cur := by
      rw [readSibling, Nat.add_sub_cancel_left, if_neg (by omega)]
    dsimp only
    rw [HT.climbM, evalWithAnswerFn_bind, ih (j+1) (i/2) _ (by omega),
      climbM, evalWithAnswerFn_bind, he, orient_order]
    simp only [ask, evalWithAnswerFn_hQuery, parent_eq, call, Nat.div_div_eq_div_mul, pow_succ',
      show shallow p l + 1 + (j+1) = shallow p l + 1 + j + 1 by omega,
      show shallow p l + 1 + j + 1 + n = shallow p l + 1 + j + (n+1) by omega]

theorem openPair_eq (p : Pos) (q : VT × VT) {l : Nat} (hl : l < 4) :
    openPair q (route (pathLen p l-2+1) (index p l/2)) = topPath p l q := by
  obtain ⟨_,_,_,he,_⟩ := lane_spec p hl
  rw [route_succ, topPath, he]
  simp only [Nat.add_sub_cancel, openPair, route]
  cases (index p l / 2).testBit (pathLen p l-2) <;> rfl

private theorem xor_one_eq (i : Nat) : i ^^^ 1 = if i % 2 = 0 then i + 1 else i - 1 := by
  have hm : (i ^^^ 1) % 2 = (i % 2) ^^^ 1 := Nat.xor_mod_two_pow (a := i) (b := 1) (n := 1)
  have hd : (i ^^^ 1) / 2 = i / 2 := by
    have := Nat.xor_div_two (a := i) (b := 1)
    simpa using this
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h] at hm; rw [if_pos h]; have : (0 ^^^ 1 : Nat) = 1 := rfl; omega
  · rw [h] at hm; rw [if_neg (by omega)]; have : (1 ^^^ 1 : Nat) = 0 := rfl; omega

theorem leaf_order (p : Pos) (l : Nat) (xs : List Node) (hl : l < 4) :
    orient ((index p l).testBit 0) (xs.getD (leaf p l) 0) (xs.getD (leaf p l ^^^ 1) 0) =
      (context p l xs).lv (shallow p l + 1) (index p l / 2) := by
  have ho (f : Nat → Node) (i : Nat) :
      order i (f i) (f (i ^^^ 1)) = (f (2*(i/2)), f (2*(i/2)+1)) := by
    rw [order, xor_one_eq]
    split
    · rw [show 2*(i/2) = i by omega]
    · rw [show 2*(i/2)+1 = i by omega, show 2*(i/2) = i-1 by omega]
  obtain ⟨h1,h2,_⟩ := lane_spec p hl
  rw [orient_order, ← h2, ← h1]
  exact ho (fun j => xs.getD (leafAt l (shallow p l) j) 0) (index p l)

end Path

namespace Path
open ShrincsGolfCandidate.S2769 (VT agree PairGood merkleNodeOf)
open HT (leaf index shallow pathLen skip)
open ShrincsGolfCandidate.S2795.Scheme (order)

def topValue (o : Nat → OpenLayer) := ((o 3).path.getLastD 0).toNat / 2^19

theorem honest_pair (h : Hash) (p : Pos) (l : Nat) (hl : l < 4)
    (xs : List Node) (q : VT × VT)
    (good : PairGood h (context p l xs) (treeShape l) (ht l) q) :
    let m := pathLen p l - 2
    let path := topPath p l q
    path.1.length = pathLen p l - 1 ∧ path.2 < R_nonce l ∧
    (∀ x ∈ path.1, x.toNat < merkleRadix) ∧
    ∀ sib : Nat → Node → Node, (∀ j < m+1, ∀ cur,
      agree (skip p l j) cur (path.1.getD j 0) = true →
      sib (shallow p l + 1 + j) cur = path.1.getD j 0) →
      let k := shallow p l + 1
      let i := index p l / 2
      let ctx := context p l xs
      let v := merkleNodeOf (h (ctx.ask k i path.2 (ctx.lv k i).1 (ctx.lv k i).2))
      let nd := evalWithAnswerFn h (climbM (call p l) sib m k i v)
      order (i / 2^m) nd (sib (k + m) nd) = nodes q := by
  obtain ⟨_,_,_,he,hk,hi,_,hb⟩ := lane_spec p hl
  rw [hk] at good
  have key := tree_fwd h _ good hb hi
  rw [openPair_eq p q hl] at key
  refine ⟨key.1.trans he.symm, key.2.1, key.2.2.1, ?_⟩
  intro sib ok
  have e := key.2.2.2 sib (fun j hj cur => by
    dsimp only
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, List.length_range]; exact hj), List.getElem_map, List.getElem_range]
    exact ok j hj cur)
  obtain ⟨nd, rfl, hnd⟩ := e
  exact hnd

theorem read_packed (p : Pos) (o : Nat → OpenLayer) (f : FitsLayers p o)
    (l : Nat) (hl : l < 4) (j : Nat) (hj : j < pathLen p l - 2 + 1) (cur : Node)
    (ha : agree (skip p l j) cur ((o l).path.getD j 0) = true) :
    readSibling p (packed p o) l (topValue o) (shallow p l+1+j) cur = (o l).path.getD j 0 := by
  obtain ⟨_,_,_,he,_,_,hb,_⟩ := lane_spec p hl
  rw [agree, beq_iff_eq] at ha
  rw [readSibling, Nat.add_sub_cancel_left]
  split
  · rename_i hh
    obtain ⟨rfl,rfl⟩ := hh
    rw [hb rfl] at ha
    have e : (o 3).path.getLastD 0 = (o 3).path.getD (pathLen p 3-2) 0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, (f 3 hl).length, he,
        Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    rw [topValue, e]
    exact HT.top_restore _ _ ha.symm
  · rename_i hn
    have hj' : j < HT.slotCount p l := by unfold HT.slotCount; split <;> omega
    exact packed_sibling f hl hj' cur ha.symm

theorem path_fwd (h : Hash) (p : Pos) (o : Nat → OpenLayer) (f : FitsLayers p o)
    (l : Nat) (hl : l < 4) (xs : List Node) (q : VT × VT)
    (good : PairGood h (context p l xs) (treeShape l) (ht l) q)
    (hp : (o l).path = (topPath p l q).1)
    (hn : (o l).salt = (topPath p l q).2)
    (hs : (o l).sibling = xs.getD (leaf p l ^^^ 1) 0)
    (ds : List Nat)
    (hx : evalWithAnswerFn h (HT.leafM ask p (packed p o) l ds) = xs.getD (leaf p l) 0) :
    evalWithAnswerFn h (HT.pathM ask p (packed p o) l (topValue o) ds (o l).sibling) = nodes q := by
  have step := (honest_pair h p l hl xs q good).2.2.2 (readSibling p (packed p o) l (topValue o))
    (by rw [← hp]; exact read_packed p o f l hl)
  rw [HT.pathM, evalWithAnswerFn_bind, hx, evalWithAnswerFn_bind, hs, leaf_order p l xs hl,
    (packed_header f hl).1, hn, climb_eval _ _ _ _ _ _ _ _ _ (Nat.zero_add _)]
  exact step

end Path

/-! A chain has a fixed endpoint for the group polynomial and leaf
address. Opening a lower layer splits this walk at the requested digit.
At the top the preceding multiple of eight is read from the cache. -/
namespace Wots
open ShrincsGolfCandidate.S2769 (startOf polyAt P_F)
open HT (leaf tree walkM)

variable (h : Hash) (p : Pos) (l : Nat) (co : List Nat)

def valAt (es : List Node) (c n : Nat) : Node :=
  evalWithAnswerFn h (walkM ask p l c es n 0 (startOf co (leaf p l) c))

def lowEnds : List Node :=
  (List.range (L l-3)).map fun c => valAt h p l co [] c (w l-1)

def value (c n : Nat) := valAt h p l co (lowEnds h p l co) c n

def finalNode : Node :=
  let ts := (List.range' (L l-3) 3).map fun c => value h p l co c (w l-1)
  reduce merkleRadix (h (asQuery (HT.leafBlock p l ts)))

def reveal (ds : List Nat) (c : Nat) : Node :=
  value h p l co c (w l-1-ds.getD c 0)

def openings (ds : List Nat) : List Node :=
  (List.range (L l)).map (reveal h p l co ds)

private theorem split_walk (c : Nat) (es : List Node) (a b st : Nat) (x : Node) :
    evalWithAnswerFn h (walkM ask p l c es b (st+a)
      (evalWithAnswerFn h (walkM ask p l c es a st x))) =
    evalWithAnswerFn h (walkM ask p l c es (a+b) st x) := by
  induction a generalizing st x with
  | zero => simp only [walkM, evalWithAnswerFn_pure, Nat.zero_add, Nat.add_zero]
  | succ a ih =>
    rw [Nat.succ_add, walkM, evalWithAnswerFn_bind, walkM, evalWithAnswerFn_bind,
       show st + (a+1) = st+1+a by omega]
    exact ih _ _

theorem advance (es : List Node) (c a b : Nat) :
    evalWithAnswerFn h (walkM ask p l c es b a (valAt h p l co es c a)) =
    valAt h p l co es c (a+b) := by
  simpa only [valAt, Nat.zero_add] using
    split_walk h p l c es a b 0 (startOf co (leaf p l) c)

theorem walk_low {c : Nat} (hc : c < L l - 3) (es : List Node) (n st : Nat) (x : Node) :
    walkM ask p l c es n st x = walkM ask p l c [] n st x := by
  induction n generalizing st x with
  | zero => rfl
  | succ n ih =>
    have e : HT.step p l c st es x = HT.step p l c st [] x := by
      simp only [HT.step, if_pos hc]
    rw [walkM, walkM, e]
    congr 1
    funext y
    exact ih _ _

theorem valAt_low {c : Nat} (hc : c < L l-3) (es : List Node) (n : Nat) :
    valAt h p l co es c n = valAt h p l co [] c n := by
  rw [valAt, walk_low p l hc]
  rfl

theorem value_in (c n : Nat) : (value h p l co c n).toNat < chainRadix := by
  have hp (x : Nat) (cs : List Nat) : polyAt x cs < P_F := by
    cases cs with
    | nil => rw [polyAt]; decide
    | cons => rw [polyAt]; exact Nat.mod_lt _ (by decide)
  have hs : (startOf co (leaf p l) c).toNat < chainRadix := by
    rw [startOf, BitVec.toNat_ofNat]
    exact ((Nat.mod_le _ _).trans_lt (hp _ _)).trans (by decide)
  have hw (es : List Node) (st : Nat) (x : Node) (hx : x.toNat < chainRadix) :
      (evalWithAnswerFn h (walkM ask p l c es n st x)).toNat < chainRadix := by
    induction n generalizing st x with
    | zero => exact hx
    | succ n ih =>
      rw [walkM, evalWithAnswerFn_bind]
      exact ih _ _ (reduce_lt (by decide) _)
  exact hw _ _ _ hs

def cached (v : Nat → Node) : List Node := [v 0,v 8,v 16,v 24,v 32,v 40,v 42]

theorem sparse_eval (es : List Node) (c : Nat) :
    let v := valAt h p 3 co es c
    evalWithAnswerFn h (sparseM (walkM ask p 3 c es) (startOf co (leaf p 3) c)) =
      ⟨v 42,v 0,cached v⟩ := by
  simp only [sparseM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change (⟨_,_,[_,valAt h p 3 co es c 8,_,_,_,_,_]⟩ : Chain) = _
  have a := advance h p 3 co es c
  have a1 := a 8 8
  have a2 := a 16 8
  have a3 := a 24 8
  have a4 := a 32 8
  have a5 := a 40 2
  simp only [valAt] at a1 a2 a3 a4 a5
  rw [a1, a2, a3, a4, a5]
  rfl

theorem cached_read (v : Nat → Node) (i : Nat) (hi : i ≤ 42) :
    (cached v).getD (i/8) 0 = v (8*(i/8)) := by
  have hm : i/8 = 0 ∨ i/8 = 1 ∨ i/8 = 2 ∨ i/8 = 3 ∨ i/8 = 4 ∨ i/8 = 5 := by omega
  rcases hm with e|e|e|e|e|e <;> rw [e] <;> rfl

end Wots


namespace Wots
open ShrincsGolfCandidate.S2769 (startOf)
open ShrincsGolfCandidate.S2795.Scheme (eval_seqM evalWithAnswerFn_hQuery)
open HT (leaf tree walkM)

variable (h : Hash) (p : Pos) (l : Nat) (co ds : List Nat)

def stored (c : Nat) : Chain :=
  let v := value h p l co c
  ⟨v (w l-1), if l = 3 then v 0 else reveal h p l co ds c,
    if l = 3 then cached v else []⟩

theorem chain_eval (hd : DigitsLt l ds) (es : List Node) (c : Nat)
    (he : c < L l - 3 ∨ es = lowEnds h p l co) :
    evalWithAnswerFn h (chainM p l co ds es c) = stored h p l co ds c := by
  have hv : valAt h p l co es c = value h p l co c := by
    rcases he with he|rfl
    · funext n
      rw [value, valAt_low h p l co he es, valAt_low h p l co he (lowEnds h p l co)]
    · rfl
  by_cases hl : l = 3
  · subst l
    simp only [chainM, if_true, sparse_eval, hv, stored]
    rfl
  · simp only [chainM, if_neg hl, evalWithAnswerFn_bind, evalWithAnswerFn_pure, stored, reveal]
    have a := advance h p l co es c (w l-1-ds.getD c 0) (ds.getD c 0)
    rw [Nat.sub_add_cancel (show ds.getD c 0 ≤ w l-1 by have := hd c; omega)] at a
    rw [← hv]
    exact congrArg (fun y => Chain.mk y (valAt h p l co es c (w l-1-ds.getD c 0)) []) a

private theorem low_eval (hd : DigitsLt l ds) :
    evalWithAnswerFn h (seqM (chainM p l co ds []) (L l-3) 0) =
    (List.range (L l-3)).map (stored h p l co ds) := by
  rw [eval_seqM, ← List.range_eq_range']
  exact List.map_congr_left (fun i hi => chain_eval h p l co ds hd _ i (.inl (List.mem_range.mp hi)))

theorem low_last :
    ((List.range (L l-3)).map (stored h p l co ds)).map Chain.last = lowEnds h p l co := by
  rw [List.map_map, lowEnds]
  apply List.map_congr_left
  intro c hc
  exact valAt_low h p l co (List.mem_range.mp hc) _ _

theorem whole (l : Nat) : L l - 3 + 3 = L l := by
  apply Nat.sub_add_cancel
  unfold L
  split <;> decide

theorem chain_range (l : Nat) :
    List.range (L l-3) ++ List.range' (L l-3) 3 = List.range (L l) := by
  have h := List.range'_append_1 (s := 0) (m := L l-3) (n := 3)
  rw [Nat.zero_add, whole] at h
  simpa only [List.range_eq_range'] using h

def built : Leaf := ⟨finalNode h p l co,(List.range (L l)).map (stored h p l co ds)⟩

theorem leaf_eval (hd : DigitsLt l ds) :
    evalWithAnswerFn h (buildLeafM p l co ds) = built h p l co ds := by
  have ht : evalWithAnswerFn h (seqM (chainM p l co ds (lowEnds h p l co)) 3 (L l-3)) =
      (List.range' (L l-3) 3).map (stored h p l co ds) := by
    rw [eval_seqM]
    exact List.map_congr_left (fun i _ => chain_eval h p l co ds hd _ i (.inr rfl))
  rw [buildLeafM, evalWithAnswerFn_bind, low_eval h p l co ds hd, low_last,
    evalWithAnswerFn_bind, ht, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    ← List.map_append, chain_range, List.map_map]
  rfl

theorem lower_cuts (hl : l < 3) :
    (built h p l co ds).chains.map Chain.cut = openings h p l co ds := by
  simp only [built, List.map_map, Function.comp_def, stored, if_neg (Nat.ne_of_lt hl), openings]

theorem map_at {α : Type} (f : Nat → α) (z : α) {i n : Nat} (hi : i < n) :
    ((List.range n).map f).getD i z = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]

theorem cache_ends :
    (((built h p 3 co []).chains.take (L 3 - 3)).map Chain.last) = lowEnds h p 3 co := by
  unfold built
  dsimp only
  rw [← chain_range 3, List.map_append, List.take_left' (by simp), low_last]

theorem cache_open (c : Nat) (hc : c < L 3) :
    let st := w 3 - 1 - ds.getD c 0
    let cs := (built h p 3 co []).chains
    let es := (cs.take (L 3 - 3)).map Chain.last
    let x := (cs.getD c default).checkpoints.getD (st/8) 0
    evalWithAnswerFn h (walkM ask p 3 c es (st%8) (8*(st/8)) x) = reveal h p 3 co ds c := by
  dsimp only
  rw [cache_ends]
  have cc : ((built h p 3 co []).chains.getD c default).checkpoints = cached (value h p 3 co c) := by
    simp only [built, map_at _ _ hc, stored, if_true]
  rw [cc, cached_read _ _ (by change 42 - _ ≤ 42; omega), value, advance, Nat.div_add_mod]
  rfl

end Wots


namespace Wots
open HT (leaf tree walkM)

variable (h : Hash) (p : Pos) (l : Nat) (co ds : List Nat)

theorem openings_length : (openings h p l co ds).length = L l := by
  rw [openings, List.length_map, List.length_range]

theorem openings_in : ∀ x ∈ openings h p l co ds, x.toNat < chainRadix := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact value_in h p l co _ _

theorem resume (hd : DigitsLt l ds) (s : HTFields) (c : Nat) (es : List Node)
    (he : c < L l-3 ∨ es = lowEnds h p l co)
    (hc : HT.cut s l c = reveal h p l co ds c) :
    let d := ds.getD c 0
    evalWithAnswerFn h (walkM ask p l c es d (w l-1-d) (HT.cut s l c)) =
      value h p l co c (w l-1) := by
  have hw (n st : Nat) (x : Node) :
      walkM ask p l c es n st x = walkM ask p l c (lowEnds h p l co) n st x := by
    rcases he with he|rfl
    · rw [walk_low p l he es, walk_low p l he (lowEnds h p l co)]
    · rfl
  dsimp only
  rw [hc, reveal, value, hw, advance,
    Nat.sub_add_cancel (show ds.getD c 0 ≤ w l-1 by have := hd c; omega)]
  rfl

theorem read_ends (hd : DigitsLt l ds) (s : HTFields)
    (hc : ∀ c < L l, HT.cut s l c = reveal h p l co ds c)
    (es : List Node) (ys : List Nat) (i : Nat) (hn : i + ys.length ≤ L l)
    (hy : ∀ j < ys.length, ys.getD j 0 = ds.getD (i+j) 0)
    (he : i + ys.length ≤ L l-3 ∨ es = lowEnds h p l co) :
    evalWithAnswerFn h (HT.endsM ask p s l es ys i) =
      (List.range' i ys.length).map fun c => value h p l co c (w l-1) := by
  induction ys generalizing i with
  | nil => simp only [HT.endsM, evalWithAnswerFn_pure, List.length_nil, List.range'_zero, List.map_nil]
  | cons d ys ih =>
    rw [List.length_cons] at hn he
    have hd0 : d = ds.getD i 0 := hy 0 (by simp)
    have ht (j : Nat) (hj : j < ys.length) : ys.getD j 0 = ds.getD (i+1+j) 0 := by
      rw [show i+1+j = i+(j+1) by omega]
      exact hy (j+1) (by simp [hj])
    have step := resume h p l co ds hd s i es (he.imp_left (by omega)) (hc i (by omega))
    dsimp only at step
    rw [HT.endsM, evalWithAnswerFn_bind, hd0, step, evalWithAnswerFn_bind, ih _ (by omega) ht
       (he.imp_left (by omega)), evalWithAnswerFn_pure, List.length_cons,
       List.range'_succ, List.map_cons]

theorem verify_leaf (hd : HT.validDigits l ds = true) (s : HTFields)
    (hc : ∀ c < L l, HT.cut s l c = (openings h p l co ds).getD c 0) :
    evalWithAnswerFn h (HT.leafM ask p s l ds) = finalNode h p l co := by
  have hlen : ds.length = L l := by
    simp only [HT.validDigits, Bool.and_eq_true, beq_iff_eq] at hd
    exact hd.1.1.1.1
  have hcut (c : Nat) (hi : c < L l) : HT.cut s l c = reveal h p l co ds c :=
    (hc c hi).trans (map_at _ _ hi)
  have ha : (ds.take (L l - 3)).length = L l - 3 := by
    rw [List.length_take, hlen, Nat.min_eq_left (Nat.sub_le _ _)]
  have hb : (ds.drop (L l - 3)).length = 3 := by
    rw [List.length_drop, hlen]; have := whole l; omega
  have ev := read_ends h p l co ds (valid_digits_lt hd) s hcut
  have left : evalWithAnswerFn h (HT.endsM ask p s l [] (ds.take (L l-3)) 0) =
      lowEnds h p l co := by
    rw [ev _ _ _ (by omega) ?_ (.inl (by omega)), ha, ← List.range_eq_range', lowEnds]
    · exact List.map_congr_left fun c hi => valAt_low h p l co (List.mem_range.mp hi) _ _
    · intro j hj
      rw [Nat.zero_add, List.getD_eq_getElem _ _ hj, List.getElem_take,
        List.getD_eq_getElem _ _ (by omega)]
  rw [HT.leafM, evalWithAnswerFn_bind, left, evalWithAnswerFn_bind,
    ev _ _ _ (by have := whole l; omega) ?_ (.inr rfl), hb,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · rfl
  · intro j _
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]

end Wots


namespace Wots
open ShrincsGolfCandidate.S2769 (nGrps grpLeaves)
open ShrincsGolfCandidate.S2795.Scheme (eval_seqM)
open HT (leaf tree walkM)

variable (h : Hash) (seed : Seed) (p : Pos) (l : Nat)

private theorem group_indices : ∀ i : Fin 4, ((List.range (nGrps i)).map fun g =>
    (List.range (grpLeaves i g)).map fun j => 12*g+j).flatten = List.range (N i) := by
  decide +kernel

def coeff (i : Nat) := evalWithAnswerFn h (coeffsM seed p l (i/12))

def entry (ds : List Nat) (i : Nat) :=
  built h (atLeaf p l i) l (coeff h seed p l i) (if i = leaf p l then ds else [])

def node (i : Nat) := finalNode h (atLeaf p l i) l (coeff h seed p l i)

def treeNodes := (List.range (N l)).map (node h seed p l)

theorem build_grouped (hl : l < 4) (ds : List Nat) (hd : DigitsLt l ds) :
    evalWithAnswerFn h (leavesM seed p l ds) =
      (List.range (N l)).map (entry h seed p l ds) := by
  have hi : ((List.range (nGrps l)).map fun g =>
      (List.range (grpLeaves l g)).map fun j => 12*g+j).flatten = List.range (N l) :=
    group_indices ⟨l,hl⟩
  rw [leavesM, evalWithAnswerFn_bind, eval_seqM, ← List.range_eq_range', evalWithAnswerFn_pure,
    ← hi, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  dsimp only [Function.comp_apply]
  rw [evalWithAnswerFn_bind, eval_seqM, ← List.range_eq_range', List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hg : (12*g+j)/12 = g := by
    have := List.mem_range.mp hj
    unfold grpLeaves at this
    omega
  dsimp only [Function.comp_apply, entry, coeff]
  rw [hg]
  apply leaf_eval
  split
  · exact hd
  · exact empty_digits _

theorem grouped_nodes (hl : l < 4) (ds : List Nat) (hd : DigitsLt l ds) :
    (evalWithAnswerFn h (leavesM seed p l ds)).map Leaf.node = treeNodes h seed p l := by
  rw [build_grouped h seed p l hl ds hd, List.map_map]
  rfl

theorem eval_node (hl : l < 4) (ds : List Nat) (hd : DigitsLt l ds) {i : Nat} (hi : i < N l) :
    ((evalWithAnswerFn h (leavesM seed p l ds)).getD i default).node = node h seed p l i := by
  rw [build_grouped h seed p l hl ds hd, map_at _ _ hi]
  rfl

theorem node_in (i : Nat) : (node h seed p l i).toNat < merkleRadix := reduce_lt (by decide) _

theorem same_leaf (q : Pos) (ht : tree p l = tree q l) (hf : leaf p l = leaf q l)
    (co ds : List Nat) : buildLeafM p l co ds = buildLeafM q l co ds := by
  have hw (c : Nat) (es : List Node) :
      walkM ask p l c es = walkM ask q l c es := by
    funext n st x
    induction n generalizing st x with
    | zero => rfl
    | succ n ih =>
      have he : HT.step p l c st es x = HT.step q l c st es x := by
        simp only [HT.step, ht, hf]
      rw [walkM, walkM, he]
      congr 1
      funext a
      exact ih _ _
  have he (es : List Node) : chainM p l co ds es = chainM q l co ds es := by
    funext c
    simp only [chainM, hf, hw]
  simp only [buildLeafM, he, HT.leafBlock, ht, hf]

theorem self_entry (hl : l < 4) (ds : List Nat) (hd : DigitsLt l ds) :
    (evalWithAnswerFn h (leavesM seed p l ds)).getD (leaf p l) default =
      built h p l (coeff h seed p l (leaf p l)) ds := by
  have hi := Path.leaf_lt p l
  obtain ⟨ha,hb⟩ := atLeaf_spec p l (leaf p l) hl hi
  rw [build_grouped h seed p l hl ds hd, map_at _ _ hi, entry, if_pos rfl,
    ← leaf_eval h _ l _ ds hd, same_leaf _ l p hb ha, leaf_eval h p l _ ds hd]

theorem self_node (hl : l < 4) :
    (treeNodes h seed p l).getD (leaf p l) 0 = finalNode h p l (coeff h seed p l (leaf p l)) := by
  rw [treeNodes, map_at _ _ (Path.leaf_lt p l),
    ← eval_node h seed p l hl [] (empty_digits _) (Path.leaf_lt p l),
    self_entry h seed p l hl [] (empty_digits _)]
  rfl

theorem self_cuts (hl : l < 3) (ds : List Nat) (hd : DigitsLt l ds) :
    ((evalWithAnswerFn h (leavesM seed p l ds)).getD (leaf p l) default).chains.map Chain.cut =
      openings h p l (coeff h seed p l (leaf p l)) ds := by
  rw [self_entry h seed p l (by omega) ds hd, lower_cuts h p l _ ds hl]

theorem sibling_eval (t : Top) (hl : l < 3) :
    evalWithAnswerFn h (siblingM seed t p l) = node h seed p l (leaf p l ^^^ 1) := by
  rw [siblingM, if_neg (Nat.ne_of_lt hl), evalWithAnswerFn_bind, evalWithAnswerFn_bind,
    leaf_eval h _ _ _ [] (empty_digits _), evalWithAnswerFn_pure]
  rfl

end Wots


namespace Wots
open HT (leaf tree tree_top)
open ShrincsGolfCandidate.S2795.Scheme (eval_seqM)

variable (h : Hash) (seed : Seed) (p : Pos)

theorem same_top (q : Pos) : leavesM seed p 3 [] = leavesM seed q 3 [] := by
  have hp (i : Nat) : atLeaf p 3 i = atLeaf q 3 i := by
    simp only [atLeaf, tree_top]
  have hc (g : Nat) : coeffsM seed p 3 g = coeffsM seed q 3 g := by
    simp only [coeffsM, tree_top]
  simp only [leavesM, hp, hc, ite_self]

theorem same_top_nodes (q : Pos) : treeNodes h seed p 3 = treeNodes h seed q 3 := by
  rw [← grouped_nodes h seed p 3 (by decide) [] (empty_digits _),
    ← grouped_nodes h seed q 3 (by decide) [] (empty_digits _), same_top seed p q]

theorem same_top_context (q : Pos) :
    context p 3 (treeNodes h seed p 3) = context q 3 (treeNodes h seed q 3) := by
  rw [same_top_nodes h seed p q]
  simp only [context, tree_top]

theorem top_cuts (t : Top) (ht : t.leaves = evalWithAnswerFn h (leavesM seed p 3 []))
    (ds : List Nat) :
    (evalWithAnswerFn h (openTopM t p ds)).cuts =
      openings h p 3 (coeff h seed p 3 (leaf p 3)) ds := by
  rw [openTopM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  rw [eval_seqM, ← List.range_eq_range', ht, self_entry h seed p 3 (by decide) [] (empty_digits _)]
  exact List.map_congr_left fun c hc => cache_open h p _ ds c (List.mem_range.mp hc)

theorem top_sibling (t : Top) (ht : t.leaves = evalWithAnswerFn h (leavesM seed p 3 [])) :
    evalWithAnswerFn h (siblingM seed t p 3) = node h seed p 3 (leaf p 3 ^^^ 1) := by
  rw [siblingM, if_pos rfl, evalWithAnswerFn_pure, ht]
  exact eval_node h seed p 3 (by decide) [] (empty_digits _)
    (Path.lane_spec p (l := 3) (by decide)).2.2.1

end Wots


section LayerVerification
open HT (leaf)
open Wots (treeNodes coeff node openings)
open ShrincsGolfCandidate.S2769 (PairGood VT)

/-- What a successful search contributes, before packing the four layers. -/
structure LayerWitness (h : Hash) (seed : Seed) (p : Pos) (l ctr : Nat)
    (msg : Node × Node) (ds : List Nat) (o : OpenLayer) (q : VT × VT) : Prop where
  valid : HT.validDigits l ds = true
  word : HT.decodeWord l (h (asQuery (HT.wordBlock p l ctr msg))) =
    some (ds,(node h seed p l (leaf p l ^^^ 1)).toNat % CT l)
  pair : PairGood h (context p l (treeNodes h seed p l)) (treeShape l) (ht l) q
  salt : o.salt = (topPath p l q).2
  path : o.path = (topPath p l q).1
  sibling : o.sibling = node h seed p l (leaf p l ^^^ 1)
  cuts : o.cuts = openings h p l (coeff h seed p l (leaf p l)) ds

variable {h : Hash} {seed : Seed} {p : Pos} {l ctr : Nat} {msg : Node × Node}
  {ds : List Nat} {o : Nat → OpenLayer} {q : VT × VT}

theorem LayerWitness.fits {a : OpenLayer}
    (w : LayerWitness h seed p l ctr msg ds a q) (hl : l < 4) :
    FitsLayer p l a := by
  obtain ⟨ha,hb,hc,_⟩ := Path.honest_pair h p l hl _ q w.pair
  refine ⟨w.salt ▸ hb,?_,?_,?_,?_,?_⟩
  · rw [w.sibling]; exact Wots.node_in h seed p l _
  · rw [w.path]; exact ha
  · rw [w.path]; exact hc
  · rw [w.cuts]; exact Wots.openings_length _ _ _ _ _
  · rw [w.cuts]; exact Wots.openings_in _ _ _ _ _

theorem LayerWitness.check (w : LayerWitness h seed p l ctr msg ds (o l) q)
    (hl : l < 4) (f : FitsLayers p o) :
    evalWithAnswerFn h (HT.layerM ask p (packed p o) ctr (Path.topValue o) l msg) =
      some (nodes q) := by
  have hc (c : Nat) (hi : c < L l) :=
    (packed_cut f hl hi).trans (congrArg (fun xs => List.getD xs c (0 : Node)) w.cuts)
  have hs : (o l).sibling = (treeNodes h seed p l).getD (leaf p l ^^^ 1) 0 := by
    rw [w.sibling, treeNodes, Wots.map_at _ _ (Path.lane_spec p hl).2.2.1]
  have he := (Wots.verify_leaf h p l _ ds w.valid (packed p o) hc).trans
    (Wots.self_node h seed p l hl).symm
  have hp := Path.path_fwd h p o f l hl _ _ w.pair w.path w.salt hs ds he
  have hw := w.word
  rw [← w.sibling] at hw
  simp only [HT.layerM, evalWithAnswerFn_bind, ask, evalWithAnswerFn_hQuery, hw,
    (packed_header f hl).2, hp, evalWithAnswerFn_pure]

end LayerVerification

/-! Correctness of the lazy and batch search, independent of the
probability model. The state records only entries evaluated under the
current hash, and the queue contains matched pairs of those entries. -/
namespace SearchProof
open ShrincsGolfCandidate.S2769 (Tr Ctx Half St VT PairGood agree merkleNodeOf fillM nextM
  batchM addM pairs lone forL searchM restU lastM tryM searchU fullU Judge)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)

variable (h : Hash) (c : Ctx)

def tipVal (k i n : Nat) := merkleNodeOf (h (c.ask k i n (c.lv k i).1 (c.lv k i).2))
def hashed (k i : Nat) (p : Node × Node) := merkleNodeOf (h (c.ask k i 0 p.1 p.2))

def ValidLog (k i : Nat) (m : List ((Node × Node) × Node)) : Prop :=
  ∀ x ∈ m, x.2 = hashed h c k i x.1

def Queue (b : Nat) (P Q : VT → Prop) (xs ys : List VT) (q : List (VT × VT)) : Prop :=
  (∀ x ∈ xs, P x) ∧ (∀ y ∈ ys, Q y) ∧
  ∀ z ∈ q, agree b z.1.val z.2.val = true ∧ P z.1 ∧ Q z.2

def Inv : Tr → Nat → Nat → St → Prop
  | .tip r, k, i, .tip log => log.length ≤ r ∧ log = (List.range log.length).map (tipVal h c k i)
  | .join b _ tl tr, k, i, .join log l r xs ys q =>
      ValidLog h c k i log ∧ Inv tl (k-1) (2*i) l ∧ Inv tr (k-1) (2*i+1) r ∧
        Queue b (VT.Good h c tl (k-1) (2*i)) (VT.Good h c tr (k-1) (2*i+1)) xs ys q
  | _, _, _, _ => False

theorem init (t : Tr) (k i : Nat) : Inv h c t k i (St.init t) := by
  induction t generalizing k i with
  | tip => simp [St.init, Inv]
  | join b n tl tr il ir =>
    rw [St.init, Inv]
    exact ⟨by simp [ValidLog], il _ _, ir _ _, by simp [Queue]⟩

def Stable (F : St → OracleComp HashSpec (Option VT × St)) (I : St → Prop)
    (P : VT → Prop) : Prop :=
  ∀ s, I s → I (evalWithAnswerFn h (F s)).2 ∧
    ∀ x, (evalWithAnswerFn h (F s)).1 = some x → P x

def HalfInv (b : Nat) (I J : St → Prop) (P Q : VT → Prop) (a : Half) : Prop :=
  I a.l ∧ J a.r ∧ Queue b P Q a.xs a.ys a.q

theorem fill {F G : St → OracleComp HashSpec (Option VT × St)} {I J : St → Prop}
    {P Q : VT → Prop} (hf : Stable h F I P) (hg : Stable h G J Q)
    (b fuel : Nat) (a : Half) (ha : HalfInv b I J P Q a) :
    HalfInv b I J P Q (evalWithAnswerFn h (fillM b F G fuel a)).2 := by
  induction fuel generalizing a with
  | zero => exact ha
  | succ n ih =>
    rw [fillM]
    split
    · exact ha
    obtain ⟨il,ir,xs,ys,qp⟩ := ha
    split
    · rw [evalWithAnswerFn_bind]
      have hh := hf a.l il
      cases e : evalWithAnswerFn h (F a.l) with
      | mk z l =>
        rw [e] at hh
        cases z with
        | none => exact ⟨hh.1,ir,xs,ys,qp⟩
        | some x =>
          have px := hh.2 x rfl
          apply ih
          refine ⟨hh.1,ir,?_,ys,?_⟩
          · simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro xs px
          · intro z hz
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
            exact ⟨(List.mem_filter.mp hy).2,px,ys _ (List.mem_filter.mp hy).1⟩
    · rw [evalWithAnswerFn_bind]
      have hh := hg a.r ir
      cases e : evalWithAnswerFn h (G a.r) with
      | mk z r =>
        rw [e] at hh
        cases z with
        | none => exact ⟨il,hh.1,xs,ys,qp⟩
        | some y =>
          have py := hh.2 y rfl
          apply ih
          refine ⟨il,hh.1,xs,?_,?_⟩
          · simpa only [List.forall_mem_append, List.forall_mem_singleton] using And.intro ys py
          · intro z hz
            obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
            exact ⟨(List.mem_filter.mp hx).2,xs _ (List.mem_filter.mp hx).1,py⟩

theorem extend {k i : Nat} {m : List ((Node × Node) × Node)}
    (hm : ValidLog h c k i m) (p : Node × Node) :
    ValidLog h c k i (m ++ [(p,hashed h c k i p)]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact hm x hx
  · rw [List.mem_singleton.mp hx]


theorem next (t : Tr) (k i : Nat) :
    Stable h (nextM c t k i) (Inv h c t k i) (VT.Good h c t k i) := by
  induction t generalizing k i with
  | tip r =>
    intro s hs
    cases s with
    | join => exact hs.elim
    | tip seen =>
      rw [Inv] at hs
      rw [nextM]
      split
      · rename_i hv
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
        constructor
        · simp only [Inv, List.length_append, List.length_singleton, List.range_succ, List.map_append,
            List.map_singleton]
          exact ⟨hv,congrArg (· ++ [tipVal h c k i seen.length]) hs.2⟩
        · intro x hx
          dsimp only at hx
          split at hx
          · contradiction
          cases hx
          exact ⟨hv,rfl⟩
      · exact ⟨hs,fun _ he => nomatch he⟩
  | join b n tl tr il ir =>
    intro s hs
    cases s with
    | tip => exact hs.elim
    | join seen l r xs ys q =>
      rw [nextM]
      split
      · rw [evalWithAnswerFn_bind]
        obtain ⟨hv,hf⟩ := hs
        have ha := fill h (il (k-1) (2*i)) (ir (k-1) (2*i+1)) b (tl.cap+tr.cap)
          ⟨l,r,xs,ys,q⟩ hf
        generalize evalWithAnswerFn h (fillM ..) = out at ha ⊢
        rcases out with ⟨ok,a⟩
        cases ok with
        | false => exact ⟨⟨hv,ha⟩,fun _ he => nomatch he⟩
        | true =>
          obtain ⟨h1,h2,hx,hy,hq⟩ := ha
          dsimp only at hq ⊢
          cases e : a.q with
          | nil => exact ⟨⟨hv,h1,h2,hx,hy,by simp⟩,fun _ he => nomatch he⟩
          | cons p ps =>
            rw [e] at hq
            rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
            refine ⟨⟨extend h c hv _,h1,h2,hx,hy,
              fun z hz => hq z (List.mem_cons_of_mem _ hz)⟩, ?_⟩
            intro x ex
            dsimp only at ex
            split at ex
            · contradiction
            cases ex
            obtain ⟨ag,hp,hp'⟩ := hq p List.mem_cons_self
            exact ⟨ag,rfl,hp,hp'⟩
      · exact ⟨hs,fun _ he => nomatch he⟩


private theorem lookup_ok {k i : Nat} {m : List ((Node × Node) × Node)}
    (hm : ValidLog h c k i m) (p : Node × Node) (hp : (m.lookup p).isSome) :
    m.lookup p = some (hashed h c k i p) := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨l,r,he,_⟩ := List.lookup_eq_some_iff.mp ha
  have hx : (p,a) ∈ m := by rw [he]; simp
  have : a = hashed h c k i p := hm (p,a) hx
  rwa [← this]

private theorem add_ok (k i : Nat) (ps : List (Node × Node))
    (m : List ((Node × Node) × Node)) (hm : ValidLog h c k i m)
    (x : Node × Node) (hx : x ∈ ps ∨ (m.lookup x).isSome = true) :
    (evalWithAnswerFn h (addM c k i ps m)).lookup x = some (hashed h c k i x) := by
  induction ps generalizing m with
  | nil =>
    exact lookup_ok h c hm x (hx.resolve_left (List.not_mem_nil))
  | cons p ps ih =>
    rw [addM]
    simp only [List.mem_cons] at hx
    split
    · rename_i hp
      apply ih m hm
      rcases hx with (rfl|ha)|ha
      · exact .inr hp
      · exact .inl ha
      · exact .inr ha
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      apply ih _ (extend h c hm p)
      rcases hx with (rfl|ha)|ha
      · right
        rw [List.lookup_append]
        cases m.lookup x <;> simp
      · exact .inl ha
      · right
        obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ha
        rw [List.lookup_append,hb]
        rfl

private theorem for_eval {α β : Type} (f : α → OracleComp HashSpec β) (xs : List α) :
    evalWithAnswerFn h (forL f xs) = xs.map (fun x => evalWithAnswerFn h (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [forL, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih, List.map_cons]

private theorem pair_mem {xs ys : List VT} {b : Nat} {p : VT × VT} (hp : p ∈ pairs b xs ys) :
    agree b p.1.val p.2.val = true ∧ p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  exact ⟨(List.mem_filter.mp hy).2,hx,(List.mem_filter.mp hy).1⟩

theorem batch (t : Tr) (k i : Nat) (s : St) (hs : Inv h c t k i s) :
    ∀ v ∈ (evalWithAnswerFn h (batchM c t k i s)).2, v.Good h c t k i := by
  induction t generalizing k i s with
  | tip r =>
    cases s with
    | join => exact hs.elim
    | tip seen =>
      rw [Inv] at hs
      have e : seen ++ ((List.range r).drop seen.length).map (tipVal h c k i) =
          (List.range r).map (tipVal h c k i) := by
        have a := congrArg (List.map (tipVal h c k i)) (List.take_append_drop seen.length (List.range r))
        rw [List.map_append, List.take_range, Nat.min_eq_left hs.1, ← hs.2] at a
        exact a
      unfold tipVal at e
      intro v hv
      simp only [batchM, evalWithAnswerFn_bind, for_eval, evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure, e, lone] at hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
      exact ⟨List.mem_range.mp hj,Wots.map_at _ _ (List.mem_range.mp hj)⟩
  | join b n tl tr il ir =>
    cases s with
    | tip => exact hs.elim
    | join seen l r xs ys q =>
      obtain ⟨hv,hl,hr,_⟩ := hs
      have left := il (k-1) (2*i) l hl
      have right := ir (k-1) (2*i+1) r hr
      intro v hmem
      simp only [batchM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, lone] at hmem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hmem).1
      obtain ⟨ag,pl,pr⟩ := pair_mem (List.mem_of_mem_take hp)
      refine ⟨ag,?_,left _ pl,right _ pr⟩
      rw [add_ok h c k i _ seen hv (p.1.val,p.2.val) ?_]
      · rfl
      · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))


def AtRoot (b : Nat) (tl tr : Tr) (k : Nat) :=
  HalfInv b (Inv h c tl (k-1) 0) (Inv h c tr (k-1) 1)
    (VT.Good h c tl (k-1) 0) (VT.Good h c tr (k-1) 1)

theorem root_init (b : Nat) (tl tr : Tr) (k : Nat) :
    AtRoot h c b tl tr k ⟨St.init tl,St.init tr,[],[],[]⟩ :=
  ⟨init h c _ _ _,init h c _ _ _,by simp [Queue]⟩

private theorem batch_pair {b n k : Nat} {tl tr : Tr} {a : Half}
    (ha : AtRoot h c b tl tr k a) {q : VT × VT}
    (hq : q ∈ pairs b (evalWithAnswerFn h (batchM c tl (k-1) 0 a.l)).2
      (evalWithAnswerFn h (batchM c tr (k-1) 1 a.r)).2) :
    PairGood h c (.join b n tl tr) k q := by
  obtain ⟨ag,hl,hr⟩ := pair_mem hq
  exact ⟨ag,batch h c _ _ _ _ ha.1 _ hl,batch h c _ _ _ _ ha.2.1 _ hr⟩

theorem search_good (t : Tr) (k : Nat) (q : VT × VT)
    (e : evalWithAnswerFn h (searchM c t k) = some q) : PairGood h c t k q := by
  cases t with
  | tip => rw [searchM, evalWithAnswerFn_pure] at e; cases e
  | join b n tl tr =>
    have hf := fill h (next h c tl (k-1) 0) (next h c tr (k-1) 1) b (tl.cap+tr.cap)
      _ (root_init h c b tl tr k)
    rw [searchM,evalWithAnswerFn_bind] at e
    generalize evalWithAnswerFn h (fillM ..) = out at hf e
    obtain ⟨_,a⟩ := out
    dsimp only at e hf
    cases he : a.q with
    | nil =>
      rw [he] at e
      dsimp only at e
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at e
      exact batch_pair h c hf (List.mem_of_mem_head? e)
    | cons p ps =>
      rw [he] at e
      dsimp only at e
      cases Option.some.inj (show some p = some q from e)
      exact hf.2.2.2.2 q (by rw [he]; simp)

section Offered
variable (A : Judge)

private theorem last_ok (k : Nat) (ps : List (VT × VT)) (j : Nat) (q : VT × VT)
    (e : evalWithAnswerFn h (lastM c A k j ps) = some q) :
    q ∈ ps ∧ A (h (c.ask k 0 0 q.1.val q.2.val)) = true := by
  induction ps generalizing j with
  | nil => cases e
  | cons p ps ih =>
    rw [lastM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at e
    split at e
    · rw [evalWithAnswerFn_pure,Option.some.injEq] at e
      subst p
      exact ⟨List.mem_cons_self,by assumption⟩
    · split at e
      · cases e
      · obtain ⟨hm,ha⟩ := ih _ e
        exact ⟨List.mem_cons_of_mem _ hm,ha⟩

private theorem try_ok {b n k : Nat} {tl tr : Tr} (fuel j : Nat) (a : Half)
    (ha : AtRoot h c b tl tr k a) (q : VT × VT)
    (e : evalWithAnswerFn h (tryM c A (restU c A b n tl tr k) b tl tr k fuel j a) = some q) :
    PairGood h c (.join b n tl tr) k q ∧ A (h (c.ask k 0 0 q.1.val q.2.val)) = true := by
  induction fuel generalizing j a with
  | zero => cases e
  | succ fuel ih =>
    rw [ShrincsGolfCandidate.S2769.tryM,evalWithAnswerFn_bind] at e
    have hf := fill h (next h c tl (k-1) (2*0)) (next h c tr (k-1) (2*0+1))
      b (tl.cap+tr.cap) _ ha
    generalize evalWithAnswerFn h (fillM ..) = out at hf e
    rcases out with ⟨_,a'⟩
    dsimp only at e hf
    cases he : a'.q with
    | nil =>
      rw [he] at e
      dsimp only at e
      rw [restU] at e
      split at e
      · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind] at e
        obtain ⟨hm,hj⟩ := last_ok h c A _ _ _ _ e
        exact ⟨batch_pair h c hf (List.mem_filter.mp (List.mem_of_mem_take hm)).1,hj⟩
      · cases e
    | cons p ps =>
      rw [he] at e
      dsimp only at e
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
      split at e
      · rw [evalWithAnswerFn_pure,Option.some.injEq] at e
        subst q
        exact ⟨hf.2.2.2.2 p (by rw [he]; simp),by assumption⟩
      · split at e
        · cases e
        · refine ih _ _ ?_ e
          exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,fun x hx =>
            hf.2.2.2.2 x (by rw [he]; exact List.mem_cons_of_mem _ hx)⟩

theorem full_good (t : Tr) (k : Nat) (q : VT × VT)
    (e : evalWithAnswerFn h (fullU c A t k) = some q) :
    PairGood h c t k q ∧ A (h (c.ask k 0 0 q.1.val q.2.val)) = true := by
  cases t with
  | tip => cases e
  | join b n tl tr =>
    rw [fullU,searchU] at e
    exact try_ok h c A _ _ _ (root_init h c b tl tr k) q e

end Offered

/-- The nodes below the root do not use the root call. -/
theorem good_congr {c c' : Ctx} (hl : c.lv = c'.lv) {K : Nat} (ha : ∀ k < K, c.ask k = c'.ask k) : ∀ (t : Tr) (k i : Nat) (v : VT), k < K → v.Good h c t k i → v.Good h c' t k i
  | .tip _, k, i, .low _ _, hk, g => ⟨g.1, by rw [← ha k hk, ← hl]; exact g.2⟩
  | .join _ _ tl tr, k, i, .up _ x y, hk, g => ⟨g.1, by rw [← ha k hk]; exact g.2.1, good_congr hl ha tl _ _ x (by omega) g.2.2.1, good_congr hl ha tr _ _ y (by omega) g.2.2.2⟩
  | .tip _, _, _, .up .., _, g => g.elim
  | .join .., _, _, .low .., _, g => g.elim
theorem pair_congr {c c' : Ctx} (hl : c.lv = c'.lv) {k : Nat} (hk : 0 < k) (ha : ∀ j < k, c.ask j = c'.ask j) {t : Tr} {p : VT × VT} (g : PairGood h c t k p) : PairGood h c' t k p := by
  cases t with
  | tip r => exact g.elim
  | join b n tl tr => exact ⟨g.1, good_congr h hl ha tl _ _ _ (by omega) g.2.1, good_congr h hl ha tr _ _ _ (by omega) g.2.2⟩


theorem up_good (p : Pos) (l target : Nat) (q : VT × VT)
    (e : evalWithAnswerFn h
      (fullU (up c p l) (judge (l+1) target) (treeShape l) (ht l)) = some q) :
    PairGood h c (treeShape l) (ht l) q ∧
      ∃ ds, hit (l+1) target (h (asQuery (HT.wordBlock p (l+1) 0 (nodes q)))) = some ds ∧
        HT.validDigits (l+1) ds = true := by
  obtain ⟨hp,ha⟩ := full_good h _ _ _ _ _ e
  have hk : 0 < ht l := by unfold ht; split <;> decide
  refine ⟨pair_congr h (c := up c p l) (c' := c) rfl hk ?_ hp,?_⟩
  · intro j hj
    funext i n a b
    rw [up]
    exact if_neg (Nat.ne_of_lt hj)
  · change (hit (l+1) target (h ((up c p l).ask (ht l) 0 0 q.1.val q.2.val))).any
      (HT.validDigits (l+1)) = true at ha
    have he : (up c p l).ask (ht l) 0 0 q.1.val q.2.val =
        asQuery (HT.wordBlock p (l+1) 0 (nodes q)) := if_pos rfl
    rw [he] at ha
    cases hx : hit (l+1) target (h (asQuery (HT.wordBlock p (l+1) 0 (nodes q)))) with
    | none => rw [hx] at ha; cases ha
    | some ds =>
      rw [hx] at ha
      exact ⟨ds,rfl,ha⟩

end SearchProof

section Honest
open ShrincsGolfCandidate.S2769 (PairGood VT searchM fullU)
open Wots (treeNodes node coeff openings)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open HT (leaf)
variable (h : Hash) (seed : Seed) (p : Pos)

structure TopOK (t : Top) : Prop where
  leaves : ∀ p, t.leaves = evalWithAnswerFn h (leavesM seed p 3 [])
  pair : ∀ p, PairGood h (context p 3 (treeNodes h seed p 3)) (treeShape 3) (ht 3) t.pair

theorem top_ok {t : Top} (e : evalWithAnswerFn h (makeTopM seed) = some t) : TopOK h seed t := by
  let p0 : Pos := ⟨0,by decide⟩
  rw [makeTopM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp e
  subst t
  constructor
  · intro p
    rw [← Wots.same_top seed p0 p]
  intro p
  rw [Wots.same_top_context h seed p p0]
  rw [Wots.grouped_nodes h seed p0 3 (by decide) [] (empty_digits _)] at hq
  exact SearchProof.search_good h _ _ _ _ hq

theorem sibling_ok {t : Top} (ht : TopOK h seed t) {l : Nat} (hl : l < 4) :
    evalWithAnswerFn h (siblingM seed t p l) = node h seed p l (leaf p l ^^^ 1) := by
  by_cases e : l = 3
  · subst l
    exact Wots.top_sibling h seed p t (ht.leaves p)
  · exact Wots.sibling_eval h seed p l t (by omega)

structure WordOK (l ctr : Nat) (msg : Node × Node) (ds : List Nat) : Prop where
  valid : HT.validDigits l ds = true
  word : HT.decodeWord l (h (asQuery (HT.wordBlock p l ctr msg))) =
    some (ds,(node h seed p l (leaf p l ^^^ 1)).toNat % CT l)

theorem sign_step {t : Top} (ht : TopOK h seed t) {l : Nat} (hl : l < 3) (ctr : Nat)
    {msg : Node × Node} {ds : List Nat} (hw : WordOK h seed p l ctr msg ds)
    {o : OpenLayer} {next : List Nat}
    (e : evalWithAnswerFn h (signTreeM seed p l ds
      (evalWithAnswerFn h (siblingM seed t p (l+1)))) = some (o,next)) :
    ∃ q, LayerWitness h seed p l ctr msg ds o q ∧ WordOK h seed p (l+1) ctr (nodes q) next := by
  have hd := valid_digits_lt hw.valid
  have hl4 : l < 4 := by omega
  rw [sibling_ok h seed p ht (by omega), signTreeM, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
    Wots.grouped_nodes h seed p l hl4 ds hd] at e
  generalize eq : evalWithAnswerFn h (fullU ..) = out at e
  cases out with
  | none => cases e
  | some q =>
    obtain ⟨good,ys,hy,hok⟩ := SearchProof.up_good h _ p l _ q eq
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ask, evalWithAnswerFn_hQuery, hy,
      Option.getD_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨q,⟨hw.valid,hw.word,good,rfl,rfl,?_,?_⟩,hok,?_⟩
    · exact Wots.eval_node h seed p l hl4 ds hd (Path.lane_spec p hl4).2.2.1
    · exact Wots.self_cuts h seed p l hl ds hd
    · have he : HT.wordBlock p (l+1) ctr (nodes q) = HT.wordBlock p (l+1) 0 (nodes q) := by
        simp [HT.wordBlock]
      rw [he]
      exact hit_decode hy hok

theorem open_step {t : Top} (ht : TopOK h seed t) (ctr : Nat)
    {msg : Node × Node} {ds : List Nat} (hw : WordOK h seed p 3 ctr msg ds) :
    LayerWitness h seed p 3 ctr msg ds (evalWithAnswerFn h (openTopM t p ds)) t.pair := by
  refine ⟨hw.valid,hw.word,ht.pair p,?_,?_,?_,Wots.top_cuts h seed p t (ht.leaves p) ds⟩
  · rw [openTopM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  · rw [openTopM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  · rw [openTopM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact Wots.top_sibling h seed p t (ht.leaves p)

end Honest

section VerifyFour
set_option exponentiation.threshold 32768
open ShrincsGolfCandidate.S2769 (VT)
open HT (layerM levelsM rootM)
attribute [local irreducible] HT.verifyDigest HT.verifyPath HT.levelsM packed HT.layerM HT.rootM HT.pathM ftsVerifyM ftsSignM encode decode
variable (h : Hash) (seed : Seed)

def fourLayers (a b c d : OpenLayer) : Nat → OpenLayer
  | 0 => a | 1 => b | 2 => c | _ => d

theorem levels_verify {p : Pos} {ctr : Nat} {roots : Node × Node} {a b c d : OpenLayer}
    {xs ys zs ts : List Nat} {u v w q : VT × VT}
    (ha : LayerWitness h seed p 0 ctr roots xs a u)
    (hb : LayerWitness h seed p 1 ctr (nodes u) ys b v)
    (hc : LayerWitness h seed p 2 ctr (nodes v) zs c w)
    (hd : LayerWitness h seed p 3 ctr (nodes w) ts d q) :
    let o := fourLayers a b c d
    let pk := evalWithAnswerFn h (rootM ask (nodes q))
    FitsLayers p o ∧
      evalWithAnswerFn h (levelsM ask pk p (packed p o) ctr (Path.topValue o) [0,1,2,3] roots) = true := by
  let o := fourLayers a b c d
  have f : FitsLayers p o := by
    intro l hl
    have hor : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hor with rfl|rfl|rfl|rfl
    · exact ha.fits hl
    · exact hb.fits hl
    · exact hc.fits hl
    · exact hd.fits hl
  have h0 := LayerWitness.check (o := o) (l := 0) ha (by decide) f
  have h1 := LayerWitness.check (o := o) (l := 1) hb (by decide) f
  have h2 := LayerWitness.check (o := o) (l := 2) hc (by decide) f
  have h3 := LayerWitness.check (o := o) (l := 3) hd (by decide) f
  dsimp only [o] at h0 h1 h2 h3
  refine ⟨f,?_⟩
  simp only [levelsM,evalWithAnswerFn_bind,evalWithAnswerFn_pure,h0,h1,h2,h3,beq_self_eq_true]

theorem checked_fts (r : Route) :
    let f := evalWithAnswerFn h (ftsSignM ask r seed)
    evalWithAnswerFn h (ftsVerifyM ask r (packFts f).opening (packFts f).other) = f.roots := by
  dsimp only
  rw [pack_fts_eq (evalWithAnswerFn h (ftsSignM ask r seed)) ((run h).sign_encodable r seed)]
  exact (run h).verify_fields r seed

private theorem read_valid {M : Type → Type} [Monad M] {call : Block → M Answer}
    (u : Run call) (pk : BitVec 128) (msg : BitVec 256) (x : ParsedSig) (sig : Sig)
    (hs : decode sig = some x) :
    u.out (HT.verifyIdeal call pk msg sig) =
      u.out (HT.verifyDigest call pk x (u.out (call (msgBlock (x.1.1,x.1.2.1) msg)))) := by
  unfold HT.verifyIdeal
  rw [hs]
  exact u.out_bind _ _

private theorem verify_raw (pk : PublicKey) (msg : Message) (x : ParsedSig)
    (sig : Sig) (hs : decode sig = some x) :
    evalWithAnswerFn h (verifyIdeal pk msg sig) =
      evalWithAnswerFn h (HT.verifyDigest ask pk x (h (asQuery (msgBlock (x.1.1,x.1.2.1) msg)))) := by
  unfold verifyIdeal
  exact read_valid (run h) pk msg x sig hs

theorem verify_payload (t : Top) (msg : Message) (n : Nonce) (d : Digest)
    (hit : decodeHMsgTarget (topTarget t) (h (asQuery (msgBlock n msg))) = some d)
    (ctr : Nat) (hctr : ctr < 2^24) (o : Nat → OpenLayer)
    (htop : (o 3).path = (topPath d.1 3 t.pair).1)
    (fit : FitsLayers d.1 o) (pk : PublicKey)
    (hv : evalWithAnswerFn h (levelsM ask pk d.1 (packed d.1 o) ctr (Path.topValue o) [0,1,2,3]
      (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots) = true) :
    evalWithAnswerFn h (verifyIdeal pk msg
      (encode ((n.1,n.2,low (2^24) ctr),
        packFts (evalWithAnswerFn h (ftsSignM ask d.route seed)),packed d.1 o))) = true := by
  have hh := (answer_spec _ _ _).mpr ((target_spec _ _ _).mp hit)
  have ht : HT.joinTop (packed d.1 o) (topTarget t d.1) = some (Path.topValue o) := by
    rw [topTarget, ← htop]
    exact packed_top fit
  refine (verify_raw h pk msg ((n.1,n.2,low (2^24) ctr),
    packFts (evalWithAnswerFn h (ftsSignM ask d.route seed)),packed d.1 o) _
    (decode_encode _)).trans ?_
  rw [HT.verifyDigest]
  dsimp only
  rw [hh, HT.withDigest]
  simp only [ht,packed_padding fit,if_true,HT.verifyPath,evalWithAnswerFn_bind,
    checked_fts h seed,low,Nat.mod_eq_of_lt hctr]
  exact hv

end VerifyFour


section SavedLeaf
open ShrincsGolfCandidate.S2795.Scheme (eval_seqM)
variable (h : Hash) (seed : Seed) (p : Pos) (l : Nat)

theorem saved_node (t : Top) (hl : l < 3) :
    (evalWithAnswerFn h (saveM seed p l)).leaf.node = evalWithAnswerFn h (siblingM seed t p l) := by
  simp only [saveM, siblingM, if_neg (Nat.ne_of_lt hl), sibIndex, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure]

theorem remaining_eval (ds : List Nat) :
    evalWithAnswerFn h (remainingM seed p l ds (evalWithAnswerFn h (saveM seed p l))) =
    evalWithAnswerFn h (leavesM seed p l ds) := by
  have hne : sibIndex p l ≠ HT.leaf p l := by
    intro e
    have e' : (HT.leaf p l ^^^ 1) % 2 = HT.leaf p l % 2 := congrArg (· % 2) e
    have hm : (HT.leaf p l ^^^ 1) % 2 = (HT.leaf p l % 2) ^^^ 1 :=
      Nat.xor_mod_two_pow (a := HT.leaf p l) (b := 1) (n := 1)
    rw [hm] at e'
    rcases Nat.mod_two_eq_zero_or_one (HT.leaf p l) with r | r <;> rw [r] at e' <;> contradiction
  simp only [remainingM, leavesM, evalWithAnswerFn_bind, eval_seqM, evalWithAnswerFn_pure, ← List.range_eq_range']
  congr 1
  refine List.map_congr_left fun g _ => ?_
  have hc : evalWithAnswerFn h (if sibIndex p l / 12 = g then
      pure (evalWithAnswerFn h (saveM seed p l)).co else coeffsM seed p l g) =
      evalWithAnswerFn h (coeffsM seed p l g) := by
    split
    · rename_i he
      subst g
      simp only [saveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    · rfl
  rw [hc]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  split
  · rename_i hi
    have hg : sibIndex p l / 12 = g := by unfold grpLeaves at hj'; omega
    rw [← hi, if_neg hne]
    simp only [saveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hg]
  · rfl

theorem cached_eval (ds : List Nat) (above : Node) :
    evalWithAnswerFn h (cachedTreeM seed p l (evalWithAnswerFn h (saveM seed p l)) ds above) =
    evalWithAnswerFn h (signTreeM seed p l ds above) := by
  simp only [cachedTreeM, signTreeM, evalWithAnswerFn_bind, remaining_eval]

end SavedLeaf

section Attempt
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open HT (rootM)
attribute [local irreducible] attemptM cachedTreeM saveM signTreeM ftsSignM openTopM counterM siblingM
  HT.rootM encode signLoopM
variable (h : Hash) (seed : Seed) (msg : Message) (t : Top)

def rootPK := evalWithAnswerFn h (rootM ask (nodes t.pair))

theorem attempt_verified (ht : TopOK h seed t) (n : Nonce) (d : Digest)
    (hm : decodeHMsgTarget (topTarget t) (h (asQuery (msgBlock n msg))) = some d)
    (sig : Sig) (e : evalWithAnswerFn h (attemptM seed t n d) = .inr sig) :
    evalWithAnswerFn h (verifyIdeal (rootPK h t) msg sig) = true := by
  rw [attemptM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [saved_node h seed d.1 0 t (by decide)] at e
  generalize hx : evalWithAnswerFn h (counterM ..) = x at e
  rcases x with _|⟨ctr,ds⟩
  · cases e
  obtain ⟨hctr,hvalid,hword⟩ := counter_spec h _ _ _ hx
  rw [sibling_ok h seed d.1 ht (by decide)] at hword
  have hw : WordOK h seed d.1 0 ctr (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots ds :=
    ⟨hvalid,hword⟩
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [cached_eval, saved_node h seed d.1 1 t (by decide)] at e
  generalize ha : evalWithAnswerFn h (signTreeM ..) = a at e
  rcases a with _|⟨a,u⟩
  · cases e
  obtain ⟨qa,wa,hb0⟩ := sign_step h seed d.1 ht (by decide) ctr hw ha
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [cached_eval, saved_node h seed d.1 2 t (by decide)] at e
  generalize hb : evalWithAnswerFn h (signTreeM ..) = b at e
  rcases b with _|⟨b,v⟩
  · cases e
  obtain ⟨qb,wb,hc0⟩ := sign_step h seed d.1 ht (by decide) ctr hb0 hb
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  rw [cached_eval] at e
  generalize hc : evalWithAnswerFn h (signTreeM ..) = c at e
  rcases c with _|⟨c,z⟩
  · cases e
  obtain ⟨qc,wc,hd0⟩ := sign_step h seed d.1 ht (by decide) ctr hc0 hc
  have wd := open_step h seed d.1 ht ctr hd0
  obtain ⟨fit,out⟩ := levels_verify h seed wa wb wc wd
  dsimp only at e
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Sum.inr.injEq] at e
  subst sig
  exact verify_payload h seed t msg n d hm ctr hctr
    (fourLayers a b c (evalWithAnswerFn h (openTopM t d.1 z))) wd.path fit _ out

end Attempt


section HonestVerification
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] attemptM signLoopM

theorem loop_verified (h : Hash) (seed : Seed) (msg : Message) (t : Top) (ht : TopOK h seed t)
    (r : Salt) (sig : Sig) (fuel left : Nat) (bad3 : List Nat) (bad2 : List (Nat × Nat))
    (e : evalWithAnswerFn h (signLoopM seed msg t r fuel left bad3 bad2) = some sig) :
    evalWithAnswerFn h (verifyIdeal (rootPK h t) msg sig) = true := by
  induction fuel generalizing left bad3 bad2 with
  | zero => rw [signLoopM, evalWithAnswerFn_pure] at e; contradiction
  | succ fuel ih =>
    rw [signLoopM.eq_def] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, ask, evalWithAnswerFn_hQuery] at e
    split at e
    · exact ih _ _ _ e
    · rename_i d hm
      split at e
      · exact ih _ _ _ e
      · rw [evalWithAnswerFn_bind] at e
        split at e
        · rename_i s hs
          rw [evalWithAnswerFn_pure, Option.some.injEq] at e
          subst s
          exact attempt_verified h seed msg t ht _ d hm _ hs
        · split at e
          · cases e
          · exact ih _ _ _ e

theorem sign_verified (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (e : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  rw [signIdeal,evalWithAnswerFn_bind] at e
  rw [keygenIdeal,evalWithAnswerFn_bind]
  cases ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) with
  | none => rw [ht] at e; cases e
  | some t =>
    rw [ht] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind] at e
    exact loop_verified h (skSeedOf sk) msg t (top_ok h _ ht) _ sig _ _ _ _ e

end HonestVerification

/-! The leaf and coefficient calls never address a matched-tree node.
This proves the fresh-cache premise for both top-tree moments. -/
namespace Budget
set_option exponentiation.threshold 1024
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_hQuery
  onlyQueries_pure roRun_preserves_fresh RCache V_bind_le V_of_compBlocks_le V_pure zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Scheme (seqM compBlocks)
open ShrincsGolfCandidate.S2769 (searchM)
open scoped ENNReal

def Plain (q : Query) : Prop := 5 ≤ q.2.toNat % 256 ∧ q.2.toNat % 256 ≠ 7 ∧ q.2.toNat % 256 ≠ 8

theorem tag (tag l tr idx c st ctr : Nat) (a b d : Node) (ht : tag < 256) :
    (asQuery (HT.block tag l tr idx c st ctr a b d)).2.toNat % 256 = tag := by
  change (HT.block tag l tr idx c st ctr a b d).toNat % 256 = tag
  rw [HT.block, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2^512 by decide),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem parent_fresh (p : Pos) (l : Nat) (xs : List Node) (k i n : Nat) (x y : Node) :
    ¬ Plain ((context p l xs).ask k i n x y) := by
  unfold Plain
  exact fun h => h.2.1 (tag 7 _ _ _ _ _ _ _ _ _ (by decide))

private theorem seq_plain {α : Type} (f : Nat → OracleComp HashSpec α) (hf : ∀ i, OnlyQueries Plain (f i))
    (n i : Nat) : OnlyQueries Plain (seqM f n i) := by
  induction n generalizing i with
  | zero => exact onlyQueries_pure _ _
  | succ n ih =>
    rw [seqM]
    exact onlyQueries_bind (hf i) fun _ => onlyQueries_bind (ih _) fun _ => onlyQueries_pure _ _

private theorem ask_plain {b : Block} {n : Nat}
    (he : (asQuery b).2.toNat % 256 = n) (hn : 5 ≤ n ∧ n ≠ 7 ∧ n ≠ 8) : OnlyQueries Plain (ask b) :=
  (onlyQueries_hQuery _ _).mpr (by unfold Plain; rw [he]; exact hn)

theorem coeffs_plain (seed : Seed) (p : Pos) (l g : Nat) :
    OnlyQueries Plain (coeffsM seed p l g) := by
  rw [coeffsM]
  refine onlyQueries_bind (seq_plain _ (fun _ => ?_) _ _) (fun _ => onlyQueries_pure _ _)
  exact ask_plain (tag 9 _ _ _ _ _ _ _ _ _ (by decide)) (by decide)

theorem walk_plain (p : Pos) (l c : Nat) (es : List Node) (n st : Nat) (x : Node) :
    OnlyQueries Plain (HT.walkM ask p l c es n st x) := by
  induction n generalizing st x with
  | zero => exact onlyQueries_pure _ _
  | succ n ih =>
    rw [HT.walkM]
    refine onlyQueries_bind ?_ (fun _ => ih _ _)
    exact ask_plain (tag 5 _ _ _ _ _ _ _ _ _ (by decide)) (by decide)

theorem chain_plain (p : Pos) (l : Nat) (co ds : List Nat) (es : List Node) (c : Nat) :
    OnlyQueries Plain (chainM p l co ds es c) := by
  unfold chainM
  dsimp only
  split
  · unfold sparseM
    repeat' refine onlyQueries_bind (walk_plain ..) (fun _ => ?_)
    exact onlyQueries_pure _ _
  · exact onlyQueries_bind (walk_plain ..) fun _ =>
      onlyQueries_bind (walk_plain ..) fun _ => onlyQueries_pure _ _

theorem build_plain (p : Pos) (l : Nat) (co ds : List Nat) :
    OnlyQueries Plain (buildLeafM p l co ds) := by
  rw [buildLeafM]
  refine onlyQueries_bind (seq_plain _ (fun _ => chain_plain ..) _ _) (fun _ => ?_)
  refine onlyQueries_bind (seq_plain _ (fun _ => chain_plain ..) _ _) (fun _ => ?_)
  refine onlyQueries_bind ?_ (fun _ => onlyQueries_pure _ _)
  exact ask_plain (tag 6 _ _ _ _ _ _ _ _ _ (by decide)) (by decide)

theorem leaves_plain (seed : Seed) (p : Pos) (l : Nat) (ds : List Nat) :
    OnlyQueries Plain (leavesM seed p l ds) := by
  rw [leavesM]
  refine onlyQueries_bind (seq_plain _ (fun _ => ?_) _ _) (fun _ => onlyQueries_pure _ _)
  exact onlyQueries_bind (coeffs_plain ..) fun _ => seq_plain _ (fun _ => build_plain ..) _ _

end Budget


namespace Budget
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_bind onlyQueries_hQuery
  onlyQueries_pure roRun_preserves_fresh RCache V_bind_le V_of_compBlocks_le V_pure zSign one_le_zSign)
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2769 (searchM)
open scoped ENNReal
local notation "Moment" => ShrincsGolfCandidate.S2795.Budgets.V
attribute [local irreducible] HT.rootM

def fixedLeaves (l : Nat) := N l * (L l * (w l-1) + 1) + prfCalls (N l)
def topBill (x : Nat) := fixedLeaves 3 + (N 3 - 2 + x)

/-- The same fresh-cache premise as CostSearch.Pays, at the top of this tree. -/
def TopBound (z : ENNReal) (x : Nat) : Prop :=
  ∀ (xs : List Node) (ch : RCache),
    let c := context ⟨0,by decide⟩ 3 xs
    (∀ k i n a b, ch (c.ask k i n a b) = none) →
    Moment z (searchM c (treeShape 3) (ht 3)) ch ≤ z ^ (N 3 - 2 + x)

theorem top_moment {z : ENNReal} {x : Nat} (hz : 1 ≤ z) (hs : TopBound z x) (seed : Seed) :
    Moment z (makeTopM seed) ∅ ≤ z ^ topBill x := by
  rw [makeTopM,topBill,pow_add]
  refine (V_bind_le z _ _ ∅ (z^(N 3 - 2 + x)) ?_).trans
    (mul_le_mul' (V_of_compBlocks_le z hz _ (fixedLeaves 3)
      (fun h => (leaves_cost h seed _ 3 [] (by decide) (empty_digits _)).le) _) le_rfl)
  intro y hy
  refine (V_bind_le z _ _ y.2 1 (fun _ _ => by rw [V_pure])).trans ?_
  rw [mul_one]
  exact hs _ _ fun k i n a b => roRun_preserves_fresh (leaves_plain _ _ _ _)
    (parent_fresh _ _ _ k i n a b) ∅ rfl y hy

noncomputable def keyRate : ENNReal :=
  (2 : ENNReal)^((ShrincsGolf.COMPRESSION_TAIL_PARAMETER : ℝ) / ShrincsGolf.BUDGET_KEYGEN)

theorem one_le_keyRate : 1 ≤ keyRate := by
  apply ENNReal.one_le_rpow one_le_two
  norm_num [ShrincsGolf.COMPRESSION_TAIL_PARAMETER, ShrincsGolf.BUDGET_KEYGEN]

theorem top_bills :
    topBill XK_cheb4 + 1 + 937 = ShrincsGolf.BUDGET_KEYGEN ∧
    topBill (X_cheb4 3) = 394293 := by decide +kernel

theorem keygen_of_search (hs : TopBound keyRate XK_cheb4) (sk : SecretKey) :
    Moment keyRate (keygenIdeal sk) ∅ ≤ 2^16 := by
  rw [keygenIdeal]
  refine (V_bind_le _ _ _ ∅ (keyRate^1) (fun y _ => ?_)).trans
    ((mul_le_mul' (top_moment one_le_keyRate hs (skSeedOf sk)) le_rfl).trans ?_)
  · exact V_of_compBlocks_le _ one_le_keyRate _ 1 (fun h => ((run h).root_charge _).le) _
  · rw [← pow_add]
    have hx : topBill XK_cheb4 + 1 ≤ ShrincsGolf.BUDGET_KEYGEN := by
      have := top_bills.1
      omega
    refine (pow_le_pow_right₀ one_le_keyRate hx).trans (le_of_eq ?_)
    rw [keyRate, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ (by norm_num [ShrincsGolf.BUDGET_KEYGEN])]
    norm_num [ShrincsGolf.COMPRESSION_TAIL_PARAMETER]

theorem sign_top_of_search (hs : TopBound zSign (X_cheb4 3)) (seed : Seed) :
    Moment zSign (makeTopM seed) ∅ ≤ zSign ^ 394293 := by
  rw [← top_bills.2]
  exact top_moment one_le_zSign hs seed

end Budget


/-! Every message is tested against the same hash. The search at the top
can fail once for the entire key, so only failures after a successful
top search should receive the factor 2^256. -/
namespace Completeness
open ShrincsGolfCandidate.S2795 (skSeedOf)
open OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (footprint probEvent_eager extend tableDraw)
open scoped ENNReal

def honest (sk : SecretKey) (m : Message) : OracleComp HashSpec Bool := do
  let some pk ← idealProgram .keygen sk | return false
  let some sig ← idealProgram .sign (sk,m) | return false
  return (← idealProgram .verify (m,pk,sig)).isSome

theorem honest_eq (h : Hash) (sk : SecretKey) (m : Message) :
    evalWithAnswerFn h (honest sk m) = (evalWithAnswerFn h (signIdeal sk m)).isSome := by
  have kg : evalWithAnswerFn h (idealProgram .keygen sk) =
      some (evalWithAnswerFn h (keygenIdeal sk)) := by
    change evalWithAnswerFn h (some <$> keygenIdeal sk) = _
    rw [evalWithAnswerFn_map]
  rw [honest,evalWithAnswerFn_bind,kg]
  have sg : evalWithAnswerFn h (idealProgram .sign (sk,m)) =
      evalWithAnswerFn h (signIdeal sk m) := rfl
  dsimp only
  rw [evalWithAnswerFn_bind,sg]
  cases e : evalWithAnswerFn h (signIdeal sk m) with
  | none => exact evalWithAnswerFn_pure h false
  | some s =>
    have hv : evalWithAnswerFn h
        (idealProgram .verify (m,evalWithAnswerFn h (keygenIdeal sk),s)) = some () := by
      change evalWithAnswerFn h ((fun ok => if ok then some () else none) <$>
        verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) m s) = some ()
      rw [evalWithAnswerFn_map,sign_verified h sk m s e,if_pos rfl]
    dsimp only
    erw [evalWithAnswerFn_bind,hv,evalWithAnswerFn_pure]
    rfl

noncomputable def allOf (test : Message → OracleComp HashSpec Bool) : OracleComp HashSpec Bool :=
  (Finset.univ : Finset Message).toList.foldrM
    (fun m ok => (fun b => b && ok) <$> test m) true

attribute [local irreducible] allOf honest

theorem allOf_iff (h : Hash) (test : Message → OracleComp HashSpec Bool) :
    evalWithAnswerFn h (allOf test) = true ↔
      ∀ m, evalWithAnswerFn h (test m) = true := by
  have step : ∀ ms : List Message,
      evalWithAnswerFn h (ms.foldrM (fun m ok => (fun b => b && ok) <$> test m) true) = true ↔
      ∀ m ∈ ms, evalWithAnswerFn h (test m) = true := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih =>
      rw [List.foldrM_cons,evalWithAnswerFn_bind,evalWithAnswerFn_map,Bool.and_eq_true,
        ih,List.forall_mem_cons]
  rw [allOf,step]
  simp only [Finset.mem_toList,Finset.mem_univ,true_implies]

theorem all_honest (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (allOf (honest sk)) = true ↔
      ∀ m, (evalWithAnswerFn h (signIdeal sk m)).isSome = true := by
  simp only [allOf_iff,honest_eq]

def afterTop (sk : SecretKey) (m : Message) : OracleComp HashSpec Bool := do
  match ← makeTopM (skSeedOf sk) with
  | none => pure true
  | some _ => Option.isSome <$> signIdeal sk m

attribute [local irreducible] afterTop

theorem split_top (h : Hash) (sk : SecretKey) (hf : evalWithAnswerFn h (allOf (honest sk)) = false) :
    evalWithAnswerFn h (makeTopM (skSeedOf sk)) = none ∨
      ∃ m ∈ (Finset.univ : Finset Message), evalWithAnswerFn h (afterTop sk m) = false := by
  cases ht : evalWithAnswerFn h (makeTopM (skSeedOf sk)) with
  | none => exact Or.inl rfl
  | some t =>
    right
    by_contra hn
    suffices h : evalWithAnswerFn h (allOf (honest sk)) = true by rw [h] at hf; cases hf
    apply (all_honest _ _).mpr
    intro m
    have hm : evalWithAnswerFn h (afterTop sk m) ≠ false := fun x => hn ⟨m,Finset.mem_univ _,x⟩
    simp only [afterTop,evalWithAnswerFn_bind,ht,evalWithAnswerFn_map] at hm
    exact Bool.eq_true_of_not_eq_false hm

theorem failure_sum (sk : SecretKey) :
    Pr[= false | withRandomOracle (allOf (honest sk))] ≤
      Pr[= none | withRandomOracle (makeTopM (skSeedOf sk))] +
        ∑ m : Message, Pr[= false | withRandomOracle (afterTop sk m)] := by
  classical
  let D : Finset Query := (footprint (allOf (honest sk)) ∪ footprint (makeTopM (skSeedOf sk))) ∪
    Finset.univ.biUnion (fun m : Message => footprint (afterTop sk m))
  have da : footprint (allOf (honest sk)) ⊆ D :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have dt : footprint (makeTopM (skSeedOf sk)) ⊆ D :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have dm (m : Message) : footprint (afterTop sk m) ⊆ D :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem (fun j => footprint (afterTop sk j)) (Finset.mem_univ m))
      Finset.subset_union_right
  rw [← probEvent_eq_eq_probOutput,← probEvent_eq_eq_probOutput,
    probEvent_eager _ _ _ da,probEvent_eager _ _ _ dt]
  let bad := fun (m : Message) (g : D → BitVec 256) =>
    evalWithAnswerFn (extend D ∅ g) (afterTop sk m) = false
  let top := fun (g : D → BitVec 256) =>
    evalWithAnswerFn (extend D ∅ g) (makeTopM (skSeedOf sk)) = none
  refine le_trans ?_ ((probEvent_or_le (tableDraw D) top
    (fun g => ∃ m ∈ (Finset.univ : Finset Message), bad m g)).trans
      (add_le_add le_rfl ((probEvent_exists_finset_le_sum _ _ bad).trans ?_)))
  · exact probEvent_mono fun g _ hf => split_top _ sk hf
  · refine Finset.sum_le_sum fun m _ => ?_
    rw [← probEvent_eq_eq_probOutput,probEvent_eager _ _ _ (dm m)]

theorem lower_bound {p q : ENNReal} (sk : SecretKey)
    (ht : Pr[= none | withRandomOracle (makeTopM (skSeedOf sk))] ≤ p)
    (ha : ∀ m, Pr[= false | withRandomOracle (afterTop sk m)] ≤ q)
    (hb : p + 2^256 * q ≤ FAILURE) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle (allOf (honest sk))] := by
  have hf : Pr[= false | withRandomOracle (allOf (honest sk))] ≤ FAILURE := by
    refine (failure_sum sk).trans ((add_le_add ht ?_).trans hb)
    refine (Finset.sum_le_card_nsmul _ _ q (fun m _ => ha m)).trans ?_
    rw [Finset.card_univ,nsmul_eq_mul]
    change (Fintype.card (BitVec 256) : ENNReal) * q ≤ _
    rw [Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  have hsum := probEvent_compl (withRandomOracle (allOf (honest sk))) (fun b : Bool => b = true)
  have hfail : Pr[⊥ | withRandomOracle (allOf (honest sk))] = 0 := by simp
  have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
    funext b; cases b <;> simp
  rw [hfail,tsub_zero,hne,probEvent_eq_eq_probOutput,probEvent_eq_eq_probOutput] at hsum
  exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hf)

end Completeness

end ShrincsGolfCandidate.Match.Tapered.Contest
