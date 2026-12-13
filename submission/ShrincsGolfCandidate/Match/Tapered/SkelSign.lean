import ShrincsGolfCandidate.Match.Tapered.Bind2Fts
import ShrincsGolfCandidate.Match.SkelSearch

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

def attemptM (seed : Seed) (t : Top) (n : Nonce) (d : Digest) :
    OracleComp HashSpec (Nat ⊕ Sig) := do
  let p := d.1
  let s0 ← siblingM seed t p 0
  let f ← ftsSignM ask d.route seed
  match ← counterM p s0 f.roots with
  | none => pure (.inl 0)
  | some (ctr,ds) =>
    let s1 ← siblingM seed t p 1
    match ← signTreeM seed p 0 ds s1 with
    | none => pure (.inl 1)
    | some (a,u) =>
      let s2 ← siblingM seed t p 2
      match ← signTreeM seed p 1 u s2 with
      | none => pure (.inl 2)
      | some (b,v) =>
        let s3 ← siblingM seed t p 3
        match ← signTreeM seed p 2 v s3 with
        | none => pure (.inl 3)
        | some (c,z) =>
          let o ← openTopM t p z
          let hd : Header := (n.1,n.2,low (2^24) ctr)
          pure (.inr (encode (hd,packFts f,packHT p a b c o)))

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
          if left = 0 then pure none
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

end ShrincsGolfCandidate.Match.Tapered.Contest
