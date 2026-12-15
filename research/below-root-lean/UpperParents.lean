import UpperIndex

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

theorem parent_fields {l t i j a b : Nat} {x y : Node × Node}
    (ha : a < 128) (hb : b < 128) (he : HT.parent l t i j a x = HT.parent l t i j b y) :
    a = b ∧ x = y := by
  have e := congrArg BitVec.toNat he
  simp only [HT.parent,HT.block,BitVec.toNat_ofNat] at e
  have h₁ := x.1.isLt
  have h₂ := x.2.isLt
  have h₃ := y.1.isLt
  have h₄ := y.2.isLt
  refine ⟨?_, Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)⟩ <;> omega

theorem nonce_lt (s : HTFields) (l : Nat) : HT.nonce s l < 128 := by
  unfold HT.nonce
  split <;> exact Nat.lt_of_lt_of_le (Fin.isLt _) (by decide)

theorem orient_eq {b : Bool} {x y z w : Node} (e : orient b x y = orient b z w) :
    x = z ∧ y = w := by
  cases b <;> simp [orient] at e <;> exact ⟨by simp [e],by simp [e]⟩

theorem extend {A B : Type} {x y : A} {q r : B} {u v : List A × List B}
    (hx : x = y) (hq : q = r) (hu : u = v) :
    (x :: u.1, q :: u.2) = (y :: v.1, r :: v.2) := by rw [hx,hq,hu]

variable (h : Block → Answer) (p : Pos) (l : Nat)

/-- Sibling values and parent queries in verifier order, starting just
above the nonce. The last pair is returned without another parent hash. -/
def climb (s : HTFields) (top : Nat) :
    Nat → Nat → Nat → Node → List Node × List Block
  | 0, j, _, x =>
    ([if l = 3 then HT.topSibling top x else HT.sibling p s l j x], [])
  | n+1, j, i, x =>
    let y := HT.sibling p s l j x
    let q := HT.parent l (HT.tree p l) (i/2) (HT.shallow p l+1+j) 0 (orient (i.testBit 0) x y)
    let rest := climb s top n (j+1) (i/2) (HT.parentNode (h q))
    (y :: rest.1, q :: rest.2)

def rejoins (xs ys : List Block) :=
  ∃ q ∈ xs, ∃ r ∈ ys, q ≠ r ∧ HT.parentNode (h q) = HT.parentNode (h r)

theorem climb_match (s t : HTFields) (a b n j i : Nat) (x y : Node)
    (he : HT.climbM (M:=Id) h p s l a n j i x = HT.climbM (M:=Id) h p t l b n j i y) :
    (x = y ∧ climb h p l s a n j i x = climb h p l t b n j i y) ∨
      rejoins h (climb h p l s a n j i x).2 (climb h p l t b n j i y).2 := by
  induction n generalizing j i x y with
  | zero =>
    rw [HT.climbM,HT.climbM] at he
    obtain ⟨rfl,hs⟩ := orient_eq (b:=i.testBit 0) he
    left
    simp only [climb,hs,and_self]
  | succ n ih =>
    let u := HT.sibling p s l j x
    let v := HT.sibling p t l j y
    let addr := HT.parent l (HT.tree p l) (i/2) (HT.shallow p l+1+j) 0
    let q := addr (orient (i.testBit 0) x u)
    let r := addr (orient (i.testBit 0) y v)
    rw [HT.climbM,HT.climbM] at he
    have hr := ih (j+1) (i/2) (HT.parentNode (h q)) (HT.parentNode (h r)) he
    simp only [climb]
    rcases hr with ⟨ho,ht⟩|⟨w,hw,z,hz,hn,hc⟩
    · by_cases hq : q = r
      · obtain ⟨hx,hy⟩ := orient_eq (parent_fields (by decide : 0 < 128) (by decide) hq).2
        exact Or.inl ⟨hx,extend hy hq ht⟩
      exact Or.inr ⟨q,List.mem_cons_self,r,List.mem_cons_self,hq,ho⟩
    exact Or.inr ⟨w,List.mem_cons_of_mem _ hw,z,List.mem_cons_of_mem _ hz,hn,hc⟩

def firstParent (s : HTFields) (ds : List Nat) (sib : Node) : Block :=
  let i := HT.index p l
  HT.parent l (HT.tree p l) (i/2) (HT.shallow p l) (HT.nonce s l)
    (orient (i.testBit 0) (HT.leafM (M:=Id) h p s l ds) sib)

def parents (s : HTFields) (a : Nat) (ds : List Nat) (sib : Node) : List Node × List Block :=
  let q := firstParent h p l s ds sib
  let rest := climb h p l s a (HT.pathLen p l-2) 0 (HT.index p l/2) (HT.parentNode (h q))
  (sib :: rest.1, q :: rest.2)

/-- Compare two evaluated HT paths at one position. Equality of the
output pair forces agreement all the way down to the leaf, or yields
distinct queried blocks with equal parent reductions. No injectivity
assumption on the oracle is needed. -/
theorem path_match (s t : HTFields) (a b : Nat) (ds es : List Nat) (x y : Node)
    (he : HT.pathM (M:=Id) h p s l a ds x = HT.pathM (M:=Id) h p t l b es y) :
    (HT.nonce s l = HT.nonce t l ∧ x = y ∧
      HT.leafM (M:=Id) h p s l ds = HT.leafM (M:=Id) h p t l es ∧
      parents h p l s a ds x = parents h p l t b es y) ∨
    rejoins h (parents h p l s a ds x).2 (parents h p l t b es y).2 := by
  let q := firstParent h p l s ds x
  let r := firstParent h p l t es y
  have hr := climb_match h p l s t a b (HT.pathLen p l-2) 0 (HT.index p l/2)
    (HT.parentNode (h q)) (HT.parentNode (h r)) he
  rcases hr with ⟨ho,ht⟩|⟨w,hw,z,hz,hn,hc⟩
  · by_cases hq : q = r
    · obtain ⟨ha,hpair⟩ := parent_fields (nonce_lt s l) (nonce_lt t l) hq
      obtain ⟨hx,hy⟩ := orient_eq hpair
      exact Or.inl ⟨ha,hy,hx,extend hy hq ht⟩
    exact Or.inr ⟨q,List.mem_cons_self,r,List.mem_cons_self,hq,ho⟩
  exact Or.inr ⟨w,List.mem_cons_of_mem _ hw,z,List.mem_cons_of_mem _ hz,hn,hc⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
