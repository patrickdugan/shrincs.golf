import Mathlib.Data.List.Nodup

/-!
# AVL dictionaries for the signer's search

The two dictionaries use the same tree operations. The `key` is either a
128-bit value (remember) or two packed local owner IDs (lookupPair). An ID
is local to this dictionary and is one-based, with zero as the null link.
Only reachable nodes matter, so resetting a root does not require clearing
the array. This file concerns the mathematical algorithm. Relating the
links, keys and path slots to the RV64 machine remains a separate proof.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

structure Entry where
  key : ℕ
  id : ℕ
  deriving DecidableEq

inductive Tree where
  | nil
  | node (lo : Tree) (item : Entry) (hi : Tree)
  deriving DecidableEq

open Tree

def height : Tree → ℕ
  | nil => 0
  | node l _ r => max (height l) (height r) + 1

def items : Tree → List Entry
  | nil => []
  | node l e r => items l ++ e :: items r

def top : Tree → Option Entry
  | nil => none
  | node _ e _ => some e

def root : Tree → ℕ
  | nil => 0
  | node _ e _ => e.id

def lo : Tree → Tree
  | nil => nil
  | node l _ _ => l

def hi : Tree → Tree
  | nil => nil
  | node _ _ r => r

def Balanced : Tree → Prop
  | nil => True
  | node l _ r => Balanced l ∧ Balanced r ∧
      height l ≤ height r + 1 ∧ height r ≤ height l + 1

/-- A growing subtree of height greater than one leans to one side.
This extra condition makes the first rotation restore the old height. -/
def Growth (n : ℕ) (t : Tree) : Prop :=
  height t = n ∨ (height t = n+1 ∧ (n = 0 ∨ height (lo t) ≠ height (hi t)))

def turnLeft : Tree → Tree
  | node a i (node b j c) => node (node a i b) j c
  | t => t

def turnRight : Tree → Tree
  | node (node a i b) j c => node a i (node b j c)
  | t => t

theorem turnLeft_items (t : Tree) : items (turnLeft t) = items t := by
  cases t with
  | nil => rfl
  | node l e r => cases r <;> simp [items,turnLeft]

theorem turnRight_items (t : Tree) : items (turnRight t) = items t := by
  cases t with
  | nil => rfl
  | node l e r => cases l <;> simp [items,turnRight]

/-- Recomputing a node's mathematical height represents fix. Count primitive
rotations, so a double rotation has cost two. -/
def repair (l : Tree) (e : Entry) (r : Tree) : Tree × ℕ :=
  if height l > height r + 1 then
    if height (lo l) < height (hi l) then
      (turnRight (node (turnLeft l) e r), 2)
    else (turnRight (node l e r), 1)
  else if height r > height l + 1 then
    if height (hi r) < height (lo r) then
      (turnLeft (node l e (turnRight r)), 2)
    else (turnLeft (node l e r), 1)
  else (node l e r, 0)

theorem repair_items (l : Tree) (e : Entry) (r : Tree) :
    items (repair l e r).1 = items (node l e r) := by
  unfold repair
  split <;> split
  · simp [turnRight_items,items,turnLeft_items]
  · simp [turnRight_items]
  · split
    · simp [turnLeft_items,items,turnRight_items]
    · simp [turnLeft_items]
  · rfl

private theorem left_rotation {a b r : Tree} {i j : Entry} {h : ℕ}
    (ha : Balanced a) (hb : Balanced b) (hr : Balanced r)
    (hab : height a ≤ height b + 1) (hba : height b ≤ height a + 1)
    (d : height a ≠ height b) (heavy : height (node a i b) = height r + 2)
    (old : h = height r + 2) :
    let w := repair (node a i b) j r
    Balanced w.1 ∧ height w.1 = h ∧ 1 ≤ w.2 ∧ w.2 ≤ 2 := by
  have h₁ : height (node a i b) > height r + 1 := by omega
  simp only [repair,if_pos h₁]
  simp only [height] at heavy
  by_cases small : height (lo (node a i b)) < height (hi (node a i b))
  · rw [if_pos small]
    simp only [lo,hi] at small
    cases b with
    | nil => simp only [height] at *; omega
    | node u k v =>
      obtain ⟨hu,hv,huv,hvu⟩ := hb
      simp only [height] at *
      change Balanced (node (node a i u) k (node v j r)) ∧
        height (node (node a i u) k (node v j r)) = h ∧ 1 ≤ (2 : ℕ) ∧ 2 ≤ (2 : ℕ)
      refine ⟨⟨⟨ha,hu,by omega,by omega⟩,⟨hv,hr,by omega,by omega⟩,
        ?_,?_⟩,?_,by decide,by decide⟩
      all_goals simp only [height];omega
  · rw [if_neg small]
    simp only [lo,hi] at small
    change Balanced (node a i (node b j r)) ∧ height (node a i (node b j r)) = h ∧
      1 ≤ (1 : ℕ) ∧ 1 ≤ (2 : ℕ)
    refine ⟨⟨ha,⟨hb,hr,by omega,by omega⟩,?_,?_⟩,?_,by decide,by decide⟩
    all_goals simp only [height];omega

private theorem right_rotation {l a b : Tree} {i j : Entry} {h : ℕ}
    (hl : Balanced l) (ha : Balanced a) (hb : Balanced b)
    (hab : height a ≤ height b + 1) (hba : height b ≤ height a + 1)
    (d : height a ≠ height b) (heavy : height (node a j b) = height l + 2)
    (old : h = height l + 2) :
    let w := repair l i (node a j b)
    Balanced w.1 ∧ height w.1 = h ∧ 1 ≤ w.2 ∧ w.2 ≤ 2 := by
  have h₁ : ¬ height l > height (node a j b) + 1 := by omega
  have h₂ : height (node a j b) > height l + 1 := by omega
  simp only [repair,if_neg h₁,if_pos h₂]
  simp only [height] at heavy
  by_cases small : height (hi (node a j b)) < height (lo (node a j b))
  · rw [if_pos small]
    simp only [lo,hi] at small
    cases a with
    | nil => simp only [height] at *; omega
    | node u k v =>
      obtain ⟨hu,hv,huv,hvu⟩ := ha
      simp only [height] at *
      change Balanced (node (node l i u) k (node v j b)) ∧
        height (node (node l i u) k (node v j b)) = h ∧ 1 ≤ (2 : ℕ) ∧ 2 ≤ (2 : ℕ)
      refine ⟨⟨⟨hl,hu,by omega,by omega⟩,⟨hv,hb,by omega,by omega⟩,
        ?_,?_⟩,?_,by decide,by decide⟩
      all_goals simp only [height];omega
  · rw [if_neg small]
    simp only [lo,hi] at small
    change Balanced (node (node l i a) j b) ∧ height (node (node l i a) j b) = h ∧
      1 ≤ (1 : ℕ) ∧ 1 ≤ (2 : ℕ)
    refine ⟨⟨⟨hl,ha,by omega,by omega⟩,hb,?_,?_⟩,?_,by decide,by decide⟩
    all_goals simp only [height];omega

theorem Growth.bounds {n : ℕ} {t : Tree} (h : Growth n t) :
    n ≤ height t ∧ height t ≤ n+1 := by
  unfold Growth at h
  omega

/-- Old child heights x and y were balanced. At most one side grew.
A rotation, if needed, restores the original parent height exactly. -/
theorem repair_correct {x y : ℕ} {l r : Tree} (e : Entry)
    (xy : x ≤ y + 1) (yx : y ≤ x + 1)
    (hl : Balanced l) (hr : Balanced r) (gl : Growth x l) (gr : Growth y r)
    (one : height l = x ∨ height r = y) :
    let w := repair l e r
    Balanced w.1 ∧ Growth (max x y + 1) w.1 ∧ w.2 ≤ 2 ∧
      (0 < w.2 → height w.1 = max x y + 1) := by
  have hL := gl.bounds
  have hR := gr.bounds
  by_cases left : height l > height r + 1
  · cases l with
    | nil => simp only [height] at left;omega
    | node a i b =>
      have d : height a ≠ height b := by
        simp only [Growth,lo,hi] at gl
        omega
      obtain ⟨ha,hb,ab,ba⟩ := hl
      obtain ⟨bal,eq,_,cost⟩ := left_rotation (i := i) (j := e) (h := max x y + 1)
        ha hb hr ab ba d (by omega) (by omega)
      exact ⟨bal,.inl eq,cost,fun _ => eq⟩
  by_cases right : height r > height l + 1
  · cases r with
    | nil => simp only [height] at right;omega
    | node a j b =>
      have d : height a ≠ height b := by
        simp only [Growth,lo,hi] at gr
        omega
      obtain ⟨ha,hb,ab,ba⟩ := hr
      obtain ⟨bal,eq,_,cost⟩ := right_rotation (j := j) (i := e) (h := max x y + 1)
        hl ha hb ab ba d (by omega) (by omega)
      exact ⟨bal,.inl eq,cost,fun _ => eq⟩
  simp only [repair,if_neg left,if_neg right]
  refine ⟨⟨hl,hr,by omega,by omega⟩,?_,by decide,by omega⟩
  simp only [Growth,lo,hi,height]
  omega

/-! ## Descent and bottom-up rebalancing -/

/-- A mathematical representation of a path slot, with enough data to
reconstruct its parent from a new child. The height is still the old one. -/
inductive Frame where
  | left (old : ℕ) (item : Entry) (peer : Tree)
  | right (old : ℕ) (peer : Tree) (item : Entry)

structure Find where
  here : Tree
  path : List Frame

def seek : Tree → ℕ → Find
  | nil, _ => ⟨nil,[]⟩
  | node l e r, key =>
    if key = e.key then ⟨node l e r,[]⟩
    else if key < e.key then
      let f := seek l key
      ⟨f.here,.left (height (node l e r)) e r :: f.path⟩
    else
      let f := seek r key
      ⟨f.here,.right (height (node l e r)) l e :: f.path⟩

def lookup (t : Tree) (key : ℕ) := top (seek t key).here

def bonus : Option Entry → ℕ
  | none => 0
  | some _ => 1

/-- Counts the successful comparison too. Only unequal keys push a slot. -/
def comparisons (t : Tree) (key : ℕ) :=
  (seek t key).path.length + bonus (lookup t key)

theorem comparisons_le (t : Tree) (k : ℕ) : comparisons t k ≤ height t := by
  induction t with
  | nil => simp [comparisons,seek,lookup,top,height,bonus]
  | node l e r il ir =>
    simp only [comparisons,lookup] at *
    by_cases eq : k = e.key
    · simp [seek,eq,height,top,bonus]
    by_cases lt : k < e.key
    · simp only [seek,if_neg eq,if_pos lt,List.length_cons,height];omega
    · simp only [seek,if_neg eq,if_neg lt,List.length_cons,height];omega

theorem path_le (t : Tree) (k : ℕ) : (seek t k).path.length ≤ height t :=
  Nat.le_trans (Nat.le_add_right ..) (comparisons_le t k)

/-- Once live becomes false, all remaining frames are structural only.
Their nodes are untouched by the loop. Visits count executed loop bodies. -/
structure Result where
  tree : Tree
  live : Bool
  visits : ℕ
  turns : ℕ

def adjust (old : ℕ) (l : Tree) (e : Entry) (r : Tree) (z : Result) : Result :=
  if z.live then
    let w := repair l e r
    ⟨w.1,decide (w.2 = 0 ∧ height w.1 ≠ old),z.visits + 1,z.turns + w.2⟩
  else { z with tree := node l e r }

def rise : Frame → Result → Result
  | .left h e r, z => adjust h z.tree e r z
  | .right h l e, z => adjust h l e z.tree z

def start (t : Tree) (e : Entry) : Result :=
  match t with
  | nil => ⟨node nil e nil,true,0,0⟩
  | node l a r => ⟨node l a r,false,0,0⟩

def insert (t : Tree) (e : Entry) : Result :=
  let f := seek t e.key
  f.path.foldr rise (start f.here e)

/-- C pops its stack in reverse order. -/
theorem insert_reverse (t : Tree) (e : Entry) :
    insert t e = (seek t e.key).path.reverse.foldl
      (fun z p => rise p z) (start (seek t e.key).here e) := by
  rw [List.foldl_reverse];rfl

theorem insert_equal {l r : Tree} {a e : Entry} (eq : e.key = a.key) :
    insert (node l a r) e = ⟨node l a r,false,0,0⟩ := by
  simp [insert,seek,eq,start]

theorem insert_left {l r : Tree} {a e : Entry} (lt : e.key < a.key) :
    insert (node l a r) e =
      adjust (height (node l a r)) (insert l e).tree a r (insert l e) := by
  simp only [insert,seek,if_neg (Nat.ne_of_lt lt),if_pos lt,List.foldr_cons,rise]

theorem insert_right {l r : Tree} {a e : Entry} (gt : a.key < e.key) :
    insert (node l a r) e =
      adjust (height (node l a r)) l a (insert r e).tree (insert r e) := by
  simp only [insert,seek,if_neg (Nat.ne_of_gt gt),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt)),
    List.foldr_cons,rise]

theorem adjust_items (old : ℕ) (l : Tree) (e : Entry) (r : Tree) (z : Result) :
    items (adjust old l e r z).tree = items (node l e r) := by
  unfold adjust
  split
  · exact repair_items ..
  · rfl

structure Correct (old : ℕ) (z : Result) : Prop where
  balanced : Balanced z.tree
  growth : Growth old z.tree
  stopped : z.live = false → height z.tree = old

theorem adjust_correct {x y : ℕ} {l r : Tree} {z : Result} (e : Entry)
    (xy : x ≤ y+1) (yx : y ≤ x+1)
    (hl : Balanced l) (hr : Balanced r) (gl : Growth x l) (gr : Growth y r)
    (one : height l = x ∨ height r = y)
    (stopped : z.live = false → height l = x ∧ height r = y) :
    Correct (max x y+1) (adjust (max x y+1) l e r z) := by
  cases h : z.live with
  | false =>
    obtain ⟨a,b⟩ := stopped h
    have he : height (node l e r) = max x y+1 := by rw [height,a,b]
    simp only [adjust,h,Bool.false_eq_true,if_false]
    exact ⟨⟨hl,hr,by omega,by omega⟩,.inl he,fun _ => he⟩
  | true =>
    obtain ⟨bal,grow,_,turn⟩ := repair_correct e xy yx hl hr gl gr one
    simp only [adjust,h,if_true]
    refine ⟨bal,grow,?_⟩
    simp only [decide_eq_false_iff_not]
    omega

theorem insert_correct {t : Tree} (ht : Balanced t) (e : Entry) :
    Correct (height t) (insert t e) := by
  induction t with
  | nil =>
    exact ⟨⟨trivial,trivial,by decide,by decide⟩,.inr ⟨rfl,.inl rfl⟩,by intro h;cases h⟩
  | node l a r il ir =>
    obtain ⟨hl,hr,xy,yx⟩ := ht
    rcases Nat.lt_trichotomy e.key a.key with lt|eq|gt
    · have c := il hl
      rw [insert_left lt]
      exact adjust_correct a xy yx c.balanced hr c.growth (.inl rfl) (.inr rfl)
        (fun h => ⟨c.stopped h,rfl⟩)
    · rw [insert_equal eq]
      exact ⟨⟨hl,hr,xy,yx⟩,.inl rfl,fun _ => rfl⟩
    · have c := ir hr
      rw [insert_right gt]
      exact adjust_correct a xy yx hl c.balanced (.inl rfl) c.growth (.inl rfl)
        (fun h => ⟨rfl,c.stopped h⟩)

/-- The loop can execute at most one rotation branch. This bound also
holds for invalid trees because a rotation unconditionally stops. -/
theorem repair_turns (l : Tree) (a : Entry) (r : Tree) :
    (repair l a r).2 ≤ 2 := by
  unfold repair
  split <;> split
  · simp
  · simp
  · split <;> simp
  · simp

structure Work (n : ℕ) (z : Result) : Prop where
  visits : z.visits ≤ n
  turns : z.turns ≤ 2
  live : z.live = true → z.turns = 0

theorem Work.adjust {n : ℕ} {z : Result} (h : Work n z) (old : ℕ) (l : Tree) (e : Entry)
    (r : Tree) : Work (n+1) (adjust old l e r z) := by
  cases hz : z.live with
  | false =>
    simp only [AVL.adjust,hz,Bool.false_eq_true,if_false]
    exact ⟨Nat.le_succ_of_le h.visits,h.turns,by intro hx;cases hx⟩
  | true =>
    simp only [AVL.adjust,hz,if_true,h.live hz,Nat.zero_add]
    refine ⟨Nat.succ_le_succ h.visits,repair_turns ..,?_⟩
    simp only [decide_eq_true_eq]
    exact And.left

theorem path_work (path : List Frame) (t : Tree) (e : Entry) :
    Work path.length (path.foldr rise (start t e)) := by
  induction path with
  | nil => cases t <;> exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ => rfl⟩
  | cons p ps ih =>
    cases p with
    | left h a r => exact ih.adjust h _ a r
    | right h l a => exact ih.adjust h l a _

theorem insert_work (t : Tree) (e : Entry) :
    Work (seek t e.key).path.length (insert t e) := path_work ..

/-! ## Search and freshness -/

def Before (x y : Entry) := x.key < y.key ∧ x.id ≠ y.id

def Ordered (t : Tree) := (items t).Pairwise Before

theorem mem_node {x e : Entry} {l r : Tree} :
    x ∈ items (node l e r) ↔ x ∈ items l ∨ x = e ∨ x ∈ items r := by
  rw [items,List.mem_append,List.mem_cons]

theorem ordered_node {l r : Tree} {e : Entry} :
    Ordered (node l e r) ↔ Ordered l ∧ Ordered r ∧
      (∀ x ∈ items l, Before x e) ∧ (∀ x ∈ items r, Before e x) ∧
      (∀ x ∈ items l, ∀ y ∈ items r, Before x y) := by
  rw [Ordered,items,List.pairwise_append,List.pairwise_cons]
  constructor
  · rintro ⟨hl,⟨he,hr⟩,cross⟩
    exact ⟨hl,hr,fun x hx => cross x hx _ (List.mem_cons_self ..),he,
      fun x hx y hy => cross x hx _ (List.mem_cons_of_mem _ hy)⟩
  · rintro ⟨hl,hr,le,er,cr⟩
    refine ⟨hl,⟨er,hr⟩,?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact le _ hx
    · exact cr _ hx _ h

theorem lookup_left {k : ℕ} {l r : Tree} {a : Entry} (lt : k < a.key) :
    lookup (node l a r) k = lookup l k := by
  simp only [lookup,seek,if_neg (Nat.ne_of_lt lt),if_pos lt]

theorem lookup_right {k : ℕ} {l r : Tree} {a : Entry} (gt : a.key < k) :
    lookup (node l a r) k = lookup r k := by
  simp only [lookup,seek,if_neg (Nat.ne_of_gt gt),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt))]

theorem lookup_iff {t : Tree} (ht : Ordered t) (k : ℕ) (x : Entry) :
    lookup t k = some x ↔ x ∈ items t ∧ x.key = k := by
  induction t with
  | nil => simp [lookup,seek,top,items]
  | node l a r il ir =>
    obtain ⟨hl,hr,la,ar,_⟩ := ordered_node.mp ht
    rw [mem_node]
    rcases Nat.lt_trichotomy k a.key with lt|eq|gt
    · rw [lookup_left lt,il hl]
      constructor
      · rintro ⟨hx,hk⟩;exact ⟨.inl hx,hk⟩
      · rintro ⟨h,hk⟩
        refine ⟨?_,hk⟩
        rcases h with h|rfl|h
        · exact h
        · omega
        · have := (ar x h).1;omega
    · subst k
      simp only [lookup,seek,if_true,top,Option.some.injEq]
      constructor
      · rintro rfl;exact ⟨.inr (.inl rfl),rfl⟩
      · rintro ⟨h,hk⟩
        rcases h with h|rfl|h
        · have := (la x h).1;omega
        · rfl
        · have := (ar x h).1;omega
    · rw [lookup_right gt,ir hr]
      constructor
      · rintro ⟨hx,hk⟩;exact ⟨.inr (.inr hx),hk⟩
      · rintro ⟨h,hk⟩
        refine ⟨?_,hk⟩
        rcases h with h|rfl|h
        · have := (la x h).1;omega
        · omega
        · exact h

theorem key_unique {t : Tree} (ht : Ordered t) {x y : Entry} (hx : x ∈ items t)
    (hy : y ∈ items t) (eq : x.key = y.key) : x = y := by
  have a := (lookup_iff ht y.key x).mpr ⟨hx,eq⟩
  have b := (lookup_iff ht y.key y).mpr ⟨hy,rfl⟩
  exact Option.some.inj (a.symm.trans b)

/-- A key hit returns the first local owner, without a path unwind or writes. -/
theorem insert_hit {t : Tree} {e x : Entry} (hit : lookup t e.key = some x) :
    insert t e = ⟨t,false,0,0⟩ := by
  induction t with
  | nil => cases hit
  | node l a r il ir =>
    rcases Nat.lt_trichotomy e.key a.key with lt|eq|gt
    · rw [lookup_left lt] at hit
      rw [insert_left lt,il hit];rfl
    · exact insert_equal eq
    · rw [lookup_right gt] at hit
      rw [insert_right gt,ir hit];rfl

def Fresh (e : Entry) (t : Tree) := ∀ x ∈ items t, x.id ≠ e.id

theorem insert_miss {t : Tree} (ht : Ordered t) {e : Entry}
    (miss : lookup t e.key = none) (fresh : Fresh e t) :
    Ordered (insert t e).tree ∧
      ∀ x, x ∈ items (insert t e).tree ↔ x = e ∨ x ∈ items t := by
  induction t with
  | nil =>
    change Ordered (node nil e nil) ∧ ∀ x, x ∈ items (node nil e nil) ↔ x = e ∨ x ∈ items nil
    simp [Ordered,items]
  | node l a r il ir =>
    obtain ⟨hl,hr,la,ar,cr⟩ := ordered_node.mp ht
    have ea := fresh a (mem_node.mpr (.inr (.inl rfl)))
    have fl : Fresh e l := fun x hx => fresh x (mem_node.mpr (.inl hx))
    have fr : Fresh e r := fun x hx => fresh x (mem_node.mpr (.inr (.inr hx)))
    rcases Nat.lt_trichotomy e.key a.key with lt|eq|gt
    · rw [lookup_left lt] at miss
      obtain ⟨ok,mem⟩ := il hl miss fl
      rw [insert_left lt]
      simp only [Ordered,adjust_items]
      refine ⟨ordered_node.mpr ⟨ok,hr,?_,ar,?_⟩,?_⟩
      · intro x hx
        rcases (mem x).mp hx with rfl|h
        · exact ⟨lt,Ne.symm ea⟩
        · exact la _ h
      · intro x hx y hy
        rcases (mem x).mp hx with rfl|h
        · exact ⟨Nat.lt_trans lt (ar _ hy).1,Ne.symm (fr y hy)⟩
        · exact cr _ h _ hy
      · intro x
        rw [mem_node,mem_node,mem]
        simp only [or_assoc]
    · simp only [lookup,seek,if_pos eq,top] at miss
      cases miss
    · rw [lookup_right gt] at miss
      obtain ⟨ok,mem⟩ := ir hr miss fr
      rw [insert_right gt]
      simp only [Ordered,adjust_items]
      refine ⟨ordered_node.mpr ⟨hl,ok,la,?_,?_⟩,?_⟩
      · intro x hx
        rcases (mem x).mp hx with rfl|h
        · exact ⟨gt,ea⟩
        · exact ar _ h
      · intro x hx y hy
        rcases (mem y).mp hy with rfl|h
        · exact ⟨Nat.lt_trans (la _ hx).1 gt,fl x hx⟩
        · exact cr _ hx _ h
      · intro x
        rw [mem_node,mem_node,mem]
        simp only [or_left_comm]

/-- n is a high-water mark. Duplicates may leave gaps in the local IDs. -/
structure Valid (n : ℕ) (t : Tree) : Prop where
  balanced : Balanced t
  ordered : Ordered t
  ids : ∀ x ∈ items t, 0 < x.id ∧ x.id ≤ n

theorem reset (n : ℕ) : Valid n nil :=
  ⟨trivial,List.Pairwise.nil,fun _ hx => by cases hx⟩

theorem Valid.weaken {n m : ℕ} {t : Tree} (h : Valid n t) (hn : n ≤ m) : Valid m t :=
  ⟨h.balanced,h.ordered,fun x hx =>
    ⟨(h.ids x hx).1,Nat.le_trans (h.ids x hx).2 hn⟩⟩

theorem Valid.children {n : ℕ} {l r : Tree} {e : Entry} (h : Valid n (node l e r)) :
    Valid n l ∧ Valid n r ∧ 0 < e.id ∧ e.id ≤ n := by
  obtain ⟨hl,hr,_⟩ := h.balanced
  obtain ⟨ol,or',_⟩ := ordered_node.mp h.ordered
  exact ⟨⟨hl,ol,fun x hx => h.ids x (mem_node.mpr (.inl hx))⟩,
    ⟨hr,or',fun x hx => h.ids x (mem_node.mpr (.inr (.inr hx)))⟩,
    h.ids e (mem_node.mpr (.inr (.inl rfl)))⟩

theorem Valid.id_unique {n : ℕ} {t : Tree} (ht : Valid n t) :
    ((items t).map Entry.id).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {_ _} h => h.2) ht.ordered

theorem Valid.size {n : ℕ} {t : Tree} (ht : Valid n t) : (items t).length ≤ n := by
  have uniq : ((items t).map (fun a => a.id - 1)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ht.ordered
    intro a b ha hb ab
    have := (ht.ids a ha).1
    have := (ht.ids b hb).1
    have := ab.2
    change a.id - 1 ≠ b.id - 1
    omega
  have sub : (items t).map (fun a => a.id - 1) ⊆ List.range n := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    rw [List.mem_range]
    have := ht.ids x hx
    omega
  simpa only [List.length_map,List.length_range] using uniq.length_le_of_subset sub

def chosen (t : Tree) (e : Entry) := (lookup t e.key).getD e

def remember (t : Tree) (e : Entry) := ((insert t e).tree,(chosen t e).id)

structure Post (n : ℕ) (t : Tree) (e : Entry) : Prop where
  valid : Valid (n+1) (insert t e).tree
  target : lookup (insert t e).tree e.key = some (chosen t e)
  other : ∀ k, k ≠ e.key → lookup (insert t e).tree k = lookup t k
  reused : (chosen t e).id ≠ n+1 ↔ lookup t e.key ≠ none
  range : 0 < (chosen t e).id ∧ (chosen t e).id ≤ n+1

theorem insert_post {n : ℕ} {t : Tree} {e : Entry} (ht : Valid n t) (he : e.id = n+1) :
    Post n t e := by
  cases h : lookup t e.key with
  | some x =>
    have hm := ((lookup_iff ht.ordered _ x).mp h).1
    have hx := ht.ids x hm
    have eq : chosen t e = x := by rw [chosen,h];rfl
    constructor
    · rw [insert_hit h];exact ht.weaken (Nat.le_succ _)
    · rw [insert_hit h,eq];exact h
    · intro k _;rw [insert_hit h]
    · rw [eq,h];simp;omega
    · rw [eq];omega
  | none =>
    have fresh : Fresh e t := by
      intro y hy
      have := (ht.ids y hy).2
      omega
    obtain ⟨ordered,mem⟩ := insert_miss ht.ordered h fresh
    have eq : chosen t e = e := by rw [chosen,h];rfl
    constructor
    · refine ⟨(insert_correct ht.balanced e).balanced,ordered,?_⟩
      intro x hx
      rcases (mem x).mp hx with rfl|hx
      · omega
      · have := ht.ids _ hx;omega
    · rw [eq]
      exact (lookup_iff ordered _ e).mpr ⟨(mem e).mpr (.inl rfl),rfl⟩
    · intro k ne
      cases old : lookup t k with
      | some x =>
        obtain ⟨hx,hk⟩ := (lookup_iff ht.ordered _ _).mp old
        exact (lookup_iff ordered _ x).mpr ⟨(mem x).mpr (.inr hx),hk⟩
      | none =>
        cases new : lookup (insert t e).tree k with
        | none => rfl
        | some x =>
          obtain ⟨hx,hk⟩ := (lookup_iff ordered _ x).mp new
          rcases (mem x).mp hx with rfl|hx
          · exact (ne hk.symm).elim
          · have := (lookup_iff ht.ordered _ _).mpr ⟨hx,hk⟩
            rw [old] at this;cases this
    · rw [eq,he,h];simp
    · rw [eq,he];omega

/-! ## Height and path capacity -/

def minimum : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => minimum (n+1) + minimum n + 1

theorem minimum_le (k : ℕ) {t : Tree} (bal : Balanced t) (hk : k ≤ height t) :
    minimum k ≤ (items t).length := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      cases t with
      | nil => simp only [height] at hk;omega
      | node l a r =>
        simp only [items,List.length_append,List.length_cons]
        cases k with
        | zero => rw [minimum];omega
        | succ n =>
          obtain ⟨hl,hr,lr,rl⟩ := bal
          rw [height] at hk
          rw [minimum]
          by_cases h : n + 1 ≤ height l
          · have := ih (n+1) (by omega) hl h
            have := ih n (by omega) hr (by omega)
            omega
          · have := ih (n+1) (by omega) hr (by omega)
            have := ih n (by omega) hl (by omega)
            omega

/-- Thresholds are indexed by candidate height. Use the actual size
or an upper bound such as the per-depth capacity. -/
theorem minima :
    [minimum 5,minimum 6,minimum 7,minimum 8,minimum 9,minimum 10,minimum 11,
     minimum 12,minimum 13,minimum 14,minimum 15,minimum 16,minimum 17,
     minimum 18,minimum 19,minimum 20] =
    [12,20,33,54,88,143,232,376,609,986,1596,2583,4180,6764,10945,17710] := by decide

theorem height_le_of_size {t : Tree} {k : ℕ} (bal : Balanced t)
    (h : (items t).length < minimum (k+1)) : height t ≤ k := by
  by_cases ht : k + 1 ≤ height t
  · have := minimum_le _ bal ht;omega
  · omega

theorem Valid.height_le {n : ℕ} {t : Tree} {k : ℕ} (ht : Valid n t)
    (hk : n < minimum (k+1)) : height t ≤ k :=
  height_le_of_size ht.balanced (Nat.lt_of_le_of_lt ht.size hk)

theorem Valid.max_height {n : ℕ} {t : Tree} (ht : Valid n t) (hn : n ≤ 15718) :
    height t ≤ 19 := ht.height_le (Nat.lt_of_le_of_lt hn (by decide))

theorem Valid.stream_height {n : ℕ} {t : Tree} (ht : Valid n t) (hn : n ≤ 7859) :
    height t ≤ 18 := ht.height_le (Nat.lt_of_le_of_lt hn (by decide))

/-- Lookup counts the final hit. Misses push every visited node. -/
structure Budget (t : Tree) (e : Entry) (h : ℕ) : Prop where
  compares : comparisons t e.key ≤ h
  push : (seek t e.key).path.length ≤ h
  pop : (insert t e).visits ≤ (seek t e.key).path.length
  turns : (insert t e).turns ≤ 2

theorem budget_of_height {t : Tree} {h : ℕ} (hh : height t ≤ h) (e : Entry) :
    Budget t e h :=
  ⟨Nat.le_trans (comparisons_le ..) hh,Nat.le_trans (path_le ..) hh,
    (insert_work t e).visits,(insert_work t e).turns⟩

theorem path_bound {n : ℕ} {t : Tree} (ht : Valid n t) (hn : n ≤ 15718) (e : Entry) :
    Budget t e 19 ∧ (seek t e.key).path.length < 32 := by
  have b := budget_of_height (ht.max_height hn) e
  have := b.push
  exact ⟨b,by omega⟩

/-- A caller may supply costs per comparison, push, rebalance visit and
primitive rotation. All costs exclude constant overhead. -/
theorem Budget.cost {t : Tree} {e : Entry} {h : ℕ} (hb : Budget t e h)
    (cmp push pop turn : ℕ) :
    cmp * comparisons t e.key + push * (seek t e.key).path.length +
      pop * (insert t e).visits + turn * (insert t e).turns ≤
    (cmp + push + pop) * h + turn * 2 := by
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ hb.compares) (Nat.mul_le_mul_left _ hb.push))
    (Nat.mul_le_mul_left _ (Nat.le_trans hb.pop hb.push))) (Nat.mul_le_mul_left _ hb.turns)

theorem hit_cost {n : ℕ} {t : Tree} {e x : Entry} (ht : Valid n t)
    (hn : n ≤ 15718) (hit : lookup t e.key = some x) :
    (seek t e.key).path.length ≤ 18 ∧ (insert t e).visits = 0 ∧
      (insert t e).turns = 0 ∧ Valid n (insert t e).tree := by
  have h := ((path_bound ht hn e).1).compares
  rw [comparisons,hit,bonus] at h
  rw [insert_hit hit]
  exact ⟨by omega,rfl,rfl,ht⟩

theorem step {n : ℕ} {t : Tree} (ht : Valid n t) (hn : n < 15718) (k : ℕ) :
    let e : Entry := ⟨k,n+1⟩
    Post n t e ∧ Budget t e 19 ∧ (seek t e.key).path.length < 32 ∧
      height (insert t e).tree ≤ 19 ∧ (chosen t e).id < 16000 ∧ (chosen t e).id < 2^16 := by
  let e : Entry := ⟨k,n+1⟩
  have hp := insert_post (e := e) ht rfl
  have h := path_bound ht (Nat.le_of_lt hn) e
  have hr := hp.range
  dsimp only [e] at hr
  exact ⟨hp,h.1,h.2,hp.valid.max_height (by omega),by omega,by omega⟩

/-- The base used by remember is tree.base - 1. Reconstructing the
global ID from a local index is exact, including the first slot. -/
theorem local_id {base n : ℕ} (hb : 1 ≤ base) (hn : n < 15718) :
    base + n - (base - 1) = n+1 ∧ base - 1 + (n+1) = base+n ∧
      0 < n+1 ∧ n+1 ≤ 15718 ∧ n+1 < 2^16 := by omega

def pairId (x y : ℕ) := x * 2^16 + y

theorem pair_injective {x y a b : ℕ} (hy : y ≤ 15718) (hb : b ≤ 15718) :
    pairId x y = pairId a b ↔ x = a ∧ y = b := by
  unfold pairId
  omega

theorem pair_fits {x y : ℕ} (hx : x ≤ 15718) (hy : y ≤ 15718) :
    pairId x y < 2^32 := by unfold pairId;omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL

/-!
# Local AVL link arrays

A mathematical array indexed by one-based local IDs. The key field
represents the parallel key array, or the value at base minus one plus
the index. Writes leave unrelated slots alone. Representation concerns
only reachable nodes. No RV64 code or memory layout is assumed.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Links

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

open Tree

theorem pair_bits {x y : ℕ} (hy : y ≤ 15718) :
    (x <<< 16) ||| y = pairId x y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : y < 2^16),Nat.shiftLeft_eq,pairId]

structure Cell where
  key : ℕ
  low : ℕ
  high : ℕ
  h : ℕ
  deriving DecidableEq

abbrev Array := ℕ → Cell

def put (m : Array) (i : ℕ) (c : Cell) : Array :=
  fun j => if j = i then c else m j

theorem read_put (m : Array) (i : ℕ) (c : Cell) : put m i c i = c := by
  simp [put]

theorem read_other {i j : ℕ} (ne : j ≠ i) (m : Array) (c : Cell) :
    put m i c j = m j := by simp [put,ne]

def ht (m : Array) (i : ℕ) := if i = 0 then 0 else (m i).h

def fix (m : Array) (i : ℕ) : Array :=
  let c := m i
  put m i {c with h := max (ht m c.low) (ht m c.high) + 1}

def left (m : Array) (i : ℕ) : ℕ × Array :=
  let j := (m i).high
  let m := put m i {m i with high := (m j).low}
  let m := put m j {m j with low := i}
  (j,fix (fix m i) j)

def right (m : Array) (i : ℕ) : ℕ × Array :=
  let j := (m i).low
  let m := put m i {m i with low := (m j).high}
  let m := put m j {m j with high := i}
  (j,fix (fix m i) j)

def cell (l : Tree) (a : Entry) (r : Tree) (h : ℕ) : Cell :=
  ⟨a.key,root l,root r,h⟩

def Stored (m : Array) : Tree → Prop
  | nil => True
  | node l a r => m a.id = cell l a r (height (node l a r)) ∧
      Stored m l ∧ Stored m r

/-- The root still has its pre-insertion height. Children are current. -/
structure Pending (m : Array) (l : Tree) (a : Entry) (r : Tree) (old : ℕ) : Prop where
  root : m a.id = cell l a r old
  low : Stored m l
  high : Stored m r

def Free (t : Tree) (i : ℕ) := ∀ x ∈ items t, x.id ≠ i

theorem free_node {l r : Tree} {a : Entry} {i : ℕ} :
    Free (node l a r) i ↔ Free l i ∧ a.id ≠ i ∧ Free r i := by
  constructor
  · intro h
    exact ⟨fun _ hx => h _ (mem_node.mpr (.inl hx)),h a (mem_node.mpr (.inr (.inl rfl))),
      fun _ hx => h _ (mem_node.mpr (.inr (.inr hx)))⟩
  · rintro ⟨hl,ha,hr⟩ x hx
    rcases mem_node.mp hx with h|rfl|h
    · exact hl _ h
    · exact ha
    · exact hr _ h

def Separate (l r : Tree) := ∀ x ∈ items l, Free r x.id

structure Legal (t : Tree) : Prop where
  order : Ordered t
  pos : ∀ a ∈ items t, a.id ≠ 0

theorem legal_of_valid {n : ℕ} {t : Tree} (h : Valid n t) : Legal t :=
  ⟨h.ordered,fun a ha => Nat.ne_of_gt (h.ids a ha).1⟩

theorem Legal.congr {s t : Tree} (h : Legal s) (eq : items s = items t) : Legal t := by
  obtain ⟨a,b⟩ := h
  unfold Ordered at a
  rw [eq] at a b
  exact ⟨a,b⟩

theorem Legal.parts {l r : Tree} {a : Entry} (h : Legal (node l a r)) :
    Legal l ∧ Legal r ∧ a.id ≠ 0 ∧ Free l a.id ∧ Free r a.id ∧ Separate l r ∧ Separate r l := by
  obtain ⟨hl,hr,la,ar,cr⟩ := ordered_node.mp h.order
  exact ⟨⟨hl,fun _ hx => h.pos _ (mem_node.mpr (.inl hx))⟩,
    ⟨hr,fun _ hx => h.pos _ (mem_node.mpr (.inr (.inr hx)))⟩,
    h.pos _ (mem_node.mpr (.inr (.inl rfl))),
    fun _ hx => (la _ hx).2,fun _ hx => Ne.symm (ar _ hx).2,
    fun _ hx _ hy => Ne.symm (cr _ hx _ hy).2,fun _ hy _ hx => (cr _ hx _ hy).2⟩

theorem Stored.preserve {m u : Array} {t : Tree} (h : Stored m t)
    (keep : ∀ a ∈ items t, u a.id = m a.id) : Stored u t := by
  induction t with
  | nil => trivial
  | node l a r il ir =>
    obtain ⟨ha,hl,hr⟩ := h
    exact ⟨(keep _ (mem_node.mpr (.inr (.inl rfl)))).trans ha,
      il hl (fun _ h => keep _ (mem_node.mpr (.inl h))),
      ir hr (fun _ h => keep _ (mem_node.mpr (.inr (.inr h))))⟩

theorem Stored.update {m : Array} {t : Tree} {i : ℕ} (h : Stored m t)
    (f : Free t i) (c : Cell) : Stored (put m i c) t :=
  h.preserve fun a ha => read_other (f a ha) _ _

theorem Stored.ht_eq {m : Array} {t : Tree} (h : Stored m t) (ok : Legal t) :
    ht m (root t) = height t := by
  cases t with
  | nil => rfl
  | node l a r =>
    rw [ht,root,if_neg ok.parts.2.2.1,h.1];rfl

theorem Stored.low_ht {m : Array} {t : Tree} (h : Stored m t) (ok : Legal t) (n : t ≠ nil) :
    ht m (m (root t)).low = height (lo t) := by
  cases t with
  | nil => contradiction
  | node l a r =>
    rw [root,h.1]
    exact h.2.1.ht_eq ok.parts.1

theorem Stored.high_ht {m : Array} {t : Tree} (h : Stored m t) (ok : Legal t) (n : t ≠ nil) :
    ht m (m (root t)).high = height (hi t) := by
  cases t with
  | nil => contradiction
  | node l a r =>
    rw [root,h.1]
    exact h.2.2.ht_eq ok.parts.2.1

theorem Pending.fix_ok {m : Array} {l r : Tree} {a : Entry} {old : ℕ}
    (h : Pending m l a r old) (ok : Legal (node l a r)) :
    Stored (fix m a.id) (node l a r) := by
  obtain ⟨ll,lr,_,fl,fr,_⟩ := ok.parts
  simp only [fix,h.root,cell,h.low.ht_eq ll,h.high.ht_eq lr]
  exact ⟨read_put ..,h.low.update fl _,h.high.update fr _⟩

def Touch (m u : Array) (t : Tree) := ∀ i, Free t i → u i = m i

theorem Touch.refl (m : Array) (t : Tree) : Touch m m t := fun _ _ => rfl

theorem Touch.congr {m u : Array} {t s : Tree} (h : Touch m u t) (eq : items t = items s) :
    Touch m u s := by
  unfold Touch Free at *
  rwa [← eq]

theorem Touch.join {m v u : Array} {t : Tree} (h : Touch m v t) (g : Touch v u t) :
    Touch m u t := fun _ hi => (g _ hi).trans (h _ hi)

theorem Touch.frame {m u : Array} {t s : Tree} (h : Touch m u t)
    (st : Stored m s) (sep : Separate s t) : Stored u s :=
  st.preserve fun _ hx => h _ (sep _ hx)

theorem Touch.leftPut {m u : Array} {l r : Tree} {a : Entry} (h : Touch m u l) (c : Cell) :
    Touch m (put u a.id c) (node l a r) := by
  intro i hi
  obtain ⟨hl,ne,_⟩ := free_node.mp hi
  exact (read_other (Ne.symm ne) _ _).trans (h i hl)

theorem Touch.rightPut {m u : Array} {l r : Tree} {a : Entry} (h : Touch m u r) (c : Cell) :
    Touch m (put u a.id c) (node l a r) := by
  intro i hi
  obtain ⟨_,ne,hr⟩ := free_node.mp hi
  exact (read_other (Ne.symm ne) _ _).trans (h i hr)

/-! ## Primitive rotations -/

structure Rotated (m : Array) (out : ℕ × Array) (t : Tree) : Prop where
  root : out.1 = AVL.root t
  stored : Stored out.2 t
  writes : Touch m out.2 t

theorem turn_left {m : Array} {a b c : Tree} {i j : Entry} {old : ℕ}
    (ok : Legal (node a i (node b j c))) (h : Pending m a i (node b j c) old) :
    Rotated m (left m i.id) (node (node a i b) j c) := by
  have ok' : Legal (node (node a i b) j c) := ok.congr (turnLeft_items _).symm
  obtain ⟨_,_,_,fa,bc,_⟩ := ok.parts
  obtain ⟨fb,ji,fc⟩ := free_node.mp bc
  obtain ⟨okI,_,_,ab,gc,_⟩ := ok'.parts
  obtain ⟨ga,ij,gb⟩ := free_node.mp ab
  let u := put m i.id (cell a i b old)
  let v := put u j.id (cell (node a i b) j c (height (node b j c)))
  have eval : left m i.id = (j.id,fix (fix v i.id) j.id) := by
    simp only [left,h.root,cell,root,h.high.1,read_other ji]
    rfl
  have inner : Pending v a i b old :=
    ⟨(read_other ij ..).trans (read_put ..),
      (h.low.update fa _).update ga _,(h.high.2.1.update fb _).update gb _⟩
  have outer : Pending (fix v i.id) (node a i b) j c (height (node b j c)) :=
    ⟨(read_other ji ..).trans (read_put ..),inner.fix_ok okI,
      ((h.high.2.2.update fc _).update gc _).update fc _⟩
  rw [eval]
  refine ⟨rfl,outer.fix_ok ok',?_⟩
  intro k hk
  obtain ⟨hab,jk,_⟩ := free_node.mp hk
  have ik := (free_node.mp hab).2.1
  simp only [fix,u,v,read_other (Ne.symm jk),read_other (Ne.symm ik)]

theorem turn_right {m : Array} {a b c : Tree} {i j : Entry} {old : ℕ}
    (ok : Legal (node (node a i b) j c)) (h : Pending m (node a i b) j c old) :
    Rotated m (right m j.id) (node a i (node b j c)) := by
  have ok' : Legal (node a i (node b j c)) := ok.congr (turnRight_items _).symm
  obtain ⟨_,_,_,ab,gc,_⟩ := ok.parts
  obtain ⟨ga,ij,gb⟩ := free_node.mp ab
  obtain ⟨_,okJ,_,fa,bc,_⟩ := ok'.parts
  obtain ⟨fb,ji,fc⟩ := free_node.mp bc
  let u := put m j.id (cell b j c old)
  let v := put u i.id (cell a i (node b j c) (height (node a i b)))
  have eval : right m j.id = (i.id,fix (fix v j.id) i.id) := by
    simp only [right,h.root,cell,root,h.low.1,read_other ij]
    rfl
  have inner : Pending v b j c old :=
    ⟨(read_other ji ..).trans (read_put ..),
      (h.low.2.2.update gb _).update fb _,(h.high.update gc _).update fc _⟩
  have outer : Pending (fix v j.id) a i (node b j c) (height (node a i b)) :=
    ⟨(read_other ij ..).trans (read_put ..),
      ((h.low.2.1.update ga _).update fa _).update ga _,inner.fix_ok okJ⟩
  rw [eval]
  refine ⟨rfl,outer.fix_ok ok',?_⟩
  intro k hk
  obtain ⟨_,ik,hbc⟩ := free_node.mp hk
  have jk := (free_node.mp hbc).2.1
  simp only [fix,u,v,read_other (Ne.symm jk),read_other (Ne.symm ik)]

theorem left_correct {m : Array} {l r : Tree} {i : Entry} {old : ℕ}
    (ok : Legal (node l i r)) (h : Pending m l i r old) (ne : r ≠ nil) :
    Rotated m (left m i.id) (turnLeft (node l i r)) := by
  cases r with
  | nil => contradiction
  | node _ _ _ => exact turn_left ok h

theorem right_correct {m : Array} {l r : Tree} {i : Entry} {old : ℕ}
    (ok : Legal (node l i r)) (h : Pending m l i r old) (ne : l ≠ nil) :
    Rotated m (right m i.id) (turnRight (node l i r)) := by
  cases l with
  | nil => contradiction
  | node _ _ _ => exact turn_right ok h

def setLeft (m : Array) (i j : ℕ) := put m i {m i with low := j}
def setRight (m : Array) (i j : ℕ) := put m i {m i with high := j}

/-- After replacing a child, the unchanged sibling and the parent's
previous height survive. -/
theorem graft_left {m : Array} {l p r : Tree} {a : Entry} {h : ℕ} {x : ℕ × Array}
    (ok : Legal (node l a r)) (old : Pending m p a r h)
    (child : Rotated m x l) :
    Pending (setLeft x.2 a.id x.1) l a r h ∧ Touch m (setLeft x.2 a.id x.1) (node l a r) := by
  obtain ⟨_,_,_,fl,fr,_,sep⟩ := ok.parts
  refine ⟨⟨?_,child.stored.update fl _,(child.writes.frame old.high sep).update fr _⟩,
    child.writes.leftPut _⟩
  rw [setLeft,read_put,child.writes _ fl,old.root,child.root];rfl

theorem graft_right {m : Array} {l p r : Tree} {a : Entry} {h : ℕ} {x : ℕ × Array}
    (ok : Legal (node l a r)) (old : Pending m l a p h)
    (child : Rotated m x r) :
    Pending (setRight x.2 a.id x.1) l a r h ∧ Touch m (setRight x.2 a.id x.1) (node l a r) := by
  obtain ⟨_,_,_,fl,fr,sep,_⟩ := ok.parts
  refine ⟨⟨?_,(child.writes.frame old.low sep).update fl _,child.stored.update fr _⟩,
    child.writes.rightPut _⟩
  rw [setRight,read_put,child.writes _ fr,old.root,child.root];rfl

theorem Stored.pending {m : Array} {l r : Tree} {a : Entry} (h : Stored m (node l a r)) :
    Pending m l a r (height (node l a r)) := ⟨h.1,h.2.1,h.2.2⟩

theorem Rotated.after {m u : Array} {z : ℕ × Array} {s t : Tree}
    (h : Rotated u z t) (prior : Touch m u s) (eq : items t = items s) : Rotated m z t :=
  ⟨h.root,h.stored,(prior.congr eq.symm).join h.writes⟩

theorem double_left {m : Array} {l r : Tree} {a : Entry} {h : ℕ}
    (ok : Legal (node l a r)) (st : Pending m l a r h)
    (d : height (lo l) < height (hi l)) :
    let q := left m (root l)
    Rotated m (right (setLeft q.2 a.id q.1) a.id) (turnRight (node (turnLeft l) a r)) := by
  have child : Rotated m (left m (root l)) (turnLeft l) := by
    cases l with
    | nil => simp [lo,hi] at d
    | node u i v =>
      refine left_correct ok.parts.1 st.low.pending ?_
      intro eq;subst v
      simp [hi,height] at d
  have ok' : Legal (node (turnLeft l) a r) := ok.congr (by rw [items,items,turnLeft_items])
  obtain ⟨g,w⟩ := graft_left ok' st child
  have ne : turnLeft l ≠ nil := by
    cases l with
    | nil => simp [lo,hi] at d
    | node u i v => cases v <;> simp [turnLeft]
  exact (right_correct ok' g ne).after w (turnRight_items _)

theorem double_right {m : Array} {l r : Tree} {a : Entry} {h : ℕ}
    (ok : Legal (node l a r)) (st : Pending m l a r h)
    (d : height (hi r) < height (lo r)) :
    let q := right m (root r)
    Rotated m (left (setRight q.2 a.id q.1) a.id) (turnLeft (node l a (turnRight r))) := by
  have child : Rotated m (right m (root r)) (turnRight r) := by
    cases r with
    | nil => simp [lo,hi] at d
    | node u i v =>
      refine right_correct ok.parts.2.1 st.high.pending ?_
      intro eq;subst u
      simp [lo,height] at d
  have ok' : Legal (node l a (turnRight r)) := ok.congr (by rw [items,items,turnRight_items])
  obtain ⟨g,w⟩ := graft_right ok' st child
  have ne : turnRight r ≠ nil := by
    cases r with
    | nil => simp [lo,hi] at d
    | node u i v => cases u <;> simp [turnRight]
  exact (left_correct ok' g ne).after w (turnLeft_items _)

/-! ## One loop iteration on link arrays -/

structure Iter where
  result : ℕ × Array
  live : Bool
  turns : ℕ

def rebalance (m : Array) (j : ℕ) : Iter :=
  let l := (m j).low
  let r := (m j).high
  let x := ht m l
  let y := ht m r
  if x > y + 1 then
    if ht m (m l).low < ht m (m l).high then
      let q := left m l
      ⟨right (setLeft q.2 j q.1) j,false,2⟩
    else ⟨right m j,false,1⟩
  else if y > x + 1 then
    if ht m (m r).high < ht m (m r).low then
      let q := right m r
      ⟨left (setRight q.2 j q.1) j,false,2⟩
    else ⟨left m j,false,1⟩
  else if (m j).h = max x y + 1 then
    ⟨(j,m),false,0⟩
  else ⟨(j,fix m j),true,0⟩

structure Agrees (m : Array) (x : Iter) (w : Tree × ℕ) (old : ℕ) : Prop where
  result : Rotated m x.result w.1
  live : x.live = decide (w.2 = 0 ∧ height w.1 ≠ old)
  turns : x.turns = w.2

theorem rebalance_correct {m : Array} {l r : Tree} {a : Entry} {old : ℕ}
    (ok : Legal (node l a r)) (st : Pending m l a r old) :
    Agrees m (rebalance m a.id) (repair l a r) old := by
  obtain ⟨ll,rr,_⟩ := ok.parts
  simp only [rebalance,st.root,cell,st.low.ht_eq ll,st.high.ht_eq rr,repair]
  by_cases L : height l > height r + 1
  · have ne : l ≠ nil := by intro h;subst l; simp [height] at L
    rw [if_pos L,if_pos L,st.low.low_ht ll ne,st.low.high_ht ll ne]
    by_cases d : height (lo l) < height (hi l)
    · rw [if_pos d,if_pos d]
      exact ⟨double_left ok st d,rfl,rfl⟩
    · rw [if_neg d,if_neg d]
      exact ⟨right_correct ok st ne,rfl,rfl⟩
  rw [if_neg L,if_neg L]
  by_cases R : height r > height l + 1
  · have ne : r ≠ nil := by intro h;subst r; simp [height] at R
    rw [if_pos R,if_pos R,st.high.high_ht rr ne,st.high.low_ht rr ne]
    by_cases d : height (hi r) < height (lo r)
    · rw [if_pos d,if_pos d]
      exact ⟨double_right ok st d,rfl,rfl⟩
    · rw [if_neg d,if_neg d]
      exact ⟨left_correct ok st ne,rfl,rfl⟩
  rw [if_neg R,if_neg R]
  by_cases eq : old = max (height l) (height r) + 1
  · rw [if_pos eq]
    have stored : Stored m (node l a r) := ⟨by rw [st.root,eq,height],st.low,st.high⟩
    refine ⟨⟨rfl,stored,Touch.refl m _⟩,?_,rfl⟩
    simp [height,eq]
  · rw [if_neg eq]
    have touch : Touch m (fix m a.id) (node l a r) :=
      (Touch.refl m l).leftPut _
    refine ⟨⟨rfl,st.fix_ok ok,touch⟩,?_,rfl⟩
    simp [height,Ne.symm eq]

/-! ## Array descent and stack unwind -/

inductive Slot where
  | initial
  | low (j : ℕ)
  | high (j : ℕ)

def slot : Frame → Slot
  | .left _ a _ => .low a.id
  | .right _ _ a => .high a.id

/-- The path starts at the root slot. Each unequal comparison pushes
the current pointer and moves to the indicated child slot. -/
def stack (moves : List Slot) := (Slot.initial :: moves).take moves.length

theorem stack_size (moves : List Slot) : (stack moves).length = moves.length := by
  simp [stack]

structure Run where
  result : ℕ × Array
  owner : ℕ
  live : Bool
  visits : ℕ
  turns : ℕ
  moves : List Slot

/-- Reconstruct an ancestor. If the child stopped propagating, the only
possible change is its incoming link, including when a rotation moved it. -/
def resume (m : Array) (j : ℕ) (s : Slot) (u : Run) : Run :=
  if u.live then
    let z := rebalance m j
    ⟨z.result,u.owner,z.live,u.visits+1,u.turns+z.turns,s :: u.moves⟩
  else ⟨(j,m),u.owner,false,u.visits,u.turns,s :: u.moves⟩

/-- Fuel guards against malformed arrays. Zero is an invalid owner.
Replugging an unchanged link is an extensional identity. Only the active
frames in resume correspond to executions of the rebalancing loop. -/
def run : ℕ → Array → ℕ → Entry → Run
  | 0, m, j, _ => ⟨(j,m),0,false,0,0,[]⟩
  | fuel+1, m, j, e =>
    if j = 0 then
      ⟨(e.id,put m e.id ⟨e.key,0,0,1⟩),e.id,true,0,0,[]⟩
    else if e.key = (m j).key then
      ⟨(j,m),j,false,0,0,[]⟩
    else if e.key < (m j).key then
      let u := run fuel m (m j).low e
      resume (setLeft u.result.2 j u.result.1) j (.low j) u
    else
      let u := run fuel m (m j).high e
      resume (setRight u.result.2 j u.result.1) j (.high j) u

structure Same (m : Array) (u : Run) (z : Result) : Prop where
  result : Rotated m u.result z.tree
  live : u.live = z.live
  visits : u.visits = z.visits
  turns : u.turns = z.turns

structure Matches (m : Array) (u : Run) (t : Tree) (e : Entry) : Prop where
  same : Same m u (insert t e)
  owner : u.owner = (chosen t e).id
  moves : u.moves = (seek t e.key).path.map slot

theorem resume_correct {m v : Array} {u : Run} {z : Result} {l r : Tree}
    {a : Entry} {old : ℕ} (s : Slot)
    (ok : Legal (node l a r)) (st : Pending v l a r old)
    (pre : Touch m v (node l a r)) (child : Same m u z)
    (stopped : z.live = false → height (node l a r) = old) :
    Same m (resume v a.id s u) (adjust old l a r z) := by
  cases hz : z.live with
  | false =>
    have stored : Stored v (node l a r) :=
      ⟨by rw [st.root,stopped hz],st.low,st.high⟩
    simp only [resume,adjust,child.live,hz,Bool.false_eq_true,if_false]
    exact ⟨⟨rfl,stored,pre⟩,rfl,child.visits,child.turns⟩
  | true =>
    have step := rebalance_correct ok st
    simp only [resume,adjust,child.live,hz,if_true]
    exact ⟨step.result.after pre (repair_items ..),step.live,
      congrArg (· + 1) child.visits,congrArg₂ Nat.add child.turns step.turns⟩

theorem resume_owner (m : Array) (j : ℕ) (s : Slot) (u : Run) :
    (resume m j s u).owner = u.owner := by unfold resume;split <;> rfl

theorem resume_moves (m : Array) (j : ℕ) (s : Slot) (u : Run) :
    (resume m j s u).moves = s :: u.moves := by unfold resume;split <;> rfl

theorem run_correct {n fuel : ℕ} {m : Array} {t : Tree} {e : Entry} (ht : Valid n t)
    (st : Stored m t) (id : e.id = n+1) (hf : height t < fuel) :
    Matches m (run fuel m (root t) e) t e := by
  induction t generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have writes : Touch m (put m e.id ⟨e.key,0,0,1⟩) (node nil e nil) :=
        (Touch.refl m nil).leftPut _
      exact ⟨⟨⟨rfl,⟨read_put ..,trivial,trivial⟩,writes⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  | node l a r il ir =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨hl,hr,ha,_⟩ := ht.children
      have legal := legal_of_valid (insert_post ht id).valid
      rw [height] at hf
      rw [root]
      simp only [run,if_neg (Nat.ne_of_gt ha),st.1,cell]
      rcases Nat.lt_trichotomy e.key a.key with lt|eq|gt
      · have child := il hl st.2.1 (fuel := fuel) (by omega)
        rw [insert_left lt] at legal
        have ok := legal.congr (adjust_items _ _ _ _ _)
        obtain ⟨g,w⟩ := graft_left ok st.pending child.same.result
        rw [if_neg (Nat.ne_of_lt lt),if_pos lt]
        constructor
        · rw [insert_left lt]
          refine resume_correct _ ok g w child.same ?_
          intro stop
          rw [height,height,(insert_correct hl.balanced e).stopped stop]
        · rw [resume_owner,child.owner,chosen,chosen,lookup_left lt]
        · rw [resume_moves,child.moves]
          simp only [seek,if_neg (Nat.ne_of_lt lt),if_pos lt,List.map_cons,slot]
      · rw [if_pos eq]
        constructor
        · rw [insert_equal eq]
          exact ⟨⟨rfl,st,Touch.refl m _⟩,rfl,rfl,rfl⟩
        · simp [chosen,lookup,seek,eq,top]
        · simp [seek,eq]
      · have child := ir hr st.2.2 (fuel := fuel) (by omega)
        rw [insert_right gt] at legal
        have ok := legal.congr (adjust_items _ _ _ _ _)
        obtain ⟨g,w⟩ := graft_right ok st.pending child.same.result
        rw [if_neg (Nat.ne_of_gt gt),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt))]
        constructor
        · rw [insert_right gt]
          refine resume_correct _ ok g w child.same ?_
          intro stop
          rw [height,height,(insert_correct hr.balanced e).stopped stop]
        · rw [resume_owner,child.owner,chosen,chosen,lookup_right gt]
        · rw [resume_moves,child.moves]
          simp only [seek,if_neg (Nat.ne_of_gt gt),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt)),
            List.map_cons,slot]

/-! ## Concrete bounds and outputs -/

theorem Stored.agree {m u : Array} {t : Tree} (sm : Stored m t) (su : Stored u t) :
    ∀ x ∈ items t, u x.id = m x.id := by
  induction t with
  | nil => intro x hx;cases hx
  | node l a r il ir =>
    intro x hx
    rcases mem_node.mp hx with h|rfl|h
    · exact il sm.2.1 su.2.1 x h
    · exact su.1.trans sm.1.symm
    · exact ir sm.2.2 su.2.2 x h

theorem Stored.identity {m u : Array} {t : Tree} (sm : Stored m t) (su : Stored u t)
    (w : Touch m u t) : u = m := by
  funext i
  apply Classical.byContradiction
  intro ne
  apply ne
  refine w _ ?_
  intro a ha eq
  exact ne (eq ▸ sm.agree su a ha)

/-- A hit returns the existing ID and leaves the array and root unchanged. -/
theorem Matches.hit {m : Array} {t : Tree} {e x : Entry} {u : Run}
    (h : Matches m u t e) (st : Stored m t) (eq : lookup t e.key = some x) :
    u.owner = x.id ∧ u.result = (root t,m) ∧ u.visits = 0 ∧ u.turns = 0 := by
  have s := h.same
  rw [insert_hit eq] at s
  rw [h.owner,chosen,eq]
  exact ⟨rfl,Prod.ext s.result.root (st.identity s.result.stored s.result.writes),s.visits,s.turns⟩

theorem root_bound {n : ℕ} {t : Tree} (h : Valid n t) : root t ≤ n := by
  cases t with
  | nil => exact Nat.zero_le _
  | node l a r => exact h.children.2.2.2

theorem Stored.bounds {n : ℕ} {m : Array} {t : Tree} (s : Stored m t) (ht : Valid n t) :
    ∀ x ∈ items t, (m x.id).key = x.key ∧
      (m x.id).low ≤ n ∧ (m x.id).high ≤ n ∧
      0 < (m x.id).h ∧ (m x.id).h ≤ height t := by
  induction t with
  | nil => intro x hx;cases hx
  | node l a r il ir =>
    obtain ⟨hl,hr,_⟩ := ht.children
    intro x hx
    rcases mem_node.mp hx with h|rfl|h
    · obtain ⟨k,lo,hi,p,b⟩ := il s.2.1 hl x h
      exact ⟨k,lo,hi,p,by rw [height];omega⟩
    · rw [s.1]
      exact ⟨rfl,root_bound hl,root_bound hr,Nat.succ_pos _,Nat.le_refl _⟩
    · obtain ⟨k,lo,hi,p,b⟩ := ir s.2.2 hr x h
      exact ⟨k,lo,hi,p,by rw [height];omega⟩

theorem Stored.fits {n : ℕ} {m : Array} {t : Tree} (s : Stored m t) (ht : Valid n t)
    (hn : n ≤ 15718) {x : Entry} (hx : x ∈ items t) :
    1 ≤ x.id ∧ x.id < 16000 ∧ x.id < 2^16 ∧ (m x.id).key = x.key ∧
    (m x.id).low < 16000 ∧ (m x.id).high < 16000 ∧
    (m x.id).low < 2^16 ∧ (m x.id).high < 2^16 ∧
    1 ≤ (m x.id).h ∧ (m x.id).h ≤ 19 ∧ (m x.id).h < 2^16 := by
  have := s.bounds ht x hx
  have := ht.ids x hx
  have := ht.max_height hn
  exact ⟨by omega,by omega,by omega,(s.bounds ht x hx).1,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

structure Verified (n : ℕ) (m : Array) (t : Tree) (e : Entry) (u : Run) : Prop where
  matchesRun : Matches m u t e
  valid : Valid (n+1) (insert t e).tree
  stored : Stored u.result.2 (insert t e).tree
  root : u.result.1 = AVL.root (insert t e).tree
  owner : 0 < u.owner ∧ u.owner ≤ n+1 ∧ u.owner < 16000 ∧ u.owner < 2^16
  value : (u.result.2 u.owner).key = e.key
  reused : u.owner ≠ e.id ↔ lookup t e.key ≠ none
  changed : Touch m u.result.2 (insert t e).tree
  preserved : ∀ k, k ≠ e.key → lookup (insert t e).tree k = lookup t k
  depth : (stack u.moves).length ≤ 19
  capacity : (stack u.moves).length < 32
  visits : u.visits ≤ (stack u.moves).length
  turns : u.turns ≤ 2

theorem verified_of_matches {n : ℕ} {m : Array} {t : Tree} {u : Run} {e : Entry}
    (ht : Valid n t) (hn : n < 15718) (he : e.id = n+1) (h : Matches m u t e) :
    Verified n m t e u := by
  have post := insert_post ht he
  obtain ⟨budget,cap⟩ := path_bound ht (Nat.le_of_lt hn) e
  have len : (stack u.moves).length = (seek t e.key).path.length := by
    rw [stack_size,h.moves,List.length_map]
  have owner : 0 < u.owner ∧ u.owner ≤ n+1 ∧ u.owner < 16000 ∧ u.owner < 2^16 := by
    rw [h.owner]
    have := post.range;omega
  have value : (u.result.2 u.owner).key = e.key := by
    have g := (lookup_iff post.valid.ordered _ _).mp post.target
    rw [h.owner]
    exact (h.same.result.stored.bounds post.valid _ g.1).1.trans g.2
  refine ⟨h,post.valid,h.same.result.stored,h.same.result.root,owner,value,?_,
    h.same.result.writes,post.other,?_,?_,?_,?_⟩
  · rw [h.owner,he];exact post.reused
  · rw [len];exact budget.push
  · rw [len];exact cap
  · rw [len,h.same.visits];exact budget.pop
  · rw [h.same.turns];exact budget.turns

attribute [local irreducible] run

/-- The common local dictionary operation, for remember or lookupPair.
Fuel includes the terminal null read. The path consists of unequal,
non-null comparisons only. No array-clearing hypothesis is needed. -/
theorem dictionary {n : ℕ} {m : Array} {t : Tree} (st : Stored m t)
    (ht : Valid n t) (hn : n < 15718) (key : ℕ) :
    let e : Entry := ⟨key,n+1⟩
    Verified n m t e (run 32 m (root t) e) := by
  have hh := ht.max_height (Nat.le_of_lt hn)
  exact verified_of_matches (e := ⟨key,n+1⟩) ht hn rfl
    (run_correct (fuel := 32) ht st rfl (by omega))

/-- Convert the local owner back to a global slot. The size hypotheses
are the obligations on the enclosing tree allocator and its caller. -/
theorem Verified.slot {n base cap : ℕ} {m : Array} {t : Tree} {u : Run} {e : Entry}
    (h : Verified n m t e u) (hb : 0 < base) (space : base + 2*cap ≤ 160000)
    (next : n < 2*cap) :
    base - 1 + u.owner = base + u.owner - 1 ∧
    base ≤ base - 1 + u.owner ∧ base - 1 + u.owner ≤ base + n ∧
    base - 1 + u.owner < 160000 := by
  have := h.owner
  omega

theorem dictionary_cap {n cap : ℕ} {m : Array} {t : Tree} (st : Stored m t)
    (ht : Valid n t) (next : n < 2*cap) (hc : cap ≤ 7859) (key : ℕ) :
    let e : Entry := ⟨key,n+1⟩
    Verified n m t e (run 32 m (root t) e) :=
  dictionary st ht (by omega) key

/-- Even with no spare slots a successful lookup can be made without
touching the candidate insertion index. -/
theorem hit_at_capacity {n : ℕ} {m : Array} {t : Tree} {key : ℕ} {x : Entry}
    (st : Stored m t) (ht : Valid n t) (hn : n ≤ 15718) (hit : lookup t key = some x) :
    let u := run 32 m (root t) ⟨key,n+1⟩
    u.owner = x.id ∧ u.result = (root t,m) ∧ u.visits = 0 ∧ u.turns = 0 := by
  have := ht.max_height hn
  exact (run_correct (e := ⟨key,n+1⟩) (fuel := 32) ht st rfl (by omega)).hit st hit

def probes (u : Run) (e : Entry) := u.moves.length + if u.owner = e.id then 0 else 1

theorem Verified.probes_eq {n : ℕ} {m : Array} {t : Tree} {u : Run} {e : Entry}
    (h : Verified n m t e u) : probes u e = comparisons t e.key := by
  rw [probes,h.matchesRun.moves,List.length_map,comparisons]
  cases old : lookup t e.key with
  | none =>
    have eq : u.owner = e.id := by
      by_cases eq : u.owner = e.id
      · exact eq
      · exact (h.reused.mp eq old).elim
    rw [if_pos eq,bonus]
  | some x =>
    have ne : u.owner ≠ e.id := h.reused.mpr (by rw [old];simp)
    rw [if_neg ne,bonus]

theorem Verified.cost {n k : ℕ} {m : Array} {t : Tree} {u : Run} {e : Entry}
    (h : Verified n m t e u) (bound : height t ≤ k) (cmp push pop turn : ℕ) :
    cmp * probes u e + push * (stack u.moves).length + pop * u.visits + turn * u.turns ≤
      (cmp + push + pop) * k + turn * 2 := by
  rw [h.probes_eq,stack_size,h.matchesRun.moves,List.length_map,
    h.matchesRun.same.visits,h.matchesRun.same.turns]
  exact (budget_of_height bound e).cost ..

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Links
