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
