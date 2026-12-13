import ShrincsGolfCandidate.Match.Tapered.Bind2Wire

/-! Tapered Ring signing and verification over one-block queries. The table at
height i contains the endpoints of *incoming* chains of layer i. Each chain
is evaluated once, including when both parents request the same endpoint. -/
namespace ShrincsGolfCandidate.Match.Tapered
set_option autoImplicit false
set_option Elab.async false

/-- Coordinate of the right child relative to the left one. The prefix row
indices are dense. Their coordinates in the common ring have a larger stride. -/
def X (l : Nat) : Nat :=
  if l < 10 then 2^(9-l) else 1102^(l-9) % RING_M

def width (l : Nat) : Nat := if l ≤ 10 then 2^(l+1) else RING_M
def coord (l i : Nat) : Nat := i * 2^(10-l)
def child (l i : Nat) (b : Bool) : Nat :=
  if l < 10 then 2*i + b.toNat else (i + b.toNat * X l) % RING_M

theorem child_lt {l i : Nat} (hi : i < width l) (b : Bool) :
    child l i b < width (l+1) := by
  unfold child
  split
  · rename_i h
    rw [width, if_pos (by omega), Nat.pow_succ]
    rw [width, if_pos (by omega)] at hi
    cases b <;> simp <;> omega
  · rw [width, if_neg (by omega)]
    exact Nat.mod_lt _ (by decide)

theorem seam : width 10 = 2048 ∧ width 11 = 2203 ∧ X 9 = 1 ∧ X 10 = 1102 ∧
    (List.range 48).all (fun i => 2 * X (i+1) % RING_M == X i) = true := by decide +kernel

theorem coord_step (l i : Nat) (b : Bool) :
    coord (l+1) (child l i b) % RING_M = (coord l i + b.toNat * X l) % RING_M := by
  by_cases hl : l < 10
  · simp only [child, coord, X, if_pos hl]
    rw [show 10 - (l+1) = 9-l by omega, show 10-l = 9-l+1 by omega,
      Nat.pow_succ, Nat.add_mul, Nat.mul_assoc 2, Nat.mul_comm 2, Nat.mul_assoc,
      Nat.mul_comm (2^(9-l))]
  · simp [child, coord, hl, show 10-l = 0 by omega, show 10-(l+1) = 0 by omega]

/-- The digest decoder must establish the ten block sums. The total is the
only property needed for the verification compression count. -/
def depthSum (d : Nat → Fin 7) : Nat → Nat
  | 0 => (d 49).val
  | n+1 => depthSum d n + (d (48-n)).val

structure Route where
  pos : Pos
  root : Bool
  branch : Nat → Bool
  depth : Nat → Fin 7
  total : depthSum depth 49 = 120

def Route.index (r : Route) : Nat → Nat
  | 0 => r.root.toNat
  | l+1 => child l (r.index l) (r.branch l)

theorem Route.index_lt (r : Route) : ∀ l, r.index l < width l
  | 0 => by rw [Route.index]; cases r.root <;> decide
  | l+1 => by rw [Route.index]; exact child_lt (r.index_lt l) _

def Route.sibling (r : Route) (l : Nat) : Nat := child l (r.index l) (!r.branch l)

theorem Route.sibling_lt (r : Route) (l : Nat) : r.sibling l < width (l+1) :=
  child_lt (r.index_lt l) _

/-- Reply reduction in the chain and Merkle alphabets. -/
def reduce (radix : Nat) (x : Answer) : Node := BitVec.ofNat 129 (x.toNat % radix)
def chainStep (site : Site) (st : Nat) (x : Node) : Block :=
  wire {site with step := st} x 0

def terminal (r : Route) (i : Nat) : Site := ⟨r.pos,49,i,2,0⟩
def incoming (r : Route) (l i : Nat) : Site := ⟨r.pos,l,i,1,0⟩
def merge (r : Route) (l i : Nat) : Site := ⟨r.pos,l,i,0,0⟩
def bottom (r : Route) (i : Nat) : Site := ⟨r.pos,49,i,3,0⟩
def seeds (r : Route) (j : Nat) : Site := ⟨r.pos,49,j,4,0⟩

/-- The cut is the value sent if this is an off-path child. -/
structure Saved where
  endpoint : Node
  cut : Node
  deriving Inhabited

structure Opening where
  privateCut : Node
  edge : Nat → Node

structure Row where
  cells : Nat → Saved
  proof : Opening

structure Signed where
  roots : Node × Node
  other : Node
  proof : Opening

def orient (b : Bool) (x y : Node) : Node × Node := if b then (y,x) else (x,y)

variable {M : Type → Type} [Monad M] (ask : Block → M Answer)

/-- Materialize each table entry exactly once. The default is never used at
a reachable address. -/
def table {α : Type} [Inhabited α] (f : Nat → M α) : Nat → M (Nat → α)
  | 0 => pure (fun _ => default)
  | k+1 => do
    let t ← table f k
    let x ← f k
    pure (fun j => if j = k then x else t j)

def walk (s : Site) : Nat → Nat → Node → M Node
  | 0, _, x => pure x
  | n+1, st, x => do
    let y ← ask (chainStep s st x)
    let radix := if s.op = 2 ∧ st = 0 then guardRadix else chainRadix
    walk s n (st+1) (reduce radix y)

def save (s : Site) (e : Fin 7) (x : Node) : M Saved := do
  let cut ← walk ask s (6-e.val) 0 x
  let last ← walk ask s e.val (6-e.val) cut
  pure ⟨last, cut⟩

def pairSeed (r : Route) (seed : Seed) (j : Nat) : M Answer :=
  ask (wire (seeds r j) (seed.setWidth 129) 0)

def bottomCell (r : Route) (prf : Nat → Answer) (i : Nat) : M Saved := do
  let val := ((prf (i/2)).extractLsb' (128*(i%2)) 128).setWidth 129
  let c ← save ask (terminal r i) (r.depth 49) val
  let h ← ask (wire (bottom r i) c.endpoint 0)
  pure ⟨reduce chainRadix h, c.cut⟩

def parentCell (r : Route) (l : Nat) (below : Nat → Saved) (i : Nat) : M Saved := do
  let a := below (child l i false)
  let b := below (child l i true)
  let h ← ask (wire (merge r l i) a.endpoint b.endpoint)
  pure ⟨reduce (if l = 0 then merkleRadix else chainRadix) h, 0⟩

/-- Each row first has its unchained node values. Then the parent row
computes the shared incoming endpoints and uses them for all merges. -/
def ftsRoundsM (r : Route) (seed : Seed) : Nat → M Row
  | 0 => do
    let prf ← table (pairSeed ask r seed) ((RING_M+1)/2)
    let bot ← table (bottomCell ask r prf) RING_M
    pure ⟨bot, ⟨(bot (r.index 49)).cut, fun _ => 0⟩⟩
  | n+1 => do
    let l := 48-n
    let row ← ftsRoundsM r seed n
    let ends ← table (fun i => save ask (incoming r (l+1) i) (r.depth l)
      (row.cells i).endpoint) (width (l+1))
    let above ← table (parentCell ask r l ends) (width l)
    pure ⟨above, ⟨row.proof.privateCut, fun j =>
      if j = l then (ends (r.sibling l)).cut else row.proof.edge j⟩⟩

def ftsSignM (r : Route) (seed : Seed) : M Signed := do
  let row ← ftsRoundsM ask r seed 49
  pure ⟨((row.cells 0).endpoint, (row.cells 1).endpoint),
    (row.cells (!r.root).toNat).endpoint, row.proof⟩

def ftsVerifyRoundsM (r : Route) (o : Opening) : Nat → M Node
  | 0 => do
    let x ← walk ask (terminal r (r.index 49)) (r.depth 49).val (6-(r.depth 49).val) o.privateCut
    let h ← ask (wire (bottom r (r.index 49)) x 0)
    pure (reduce chainRadix h)
  | n+1 => do
    let l := 48-n
    let x ← ftsVerifyRoundsM r o n
    let a ← walk ask (incoming r (l+1) (r.index (l+1))) 6 0 x
    let b ← walk ask (incoming r (l+1) (r.sibling l)) (r.depth l).val (6-(r.depth l).val) (o.edge l)
    let p := orient (r.branch l) a b
    let h ← ask (wire (merge r l (r.index l)) p.1 p.2)
    pure (reduce (if l = 0 then merkleRadix else chainRadix) h)

def ftsVerifyM (r : Route) (o : Opening) (other : Node) : M (Node × Node) := do
  let x ← ftsVerifyRoundsM ask r o 49
  pure (orient r.root x other)

end ShrincsGolfCandidate.Match.Tapered

namespace ShrincsGolfCandidate.Match.Tapered
namespace Route

/-- Lexicographic order, with the leftmost coordinate compared first. -/
def words : Nat → Nat → List (List (Fin 7))
  | 0, t => if t = 0 then [[]] else []
  | n+1, t => (List.finRange 7).flatMap fun d =>
    if d.val ≤ t then (words n (t-d.val)).map (d :: ·) else []

theorem word_spec {n t : Nat} {w : List (Fin 7)} :
    w ∈ words n t ↔ w.length = n ∧ (w.map Fin.val).sum = t := by
  induction n generalizing t w with
  | zero =>
    rw [words]
    cases w <;> split <;> simp_all <;> omega
  | succ n ih =>
    rw [words, List.mem_flatMap]
    constructor
    · rintro ⟨d, _, h⟩
      split at h
      · obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp h
        obtain ⟨hl,hs⟩ := ih.mp ht
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
      · contradiction
    · cases w with
      | nil => simp
      | cons d tail =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        rintro ⟨hl,hs⟩
        refine ⟨d, List.mem_finRange d, ?_⟩
        rw [if_pos (by omega)]
        exact List.mem_map.mpr ⟨tail, ih.mpr ⟨by omega, by omega⟩, rfl⟩

set_option maxRecDepth 10000 in
theorem word_count : (words 5 12).length = rankCount := by decide +kernel

def unrank (k : Fin rankCount) : List (Fin 7) :=
  (words 5 12)[k.val]'(by rw [word_count]; exact k.isLt)

theorem unrank_spec (k : Fin rankCount) :
    (unrank k).length = 5 ∧ ((unrank k).map Fin.val).sum = 12 :=
  word_spec.mp (List.getElem_mem _)

/-- Least significant base-1190 digit selects the first five layers. -/
def blocks : Nat → Nat → List (Fin 7)
  | 0, _ => []
  | n+1, z => unrank ⟨z % rankCount, Nat.mod_lt _ (by decide)⟩ ++ blocks n (z/rankCount)

theorem blocks_spec (n z : Nat) : (blocks n z).length = 5*n ∧
    ((blocks n z).map Fin.val).sum = 12*n := by
  induction n generalizing z with
  | zero => simp [blocks]
  | succ n ih =>
    simp only [blocks, List.length_append, List.map_append, List.sum_append,
      (unrank_spec _).1, (unrank_spec _).2, (ih _).1, (ih _).2]
    omega

private def segment (d : Nat → Fin 7) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => segment d (i+1) n + (d i).val

private theorem segment_list (xs : List (Fin 7)) (d : Nat → Fin 7) (i : Nat)
    (h : ∀ j, d (i+j) = xs.getD j 0) :
    segment d i xs.length = (xs.map Fin.val).sum := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    have hh : d i = a := by simpa using h 0
    rw [List.length_cons, segment, ih (i+1), hh, List.map_cons, List.sum_cons, Nat.add_comm]
    intro j
    rw [show i+1+j = i+(j+1) by omega, h, List.getD_cons_succ]

private theorem depthSum_eq (d : Nat → Fin 7) (n : Nat) (hn : n ≤ 49) :
    depthSum d n = segment d (49-n) (n+1) := by
  induction n with
  | zero => simp only [depthSum, segment, Nat.zero_add, Nat.sub_zero]
  | succ n ih =>
    rw [depthSum, segment, ih (by omega),
      show 49-(n+1)+1 = 49-n by omega, show 49-(n+1) = 48-n by omega]

def ofRank (p : Pos) (x : Fin routes) : Route where
  pos := p
  root := x.val.testBit 0
  branch i := (decide (i < 49) && x.val.testBit (i+1))
  depth i := (blocks 10 (x.val / 2^50)).getD i 0
  total := by
    let xs := blocks 10 (x.val / 2^50)
    rw [depthSum_eq _ _ (by decide)]
    change segment (fun i => xs.getD i 0) 0 50 = 120
    have hl : xs.length = 50 := (blocks_spec _ _).1
    rw [← hl, segment_list xs _ _ (by simp)]
    exact (blocks_spec _ _).2

theorem words_nodup (n t : Nat) : (words n t).Nodup := by
  induction n generalizing t with
  | zero => rw [words]; split <;> simp
  | succ n ih =>
    rw [words, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro d _
      split
      · rw [List.pairwise_map]
        apply List.Pairwise.imp _ (ih _)
        intro a b h e
        exact h (List.cons.inj e).2
      · exact .nil
    · apply List.Pairwise.imp _ (List.nodup_finRange 7)
      intro d f h x hx y hy e
      split at hx <;> try contradiction
      split at hy <;> try contradiction
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact h (List.cons.inj e).1

theorem unrank_inj {a b : Fin rankCount} (h : unrank a = unrank b) : a = b :=
  Fin.ext ((List.getElem_inj (words_nodup 5 12)).mp h)

theorem blocks_inj (n : Nat) {a b : Nat} (ha : a < rankCount^n) (hb : b < rankCount^n)
    (e : blocks n a = blocks n b) : a = b := by
  induction n generalizing a b with
  | zero => rw [Nat.pow_zero] at ha hb; omega
  | succ n ih =>
    rw [blocks, blocks] at e
    obtain ⟨he, hq⟩ := List.append_inj e (by rw [(unrank_spec _).1, (unrank_spec _).1])
    have hr := congrArg Fin.val (unrank_inj he)
    rw [Nat.pow_succ'] at ha hb
    have h := ih (Nat.div_lt_of_lt_mul ha) (Nat.div_lt_of_lt_mul hb) hq
    change a % rankCount = b % rankCount at hr
    calc
      a = a % rankCount + rankCount * (a / rankCount) := (Nat.mod_add_div _ _).symm
      _ = b := by rw [hr, h, Nat.mod_add_div]

/-- Even when routes reconverge at a ring node, the root bit, all 49
branch bits and the 50 depths recover the entire rank. -/
theorem ofRank_inj {p q : Pos} {a b : Fin routes} (e : ofRank p a = ofRank q b) :
    p = q ∧ a = b := by
  refine ⟨congrArg Route.pos e, Fin.ext ?_⟩
  have lo : a.val % 2^50 = b.val % 2^50 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    cases i with
    | zero => exact congrArg Route.root e
    | succ i =>
      have eb := congrArg (fun r => r.branch i) e
      simp only [ofRank] at eb
      by_cases h : i < 49
      · simpa only [decide_eq_true h, decide_eq_true (by omega : i+1 < 50)] using eb
      · simp only [decide_eq_false (by omega : ¬i+1 < 50), Bool.false_and]
  have hi : a.val / 2^50 = b.val / 2^50 := by
    apply blocks_inj 10 (Nat.div_lt_of_lt_mul a.isLt) (Nat.div_lt_of_lt_mul b.isLt)
    apply List.ext_getElem (by rw [(blocks_spec _ _).1, (blocks_spec _ _).1])
    intro i h k
    have hd := congrArg (fun r => r.depth i) e
    simpa only [ofRank, List.getD, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem k, Option.getD_some] using hd
  calc
    a.val = a.val % 2^50 + 2^50 * (a.val / 2^50) := (Nat.mod_add_div _ _).symm
    _ = b.val := by rw [lo, hi, Nat.mod_add_div]

end Route
end ShrincsGolfCandidate.Match.Tapered
