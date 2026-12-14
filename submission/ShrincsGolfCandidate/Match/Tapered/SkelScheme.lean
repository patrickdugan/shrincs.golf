import ShrincsGolfCandidate.Match.Tapered.SkelParams

/-! Single-block oracle addresses for the tapered graph. The low byte is
reserved for domain separation from the legacy constructors. Chain addresses
name children, so a ring node shared by two parents has exactly one chain. -/

namespace ShrincsGolfCandidate.Match.Tapered

abbrev Node := BitVec 129
abbrev Pos := Fin positions
abbrev Block := BitVec 512
abbrev Answer := BitVec 256
abbrev Seed := BitVec 128

structure RingHeader where
  ctr : Fin (2 ^ 24)
  scan : Fin 4
  layer : Fin 64
  domain : Fin 256
  deriving DecidableEq

def packHeader4 (h : RingHeader) : Nat :=
  h.ctr.val + 2^24 * (h.scan.val + 4 * (h.layer.val + 64 * h.domain.val))

theorem packHeader4_injective {a b : RingHeader} (h : packHeader4 a = packHeader4 b) :
    a = b := by
  cases a; cases b; simp only [packHeader4] at h
  congr 1 <;> apply Fin.ext <;> omega

theorem domain_disjoint_legacy4 {a b : RingHeader} (ha : a.domain.val = 64)
    (hb : b.domain.val < 64) : packHeader4 a ≠ packHeader4 b := by
  intro e
  cases packHeader4_injective e
  omega

/-- Opcode 0 is a row merge, 1 an incoming chain, 2 a private chain,
3 a terminal hash and 4 a pair of private chain seeds. -/
structure Site where
  pos : Pos
  layer : Nat
  idx : Nat
  op : Nat
  step : Nat
  deriving DecidableEq

def Site.Valid (s : Site) : Prop :=
  s.layer ≤ 49 ∧ s.idx < RING_M ∧ s.op ≤ 4 ∧ s.step < 6

def Site.addr (s : Site) : Nat :=
  s.layer + 64 * (s.idx + 4096 * (s.op + 8 * (s.step + 8 * s.pos.val)))

theorem addr_lt (s : Site) (hs : s.Valid) : s.addr < 2^61 := by
  have hp : s.pos.val < 2^37 := Nat.lt_trans s.pos.isLt (by decide)
  unfold Site.addr
  unfold Site.Valid RING_M at hs
  omega

theorem addr_inj {s t : Site} (hs : s.Valid) (ht : t.Valid) (h : s.addr = t.addr) :
    s = t := by
  cases s; cases t
  simp only [Site.Valid, Site.addr, RING_M] at hs ht h
  congr 1
  · apply Fin.ext; omega
  all_goals omega

def blockNum (s : Site) (a b : Node) : Nat :=
  64 + 256 * (s.addr + 2^64 * (a.toNat + 2^129 * b.toNat))

def wire (s : Site) (a b : Node) : Block := BitVec.ofNat 512 (blockNum s a b)

theorem wire_exact {s : Site} (hs : s.Valid) (a b : Node) :
    (wire s a b).toNat = blockNum s a b := by
  rw [wire, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := addr_lt s hs
  have := a.isLt
  have := b.isLt
  unfold blockNum
  omega

theorem wire_tag (s : Site) (a b : Node) : (wire s a b).toNat % 256 = 64 := by
  rw [wire, BitVec.toNat_ofNat]
  unfold blockNum
  omega

theorem wire_inj {s t : Site} {a b c d : Node} (hs : s.Valid) (ht : t.Valid)
    (h : wire s a b = wire t c d) : s = t ∧ a = c ∧ b = d := by
  have e := congrArg BitVec.toNat h
  rw [wire_exact hs, wire_exact ht] at e
  have := addr_lt s hs
  have := addr_lt t ht
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  unfold blockNum at e
  exact ⟨addr_inj hs ht (by omega), BitVec.eq_of_toNat_eq (by omega),
    BitVec.eq_of_toNat_eq (by omega)⟩


abbrev Salt := Fin (2^SALT_BITS)
abbrev Scan := Fin (2^SCAN_BITS)
abbrev Trial := Fin (2^CAP_POW)
abbrev SaltRest := Fin (2^(SALT_BITS - SCAN_BITS))
abbrev Nonce := SaltRest × Scan

/-- Bits 24 and 25 of the cyclic 97-bit message counter label the scan.
The initial counter is uniform, so a search may start partway through
a scan. Over the full cap each scan receives exactly 2^24 trials. -/
def splitSalt (r : Salt) : Nonce :=
  (⟨r.val % 2^24 + 2^24 * (r.val / 2^26), by
      have := r.isLt
      simp only [SALT_BITS,SCAN_BITS] at *
      omega⟩,
   ⟨r.val / 2^24 % 2^SCAN_BITS,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

def trialNonce (r : Salt) (i : Trial) : Nonce :=
  splitSalt ⟨(r.val + i.val) % 2^SALT_BITS,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def nonceNum (r : Nonce) : Nat :=
  r.1.val % 2^24 + 2^24 * r.2.val + 2^26 * (r.1.val / 2^24)

theorem nonce_lt (r : Nonce) : nonceNum r < 2^97 := by
  have h := r.1.isLt
  have h' := r.2.isLt
  simp only [nonceNum,SALT_BITS,SCAN_BITS] at *
  omega

theorem nonce_split (r : Salt) : nonceNum (splitSalt r) = r.val := by
  simp only [nonceNum,splitSalt,SCAN_BITS]
  omega

theorem nonce_inj {r s : Nonce} (e : nonceNum r = nonceNum s) : r = s := by
  have h := r.2.isLt
  have h' := s.2.isLt
  simp only [nonceNum,SCAN_BITS] at *
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem trial_number (r : Salt) (i : Trial) :
    nonceNum (trialNonce r i) = (r.val + i.val) % 2^SALT_BITS :=
  nonce_split _

theorem trialNonce_inj (r : Salt) {i j : Trial} (h : trialNonce r i = trialNonce r j) : i = j := by
  have he := congrArg nonceNum h
  have hi := i.isLt
  have hj := j.isLt
  simp only [trial_number,SALT_BITS,CAP_POW] at *
  apply Fin.ext
  omega

def msgBlock (r : Nonce) (msg : BitVec 256) : Block :=
  BitVec.ofNat 512 (3 + 2^64 * (nonceNum r + 2^128 * msg.toNat))

theorem msgBlock_exact (r : Nonce) (m : BitVec 256) :
    (msgBlock r m).toNat = 3 + 2^64 * (nonceNum r + 2^128 * m.toNat) := by
  rw [msgBlock, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := nonce_lt r
  have := m.isLt
  omega

theorem msgBlock_inj {r s : Nonce} {m n : BitVec 256} (h : msgBlock r m = msgBlock s n) :
    r = s ∧ m = n := by
  have e := congrArg BitVec.toNat h
  rw [msgBlock_exact, msgBlock_exact] at e
  have hr := nonce_lt r
  have hs := nonce_lt s
  have eq : nonceNum r = nonceNum s := by omega
  refine ⟨?_, BitVec.eq_of_toNat_eq (by omega)⟩
  exact nonce_inj eq

theorem msgBlock_disjoint (r : Nonce) (m : BitVec 256) (s : Site) (a b : Node) :
    msgBlock r m ≠ wire s a b := by
  intro h
  have hw := wire_tag s a b
  rw [← h, msgBlock_exact] at hw
  omega

end ShrincsGolfCandidate.Match.Tapered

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

/-! Deterministic evaluation and exact compression accounting for the
one-block FTS programs. The laws here are instantiated by evalWithAnswerFn
and compBlocks in the contest adapter. -/
namespace ShrincsGolfCandidate.Match.Tapered
set_option autoImplicit false
set_option Elab.async false
variable {M : Type → Type} [Monad M] {ask : Block → M Answer}

structure Run (ask : Block → M Answer) where
  out : {α : Type} → M α → α
  charge : {α : Type} → M α → Nat
  out_pure : ∀ {α : Type} (x : α), out (pure x) = x
  out_bind : ∀ {α β : Type} (x : M α) (f : α → M β), out (x >>= f) = out (f (out x))
  charge_pure : ∀ {α : Type} (x : α), charge (pure x) = 0
  charge_bind : ∀ {α β : Type} (x : M α) (f : α → M β),
    charge (x >>= f) = charge x + charge (f (out x))
  one : ∀ b, charge (ask b) = 1

namespace Run
variable (u : Run ask)

theorem table_at {α : Type} [Inhabited α] (f : Nat → M α) {n i : Nat} (hi : i < n) :
    u.out (table f n) i = u.out (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [table, u.out_bind, u.out_pure]
    split
    · subst i; rfl
    · exact ih (by omega)

theorem table_charge {α : Type} [Inhabited α] {f : Nat → M α} {k : Nat}
    (h : ∀ i, u.charge (f i) = k) (n : Nat) : u.charge (table f n) = n * k := by
  induction n with
  | zero => simp only [table, u.charge_pure, Nat.zero_mul]
  | succ n ih => simp only [table, u.charge_bind, u.charge_pure, h, ih, Nat.succ_mul, Nat.add_zero]

theorem walk_charge (s : Site) (n st : Nat) (x : Node) :
    u.charge (walk ask s n st x) = n := by
  induction n generalizing st x with
  | zero => exact u.charge_pure _
  | succ n ih =>
    rw [walk, u.charge_bind, u.one, ih, Nat.add_comm]

theorem save_charge (s : Site) (e : Fin 7) (x : Node) :
    u.charge (save ask s e x) = 6 := by
  simp only [save, u.charge_bind, u.charge_pure, u.walk_charge]
  omega

theorem walk_split (s : Site) (n k st : Nat) (x : Node) :
    u.out (walk ask s k (st+n) (u.out (walk ask s n st x))) =
    u.out (walk ask s (n+k) st x) := by
  induction n generalizing st x with
  | zero => simp only [walk, u.out_pure, Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    rw [Nat.succ_add, walk, u.out_bind, walk, u.out_bind,
      show st + (n+1) = st+1+n by omega]
    exact ih _ _

theorem endpoint (s : Site) (e : Fin 7) (x : Node) :
    (u.out (save ask s e x)).endpoint = u.out (walk ask s 6 0 x) := by
  simp only [save, u.out_bind, u.out_pure]
  have h := u.walk_split s (6-e.val) e.val 0 x
  rw [Nat.zero_add, show 6-e.val+e.val = 6 by omega] at h
  exact h

theorem resume (s : Site) (e : Fin 7) (x : Node) :
    u.out (walk ask s e.val (6-e.val) (u.out (save ask s e x)).cut) =
      (u.out (save ask s e x)).endpoint := by
  simp only [save, u.out_bind, u.out_pure]

def buildCost : Nat → Nat
  | 0 => (RING_M+1)/2 + RING_M * 7
  | n+1 => buildCost n + (width (48-n+1) * 6 + width (48-n))

theorem rounds_charge (r : Route) (seed : Seed) (n : Nat) :
    u.charge (ftsRoundsM ask r seed n) = buildCost n := by
  induction n with
  | zero =>
    have hp : ∀ j, u.charge (pairSeed ask r seed j) = 1 := fun _ => u.one _
    have hb : ∀ (p : Nat → Answer) i, u.charge (bottomCell ask r p i) = 7 := by
      intros; simp only [bottomCell, u.charge_bind, u.save_charge, u.one, u.charge_pure]
    simp only [ftsRoundsM, u.charge_bind, u.charge_pure, u.table_charge hp,
      u.table_charge (hb _), Nat.add_zero, Nat.mul_one, buildCost]
  | succ n ih =>
    have ha : ∀ (p : Nat → Saved) i, u.charge (parentCell ask r (48-n) p i) = 1 := by
      intros; simp only [parentCell, u.charge_bind, u.one, u.charge_pure]
    simp only [ftsRoundsM, u.charge_bind, u.charge_pure, ih,
      u.table_charge (ha _), Nat.add_zero, Nat.mul_one, buildCost]
    rw [u.table_charge (fun i => u.save_charge _ _ _)]

theorem sign_charge (r : Route) (seed : Seed) :
    u.charge (ftsSignM ask r seed) = FTS_BUILD := by
  rw [ftsSignM, u.charge_bind, u.charge_pure, Nat.add_zero, u.rounds_charge]
  decide +kernel

theorem verify_rounds_charge (r : Route) (o : Opening) (n : Nat) :
    u.charge (ftsVerifyRoundsM ask r o n) = 1 + 7*n + depthSum r.depth n := by
  induction n with
  | zero =>
    simp only [ftsVerifyRoundsM, u.charge_bind, u.walk_charge, u.one, u.charge_pure, depthSum]
    omega
  | succ n ih =>
    simp only [ftsVerifyRoundsM, u.charge_bind, u.walk_charge, u.one, u.charge_pure, ih, depthSum]
    omega

theorem verify_charge (r : Route) (o : Opening) (other : Node) :
    u.charge (ftsVerifyM ask r o other) = FTS_VERIFY := by
  rw [ftsVerifyM, u.charge_bind, u.charge_pure, u.verify_rounds_charge, r.total]
  decide

private theorem bottom_correct (r : Route) (prf : Nat → Answer) (i : Nat)
    (o : Opening) (hi : i = r.index 49)
    (hc : o.privateCut = (u.out (bottomCell ask r prf i)).cut) :
    u.out (ftsVerifyRoundsM ask r o 0) = (u.out (bottomCell ask r prf i)).endpoint := by
  subst i
  simp only [ftsVerifyRoundsM, u.out_bind, u.out_pure, hc, bottomCell, u.resume]

private theorem step_correct (r : Route) (o : Opening) (n : Nat) (cells : Nat → Saved)
    (ends : Nat → Saved)
    (he : ∀ i, i < width (48-n+1) → ends i =
      u.out (save ask (incoming r (48-n+1) i) (r.depth (48-n)) (cells i).endpoint))
    (hc : o.edge (48-n) = (ends (r.sibling (48-n))).cut)
    (ih : u.out (ftsVerifyRoundsM ask r o n) = (cells (r.index (48-n+1))).endpoint) :
    u.out (ftsVerifyRoundsM ask r o (n+1)) =
      (u.out (parentCell ask r (48-n) ends (r.index (48-n)))).endpoint := by
  let l := 48-n
  have ha : u.out (walk ask (incoming r (l+1) (r.index (l+1))) 6 0
      (cells (r.index (l+1))).endpoint) = (ends (r.index (l+1))).endpoint := by
    rw [he _ (r.index_lt _), u.endpoint]
  have hb : u.out (walk ask (incoming r (l+1) (r.sibling l)) (r.depth l).val
      (6-(r.depth l).val) (o.edge l)) = (ends (r.sibling l)).endpoint := by
    rw [hc, he _ (r.sibling_lt _), u.resume]
  have hp : orient (r.branch l) (ends (r.index (l+1))).endpoint (ends (r.sibling l)).endpoint =
      ((ends (child l (r.index l) false)).endpoint, (ends (child l (r.index l) true)).endpoint) := by
    rw [Route.index, Route.sibling]
    cases r.branch l <;> rfl
  simp only [ftsVerifyRoundsM, parentCell, u.out_bind, u.out_pure, ih]
  rw [ha, hb, hp]

/-- The first n upward steps only inspect the bottom cut and those n sibling
cuts. Later steps may add entries without changing any earlier result. -/
theorem rounds_correct (r : Route) (seed : Seed) (n : Nat) (hn : n ≤ 49)
    (o : Opening) (hc : o.privateCut = (u.out (ftsRoundsM ask r seed n)).proof.privateCut)
    (he : ∀ j, 49-n ≤ j → o.edge j = (u.out (ftsRoundsM ask r seed n)).proof.edge j) :
    u.out (ftsVerifyRoundsM ask r o n) =
      ((u.out (ftsRoundsM ask r seed n)).cells (r.index (49-n))).endpoint := by
  induction n generalizing o with
  | zero =>
    have hl : r.index 49 < RING_M := r.index_lt 49
    simp only [ftsRoundsM, u.out_bind, u.out_pure, Nat.sub_zero, u.table_at _ hl] at hc ⊢
    exact u.bottom_correct r _ _ o rfl hc
  | succ n ih =>
    have ht := he (48-n) (by omega)
    have hl := r.index_lt (48-n)
    simp only [ftsRoundsM, u.out_bind, u.out_pure, if_true, show 49-(n+1) = 48-n by omega,
      u.table_at _ hl] at hc he ht ⊢
    refine u.step_correct r o n (u.out (ftsRoundsM ask r seed n)).cells _ (fun i hi =>
      u.table_at _ hi) ht ?_
    rw [show 48-n+1 = 49-n by omega]
    refine ih (by omega) o hc ?_
    intro j hj
    rw [he j (by omega), if_neg (by omega)]

theorem verify_sign (r : Route) (seed : Seed) :
    let sg := u.out (ftsSignM ask r seed)
    u.out (ftsVerifyM ask r sg.proof sg.other) = sg.roots := by
  have h := u.rounds_correct r seed 49 (by decide)
    (u.out (ftsRoundsM ask r seed 49)).proof rfl (fun _ _ => rfl)
  simp only [ftsSignM, ftsVerifyM, u.out_bind, u.out_pure, h]
  rw [show 49-49 = 0 by decide, Route.index]
  cases r.root <;> rfl

/-- The salt search can change all route bits and depths. Only the position
and secret seed determine the commitments. -/
theorem same_row (r t : Route) (hp : r.pos = t.pos) (seed : Seed) (n : Nat)
    (hn : n ≤ 49) (i : Nat) (hi : i < width (49-n)) :
    ((u.out (ftsRoundsM ask r seed n)).cells i).endpoint =
      ((u.out (ftsRoundsM ask t seed n)).cells i).endpoint := by
  induction n generalizing i with
  | zero =>
    have hi' : i < RING_M := hi
    have hseed : pairSeed ask r seed = pairSeed ask t seed := by
      funext j; simp only [pairSeed, seeds, hp]
    simp only [ftsRoundsM, u.out_bind, u.out_pure, u.table_at _ hi', bottomCell,
      u.endpoint, terminal, bottom, hseed, hp]
  | succ n ih =>
    have e : 49-(n+1) = 48-n := by omega
    rw [e] at hi
    have he : ∀ j, j < width (48-n+1) →
        (u.out (save ask (incoming r (48-n+1) j) (r.depth (48-n))
          ((u.out (ftsRoundsM ask r seed n)).cells j).endpoint)).endpoint =
        (u.out (save ask (incoming t (48-n+1) j) (t.depth (48-n))
          ((u.out (ftsRoundsM ask t seed n)).cells j).endpoint)).endpoint := by
      intro j hj
      rw [show 48-n+1 = 49-n by omega] at hj
      rw [u.endpoint, u.endpoint, ih (by omega) _ hj]
      simp only [incoming, hp]
    simp only [ftsRoundsM, u.out_bind, u.out_pure, u.table_at _ hi, parentCell,
      u.table_at _ (child_lt hi false), u.table_at _ (child_lt hi true),
      he _ (child_lt hi false), he _ (child_lt hi true), merge, hp]

theorem same_roots (r t : Route) (hp : r.pos = t.pos) (seed : Seed) :
    (u.out (ftsSignM ask r seed)).roots = (u.out (ftsSignM ask t seed)).roots := by
  simp only [ftsSignM, u.out_bind, u.out_pure]
  rw [u.same_row r t hp seed 49 (by decide) 0 (by decide),
      u.same_row r t hp seed 49 (by decide) 1 (by decide)]

end Run

/-- The private cut permits the guard alphabet. Every other cut fits
the ordinary chain alphabet, even for depth zero or six. -/
def Signed.Encodable (s : Signed) : Prop :=
  s.other.toNat < merkleRadix ∧ s.proof.privateCut.toNat < guardRadix ∧
    ∀ j, j < 49 → (s.proof.edge j).toNat < chainRadix

theorem reduce_lt {k : Nat} (hk : 0 < k) (x : Answer) : (reduce k x).toNat < k := by
  rw [reduce, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hk)

namespace Run
variable (u : Run ask)

theorem cut_lt {k : Nat} (s : Site) (h1 : chainRadix ≤ k)
    (h2 : s.op = 2 → guardRadix ≤ k) (e : Fin 7) (x : Node) (hx : x.toNat < k) :
    (u.out (save ask s e x)).cut.toNat < k := by
  simp only [save, u.out_bind, u.out_pure]
  generalize (6-e.val) = n
  generalize 0 = st
  induction n generalizing st x with
  | zero => simpa only [walk, u.out_pure] using hx
  | succ n ih =>
    rw [walk, u.out_bind]
    apply ih
    split
    · rename_i h
      exact Nat.lt_of_lt_of_le (reduce_lt (by decide : 0 < guardRadix) _) (h2 h.1)
    · exact Nat.lt_of_lt_of_le (reduce_lt (by decide : 0 < chainRadix) _) h1

def Row.Fits (row : Row) (n : Nat) : Prop :=
  (∀ i, i < width (49-n) → (row.cells i).endpoint.toNat <
    (if n = 49 then merkleRadix else chainRadix)) ∧
  row.proof.privateCut.toNat < guardRadix ∧
  ∀ j, (row.proof.edge j).toNat < chainRadix

theorem row_fits (r : Route) (seed : Seed) (n : Nat) (hn : n ≤ 49) :
    Row.Fits (u.out (ftsRoundsM ask r seed n)) n := by
  induction n with
  | zero =>
    have hi : r.index 49 < RING_M := r.index_lt 49
    simp only [Row.Fits, ftsRoundsM, u.out_bind, u.out_pure, u.table_at _ hi, bottomCell]
    refine ⟨?_, ?_, fun _ => by decide⟩
    · intro i h
      have hl : i < RING_M := h
      simp only [u.table_at _ hl, bottomCell, u.out_bind, u.out_pure]
      exact reduce_lt (by decide : 0 < chainRadix) _
    · refine u.cut_lt _ (by decide) (fun _ => Nat.le_refl _) _ _ ?_
      rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le
        (BitVec.isLt _) (by decide : 2^128 ≤ guardRadix))
  | succ n ih =>
    obtain ⟨hi, hp, he⟩ := ih (by omega)
    have eq : 49-(n+1) = 48-n := by omega
    simp only [Row.Fits, ftsRoundsM, u.out_bind, u.out_pure, eq]
    refine ⟨?_, hp, ?_⟩
    · intro i h
      simp only [u.table_at _ h, parentCell, u.out_bind, u.out_pure]
      simp only [show 48-n = 0 ↔ n+1 = 49 by omega]
      apply reduce_lt
      split <;> decide
    · intro j
      split
      · rw [u.table_at _ (r.sibling_lt _)]
        apply u.cut_lt _ (Nat.le_refl _) (by simp [incoming])
        have h := r.sibling_lt (48-n)
        rw [show 48-n+1 = 49-n by omega] at h
        simpa only [if_neg (by omega : n ≠ 49)] using hi _ h
      · exact he _

theorem sign_encodable (r : Route) (seed : Seed) :
    (u.out (ftsSignM ask r seed)).Encodable := by
  obtain ⟨hi, hp, he⟩ := u.row_fits r seed 49 (by decide)
  simp only [ftsSignM, u.out_bind, u.out_pure, Signed.Encodable]
  exact ⟨hi _ (by cases r.root <;> decide), hp, fun j _ => he j⟩

end Run
end ShrincsGolfCandidate.Match.Tapered
