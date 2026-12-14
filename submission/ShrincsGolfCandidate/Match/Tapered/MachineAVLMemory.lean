import ShrincsGolfCandidate.Match.Tapered.MachineAVL
import ShrincsGolfCandidate.Match.Tapered.MachineQueueWorld
import ShrincsGolfCandidate.S2795.Machine.Base

/-!
# Signer dictionary memory

Local IDs address six-byte Link records in the sign image. The link fields,
roots and owners are individual halfwords. They may share an aligned
doubleword. The key arrays have different strides in the two dictionaries.
These lemmas concern memory representation, separate from the instruction
sequence that calls the dictionary algorithm.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Memory

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Links
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Halfword reads and writes -/

def addr (n : ℕ) : Word := BitVec.ofNat 64 n
def half (s : MachineState) (p : ℕ) := (s.getHalfword (addr p)).toNat
def word (s : MachineState) (p : ℕ) := (s.getMem (addr p)).toNat
def writeH (s : MachineState) (p x : ℕ) := s.setHalfword (addr p) (BitVec.ofNat 16 x)
def writeW (s : MachineState) (p x : ℕ) := s.setMem (addr p) (addr x)

structure Aligned (p w : ℕ) : Prop where
  mod : p % w = 0
  space : p + w ≤ 16777216

theorem Aligned.nat {p w : ℕ} (h : Aligned p w) : (addr p).toNat = p := by
  have := h.space
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Aligned.valid {p w : ℕ} (h : Aligned p w) : accessValid (addr p) w = true :=
  accessValid_of_nat _ _ (by rw [h.nat];exact h.space) (by rw [h.nat];exact h.mod)

theorem Aligned.floor {p w : ℕ} (h : Aligned p w) :
    (alignToDword (addr p)).toNat = p - p%8 := by rw [alignToDword_toNat,h.nat]

private theorem lens (w : Word) (v : BitVec 16) {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    extractHalfword (replaceHalfword w i v) j =
      if j = i then v else extractHalfword w j := by
  interval_cases i <;> interval_cases j <;>
    simp only [extractHalfword,replaceHalfword] <;>
    ext k hk <;> simp [BitVec.truncate,BitVec.zeroExtend] <;>
    interval_cases k <;> simp

theorem half_write {p q : ℕ} (s : MachineState) (hp : Aligned p 2) (hq : Aligned q 2)
    (v : ℕ) (hv : v < 2^16) :
    half (writeH s p v) q = if q = p then v else half s q := by
  have pm := hp.mod
  have qm := hq.mod
  simp only [half,writeH,MachineState.setHalfword,MachineState.getHalfword,
    byteOffset_eq,hp.nat,hq.nat]
  by_cases e : alignToDword (addr q) = alignToDword (addr p)
  · have hn := congrArg BitVec.toNat e
    rw [hp.floor,hq.floor] at hn
    rw [e,MachineState.getMem_setMem_eq,lens _ _ (by omega) (by omega)]
    by_cases eq : q = p
    · subst q;rw [if_pos rfl,if_pos rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]
    · rw [if_neg (by omega : q%8/2 ≠ p%8/2),if_neg eq]
  · rw [MachineState.getMem_setMem_ne e,if_neg (fun he => e (by rw [he]))]

theorem word_writeH {p q : ℕ} (s : MachineState) (v : ℕ)
    (hp : Aligned p 2) (hq : Aligned q 8) (ne : p+2 ≤ q ∨ q+8 ≤ p) :
    word (writeH s p v) q = word s q := by
  have := hq.mod
  have h : addr q ≠ alignToDword (addr p) := by
    rw [ne_eq,BitVec.toNat_eq,hq.nat,hp.floor];omega
  simp only [word,writeH,MachineState.setHalfword,MachineState.getMem_setMem_ne h]

theorem half_writeW {p q : ℕ} (s : MachineState) (v : ℕ)
    (hp : Aligned p 8) (hq : Aligned q 2) (ne : p+8 ≤ q ∨ q+2 ≤ p) :
    half (writeW s p v) q = half s q := by
  have := hp.mod
  have h : alignToDword (addr q) ≠ addr p := by
    rw [ne_eq,BitVec.toNat_eq,hp.nat,hq.floor];omega
  simp only [half,writeW,MachineState.getHalfword,MachineState.getMem_setMem_ne h]

theorem word_write {p q : ℕ} (s : MachineState) (hp : Aligned p 8) (hq : Aligned q 8)
    (v : ℕ) (hv : v < 2^64) :
    word (writeW s p v) q = if q = p then v else word s q := by
  by_cases e : q = p
  · subst q
    rw [if_pos rfl,word,writeW,MachineState.getMem_setMem_eq,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv]
  · have ne : addr q ≠ addr p := by rw [ne_eq,BitVec.toNat_eq,hq.nat,hp.nat];exact e
    rw [if_neg e,word,writeW,MachineState.getMem_setMem_ne ne];rfl

/-! ## Sign image layout -/

inductive Table where
  | seen (tree base : ℕ)
  | pairs

def Table.rootAt : Table → ℕ
  | .seen t _ => 3286416 + 2*t
  | .pairs => 9705616

def Table.links : Table → ℕ
  | .seen _ base => 9929624 + 6*(base-1)
  | .pairs => 9833624

def Table.keyAt : Table → ℕ → ℕ
  | .seen _ base,i => 3288464 + 24*(base-1+i)
  | .pairs,i => 9705624 + 8*i

def ownerAt (i : ℕ) := 9385616 + 2*i
def treeAt (t field : ℕ) := 2531704 + 112*t + 8*field

inductive Field where
  | low
  | high
  | height
  deriving DecidableEq

def Field.offset : Field → ℕ
  | .low => 0
  | .high => 2
  | .height => 4

def link (d : Table) (i : ℕ) (f : Field) := d.links + 6*i + f.offset

def pointer (d : Table) : Slot → ℕ
  | .initial => d.rootAt
  | .low j => link d j .low
  | .high j => link d j .high

def Layout (d : Table) (n : ℕ) : Prop :=
  n ≤ 15718 ∧ match d with
  | .seen t base => 2 ≤ t ∧ t < 1024 ∧ 2 ≤ base ∧ base + n ≤ 160000
  | .pairs => True

def Index (n i : ℕ) := 1 ≤ i ∧ i ≤ n

theorem Layout.shrink {d : Table} {n k : ℕ} (h : Layout d n) (le : k ≤ n) :
    Layout d k := by
  cases d <;> simp only [Layout,and_true] at * <;> omega

theorem tree_valid {t f : ℕ} (ht : t < 1024) (hf : f < 14) :
    Aligned (treeAt t f) 8 ∧ 2531704 ≤ treeAt t f ∧ treeAt t f + 8 ≤ 2646392 := by
  unfold treeAt
  exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

def Aux (p : ℕ) : Prop :=
  (3286416 ≤ p ∧ p+2 ≤ 3288464) ∨
  (9385616 ≤ p ∧ p+2 ≤ 9705618) ∨
  (9833624 ≤ p ∧ p+2 ≤ 10889624)

def Payload (p : ℕ) : Prop :=
  (3288464 ≤ p ∧ p+8 ≤ 7128464) ∨ (9705624 ≤ p ∧ p+8 ≤ 9833624)

theorem separated {p q : ℕ} (x : Aux p) (y : Payload q) :
    p+2 ≤ q ∨ q+8 ≤ p := by unfold Aux at x;unfold Payload at y;omega

theorem Layout.root {d : Table} {n : ℕ} (h : Layout d n) :
    Aligned d.rootAt 2 ∧ Aux d.rootAt ∧
      (d.rootAt + 2 ≤ 3288464 ∨ d.rootAt = 9705616) := by
  cases d with
  | pairs => exact ⟨⟨by decide,by decide⟩,Or.inr (Or.inl ⟨by decide,by decide⟩),Or.inr rfl⟩
  | seen t base =>
    simp only [Layout,Table.rootAt,Aux] at *
    exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem owner_valid {i : ℕ} (hi : i < 160000) :
    Aligned (ownerAt i) 2 ∧ Aux (ownerAt i) ∧
      9385616 ≤ ownerAt i ∧ ownerAt i + 2 ≤ 9705616 := by
  unfold Aux ownerAt
  exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩

theorem Layout.link_valid {d : Table} {n i : ℕ} (h : Layout d n) (hi : Index n i) (f : Field) :
    Aligned (link d i f) 2 ∧ Aux (link d i f) ∧
      9833624 ≤ link d i f ∧ link d i f + 2 ≤ 10889624 := by
  have a : f.offset % 2 = 0 ∧ f.offset ≤ 4 := by cases f <;> decide
  cases d <;> simp only [Layout,Index,link,Table.links,Aux] at * <;>
    exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩

theorem Layout.key {d : Table} {n i : ℕ} (h : Layout d n) (hi : Index n i) :
    Aligned (d.keyAt i) 8 ∧ Payload (d.keyAt i) := by
  cases d <;> simp only [Layout,Index,Table.keyAt,Payload] at * <;>
    exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem Layout.hiKey {base t n i : ℕ} (h : Layout (.seen t base) n) (hi : Index n i) :
    Aligned (Table.keyAt (.seen t base) i+8) 8 ∧ Payload (Table.keyAt (.seen t base) i+8) := by
  simp only [Layout,Index,Table.keyAt,Payload] at *
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem link_eq (d : Table) (i j : ℕ) (f g : Field) :
    link d i f = link d j g ↔ i = j ∧ f = g := by
  cases f <;> cases g <;> simp [link,Field.offset] <;> omega

theorem key_eq (d : Table) (i j : ℕ) : d.keyAt i = d.keyAt j ↔ i = j := by
  cases d <;> simp only [Table.keyAt] <;> omega

theorem owner_eq (i j : ℕ) : ownerAt i = ownerAt j ↔ i = j := by unfold ownerAt;omega

theorem layout_numbers :
    Table.rootAt .pairs = 0x942000 - 1904 ∧ Table.links .pairs = 0x961000 - 872 ∧
    Table.keyAt .pairs 0 = 0x942000 - 1896 ∧ treeAt 0 0 = 0x26a000 + 376 ∧
    Table.rootAt (.seen 0 1) = 0x322000 + 1424 ∧
    Table.links (.seen 0 1) = 0x978000 + 920 ∧
    Table.keyAt (.seen 0 1) 0 = 0x323000 - 624 := by decide

/-! ## Decoding and representation -/

def key (s : MachineState) (d : Table) (i : ℕ) :=
  match d with
  | .seen _ _ => word s (d.keyAt i) + word s (d.keyAt i + 8) * 2^64
  | .pairs => word s (d.keyAt i)

def read (s : MachineState) (d : Table) : Links.Array :=
  fun i => ⟨key s d i,half s (link d i .low),half s (link d i .high),half s (link d i .height)⟩

def Maps (s : MachineState) (d : Table) (n : ℕ) (m : Links.Array) :=
  ∀ i, Index n i → read s d i = m i

structure Rep (s : MachineState) (d : Table) (n : ℕ) (t : Tree) : Prop where
  layout : Layout d n
  valid : Valid n t
  head : half s d.rootAt = root t
  stored : Stored (read s d) t

theorem empty_rep {s : MachineState} {d : Table} (hd : Layout d 0)
    (h : half s d.rootAt = 0) : Rep s d 0 .nil :=
  ⟨hd,reset 0,h,trivial⟩

theorem Maps.stored {s : MachineState} {d : Table} {n : ℕ} {t : Tree} {m : Links.Array}
    (h : Maps s d n m) (st : Stored m t) (v : Valid n t) : Stored (read s d) t :=
  st.preserve fun x hx => h x.id (v.ids x hx)

theorem Rep.hit {s : MachineState} {d : Table} {n : ℕ} {t : Tree} {k : ℕ} {x : Entry}
    (h : Rep s d n t) (hx : lookup t k = some x) :
    Index n x.id ∧ key s d x.id = k ∧ x.id < 2^16 ∧
      accessValid (addr (d.keyAt x.id)) 8 = true := by
  obtain ⟨hm,eq⟩ := (lookup_iff h.valid.ordered _ _).mp hx
  have ix : Index n x.id := h.valid.ids _ hm
  have fit := h.stored.fits h.valid h.layout.1 hm
  exact ⟨ix,(h.stored.bounds h.valid _ hm).1.trans eq,fit.2.2.1,(h.layout.key ix).1.valid⟩

def Field.set (f : Field) (x : ℕ) (c : Cell) : Cell :=
  match f with
  | .low => { c with low := x }
  | .high => { c with high := x }
  | .height => { c with h := x }

theorem key_half {n i p v : ℕ} {d : Table} (s : MachineState) (h : Layout d n)
    (hi : Index n i) (hp : Aligned p 2) (a : Aux p) :
    key (writeH s p v) d i = key s d i := by
  have lo := h.key hi
  have wl := word_writeH s v hp lo.1 (separated a lo.2)
  cases d with
  | pairs => exact wl
  | seen t b =>
    have high := h.hiKey hi
    simp only [key,wl,word_writeH s v hp high.1 (separated a high.2)]

theorem read_half {n i p v : ℕ} {d : Table} (s : MachineState) (h : Layout d n)
    (hi : Index n i) (hp : Aligned p 2) (a : Aux p) (hv : v < 2^16) :
    read (writeH s p v) d i =
      ⟨key s d i,
       if link d i .low = p then v else half s (link d i .low),
       if link d i .high = p then v else half s (link d i .high),
       if link d i .height = p then v else half s (link d i .height)⟩ := by
  simp only [read,key_half s h hi hp a,
    half_write s hp (h.link_valid hi .low).1 v hv,
    half_write s hp (h.link_valid hi .high).1 v hv,
    half_write s hp (h.link_valid hi .height).1 v hv]

theorem read_other_half {n i p v : ℕ} {d : Table} (s : MachineState) (h : Layout d n)
    (hi : Index n i) (hp : Aligned p 2) (a : Aux p) (hv : v < 2^16)
    (ne : ∀ f, link d i f ≠ p) :
    read (writeH s p v) d i = read s d i := by
  rw [read_half s h hi hp a hv,if_neg (ne _),if_neg (ne _),if_neg (ne _)]
  rfl

theorem Maps.writeLink {s : MachineState} {d : Table} {n j v : ℕ} {m : Links.Array}
    (h : Maps s d n m) (hd : Layout d n) (hj : Index n j)
    (f : Field) (hv : v < 2^16) :
    Maps (writeH s (link d j f) v) d n (put m j (f.set v (m j))) := by
  intro i hi
  have q := hd.link_valid hj f
  by_cases eq : i = j
  · subst i
    rw [read_put,← h j hj,read_half s hd hj q.1 q.2.1 hv]
    cases f <;> simp [link_eq,Field.set,read]
  · rw [read_other eq,read_other_half s hd hi q.1 q.2.1 hv]
    · exact h i hi
    · intro g;rw [ne_eq,link_eq];exact fun he => eq he.1

theorem Maps.writeAux {s : MachineState} {d : Table} {n p v : ℕ} {m : Links.Array}
    (h : Maps s d n m) (hd : Layout d n) (hp : Aligned p 2)
    (a : Aux p) (hv : v < 2^16) (small : p < 9833624) :
    Maps (writeH s p v) d n m := by
  intro i hi
  refine (read_other_half s hd hi hp a hv ?_).trans (h i hi)
  intro f
  have := (hd.link_valid hi f).2.2.1
  omega

/-! ## Publishing a payload and initializing its local link -/

def keyWidth : Table → ℕ
  | .seen _ _ => 128
  | .pairs => 64

def writeKey (s : MachineState) (d : Table) (i v : ℕ) : MachineState :=
  match d with
  | .seen _ _ =>
    writeW (writeW s (d.keyAt i) (v%2^64)) (d.keyAt i+8) (v/2^64)
  | .pairs => writeW s (d.keyAt i) v

theorem half_writeKey {d : Table} {n i p : ℕ} (s : MachineState) (v : ℕ)
    (h : Layout d n) (hi : Index n i) (hp : Aligned p 2) (a : Aux p) :
    half (writeKey s d i v) p = half s p := by
  have lo := h.key hi
  have low := (separated a lo.2).symm
  cases d with
  | pairs => exact half_writeW _ _ lo.1 hp low
  | seen t b =>
    have high := h.hiKey hi
    simp only [writeKey,half_writeW _ _ high.1 hp (separated a high.2).symm,
      half_writeW _ _ lo.1 hp low]

theorem key_writeKey {d : Table} {n i j v : ℕ} (s : MachineState)
    (h : Layout d n) (hi : Index n i) (hj : Index n j) (hv : v < 2^keyWidth d) :
    key (writeKey s d j v) d i = if i = j then v else key s d i := by
  have wi := (h.key hi).1
  have wj := (h.key hj).1
  cases d with
  | pairs =>
    simp only [key,writeKey,word_write s wj wi v hv,key_eq]
  | seen t b =>
    have ai := (h.hiKey hi).1
    have aj := (h.hiKey hj).1
    have high : v/2^64 < 2^64 := by simp only [keyWidth] at hv;omega
    have low : v%2^64 < 2^64 := Nat.mod_lt _ (by decide)
    have p : Table.keyAt (.seen t b) i ≠ Table.keyAt (.seen t b) j+8 := by
      simp only [Table.keyAt];omega
    have q : Table.keyAt (.seen t b) i+8 ≠ Table.keyAt (.seen t b) j := by
      simp only [Table.keyAt];omega
    simp only [key,writeKey,word_write _ aj wi _ high,word_write _ aj ai _ high,
      word_write _ wj wi _ low,word_write _ wj ai _ low,if_neg p,if_neg q,
      Nat.add_right_cancel_iff,key_eq]
    by_cases e : i = j
    · rw [if_pos e,if_pos e,if_pos e];omega
    · rw [if_neg e,if_neg e,if_neg e]

theorem Maps.keyWrite {s : MachineState} {d : Table} {n j v : ℕ} {m : Links.Array}
    (h : Maps s d n m) (hd : Layout d n) (hj : Index n j) (hv : v < 2^keyWidth d) :
    Maps (writeKey s d j v) d n (put m j {m j with key := v}) := by
  intro i hi
  have keep (f : Field) := half_writeKey s v hd hj
    (hd.link_valid hi f).1 (hd.link_valid hi f).2.1
  by_cases eq : i = j
  · subst i
    rw [read_put,← h _ hj]
    simp only [read,key_writeKey s hd hj hj hv,if_true,keep]
  · rw [read_other eq,← h _ hi]
    simp only [read,key_writeKey s hd hi hj hv,if_neg eq,keep]

def writeLinks (s : MachineState) (d : Table) (j : ℕ) (c : Cell) :=
  let s := writeH s (link d j .low) c.low
  let s := writeH s (link d j .high) c.high
  writeH s (link d j .height) c.h

structure Small (c : Cell) : Prop where
  low : c.low < 2^16
  high : c.high < 2^16
  h : c.h < 2^16

theorem replace_put (m : Links.Array) (i : ℕ) (a b : Cell) :
    put (put m i a) i b = put m i b := by
  funext j
  by_cases e : j = i
  · subst j;rw [read_put,read_put]
  · rw [read_other e,read_other e,read_other e]

theorem Maps.linksWrite {s : MachineState} {d : Table} {n j : ℕ} {m : Links.Array}
    (h : Maps s d n m) (hd : Layout d n) (hj : Index n j) {c : Cell} (hc : Small c) :
    Maps (writeLinks s d j c) d n (put m j {c with key := (m j).key}) := by
  have l := h.writeLink hd hj .low hc.low
  have r := l.writeLink hd hj .high hc.high
  have z := r.writeLink hd hj .height hc.h
  simp only [read_put,replace_put,Field.set] at z
  exact z

theorem Maps.seenLeaf {s : MachineState} {t b n j v : ℕ} {m : Links.Array}
    (h : Maps s (.seen t b) n m) (hd : Layout (.seen t b) n)
    (hj : Index n j) (hv : v < 2^128) :
    Maps (writeLinks (writeKey s (.seen t b) j v) (.seen t b) j ⟨v,0,0,1⟩)
      (.seen t b) n (put m j ⟨v,0,0,1⟩) := by
  have p := (h.keyWrite hd hj (v := v) hv).linksWrite hd hj
    (c := ⟨v,0,0,1⟩) ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,by change 1 < 2^16;decide⟩
  rw [read_put,replace_put] at p
  exact p

theorem Maps.pairLeaf {s : MachineState} {n j v : ℕ} {m : Links.Array}
    (h : Maps s .pairs n m) (hd : Layout .pairs n) (hj : Index n j)
    (hv : v < 2^64) :
    Maps (writeKey (writeLinks s .pairs j ⟨v,0,0,1⟩) .pairs j v) .pairs n
      (put m j ⟨v,0,0,1⟩) := by
  have z := h.linksWrite hd hj (c := ⟨v,0,0,1⟩)
    ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,by change 1 < 2^16;decide⟩
  have p := z.keyWrite hd hj (v := v) hv
  rw [read_put,replace_put] at p
  exact p

/-! ## Disjoint dictionaries -/

def Apart (d : Table) (n : ℕ) (e : Table) (k : ℕ) : Prop :=
  match d,e with
  | .seen t a,.seen u b => t ≠ u ∧ (a+n ≤ b ∨ b+k ≤ a)
  | .pairs,.pairs => False
  | _,_ => True

theorem Apart.roots {d e : Table} {n k : ℕ} (h : Apart d n e k)
    (hd : Layout d n) (he : Layout e k) : d.rootAt ≠ e.rootAt := by
  cases d <;> cases e <;> simp only [Apart,Layout,Table.rootAt] at * <;> omega

theorem Apart.links {d e : Table} {n k i j : ℕ} (h : Apart d n e k)
    (hd : Layout d n) (he : Layout e k) (hi : Index n i) (hj : Index k j)
    (f g : Field) : link d i f ≠ link e j g := by
  have xf : f.offset ≤ 4 := by cases f <;> decide
  have xg : g.offset ≤ 4 := by cases g <;> decide
  cases d <;> cases e <;> simp only [Apart,Layout,Index,link,Table.links] at * <;> omega

theorem Apart.payloads {d e : Table} {n k i j : ℕ} (h : Apart d n e k)
    (hd : Layout d n) (he : Layout e k) (hi : Index n i) (hj : Index k j) :
    (d.keyAt i + (if keyWidth d = 128 then 16 else 8) ≤ e.keyAt j ∨
      e.keyAt j + (if keyWidth e = 128 then 16 else 8) ≤ d.keyAt i) := by
  cases d <;> cases e <;> simp [Apart,Layout,Index,Table.keyAt,keyWidth] at * <;> omega

theorem Maps.refl (s : MachineState) (d : Table) (n : ℕ) : Maps s d n (read s d) :=
  fun _ _ => rfl

theorem Rep.frame {s u : MachineState} {d : Table} {n : ℕ} {t : Tree}
    (h : Rep s d n t) (head : half u d.rootAt = half s d.rootAt)
    (body : Maps u d n (read s d)) : Rep u d n t :=
  ⟨h.layout,h.valid,head.trans h.head,body.stored h.stored h.valid⟩

theorem Rep.keepH {s : MachineState} {d : Table} {n p v : ℕ} {t : Tree}
    (h : Rep s d n t) (hp : Aligned p 2) (a : Aux p) (hv : v < 2^16)
    (head : d.rootAt ≠ p) (body : ∀ i, Index n i → ∀ f, link d i f ≠ p) :
    Rep (writeH s p v) d n t :=
  h.frame (by rw [half_write s hp h.layout.root.1 v hv,if_neg head])
    fun _ hi => read_other_half s h.layout hi hp a hv (body _ hi)

theorem Rep.ownerWrite {s : MachineState} {d : Table} {n i v : ℕ} {t : Tree}
    (h : Rep s d n t) (hi : i < 160000) (hv : v < 2^16) :
    Rep (writeH s (ownerAt i) v) d n t ∧
      ∀ j, j < 160000 → half (writeH s (ownerAt i) v) (ownerAt j) =
        if j = i then v else half s (ownerAt j) := by
  obtain ⟨valid,a,low,high⟩ := owner_valid hi
  refine ⟨h.keepH valid a hv ?_ ?_,?_⟩
  · have := h.layout.root.2.2;omega
  · intro j hj f;have := (h.layout.link_valid hj f).2.2;omega
  · intro j hj
    simp only [half_write s valid (owner_valid hj).1 v hv,owner_eq]

theorem Rep.otherRoot {s : MachineState} {d e : Table} {n k v : ℕ} {t : Tree}
    (h : Rep s d n t) (he : Layout e k) (ap : Apart d n e k) (hv : v < 2^16) :
    Rep (writeH s e.rootAt v) d n t := by
  refine h.keepH he.root.1 he.root.2.1 hv (ap.roots h.layout he) ?_
  intro j hj f
  have := he.root.2.2
  have := (h.layout.link_valid hj f).2.2
  omega

theorem Rep.otherLink {s : MachineState} {d e : Table} {n k j v : ℕ} {t : Tree}
    (h : Rep s d n t) (he : Layout e k) (ap : Apart d n e k) (hj : Index k j)
    (g : Field) (hv : v < 2^16) : Rep (writeH s (link e j g) v) d n t := by
  obtain ⟨valid,a,low,_⟩ := he.link_valid hj g
  refine h.keepH valid a hv ?_ (fun _ hi f => ap.links h.layout he hi hj f g)
  have := h.layout.root.2.2;omega

theorem Rep.keepWord {s : MachineState} {d : Table} {n p v : ℕ} {t : Tree}
    (h : Rep s d n t) (hp : Aligned p 8) (a : Payload p) (hv : v < 2^64)
    (ne : ∀ i, Index n i → p+8 ≤ d.keyAt i ∨
        d.keyAt i + (if keyWidth d = 128 then 16 else 8) ≤ p) :
    Rep (writeW s p v) d n t := by
  have hd := h.layout
  refine h.frame (half_writeW s v hp hd.root.1 (separated hd.root.2.1 a).symm) ?_
  intro i hi
  have same (f : Field) := half_writeW s v hp (hd.link_valid hi f).1
    (separated (hd.link_valid hi f).2.1 a).symm
  simp only [read,same]
  have sep := ne i hi
  cases d with
  | pairs =>
    simp [keyWidth] at sep
    simp only [key,word_write s hp (hd.key hi).1 v hv,if_neg
      (by omega : Table.keyAt .pairs i ≠ p)]
  | seen u b =>
    simp only [keyWidth,if_true] at sep
    simp only [key,word_write s hp (hd.key hi).1 v hv,word_write s hp (hd.hiKey hi).1 v hv,
      if_neg (by omega : Table.keyAt (.seen u b) i ≠ p),
      if_neg (by omega : Table.keyAt (.seen u b) i + 8 ≠ p)]

theorem Rep.otherKey {s : MachineState} {d e : Table} {n k j v : ℕ} {t : Tree}
    (h : Rep s d n t) (he : Layout e k) (ap : Apart d n e k) (hj : Index k j)
    (hv : v < 2^keyWidth e) : Rep (writeKey s e j v) d n t := by
  have lo := he.key hj
  have sep := fun i hi => ap.payloads h.layout he (i := i) hi hj
  cases e with
  | pairs =>
    refine h.keepWord lo.1 lo.2 hv ?_
    intro i hi
    have hi' := sep i hi
    simp only [show keyWidth .pairs = 64 from rfl,if_neg (by decide : ¬ (64 : ℕ) = 128)] at hi'
    omega
  | seen u b =>
    have up := he.hiKey hj
    have hv' : v/2^64 < 2^64 := by simp only [keyWidth] at hv;omega
    refine (h.keepWord lo.1 lo.2 (Nat.mod_lt v (by decide : 0 < 2^64)) ?_).keepWord
      up.1 up.2 hv' ?_
    all_goals
      intro i hi
      have hi' := sep i hi
      simp only [show keyWidth (.seen u b) = 128 from rfl,if_true] at hi'
      omega

/-! ## From the abstract array result to a reachable machine representation -/

theorem cleared {s : MachineState} {d : Table} {n : ℕ} (h : Layout d n) :
    Rep (writeH s d.rootAt 0) d 0 .nil := by
  apply empty_rep (h.shrink (Nat.zero_le _))
  rw [half_write s h.root.1 h.root.1 _ (by decide),if_pos rfl]

/-- The bounded equality of arrays is the postcondition needed from
the physical loop. Only reachable links are used after publishing the root. -/
theorem publish {s : MachineState} {d : Table} {n : ℕ} {t : Tree} {m : Links.Array}
    {e : Entry} {u : Links.Run} (h : Verified n m t e u)
    (hd : Layout d (n+1)) (hm : Maps s d (n+1) u.result.2) :
    let out := writeH s d.rootAt u.result.1
    Rep out d (n+1) (insert t e).tree ∧ key out d u.owner = e.key := by
  have b := hd.1
  have size : u.result.1 < 2^16 := by rw [h.root];have := root_bound h.valid;omega
  have low := hd.root.2.2
  have a := hm.writeAux hd hd.root.1 hd.root.2.1 size (by omega)
  have hd' : half (writeH s d.rootAt u.result.1) d.rootAt = root (insert t e).tree := by
    rw [half_write s hd.root.1 hd.root.1 _ size,if_pos rfl,h.root]
  exact ⟨⟨hd,h.valid,hd',a.stored h.stored h.valid⟩,
    (congrArg Cell.key (a _ ⟨h.owner.1,h.owner.2.1⟩)).trans h.value⟩

theorem Rep.lookup {s : MachineState} {d : Table} {n : ℕ} {t : Tree}
    (h : Rep s d n t) (hd : Layout d (n+1)) (k : ℕ) :
    let e : Entry := ⟨k,n+1⟩
    Verified n (read s d) t e (Links.run 32 (read s d) (half s d.rootAt) e) := by
  have := hd.1
  rw [h.head]
  exact dictionary h.stored h.valid (by omega) k

/-- With a hit there are no physical writes to root or link records. -/
theorem Rep.duplicate {s : MachineState} {d : Table} {n : ℕ} {t : Tree}
    (h : Rep s d n t) {k : ℕ} {x : Entry} (eq : AVL.lookup t k = some x) :
    let u := Links.run 32 (read s d) (half s d.rootAt) ⟨k,n+1⟩
    u.owner = x.id ∧ u.result = (half s d.rootAt,read s d) ∧
      u.visits = 0 ∧ u.turns = 0 ∧ key s d x.id = k := by
  rw [h.head]
  obtain ⟨a,b,c,g⟩ := hit_at_capacity h.stored h.valid h.layout.1 eq
  exact ⟨a,b,c,g,(h.hit eq).2.1⟩

/-! ## The 32-slot path array -/

def SlotOK (n : ℕ) : Slot → Prop
  | .initial => True
  | .low j | .high j => Index n j

theorem pointer_valid {d : Table} {n : ℕ} {x : Slot} (h : Layout d n) (hx : SlotOK n x) :
    Aligned (pointer d x) 2 ∧ Aux (pointer d x) := by
  cases x with
  | initial => exact ⟨h.root.1,h.root.2.1⟩
  | low j => exact ⟨(h.link_valid hx .low).1,(h.link_valid hx .low).2.1⟩
  | high j => exact ⟨(h.link_valid hx .high).1,(h.link_valid hx .high).2.1⟩

theorem seek_slots {n : ℕ} {t : Tree} (h : Valid n t) (key : ℕ) :
    ∀ f ∈ (seek t key).path, SlotOK n (slot f) := by
  induction t with
  | nil => simp [seek]
  | node l a r il ir =>
    obtain ⟨hl,hr,p,q⟩ := h.children
    by_cases eq : key = a.key
    · simp only [seek,if_pos eq];simp
    by_cases lt : key < a.key
    · simp only [seek,if_neg eq,if_pos lt]
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ⟨p,q⟩
      · exact il hl _ hf
    · simp only [seek,if_neg eq,if_neg lt]
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ⟨p,q⟩
      · exact ir hr _ hf

theorem slot_ok {n : ℕ} {t : Tree} {u : Links.Run} {e : Entry} {m : Links.Array}
    (h : Valid n t) (g : Matches m u t e) {x : Slot} (hx : x ∈ Links.stack u.moves) :
    SlotOK n x := by
  rcases List.mem_cons.mp (List.mem_of_mem_take hx) with rfl|hx
  · trivial
  · rw [g.moves] at hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact seek_slots h _ _ hf

/-- Both routines reserve 288 bytes. The incoming stack pointer is kept
in x8. The array starts at x8 - 280 and ends before the three saved words. -/
structure PathFrame (sp : ℕ) : Prop where
  aligned : sp % 8 = 0
  low : 12859520 + 288 ≤ sp
  high : sp ≤ 16777216

def pathAt (sp j : ℕ) := sp - 280 + 8*j

theorem path_valid {sp j : ℕ} (h : PathFrame sp) (hj : j < 32) :
    Aligned (pathAt sp j) 8 ∧
      sp-288+8 ≤ pathAt sp j ∧ pathAt sp j + 8 ≤ sp-24 ∧ 12859520 ≤ pathAt sp j := by
  obtain ⟨_,_,_⟩ := h
  unfold pathAt
  exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩

theorem path_saved {sp i j x : ℕ} (s : MachineState) (h : PathFrame sp)
    (hi : i < 32) (hj : j < 32) (hx : x < 2^64) :
    word (writeW s (pathAt sp j) x) (pathAt sp i) =
      if i = j then x else word s (pathAt sp i) := by
  have eq : pathAt sp i = pathAt sp j ↔ i = j := by unfold pathAt;omega
  simp only [word_write s (path_valid h hj).1 (path_valid h hi).1 x hx,eq]

theorem Rep.stable {s u : MachineState} {d : Table} {n : ℕ} {t : Tree}
    (h : Rep s d n t) (keep : ∀ p : Word, 3286416 ≤ p.toNat → p.toNat < 10889624 →
      u.getMem p = s.getMem p) : Rep u d n t := by
  have halves (p : ℕ) (hp : Aligned p 2) (a : Aux p) : half u p = half s p := by
    have floor := hp.floor
    unfold Aux at a
    unfold half MachineState.getHalfword
    rw [keep _ (by omega) (by omega)]
  have words (p : ℕ) (hp : Aligned p 8) (a : Payload p) : word u p = word s p := by
    have hn := hp.nat
    unfold Payload at a
    unfold word
    rw [keep _ (by omega) (by omega)]
  have hd := h.layout
  refine h.frame (halves _ hd.root.1 hd.root.2.1) ?_
  intro i hi
  have k : key u d i = key s d i := by
    have x := words _ (hd.key hi).1 (hd.key hi).2
    cases d with
    | pairs => exact x
    | seen t b => simp only [key,x,words _ (hd.hiKey hi).1 (hd.hiKey hi).2]
  have each (f : Field) := halves _ (hd.link_valid hi f).1 (hd.link_valid hi f).2.1
  simp only [read,k,each]

theorem Rep.stackWrite {s : MachineState} {d : Table} {n sp j : ℕ} {t : Tree}
    (h : Rep s d n t) (frame : PathFrame sp) (hj : j < 32) (p : ℕ) :
    Rep (writeW s (pathAt sp j) p) d n t := by
  obtain ⟨ok,_,_,high⟩ := path_valid frame hj
  apply h.stable
  intro q _ hq
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,ok.nat]
  omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Memory

/-!
# Signer allocation

Use the shared postorder allocator, with the signer's layer-dependent
shape and its actual heap depth. The root makes offers but never reserves
an insertion interval. Each other node gets two times its capacity.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Alloc

open ShrincsGolfCandidate.S2769 (Tr)
open Contest
open KeyRoot.Search KeyRoot.Search.Queue.World
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
set_option Elab.async false

def start (l : ℕ) : Init.Args := ⟨1,ht l,0,0,0,2,0⟩

def admissible (t n : ℕ) := decide (1 ≤ t ∧ t < 1024 ∧ (t = 1 ∨ 1 ≤ n ∧ n ≤ LMAX))

def check : Tr → ℕ → Bool
  | .tip n,t => admissible t n
  | .join _ n l r,t => admissible t n && check l (2*t) && check r (2*t+1)

structure Totals where
  rows : ℕ
  tid : ℕ
  bid : ℕ
  deriving DecidableEq

def totals (l : ℕ) : Totals :=
  let tr := treeShape l
  ⟨Init.rows tr,Init.nextId tr (start l),Init.nextBucket tr (start l)⟩

theorem counts :
    totals 0 = ⟨511,127254,15744⟩ ∧ totals 1 = ⟨991,158838,17776⟩ ∧
    totals 2 = ⟨511,126818,14656⟩ ∧ totals 3 = ⟨411,103838,8110⟩ := by decide +kernel

theorem capacities {l : ℕ} (hl : l < 4) : check (treeShape l) 1 = true := by
  interval_cases l <;> decide +kernel

theorem limits {l : ℕ} (hl : l < 4) :
    Init.rows (treeShape l) ≤ 991 ∧ Init.nextId (treeShape l) (start l) ≤ 158838 ∧
      Init.nextBucket (treeShape l) (start l) ≤ 17776 := by
  change (totals l).rows ≤ 991 ∧ (totals l).tid ≤ 158838 ∧ (totals l).bid ≤ 17776
  obtain ⟨a,b,c,d⟩ := counts
  interval_cases l <;> simp only [a,b,c,d] <;> decide

theorem admitted {tr whole : Tr} {a root : Init.Args}
    (h : SubtreeAt whole root tr a) (good : check whole root.t = true) :
    1 ≤ a.t ∧ a.t < 1024 ∧ (a.t = 1 ∨ 1 ≤ tr.cap ∧ tr.cap ≤ LMAX) := by
  induction h with
  | here tr a =>
    cases tr <;> simp only [check,Bool.and_eq_true] at good
    · exact of_decide_eq_true good
    · exact of_decide_eq_true good.1.1
  | left _ ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at good
    exact ih good.1.2
  | right _ ih =>
    rw [check,Bool.and_eq_true] at good
    exact ih good.2

/-- Remove the root's own reservation from the generic subtree bound. -/
theorem root_range {l : ℕ} {tr : Tr} {r : RecordRange}
    (hr : r ∈ recordRanges tr (start l)) :
    2 ≤ r.first ∧ r.last ≤ Init.nextId tr (start l) := by
  have low : 2 ≤ r.first := (record_range_bounds hr).1
  refine ⟨low,?_⟩
  cases tr with
  | tip n => simp [recordRanges,start] at hr
  | join b n x y =>
    simp only [recordRanges,show (start l).t = 1 from rfl,if_true,List.append_nil,
      List.mem_append] at hr
    simp only [Init.nextId,Init.before,start,if_true,Init.values,Tr.cap]
    rcases hr with hx|hy
    · have h := (record_range_bounds hx).2
      simp only [Init.left,start] at h
      omega
    · have h := (record_range_bounds hy).2
      simp only [Init.right,start] at h
      omega

structure Room (t base cap : ℕ) : Prop where
  nonroot : 2 ≤ t
  tree : t < 1024
  first : 2 ≤ base
  last : base + 2*cap ≤ 158838
  positive : 1 ≤ cap
  limit : cap ≤ 7859

theorem subtree {l : ℕ} {tr : Tr} {a : Init.Args} (hl : l < 4)
    (h : SubtreeAt (treeShape l) (start l) tr a) (child : a.t ≠ 1) :
    Room a.t (Init.base tr a) tr.cap := by
  obtain ⟨pos,hi,cap⟩ := admitted h (capacities hl)
  obtain ⟨hp,hc⟩ := cap.resolve_left child
  have hr := h.ranges (own_range_mem (tr := tr) child)
  obtain ⟨low,high⟩ := root_range hr
  rw [Init.base,if_neg child]
  exact ⟨by omega,hi,low,high.trans (limits hl).2.1,hp,hc⟩

private theorem pairwise_ranges {rs : List RecordRange}
    (o : rs.Pairwise (fun x y => x.last ≤ y.first)) {a b : RecordRange}
    (ha : a ∈ rs) (hb : b ∈ rs) (ne : a ≠ b) :
    a.last ≤ b.first ∨ b.last ≤ a.first := by
  induction rs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨h,ord⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp ha with rfl|memA
    · exact .inl (h _ ((List.mem_cons.mp hb).resolve_left (Ne.symm ne)))
    rcases List.mem_cons.mp hb with rfl|memB
    · exact .inr (h _ memA)
    · exact ih ord memA memB

theorem apart {l : ℕ} {p q : Tr} {a b : Init.Args}
    (ha : SubtreeAt (treeShape l) (start l) p a) (na : a.t ≠ 1)
    (hb : SubtreeAt (treeShape l) (start l) q b) (nb : b.t ≠ 1) (ne : a.t ≠ b.t) :
    Init.base p a + 2*p.cap ≤ Init.base q b ∨ Init.base q b + 2*q.cap ≤ Init.base p a := by
  have ra := ha.ranges (own_range_mem (tr := p) na)
  have rb := hb.ranges (own_range_mem (tr := q) nb)
  rw [Init.base,if_neg na,Init.base,if_neg nb]
  exact pairwise_ranges (record_range_order ..) ra rb (fun h => ne (congrArg RecordRange.tree h))

/-! ## One fresh slot on each allocation path -/

open ShrincsGolf
open ShrincsGolfCandidate.S2769 (St VT)
open Links

theorem Room.global {t b c i : ℕ} (h : Room t b c) (hi : i < 2*c) :
    i < 15718 ∧ 0 < i+1 ∧ i+1 < 16000 ∧ i+1 < 2^16 ∧
      2 ≤ b+i ∧ b+i < 160000 ∧ b-1 + (i+1) = b+i := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

theorem Room.list {t b c i : ℕ} (h : Room t b c) (hi : i < c) :
    b/2 + i < 86000 := by
  have := h.last
  omega

theorem Room.stream {t b c n : ℕ} (h : Room t b c) (hn : n < c) :
    n < 7859 ∧ n < 2*c := by
  have := h.limit
  omega

/-- Old lazy entries are looked up in their original order at the start
of the first pass. Their count is not an additional batch allowance. -/
theorem probe_room {b c L j : ℕ} {m : List Replay.Entry}
    {p : Node × Node} {ps : List (Node × Node)} {left right : List Node × List VT}
    (lazy : L ≤ c)
    (trace : j + (p::ps).length ≤ (Replay.probes b c left right).length)
    (h : Replay.Probe L j m (p::ps)) :
    m.length < 2*c := by
  have := h.length
  have := Replay.probes_length b c left right
  rw [List.length_cons] at trace
  omega

theorem batch_space {b c j : ℕ} {l r : Tr} {u v : St} {es m : List Replay.Entry}
    {xs ys : List VT} {q : List (VT × VT)} {live : Bool}
    {left right : List Node × List VT} {p : Node × Node} {ps : List (Node × Node)}
    (lazy : Replay.Well (.join b c l r) live (.join es u v xs ys q))
    (todo : (Replay.probes b c left right).drop j = p::ps)
    (h : Replay.Probe es.length j m (p::ps)) :
    m.length < 2*c := by
  rw [Replay.Well] at lazy
  have len := congrArg List.length todo
  rw [List.length_drop,List.length_cons] at len
  have := Replay.probes_length b c left right
  exact probe_room (left := left) (right := right) (b := b) lazy.1
    (by rw [List.length_cons];omega) h

theorem Room.batch {t base b c L j : ℕ} {m : List Replay.Entry}
    {p : Node × Node} {ps : List (Node × Node)} {left right : List Node × List VT}
    (room : Room t base c) (lazy : L ≤ c)
    (trace : j + (p::ps).length ≤ (Replay.probes b c left right).length)
    (h : Replay.Probe L j m (p::ps)) :
    m.length < 15718 ∧ base + m.length < 160000 := by
  have := room.global (probe_room lazy trace h)
  omega

/-- Canonical owner IDs discriminate the underlying child values. -/
def Owner (t : Tree) (v : Node) (j : ℕ) : Prop := lookup t v.toNat = some ⟨v.toNat,j⟩

theorem owner_eq {n i j : ℕ} {t : Tree} {v w : Node}
    (h : Valid n t) (hv : Owner t v i) (hw : Owner t w j) :
    i = j ↔ v = w := by
  constructor
  · intro eq
    have vi := ((lookup_iff h.ordered _ _).mp hv).1
    have wj := ((lookup_iff h.ordered _ _).mp hw).1
    have same := List.inj_on_of_nodup_map h.id_unique vi wj eq
    exact BitVec.eq_of_toNat_eq (congrArg Entry.key same)
  · intro eq;subst w
    exact congrArg Entry.id (Option.some.inj (hv.symm.trans hw))

theorem Owner.bound {n i : ℕ} {t : Tree} {v : Node}
    (hv : Owner t v i) (h : Valid n t) : 0 < i ∧ i ≤ n :=
  h.ids _ ((lookup_iff h.ordered _ _).mp hv).1

theorem pair_eq {m n i j k z : ℕ} {l r : Tree} {a b c d : Node}
    (hl : Valid m l) (hr : Valid n r) (hn : n ≤ 15718)
    (ha : Owner l a i) (hb : Owner r b j) (hc : Owner l c k) (hd : Owner r d z) :
    ((i <<< 16) ||| j) = ((k <<< 16) ||| z) ↔ (a,b) = (c,d) := by
  have hj := (hb.bound hr).2.trans hn
  have hz := (hd.bound hr).2.trans hn
  rw [pair_bits hj,pair_bits hz,pair_injective hj hz,owner_eq hl ha hc,
    owner_eq hr hb hd,Prod.mk.injEq]

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Alloc

/-!
# AVL dictionary addresses in the sign image

Bridge the allocation ranges to the two concrete table layouts. Verify
the owner's packed key and selected loads and stores of the sign image.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Image

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links
open KeyRoot.Search KeyRoot.Search.Queue.World
open ShrincsGolfCandidate.S2769 (Tr)

set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem layout {t b c n : ℕ} (h : Alloc.Room t b c) (he : n ≤ 2*c) :
    Layout (.seen t b) n ∧ Layout .pairs n ∧ Apart (.seen t b) n .pairs n ∧
      Apart .pairs n (.seen t b) n := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,⟨by omega,trivial⟩,trivial,trivial⟩

theorem disjoint {l : ℕ} {p q : Tr} {a b : Init.Args} {i j : ℕ}
    (ha : SubtreeAt (Contest.treeShape l) (Alloc.start l) p a) (na : a.t ≠ 1)
    (hb : SubtreeAt (Contest.treeShape l) (Alloc.start l) q b) (nb : b.t ≠ 1)
    (ne : a.t ≠ b.t) (hi : i ≤ 2*p.cap) (hj : j ≤ 2*q.cap) :
    Apart (.seen a.t (Init.base p a)) i (.seen b.t (Init.base q b)) j := by
  have := Alloc.apart ha na hb nb ne
  exact ⟨ne,by omega⟩

theorem local_seen {t base i : ℕ} (hb : 0 < base) :
    Table.keyAt (.seen t base) (i+1) = 3288464 + 24*(base+i) ∧
    link (.seen t base) (i+1) .low = 9929624 + 6*(base+i) ∧
    ownerAt (base+i) = 0x8f3000 + 1680 + 2*(base+i) := by
  simp only [Table.keyAt,link,Table.links,Field.offset,ownerAt]
  exact ⟨by omega,by omega,trivial⟩

theorem owner_index (x : Word) (i : ℕ) (hi : i < 160000)
    (hx : x.toNat % 2^32 = i) :
    9385616#64 + ((x <<< 32) >>> 31) = addr (ownerAt i) := by
  rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat,ownerAt]
  change (9385616 + _) % 2^64 = (9385616 + 2*i) % 2^64
  omega

theorem link_index (d : Table) (i : ℕ) (f : Field) :
    addr d.links + ((addr i <<< 3) - (addr i <<< 1)) + addr f.offset =
      addr (link d i f) := by
  simp only [addr,link,BitVec.shiftLeft_eq_mul_twoPow]
  rw [show 6*i = i*8 - i*2 by omega]
  simp only [Nat.add_assoc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_mul,BitVec.toNat_twoPow,
    BitVec.toNat_ofNat]
  omega

def ownerACode : List (BitVec 32) := [
  0x020a1c13#32, 0x01fc5513#32, 0x00ab0533#32]
shrincs_block ownerARun := symRun {noAlias := true} ownerACode 0x4ba0#64 3
theorem ownerA_at : CodeAt signImage 0x4ba0#64 ownerACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def ownerBCode : List (BitVec 32) := [
  0x02099c93#32, 0x01fcd593#32, 0x00bb05b3#32]
shrincs_block ownerBRun := symRun {noAlias := true} ownerBCode 0x4bb0#64 3
theorem ownerB_at : CodeAt signImage 0x4bb0#64 ownerBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def ownerPackCode : List (BitVec 32) := [
  0x01051513#32, 0x00b56533#32]
shrincs_block ownerPackRun := symRun {noAlias := true} ownerPackCode 0x4bc0#64 2
theorem ownerPack_at : CodeAt signImage 0x4bc0#64 ownerPackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pairEnterCode : List (BitVec 32) := [
  0x00942837#32, 0x89085783#32, 0x00050693#32, 0x00961537#32,
  0xc9850513#32, 0x00942737#32, 0x89870713#32, 0x00000613#32]
shrincs_block pairEnterRun := symRun {noAlias := true} pairEnterCode 0x4e60#64 8
theorem pairEnter_at : CodeAt signImage 0x4e60#64 pairEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenPreCode : List (BitVec 32) := [
  0x00451613#32, 0x00751693#32, 0x40c686b3#32, 0x0026a637#32,
  0x17860613#32, 0x00d60633#32, 0x02862683#32, 0xfff68693#32,
  0x02069613#32, 0x01f65793#32, 0x00151513#32, 0x00322737#32,
  0x59070713#32, 0x00a70733#32]
shrincs_block seenPreRun := symRun {noAlias := true} seenPreCode 0x4f48#64 14
theorem seenPre_at : CodeAt signImage 0x4f48#64 seenPreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenPostCode : List (BitVec 32) := [
  0x01d65613#32, 0x40f60533#32, 0x00978637#32, 0x39860613#32,
  0x00a60533#32]
shrincs_block seenPostRun := symRun {noAlias := true} seenPostCode 0x4f84#64 5
theorem seenPost_at : CodeAt signImage 0x4f84#64 seenPostCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenChildCode : List (BitVec 32) := [
  0x00149313#32, 0x00349493#32, 0x40648333#32, 0x00650333#32,
  0x00171713#32, 0x00e30733#32]
shrincs_block seenChildRun := symRun {noAlias := true} seenChildCode 0x4fd4#64 6
theorem seenChild_at : CodeAt signImage 0x4fd4#64 seenChildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pairChildCode : List (BitVec 32) := [
  0x00179793#32, 0x40f287b3#32, 0x00f507b3#32, 0x00181813#32,
  0x01078833#32]
shrincs_block pairChildRun := symRun {noAlias := true} pairChildCode 0x4eac#64 5
theorem pairChild_at : CodeAt signImage 0x4eac#64 pairChildCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pairInitCode : List (BitVec 32) := [
  0x00079023#32, 0x00079123#32, 0x00100893#32, 0x01179223#32]
theorem pairInit_at : CodeAt signImage 0x4eec#64 pairInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenInitCode : List (BitVec 32) := [
  0x00069023#32, 0x00069123#32, 0x00100593#32, 0x00b69223#32]
theorem seenInit_at : CodeAt signImage 0x5068#64 seenInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def ownerFirstCode : List (BitVec 32) := [
  0x00055503#32]
theorem ownerFirst_at : CodeAt signImage 0x4bac#64 ownerFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def ownerSecondCode : List (BitVec 32) := [
  0x0005d583#32]
theorem ownerSecond_at : CodeAt signImage 0x4bbc#64 ownerSecondCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def ownerWriteCode : List (BitVec 32) := [
  0x00a61023#32]
theorem ownerWrite_at : CodeAt signImage 0x4dc8#64 ownerWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenRootCode : List (BitVec 32) := [
  0x00075483#32]
theorem seenRoot_at : CodeAt signImage 0x4f80#64 seenRootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenReadCode : List (BitVec 32) := [
  0x00075483#32]
theorem seenRead_at : CodeAt signImage 0x4fec#64 seenReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pairReadCode : List (BitVec 32) := [
  0x00085783#32]
theorem pairRead_at : CodeAt signImage 0x4ec0#64 pairReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem ownerFirst_fetch (s : MachineState) (h : s.pc = 0x4bac) :
    fetch signImage s = some (.base (.LHU .x10 .x10 0)) := by
  rw [CodeAt.fetch_at ownerFirst_at 0 0x00055503#32 rfl s h];rfl

theorem ownerSecond_fetch (s : MachineState) (h : s.pc = 0x4bbc) :
    fetch signImage s = some (.base (.LHU .x11 .x11 0)) := by
  rw [CodeAt.fetch_at ownerSecond_at 0 0x0005d583#32 rfl s h];rfl

theorem ownerWrite_fetch (s : MachineState) (h : s.pc = 0x4dc8) :
    fetch signImage s = some (.base (.SH .x12 .x10 0)) := by
  rw [CodeAt.fetch_at ownerWrite_at 0 0x00a61023#32 rfl s h];rfl

theorem seenRoot_fetch (s : MachineState) (h : s.pc = 0x4f80) :
    fetch signImage s = some (.base (.LHU .x9 .x14 0)) := by
  rw [CodeAt.fetch_at seenRoot_at 0 0x00075483#32 rfl s h];rfl

theorem seenRead_fetch (s : MachineState) (h : s.pc = 0x4fec) :
    fetch signImage s = some (.base (.LHU .x9 .x14 0)) := by
  rw [CodeAt.fetch_at seenRead_at 0 0x00075483#32 rfl s h];rfl

theorem pairRead_fetch (s : MachineState) (h : s.pc = 0x4ec0) :
    fetch signImage s = some (.base (.LHU .x15 .x16 0)) := by
  rw [CodeAt.fetch_at pairRead_at 0 0x00085783#32 rfl s h];rfl

structure InitCode (pc : Word) (a tmp : Reg) : Prop where
  first : ∀ s : MachineState, s.pc = pc → fetch signImage s = some (.base (.SH a .x0 0))
  second : ∀ s : MachineState, s.pc = pc+4 → fetch signImage s = some (.base (.SH a .x0 2))
  one : ∀ s : MachineState, s.pc = pc+8 → fetch signImage s = some (.base (.ADDI tmp .x0 1))
  third : ∀ s : MachineState, s.pc = pc+12 → fetch signImage s = some (.base (.SH a tmp 4))

theorem pairInit_code : InitCode 0x4eec .x15 .x17 := by
  constructor <;> intro s h
  · rw [CodeAt.fetch_at pairInit_at 0 0x00079023#32 rfl s h];rfl
  · rw [CodeAt.fetch_at pairInit_at 1 0x00079123#32 rfl s h];rfl
  · rw [CodeAt.fetch_at pairInit_at 2 0x00100893#32 rfl s h];rfl
  · rw [CodeAt.fetch_at pairInit_at 3 0x01179223#32 rfl s h];rfl

theorem seenInit_code : InitCode 0x5068 .x13 .x11 := by
  constructor <;> intro s h
  · rw [CodeAt.fetch_at seenInit_at 0 0x00069023#32 rfl s h];rfl
  · rw [CodeAt.fetch_at seenInit_at 1 0x00069123#32 rfl s h];rfl
  · rw [CodeAt.fetch_at seenInit_at 2 0x00100593#32 rfl s h];rfl
  · rw [CodeAt.fetch_at seenInit_at 3 0x00b69223#32 rfl s h];rfl

theorem load {s : MachineState} {p : ℕ} {rd rs : Reg}
    (hf : fetch signImage s = some (.base (.LHU rd rs 0)))
    (ha : s.getReg rs = addr p) (hp : Aligned p 2) :
    Steps signImage s 1 1
      ((s.setReg rd (addr (half s p))).setPC (s.pc + 4#64)) := by
  have eq : (s.getHalfword (addr p)).zeroExtend 64 = addr (half s p) := by
    simp only [BitVec.toNat_eq,BitVec.zeroExtend,BitVec.toNat_setWidth,half,addr,BitVec.toNat_ofNat]
  have hs : ordinaryStep s (.base (.LHU rd rs 0)) =
      some ((s.setReg rd (addr (half s p))).setPC (s.pc+4#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,show signExtend12 0#12 = (0 : Word) from rfl,
      ha,hp.valid,execInstrBr,eq]
  exact Steps.step hf hs (Steps.refl _)

theorem store {s : MachineState} {p v : ℕ} {a b : Reg} {off : BitVec 12}
    (hf : fetch signImage s = some (.base (.SH a b off)))
    (ha : s.getReg a + signExtend12 off = addr p) (hp : Aligned p 2)
    (hb : (s.getReg b).toNat % 2^16 = v) :
    Steps signImage s 1 1 ((writeH s p v).setPC (s.pc+4#64)) := by
  have eq : (s.getReg b).truncate 16 = BitVec.ofNat 16 v := by
    rw [← hb,BitVec.toNat_eq,BitVec.truncate,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,Nat.mod_mod]
  have hs : ordinaryStep s (.base (.SH a b off)) =
      some ((writeH s p v).setPC (s.pc+4#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,ha,hp.valid,execInstrBr,writeH,eq]
  exact Steps.step hf hs (Steps.refl _)

theorem owner_store {s : MachineState} {v i : ℕ} (hi : i < 160000)
    (pc : s.pc = 0x4dc8) (h : s.getReg .x12 = addr (ownerAt i))
    (x : (s.getReg .x10).toNat = v) (hv : v ≤ 15718) :
    Steps signImage s 1 1 ((writeH s (ownerAt i) v).setPC 0x4dcc) := by
  have z := store (ownerWrite_fetch s pc) (p := ownerAt i) (v := v)
    (by rw [h];exact add_zero _) (owner_valid hi).1 (by omega)
  rw [pc] at z
  exact z

theorem pair_start {s : MachineState} (pc : s.pc = 0x4e60) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x4e80 ∧
      u.getReg .x10 = addr (Table.links .pairs) ∧ u.getReg .x12 = 0 ∧
      u.getReg .x13 = s.getReg .x10 ∧ u.getReg .x14 = addr (Table.keyAt .pairs 0) ∧
      (u.getReg .x15).toNat = half s (Table.rootAt .pairs) ∧
      u.mem = s.mem := by
  have z := symRun_sound pairEnterRun pairEnter_at s pc (by trivial)
  refine ⟨_,z,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  change ((s.getHalfword 9705616).zeroExtend 64).toNat = (s.getHalfword 9705616).toNat
  simp
  have := (s.getHalfword 9705616).isLt
  omega

private theorem reg_write (s : MachineState) (p v : ℕ) (r : Reg) :
    (writeH s p v).getReg r = s.getReg r := by cases r <;> rfl

theorem init_link {s : MachineState} {pc : Word} {a tmp : Reg} {d : Table} {n i : ℕ}
    (code : InitCode pc a tmp) (na : tmp ≠ a) (nt : tmp ≠ .x0)
    (layout : Layout d n) (hi : Index n i) (hp : s.pc = pc)
    (ha : s.getReg a = addr (link d i .low)) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = pc+16 ∧
      u.getReg tmp = 1 ∧ (∀ x, x ≠ tmp → u.getReg x = s.getReg x) ∧
      u.mem = (writeLinks s d i ⟨0,0,0,1⟩).mem := by
  have av := fun f => (layout.link_valid hi f).1
  let v := (writeH s (link d i .low) 0).setPC (s.pc+4)
  have pv : v.pc = pc+4 := by change s.pc+4 = _;rw [hp]
  have hv : Steps signImage s 1 1 v := store (code.first s hp)
    (by rw [ha];exact add_zero _) (av _) rfl
  let w := (writeH v (link d i .high) 0).setPC (v.pc+4)
  have pw : w.pc = pc+8 := by change v.pc+4 = _;rw [pv,add_assoc];rfl
  have hw : Steps signImage v 1 1 w := by
    refine store (code.second v pv) ?_ (av _) rfl
    rw [show v.getReg a = addr (link d i .low) from (by
      simp only [v,MachineState.getReg_setPC,reg_write,ha])]
    exact (BitVec.ofNat_add (n := 64) (d.links+6*i) 2).symm
  let z := (w.setReg tmp 1).setPC (w.pc+4)
  have pz : z.pc = pc+12 := by change w.pc+4 = _;rw [pw,add_assoc];rfl
  have hz : Steps signImage w 1 1 z := by
    have hs : ordinaryStep w (.base (.ADDI tmp .x0 1)) = some z := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,z,MachineState.getReg,
        show signExtend12 1#12 = 1#64 from rfl]
    exact Steps.step (code.one w pw) hs (Steps.refl _)
  have one : z.getReg tmp = 1 := by simp only [z,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq nt]
  have keep (x : Reg) (hx : x ≠ tmp) : z.getReg x = s.getReg x := by
    simp only [z,w,v,MachineState.getReg_setPC,reg_write,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)]
  have hu := store (code.third z pz) (p := link d i .height) (v := 1)
    (by rw [keep a (Ne.symm na),ha]
        exact (BitVec.ofNat_add (n := 64) (d.links+6*i) 4).symm)
    (av _) (by rw [one];rfl)
  refine ⟨_,((hv.trans hw).trans hz).trans hu,?_,?_,?_,?_⟩
  · change z.pc+4 = _;rw [pz,add_assoc];rfl
  · rw [MachineState.getReg_setPC,reg_write,one]
  · intro x hx;rw [MachineState.getReg_setPC,reg_write,keep x hx]
  · cases tmp <;> rfl

theorem pair_link {s : MachineState} {n i : ℕ} (h : Layout .pairs n) (hi : Index n i)
    (hp : s.pc = 0x4eec) (ha : s.getReg .x15 = addr (link .pairs i .low)) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x4efc ∧
      u.getReg .x17 = 1 ∧ (∀ x, x ≠ .x17 → u.getReg x = s.getReg x) ∧
      u.mem = (writeLinks s .pairs i ⟨0,0,0,1⟩).mem :=
  init_link pairInit_code (by decide) (by decide) h hi hp ha

theorem seen_link {s : MachineState} {t base n i : ℕ} (h : Layout (.seen t base) n)
    (hi : Index n i) (hp : s.pc = 0x5068)
    (ha : s.getReg .x13 = addr (link (.seen t base) i .low)) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x5078 ∧
      u.getReg .x11 = 1 ∧ (∀ x, x ≠ .x11 → u.getReg x = s.getReg x) ∧
      u.mem = (writeLinks s (.seen t base) i ⟨0,0,0,1⟩).mem :=
  init_link seenInit_code (by decide) (by decide) h hi hp ha

/-! ## Canonical pair key from the two halfword owner loads -/

theorem owner_pair_bits {x y : ℕ} (hx : x < 2^16) (hy : y < 2^16) :
    (addr x <<< 16) ||| addr y = addr (pairId x y) := by
  simp only [addr,BitVec.toNat_eq,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64),
    Nat.mod_eq_of_lt (by omega : y < 2^64)]
  have hs : x <<< 16 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  rw [Nat.mod_eq_of_lt hs,← Nat.shiftLeft_add_eq_or_of_lt hy,Nat.shiftLeft_eq,pairId]
  omega

theorem owner_pair {s : MachineState} {i j : ℕ} (hi : i < 160000) (hj : j < 160000)
    (hp : s.pc = 0x4ba0) (ha : s.getReg .x22 = 9385616)
    (hx : (s.getReg .x20).toNat % 2^32 = i) (hy : (s.getReg .x19).toNat % 2^32 = j) :
    ∃ u, Steps signImage s 10 10 u ∧ u.pc = 0x4bc8 ∧
      u.getReg .x10 = addr (pairId (half s (ownerAt i)) (half s (ownerAt j))) ∧
      u.mem = s.mem ∧ RegsPreserved [.x10,.x11,.x24,.x25] s u := by
  let a := ownerARun.res.toState s
  have sa : Steps signImage s 3 3 a := symRun_sound ownerARun ownerA_at s hp (by trivial)
  have ax : a.getReg .x10 = addr (ownerAt i) := by
    change s.getReg .x22 + ((s.getReg .x20 <<< 32) >>> 31) = _
    rw [ha];exact owner_index _ _ hi hx
  let b := (a.setReg .x10 (addr (half s (ownerAt i)))).setPC 0x4bb0
  have sb : Steps signImage a 1 1 b := load (ownerFirst_fetch a rfl) ax (owner_valid hi).1
  let c := ownerBRun.res.toState b
  have sc : Steps signImage b 3 3 c := symRun_sound ownerBRun ownerB_at b rfl (by trivial)
  have cy : c.getReg .x11 = addr (ownerAt j) := by
    change s.getReg .x22 + ((s.getReg .x19 <<< 32) >>> 31) = _
    rw [ha];exact owner_index _ _ hj hy
  let d := (c.setReg .x11 (addr (half s (ownerAt j)))).setPC 0x4bc0
  have sd : Steps signImage c 1 1 d := load (ownerSecond_fetch c rfl) cy (owner_valid hj).1
  have se := symRun_sound ownerPackRun ownerPack_at d rfl (by trivial)
  refine ⟨_,(((sa.trans sb).trans sc).trans sd).trans se,rfl,?_,rfl,?_⟩
  · exact owner_pair_bits (s.getHalfword (addr (ownerAt i))).isLt
      (s.getHalfword (addr (ownerAt j))).isLt
  · let rs : List Reg := [.x10,.x11,.x24,.x25]
    have ra : RegsPreserved rs s a := SymState.regsPreserved rfl s _
    have rc : RegsPreserved rs b c := SymState.regsPreserved rfl b _
    have re : RegsPreserved rs d (ownerPackRun.res.toState d) := SymState.regsPreserved rfl d _
    intro x h
    have n1 : Reg.x10 ≠ x := fun q => h (q ▸ (by decide : Reg.x10 ∈ rs))
    have n2 : Reg.x11 ≠ x := fun q => h (q ▸ (by decide : Reg.x11 ∈ rs))
    exact (re x h).trans ((MachineState.getReg_setReg_ne _ _ _ _ n2).trans
      ((rc x h).trans ((MachineState.getReg_setReg_ne _ _ _ _ n1).trans (ra x h))))

def side (high : Bool) : Field := if high then .high else .low

theorem child_ptr (d : Table) (i : ℕ) (high : Bool) :
    addr d.links + ((addr i <<< 3) - (addr i <<< 1)) + (addr high.toNat <<< 1) =
      addr (link d i (side high)) := by
  rw [← link_index]
  cases high <;> rfl

theorem pair_child {s : MachineState} {n i : ℕ} (h : Layout .pairs n) (hi : Index n i)
    (high : Bool) (hp : s.pc = 0x4eac) (hb : s.getReg .x10 = addr (Table.links .pairs))
    (hj : s.getReg .x15 = addr i) (hx : s.getReg .x5 = addr i <<< 3)
    (hs : s.getReg .x16 = addr high.toNat) :
    let p := link .pairs i (side high)
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x4ec4 ∧
      u.getReg .x16 = addr p ∧ u.getReg .x15 = addr (half s p) ∧
      u.mem = s.mem ∧ RegsPreserved [.x15,.x16] s u := by
  let v := pairChildRun.res.toState s
  have st : Steps signImage s 5 5 v := symRun_sound pairChildRun pairChild_at s hp (by trivial)
  have ptr : v.getReg .x16 = addr (link .pairs i (side high)) := by
    change s.getReg .x10 + (s.getReg .x5 - (s.getReg .x15 <<< 1)) +
      (s.getReg .x16 <<< 1) = _
    rw [hb,hj,hx,hs,child_ptr]
  have su := load (pairRead_fetch v rfl) ptr (h.link_valid hi _).1
  refine ⟨_,st.trans su,rfl,ptr,rfl,rfl,?_⟩
  have keep : RegsPreserved [.x15,.x16] s v := SymState.regsPreserved rfl s _
  intro x hx
  have ne : Reg.x15 ≠ x := fun q => hx (q ▸ (by decide : Reg.x15 ∈ [.x15,.x16]))
  rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ ne,keep x hx]

theorem seen_child {s : MachineState} {t base n i : ℕ} (h : Layout (.seen t base) n)
    (hi : Index n i) (high : Bool) (hp : s.pc = 0x4fd4)
    (hb : s.getReg .x10 = addr (Table.links (.seen t base)))
    (hj : s.getReg .x9 = addr i) (hs : s.getReg .x14 = addr high.toNat) :
    let p := link (.seen t base) i (side high)
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x4ff0 ∧
      u.getReg .x14 = addr p ∧ u.getReg .x9 = addr (half s p) ∧
      u.mem = s.mem ∧ RegsPreserved [.x6,.x9,.x14] s u := by
  let v := seenChildRun.res.toState s
  have st : Steps signImage s 6 6 v := symRun_sound seenChildRun seenChild_at s hp (by trivial)
  have ptr : v.getReg .x14 = addr (link (.seen t base) i (side high)) := by
    change s.getReg .x10 + ((s.getReg .x9 <<< 3) - (s.getReg .x9 <<< 1)) +
      (s.getReg .x14 <<< 1) = _
    rw [hb,hj,hs,child_ptr]
  have su := load (seenRead_fetch v rfl) ptr (h.link_valid hi _).1
  refine ⟨_,st.trans su,rfl,ptr,rfl,rfl,?_⟩
  have keep : RegsPreserved [.x6,.x9,.x14] s v := SymState.regsPreserved rfl s _
  intro x hx
  have ne : Reg.x9 ≠ x := fun q => hx (q ▸ (by decide : Reg.x9 ∈ [.x6,.x9,.x14]))
  rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ ne,keep x hx]

/-! ## Loading a seen dictionary -/

private theorem row_index (t : ℕ) :
    ((addr t <<< 7) - (addr t <<< 4)) = addr (112*t) := by
  simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,addr,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

private theorem row_ptr (t : ℕ) :
    addr (112*t) + 2531744#64 = addr (treeAt t 5) := by
  change addr (112*t) + addr 2531744 = _
  rw [addr,addr,BitVec.ofNat_add_ofNat,addr,treeAt]
  congr 1
  omega

private theorem signed_base {b : ℕ} (hb : b < 160000) :
    ((addr b).truncate 32).signExtend 64 = addr b := by
  have hm : ((addr b).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm,BitVec.toNat_eq,
    BitVec.toNat_setWidth,BitVec.truncate,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]
  omega

private theorem read_base {s : MachineState} {t base : ℕ} (h : s.getReg .x10 = addr t)
    (m : s.getMem (addr (treeAt t 5)) = addr base) (low : 2 ≤ base) (high : base < 160000) :
    (extractWord32 (s.getMem (((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) +
      2531744#64)) 0).signExtend 64 + 18446744073709551615#64 = addr (base-1) := by
  rw [h,row_index,row_ptr,m,extractWord32,show (0*32 : ℕ) = 0 from rfl,
    BitVec.ushiftRight_zero,signed_base high,BitVec.toNat_eq,BitVec.toNat_add]
  simp only [addr,BitVec.toNat_ofNat]
  omega

private theorem root_ptr (t b : ℕ) :
    (addr t <<< 1) + 3286416#64 = addr (Table.rootAt (.seen t b)) := by
  rw [add_comm,addr,BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 1 = BitVec.ofNat 64 2 from rfl,BitVec.ofNat_mul_ofNat,Nat.mul_comm t 2]
  exact (BitVec.ofNat_add 3286416 (2*t)).symm

private theorem links_ptr (t b : ℕ) (hi : b ≤ 160000) :
    ((addr (b-1) <<< 32 >>> 29) - (addr (b-1) <<< 32 >>> 31)) + 9929624#64 =
      addr (Table.links (.seen t b)) := by
  have high : (b-1)*2^32 < 2^64 := by omega
  have sh : (addr (b-1) <<< 32).toNat = (b-1)*2^32 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b-1 < 2^64 by omega),Nat.mod_eq_of_lt high]
  have hn : (addr (b-1) <<< 32 >>> 29) = addr (8*(b-1)) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,sh,Nat.shiftRight_eq_div_pow,addr,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have hs : (addr (b-1) <<< 32 >>> 31) = addr (2*(b-1)) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,sh,Nat.shiftRight_eq_div_pow,addr,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  rw [hn,hs,addr,addr,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
    show 8*(b-1) - 2*(b-1) = 6*(b-1) by omega,add_comm]
  exact (BitVec.ofNat_add 9929624 (6*(b-1))).symm

private theorem postPtr (w : MachineState) :
    (seenPostRun.res.toState w).getReg .x10 =
      ((w.getReg .x12 >>> 29) - w.getReg .x15) + 9929624#64 := by
  simp only [Result.toState,SymState.toState_getReg,seenPostRun.res,RegFile.get,E.eval,
    BinOp.eval]
  rfl

theorem seen_start {s : MachineState} {t base n : ℕ} (pc : s.pc = 0x4f48)
    (h : Layout (.seen t base) n) (hbase : base < 160000)
    (hx : s.getReg .x10 = addr t) (m : s.getMem (addr (treeAt t 5)) = addr base) :
    let d := Table.seen t base
    ∃ u, Steps signImage s 20 20 u ∧ u.pc = 0x4f98 ∧
      u.getReg .x10 = addr d.links ∧ u.getReg .x13 = addr (base-1) ∧
      u.getReg .x14 = addr d.rootAt ∧ u.getReg .x9 = addr (half s d.rootAt) ∧
      u.getReg .x11 = s.getReg .x11 ∧ u.mem = s.mem := by
  obtain ⟨_,hl,ht,hb,_⟩ := h
  have ok := (tree_valid ht (f := 5) (by decide)).1
  have ob : seenPreRun.res.obligs s := by
    simp only [Result.obligs,seenPreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hx]
    change ((addr t <<< 7) - (addr t <<< 4)).toNat % 8 = 0 ∧
      accessValid (((addr t <<< 7) - (addr t <<< 4)) + 2531744#64) 4 = true
    rw [row_index,row_ptr]
    refine ⟨?_,accessValid_of_nat _ _ ?_ ?_⟩
    · rw [addr,BitVec.toNat_ofNat];omega
    · rw [ok.nat];unfold MEMORY_BYTES;have := ok.space;omega
    · rw [ok.nat];have := ok.mod;omega
  let v := seenPreRun.res.toState s
  have sv : Steps signImage s 14 14 v := symRun_sound seenPreRun seenPre_at s pc ob
  have r13 : v.getReg .x13 = addr (base-1) := read_base hx m hb hbase
  have r14 : v.getReg .x14 = addr (Table.rootAt (.seen t base)) := by
    change (s.getReg .x10 <<< 1) + 3286416#64 = _
    rw [hx,root_ptr]
  have hr : Layout (.seen t base) 0 := ⟨by decide,by omega,ht,hb,by omega⟩
  let w := (v.setReg .x9 (addr (half s (Table.rootAt (.seen t base))))).setPC 0x4f84
  have sw : Steps signImage v 1 1 w := load (seenRoot_fetch v rfl) r14 hr.root.1
  have su := symRun_sound seenPostRun seenPost_at w rfl (by trivial)
  refine ⟨_,(sv.trans sw).trans su,rfl,?_,r13,r14,rfl,rfl,rfl⟩
  have r12 : w.getReg .x12 = v.getReg .x13 <<< 32 := rfl
  have r15 : w.getReg .x15 = v.getReg .x13 <<< 32 >>> 31 := rfl
  rw [postPtr,r12,r15,r13,links_ptr t base (by omega)]

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Image

/-!
# Tracing the two dictionary descents

Each unequal comparison saves the incoming pointer and selects the next
one. Both loops leave the final pointer in a register, pointing either to
a matching local ID or to the null link where insertion can take place.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Walk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def moves (t : Tree) (key : ℕ) := (seek t key).path.map slot

def pushed (p : Slot) (xs : List Slot) := (p :: xs).take xs.length

def last : Slot → List Slot → Slot
  | p,[] => p
  | _,x :: xs => last x xs

theorem pushed_len (p : Slot) (xs : List Slot) :
    (pushed p xs).length = xs.length := by simp [pushed]

theorem pushed_cons (p x : Slot) (xs : List Slot) :
    pushed p (x::xs) = p :: pushed x xs := by
  simp only [pushed,List.length_cons,List.take_succ_cons]

def keyOK (d : Table) (k : ℕ) := k < 2^keyWidth d

def per : Table → ℕ
  | .pairs => 16
  | .seen _ _ => 29

def compareCost : Table → ℕ
  | .pairs => 4
  | .seen _ _ => 14

def bound (d : Table) (xs : List Slot) (j : ℕ) :=
  per d * xs.length + if j = 0 then 0 else compareCost d

def startPC : Table → ℕ → Word
  | .pairs,j => if j = 0 then 0x4ed0 else 0x4e90
  | .seen _ _,j => if j = 0 then 0x5048 else 0x4ffc

def endPC : Table → ℕ → Word
  | .pairs,j => if j = 0 then 0x4ed0 else 0x4f18
  | .seen _ _,j => if j = 0 then 0x5048 else 0x5084

def changed : Table → List Reg
  | .pairs => [.x5,.x6,.x12,.x15,.x16,.x17]
  | .seen _ _ => [.x5,.x6,.x7,.x9,.x12,.x14,.x28,.x29]

/-- Register contents at the head of a loop and on its two exits. -/
def Cursor (d : Table) (sp k i : ℕ) (p : Slot) (j : ℕ) (s : MachineState) : Prop :=
  s.getReg .x10 = addr d.links ∧ s.getReg .x12 = addr i ∧
  match d with
  | .pairs =>
    s.getReg .x13 = addr k ∧ s.getReg .x14 = addr (d.keyAt 0) ∧
    s.getReg .x15 = addr j ∧ s.getReg .x16 = addr (pointer d p) ∧
    s.getReg .x17 = addr (pathAt sp i)
  | .seen _ base =>
    s.getReg .x5 = addr (pathAt sp i) ∧ s.getReg .x9 = addr j ∧
    s.getReg .x13 = addr (base-1) ∧ s.getReg .x14 = addr (pointer d p) ∧
    s.getReg .x15 = 3288464 ∧
    (s.getReg .x16).toNat + (s.getReg .x17).toNat * 2^64 = k

def Stack (s : MachineState) (d : Table) (sp i : ℕ) (xs : List Slot) :=
  ∀ j x, xs[j]? = some x → s.getMem (addr (pathAt sp (i+j))) = addr (pointer d x)

structure Saved (s u : MachineState) (d : Table) (sp i : ℕ) (xs : List Slot) : Prop where
  stack : Stack u d sp i xs
  rest : ∀ p : Word, p.toNat < pathAt sp i ∨ pathAt sp (i+xs.length) ≤ p.toNat →
      u.getMem p = s.getMem p

theorem saved_empty {s u : MachineState} (h : u.mem = s.mem) (d : Table) (sp i : ℕ) :
    Saved s u d sp i [] := by
  constructor
  · intro j x hx;simp at hx
  · intro p _;unfold MachineState.getMem;rw [h]

theorem Saved.cons {s v u : MachineState} {d : Table} {sp i : ℕ} {p : Slot}
    {xs : List Slot} (h : Saved v u d sp (i+1) xs)
    (frame : PathFrame sp) (hi : i < 32)
    (m : v.mem = (writeW s (pathAt sp i) (pointer d p)).mem) :
    Saved s u d sp i (p::xs) := by
  have hv := (path_valid frame hi).1
  constructor
  · intro j x hx
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
      subst x
      rw [Nat.add_zero,h.rest _ (by left;rw [hv.nat];unfold pathAt;omega)]
      unfold MachineState.getMem
      rw [m]
      exact MachineState.getMem_setMem_eq
    | succ j =>
      rw [List.getElem?_cons_succ] at hx
      rw [show i+j.succ = i+1+j by omega];exact h.stack _ _ hx
  · intro q hq
    rw [List.length_cons] at hq
    rw [h.rest q (by unfold pathAt at *;omega)]
    have ne : q ≠ addr (pathAt sp i) := by
      rw [ne_eq,BitVec.toNat_eq,hv.nat];unfold pathAt at *;omega
    unfold MachineState.getMem
    rw [m]
    exact MachineState.getMem_setMem_ne ne

theorem Saved.body {s u : MachineState} {d : Table} {sp i : ℕ} {xs : List Slot}
    (h : Saved s u d sp i xs) (frame : PathFrame sp) :
    ∀ p : Word, p.toNat < 12859520 → u.getMem p = s.getMem p := by
  intro p hp
  have := frame.low
  exact h.rest _ (.inl (by unfold pathAt;omega))

theorem stored_stack {s u : MachineState} {d : Table} {n sp i : ℕ} {t : Tree}
    (h : Stored (read s d) t) (v : Valid n t) (hd : Layout d n)
    (frame : PathFrame sp) (hi : i < 32) (p : ℕ)
    (m : u.mem = (writeW s (pathAt sp i) p).mem) : Stored (read u d) t := by
  have a := path_valid frame hi
  have keep (q : ℕ) (hq : Aligned q 2) (aux : Aux q) :
      half u q = half s q := by
    have eq : half u q = half (writeW s (pathAt sp i) p) q := by
      unfold half MachineState.getHalfword MachineState.getMem;rw [m]
    rw [eq,half_writeW s p a.1 hq]
    unfold Aux at aux;have := a.2.2.2;omega
  have same (q : ℕ) (hq : Aligned q 8) (aux : Payload q) :
      word u q = word s q := by
    have ne : addr q ≠ addr (pathAt sp i) := by
      rw [ne_eq,BitVec.toNat_eq,hq.nat,a.1.nat]
      unfold Payload at aux;have := a.2.2.2;omega
    have eq : word u q = word (writeW s (pathAt sp i) p) q := by
      unfold word MachineState.getMem;rw [m]
    rw [eq,word,writeW,MachineState.getMem_setMem_ne ne];rfl
  apply h.preserve
  intro x hx
  have ix : Index n x.id := v.ids x hx
  have keyeq : key u d x.id = key s d x.id := by
    have lo := same _ (hd.key ix).1 (hd.key ix).2
    cases d with
    | pairs => exact lo
    | seen t b => simp only [key,lo,same _ (hd.hiKey ix).1 (hd.hiKey ix).2]
  have field (f : Field) := keep _ (hd.link_valid ix f).1 (hd.link_valid ix f).2.1
  simp only [Memory.read,keyeq,field]

structure Context (d : Table) (n sp k : ℕ) : Prop where
  layout : Layout d n
  frame : PathFrame sp
  key : keyOK d k

structure Head (d : Table) (n sp k i : ℕ) (p : Slot) (j : ℕ) (s : MachineState) : Prop where
  ctx : Context d n sp k
  slot : SlotOK n p
  index : Index n j
  space : i < 32
  pc : s.pc = startPC d j
  regs : Cursor d sp k i p j s

def advance (s : MachineState) (d : Table) (sp k i : ℕ) (p q : Slot) (u : MachineState) :=
    u.pc = startPC d (half s (pointer d q)) ∧
    Cursor d sp k (i+1) q (half s (pointer d q)) u ∧
    RegsPreserved (changed d) s u ∧
    u.mem = (writeW s (pathAt sp i) (pointer d p)).mem

structure Iteration (d : Table) : Prop where
  hit : ∀ {s n sp k i p j}, Head d n sp k i p j s → k = key s d j →
    ∃ u, Steps signImage s (compareCost d) (compareCost d) u ∧ u.pc = endPC d j ∧
      Cursor d sp k i p j u ∧ RegsPreserved (changed d) s u ∧ u.mem = s.mem
  left : ∀ {s n sp k i p j}, Head d n sp k i p j s → k < key s d j →
    ∃ u c, Steps signImage s c c u ∧ c ≤ per d ∧ advance s d sp k i p (.low j) u
  right : ∀ {s n sp k i p j}, Head d n sp k i p j s → key s d j < k →
    ∃ u c, Steps signImage s c c u ∧ c ≤ per d ∧ advance s d sp k i p (.high j) u

def finish (s : MachineState) (d : Table) (sp k i : ℕ) (p : Slot)
    (xs : List Slot) (j : ℕ) : Prop :=
  ∃ u c, Steps signImage s c c u ∧ c ≤ bound d xs j ∧ u.pc = endPC d j ∧
    Cursor d sp k (i+xs.length) (last p xs) j u ∧ RegsPreserved (changed d) s u ∧
    Saved s u d sp i (pushed p xs)

theorem finish.cons {s v : MachineState} {d : Table} {sp k i j c : ℕ} {p q : Slot}
    {xs : List Slot} (frame : PathFrame sp) (hi : i < 32)
    (st : Steps signImage s c c v) (le : c ≤ per d) (r : RegsPreserved (changed d) s v)
    (m : v.mem = (writeW s (pathAt sp i) (pointer d p)).mem)
    (h : finish v d sp k (i+1) q xs j) : finish s d sp k i p (q :: xs) j := by
  obtain ⟨u,w,b,hb,pc,regs,pres,save⟩ := h
  refine ⟨u,_,st.trans b,?_,pc,?_,fun x hx => (pres x hx).trans (r x hx),?_⟩
  · unfold bound at *
    rw [List.length_cons,Nat.mul_succ];omega
  · rw [List.length_cons,last,show i+(xs.length+1) = i+1+xs.length by omega]
    exact regs
  · rw [pushed_cons];exact save.cons frame hi m

theorem walk {d : Table} {n sp k i : ℕ} {s : MachineState} {p : Slot} {t : Tree}
    (iter : Iteration d) (ctx : Context d n sp k)
    (v : Valid n t) (m : Stored (Memory.read s d) t) (hp : SlotOK n p)
    (space : i + height t ≤ 32)
    (pc : s.pc = startPC d (root t)) (regs : Cursor d sp k i p (root t) s) :
    finish s d sp k i p (moves t k) (root (seek t k).here) := by
  induction t generalizing s i p with
  | nil =>
    have eq : startPC d 0 = endPC d 0 := by cases d <;> rfl
    exact ⟨s,0,Steps.refl _,Nat.zero_le _,pc.trans eq,regs,RegsPreserved.refl _ _,
      saved_empty rfl ..⟩
  | node l a r il ir =>
    obtain ⟨hl,hr,ia,an⟩ := v.children
    obtain ⟨ha,ml,mr⟩ := m
    have eq : key s d a.id = a.key := congrArg Cell.key ha
    rw [height] at space
    have hd : Head d n sp k i p a.id s := ⟨ctx,hp,⟨ia,an⟩,by omega,pc,regs⟩
    rcases Nat.lt_trichotomy k a.key with lt|hit|gt
    · obtain ⟨u,c,st,cost,pc',regs',keep,mem⟩ := iter.left hd (lt.trans_eq eq.symm)
      have next : half s (pointer d (.low a.id)) = root l := congrArg Cell.low ha
      rw [next] at pc' regs'
      have st' := stored_stack ml hl ctx.layout ctx.frame hd.space _ mem
      have rest := il hl st' (p := .low a.id) ⟨ia,an⟩ (by omega) pc' regs'
      simp only [moves,seek,if_neg (Nat.ne_of_lt lt),if_pos lt,List.map_cons,slot]
      exact finish.cons ctx.frame hd.space st cost keep mem rest
    · obtain ⟨u,st,pc',regs',keep,mem⟩ := iter.hit hd (hit.trans eq.symm)
      simp only [moves,seek,if_pos hit,List.map_nil,root]
      refine ⟨u,_,st,?_,pc',regs',keep,saved_empty mem ..⟩
      simp [bound,show a.id ≠ 0 by omega]
    · obtain ⟨u,c,st,cost,pc',regs',keep,mem⟩ := iter.right hd (eq.trans_lt gt)
      have next : half s (pointer d (.high a.id)) = root r := congrArg Cell.high ha
      rw [next] at pc' regs'
      have st' := stored_stack mr hr ctx.layout ctx.frame hd.space _ mem
      have rest := ir hr st' (p := .high a.id) ⟨ia,an⟩ (by omega) pc' regs'
      simp only [moves,seek,if_neg (Nat.ne_of_gt gt),if_neg (Nat.not_lt_of_ge gt.le),
        List.map_cons,slot]
      exact finish.cons ctx.frame hd.space st cost keep mem rest

theorem cost_le (t : Tree) (d : Table) (k : ℕ) :
    bound d (moves t k) (root (seek t k).here) ≤ per d * height t := by
  have h := comparisons_le t k
  have le : compareCost d ≤ per d := by cases d <;> simp [compareCost,per]
  simp only [comparisons,lookup] at h
  simp only [bound,moves,List.length_map]
  cases eq : (seek t k).here with
  | nil =>
    simp only [root,if_true,add_zero]
    exact Nat.mul_le_mul_left _ (path_le t k)
  | node l a r =>
    rw [eq,top,bonus] at h
    have := Nat.mul_le_mul_left (per d) h
    rw [Nat.mul_succ] at this
    split <;> omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Walk

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Walk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def pairCompareCode : List (BitVec 32) := [
  0x00379293#32, 0x00570333#32, 0x00033303#32, 0x06d30e63#32]
shrincs_block pairCompareRun := symRun {noAlias := true} pairCompareCode 0x4e90#64 4
theorem pairCompare_at : CodeAt signImage 0x4e90#64 pairCompareCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pairSaveCode : List (BitVec 32) := [
  0x0108b023#32, 0x0066b833#32, 0x00184813#32]
shrincs_block pairSaveRun := symRun {noAlias := true} pairSaveCode 0x4ea0#64 3
theorem pairSave_at : CodeAt signImage 0x4ea0#64 pairSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pairCountCode : List (BitVec 32) := [
  0x00160613#32, 0x00888893#32, 0xfc0792e3#32]
shrincs_block pairCountRun := symRun {noAlias := true} pairCountCode 0x4ec4#64 3
theorem pairCount_at : CodeAt signImage 0x4ec4#64 pairCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenCompareCode : List (BitVec 32) := [
  0x03049313#32, 0x03035313#32, 0x00668333#32, 0x02031313#32,
  0x01d35393#32, 0x01b35313#32, 0x40730333#32, 0x006783b3#32,
  0x0083b303#32, 0x0003b383#32, 0x0068ce33#32, 0x00784eb3#32,
  0x01ceee33#32, 0x040e0a63#32]
shrincs_block seenCompareRun := symRun {noAlias := true} seenCompareCode 0x4ffc#64 14
theorem seenCompare_at : CodeAt signImage 0x4ffc#64 seenCompareCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenSaveCode : List (BitVec 32) := [
  0x00e2b023#32, 0xf8689ae3#32]
shrincs_block seenSaveRun := symRun {noAlias := true} seenSaveCode 0x5034#64 2
theorem seenSave_at : CodeAt signImage 0x5034#64 seenSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenCmpHiCode : List (BitVec 32) := [
  0x0068b733#32]
shrincs_block seenCmpHiRun := symRun {noAlias := true} seenCmpHiCode 0x4fcc#64 1
theorem seenCmpHi_at : CodeAt signImage 0x4fcc#64 seenCmpHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenCmpLoCode : List (BitVec 32) := [
  0x00783733#32, 0xf91ff06f#32]
shrincs_block seenCmpLoRun := symRun {noAlias := true} seenCmpLoCode 0x503c#64 2
theorem seenCmpLo_at : CodeAt signImage 0x503c#64 seenCmpLoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenFlipCode : List (BitVec 32) := [
  0x00174713#32]
shrincs_block seenFlipRun := symRun {noAlias := true} seenFlipCode 0x4fd0#64 1
theorem seenFlip_at : CodeAt signImage 0x4fd0#64 seenFlipCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def seenCountCode : List (BitVec 32) := [
  0x00160613#32, 0x00828293#32, 0x04048863#32]
shrincs_block seenCountRun := symRun {noAlias := true} seenCountCode 0x4ff0#64 3
theorem seenCount_at : CodeAt signImage 0x4ff0#64 seenCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def next (j : ℕ) (high : Bool) : Slot := if high then .high j else .low j

theorem next_ptr (d : Table) (j : ℕ) (high : Bool) :
    pointer d (next j high) = link d j (Image.side high) := by
  cases high <;> rfl

theorem plus (a b : ℕ) : addr a + addr b = addr (a+b) :=
  (BitVec.ofNat_add a b).symm

theorem pair_ptr (j : ℕ) :
    addr (Table.keyAt .pairs 0) + (addr j <<< 3) = addr (Table.keyAt .pairs j) := by
  simp only [Table.keyAt,addr,BitVec.shiftLeft_eq_mul_twoPow]
  rw [show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl,BitVec.ofNat_mul_ofNat,
    Nat.mul_comm j 8]
  exact (BitVec.ofNat_add 9705624 (8*j)).symm

theorem plus8 (sp i : ℕ) : addr (pathAt sp i) + 8#64 = addr (pathAt sp (i+1)) := by
  rw [show (8#64 : Word) = addr 8 from rfl,plus]
  congr 1

theorem half_stack {s v : MachineState} {n sp i j : ℕ} {p : Slot}
    {d : Table} (frame : PathFrame sp) (space : i < 32)
    (layout : Layout d n) (hi : Index n j)
    (m : v.mem = (writeW s (pathAt sp i) (pointer d p)).mem) (high : Bool) :
    half v (pointer d (next j high)) = half s (pointer d (next j high)) := by
  rw [next_ptr]
  have a := path_valid frame space
  have b := layout.link_valid hi (Image.side high)
  have eq : half v (link d j (Image.side high)) =
      half (writeW s (pathAt sp i) (pointer d p)) (link d j (Image.side high)) := by
    unfold half MachineState.getHalfword MachineState.getMem;rw [m]
  rw [eq,half_writeW s _ a.1 b.1]
  have := b.2.1;unfold Aux at this;have := a.2.2.2;omega

theorem half_zero (s : MachineState) (j : ℕ) :
    addr (half s j) = 0#64 ↔ half s j = 0 := by
  have h : half s j < 2^64 := by
    unfold half;have := (s.getHalfword (addr j)).isLt;omega
  rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h];rfl

theorem flag (x y : Word) :
    ((if x.ult y then 1#64 else 0#64) ^^^ 1#64) = addr (decide (y.toNat ≤ x.toNat)).toNat := by
  by_cases h : x.toNat < y.toNat
  · simp only [BitVec.ult,h,decide_true,if_true,decide_eq_false (Nat.not_le_of_lt h)]
    rfl
  · simp only [BitVec.ult,h,decide_false,Bool.false_eq_true,if_false,
      decide_eq_true (Nat.le_of_not_lt h)]
    rfl

theorem branch (x : Word) {k : ℕ} (hk : k < 2^64) :
    (x == addr k) = true ↔ k = x.toNat := by
  rw [beq_iff_eq,BitVec.toNat_eq,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hk];exact eq_comm

theorem writeW_val (s : MachineState) (p v : ℕ) (z : Word) :
    (if z = addr p then addr v else s.getMem z) = (writeW s p v).mem z := by
  split
  · subst z;exact MachineState.getMem_setMem_eq.symm
  · next h => exact (MachineState.getMem_setMem_ne h).symm

theorem writeW_congr {s a : MachineState} (m : a.mem = s.mem) (p v : ℕ) :
    (writeW a p v).mem = (writeW s p v).mem := by
  funext z;rw [← writeW_val,← writeW_val];unfold MachineState.getMem;rw [m]

theorem pair_test {s : MachineState} {n sp k i j : ℕ} {p : Slot}
    (h : Head .pairs n sp k i p j s) :
    ∃ u, Steps signImage s 4 4 u ∧
      u.pc = (if k = key s .pairs j then 0x4f18 else 0x4ea0) ∧
      Cursor .pairs sp k i p j u ∧ RegsPreserved (changed .pairs) s u ∧ u.mem = s.mem ∧
      u.getReg .x5 = addr j <<< 3 ∧ u.getReg .x6 = s.getMem (addr (Table.keyAt .pairs j)) := by
  have hn : j ≠ 0 := Nat.ne_of_gt h.index.1
  have pc := h.pc
  rw [startPC,if_neg hn] at pc
  obtain ⟨hb,hi,hk,ha,hj,hd,hs⟩ := h.regs
  have ptr : s.getReg .x14 + (s.getReg .x15 <<< 3) = addr (Table.keyAt .pairs j) := by
    rw [ha,hj,pair_ptr]
  have ob : pairCompareRun.res.obligs s := by
    simp only [Result.obligs,pairCompareRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (s.getReg .x14 + (s.getReg .x15 <<< 3) + 0#64) 8 = true
    rw [BitVec.add_zero,ptr]
    exact (h.ctx.layout.key h.index).1.valid
  have st := symRun_sound pairCompareRun pairCompare_at s pc ob
  refine ⟨_,st,?_,⟨hb,hi,hk,ha,hj,hd,hs⟩,SymState.regsPreserved rfl s _,rfl,?_,?_⟩
  · change (if s.getMem (s.getReg .x14 + (s.getReg .x15 <<< 3)) == s.getReg .x13
      then 0x4f18 else 0x4ea0) = _
    have ok : k < 2^64 := h.ctx.key
    simp only [ptr,hk,branch _ ok];rfl
  · change s.getReg .x15 <<< 3 = _
    rw [hj]
  · exact congrArg s.getMem ptr

theorem pair_miss {s : MachineState} {n sp k i j : ℕ} {p : Slot}
    (h : Head .pairs n sp k i p j s) (ne : k ≠ key s .pairs j) :
    ∃ u, Steps signImage s 16 16 u ∧
      advance s .pairs sp k i p (next j (decide (key s .pairs j ≤ k))) u := by
  obtain ⟨a,sa,pa,cura,ra,ma,ax,ay⟩ := pair_test h
  rw [if_neg ne] at pa
  obtain ⟨hb,hi,hk,ha,hj,hd,hs⟩ := cura
  let high := decide (key s .pairs j ≤ k)
  let b := pairSaveRun.res.toState a
  have ob : pairSaveRun.res.obligs a := by
    simp only [Result.obligs,pairSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    rw [BitVec.add_zero,hs]
    exact (path_valid h.ctx.frame h.space).1.valid
  have sb : Steps signImage a 3 3 b := symRun_sound pairSaveRun pairSave_at a pa ob
  have rb : RegsPreserved (changed .pairs) a b := SymState.regsPreserved rfl a _
  have mb : b.mem = (writeW s (pathAt sp i) (pointer .pairs p)).mem := by
    funext z
    change (if z = a.getReg .x17 + 0#64 then a.getReg .x16 else a.getMem z) = _
    rw [BitVec.add_zero,hs,hd,writeW_val,writeW_congr ma]
  have dir : b.getReg .x16 = addr high.toNat := by
    change ((if (a.getReg .x13).ult (a.getReg .x6) then 1#64 else 0#64) ^^^ 1#64) = _
    have ok : k < 2^64 := h.ctx.key
    rw [flag,hk,ay,show (addr k).toNat = k from Nat.mod_eq_of_lt ok];rfl
  obtain ⟨c,sc,pc,cp,cj,mc,rc⟩ := Image.pair_child (s := b) h.ctx.layout h.index high
    rfl hb hj ax dir
  rw [← next_ptr] at cp cj
  rw [half_stack h.ctx.frame h.space h.ctx.layout h.index mb] at cj
  let u := pairCountRun.res.toState c
  have su : Steps signImage c 3 3 u := symRun_sound pairCountRun pairCount_at c pc (by trivial)
  have ru : RegsPreserved (changed .pairs) c u := SymState.regsPreserved rfl c _
  have rc' : RegsPreserved (changed .pairs) b c := rc.mono (by simp [changed])
  refine ⟨u,((sa.trans sb).trans sc).trans su,?_,?_,?_,mc.trans mb⟩
  · change (if c.getReg .x15 != 0#64 then 0x4e90 else 0x4ed0) = _
    simp only [cj,bne_iff_ne,ne_eq,half_zero,ite_not,startPC];rfl
  · refine ⟨(rc .x10 (by decide)).trans hb,?_,(rc .x13 (by decide)).trans hk,
      (rc .x14 (by decide)).trans ha,cj,cp,?_⟩
    · change c.getReg .x12 + 1#64 = _
      rw [rc .x12 (by decide)]
      exact (congrArg (· + 1#64) hi).trans (plus i 1)
    · change c.getReg .x17 + 8#64 = _
      rw [rc .x17 (by decide)]
      exact (congrArg (· + 8#64) hs).trans (plus8 sp i)
  · exact fun x hx => (ru x hx).trans ((rc' x hx).trans ((rb x hx).trans (ra x hx)))

theorem pairs : Iteration .pairs := by
  constructor
  · intro s n sp k i p j h e
    obtain ⟨u,st,pc,cur,r,m,_⟩ := pair_test h
    rw [if_pos e] at pc
    exact ⟨u,st,by rw [endPC,if_neg (Nat.ne_of_gt h.index.1)];exact pc,cur,r,m⟩
  · intro s n sp k i p j h lt
    obtain ⟨u,st,adv⟩ := pair_miss h (Nat.ne_of_lt lt)
    rw [decide_eq_false (Nat.not_le_of_lt lt)] at adv
    exact ⟨u,16,st,le_rfl,adv⟩
  · intro s n sp k i p j h gt
    obtain ⟨u,st,adv⟩ := pair_miss h (Nat.ne_of_gt gt)
    rw [decide_eq_true gt.le] at adv
    exact ⟨u,16,st,le_rfl,adv⟩

def masked (j : Word) := j <<< 48 >>> 48

theorem masked_id {j : ℕ} (hj : j < 2^16) : masked (addr j) = addr j := by
  rw [masked,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat]
  omega

def keyAddr (base j page : Word) :=
    page + (((base + masked j) <<< 32 >>> 27) - ((base + masked j) <<< 32 >>> 29))

theorem seen_ptr {n t base j : ℕ} (h : Layout (.seen t base) n) (hi : Index n j) :
    keyAddr (addr (base-1)) (addr j) 3288464 = addr (Table.keyAt (.seen t base) j) := by
  obtain ⟨hn,_,_,_,hb⟩ := h
  have := hi.2
  rw [keyAddr,masked_id (by omega),plus]
  let y := base-1+j
  have h1 : y*2^32 < 2^64 := by unfold y;omega
  have sh : (addr y <<< 32).toNat = y*2^32 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show y < 2^64 by omega),Nat.mod_eq_of_lt h1]
  have a : (addr y <<< 32 >>> 27) = addr (32*y) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,sh,Nat.shiftRight_eq_div_pow,addr,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have b : (addr y <<< 32 >>> 29) = addr (8*y) := by
    rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,sh,Nat.shiftRight_eq_div_pow,addr,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  rw [a,b,addr,addr,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
    show 32*y - 8*y = 24*y by omega]
  exact (BitVec.ofNat_add 3288464 (24*y)).symm

def joined (a b : Word) := a.toNat + b.toNat * 2^64

theorem match_joined (a b x y : Word) :
    (((a ^^^ x) ||| (b ^^^ y)) == 0#64) = true ↔ joined a b = joined x y := by
  rw [beq_iff_eq,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,BitVec.xor_eq_zero_iff,
    BitVec.toNat_eq,BitVec.toNat_eq]
  have ha := a.isLt
  have hx := x.isLt
  unfold joined
  omega

theorem joined_le_hi (a b x y : Word) (hne : b ≠ y) :
    decide (y.toNat ≤ b.toNat) = decide (joined x y ≤ joined a b) := by
  rw [ne_eq,BitVec.toNat_eq] at hne
  have ha := a.isLt
  have hx := x.isLt
  exact decide_eq_decide.mpr (by unfold joined;omega)

theorem joined_le_lo (a b x y : Word) (he : b = y) :
    decide (x.toNat ≤ a.toNat) = decide (joined x y ≤ joined a b) := by
  subst y;exact decide_eq_decide.mpr (by unfold joined;omega)

theorem seen_test {s : MachineState} {t base n sp k i j : ℕ} {p : Slot}
    (h : Head (.seen t base) n sp k i p j s) :
    let d := Table.seen t base
    ∃ u, Steps signImage s 14 14 u ∧
      u.pc = (if k = key s d j then 0x5084 else 0x5034) ∧
      Cursor d sp k i p j u ∧ RegsPreserved (changed d) s u ∧ u.mem = s.mem ∧
      joined (u.getReg .x7) (u.getReg .x6) = key s d j := by
  let d := Table.seen t base
  have hn : j ≠ 0 := Nat.ne_of_gt h.index.1
  have pc := h.pc
  rw [startPC,if_neg hn] at pc
  obtain ⟨hb,hi,hs,hj,ha,hd,hp,hk⟩ := h.regs
  let ptr := keyAddr (s.getReg .x13) (s.getReg .x9) (s.getReg .x15)
  have low : ptr = addr (d.keyAt j) := by
    unfold ptr;rw [ha,hj,hp,seen_ptr h.ctx.layout h.index]
  have high : ptr + 8#64 = addr (d.keyAt j + 8) := low ▸ plus _ 8
  have ob : seenCompareRun.res.obligs s := by
    simp only [Result.obligs,seenCompareRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (ptr + 0#64) 8 = true ∧ accessValid (ptr + 8#64) 8 = true
    rw [BitVec.add_zero,high,low]
    exact ⟨(h.ctx.layout.key h.index).1.valid,(h.ctx.layout.hiKey h.index).1.valid⟩
  have st := symRun_sound seenCompareRun seenCompare_at s pc ob
  have read : joined (s.getMem ptr) (s.getMem (ptr + 8#64)) = key s d j := by
    rw [high,low];rfl
  refine ⟨_,st,?_,⟨hb,hi,hs,hj,ha,hd,hp,hk⟩,SymState.regsPreserved rfl s _,rfl,read⟩
  change (if (((s.getReg .x16 ^^^ s.getMem ptr) |||
    (s.getReg .x17 ^^^ s.getMem (ptr + 8#64))) == 0#64) then 0x5084 else 0x5034) = _
  change joined (s.getReg .x16) (s.getReg .x17) = k at hk
  simp only [match_joined,hk,read];rfl

/-- The word used by SLTU depends on the preceding BNE. -/
theorem direction {a : MachineState} (pc : a.pc = 0x5034)
    {p q : ℕ} (hp : Aligned p 8) (hx : a.getReg .x5 = addr p) (hy : a.getReg .x14 = addr q) :
    let high := decide (joined (a.getReg .x7) (a.getReg .x6) ≤ joined (a.getReg .x16) (a.getReg .x17))
    ∃ b c, Steps signImage a c c b ∧ c ≤ 5 ∧ b.pc = 0x4fd4 ∧
      b.getReg .x14 = addr high.toNat ∧ RegsPreserved [.x14] a b ∧
      b.mem = (writeW a p q).mem := by
  let v := seenSaveRun.res.toState a
  have ob : seenSaveRun.res.obligs a := by
    simp only [Result.obligs,seenSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    rw [BitVec.add_zero,hx];exact hp.valid
  have sv : Steps signImage a 2 2 v := symRun_sound seenSaveRun seenSave_at a pc ob
  have mv : v.mem = (writeW a p q).mem := by
    funext z
    change (if z = a.getReg .x5 + 0#64 then a.getReg .x14 else a.getMem z) = _
    rw [BitVec.add_zero,hx,hy,writeW_val]
  have pv : v.pc = if a.getReg .x17 ≠ a.getReg .x6 then 0x4fcc else 0x503c := by
    change (if a.getReg .x17 != a.getReg .x6 then 0x4fcc else 0x503c) = _
    simp only [bne_iff_ne]
  by_cases he : a.getReg .x17 = a.getReg .x6
  · rw [if_neg (not_not.mpr he)] at pv
    let w := seenCmpLoRun.res.toState v
    have sw : Steps signImage v 2 2 w := symRun_sound seenCmpLoRun seenCmpLo_at v pv (by trivial)
    let b := seenFlipRun.res.toState w
    have sb : Steps signImage w 1 1 b := symRun_sound seenFlipRun seenFlip_at w rfl (by trivial)
    have rw' : RegsPreserved [.x14] v w := SymState.regsPreserved rfl v _
    have rb : RegsPreserved [.x14] w b := SymState.regsPreserved rfl w _
    have rv : RegsPreserved [.x14] a v := SymState.regsPreserved rfl a _
    refine ⟨b,_,(sv.trans sw).trans sb,le_rfl,rfl,?_,
      fun x hx => (rb x hx).trans ((rw' x hx).trans (rv x hx)),mv⟩
    change ((if (a.getReg .x16).ult (a.getReg .x7) then 1#64 else 0#64) ^^^ 1#64) = _
    rw [flag,joined_le_lo _ _ _ _ he]
  · rw [if_pos he] at pv
    let w := seenCmpHiRun.res.toState v
    have sw : Steps signImage v 1 1 w := symRun_sound seenCmpHiRun seenCmpHi_at v pv (by trivial)
    let b := seenFlipRun.res.toState w
    have sb : Steps signImage w 1 1 b := symRun_sound seenFlipRun seenFlip_at w rfl (by trivial)
    have rw' : RegsPreserved [.x14] v w := SymState.regsPreserved rfl v _
    have rb : RegsPreserved [.x14] w b := SymState.regsPreserved rfl w _
    have rv : RegsPreserved [.x14] a v := SymState.regsPreserved rfl a _
    refine ⟨b,_,(sv.trans sw).trans sb,by decide,rfl,?_,
      fun x hx => (rb x hx).trans ((rw' x hx).trans (rv x hx)),mv⟩
    change ((if (a.getReg .x17).ult (a.getReg .x6) then 1#64 else 0#64) ^^^ 1#64) = _
    rw [flag,joined_le_hi _ _ _ _ he]

theorem seen_miss {s : MachineState} {t base n sp k i j : ℕ} {p : Slot}
    (h : Head (.seen t base) n sp k i p j s) (ne : k ≠ key s (.seen t base) j) :
    let d := Table.seen t base
    ∃ u c, Steps signImage s c c u ∧ c ≤ 29 ∧
      advance s d sp k i p (next j (decide (key s d j ≤ k))) u := by
  let d := Table.seen t base
  obtain ⟨a,sa,pa,cura,ra,ma,ay⟩ := seen_test h
  rw [if_neg ne] at pa
  obtain ⟨hb,hi,hs,hj,ha,hd,hp,hk⟩ := cura
  let high := decide (key s d j ≤ k)
  obtain ⟨b,w,sb,cost,pb,dir,rb,mb⟩ := direction pa (path_valid h.ctx.frame h.space).1 hs hd
  change joined (a.getReg .x16) (a.getReg .x17) = k at hk
  rw [ay,hk] at dir
  have mem : b.mem = (writeW s (pathAt sp i) (pointer d p)).mem := by
    exact mb.trans (writeW_congr ma _ _)
  obtain ⟨c,sc,pc,cp,cj,mc,rc⟩ := Image.seen_child h.ctx.layout h.index high pb
    ((rb .x10 (by decide)).trans hb) ((rb .x9 (by decide)).trans hj) dir
  rw [← next_ptr] at cp cj
  rw [half_stack h.ctx.frame h.space h.ctx.layout h.index mem] at cj
  let u := seenCountRun.res.toState c
  have su : Steps signImage c 3 3 u := symRun_sound seenCountRun seenCount_at c pc (by trivial)
  have ru : RegsPreserved (changed (.seen t base)) c u := SymState.regsPreserved rfl c _
  have rc' : RegsPreserved (changed (.seen t base)) b c := rc.mono (by simp [changed])
  have rb' : RegsPreserved (changed (.seen t base)) a b := rb.mono (by simp [changed])
  have rx : RegsPreserved [.x6,.x9,.x14] a c :=
    rb.trans rc (by simp) (fun _ h => h)
  refine ⟨u,_,((sa.trans sb).trans sc).trans su,by omega,?_,?_,?_,mc.trans mem⟩
  · change (if c.getReg .x9 == 0#64 then 0x5048 else 0x4ffc) = _
    simp only [cj,beq_iff_eq,half_zero,startPC];rfl
  · refine ⟨(rx .x10 (by decide)).trans hb,?_,?_,cj,(rx .x13 (by decide)).trans ha,cp,
      (rx .x15 (by decide)).trans hp,?_⟩
    · change c.getReg .x12 + 1#64 = _
      rw [rx .x12 (by decide),hi];exact plus i 1
    · change c.getReg .x5 + 8#64 = _
      rw [rx .x5 (by decide),hs,plus8]
    · change joined (c.getReg .x16) (c.getReg .x17) = k
      rw [rx .x16 (by decide),rx .x17 (by decide),hk]
  · exact fun x hx => (ru x hx).trans ((rc' x hx).trans ((rb' x hx).trans (ra x hx)))

theorem seen (t base : ℕ) : Iteration (.seen t base) := by
  constructor
  · intro s n sp k i p j h e
    obtain ⟨u,st,pc,cur,r,m,_⟩ := seen_test h
    rw [if_pos e] at pc
    exact ⟨u,st,by rw [endPC,if_neg (Nat.ne_of_gt h.index.1)];exact pc,cur,r,m⟩
  · intro s n sp k i p j h lt
    obtain ⟨u,c,st,le,adv⟩ := seen_miss h (Nat.ne_of_lt lt)
    rw [decide_eq_false (Nat.not_le_of_lt lt)] at adv
    exact ⟨u,c,st,le,adv⟩
  · intro s n sp k i p j h gt
    obtain ⟨u,c,st,le,adv⟩ := seen_miss h (Nat.ne_of_gt gt)
    rw [decide_eq_true gt.le] at adv
    exact ⟨u,c,st,le,adv⟩

theorem iteration (d : Table) : Iteration d := by
  cases d with
  | pairs => exact pairs
  | seen t base => exact seen t base

/-- Common machine descent for both tables. The state starts immediately
after filling the loop registers. A null root is the zero-iteration case. -/
theorem descent {d : Table} {n sp k : ℕ} {s : MachineState} {t : Tree}
    (h : Rep s d n t) (frame : PathFrame sp) (hk : keyOK d k)
    (pc : s.pc = startPC d (root t)) (regs : Cursor d sp k 0 .initial (root t) s) :
    finish s d sp k 0 .initial (moves t k) (root (seek t k).here) := by
  have height := h.valid.max_height h.layout.1
  exact walk (iteration d) ⟨h.layout,frame,hk⟩ h.valid h.stored trivial (by omega) pc regs

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Walk
