import ShrincsGolfCandidate.Match.Tapered.MachineSignerInsert
import ShrincsGolfCandidate.Match.Tapered.MachineSignerInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-! ## The global queue arrays of signer fill -/
namespace Model
open Search (ptr32 headId head_bounded zero_head store32_same store32_other)

private def Array32 (base : ℕ) := base % 4 = 0 ∧ base + 4*160000 < 2^64

private theorem ptr32_nat {b i : ℕ} (h : Array32 b) (hi : i < 160000) :
    (ptr32 b i).toNat = b + 4*i := by
  unfold Array32 at h
  rw [ptr32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem ptr_align {b i : ℕ} (h : Array32 b) (hi : i < 160000) :
    (ptr32 b i).toNat % 4 = 0 := by
  rw [ptr32_nat h hi]
  have he := h.1
  omega

private theorem load32_store32_ne {s : MachineState} {a q : Word} {v : BitVec 32}
    (ha : a.toNat % 4 = 0) (hq : q.toNat % 4 = 0) (h : q ≠ a) :
    (s.setWord32 a v).getWord32 q = s.getWord32 q :=
  store32_other s a q v ha hq h

private theorem load32_store32_if {s : MachineState} {base a q : ℕ} {v : BitVec 32}
    (hr : Array32 base) (ha : a < 160000) (hq : q < 160000) :
    (s.setWord32 (ptr32 base a) v).getWord32 (ptr32 base q) =
      if q = a then v else s.getWord32 (ptr32 base q) := by
  by_cases he : q = a
  · subst q
    rw [if_pos rfl,store32_same]
  · rw [if_neg he,load32_store32_ne (ptr_align hr ha) (ptr_align hr hq)]
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat hr ha,ptr32_nat hr hq]
    omega

private theorem ptr_ranges_ne {a b i j : ℕ} (ha : Array32 a)
    (hb : Array32 b) (hi : i < 160000) (hj : j < 160000)
    (hd : a+4*160000 ≤ b ∨ b+4*160000 ≤ a) :
    ptr32 a i ≠ ptr32 b j := by
  rw [ne_eq,BitVec.toNat_eq,ptr32_nat ha hi,ptr32_nat hb hj]
  omega

private theorem keyRoom : Array32 keysBase := by unfold Array32;decide
private theorem hitRoom : Array32 hitsBase := by unfold Array32;decide
private theorem nextRoom : Array32 nextBase := by unfold Array32;decide

def BoundedTail (s : MachineState) (b : ℕ) := entry s b ≠ 0 → lastId s b < 160000

private theorem keyEq (i : ℕ) : SignerFill.key i = ptr32 keysBase i := rfl
private theorem tailEq (i : ℕ) : tail i = ptr32 hitsBase i := rfl
private theorem nextEq (i : ℕ) : linkAt i = ptr32 nextBase i := rfl

theorem enqueue_keys {s : MachineState} {id b j : ℕ}
    (hi : id < 160000) (hb : b < 160000) (hj : j < 160000)
    (htail : BoundedTail s b) :
    entry (enqueue s b id) j =
      if entry s b = 0#32 ∧ j = b then BitVec.ofNat 32 id else entry s j := by
  have hn (k : ℕ) (hk : k < 160000) := ptr_ranges_ne keyRoom nextRoom hj hk (by decide)
  have hh := ptr_ranges_ne keyRoom hitRoom hj hb (by decide)
  change (enqueue s b id).getWord32 (ptr32 keysBase j) = _
  rw [enqueue,clearLink,nextEq,load32_store32_ne (ptr_align nextRoom hi) (ptr_align keyRoom hj) (hn id hi),
    setTail,tailEq,load32_store32_ne (ptr_align hitRoom hb) (ptr_align keyRoom hj) hh,SignerFill.link,dest]
  simp only [keyEq,nextEq]
  split <;> rename_i hz
  · rw [load32_store32_if keyRoom hb hj];simp [hz];rfl
  · have ht' := htail hz
    rw [load32_store32_ne (ptr_align nextRoom ht') (ptr_align keyRoom hj) (hn _ ht')]
    rw [if_neg (fun h => hz h.1)];rfl

theorem enqueue_hits {s : MachineState} {id b j : ℕ}
    (hi : id < 160000) (hb : b < 160000) (hj : j < 160000)
    (htail : BoundedTail s b) :
    (enqueue s b id).getWord32 (ptr32 hitsBase j) =
      if j = b then BitVec.ofNat 32 id else s.getWord32 (ptr32 hitsBase j) := by
  have hn (k : ℕ) (hk : k < 160000) := ptr_ranges_ne hitRoom nextRoom hj hk (by decide)
  have hh := ptr_ranges_ne hitRoom keyRoom hj hb (by decide)
  rw [enqueue,clearLink,nextEq,load32_store32_ne (ptr_align nextRoom hi) (ptr_align hitRoom hj) (hn id hi),
    setTail,tailEq,load32_store32_if hitRoom hb hj,SignerFill.link,dest]
  simp only [keyEq,nextEq]
  by_cases he : j = b
  · simp [he]
  · rw [if_neg he,if_neg he]
    split <;> rename_i hz
    · rw [load32_store32_ne (ptr_align keyRoom hb) (ptr_align hitRoom hj) hh]
    · have ht' := htail hz
      rw [load32_store32_ne (ptr_align nextRoom ht') (ptr_align hitRoom hj) (hn _ ht')]

theorem enqueue_next {s : MachineState} {id b j : ℕ}
    (hi : id < 160000) (hb : b < 160000) (hj : j < 160000)
    (htail : BoundedTail s b) :
    (enqueue s b id).getWord32 (ptr32 nextBase j) =
      if j = id then 0 else
      if entry s b ≠ 0#32 ∧ j = lastId s b then BitVec.ofNat 32 id
      else s.getWord32 (ptr32 nextBase j) := by
  have hnr := ptr_ranges_ne nextRoom hitRoom hj hb (by decide)
  have hkr := ptr_ranges_ne nextRoom keyRoom hj hb (by decide)
  rw [enqueue,clearLink,nextEq,load32_store32_if nextRoom hi hj]
  by_cases he : j = id
  · simp [he]
  · rw [if_neg he,if_neg he,setTail,tailEq,
      load32_store32_ne (ptr_align hitRoom hb) (ptr_align nextRoom hj) hnr,SignerFill.link,dest]
    simp only [keyEq,nextEq]
    split <;> rename_i hz
    · rw [load32_store32_ne (ptr_align keyRoom hb) (ptr_align nextRoom hj) hkr]
      simp [hz]
    · rw [load32_store32_if nextRoom (htail hz) hj]
      simp [show entry s b ≠ 0#32 from hz]
/-- A physical bucket stores the first and last record, and links the intervening FIFO. -/
structure Chain (s : MachineState) (b : ℕ) (ids : List ℕ) : Prop where
  links : Search.Links s nextBase ids
  head : entry s b = BitVec.ofNat 32 (headId ids)
  tail : ids ≠ [] → lastId s b = ids.getLastD 0

theorem member_bound32 {s : MachineState} {base : ℕ} {ids : List ℕ} {i : ℕ}
    (hs : Search.Links s base ids) (hi : i ∈ ids) : i < 160000 := by
  induction ids with
  | nil => cases hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · exact hs.2.1
    · exact ih hs.2.2.2 hm

theorem last_bound {s : MachineState} {base : ℕ} {ids : List ℕ}
    (hs : Search.Links s base ids) : ids.getLastD 0 < 160000 := by
  cases ids with
  | nil => decide
  | cons i ids =>
    apply member_bound32 hs
    rw [List.getLastD_cons]
    exact List.getLastD_mem_cons

private theorem last_append_singleton (ids : List ℕ) (i a : ℕ) :
    (ids ++ [i]).getLastD a = i := by
  induction ids generalizing a with
  | nil => rfl
  | cons j ids ih =>
    rw [List.cons_append,List.getLastD_cons]
    exact ih j

private theorem links_append {s u : MachineState} {base id : ℕ} {ids : List ℕ}
    (hs : Search.Links s base ids) (hd : ids.Nodup) (hf : id ∉ ids) (hi : id < 160000) (hn : 0 < id)
    (hnew : u.getWord32 (ptr32 base id) = 0#32)
    (hold : ∀ j ∈ ids, u.getWord32 (ptr32 base j) =
      if j = ids.getLastD 0 then BitVec.ofNat 32 id else s.getWord32 (ptr32 base j)) :
    Search.Links u base (ids ++ [id]) := by
  induction ids with
  | nil => exact ⟨hn,hi,hnew,trivial⟩
  | cons j ids ih =>
    have hj := hold j (by simp)
    rcases hs with ⟨hjp,hjb,hjold,hs⟩
    cases ids with
    | nil =>
      exact ⟨hjp,hjb,hj.trans (if_pos rfl),hn,hi,hnew,trivial⟩
    | cons k ids =>
      have ht : (j :: k :: ids).getLastD 0 = (k :: ids).getLastD 0 := rfl
      have hm : (k :: ids).getLastD 0 ∈ k :: ids := by
        rw [List.getLastD_cons]
        exact List.getLastD_mem_cons
      have he : j ≠ (j :: k :: ids).getLastD 0 := by
        intro he
        exact (List.nodup_cons.mp hd).1 (he ▸ (ht.symm ▸ hm))
      rw [if_neg he,hjold] at hj
      exact ⟨hjp,hjb,hj,ih hs (List.nodup_cons.mp hd).2 (by
        intro hh
        exact hf (List.mem_cons_of_mem _ hh)) (fun i hm => by
          rw [← ht]
          exact hold i (List.mem_cons_of_mem _ hm))⟩

theorem bucket_nonzero {s : MachineState} {b : ℕ} {ids : List ℕ}
    (h : Chain s b ids) : entry s b ≠ 0#32 ↔ ids ≠ [] := by
  rw [h.head,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (by have hh := head_bounded h.links; omega),show (0#32).toNat = 0 by rfl,zero_head h.links]

theorem Chain.tail_bound {s : MachineState} {b : ℕ} {ids : List ℕ}
    (hs : Chain s b ids) : BoundedTail s b := by
  intro hne
  rw [hs.tail ((bucket_nonzero hs).mp hne)]
  exact last_bound hs.links
theorem append_bucket {s : MachineState} {id b : ℕ} {ids : List ℕ}
    (hi : id < 160000) (hn : 0 < id) (hb : b < 160000)
    (hs : Chain s b ids) (hd : ids.Nodup) (hf : id ∉ ids) :
    Chain (enqueue s b id) b (ids ++ [id]) := by
  have ht' := hs.tail_bound
  have hnext (j : ℕ) (hj : j < 160000) :=
    enqueue_next (s:=s) hi hb hj ht'
  refine ⟨links_append hs.links hd hf hi hn (by simpa using hnext id hi) ?_,
    ?_,?_⟩
  · intro j hm
    have hnon := List.ne_nil_of_mem hm
    rw [hnext j (member_bound32 hs.links hm),if_neg (fun (he : j = id) => hf (he ▸ hm)),hs.tail hnon]
    have hne := (bucket_nonzero hs).2 hnon
    simp [hne]
  · rw [enqueue_keys hi hb hb ht']
    cases ids with
    | nil => simp [hs.head,headId]
    | cons i ids =>
      have hne := (bucket_nonzero hs).2 (List.cons_ne_nil i ids)
      rw [if_neg (fun hh => hne hh.1)]
      exact hs.head
  · intro _
    unfold lastId
    rw [tailEq,enqueue_hits hi hb hb ht',if_pos rfl,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : id < 2^32)]
    exact (last_append_singleton ids id 0).symm

theorem other_bucket {s : MachineState} {id b j : ℕ} {ids others : List ℕ}
    (hi : id < 160000) (hb : b < 160000) (hj : j < 160000)
    (hne : j ≠ b) (hs : Chain s b ids) (ho : Chain s j others)
    (hf : id ∉ others) (hdis : ∀ i ∈ others, i ∉ ids) :
    Chain (enqueue s b id) j others := by
  have ht' := hs.tail_bound
  have hp : ∀ i ∈ others,
      (enqueue s b id).getWord32 (ptr32 nextBase i) =
        s.getWord32 (ptr32 nextBase i) := by
    intro i hm
    rw [enqueue_next hi hb (member_bound32 ho.links hm) ht',
      if_neg (fun (he : i = id) => hf (he ▸ hm))]
    by_cases he : ids = []
    · have hz : entry s b = 0#32 := by simpa [he,headId] using hs.head
      simp [hz]
    · have hlast : ids.getLastD 0 ∈ ids := by
        cases ids with
        | nil => contradiction
        | cons k ids => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
      have hneq : i ≠ lastId s b := by
        rw [hs.tail he]
        intro he
        exact hdis i hm (he ▸ hlast)
      simp [hneq]
  refine ⟨?_,?_,?_⟩
  · generalize hs' : enqueue s b id = u at hp ⊢
    have hl := ho.links
    clear ho
    induction others with
    | nil => trivial
    | cons i others ih =>
      exact ⟨hl.1,hl.2.1,(hp i (by simp)).trans hl.2.2.1,
        ih (fun h => hf (List.mem_cons_of_mem _ h))
          (fun h hm => hdis h (List.mem_cons_of_mem _ hm))
          (fun h hm => hp h (List.mem_cons_of_mem _ hm)) hl.2.2.2⟩
  · rw [enqueue_keys hi hb hj ht']
    simpa [hne] using ho.head
  · intro he
    unfold lastId at *
    rw [tailEq,enqueue_hits hi hb hj ht',if_neg hne]
    exact ho.tail he


open ShrincsGolfCandidate.S2769 (VT)

def group (b tag : ℕ) : ℕ → List VT → List ℕ
  | _,[] => []
  | base,x::xs =>
    if x.val.toNat % 2^b = tag then base :: group b tag (base+1) xs
    else group b tag (base+1) xs

variable {s u : MachineState} {b tag other base i start : ℕ} {xs : List VT}

theorem group_range (h : i ∈ group b tag base xs) :
    base ≤ i ∧ i < base+xs.length := by
  induction xs generalizing base with
  | nil => cases h
  | cons x xs ih =>
    rw [group] at h
    simp only [List.length_cons]
    split at h
    · rcases List.mem_cons.mp h with rfl|mem
      · omega
      · have := ih mem;omega
    · have := ih h;omega

theorem group_disjoint (ne : tag ≠ other) (h : i ∈ group b tag base xs) :
    i ∉ group b other base xs := by
  intro h'
  induction xs generalizing base with
  | nil => cases h
  | cons x xs ih =>
    have below {k : ℕ} (mem : i ∈ group b k (base+1) xs) : i ≠ base := by
      have := group_range mem;omega
    rw [group] at h h'
    split at h <;> split at h'
    · exact ne (by omega)
    · exact ih ((List.mem_cons.mp h).resolve_left (below h')) h'
    · exact ih h ((List.mem_cons.mp h').resolve_left (below h))
    · exact ih h h'

theorem group_nodup (base b tag : ℕ) (xs : List VT) :
    (group b tag base xs).Nodup := by
  induction xs generalizing base with
  | nil => exact .nil
  | cons x xs ih =>
    rw [group]
    split
    · exact .cons (by intro h;have := group_range h;omega) (ih _)
    · exact ih _

theorem group_append (base b tag : ℕ) (xs : List VT) (v : VT) :
    group b tag base (xs ++ [v]) =
      if v.val.toNat % 2^b = tag then group b tag base xs ++ [base+xs.length]
      else group b tag base xs := by
  induction xs generalizing base with
  | nil => rw [List.nil_append,group];simp only [group,List.length_nil,Nat.add_zero];split <;> rfl
  | cons x xs ih =>
    rw [List.cons_append,group,group,ih,List.length_cons,
      show base+1+xs.length = base+(xs.length+1) by omega]
    split <;> split <;> rfl

def Buckets (s : MachineState) (start base b : ℕ) (xs : List VT) :=
  ∀ tag, tag < 2^b → Chain s (start+tag) (group b tag base xs)

theorem Buckets.empty (zero : ∀ tag, tag < 2^b → entry s (start+tag) = 0) :
    Buckets s start base b [] :=
  fun tag lt => ⟨trivial,zero tag lt,fun e => (e rfl).elim⟩

theorem Buckets.push {x : VT} (h : Buckets s start base b xs) (lo : 0 < base)
    (up : base + xs.length < 160000) (range : start + 2^b ≤ 160000) :
    Buckets (enqueue s (start+x.val.toNat % 2^b) (base+xs.length)) start base b (xs ++ [x]) := by
  have small := Nat.mod_lt x.val.toNat (Nat.two_pow_pos b)
  intro j hj
  rw [group_append]
  split
  · next eq =>
    subst j
    exact append_bucket up (by omega) (by omega) (h _ small) (group_nodup ..)
      (fun mem => by have := group_range mem;omega)
  · next ne =>
    exact other_bucket up (by omega) (by omega) (by omega) (h _ small) (h _ hj)
      (fun mem => by have := group_range mem;omega)
      (fun _ mem => group_disjoint (Ne.symm ne) mem)

theorem chainMove {ids : List ℕ} (links : Search.Links s nextBase ids)
    (same : ∀ i ∈ ids, nextId u i = nextId s i) : Search.Links u nextBase ids := by
  induction ids with
  | nil => trivial
  | cons j ids ih =>
    obtain ⟨p,b,eq,tail⟩ := links
    refine ⟨p,b,?_,ih tail (fun i hi => same i (List.mem_cons_of_mem _ hi))⟩
    exact (BitVec.eq_of_toNat_eq (same j (by simp))).trans eq

theorem Buckets.move (h : Buckets s start base b xs)
    (key : ∀ j, start ≤ j → j < start+2^b → entry u j = entry s j)
    (tail : ∀ j, start ≤ j → j < start+2^b → lastId u j = lastId s j)
    (link : ∀ i, base ≤ i → i < base+xs.length → nextId u i = nextId s i) :
    Buckets u start base b xs := by
  intro j hj
  have c := h j hj
  refine ⟨chainMove c.links ?_,(key _ (by omega) (by omega)).trans c.head,
    fun ne => (tail _ (by omega) (by omega)).trans (c.tail ne)⟩
  intro k hk
  exact link k (group_range hk).1 (group_range hk).2

theorem Buckets.apart {xs' : List VT} {start' base' : ℕ} {x : VT}
    (chosen : Buckets s start base b xs) (own : Buckets s start' base' b xs')
    (up : base + xs.length < 160000)
    (range : start + 2^b ≤ 160000) (range' : start' + 2^b ≤ 160000)
    (diff : start + 2^b ≤ start' ∨ start' + 2^b ≤ start)
    (ids : base + xs.length < base' ∨ base' + xs'.length ≤ base) :
    Buckets (enqueue s (start+x.val.toNat % 2^b) (base+xs.length)) start' base' b xs' := by
  have small := Nat.mod_lt x.val.toNat (Nat.two_pow_pos b)
  intro j hj
  apply other_bucket up (by omega) (by omega) (by omega) (chosen _ small) (own _ hj)
  · intro mem
    have := group_range mem;omega
  · intro i mem clash
    have := group_range mem
    have := group_range clash
    omega

theorem Chain.first {ids : List ℕ} (h : Chain s i ids) :
    (entry s i).toNat = headId ids := by
  have := head_bounded h.links
  rw [h.head,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Chain.bound {ids : List ℕ} (h : Chain s i ids) :
    (entry s i).toNat < 160000 := h.first.symm ▸ head_bounded h.links

theorem Buckets.guard (h : Buckets s start base b xs) {j : ℕ}
    (lo : start ≤ j) (hi : j < start + 2^b) : BoundedTail s j ∧ (entry s j).toNat < 160000 := by
  have m := h (j-start) (by omega)
  rw [show start + (j-start) = j by omega] at m
  exact ⟨m.tail_bound,m.bound⟩

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Physical representation of recursive queues -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right)
open Search.Queue.World (SubtreeAt)

def Stored (s : MachineState) (base : ℕ) (vs : List Node) :=
  ∀ j, (hj : j < vs.length) → SignerInsert.Value s (base+j) vs[j]

structure Data (s : MachineState) (pos : Pos) (l : ℕ) (tree : Tr)
    (a : Args) (st : St) : Prop extends Static s pos l tree a where
  header : Header s a.t tree st
  history : a.t ≠ 1 → History s a.t (Search.Init.base tree a) (seen st)
  stored : a.t ≠ 1 → Stored s (Search.Init.base tree a) (seen st)

def localHead (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::_ => i-base+1

def Compressed (s : MachineState) (side base b : ℕ) (xs : List VT) :=
  ∀ tag, tag < 2^b →
    half s (bucket side tag) = localHead base (group b tag base xs)

def Lane (s : MachineState) (l ix side start base b : ℕ) (xs : List VT) : Prop :=
  if ix = 1 ∧ l = 3 then Compressed s side base b xs
  else Buckets s start base b xs

structure Tables (s : MachineState) (l b : ℕ) (lt rt : Tr)
    (a : Args) (h : Half) : Prop where
  first : Lane s l a.t 0 (left a b).bid (Search.Init.base lt (left a b)) b h.xs
  second : Lane s l a.t 1 (right a b lt).bid (Search.Init.base rt (right a b lt)) b h.ys

def Matches (s : MachineState) (count : Word) (x y : ℕ) (p : VT × VT) :=
  ∃ vx vy, SignerInsert.Value s x vx ∧ SignerInsert.Value s y vy ∧
    (orient count ⟨x,y,vx,vy⟩).left = p.1.val ∧ (orient count ⟨x,y,vx,vy⟩).right = p.2.val

/-- Remaining FIFO suffix and its source ID. Only child records can occur
in this cursor, so installing another value at the parent is disjoint. -/
def Cursor (s : MachineState) (tree : Tr) (a : Args) (h : Half) :=
  ∃ x ids, s.getMem (field a.t 8) = addr (Search.headId ids) ∧
    Search.Links s nextBase ids ∧
    (ids ≠ [] → s.getMem (field a.t 9) = addr x ∧
        a.tid ≤ x ∧ x < Search.Init.before tree a) ∧
    (∀ y ∈ ids, a.tid ≤ y ∧ y < Search.Init.before tree a) ∧
    List.Forall₂ (Matches s (countOf h) x) ids h.q

structure Local (s : MachineState) (l b n : ℕ) (lt rt : Tr)
    (a : Args) (h : Half) : Prop where
  count : s.getMem (field a.t 6) = countOf h
  tables : Tables s l b lt rt a h
  cursor : Cursor s (.join b n lt rt) a h

/-- A live subtree has an AVL history and a concrete record for every
logical value. At each join it also owns the buckets of its two children. -/
def Physical (s : MachineState) (pos : Pos) (l : ℕ) : Tr → Args → St → Prop
  | .tip n, a, .tip vs => Data s pos l (.tip n) a (.tip vs)
  | .join b n lt rt, a, .join es u v xs ys q =>
      Data s pos l (.join b n lt rt) a (.join es u v xs ys q) ∧
      Local s l b n lt rt a ⟨u,v,xs,ys,q⟩ ∧
      Physical s pos l lt (left a b) u ∧ Physical s pos l rt (right a b lt) v
  | _,_,_ => False

def emptyHalf (lt rt : Tr) : Half := ⟨St.init lt,St.init rt,[],[],[]⟩

structure Initial (s : MachineState) (pos : Pos) (l : ℕ) : Prop where
  layer : l < 4
  rows : ∀ tr a, SubtreeAt (treeShape l) (Alloc.start l) tr a → Empty s pos l tr a
  keys : ∀ j, j < Search.Init.nextBucket (treeShape l) (Alloc.start l) → entry s j = 0
  top : l = 3 → ∀ d tag, d < 2 → tag < 2^19 → half s (bucket d tag) = 0

variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St}

theorem Empty.data (e : Empty s pos l tree a) : Data s pos l tree a (St.init tree) := by
  refine ⟨e.toStatic,e.header,?_,?_⟩
  · rw [Search.Replay.empty_seen];exact e.history
  · rw [Search.Replay.empty_seen]
    intro _ j hj
    simp at hj

theorem Cursor.empty (zero : s.getMem (field a.t 8) = 0) (h0 : h.q = []) :
    Cursor s tree a h := by
  refine ⟨0,[],zero,trivial,fun e => (e rfl).elim,by simp,?_⟩
  rw [h0];exact .nil

theorem Physical.data (live : Physical s pos l tree a st) : Data s pos l tree a st := by
  cases tree <;> cases st
  · exact live
  · cases live
  · cases live
  · exact live.1

theorem Initial.localState (all : Initial s pos l)
    (sub : SubtreeAt (treeShape l) (Alloc.start l) (.join b n lt rt) a) :
    Local s l b n lt rt a (emptyHalf lt rt) := by
  have e := all.rows _ _ sub
  have w := Geometry.width all.layer sub
  refine ⟨e.count,?_,Cursor.empty e.cursor rfl⟩
  by_cases top : a.t = 1 ∧ l = 3
  · rw [if_pos top] at w
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) w
    constructor <;> rw [Lane,if_pos top]
    · exact fun tag ht => all.top top.2 0 tag (by decide) (ht.trans_le cap)
    · exact fun tag ht => all.top top.2 1 tag (by decide) (ht.trans_le cap)
  · rw [if_neg top] at w
    have lim := Geometry.bucketLimit sub
    have fan : Search.Init.fan b = 2^b := by rw [Search.Init.fan,min_eq_left w]
    simp only [Search.Init.nextBucket,Search.Init.buckets,fan] at lim
    constructor <;> rw [Lane,if_neg top] <;> apply Buckets.empty <;> intro tag ht <;>
      apply all.keys <;> simp only [Search.Init.nextBucket,left,right,fan] <;> omega

theorem Initial.subtree (all : Initial s pos l)
    (sub : SubtreeAt (treeShape l) (Alloc.start l) tree a) :
    Physical s pos l tree a (St.init tree) := by
  induction tree generalizing a with
  | tip n => exact (all.rows _ _ sub).data
  | join b n lt rt il ir =>
    rw [St.init,Physical]
    exact ⟨(all.rows _ _ sub).data,all.localState sub,
      il (Geometry.beneath sub (.left (.here _ _))),
      ir (Geometry.beneath sub (.right (.here _ _)))⟩

theorem Initial.root (all : Initial s pos l) :
    Physical s pos l (treeShape l) (Alloc.start l) (St.init (treeShape l)) :=
  all.subtree (.here _ _)

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Frame rules for local and recursive memory -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)

/-- Separate footprints for rows, values, bucket heads and next pointers.
A subtree does not own the head array or the outgoing links of its root.
Those two belong to its caller. -/
structure Area where
  row : ℕ → Prop
  val : ℕ → Prop
  slot : ℕ → Prop
  link : ℕ → Prop
  top : Prop

def Area.complement (z : Area) : Area :=
  ⟨fun j => ¬ z.row j,fun j => ¬ z.val j,fun j => ¬ z.slot j,
   fun j => ¬ z.link j,¬ z.top⟩

def zone (tree : Tr) (a : Args) : Area :=
  ⟨Below a.t,fun j => a.tid ≤ j ∧ j < a.tid + values tree,
    fun j => a.bid + a.slots ≤ j ∧ j < nextBucket tree a,
    fun j => a.tid ≤ j ∧ j < Search.Init.before tree a,a.t = 1⟩

structure Inside (small large : Area) : Prop where
  row : ∀ j, small.row j → large.row j
  val : ∀ j, small.val j → large.val j
  slot : ∀ j, small.slot j → large.slot j
  link : ∀ j, small.link j → large.link j
  top : small.top → large.top

def Plain (j : ℕ) := j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 9

structure Same (s u : MachineState) (z : Area) : Prop where
  globals : ∀ q : Word, q.toNat < 1891688 → u.getMem q = s.getMem q
  row : ∀ i j, i < 1024 → j < 14 → (z.row i ∨ Plain j) →
    u.getMem (field i j) = s.getMem (field i j)
  values : ∀ i x, i < 160000 → z.val i →
    SignerInsert.Value s i x → SignerInsert.Value u i x
  rep : ∀ i base n t, z.row i → (∀ j, base ≤ j → j < base+n → z.val j) →
    Rep s (.seen i base) n t → Rep u (.seen i base) n t
  entry : ∀ j, j < 160000 → z.slot j → SignerFill.entry u j = SignerFill.entry s j
  last : ∀ j, j < 160000 → z.slot j → lastId u j = lastId s j
  link : ∀ j, j < 160000 → z.link j → nextId u j = nextId s j
  top : z.top → ∀ d tag, d < 2 → tag < 2^19 → half u (bucket d tag) = half s (bucket d tag)

def Writes (s u : MachineState) (tree : Tr) (a : Args) := Same s u (zone tree a).complement

variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St} {z z' : Area}

theorem Same.restrict (h : Same s u z) (le : Inside z' z) : Same s u z' :=
  ⟨h.globals,fun i j hi hj ok => h.row i j hi hj (ok.imp_left (le.row _)),
   fun i x hi ok => h.values i x hi (le.val _ ok),
   fun i base n t row vals => h.rep i base n t (le.row _ row)
     (fun j lo up => le.val _ (vals j lo up)),
   fun i hi ok => h.entry i hi (le.slot i ok),fun i hi ok => h.last i hi (le.slot i ok),
   fun i hi ok => h.link i hi (le.link i ok),fun ok => h.top (le.top ok)⟩

theorem Same.trans (h : Same s u z) (k : Same u v z) : Same s v z :=
  ⟨fun q lo => (k.globals q lo).trans (h.globals q lo),
   fun i j hi hj ok => (k.row i j hi hj ok).trans (h.row i j hi hj ok),
   fun i x hi ok a => k.values i x hi ok (h.values i x hi ok a),
   fun i base n t row vals r => k.rep i base n t row vals (h.rep i base n t row vals r),
   fun i hi ok => (k.entry i hi ok).trans (h.entry i hi ok),
   fun i hi ok => (k.last i hi ok).trans (h.last i hi ok),
   fun i hi ok => (k.link i hi ok).trans (h.link i hi ok),
   fun ok d tag hd ht => (k.top ok d tag hd ht).trans (h.top ok d tag hd ht)⟩

theorem Inside.compl (h : Inside z' z) : Inside z.complement z'.complement :=
  ⟨fun i ne k => ne (h.row i k),fun i ne k => ne (h.val i k),
   fun i ne k => ne (h.slot i k),fun i ne k => ne (h.link i k),fun ne k => ne (h.top k)⟩

theorem zoneLeft (a : Args) (b n : ℕ) (lt rt : Tr) :
    Inside (zone lt (left a b)) (zone (.join b n lt rt) a) := by
  constructor
  · exact fun _ h => Below.parent h (.inl rfl)
  all_goals simp only [zone,left,Search.Init.before,values,nextBucket,Search.Init.buckets,Tr.cap]
  all_goals intros;omega

theorem zoneRight (a : Args) (ha : 1 ≤ a.t) (b n : ℕ) (lt rt : Tr) :
    Inside (zone rt (right a b lt)) (zone (.join b n lt rt) a) := by
  constructor
  · exact fun _ h => Below.parent h (.inr rfl)
  all_goals simp only [zone,right,Search.Init.before,values,nextBucket,Search.Init.buckets,Tr.cap]
  all_goals intros;omega

theorem leftApart (h : 1 ≤ a.t) (b : ℕ) (lt rt : Tr) :
    Inside (zone lt (left a b)) (zone rt (right a b lt)).complement := by
  constructor
  · exact fun _ yes => Below.disjoint h yes
  all_goals simp only [zone,Area.complement,left,right,Search.Init.before,nextBucket]
  all_goals intros;omega

theorem rightApart (h : 1 ≤ a.t) (b : ℕ) (lt rt : Tr) :
    Inside (zone rt (right a b lt)) (zone lt (left a b)).complement := by
  constructor
  · exact fun _ yes no => Below.disjoint h no yes
  all_goals simp only [zone,Area.complement,left,right,Search.Init.before,nextBucket]
  all_goals intros;omega

theorem Same.low (m : ∀ q : Word, q.toNat < 12859520 → u.getMem q = s.getMem q) :
    Same s u z := by
  refine ⟨fun q lo => m _ (by omega),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj _
    have ok := tree_valid hi hj
    exact m _ (by rw [field,ok.1.nat];omega)
  · intro i x hi _ old
    exact old.move hi (fun p hp _ up => m _ (by rw [hp.nat];omega))
  · intro i base n t _ _ rep
    exact rep.stable (fun _ _ hi => m _ (by omega))
  · intro j hj _
    have ok := keyBounds hj
    rw [SignerFill.entry,key,MachineState.getWord32,m _ (by rw [ok.1.floor];omega)]
    rfl
  · intro j hj _
    have ok := tailBounds hj
    rw [lastId,tail,MachineState.getWord32,m _ (by rw [ok.1.floor];omega)]
    rfl
  · intro j hj _
    have ok := linkBounds hj
    rw [nextId,MachineState.getWord32,show Search.ptr32 nextBase j = addr (nextBase+4*j) from rfl,
      m _ (by rw [ok.1.floor];omega)]
    rfl
  · intro _ d tag hd ht
    have ok := bucketBounds hd ht
    rw [half,MachineState.getHalfword,m _ (by rw [ok.1.floor];omega)]
    rfl

theorem Same.ofMem (m : u.mem = s.mem) : Same s u z :=
  .low (fun q _ => by unfold MachineState.getMem;rw [m])

theorem Same.stable {lo hi : ℕ} (h : Search.Stable s u lo hi)
    (space : 12859520 ≤ lo) : Same s u z :=
  .low (fun q low => h q (.inl (by omega)))

theorem Writes.trans (h : Writes s u tree a) (k : Writes u v tree a) : Writes s v tree a :=
  Same.trans h k

theorem Writes.left (h : Writes s u lt (left a b)) : Writes s u (.join b n lt rt) a :=
  Same.restrict h (zoneLeft a b n lt rt).compl

theorem Writes.right (h : Writes s u rt (Search.Init.right a b lt)) (ha : 1 ≤ a.t) :
    Writes s u (.join b n lt rt) a := Same.restrict h (zoneRight a ha b n lt rt).compl

structure Site (l : ℕ) (tree : Tr) (a : Args) : Prop where
  layer : l < 4
  atTree : SubtreeAt (treeShape l) (Alloc.start l) tree a

theorem Site.first (h : Site l (.join b n lt rt) a) :
    Site l lt (left a b) := ⟨h.layer,Geometry.beneath h.atTree (.left (.here _ _))⟩

theorem Site.second (h : Site l (.join b n lt rt) a) :
    Site l rt (right a b lt) := ⟨h.layer,Geometry.beneath h.atTree (.right (.here _ _))⟩

theorem Site.positive (h : Site l tree a) : 1 ≤ a.t :=
  (Alloc.admitted h.atTree (Alloc.capacities h.layer)).1

theorem Site.high (h : Site l tree a) : a.t < 1024 :=
  (Alloc.admitted h.atTree (Alloc.capacities h.layer)).2.1

theorem Site.room (h : Site l tree a) (p : a.t ≠ 1) :
    Alloc.Room a.t (Search.Init.base tree a) tree.cap :=
  Alloc.subtree h.layer h.atTree p

theorem Site.upper (h : Site l tree a) : nextBucket tree a ≤ 17776 :=
  (Geometry.bucketLimit h.atTree).trans (Alloc.limits h.layer).2.2

theorem Site.span (h : Site l tree a) :
    2 ≤ a.tid ∧ Search.Init.before tree a ≤ 158838 := by
  suffices ∀ {tr : Tr} {p : Args}, SubtreeAt tr p tree a →
      2 ≤ p.tid → Search.Init.before tr p ≤ 158838 →
      2 ≤ a.tid ∧ Search.Init.before tree a ≤ 158838 from
    this h.atTree le_rfl (Alloc.limits h.layer).2.1
  intro tr p sub
  induction sub with
  | here => exact fun a b => ⟨a,b⟩
  | left _ ih =>
    simp only [Search.Init.before,left,values,Tr.cap] at *
    intros;apply ih <;> omega
  | right _ ih =>
    simp only [Search.Init.before,right,values,Tr.cap] at *
    intros;apply ih <;> omega

theorem Site.childIndices (h : Site l (.join b n lt rt) a) :
    2*a.t ≠ 1 ∧ 2*a.t+1 ≠ 1 := by
  have := h.positive;omega

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open KeyRoot Memory Unwind AVL.Tree
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Moving logical tree views across disjoint writes -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St} {z : Area}

theorem Static.move (row : Static s pos l tree a) (hi : a.t < 1024)
    (same : Same s u z) : Static u pos l tree a := by
  have each (j : ℕ) (hj : j < 14) (plain : Plain j) :=
    same.row a.t j hi hj (Or.inr plain)
  have c := row.coord
  have := c.layer
  refine ⟨(each 0 (by decide) (by unfold Plain;decide)).trans row.cap,
    (each 1 (by decide) (by unfold Plain;decide)).trans row.mask,
    ⟨c.layer,c.tree,c.positive,c.size,c.width,
      ⟨(same.globals _ (by decide)).trans c.globals.1,
       (same.globals _ (by rw [addr,BitVec.toNat_ofNat];omega)).trans c.globals.2⟩,
      (each 2 (by decide) (by unfold Plain;decide)).trans c.height,
      (each 3 (by decide) (by unfold Plain;decide)).trans c.index⟩,
    (each 4 (by decide) (by unfold Plain;decide)).trans row.flag,
    (each 5 (by decide) (by unfold Plain;decide)).trans row.base,
    (each 12 (by decide) (by unfold Plain;decide)).trans row.bid,
    (each 13 (by decide) (by unfold Plain;decide)).trans row.slots⟩

theorem valuesCap (tree : Tr) : 2*tree.cap ≤ values tree := by
  cases tree <;> rw [Tr.cap,values];omega

theorem Site.own {j : ℕ} (site : Site l tree a) (ne : a.t ≠ 1)
    (lo : Search.Init.base tree a ≤ j) (up : j < Search.Init.base tree a + tree.cap) :
    j < 160000 ∧ (zone tree a).val j := by
  have := (site.room ne).last
  have c := valuesCap tree
  simp only [Search.Init.base,if_neg ne,Search.Init.before,zone] at *
  omega

theorem Data.move (d : Data s pos l tree a st) (site : Site l tree a)
    (len : (seen st).length ≤ tree.cap) (same : Same s u z) (row : z.row a.t)
    (kept : a.t ≠ 1 → ∀ j, Search.Init.base tree a ≤ j →
      j < Search.Init.base tree a + (seen st).length → z.val j) :
    Data u pos l tree a st := by
  have count := same.row _ 7 site.high (by decide) (.inl row)
  have cap := same.row _ 0 site.high (by decide) (.inl row)
  refine ⟨d.toStatic.move site.high same,
    ⟨by rw [count,d.header.count],by rw [cap,d.header.cap]⟩,?_,?_⟩
  · intro ne
    obtain ⟨old,t,c,r⟩ := d.history ne
    exact ⟨count.trans old,t,c,same.rep _ _ _ _ row (kept ne) r⟩
  · intro ne j hj
    have lim := (site.room ne).last
    exact same.values _ _ (by omega) (kept ne _ (by omega) (by omega)) (d.stored ne j hj)

theorem Cursor.move (cur : Cursor s tree a h) (_site : Site l tree a)
    (head : u.getMem (field a.t 8) = s.getMem (field a.t 8))
    (last : u.getMem (field a.t 9) = s.getMem (field a.t 9))
    (link : ∀ i, a.tid ≤ i → i < Search.Init.before tree a → nextId u i = nextId s i)
    (keep : ∀ i node, a.tid ≤ i → i < Search.Init.before tree a →
        SignerInsert.Value s i node → SignerInsert.Value u i node) :
    Cursor u tree a h := by
  obtain ⟨x,ids,root,links,off,bound,rel⟩ := cur
  refine ⟨x,ids,head.trans root,chainMove links (fun j hj =>
      link j (bound j hj).1 (bound j hj).2),
    fun ne => ⟨last.trans (off ne).1,(off ne).2⟩,bound,?_⟩
  by_cases empty : ids = []
  · subst ids;generalize h.q = qs at rel ⊢;cases rel;exact .nil
  obtain ⟨_,lo,hi⟩ := off empty
  have transfer (ys : List ℕ) (qs : List (VT × VT))
      (ysb : ∀ y ∈ ys, a.tid ≤ y ∧ y < Search.Init.before tree a)
      (r : List.Forall₂ (Matches s (countOf h) x) ys qs) :
      List.Forall₂ (Matches u (countOf h) x) ys qs := by
    induction r with
    | nil => exact .nil
    | @cons y q ys qs rd _ ih =>
      obtain ⟨vx,vy,vxok,vyok,l,r⟩ := rd
      obtain ⟨lo',hi'⟩ := ysb y (by simp)
      exact .cons ⟨vx,vy,keep _ _ lo hi vxok,keep _ _ lo' hi' vyok,l,r⟩
        (ih (fun j hj => ysb _ (List.mem_cons_of_mem _ hj)))
  exact transfer _ _ bound rel

theorem Cursor.copy (cur : Cursor s tree a h) (site : Site l tree a)
    (same : Same s u (zone tree a)) : Cursor u tree a h := by
  have := site.span.2
  refine cur.move site (same.row _ 8 site.high (by decide) (.inl (.self _)))
    (same.row _ 9 site.high (by decide) (.inl (.self _))) ?_ ?_
  · exact fun i lo hi => same.link _ (by omega) ⟨lo,hi⟩
  · intro i x lo hi
    refine same.values i x (by omega) ⟨lo,?_⟩
    unfold Search.Init.before at hi;omega

theorem Lane.move {first d : ℕ} {xs : List VT} (data : Lane s l ix d first base b xs)
    (same : Same s u z) (side : d < 2)
    (width : b ≤ if ix = 1 ∧ l = 3 then 19 else 10) (compressed : ix = 1 → z.top)
    (slots : ∀ j, first ≤ j → j < first+Search.Init.fan b → j < 160000 ∧ z.slot j)
    (links : ∀ j, base ≤ j → j < base+xs.length → j < 160000 ∧ z.link j) :
    Lane u l ix d first base b xs := by
  unfold Lane at *
  by_cases e : ix = 1 ∧ l = 3
  · rw [if_pos e] at data width ⊢
    intro tag lt
    rw [same.top (compressed e.1) _ _ side
      (lt.trans_le (Nat.pow_le_pow_right (by decide) width))]
    exact data tag lt
  · rw [if_neg e] at data width ⊢
    rw [Search.Init.fan,min_eq_left width] at slots
    exact data.move
      (fun j lo up => same.entry _ (slots j lo up).1 (slots j lo up).2)
      (fun j lo up => same.last _ (slots j lo up).1 (slots j lo up).2)
      (fun j lo up => same.link _ (links j lo up).1 (links j lo up).2)

theorem Tables.move (data : Tables s l b lt rt a h)
    (site : Site l (.join b n lt rt) a)
    (lens : h.xs.length ≤ lt.cap ∧ h.ys.length ≤ rt.cap) (same : Same s u z)
    (sides : a.t = 1 → z.top)
    (slots : ∀ j, (left a b).bid ≤ j → j < (left a b).bid + Search.Init.fan b →
      z.slot j)
    (slots' : ∀ j, (right a b lt).bid ≤ j → j < (right a b lt).bid + Search.Init.fan b →
      z.slot j)
    (links : ∀ j, Search.Init.base lt (left a b) ≤ j →
      j < Search.Init.base lt (left a b) + h.xs.length → z.link j)
    (links' : ∀ j, Search.Init.base rt (right a b lt) ≤ j →
      j < Search.Init.base rt (right a b lt) + h.ys.length → z.link j) :
    Tables u l b lt rt a h := by
  have w := Geometry.width site.layer site.atTree
  have geo := Geometry.children site.layer site.atTree
  have := geo.apart
  have := geo.upper
  have := geo.left.last
  have := geo.right.last
  exact ⟨data.first.move same (by decide) w sides
    (fun j lo up => ⟨by omega,slots _ lo up⟩) (fun j lo up => ⟨by omega,links _ lo up⟩),
    data.second.move same (by decide) w sides
    (fun j lo up => ⟨by omega,slots' _ lo up⟩) (fun j lo up => ⟨by omega,links' _ lo up⟩)⟩

theorem Tables.copy (data : Tables s l b lt rt a h)
    (site : Site l (.join b n lt rt) a)
    (lens : h.xs.length ≤ lt.cap ∧ h.ys.length ≤ rt.cap)
    (same : Same s u (zone (.join b n lt rt) a)) : Tables u l b lt rt a h := by
  have leftNe : (left a b).t ≠ 1 := site.childIndices.1
  have rightNe : (right a b lt).t ≠ 1 := site.childIndices.2
  have c := valuesCap lt
  have d := valuesCap rt
  refine data.move site lens same (fun e => e) ?_ ?_ ?_ ?_
  all_goals
    simp only [zone,Search.Init.base,if_neg leftNe,if_neg rightNe,Search.Init.before,show (Tr.join b n lt rt).cap = n from rfl,
      nextBucket,Search.Init.buckets,values]
    simp only [left,right]
    intros;omega

theorem semanticLengths {live : Bool} (cur : Search.Replay.Cursor b lt rt es live h) :
    h.xs.length ≤ lt.cap ∧ h.ys.length ≤ rt.cap := by
  have x := cur.x.incl.length_le
  have y := cur.y.incl.length_le
  simp only [Search.Replay.values,List.length_map] at x y
  exact ⟨x.trans (seenBound cur.left),y.trans (seenBound cur.right)⟩

theorem Physical.copy {live : Bool} (data : Physical s pos l tree a st)
    (site : Site l tree a) (well : Search.Replay.Well tree live st)
    (same : Same s u (zone tree a)) : Physical u pos l tree a st := by
  induction tree generalizing a st with
  | tip n =>
    cases st with
    | join => cases well
    | tip vs =>
      have le := seenBound well
      exact data.data.move site le same (Below.self _) (fun ne j lo up =>
        (site.own ne lo (by omega)).2)
  | join b n lt rt il ir =>
    cases st with
    | tip => cases well
    | join es x y xs ys q =>
      have le := seenBound well
      rw [Physical] at data ⊢
      rw [Search.Replay.Well] at well
      obtain ⟨lim,order,r₁,r₂,lw,rw'⟩ := well
      obtain ⟨row,local',first,second⟩ := data
      have lens := semanticLengths
        (show Search.Replay.Cursor b lt rt es live ⟨x,y,xs,ys,q⟩ from ⟨order,r₁,r₂,lw,rw'⟩)
      exact ⟨row.move site le same (Below.self _) (fun ne j lo up =>
          (site.own ne lo (by omega)).2),
        ⟨(same.row _ 6 site.high (by decide) (.inl (.self _))).trans local'.count,
          local'.tables.copy site lens same,local'.cursor.copy site same⟩,
        il first site.first lw (same.restrict (zoneLeft ..)),
        ir second site.second rw' (same.restrict (zoneRight _ site.positive ..))⟩

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot

variable {s u : MachineState} {l : ℕ} {pos : Pos}

theorem AtFill.initial (h : AtFill s u l) (hl : l < 4)
    (tree : s.getMem (addr (364528+8*l)) = addr (HT.tree pos l)) (top : l = 3 → TopEmpty s) :
    SignerFill.Model.Initial u pos l :=
  ⟨hl,fun _ _ p => all_empty hl h.forest (h.globals hl tree) p,fun _ b => h.keys b,
    fun eq => h.top (top eq)⟩

/-- This state exposes the initial queue and AVL data consumed by the recursive driver. -/
structure LiveRoot (s u : MachineState) (pos : Pos) (l : ℕ) (xs : List Node) : Prop where
  frame : AtFill s u l
  request : SignerFill.Request u (fillSP l) 1
  tables : TablesOK u
  globals : SignerParent.globals u l (HT.tree pos l)
  physical : SignerFill.Model.Physical u pos l (treeShape l) (Alloc.start l) (S2769.St.init (treeShape l))
  leaves : SignerInsert.Leaves u xs
  length : xs.length = N l
  paths : ∀ n a, SubtreeAt (treeShape l) (Alloc.start l) (.tip n) a → SignerFill.Model.TipRange l a

theorem root_ready {xs : List Node} (h : Entry s l) (hl : l < 4)
    (tree : s.getMem (addr (364528+8*l)) = addr (HT.tree pos l)) (top : l = 3 → TopEmpty s)
    (hx : SignerInsert.Leaves s xs) (len : xs.length = N l) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 245065 ∧ LiveRoot s u pos l xs := by
  obtain ⟨u,k,st,le,hu,req⟩ := setup_limit h hl
  exact ⟨u,k,st,le,hu,req,hu.tables h,hu.globals hl tree,(hu.initial hl tree top).root,
    hu.leaves hl hx len,len,fun _ _ sub => (fresh_row hl hu.forest sub).leaves⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open Native.Scan

def withSeed (sk : SecretKey) :=
  Caller.signer.loaded.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)
def withMsg (sk : SecretKey) (m : Message) :=
  (withSeed sk).writeBytesAsWords (BitVec.ofNat 64 48) (bytes m)

theorem init_sign (sk : SecretKey) (m : Message) :
    initialState candidate .sign (sk,m) = (withMsg sk m).setReg .x2 16773168 :=
  VerifyInput.load_base candidate .sign (sk,m) 16773168 sign_base

theorem sign_input (sk : SecretKey) (m : Message) (p : Word) (hp : p.toNat < 80) :
    (innerStart .sign (sk,m)).getMem p = (withMsg sk m).getMem p := by
  have h := enter_gap _ (initial_regs .sign (sk,m)).2 p (by omega)
  rw [init_sign,MachineState.getMem_setReg] at h
  exact h

theorem sign_secret (sk : SecretKey) (m : Message) (i : ℕ) (hi : i < 4) :
    (innerStart .sign (sk,m)).getMem (cell 0 i) = sk.extractLsb' (64*i) 64 := by
  have lo : (cell 0 i).toNat = 8*i := by interval_cases i <;> decide
  rw [sign_input _ _ _ (by omega),withMsg,VerifyInput.bytes_except (n:=32) _ 48 m _
    (by decide) (Or.inl (by omega))]
  exact VerifyInput.read_input (n:=32) _ 0 sk (by decide) (by decide) i (by omega)

theorem seed_lo (sk : SecretKey) (m : Message) :
    (innerStart .sign (sk,m)).getMem 16 = (skSeedOf sk).extractLsb' 0 64 := by
  refine (sign_secret sk m 2 (by decide)).trans ?_
  unfold skSeedOf
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,show 0+i < 128 by omega,decide_true,Bool.true_and,← Nat.add_assoc]

theorem seed_hi (sk : SecretKey) (m : Message) :
    (innerStart .sign (sk,m)).getMem 24 = (skSeedOf sk).extractLsb' 64 64 := by
  refine (sign_secret sk m 3 (by decide)).trans ?_
  unfold skSeedOf
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  simp only [show 64+i < 128 by omega,decide_true,Bool.true_and,← Nat.add_assoc]

def KeyIntact (s : MachineState) (sk : SecretKey) :=
  (s.getMem 0).toNat + (s.getMem 8).toNat * 2^64 = (skPrfOf sk).toNat

theorem key_intact (sk : SecretKey) (m : Message) : KeyIntact (innerStart .sign (sk,m)) sk := by
  let s := innerStart .sign (sk,m)
  change (s.getMem (cell 0 0)).toNat + (s.getMem (cell 0 1)).toNat * 2^64 = _
  unfold s
  rw [sign_secret _ _ _ (by decide),sign_secret _ _ _ (by decide),skPrfOf]
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

open VerifyInput
theorem sign_message (sk : SecretKey) (m : Message) : Scan.message (innerStart .sign (sk,m)) m := by
  have h (i : ℕ) (hi : i < 4) :
      (innerStart .sign (sk,m)).getMem (cell 48 i) = limbAt m.toNat i := by
    rw [sign_input _ _ _ (by interval_cases i <;> decide),← VerifyInput.loaded_limb (n:=32) m]
    exact VerifyInput.read_input (n:=32) _ 48 m (by decide) (by decide) i (by omega)
  let s := innerStart .sign (sk,m)
  change (s.getMem (cell 48 0)).toNat + (s.getMem (cell 48 1)).toNat * 2^64 +
    (s.getMem (cell 48 2)).toNat * 2^128 + (s.getMem (cell 48 3)).toNat * 2^192 = _
  unfold s
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  simp only [limbAt,lo_nat,chunk]
  have hl := m.isLt
  omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TopBatch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open Native.Scan
open Signer.TopLeaves (leafStack leafSlot leafWords)
open S2769 (grpLeaves grpCoefs nGrps)
open S2795.Scheme (seqM)
open KeyRoot (groupCount group_count group_size origin leafProgram groupProgram Within)

/-- 7 instructions, 7 ordinary cycles. -/
def mPushCode : List (BitVec 32) := [
  0xf7010113#32, 0x08113423#32, 0x08813023#32, 0x06913c23#32, 0x07213823#32,
  0x07313423#32, 0x07413023#32]

shrincs_block mPushRun := symRun {noAlias := true} mPushCode 0x23d8#64 7

theorem mPush_at : CodeAt signImage 0x23d8#64 mPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def mSaveCode : List (BitVec 32) := [
  0x05513c23#32, 0x05613823#32, 0x05713423#32, 0x05813023#32, 0x03913c23#32,
  0x03a13823#32, 0x03b13423#32, 0x09010413#32, 0x00050493#32, 0x00000993#32]

shrincs_block mSaveRun := symRun {noAlias := true} mSaveCode 0x23f4#64 10

theorem mSave_at : CodeAt signImage 0x23f4#64 mSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Start (s : MachineState) : Prop where
  pc : s.pc = 0x23d8
  sp : s.getReg .x2 = leafStack
  layer : s.getReg .x10 = 3
  ret : s.getReg .x1 = 0x17d8
  tables : TablesOK s

def Keep (s u : MachineState) :=
  ∀ p : Word, p.toNat < 16769312 ∨ 16769456 ≤ p.toNat → u.getMem p = s.getMem p

theorem Keep.trans {s u v : MachineState} (h : Keep s u) (g : Keep u v) :
    Keep s v := fun p hp => (g p hp).trans (h p hp)

theorem Keep.tables {s u : MachineState} (h : Keep s u) (t : TablesOK s) :
    TablesOK u := fun p hp => (h _ (by omega)).trans (t _ hp)

def partialPush (s : MachineState) := mPushRun.res.toState s
def opened (s : MachineState) := mSaveRun.res.toState (partialPush s)

structure Entered (s u : MachineState) : Prop where
  pc : u.pc = 0x241c
  sp : u.getReg .x2 = Signer.BuildFrame.fp
  fp : u.getReg .x8 = leafStack
  arg : u.getReg .x10 = 3
  layer : u.getReg .x9 = 3
  off : u.getReg .x19 = 0
  ret : u.getMem 16769448 = 0x17d8
  keep : Keep s u


theorem push_step {s : MachineState} (h : Start s) : Steps signImage s 7 7 (partialPush s) := by
  have sp : s.getReg .x2 = 16769456#64 := h.sp
  refine symRun_sound mPushRun mPush_at _ h.pc ?_
  simp only [Result.obligs,mPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  repeat' apply And.intro
  all_goals decide

theorem push_stack {s : MachineState} (h : Start s) : (partialPush s).getReg .x2 = 16769312#64 := by
  have sp : s.getReg .x2 = 16769456#64 := h.sp
  simp only [partialPush,Result.toState,SymState.toState_getReg,mPushRun.res,RegFile.get,E.eval,BinOp.eval,sp]
  rfl

theorem push_data {s : MachineState} (h : Start s) (p : Word) :
    (partialPush s).getMem p =
      if p = 16769408 then s.getReg .x20 else if p = 16769416 then s.getReg .x19 else
      if p = 16769424 then s.getReg .x18 else if p = 16769432 then s.getReg .x9 else
      if p = 16769440 then s.getReg .x8 else if p = 16769448 then 0x17d8 else s.getMem p := by
  have sp : s.getReg .x2 = 16769456#64 := h.sp
  simp only [partialPush,Result.toState,SymState.toState_getMem,mPushRun.res,memEval,Addr.eval,E.eval,sp,h.ret]
  rfl

theorem save_first {s : MachineState} (h : Start s) :
    Steps signImage s 7 7 (partialPush s) ∧ (partialPush s).getReg .x2 = 16769312#64 ∧
      (partialPush s).getMem 16769448 = 0x17d8 ∧ Keep s (partialPush s) := by
  refine ⟨push_step h,push_stack h,?_,?_⟩
  · rw [push_data h];rfl
  · intro p hp
    rw [push_data h]
    repeat' rw [if_neg (by intro e;subst p;exact absurd hp (by decide))]

theorem open_frame {s : MachineState} (h : Start s) :
    Steps signImage s 17 17 (opened s) ∧ Entered s (opened s) := by
  obtain ⟨st,sp,ret,keep⟩ := save_first h
  have ho : mSaveRun.res.obligs (partialPush s) := by
    simp only [Result.obligs,mSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp];decide
  have hm (p : Word) (hp : p.toNat < 16769312 ∨ 16769448 ≤ p.toNat) :
      (opened s).getMem p = (partialPush s).getMem p := by
    simp only [opened,Result.toState,SymState.toState_getMem,mSaveRun.res,memEval,Addr.eval,E.eval,sp]
    repeat' rw [if_neg (by intro e;subst p;exact absurd hp (by decide))]
  refine ⟨st.trans (symRun_sound mSaveRun mSave_at _ rfl ho),rfl,sp,?_,h.layer,h.layer,rfl,
    (hm _ (by decide)).trans ret,keep.trans (fun p hp => hm p (by omega))⟩
  simp only [opened,Result.toState,SymState.toState_getReg,mSaveRun.res,RegFile.get,E.eval,sp]
  rfl

end TopBatch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
