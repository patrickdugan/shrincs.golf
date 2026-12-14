import ShrincsGolfCandidate.Match.Tapered.MachineSignerInsert
import ShrincsGolfCandidate.Match.Tapered.MachineSignerInit
import ShrincsGolfCandidate.Match.Tapered.MachineBatch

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

/-! ## Persistent lazy records and their exact child links -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St}
  {x y : ℕ} {node : Node} {vs xs : List Node}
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


def Kind : Tr → VT → Prop
  | .tip _,.low _ _ => True
  | .join _ _ _ _,.up _ _ _ => True
  | _,_ => False

/-- The allocation witness ensures no later insert can overwrite this cell. -/
/- Batch joins can occupy both halves of an allocated row. The live count still bounds every record. -/
structure Current (s : MachineState) (ix id : ℕ) (v : VT) : Prop where
  value : SignerInsert.Value s id v.val
  origin : ∃ l tree a, Site l tree a ∧ a.t = ix ∧ a.t ≠ 1 ∧
    s.getMem 1891664 = addr l ∧ s.getMem (field ix 5) = addr (Search.Init.base tree a) ∧
    Search.Init.base tree a ≤ id ∧ id < Search.Init.base tree a + 2*tree.cap ∧
    id < Search.Init.base tree a + (s.getMem (field ix 7)).toNat ∧ Kind tree v

/-- A complete VT with its concrete base-relative leaf nonce and internal child links. -/
inductive Record (s : MachineState) : ℕ → ℕ → VT → Prop where
  | low {ix id nonce : ℕ} {v : Node}
      (row : Current s ix id (.low v nonce))
      (offset : id = (s.getMem (field ix 5)).toNat + nonce) :
      Record s ix id (.low v nonce)
  | up {ix id lhs rhs : ℕ} {v : Node} {x y : VT}
      (row : Current s ix id (.up v x y))
      (links : s.getMem (addr (childrenAt id)) = Unwind.children lhs rhs)
      (first : Record s (2*ix) lhs x) (second : Record s (2*ix+1) rhs y) :
      Record s ix id (.up v x y)

def Recorded (s : MachineState) (ix base : ℕ) (xs : List VT) :=
  ∀ j, (hj : j < xs.length) → Record s ix (base+j) xs[j]

def Archive (s u : MachineState) := ∀ ix i x, Record s ix i x → Record u ix i x

structure Kept (s u : MachineState) : Prop where
  current : ∀ ix id v, Current s ix id v → Current u ix id v
  base : ∀ ix id v, Current s ix id v → u.getMem (field ix 5) = s.getMem (field ix 5)
  links : ∀ ix id v, Current s ix id v →
    u.getMem (addr (childrenAt id)) = s.getMem (addr (childrenAt id))

variable {id : ℕ} {x : VT} {ws : List VT}

theorem Current.bounds (h : Current s ix id x) :
    ix < 1024 ∧ 0 < id ∧ id < 160000 := by
  obtain ⟨l,tree,a,site,rfl,ne,_,_,lo,up,_⟩ := h.origin
  have := (site.room ne).first
  have := (site.room ne).last
  exact ⟨site.high,by omega,by omega⟩

theorem Record.current (h : Record s ix id x) : Current s ix id x := by
  cases h with
  | low row _ => exact row
  | up row _ _ _ => exact row

theorem Record.value (h : Record s ix id x) : SignerInsert.Value s id x.val :=
  h.current.value

theorem Record.bound (h : Record s ix id x) : 0 < id ∧ id < 160000 := h.current.bounds.2

theorem Kept.archive (h : Kept s u) : Archive s u := by
  intro ix i x recd
  induction recd with
  | low row off => exact .low (h.current _ _ _ row) (by rw [h.base _ _ _ row];exact off)
  | up row links _ _ il ir =>
    exact .up (h.current _ _ _ row) ((h.links _ _ _ row).trans links) il ir

theorem Archive.trans (h : Archive s u) (p : Archive u v) : Archive s v :=
  fun _ _ _ r => p _ _ _ (h _ _ _ r)

theorem Recorded.move (h : Recorded s ix base ws) (m : Archive s u) : Recorded u ix base ws :=
  fun _ hj => m _ _ _ (h _ hj)

theorem Recorded.push (h : Recorded s ix base ws) (r : Record s ix (base+ws.length) x) :
    Recorded s ix base (ws++[x]) := by
  intro j hj
  by_cases e : j < ws.length
  · rw [List.getElem_append_left e];exact h j e
  · have eq : j = ws.length := by simp at hj;omega
    subst j
    simpa using r

theorem Recorded.empty (s : MachineState) (ix base : ℕ) : Recorded s ix base [] :=
  fun _ hj => (Nat.not_lt_zero _ hj).elim

theorem Archive.ofRows (global : u.getMem 1891664 = s.getMem 1891664)
    (base : ∀ i, i < 1024 → u.getMem (field i 5) = s.getMem (field i 5))
    (count : ∀ i, i < 1024 → u.getMem (field i 7) = s.getMem (field i 7))
    (vals : ∀ i v, i < 160000 → SignerInsert.Value s i v → SignerInsert.Value u i v)
    (kids : ∀ i, i < 160000 → u.getMem (addr (childrenAt i)) = s.getMem (addr (childrenAt i))) :
    Archive s u := by
  apply Kept.archive
  refine ⟨?_,fun _ _ _ old => base _ old.bounds.1,fun _ _ _ old => kids _ old.bounds.2.2⟩
  intro i j v old
  have bounds := old.bounds
  obtain ⟨l,tree,a,site,ix,ne,gl,b,lo,up,placed⟩ := old.origin
  exact ⟨vals _ _ bounds.2.2 old.value,l,tree,a,site,ix,ne,global.trans gl,
    (base _ bounds.1).trans b,lo,up,by rw [count _ bounds.1];exact placed⟩

theorem Archive.low (m : ∀ q : Word, q.toNat < 12859520 → u.getMem q = s.getMem q) :
    Archive s u := by
  refine .ofRows (m _ (by decide)) ?_ ?_ ?_ ?_
  · intro i hi
    have := tree_valid hi (f:=5) (by decide)
    exact m _ (by rw [field,this.1.nat];omega)
  · intro i hi
    have := tree_valid hi (f:=7) (by decide)
    exact m _ (by rw [field,this.1.nat];omega)
  · exact fun _ _ hi old => old.move hi (fun p hp _ up => m _ (by rw [hp.nat];omega))
  · intro i hi
    have ok := valueValid hi
    exact m _ (by rw [ok.2.2.1.nat];omega)

theorem Archive.keeps (h : Keeps ix s u) (hi : ix < 1024) : Archive s u := by
  refine .ofRows (h _ (.outside hi (.inl (by decide)))) ?_ ?_ (fun _ _ hj => h.value hi hj) ?_
  · exact fun _ hj => h.row hi hj (by decide) (.inr (by decide))
  · exact fun _ hj => h.row hi hj (by decide) (.inr (by decide))
  · intro i hj
    have ok := valueValid hj
    exact h _ (.outside hi (by rw [ok.2.2.1.nat];omega))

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

/-! ## Canonical owner IDs and exact duplicate flags -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St}
  {x y : ℕ} {node : Node} {vs xs : List Node}

/-- The AVL dictionary returns the first position, including when a value
has appeared several times and subsequent slots have been skipped. -/
def First (t : Tree) (vs : List Node) :=
  ∀ v : Node, lookup t v.toNat = if v ∈ vs then some ⟨v.toNat,vs.idxOf v+1⟩ else none

theorem First.empty : First .nil [] := by intro v;rw [if_neg (by simp)];rfl

theorem First.catalogue (h : First t vs) : Catalogue t vs := by
  intro v
  rw [h]
  by_cases m : v ∈ vs <;> simp [m]

theorem index_append_self (vs : List Node) (v : Node) :
    (vs ++ [v]).idxOf v = vs.idxOf v := by
  rw [List.idxOf_append]
  split
  · rfl
  · next ne => simp [List.idxOf_eq_length ne]

theorem First.pick (h : First t vs) (v : Node) :
    chosen t ⟨v.toNat,vs.length+1⟩ = ⟨v.toNat,vs.idxOf v+1⟩ := by
  rw [chosen];dsimp only;rw [h v]
  split
  · rfl
  · next ne => rw [List.idxOf_eq_length ne];rfl

theorem First.push (h : First t vs) (valid : Valid vs.length t) (v : Node) :
    First (insert t ⟨v.toNat,vs.length+1⟩).tree (vs ++ [v]) := by
  have post := insert_post (e:=⟨v.toNat,vs.length+1⟩) valid rfl
  intro y
  by_cases e : y = v
  · subst y
    rw [show lookup (insert t ⟨v.toNat,vs.length+1⟩).tree v.toNat =
        some (chosen t ⟨v.toNat,vs.length+1⟩) from post.target,h.pick,
        if_pos (by simp),index_append_self]
  · have ne : y.toNat ≠ v.toNat := fun he => e (BitVec.eq_of_toNat_eq he)
    rw [post.other _ ne,h,List.idxOf_append]
    by_cases b : y ∈ vs <;> simp [b,e]

def badge (vs : List Node) (v : Node) : BitVec 8 :=
  if vs.count v = 1 then 0 else 1

structure Flags (s : MachineState) (base : ℕ) (vs : List Node) : Prop where
  owner : ∀ i, (hi : i < vs.length) →
    half s (ownerAt (base+i)) = vs.idxOf vs[i] + 1
  dup : ∀ i, (hi : i < vs.length) →
    s.getByte (addr (dupAt (base+i))) = badge vs vs[i]

structure Book (s : MachineState) (ix base : ℕ) (vs : List Node) : Prop extends Flags s base vs where
  tree : ∃ t, First t vs ∧ Rep s (.seen ix base) vs.length t

theorem uniqueIndex {v : Node} (hi : i < vs.length) (atI : vs[i] = v)
    (once : vs.count v = 1) : i = vs.idxOf v := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero =>
      change y = v at atI
      subst y
      simp
    | succ i =>
      have hi' : i < ys.length := by simpa using hi
      change ys[i] = v at atI
      have mem : v ∈ ys := atI ▸ List.getElem_mem (l:=ys) hi'
      have pos := List.count_pos_iff.mpr mem
      have ne : y ≠ v := by
        intro eq
        subst y
        rw [List.count_cons_self] at once
        omega
      rw [List.count_cons_of_ne ne] at once
      simp [ne,ih hi' atI once]

theorem badge_new (vs : List Node) (v : Node) :
    badge (vs ++ [v]) v = if v ∈ vs then 1 else 0 := by
  simp only [badge,List.count_append,List.count_singleton_self,Nat.add_eq_right,List.count_eq_zero]
  split <;> simp_all

theorem badge_old {v : Node} (hi : i < vs.length) :
    badge (vs ++ [v]) vs[i] =
      if v ∈ vs ∧ i = vs.idxOf v then 1 else badge vs vs[i] := by
  by_cases e : vs[i] = v
  · rw [e,badge_new]
    have mem : v ∈ vs := e ▸ List.getElem_mem hi
    by_cases one : vs.count v = 1
    · simp [mem,uniqueIndex hi e one]
    · simp [badge,mem,one]
  · have diff : ¬(v ∈ vs ∧ i = vs.idxOf v) := by
      rintro ⟨_,rfl⟩
      exact e (List.getElem_idxOf hi)
    rw [if_neg diff]
    simp [badge,Ne.symm e]

theorem First.owner (h : First t vs) (v : Node) :
    SignerInsert.slotOwner t vs.length v = vs.idxOf v + 1 := by
  rw [SignerInsert.slotOwner,h.pick]

theorem First.known (h : First t vs) (v : Node) :
    lookup t v.toNat ≠ none ↔ v ∈ vs := by rw [h v];by_cases e : v ∈ vs <;> simp [e]

theorem firstFlag (h : First t vs) (flags : Flags s base vs)
    (lo : 2 ≤ base) (hi : i < vs.length) :
    SignerInsert.dupAfter s base vs.length (base+i) t node = badge (vs ++ [node]) vs[i] := by
  have eq : base+i = globalSlot base (vs.idxOf node + 1) ↔ i = vs.idxOf node := by
    unfold globalSlot;omega
  have ne : base+i ≠ base+vs.length := by omega
  simp only [SignerInsert.dupAfter,h.owner,h.known,eq,ne,or_false,if_false,flags.dup i hi,badge_old hi]

theorem flagsFresh (h : SignerInsert.Fresh s f ix base vs.length x y t node)
    (flags : Flags s base vs) (idx : First t vs) :
    Flags f base (vs++[node]) := by
  have low := h.seen.layout.2.2.2.1
  have high := h.seen.layout.2.2.2.2
  constructor
  · intro j hj
    have len : j < vs.length+1 := by simpa using hj
    rw [h.owner _ (by omega)]
    by_cases old : j < vs.length
    · rw [if_neg (by omega),flags.owner j old,List.getElem_append_left old,List.idxOf_append,
        if_pos (List.getElem_mem old)]
    · have eq : j = vs.length := by omega
      subst j
      simp [idx.owner,index_append_self]
  · intro j hj
    have len : j < vs.length+1 := by simpa using hj
    by_cases old : j < vs.length
    · rw [h.flags _ (by omega),List.getElem_append_left old]
      exact firstFlag idx flags low old
    · have eq : j = vs.length := by omega
      subst j
      rw [h.duplicate]
      simp only [List.getElem_cons_zero,List.getElem_append_right le_rfl,Nat.sub_self,badge_new]
      rw [idx node]
      by_cases m : node ∈ vs <;> simp [m]

theorem bookFresh (h : SignerInsert.Fresh s f ix base vs.length x y t node)
    (valid : Valid vs.length t) (flags : Flags s base vs) (idx : First t vs) :
    Book f ix base (vs++[node]) := by
  refine ⟨flagsFresh h flags idx,_,idx.push valid node,?_⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using h.seen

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

/-! ## Preservation of duplicate and owner metadata -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St}
  {x y : ℕ} {node : Node} {vs xs : List Node}

structure MarkedAt (s f : MachineState) (i : ℕ) : Prop where
  owner : half f (ownerAt i) = half s (ownerAt i)
  dup : f.getByte (addr (dupAt i)) = s.getByte (addr (dupAt i))

theorem MarkedAt.trans (h : MarkedAt s u i) (k : MarkedAt u f i) : MarkedAt s f i :=
  ⟨k.owner.trans h.owner,k.dup.trans h.dup⟩

theorem MarkedAt.isolated (hi : i < 160000)
    (m : ∀ q : Word, 9225616 ≤ q.toNat → q.toNat < 9705616 → f.getMem q = s.getMem q) :
    MarkedAt s f i := by
  have own := owner_valid hi
  have dup := dupValid hi
  constructor
  · rw [half,MachineState.getHalfword,m _ (by rw [own.1.floor];omega) (by rw [own.1.floor];omega)]
    rfl
  · rw [MachineState.getByte,m _ (by rw [dup.floor];unfold dupAt;omega)
      (by rw [dup.floor];unfold dupAt;omega)]
    rfl

theorem MarkedAt.keeps (keep : Keeps ix s f) (hi : ix < 1024) (hj : i < 160000) :
    MarkedAt s f i := .isolated hj (fun _ lo up => keep _ (.outside hi (by omega)))

theorem Book.move (old : Book s ix base vs)
    (marks : ∀ j, j < vs.length → MarkedAt s u (base+j))
    (rep : ∀ t, Rep s (.seen ix base) vs.length t → Rep u (.seen ix base) vs.length t) :
    Book u ix base vs := by
  obtain ⟨t,first,mem⟩ := old.tree
  exact ⟨⟨fun i hi => (marks i hi).owner.trans (old.owner i hi),
    fun i hi => (marks i hi).dup.trans (old.dup i hi)⟩,t,first,rep t mem⟩

theorem Book.empty (old : History s ix base []) : Book s ix base [] := by
  obtain ⟨t,_,rep⟩ := old.dictionary
  have e : t = .nil := by
    cases t with
    | nil => rfl
    | node l e r =>
      have h := rep.valid.children
      simp at h;omega
  subst t
  exact ⟨⟨fun _ hj => (Nat.not_lt_zero _ hj).elim,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩,
    .nil,First.empty,rep⟩

def dirty (s : MachineState) := s.getByte (addr dirtyFlag) &&& 1#8

theorem dirtyEq (m : f.getMem 1891688 = s.getMem 1891688) : dirty f = dirty s := by
  apply congrArg (fun x : BitVec 8 => x &&& 1#8)
  change extractByte (f.getMem 1891688) 0 = extractByte (s.getMem 1891688) 0
  rw [m]

theorem dirtyLow (m : ∀ q : Word, q.toNat < 12859520 → f.getMem q = s.getMem q) :
    dirty f = dirty s := dirtyEq (m _ (by decide))

theorem untouchedMarks (out : SignerInsert.Fresh s f ix base n x y t node)
    (valid : Valid n t) (hi : i < 160000) (other : i < base ∨ base+(n+1) ≤ i) :
    MarkedAt s f i := by
  have range : 0 < SignerInsert.slotOwner t n node ∧ SignerInsert.slotOwner t n node ≤ n+1 :=
    (insert_post (e:=⟨node.toNat,n+1⟩) valid rfl).range
  have low := out.seen.layout.2.2.2.1
  have diff : i ≠ base+n := by omega
  have ne : i ≠ globalSlot base (SignerInsert.slotOwner t n node) := by
    unfold globalSlot;omega
  refine ⟨(out.owner i hi).trans (if_neg diff),?_⟩
  rw [out.flags _ hi,SignerInsert.dupAfter,if_neg (fun h => h.2.elim ne diff),if_neg diff]

theorem Book.low (old : Book s ix base vs) (low : ∀ q : Word,
    q.toNat < 12859520 → u.getMem q = s.getMem q) : Book u ix base vs := by
  obtain ⟨t,_,r⟩ := old.tree
  have lim := r.layout.2.2.2.2
  exact old.move (fun _ hj => .isolated (by omega) (fun _ _ hi => low _ (by omega)))
    (fun _ old => old.stable (fun _ _ up => low _ (by omega)))

structure Publish (s f : MachineState) (ix base n : ℕ) (t : Tree) (node : Node) : Prop where
  push : ∀ vs, vs.length = n → First t vs → Book s ix base vs → Book f ix base (vs++[node])
  flag : dirty f = if lookup t node.toNat = none then dirty s else 1

theorem Publish.ofOutcome (out : SignerMore.Outcome s v sp ix base n x y t f node)
    (valid : Valid n t) (m : ∀ q : Word, q.toNat < 12859520 → v.getMem q = u.getMem q) : Publish u f ix base n t node := by
  obtain ⟨w,put,post⟩ := out.trace
  have ok := put.fresh out.call.frame.space.inner
  have atF (q : Word) (_ : q.toNat < 12859520) : f.getMem q = w.getMem q := by
    unfold MachineState.getMem;rw [post]
  constructor
  · intro vs eq first old
    subst n
    exact (bookFresh ok valid (old.low m).toFlags first).low atF
  · rw [dirtyLow atF,← dirtyLow m]
    unfold dirty;rw [ok.dirty];split <;> rfl

theorem Publish.clean (out : Publish s f ix base n t node) (h : First t vs)
    (nodup : vs.Nodup) :
    dirty f = 0 ↔ dirty s = 0 ∧ (vs++[node]).Nodup := by
  rw [out.flag,h node]
  by_cases mem : node ∈ vs
  · simp [mem,List.nodup_append,nodup]
  · simp [mem,List.nodup_append,nodup]
    exact fun _ _ h e => mem (e ▸ h)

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

/-! ## Records for every examined input, including rejected duplicates -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St}
  {x y : ℕ} {node : Node} {vs xs : List Node}

def RowValue (s : MachineState) (ix id : ℕ) (entry : Search.Replay.Entry) : Prop :=
  ∃ x y, Record s ix id (.up entry.2 x y) ∧ x.val = entry.1.1 ∧ y.val = entry.1.2

def Examined (s : MachineState) (ix base : ℕ) : St → Prop
  | .tip vs => ∀ i, (hi : i < vs.length) → Record s ix (base+i) (.low vs[i] i)
  | .join es _ _ _ _ _ => ∀ i, (hi : i < es.length) → RowValue s ix (base+i) es[i]

theorem Examined.init (s : MachineState) (ix base : ℕ) (tree : Tr) :
    Examined s ix base (St.init tree) := by
  cases tree <;> simp [St.init,Examined]

theorem Examined.move (old : Examined s ix base st) (m : Archive s f) :
    Examined f ix base st := by
  cases st with
  | tip => exact fun i hi => m _ _ _ (old i hi)
  | join =>
    intro j hj
    obtain ⟨x,y,recX,left,right⟩ := old j hj
    exact ⟨x,y,m _ _ _ recX,left,right⟩

theorem Examined.tip (old : Examined s ix base (.tip vs))
    (m : Archive s f) (new : Record f ix (base+vs.length) (.low node vs.length)) :
    Examined f ix base (.tip (vs++[node])) := by
  intro j hj
  by_cases e : j < vs.length
  · rw [List.getElem_append_left e]
    exact m _ _ _ (old j e)
  · have eq : j = vs.length := by simp at hj;omega
    subst j
    simpa using new

theorem Examined.join {h' : Half} {x y : VT}
    (old : Examined s ix base (waiting es h))
    (m : Archive s f) (new : Record f ix (base+es.length) (.up node x y)) :
    Examined f ix base (waiting (es++[((x.val,y.val),node)]) h') := by
  intro j hj
  by_cases e : j < es.length
  · rw [List.getElem_append_left e]
    exact (old.move m) j e
  · have eq : j = es.length := by simp at hj;omega
    subst j
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
    exact ⟨x,y,new,rfl,rfl⟩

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
  header : a.t ≠ 1 → Header s a.t tree st
  history : a.t ≠ 1 → History s a.t (Search.Init.base tree a) (seen st)
  stored : a.t ≠ 1 → Stored s (Search.Init.base tree a) (seen st)
  examined : a.t ≠ 1 → Examined s a.t (Search.Init.base tree a) st
  book : a.t ≠ 1 → Book s a.t (Search.Init.base tree a) (seen st)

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

def Matches (s : MachineState) (ix : ℕ) (count : Word) (x y : ℕ) (p : VT × VT) :=
  if count &&& 1#64 = 0 then Record s (2*ix) y p.1 ∧ Record s (2*ix+1) x p.2
  else Record s (2*ix) x p.1 ∧ Record s (2*ix+1) y p.2

theorem Matches.move {count : Word} {x y : ℕ} {p : VT × VT}
    (h : Matches s ix count x y p) (m : Archive s u) : Matches u ix count x y p := by
  unfold Matches at *
  split at h <;> rename_i c
  · rw [if_pos c];exact ⟨m _ _ _ h.1,m _ _ _ h.2⟩
  · rw [if_neg c];exact ⟨m _ _ _ h.1,m _ _ _ h.2⟩

theorem Matches.all {count : Word} {x : ℕ} {ids : List ℕ} {pairs : List (VT × VT)}
    (h : List.Forall₂ (Matches s ix count x) ids pairs) (m : Archive s u) :
    List.Forall₂ (Matches u ix count x) ids pairs := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.move m) ih

theorem Matches.detail {count : Word} {x y : ℕ} {p : VT × VT} (h : Matches s ix count x y p) :
    ∃ vx vy, SignerInsert.Value s x vx ∧ SignerInsert.Value s y vy ∧
      (orient count ⟨x,y,vx,vy⟩).left = p.1.val ∧ (orient count ⟨x,y,vx,vy⟩).right = p.2.val ∧
      Record s (2*ix) (orient count ⟨x,y,vx,vy⟩).x p.1 ∧
      Record s (2*ix+1) (orient count ⟨x,y,vx,vy⟩).y p.2 := by
  unfold Matches at h
  split at h <;> rename_i c
  · simp only [orient,if_pos c]
    exact ⟨_,_,h.2.value,h.1.value,rfl,rfl,h⟩
  · simp only [orient,if_neg c]
    exact ⟨_,_,h.1.value,h.2.value,rfl,rfl,h⟩

structure Records (s : MachineState) (a : Args) (b : ℕ) (lt rt : Tr) (h : Half) : Prop where
  first : Recorded s (2*a.t) (Search.Init.base lt (left a b)) h.xs
  second : Recorded s (2*a.t+1) (Search.Init.base rt (right a b lt)) h.ys

theorem Records.move {a : Args} {lt rt : Tr} (d : Records s a b lt rt h)
    (m : Archive s u) : Records u a b lt rt h := ⟨d.first.move m,d.second.move m⟩

/-- Remaining FIFO suffix and its source ID. Only child records can occur
in this cursor, so installing another value at the parent is disjoint. -/
def Cursor (s : MachineState) (tree : Tr) (a : Args) (h : Half) :=
  ∃ x ids, s.getMem (field a.t 8) = addr (Search.headId ids) ∧
    Search.Links s nextBase ids ∧
    (ids ≠ [] → s.getMem (field a.t 9) = addr x ∧
        a.tid ≤ x ∧ x < Search.Init.before tree a) ∧
    (∀ y ∈ ids, a.tid ≤ y ∧ y < Search.Init.before tree a) ∧
    List.Forall₂ (Matches s a.t (countOf h) x) ids h.q

structure Local (s : MachineState) (l b n : ℕ) (lt rt : Tr)
    (a : Args) (h : Half) : Prop where
  count : s.getMem (field a.t 6) = countOf h
  tables : Tables s l b lt rt a h
  recorded : Records s a b lt rt h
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
  refine ⟨e.toStatic,fun _ => e.header,?_,?_,fun _ => Examined.init _ _ _ _,?_⟩
  · rw [Search.Replay.empty_seen];exact e.history
  · rw [Search.Replay.empty_seen]
    intro _ j hj
    simp at hj
  · rw [Search.Replay.empty_seen];exact fun p => Book.empty (e.history p)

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
  refine ⟨e.count,?_,⟨Recorded.empty _ _ _,Recorded.empty _ _ _⟩,Cursor.empty e.cursor rfl⟩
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

/-- The caller's global variables and output cells.  Row zero is never
allocated, so that disjoint row frames also account for these locations.
The temporary unrank digits are not a dependency of any live subtree. -/
def SearchPin (q : Word) : Prop :=
  q.toNat < 1891688 ∨ q.toNat = 2531696 ∨ q.toNat = 2646392 ∨
  q.toNat = 3286400 ∨ q.toNat = 3286408 ∨
  11529624 ≤ q.toNat ∧ q.toNat < 12022128 ∨ 12710128 ≤ q.toNat ∧ q.toNat < 12859520

theorem SearchPin.away {q : Word} {g : ℕ} (h : SearchPin q) (hi : ix < 1024)
    (hg : g < 160000) : SignerInsert.Away ix g q := by
  have a := tree_valid hi (f:=7) (by decide)
  unfold SearchPin at h
  refine ⟨by omega,?_,by unfold dirtyFlag;omega,by omega,?_,by omega,by omega⟩
  · rw [ne_eq,BitVec.toNat_eq,a.1.nat];omega
  · unfold valueAt;omega

structure Same (s u : MachineState) (z : Area) : Prop where
  archive : Archive s u
  marks : ∀ i, i < 160000 → z.val i → MarkedAt s u i
  clear : (∀ i, z.val i) → dirty u = dirty s
  globals : ∀ q : Word, q.toNat < 1887312 ∨ 1887488 ≤ q.toNat ∧ q.toNat < 1891688 →
    u.getMem q = s.getMem q
  pins : z.row 0 → ∀ q : Word, SearchPin q → u.getMem q = s.getMem q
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
  ⟨h.archive,fun i hi ok => h.marks i hi (le.val i ok),
   fun all => h.clear (fun i => le.val i (all i)),h.globals,
   fun ok => h.pins (le.row 0 ok),fun i j hi hj ok => h.row i j hi hj (ok.imp_left (le.row _)),
   fun i x hi ok => h.values i x hi (le.val _ ok),
   fun i base n t row vals => h.rep i base n t (le.row _ row)
     (fun j lo up => le.val _ (vals j lo up)),
   fun i hi ok => h.entry i hi (le.slot i ok),fun i hi ok => h.last i hi (le.slot i ok),
   fun i hi ok => h.link i hi (le.link i ok),fun ok => h.top (le.top ok)⟩

theorem Same.trans (h : Same s u z) (k : Same u v z) : Same s v z :=
  ⟨h.archive.trans k.archive,fun i hi ok => (h.marks i hi ok).trans (k.marks i hi ok),
   fun all => (k.clear all).trans (h.clear all),fun q lo => (k.globals q lo).trans (h.globals q lo),
   fun ok q hq => (k.pins ok q hq).trans (h.pins ok q hq),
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
  refine ⟨Archive.low m,fun i hi _ => .isolated hi (fun _ _ up => m _ (by omega)),
    fun _ => dirtyLow m,fun q lo => m _ (by omega),
    fun _ q lo => m _ (by unfold SearchPin at lo;omega),?_,?_,?_,?_,?_,?_,?_⟩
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
    fun ne => ⟨by rw [count,(d.header ne).count],by rw [cap,(d.header ne).cap]⟩,?_,?_,fun p => (d.examined p).move same.archive,?_⟩
  · intro ne
    obtain ⟨old,t,c,r⟩ := d.history ne
    exact ⟨count.trans old,t,c,same.rep _ _ _ _ row (kept ne) r⟩
  · intro ne j hj
    have lim := (site.room ne).last
    exact same.values _ _ (by omega) (kept ne _ (by omega) (by omega)) (d.stored ne j hj)
  · intro ne
    have lim := (site.room ne).last
    exact (d.book ne).move
      (fun j hj => same.marks _ (by omega) (kept ne _ (by omega) (by omega)))
      (fun t => same.rep _ _ _ _ row (kept ne))

theorem Cursor.move (cur : Cursor s tree a h) (_site : Site l tree a)
    (head : u.getMem (field a.t 8) = s.getMem (field a.t 8))
    (last : u.getMem (field a.t 9) = s.getMem (field a.t 9))
    (link : ∀ i, a.tid ≤ i → i < Search.Init.before tree a → nextId u i = nextId s i)
    (keep : Archive s u) :
    Cursor u tree a h := by
  obtain ⟨x,ids,root,links,off,bound,rel⟩ := cur
  refine ⟨x,ids,head.trans root,chainMove links (fun j hj =>
      link j (bound j hj).1 (bound j hj).2),
    fun ne => ⟨last.trans (off ne).1,(off ne).2⟩,bound,Matches.all rel keep⟩

theorem Cursor.copy (cur : Cursor s tree a h) (site : Site l tree a)
    (same : Same s u (zone tree a)) : Cursor u tree a h := by
  have := site.span.2
  refine cur.move site (same.row _ 8 site.high (by decide) (.inl (.self _)))
    (same.row _ 9 site.high (by decide) (.inl (.self _))) ?_ ?_
  · exact fun i lo hi => same.link _ (by omega) ⟨lo,hi⟩
  · exact same.archive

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
          local'.tables.copy site lens same,local'.recorded.move same.archive,local'.cursor.copy site same⟩,
        il first site.first lw (same.restrict (zoneLeft ..)),
        ir second site.second rw' (same.restrict (zoneRight _ site.positive ..))⟩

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

/-! ## Older records survive the next allocation -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

structure Permit (s : MachineState) (ix base n : ℕ) : Prop where
  site : ∃ l tree a, Site l tree a ∧ a.t = ix ∧ a.t ≠ 1 ∧ Search.Init.base tree a = base ∧
    n < tree.cap ∧ s.getMem 1891664 = addr l
  baseWord : s.getMem (field ix 5) = addr base
  count : s.getMem (field ix 7) = addr n

theorem Data.permit (old : Data s pos l tree a st) (site : Site l tree a) (ne : a.t ≠ 1)
    (cap : n < tree.cap) (len : (seen st).length = n) :
    Permit s a.t (Search.Init.base tree a) n :=
  ⟨⟨l,tree,a,site,rfl,ne,rfl,cap,old.coord.globals.1⟩,old.base,
    by rw [← len];exact (old.history ne).count⟩

theorem Permit.move (ok : Permit s ix base n)
    (m : ∀ q : Word, q.toNat < 12859520 → u.getMem q = s.getMem q) :
    Permit u ix base n := by
  obtain ⟨l,tree,a,site,rfl,ne,rfl,lim,level⟩ := ok.site
  have keep (j : ℕ) (hj : j < 14) := m (field a.t j) (by
    have := tree_valid site.high hj
    rw [field,this.1.nat];omega)
  exact ⟨⟨l,tree,a,site,rfl,ne,rfl,lim,(m _ (by decide)).trans level⟩,
    (keep 5 (by decide)).trans ok.baseWord,(keep 7 (by decide)).trans ok.count⟩

theorem Current.away {id j : ℕ} {x : VT} (old : Current s j id x) (ok : Permit s ix base n) :
    id ≠ base+n := by
  obtain ⟨l,tree,a,site,rfl,ne,rfl,lim,level⟩ := ok.site
  obtain ⟨l',tree',a',site',rfl,ne',level',baseWord,lo,up,placed,_⟩ := old.origin
  by_cases same : a.t = a'.t
  · rw [← same,ok.count,addr,BitVec.toNat_ofNat] at placed
    have := (site.room ne).last
    have := (site'.room ne').last
    rw [← same,ok.baseWord,BitVec.toNat_eq,addr,addr,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat] at baseWord
    omega
  · have eq : l = l' := by
      have := site.layer
      have := site'.layer
      rw [level,BitVec.toNat_eq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at level'
      omega
    subst l'
    have := Alloc.apart site.atTree ne site'.atTree ne' same
    omega

theorem installArchive (out : SignerInsert.Inserted s sp ix base n x y t f node)
    (space : SignerInsert.Space sp) (ok : Permit s ix base n) : Archive s f := by
  have full := out.fresh space
  have layout := full.seen.layout
  have hi := layout.2.2.1
  have cap := layout.2.2.2.2
  have sparse := out.sparse space
  have bases (j : ℕ) (hj : j < 1024) : f.getMem (field j 5) = s.getMem (field j 5) :=
    sparse.row hi hj (by decide) (.inr (by decide))
  apply Kept.archive
  refine ⟨?_,fun _ _ _ old => bases _ old.bounds.1,?_⟩
  · intro j id v old
    obtain ⟨bound,_,lim⟩ := old.bounds
    have above : (s.getMem (field j 7)).toNat ≤ (f.getMem (field j 7)).toNat := by
      by_cases eq : j = ix
      · subst j
        have endEq : f.getMem (field ix 7) = addr (n+1) := full.count
        rw [ok.count,endEq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
      · rw [show f.getMem (field j 7) = s.getMem (field j 7) from
          sparse.row hi bound (by decide) (.inl eq)]
    obtain ⟨l,tree,a,site,eq,ne,level,b,lo,up,placed,kind⟩ := old.origin
    exact ⟨sparse.value hi lim (old.away ok) old.value,l,tree,a,site,eq,ne,
      (sparse.globals hi _ (by decide)).trans level,(bases _ bound).trans b,lo,up,by omega,kind⟩
  · intro j id v old
    have diff := old.away ok
    obtain ⟨_,_,h,lo,up,atId⟩ := valueValid old.bounds.2.2
    have row := tree_valid hi (f:=7) (by decide)
    apply sparse
    constructor
    all_goals try rw [h.nat]
    · omega
    · rw [ne_eq,BitVec.toNat_eq,h.nat,row.1.nat];omega
    · unfold dirtyFlag;omega
    · omega
    · unfold valueAt at *;omega
    · omega
    · omega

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

/-- 10 instructions, 10 ordinary cycles. -/
def mCountCode : List (BitVec 32) := [
  0x00351513#32, 0x000585b7#32, 0x62058593#32, 0x00a585b3#32, 0xf8b43823#32,
  0x0005ba83#32, 0x00fff5b7#32, 0x17858593#32, 0x00a58533#32, 0x00053b83#32]

shrincs_block mCountRun := symRun {noAlias := true} mCountCode 0x241c#64 10

theorem mCount_at : CodeAt signImage 0x241c#64 mCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


def loadedCount (s : MachineState) := mCountRun.res.toState s

theorem count412 {s : MachineState} (h : TablesOK s) : s.getMem 16773520 = 412 := by
  rw [h _ (by decide)];decide +kernel

structure Counted (s u : MachineState) : Prop where
  pc : u.pc = 0x2444
  sp : u.getReg .x2 = Signer.BuildFrame.fp
  fp : u.getReg .x8 = leafStack
  size : u.getReg .x23 = 412
  layer : u.getReg .x9 = 3
  off : u.getReg .x19 = 0
  ret : u.getMem 16769448 = 0x17d8
  keep : Keep s u

theorem read_count {s u : MachineState} (h : Entered s u) (tb : TablesOK s) :
    Steps signImage u 10 10 (loadedCount u) ∧ Counted s (loadedCount u) := by
  have fp : u.getReg .x8 = 16769456#64 := h.fp
  have ho : mCountRun.res.obligs u := by
    simp only [Result.obligs,mCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp,h.arg]
    decide
  have mem (p : Word) (hp : p.toNat < 16769312 ∨ 16769448 ≤ p.toNat) :
      (loadedCount u).getMem p = u.getMem p := by
    simp only [loadedCount,Result.toState,SymState.toState_getMem,mCountRun.res,memEval,Addr.eval,E.eval,fp]
    rw [if_neg (by intro e;subst p;exact absurd hp (by decide))]
  refine ⟨symRun_sound mCountRun mCount_at _ h.pc ho,rfl,h.sp,h.fp,?_,h.layer,h.off,
    (mem _ (by decide)).trans h.ret,h.keep.trans (fun p hp => mem p (by omega))⟩
  simp only [loadedCount,Result.toState,SymState.toState_getReg,mCountRun.res,RegFile.get,E.eval,h.arg]
  exact count412 (h.keep.tables tb)

end TopBatch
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

/-- 25 instructions, 31 ordinary cycles. -/
def mArmCode : List (BitVec 32) := [
  0xaaaab537#32, 0xaab5051b#32, 0x02051593#32, 0x00b50533#32, 0xf8a43023#32,
  0x02aab533#32, 0x00355513#32, 0xf6a43c23#32, 0x00449c93#32, 0x00059537#32,
  0xfb050513#32, 0x01950cb3#32, 0x25800513#32, 0x02a48533#32, 0x000595b7#32,
  0x8a058593#32, 0x00a58533#32, 0xf6a43823#32, 0x00053a37#32, 0xe60a0a13#32,
  0x00200d13#32, 0x00100c13#32, 0x000b8b13#32, 0xf9743423#32, 0x0180006f#32]

shrincs_block mArmRun := symRun {noAlias := true} mArmCode 0x2444#64 25

theorem mArm_at : CodeAt signImage 0x2444#64 mArmCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure Routine (s : MachineState) : Prop where
  sp : s.getReg .x2 = Signer.BuildFrame.fp
  fp : s.getReg .x8 = leafStack
  layer : s.getReg .x9 = 3
  limit : s.getReg .x26 = 2
  ret : s.getMem 16769448 = 0x17d8
  inv : s.getMem 16769328 = Signer.LeafGroup.magic
  total : s.getMem 16769336 = 412

structure Group (s : MachineState) (g : ℕ) : Prop extends Routine s where
  start : s.getReg .x19 = word (12*g)
  base : s.getReg .x20 = leafSlot (12*g)
  left : g < 35 → s.getReg .x22 = word (412-12*g)

def groupPC (g : ℕ) : Word := if g = 35 then 0x25d4 else 0x24bc

structure Waiting (s : MachineState) (g : ℕ) : Prop extends Group s g where
  pc : s.pc = groupPC g
  size : s.getReg .x23 = 412

def armed (s : MachineState) := mArmRun.res.toState s

theorem arm_data {s u : MachineState} (h : Counted s u) (p : Word)
    (h0 : p ≠ 16769312) (h1 : p ≠ 16769320) :
    (armed u).getMem p = if p = 16769336 then 412 else
      if p = 16769328 then Signer.LeafGroup.magic else u.getMem p := by
  have fp : u.getReg .x8 = 16769456#64 := h.fp
  simp only [armed,Result.toState,SymState.toState_getMem,mArmRun.res,memEval,Addr.eval,E.eval,fp,h.size]
  have a : 16769456#64 + 18446744073709551472#64 = 16769312 := rfl
  have b : 16769456#64 + 18446744073709551480#64 = 16769320 := rfl
  rw [a,b,if_neg h0,if_neg h1]
  rfl

theorem arm_group {s u : MachineState} (h : Counted s u) :
    Steps signImage u 25 31 (armed u) ∧ Waiting (armed u) 0 ∧ Keep s (armed u) := by
  have fp : u.getReg .x8 = 16769456#64 := h.fp
  have ho : mArmRun.res.obligs u := by
    simp only [Result.obligs,mArmRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
    decide
  have mem (p : Word) (hp : p.toNat < 16769312 ∨ 16769448 ≤ p.toNat) :
      (armed u).getMem p = u.getMem p := by
    rw [arm_data h]
    all_goals first | exact fun eq => by subst p;exact absurd hp (by decide) |
      rw [if_neg (by intro e;subst p;exact absurd hp (by decide)),if_neg (by intro e;subst p;exact absurd hp (by decide))]
  refine ⟨symRun_sound mArmRun mArm_at _ h.pc ho,⟨⟨⟨h.sp,h.fp,h.layer,rfl,(mem _ (by decide)).trans h.ret,
    ?_,?_⟩,h.off,rfl,fun _ => h.size⟩,rfl,h.size⟩,h.keep.trans (fun p hp => mem p (by omega))⟩
  · rw [arm_data h _ (by decide) (by decide)];rfl
  · rw [arm_data h _ (by decide) (by decide)];rfl

theorem begin_groups {s : MachineState} (h : Start s) :
    ∃ u, Steps signImage s 52 58 u ∧ Waiting u 0 ∧ Keep s u := by
  obtain ⟨st,v⟩ := open_frame h
  obtain ⟨ss,w⟩ := read_count v h.tables
  obtain ⟨su,hu⟩ := arm_group w
  exact ⟨_,(st.trans ss).trans su,hu⟩

end TopBatch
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

/-- 3 instructions, 3 ordinary cycles. -/
def mBoundCode : List (BitVec 32) := [
  0x00c00513#32, 0x000b0913#32, 0x00ab6463#32]

shrincs_block mBoundRun := symRun {noAlias := true} mBoundCode 0x24bc#64 3

theorem mBound_at : CodeAt signImage 0x24bc#64 mBoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def mFullCode : List (BitVec 32) := [
  0x00c00913#32]

shrincs_block mFullRun := symRun {noAlias := true} mFullCode 0x24c8#64 1

theorem mFull_at : CodeAt signImage 0x24c8#64 mFullCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure Sized (s : MachineState) (g : ℕ) : Prop extends Group s g where
  pc : s.pc = 0x24cc
  size : s.getReg .x23 = 412
  count : s.getReg .x18 = word (grpLeaves 3 g)

theorem Sized.caller {s : MachineState} {g : ℕ} (h : Sized s g) :
    Signer.LeafGroup.GroupStart s g :=
  ⟨h.pc,h.fp,h.sp,h.layer,h.start,h.limit,h.inv⟩

def bounded (s : MachineState) := mBoundRun.res.toState s
def fullSize (s : MachineState) := mFullRun.res.toState (bounded s)

theorem size_group {s : MachineState} {g : ℕ} (h : Waiting s g) (hg : g < 35) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 4 ∧ Sized u g ∧ u.mem = s.mem := by
  have pc : s.pc = 0x24bc := h.pc.trans (if_neg hg.ne)
  have st := symRun_sound mBoundRun mBound_at s pc (by trivial)
  have branch : (bounded s).pc = if 412-12*g < 12 then 0x24cc else 0x24c8 := by
    have e : BitVec.ult (word (412-12*g)) 12#64 = true ↔ 412-12*g < 12 := by
      rw [BitVec.ult_iff_toNat_lt,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 412-12*g < 2^64 by omega)]
    simp only [bounded,Result.toState,SymState.toState_pc,mBoundRun.res,E.eval,CmpOp.eval,h.left hg,e]
    rfl
  by_cases small : 412-12*g < 12
  · rw [if_pos small] at branch
    refine ⟨_,_,st,by decide,⟨⟨⟨h.sp,h.fp,h.layer,h.limit,h.ret,h.inv,h.total⟩,h.start,h.base,
      fun e => h.left e⟩,branch,h.size,?_⟩,rfl⟩
    rw [group_size,min_eq_right small.le]
    exact h.left hg
  · rw [if_neg small] at branch
    have nxt := symRun_sound mFullRun mFull_at _ branch (by trivial)
    refine ⟨_,_,st.trans nxt,by decide,⟨⟨⟨h.sp,h.fp,h.layer,h.limit,h.ret,h.inv,h.total⟩,h.start,h.base,
      fun e => h.left e⟩,rfl,h.size,?_⟩,rfl⟩
    rw [group_size,min_eq_left (not_lt.mp small)]
    rfl

end TopBatch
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

/-- 5 instructions, 5 ordinary cycles. -/
def mBumpCode : List (BitVec 32) := [
  0x00c98993#32, 0xff4b0b13#32, 0x0c0a0a13#32, 0xf8843b83#32, 0x1179fe63#32]

shrincs_block mBumpRun := symRun {noAlias := true} mBumpCode 0x24a8#64 5

theorem mBump_at : CodeAt signImage 0x24a8#64 mBumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def mPopCode : List (BitVec 32) := [
  0x08813083#32, 0x08013403#32, 0x07813483#32, 0x07013903#32, 0x06813983#32,
  0x06013a03#32, 0x05813a83#32, 0x05013b03#32, 0x04813b83#32, 0x04013c03#32,
  0x03813c83#32, 0x03013d03#32, 0x02813d83#32, 0x09010113#32, 0x00008067#32]

shrincs_block mPopRun := symRun {noAlias := true} mPopCode 0x25d4#64 15

theorem mPop_at : CodeAt signImage 0x25d4#64 mPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


def bumped (s : MachineState) := mBumpRun.res.toState s
theorem bump {s : MachineState} {g : ℕ} (hg : g < 35) (h : Group s g) (pc : s.pc = 0x24a8) :
    Steps signImage s 5 5 (bumped s) ∧ Waiting (bumped s) (g+1) ∧ (bumped s).mem = s.mem := by
  have ho : mBumpRun.res.obligs s := by
    simp only [Result.obligs,mBumpRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    decide
  have nxt : s.getReg .x19 + 12#64 = word (12*(g+1)) := by
    rw [h.start,word,word,show 12#64 = BitVec.ofNat 64 12 by rfl,bv_ofNat_add,Nat.mul_succ]
  have tot : s.getMem (leafStack + 18446744073709551496#64) = 412#64 := h.total
  refine ⟨symRun_sound mBumpRun mBump_at _ pc ho,⟨⟨⟨h.sp,h.fp,h.layer,h.limit,h.ret,h.inv,h.total⟩,nxt,
    ?_,?_⟩,?_,?_⟩,rfl⟩
  · change s.getReg .x20 + 192#64 = _
    rw [h.base,leafSlot,leafSlot,show 192#64 = BitVec.ofNat 64 192 by rfl,
      bv_ofNat_add,show 339552+16*(12*g)+192=339552+16*(12*(g+1)) by omega]
  · intro hi
    change s.getReg .x22 + 18446744073709551604#64 = _
    rw [h.left hg,word,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 412-12*g < 2^64),
      Nat.mod_eq_of_lt (by omega : 412-12*(g+1) < 2^64)]
    omega
  · simp only [bumped,Result.toState,SymState.toState_pc,mBumpRun.res,E.eval,BinOp.eval,
      CmpOp.eval,h.fp,tot,nxt,groupPC]
    interval_cases g <;> decide
  · simp only [bumped,Result.toState,SymState.toState_getReg,mBumpRun.res,RegFile.get,E.eval,h.fp]
    exact tot

theorem pop {s : MachineState} (h : Waiting s 35) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x17d8 ∧ u.getReg .x2 = leafStack ∧ u.mem = s.mem := by
  have ho : mPopRun.res.obligs s := by
    simp only [Result.obligs,mPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    repeat' apply And.intro
    all_goals decide
  have pc : s.pc = 0x25d4 := h.pc
  refine ⟨_,symRun_sound mPopRun mPop_at _ pc ho,?_,?_,rfl⟩
  · have ra : s.getMem (Signer.BuildFrame.fp + 136#64) = 0x17d8 := h.ret
    simp only [Result.toState,SymState.toState_pc,mPopRun.res,E.eval,BinOp.eval,h.sp,ra]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,mPopRun.res,RegFile.get,E.eval,BinOp.eval,h.sp]
    rfl

end TopBatch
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

/-- 1 instructions, 1 ordinary cycles. -/
def mGateCode : List (BitVec 32) := [
  0xf53b84e3#32]

shrincs_block mGateRun := symRun {noAlias := true} mGateCode 0x2560#64 1

theorem mGate_at : CodeAt signImage 0x2560#64 mGateCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def mRowsCode : List (BitVec 32) := [
  0x00193513#32, 0x00a90533#32, 0x00451513#32, 0x00aa0db3#32, 0x00098913#32,
  0x000a0b93#32, 0x02c0006f#32]

shrincs_block mRowsRun := symRun {noAlias := true} mRowsCode 0x2564#64 7

theorem mRows_at : CodeAt signImage 0x2564#64 mRowsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


def rowPC (g j : ℕ) : Word := if j = grpLeaves 3 g then 0x24a8 else 0x25a8

structure Row (s : MachineState) (g j : ℕ) : Prop extends Group s g where
  pc : s.pc = rowPC g j
  idx : s.getReg .x18 = word (12*g+j)
  dst : s.getReg .x23 = leafSlot (12*g+j)
  stop : s.getReg .x27 = leafSlot (12*g+grpLeaves 3 g)

theorem begin_rows {s : MachineState} {g : ℕ} (hg : g < 35) (h : Group s g)
    (pc : s.pc = 0x2560) (sz : s.getReg .x23 = 412) (ct : s.getReg .x18 = word (grpLeaves 3 g)) :
    ∃ u, Steps signImage s 8 8 u ∧ Row u g 0 ∧ u.mem = s.mem := by
  have ha := symRun_sound mGateRun mGate_at s pc (by trivial)
  have ht := (group_count g hg).2.2
  have br : (mGateRun.res.toState s).pc = 0x2564 := by
    simp only [Result.toState,SymState.toState_pc,mGateRun.res,E.eval,CmpOp.eval,sz,h.start]
    interval_cases g <;> decide
  have hb := symRun_sound mRowsRun mRows_at _ br (by trivial)
  refine ⟨_,ha.trans hb,⟨⟨⟨h.sp,h.fp,h.layer,h.limit,h.ret,h.inv,h.total⟩,h.start,h.base,h.left⟩,
    ?_,h.start,h.base,?_⟩,rfl⟩
  · rw [rowPC,if_neg ht.1.ne]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,mRowsRun.res,mGateRun.res,RegFile.get,
      E.eval,BinOp.eval,CmpOp.eval,h.base,ct]
    interval_cases g <;> decide

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)


def Outside (p : Word) : Prop :=
  p.toNat < 339552 ∨ (346144 ≤ p.toNat ∧ p.toNat < 362048) ∨
  (362656 ≤ p.toNat ∧ p.toNat < 364560) ∨ (1887312 ≤ p.toNat ∧ p.toNat < 16768256) ∨
  16769456 ≤ p.toNat

def Shape (x : Leaf) := x.chains.length = 22 ∧ ∀ c < 22,
  let ch := x.chains.getD c default
  ch.checkpoints.length = 7 ∧ ch.last = ch.checkpoints.getD 6 0

def StrongLeafSpec : Prop :=
  ∀ {s : MachineState} {p : Pos} {co : List ℕ}, LeafInput s p co →
    Within signImage s (buildLeafM p 3 co []) 296215
      (fun u x => LeafReturned s u p x ∧ Shape x)

structure LeafStored (s : MachineState) (i : ℕ) (x : Leaf) : Prop where
  node : (Signer.TopLeaves.leafWords s i).Holds x.node
  shape : Shape x
  points : ∀ c < 22, ∀ j < 7, NodeAt s (checkpointAddr i c j)
    ((x.chains.getD c default).checkpoints.getD j 0)

structure Data (o s : MachineState) (xs : List Leaf) : Prop where
  keep : ∀ p, Outside p → s.getMem p = o.getMem p
  rows : ∀ i < xs.length, LeafStored s i (xs.getD i default)

def Safe (s u : MachineState) (n : ℕ) : Prop := ∀ p : Word,
  (Outside p ∨ (339552 ≤ p.toNat ∧ p.toNat < 339552+16*n) ∨
    (364560 ≤ p.toNat ∧ p.toNat < 364560+3696*n)) → u.getMem p = s.getMem p

variable {o s t u : MachineState} {i n : ℕ} {xs : List Leaf}

theorem same_mem (h : u.mem = s.mem) (p : Word) : u.getMem p = s.getMem p := by
  simp only [MachineState.getMem,h]

theorem points_keep {x : Leaf} (hi : i < 412)
    (h : ∀ c < 22, ∀ j < 7, NodeAt s (checkpointAddr i c j)
      ((x.chains.getD c default).checkpoints.getD j 0))
    (hm : ∀ p : Word, 364560+3696*i ≤ p.toNat → p.toNat < 364560+3696*(i+1) →
      u.getMem p = s.getMem p) :
    ∀ c < 22, ∀ j < 7, NodeAt u (checkpointAddr i c j)
      ((x.chains.getD c default).checkpoints.getD j 0) := by
  intro c hc j hj
  have a := checkpoint_range hi hc hj
  have b := checkpoint_mid hi hc hj
  have d := checkpoint_high hi hc hj
  rw [NodeAt,hm _ (by omega) (by omega),hm _ (by omega) (by omega),hm _ (by omega) (by omega)]
  exact h c hc j hj

theorem Data.move (h : Data o s xs) (len : xs.length ≤ 412) (a : Safe s u xs.length) :
    Data o u xs := by
  refine ⟨fun p hp => (a p (.inl hp)).trans (h.keep p hp),?_⟩
  intro k hk
  have hi := hk.trans_le len
  have l := leaf_nat hi.le
  have r := leaf_mid hi.le
  have b := h.rows k hk
  refine ⟨?_,b.shape,points_keep hi b.points (fun p x y => a p (.inr (.inr (by omega))))⟩
  rw [Signer.TopLeaves.leafWords,a _ (.inr (.inl (by omega))),a _ (.inr (.inl (by omega)))]
  exact b.node

theorem Data.same (h : Data o s xs) (a : u.mem = s.mem) : Data o u xs := by
  refine ⟨fun p hp => (same_mem a p).trans (h.keep p hp),?_⟩
  intro k hk
  have l := h.rows k hk
  refine ⟨?_,l.shape,?_⟩
  · simpa only [Signer.TopLeaves.leafWords,same_mem a] using l.node
  · simpa only [NodeAt,same_mem a] using l.points

theorem Data.append {x : Leaf} (h : Data o s xs) (len : xs.length = i) (b : LeafStored s i x) :
    Data o s (xs++[x]) := by
  refine ⟨h.keep,?_⟩
  intro k hk
  simp only [List.length_append,List.length_singleton] at hk
  rw [List.getD_eq_getElem?_getD]
  by_cases lt : k < xs.length
  · rw [List.getElem?_append_left lt,← List.getD_eq_getElem?_getD]
    exact h.rows k lt
  · rw [List.getElem?_append_right (by omega),show k = i by omega,len,Nat.sub_self]
    exact b

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)


def Frame (s u : MachineState) := ∀ p : Word, 16769312 ≤ p.toNat → u.getMem p = s.getMem p
def Saved (s u : MachineState) := ∀ r ∈ ([Reg.x2,.x8,.x9,.x19,.x20,.x22,.x26] : List Reg),
    u.getReg r = s.getReg r
def CoeffMem (s : MachineState) (co : List ℕ) : Prop :=
  s.getMem 362048 = BitVec.ofNat 64 co.length ∧ CoeffAt s co

variable {o s t u v : MachineState} {i g j n : ℕ} {co : List ℕ} {xs : List Leaf}
  {p : Pos} {x : Leaf}

theorem Group.transfer (h : Group s g) (r : Saved s u) (a : Frame s u) : Group u g := by
  exact ⟨⟨(r _ (by decide)).trans h.sp,(r _ (by decide)).trans h.fp,(r _ (by decide)).trans h.layer,
    (r _ (by decide)).trans h.limit,(a _ (by decide)).trans h.ret,(a _ (by decide)).trans h.inv,
    (a _ (by decide)).trans h.total⟩,(r _ (by decide)).trans h.start,(r _ (by decide)).trans h.base,
    fun h' => (r _ (by decide)).trans (h.left h')⟩

theorem CoeffMem.move (h : CoeffMem s co)
    (a : ∀ q : Word, 362048 ≤ q.toNat → q.toNat < 362656 → u.getMem q = s.getMem q) :
    CoeffMem u co := by
  refine ⟨(a _ (by decide) (by decide)).trans h.1,h.2.length,h.2.bounded,?_⟩
  intro k hk
  have hi := hk.trans_le h.2.length.2
  have l := coeff_addr hi
  have m := coeff_mid hi
  have r := coeff_high hi
  have b := h.2.data k hk
  refine ⟨(a _ (by omega) (by omega)).trans b.low,(a _ (by omega) (by omega)).trans b.mid,?_⟩
  rw [a _ (by omega) (by omega)]
  exact b.high

theorem coeff_keep (h : CoeffFrame s u) (a : Data o s xs) (hl : xs.length ≤ 412) :
    Data o u xs := by
  refine a.move hl ?_
  intro q hq
  unfold Outside at hq
  exact h q (by omega) (by omega)

theorem leaf_keep {limit : ℕ} (h : LeafReturned s t p x)
    (pub : Signer.LeafCall.Published t u i limit x.node) (hi : i < 412)
    (idx : HT.leaf p 3 = i) :
    Frame s u ∧ Safe s u i ∧
      (∀ q : Word, 362048 ≤ q.toNat → q.toNat < 362656 → u.getMem q = s.getMem q) ∧
      (Shape x → LeafStored u i x) := by
  have l := leaf_nat hi.le
  have r := leaf_mid hi.le
  have a := h.frame
  rw [idx] at a
  have b (q : Word) (hq : q.toNat < 339552+16*i ∨ 339568+16*i ≤ q.toNat) :
      u.getMem q = t.getMem q :=
    pub.memory q (by intro e;rw [e] at hq;omega) (by intro e;rw [e] at hq;omega)
  refine ⟨fun q hq => (b q (by omega)).trans (a q (by omega) (by omega)),?_,
    fun q ll rr => (b q (by omega)).trans (a q (by omega) (by omega)),?_⟩
  · intro q hq
    unfold Outside at hq
    exact (b q (by omega)).trans (a q (by omega) (by omega))
  · intro shape
    have cp := h.checkpoints
    rw [idx] at cp
    exact ⟨pub.value,shape,points_keep hi cp (fun q lq _ => b q (by omega))⟩

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)


structure Sources (o : MachineState) (seed : Seed) : Prop where
  tables : TablesOK o
  tree : o.getMem 364552 = 0
  low : o.getMem 339536 = seed.extractLsb' 0 64
  high : o.getMem 339544 = seed.extractLsb' 64 64

structure RowState (o s : MachineState) (g j : ℕ) (co : List ℕ) (xs : List Leaf) : Prop where
  row : Row s g j
  data : Data o s xs
  len : xs.length = 12*g+j
  coeff : CoeffMem s co

variable {o s t u v : MachineState} {i g j : ℕ} {co : List ℕ} {xs : List Leaf}
  {seed : Seed} {x : Leaf}

theorem Data.tables (h : Data o s xs) (src : Sources o seed) : TablesOK s := by
  intro p hp
  exact (h.keep p (by unfold Outside;omega)).trans (src.tables p hp)

theorem Data.meta (h : Data o s xs) (src : Sources o seed) (hi : i < 412) :
    Meta .signer s (atLeaf origin 3 i) 3 := by
  refine ⟨?_,?_,?_⟩
  · rw [h.tables src _ (by decide)]
    decide +kernel
  · rw [h.tables src _ (by decide)]
    decide +kernel
  · change (s.getMem 364552).toNat = _
    rw [h.keep _ (by unfold Outside;decide),src.tree,(atLeaf_spec origin 3 i (by decide) hi).2]
    rfl

def stableRegs (s t : MachineState) :=
  ∀ r ∈ ([Reg.x2,.x8,.x9,.x18,.x19,.x20,.x22,.x23,.x26,.x27] : List Reg),
    t.getReg r = s.getReg r

theorem stableRegs.saved (h : stableRegs s t) : Saved s t := by
  intro r hr
  apply h r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at *
  tauto

theorem invoke_leaf (src : Sources o seed) (hg : g < 35) (hj : j < grpLeaves 3 g)
    (h : RowState o s g j co xs) :
    ∃ t, Steps signImage s 6 6 t ∧ LeafInput t (atLeaf origin 3 (12*g+j)) co ∧
      stableRegs s t ∧ t.mem = s.mem := by
  have pc : s.pc = 0x25a8 := h.row.pc.trans (if_neg hj.ne)
  obtain ⟨a,ha,ca,ma,ra⟩ := Signer.LeafGroup.next_leaf pc h.row.layer h.row.limit
  obtain ⟨b,hb,cb⟩ := Signer.LeafCall.invoke (i:=12*g+j)
    ⟨ca,(ra _).trans h.row.layer,(ra _).trans h.row.idx,(ra _).trans h.row.sp⟩
  have eq := cb.mem.trans ma
  have hi : 12*g+j < 412 := by have := (group_count g hg).2.2.2;omega
  refine ⟨_,ha.trans hb,⟨cb.pc,cb.ra,cb.stack,cb.layer,?_,(h.data.same eq).meta src hi,
      (same_mem eq _).trans h.coeff.1,h.coeff.2.keep eq⟩,?_,eq⟩
  · rw [(atLeaf_spec origin 3 (12*g+j) (by decide) hi).1]
    exact cb.leaf
  · intro r hr
    refine (cb.regs r ?_).trans (ra r)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)


variable {o s t u v : MachineState} {i g j : ℕ} {co : List ℕ} {xs : List Leaf}
  {seed : Seed} {x : Leaf}

theorem after_leaf (hg : g < 35) (hj : j < grpLeaves 3 g)
    (h : RowState o s g j co xs) (a : stableRegs s t) (b : t.mem = s.mem)
    (r : LeafReturned t u (atLeaf origin 3 (12*g+j)) x) (sh : Shape x) :
    ∃ v, Steps signImage u 5 5 v ∧ RowState o v g (j+1) co (xs++[x]) := by
  have lim := (group_count g hg).2.2.2
  have hi : 12*g+j < 412 := by omega
  have idx := (atLeaf_spec origin 3 (12*g+j) (by decide) hi).1
  have st : Signer.LeafCall.Saving u (12*g+j) (12*g+grpLeaves 3 g) x.node :=
    ⟨r.pc,(r.regs _ (by decide)).trans ((a _ (by decide)).trans h.row.idx),
      (r.regs _ (by decide)).trans ((a _ (by decide)).trans h.row.dst),
      (r.regs _ (by decide)).trans ((a _ (by decide)).trans h.row.stop),r.node⟩
  obtain ⟨v,sv,pub⟩ := Signer.LeafCall.publish st (by omega) lim
  obtain ⟨f,y,m,z⟩ := leaf_keep r pub hi idx
  have kept : Saved s v := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (pub.regs _ (by decide)).trans ((r.regs _ (by decide)).trans (a _ (by decide)))
  have gp := h.row.toGroup.transfer kept (fun q hq => (f q hq).trans (same_mem b q))
  have d := (h.data.same b).move (by rw [h.len];omega) (by rw [h.len];exact y)
  refine ⟨v,sv,⟨⟨gp,?_,pub.index,pub.dst,?_⟩,d.append h.len (z sh),?_,
    h.coeff.move (fun q ll rr => (m q ll rr).trans (same_mem b q))⟩⟩
  · simp only [pub.pc,rowPC,show 12*g+j+1=12*g+grpLeaves 3 g ↔ j+1=grpLeaves 3 g by omega]
  · exact (pub.regs _ (by decide)).trans ((r.regs _ (by decide)).trans ((a _ (by decide)).trans h.row.stop))
  · rw [List.length_append,h.len]
    rfl

theorem one_leaf (spec : StrongLeafSpec) (src : Sources o seed) (hg : g < 35) (hj : j < grpLeaves 3 g)
    (h : RowState o s g j co xs) :
    Within signImage s (leafProgram co g j) (6+296215+5)
      (fun u x => RowState o u g (j+1) co (xs++[x])) := by
  obtain ⟨t,st,input,a,b⟩ := invoke_leaf src hg hj h
  refine (Within.prefix_steps st (spec input) le_rfl le_rfl).suffix_steps ?_
  rintro u x ⟨r,sh⟩
  obtain ⟨v,sv,hv⟩ := after_leaf hg hj h a b r sh
  exact ⟨v,_,_,sv,le_rfl,le_rfl,hv⟩

theorem all_rows (spec : StrongLeafSpec) (src : Sources o seed) (hg : g < 35)
    (h : RowState o s g 0 co xs) :
    Within signImage s (seqM (leafProgram co g) (grpLeaves 3 g) 0) (12*(6+296215+5))
      (fun u ys => RowState o u g (grpLeaves 3 g) co (xs++ys)) := by
  let I := fun (j : ℕ) (ys : List Leaf) (v : MachineState) => RowState o v g j co (xs++ys)
  have hs := Within.series (n:=grpLeaves 3 g) (d:=6+296215+5) (f:=leafProgram co g)
    (img:=signImage) (s:=s) I (by
      intro j ys v hj _ hv
      simpa only [I,List.append_assoc] using one_leaf spec src hg hj
        (show RowState o v g j co (xs++ys) from hv))
    (by simpa only [I,List.append_nil] using h)
  exact hs.weaken (Nat.mul_le_mul_right _ (by rw [group_size];omega)) (fun _ _ hu => hu.2)

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)


structure GroupState (o : MachineState) (g : ℕ) (gs : List (List Leaf)) (s : MachineState) : Prop where
  waitAt : Waiting s g
  data : Data o s gs.flatten
  len : gs.flatten.length = groupCount g

variable {o s : MachineState} {g : ℕ} {seed : Seed} {gs : List (List Leaf)}

theorem get_coeff (hc : Signer.TopCallees.CoeffSpec) (src : Sources o seed)
    (hg : g < 35) (h : GroupState o g gs s) :
    Within signImage s (coeffsM seed origin 3 g) (14+124000+8)
      (fun u co => RowState o u g 0 co gs.flatten) := by
  obtain ⟨w,k,sw,hk,hw,mw⟩ := size_group h.waitAt hg
  obtain ⟨v,sv,hv⟩ := Signer.LeafGroup.call_coeff hw.caller hg
  have d := h.data.same (hv.mem.trans mw)
  have hv' : CoeffInput v seed origin g :=
    ⟨hv.pc,hv.ret,hv.stack,hv.depth,hv.group,hg,count412 (d.tables src),
      by rw [d.keep _ (by unfold Outside;decide),src.tree];rfl,
      (d.keep _ (by unfold Outside;decide)).trans src.low,(d.keep _ (by unfold Outside;decide)).trans src.high⟩
  refine (Within.prefix_steps (sw.trans sv) (hc hv') (by omega : k+7 ≤ 14) (by omega)).suffix_steps ?_
  intro t co ht
  have sr : stableRegs w t := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (ht.regs _ (by decide)).trans (hv.regs _ (by decide))
  have f : Frame w t := fun q hq => (ht.frame q (by omega) (by omega)).trans (same_mem hv.mem q)
  obtain ⟨u,su,hu,mu⟩ := begin_rows hg (hw.toGroup.transfer sr.saved f) ht.pc
    ((sr _ (by decide)).trans hw.size) ((sr _ (by decide)).trans hw.count)
  have len := h.len.trans (group_count g hg).1
  have dt := coeff_keep ht.frame d (by rw [len];omega)
  exact ⟨_,_,_,su,le_rfl,le_rfl,hu,dt.same mu,len,(same_mem mu _).trans ht.count,ht.value.keep mu⟩

def groupCost := 14+124000+8+(12*(6+296215+5)+5)

theorem one_group (hc : Signer.TopCallees.CoeffSpec) (hb : StrongLeafSpec)
    (src : Sources o seed) (hg : g < 35) (h : GroupState o g gs s) :
    Within signImage s (groupProgram seed g) groupCost
      (fun u xs => GroupState o (g+1) (gs++[xs]) u) := by
  unfold groupProgram groupCost
  refine (get_coeff hc src hg h).bind ?_
  intro v co hv
  refine (all_rows hb src hg hv).suffix_steps ?_
  intro u xs hu
  have pc : u.pc = 0x24a8 := hu.row.pc.trans (if_pos rfl)
  obtain ⟨st,waitAt,mem⟩ := bump hg hu.row.toGroup pc
  refine ⟨_,_,_,st,le_rfl,le_rfl,waitAt,?_,?_⟩
  · simpa only [List.flatten_append,List.flatten_singleton] using hu.data.same mem
  · simpa only [List.flatten_append,List.flatten_singleton,(group_count g hg).2.1] using hu.len

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)


def allCost := 58+35*groupCost+15

structure Complete (o u : MachineState) (xs : List Leaf) : Prop where
  pc : u.pc = 0x17d8
  sp : u.getReg .x2 = leafStack
  data : Data o u xs
  size : xs.length = 412

theorem makeLeaves (hc : Signer.TopCallees.CoeffSpec) (hb : StrongLeafSpec)
    {o : MachineState} {seed : Seed} (src : Sources o seed) (h : Start o) :
    Within signImage o (leavesM seed origin 3 []) allCost (Complete o) := by
  obtain ⟨u,st,waitAt,a⟩ := begin_groups h
  have init : GroupState o 0 [] u := by
    refine ⟨waitAt,⟨?_,by simp⟩,rfl⟩
    intro p hp
    unfold Outside at hp
    exact a p (by omega)
  have run := Within.series (img:=signImage) (f:=groupProgram seed) (n:=35) (d:=groupCost)
    (GroupState o) (by intro g gs v hg _ hv;exact one_group hc hb src hg hv) init
  have hp := (Within.prefix_steps st run (by decide : 52 ≤ 58) le_rfl).suffix_steps (e:=15)
    (Q:=fun v gs => Complete o v gs.flatten) (by
      intro t gs ht
      obtain ⟨z,hz,pc,sp,mem⟩ := pop ht.2.waitAt
      exact ⟨_,_,_,hz,le_rfl,le_rfl,pc,sp,ht.2.data.same mem,ht.2.len⟩)
  rw [KeyRoot.group_program]
  exact hp.map List.flatten (Q:=Complete o) (fun _ _ hv => hv)

end TopBatch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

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

/-! ## The effect of one fresh insertion on a live tree -/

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
  {x y : ℕ} {node : Node} {vs : List Node}

def protectedArea (ix base n : ℕ) : Area :=
  ⟨fun j => j ≠ ix,fun i => i < base ∨ base+n ≤ i,fun _ => True,fun _ => True,True⟩

theorem installSame (out : SignerInsert.Inserted s sp ix base n x y t f node)
    (space : SignerInsert.Space sp) (ok : Permit s ix base n) (vt : Valid n t) :
    Same s f (protectedArea ix base (n+1)) := by
  have full := out.fresh space
  have layout := full.seen.layout
  have hi := layout.2.2.1
  have cap := layout.2.2.2.2
  have hg : base+n < 160000 := by omega
  have sparse := out.sparse space
  refine ⟨installArchive out space ok,fun _ ihi e => untouchedMarks full vt ihi e,
    fun all => False.elim (by
      have e : base < base ∨ base+(n+1) ≤ base := all base
      omega),fun _ lo => sparse.globals hi _ (by omega),
    fun _ q pin => sparse q (pin.away hi hg),?_,?_,?_,fun j hj _ => sparse.entry hi (out.first space) hj,
    fun j hj _ => sparse.lastId hi hg hj,fun j hj _ => sparse.next hi hj,
    fun _ d tag hd ht => sparse.compressed hi hg hd ht⟩
  · intro j k hj hk ok
    exact sparse.row hi hj hk (ok.imp_right fun h => h.2.1)
  · intro i v bound e
    exact sparse.value hi bound (by change i < base ∨ base+(n+1) ≤ i at e;omega)
  · intro j b k r ne cells old
    by_cases len : k = 0
    · subst k
      -- The root address of an empty dictionary is independent of its base.
      have temp : Rep s (.seen j 2) 0 r := by
        have h₀ := old.layout
        refine ⟨?_,old.valid,old.head,?_⟩
        · simp only [Memory.Layout] at h₀ ⊢;omega
        · exact Maps.stored (m:=Memory.read s (.seen j b))
            (fun i hi => by unfold Memory.Index at hi;omega) old.stored old.valid
      have low := layout.2.2.2.1
      have after := out.other (d:=.seen j 2) (k:=0) space ⟨ne,.inl (by omega)⟩ temp
      exact ⟨old.layout,old.valid,after.head,Maps.stored (m:=Memory.read f (.seen j 2))
        (fun i hi => by unfold Memory.Index at hi;omega) after.stored old.valid⟩
    apply out.other space _ old
    refine ⟨ne,?_⟩
    have absent (p : ℕ) (hp : b ≤ p) (endp : p < b+k) :
        p < base ∨ base+(n+1) ≤ p := cells p hp endp
    by_cases up : b ≤ base
    · by_cases le : b+k ≤ base
      · exact .inl le
      · have := absent base up (by omega);omega
    · have := absent b le_rfl (by omega);omega

structure Installed (s f : MachineState) (ix base n : ℕ) (node : Node) : Prop where
  same : Same s f (protectedArea ix base (n+1))
  row : ∀ j, j < 14 → j ≠ 7 → f.getMem (field ix j) = s.getMem (field ix j)
  old : ∀ i x, i < 160000 → i ≠ base+n →
    SignerInsert.Value s i x → SignerInsert.Value f i x
  new : SignerInsert.Value f (base+n) node
  count : f.getMem (field ix 7) = addr (n+1)

theorem Installed.ofResult (out : SignerMore.Outcome s v sp ix base n x y t f node)
    (ok : Permit v ix base n) (vt : Valid n t) :
    Installed v f ix base n node := by
  obtain ⟨u,put,m⟩ := out.trace
  have space := out.call.frame.space.inner
  have valid := put.fresh space
  have hi := valid.seen.layout.2.2.1
  have eq : Same u f (protectedArea ix base (n+1)) := .ofMem m
  refine ⟨(installSame put space ok vt).trans eq,?_,?_,?_,?_⟩
  · intro j hj ne
    unfold MachineState.getMem
    rw [m]
    exact (put.sparse space).row hi hi hj (.inr ne)
  · intro i x cap ne value
    simp only [SignerInsert.Value,SignerInsert.nodeAt,MachineState.getMem,m]
    exact (put.sparse space).value hi cap ne value
  · simp only [SignerInsert.Value,SignerInsert.nodeAt,MachineState.getMem,m]
    exact valid.value
  · unfold MachineState.getMem;rw [m];exact valid.count

theorem Installed.before (out : Installed v f ix base n node) (hi : ix < 1024)
    (m : ∀ q : Word, q.toNat < 12859520 → v.getMem q = s.getMem q) :
    Installed s f ix base n node :=
  ⟨(Same.low m).trans out.same,fun j hj ne =>
    (out.row j hj ne).trans (m _ (by have := tree_valid hi hj;rw [field,this.1.nat];omega)),
    fun i x cap ne h =>
    out.old _ _ cap ne (h.move cap (fun p align _ up => m _ (by rw [align.nat];omega))),out.new,out.count⟩
theorem Installed.children (out : SignerMore.Outcome s v sp ix base n x y t f node) :
    f.getMem (addr (childrenAt (base+n))) = Unwind.children x y := by
  obtain ⟨u,put,m⟩ := out.trace
  unfold MachineState.getMem
  rw [m]
  exact (put.fresh out.call.frame.space.inner).children

theorem Installed.current {v : VT} (ins : Installed s f a.t (Search.Init.base tree a) n v.val)
    (site : Site l tree a) (ne : a.t ≠ 1) (old : Static s pos l tree a)
    (yes : n < tree.cap) (kind : Kind tree v) :
    Current f a.t (Search.Init.base tree a+n) v := by
  have room := (site.room ne).last
  exact ⟨ins.new,l,tree,a,site,rfl,ne,
    (ins.same.globals _ (by decide)).trans old.coord.globals.1,
    (ins.row 5 (by decide) (by decide)).trans old.base,
    by omega,by omega,by rw [ins.count,addr,BitVec.toNat_ofNat];omega,kind⟩


theorem Installed.stored (out : Installed s f ix base vs.length node)
    (cap : base+vs.length < 160000) (pre : Stored s base vs) :
    Stored f base (vs++[node]) := by
  intro j hj
  by_cases e : j < vs.length
  · rw [List.getElem_append_left e]
    exact out.old _ _ (by omega) (by omega) (pre j e)
  · have len : (vs++[node]).length = vs.length+1 := by simp
    have eq : j = vs.length := by omega
    subst j
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self,List.getElem_cons_zero]
    exact out.new

theorem Installed.writes (site : Site l tree a) (ne : a.t ≠ 1) (le : n < tree.cap)
    (out : Installed s f a.t (Search.Init.base tree a) n node) :
    Writes s f tree a := by
  apply out.same.restrict
  refine ⟨fun j e eq => e (eq.symm ▸ Below.self _),?_,fun _ _ => trivial,fun _ _ => trivial,
    fun _ => trivial⟩
  intro j free
  change j < _ ∨ _ ≤ j
  by_cases low : j < Search.Init.base tree a
  · exact .inl low
  right
  by_contra up
  exact free (site.own ne (by omega) (by omega)).2

theorem Data.row (d : Data s pos l tree a st) (site : Site l tree a) (ne : a.t ≠ 1)
    (le : (seen st).length < tree.cap) :
    ∃ t, SignerMore.Row s a.t (Search.Init.base tree a) (seen st).length t ∧
      First t (seen st) := by
  have count := (d.history ne).count
  obtain ⟨t,cat,r⟩ := (d.book ne).tree
  exact ⟨t,⟨(AVL.Image.layout (site.room ne) (by omega)).1,r,d.base,count⟩,cat⟩

theorem Data.after {st' : St} (d : Data s pos l tree a st) (site : Site l tree a)
    (ne : a.t ≠ 1) (le : (seen st).length < tree.cap)
    (out : Installed s f a.t (Search.Init.base tree a) (seen st).length node)
    (hist : History f a.t (Search.Init.base tree a) (seen st'))
    (examined : Examined f a.t (Search.Init.base tree a) st')
    (log : Book f a.t (Search.Init.base tree a) (seen st ++ [node]))
    (eq : seen st' = seen st ++ [node]) :
    Data f pos l tree a st' := by
  have room := site.room ne
  have cap := room.last
  have high := room.limit
  have same := out.same
  refine ⟨d.toStatic.move site.high same,fun _ => ⟨?_,?_⟩,fun _ => hist,?_,fun _ => examined,fun _ => by rw [eq];exact log⟩
  · rw [hist.count,addr,BitVec.toNat_ofNat,eq,List.length_append,List.length_cons,List.length_nil]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [out.row 0 (by decide) (by decide),(d.header ne).cap]
  · intro _
    rw [eq]
    exact out.stored (by omega) (d.stored ne)

theorem safeLeft {k : ℕ} (site : Site l (.join b n lt rt) a) (p : a.t ≠ 1) :
    Inside (zone lt (left a b)) (protectedArea a.t
      (Search.Init.base (.join b n lt rt) a) k) := by
  have := site.positive
  refine ⟨?_,?_,fun _ _ => trivial,fun _ _ => trivial,fun _ => trivial⟩
  · intro j yes
    have le : 2*a.t ≤ j := Below.le yes
    exact show j ≠ a.t by omega
  · simp only [zone,left,protectedArea,Search.Init.base,if_neg p,Search.Init.before,
      values,show (Tr.join b n lt rt).cap = n from rfl]
    intros;omega

theorem safeRight {k : ℕ} (site : Site l (.join b n lt rt) a) (p : a.t ≠ 1) :
    Inside (zone rt (right a b lt)) (protectedArea a.t
      (Search.Init.base (.join b n lt rt) a) k) := by
  have := site.positive
  refine ⟨?_,?_,fun _ _ => trivial,fun _ _ => trivial,fun _ => trivial⟩
  · intro j yes
    have le : 2*a.t+1 ≤ j := Below.le yes
    exact show j ≠ a.t by omega
  · simp only [zone,right,protectedArea,Search.Init.base,if_neg p,Search.Init.before,
      values,show (Tr.join b n lt rt).cap = n from rfl]
    intros;omega

theorem Local.install {k : ℕ} (localState : Local s l b n lt rt a h)
    (site : Site l (.join b n lt rt) a) (_p : a.t ≠ 1)
    (lens : h.xs.length ≤ lt.cap ∧ h.ys.length ≤ rt.cap)
    (out : Installed s f a.t (Search.Init.base (.join b n lt rt) a) k node) :
    Local f l b n lt rt a h := by
  have up := site.span.2
  refine ⟨(out.row 6 (by decide) (by decide)).trans localState.count,
    localState.tables.move site lens out.same (fun _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial),
    localState.recorded.move out.same.archive,
    localState.cursor.move site (out.row 8 (by decide) (by decide))
      (out.row 9 (by decide) (by decide)) (fun i _ hi => out.same.link _ (by omega) trivial) out.same.archive⟩

theorem Physical.install {entry : Search.Replay.Entry}
    (state : Physical s pos l (.join b n lt rt) a (waiting es h))
    (site : Site l (.join b n lt rt) a) (p : a.t ≠ 1)
    (yes : es.length < n)
    (out : Installed s f a.t (Search.Init.base (.join b n lt rt) a) es.length entry.2)
    (hist : History f a.t (Search.Init.base (.join b n lt rt) a)
      (seen (waiting (es ++ [entry]) h)))
    (examined : Examined f a.t (Search.Init.base (.join b n lt rt) a) (waiting (es ++ [entry]) h))
    (log : Book f a.t (Search.Init.base (.join b n lt rt) a) (es.map Prod.snd ++ [entry.2]))
    (well : Search.Replay.Well (.join b n lt rt) true (waiting (es ++ [entry]) h)) :
    Physical f pos l (.join b n lt rt) a (waiting (es ++ [entry]) h) := by
  have len : (seen (waiting es h)).length = es.length := by simp [seen,waiting]
  have row := state.data.after (node:=entry.2) site p (by rw [len];exact yes)
    (by rw [len];exact out) hist examined log (by simp [waiting,seen])
  rw [waiting,Search.Replay.Well] at well
  have live : Search.Replay.Cursor b lt rt (es++[entry]) true h :=
    ⟨well.2.1,well.2.2.1,well.2.2.2.1,well.2.2.2.2.1,well.2.2.2.2.2⟩
  rw [waiting,Physical] at state ⊢
  obtain ⟨_,here,lhs,rhs⟩ := state
  exact ⟨row,here.install site p (semanticLengths live) out,
    lhs.copy site.first live.left (out.same.restrict (safeLeft site p)),
    rhs.copy site.second live.right (out.same.restrict (safeRight site p))⟩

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

/-! ## When a lazy search remains duplicate free -/

namespace Model
open ShrincsGolfCandidate.S2769 (Tr St VT Ctx Half nextM fillM merkleNodeOf)
open KeyRoot.Search.Queue (request reject accept fill_request)
open KeyRoot.Search.Replay (seen)

variable {s v u f : MachineState} {sp ix base b n l tr k i : ℕ}
  {es : List Search.Replay.Entry} {t : Tree} {h : Half}
  {nl nr : St → OracleComp HashSpec (Option VT × St)}


open Search.Init (Args left right Below values nextBucket)
open Search.Queue.World (SubtreeAt)
variable {tree lt rt : Tr} {a : Args} {pos : Pos} {st : St}
  {x y : ℕ} {node : Node} {vs xs : List Node}

def Twin (s f : MachineState) (h : Half) :=
  dirty f = 0 ↔ dirty s = 0 ∧ h.l.clean = true ∧ h.r.clean = true

theorem cleanSeen (well : Search.Replay.Well tree true st) (ok : (seen st).Nodup) :
    st.clean = true := by
  induction tree generalizing st with
  | tip n =>
    cases st with
    | join => cases well
    | tip vs => simpa [St.clean,seen] using ok
  | join b n lt rt il ir =>
    cases st with
    | tip => cases well
    | join es u v js ks q =>
      rw [Search.Replay.Well] at well
      obtain ⟨_,ord,left,right,lw,rw'⟩ := well
      have l := il lw (by rw [← left.all rfl];exact ord.left)
      have r := ir rw' (by rw [← right.all rfl];exact ord.right)
      rw [seen] at ok
      simp [St.clean,ok,l,r]

theorem cursorFresh (cur : Search.Replay.Cursor b lt rt es true h) :
    (seen h.l).Nodup ∧ (seen h.r).Nodup := by
  rw [← cur.x.all rfl,← cur.y.all rfl]
  exact ⟨cur.order.left,cur.order.right⟩

theorem cursorClean (cur : Search.Replay.Cursor b lt rt es true h) :
    h.l.clean = true ∧ h.r.clean = true :=
  ⟨cleanSeen cur.left (cursorFresh cur).1,cleanSeen cur.right (cursorFresh cur).2⟩

theorem Twin.live (cur : Search.Replay.Cursor b lt rt es true h)
    (same : dirty f = 0 ↔ dirty s = 0) : Twin s f h :=
  same.trans ⟨fun r => ⟨r,cursorClean cur⟩,And.left⟩

theorem Twin.copy (old : Twin s u h) (same : dirty f = dirty u) : Twin s f h := by
  rw [Twin,same];exact old

theorem Twin.saved {x : VT} (old : Twin s u (reject h st))
    (new : Search.Replay.Cursor b lt rt es true (accept b h x st)) :
    dirty u = 0 ↔ dirty s = 0 := by
  have ok := cursorClean new
  rw [Twin,reject] at old
  rw [accept] at ok
  split at old <;> rename_i c
  · rw [if_pos c] at ok
    exact old.trans ⟨And.left,fun r => ⟨r,ok⟩⟩
  · rw [if_neg c] at ok
    exact old.trans ⟨And.left,fun r => ⟨r,ok⟩⟩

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

/-! ## The concrete recursion invariant -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

/-- The stack bound is stated at the start of each 112-byte fill frame.
The next fill starts 144 bytes below it, after the child's more prologue. -/
structure Headroom (sp k : ℕ) : Prop where
  low : 12859520 + 528 + 144*k ≤ sp
  high : sp+144 ≤ 16773336

structure Buffer (s : MachineState) (l : ℕ) (xs : List Node) : Prop where
  length : xs.length = N l
  leaves : SignerInsert.Leaves s xs
  depth : s.getMem (addr (SignerInsert.depthSlot l)) = addr (deep l)

def Ranges (l : ℕ) :=
  ∀ (n : ℕ) (a : Args), SubtreeAt (treeShape l) (Alloc.start l) (.tip n) a → TipRange l a

structure Extension (s : MachineState) (pos : Pos) (l : ℕ) (tree : Tr)
    (a : Args) (st : St) (f : MachineState) (r : ResultState) : Prop where
  writes : Writes s f tree a
  progress : Search.Replay.Progress tree st r
  twin : (seen st).Nodup → (dirty f = 0 ↔ dirty s = 0 ∧ r.2.clean = true)
  returned : ∀ x, r.1 = some x → Record f a.t (Search.Init.base tree a + (seen st).length) x
  state : History f a.t (Search.Init.base tree a) (seen r.2) → Physical f pos l tree a r.2

def Realized (pos : Pos) (l : ℕ) (xs : List Node) (tree : Tr) (a : Args) :=
  ∀ s sp st, Headroom (sp+80) a.k → Buffer s l xs → Physical s pos l tree a st →
    Search.Replay.Well tree true st →
    Prepared pos l xs tree s sp a.t (Search.Init.base tree a) a.k a.i st
      (Extension s pos l tree a st)

def Tracked (s : MachineState) (a : Args) (tree : Tr) (es : List Search.Replay.Entry)
    (t : Tree) := a.t ≠ 1 → Rep s (.seen a.t (Search.Init.base tree a)) es.length t

structure LiveAt (s : MachineState) (pos : Pos) (l : ℕ) (xs : List Node)
    (b n : ℕ) (lt rt : Tr) (a : Args) (es : List Search.Replay.Entry) (t : Tree)
    (h : Half) (u : MachineState) : Prop where
  writes : Writes s u (.join b n lt rt) a
  twin : dirty u = 0 ↔ dirty s = 0
  buffer : Buffer u l xs
  tracked : Tracked u a (.join b n lt rt) es t
  state : Physical u pos l (.join b n lt rt) a (waiting es h)
  cursor : Search.Replay.Cursor b lt rt es true h

def Offers (f : MachineState) (ix : ℕ) (x y : VT) :=
  ∃ a d : ℕ, 0 < a ∧ a < 160000 ∧ d < 160000 ∧
    (f.getReg .x10).toNat % 2^32 = a ∧ (f.getReg .x10).toNat / 2^32 = d ∧
    Record f (2*ix) a x ∧ Record f (2*ix+1) d y

def advertised (f : MachineState) (ix : ℕ) (z : Bool × Half) :=
  match z.1,z.2.q with
  | true,(x,y)::_ => Offers f ix x y
  | _,_ => (f.getReg .x10).toNat % 2^32 = 0

def poppedHalf (z : Bool × Half) := if z.1 then {z.2 with q := z.2.q.tail} else z.2

/-- A successful root call returns a pair directly. The ordinary tables
retain their queue, including at the root. A failed root retains the state needed for batch. -/
structure FilledAt (s : MachineState) (pos : Pos) (l b n : ℕ) (lt rt : Tr)
    (a : Args) (es : List Search.Replay.Entry) (t : Tree)
    (f : MachineState) (z : Bool × Half) : Prop where
  writes : Writes s f (.join b n lt rt) a
  twin : Twin s f z.2
  tracked : Tracked f a (.join b n lt rt) es t
  state : a.t ≠ 1 ∨ z.1 = false ∨ l ≠ 3 →
    Physical f pos l (.join b n lt rt) a (waiting es (poppedHalf z))
  cursor : Search.Replay.Cursor b lt rt es z.1 z.2
  result : advertised f a.t z
  status : z.1 = true ↔ z.2.q ≠ []

theorem Buffer.move (buf : Buffer s l xs) (hl : l < 4) (m : Same s u z)
    (high : u.getMem (addr (SignerInsert.depthSlot l)) = s.getMem (addr (SignerInsert.depthSlot l))) :
    Buffer u l xs := by
  refine ⟨buf.length,?_,high.trans buf.depth⟩
  intro j hj
  have lt := (SignerInsert.depthFacts hl).2.2
  have := buf.length
  rw [SignerInsert.nodeAt,m.globals _ (by rw [addr,BitVec.toNat_ofNat];unfold SignerInsert.leafSlot;omega),
    m.globals _ (by rw [addr,BitVec.toNat_ofNat];unfold SignerInsert.leafSlot;omega)]
  exact buf.leaves j hj

theorem Buffer.stable {lo hi : ℕ} (buf : Buffer s l xs) (hl : l < 4)
    (m : Search.Stable s u lo hi) (low : 12859520 ≤ lo) (up : hi ≤ 16773336) :
    Buffer u l xs := by
  refine buf.move hl (Same.stable (z:=zone (treeShape l) (Alloc.start l)) m low) ?_
  exact m _ (.inr (by rw [(SignerInsert.depthPtr hl).2.nat];unfold SignerInsert.depthSlot;omega))

theorem Headroom.child {k : ℕ} (h : Headroom sp k) (pos : 0 < k) :
    Headroom ((sp-224)+80) (k-1) := by
  obtain ⟨lo,up⟩ := h
  exact ⟨by omega,by omega⟩

theorem Extension.closed (site : Site l tree a) (well : Search.Replay.Well tree true st)
    (state : Physical s pos l tree a st) (eq : f.mem = s.mem) :
    Extension s pos l tree a st f (none,st) :=
  by
    refine ⟨Same.ofMem eq,Search.Replay.exhausted well,?_,(fun _ e => by cases e),
      fun _ => state.copy site well (.ofMem eq)⟩
    intro nd
    have keep : dirty f = dirty s := dirtyEq (by unfold MachineState.getMem;rw [eq])
    rw [keep]
    exact ⟨fun r => ⟨r,cleanSeen well nd⟩,And.left⟩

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

/-! ## Concrete caller and return invariants -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

theorem Realized.tip (site : Site l (.tip n) a) (ranges : Ranges l) (p : a.t ≠ 1) :
    Realized pos l xs (.tip n) a := by
  intro s sp st room buf live well
  cases st with
  | join => cases well
  | tip vs =>
    rw [Prepared]
    refine ⟨vs,rfl,?_⟩
    have row := live.data
    by_cases yes : vs.length < n
    · rw [if_pos yes]
      obtain ⟨t,opening,cat⟩ := row.row site p yes
      obtain ⟨shape,range⟩ := ranges _ _ site.atTree
      have high := room.high
      refine ⟨t,opening,cat.catalogue,row.coord,?_,shape,fun _ => ⟨by omega,buf.depth⟩,
        buf.length,range,buf.leaves,?_⟩
      · rw [row.flag,kind];decide
      intro f x result
      obtain ⟨v,m,out⟩ := result
      have low := room.low
      have shift (q : Word) (lt : q.toNat < 12859520) := m q (.inl (by omega))
      have ok := row.permit site p (n:=vs.length) yes rfl
      have valid := opening.seen.valid
      have published := Publish.ofOutcome out valid shift
      have inst := (Installed.ofResult out (ok.move shift) valid).before (s:=s) site.high shift
      have progress : Search.Replay.Progress (.tip n) (.tip vs) (tipOut vs x) :=
        Search.Replay.after_call (tr:=.tip n) (s:=.tip vs) (u:=.tip (vs++[x]))
          (x:=.low x vs.length) (by rw [Search.Replay.Well];simpa using yes) rfl
      have fresh : Record f a.t (Search.Init.base (.tip n) a+vs.length) (.low x vs.length) := by
          have last := (site.room p).last
          exact .low (inst.current (v:=.low x vs.length) site p row.toStatic yes trivial)
            (by rw [inst.row 5 (by decide) (by decide),row.base,addr,BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)])
      refine ⟨inst.writes site p yes,progress,?_,?_,?_⟩
      · intro nd
        simpa only [tipOut,seen,St.clean,decide_eq_true_eq] using published.clean cat nd
      · intro val e
        simp only [tipOut] at e
        split at e
        · cases e
        · cases e
          exact fresh
      intro hist
      exact row.after (st':=.tip (vs++[x])) site p yes inst hist
        ((row.examined p).tip inst.same.archive fresh) (published.push vs rfl cat (row.book p)) rfl
    · rw [if_neg yes]
      exact ⟨row.history p,fun _ eq => Extension.closed site well live eq⟩

theorem FilledAt.answer {z : Bool × Half}
    (result : FilledAt s pos l b n lt rt a es t u z)
    (site : Site l (.join b n lt rt) a) (p : a.t ≠ 1) (yes : es.length < n) :
    Answer a.t (Search.Init.base (.join b n lt rt) a) l (HT.tree pos l) a.k a.i es t u z := by
  have row := (result.state (.inl p)).data
  have hist : History u a.t (Search.Init.base (.join b n lt rt) a) (es.map Prod.snd) :=
    row.history p
  have r : SignerMore.Row u a.t (Search.Init.base (.join b n lt rt) a) es.length t :=
    ⟨(AVL.Image.layout (site.room p) (by rw [Tr.cap];omega)).1,result.tracked p,
      row.base,by simpa only [List.length_map,field] using hist.count⟩
  have ok := result.result
  unfold Answer
  unfold advertised at ok
  generalize z.1 = flag at ok ⊢
  generalize z.2.q = q at ok ⊢
  cases flag
  · exact ⟨ok,hist⟩
  cases q with
  | nil => exact ⟨ok,hist⟩
  | cons pair rest =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨a,d,positive,ha,hd,lx,ry,vx,vy⟩ := ok
    exact ⟨a,d,positive,ha,hd,lx,ry,r,row.coord,row.flag,vx.value,vy.value⟩

theorem joinAfter {x y : VT} {qs : List (VT × VT)}
    (live : Search.Replay.Cursor b lt rt es true h)
    (yes : es.length < n) (q : h.q = (x,y)::qs) (v : Node) :
    Search.Replay.Well (.join b n lt rt) true (joinOut es h x y qs v).2 ∧
    Search.Replay.Progress (.join b n lt rt) (waiting es h) (joinOut es h x y qs v) := by
  have order := live.order
  rw [q] at order
  have well : Search.Replay.Well (.join b n lt rt) true (joinOut es h x y qs v).2 := by
    simp only [joinOut,Search.Replay.Well]
    exact ⟨by simpa using yes,order.pop v,live.x,live.y,live.left,live.right⟩
  exact ⟨well,Search.Replay.after_call (tr:=.join b n lt rt) (s:=waiting es h)
    (u:=(joinOut es h x y qs v).2) (x:=.up v x y) well (by simp [seen,waiting,joinOut,VT.val])⟩

/-- The queued entry path discharges the return-register obligations before
calling the pure memory continuation. -/
structure Snapshot (s : MachineState) (pos : Pos) (l b n : ℕ) (lt rt : Tr)
    (a : Args) (es : List Search.Replay.Entry)
    (f : MachineState) (z : Bool × Half) : Prop where
  writes : Writes s f (.join b n lt rt) a
  state : Physical f pos l (.join b n lt rt) a (waiting es (poppedHalf z))
  cursor : Search.Replay.Cursor b lt rt es z.1 z.2
  twin : Twin s f z.2
  status : z.1 = true ↔ z.2.q ≠ []
  result : advertised f a.t z

theorem FilledAt.snapshot {z : Bool × Half} (p : a.t ≠ 1)
    (r : FilledAt s pos l b n lt rt a es t f z) : Snapshot s pos l b n lt rt a es f z :=
  ⟨r.writes,r.state (.inl p),r.cursor,r.twin,r.status,r.result⟩

theorem finishJoin (site : Site l (.join b n lt rt) a)
    (p : a.t ≠ 1) (yes : es.length < n) (first : First t (es.map Prod.snd))
    (valid : Valid es.length t) :
    Finish s sp a.t (Search.Init.base (.join b n lt rt) a) es t
      (Snapshot s pos l b n lt rt a es)
      (Extension s pos l (.join b n lt rt) a (waiting es h)) := by
  constructor
  · intro u z result miss f m
    have no : z.1 = false := by
      rcases miss with off|empty
      · exact off
      · cases e : z.1
        · rfl
        · exact (result.status.mp e empty).elim
    have progress : Search.Replay.Progress (.join b n lt rt) (waiting es h)
        (none,waiting es z.2) := Search.Replay.stalled yes.le result.cursor
    refine ⟨result.writes.trans (.ofMem m),progress,?_,(fun _ e => by cases e),?_⟩
    · intro nd
      have twin := result.twin.copy (f:=f) (dirtyEq (by unfold MachineState.getMem;rw [m]))
      change (es.map Prod.snd).Nodup at nd
      simpa only [Twin,waiting,St.clean,decide_eq_true nd,Bool.true_and,Bool.and_eq_true] using twin
    intro _
    have state := result.state
    rw [poppedHalf,if_neg (by rw [no];decide)] at state
    exact state.copy site progress.1 (.ofMem m)
  · intro u h' lhs rhs qs result q x y f node lreg rreg answer
    obtain ⟨v,m,action⟩ := answer
    have shift (q : Word) (_ : q.toNat < 12859520) : v.getMem q = u.getMem q := by
      unfold MachineState.getMem;rw [m]
    have old := result.state.data
    have ok := old.permit site p (n:=es.length) yes (by simp [seen,waiting])
    have published := Publish.ofOutcome action valid shift
    have inst := (Installed.ofResult action (ok.move shift) valid).before (s:=u) site.high shift
    obtain ⟨well,progress⟩ := joinAfter result.cursor yes q node
    have fresh : Record f a.t (Search.Init.base (.join b n lt rt) a+es.length) (.up node lhs rhs) := by
      have got := result.result
      simp only [advertised,q] at got
      obtain ⟨a₁,a₂,_,_,_,one,two,left,right⟩ := got
      rw [← one,lreg] at left
      rw [← two,rreg] at right
      exact .up (inst.current (v:=.up node lhs rhs) site p old.toStatic yes trivial)
          (Installed.children action)
          (inst.same.archive _ _ _ left) (inst.same.archive _ _ _ right)
    refine ⟨result.writes.trans (inst.writes site p yes),progress,?_,?_,?_⟩
    · intro nd
      change (es.map Prod.snd).Nodup at nd
      have active := cursorClean result.cursor
      have twin := result.twin
      simp only [Twin,active.1,active.2,and_true] at twin
      simp only [joinOut,St.clean,List.map_append,List.map_cons,List.map_nil,
        active.1,active.2,Bool.and_true,decide_eq_true_eq]
      rw [published.clean first nd,twin]
    · intro val e
      simp only [joinOut] at e
      split at e
      · cases e
      · cases e
        simp only [waiting,seen,List.length_map]
        exact fresh
    intro hist
    have state := result.state
    simp only [poppedHalf,if_true,q,List.tail_cons] at state
    exact state.install (entry:=((lhs.val,rhs.val),node)) site p yes inst hist
      ((old.examined p).join inst.same.archive fresh)
      (published.push _ (List.length_map _) first (old.book p)) well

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

/-! ## Memory between child calls -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

def exceptRow (ix : ℕ) : Area :=
  ⟨fun i => i ≠ ix,fun _ => True,fun _ => True,fun _ => True,True⟩

def OffRows (s f : MachineState) :=
  ∀ q : Word, q.toNat < 2531704 ∨ 2646392 ≤ q.toNat → f.getMem q = s.getMem q

theorem cells (keep : Keeps ix s f) (hi : ix < 1024) (m : OffRows s f) :
    Same s f (exceptRow ix) := by
  refine ⟨Archive.keeps keep hi,fun _ hj _ => .keeps keep hi hj,
    fun _ => dirtyEq (m _ (.inl (by decide))),fun q lo => m _ (.inl (by omega)),
    fun _ q pin => m _ (by unfold SearchPin at pin;omega),?_,fun j _ hj _ => keep.value hi hj,
    fun _ _ _ _ _ _ => keep.rep hi,?_,?_,?_,?_⟩
  · intro i j hi' hj e
    exact keep.row hi hi' hj (e.imp_right (fun h => ⟨h.1,h.2.2⟩))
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

theorem cellPost {count : Word} {g : ℕ} (hi : ix < 1024)
    (m : v.mem = (post s ix count g).mem) : Same s v (exceptRow ix) := by
  exact (cells (Keeps.post _ _ _ _) hi (post_away hi)).trans (.ofMem m)

theorem cellSet {g : ℕ} (hi : ix < 1024) :
    Same s (setCursorTo s ix g) (exceptRow ix) := by
  apply cells (Keeps.cursor s ix g) hi
  intro q away
  have ok := tree_valid hi (f:=8) (by decide)
  exact MachineState.getMem_setMem_ne (by rw [ne_eq,BitVec.toNat_eq,field,ok.1.nat];omega)

theorem cellPop {y : ℕ} (hi : ix < 1024) :
    Same s (popped s ix y) (exceptRow ix) := cellSet hi

theorem outsideRow (tree : Tr) (a : Args) :
    Inside (zone tree a).complement (exceptRow a.t) :=
  ⟨fun _ no e => no (e.symm ▸ Below.self _),fun _ _ => trivial,
    fun _ _ => trivial,fun _ _ => trivial,fun _ => trivial⟩

theorem exceptLeft (site : Site l (.join b n lt rt) a) :
    Inside (zone lt (left a b)) (exceptRow a.t) := by
  have := site.positive
  refine ⟨?_,fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ => trivial⟩
  intro j h
  have le : 2*a.t ≤ j := Below.le h
  exact show j ≠ a.t by omega

theorem exceptRight (site : Site l (.join b n lt rt) a) :
    Inside (zone rt (right a b lt)) (exceptRow a.t) := by
  have := site.positive
  refine ⟨?_,fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ => trivial⟩
  intro j h
  have le : 2*a.t+1 ≤ j := Below.le h
  exact show j ≠ a.t by omega

theorem Static.keep (d : Static s pos l tree a) (hi : a.t < 1024)
    (m : Keeps a.t s u) : Static u pos l tree a := by
  have keep (j : ℕ) (hj : j < 14) (e : j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 9) :=
    m.row hi hi hj (.inr e)
  exact ⟨(keep _ (by decide) (by decide)).trans d.cap,
    (keep _ (by decide) (by decide)).trans d.mask,m.coord hi hi d.coord,
    (keep _ (by decide) (by decide)).trans d.flag,
    (keep _ (by decide) (by decide)).trans d.base,
    (keep _ (by decide) (by decide)).trans d.bid,
    (keep _ (by decide) (by decide)).trans d.slots⟩

theorem Data.keep (d : Data s pos l tree a st) (site : Site l tree a)
    (len : (seen st).length ≤ tree.cap) (m : Keeps a.t s u) : Data u pos l tree a st := by
  have hi := site.high
  refine ⟨d.toStatic.keep hi m,fun ne => ⟨?_,?_⟩,fun p => m.history hi hi (d.history p),?_,
    fun p => (d.examined p).move (Archive.keeps m hi),?_⟩
  · rw [m.row hi hi (by decide : 7 < 14) (.inr (by decide)),(d.header ne).count]
  · rw [m.row hi hi (by decide : 0 < 14) (.inr (by decide)),(d.header ne).cap]
  · intro p j hj
    have cap := (site.room p).last
    exact m.value hi (by omega) (d.stored p j hj)
  · intro p
    have cap := (site.room p).last
    exact (d.book p).move (fun _ hj => .keeps m hi (by omega)) (fun _ => m.rep hi)

theorem Data.half {h' : Half} (d : Data s pos l tree a (waiting es h)) :
    Data s pos l tree a (waiting es h') :=
  ⟨d.toStatic,fun ne => ⟨(d.header ne).count,(d.header ne).cap⟩,d.history,d.stored,d.examined,d.book⟩

theorem Cursor.zero (c : Cursor s tree a h) (q : h.q = []) : s.getMem (field a.t 8) = 0 := by
  obtain ⟨x,ids,eq,_,_,_,matchRel⟩ := c
  rw [q] at matchRel
  cases matchRel
  exact eq

theorem headNumber {base y : ℕ} {ids : List ℕ}
    (links : Search.Links s base (y::ids)) :
    (s.getWord32 (Search.ptr32 base y)).toNat = Search.headId ids := by
  have high := Search.head_bounded links.2.2.2
  rw [links.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Cursor.front {lhs rhs : VT} {qs : List (VT × VT)}
    (c : Cursor s tree a h) (site : Site l tree a) (q : h.q = (lhs,rhs)::qs) :
    ∃ x y, 0 < x ∧ x < 160000 ∧ 0 < y ∧ y < 160000 ∧
      s.getMem (field a.t 9) = addr x ∧ s.getMem (field a.t 8) = addr y ∧
      Matches s a.t (countOf h) x y (lhs,rhs) ∧ Cursor (popped s a.t y) tree a {h with q := qs} := by
  obtain ⟨x,ids,eq,links,last,lim,rel⟩ := c
  rw [q] at rel
  cases rel with
  | @cons y p ids tail front rest =>
    obtain ⟨off,lo,up⟩ := last (List.cons_ne_nil _ _)
    have hi := site.high
    have := site.span
    obtain ⟨py,by',word,chain⟩ := links
    refine ⟨x,y,by omega,by omega,py,by',off,eq,front,?_⟩
    have head : (popped s a.t y).getMem (field a.t 8) = addr (Search.headId ids) := by
      rw [popped,MachineState.getMem_setMem_eq]
      exact congrArg addr (headNumber (base:=nextBase) (y:=y) ⟨py,by',word,chain⟩)
    have same := cellPop (s:=s) (y:=y) hi
    have bound (j : ℕ) (hj : j ∈ ids) := lim j (List.mem_cons_of_mem _ hj)
    have keep := Keeps.popped s a.t y
    refine ⟨x,ids,head,chainMove chain ?_,fun _ => ⟨?_,lo,up⟩,bound,?_⟩
    · intro j hj
      have := bound j hj
      exact same.link j (by omega) trivial
    · have good : field a.t 9 ≠ field a.t 8 := by
        have u := tree_valid hi (f:=9) (by decide)
        have v := tree_valid hi (f:=8) (by decide)
        rw [ne_eq,BitVec.toNat_eq,field,field,u.1.nat,v.1.nat]
        unfold treeAt;omega
      exact (MachineState.getMem_setMem_ne good).trans off
    · exact Matches.all rest same.archive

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

/-! ## Entering fill and consuming a nonempty queue -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

theorem Data.copy (d : Data s pos l tree a st) (site : Site l tree a)
    (len : (seen st).length ≤ tree.cap) (same : Same s u (zone tree a)) :
    Data u pos l tree a st :=
  d.move site len same (.self _) (fun ne j lo up => (site.own ne lo (by omega)).2)

theorem LiveAt.move {lo hi : ℕ} (site : Site l (.join b n lt rt) a)
    (cap : es.length ≤ n) (start : LiveAt s pos l xs b n lt rt a es t h u)
    (mem : Search.Stable u v lo hi) (low : 12859520 ≤ lo) (high : hi ≤ 16773336) :
    LiveAt s pos l xs b n lt rt a es t h v := by
  have c := start.cursor
  have well : Search.Replay.Well (.join b n lt rt) true (waiting es h) := by
    rw [waiting,Search.Replay.Well];exact ⟨cap,c.order,c.x,c.y,c.left,c.right⟩
  exact ⟨start.writes.trans (Same.stable mem low),
    by rw [dirtyLow (s:=u) (f:=v) (fun q hq => mem q (.inl (by omega)))];exact start.twin,
    start.buffer.stable site.layer mem low high,
    fun p => (start.tracked p).stable (fun q _ up => mem q (.inl (by omega))),
    start.state.copy site well (.stable mem low),c⟩

theorem LiveAt.enter (site : Site l (.join b n lt rt) a)
    (yes : es.length < n)
    (room : Headroom (sp+80) a.k) (buf : Buffer s l xs)
    (state : Physical s pos l (.join b n lt rt) a (waiting es h))
    (well : Search.Replay.Well (.join b n lt rt) true (waiting es h))
    (row : SignerMore.Row s a.t (Search.Init.base (.join b n lt rt) a) es.length t)
    (call : SignerMore.FillCall s v sp a.t) :
    LiveAt s pos l xs b n lt rt a es t h v := by
  rw [waiting,Search.Replay.Well] at well
  have cur : Search.Replay.Cursor b lt rt es true h :=
    ⟨well.2.1,well.2.2.1,well.2.2.2.1,well.2.2.2.2.1,well.2.2.2.2.2⟩
  have entrance : LiveAt s pos l xs b n lt rt a es t h s :=
    ⟨Same.ofMem rfl,Iff.rfl,buf,fun _ => row.seen,state,cur⟩
  have := room.low
  have := room.high
  exact entrance.move site yes.le call.mem (by omega) (by omega)

theorem LiveAt.queued {d e : VT} {qs : List (VT × VT)}
    (site : Site l (.join b n lt rt) a) (p : a.t ≠ 1) (yes : es.length < n)
    (room : Headroom (sp+80) a.k) (start : LiveAt s pos l xs b n lt rt a es t h v)
    (q : h.q = (d,e)::qs) :
    ∃ pair, Pending v a.t (Search.Init.base (.join b n lt rt) a) l (HT.tree pos l)
      a.k a.i es t d e pair ∧ ∀ f, Search.Stable (popped v a.t pair.y) f (sp+88) (sp+192) →
        (f.getReg .x10).toNat % 2^32 = (orient (v.getMem (field a.t 6)) pair).x →
      (f.getReg .x10).toNat / 2^32 = (orient (v.getMem (field a.t 6)) pair).y →
      Snapshot s pos l b n lt rt a es f (true,h) := by
  have current := start.state
  rw [waiting,Physical] at current
  obtain ⟨row,here,lhs,rhs⟩ := current
  have cur : Cursor v (.join b n lt rt) a h := here.cursor
  have cnt : v.getMem (field a.t 6) = countOf h := here.count
  obtain ⟨x,y,px,hx,py,hy,off,id,matchp,after⟩ := cur.front site q
  obtain ⟨vx,vy,valx,valy,front,back,first,second⟩ := matchp.detail
  have history : History v a.t (Search.Init.base (.join b n lt rt) a) (es.map Prod.snd) :=
    row.history p
  have ready : SignerMore.Row v a.t (Search.Init.base (.join b n lt rt) a) es.length t :=
    ⟨(AVL.Image.layout (site.room p) (by rw [Tr.cap];omega)).1,start.tracked p,
      row.base,by simpa only [List.length_map,field] using history.count⟩
  refine ⟨⟨x,y,vx,vy⟩,⟨⟨px,py,hx,hy,ready,row.coord,row.flag,valx,valy⟩,off,id,
     by rw [cnt];exact front,by rw [cnt];exact back⟩,?_⟩
  intro f stable regL regR
  have hi := site.high
  have low : 12859520 ≤ sp+88 := by have := room.low;omega
  have move : Same v f (exceptRow a.t) :=
    (cellPop (y:=y) hi).trans (Same.stable stable low)
  have same : Same (popped v a.t y) f (zone (.join b n lt rt) a) := .stable stable low
  have keep := Keeps.popped v a.t y
  have live := start.cursor
  refine ⟨start.writes.trans (move.restrict (outsideRow ..)),?_,live,
    (Twin.live live start.twin).copy (move.clear (fun _ => trivial)),iff_of_true rfl (by rw [q];simp),?_⟩
  case refine_2 =>
    simp only [advertised,q]
    rw [cnt] at regL regR
    exact ⟨_,_,first.bound.1,first.bound.2,second.bound.2,regL,regR,
      move.archive _ _ _ first,move.archive _ _ _ second⟩
  simp only [poppedHalf,if_true,q,List.tail_cons,waiting,Physical]
  have len : (seen (waiting es h)).length ≤ (Tr.join b n lt rt).cap := by
    simp [waiting,seen,Tr.cap,yes.le]
  have row' := ((start.state.data.keep site len keep).copy site len same)
  have tab : Tables v l b lt rt a h := here.tables
  have count : f.getMem (field a.t 6) = countOf h :=
    (same.row _ _ hi (by decide) (.inl (.self _))).trans
      ((MachineState.getMem_setMem_ne (by
        have six := tree_valid hi (f:=6) (by decide)
        have eight := tree_valid hi (f:=8) (by decide)
        rw [ne_eq,BitVec.toNat_eq,field,field,six.1.nat,eight.1.nat];unfold treeAt;omega)).trans cnt)
  have tables := tab.move site (semanticLengths live) move
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨row'.half (h':={h with q := qs}),⟨count,⟨tables.first,tables.second⟩,
    ⟨here.recorded.first.move move.archive,here.recorded.second.move move.archive⟩,after.copy site same⟩,
    lhs.copy site.first live.left (move.restrict (exceptLeft site)),
    rhs.copy site.second live.right (move.restrict (exceptRight site))⟩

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

/-! ## Reduction to the remaining empty-cursor loop invariant -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {I : Invariant} {R : RecordChange} {A B : Pre} {Q P : FilledEffect}

theorem Rules.weaken (h : Rules v sp ix k i b lt rt A B I R Q)
    (lift : ∀ f z, Q f z → P f z) :
    Rules v sp ix k i b lt rt A B I R P := by
  refine ⟨h.hi,h.stack,h.rows,?_,h.prepare,?_,?_⟩
  · intro a u inv emp full f m ret
    exact lift _ _ (h.exhausted _ _ inv emp full f m ret)
  · intro a u w st inv emp r f m ret
    exact lift _ _ (h.failed _ _ _ _ inv emp r f m ret)
  · intro a u w g x st inv emp r pos p m
    have step := h.accepted _ _ _ _ _ _ inv emp r pos p m
    unfold AfterWrite at step ⊢
    split
    · next e => rw [if_pos e] at step;exact step
    · next e =>
      rw [if_neg e] at step
      exact ⟨step.1,fun f m k ret => lift _ _ (step.2 f m k ret)⟩

/-- Local preservation conditions for the empty-cursor loop, expressed
entirely in terms of the concrete memory predicates for both children. -/
def LoopProof (pos : Pos) (l : ℕ) (xs : List Node) :=
  ∀ (a : Args) (b n : ℕ) (lt rt : Tr),
    Site l (.join b n lt rt) a →
    Realized pos l xs lt (left a b) → Realized pos l xs rt (right a b lt) →
    ∀ s v sp (es : List Search.Replay.Entry) t, Headroom sp a.k → es.length ≤ n →
      ∃ R, Rules v sp a.t a.k a.i b lt rt
        (Prepared pos l xs lt) (Prepared pos l xs rt)
        (LiveAt s pos l xs b n lt rt a es t) R
        (FilledAt s pos l b n lt rt a es t)

theorem Realized.join (laws : LoopProof pos l xs)
    (site : Site l (.join b n lt rt) a) (p : a.t ≠ 1)
    (lhs : Realized pos l xs lt (left a b))
    (rhs : Realized pos l xs rt (right a b lt)) :
    Realized pos l xs (.join b n lt rt) a := by
  intro s sp st room buf state well
  cases st with
  | tip => cases well
  | join es u v js ks q =>
    let h : Half := ⟨u,v,js,ks,q⟩
    change Physical s pos l (.join b n lt rt) a (waiting es h) at state
    have row := state.data
    rw [Prepared]
    refine ⟨es,h,rfl,?_⟩
    by_cases yes : es.length < n
    · rw [if_pos yes]
      have len : (seen (waiting es h)).length = es.length := by simp [waiting,seen]
      obtain ⟨t,opening,cat⟩ := row.row site p (by rw [len];exact yes)
      rw [len] at opening
      refine ⟨t,cat.catalogue,row.flag,Snapshot s pos l b n lt rt a es,finishJoin (h:=h) site p yes cat opening.seen.valid,?_⟩
      intro w call
      have start := LiveAt.enter site yes room buf state well opening call
      refine ⟨?_,fun _ _ _ q => start.queued site p yes room q⟩
      intro no
      obtain ⟨R,rules⟩ := laws a b n lt rt site lhs rhs s w (sp+80) es t room yes.le
      have live := start.state
      rw [waiting,Physical] at live
      have localState : Local w l b n lt rt a h := live.2.1
      have := room.low
      have := room.high
      exact ⟨localState.cursor.zero no,localState.count,LiveAt s pos l xs b n lt rt a es t,R,
        rules.weaken (fun _ _ result => ⟨result.answer site p yes,result.snapshot p⟩),
        fun _ m => start.move site yes.le m (by omega) (by omega)⟩
    · rw [if_neg yes]
      exact ⟨row.history p,fun _ eq => Extension.closed site well state eq⟩

theorem realized (ranges : Ranges l) (laws : LoopProof pos l xs)
    (site : Site l tree a) (p : a.t ≠ 1) : Realized pos l xs tree a := by
  induction tree generalizing a with
  | tip n => exact .tip site ranges p
  | join b n lt rt il ir =>
    exact .join laws site p (il site.first site.childIndices.1) (ir site.second site.childIndices.2)

/-- The search entry uses fill directly. There is no invocation of more
at the root, so it needs neither an allocated value slot nor an AVL lookup. -/
theorem firstFill (site : Site l (.join b n lt rt) a) (root : a.t = 1)
    (initial : Initial s pos l) (ranges : Ranges l) (buf : Buffer s l xs)
    (room : Headroom sp a.k) (req : Request s sp a.t) (laws : LoopProof pos l xs) :
    Reserves signImage s (solve (context pos l xs) a.k a.i b lt rt (emptyHalf lt rt))
      (73 + total lt + total rt)
      (Ended s sp (Done lt rt (FilledAt s pos l b n lt rt a [] .nil))) := by
  have lhs := realized ranges laws site.first site.childIndices.1
  have rhs := realized ranges laws site.second site.childIndices.2
  obtain ⟨R,rules⟩ := laws a b n lt rt site lhs rhs s s sp [] .nil room (Nat.zero_le _)
  have row := initial.rows _ _ site.atTree
  have live : LiveAt s pos l xs b n lt rt a [] .nil (emptyHalf lt rt) s :=
    ⟨Same.ofMem rfl,Iff.rfl,buf,fun ne => (ne root).elim,initial.subtree site.atTree,
      Search.Replay.cursor_init b lt rt⟩
  have := room.low
  have := room.high
  have run := rules.start (recursive pos l xs lt) (recursive pos l xs rt)
    (h:=emptyHalf lt rt) req row.cursor row.count rfl
    (fun _ m => live.move site (Nat.zero_le _) m (by omega) (by omega))
  rw [both,show (emptyHalf lt rt).l = St.init lt from rfl,
    show (emptyHalf lt rt).r = St.init rt from rfl,reserveStart,reserveStart,← Nat.add_assoc] at run
  exact run

theorem rootFill (shape : treeShape l = .join b n lt rt)
    (initial : Initial s pos l) (ranges : Ranges l) (buf : Buffer s l xs)
    (room : Headroom sp (ht l)) (req : Request s sp 1) (laws : LoopProof pos l xs) :
    Reserves signImage s (solve (context pos l xs) (ht l) 0 b lt rt (emptyHalf lt rt))
      (73 + total lt + total rt)
      (Ended s sp (Done lt rt (FilledAt s pos l b n lt rt (Alloc.start l) [] .nil))) :=
  firstFill (a:=Alloc.start l) ⟨initial.layer,by rw [shape];exact .here _ _⟩
    rfl initial ranges buf room req laws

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

/-! ## Interaction of child writes with the parent loop -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

/-- The two child bucket lists and the outgoing links for records in
both lists are part of the parent region. -/
def home (a : Args) (b n : ℕ) (lt rt : Tr) : Area :=
  ⟨fun j => j = a.t,fun j => Search.Init.before (.join b n lt rt) a ≤ j,
   fun j => ((left a b).bid ≤ j ∧ j < (left a b).bid + Search.Init.fan b) ∨
     ((right a b lt).bid ≤ j ∧ j < (right a b lt).bid + Search.Init.fan b),
   fun j => (Search.Init.before lt (left a b) ≤ j ∧ j < (left a b).tid + values lt) ∨
     (Search.Init.before rt (right a b lt) ≤ j ∧ j < (right a b lt).tid + values rt),
   a.t = 1⟩

theorem homeLeft (site : Site l (.join b n lt rt) a) :
    Inside (home a b n lt rt) (zone lt (left a b)).complement := by
  have := site.positive
  constructor
  · intro i eq below
    have : 2*a.t ≤ i := Below.le below
    change i = a.t at eq; omega
  all_goals
    simp only [zone,home,Area.complement,Search.Init.before,
      show (Tr.join b n lt rt).cap = n from rfl,values,left,right,nextBucket]
    intros;omega

theorem homeRight (site : Site l (.join b n lt rt) a) :
    Inside (home a b n lt rt) (zone rt (right a b lt)).complement := by
  have := site.positive
  constructor
  · intro i eq below
    have : 2*a.t+1 ≤ i := Below.le below
    change i = a.t at eq; omega
  all_goals
    simp only [zone,home,Area.complement,Search.Init.before,
      show (Tr.join b n lt rt).cap = n from rfl,values,left,right,nextBucket]
    intros;omega

theorem homeValue (a : Args) (b n : ℕ) (lt rt : Tr) (p : a.t ≠ 1)
    (j : ℕ) (lo : Search.Init.base (.join b n lt rt) a ≤ j) :
    (home a b n lt rt).val j := by
  rw [Search.Init.base,if_neg p] at lo;exact lo

theorem Tracked.child (saved : Tracked s a (.join b n lt rt) es t)
    (same : Same s u (home a b n lt rt)) :
    Tracked u a (.join b n lt rt) es t :=
  fun p => same.rep _ _ _ _ rfl (fun j lo _ => homeValue a b n lt rt p j lo) (saved p)

theorem Tables.child (tables : Tables s l b lt rt a h)
    (site : Site l (.join b n lt rt) a) (lens : h.xs.length ≤ lt.cap ∧ h.ys.length ≤ rt.cap)
    (same : Same s u (home a b n lt rt)) : Tables u l b lt rt a h := by
  refine tables.move site lens same (fun e => e) (fun _ lo up => .inl ⟨lo,up⟩)
    (fun _ lo up => .inr ⟨lo,up⟩) ?_ ?_
  · intro j low up
    have := valuesCap lt
    rw [Search.Init.base,if_neg (show (left a b).t ≠ 1 from site.childIndices.1)] at low up
    exact .inl ⟨low,by unfold Search.Init.before at up;omega⟩
  · intro j low up
    have := valuesCap rt
    rw [Search.Init.base,if_neg (show (right a b lt).t ≠ 1 from site.childIndices.2)] at low up
    exact .inr ⟨low,by unfold Search.Init.before at up;omega⟩

theorem LiveAt.children (live : LiveAt s pos l xs b n lt rt a es t h u) :
    Local u l b n lt rt a h ∧ Physical u pos l lt (left a b) h.l ∧
      Physical u pos l rt (right a b lt) h.r := live.state.2

theorem LiveAt.counts (live : LiveAt s pos l xs b n lt rt a es t h u)
    (site : Site l (.join b n lt rt) a) : Counts u a.t lt rt h := by
  obtain ⟨_,lhs,rhs⟩ := live.children
  have := (site.first.room site.childIndices.1).limit
  have := (site.second.room site.childIndices.2).limit
  exact Counts.ofCursor live.cursor (by omega) (lhs.data.header site.childIndices.1) (rhs.data.header site.childIndices.2)

theorem LiveAt.updated {hl hr : St} (live : LiveAt s pos l xs b n lt rt a es t h u)
    (site : Site l (.join b n lt rt) a) (len : es.length ≤ n) (q : h.q = [])
    (same : Same u v (home a b n lt rt))
    (lhs : Physical v pos l lt (left a b) hl) (rhs : Physical v pos l rt (right a b lt) hr) :
    Physical v pos l (.join b n lt rt) a (waiting es {h with l:=hl,r:=hr}) := by
  have parent := live.state.data.move site
    (by simp [waiting,seen,Tr.cap,len]) same rfl (fun p j lo _ => homeValue _ _ _ _ _ p j lo)
  have data := live.children.1
  have here : Local v l b n lt rt a h := by
    have cnt := (same.row _ 6 site.high (by decide) (Or.inl rfl)).trans data.count
    have zero := (same.row _ 8 site.high (by decide) (Or.inl rfl)).trans (data.cursor.zero q)
    exact ⟨cnt,data.tables.child site (semanticLengths live.cursor) same,
      data.recorded.move same.archive,Cursor.empty zero q⟩
  rw [waiting,Physical]
  exact ⟨parent.half (h':={h with l:=hl,r:=hr}),
    ⟨here.count,⟨here.tables.first,here.tables.second⟩,
      ⟨here.recorded.first,here.recorded.second⟩,Cursor.empty (here.cursor.zero q) q⟩,lhs,rhs⟩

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

/-! ## Reading and returning one alternating child -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

def leftBase (a : Args) (b : ℕ) (lt : Tr) := Search.Init.base lt (left a b)
def rightBase (a : Args) (b : ℕ) (lt rt : Tr) := Search.Init.base rt (right a b lt)

def fresh (a : Args) (b : ℕ) (lt rt : Tr) (h : Half) :=
  if h.xs.length = h.ys.length then leftBase a b lt + h.xs.length
  else rightBase a b lt rt + h.ys.length

def Response (s : MachineState) (pos : Pos) (l : ℕ) (xs : List Node)
    (b n : ℕ) (lt rt : Tr) (a : Args) (es : List Search.Replay.Entry) (t : Tree) :
    RecordChange :=
  fun h _ w g z => Writes s w (.join b n lt rt) a ∧ Buffer w l xs ∧
    Tracked w a (.join b n lt rt) es t ∧
    Physical w pos l (.join b n lt rt) a (waiting es (reject h z.2)) ∧
    Twin s w (reject h z.2) ∧
    match z.1 with
    | none => Search.Replay.Cursor b lt rt es false (reject h z.2)
    | some x => Search.Replay.Cursor b lt rt es true (accept b h x z.2) ∧
      g = fresh a b lt rt h ∧ Record w (Search.Queue.selected a.t h) g x

variable {w : MachineState} {r : ResultState}

def AdvanceAt (b : ℕ) (lt rt : Tr) (es : List Search.Replay.Entry) (h : Half)
    (z : ResultState) :=
  match z.1 with
  | none => Search.Replay.Cursor b lt rt es false (reject h z.2)
  | some x => Search.Replay.Cursor b lt rt es true (accept b h x z.2)

theorem firstProgress (cur : Search.Replay.Cursor b lt rt es true h)
    (empty : h.q = []) (side : h.xs.length = h.ys.length)
    (changed : Search.Replay.Progress lt h.l r) : AdvanceAt b lt rt es h r := by
  have order := cur.order
  rw [empty] at order
  rcases r with ⟨_ | x,u⟩
  · simp only [AdvanceAt,reject,if_pos side]
    exact ⟨cur.order,⟨cur.x.incl.trans changed.2,by simp⟩,cur.stop.y,changed.1,cur.stop.right⟩
  · have hx : Search.Replay.values (h.xs++[x]) = seen u := by
      rw [changed.2.1,← cur.x.all rfl];simp [Search.Replay.values]
    simp only [AdvanceAt,accept,if_pos side]
    exact ⟨order.extendX side (by rw [cur.x.all rfl];exact changed.2.2),
      ⟨hx ▸ List.prefix_rfl,fun _ => hx⟩,cur.y,changed.1,cur.right⟩

theorem secondProgress (cur : Search.Replay.Cursor b lt rt es true h)
    (empty : h.q = []) (side : h.xs.length ≠ h.ys.length)
    (changed : Search.Replay.Progress rt h.r r) : AdvanceAt b lt rt es h r := by
  have order := cur.order
  rw [empty] at order
  rcases r with ⟨_ | y,u⟩
  · simp only [AdvanceAt,reject,if_neg side]
    exact ⟨cur.order,cur.stop.x,⟨cur.y.incl.trans changed.2,by simp⟩,cur.stop.left,changed.1⟩
  · have hy : Search.Replay.values (h.ys++[y]) = seen u := by
      rw [changed.2.1,← cur.y.all rfl];simp [Search.Replay.values]
    simp only [AdvanceAt,accept,if_neg side]
    exact ⟨order.extendY (order.balance.resolve_left side)
      (by rw [cur.y.all rfl];exact changed.2.2),cur.x,
      ⟨hy ▸ List.prefix_rfl,fun _ => hy⟩,cur.left,changed.1⟩

theorem respond {child count start : ℕ}
    (site : Site l (.join b n lt rt) a)
    (live : LiveAt s pos l xs b n lt rt a es t h u)
    (m : v.mem = u.mem) (headroom : Headroom sp a.k)
    (del : Delivery v (sp-224) child start count w r)
    (changed : Writes u w (.join b n lt rt) a)
    (same : Same u w (home a b n lt rt))
    (state : Physical w pos l (.join b n lt rt) a (waiting es (reject h r.2)))
    (twin : Twin s w (reject h r.2))
    (next : AdvanceAt b lt rt es h r)
    (got : ∀ x, r.1 = some x → Record w (Search.Queue.selected a.t h) (start+count) x)
    (index : start+count = fresh a b lt rt h) :
    Response s pos l xs b n lt rt a es t h u w (supplied start count r.1) r := by
  have high := headroom.high
  have depth : w.getMem (addr (SignerInsert.depthSlot l)) =
      u.getMem (addr (SignerInsert.depthSlot l)) := by
    rw [del.above _ (by rw [(SignerInsert.depthPtr site.layer).2.nat];unfold SignerInsert.depthSlot;omega)]
    unfold MachineState.getMem;rw [m]
  refine ⟨live.writes.trans changed,live.buffer.move site.layer same depth,
    live.tracked.child same,state,twin,?_⟩
  rcases r with ⟨_ | x,st⟩
  · exact next
  · exact ⟨next,index,got x rfl⟩

theorem respondLeft (site : Site l (.join b n lt rt) a) (len : es.length ≤ n)
    (live : LiveAt s pos l xs b n lt rt a es t h u)
    (empty : h.q = []) (side : h.xs.length = h.ys.length)
    (m : v.mem = u.mem) (headroom : Headroom sp a.k)
    (del : Delivery v (sp-224) (left a b).t (leftBase a b lt) (seen h.l).length w r)
    (out : Extension v pos l lt (left a b) h.l w r) :
    Response s pos l xs b n lt rt a es t h u w
      (supplied (leftBase a b lt) (seen h.l).length r.1) r := by
  have writes : Writes u w lt (left a b) := Same.trans (.ofMem m) out.writes
  have same := Same.restrict writes (homeLeft site)
  have second := live.children.2.2.copy site.second live.cursor.right
    (Same.restrict writes (rightApart site.positive b lt rt))
  refine respond site live m headroom del (Writes.left writes) same ?_
    ?_ (firstProgress live.cursor empty side out.progress) ?_ ?_
  · rw [reject,if_pos side]
    exact live.updated site len empty same (out.state del.history) second
  · have start : dirty v = dirty u := dirtyEq (by unfold MachineState.getMem;rw [m])
    have ends := out.twin (cursorFresh live.cursor).1
    rw [start,live.twin] at ends
    simpa only [Twin,reject,if_pos side,(cursorClean live.cursor).2,true_and,and_true] using ends
  · rw [Search.Queue.selected,if_pos side,Nat.add_zero];exact out.returned
  · rw [fresh,if_pos side,(live.counts site).x]

theorem respondRight (site : Site l (.join b n lt rt) a) (len : es.length ≤ n)
    (live : LiveAt s pos l xs b n lt rt a es t h u)
    (empty : h.q = []) (side : h.xs.length ≠ h.ys.length)
    (m : v.mem = u.mem) (headroom : Headroom sp a.k)
    (del : Delivery v (sp-224) (right a b lt).t (rightBase a b lt rt) (seen h.r).length w r)
    (out : Extension v pos l rt (right a b lt) h.r w r) :
    Response s pos l xs b n lt rt a es t h u w
      (supplied (rightBase a b lt rt) (seen h.r).length r.1) r := by
  have writes : Writes u w rt (right a b lt) := Same.trans (.ofMem m) out.writes
  have same := Same.restrict writes (homeRight site)
  have first := live.children.2.1.copy site.first live.cursor.left
    (Same.restrict writes (leftApart site.positive b lt rt))
  refine respond site live m headroom del (Writes.right writes site.positive) same ?_
    ?_ (secondProgress live.cursor empty side out.progress) ?_ ?_
  · rw [reject,if_neg side]
    exact live.updated site len empty same first (out.state del.history)
  · have start : dirty v = dirty u := dirtyEq (by unfold MachineState.getMem;rw [m])
    have ends := out.twin (cursorFresh live.cursor).2
    rw [start,live.twin] at ends
    simpa only [Twin,reject,if_neg side,(cursorClean live.cursor).1,true_and,and_true] using ends
  · rw [Search.Queue.selected,if_neg side];exact out.returned
  · rw [fresh,if_neg side,(live.counts site).y]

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
namespace TopBatch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open Native.Scan
open Signer.TopLeaves (leafStack leafSlot leafWords)
open S2769 (grpLeaves grpCoefs nGrps)
open S2795.Scheme (seqM)
open KeyRoot (groupCount group_count group_size origin leafProgram groupProgram Within)
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)


open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack)
variable {sk : SecretKey} {m : Message} {o u v : MachineState} {xs : List Leaf}

theorem prepare (sk : SecretKey) (m : Message) :
    ∃ o, Steps signImage (innerStart .sign (sk,m)) 13 13 o ∧
      Prepared (innerStart .sign (sk,m)) o ∧ Start o ∧ Sources o (skSeedOf sk) := by
  have st := (Native.setup_steps .sign (sk,m)).2
  obtain ⟨o,so,h⟩ := Signer.TopLeaves.enter (s:=innerStart .sign (sk,m)) st.1 st.2.2.2.1
  have tb : TablesOK o := by
    intro p hp
    refine (h.memory p ?_ ?_ ?_ ?_).trans (inner_tables sk m p hp)
    all_goals intro e;subst p;exact absurd hp (by decide)
  refine ⟨o,so,h,⟨h.pc,h.sp,h.layer,h.ret,tb⟩,tb,?_,h.seedLo.trans (seed_lo sk m),
    h.seedHi.trans (seed_hi sk m)⟩
  exact (h.memory _ (by decide) (by decide) (by decide) (by decide)).trans (top_index_zero sk m)

theorem Data.leaves (h : Data o u xs) :
    SignerInsert.Leaves u (xs.map Leaf.node) := by
  intro i hi
  rw [List.length_map] at hi
  have e : SignerInsert.nodeAt u (SignerInsert.leafSlot i) = Signer.TopLeaves.leafWords u i := by
    simp only [SignerInsert.nodeAt,SignerInsert.leafSlot,Signer.TopLeaves.leafWords,
      addr,leafSlot,← bv_ofNat_add]
  rw [e,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]
  have a := (h.rows i hi).node
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at a
  exact a

theorem carry (h : Complete o u xs) (c : AtSearch u v)
    (p : Word) (a : Outside p) (b : outsideCopy p) : v.getMem p = o.getMem p :=
  (c.memory p b).trans (h.data.keep p a)

theorem back (a : Prepared (innerStart .sign (sk,m)) o)
    (h : Complete o u xs) (c : AtSearch u v) (p : Word)
    (hp : p.toNat < 339536 ∨ (1887312 ≤ p.toNat ∧ p.toNat < 16768256) ∨
      16769472 ≤ p.toNat) :
    v.getMem p = (innerStart .sign (sk,m)).getMem p := by
  refine (carry h c p (by unfold Outside;omega) (by unfold outsideCopy;omega)).trans
    (a.memory p ?_ ?_ ?_ ?_)
  all_goals intro e;subst p;exact absurd hp (by decide)

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)


variable {sk : SecretKey} {m : Message} {o u v : MachineState} {xs : List Leaf}

theorem empty_flags (sk : SecretKey) (m : Message) : Signer.Init.Empty (innerStart .sign (sk,m)) := by
  have zero (p : Word) (lo : 128176 ≤ p.toNat) (hi : p.toNat < 339536) :
      (innerStart .sign (sk,m)).getByte p = 0 := by
    rw [MachineState.getByte,inner_gap,extractByte,show (0:Word) = 0#64 by rfl,BitVec.zero_ushiftRight]
    · rfl
    all_goals rw [alignToDword_toNat];omega
  constructor
  · intro i hi
    rw [excluded3,zero]
    · rfl
    all_goals rw [show (addr3 (BitVec.ofNat 64 i)).toNat = _ from Signer.tag3_nat hi];omega
  · intro i hi
    rw [excluded2,zero]
    · rfl
    all_goals rw [show (addr2 (BitVec.ofNat 64 i)).toNat = _ from Signer.tag2_nat hi];omega

theorem keep_precomputed (src : Sources o (skSeedOf sk)) (h : Complete o u xs) (c : AtSearch u v)
    (pair : S2769.VT × S2769.VT) :
    Signer.Init.Precomputed (skSeedOf sk) ⟨xs,pair⟩ v := by
  have a (q : Word) (hq : 16773168 ≤ q.toNat) :=
    (c.memory q (by unfold outsideCopy;omega)).trans (h.data.tables src q hq)
  have len := h.size
  refine ⟨a,(carry h c _ (by unfold Outside;decide) (by unfold outsideCopy;decide)).trans src.low,
    (carry h c _ (by unfold Outside;decide) (by unfold outsideCopy;decide)).trans src.high,h.size,
    ?_,fun i hi => (h.data.rows i (by omega)).shape.1,?_⟩
  · intro i hi
    have r := (h.data.rows i (by omega)).node
    rw [← c.copy i hi] at r
    have eq := FtsVerify.Triple.value r
    change _ = (v.getMem (Signer.TopLeaves.copySlot i)).toNat +
      ((v.getMem (Signer.TopLeaves.copySlot i+8#64)).toNat+0*2^64)*2^64 at eq
    rw [Nat.zero_mul,Nat.add_zero] at eq
    exact eq.symm
  · intro i hi k hk
    have r := h.data.rows i (by omega)
    have f := r.shape.2 k hk
    refine ⟨f.1,f.2,?_⟩
    exact points_keep hi r.points (fun q hq _ => c.memory q (by unfold outsideCopy;omega)) k hk

theorem leaves_at_search (h : Complete o u xs) (c : AtSearch u v) :
    SignerInsert.Leaves v (xs.map Leaf.node) := by
  refine leaves_keep h.data.leaves (by rw [List.length_map,h.size];decide) ?_
  intro q _ hi
  exact c.memory q (Or.inl hi)

end TopBatch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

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

/-! ## Physical guards for the next queue operation -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

structure Growth (s : MachineState) (pos : Pos) (l b n : ℕ) (lt rt : Tr)
    (a : Args) (es : List Search.Replay.Entry) (h : Half) (x : VT) (st : St) (g : ℕ) : Prop where
  site : Site l (.join b n lt rt) a
  empty : h.q = []
  pre : Search.Replay.Cursor b lt rt es true h
  state : Physical s pos l (.join b n lt rt) a (waiting es (reject h st))
  live : Search.Replay.Cursor b lt rt es true (accept b h x st)
  target : g = fresh a b lt rt h
  record : Record s (Search.Queue.selected a.t h) g x

variable {x : VT} {g : ℕ}

theorem Growth.value (d : Growth s pos l b n lt rt a es h x st g) :
    SignerInsert.Value s g x.val := d.record.value

theorem Growth.parity (d : Growth s pos l b n lt rt a es h x st g) :
    side (countOf h) = if h.xs.length = h.ys.length then 0 else 1 := by
  have lens := semanticLengths d.pre
  have := (d.site.first.room d.site.childIndices.1).limit
  have := (d.site.second.room d.site.childIndices.2).limit
  exact sideCount d.pre.order.balance (by omega)

theorem Growth.limits (d : Growth s pos l b n lt rt a es h x st g) :
    if h.xs.length = h.ys.length then h.xs.length < lt.cap else h.ys.length < rt.cap := by
  have lens := semanticLengths d.live
  unfold accept at lens
  split
  · next e =>
    rw [if_pos e] at lens
    simpa using lens.1
  · next e =>
    rw [if_neg e] at lens
    simpa using lens.2

theorem Growth.id (d : Growth s pos l b n lt rt a es h x st g) :
    0 < g ∧ g < 160000 := by
  have limits := d.limits
  obtain ⟨a₁,a₂,b₁,b₂,c,d'⟩ := d.site.first.room d.site.childIndices.1
  obtain ⟨a₃,a₄,b₃,b₄,e,k⟩ := d.site.second.room d.site.childIndices.2
  rw [d.target,fresh,leftBase,rightBase]
  split <;> split at limits <;> omega

theorem Growth.parent (d : Growth s pos l b n lt rt a es h x st g) :
    Local s l b n lt rt a h := by
  have local' : Local s l b n lt rt a (reject h st) := d.state.2.1
  unfold reject at local'
  split at local' <;> exact ⟨local'.count,⟨local'.tables.first,local'.tables.second⟩,
    ⟨local'.recorded.first,local'.recorded.second⟩,
    by
      obtain ⟨x,ids,m,links,off,bound,r⟩ := local'.cursor
      exact ⟨x,ids,m,links,off,bound,r⟩⟩


theorem Growth.recorded (d : Growth s pos l b n lt rt a es h x st g) :
    Records s a b lt rt (accept b h x st) := by
  have old := d.parent.recorded
  have recd := d.record
  rw [d.target,fresh,Search.Queue.selected] at recd
  rw [accept]
  split
  · next eq =>
    rw [if_pos eq,if_pos eq,Nat.add_zero] at recd
    exact ⟨old.first.push recd,old.second⟩
  · next ne =>
    rw [if_neg ne,if_neg ne] at recd
    exact ⟨old.first,old.second.push recd⟩

abbrev LoadedAt (s : MachineState) (a : Args) (b : ℕ) (lt rt : Tr) :=
  Geometry.Loaded s a.t (left a b).bid (right a b lt).bid (Search.Init.fan b)
    (leftBase a b lt) (rightBase a b lt rt) lt.cap rt.cap

theorem Growth.loaded (d : Growth s pos l b n lt rt a es h x st g)
    (same : Same s v z) : LoadedAt v a b lt rt := by
  have lrow := d.state.2.2.1.data.toStatic.move d.site.first.high same
  have rrow := d.state.2.2.2.data.toStatic.move d.site.second.high same
  exact ⟨Geometry.children d.site.layer d.site.atTree,lrow.bid,lrow.slots,
    rrow.bid,rrow.slots,lrow.base,rrow.base⟩

theorem Growth.tables (d : Growth s pos l b n lt rt a es h x st g)
    (same : Same s v (exceptRow a.t)) : Tables v l b lt rt a h :=
  d.parent.tables.move d.site (semanticLengths d.pre) same
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)

theorem Growth.special (d : Growth s pos l b n lt rt a es h x st g)
    (same : Same s v z) : a.t = 1 ∧ v.getMem 1891664 = 3#64 ↔ a.t = 1 ∧ l = 3 := by
  have level := (d.state.data.toStatic.move d.site.high same).coord.globals.1
  have := d.site.layer
  rw [level,BitVec.toNat_eq,addr,BitVec.toNat_ofNat,show (3#64).toNat = 3 from rfl];omega

theorem GeometryGuard (loaded : LoadedAt s a b lt rt)
    (tables : Tables s l b lt rt a h) (normal : ¬(a.t = 1 ∧ l = 3))
    (width : b ≤ 10) (count value : Word) :
    Slots s a.t (slot s (sub a.t count) value) (slot s (other a.t count) value)
      count value := by
  have left := tables.first
  have right := tables.second
  rw [Lane,if_neg normal] at left right
  obtain ⟨i,j,x,y⟩ := loaded.range value
  rw [Search.Init.fan,min_eq_left width] at j y
  obtain ⟨ltail,lhead⟩ := left.guard i j
  obtain ⟨rtail,rhead⟩ := right.guard x y
  have bound := side_lt count
  have e : side count = 0 ∨ side count = 1 := by omega
  apply loaded.ordinary
  · rw [sub]
    rcases e with e|e
    · rw [e,Nat.add_zero];exact ltail
    · rw [e];exact rtail
  · rw [other]
    rcases e with e|e
    · rw [e,Nat.sub_zero];exact rhead
    · rw [e,Nat.sub_self,Nat.add_zero];exact lhead

theorem localHeadBound (base b tag : ℕ) (xs : List VT) :
    localHead base (group b tag base xs) ≤ xs.length := by
  cases e : group b tag base xs with
  | nil => exact Nat.zero_le _
  | cons i ids =>
    have := group_range (show i ∈ group b tag base xs by rw [e];simp)
    rw [localHead];omega

theorem loadedBases (loaded : LoadedAt s a b lt rt) :
    baseId s (2*a.t) = leftBase a b lt ∧ baseId s (2*a.t+1) = rightBase a b lt rt := by
  have := loaded.left.last
  have := loaded.right.last
  constructor
  · rw [baseId,loaded.leftBase,addr,BitVec.toNat_ofNat];omega
  · rw [baseId,loaded.rightBase,addr,BitVec.toNat_ofNat];omega

theorem Growth.mask (d : Growth s pos l b n lt rt a es h x st g)
    (same : Same s v z) : (v.getMem (field a.t 1)).toNat = 2^b-1 ∧ b ≤ 19 := by
  have width := Geometry.width d.site.layer d.site.atTree
  have le : b ≤ 19 := by split at width <;> omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) le
  rw [(d.state.data.toStatic.move d.site.high same).mask,Search.Init.mask,
    addr,BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega),le⟩

def valueWord (s : MachineState) (g : ℕ) := s.getMem (addr (valueAt g))

theorem Growth.tag (d : Growth s pos l b n lt rt a es h x st g)
    (same : Same s v z) :
    (topTag v a.t (valueWord s g)).toNat = x.val.toNat % 2^b := by
  obtain ⟨mask,le⟩ := d.mask same
  rw [topTag,BitVec.toNat_and,mask,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,
    Geometry.storedMod d.value (by omega)]
  rfl

theorem Growth.compressed (d : Growth s pos l b n lt rt a es h x st g)
    (same : Same s v (exceptRow a.t)) (special : a.t = 1 ∧ l = 3)
    (zero : v.getMem (field a.t 8) = 0) :
    TopValid v a.t (countOf h) g (valueWord s g) := by
  have loaded := d.loaded same
  obtain ⟨low,high⟩ := loadedBases loaded
  obtain ⟨mask,le⟩ := d.mask same
  have bounds := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have first := (d.tables same).first
  have second := (d.tables same).second
  rw [Lane,if_pos special] at first second
  have cap := d.limits
  obtain ⟨left,right⟩ := semanticLengths d.pre
  have tag := d.tag same
  let j := x.val.toNat % 2^b
  have limit : j < 2^b := Nat.mod_lt _ (Nat.two_pow_pos b)
  refine (loaded.top (count:=countOf h) (value:=valueWord s g) (g:=g)
    (by omega) zero ?_ ?_ ?_).2.2
  · rw [d.target,fresh,sub,d.parity]
    split
    · rw [Nat.add_zero,low];omega
    · rw [high];omega
  · rw [d.target,fresh,sub,Geometry.selectedBound,d.parity]
    split
    · next eq => rw [if_pos eq] at cap;rw [Nat.add_zero,low,if_pos rfl];omega
    · next ne => rw [if_neg ne] at cap;rw [high,if_neg (by decide : (1:ℕ) ≠ 0)];omega
  · rw [pick,tag,Geometry.oppositeBound,d.parity]
    split
    · rw [Nat.sub_zero,if_pos rfl,second j limit]
      have := localHeadBound (rightBase a b lt rt) b j h.ys
      unfold rightBase at this;omega
    · rw [Nat.sub_self,if_neg (by decide : (1:ℕ) ≠ 0),first j limit]
      have := localHeadBound (leftBase a b lt) b j h.xs
      unfold leftBase at this;omega

theorem Growth.safe (d : Growth s pos l b n lt rt a es h x st g) :
    SafeChild s a.t (countOf h) g := by
  intro _
  refine ⟨d.id.2,d.parent.count,?_⟩
  have same := cellPost (s:=s) (v:=post s a.t (countOf h) g)
    (g:=g) (count:=countOf h) d.site.high rfl
  unfold guardFor
  split
  · next special =>
    apply d.compressed same ((d.special same).mp special)
    have six := tree_valid d.site.high (f:=6) (by decide)
    have eight := tree_valid d.site.high (f:=8) (by decide)
    have nine := tree_valid d.site.high (f:=9) (by decide)
    rw [post_mem,if_neg (by
      rw [BitVec.toNat_eq,field,field,six.1.nat,eight.1.nat];unfold treeAt;omega),
      if_neg (by
      rw [BitVec.toNat_eq,field,field,eight.1.nat,nine.1.nat];unfold treeAt;omega)]
    exact d.parent.cursor.zero d.empty
  · next normal =>
    have ne := mt (d.special same).mpr normal
    have width := Geometry.width d.site.layer d.site.atTree
    rw [if_neg ne] at width
    exact GeometryGuard (d.loaded same) (d.tables same) ne width _ _

theorem responseSafe {w : MachineState} {r : ResultState}
    (site : Site l (.join b n lt rt) a)
    (live : LiveAt s pos l xs b n lt rt a es t h u)
    (empty : h.q = [])
    (zero : r.1 = none → g = 0)
    (post : Response s pos l xs b n lt rt a es t h u w g r) :
    SafeChild w a.t (countOf h) g := by
  rcases r with ⟨_ | x,st⟩
  · exact fun ne => (ne (zero rfl)).elim
  · obtain ⟨_,_,_,state,_,cur,target,value⟩ := post
    exact Growth.safe (x:=x) (st:=st) ⟨site,empty,live.cursor,state,cur,target,value⟩

theorem prepareChild (site : Site l (.join b n lt rt) a)
    (len : es.length ≤ n)
    (leftChild : Realized pos l xs lt (left a b)) (rightChild : Realized pos l xs rt (right a b lt))
    (live : LiveAt s pos l xs b n lt rt a es t h u)
    (empty : h.q = []) (room : Headroom sp a.k) (m : v.mem = u.mem) :
    ChooseChild u v sp a.t a.k a.i h (Prepared pos l xs lt) (Prepared pos l xs rt)
      (Response s pos l xs b n lt rt a es t) := by
  have child := room.child live.state.data.coord.positive
  have buffer := live.buffer.move site.layer (Same.ofMem (z:=zone lt a) m)
    (by unfold MachineState.getMem;rw [m])
  rw [ChooseChild]
  by_cases eq : h.xs.length = h.ys.length
  · rw [if_pos eq,ReadyChild,(live.counts site).rewrite,if_pos eq]
    have first := site.first.room site.childIndices.1
    refine ⟨leftBase a b lt,Extension v pos l lt (left a b) h.l,by
      unfold leftBase;have := first.first;omega,?_,?_⟩
    · exact leftChild v _ _ child buffer
        (live.children.2.1.copy site.first live.cursor.left (.ofMem m)) live.cursor.left
    · intro w r del out
      have changed := respondLeft site len live empty eq m room del out
      exact ⟨responseSafe site live empty (fun e => by rw [e];rfl) changed,changed⟩
  · rw [if_neg eq,ReadyChild,(live.counts site).rewrite,if_neg eq]
    have second := site.second.room site.childIndices.2
    refine ⟨rightBase a b lt rt,Extension v pos l rt (right a b lt) h.r,by
      unfold rightBase;have := second.first;omega,?_,?_⟩
    · exact rightChild v _ _ child buffer
        (live.children.2.2.copy site.second live.cursor.right (.ofMem m)) live.cursor.right
    · intro w r del out
      have changed := respondRight site len live empty eq m room del out
      exact ⟨responseSafe site live empty (fun e => by rw [e];rfl) changed,changed⟩

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.TopBatch

theorem native_leaf_spec : StrongLeafSpec :=
  fun h => Signer.LeafBuild.leaf_spec_layout h

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.TopBatch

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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)


structure SearchState (sk : SecretKey) (m : Message) (xs : List Leaf) (s : MachineState) : Prop where
  entry : Entry s 3
  ret : s.getReg .x1 = 0x10e0
  fp : s.getReg .x8 = 16773152
  frame : Native.Frame .sign s
  tree : s.getMem (addr (364528+8*3)) = addr (HT.tree origin 3)
  top : TopEmpty s
  flags : Signer.Init.Empty s
  leaves : SignerInsert.Leaves s (xs.map Leaf.node)
  length : xs.length = 412
  pre : ∀ pair, Signer.Init.Precomputed (skSeedOf sk) ⟨xs,pair⟩ s
  key : KeyIntact s sk
  msg : Scan.message s m

theorem at_search {sk : SecretKey} {m : Message} {o u v : MachineState} {xs : List Leaf}
    (a : Prepared (innerStart .sign (sk,m)) o)
    (src : Sources o (skSeedOf sk)) (h : Complete o u xs) (c : AtSearch u v) :
    SearchState sk m xs v := by
  have init := (Native.setup_steps .sign (sk,m)).2
  have prev := back a h c
  have tb : TablesOK v := fun q hq =>
    (prev q (by omega)).trans (inner_tables sk m q hq)
  have keep := h.data.keep
  refine ⟨⟨c.pc,c.sp,c.layer,tb⟩,c.ret.trans ((keep _ (by unfold Outside;decide)).trans
      (a.savedLink.trans init.2.1)),c.fp.trans ((keep _ (by unfold Outside;decide)).trans
      (a.savedFP.trans init.2.2.1)),⟨c.sp,(prev _ (by decide)).trans init.2.2.2.2⟩,?_,
    top_preserve (inner_top sk m) (fun q l r => prev q (by omega)),
    (empty_flags sk m).keep (fun q l r => prev q (by omega)),leaves_at_search h c,h.size,
    keep_precomputed src h c,?_,?_⟩
  · exact (carry h c _ (by unfold Outside;decide) (by unfold outsideCopy;decide)).trans src.tree
  · rw [KeyIntact,prev _ (by decide),prev _ (by decide)]
    exact key_intact sk m
  · rw [Scan.message,prev _ (by decide),prev _ (by decide),prev _ (by decide),prev _ (by decide)]
    exact sign_message sk m

def preparationCost := 13 + allCost + 2897

theorem prepare_search (hc : Signer.TopCallees.CoeffSpec) (hb : StrongLeafSpec)
    (sk : SecretKey) (m : Message) :
    Within signImage (innerStart .sign (sk,m)) (leavesM (skSeedOf sk) origin 3 [])
      preparationCost (fun s xs => SearchState sk m xs s) := by
  obtain ⟨o,st,a,h,src⟩ := prepare sk m
  refine (Within.prefix_steps st (makeLeaves hc hb src h) le_rfl le_rfl).suffix_steps ?_
  intro u xs hu
  obtain ⟨v,sv,c⟩ := Signer.TopLeaves.copy_to_search hu.pc hu.sp
  exact ⟨v,_,_,sv,le_rfl,le_rfl,at_search a src hu c⟩

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)

/-- 2 instructions, 2 ordinary cycles. -/
def mTestCode : List (BitVec 32) := [
  0x0005059b#32, 0x56058663#32]

shrincs_block mTestRun := symRun {noAlias := true} mTestCode 0x26ec#64 2

theorem mTest_at : CodeAt signImage 0x26ec#64 mTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 21 instructions, 21 ordinary cycles. -/
def mHitCode : List (BitVec 32) := [
  0xfff00593#32, 0x0205da93#32, 0x00010b37#32, 0xfffb0b1b#32, 0x00affbb7#32,
  0x001cec37#32, 0x00300c93#32, 0x00323d37#32, 0xd90d0d13#32, 0x00058337#32,
  0x62030313#32, 0x000593b7#32, 0xff038393#32, 0x00fff9b7#32, 0x30098993#32,
  0x00286e37#32, 0x180e0e13#32, 0xf3543423#32, 0xd50c3483#32, 0xd8abbc23#32,
  0x57948e63#32]

shrincs_block mHitRun := symRun {noAlias := true} mHitCode 0x26f4#64 21

theorem mHit_at : CodeAt signImage 0x26f4#64 mHitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def mYesCode : List (BitVec 32) := [
  0xffd48493#32, 0x0014b513#32, 0x0080006f#32]

shrincs_block mYesRun := symRun {noAlias := true} mYesCode 0x2cc0#64 3

theorem mYes_at : CodeAt signImage 0x2cc0#64 mYesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def mMissCode : List (BitVec 32) := [
  0x00200513#32, 0xf3043583#32, 0x02b56463#32]

shrincs_block mMissRun := symRun {noAlias := true} mMissCode 0x2c5c#64 3

theorem mMiss_at : CodeAt signImage 0x2c5c#64 mMissCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def mBatchCode : List (BitVec 32) := [
  0x0a093503#32, 0x00150593#32, 0x0015d593#32, 0x00322637#32, 0x58b63023#32,
  0x00155513#32, 0x003225b7#32, 0x58a5b423#32, 0x00100513#32, 0x00001097#32,
  0x2bc080e7#32]

shrincs_block mBatchRun := symRun {noAlias := true} mBatchCode 0x2c8c#64 11

theorem mBatch_at : CodeAt signImage 0x2c8c#64 mBatchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def mBackCode : List (BitVec 32) := [
  0x00a02533#32, 0x0140006f#32]

shrincs_block mBackRun := symRun {noAlias := true} mBackCode 0x2cb8#64 2

theorem mBack_at : CodeAt signImage 0x2cb8#64 mBackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure AfterFill (s u : MachineState) : Prop where
  pc : u.pc = 0x26ec
  sp : u.getReg .x2 = spAt 3 0
  fp : u.getReg .x8 = callerSP 3
  reg : u.getReg .x18 = 2531704
  level : u.getMem 1891664 = 3
  localLevel : u.getMem (searchSlot 3 2) = 3
  saved : TreeInit.Saved s u 3
  outer : Outer s u 3

def actual (u : MachineState) := (u.getReg .x10).toNat % 2^32
def tested (u : MachineState) := mTestRun.res.toState u

theorem signed_eq_zero (w : BitVec 32) : w.signExtend 64 = 0#64 ↔ w = 0 := by
  constructor
  · intro h
    have he := congrArg BitVec.toNat h
    have hw := w.isLt
    rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),
      show (0#64).toNat = 0 from rfl] at he
    apply BitVec.eq_of_toNat_eq
    change w.toNat = 0
    omega
  · intro h;rw [h];rfl

theorem test_root {s u : MachineState} (h : AfterFill s u) :
    Steps signImage u 2 2 (tested u) ∧
    (tested u).pc = if actual u = 0 then 0x2c5c else 0x26f4 := by
  refine ⟨symRun_sound mTestRun mTest_at _ h.pc (by trivial),?_⟩
  have eq (x : Word) : (wordResult WordOp.add (x.truncate 32) (BitVec.truncate 32 0#64)).signExtend 64 =
      0#64 ↔ x.toNat % 2^32 = 0 := by
    rw [signed_eq_zero]
    change x.truncate 32 + 0#32 = 0 ↔ _
    rw [BitVec.add_zero,BitVec.toNat_eq,BitVec.truncate,BitVec.toNat_setWidth]
    rfl
  simp only [tested,Result.toState,SymState.toState_pc,mTestRun.res,E.eval,BinOp.eval,
    CmpOp.eval,beq_iff_eq,actual,eq]
  rfl

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)


def hitState (u : MachineState) := mHitRun.res.toState (tested u)
def winner (u : MachineState) := mYesRun.res.toState (hitState u)

theorem hit_mem {s u : MachineState} (h : AfterFill s u) (q : Word) :
    (winner u).getMem q = if q = 11529624 then u.getReg .x10 else
      if q = searchSlot 3 1 then 4294967295 else u.getMem q := by
  simp only [winner,hitState,tested,Result.toState,SymState.toState_getMem,mYesRun.res,mHitRun.res,
    mTestRun.res,SymState.toState_getReg,RegFile.get,memEval,Addr.eval,E.eval,BinOp.eval,h.fp]
  rfl

theorem hit_run {s u : MachineState} (h : AfterFill s u) (yes : actual u ≠ 0) :
    Steps signImage u 26 26 (winner u) ∧ (winner u).pc = 0x2cd0 ∧
      (winner u).getReg .x10 = 1 ∧ (winner u).getReg .x2 = spAt 3 0 := by
  have test := test_root h
  have pc := test.2.trans (if_neg yes)
  have ho : mHitRun.res.obligs (tested u) := by
    have fp : (tested u).getReg .x8 = callerSP 3 := h.fp
    simp only [Result.obligs,mHitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
    repeat' apply And.intro
    all_goals decide
  have run := symRun_sound mHitRun mHit_at _ pc ho
  have lvl : (tested u).getMem 1891664#64 = 3#64 := h.level
  have branch : (hitState u).pc = 0x2cc0 := by
    simp only [hitState,Result.toState,SymState.toState_pc,mHitRun.res,E.eval,CmpOp.eval,lvl]
    rfl
  have tailRun := symRun_sound mYesRun mYes_at _ branch (by trivial)
  refine ⟨(test.1.trans run).trans tailRun,rfl,?_,h.sp⟩
  simp only [winner,hitState,Result.toState,SymState.toState_getReg,mYesRun.res,mHitRun.res,
    RegFile.get,E.eval,BinOp.eval,CmpOp.eval,lvl]
  rfl

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)


variable {sk : SecretKey} {m : Message} {s u v : MachineState} {xs : List Leaf}

structure Restored (s v : MachineState) : Prop where
  pc : v.pc = 0x2cd0
  sp : v.getReg .x2 = spAt 3 0
  saved : TreeInit.Saved s v 3
  outer : Outer s v 3

theorem winner_result (h : AfterFill s u) (yes : actual u ≠ 0) :
    Steps signImage u 26 26 (winner u) ∧ Restored s (winner u) ∧
      (winner u).getReg .x10 = 1 ∧ (winner u).getMem 11529624 = u.getReg .x10 := by
  obtain ⟨st,pc,res,sp⟩ := hit_run h yes
  have keep (q : Word) (ne : q ≠ 11529624) (ns : q ≠ searchSlot 3 1) :
      (winner u).getMem q = u.getMem q := by rw [hit_mem h,if_neg ne,if_neg ns]
  refine ⟨st,⟨pc,sp,?_,?_⟩,res,by rw [hit_mem h,if_pos rfl]⟩
  · intro j hj lo
    refine (keep _ ?_ ?_).trans (h.saved j hj lo)
    · rw [ne_eq,BitVec.toNat_eq,frame_nat 3 (by omega),show (11529624:Word).toNat = 11529624 by rfl]
      change 16769248+8*j ≠ _;omega
    · rw [ne_eq,BitVec.toNat_eq,frame_nat 3 (by omega),frame_nat 3 (by decide)]
      omega
  · intro q hq
    refine (keep _ ?_ ?_).trans (h.outer q hq)
    all_goals intro e;subst q;exact absurd hq (by decide)

theorem SearchState.exit (h : SearchState sk m xs s) (f : Restored s v) :
    Steps signImage v 15 15 (onReturn v) ∧ (onReturn v).pc = 0x10e0 ∧
      Native.Frame .sign (onReturn v) ∧ (onReturn v).getReg .x8 = 16773152 ∧
      (onReturn v).getReg .x10 = v.getReg .x10 ∧ Outer s (onReturn v) 3 := by
  obtain ⟨st,z,mm⟩ := return_steps h.entry f.saved f.pc f.sp (by rw [h.ret];rfl)
  have out : Outer s (onReturn v) 3 := fun q a => (mm _).trans (f.outer q a)
  exact ⟨st,z.pc.trans h.ret,⟨z.sp.trans h.frame.1,(out _ (by decide)).trans h.frame.2⟩,
    (z.saved 26 (by decide) (by decide)).trans h.fp,z.result,out⟩

theorem SearchState.data (h : SearchState sk m xs s) (pair : VT × VT) (outer : Outer s v 3)
    (fp : v.getReg .x8 = 16773152) (paths : Signer.Init.Trails v ⟨xs,pair⟩) :
    Signer.Init.TopData sk m ⟨xs,pair⟩ v := by
  refine ⟨fp,(h.pre pair).keep (fun q _ b => outer q (by rw [show stackAt 3 0 = 16769248 by rfl];omega)),?_,?_,
    h.flags.keep (fun q _ r => outer q (.inl (by omega))),paths⟩
  · rw [outer _ (by decide),outer _ (by decide)]
    exact h.key
  · rw [Scan.message,outer _ (by decide),outer _ (by decide),outer _ (by decide),outer _ (by decide)]
    exact h.msg

end TopBatch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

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

/-! ## Remaining data obligation after a successful child -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w : MachineState} {g : ℕ} {x : VT}

theorem noPair (site : Site l (.join b n lt rt) a) (cap : es.length ≤ n)
    (writes : Writes s u (.join b n lt rt) a)
    (tracked : Tracked u a (.join b n lt rt) es t)
    (state : Physical u pos l (.join b n lt rt) a (waiting es h))
    (twin : Twin s u h)
    (cur : Search.Replay.Cursor b lt rt es false h)
    (empty : h.q = []) (m : f.mem = u.mem) (ret : Returned v f 0) :
    FilledAt s pos l b n lt rt a es t f (false,h) := by
  have well : Search.Replay.Well (.join b n lt rt) false (waiting es h) := by
    rw [waiting,Search.Replay.Well];exact ⟨cap,cur.order,cur.x,cur.y,cur.left,cur.right⟩
  exact ⟨writes.trans (.ofMem m),twin.copy (dirtyEq (by unfold MachineState.getMem;rw [m])),
    fun p => rep_mem (tracked p) m,
    fun _ => state.copy site well (.ofMem m),cur,
    by change (f.getReg .x10).toNat % 2^32 = 0;rw [ret.result];rfl,by simp [empty]⟩

def Accepts (pos : Pos) (l : ℕ) (xs : List Node) :=
  ∀ s w v b n lt rt a (es : List Search.Replay.Entry) t h x st g, Site l (.join b n lt rt) a → es.length ≤ n →
    Writes s w (.join b n lt rt) a → Buffer w l xs → Tracked w a (.join b n lt rt) es t →
    (dirty w = 0 ↔ dirty s = 0) → Growth w pos l b n lt rt a es h x st g → ∀ p : MachineState, p.mem = (post w a.t (countOf h) g).mem →
    AfterWrite v w a.t (accept b h x st)
      (nextStep p a.t (countOf h) g (valueWord w g))
      (LiveAt s pos l xs b n lt rt a es t)
      (FilledAt s pos l b n lt rt a es t)

theorem loopFromStep (step : Accepts pos l xs) : LoopProof pos l xs := by
  intro a b n lt rt site lhs rhs s v sp es t room cap
  have chosen := Geometry.children site.layer site.atTree
  refine ⟨Response s pos l xs b n lt rt a es t,
    chosen.hi,by have := room.low;omega,?_,?_,?_,?_,?_⟩
  · exact fun _ _ live _ => live.counts site
  · intro h u live empty _ f m ret
    exact noPair site cap live.writes live.tracked live.state (.live live.cursor live.twin) live.cursor.stop empty m ret
  · exact fun _ _ _ live empty _ m => prepareChild site cap lhs rhs live empty room m
  · intro h u w st live empty response f m ret
    obtain ⟨writes,_,tracked,state,twin,cur⟩ := response
    exact noPair site cap writes tracked state twin cur (by rw [reject];split <;> exact empty) m ret
  · intro h u w g x st live empty response _ p m
    obtain ⟨writes,buf,track,state,twin,cur,index,value⟩ := response
    exact step s w v b n lt rt a es t h x st g site cap writes buf track (twin.saved cur)
      ⟨site,empty,live.cursor,state,cur,index,value⟩ p m

end Model

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.SignerFill

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Contest
open ShrincsGolfCandidate.S2795 (skSeedOf)

/-- Native top-layer precomputation through the tail call to search. -/
theorem native_preparation (sk : SecretKey) (m : Message) :
    KeyRoot.Within signImage (innerStart .sign (sk,m)) (leavesM (skSeedOf sk) KeyRoot.origin 3 [])
      preparationCost (fun s xs => SearchState sk m xs s) :=
  prepare_search Signer.CoeffSeed.coeff_spec native_leaf_spec sk m

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.TopBatch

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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)


def missed (u : MachineState) := mMissRun.res.toState (tested u)
def batching (u : MachineState) := mBatchRun.res.toState (missed u)

structure Fallback (s u : MachineState) : Prop where
  pc : u.pc = 0x3f6c
  ret : u.getReg .x1 = 0x2cb8
  sp : u.getReg .x2 = spAt 3 0
  root : u.getReg .x10 = 1
  saved : TreeInit.Saved s u 3
  outer : Outer s u 3

theorem miss_start {s u : MachineState} (h : AfterFill s u) (no : actual u = 0) :
    Steps signImage u 5 5 (missed u) ∧ (missed u).pc = 0x2c8c ∧
      (missed u).getReg .x18 = 2531704 := by
  have test := test_root h
  have fp : (tested u).getReg .x8 = callerSP 3 := h.fp
  have ho : mMissRun.res.obligs (tested u) := by
    simp only [Result.obligs,mMissRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp]
    decide
  have pc := test.2.trans (if_pos no)
  have lvl : (tested u).getMem (callerSP 3+18446744073709551408#64) = 3#64 := h.localLevel
  refine ⟨test.1.trans (symRun_sound mMissRun mMiss_at _ pc ho),?_,h.reg⟩
  simp only [missed,Result.toState,SymState.toState_pc,mMissRun.res,E.eval,BinOp.eval,CmpOp.eval,fp,lvl]
  rfl

theorem batch_mem {s u : MachineState} (_h : AfterFill s u) (q : Word)
    (a : q ≠ 3286400) (b : q ≠ 3286408) : (batching u).getMem q = u.getMem q := by
  simp only [batching,Result.toState,SymState.toState_getMem,mBatchRun.res,memEval,Addr.eval,E.eval,
    show (3286400#64) = (3286400:Word) by rfl,show (3286408#64) = (3286408:Word) by rfl,
    if_neg a,if_neg b]
  rfl

theorem miss_run {s u : MachineState} (h : AfterFill s u) (no : actual u = 0) :
    Steps signImage u 16 16 (batching u) ∧ Fallback s (batching u) := by
  obtain ⟨st,pc,table⟩ := miss_start h no
  have ho : mBatchRun.res.obligs (missed u) := by
    simp only [Result.obligs,mBatchRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,table]
    all_goals decide
  refine ⟨st.trans (symRun_sound mBatchRun mBatch_at _ pc ho),rfl,rfl,h.sp,rfl,?_,?_⟩
  · intro j lo hi
    refine (batch_mem h _ ?_ ?_).trans (h.saved j lo hi)
    all_goals rw [ne_eq,BitVec.toNat_eq,frame_nat 3 (by omega)]
    all_goals simp only [show stackAt 3 0 = 16769248 by rfl, show (3286400:Word).toNat = 3286400 by rfl, show (3286408:Word).toNat = 3286408 by rfl]
    all_goals omega
  · intro q hq
    refine (batch_mem h q ?_ ?_).trans (h.outer q hq)
    all_goals intro e;subst q;exact absurd hq (by decide)

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)


variable {sk : SecretKey} {m : Message} {s u v : MachineState} {xs : List Leaf}

def outcome (sk : SecretKey) (m : Message) (xs : List Leaf) (v : MachineState)
    (p : Option (VT × VT)) :=
  Signer.TopResult (Signer.Init.TopData sk m) v (p.map (Contest.Top.mk xs))

def batchPost (s : MachineState) (xs : List Leaf) (v : MachineState) (p : Option (VT × VT)) :=
  v.pc = 0x2cb8 ∧ v.getReg .x2 = spAt 3 0 ∧ TreeInit.Saved s v 3 ∧ Outer s v 3 ∧
    match p with
    | none => v.getReg .x10 = 0
    | some pair => v.getReg .x10 = 1 ∧ Signer.Init.Trails v ⟨xs,pair⟩

def backState (v : MachineState) := mBackRun.res.toState v

theorem batch_finish (h : SearchState sk m xs s) {p : Option (VT × VT)} (r : batchPost s xs v p) :
    Steps signImage v 17 17 (onReturn (backState v)) ∧ outcome sk m xs (onReturn (backState v)) p := by
  obtain ⟨pc,sp,save,out,ans⟩ := r
  have st := symRun_sound mBackRun mBack_at _ pc (by trivial)
  have ret : Restored s (backState v) := ⟨rfl,sp,save,out⟩
  obtain ⟨ss,pp,ff,fp,rr,mm⟩ := h.exit ret
  refine ⟨st.trans ss,pp,ff,?_⟩
  cases p with
  | none =>
    change (onReturn (backState v)).getReg .x10 = 0
    change v.getReg .x10 = 0 at ans
    rw [rr]
    simp only [backState,Result.toState,SymState.toState_getReg,mBackRun.res,RegFile.get,E.eval,BinOp.eval,ans]
    rfl
  | some pair =>
    obtain ⟨ans,paths⟩ := ans
    refine ⟨?_,h.data pair mm fp (paths.keep (by intro q _;rfl))⟩
    rw [rr]
    simp only [backState,Result.toState,SymState.toState_getReg,mBackRun.res,RegFile.get,E.eval,BinOp.eval,ans]
    decide

theorem hit_finish (h : SearchState sk m xs s) (f : AfterFill s u) (yes : actual u ≠ 0)
    {pair : VT × VT} (paths : Signer.Init.Trails (winner u) ⟨xs,pair⟩) :
    Steps signImage u 41 41 (onReturn (winner u)) ∧
    outcome sk m xs (onReturn (winner u)) (some pair) := by
  obtain ⟨st,z,a,_⟩ := winner_result f yes
  obtain ⟨ss,pp,ff,fp,rr,mm⟩ := h.exit z
  exact ⟨st.trans ss,pp,ff,by rw [rr,a];decide,h.data pair mm fp (paths.keep (by intro q _;rfl))⟩

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)
open KeyRoot.Search (lazyTop batchTop subTree split_top root_shape)
open SignerFill.Model (LoopProof FilledAt Ended Done Buffer Ranges Headroom rootFill)


def rootEffect (a : MachineState) :=
  FilledAt a origin 3 19 1 (subTree 0) (subTree 1) (Alloc.start 3) [] .nil

def rootCost := 73 + SignerFill.Model.total (subTree 0) + SignerFill.Model.total (subTree 1)

structure Filled (s u : MachineState) (z : Bool × Half) : Prop where
  control : AfterFill s u
  data : ∃ a, AtFill s a 3 ∧ rootEffect a u z

theorem filled_state {s a u : MachineState} {z : Bool × Half} {r : ℕ} (h : AtFill s a 3)
    (ret : Ended a (fillSP 3) (Done (subTree 0) (subTree 1) (rootEffect a)) u z r) :
    Filled s u z := by
  have data := ret.post.1
  have g := data.writes.pins (by change ¬ Below 1 0;intro h;have := h.le;omega)
  have m (q : Word) (hq : 16769248 ≤ q.toNat) := ret.keep q hq
  have pc := ret.pc
  rw [h.ret] at pc
  refine ⟨⟨pc,(ret.regs _ (by decide)).trans h.sp,(ret.regs _ (by decide)).trans h.fp,
    (ret.regs _ (by decide)).trans h.table,(g _ (.inl (by decide))).trans h.level,
    (m _ (by decide)).trans h.localLevel,?_,?_⟩,a,h,data⟩
  · intro j lo hi
    exact (m _ (by rw [frame_nat 3 (by omega)];change 16769248 ≤ 16769248+8*j;omega)).trans
      (h.saved j lo hi)
  · intro q hq
    refine Eq.trans ?_ (h.outer q hq)
    rcases hq with l|r
    · exact g _ (.inl (by omega))
    · exact m _ (by change 16769472 ≤ q.toNat at r;omega)

theorem run_fill {sk : SecretKey} {m : Message} {xs : List Leaf} {s : MachineState}
    (h : SearchState sk m xs s)
    (laws : LoopProof origin 3 (xs.map Leaf.node)) :
    Within signImage s (lazyTop xs) (245065 + rootCost) (Filled s) := by
  obtain ⟨a,k,st,le,v⟩ := root_ready (pos:=origin) h.entry (by decide) h.tree (fun _ => h.top)
    h.leaves (by rw [List.length_map,h.length];rfl)
  have init := v.frame.initial (pos:=origin) (by decide) h.tree (fun _ => h.top)
  have buf : Buffer a 3 (xs.map Leaf.node) := ⟨v.length,v.leaves,v.tables.readDepth (by decide)⟩
  have room : Headroom (fillSP 3) (ht 3) := ⟨by decide,by decide⟩
  have run := rootFill root_shape init v.paths buf room v.request laws
  exact Within.prefix_steps st (run.finish (fun _ _ _ e => filled_state v.frame e)) le le

end TopBatch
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
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)
open KeyRoot.Search (lazyTop batchTop subTree split_top root_shape)
open SignerFill.Model (LoopProof FilledAt Ended Done Buffer Ranges Headroom rootFill)


variable {sk : SecretKey} {m : Message} {xs : List Leaf} {s u : MachineState}

def PathSpec (sk : SecretKey) (m : Message) : Prop :=
  ∀ {s u xs} {z : Bool × Half} {pair : VT × VT} {qs : List (VT × VT)},
    SearchState sk m xs s → Filled s u z → z.2.q = pair::qs →
      Signer.Init.Trails (winner u) ⟨xs,pair⟩

def BatchSpec (sk : SecretKey) (m : Message) (d : ℕ) : Prop :=
  ∀ {s u xs} {z : Bool × Half}, SearchState sk m xs s → Filled s u z → z.2.q = [] →
    Fallback s (batching u) →
      Within signImage (batching u) (batchTop xs z.2) d (batchPost s xs)

theorem Filled.none {z : Bool × Half} (h : Filled s u z) (q : z.2.q = []) :
    actual u = 0 := by
  obtain ⟨_,_,f⟩ := h.data
  have b := f.result
  simp only [SignerFill.Model.advertised,q] at b
  cases e : z.1 <;> rw [e] at b <;> exact b

theorem Filled.some {z : Bool × Half} {p : VT × VT} {qs : List (VT × VT)}
    (h : Filled s u z) (q : z.2.q = p::qs) : actual u ≠ 0 := by
  obtain ⟨_,_,f⟩ := h.data
  have b := f.result
  have e := f.status.mpr (by rw [q];simp)
  obtain ⟨x,y⟩ := p
  simp only [SignerFill.Model.advertised,e,q] at b
  obtain ⟨a,_,pos,_,_,eq,_⟩ := b
  exact ne_of_eq_of_ne eq (Nat.ne_of_gt pos)

theorem dispatch {d : ℕ} (path : PathSpec sk m) (batch : BatchSpec sk m d)
    {z : Bool × Half} (h : SearchState sk m xs s) (f : Filled s u z) :
    Within signImage u (KeyRoot.Search.resume xs z) (41+d) (outcome sk m xs) := by
  unfold KeyRoot.Search.resume
  cases q : z.2.q with
  | nil =>
    obtain ⟨st,a⟩ := miss_run f.control (f.none q)
    have b := batch h f q a
    have r := (Within.prefix_steps st b le_rfl le_rfl).suffix_steps (e:=17) (Q:=outcome sk m xs)
      (by
        intro v p hp
        obtain ⟨ss,zr⟩ := batch_finish h hp
        exact ⟨_,_,_,ss,le_rfl,le_rfl,zr⟩)
    exact r.weaken (by omega) (fun _ _ h' => h')
  | cons p qs =>
    obtain ⟨st,r⟩ := hit_finish h f.control (f.some q) (path h f q)
    exact (Within.prefix_steps st (Within.ret (P:=outcome sk m xs) _ r) le_rfl le_rfl).weaken
      (by omega) (fun _ _ h' => h')

def topCost (d : ℕ) := preparationCost + (245065 + rootCost + (41+d))

theorem close_top {d : ℕ} (hc : Signer.TopCallees.CoeffSpec) (hb : StrongLeafSpec)
    (laws : ∀ xs : List Leaf, xs.length = 412 → LoopProof origin 3 (xs.map Leaf.node))
    (path : PathSpec sk m) (batch : BatchSpec sk m d) :
    Signer.TopSpec (Signer.Init.TopData sk m) sk m (topCost d) := by
  have search (s : MachineState) (xs : List Leaf) (h : SearchState sk m xs s) :
      Within signImage s (KeyRoot.asTop xs <$> KeyRoot.findTop xs) (245065+rootCost+(41+d))
        (Signer.TopResult (Signer.Init.TopData sk m)) := by
    rw [split_top]
    have run := (run_fill h (laws xs h.length)).bind (f:=KeyRoot.Search.resume xs)
      (Q:=outcome sk m xs) (fun _ _ f => dispatch path batch h f)
    exact run.map _ (fun _ _ e => e)
  have st := (prepare_search hc hb sk m).bind
    (f:=fun xs => KeyRoot.asTop xs <$> KeyRoot.findTop xs)
    (Q:=Signer.TopResult (Signer.Init.TopData sk m)) search
  simp only [map_eq_bind_pure_comp] at st
  rw [Signer.TopSpec,makeTopM]
  exact st

end TopBatch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)

/-- 15 instructions, 15 ordinary cycles. -/
def bPushCode : List (BitVec 32) := [
  0xf2010113#32, 0x0c113c23#32, 0x0c813823#32, 0x0c913423#32, 0x0d213023#32,
  0x0b313c23#32, 0x0b413823#32, 0x0b513423#32, 0x0b613023#32, 0x09713c23#32,
  0x09813823#32, 0x09913423#32, 0x09a13023#32, 0x07b13c23#32, 0x0e010413#32]

shrincs_block bPushRun := symRun {noAlias := true} bPushCode 0x3f6c#64 15

theorem bPush_at : CodeAt signImage 0x3f6c#64 bPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def bPopCode : List (BitVec 32) := [
  0x0d813083#32, 0x0d013403#32, 0x0c813483#32, 0x0c013903#32, 0x0b813983#32,
  0x0b013a03#32, 0x0a813a83#32, 0x0a013b03#32, 0x09813b83#32, 0x09013c03#32,
  0x08813c83#32, 0x08013d03#32, 0x07813d83#32, 0x0e010113#32, 0x00008067#32]

shrincs_block bPopRun := symRun {noAlias := true} bPopCode 0x477c#64 15

theorem bPop_at : CodeAt signImage 0x477c#64 bPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- The three call sites of the batch routine. -/
def Link (a : Word) : Prop := a = 0x2cb8 ∨ a = 0x3fe8 ∨ a = 0x3ff4

def savedReg : ℕ → Reg
  | 15 => .x27
  | 16 => .x26
  | 17 => .x25
  | 18 => .x24
  | 19 => .x23
  | 20 => .x22
  | 21 => .x21
  | 22 => .x20
  | 23 => .x19
  | 24 => .x18
  | 25 => .x9
  | 26 => .x8
  | _ => .x1

/-- The stack slots above the local variables hold the caller's saved registers. -/
def Saved (s u : MachineState) (p : Word) : Prop :=
  ∀ j, 15 ≤ j → j < 28 → u.getMem (cell p j) = s.getReg (savedReg j)

theorem Saved.move {s u v : MachineState} {p : Word} (h : Saved s u p) (hr : room p 28)
    (hm : ∀ q : Word, p.toNat + 120 ≤ q.toNat → v.getMem q = u.getMem q) :
    Saved s v p := by
  intro j hj hk
  rw [hm _ (by rw [cell_nat hr hk.le];omega)]
  exact h j hj hk

private theorem saveOff (p : Word) (j : ℕ) (off : Word)
    (he : off = word (2^64-224+8*j)) :
    cell p 28 + off = cell p j := by
  rw [he]
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def pushed (s : MachineState) := bPushRun.res.toState s

def pushWords (s : MachineState) (p q : Word) : Word :=
  if q = cell p 15 then s.getReg .x27 else
  if q = cell p 16 then s.getReg .x26 else
  if q = cell p 17 then s.getReg .x25 else
  if q = cell p 18 then s.getReg .x24 else
  if q = cell p 19 then s.getReg .x23 else
  if q = cell p 20 then s.getReg .x22 else
  if q = cell p 21 then s.getReg .x21 else
  if q = cell p 22 then s.getReg .x20 else
  if q = cell p 23 then s.getReg .x19 else
  if q = cell p 24 then s.getReg .x18 else
  if q = cell p 25 then s.getReg .x9 else
  if q = cell p 26 then s.getReg .x8 else
  if q = cell p 27 then s.getReg .x1 else s.getMem q

theorem push_mem {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 28) (q : Word) :
    (pushed s).getMem q = pushWords s p q := by
  simp only [pushed,Result.toState,SymState.toState_getMem,bPushRun.res,memEval,Addr.eval,E.eval,hs]
  rw [saveOff p 15 18446744073709551512#64 rfl, saveOff p 16 18446744073709551520#64 rfl, saveOff p 17 18446744073709551528#64 rfl, saveOff p 18 18446744073709551536#64 rfl,
    saveOff p 19 18446744073709551544#64 rfl, saveOff p 20 18446744073709551552#64 rfl, saveOff p 21 18446744073709551560#64 rfl, saveOff p 22 18446744073709551568#64 rfl,
    saveOff p 23 18446744073709551576#64 rfl, saveOff p 24 18446744073709551584#64 rfl, saveOff p 25 18446744073709551592#64 rfl, saveOff p 26 18446744073709551600#64 rfl,
    saveOff p 27 18446744073709551608#64 rfl]
  rfl

theorem push_saved {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 28) :
    Saved s (pushed s) p := by
  intro j hj hk
  rw [push_mem hs]
  have he (i k : ℕ) : cell p i = cell p k ↔ (8*i)%2^64 = (8*k)%2^64 := by
    rw [cell,cell,add_right_inj,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  interval_cases j <;> norm_num [pushWords,he,savedReg]

theorem push_keep {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 28)
    (hr : room p 28) : Stable s (pushed s) (p.toNat+120) (p.toNat+224) := by
  intro q hq
  have hn (j : ℕ) (hj : 15 ≤ j) (hk : j < 28) : q ≠ cell p j :=
    outside_ne (lo:=15) (hi:=28) hr hq hj hk hk.le
  rw [push_mem hs,pushWords]
  repeat' rw [if_neg (hn _ (by decide) (by decide))]

theorem push_steps {s : MachineState} {p : Word} (hp : s.pc = 0x3f6c)
    (hs : s.getReg .x2 = cell p 28) (hr : room p 28) :
    Steps signImage s 15 15 (pushed s) ∧ (pushed s).pc = 0x3fa8 ∧
      (pushed s).getReg .x2 = p ∧ (pushed s).getReg .x8 = cell p 28 ∧
      RegsPreserved [.x2,.x8] s (pushed s) ∧ Saved s (pushed s) p ∧
      Stable s (pushed s) (p.toNat+120) (p.toNat+224) := by
  have ho : bPushRun.res.obligs s := by
    simp only [Result.obligs,bPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    rw [saveOff p 15 18446744073709551512#64 rfl, saveOff p 16 18446744073709551520#64 rfl, saveOff p 17 18446744073709551528#64 rfl, saveOff p 18 18446744073709551536#64 rfl,
      saveOff p 19 18446744073709551544#64 rfl, saveOff p 20 18446744073709551552#64 rfl, saveOff p 21 18446744073709551560#64 rfl, saveOff p 22 18446744073709551568#64 rfl,
      saveOff p 23 18446744073709551576#64 rfl, saveOff p 24 18446744073709551584#64 rfl, saveOff p 25 18446744073709551592#64 rfl, saveOff p 26 18446744073709551600#64 rfl,
      saveOff p 27 18446744073709551608#64 rfl]
    exact ⟨cell_valid (i:=15) hr (by decide),cell_valid (i:=16) hr (by decide),cell_valid (i:=17) hr (by decide),
      cell_valid (i:=18) hr (by decide),cell_valid (i:=19) hr (by decide),cell_valid (i:=20) hr (by decide),
      cell_valid (i:=21) hr (by decide),cell_valid (i:=22) hr (by decide),cell_valid (i:=23) hr (by decide),
      cell_valid (i:=24) hr (by decide),cell_valid (i:=25) hr (by decide),cell_valid (i:=26) hr (by decide),
      cell_valid (i:=27) hr (by decide)⟩
  refine ⟨symRun_sound bPushRun bPush_at s hp ho,rfl,?_,hs,
    SymState.regsPreserved (clob:=[.x2,.x8]) (st:=bPushRun.res.st) rfl _ _,
    push_saved hs,push_keep hs hr⟩
  change s.getReg .x2 + 18446744073709551392#64 = p
  rw [hs,saveOff p 0 18446744073709551392#64 rfl]
  simp [cell]

def callee : List Reg := [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure Returned (s u : MachineState) : Prop where
  pc : u.pc = s.getReg .x1
  link : u.getReg .x1 = s.getReg .x1
  sp : u.getReg .x2 = s.getReg .x2
  saved : ∀ r ∈ callee, u.getReg r = s.getReg r

def popped (s : MachineState) := bPopRun.res.toState s

/-- The common epilogue preserves the status returned in a0. -/
theorem pop_steps {s u : MachineState} {p : Word} (hp : u.pc = 0x477c)
    (hs : u.getReg .x2 = p) (hr : room p 28) (hk : Saved s u p)
    (hl : Link (s.getReg .x1)) (hsp : s.getReg .x2 = cell p 28) :
    Steps signImage u 15 15 (popped u) ∧ Returned s (popped u) ∧
      (popped u).getReg .x10 = u.getReg .x10 ∧ (popped u).mem = u.mem := by
  have ho : bPopRun.res.obligs u := by
    simp only [Result.obligs,bPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    exact ⟨cell_valid (i:=15) hr (by decide),cell_valid (i:=16) hr (by decide),cell_valid (i:=17) hr (by decide),
      cell_valid (i:=18) hr (by decide),cell_valid (i:=19) hr (by decide),cell_valid (i:=20) hr (by decide),
      cell_valid (i:=21) hr (by decide),cell_valid (i:=22) hr (by decide),cell_valid (i:=23) hr (by decide),
      cell_valid (i:=24) hr (by decide),cell_valid (i:=25) hr (by decide),cell_valid (i:=26) hr (by decide),
      cell_valid (i:=27) hr (by decide)⟩
  have hlink : u.getMem (p+216#64) = s.getReg .x1 := hk 27 (by decide) (by decide)
  refine ⟨symRun_sound bPopRun bPop_at u hp ho,⟨?_,?_,?_,?_⟩,rfl,rfl⟩
  · change u.getMem (u.getReg .x2 + 216#64) &&& 0xfffffffffffffffe#64 = _
    rw [hs,hlink]
    rcases hl with h|h|h <;> rw [h] <;> rfl
  · change u.getMem (u.getReg .x2 + 216#64) = _
    rw [hs,hlink]
  · change u.getReg .x2 + 224#64 = _
    rw [hs,hsp]
    rfl
  · intro r hh
    simp only [callee,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [popped,Result.toState,SymState.toState_getReg,bPopRun.res,
      RegFile.get,E.eval,BinOp.eval,hs]
    · exact hk 26 (by decide) (by decide)
    · exact hk 25 (by decide) (by decide)
    · exact hk 24 (by decide) (by decide)
    · exact hk 23 (by decide) (by decide)
    · exact hk 22 (by decide) (by decide)
    · exact hk 21 (by decide) (by decide)
    · exact hk 20 (by decide) (by decide)
    · exact hk 19 (by decide) (by decide)
    · exact hk 18 (by decide) (by decide)
    · exact hk 17 (by decide) (by decide)
    · exact hk 16 (by decide) (by decide)
    · exact hk 15 (by decide) (by decide)


end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)

/-- 11 instructions, 11 ordinary cycles. -/
def bSetupCode : List (BitVec 32) := [
  0x00050493#32, 0x00451513#32, 0x00749593#32, 0x40a585b3#32, 0x0026abb7#32,
  0x178b8b93#32, 0x00bb8a33#32, 0x028a3503#32, 0x020a3583#32, 0x00155a93#32,
  0x18059263#32]

shrincs_block bSetupRun := symRun {noAlias := true} bSetupCode 0x3fa8#64 11

theorem bSetup_at : CodeAt signImage 0x3fa8#64 bSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def bLeftCode : List (BitVec 32) := [
  0x00149913#32, 0x00190993#32, 0x00090513#32, 0x00000097#32, 0xf8c080e7#32]

shrincs_block bLeftRun := symRun {noAlias := true} bLeftCode 0x3fd4#64 5

theorem bLeft_at : CodeAt signImage 0x3fd4#64 bLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bRightCode : List (BitVec 32) := [
  0x00098513#32, 0x00000097#32, 0xf80080e7#32]

shrincs_block bRightRun := symRun {noAlias := true} bRightCode 0x3fe8#64 3

theorem bRight_at : CodeAt signImage 0x3fe8#64 bRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

private theorem row_const {t j : ℕ} (ht : t < 1024) :
    ((word t <<< 7) - (word t <<< 4)) + word (2531704+8*j) = rowAddr t j := by
  rw [show word (2531704+8*j) = 2531704#64 + word (8*j) from (bv_ofNat_add _ _).symm,
    ← add_assoc,add_comm _ (2531704#64)]
  exact (congrArg (· + word (8*j)) (address_math ht)).trans (row_offset t j)

def mid (s : MachineState) (t : ℕ) := s.getMem (rowAddr t 5) >>> 1

structure Prepared (s u : MachineState) (t : ℕ) : Prop where
  pc : u.pc = if s.getMem (rowAddr t 4) = 0#64 then 0x3fd4 else 0x4154
  tree : u.getReg .x9 = word t
  row : u.getReg .x20 = rowAddr t 0
  table : u.getReg .x23 = 2531704
  midpoint : u.getReg .x21 = mid s t
  regs : RegsPreserved [.x9,.x10,.x11,.x21,.x20,.x23] s u
  mem : u.mem = s.mem

theorem setup_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x3fa8)
    (ha : s.getReg .x10 = word t) (ht : t < 1024) :
    ∃ u, Steps signImage s 11 11 u ∧ Prepared s u t := by
  let u := bSetupRun.res.toState s
  let offset := (word t <<< 7) - (word t <<< 4)
  have hbase : offset + 2531744#64 = rowAddr t 5 := row_const (j:=5) ht
  have htip : offset + 2531736#64 = rowAddr t 4 := row_const (j:=4) ht
  have hrow : offset + 2531704#64 = rowAddr t 0 := row_const (j:=0) ht
  have ho : bSetupRun.res.obligs s := by
    simp only [Result.obligs,bSetupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ha]
    change accessValid (offset + 2531736#64) 8 = true ∧
      accessValid (offset + 2531744#64) 8 = true
    rw [htip,hbase]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  refine ⟨u,symRun_sound bSetupRun bSetup_at s hp ho,?_,ha,?_,rfl,?_,
    SymState.regsPreserved (st:=bSetupRun.res.st) rfl _ _,rfl⟩
  · change (if s.getMem (((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) +
      2531736#64) != 0#64 then 0x4154#64 else 0x3fd4#64) = _
    rw [ha,htip]
    by_cases hb : s.getMem (rowAddr t 4) = 0#64
    · rw [if_pos hb,hb];rfl
    · have hh : (s.getMem (rowAddr t 4) != 0#64) = true := bne_iff_ne.mpr hb
      rw [if_neg hb,hh];rfl
  · change ((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) + 2531704#64 = _
    rw [ha]
    exact hrow
  · change s.getMem (((s.getReg .x10 <<< 7) - (s.getReg .x10 <<< 4)) + 2531744#64) >>> 1 = _
    rw [ha,hbase]
    rfl

/-- Enter the tip loop or the left-child call, with the original frame data saved. -/
theorem enter_steps {s : MachineState} {p : Word} {t : ℕ} (hp : s.pc = 0x3f6c)
    (ha : s.getReg .x10 = word t) (ht : t < 1024) (hs : s.getReg .x2 = cell p 28)
    (hr : room p 28) (hbase : 2646392 ≤ p.toNat) :
    ∃ u, Steps signImage s 26 26 u ∧
      u.pc = (if s.getMem (rowAddr t 4) = 0#64 then 0x3fd4 else 0x4154) ∧
      u.getReg .x2 = p ∧ u.getReg .x8 = cell p 28 ∧
      u.getReg .x9 = word t ∧ u.getReg .x20 = rowAddr t 0 ∧ u.getReg .x23 = 2531704 ∧
      u.getReg .x21 = mid s t ∧ Saved s u p ∧
      Stable s u (p.toNat+120) (p.toNat+224) ∧
      RegsPreserved [.x2,.x8,.x9,.x10,.x11,.x21,.x20,.x23] s u := by
  obtain ⟨hpush,hpc,hsp,hfp,hg,hk,hm⟩ := push_steps hp hs hr
  obtain ⟨u,hu,h⟩ := setup_steps hpc ((hg .x10 (by decide)).trans ha) ht
  have hread (j : ℕ) (hj : j < 14) :
      (pushed s).getMem (rowAddr t j) = s.getMem (rowAddr t j) :=
    hm _ (by left;rw [row_nat ht hj];omega)
  have hmid : mid (pushed s) t = mid s t := by rw [mid,mid,hread _ (by decide)]
  have htip : u.pc = (if s.getMem (rowAddr t 4) = 0#64 then 0x3fd4 else 0x4154) := by
    rw [h.pc,hread _ (by decide)]
  refine ⟨u,hpush.trans hu,htip,(h.regs .x2 (by decide)).trans hsp,
    (h.regs .x8 (by decide)).trans hfp,h.tree,h.row,h.table,h.midpoint.trans hmid,?_,?_,?_⟩
  · intro j hj hj'
    rw [MachineState.getMem,h.mem]
    exact hk j hj hj'
  · intro q hq
    rw [MachineState.getMem,h.mem]
    exact hm _ hq
  · apply hg.trans h.regs
    all_goals intro r g
    all_goals cases r <;> first | decide | simp at g

structure Call (u : MachineState) (t : ℕ) (link : Word) : Prop where
  pc : u.pc = 0x3f6c
  link : u.getReg .x1 = link
  tree : u.getReg .x10 = word t

theorem child_word (t : ℕ) : word t <<< 1 = word (2*t) := by
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
  rw [show word (2*t) = BitVec.ofNat 64 (2*t) from rfl,BitVec.toNat_ofNat]
  have hm : t % 2^64 * 2 % 2^64 = t * 2 % 2^64 := by
    calc
      (t % 2^64 * 2) % 2^64 = (t % 2^64 * (2 % 2^64)) % 2^64 := rfl
      _ = (t*2)%2^64 := (Nat.mul_mod _ _ _).symm
  simpa only [Nat.mul_comm 2 t, show (2:ℕ)^1 = 2 from rfl] using hm


end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)

/-- 6 instructions, 6 ordinary cycles. -/
def bTipCallCode : List (BitVec 32) := [
  0x00100693#32, 0x00048513#32, 0x00000593#32, 0x00000613#32, 0x00001097#32,
  0x9bc080e7#32]

shrincs_block bTipCallRun := symRun {noAlias := true} bTipCallCode 0x413c#64 6

theorem bTipCall_at : CodeAt signImage 0x413c#64 bTipCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bTipTestCode : List (BitVec 32) := [
  0x038a3703#32, 0x000a3503#32, 0xfea760e3#32]

shrincs_block bTipTestRun := symRun {noAlias := true} bTipTestCode 0x4154#64 3

theorem bTipTest_at : CodeAt signImage 0x4154#64 bTipTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


theorem left_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x3fd4)
    (ht : s.getReg .x9 = word t) :
    ∃ u, Steps signImage s 5 5 u ∧ Call u (2*t) 0x3fe8 ∧
      u.getReg .x18 = word (2*t) ∧ u.getReg .x19 = word (2*t+1) ∧ u.mem = s.mem ∧
      RegsPreserved [.x1,.x10,.x18,.x19] s u := by
  have e : s.getReg .x9 <<< 1 = word (2*t) := by rw [ht,child_word]
  refine ⟨_,symRun_sound bLeftRun bLeft_at s hp (by trivial),⟨rfl,rfl,e⟩,e,?_,rfl,
    SymState.regsPreserved (st:=bLeftRun.res.st) rfl _ _⟩
  change (s.getReg .x9 <<< 1) + 1#64 = _
  rw [e]
  exact bv_ofNat_add _ _

theorem right_steps {s : MachineState} {t : ℕ} (hp : s.pc = 0x3fe8)
    (ht : s.getReg .x19 = word (2*t+1)) :
    ∃ u, Steps signImage s 3 3 u ∧ Call u (2*t+1) 0x3ff4 ∧
      RegsPreserved [.x1,.x10] s u ∧ u.mem = s.mem :=
  ⟨_,symRun_sound bRightRun bRight_at s hp (by trivial),⟨rfl,rfl,ht⟩,
    SymState.regsPreserved (st:=bRightRun.res.st) rfl _ _,rfl⟩
structure TipAt (s : MachineState) (t count cap : ℕ) : Prop where
  pc : s.pc = 0x4154
  tree : s.getReg .x9 = word t
  row : s.getReg .x20 = rowAddr t 0
  seen : s.getMem (rowAddr t 7) = word count
  bound : s.getMem (rowAddr t 0) = word cap

theorem tip_test {s : MachineState} {t count cap : ℕ}
    (h : TipAt s t count cap) (ht : t < 1024) (hn : count < 160000) (hc : cap < 160000) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if count < cap then 0x413c else 0x4160) ∧
      u.getReg .x14 = word count ∧ RegsPreserved [.x10,.x14] s u ∧ u.mem = s.mem := by
  let u := bTipTestRun.res.toState s
  have ho : bTipTestRun.res.obligs s := by
    simp only [Result.obligs,bTipTestRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.row]
    rw [show 0#64 = (0 : Word) from rfl,add_zero,
      show rowAddr t 0 + 56#64 = rowAddr t 7 from row_offset t 7]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  have he : s.getMem (s.getReg .x20 + 56#64) = word count := by
    rw [h.row,show rowAddr t 0 + 56#64 = rowAddr t 7 from row_offset t 7,h.seen]
  refine ⟨u,symRun_sound bTipTestRun bTipTest_at s h.pc ho,?_,he,
    SymState.regsPreserved (st:=bTipTestRun.res.st) rfl _ _,rfl⟩
  change (if (s.getMem (s.getReg .x20 + 56#64)).ult (s.getMem (s.getReg .x20))
    then 0x413c#64 else 0x4160#64) = _
  rw [he,h.row,h.bound]
  have hlt : (word count).ult (word cap) = true ↔ count < cap := by
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  simp only [hlt]
  rfl

structure TipInsert (u : MachineState) (t : ℕ) : Prop where
  pc : u.pc = 0x4b08
  link : u.getReg .x1 = 0x4154
  tree : u.getReg .x10 = word t
  left : u.getReg .x11 = 0
  right : u.getReg .x12 = 0
  batch : u.getReg .x13 = 1

theorem tip_call {s : MachineState} {t : ℕ} (hp : s.pc = 0x413c)
    (ht : s.getReg .x9 = word t) :
    ∃ u, Steps signImage s 6 6 u ∧ TipInsert u t ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14] s u ∧ u.mem = s.mem :=
  ⟨_,symRun_sound bTipCallRun bTipCall_at s hp (by trivial),⟨rfl,rfl,ht,rfl,rfl,rfl⟩,
    SymState.regsPreserved (st:=bTipCallRun.res.st) rfl _ _,rfl⟩

/-- Batch insertion runs until the row reaches capacity. Each call round adds
nine ordinary cycles to the bound supplied by the insertion specification. -/
theorem fill_tip {α : Type} {s : MachineState} {t start cap fee : ℕ}
    {insert : ℕ → OracleComp HashSpec α} {I : ℕ → List α → MachineState → Prop}
    (h : TipAt s t start cap) (ht : t < 1024) (hcap : cap < 160000) (hn : start ≤ cap)
    (hI : I 0 [] s)
    (call : ∀ j xs v u, j < cap-start → xs.length = j → TipAt v t (start+j) cap → I j xs v →
      TipInsert u t → RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14] v u → u.mem = v.mem →
      Within signImage u (insert (start+j)) fee
        (fun w x => TipAt w t (start+(j+1)) cap ∧ I (j+1) (xs++[x]) w)) :
    Within signImage s (S2795.Scheme.seqM insert (cap-start) start) ((cap-start)*(9+fee)+3)
      (fun u xs => xs.length = cap-start ∧ u.pc = 0x4160 ∧ u.getReg .x14 = word cap ∧
        ∃ v, TipAt v t cap cap ∧ I (cap-start) xs v ∧
          RegsPreserved [.x10,.x14] v u ∧ u.mem = v.mem) := by
  let inv (j : ℕ) (xs : List α) (u : MachineState) := TipAt u t (start+j) cap ∧ I j xs u
  have go (k j : ℕ) (v : MachineState) (xs : List α) (hb : j+k = cap-start)
      (hx : xs.length = j) (hInv : inv j xs v) :
      Within signImage v (S2795.Scheme.seqM insert k (start+j)) (k*(9+fee))
        (fun u ys => (xs++ys).length = cap-start ∧ inv (cap-start) (xs++ys) u) := by
    induction k generalizing j v xs with
    | zero =>
      rw [S2795.Scheme.seqM,Nat.zero_mul]
      refine Within.ret [] ?_
      have hj : j = cap-start := by omega
      rw [List.append_nil,← hj]
      exact ⟨hx,hInv⟩
    | succ k ih =>
      rw [S2795.Scheme.seqM,Nat.succ_mul,Nat.add_comm (k*(9+fee)) (9+fee)]
      have hlt : start+j < cap := by omega
      obtain ⟨m,hm,hpc,_,hg,hmem⟩ := tip_test hInv.1 ht (by omega) hcap
      obtain ⟨u,hu,huI,hug,hum⟩ := tip_call (hpc.trans (if_pos hlt))
        ((hg .x9 (by decide)).trans hInv.1.tree)
      have hvg : RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14] v u :=
        hg.trans hug (by intro r g;cases r <;> first | decide | simp at g) (fun _ g => g)
      have hrun := call j xs v u (by omega) hx hInv.1 hInv.2 huI hvg (hum.trans hmem)
      refine (Within.prefix_steps (hm.trans hu) hrun (e:=9) le_rfl le_rfl).bind ?_
      intro w x hw
      have hnext := ih (j+1) w (xs++[x]) (by omega) (by simp [hx]) hw
      rw [show start+(j+1) = start+j+1 by omega] at hnext
      have hmap := hnext.map (List.cons x)
        (Q:=fun z zs => (xs++zs).length = cap-start ∧ inv (cap-start) (xs++zs) z)
        (by intro z ys hz;simpa only [List.append_assoc,List.singleton_append] using hz)
      rwa [map_eq_bind_pure_comp] at hmap
  have hrun := go (cap-start) 0 s [] (by omega) rfl (by simpa [inv] using And.intro h hI)
  simp only [Nat.add_zero,List.nil_append] at hrun
  refine hrun.suffix_steps ?_
  rintro v xs ⟨hlen,hv,hvI⟩
  have hv' : TipAt v t cap cap := by simpa only [Nat.add_sub_of_le hn] using hv
  obtain ⟨u,hu,hpc,hc,hg,hm⟩ := tip_test hv' ht hcap hcap
  exact ⟨u,3,3,hu,le_rfl,le_rfl,hlen,hpc.trans (if_neg (Nat.lt_irrefl cap)),hc,
    v,hv',hvI,hg,hm⟩


end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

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

/-! ## Preservation and delivery for an accepted child -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w : MachineState} {g : ℕ} {x : VT}

def untouched (a : Args) (b n : ℕ) (lt rt : Tr) : Area :=
  ⟨fun j => j ≠ a.t,fun _ => True,fun j => ¬ (home a b n lt rt).slot j,
    fun j => ¬ (home a b n lt rt).link j,a.t ≠ 1⟩

theorem untouchedOuter (a : Args) (b n : ℕ) (lt rt : Tr) :
    Inside (zone (.join b n lt rt) a).complement (untouched a b n lt rt) := by
  refine ⟨(outsideRow _ _).row,fun _ _ => trivial,?_,?_,fun e => e⟩
  all_goals
    simp only [zone,home,Area.complement,untouched,Search.Init.before,
      show (Tr.join b n lt rt).cap = n from rfl,values,left,right,nextBucket,Search.Init.buckets]
    intros;omega

theorem untouchedLeft (site : Site l (.join b n lt rt) a) :
    Inside (zone lt (left a b)) (untouched a b n lt rt) := by
  have p := site.childIndices.1
  refine ⟨(exceptLeft site).row,fun _ _ => trivial,?_,?_,fun e => (p e).elim⟩
  · exact fun _ child own => (homeLeft site).slot _ own child
  · exact fun _ child own => (homeLeft site).link _ own child

theorem untouchedRight (site : Site l (.join b n lt rt) a) :
    Inside (zone rt (right a b lt)) (untouched a b n lt rt) := by
  have p := site.childIndices.2
  refine ⟨(exceptRight site).row,fun _ _ => trivial,?_,?_,fun e => (p e).elim⟩
  · exact fun _ child own => (homeRight site).slot _ own child
  · exact fun _ child own => (homeRight site).link _ own child

theorem untouchedRow (a : Args) (b n : ℕ) (lt rt : Tr) :
    Inside (untouched a b n lt rt) (exceptRow a.t) :=
  ⟨fun _ e => e,fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ => trivial⟩

theorem Growth.stateOf {qs : List (VT × VT)}
    (d : Growth w pos l b n lt rt a es h x st g) (cap : es.length ≤ n)
    (keep : Keeps a.t w f) (same : Same w f (untouched a b n lt rt))
    (loc : Local f l b n lt rt a {accept b h x st with q := qs}) :
    Physical f pos l (.join b n lt rt) a (waiting es {accept b h x st with q := qs}) := by
  have h₀ : Data f pos l (.join b n lt rt) a (waiting es (reject h st)) :=
    d.state.data.keep d.site (by simpa [waiting,seen,Tr.cap] using cap) keep
  have L : (reject h st).l = (accept b h x st).l := by rw [reject,accept];split <;> rfl
  have R : (reject h st).r = (accept b h x st).r := by rw [reject,accept];split <;> rfl
  have leftData : Physical w pos l lt (left a b) (reject h st).l := d.state.2.2.1
  have rightData : Physical w pos l rt (right a b lt) (reject h st).r := d.state.2.2.2
  rw [L] at leftData
  rw [R] at rightData
  exact ⟨h₀.half,loc,leftData.copy d.site.first d.live.left (same.restrict (untouchedLeft d.site)),
    rightData.copy d.site.second d.live.right (same.restrict (untouchedRight d.site))⟩

theorem Matches.offer {y : ℕ} {p : VT × VT} {count : Word}
    (mat : Matches w a.t count g y p) (hg : 0 < g ∧ g < 160000) (hy : 0 < y ∧ y < 160000)
    (keep : Keeps a.t w f) (hi : a.t < 1024)
    (ret : Returned v f (order count g y)) : Offers f a.t p.1 p.2 := by
  have kept := mat.move (Archive.keeps keep hi)
  by_cases e : count &&& 1#64 = 0
  · rw [order,if_pos e] at ret
    rw [Matches,if_pos e] at kept
    obtain ⟨l,r⟩ := ret.unpack hy.2 hg.2
    exact ⟨_,_,hy.1,hy.2,hg.2,l,r,kept⟩
  · rw [order,if_neg e] at ret
    rw [Matches,if_neg e] at kept
    obtain ⟨l,r⟩ := ret.unpack hg.2 hy.2
    exact ⟨_,_,hg.1,hg.2,hy.2,l,r,kept⟩

structure Context (s w : MachineState) (pos : Pos) (l : ℕ) (xs : List Node)
    (b n : ℕ) (lt rt : Tr) (a : Args) (es : List Search.Replay.Entry) (t : Tree)
    (h : Half) (x : VT) (st : St) (g : ℕ) : Prop extends Growth w pos l b n lt rt a es h x st g where
  cap : es.length ≤ n
  writes : Writes s w (.join b n lt rt) a
  buf : Buffer w l xs
  track : Tracked w a (.join b n lt rt) es t
  twin : dirty w = 0 ↔ dirty s = 0

variable (ctx : Context s w pos l xs b n lt rt a es t h x st g)
include ctx

theorem Context.again (keep : Keeps a.t w f) (same : Same w f (untouched a b n lt rt))
    (loc : Local f l b n lt rt a (accept b h x st)) :
    LiveAt s pos l xs b n lt rt a es t (accept b h x st) f := by
  have depth := keep.above ctx.site.high (addr (SignerInsert.depthSlot l))
    (by rw [(SignerInsert.depthPtr ctx.site.layer).2.nat];unfold SignerInsert.depthSlot;omega)
  exact ⟨ctx.writes.trans (same.restrict (untouchedOuter ..)),
    by rw [same.clear (fun _ => trivial)];exact ctx.twin,ctx.buf.move ctx.site.layer same depth,
    fun p => keep.rep ctx.site.high (ctx.track p),
    ctx.stateOf (qs:=(accept b h x st).q) ctx.cap keep same loc,ctx.live⟩

theorem Context.hit {y : ℕ} {pair : VT × VT} {ps : List (VT × VT)}
    (q : (accept b h x st).q = pair :: ps)
    (mat : Matches w a.t (countOf (accept b h x st)) g y pair) (hy : 0 < y ∧ y < 160000)
    (keep : Keeps a.t w f) (same : Same w f (untouched a b n lt rt))
    (loc : ¬ (a.t = 1 ∧ l = 3) → Local f l b n lt rt a {accept b h x st with q := ps})
    (ret : Returned v f (order (countOf (accept b h x st)) g y)) :
    FilledAt s pos l b n lt rt a es t f (true,accept b h x st) := by
  refine ⟨ctx.writes.trans (same.restrict (untouchedOuter ..)),
    (Twin.live ctx.live ctx.twin).copy (same.clear (fun _ => trivial)),fun p => keep.rep ctx.site.high (ctx.track p),
    ?_,ctx.live,?_,by simp [q]⟩
  · intro needed
    have ok : ¬ (a.t = 1 ∧ l = 3) := by simp at needed;tauto
    simp only [poppedHalf,if_true,q,List.tail_cons]
    exact ctx.stateOf ctx.cap keep same (loc ok)
  · have offer := mat.offer ctx.id hy keep ctx.site.high ret
    rcases pair with ⟨left,right⟩
    simp only [advertised,q]
    exact offer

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

/-! ## Pairing queue records with semantic VT pairs -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w : MachineState} {g : ℕ} {x : VT}
open ShrincsGolfCandidate.S2769 (agree)
open Search.Replay (newLeft newRight)

theorem groupPairs {child : ℕ} {ys : List VT} {count : Word} {tag : ℕ}
    (stored : Recorded w child base ys)
    (pred : VT → Bool) (pair : VT → VT × VT)
    (eq : ∀ y, pred y = true ↔ y.val.toNat % 2^b = tag)
    (matchesPair : ∀ i y, Record w child i y → Matches w ix count g i (pair y)) :
    List.Forall₂ (Matches w ix count g) (group b tag base ys) ((ys.filter pred).map pair) := by
  induction ys generalizing base with
  | nil => exact .nil
  | cons y ys ih =>
    have front : Record w child base y := stored 0 (by simp)
    have tail : Recorded w child (base+1) ys := by
      intro i hi
      have next := stored (i+1) (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm 1] using next
    simp only [group,List.filter_cons,eq]
    split
    · exact .cons (matchesPair _ _ front) (ih tail)
    · exact ih tail

def oppositeGroup (a : Args) (b : ℕ) (lt rt : Tr) (h : Half) (x : VT) :=
  if h.xs.length = h.ys.length then group b (x.val.toNat % 2^b) (rightBase a b lt rt) h.ys
  else group b (x.val.toNat % 2^b) (leftBase a b lt) h.xs

theorem Growth.pairs (d : Growth w pos l b n lt rt a es h x st g) :
    List.Forall₂ (Matches w a.t (countOf (accept b h x st)) g)
      (oppositeGroup a b lt rt h x) (accept b h x st).q := by
  have lens := semanticLengths d.live
  have := (d.site.first.room d.site.childIndices.1).limit
  have := (d.site.second.room d.site.childIndices.2).limit
  have parity := sideCount d.live.order.balance (by omega)
  by_cases e : h.xs.length = h.ys.length
  · have test : countOf (accept b h x st) &&& 1#64 ≠ 0 := by
      rw [sideWord,parity,if_neg (by simp [accept,e])]
      decide
    have stored := d.parent.recorded.second
    have recX := d.record
    rw [Search.Queue.selected,if_pos e] at recX
    rw [oppositeGroup,if_pos e]
    have changeQ : (accept b h x st).q = newLeft b x h.ys := by rw [accept,if_pos e];rfl
    rw [changeQ,newLeft]
    refine groupPairs stored _ _ (fun y => by rw [agree,beq_iff_eq];exact eq_comm) ?_
    intro i y val
    rw [Matches,if_neg test]
    exact ⟨recX,val⟩
  · have eq : h.xs.length = h.ys.length+1 := by
      have ok := d.pre.order.balance
      omega
    have test : countOf (accept b h x st) &&& 1#64 = 0 := by
      rw [sideWord,parity,if_pos (by simp [accept,eq])]
      rfl
    have stored := d.parent.recorded.first
    have recX := d.record
    rw [Search.Queue.selected,if_neg e] at recX
    rw [oppositeGroup,if_neg e]
    have changeQ : (accept b h x st).q = newRight b h.xs x := by rw [accept,if_neg e];rfl
    rw [changeQ,newRight]
    refine groupPairs stored _ _ (fun y => by simp [agree]) ?_
    intro i y val
    rw [Matches,if_pos test]
    exact ⟨val,recX⟩

theorem homeBounds (mem : (home a b n lt rt).link i) :
    a.tid ≤ i ∧ i < Search.Init.before (.join b n lt rt) a := by
  have := valuesCap lt
  have := valuesCap rt
  simp only [home,left,right,Search.Init.before,values,Tr.cap] at mem ⊢;omega

theorem Site.leftLink (site : Site l (.join b n lt rt) a)
    (lo : leftBase a b lt ≤ i) (up : i < leftBase a b lt + lt.cap) :
    (home a b n lt rt).link i := by
  have := valuesCap lt
  rw [leftBase,Search.Init.base,if_neg (show (left a b).t ≠ 1 from site.childIndices.1)] at lo up
  exact .inl ⟨lo,by unfold Search.Init.before at up;omega⟩

theorem Site.rightLink (site : Site l (.join b n lt rt) a)
    (lo : rightBase a b lt rt ≤ i) (up : i < rightBase a b lt rt + rt.cap) :
    (home a b n lt rt).link i := by
  have := valuesCap rt
  rw [rightBase,Search.Init.base,if_neg (show (right a b lt).t ≠ 1 from site.childIndices.2)] at lo up
  exact .inr ⟨lo,by unfold Search.Init.before at up;omega⟩

theorem Growth.atHome (d : Growth w pos l b n lt rt a es h x st g) :
    (home a b n lt rt).link g := by
  have limits := d.limits
  rw [d.target,fresh]
  split
  · next e =>
    rw [if_pos e] at limits
    exact d.site.leftLink (by omega) (by omega)
  · next ne =>
    rw [if_neg ne] at limits
    exact d.site.rightLink (by omega) (by omega)

theorem Growth.groupHome (d : Growth w pos l b n lt rt a es h x st g)
    (mem : i ∈ oppositeGroup a b lt rt h x) :
    a.tid ≤ i ∧ i < Search.Init.before (.join b n lt rt) a := by
  have lens := semanticLengths d.pre
  apply homeBounds
  rw [oppositeGroup] at mem
  split at mem
  · obtain ⟨lo,up⟩ := group_range mem
    exact d.site.rightLink lo (by omega)
  · obtain ⟨lo,up⟩ := group_range mem
    exact d.site.leftLink lo (by omega)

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

/-! ## Queue writes and preservation of surrounding memory -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w p : MachineState} {g slotId op : ℕ} {x : VT}

theorem enqueueFree {q : Word} (hb : b < 160000) (hg : g < 160000) (ht : BoundedTail s b)
    (h : 2531696 ≤ q.toNat ∧ (q.toNat < 2646400 ∨ 3286400 ≤ q.toNat) ∧
      (q.toNat < 10889624 ∨ 11529624 ≤ q.toNat)) :
    (enqueue s b g).getMem q = s.getMem q := by
  have ne (j : ℕ) (hj : j < 160000) : q ≠ alignToDword (linkAt j) := by
    have ok := linkBounds hj
    rw [ne_eq,BitVec.toNat_eq,linkAt,ok.1.floor];omega
  have neTail : q ≠ alignToDword (tail b) := by
    have ok := tailBounds hb
    rw [ne_eq,BitVec.toNat_eq,tail,ok.1.floor];omega
  have neDest : q ≠ alignToDword (dest s b) := by
    unfold dest
    split
    · have ok := keyBounds hb
      rw [ne_eq,BitVec.toNat_eq,key,ok.1.floor];omega
    · next e => exact ne _ (ht e)
  simp only [SignerFill.enqueue,clearLink,setTail,SignerFill.link,MachineState.setWord32,
    MachineState.getMem_setMem_ne (ne g hg),MachineState.getMem_setMem_ne neTail,
    MachineState.getMem_setMem_ne neDest]

theorem enqueueRow {j : ℕ} (hb : b < 160000) (hg : g < 160000) (ht : BoundedTail s b)
    (hi : ix < 1024) (hj : j < 14) :
    (enqueue s b g).getMem (field ix j) = s.getMem (field ix j) := by
  have ok := tree_valid hi hj
  exact enqueueFree hb hg ht (by rw [field,ok.1.nat];omega)

theorem dirtyKey (s : MachineState) (x : BitVec 32) :
    (s.setWord32 (key 0) x).getByte 1891688 = s.getByte 1891688 := by
  change extractByte (replaceWord32 (s.getMem 1891688) 1 x) 0 =
    extractByte (s.getMem 1891688) 0
  generalize s.getMem 1891688 = w
  ext i hi
  interval_cases i <;> simp [extractByte,replaceWord32,BitVec.truncate,BitVec.zeroExtend]

theorem dirtyEnqueue (hb : b < 160000) (hg : g < 160000) (ht : BoundedTail s b) :
    (enqueue s b g).getByte 1891688 = s.getByte 1891688 := by
  have away (j : ℕ) (hj : j < 160000) : (1891688 : Word) ≠ alignToDword (linkAt j) := by
    have bounds := linkBounds hj
    rw [ne_eq,BitVec.toNat_eq,linkAt,bounds.1.floor]
    change 1891688 ≠ _
    omega
  have tailAway : (1891688 : Word) ≠ alignToDword (tail b) := by
    have bounds := tailBounds hb
    rw [ne_eq,BitVec.toNat_eq,tail,bounds.1.floor]
    change 1891688 ≠ _
    omega
  have raw {u v : MachineState} (m : u.getMem 1891688 = v.getMem 1891688) :
      u.getByte 1891688 = v.getByte 1891688 := by
    change extractByte (u.getMem 1891688) 0 = extractByte (v.getMem 1891688) 0
    rw [m]
  have rest : (enqueue s b g).getByte 1891688 = (SignerFill.link s b g).getByte 1891688 := by
    apply raw
    simp only [enqueue,clearLink,setTail,MachineState.setWord32,
      MachineState.getMem_setMem_ne (away g hg),MachineState.getMem_setMem_ne tailAway]
  rw [rest,SignerFill.link,dest]
  split
  · by_cases e : b = 0
    · subst b;exact dirtyKey ..
    have sep : (1891688 : Word) ≠ alignToDword (key b) := by
      have bounds := keyBounds hb
      rw [ne_eq,BitVec.toNat_eq,key,bounds.1.floor]
      change 1891688 ≠ _
      unfold keysBase;omega
    exact raw (MachineState.getMem_setMem_ne sep)
  · next ne => exact raw (MachineState.getMem_setMem_ne (away _ (ht ne)))

theorem Same.enqueued {ids : List ℕ}
    (hi : a.t < 1024) (hb : slotId < 160000) (hg : g < 160000)
    (slotOK : (home a b n lt rt).slot slotId) (idOK : (home a b n lt rt).link g)
    (chain : Chain s slotId ids) (others : ∀ i ∈ ids, (home a b n lt rt).link i) :
    Same s (enqueue s slotId g) (untouched a b n lt rt) := by
  have ht := chain.tail_bound
  have keep := Keeps.enqueue (ix:=a.t) hb hg ht
  refine ⟨Archive.keeps keep hi,fun _ hj _ => .keeps keep hi hj,fun _ =>
      congrArg (fun x : BitVec 8 => x &&& 1#8) (dirtyEnqueue hb hg ht),
    fun q lo => keep q (.outside hi (.inl (by omega))),?_,
    fun i j hi hj _ => enqueueRow hb hg ht hi hj,fun i _ h _ => keep.value hi h,
    fun _ _ _ _ _ _ => keep.rep hi,?_,?_,?_,?_⟩
  · intro _ q pin
    rcases pin with low|hp
    · exact keep q (.outside hi (.inl low))
    · exact enqueueFree hb hg ht (by omega)
  · intro j hj no
    have ne : j ≠ slotId := fun e => no (e.symm ▸ slotOK)
    rw [enqueue_keys hg hb hj ht,if_neg (fun e => ne e.2)]
  · intro j hj no
    have ne : j ≠ slotId := fun e => no (e.symm ▸ slotOK)
    change ((enqueue s slotId g).getWord32 (Search.ptr32 hitsBase j)).toNat = _
    rw [enqueue_hits hg hb hj ht,if_neg ne]
    rfl
  · intro j hj no
    have ne : j ≠ g := fun e => no (e.symm ▸ idOK)
    have diff : ¬ (SignerFill.entry s slotId ≠ 0#32 ∧ j = lastId s slotId) := by
      rintro ⟨ne',rfl⟩
      have hn := (bucket_nonzero chain).mp ne'
      apply no
      apply others
      rw [chain.tail hn]
      cases ids with
      | nil => contradiction
      | cons y ys => rw [List.getLastD_cons];exact List.getLastD_mem_cons
    rw [nextId,enqueue_next hg hb hj ht,if_neg ne,if_neg diff];rfl
  · intro _ d tag hd hh
    have bounds := bucketBounds hd hh
    rw [half,MachineState.getHalfword,enqueueFree hb hg ht (by rw [bounds.1.floor];omega)]
    rfl

structure PostedData (w p : MachineState) (a : Args) (b : ℕ) (h : Half) (x : VT) (st : St)
    (g : ℕ) : Prop where
  same : Same w p (exceptRow a.t)
  count : p.getMem (field a.t 6) = countOf (accept b h x st)
  off : p.getMem (field a.t 9) = addr g
  zero : p.getMem (field a.t 8) = 0
  value : p.getMem (addr (valueAt g)) = valueWord w g

theorem Growth.posted (d : Growth w pos l b n lt rt a es h x st g)
    (m : p.mem = (post w a.t (countOf h) g).mem) :
    PostedData w p a b h x st g := by
  have six := tree_valid d.site.high (f:=6) (by decide)
  have eight := tree_valid d.site.high (f:=8) (by decide)
  have nine := tree_valid d.site.high (f:=9) (by decide)
  have atP (q : Word) : p.getMem q = (post w a.t (countOf h) g).getMem q := by
    unfold MachineState.getMem;rw [m]
  refine ⟨cellPost d.site.high m,?_,?_,?_,?_⟩
  · rw [atP,post_mem,if_pos rfl,countAccept]
  · rw [atP,post_mem,if_neg (by
      rw [BitVec.toNat_eq,field,field,six.1.nat,nine.1.nat];unfold treeAt;omega),if_pos rfl]
  · rw [atP,post_mem,if_neg (by
      rw [BitVec.toNat_eq,field,field,six.1.nat,eight.1.nat];unfold treeAt;omega),
      if_neg (by
      rw [BitVec.toNat_eq,field,field,eight.1.nat,nine.1.nat];unfold treeAt;omega)]
    exact d.parent.cursor.zero d.empty
  · rw [atP,post_away d.site.high]
    · rfl
    · have ok := valueValid d.id.2
      rw [ok.1.nat];omega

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

/-! ## Ordinary child table updates and opposite queue -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w p : MachineState} {g slotId op : ℕ} {x : VT}

structure Pushed (w u : MachineState) (l b n : ℕ) (lt rt : Tr) (a : Args) (h : Half)
    (x : VT) (st : St) (g first : ℕ) : Prop where
  same : Same w u (untouched a b n lt rt)
  count : u.getMem (field a.t 6) = countOf (accept b h x st)
  off : u.getMem (field a.t 9) = addr g
  tables : Tables u l b lt rt a (accept b h x st)
  links : Search.Links u nextBase (oppositeGroup a b lt rt h x)
  head : first = Search.headId (oppositeGroup a b lt rt h x)


theorem Growth.pushed {ids : List ℕ} (d : Growth w pos l b n lt rt a es h x st g)
    (post : PostedData w p a b h x st g) (hb : slotId < 160000)
    (slotOK : (home a b n lt rt).slot slotId)
    (chain : Chain p slotId ids) (others : ∀ i ∈ ids, (home a b n lt rt).link i)
    (tabs : Tables (enqueue p slotId g) l b lt rt a (accept b h x st))
    (links : Search.Links (enqueue p slotId g) nextBase (oppositeGroup a b lt rt h x))
    (head : Chain p op (oppositeGroup a b lt rt h x)) :
    Pushed w (enqueue p slotId g) l b n lt rt a h x st g (entry p op).toNat := by
  have m := Same.enqueued d.site.high hb d.id.2 slotOK d.atHome chain others
  exact ⟨(post.same.restrict (untouchedRow ..)).trans m,
    (enqueueRow hb d.id.2 chain.tail_bound d.site.high (by decide)).trans post.count,
    (enqueueRow hb d.id.2 chain.tail_bound d.site.high (by decide)).trans post.off,
    tabs,links,head.first⟩

theorem Growth.normalTables (d : Growth w pos l b n lt rt a es h x st g)
    (post : PostedData w p a b h x st g) (normal : ¬ (a.t = 1 ∧ l = 3)) :
    Pushed w (enqueue p (slot p (sub a.t (countOf h)) (valueWord w g)) g)
      l b n lt rt a h x st g (entry p (slot p (other a.t (countOf h)) (valueWord w g))).toNat := by
  have width := Geometry.width d.site.layer d.site.atTree
  rw [if_neg normal] at width
  have loaded := d.loaded post.same
  have slots := loaded.apart
  have endR := loaded.upper
  have fan : Search.Init.fan b = 2^b := by rw [Search.Init.fan,min_eq_left width]
  have endL : (left a b).bid + Search.Init.fan b ≤ 160000 := by omega
  have v := post.same.values _ _ d.id.2 trivial d.value
  have vL := Geometry.index v width loaded.firstWord loaded.firstSlots endL
  have vR := Geometry.index v width loaded.secondWord loaded.secondSlots (by omega)
  rw [post.value] at vL vR
  rw [fan] at slots endR endL
  have limit := Nat.mod_lt x.val.toNat (Nat.two_pow_pos b)
  have lhs := (d.tables post.same).first
  have rhs := (d.tables post.same).second
  rw [Lane,if_neg normal] at lhs rhs
  have lo := loaded.left.first
  have rightLo := loaded.right.first
  unfold leftBase at lo
  unfold rightBase at rightLo
  have diff := Alloc.apart d.site.first.atTree d.site.childIndices.1
    d.site.second.atTree d.site.childIndices.2 (show 2*a.t ≠ 2*a.t+1 by omega)
  have lens := semanticLengths d.pre
  have limits := d.limits
  have target := d.target
  have bound := d.id.2
  rw [fresh] at target
  rw [sub,other,d.parity]
  by_cases eq : h.xs.length = h.ys.length
  · rw [if_pos eq,Nat.add_zero,Nat.sub_zero,vL,vR]
    rw [if_pos eq,leftBase] at target
    rw [if_pos eq] at limits
    have otherTab := lhs.apart (x:=x) rhs (by omega) endL (by omega) (.inl slots) (by omega)
    have ownTab := lhs.push (x:=x) (by omega) (by omega) endL
    rw [← target] at otherTab ownTab
    refine d.pushed post (by omega) (.inl ⟨by omega,by omega⟩) (lhs _ limit) ?_ ?_ ?_ ?_
    · intro j hj
      have bounds := group_range hj
      exact d.site.leftLink bounds.1 (by unfold leftBase;omega)
    · rw [accept,if_pos eq]
      exact ⟨by rw [Lane,if_neg normal];exact ownTab,by rw [Lane,if_neg normal];exact otherTab⟩
    · rw [oppositeGroup,if_pos eq]
      exact (otherTab _ limit).links
    · rw [oppositeGroup,if_pos eq]
      exact rhs _ limit
  · simp only [if_neg eq,Nat.sub_self,Nat.add_zero,vR,vL]
    rw [if_neg eq,rightBase] at target
    rw [if_neg eq] at limits
    have otherTab := rhs.apart (x:=x) lhs (by omega) (by omega) endL (.inr slots) (by omega)
    have ownTab := rhs.push (x:=x) (by omega) (by omega) (by omega)
    rw [← target] at otherTab ownTab
    refine d.pushed post (by omega) (.inr ⟨by omega,by omega⟩) (rhs _ limit) ?_ ?_ ?_ ?_
    · intro j hj
      have bounds := group_range hj
      exact d.site.rightLink bounds.1 (by unfold rightBase;omega)
    · rw [accept,if_neg eq]
      exact ⟨by rw [Lane,if_neg normal];exact otherTab,by rw [Lane,if_neg normal];exact ownTab⟩
    · rw [oppositeGroup,if_neg eq]
      exact (otherTab _ limit).links
    · rw [oppositeGroup,if_neg eq]
      exact lhs _ limit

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

/-! ## Delivery of ordinary bucket heads and retained queue suffix -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w p : MachineState} {g first slotId op : ℕ} {x : VT}

def release (u : MachineState) (ix first : ℕ) :=
  let v := setCursorTo u ix first
  if first = 0 then v else popped v ix first

theorem cursorOther {j : ℕ} (hi : ix < 1024) (hj : j < 14) (ne : j ≠ 8) :
    (setCursorTo u ix first).getMem (field ix j) = u.getMem (field ix j) := by
  have x := tree_valid hi hj
  have y := tree_valid hi (f:=8) (by decide)
  exact MachineState.getMem_setMem_ne (by
    rw [ne_eq,BitVec.toNat_eq,field,field,x.1.nat,y.1.nat];unfold treeAt;omega)

theorem releaseFrame {ids : List ℕ} (hi : ix < 1024) (links : Search.Links u nextBase ids)
    (head : first = Search.headId ids) (m : f.mem = (release u ix first).mem) :
    Same u f (exceptRow ix) ∧ f.getMem (field ix 6) = u.getMem (field ix 6) ∧
      f.getMem (field ix 9) = u.getMem (field ix 9) ∧
      f.getMem (field ix 8) = addr (Search.headId ids.tail) := by
  have atF (q : Word) : f.getMem q = (release u ix first).getMem q := by
    unfold MachineState.getMem;rw [m]
  have keep (j : ℕ) (hj : j < 14) (ne : j ≠ 8) : f.getMem (field ix j) = u.getMem (field ix j) := by
    rw [atF,release]
    split
    · exact cursorOther hi hj ne
    · exact (cursorOther hi hj ne).trans (cursorOther hi hj ne)
  refine ⟨?_,keep 6 (by decide) (by decide),keep 9 (by decide) (by decide),?_⟩
  · apply Same.trans _ (.ofMem m)
    rw [release]
    split
    · exact cellSet hi
    · exact (cellSet hi).trans (cellPop hi)
  · rw [atF,head]
    cases ids with
    | nil =>
      change (setCursorTo u ix 0).getMem (field ix 8) = addr 0
      exact MachineState.getMem_setMem_eq
    | cons y ys =>
      have ny := links.1.ne'
      change (release u ix y).getMem (field ix 8) = addr (Search.headId ys)
      simp only [release,if_neg ny,popped,MachineState.getMem_setMem_eq]
      rw [(cellSet (s:=u) (g:=y) hi).link _ links.2.1 trivial]
      exact congrArg addr (headNumber links)

theorem carrySuffix {ids : List ℕ} {ps : List (VT × VT)} {count : Word}
    (hi : ix < 1024) (keep : Keeps ix w f) (rel : List.Forall₂ (Matches w ix count g) ids ps) :
    List.Forall₂ (Matches f ix count g) ids.tail ps.tail := by
  have moved := Matches.all rel (Archive.keeps keep hi)
  cases moved with
  | nil => exact .nil
  | cons _ rr => exact rr

theorem Pushed.retained (pr : Pushed w u l b n lt rt a h x st g first)
    (d : Growth w pos l b n lt rt a es h x st g) (keep : Keeps a.t w f)
    (m : f.mem = (release u a.t first).mem) :
    Same w f (untouched a b n lt rt) ∧
    Local f l b n lt rt a {accept b h x st with q := (accept b h x st).q.tail} := by
  obtain ⟨same,cnt,off,head⟩ := releaseFrame d.site.high pr.links pr.head m
  have tables := pr.tables.move d.site (semanticLengths d.live) same
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have lim := d.site.span
  have rem : Search.Links u nextBase (oppositeGroup a b lt rt h x).tail := by
    have links := pr.links
    generalize oppositeGroup a b lt rt h x = ids at links ⊢
    cases ids with
    | nil => trivial
    | cons => exact links.2.2.2
  have own := homeBounds d.atHome
  refine ⟨pr.same.trans (same.restrict (untouchedRow ..)),cnt.trans pr.count,
    ⟨tables.first,tables.second⟩,
    ⟨d.recorded.first.move (Archive.keeps keep d.site.high),
      d.recorded.second.move (Archive.keeps keep d.site.high)⟩,g,_,head,
    chainMove rem (fun j hj => same.link _ (member_bound32 rem hj) trivial),
    fun _ => ⟨off.trans pr.off,own⟩,?_,?_⟩
  · exact fun _ hj => d.groupHome (List.mem_of_mem_tail hj)
  · exact carrySuffix d.site.high keep d.pairs

theorem Context.ordinary (ctx : Context s w pos l xs b n lt rt a es t h x st g)
    (pr : Pushed w (enqueue p slotId g) l b n lt rt a h x st g (entry p op).toNat) :
    AfterWrite v w a.t (accept b h x st) (queueStep p a.t slotId op g)
      (LiveAt s pos l xs b n lt rt a es t) (FilledAt s pos l b n lt rt a es t) := by
  have links := pr.links
  have rel := ctx.pairs
  have head := pr.head
  generalize opp : oppositeGroup a b lt rt h x = ids at links rel head
  generalize q : (accept b h x st).q = ps at rel
  cases rel with
  | nil =>
    have no : (queueStep p a.t slotId op g).matchId = 0 := head
    rw [AfterWrite,if_pos no]
    refine ⟨q,?_⟩
    intro f m keep
    obtain ⟨same,loc⟩ := pr.retained ctx.toGrowth keep m
    apply ctx.again keep same
    have eq : (accept b h x st).q.tail = (accept b h x st).q := by rw [q];rfl
    rw [eq] at loc
    exact loc
  | @cons y pair ys qs mat _ =>
    have yes : (queueStep p a.t slotId op g).matchId = y := head
    have ne : (queueStep p a.t slotId op g).matchId ≠ 0 := yes.symm ▸ links.1.ne'
    rw [AfterWrite,if_neg ne]
    refine ⟨by rw [q];simp,?_⟩
    intro f m keep ret
    obtain ⟨same,loc⟩ := pr.retained ctx.toGrowth keep m
    rw [yes] at ret
    rw [q,List.tail_cons] at loc
    exact ctx.hit q mat ⟨links.1,links.2.1⟩ keep same (fun _ => loc) ret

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

/-! ## Packed half-word bucket updates at the last layer -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w p : MachineState} {g d d' tag : ℕ} {x : VT} {ys : List VT}

def savedAt (p : MachineState) (d tag j : ℕ) :=
  if half p (bucket d tag) = 0 then writeH p (bucket d tag) j else p

theorem saved_half {tag' j : ℕ} (p : MachineState)
    (hd : d < 2) (hd' : d' < 2) (ht : tag < 2^19) (ht' : tag' < 2^19) (hj : j < 2^16) :
    half (savedAt p d tag j) (bucket d' tag') =
      if d' = d ∧ tag' = tag ∧ half p (bucket d tag) = 0 then j
      else half p (bucket d' tag') := by
  have eq : bucket d' tag' = bucket d tag ↔ d' = d ∧ tag' = tag := by unfold bucket;omega
  rw [savedAt]
  split
  · next zero =>
    rw [half_write _ (bucketBounds hd ht).1 (bucketBounds hd' ht').1 _ hj]
    simp only [eq,zero,and_true]
  · next ne => rw [if_neg (fun e => ne e.2.2)]

theorem Compressed.push (tab : Compressed p d base b ys) (sideOK : d < 2)
    (width : b ≤ 19) (length : ys.length+1 < 2^16) (x : VT) :
    Compressed (savedAt p d (x.val.toNat % 2^b) (ys.length+1)) d base b (ys++[x]) := by
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) width
  have tag := Nat.mod_lt x.val.toNat (Nat.two_pow_pos b)
  intro k hk
  rw [saved_half _ sideOK sideOK (tag.trans_le hi) (hk.trans_le hi) length,
    tab _ tag,tab _ hk,group_append]
  by_cases eq : x.val.toNat % 2^b = k
  · subst k
    cases group b (x.val.toNat % 2^b) base ys with
    | nil => simp [localHead]
    | cons => simp [localHead]
  · simp [eq,Ne.symm eq]

theorem Compressed.other {j : ℕ} (tab : Compressed p d base b ys) (sideOK : d < 2)
    (width : b ≤ 19) (hd' : d' < 2) (ne : d ≠ d') (ht : tag < 2^19) (hj : j < 2^16) :
    Compressed (savedAt p d' tag j) d base b ys := by
  intro k hk
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) width
  rw [saved_half _ hd' sideOK ht (hk.trans_le hi) hj,if_neg (fun e => ne e.1),tab _ hk]

theorem local_global {i : ℕ} {ids : List ℕ}
    (eq : group b tag base ys = i::ids) :
    base + localHead base (i::ids) - 1 = i := by
  have := group_range (show i ∈ group b tag base ys by rw [eq];simp)
  rw [localHead];omega

theorem clearWord {j : ℕ} (hd : d < 2) (ht : tag < 2^19)
    (m : f.mem = (savedAt p d tag j).mem) (q : Word)
    (away : q.toNat < 7128464 ∨ 9225616 ≤ q.toNat) :
    f.getMem q = p.getMem q := by
  have h : f.getMem q = (savedAt p d tag j).getMem q := by unfold MachineState.getMem;rw [m]
  rw [h,savedAt]
  split
  · have bounds := bucketBounds hd ht
    exact MachineState.getMem_setMem_ne (by rw [ne_eq,BitVec.toNat_eq,bounds.1.floor];omega)
  · rfl

theorem Same.saved {j : ℕ} (root : a.t = 1) (hd : d < 2) (ht : tag < 2^19)
    (m : f.mem = (savedAt p d tag j).mem) :
    Same p f (untouched a b n lt rt) := by
  have keep : Keeps a.t p f := fun q h => clearWord hd ht m q h.2.2.1
  have hi : a.t < 1024 := by omega
  refine ⟨Archive.keeps keep hi,fun _ hj _ => .keeps keep hi hj,
    fun _ => dirtyEq (clearWord hd ht m _ (.inl (by decide))),fun q lo => keep q (.outside hi (.inl (by omega))),
    fun _ q pin => clearWord hd ht m q (by unfold SearchPin at pin;omega),
    fun i k hi hk _ => clearWord hd ht m _ (.inl ?_),fun i _ h _ => keep.value hi h,
    fun _ _ _ _ _ _ => keep.rep hi,?_,?_,?_,fun ne => (ne root).elim⟩
  · have ok := tree_valid hi hk
    rw [field,ok.1.nat];omega
  · intro i bound _
    have ok := keyBounds bound
    rw [SignerFill.entry,key,MachineState.getWord32,clearWord hd ht m _ (by rw [ok.1.floor];omega)]
    rfl
  · intro i bound _
    have ok := tailBounds bound
    rw [lastId,tail,MachineState.getWord32,clearWord hd ht m _ (by rw [ok.1.floor];omega)]
    rfl
  · intro i bound _
    have ok := linkBounds bound
    rw [nextId,MachineState.getWord32,show Search.ptr32 nextBase i = addr (nextBase+4*i) from rfl,
      clearWord hd ht m _ (by rw [ok.1.floor];omega)]
    rfl

def memo (p : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (value : Word) :=
  savedAt p (side count) (topTag p ix value).toNat (localEntry p ix count g)

theorem Growth.memoized (d : Growth w pos l b n lt rt a es h x st g)
    (post : PostedData w p a b h x st g) (special : a.t = 1 ∧ l = 3) :
    Tables (memo p a.t (countOf h) g (valueWord w g)) l b lt rt a (accept b h x st) := by
  have areas := d.loaded post.same
  obtain ⟨low,high⟩ := loadedBases areas
  have width := (d.mask post.same).2
  have tag := (Nat.mod_lt x.val.toNat (Nat.two_pow_pos b)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) width)
  have lhs := (d.tables post.same).first
  have rhs := (d.tables post.same).second
  rw [Lane,if_pos special] at lhs rhs
  rw [memo,d.tag post.same,localEntry,sub,d.parity,d.target,fresh,accept]
  have limits := d.limits
  by_cases e : h.xs.length = h.ys.length
  · rw [if_pos e] at limits
    have len : h.xs.length+1 < 2^16 := by have := areas.left.limit;omega
    simp only [if_pos e,Nat.add_zero,low,Nat.add_sub_cancel_left]
    exact ⟨by rw [Lane,if_pos special];exact lhs.push (by decide) width len x,
      by rw [Lane,if_pos special];exact rhs.other (by decide) width (by decide) (by decide) tag len⟩
  · rw [if_neg e] at limits
    have len : h.ys.length+1 < 2^16 := by have := areas.right.limit;omega
    simp only [if_neg e,high,Nat.add_sub_cancel_left]
    exact ⟨by rw [Lane,if_pos special];exact lhs.other (by decide) width (by decide) (by decide) tag len,
      by rw [Lane,if_pos special];exact rhs.push (by decide) width len x⟩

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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipEmptyCode : List (BitVec 32) := [
  0x60070a63#32]

shrincs_block bTipEmptyRun := symRun {noAlias := true} bTipEmptyCode 0x4160#64 1

theorem bTipEmpty_at : CodeAt signImage 0x4160#64 bTipEmptyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def bTipNoListCode : List (BitVec 32) := [
  0x00000993#32, 0x00098513#32]

shrincs_block bTipNoListRun := symRun {noAlias := true} bTipNoListCode 0x4774#64 2

theorem bTipNoList_at : CodeAt signImage 0x4774#64 bTipNoListCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 16 instructions, 16 ordinary cycles. -/
def bTipListCode : List (BitVec 32) := [
  0x050a3503#32, 0xfff00593#32, 0x0205d593#32, 0x028a3603#32, 0x015506b3#32,
  0x00269693#32, 0x00b777b7#32, 0x17078793#32, 0x00d786b3#32, 0x00c70733#32,
  0x008cc7b7#32, 0x59078793#32, 0x00bcb837#32, 0x13080813#32, 0x00060893#32,
  0x0180006f#32]

shrincs_block bTipListRun := symRun {noAlias := true} bTipListCode 0x4164#64 16

theorem bTipList_at : CodeAt signImage 0x4164#64 bTipListCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def bTipNextCode : List (BitVec 32) := [
  0x00468693#32, 0x00188893#32, 0x00160613#32, 0x00150513#32, 0x02e88c63#32]

shrincs_block bTipNextRun := symRun {noAlias := true} bTipNextCode 0x41a4#64 5

theorem bTipNext_at : CodeAt signImage 0x41a4#64 bTipNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem tip_empty_steps {s : MachineState} (hp : s.pc = 0x4160)
    (hn : s.getReg .x14 = 0#64) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x477c ∧ u.getReg .x10 = 0 ∧
      RegsPreserved [.x10,.x19] s u ∧ u.mem = s.mem := by
  let v := bTipEmptyRun.res.toState s
  have hv := symRun_sound bTipEmptyRun bTipEmpty_at s hp (by trivial)
  have hpc : v.pc = 0x4774 := by
    change (if s.getReg .x14 == 0#64 then 0x4774#64 else 0x4164#64) = _
    rw [hn];rfl
  have hr : RegsPreserved [] s v := SymState.regsPreserved (st:=bTipEmptyRun.res.st) rfl _ _
  refine ⟨_,hv.trans (symRun_sound bTipNoListRun bTipNoList_at v hpc (by trivial)),rfl,rfl,
    hr.trans (SymState.regsPreserved (clob:=[.x10,.x19]) (st:=bTipNoListRun.res.st) rfl _ _)
      (by intro r h;cases h) (fun _ g => g),rfl⟩

def firstBase : ℕ := 12022128
def cleanBase : ℕ := 12366128
theorem firstRoom : room32 firstBase 86000 := by unfold room32;decide
theorem cleanRoom : room32 cleanBase 86000 := by unfold room32;decide

theorem add_word (a b : ℕ) : word a + word b = word (a+b) := bv_ofNat_add _ _

theorem ptr_word (b j : ℕ) : (word j <<< 2) + word b = ptr32 b j := by
  change (word j <<< 2) + word b = word (b+4*j)
  rw [add_comm,← add_word]
  congr 1
  rw [BitVec.toNat_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,word,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  change (j % 2^64 * 4) % 2^64 = (4*j)%2^64
  simp only [Nat.mul_comm 4 j]
  calc
    (j % 2^64 * 4) % 2^64 = (j % 2^64 * (4%2^64)) % 2^64 := by rfl
    _ = (j*4)%2^64 := (Nat.mul_mod _ _ _).symm

theorem ptr_succ (b j : ℕ) : ptr32 b j + 4#64 = ptr32 b (j+1) := by
  change word (b+4*j) + word 4 = word (b+4*(j+1))
  rw [add_word,Nat.mul_succ,Nat.add_assoc]

theorem low_id {i : ℕ} (hi : i < 160000) : (word i <<< 32) >>> 32 = word i := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
  omega

structure ListRegs (s : MachineState) (t mid count endId i : ℕ) : Prop where
  row : s.getReg .x20 = rowAddr t 0
  m : s.getReg .x21 = word mid
  id : s.getReg .x12 = word i
  it : s.getReg .x17 = word i
  pos : s.getReg .x10 = word count
  out : s.getReg .x13 = ptr32 firstBase (mid+count)
  stop : s.getReg .x14 = word endId
  flag : s.getReg .x15 = word 9225616
  mask : s.getReg .x11 = 4294967295
  clean : s.getReg .x16 = word cleanBase

/-- Lists begin at the current first-list length and at the row's ID base. -/
theorem tip_list_start {s : MachineState} {t m n f k : ℕ}
    (hp : s.pc = 0x4160) (ht : t < 1024) (hrow : s.getReg .x20 = rowAddr t 0)
    (hm : s.getReg .x21 = word m) (hn : s.getReg .x14 = word n) (hnpos : 0 < n)
    (hlimit : n < 160000)
    (hf : s.getMem (rowAddr t 10) = word f) (hk : s.getMem (rowAddr t 5) = word k) :
    ∃ u, Steps signImage s 17 17 u ∧ u.pc = 0x41b8 ∧
      ListRegs u t m f (k+n) k ∧
      RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17] s u ∧ u.mem = s.mem := by
  let v := bTipEmptyRun.res.toState s
  have hv := symRun_sound bTipEmptyRun bTipEmpty_at s hp (by trivial)
  have hnz : s.getReg .x14 ≠ 0#64 := by
    rw [hn,ne_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_zero]
    omega
  have hpc : v.pc = 0x4164 := by
    change (if s.getReg .x14 == 0#64 then 0x4774#64 else 0x4164#64) = _
    have he : (s.getReg .x14 == 0#64) = false := Bool.eq_false_iff.mpr (fun g => hnz (beq_iff_eq.mp g))
    rw [he];rfl
  let u := bTipListRun.res.toState v
  have h5 : v.getReg .x20 + 40#64 = rowAddr t 5 := by rw [show v.getReg .x20 = _ from hrow];exact row_offset t 5
  have h10 : v.getReg .x20 + 80#64 = rowAddr t 10 := by rw [show v.getReg .x20 = _ from hrow];exact row_offset t 10
  have ho : bTipListRun.res.obligs v := by
    simp only [Result.obligs,bTipListRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5,h10]
    exact ⟨row_valid ht (by decide),row_valid ht (by decide)⟩
  have hbase : v.getMem (v.getReg .x20 + 40#64) = word k := by rw [h5];exact hk
  have hfirst : v.getMem (v.getReg .x20 + 80#64) = word f := by rw [h10];exact hf
  refine ⟨u,hv.trans (symRun_sound bTipListRun bTipList_at v hpc ho),rfl,
    ⟨hrow,hm,hbase,hbase,hfirst,?_,?_,rfl,rfl,rfl⟩,?_,rfl⟩
  · change ((v.getMem (v.getReg .x20 + 80#64) + v.getReg .x21) <<< 2) + word firstBase = _
    rw [hfirst,show v.getReg .x21 = word m from hm,add_comm (word f) (word m),add_word,ptr_word]
  · change v.getReg .x14 + v.getMem (v.getReg .x20 + 40#64) = _
    rw [show v.getReg .x14 = word n from hn,hbase,add_comm (word n) (word k),add_word]
  · exact (SymState.regsPreserved (clob:=[]) (st:=bTipEmptyRun.res.st) rfl _ _).trans
      (SymState.regsPreserved (st:=bTipListRun.res.st) rfl _ _) (by intro r h;cases h) (fun _ g => g)

theorem ListRegs.move {s u : MachineState} {t m k stop i : ℕ}
    (h : ListRegs s t m k stop i) (hg : RegsPreserved [.x6,.x5] s u) :
    ListRegs u t m k stop i :=
  ⟨(hg _ (by decide)).trans h.row,(hg _ (by decide)).trans h.m,
    (hg _ (by decide)).trans h.id,(hg _ (by decide)).trans h.it,
    (hg _ (by decide)).trans h.pos,(hg _ (by decide)).trans h.out,
    (hg _ (by decide)).trans h.stop,(hg _ (by decide)).trans h.flag,
    (hg _ (by decide)).trans h.mask,(hg _ (by decide)).trans h.clean⟩

theorem tip_list_next {s : MachineState} {t m k stop i : ℕ}
    (hp : s.pc = 0x41a4) (h : ListRegs s t m k stop i)
    (hi : i < 160000) (hs : stop ≤ 160000) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if i+1 = stop then 0x41ec else 0x41b8) ∧
      ListRegs u t m (k+1) stop (i+1) ∧
      RegsPreserved [.x12,.x10,.x13,.x17] s u ∧ u.mem = s.mem := by
  let u := bTipNextRun.res.toState s
  have hiw : word i + 1#64 = word (i+1) := add_word _ _
  have hkw : word k + 1#64 = word (k+1) := add_word _ _
  have hqw : ptr32 firstBase (m+k) + 4#64 = ptr32 firstBase (m+(k+1)) := by
    rw [ptr_succ,Nat.add_assoc]
  refine ⟨u,symRun_sound bTipNextRun bTipNext_at s hp (by trivial),?_,
    ⟨h.row,h.m,?_,?_,?_,?_,h.stop,h.flag,h.mask,h.clean⟩,
    SymState.regsPreserved (st:=bTipNextRun.res.st) rfl _ _,rfl⟩
  · change (if (s.getReg .x17 + 1#64) == s.getReg .x14 then 0x41ec#64 else 0x41b8#64) = _
    rw [h.it,hiw,h.stop]
    simp only [beq_iff_eq]
    have he : word (i+1) = word stop ↔ i+1 = stop := by
      rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    simp only [he]
    rfl
  · change s.getReg .x12 + 1#64 = _
    rw [h.id,hiw]
  · change s.getReg .x17 + 1#64 = _
    rw [h.it,hiw]
  · change s.getReg .x10 + 1#64 = _
    rw [h.pos,hkw]
  · change s.getReg .x13 + 4#64 = _
    rw [h.out,hqw]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)

/-- 2 instructions, 2 ordinary cycles. -/
def bTipFlagAddrCode : List (BitVec 32) := [
  0x00b8f2b3#32, 0x005782b3#32]

shrincs_block bTipFlagAddrRun := symRun {noAlias := true} bTipFlagAddrCode 0x41b8#64 2

theorem bTipFlagAddr_at : CodeAt signImage 0x41b8#64 bTipFlagAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipSkipCode : List (BitVec 32) := [
  0xfc029ee3#32]

shrincs_block bTipSkipRun := symRun {noAlias := true} bTipSkipCode 0x41c8#64 1

theorem bTipSkip_at : CodeAt signImage 0x41c8#64 bTipSkipCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def bTipCleanAddrCode : List (BitVec 32) := [
  0x058a3283#32, 0x00128313#32, 0x046a3c23#32, 0x015282b3#32, 0x00229293#32,
  0x005802b3#32]

shrincs_block bTipCleanAddrRun := symRun {noAlias := true} bTipCleanAddrCode 0x41cc#64 6

theorem bTipCleanAddr_at : CodeAt signImage 0x41cc#64 bTipCleanAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipJumpCode : List (BitVec 32) := [
  0xfbdff06f#32]

shrincs_block bTipJumpRun := symRun {noAlias := true} bTipJumpCode 0x41e8#64 1

theorem bTipJump_at : CodeAt signImage 0x41e8#64 bTipJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def bTipFlagLoadCode : List (BitVec 32) := [
  0x0002c283#32]

theorem bTipFlagLoad_at : CodeAt signImage 0x41c0#64 bTipFlagLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipFirstWriteCode : List (BitVec 32) := [
  0x00c6a023#32]

theorem bTipFirstWrite_at : CodeAt signImage 0x41c4#64 bTipFirstWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipWriteCleanCode : List (BitVec 32) := [
  0x00c2a023#32]

theorem bTipWriteClean_at : CodeAt signImage 0x41e4#64 bTipWriteCleanCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def flagAddr (i : ℕ) := word 9225616 + word i

theorem flag_nat {i : ℕ} (hi : i < 160000) : (flagAddr i).toNat = 9225616+i := by
  rw [flagAddr,word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem valid_flag {i : ℕ} (hi : i < 160000) : accessValid (flagAddr i) 1 = true := by
  apply accessValid_of_nat <;> rw [flag_nat hi]
  · unfold MEMORY_BYTES;omega
  · omega

theorem mask_id {i : ℕ} (hi : i < 160000) : word i &&& 4294967295 = word i := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,show (4294967295:Word).toNat = 2^32-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,word,BitVec.toNat_ofNat]
  omega

def cleanCount (s : MachineState) (t : ℕ) := (s.getMem (rowAddr t 11)).toNat
def keepId (s : MachineState) (i : ℕ) := s.getByte (flagAddr i) = 0#8

instance (s : MachineState) (i : ℕ) : Decidable (keepId s i) := by
  unfold keepId
  infer_instance

def writeFirst (s : MachineState) (m k i : ℕ) :=
  s.setWord32 (ptr32 firstBase (m+k)) (BitVec.ofNat 32 i)

def writeClean (s : MachineState) (t m c i : ℕ) :=
  (s.setMem (rowAddr t 11) (word (c+1))).setWord32 (ptr32 cleanBase (m+c)) (BitVec.ofNat 32 i)

def listItem (s : MachineState) (t m k i : ℕ) : MachineState :=
  let w := writeFirst s m k i
  if keepId s i then writeClean w t m (cleanCount s t) i else w

theorem first_count {s : MachineState} {t m k i : ℕ}
    (ht : t < 1024) (hk : m+k < 86000) :
    (writeFirst s m k i).getMem (rowAddr t 11) = s.getMem (rowAddr t 11) := by
  unfold writeFirst MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide),alignToDword_toNat,ptr32_nat firstRoom hk.le]
  unfold firstBase
  omega

theorem load_flag {s : MachineState} {i : ℕ} (hp : s.pc = 0x41b8)
    (hi : i < 160000) (hx : s.getReg .x17 = word i) (hb : s.getReg .x15 = word 9225616)
    (mask : s.getReg .x11 = 4294967295) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x41c4 ∧
      u.getReg .x5 = (s.getByte (flagAddr i)).zeroExtend 64 ∧
      RegsPreserved [.x5] s u ∧ u.mem = s.mem := by
  let v := bTipFlagAddrRun.res.toState s
  have hv := symRun_sound bTipFlagAddrRun bTipFlagAddr_at s hp (by trivial)
  have haddr : v.getReg .x5 + signExtend12 0 = flagAddr i := by
    change (s.getReg .x15 + (s.getReg .x17 &&& s.getReg .x11)) + 0#64 = _
    rw [hx,hb,mask,mask_id hi,show 0#64 = (0 : Word) by rfl,add_zero]
    rfl
  have hf : fetch signImage v = some (.base (.LBU .x5 .x5 0)) :=
    CodeAt.fetch_at bTipFlagLoad_at 0 0x0002c283#32 rfl v rfl
  have hstep := Steps.of_lbu hf (by rw [haddr];exact valid_flag hi)
  rw [haddr] at hstep
  refine ⟨_,hv.trans hstep,rfl,rfl,?_,rfl⟩
  intro r h
  cases r <;> first | rfl | simp at h

theorem write_first_steps {s : MachineState} {m k i : ℕ}
    (hp : s.pc = 0x41c4) (hptr : s.getReg .x13 = ptr32 firstBase (m+k))
    (ha : s.getReg .x12 = word i) (hk : m+k < 86000) :
    Steps signImage s 1 1 ((writeFirst s m k i).setPC 0x41c8) := by
  have hf : fetch signImage s = some (.base (.SW .x13 .x12 0)) :=
    CodeAt.fetch_at bTipFirstWrite_at 0 0x00c6a023#32 rfl s hp
  have haddr : s.getReg .x13 + signExtend12 0 = ptr32 firstBase (m+k) := by
    change s.getReg .x13 + (0 : Word) = _
    rw [add_zero,hptr]
  have hs := sw_step hf haddr ha (ptr32_valid firstRoom hk)
  rwa [trunc_word,hp] at hs

theorem zero_extend_test (b : BitVec 8) : b.zeroExtend 64 = 0#64 ↔ b = 0#8 := by
  rw [BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_zero,
    BitVec.toNat_eq,BitVec.toNat_zero]
  have h := b.isLt
  omega

theorem dup_test {s : MachineState} {b : BitVec 8}
    (hp : s.pc = 0x41c8) (hb : s.getReg .x5 = b.zeroExtend 64) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = (if b = 0#8 then 0x41cc else 0x41a4) ∧
      RegsPreserved [] s u ∧ u.mem = s.mem := by
  let u := bTipSkipRun.res.toState s
  refine ⟨u,symRun_sound bTipSkipRun bTipSkip_at s hp (by trivial),?_,
    SymState.regsPreserved (st:=bTipSkipRun.res.st) rfl _ _,rfl⟩
  change (if s.getReg .x5 != 0#64 then 0x41a4#64 else 0x41cc#64) = _
  rw [hb]
  by_cases hz : b = 0#8
  · rw [if_pos hz,(zero_extend_test b).mpr hz];rfl
  · have he : (b.zeroExtend 64 != 0#64) = true := bne_iff_ne.mpr (fun g => hz ((zero_extend_test b).mp g))
    rw [if_neg hz,he];rfl

theorem write_clean_steps {s : MachineState} {t m c i : ℕ} (hp : s.pc = 0x41cc)
    (ht : t < 1024) (hrow : s.getReg .x20 = rowAddr t 0)
    (hm : s.getReg .x21 = word m) (ha : s.getReg .x12 = word i)
    (hcBase : s.getReg .x16 = word cleanBase) (hn : s.getMem (rowAddr t 11) = word c)
    (hc : m+c < 86000) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x41a4 ∧
      RegsPreserved [.x6,.x5] s u ∧ u.mem = (writeClean s t m c i).mem := by
  let v := bTipCleanAddrRun.res.toState s
  have hoff : s.getReg .x20 + 88#64 = rowAddr t 11 := by rw [hrow];exact row_offset t 11
  have ho : bTipCleanAddrRun.res.obligs s := by
    simp only [Result.obligs,bTipCleanAddrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hoff]
    exact row_valid ht (by decide)
  have hv := symRun_sound bTipCleanAddrRun bTipCleanAddr_at s hp ho
  have haddr : v.getReg .x5 + signExtend12 0 = ptr32 cleanBase (m+c) := by
    change (s.getReg .x16 + ((s.getMem (s.getReg .x20 + 88#64) + s.getReg .x21) <<< 2)) + 0#64 = _
    rw [hcBase,hoff,hn,hm,add_comm (word c) (word m),add_word,
      show 0#64 = (0 : Word) by rfl,add_zero,add_comm,ptr_word]
  have hvG : RegsPreserved [.x6,.x5] s v :=
    SymState.regsPreserved (st:=bTipCleanAddrRun.res.st) rfl _ _
  have hf : fetch signImage v = some (.base (.SW .x5 .x12 0)) :=
    CodeAt.fetch_at bTipWriteClean_at 0 0x00c2a023#32 rfl v rfl
  have hmem : v.mem = (s.setMem (rowAddr t 11) (word (c+1))).mem := by
    funext q
    change v.getMem q = (s.setMem (rowAddr t 11) (word (c+1))).getMem q
    simp only [v,Result.toState,SymState.toState_getMem,bTipCleanAddrRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,hoff,hn]
    have ha1 : word c + 1#64 = word (c+1) := add_word _ _
    rw [ha1]
    by_cases hq : q = rowAddr t 11
    · rw [hq,if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg hq,MachineState.getMem_setMem_ne hq]
  let w := ((v.setWord32 (ptr32 cleanBase (m+c)) (BitVec.ofNat 32 i)).setPC 0x41e8)
  have hw : Steps signImage v 1 1 w := by
    have hstep := sw_step hf haddr ((hvG _ (by decide)).trans ha) (ptr32_valid cleanRoom hc)
    rw [trunc_word] at hstep
    exact hstep
  let u := bTipJumpRun.res.toState w
  have hu := symRun_sound bTipJumpRun bTipJump_at w rfl (by trivial)
  refine ⟨u,hv.trans (hw.trans hu),rfl,?_,?_⟩
  · exact hvG.trans (SymState.regsPreserved (clob:=[]) (st:=bTipJumpRun.res.st) rfl _ _)
      (fun _ g => g) (by intro r g;cases g)
  · change (v.setWord32 (ptr32 cleanBase (m+c)) (BitVec.ofNat 32 i)).mem = _
    simp only [MachineState.setWord32,MachineState.setMem,MachineState.getMem,writeClean,hmem]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)

/-- 3 instructions, 3 ordinary cycles. -/
def bTipCloseCode : List (BitVec 32) := [
  0x00000993#32, 0x04aa3823#32, 0x5840006f#32]

shrincs_block bTipCloseRun := symRun {noAlias := true} bTipCloseCode 0x41ec#64 3

theorem bTipClose_at : CodeAt signImage 0x41ec#64 bTipCloseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bTipOutCode : List (BitVec 32) := [
  0x00098513#32]

shrincs_block bTipOutRun := symRun {noAlias := true} bTipOutCode 0x4778#64 1

theorem bTipOut_at : CodeAt signImage 0x4778#64 bTipOutCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- Each installed ID enters the first list. A clear duplicate flag additionally
appends the ID to the clean list and increments the clean count. -/
theorem tip_list_item {s : MachineState} {t m k stop i : ℕ}
    (hp : s.pc = 0x41b8) (h : ListRegs s t m k stop i) (ht : t < 1024) (hi : i < 160000)
    (hf : m+k < 86000) (hc : m+cleanCount s t < 86000) :
    ∃ u n, Steps signImage s n n u ∧ n = (if keepId s i then 13 else 5) ∧
      u.pc = 0x41a4 ∧ RegsPreserved [.x6,.x5] s u ∧ u.mem = (listItem s t m k i).mem := by
  obtain ⟨v,hv,hvp,hflag,hvg,hvm⟩ := load_flag hp hi h.it h.flag h.mask
  let w := (writeFirst v m k i).setPC 0x41c8
  have hw : Steps signImage v 1 1 w :=
    write_first_steps hvp ((hvg _ (by decide)).trans h.out) ((hvg _ (by decide)).trans h.id) hf
  obtain ⟨a,ha,hap,hag,ham⟩ := dup_test (s:=w) rfl hflag
  have hgs : RegsPreserved [.x6,.x5] s a :=
    hvg.trans hag (by intro r g;cases r <;> first | decide | simp at g) (by intro r g;cases g)
  have hawm : a.mem = (writeFirst s m k i).mem := by
    rw [ham]
    simp only [w,writeFirst,MachineState.setPC,MachineState.setWord32,MachineState.setMem,
      MachineState.getMem,hvm]
  by_cases hkeep : keepId s i
  · have hclear : s.getByte (flagAddr i) = 0#8 := hkeep
    rw [if_pos hclear] at hap
    have hread : a.getMem (rowAddr t 11) = word (cleanCount s t) := by
      rw [show a.getMem (rowAddr t 11) = (writeFirst s m k i).getMem (rowAddr t 11) by
        simp only [MachineState.getMem,hawm],first_count ht hf]
      rw [cleanCount,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨u,hu,hup,hug,hum⟩ := write_clean_steps hap ht ((hgs _ (by decide)).trans h.row)
      ((hgs _ (by decide)).trans h.m) ((hgs _ (by decide)).trans h.id)
      ((hgs _ (by decide)).trans h.clean) hread hc
    refine ⟨u,13,hv.trans (hw.trans (ha.trans hu)),(if_pos hkeep).symm,hup,
      hgs.trans hug (fun _ g => g) (fun _ g => g),?_⟩
    rw [hum,listItem,if_pos hkeep]
    simp only [writeClean,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hawm]
  · have hdup : s.getByte (flagAddr i) ≠ 0#8 := hkeep
    rw [if_neg hdup] at hap
    refine ⟨a,5,hv.trans (hw.trans ha),(if_neg hkeep).symm,hap,hgs,?_⟩
    rw [listItem,if_neg hkeep]
    exact hawm

/-- After the final list iteration the first count is stored in the row and the
status is cleared before the common epilogue. -/
theorem tip_list_finish {s : MachineState} {t k : ℕ} (hp : s.pc = 0x41ec)
    (ht : t < 1024) (hrow : s.getReg .x20 = rowAddr t 0) (hk : s.getReg .x10 = word k) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x477c ∧ u.getReg .x10 = 0 ∧
      RegsPreserved [.x10,.x19] s u ∧ u.mem = (s.setMem (rowAddr t 10) (word k)).mem := by
  let u := bTipCloseRun.res.toState s
  have hoff : s.getReg .x20 + 80#64 = rowAddr t 10 := by rw [hrow];exact row_offset t 10
  have ho : bTipCloseRun.res.obligs s := by
    simp only [Result.obligs,bTipCloseRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hoff]
    exact row_valid ht (by decide)
  have a : RegsPreserved [.x19] s u := SymState.regsPreserved (st:=bTipCloseRun.res.st) rfl _ _
  have b : RegsPreserved [.x10] u (bTipOutRun.res.toState u) :=
    SymState.regsPreserved (st:=bTipOutRun.res.st) rfl _ _
  have st := symRun_sound bTipCloseRun bTipClose_at s hp ho
  refine ⟨_,st.trans (symRun_sound bTipOutRun bTipOut_at u rfl (by trivial)),rfl,rfl,
    a.trans b (by decide) (by decide),?_⟩
  funext q
  change u.getMem q = (s.setMem (rowAddr t 10) (word k)).getMem q
  simp only [u,Result.toState,SymState.toState_getMem,bTipCloseRun.res,memEval,Addr.eval,E.eval,hoff,hk]
  by_cases hq : q = rowAddr t 10
  · rw [hq,if_pos rfl,MachineState.getMem_setMem_eq]
  · rw [if_neg hq,MachineState.getMem_setMem_ne hq]

theorem listItem_count {s : MachineState} {t m k i : ℕ}
    (ht : t < 1024) (hf : m+k < 86000) (hc : m+cleanCount s t < 86000) :
    cleanCount (listItem s t m k i) t =
      if keepId s i then cleanCount s t+1 else cleanCount s t := by
  by_cases h : keepId s i
  · rw [listItem,if_pos h,if_pos h]
    have hne : rowAddr t 11 ≠ alignToDword (ptr32 cleanBase (m+cleanCount s t)) := by
      rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide),alignToDword_toNat,ptr32_nat cleanRoom hc.le]
      unfold cleanBase
      omega
    rw [cleanCount,writeClean,MachineState.setWord32,MachineState.getMem_setMem_ne hne,
      MachineState.getMem_setMem_eq,word,BitVec.toNat_ofNat]
    omega
  · rw [listItem,if_neg h,if_neg h,cleanCount,first_count ht hf]
    rfl

theorem listItem_mem {s u : MachineState} {t m k i : ℕ} (hm : s.mem = u.mem) :
    (listItem s t m k i).mem = (listItem u t m k i).mem := by
  have hc : cleanCount s t = cleanCount u t := by
    simp only [cleanCount,MachineState.getMem,hm]
  have hk : keepId s i ↔ keepId u i := by
    simp only [keepId,MachineState.getByte,MachineState.getMem,hm]
  by_cases he : keepId s i
  · rw [listItem,listItem,if_pos he,if_pos (hk.mp he),hc]
    simp only [writeFirst,writeClean,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]
  · rw [listItem,listItem,if_neg he,if_neg (fun g => he (hk.mpr g))]
    simp only [writeFirst,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]

/-- Materialize consecutive tip IDs into both arrays, in their encounter order. -/
def listItems (t m : ℕ) : ℕ → ℕ → ℕ → MachineState → MachineState
  | 0, _, _, s => s
  | n+1, k, i, s => listItems t m n (k+1) (i+1) (listItem s t m k i)

theorem listItems_mem {s u : MachineState} {t m k i n : ℕ} (hm : s.mem = u.mem) :
    (listItems t m n k i s).mem = (listItems t m n k i u).mem := by
  induction n generalizing s u k i with
  | zero => exact hm
  | succ n ih => exact ih (listItem_mem hm)

/-- The materialization loop takes at most nineteen ordinary cycles per ID. -/
theorem tip_list_loop {s : MachineState} {t m k i n : ℕ}
    (hp : s.pc = (if n = 0 then 0x41ec else 0x41b8))
    (h : ListRegs s t m k (i+n) i) (ht : t < 1024)
    (hi : i+n ≤ 160000) (hf : m+k+n ≤ 86000) (hc : m+cleanCount s t+n ≤ 86000) :
    ∃ u l, Steps signImage s l l u ∧ l ≤ 18*n ∧ u.pc = 0x41ec ∧
      ListRegs u t m (k+n) (i+n) (i+n) ∧
      RegsPreserved [.x6,.x12,.x10,.x13,.x17,.x5] s u ∧
      u.mem = (listItems t m n k i s).mem := by
  induction n generalizing s k i with
  | zero =>
    exact ⟨s,0,Steps.refl _,by simp,hp,by simpa using h,RegsPreserved.refl _ _,rfl⟩
  | succ n ih =>
    obtain ⟨v,j,hv,hjb,hvp,hvg,hvm⟩ := tip_list_item
      (hp.trans (if_neg (Nat.succ_ne_zero _))) h ht (by omega) (by omega) (by omega)
    obtain ⟨w,hw,hwp,hwr,hwg,hwm⟩ := tip_list_next hvp (h.move hvg) (by omega) hi
    have hpc : w.pc = (if n = 0 then 0x41ec else 0x41b8) := by
      rw [hwp]
      simp only [show i+1 = i+(n+1) ↔ n = 0 by omega]
    have hstop : i+(n+1) = (i+1)+n := by omega
    have hwr' : ListRegs w t m (k+1) ((i+1)+n) (i+1) := hstop ▸ hwr
    have hm : w.mem = (listItem s t m k i).mem := hwm.trans hvm
    have hcc : cleanCount w t ≤ cleanCount s t+1 := by
      have he : cleanCount w t = cleanCount (listItem s t m k i) t := by
        simp only [cleanCount,MachineState.getMem,hm]
      rw [he,listItem_count ht (by omega) (by omega)]
      split <;> omega
    obtain ⟨u,l,hu,hl,hup,hur,hug,hum⟩ :=
      ih hpc hwr' (by omega) (by omega) (by omega)
    have hj : j ≤ 13 := by rw [hjb];split <;> omega
    refine ⟨u,j+(5+l),hv.trans (hw.trans hu),by omega,hup,?_,?_,?_⟩
    · simpa only [hstop,show k+(n+1) = (k+1)+n by omega] using hur
    · apply (hvg.trans hwg (c:=[.x6,.x12,.x10,.x13,.x17,.x5]) ?_ ?_).trans hug
      all_goals intro r e
      all_goals cases r <;> first | decide | simp at e
    · exact hum.trans (listItems_mem hm)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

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

/-! ## Lookup and return from packed buckets -/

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
  {x y : ℕ} {node : Node} {vs xs : List Node}

variable {w p : MachineState} {g : ℕ} {x : VT}

def lookupResult (p : MachineState) (ix : ℕ) (count : Word) (g : ℕ) (value : Word) :
    List ℕ → Transition
  | [] => ⟨memo p ix count g value,g,0⟩
  | i::_ => ⟨p,g,i⟩

theorem lookupStep {ys : List VT} {count value : Word} {tag : ℕ}
    (entry : pick p count (topTag p ix value) = localHead base (group b tag base ys))
    (origin : baseId p (other ix count) = base) :
    topStep p ix count g value = lookupResult p ix count g value (group b tag base ys) := by
  simp only [topStep,entry]
  cases eq : group b tag base ys with
  | nil => rfl
  | cons i ids =>
    have pos : localHead base (i::ids) ≠ 0 := by rw [localHead];omega
    rw [if_neg pos,globalEntry,origin,local_global eq,lookupResult]

theorem Growth.lookup (d : Growth w pos l b n lt rt a es h x st g)
    (post : PostedData w p a b h x st g) (special : a.t = 1 ∧ l = 3) :
    topStep p a.t (countOf h) g (valueWord w g) =
      lookupResult p a.t (countOf h) g (valueWord w g) (oppositeGroup a b lt rt h x) := by
  obtain ⟨lo,hi⟩ := loadedBases (d.loaded post.same)
  have first := (d.tables post.same).first
  have second := (d.tables post.same).second
  rw [Lane,if_pos special] at first second
  have lim := Nat.mod_lt x.val.toNat (Nat.two_pow_pos b)
  rw [oppositeGroup]
  split
  · next eq =>
    apply lookupStep
    · rw [pick,d.tag post.same,d.parity,if_pos eq,Nat.sub_zero]
      exact second _ lim
    · rw [other,d.parity,if_pos eq,Nat.sub_zero,hi]
  · next ne =>
    apply lookupStep
    · rw [pick,d.tag post.same,d.parity,if_neg ne,Nat.sub_self]
      exact first _ lim
    · simp only [other,d.parity,if_neg ne,Nat.sub_self,Nat.add_zero,lo]

theorem Context.miss (ctx : Context s w pos l xs b n lt rt a es t h x st g)
    (post : PostedData w p a b h x st g) (special : a.t = 1 ∧ l = 3)
    (empty : (accept b h x st).q = [])
    (m : f.mem = (memo p a.t (countOf h) g (valueWord w g)).mem) (keep : Keeps a.t w f) :
    LiveAt s pos l xs b n lt rt a es t (accept b h x st) f := by
  have tab := ctx.memoized post special
  have width := (ctx.mask post.same).2
  have tag := ctx.tag post.same
  have limit : (topTag p a.t (valueWord w g)).toNat < 2^19 := by
    rw [tag]
    exact (Nat.mod_lt _ (Nat.two_pow_pos b)).trans_le (Nat.pow_le_pow_right (by decide) width)
  have rows (j : ℕ) (hj : j < 14) : f.getMem (field a.t j) = p.getMem (field a.t j) := by
    have ok := tree_valid ctx.site.high hj
    exact clearWord (side_lt _) limit m _ (.inl (by rw [field,ok.1.nat];omega))
  have same := Same.saved (b:=b) (n:=n) (lt:=lt) (rt:=rt) special.1 (side_lt _) limit m
  refine ctx.again keep ((post.same.restrict (untouchedRow ..)).trans same)
    ⟨(rows 6 (by decide)).trans post.count,?_,ctx.recorded.move (Archive.keeps keep ctx.site.high),Cursor.empty ((rows 8 (by decide)).trans post.zero) empty⟩
  exact tab.move ctx.site (semanticLengths ctx.live) (.ofMem (z:=exceptRow a.t) m)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)

theorem Context.compact (ctx : Context s w pos l xs b n lt rt a es t h x st g)
    (post : PostedData w p a b h x st g) (special : a.t = 1 ∧ l = 3) :
    AfterWrite v w a.t (accept b h x st) (topStep p a.t (countOf h) g (valueWord w g))
      (LiveAt s pos l xs b n lt rt a es t) (FilledAt s pos l b n lt rt a es t) := by
  rw [ctx.lookup post special]
  have rel := ctx.pairs
  generalize opp : oppositeGroup a b lt rt h x = ids at rel ⊢
  generalize q : (accept b h x st).q = ps at rel
  cases rel with
  | nil =>
    rw [lookupResult,AfterWrite,if_pos rfl]
    exact ⟨q,fun _ m keep => ctx.miss post special q m keep⟩
  | @cons y pair ys qs mat _ =>
    have bounds := ctx.groupHome (i:=y) (by rw [opp];simp)
    have span := ctx.site.span
    have hy : 0 < y ∧ y < 160000 := by omega
    simp only [lookupResult,AfterWrite,if_neg hy.1.ne']
    refine ⟨by rw [q];simp,?_⟩
    intro f m keep ret
    exact ctx.hit q mat hy keep
      ((post.same.restrict (untouchedRow ..)).trans (.ofMem m)) (fun ne => (ne special).elim) ret

theorem accepts (pos : Pos) (l : ℕ) (xs : List Node) : Accepts pos l xs := by
  intro s w v b n lt rt a es t h x st g site cap writes buf track twin d p m
  have ctx : Context s w pos l xs b n lt rt a es t h x st g := ⟨d,cap,writes,buf,track,twin⟩
  have post := d.posted m
  rw [nextStep]
  split
  · next special => exact ctx.compact post ((d.special post.same).mp special)
  · next ordinary =>
    exact ctx.ordinary (d.normalTables post (fun h => ordinary ((d.special post.same).mpr h)))

theorem loopProof (pos : Pos) (l : ℕ) (xs : List Node) : LoopProof pos l xs :=
  loopFromStep (accepts pos l xs)

theorem rootRun (shape : treeShape l = .join b n lt rt)
    (initial : Initial s pos l) (ranges : Ranges l) (buf : Buffer s l xs)
    (room : Headroom sp (ht l)) (req : Request s sp 1) :
    Reserves signImage s (solve (context pos l xs) (ht l) 0 b lt rt (emptyHalf lt rt))
      (73 + total lt + total rt)
      (Ended s sp (Done lt rt (FilledAt s pos l b n lt rt (Alloc.start l) [] .nil))) :=
  rootFill shape initial ranges buf room req (loopProof pos l xs)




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
namespace TopBatch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open Native.Scan
open Signer.TopLeaves (leafStack leafSlot leafWords)
open S2769 (grpLeaves grpCoefs nGrps)
open S2795.Scheme (seqM)
open KeyRoot (groupCount group_count group_size origin leafProgram groupProgram Within)
open Signer.TopCallees Signer.LeafHorner Signer.LeafWalk
open Signer.TopLeaves (leaf_nat leaf_mid)
open Signer.TopLeaves (Prepared AtSearch outsideCopy initialStack copyWords)
open S2769 (VT Half St searchM)
open KeyRoot.Search (lazyTop batchTop subTree split_top root_shape)
open SignerFill.Model (LoopProof FilledAt Ended Done Buffer Ranges Headroom rootFill)

/-- The native generation of the leaves and recursive discovery, including
memory setup and ending at the branch on the selected pair. -/
def firstPhase (sk : SecretKey) := do
  let xs ← leavesM (skSeedOf sk) origin 3 []
  let z ← lazyTop xs
  pure (xs,z)

def firstResult (sk : SecretKey) (m : Message) (u : MachineState)
    (ans : List Leaf × Bool × Half) : Prop :=
  ∃ s, SearchState sk m ans.1 s ∧ Filled s u ans.2

theorem firstCost :
    preparationCost = 128758848 ∧ rootCost = 98272057 ∧
    preparationCost + (245065 + rootCost) = 227275970 := by decide +kernel

theorem native_discovery (sk : SecretKey) (m : Message) :
    Within signImage (innerStart .sign (sk,m)) (firstPhase sk) 227275970 (firstResult sk m) := by
  rw [← firstCost.2.2,firstPhase]
  refine (native_preparation sk m).bind ?_
  intro s xs h
  have run := run_fill h (SignerFill.Model.loopProof _ _ _)
  have w := run.map (Prod.mk xs) (Q:=firstResult sk m) (fun _ _ f => ⟨s,h,f⟩)
  rwa [map_eq_bind_pure_comp] at w

theorem native_top {sk : SecretKey} {m : Message} {d : ℕ}
    (path : PathSpec sk m) (batch : BatchSpec sk m d) :
    Signer.TopSpec (Signer.Init.TopData sk m) sk m (topCost d) :=
  close_top Signer.CoeffSeed.coeff_spec native_leaf_spec
    (fun _ _ => SignerFill.Model.loopProof _ _ _) path batch

end TopBatch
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
namespace PathRead
open S2769 (VT)
open Signer.Init (iw height leafIx checkpoint goesLeft Trail Readable Trails record links unsigned src nodeAt)
open Contest.Path (route openPair)
open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Init (Args)
open Unwind (children childrenAt valueAt)


abbrev height := Signer.Init.height

def index (i : ℕ) := leafIx i / 2
def destination (i : ℕ) := 2^height i + index i
def row (i d : ℕ) := destination i / 2^d

theorem leaf_height {i : ℕ} (hi : i < 412) :
    206 ≤ destination i ∧ destination i < 412 ∧ 0 < height i ∧ height i ≤ 8 ∧
    row i (height i) = 1 := by
  unfold row destination index height Signer.Init.height leafIx
  split <;> norm_num <;> omega

theorem inside {i d : ℕ} (hi : i < 412) (hd : d < height i) :
    row i (d+1) < 206 := by
  have a := (leaf_height hi).2.1
  have b : d < 8 := hd.trans_le (leaf_height hi).2.2.2.1
  unfold row
  interval_cases d <;> norm_num <;> omega

theorem navigate {i d : ℕ} (hd : d < height i) :
    row i d = 2 * row i (d+1) + (if (index i).testBit d then 1 else 0) := by
  have w : height i = 7 ∨ height i = 8 := by unfold height Signer.Init.height;split <;> simp
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [row,destination,decide_eq_true_eq]
  rcases w with w|w <;> rw [w] at hd ⊢ <;> interval_cases d <;> norm_num <;> split <;> omega

theorem choose {i d : ℕ} (hi : i < 412) (hd : d < height i) :
    goesLeft i (d+1) ↔ (index i).testBit d = false := by
  have bound : leafIx i < 412 := by unfold leafIx;split <;> omega
  have hd' : d < 8 := hd.trans_le (leaf_height hi).2.2.2.1
  rw [goesLeft,BitVec.toNat_eq,BitVec.toNat_and,show (1#64).toNat = 2^1-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_zero,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    iw,iw,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : leafIx i < 2^64),
    Nat.mod_eq_of_lt (by omega : d+1 < 2^64),Nat.mod_eq_of_lt (by omega : d+1 < 64),
    Nat.testBit_eq_decide_div_mod_eq,index,Nat.div_div_eq_div_mul,pow_succ',decide_eq_false_iff_not]
  omega

theorem top_path {p : Pos} {i : ℕ} (hp : HT.leaf p 3 = i) (pair : VT × VT) :
    topPath p 3 pair = openPair pair (route (height i) (index i)) := by
  have len : HT.pathLen p 3 - 1 = height i := by
    unfold HT.pathLen HT.shallow height Signer.Init.height
    rw [hp,show deep 3 = 312 from rfl,show ht 3 = 9 from rfl]
    split <;> split <;> first | rfl | omega
  have ix : HT.index p 3 / 2 = index i := by
    unfold HT.index index leafIx
    rw [hp,show deep 3 = 312 from rfl]
    split <;> split <;> omega
  have pos : 0 < height i := by unfold height Signer.Init.height;split <;> decide
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [topPath,len,ix,e,Contest.Path.route_succ,openPair]
  dsimp only [Nat.succ_sub_one]
  by_cases bit : (index i).testBit n = true <;> simp [bit,route]

end PathRead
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
namespace PathRead
open S2769 (VT)
open Signer.Init (iw height leafIx checkpoint goesLeft Trail Readable Trails record links unsigned src nodeAt)
open Contest.Path (route openPair)
open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Init (Args)
open Unwind (children childrenAt valueAt)


def conform : Tr → ℕ → Bool
  | .tip _, t => decide (206 ≤ t ∧ t < 412)
  | .join _ _ x y, t => decide (t < 206) && conform x (2*t) && conform y (2*t+1)

theorem conform_root : conform (treeShape 3) 1 = true := by decide +kernel

theorem conform_at {tr full : Tr} {a base : KeyRoot.Search.Init.Args} (h : SubtreeAt full base tr a)
    (e : conform full base.t = true) : conform tr a.t = true := by
  induction h with
  | here => exact e
  | left _ ih =>
    simp only [conform,Bool.and_eq_true] at e
    exact ih e.1.2
  | right _ ih =>
    simp only [conform,Bool.and_eq_true] at e
    exact ih e.2

def baseOf (i : ℕ) := addr (treeAt i 5)

theorem checkpoint_eq {i : ℕ} (hi : i < 412) : checkpoint i = baseOf (destination i) := by
  have b := (leaf_height hi).2.1
  have a := (leaf_height hi).2.2.2.1
  have e : leafIx i < 412 := by unfold leafIx;split <;> omega
  have ix : (1#64 <<< ((iw (Signer.Init.height i)).toNat % 64)) + (iw (leafIx i) >>> 1) =
      word (destination i) := by
    rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,word,iw,iw,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : leafIx i < 2^64)]
    change ((1 * 2 ^ (((height i) % 2^64) % 64) % 2^64 + leafIx i / 2) % 2^64) = _
    rw [Nat.mod_eq_of_lt (by omega : height i < 2^64),Nat.mod_eq_of_lt (by omega : height i < 64),
      Nat.one_mul,Nat.mod_eq_of_lt (show 2^height i < 2^64 from Nat.pow_lt_pow_right (by decide) (by omega))]
    rfl
  unfold checkpoint
  dsimp only
  rw [ix,show 2531704#64 = (2531704:Word) from rfl,address_math (by omega),
    show 40#64 = word (8*5) from rfl,row_offset]
  rw [BitVec.toNat_eq,row_nat (by omega) (by decide),baseOf,addr,treeAt,BitVec.toNat_ofNat]
  omega

/-- Only child links, values and the base of the chosen tip are read by extract. -/
inductive Linked (s : MachineState) : ℕ → ℕ → VT → Prop where
  | low {j g n : ℕ} {v : Node} (tip : 206 ≤ j) (limit : g < 160000)
      (val : SignerInsert.Value s g v) (offset : g = (s.getMem (baseOf j)).toNat + n) :
      Linked s j g (.low v n)
  | up {j g x y : ℕ} {v : Node} {l r : VT} (inner : j < 206) (limit : g < 160000)
      (val : SignerInsert.Value s g v) (child : s.getMem (addr (childrenAt g)) = Unwind.children x y)
      (left : Linked s (2*j) x l) (right : Linked s (2*j+1) y r) :
      Linked s j g (.up v l r)

theorem Linked.data {s : MachineState} {j g : ℕ} {x : VT} (h : Linked s j g x) :
    g < 160000 ∧ SignerInsert.Value s g x.val := by
  cases h with
  | low _ hg v _ => exact ⟨hg,v⟩
  | up _ hg v _ _ _ => exact ⟨hg,v⟩

end PathRead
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
namespace PathRead
open S2769 (VT)
open Signer.Init (iw height leafIx checkpoint goesLeft Trail Readable Trails record links unsigned src nodeAt)
open Contest.Path (route openPair)
open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Init (Args)
open Unwind (children childrenAt valueAt)

theorem signed_base {b : ℕ} (hb : b < 160000) :
    ((addr b).truncate 32).signExtend 64 = addr b := by
  have hm : ((addr b).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm,BitVec.toNat_eq,
    BitVec.toNat_setWidth,BitVec.truncate,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]
  omega


theorem signed_index {b : ℕ} (hb : b < 160000) :
    (BitVec.ofNat 32 b).signExtend 64 = addr b := by
  rw [← KeyRoot.Search.trunc_word]
  exact signed_base hb

structure PairAt (s : MachineState) (p : Word) (x y : ℕ) : Prop where
  room : accessValid p 4 = true
  high : accessValid (p+4#64) 4 = true
  lo : src (alignToDword p)
  hi : src (alignToDword (p+4#64))
  load : ((s.getWord32 p).signExtend 64,(s.getWord32 (p+4#64)).signExtend 64) = (addr x,addr y)

theorem pair_at {s : MachineState} {p : Word} {x y : ℕ}
    (hx : x < 160000) (hy : y < 160000)
    (low : 339536 ≤ p.toNat) (up : p.toNat < 11529648) (ha : p.toNat % 8 = 0)
    (raw : s.getMem p = Unwind.children x y) : PairAt s p x y := by
  have e : (p+4#64).toNat = p.toNat+4 := by
    rw [BitVec.toNat_add,show (4#64).toNat = 4 by rfl];omega
  have f : alignToDword p = p := by rw [BitVec.toNat_eq,alignToDword_toNat,ha,Nat.sub_zero]
  have g : alignToDword (p+4#64) = p := by rw [BitVec.toNat_eq,alignToDword_toNat,e];omega
  have off : byteOffset (p+4#64) / 4 = 1 := by rw [byteOffset_eq,e];omega
  refine ⟨?_,?_,by rw [f];exact ⟨low,up⟩,by rw [g];exact ⟨low,up⟩,?_⟩
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · rw [MachineState.getWord32,MachineState.getWord32,f,g,raw,off,byteOffset_eq,ha,
        ← Unwind.pack_children 0,
        KeyRoot.Search.replace32_read _ _ _ _ (by decide) (by decide),
        KeyRoot.Search.replace32_read _ _ _ _ (by decide) (by decide),
        KeyRoot.Search.replace32_read _ _ _ _ (by decide) (by decide)]
    simp only [Nat.zero_div,show (0:ℕ) ≠ 1 by decide,if_false,if_true,signed_index hx,signed_index hy]

theorem narrow {x : ℕ} (hx : x < 160000) : unsigned (addr x) = addr x := by
  rw [unsigned,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat]
  omega

theorem nested {x : ℕ} (hx : x < 160000) : links (addr x) = addr (childrenAt x) := by
  rw [links,narrow hx]
  simp only [childrenAt,addr,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_sub,
    BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem stored_at {x : ℕ} (hx : x < 160000) : record (addr x) = addr (valueAt x) := by
  simp only [record,valueAt,addr,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_sub,
    BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : x < 2^64),Nat.mod_eq_of_lt (by omega : x * 2^32 < 2^64)]
  have a : x * 2^32 / 2^27 = 32*x := by omega
  have b : x * 2^32 / 2^29 = 8*x := by omega
  rw [a,b]
  omega

end PathRead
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
namespace PathRead
open S2769 (VT)
open Signer.Init (iw height leafIx checkpoint goesLeft Trail Readable Trails record links unsigned src nodeAt)
open Contest.Path (route openPair)
open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Init (Args)
open Unwind (children childrenAt valueAt)


structure NodeRead (s : MachineState) (a : Word) (v : Node) : Prop where
  room : accessValid (record a) 8 = true
  high : accessValid (record a+8#64) 8 = true
  lo : src (record a)
  hi : src (record a+8#64)
  load : nodeAt s (record a) v

theorem node_read {s : MachineState} {x : ℕ} {v : Node}
    (hx : x < 160000) (val : SignerInsert.Value s x v) : NodeRead s (addr x) v := by
  have a : (record (addr x)).toNat = 3288464+24*x := by
    rw [stored_at hx,valueAt,addr,BitVec.toNat_ofNat];omega
  have b : (record (addr x)+8#64).toNat = 3288472+24*x := by
    rw [BitVec.toNat_add,a,show (8#64).toNat = 8 by rfl];omega
  refine ⟨?_,?_,by unfold src;omega,by unfold src;omega,?_⟩
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · have eq := FtsVerify.Triple.value val
    change v.toNat = (s.getMem (addr (valueAt x))).toNat +
      ((s.getMem (addr (valueAt x+8))).toNat + 0 * 2^64) * 2^64 at eq
    rw [Nat.zero_mul,Nat.add_zero] at eq
    rw [nodeAt,stored_at hx,show addr (valueAt x)+8#64 = addr (valueAt x+8) from bv_ofNat_add _ _]
    exact eq.symm

theorem read_links {s : MachineState} {g x y : ℕ} (hg : g < 160000)
    (hx : x < 160000) (hy : y < 160000)
    (raw : s.getMem (addr (childrenAt g)) = Unwind.children x y) :
    PairAt s (links (addr g)) x y := by
  rw [nested hg]
  refine pair_at hx hy ?_ ?_ ?_ raw
  all_goals rw [addr,childrenAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 3288464+24*g+16 < 2^64)];omega

theorem read_root {s : MachineState} {x y : ℕ} (hx : x < 160000) (hy : y < 160000)
    (lo : (s.getMem 11529624).toNat % 2^32 = x)
    (hi : (s.getMem 11529624).toNat / 2^32 = y) :
    PairAt s 11529624 x y := by
  refine ⟨by decide,by decide,by unfold src;decide,by unfold src;decide,?_⟩
  change ((extractWord32 (s.getMem 11529624) 0).signExtend 64,
    (extractWord32 (s.getMem 11529624) 1).signExtend 64) = _
  have a : extractWord32 (s.getMem 11529624) 0 = BitVec.ofNat 32 x := by
    rw [extractWord32,Nat.zero_mul,BitVec.ushiftRight_zero]
    exact Unwind.truncate_eq lo
  have b : extractWord32 (s.getMem 11529624) 1 = BitVec.ofNat 32 y := by
    apply Unwind.truncate_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.one_mul,hi]
    omega
  rw [a,b,signed_index hx,signed_index hy]

theorem read_last {s : MachineState} {i g n : ℕ} (hi : i < 412) (hg : g < 160000)
    (off : g = (s.getMem (baseOf (row i 0))).toNat + n) :
    accessValid (checkpoint i) 8 = true ∧ src (checkpoint i) ∧
    (unsigned (addr g) - s.getMem (checkpoint i)).toNat = n := by
  have bd := (leaf_height hi).2.1
  rw [checkpoint_eq hi,narrow hg]
  rw [row,pow_zero,Nat.div_one] at off
  refine ⟨?_,?_,?_⟩
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;>
      rw [baseOf,addr,treeAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2531704+112*destination i+8*5 < 2^64)] <;> omega
  · rw [src,baseOf,addr,treeAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2531704+112*destination i+8*5 < 2^64)];omega
  · rw [BitVec.toNat_sub,addr,BitVec.toNat_ofNat];omega

end PathRead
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
namespace PathRead
open S2769 (VT)
open Signer.Init (iw height leafIx checkpoint goesLeft Trail Readable Trails record links unsigned src nodeAt)
open Contest.Path (route openPair)
open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Init (Args)
open Unwind (children childrenAt valueAt)


def ReadStep (s : MachineState) (i d : ℕ) (next chosen other : Word) (v : Node) : Prop :=
  accessValid next 4 = true ∧ accessValid (next+4#64) 4 = true ∧
  src (alignToDword next) ∧ src (alignToDword (next+4#64)) ∧
  accessValid (record other) 8 = true ∧ accessValid (record other+8#64) 8 = true ∧
  src (record other) ∧ src (record other+8#64) ∧
  ((s.getWord32 next).signExtend 64, (s.getWord32 (next+4#64)).signExtend 64) =
    (if goesLeft i (d+1) then (chosen,other) else (other,chosen)) ∧ nodeAt s (record other) v

structure Segment (s : MachineState) (i n : ℕ) (a : Word) (out : List Node × ℕ) (z : Trail) : Prop where
  root : z.atDepth n = a
  link : ∀ d, d < n → 0 < d → z.atDepth d = links (z.chosen d)
  step : ∀ d, d < n → ReadStep s i d (z.atDepth (d+1)) (z.chosen d) (z.other d) (z.path d)
  stop : accessValid (checkpoint i) 8 = true ∧ src (checkpoint i) ∧
    (unsigned (z.chosen 0) - s.getMem (checkpoint i)).toNat = z.offset
  logical : out = ((List.range n).map z.path,z.offset)

def extend (z : Trail) (n : ℕ) (a b c : Word) (v : Node) : Trail :=
  ⟨fun d => if d = n+1 then a else z.atDepth d,
   fun d => if d = n then b else z.chosen d,
   fun d => if d = n then c else z.other d,
   fun d => if d = n then v else z.path d,z.offset⟩

variable {s : MachineState} {i n : ℕ} {a b c : Word} {v : Node}
  {z : Trail} {out : List Node × ℕ}

theorem Segment.extend (seg : Segment s i n (links b) out z) (pos : 0 < n)
    (read : ReadStep s i n a b c v) :
    Segment s i (n+1) a (out.1++[v],out.2) (PathRead.extend z n a b c v) := by
  refine ⟨by simp [PathRead.extend],?_,?_,?_,?_⟩
  · intro d hd dp
    by_cases e : d = n
    · subst d
      simpa [PathRead.extend] using seg.root
    · simpa only [PathRead.extend,if_neg e,if_neg hd.ne] using seg.link d (by omega) dp
  · intro d hd
    by_cases e : d = n
    · subst d
      simpa [PathRead.extend] using read
    · simpa only [PathRead.extend,if_neg e,if_neg (show d+1 ≠ n+1 by omega)] using seg.step d (by omega)
  · simpa only [PathRead.extend,if_neg pos.ne] using seg.stop
  · have eq : (List.range n).map (PathRead.extend z n a b c v).path = (List.range n).map z.path := by
      apply List.map_congr_left
      intro d hd
      exact if_neg (List.mem_range.mp hd).ne
    rw [seg.logical,List.range_succ,List.map_append,eq]
    simp [PathRead.extend]

theorem Segment.done (seg : Segment s i (height i) 11529624 out z)
    {xs : List Leaf} {pair : VT × VT} (eq : out = openPair pair (route (height i) (index i))) :
    z.holds i ⟨xs,pair⟩ ∧ Readable s i z := by
  refine ⟨?_,seg.root,seg.link,seg.step,seg.stop⟩
  intro p hp
  rw [top_path hp]
  exact eq.symm.trans seg.logical

end PathRead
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
namespace PathRead
open S2769 (VT)
open Signer.Init (iw height leafIx checkpoint goesLeft Trail Readable Trails record links unsigned src nodeAt)
open Contest.Path (route openPair)
open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Init (Args)
open Unwind (children childrenAt valueAt)


variable {s : MachineState} {i n g k : ℕ} {a : Word} {x y : VT}

theorem select {d : ℕ} (hi : i < 412) (hd : d < height i)
    (mem : PairAt s a g k) (l : Linked s (2*row i (d+1)) g x)
    (r : Linked s (2*row i (d+1)+1) k y) :
    ∃ j w v u, Linked s (row i d) j v ∧ ReadStep s i d a (addr j) w u ∧
      openPair (x,y) (route (d+1) (index i)) =
        ((v.path (route d (index i))).1 ++ [u],(v.path (route d (index i))).2) := by
  have test := choose hi hd
  rw [Contest.Path.route_succ,openPair]
  by_cases bit : (index i).testBit d = true
  · have no : ¬ goesLeft i (d+1) := by rw [test,bit];decide
    have val := node_read l.data.1 l.data.2
    refine ⟨k,addr g,y,x.val,by rw [navigate hd,if_pos bit];exact r,
      ⟨mem.room,mem.high,mem.lo,mem.hi,val.room,val.high,val.lo,val.hi,?_,val.load⟩,?_⟩
    · rw [if_neg no];exact mem.load
    · simp [bit]
  · have yes := test.mpr (Bool.eq_false_iff.mpr bit)
    have val := node_read r.data.1 r.data.2
    refine ⟨g,addr k,x,y.val,by rw [navigate hd,if_neg bit,Nat.add_zero];exact l,
      ⟨mem.room,mem.high,mem.lo,mem.hi,val.room,val.high,val.lo,val.hi,?_,val.load⟩,?_⟩
    · rw [if_pos yes];exact mem.load
    · simp [bit]

theorem trace_pair (hi : i < 412) (n : ℕ) (hn : n < height i)
    (mem : PairAt s a g k) (l : Linked s (2*row i (n+1)) g x)
    (r : Linked s (2*row i (n+1)+1) k y) :
    ∃ z, Segment s i (n+1) a (openPair (x,y) (route (n+1) (index i))) z := by
  induction n generalizing a g k x y with
  | zero =>
    obtain ⟨j,w,v,u,h,read,e⟩ := select hi hn mem l r
    rw [e]
    cases h with
    | low tip limit val off =>
      refine ⟨⟨fun _ => a,fun _ => addr j,fun _ => w,fun _ => u,_⟩,rfl,?_,?_,read_last hi limit off,?_⟩
      · intros;omega
      · intro d hd
        have : d = 0 := by omega
        subst d;exact read
      · rfl
    | up inner =>
      rw [row,pow_zero,Nat.div_one] at inner
      exact (not_lt_of_ge (leaf_height hi).1 inner).elim
  | succ n ih =>
    obtain ⟨j,w,v,u,h,read,e⟩ := select hi hn mem l r
    rw [e]
    cases h with
    | low tip => exact (not_lt_of_ge tip (inside hi (by omega : n < height i))).elim
    | up _ limit _ child first second =>
      have here := read_links limit first.data.1 second.data.1 child
      obtain ⟨z,hz⟩ := ih (by omega) here first second
      refine ⟨PathRead.extend z (n+1) a (addr j) w u,?_⟩
      simpa only [Contest.Path.route_succ,VT.path,openPair] using hz.extend (Nat.succ_pos n) read

theorem trails {xs : List Leaf} (mem : PairAt s 11529624 g k)
    (l : Linked s 2 g x) (r : Linked s 3 k y) : Trails s ⟨xs,(x,y)⟩ := by
  intro i hi
  obtain ⟨_,_,pos,_,first⟩ := leaf_height hi
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change height i = n+1 at e
  have a : 2*row i (n+1) = 2 := by rw [← e,first]
  have b : 2*row i (n+1)+1 = 3 := by rw [a]
  obtain ⟨z,hz⟩ := trace_pair (x:=x) (y:=y) hi n (by omega) mem (by rw [a];exact l) (by rw [b];exact r)
  rw [← e] at hz
  exact ⟨z,hz.done rfl⟩

end PathRead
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
namespace PathRead
open S2769 (VT)
open Signer.Init (iw height leafIx checkpoint goesLeft Trail Readable Trails record links unsigned src nodeAt)
open Contest.Path (route openPair)
open KeyRoot.Search.Queue.World (SubtreeAt)
open KeyRoot.Search.Init (Args)
open Unwind (children childrenAt valueAt)


open SignerFill.Model (Record Current)
variable {s u : MachineState} {j g : ℕ} {v : VT}

def Unchanged (s u : MachineState) := ∀ p : Word, 2531704 ≤ p.toNat →
  p.toNat < 7128464 → u.getMem p = s.getMem p

theorem current_shape (h : Current s j g v) (level : s.getMem 1891664 = 3) :
    match v with
    | .low .. => 206 ≤ j
    | .up .. => j < 206 := by
  obtain ⟨l,tr,a,site,eq,_,lev,_,_,_,_,kind⟩ := h.origin
  have hl := site.layer
  have e : l = 3 := by
    rw [level,BitVec.toNat_eq,addr,BitVec.toNat_ofNat,show (3:Word).toNat = 3 from rfl] at lev
    omega
  subst l
  have f := conform_at site.atTree conform_root
  rw [eq] at f
  cases tr <;> cases v <;> simp only [SignerFill.Model.Kind,conform,Bool.and_eq_true,
    decide_eq_true_eq] at f kind ⊢ <;> tauto

theorem keep_value {x : Node} (hg : g < 160000) (a : Unchanged s u)
    (val : SignerInsert.Value s g x) : SignerInsert.Value u g x := by
  have k (p : ℕ) (low : 3288464 ≤ p) (high : p < 7128464) :
      u.getMem (addr p) = s.getMem (addr p) :=
    a _ (by rw [addr,BitVec.toNat_ofNat];omega) (by rw [addr,BitVec.toNat_ofNat];omega)
  rw [SignerInsert.Value,SignerInsert.nodeAt,valueAt,k _ (by omega) (by omega),k _ (by omega) (by omega)]
  exact val

theorem of_record (level : s.getMem 1891664 = 3) (a : Unchanged s u)
    (h : Record s j g v) : Linked u j g v := by
  induction h with
  | @low j g n x data off =>
    have b := data.bounds
    refine .low (current_shape data level) b.2.2 (keep_value b.2.2 a data.value) ?_
    have ptr : (baseOf j).toNat = 2531704 + 112*j + 40 := by
      rw [baseOf,addr,treeAt,BitVec.toNat_ofNat];omega
    rw [a _ (by omega) (by omega)]
    exact off
  | @up j g l r v x y data ch _ _ il ir =>
    have b := data.bounds
    refine .up (current_shape data level) b.2.2 (keep_value b.2.2 a data.value) ?_ il ir
    have ptr : (addr (childrenAt g)).toNat = 3288464+24*g+16 := by
      rw [addr,childrenAt,BitVec.toNat_ofNat];omega
    exact (a _ (by omega) (by omega)).trans ch

theorem winning_paths {xs : List Leaf} {x y : VT} {k : ℕ} (h : TopBatch.AfterFill s u)
    (lo : (u.getReg .x10).toNat % 2^32 = g) (hi : (u.getReg .x10).toNat / 2^32 = k)
    (l : Record u 2 g x) (r : Record u 3 k y) : Trails (TopBatch.winner u) ⟨xs,(x,y)⟩ := by
  have a : Unchanged u (TopBatch.winner u) := by
    intro p _ hp
    rw [TopBatch.hit_mem h]
    repeat' rw [if_neg (by intro e;subst p;exact absurd hp (by decide))]
  have atRoot : (TopBatch.winner u).getMem 11529624 = u.getReg .x10 := by
    rw [TopBatch.hit_mem h,if_pos rfl]
  exact trails (read_root l.bound.2 r.bound.2 (by rw [atRoot,lo]) (by rw [atRoot,hi]))
    (of_record h.level a l) (of_record h.level a r)

end PathRead
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Contest

theorem native_paths (sk : SecretKey) (m : Message) : PathSpec sk m := by
  intro s u xs z pair qs _ h q
  obtain ⟨_,_,f⟩ := h.data
  have b := f.result
  have e := f.status.mpr (by rw [q];simp)
  obtain ⟨x,y⟩ := pair
  simp only [SignerFill.Model.advertised,e,q] at b
  obtain ⟨a,d,_,_,_,lo,hi,l,r⟩ := b
  exact PathRead.winning_paths h.control lo hi l r

theorem top_of_batch {sk : SecretKey} {m : Message} {d : ℕ} (batch : BatchSpec sk m d) :
    Signer.TopSpec (Signer.Init.TopData sk m) sk m (topCost d) :=
  native_top (native_paths sk m) batch

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit.TopBatch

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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)

/-- 6 instructions, 6 ordinary cycles. -/
def bInitCode : List (BitVec 32) := [
  0x006cc537#32, 0x59050513#32, 0x001005b7#32, 0x00b505b3#32, 0x00200637#32,
  0x00c50633#32]

shrincs_block bInitRun := symRun {noAlias := true} bInitCode 0x4030#64 6

theorem bInit_at : CodeAt signImage 0x4030#64 bInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def bAdvanceCode : List (BitVec 32) := [
  0x00258593#32, 0xfec59ce3#32]

shrincs_block bAdvanceRun := symRun {noAlias := true} bAdvanceCode 0x404c#64 2

theorem bAdvance_at : CodeAt signImage 0x404c#64 bAdvanceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def bZeroCode : List (BitVec 32) := [
  0x00059023#32]

theorem bZero_at : CodeAt signImage 0x4048#64 bZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def clearPC (i : ℕ) : Word := if i = 2^19 then 0x4054 else 0x4048

structure Clearing (s u : MachineState) (i : ℕ) : Prop where
  pc : u.pc = clearPC i
  start : u.getReg .x10 = 7128464
  ptr : u.getReg .x11 = addr (bucket 1 i)
  stop : u.getReg .x12 = 9225616
  init : ∀ j < i, half u (bucket 1 j) = 0
  keep : Stable s u 8177040 9225616
  regs : RegsPreserved [.x10,.x11,.x12] s u

theorem clear_init {s : MachineState} (hp : s.pc = 0x4030) :
    ∃ u, Steps signImage s 6 6 u ∧ Clearing s u 0 :=
  ⟨_,symRun_sound bInitRun bInit_at s hp (by trivial),rfl,rfl,rfl,rfl,
    by intro j hj;omega,fun _ _ => rfl,SymState.regsPreserved rfl _ _⟩

theorem bucket_write {i : ℕ} (hi : i < 2^19) (s : MachineState) (v : ℕ) :
    Stable s (writeH s (bucket 1 i) v) 8177040 9225616 := by
  intro q hq
  have eq := (bucketBounds (b:=1) (by decide) hi).1.floor
  unfold bucket SignerFill.topBase at eq
  have ne : q ≠ alignToDword (addr (bucket 1 i)) := by
    intro qeq
    rw [qeq] at hq
    unfold bucket SignerFill.topBase at hq
    omega
  simp only [writeH,MachineState.setHalfword,MachineState.getMem_setMem_ne ne]

theorem clear_step {s u : MachineState} {i : ℕ} (h : Clearing s u i) (hi : i < 2^19) :
    ∃ v, Steps signImage u 3 3 v ∧ Clearing s v (i+1) := by
  have pc : u.pc = 0x4048 := h.pc.trans (if_neg hi.ne)
  have hf : fetch signImage u = some (.base (.SH .x11 .x0 0)) :=
    CodeAt.fetch_at bZero_at 0 0x00059023#32 rfl u pc
  let z := (writeH u (bucket 1 i) 0).setPC 0x404c
  have st : Steps signImage u 1 1 z := by
    have e : u.getReg .x11 + signExtend12 0 = addr (bucket 1 i) := by
      change u.getReg .x11 + (0:Word) = _
      rw [add_zero,h.ptr]
    have hw := AVL.Image.store hf (v:=0) e (bucketBounds (by decide) hi).1 (by rfl)
    rw [pc] at hw
    exact hw
  have inc := symRun_sound bAdvanceRun bAdvance_at z rfl (by trivial)
  have adv : z.getReg .x11 + 2#64 = addr (bucket 1 (i+1)) := by
    rw [show z.getReg .x11 = _ from h.ptr,show bucket 1 (i+1) = bucket 1 i + 2 by unfold bucket;omega]
    exact bv_ofNat_add _ _
  have stop : z.getReg .x12 = 9225616#64 := h.stop
  have eq : addr (bucket 1 (i+1)) = 9225616#64 ↔ i+1 = 2^19 := by
    rw [BitVec.toNat_eq,addr,bucket,SignerFill.topBase,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  refine ⟨_,st.trans inc,?_,h.start,adv,h.stop,?_,?_,?_⟩
  · simp only [Result.toState,SymState.toState_pc,bAdvanceRun.res,E.eval,BinOp.eval,CmpOp.eval,
      adv,stop,bne_iff_ne,ne_eq,eq,clearPC]
    split <;> first | rfl | (split <;> first | rfl | contradiction)
  · intro j hj
    change half (writeH u (bucket 1 i) 0) (bucket 1 j) = 0
    rw [half_write _ (bucketBounds (by decide) hi).1 (bucketBounds (by decide) (by omega)).1 _ (by decide)]
    split
    · rfl
    · rename_i ne
      exact h.init _ (by by_contra bad;apply ne;congr 1;omega)
  · intro q hq
    exact (bucket_write hi u 0 q hq).trans (h.keep q hq)
  · have a : RegsPreserved [.x11] u (bAdvanceRun.res.toState z) :=
      SymState.regsPreserved (st:=bAdvanceRun.res.st) rfl z _
    exact h.regs.trans a (by decide) (by decide)


theorem clear_to {s : MachineState} (pc : s.pc = 0x4030) (n : ℕ) (hn : n ≤ 2^19) :
    ∃ u, Steps signImage s (6+3*n) (6+3*n) u ∧ Clearing s u n := by
  induction n with
  | zero => exact clear_init pc
  | succ n ih =>
    obtain ⟨u,st,h⟩ := ih (by omega)
    obtain ⟨v,sv,hv⟩ := clear_step h hn
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ⟨v,st.trans sv,hv⟩

theorem clear_all {s : MachineState} (pc : s.pc = 0x4030) :
    ∃ u, Steps signImage s 1572870 1572870 u ∧ u.pc = 0x4054 ∧
      u.getReg .x10 = 7128464 ∧ (∀ j < 2^19, half u (bucket 1 j) = 0) ∧
      Stable s u 8177040 9225616 ∧ RegsPreserved [.x10,.x11,.x12] s u := by
  obtain ⟨u,st,h⟩ := clear_to pc (2^19) le_rfl
  exact ⟨u,st,h.pc,h.start,h.init,h.keep,h.regs⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


def tag (x : VT) := x.val.toNat % 2^19
theorem tag_lt (x : VT) : tag x < 2^19 := Nat.mod_lt _ (by decide)

/-- All accesses needed after the two batch calls. -/
structure Clean (s : MachineState) (t off : ℕ) (xs : List VT) : Prop where
  room : off + xs.length ≤ 86000
  read : ∀ i, (hi : i < xs.length) → ∃ g,
    s.getWord32 (ptr32 cleanBase (off+i)) = BitVec.ofNat 32 g ∧ Linked s t g xs[i]

structure Side (s : MachineState) (t off : ℕ) (xs : List VT) : Prop extends Clean s t off xs where
  size : xs.length < 65536
  start : mid s t = word off
  count : s.getMem (rowAddr t 11) = word xs.length

variable {s u : MachineState} {t off g : ℕ} {xs : List VT} {x : VT}
theorem Clean.cons (h : Clean s t off (x::xs)) :
    (∃ g, s.getWord32 (ptr32 cleanBase off) = BitVec.ofNat 32 g ∧ Linked s t g x) ∧
    Clean s t (off+1) xs := by
  have hr := h.room
  rw [List.length_cons] at hr
  refine ⟨h.read 0 (by simp),by omega,?_⟩
  intro i hi
  rw [show off+1+i = off+(i+1) by omega]
  exact h.read (i+1) (by simpa)

theorem value_below {v : Node} (eq : ∀ q : Word, q.toNat < 7128464 → u.getMem q = s.getMem q) (hg : g < 160000)
    (val : SignerInsert.Value s g v) : SignerInsert.Value u g v := by
  have low : (addr (valueAt g)).toNat < 7128464 := by rw [valueAt,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have high : (addr (valueAt g+8)).toNat < 7128464 := by rw [valueAt,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  rw [SignerInsert.Value,SignerInsert.nodeAt,eq _ low,eq _ high]
  exact val

theorem linked_below (eq : ∀ q : Word, q.toNat < 7128464 → u.getMem q = s.getMem q) (ht : t < 1024)
    (h : Linked s t g x) : Linked u t g x := by
  induction h with
  | @low j id n v tip hg val offset =>
    refine .low tip hg (value_below eq hg val) ?_
    have lo : (PathRead.baseOf j).toNat < 7128464 := by
      rw [PathRead.baseOf,addr,treeAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
    rw [eq _ lo,offset]
  | @up j id a b v l r inner hg val child _ _ hl hr =>
    refine .up inner hg (value_below eq hg val) ?_ (hl (by omega)) (hr (by omega))
    have lo : (addr (childrenAt id)).toNat < 7128464 := by
      rw [childrenAt,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
    rw [eq _ lo,child]

theorem linked_move (eq : Stable s u 7128464 12022128) (ht : t < 1024)
    (h : Linked s t g x) : Linked u t g x := by
  exact linked_below (fun q hq => eq q (.inl hq)) ht h

theorem clean_move (eq : Stable s u 7128464 12022128) (ht : t < 1024)
    (h : Clean s t off xs) : Clean u t off xs := by
  refine ⟨h.room,?_⟩
  intro i hi
  obtain ⟨id,r,l⟩ := h.read i hi
  refine ⟨id,?_,linked_move eq ht l⟩
  have hi' := h.room
  have ge : 12022128 ≤ (alignToDword (ptr32 cleanBase (off+i))).toNat := by
    rw [alignToDword_toNat,ptr32_nat cleanRoom (by omega)]
    unfold cleanBase;omega
  rw [MachineState.getWord32,eq _ (.inr ge)]
  exact r

theorem linked_tag (h : Linked s t g x) :
    (524287#64 &&& s.getMem (addr (valueAt g))).toNat = tag x := by
  have val := FtsVerify.Triple.value h.data.2
  change x.val.toNat = (s.getMem (addr (valueAt g))).toNat +
    ((s.getMem (addr (valueAt g+8))).toNat + 0 * 2^64) * 2^64 at val
  rw [BitVec.toNat_and,Nat.and_comm,show (524287#64).toNat = 2^19-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,tag,val]
  omega

theorem low_addr (_hg : g < 160000) :
    3288464#64 + ((word g <<< 5) - (word g <<< 3)) = addr (valueAt g) := by
  rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat,
    addr,valueAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)

/-- 10 instructions, 10 ordinary cycles. -/
def bRTagCode : List (BitVec 32) := [
  0x00381893#32, 0x00581813#32, 0x41180833#32, 0x01070833#32, 0x00083803#32,
  0xfff58893#32, 0x01067833#32, 0x00181813#32, 0x00f502b3#32, 0x01028833#32]

shrincs_block bRTagRun := symRun {noAlias := true} bRTagCode 0x4094#64 10

theorem bRTag_at : CodeAt signImage 0x4094#64 bRTagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bRNextCode : List (BitVec 32) := [
  0xffc68693#32, 0x00088593#32, 0xfc0894e3#32]

shrincs_block bRNextRun := symRun {noAlias := true} bRNextCode 0x40c0#64 3

theorem bRNext_at : CodeAt signImage 0x40c0#64 bRNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def bRIdCode : List (BitVec 32) := [
  0x0006e803#32]

theorem bRId_at : CodeAt signImage 0x4090#64 bRIdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bRStoreCode : List (BitVec 32) := [
  0x00b81023#32]

theorem bRStore_at : CodeAt signImage 0x40bc#64 bRStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def nextRight (n : ℕ) : Word := if n = 0 then 0x40cc else 0x4090

structure RightRegs (s : MachineState) (m n : ℕ) : Prop where
  pc : s.pc = nextRight n
  left : s.getReg .x6 = rowAddr 2 0
  base : s.getReg .x10 = 7128464
  rem : s.getReg .x11 = word n
  mask : s.getReg .x12 = 524287
  ptr : s.getReg .x13 + 4#64 = ptr32 cleanBase (m+n)
  values : s.getReg .x14 = 3288464
  side : s.getReg .x15 = 1048576
  root : s.getReg .x20 = rowAddr 1 0
  right : s.getReg .x23 = rowAddr 3 0

theorem word_back (n : ℕ) : word (n+1) + 18446744073709551615#64 = word n := by
  rw [← add_word,add_assoc,show word 1 + 18446744073709551615#64 = 0 from rfl,add_zero]

theorem ptr_back (a : Word) : a + 18446744073709551612#64 + 4#64 = a := by
  rw [add_assoc,show 18446744073709551612#64 + 4#64 = 0 from rfl,add_zero]

theorem word_eq_zero {n : ℕ} (h : n < 65536) : word n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq,word,BitVec.toNat_ofNat,show (0#64).toNat = 0 by rfl];omega

theorem entry32 {g : ℕ} {z : BitVec 32} (hg : g < 160000)
    (e : z = BitVec.ofNat 32 g) : z.zeroExtend 64 = word g := by
  rw [e,BitVec.toNat_eq,BitVec.toNat_setWidth,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem fetch_right {s : MachineState} {m n g : ℕ} {x : VT} (h : RightRegs s m (n+1))
    (hr : m+n < 86000) (read : s.getWord32 (ptr32 cleanBase (m+n)) = BitVec.ofNat 32 g)
    (link : Linked s 3 g x) :
    ∃ u, Steps signImage s 11 11 u ∧ u.pc = 0x40bc ∧ u.getReg .x16 = addr (bucket 1 (tag x)) ∧
      u.getReg .x17 = word n ∧ RegsPreserved [.x5,.x16,.x17] s u ∧ u.mem = s.mem := by
  have pc : s.pc = 0x4090 := h.pc
  have fp : s.getReg .x13 = ptr32 cleanBase (m+n) :=
    add_right_cancel (h.ptr.trans (ptr_succ _ _).symm)
  have hf : fetch signImage s = some (.base (.LWU .x16 .x13 0)) :=
    CodeAt.fetch_at bRId_at 0 0x0006e803#32 rfl s pc
  have sw := KeyRoot.Search.lwu_step hf fp (ptr32_valid cleanRoom hr)
  rw [pc,entry32 link.data.1 read] at sw
  let w := (s.setReg .x16 (word g)).setPC 0x4094
  have val : w.getReg .x16 = word g := rfl
  have lo : w.getReg .x14 + ((w.getReg .x16 <<< 5) - (w.getReg .x16 <<< 3)) = addr (valueAt g) := by
    rw [val,show w.getReg .x14 = _ from h.values]
    exact low_addr link.data.1
  have ho : bRTagRun.res.obligs w := by
    simp only [Result.obligs,bRTagRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (w.getReg .x14 + ((w.getReg .x16 <<< 5) - (w.getReg .x16 <<< 3)) + (0:Word)) 8 = true
    rw [add_zero,lo,← PathRead.stored_at link.data.1]
    exact (PathRead.node_read link.data.1 link.data.2).room
  let u := bRTagRun.res.toState w
  have a : RegsPreserved [.x5,.x16,.x17] s w := setReg_regsPreserved (clob:=[.x5,.x16,.x17]) (rd:=.x16) (by decide) s (word g)
  have b : RegsPreserved [.x5,.x16,.x17] w u := SymState.regsPreserved rfl w _
  refine ⟨u,sw.trans (symRun_sound bRTagRun bRTag_at w rfl ho),rfl,?_,?_,
    a.trans b (by decide) (by decide),rfl⟩
  · change w.getReg .x10 + w.getReg .x15 + ((w.getReg .x12 &&&
       w.getMem (w.getReg .x14 + ((w.getReg .x16 <<< 5) - (w.getReg .x16 <<< 3)))) <<< 1) = _
    rw [lo,show w.getReg .x10 = _ from h.base,show w.getReg .x15 = _ from h.side,
        show w.getReg .x12 = _ from h.mask,← linked_tag link]
    exact SignerFill.bucketPointer 1 _
  · change s.getReg .x11 + 18446744073709551615#64 = _
    rw [h.rem,word_back]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


theorem store_right {s : MachineState} {m n g : ℕ} {x : VT} (h : RightRegs s m (n+1))
    (hr : m+n < 86000) (hn : n+1 < 65536)
    (read : s.getWord32 (ptr32 cleanBase (m+n)) = BitVec.ofNat 32 g)
    (link : Linked s 3 g x) :
    ∃ v, Steps signImage s 15 15 v ∧ RightRegs v m n ∧ v.getReg .x2 = s.getReg .x2 ∧
      Stable s v 8177040 9225616 ∧
      ∀ i < 2^19, half v (bucket 1 i) = if i = tag x then n+1 else half s (bucket 1 i) := by
  obtain ⟨u,su,pc,ptr,counter,regs,mem⟩ := fetch_right h hr read link
  have hf : fetch signImage u = some (.base (.SH .x16 .x11 0)) :=
    CodeAt.fetch_at bRStore_at 0 0x00b81023#32 rfl u pc
  have eh : u.getReg .x16 + signExtend12 0 = addr (bucket 1 (tag x)) := by
    change u.getReg .x16 + (0:Word) = _
    rw [add_zero,ptr]
  have eq : (u.getReg .x11).toNat % 2^16 = n+1 := by
    rw [regs _ (by decide),h.rem,word,BitVec.toNat_ofNat];omega
  have hw := AVL.Image.store hf eh (bucketBounds (by decide) (tag_lt x)).1 eq
  rw [pc] at hw
  let w := (writeH u (bucket 1 (tag x)) (n+1)).setPC 0x40c0
  have sv := symRun_sound bRNextRun bRNext_at w rfl (by trivial)
  refine ⟨_,(su.trans hw).trans sv,⟨?_,(regs _ (by decide)).trans h.left,
    (regs _ (by decide)).trans h.base,counter,(regs _ (by decide)).trans h.mask,?_,
    (regs _ (by decide)).trans h.values,(regs _ (by decide)).trans h.side,
    (regs _ (by decide)).trans h.root,(regs _ (by decide)).trans h.right⟩,
    regs .x2 (by decide),?_,?_⟩
  · change (if u.getReg .x17 != 0#64 then 0x4090#64 else 0x40cc#64) = _
    simp only [counter,bne_iff_ne,ne_eq,word_eq_zero (by omega : n < 65536),nextRight]
    by_cases e : n = 0 <;> simp only [e,not_true_eq_false,if_true,if_false,not_false_eq_true] <;> rfl
  · change u.getReg .x13 + 18446744073709551612#64 + 4#64 = _
    rw [ptr_back,regs _ (by decide)]
    exact add_right_cancel (h.ptr.trans (ptr_succ _ _).symm)
  · intro q hq
    exact (bucket_write (tag_lt x) u (n+1) q hq).trans (by unfold MachineState.getMem;rw [mem])
  · intro i hi
    change half (writeH u (bucket 1 (tag x)) (n+1)) (bucket 1 i) = _
    rw [half_write _ (bucketBounds (by decide) (tag_lt x)).1 (bucketBounds (by decide) hi).1 _ hn]
    simp only [show bucket 1 i = bucket 1 (tag x) ↔ i = tag x by unfold bucket;omega]
    unfold half MachineState.getHalfword MachineState.getMem
    rw [mem]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


def lookup (x : VT) (ys : List VT) := (ys.filter (fun y => agree 19 x.val y.val)).head?

theorem lookup_cons (x y : VT) (ys : List VT) :
    lookup x (y::ys) = if tag x = tag y then some y else lookup x ys := by
  simp only [lookup,List.filter_cons,agree,beq_iff_eq,tag]
  split <;> rfl

def BucketHit (s : MachineState) (m k : ℕ) : Option VT → Prop
  | none => k = 0
  | some y => ∃ j g, k = j+1 ∧ m+j < 86000 ∧
      s.getWord32 (ptr32 cleanBase (m+j)) = BitVec.ofNat 32 g ∧ Linked s 3 g y

def Indexed (s : MachineState) (m : ℕ) (ys : List VT) :=
  ∀ x, BucketHit s m (half s (bucket 1 (tag x))) (lookup x ys)

theorem wider {s v : MachineState} (h : Stable s v 8177040 9225616) :
    Stable s v 7128464 12022128 := fun a ha => h a (by omega)

theorem BucketHit.move {s u : MachineState} {m k : ℕ} {z : Option VT}
    (hit : BucketHit s m k z) (eq : Stable s u 7128464 12022128) : BucketHit u m k z := by
  cases z with
  | none => exact hit
  | some y =>
    obtain ⟨j,g,hj,hb,read,link⟩ := hit
    refine ⟨j,g,hj,hb,?_,linked_move eq (by decide) link⟩
    have ge : 12022128 ≤ (alignToDword (ptr32 cleanBase (m+j))).toNat := by
      rw [alignToDword_toNat,ptr32_nat cleanRoom hb.le]
      unfold cleanBase;omega
    rw [MachineState.getWord32,eq _ (.inr ge)]
    exact read

/-- Right-to-left writes leave the earliest compatible child for every possible probe. -/
theorem index_right {s : MachineState} {m n : ℕ} {ys : List VT}
    (h : RightRegs s m (n+ys.length)) (hy : Clean s 3 (m+n) ys)
    (bound : n+ys.length < 65536) (zero : ∀ i < 2^19, half s (bucket 1 i) = 0) :
    ∃ v, Steps signImage s (15*ys.length) (15*ys.length) v ∧ RightRegs v m n ∧
      v.getReg .x2 = s.getReg .x2 ∧ Stable s v 8177040 9225616 ∧ Indexed v m ys := by
  induction ys generalizing n with
  | nil =>
    exact ⟨s,Steps.refl _,h,rfl,fun _ _ => rfl,fun x => zero _ (tag_lt x)⟩
  | cons y ys ih =>
    rw [List.length_cons,show n + (ys.length+1) = n+1+ys.length by omega] at h bound
    obtain ⟨u,su,hu,sp,st,idx⟩ := ih (n:=n+1) h
      (by rw [← Nat.add_assoc];exact hy.cons.2) bound
    have room := hy.room
    rw [List.length_cons] at room
    obtain ⟨g,rd,lk⟩ := (clean_move (wider st) (by decide) hy).cons.1
    obtain ⟨v,uv,hv,vp,vt,write⟩ := store_right hu (by omega) (by omega) rd lk
    rw [List.length_cons,Nat.mul_succ]
    refine ⟨v,su.trans uv,hv,vp.trans sp,st.trans vt,?_⟩
    intro x
    rw [write _ (tag_lt x),lookup_cons]
    split
    · exact BucketHit.move (z:=some y) ⟨n,g,rfl,by omega,rd,lk⟩ (wider vt)
    · exact (idx x).move (wider vt)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}

/-- Caller save area and immutable lists which survive a tip insertion. -/
structure TipFrame (s u : MachineState) (sp : ℕ) : Prop where
  regs : RegsPreserved Unwind.clobbers s u
  stack : ∀ q : Word, sp+192 ≤ q.toNat → u.getMem q = s.getMem q
  lists : ∀ q : Word, 11529624 ≤ q.toNat → q.toNat < 12859520 → u.getMem q = s.getMem q

def oracleTip (pos : Pos) (l : ℕ) (xs : List Node) (a : KeyRoot.Search.Init.Args) (j : ℕ) :=
  let c := context pos l xs
  let h := c.lv a.k a.i
  merkleNodeOf <$> S2795.Scheme.hQuery (c.ask a.k a.i j h.1 h.2)

theorem tip_frame (out : SignerInsert.Inserted s sp ix base n x y t f node)
    (room : SignerInsert.Space sp) : TipFrame s f sp := by
  have ok := (out.fresh room).seen.layout
  have lim := ok.2.2.2.2
  have row := Memory.tree_valid ok.2.2.1 (f:=7) (by decide)
  refine ⟨out.returned.regs,out.above room,?_⟩
  intro q lo up
  apply out.sparse room
  constructor
  · exact up
  · rw [ne_eq,BitVec.toNat_eq,row.1.nat];omega
  · unfold Unwind.dirtyFlag;omega
  · omega
  · unfold Unwind.valueAt;omega
  · omega
  · omega

theorem tip_installed (out : SignerInsert.Inserted s sp ix base n x y t f node)
    (room : SignerInsert.Space sp) (ok : Permit s ix base n) (valid : Valid n t) :
    SignerFill.Model.Installed s f ix base n node := by
  have full := out.fresh room
  have hi := full.seen.layout.2.2.1
  exact ⟨SignerFill.Model.installSame out room ok valid,
    fun _ hj ne => (out.sparse room).row hi hi hj (.inr ne),
    fun _ _ bound ne => (out.sparse room).value hi bound ne,full.value,full.count⟩

abbrev tipBase (a : Search.Init.Args) (cap : ℕ) := Search.Init.base (.tip cap) a

open Unwind (childrenAt valueAt valueValid dirtyFlag) in
open Memory (tree_valid) in
theorem tip_children {i g : ℕ} (h : SignerInsert.Sparse ix g s f) (hi : ix < 1024) (id : i < 160000)
    (ne : i ≠ g) : f.getMem (addr (childrenAt i)) = s.getMem (addr (childrenAt i)) := by
  obtain ⟨_,_,a,lo,up,offset⟩ := valueValid id
  have j := tree_valid hi (f:=7) (by decide)
  apply h
  constructor
  all_goals try rw [a.nat]
  · omega
  · rw [ne_eq,BitVec.toNat_eq,a.nat,j.1.nat];omega
  · unfold dirtyFlag;omega
  · omega
  · unfold valueAt at *;omega
  · omega
  · omega

structure TipOutput (s : MachineState) (sp : ℕ) (pos : Pos) (l : ℕ) (xs : List Node)
    (a : Search.Init.Args) (cap : ℕ) (vs : List Node) (f : MachineState) (node : Node) : Prop where
  pc : f.pc = 0x4154
  ret : f.getReg .x10 = addr (tipBase a cap + vs.length)
  frame : TipFrame s f sp
  writes : Writes s f (.tip cap) a
  buffer : Buffer f l xs
  data : Data f pos l (.tip cap) a (.tip (vs++[node]))
  record : Record f a.t (tipBase a cap+vs.length) (.low node vs.length)
  links : ∀ i, i < 160000 → (i < tipBase a cap ∨ tipBase a cap+cap ≤ i) →
    f.getMem (addr (Unwind.childrenAt i)) = s.getMem (addr (Unwind.childrenAt i))
  flag : SignerFill.Model.dirty f =
    if node ∈ vs then 1 else SignerFill.Model.dirty s

theorem TipInsert.output (call : TipInsert s a.t) (room : SignerInsert.Space sp)
    (high : sp+192 ≤ 16773336) (site : SignerFill.Model.Site l (.tip cap) a) (ne : a.t ≠ 1)
    (buf : Buffer s l xs) (row : Data s pos l (.tip cap) a (.tip vs)) (yes : vs.length < cap)
    (idx : First t vs) (valid : Valid vs.length t)
    (out : SignerInsert.Inserted s sp a.t (tipBase a cap) vs.length 0 0 t f node) :
    TipOutput s sp pos l xs a cap vs f node := by
  have raw := out.fresh room
  have ins := tip_installed out room (row.permit site ne yes rfl) valid
  have ledger := SignerFill.Model.bookFresh raw valid (row.book ne).toFlags idx
  have history : SignerFill.Model.History f a.t (tipBase a cap) (vs++[node]) := by
    obtain ⟨t',first,rep⟩ := ledger.tree
    exact ⟨by simp only [List.length_append,List.length_cons,List.length_nil];exact ins.count,
      t',first.catalogue,rep⟩
  have last := (site.room ne).last
  have fresh : Record f a.t (tipBase a cap+vs.length) (.low node vs.length) := by
    refine .low (ins.current (v:=.low node vs.length) site ne row.toStatic yes trivial) ?_
    rw [ins.row 5 (by decide) (by decide),row.base,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have frame := tip_frame out room
  have fixed := buf.move site.layer ins.same (frame.stack _ (by
    rw [(SignerInsert.depthPtr site.layer).2.nat]
    unfold SignerInsert.depthSlot;omega))
  refine ⟨by rw [out.returned.pc,call.link];rfl,out.returned.result,frame,
    ins.writes site ne yes,fixed,row.after (st':=.tip (vs++[node])) site ne yes ins history
      ((row.examined ne).tip ins.same.archive fresh) ledger rfl,fresh,
    fun _ hi away => tip_children (out.sparse room) site.high hi (by omega),?_⟩
  rw [SignerFill.Model.dirty,raw.dirty,idx node]
  by_cases m : node ∈ vs <;> simp [m,SignerFill.Model.dirty]

theorem TipInsert.run (call : TipInsert s a.t) (room : SignerInsert.Space sp)
    (rsp : s.getReg .x2 = cell (addr sp) 24) (high : sp+192 ≤ 16773336)
    (site : SignerFill.Model.Site l (.tip cap) a) (ne : a.t ≠ 1) (range : TipRange l a)
    (buf : Buffer s l xs) (row : Data s pos l (.tip cap) a (.tip vs)) (yes : vs.length < cap) :
    Within signImage s (oracleTip pos l xs a vs.length) 1671 (TipOutput s sp pos l xs a cap vs) := by
  obtain ⟨t,ready,cat⟩ := row.row site ne yes
  have source : SignerInsert.Source s sp a.t (tipBase a cap) vs.length 0 0 t :=
    ⟨room,ready.layout,ready.seen,call.pc,rsp,call.tree,
      by rw [call.left];rfl,by rw [call.right];rfl,ready.baseMem,ready.count⟩
  have flag : s.getMem (SignerFill.field a.t 4) ≠ 0 := by rw [row.flag,SignerFill.Model.kind];decide
  have run := source.tipContext row.coord flag range.shape (fun _ => ⟨high,buf.depth⟩)
    buf.length range.range buf.leaves
  exact run.weaken le_rfl (fun _ _ out =>
    call.output room high site ne buf row yes cat ready.seen.valid out)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}

def tipTemps : List Reg := .x1 :: Unwind.clobbers

structure TipProgress (s : MachineState) (sp : ℕ) (pos : Pos) (l : ℕ) (xs : List Node)
    (a : Search.Init.Args) (cap : ℕ) (vs : List Node) (f : MachineState) : Prop where
  regs : RegsPreserved tipTemps s f
  stack : ∀ q : Word, sp+192 ≤ q.toNat → f.getMem q = s.getMem q
  lists : ∀ q : Word, 11529624 ≤ q.toNat → q.toNat < 12859520 → f.getMem q = s.getMem q
  writes : Writes s f (.tip cap) a
  buffer : Buffer f l xs
  data : Data f pos l (.tip cap) a (.tip vs)
  links : ∀ i, i < 160000 → (i < tipBase a cap ∨ tipBase a cap+cap ≤ i) →
    f.getMem (addr (Unwind.childrenAt i)) = s.getMem (addr (Unwind.childrenAt i))

theorem TipProgress.start (sp : ℕ) (buf : Buffer s l xs) (row : Data s pos l (.tip cap) a (.tip vs)) :
    TipProgress s sp pos l xs a cap vs s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,Same.ofMem rfl,buf,row,fun _ _ _ => rfl⟩

theorem TipProgress.advance (prev : TipProgress s sp pos l xs a cap vs u)
    (site : SignerFill.Model.Site l (.tip cap) a) (bound : vs.length ≤ cap)
    (m : v.mem = u.mem) (regs : RegsPreserved tipTemps u v) :
    TipProgress s sp pos l xs a cap vs v := by
  have eq (q : Word) : v.getMem q = u.getMem q := by unfold MachineState.getMem;rw [m]
  exact ⟨fun r h => (regs r h).trans (prev.regs r h),
    fun _ lo => (eq _).trans (prev.stack _ lo),
    fun _ lo up => (eq _).trans (prev.lists _ lo up),prev.writes.trans (.ofMem m),
    prev.buffer.move site.layer (Same.ofMem (z:=SignerFill.Model.zone (.tip cap) a) m) (eq _),
    prev.data.copy site bound (.ofMem m),
    fun _ hi off => (eq _).trans (prev.links _ hi off)⟩

theorem TipProgress.extend (prev : TipProgress s sp pos l xs a cap vs u)
    (out : TipOutput u sp pos l xs a cap vs f node) :
    TipProgress s sp pos l xs a cap (vs++[node]) f := by
  refine ⟨?_,fun _ lo => (out.frame.stack _ lo).trans (prev.stack _ lo),
    fun _ lo up => (out.frame.lists _ lo up).trans (prev.lists _ lo up),
    prev.writes.trans out.writes,out.buffer,out.data,
    fun _ hi off => (out.links _ hi off).trans (prev.links _ hi off)⟩
  intro r no
  exact (out.frame.regs _ (fun mem => no (List.mem_cons_of_mem _ mem))).trans (prev.regs _ no)

theorem TipProgress.plain (prev : TipProgress s sp pos l xs a cap vs u)
    (site : SignerFill.Model.Site l (.tip cap) a) (hj : j < 14) (plain : SignerFill.Model.Plain j) :
    u.getMem (rowAddr a.t j) = s.getMem (rowAddr a.t j) := by
  rw [row_at]
  exact prev.writes.row _ _ site.high hj (.inr plain)

structure ReadyLists (s : MachineState) (sp : ℕ) (pos : Pos) (l : ℕ) (xs : List Node)
    (a : Search.Init.Args) (cap : ℕ) (vs : List Node) (f : MachineState) (ys : List Node) : Prop where
  length : ys.length = cap-vs.length
  rowLength : (vs++ys).length = cap
  pc : f.pc = 0x4160
  count : f.getReg .x14 = word cap
  row : f.getReg .x20 = rowAddr a.t 0
  saved : TipProgress s sp pos l xs a cap (vs++ys) f

/-- Batch tip inserts exactly the remaining salts. Each call costs at most
1671 cycles and the surrounding loop adds nine, plus the final test. -/
theorem tipBatch (start : TipAt s a.t vs.length cap) (room : SignerInsert.Space sp)
    (rsp : s.getReg .x2 = cell (addr sp) 24) (high : sp+192 ≤ 16773336)
    (site : SignerFill.Model.Site l (.tip cap) a) (ne : a.t ≠ 1) (range : TipRange l a)
    (buf : Buffer s l xs) (row : Data s pos l (.tip cap) a (.tip vs)) (yes : vs.length ≤ cap) :
    Within signImage s (S2795.Scheme.seqM (oracleTip pos l xs a) (cap-vs.length) vs.length)
      ((cap-vs.length)*1680+3) (ReadyLists s sp pos l xs a cap vs) := by
  let I (_ : ℕ) (ys : List Node) (u : MachineState) :=
    TipProgress s sp pos l xs a cap (vs++ys) u
  have top : cap ≤ 7859 := (site.room ne).limit
  have call : ∀ j ys v u, j < cap-vs.length → ys.length = j → TipAt v a.t (vs.length+j) cap →
      I j ys v → TipInsert u a.t →
      RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14] v u → u.mem = v.mem →
      Within signImage u (oracleTip pos l xs a (vs.length+j)) 1671
        (fun w x => TipAt w a.t (vs.length+(j+1)) cap ∧ I (j+1) (ys++[x]) w) := by
    intro j ys v u lt hlen prev pr go regs m
    have len : (vs++ys).length = vs.length+j := by rw [List.length_append,hlen]
    have lim : (vs++ys).length < cap := by omega
    have ru : RegsPreserved tipTemps v u :=
      fun r h => regs r (by cases r <;> first | decide | simp [tipTemps,Unwind.clobbers] at h)
    have old := TipProgress.advance pr site lim.le m ru
    have stack := (old.regs .x2 (by decide)).trans rsp
    have step := go.run room stack high site ne range old.buffer old.data lim
    rw [← len]
    refine step.weaken le_rfl ?_
    intro w x out
    have after := old.extend out
    constructor
    · refine ⟨out.pc,(after.regs .x9 (by decide)).trans start.tree,
        (after.regs .x20 (by decide)).trans start.row,?_,?_⟩
      · rw [row_at]
        have hist := (after.data.history ne).count
        simp only [seen,List.length_append,hlen,List.length_cons,List.length_nil] at hist
        rw [← Nat.add_assoc]
        exact hist
      · exact (after.plain site (by decide) (by unfold SignerFill.Model.Plain;decide)).trans start.bound
    · simpa only [I,List.append_assoc] using after
  have init : I 0 [] s := by simpa only [I,List.append_nil] using TipProgress.start sp buf row
  have run := fill_tip (I:=I) (insert:=oracleTip pos l xs a) (fee:=1671) start
    site.high (by omega) yes init call
  refine run.weaken le_rfl ?_
  rintro f ys ⟨len,pc,cnt,v,ready,pr,regs,m⟩
  have full : (vs++ys).length = cap := by rw [List.length_append];omega
  have fixed := TipProgress.advance pr site full.le m
    (fun r h => regs r (by cases r <;> first | decide | simp [tipTemps,Unwind.clobbers] at h))
  exact ⟨len,full,pc,cnt,(fixed.regs .x20 (by decide)).trans start.row,fixed⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)

/-- 3 instructions, 3 ordinary cycles. -/
def bRTestCode : List (BitVec 32) := [
  0x058bb583#32, 0xf3043303#32, 0x06058863#32]

shrincs_block bRTestRun := symRun {noAlias := true} bRTestCode 0x4054#64 3

theorem bRTest_at : CodeAt signImage 0x4054#64 bRTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 12 instructions, 12 ordinary cycles. -/
def bRStartCode : List (BitVec 32) := [
  0x028bb603#32, 0x00165693#32, 0x008a3603#32, 0x00d586b3#32, 0x00269693#32,
  0x00bcb737#32, 0x13070713#32, 0x00e686b3#32, 0xffc68693#32, 0x00323737#32,
  0xd9070713#32, 0x001007b7#32]

shrincs_block bRStartRun := symRun {noAlias := true} bRStartCode 0x4060#64 12

theorem bRStart_at : CodeAt signImage 0x4060#64 bRStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure ClearAt (s : MachineState) : Prop where
  pc : s.pc = 0x4054
  fp : s.getReg .x8 = 16769248
  save : s.getMem 16769040 = rowAddr 2 0
  base : s.getReg .x10 = 7128464
  root : s.getReg .x20 = rowAddr 1 0
  right : s.getReg .x23 = rowAddr 3 0
  mask : s.getMem (rowAddr 1 1) = 524287
  zero : ∀ i < 2^19, half s (bucket 1 i) = 0

structure BeginLeft (s : MachineState) : Prop where
  pc : s.pc = 0x40cc
  left : s.getReg .x6 = rowAddr 2 0
  base : s.getReg .x10 = 7128464
  root : s.getReg .x20 = rowAddr 1 0
  right : s.getReg .x23 = rowAddr 3 0

theorem mem_same {s u : MachineState} (m : u.mem = s.mem) (q : Word) : u.getMem q = s.getMem q := by
  unfold MachineState.getMem;rw [m]

theorem right_test {s : MachineState} {m : ℕ} {ys : List VT} (h : ClearAt s) (side : Side s 3 m ys) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if ys.length = 0 then 0x40cc else 0x4060) ∧
      u.getReg .x6 = rowAddr 2 0 ∧ u.getReg .x11 = word ys.length ∧
      RegsPreserved [.x6,.x11] s u ∧ u.mem = s.mem := by
  have ht : s.getMem (s.getReg .x23 + 88#64) = word ys.length := by
    rw [h.right];exact side.count
  have ho : bRTestRun.res.obligs s := by
    simp only [Result.obligs,bRTestRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp,h.right]
    decide
  refine ⟨_,symRun_sound bRTestRun bRTest_at s h.pc ho,?_,?_,ht,
    SymState.regsPreserved (st:=bRTestRun.res.st) rfl _ _,rfl⟩
  · change (if s.getMem (s.getReg .x23 + 88#64) == 0#64 then 0x40cc#64 else 0x4060#64) = _
    simp only [ht,beq_iff_eq,word_eq_zero side.size]
    split <;> rfl
  · change s.getMem (s.getReg .x8 + 18446744073709551408#64) = _
    rw [h.fp];exact h.save

theorem right_start {s : MachineState} {m n : ℕ} (pc : s.pc = 0x4060)
    (left : s.getReg .x6 = rowAddr 2 0) (base : s.getReg .x10 = 7128464)
    (root : s.getReg .x20 = rowAddr 1 0) (right : s.getReg .x23 = rowAddr 3 0)
    (mask : s.getMem (rowAddr 1 1) = 524287) (count : s.getReg .x11 = word (n+1))
    (start : mid s 3 = word m) :
    ∃ u, Steps signImage s 12 12 u ∧ RightRegs u m (n+1) ∧ u.getReg .x2 = s.getReg .x2 ∧ u.mem = s.mem := by
  have ho : bRStartRun.res.obligs s := by
    simp only [Result.obligs,bRStartRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,root,right]
    decide
  refine ⟨_,symRun_sound bRStartRun bRStart_at s pc ho,
    ⟨rfl,left,base,count,?_,?_,rfl,rfl,root,right⟩,rfl,rfl⟩
  · change s.getMem (s.getReg .x20 + 8#64) = _
    rw [root];exact mask
  · change ((s.getReg .x11 + (s.getMem (s.getReg .x23 + 40#64) >>> 1)) <<< 2) +
      12366124#64 + 4#64 = _
    rw [add_assoc,show 12366124#64 + 4#64 = word cleanBase from rfl,count,right,show s.getMem (rowAddr 3 0 + 40#64) >>> 1 = word m from start,
      add_comm (word _),add_word,ptr_word]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


theorem stable_mem {s u : MachineState} {a b : ℕ} (m : u.mem = s.mem) :
    Stable s u a b := fun q _ => mem_same m q

theorem index_table {s : MachineState} {m : ℕ} {ys : List VT}
    (h : ClearAt s) (side : Side s 3 m ys) :
    ∃ u c, Steps signImage s c c u ∧ c ≤ 15+15*ys.length ∧ BeginLeft u ∧
      u.getReg .x2 = s.getReg .x2 ∧ Stable s u 8177040 9225616 ∧ Indexed u m ys := by
  obtain ⟨w,sw,pc,hl,hn,regs,mw⟩ := right_test h side
  have base := (regs _ (by decide)).trans h.base
  have root := (regs _ (by decide)).trans h.root
  have right := (regs _ (by decide)).trans h.right
  have sp := regs .x2 (by decide)
  cases ys with
  | nil =>
    refine ⟨w,3,sw,by decide,⟨pc,hl,base,root,right⟩,sp,stable_mem mw,?_⟩
    intro x
    change half w (bucket 1 (tag x)) = 0
    unfold half MachineState.getHalfword MachineState.getMem
    rw [mw]
    exact h.zero _ (tag_lt x)
  | cons y ys =>
    obtain ⟨v,wv,hv,vp,mv⟩ := right_start (n:=ys.length) (m:=m) pc hl base root right
      ((mem_same mw _).trans h.mask) hn (by rw [mid,mem_same mw];exact side.start)
    have mem := mv.trans mw
    have z (i : ℕ) (hi : i < 2^19) : half v (bucket 1 i) = 0 := by
      unfold half MachineState.getHalfword MachineState.getMem
      rw [mem]
      exact h.zero i hi
    obtain ⟨u,vu,hu,up,st,idx⟩ := index_right (n:=0) (ys:=y::ys) (s:=v) (m:=m)
      (by rw [Nat.zero_add];exact hv)
      (clean_move (stable_mem mem) (by decide) side.toClean)
      (by rw [Nat.zero_add];exact side.size) z
    exact ⟨u,_,(sw.trans wv).trans vu,le_rfl,⟨hu.pc,hu.left,hu.base,hu.root,hu.right⟩,
      up.trans (vp.trans sp),(stable_mem mem).trans st,idx⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)

/-- 2 instructions, 2 ordinary cycles. -/
def bLTestCode : List (BitVec 32) := [
  0x05833583#32, 0x6a058263#32]

shrincs_block bLTestRun := symRun {noAlias := true} bLTestCode 0x40cc#64 2

theorem bLTest_at : CodeAt signImage 0x40cc#64 bLTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def bLStartCode : List (BitVec 32) := [
  0x02833603#32, 0x008a3683#32, 0x00161613#32, 0xffc67713#32, 0x00bcb637#32,
  0x13060613#32, 0x00e60733#32, 0x003237b7#32, 0xd9078793#32, 0x00100837#32]

shrincs_block bLStartRun := symRun {noAlias := true} bLStartCode 0x40d4#64 10

theorem bLStart_at : CodeAt signImage 0x40d4#64 bLStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bLEndCode : List (BitVec 32) := [
  0x63c0006f#32]

shrincs_block bLEndRun := symRun {noAlias := true} bLEndCode 0x4138#64 1

theorem bLEnd_at : CodeAt signImage 0x4138#64 bLEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure LeftData (s : MachineState) (m n : ℕ) : Prop where
  base : s.getReg .x10 = 7128464
  rem : s.getReg .x11 = word n
  array : s.getReg .x12 = word cleanBase
  mask : s.getReg .x13 = 524287
  ptr : s.getReg .x14 = ptr32 cleanBase m
  values : s.getReg .x15 = 3288464
  side : s.getReg .x16 = 1048576
  right : s.getReg .x23 = rowAddr 3 0

def nextLeft (n : ℕ) : Word := if n = 0 then 0x4138 else 0x40fc

theorem clean_shift (v : Word) :
    (v <<< 1) &&& 18446744073709551612#64 = (v >>> 1) <<< 2 := by
  rw [show (2:ℕ) = 1+1 by rfl,BitVec.shiftLeft_add,BitVec.shiftLeft_ushiftRight,
    BitVec.shiftLeft_and_distrib]
  rfl

theorem left_test {s : MachineState} {m : ℕ} {xs : List VT} (h : BeginLeft s) (side : Side s 2 m xs) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if xs.length = 0 then 0x4774 else 0x40d4) ∧
      u.getReg .x11 = word xs.length ∧ RegsPreserved [.x11] s u ∧ u.mem = s.mem := by
  have ht : s.getMem (s.getReg .x6 + 88#64) = word xs.length := by
    rw [h.left];exact side.count
  have ho : bLTestRun.res.obligs s := by
    simp only [Result.obligs,bLTestRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.left]
    decide
  refine ⟨_,symRun_sound bLTestRun bLTest_at s h.pc ho,?_,ht,
    SymState.regsPreserved (st:=bLTestRun.res.st) rfl _ _,rfl⟩
  change (if s.getMem (s.getReg .x6 + 88#64) == 0#64 then 0x4774#64 else 0x40d4#64) = _
  simp only [ht,beq_iff_eq,word_eq_zero side.size]
  split <;> rfl

theorem left_start {s : MachineState} {m n : ℕ} (pc : s.pc = 0x40d4)
    (left : s.getReg .x6 = rowAddr 2 0) (base : s.getReg .x10 = 7128464)
    (root : s.getReg .x20 = rowAddr 1 0) (right : s.getReg .x23 = rowAddr 3 0)
    (mask : s.getMem (rowAddr 1 1) = 524287) (count : s.getReg .x11 = word n)
    (start : mid s 2 = word m) :
    ∃ u, Steps signImage s 10 10 u ∧ u.pc = 0x40fc ∧ LeftData u m n ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.mem = s.mem := by
  have ho : bLStartRun.res.obligs s := by
    simp only [Result.obligs,bLStartRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,root,left]
    decide
  refine ⟨_,symRun_sound bLStartRun bLStart_at s pc ho,rfl,⟨base,count,rfl,?_,?_,rfl,rfl,right⟩,rfl,rfl⟩
  · change s.getMem (s.getReg .x20 + 8#64) = _
    rw [root];exact mask
  · change (((s.getMem (s.getReg .x6 + 40#64)) <<< 1) &&& 18446744073709551612#64) + word cleanBase = _
    rw [clean_shift,left,show s.getMem (rowAddr 2 0 + 40#64) >>> 1 = word m from start,
      ptr_word]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)

/-- 9 instructions, 9 ordinary cycles. -/
def bLTagCode : List (BitVec 32) := [
  0x00389293#32, 0x00589313#32, 0x405302b3#32, 0x005782b3#32, 0x0002b283#32,
  0x0056f2b3#32, 0x00129293#32, 0x01050333#32, 0x005302b3#32]

shrincs_block bLTagRun := symRun {noAlias := true} bLTagCode 0x4100#64 9

theorem bLTag_at : CodeAt signImage 0x4100#64 bLTagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bLHitCode : List (BitVec 32) := [
  0x68029863#32]

shrincs_block bLHitRun := symRun {noAlias := true} bLHitCode 0x4128#64 1

theorem bLHit_at : CodeAt signImage 0x4128#64 bLHitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def bLNextCode : List (BitVec 32) := [
  0xfff58593#32, 0x00470713#32, 0xfc0594e3#32]

shrincs_block bLNextRun := symRun {noAlias := true} bLNextCode 0x412c#64 3

theorem bLNext_at : CodeAt signImage 0x412c#64 bLNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def bLIdCode : List (BitVec 32) := [
  0x00076883#32]

theorem bLId_at : CodeAt signImage 0x40fc#64 bLIdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def bLLoadCode : List (BitVec 32) := [
  0x0002d283#32]

theorem bLLoad_at : CodeAt signImage 0x4124#64 bLLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem fetch_left {s : MachineState} {m n g : ℕ} {x : VT} (h : LeftData s m n)
    (pc : s.pc = 0x40fc) (hr : m < 86000)
    (read : s.getWord32 (ptr32 cleanBase m) = BitVec.ofNat 32 g)
    (link : Linked s 2 g x) :
    ∃ u, Steps signImage s 10 10 u ∧ u.pc = 0x4124 ∧ u.getReg .x5 = addr (bucket 1 (tag x)) ∧
      u.getReg .x17 = word g ∧ RegsPreserved [.x5,.x6,.x17] s u ∧ u.mem = s.mem := by
  have hf : fetch signImage s = some (.base (.LWU .x17 .x14 0)) :=
    CodeAt.fetch_at bLId_at 0 0x00076883#32 rfl s pc
  have sw := KeyRoot.Search.lwu_step hf h.ptr (ptr32_valid cleanRoom hr)
  rw [pc,entry32 link.data.1 read] at sw
  let w := (s.setReg .x17 (word g)).setPC 0x4100
  have val : w.getReg .x17 = word g := rfl
  have lo : w.getReg .x15 + ((w.getReg .x17 <<< 5) - (w.getReg .x17 <<< 3)) = addr (valueAt g) := by
    rw [val,show w.getReg .x15 = _ from h.values]
    exact low_addr link.data.1
  have ho : bLTagRun.res.obligs w := by
    simp only [Result.obligs,bLTagRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (w.getReg .x15 + ((w.getReg .x17 <<< 5) - (w.getReg .x17 <<< 3)) + (0:Word)) 8 = true
    rw [add_zero,lo,← PathRead.stored_at link.data.1]
    exact (PathRead.node_read link.data.1 link.data.2).room
  let u := bLTagRun.res.toState w
  have a : RegsPreserved [.x5,.x6,.x17] s w := setReg_regsPreserved (clob:=[.x5,.x6,.x17]) (rd:=.x17) (by decide) s (word g)
  have b : RegsPreserved [.x5,.x6,.x17] w u := SymState.regsPreserved rfl w _
  refine ⟨u,sw.trans (symRun_sound bLTagRun bLTag_at w rfl ho),rfl,?_,rfl,
    a.trans b (by decide) (by decide),rfl⟩
  · change w.getReg .x10 + w.getReg .x16 + ((w.getReg .x13 &&&
       w.getMem (w.getReg .x15 + ((w.getReg .x17 <<< 5) - (w.getReg .x17 <<< 3)))) <<< 1) = _
    rw [lo,show w.getReg .x10 = _ from h.base,show w.getReg .x16 = _ from h.side,
        show w.getReg .x13 = _ from h.mask,← linked_tag link]
    exact SignerFill.bucketPointer 1 _

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


theorem half_same {s u : MachineState} (mem : u.mem = s.mem) (p : ℕ) :
    half u p = half s p := by
  unfold half MachineState.getHalfword MachineState.getMem;rw [mem]

theorem probe_left {s : MachineState} {m n g : ℕ} {x : VT} (h : LeftData s m n)
    (pc : s.pc = 0x40fc) (hr : m < 86000)
    (read : s.getWord32 (ptr32 cleanBase m) = BitVec.ofNat 32 g)
    (link : Linked s 2 g x) :
    let k := half s (bucket 1 (tag x))
    ∃ v, Steps signImage s 12 12 v ∧ v.pc = (if k = 0 then 0x412c else 0x47b8) ∧
      v.getReg .x5 = word k ∧ v.getReg .x17 = word g ∧ LeftData v m n ∧
      v.getReg .x2 = s.getReg .x2 ∧ v.mem = s.mem := by
  obtain ⟨u,su,hp,ptr,id,regs,mem⟩ := fetch_left h pc hr read link
  let k := half s (bucket 1 (tag x))
  have hf : fetch signImage u = some (.base (.LHU .x5 .x5 0)) :=
    CodeAt.fetch_at bLLoad_at 0 0x0002d283#32 rfl u hp
  have sw := AVL.Image.load hf ptr (bucketBounds (by decide) (tag_lt x)).1
  rw [hp,half_same mem] at sw
  let w := (u.setReg .x5 (word k)).setPC 0x4128
  have sv := symRun_sound bLHitRun bLHit_at w rfl (by trivial)
  refine ⟨_,(su.trans sw).trans sv,?_,rfl,id,⟨(regs _ (by decide)).trans h.base,
    (regs _ (by decide)).trans h.rem,(regs _ (by decide)).trans h.array,
    (regs _ (by decide)).trans h.mask,(regs _ (by decide)).trans h.ptr,
    (regs _ (by decide)).trans h.values,(regs _ (by decide)).trans h.side,
    (regs _ (by decide)).trans h.right⟩,regs .x2 (by decide),mem⟩
  have small : k < 65536 := BitVec.isLt _
  change (if word k != 0#64 then 0x47b8#64 else 0x412c#64) = (if k = 0 then _ else _)
  simp only [bne_iff_ne,ne_eq,word_eq_zero small]
  by_cases e : k = 0 <;> simp only [e,not_true_eq_false,if_true,if_false,not_false_eq_true] <;> rfl

theorem skip_left {s : MachineState} {m n : ℕ} (h : LeftData s m (n+1)) (pc : s.pc = 0x412c)
    (bound : n < 65536) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = nextLeft n ∧ LeftData u (m+1) n ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.mem = s.mem := by
  have eq : s.getReg .x11 + 18446744073709551615#64 = word n := by rw [h.rem,word_back]
  refine ⟨_,symRun_sound bLNextRun bLNext_at s pc (by trivial),?_,
    ⟨h.base,eq,h.array,h.mask,?_,h.values,h.side,h.right⟩,rfl,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,bLNextRun.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [eq,bne_iff_ne,ne_eq,word_eq_zero bound,nextLeft]
    by_cases e : n = 0 <;> simp only [e,not_true_eq_false,if_true,if_false,not_false_eq_true] <;> rfl
  · change s.getReg .x14 + 4#64 = _
    rw [h.ptr,ptr_succ]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)

/-- 5 instructions, 5 ordinary cycles. -/
def bMatchPtrCode : List (BitVec 32) := [
  0x028bb503#32, 0x00155513#32, 0x00a28533#32, 0x00251513#32, 0x00c50533#32]

shrincs_block bMatchPtrRun := symRun {noAlias := true} bMatchPtrCode 0x47b8#64 5

theorem bMatchPtr_at : CodeAt signImage 0x47b8#64 bMatchPtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def bMatchPackCode : List (BitVec 32) := [
  0x02051513#32, 0x01156533#32, 0x00aff5b7#32, 0xd8a5bc23#32, 0x00100993#32,
  0xf95ff06f#32]

shrincs_block bMatchPackRun := symRun {noAlias := true} bMatchPackCode 0x47d0#64 6

theorem bMatchPack_at : CodeAt signImage 0x47d0#64 bMatchPackCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def bSecondCode : List (BitVec 32) := [
  0xffc52503#32]

theorem bSecond_at : CodeAt signImage 0x47cc#64 bSecondCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem hit_right {s : MachineState} {m j k : ℕ} (pc : s.pc = 0x47b8)
    (row : s.getReg .x23 = rowAddr 3 0) (arr : s.getReg .x12 = word cleanBase)
    (index : s.getReg .x5 = word (j+1)) (start : mid s 3 = word m) (valid : m+j < 86000)
    (read : s.getWord32 (ptr32 cleanBase (m+j)) = BitVec.ofNat 32 k) (small : k < 160000) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x47d0 ∧ u.getReg .x10 = word k ∧
      u.getReg .x17 = s.getReg .x17 ∧ u.getReg .x2 = s.getReg .x2 ∧ u.mem = s.mem := by
  have ho : bMatchPtrRun.res.obligs s := by
    simp only [Result.obligs,bMatchPtrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row]
    decide
  let v := bMatchPtrRun.res.toState s
  have sv := symRun_sound bMatchPtrRun bMatchPtr_at s pc ho
  have addr_eq : v.getReg .x10 + signExtend12 4092 = ptr32 cleanBase (m+j) := by
    change ((s.getReg .x5 + (s.getMem (s.getReg .x23 + 40#64) >>> 1)) <<< 2) +
      s.getReg .x12 + 18446744073709551612#64 = _
    rw [row,index,arr,show s.getMem (rowAddr 3 0 + 40#64) >>> 1 = word m from start,
      add_comm (word _),add_word,ptr_word,← Nat.add_assoc,← ptr_succ,add_assoc,
      show 4#64 + 18446744073709551612#64 = 0 from rfl,add_zero]
  have hf : fetch signImage v = some (.base (.LW .x10 .x10 4092)) :=
    CodeAt.fetch_at bSecond_at 0 0xffc52503#32 rfl v rfl
  let u := (v.setReg .x10 (word k)).setPC 0x47d0
  have su : Steps signImage v 1 1 u := by
    have he : ordinaryStep v (.base (.LW .x10 .x10 4092)) = some u := by
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr_eq,
        ptr32_valid cleanRoom valid,
        show v.getWord32 (ptr32 cleanBase (m+j)) = _ from read,PathRead.signed_index small]
      rfl
    exact Steps.step hf he (Steps.refl _)
  exact ⟨u,sv.trans su,rfl,rfl,rfl,rfl,rfl⟩

def packedId (g k : ℕ) := (word k <<< 32) ||| word g

theorem packed_fields {g k : ℕ} (hg : g < 160000) (hk : k < 160000) :
    (packedId g k).toNat % 2^32 = g ∧ (packedId g k).toNat / 2^32 = k := by
  have eq : (packedId g k).toNat = k*2^32 + g := by
    simp only [packedId,word,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : g < 2^64),Nat.mod_eq_of_lt (by omega : k < 2^64)]
    have hs : k <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
    rw [Nat.mod_eq_of_lt hs,← Nat.shiftLeft_add_eq_or_of_lt (by omega : g < 2^32),Nat.shiftLeft_eq]
  rw [eq];omega

theorem hit_store {s : MachineState} {g k : ℕ} (pc : s.pc = 0x47d0)
    (left : s.getReg .x17 = word g) (right : s.getReg .x10 = word k) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x477c ∧ u.getReg .x10 = 1 ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getMem 11529624 = packedId g k ∧
      Stable s u 11529624 11529632 := by
  have ho : bMatchPackRun.res.obligs s := by
    trivial
  let v := bMatchPackRun.res.toState s
  have sv := symRun_sound bMatchPackRun bMatchPack_at s pc ho
  have out := symRun_sound bTipOutRun bTipOut_at v rfl (by trivial)
  have eq (q : Word) : v.getMem q = if q = 11529624 then packedId g k else s.getMem q := by
    rw [show v = bMatchPackRun.res.toState s from rfl,Result.toState_getMem]
    simp only [bMatchPackRun.res,memEval,Addr.eval,E.eval,BinOp.eval,left,right]
    rfl
  refine ⟨_,sv.trans out,rfl,rfl,rfl,(eq _).trans (if_pos rfl),?_⟩
  intro q hq
  have ne : q ≠ 11529624 := by intro e;subst q;exact (by decide : ¬ ((11529624:Word).toNat < 11529624 ∨ 11529632 ≤ (11529624:Word).toNat)) hq
  exact (eq q).trans (if_neg ne)

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


def Answer (s : MachineState) : Option (VT × VT) → Prop
  | none => s.getReg .x10 = 0
  | some p => s.getReg .x10 = 1 ∧ ∃ g k, s.getMem 11529624 = packedId g k ∧
      Linked s 2 g p.1 ∧ Linked s 3 k p.2

theorem Answer.trails {s : MachineState} {p : VT × VT} (h : Answer s (some p))
    (xs : List Leaf) : Signer.Init.Trails s ⟨xs,p⟩ := by
  obtain ⟨_,g,k,raw,l,r⟩ := h
  have hg := l.data.1
  have hk := r.data.1
  have eq := packed_fields hg hk
  rw [← raw] at eq
  exact PathRead.trails (PathRead.read_root hg hk eq.1 eq.2) l r

theorem short_store {s v : MachineState} (h : Stable s v 11529624 11529632) :
    Stable s v 7128464 12022128 := fun a ha => h a (by omega)

structure EndScan (s u : MachineState) (p : Option (VT × VT)) : Prop where
  pc : u.pc = 0x477c
  sp : u.getReg .x2 = s.getReg .x2
  mem : Stable s u 11529624 11529632
  result : Answer u p

theorem EndScan.prev {s u v : MachineState} {p : Option (VT × VT)}
    (h : EndScan u v p) (sp : u.getReg .x2 = s.getReg .x2) (mem : u.mem = s.mem) : EndScan s v p :=
  ⟨h.pc,h.sp.trans sp,(stable_mem mem).trans h.mem,h.result⟩

theorem hit_done {s : MachineState} {x y : VT} {n a m i g : ℕ}
    (pc : s.pc = 0x47b8) (h : LeftData s a n) (start : mid s 3 = word m)
    (id : s.getReg .x17 = word g) (l : Linked s 2 g x)
    (idx : s.getReg .x5 = word i) (hit : BucketHit s m i (some y)) :
    ∃ v, Steps signImage s 13 13 v ∧ EndScan s v (some (x,y)) := by
  obtain ⟨j,k,rfl,valid,read,r⟩ := hit
  obtain ⟨u,su,up,uk,ug,usp,um⟩ := hit_right pc h.right h.array idx start valid read r.data.1
  obtain ⟨v,uv,vp,ok,vsp,raw,st⟩ := hit_store up (ug.trans id) uk
  have mem := (stable_mem um).trans st
  exact ⟨v,su.trans uv,vp,vsp.trans usp,mem,ok,g,k,raw,
    linked_move (short_store mem) (by decide) l,linked_move (short_store mem) (by decide) r⟩

theorem empty_done {s : MachineState} (pc : s.pc = 0x4774) :
    ∃ u, Steps signImage s 2 2 u ∧ EndScan s u none :=
  ⟨_,symRun_sound bTipNoListRun bTipNoList_at s pc (by trivial),rfl,rfl,fun _ _ => rfl,rfl⟩

theorem pair_head (x : VT) (xs ys : List VT) :
    (pairs 19 (x::xs) ys).head? = (Option.map (fun y => (x,y)) (lookup x ys)).or
      (pairs 19 xs ys).head? := by
  simp only [pairs,lookup,List.flatMap_cons,List.head?_append,List.head?_map]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


theorem Indexed.same {s u : MachineState} {m : ℕ} {ys : List VT} (h : Indexed s m ys)
    (mem : u.mem = s.mem) : Indexed u m ys := by
  intro x
  rw [half_same mem]
  exact (h x).move (stable_mem mem)

/-- A missing tag advances exactly one clean entry. A hit ends the scan immediately. -/
theorem scan_left {s : MachineState} {a m : ℕ} {xs ys : List VT} (pc : s.pc = nextLeft xs.length)
    (h : LeftData s a xs.length) (hx : Clean s 2 a xs) (size : xs.length < 65536)
    (right : mid s 3 = word m) (idx : Indexed s m ys) :
    ∃ v c, Steps signImage s c c v ∧ c ≤ 15*xs.length+10 ∧ EndScan s v (pairs 19 xs ys).head? := by
  induction xs generalizing a s with
  | nil =>
    have st := symRun_sound bLEndRun bLEnd_at s pc (by trivial)
    obtain ⟨u,su,hu⟩ := empty_done (s:=bLEndRun.res.toState s) rfl
    exact ⟨u,3,st.trans su,by decide,hu.prev (s:=s) rfl rfl⟩
  | cons x xs ih =>
    have room := hx.room
    rw [List.length_cons] at room size
    obtain ⟨⟨g,read,l⟩,tail⟩ := hx.cons
    obtain ⟨u,su,up,uk,ug,hu,usp,um⟩ := probe_left h pc (by omega) read l
    have hit := idx x
    have midu : mid u 3 = word m := by rw [mid,mem_same um];exact right
    rw [pair_head,List.length_cons,Nat.mul_succ]
    cases e : lookup x ys with
    | none =>
      rw [e] at hit
      have zero : half s (bucket 1 (tag x)) = 0 := hit
      rw [if_pos zero] at up
      obtain ⟨w,uw,wp,hw,wsp,wm⟩ := skip_left (n:=xs.length) hu up (by omega)
      have mem := wm.trans um
      obtain ⟨v,c,wv,bnd,endv⟩ := ih wp hw (clean_move (stable_mem mem) (by decide) tail)
        (by omega) (by rw [mid,mem_same mem];exact right) (idx.same mem)
      exact ⟨v,15+c,(su.trans uw).trans wv,by omega,endv.prev (wsp.trans usp) mem⟩
    | some y =>
      rw [e] at hit
      have ne : half s (bucket 1 (tag x)) ≠ 0 := by
        obtain ⟨j,_,eq,_⟩ := hit
        omega
      rw [if_neg ne] at up
      obtain ⟨v,uv,ev⟩ := hit_done up hu midu ug (linked_move (stable_mem um) (by decide) l)
        uk (hit.move (stable_mem um))
      exact ⟨v,25,su.trans uv,by omega,ev.prev usp um⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


theorem search_index {s : MachineState} {a m : ℕ} {xs ys : List VT} (h : BeginLeft s)
    (mask : s.getMem (rowAddr 1 1) = 524287) (side : Side s 2 a xs)
    (right : mid s 3 = word m) (idx : Indexed s m ys) :
    ∃ v c, Steps signImage s c c v ∧ c ≤ 15*xs.length+22 ∧ EndScan s v (pairs 19 xs ys).head? := by
  obtain ⟨u,su,pc,count,regs,um⟩ := left_test h side
  have sp := regs .x2 (by decide)
  cases xs with
  | nil =>
    obtain ⟨w,uw,endw⟩ := empty_done (s:=u) pc
    exact ⟨w,4,su.trans uw,by decide,endw.prev sp um⟩
  | cons x xs =>
    obtain ⟨w,uw,wp,hw,wsp,wm⟩ := left_start (s:=u) (m:=a) pc
      ((regs _ (by decide)).trans h.left) ((regs _ (by decide)).trans h.base)
      ((regs _ (by decide)).trans h.root) ((regs _ (by decide)).trans h.right)
      ((mem_same um _).trans mask) count (by rw [mid,mem_same um];exact side.start)
    have mem := wm.trans um
    obtain ⟨v,c,wv,bnd,ev⟩ := scan_left (xs:=x::xs) wp hw
      (clean_move (stable_mem mem) (by decide) side.toClean) side.size
      (by rw [mid,mem_same mem];exact right) (idx.same mem)
    exact ⟨v,12+c,(su.trans uw).trans wv,by omega,ev.prev (wsp.trans sp) mem⟩

theorem Side.move {s u : MachineState} {t a : ℕ} {xs : List VT}
    (h : Side s t a xs) (ht : t < 1024) (eq : Stable s u 7128464 12022128) : Side u t a xs := by
  have row (j : ℕ) (hj : j < 14) : u.getMem (rowAddr t j) = s.getMem (rowAddr t j) := by
    apply eq;left;rw [row_nat ht hj];omega
  refine ⟨clean_move eq ht h.toClean,h.size,?_,(row _ (by decide)).trans h.count⟩
  rw [mid,row 5 (by decide)];exact h.start

structure Closed (s u : MachineState) (p : Option (VT × VT)) : Prop where
  pc : u.pc = 0x477c
  sp : u.getReg .x2 = s.getReg .x2
  mem : Stable s u 7128464 12022128
  result : Answer u p

/-- Resolve both empty and nonempty child lists, including all collisions in the bucket table. -/
theorem choose_pair {s : MachineState} {a m : ℕ} {xs ys : List VT} (h : ClearAt s)
    (left : Side s 2 a xs) (right : Side s 3 m ys) :
    ∃ v c, Steps signImage s c c v ∧ c ≤ 37+15*(xs.length+ys.length) ∧
      Closed s v (pairs 19 xs ys).head? := by
  obtain ⟨u,c,su,bc,hu,sp,st,idx⟩ := index_table h right
  have eq := wider st
  obtain ⟨v,d,uv,bd,hv⟩ := search_index hu ((eq _ (.inl (by decide : (rowAddr 1 1).toNat < 7128464))).trans h.mask)
    (left.move (by decide) eq) (right.move (by decide) eq).start idx
  exact ⟨v,c+d,su.trans uv,by omega,hv.pc,hv.sp.trans sp,eq.trans (short_store hv.mem),hv.result⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)

/-- 11 instructions, 11 ordinary cycles. -/
def bJoinRowCode : List (BitVec 32) := [
  0x00549513#32, 0x00849593#32, 0x40a585b3#32, 0x00bb85b3#32, 0xf2b43823#32,
  0x00499513#32, 0x00799993#32, 0x40a985b3#32, 0x00100513#32, 0x00bb8bb3#32,
  0x1ca49e63#32]

shrincs_block bJoinRowRun := symRun {noAlias := true} bJoinRowCode 0x3ff4#64 11

theorem bJoinRow_at : CodeAt signImage 0x3ff4#64 bJoinRowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def bJoinLayerCode : List (BitVec 32) := [
  0x001ce5b7#32, 0xd505b583#32, 0x00300613#32, 0x1cc59663#32]

shrincs_block bJoinLayerRun := symRun {noAlias := true} bJoinLayerCode 0x4020#64 4

theorem bJoinLayer_at : CodeAt signImage 0x4020#64 bJoinLayerCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure AfterChildren (s : MachineState) : Prop where
  pc : s.pc = 0x3ff4
  fp : s.getReg .x8 = 16769248
  top : s.getReg .x9 = 1
  idx : s.getReg .x19 = 3
  root : s.getReg .x20 = rowAddr 1 0
  tree : s.getReg .x23 = 2531704
  level : s.getMem 1891664 = 3
  mask : s.getMem (rowAddr 1 1) = 524287

theorem layer_dispatch {s : MachineState} (pc : s.pc = 0x4020) (lvl : s.getMem 1891664 = 3) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x4030 ∧ RegsPreserved [.x11,.x12] s u ∧
      u.mem = s.mem := by
  refine ⟨_,symRun_sound bJoinLayerRun bJoinLayer_at s pc (by trivial),?_,
    SymState.regsPreserved (st:=bJoinLayerRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,bJoinLayerRun.res,E.eval,CmpOp.eval]
  change (if s.getMem 1891664 != 3#64 then 0x41f8#64 else 0x4030#64) = _
  rw [lvl];rfl

theorem top_dispatch {s : MachineState} (h : AfterChildren s) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x4030 ∧ u.getReg .x2 = s.getReg .x2 ∧
      u.getReg .x8 = 16769248 ∧ u.getMem 16769040 = rowAddr 2 0 ∧
      u.getReg .x20 = rowAddr 1 0 ∧ u.getReg .x23 = rowAddr 3 0 ∧
      Stable s u 16769040 16769048 := by
  have ho : bJoinRowRun.res.obligs s := by
    simp only [Result.obligs,bJoinRowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp]
    decide
  let w := bJoinRowRun.res.toState s
  have sw := symRun_sound bJoinRowRun bJoinRow_at s h.pc ho
  have pc : w.pc = 0x4020 := by
    simp only [w,Result.toState,SymState.toState_pc,bJoinRowRun.res,E.eval,CmpOp.eval,h.top]
    rfl
  have eq (q : Word) : w.getMem q = if q = 16769040 then rowAddr 2 0 else s.getMem q := by
    rw [show w = bJoinRowRun.res.toState s from rfl,Result.toState_getMem]
    simp only [bJoinRowRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.fp,h.tree,h.top]
    rfl
  have lvl : w.getMem 1891664 = 3 := (eq _).trans ((if_neg (by decide)).trans h.level)
  obtain ⟨u,wu,up,reg,mem⟩ := layer_dispatch pc lvl
  refine ⟨u,sw.trans wu,up,reg .x2 (by decide),(reg .x8 (by decide)).trans h.fp,?_,
    (reg .x20 (by decide)).trans h.root,?_,?_⟩
  · rw [mem_same mem,eq,if_pos rfl]
  · rw [reg .x23 (by decide)]
    change s.getReg .x23 + ((s.getReg .x19 <<< 7) - (s.getReg .x19 <<< 4)) = _
    rw [h.tree,h.idx];rfl
  · intro q hq
    have ne : q ≠ 16769040 := by
      intro e;subst q;exact (by decide : ¬ ((16769040:Word).toNat < 16769040 ∨ 16769048 ≤ (16769040:Word).toNat)) hq
    exact (mem_same mem q).trans ((eq q).trans (if_neg ne))

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)

variable {s u : MachineState} {t off g : ℕ} {xs : List VT} {x : VT}
theorem Side.stack (h : Side s t off xs) (ht : t < 1024)
    (eq : ∀ q : Word, q.toNat < 12710128 → u.getMem q = s.getMem q) :
    Side u t off xs := by
  have row (j : ℕ) (hj : j < 14) : u.getMem (rowAddr t j) = s.getMem (rowAddr t j) := by
    apply eq;rw [row_nat ht hj];omega
  refine ⟨⟨h.room,?_⟩,h.size,?_,(row _ (by decide)).trans h.count⟩
  · intro i hi
    obtain ⟨id,r,l⟩ := h.read i hi
    refine ⟨id,?_,linked_below (fun q hq => eq q (by omega)) ht l⟩
    have hi' := h.room
    have lo : (alignToDword (ptr32 cleanBase (off+i))).toNat < 12710128 := by
      rw [alignToDword_toNat,ptr32_nat cleanRoom (by omega)]
      unfold cleanBase;omega
    rw [MachineState.getWord32,eq _ lo]
    exact r
  · rw [mid,row 5 (by decide)];exact h.start

theorem Answer.same {p : Option (VT × VT)} (h : Answer s p)
    (reg : u.getReg .x10 = s.getReg .x10) (mem : u.mem = s.mem) : Answer u p := by
  cases p with
  | none => exact reg.trans h
  | some p =>
    obtain ⟨ok,i,j,raw,l,r⟩ := h
    exact ⟨reg.trans ok,i,j,(mem_same mem _).trans raw,
      linked_move (stable_mem mem) (by decide) l,linked_move (stable_mem mem) (by decide) r⟩

theorem cleared (h : AfterChildren s) :
    ∃ v, Steps signImage s 1572885 1572885 v ∧ ClearAt v ∧ v.getReg .x2 = s.getReg .x2 ∧
      ∃ w, Stable s w 16769040 16769048 ∧ Stable w v 7128464 12022128 := by
  obtain ⟨w,sw,pc,sp,fp,sv,root,right,st⟩ := top_dispatch h
  obtain ⟨v,wv,vp,start,init,stable,r⟩ := clear_all pc
  have mv := wider stable
  have mask : v.getMem (rowAddr 1 1) = 524287 := by
    rw [mv _ (.inl (by decide : (rowAddr 1 1).toNat < 7128464)),
      st _ (.inl (by decide : (rowAddr 1 1).toNat < 16769040)),h.mask]
  exact ⟨v,sw.trans wv,⟨vp,(r _ (by decide)).trans fp,(mv _ (.inr (by decide :
    12022128 ≤ (16769040:Word).toNat))).trans sv,start,(r _ (by decide)).trans root,
    (r _ (by decide)).trans right,mask,init⟩,(r _ (by decide)).trans sp,w,st,mv⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)


def rootStack : Word := 16769024
theorem root_room : room rootStack 28 := by unfold room;decide

structure RootFrame (s u : MachineState) : Prop where
  sp : u.getReg .x2 = rootStack
  save : Saved s u rootStack
  frame : Stable s u 1891664 16769248

theorem RootFrame.move {s u v : MachineState} (h : RootFrame s u)
    {a b : ℕ} (mem : Stable u v a b) (lo : 1891664 ≤ a) (hi : b ≤ 16769144)
    (sp : v.getReg .x2 = u.getReg .x2) : RootFrame s v := by
  refine ⟨sp.trans h.sp,h.save.move root_room ?_,?_⟩
  · intro q hq
    change 16769144 ≤ q.toNat at hq
    exact mem _ (.inr (hi.trans hq))
  · intro q hq
    exact (mem q (by omega)).trans (h.frame q hq)

theorem RootFrame.finish {s u v : MachineState} {p : Option (VT × VT)}
    (h : RootFrame s u) (ret : s.getReg .x1 = 0x2cb8) (sp : s.getReg .x2 = spAt 3 0)
    (endv : Closed u v p) :
    ∃ w, Steps signImage v 15 15 w ∧ Returned s w ∧ Stable s w 1891664 16769248 ∧ Answer w p := by
  have f := h.move endv.mem (by decide) (by decide) endv.sp
  obtain ⟨st,r,reg,mem⟩ := pop_steps endv.pc f.sp root_room f.save (.inl ret) sp
  exact ⟨_,st,r,f.frame.trans (stable_mem mem),endv.result.same reg mem⟩

theorem top_exit {o s u : MachineState} {xs : List Leaf} {p : Option (VT × VT)}
    (start : TopBatch.Fallback o s) (ret : Returned s u)
    (mem : Stable s u 1891664 16769248) (h : Answer u p) :
    TopBatch.batchPost o xs u p := by
  refine ⟨ret.pc.trans start.ret,ret.sp.trans start.sp,?_,?_,?_⟩
  · intro i hi hj
    have nat := frame_nat 3 (by omega : i ≤ 28)
    have eq : stackAt 3 0 = 16769248 := rfl
    exact (mem _ (.inr (by rw [nat,eq];omega))).trans (start.saved i hi hj)
  · intro q hq
    have eq : stackAt 3 0 = 16769248 := rfl
    exact (mem q (by omega)).trans (start.outer q hq)
  · cases p with
    | none => exact h
    | some p => exact ⟨h.1,h.trails xs⟩

theorem resolve_children {o s u : MachineState} {a m : ℕ} {xs ys : List VT}
    (start : TopBatch.Fallback o s) (frame : RootFrame s u) (regs : AfterChildren u)
    (left : Side u 2 a xs) (right : Side u 3 m ys) (leaves : List Leaf) :
    ∃ v c, Steps signImage u c c v ∧ c ≤ 1572937+15*(xs.length+ys.length) ∧
      TopBatch.batchPost o leaves v (pairs 19 xs ys).head? := by
  obtain ⟨w,uw,hw,sp,z,mz,mw⟩ := cleared regs
  have stable (q : Word) (hq : q.toNat < 12710128) := mz q (.inl (by omega))
  have l := (left.stack (by decide) stable).move (by decide) mw
  have r := (right.stack (by decide) stable).move (by decide) mw
  obtain ⟨v,c,wv,bnd,hv⟩ := choose_pair hw l r
  have keep : Stable u w 7128464 16769048 := by
    intro q hq
    exact (mw q (by omega)).trans (mz q (by omega))
  have fr := frame.move keep (by decide) (by decide) sp
  obtain ⟨f,vf,ret,mem,ans⟩ := fr.finish start.ret start.sp hv
  exact ⟨f,_,(uw.trans wv).trans vf,by omega,top_exit start ret mem ans⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)


structure RootFields (s : MachineState) : Prop where
  kind : s.getMem (rowAddr 1 4) = 0
  mask : s.getMem (rowAddr 1 1) = 524287
  level : s.getMem 1891664 = 3

theorem root_fields {s u : MachineState} {z : Bool × Half}
    (h : Filled s u z) (q : z.2.q = []) : RootFields (batching u) := by
  obtain ⟨_,_,f⟩ := h.data
  have no : z.1 = false := by cases e : z.1 <;> first | rfl | exact absurd q (f.status.mp e)
  have row := (f.state (.inr (.inl no))).data
  refine ⟨(batch_mem h.control _ (by decide) (by decide)).trans ?_,
    (batch_mem h.control _ (by decide) (by decide)).trans ?_,
    (batch_mem h.control _ (by decide) (by decide)).trans h.control.level⟩
  · exact row.flag
  · exact row.mask

structure WaitingAt (s u : MachineState) : Prop extends RootFrame s u where
  fp : u.getReg .x8 = 16769248
  top : u.getReg .x9 = 1
  idx : u.getReg .x19 = 3
  row : u.getReg .x20 = rowAddr 1 0
  tree : u.getReg .x23 = 2531704
  level : u.getMem 1891664 = 3
  mask : u.getMem (rowAddr 1 1) = 524287

structure Back (u v : MachineState) : Prop extends Returned u v where
  mem : Stable u v 1891664 16769024
  level : v.getMem 1891664 = u.getMem 1891664
  mask : v.getMem (rowAddr 1 1) = u.getMem (rowAddr 1 1)

theorem start_left {o s : MachineState} (start : Fallback o s) (h : RootFields s) :
    ∃ u, Steps signImage s 31 31 u ∧ Call u 2 0x3fe8 ∧ WaitingAt s u ∧
      Stable s u 16769144 16769248 := by
  obtain ⟨v,sv,pc,sp,fp,tree,row,base,_,save,keep,_⟩ := enter_steps (t:=1)
    start.pc start.root (by decide) (p:=rootStack) start.sp root_room (by decide)
  rw [if_pos (show s.getMem (rowAddr 1 4) = 0#64 from h.kind)] at pc
  obtain ⟨u,vu,call,_,idx,um,r⟩ := left_steps pc tree
  have mem : Stable s u 16769144 16769248 :=
    (show Stable s v 16769144 16769248 from keep).trans (stable_mem um)
  have save' := save.move (v:=u) root_room (fun q _ => mem_same um q)
  have frame : RootFrame s u :=
    ⟨(r _ (by decide)).trans sp,save',fun q hq => mem q (by omega)⟩
  exact ⟨u,sv.trans vu,call,⟨frame,(r .x8 (by decide)).trans fp,
    (r .x9 (by decide)).trans tree,idx,(r _ (by decide)).trans row,
    (r _ (by decide)).trans base,(mem _ (by decide)).trans h.level,
    (mem _ (by decide)).trans h.mask⟩,mem⟩

theorem WaitingAt.back {s u v : MachineState} (h : WaitingAt s u) (b : Back u v) : WaitingAt s v :=
  ⟨h.toRootFrame.move b.mem le_rfl (by decide) b.sp,
    (b.saved _ (by decide)).trans h.fp,(b.saved _ (by decide)).trans h.top,
    (b.saved _ (by decide)).trans h.idx,(b.saved _ (by decide)).trans h.row,
    (b.saved _ (by decide)).trans h.tree,b.level.trans h.level,b.mask.trans h.mask⟩

theorem start_right {s v : MachineState} (h : WaitingAt s v) (pc : v.pc = 0x3fe8) :
    ∃ u, Steps signImage v 3 3 u ∧ Call u 3 0x3ff4 ∧ WaitingAt s u ∧ u.mem = v.mem := by
  obtain ⟨u,vu,call,r,mem⟩ := right_steps (t:=1) pc h.idx
  refine ⟨u,vu,call,⟨h.toRootFrame.move (stable_mem (a:=1891664) (b:=16769024) mem)
    le_rfl (by decide) (r .x2 (by decide)),(r _ (by decide)).trans h.fp,
    (r _ (by decide)).trans h.top,(r _ (by decide)).trans h.idx,(r _ (by decide)).trans h.row,
    (r _ (by decide)).trans h.tree,(mem_same mem _).trans h.level,(mem_same mem _).trans h.mask⟩,mem⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)


abbrev Lists := List Node × List VT

/-- The remaining two recursive calls, with a shared intermediate postcondition. -/
structure Children (s : MachineState) (leaves : List Leaf) (h : Half) (dl dr : ℕ) where
  carry : MachineState → Lists → Prop
  left : ∀ u, Call u 2 0x3fe8 → WaitingAt s u → Stable s u 16769144 16769248 →
    Within signImage u (batchM (ctx leaves) (subTree 0) 8 0 h.l) dl
      (fun v L => Back u v ∧ carry v L)
  right : ∀ v L u, carry v L → Call u 3 0x3ff4 → WaitingAt s u → u.mem = v.mem →
    Within signImage u (batchM (ctx leaves) (subTree 1) 8 1 h.r) dr
      (fun w R => Back u w ∧ ∃ a m, Side w 2 a L.2 ∧ Side w 3 m R.2)

/-- Both child results are read in the state returned by the second call. -/
theorem root_batch {o s : MachineState} {leaves : List Leaf} {h : Half} {dl dr : ℕ}
    (start : Fallback o s) (fields : RootFields s) (b : Children s leaves h dl dr) :
    Within signImage s (batchTop leaves h) (31+dl+(3+dr+3538987)) (batchPost o leaves) := by
  obtain ⟨u,su,call,atU,mem⟩ := start_left start fields
  have left := Within.prefix_steps su (b.left u call atU mem) le_rfl le_rfl
  unfold batchTop
  refine left.bind ?_
  rintro v L ⟨back,carry⟩
  obtain ⟨w,vw,callW,atW,mw⟩ := start_right (atU.back back) (back.pc.trans call.link)
  have right := Within.prefix_steps vw (b.right v L w carry callW atW mw) le_rfl le_rfl
  refine right.bind ?_
  rintro y R ⟨ret,a,m,l,r⟩
  have atY := atW.back ret
  have regs : AfterChildren y :=
    ⟨ret.pc.trans callW.link,atY.fp,atY.top,atY.idx,atY.row,atY.tree,atY.level,atY.mask⟩
  obtain ⟨z,c,st,bc,post⟩ := resolve_children start atY.toRootFrame regs l r leaves
  have ls := l.size
  have rs := r.size
  have bound : c ≤ 3538987 := by omega
  exact Within.prefix_steps st (Within.ret _ post) bound bound

theorem top_from_children {sk : SecretKey} {msg : Message} {dl dr : ℕ}
    (children : ∀ {s u xs} {z : Bool × Half}, TopBatch.SearchState sk msg xs s →
      Filled s u z → z.2.q = [] → Fallback s (batching u) →
      Nonempty (Children (batching u) xs z.2 dl dr)) :
    Signer.TopSpec (Signer.Init.TopData sk msg) sk msg (TopBatch.topCost (31+dl+(3+dr+3538987))) := by
  apply TopBatch.top_of_batch
  intro s u xs z h fill miss start
  obtain ⟨c⟩ := children h fill miss start
  exact root_batch start (root_fields fill miss) c

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)

open KeyRoot.Search.Batch (write32_range)
structure Arrays (s : MachineState) (t m : ℕ) (xs ys : List ℕ) : Prop where
  count : s.getMem (rowAddr t 11) = word ys.length
  first : KeyRoot.Search.Batch.Segment s firstBase m xs
  clean : KeyRoot.Search.Batch.Segment s cleanBase m ys

def usable (s : MachineState) (i : ℕ) := decide (keepId s i)

theorem row_store {s : MachineState} {t k : ℕ} (ht : t < 1024) (hk : k < 14)
    (w : Word) : Stable s (s.setMem (rowAddr t k) w) 2531704 2646408 := by
  intro q hq
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,row_nat ht hk]
  omega

theorem Arrays.item {s : MachineState} {t m i : ℕ} {xs ys : List ℕ}
    (h : Arrays s t m xs ys) (ht : t < 1024)
    (hx : m+xs.length < 86000) (hy : m+ys.length < 86000) :
    Arrays (listItem s t m xs.length i) t m (xs++[i])
      (ys++(if usable s i then [i] else [])) := by
  have he : cleanCount s t = ys.length := by
    rw [cleanCount,h.count,word,BitVec.toNat_ofNat];omega
  let v := writeFirst s m xs.length i
  have hv : Stable s v 12022128 12366128 := write32_range firstRoom hx _
  have first : KeyRoot.Search.Batch.Segment v firstBase m (xs++[i]) := h.first.extend firstRoom hx
  have clean := h.clean.stable cleanRoom hy.le hv (by decide)
  by_cases keep : keepId s i
  · rw [listItem,if_pos keep,he,if_pos (show usable s i = true from decide_eq_true keep)]
    let w := v.setMem (rowAddr t 11) (word (ys.length+1))
    have hw : Stable v w 2531704 2646408 := row_store ht (by decide) _
    have hu : Stable w (writeClean v t m ys.length i) 12366128 12710128 :=
      write32_range cleanRoom hy _
    refine ⟨?_,(first.stable firstRoom (by simp;omega) hw (by decide)).stable firstRoom
      (by simp;omega) hu (by decide),(clean.stable cleanRoom hy.le hw (by decide)).extend cleanRoom hy⟩
    exact (hu _ (by rw [row_nat ht (by decide : 11 < 14)];omega)).trans
      (MachineState.getMem_setMem_eq.trans (by simp))
  · rw [listItem,if_neg keep,if_neg (show ¬ usable s i = true from
      fun e => keep (of_decide_eq_true e)),List.append_nil]
    refine ⟨?_,first,clean⟩
    exact (hv _ (by rw [row_nat ht (by decide : 11 < 14)];omega)).trans h.count

theorem item_preserves {s : MachineState} {t m k i : ℕ} (ht : t < 1024) (hk : m+k < 86000)
    (hc : m+cleanCount s t < 86000) (q : Word) (hl : 2646408 ≤ q.toNat)
    (hr : q.toNat < 12022128) :
    (listItem s t m k i).getMem q = s.getMem q := by
  let v := writeFirst s m k i
  have hv : Stable s v 12022128 12366128 := write32_range firstRoom hk _
  have hw := row_store (s:=v) (k:=11) ht (by decide) (word (cleanCount s t+1))
  have hu := write32_range (s:=v.setMem (rowAddr t 11) (word (cleanCount s t+1)))
    cleanRoom hc (BitVec.ofNat 32 i)
  unfold listItem
  split
  · exact (hu _ (Or.inl (by unfold cleanBase;omega))).trans
      ((hw _ (Or.inr hl)).trans (hv _ (Or.inl hr)))
  · exact hv _ (Or.inl hr)

theorem byte_unchanged {s u : MachineState} {i : ℕ} (hi : i < 160000)
    (h : ∀ q : Word, 9225616 ≤ q.toNat → q.toNat < 9385616 → u.getMem q = s.getMem q) :
    u.getByte (flagAddr i) = s.getByte (flagAddr i) := by
  have b (q : Word) (hq : q = alignToDword (flagAddr i)) : u.getMem q = s.getMem q := by
    have v : 9225616 ≤ q.toNat ∧ q.toNat < 9385616 := by
      rw [hq,alignToDword_toNat,flag_nat hi];omega
    exact h q v.1 v.2
  rw [MachineState.getByte,b _ rfl];rfl

theorem Arrays.build {s : MachineState} {t m i n : ℕ} {xs ys : List ℕ}
    (h : Arrays s t m xs ys) (ht : t < 1024) (hi : i+n ≤ 160000)
    (hx : m+xs.length+n ≤ 86000) (hy : m+ys.length+n ≤ 86000) :
    let w := listItems t m n xs.length i s
    Arrays w t m (xs++List.range' i n) (ys++(List.range' i n).filter (usable s)) ∧
    ∀ q : Word, 2646408 ≤ q.toNat → q.toNat < 12022128 → w.getMem q = s.getMem q := by
  induction n generalizing s i xs ys with
  | zero =>
    simp only [listItems,List.range'_zero,List.filter_nil,List.append_nil]
    exact ⟨h,fun _ _ _ => trivial⟩
  | succ n ih =>
    let w := listItem s t m xs.length i
    let zs := ys++(if usable s i then [i] else [])
    have he : cleanCount s t = ys.length := by
      rw [cleanCount,h.count,word,BitVec.toNat_ofNat];omega
    have hp (q : Word) (hl : 2646408 ≤ q.toNat) (hr : q.toNat < 12022128) :
        w.getMem q = s.getMem q := item_preserves ht (by omega) (by omega) q hl hr
    have hz : zs.length ≤ ys.length+1 := by
      unfold zs
      split <;> simp
    have hw : Arrays w t m (xs++[i]) zs := h.item ht (by omega) (by omega)
    obtain ⟨res,hold⟩ := ih (i:=i+1) hw (by omega) (by simp;omega) (by omega)
    have filt : (List.range' (i+1) n).filter (usable w) =
        (List.range' (i+1) n).filter (usable s) := by
      apply List.filter_congr
      intro j hj
      have hb : j < 160000 := by
        have := List.mem_range'.mp hj
        omega
      simp only [usable,keepId,byte_unchanged hb (s:=s) (u:=w)
        (fun q hl hr => hp q (by omega) (by omega))]
    rw [filt] at res
    simp only [List.length_append,List.length_singleton] at res hold
    dsimp only
    rw [listItems,List.range'_succ]
    refine ⟨?_,fun q hl hr => (hold q hl hr).trans (hp q hl hr)⟩
    by_cases keep : usable s i = true
    · simpa only [zs,if_pos keep,List.append_assoc,List.singleton_append,
        List.filter_cons] using res
    · simpa only [zs,if_neg keep,List.append_nil,List.append_assoc,List.singleton_append,
        List.filter_cons] using res


end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)


def tipState (s : MachineState) (t lo n : ℕ) :=
  (listItems t (lo/2) n 0 lo s).setMem (rowAddr t 10) (word n)
def Ids (lo n : ℕ) := List.range' lo n

theorem tip_segments {s : MachineState} {t lo n : ℕ} (ht : t < 1024) (hi : lo+n ≤ 160000) (hs : n ≤ 7859)
    (hc : s.getMem (rowAddr t 11) = 0) :
    let u := tipState s t lo n
    let live := (Ids lo n).filter (usable s)
    u.getMem (rowAddr t 10) = word n ∧ Arrays u t (lo/2) (Ids lo n) live ∧
      ∀ q : Word, 2646408 ≤ q.toNat → q.toNat < 12022128 → u.getMem q = s.getMem q := by
  have hx : Arrays s t (lo/2) [] [] := ⟨hc,by simp [KeyRoot.Search.Batch.Segment],by simp [KeyRoot.Search.Batch.Segment]⟩
  obtain ⟨out,rest⟩ := hx.build ht hi (by simp;omega) (by simp;omega)
  simp only [List.nil_append,List.length_nil] at out rest
  let v := listItems t (lo/2) n 0 lo s
  have hw : Stable v (tipState s t lo n) 2531704 2646408 :=
    row_store ht (by decide) _
  have len : (Ids lo n).length = n := by simp [Ids]
  have ln := List.length_filter_le (usable s) (Ids lo n)
  refine ⟨MachineState.getMem_setMem_eq,⟨?_,out.first.stable firstRoom (by simp;omega)
    hw (by decide),out.clean.stable cleanRoom ?_ hw (by decide)⟩,?_⟩
  · rw [tipState,MachineState.getMem_setMem_ne _]
    · exact out.count
    · rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide : 11 < 14),
        row_nat ht (by decide : 10 < 14)];omega
  · unfold Ids at *
    omega
  · intro q hl hr
    exact (hw q (Or.inr hl)).trans (rest q hl hr)


structure Listed (s u : MachineState) (t lo n : ℕ) : Prop where
  pc : u.pc = 0x477c
  result : u.getReg .x10 = 0
  stack : u.getReg .x2 = s.getReg .x2
  mem : u.mem = (tipState s t lo n).mem

theorem write_lists {s : MachineState} {t lo n : ℕ}
    (pc : s.pc = 0x4160) (ht : t < 1024) (row : s.getReg .x20 = rowAddr t 0)
    (start : s.getReg .x21 = word (lo/2)) (count : s.getReg .x14 = word n)
    (pos : 0 < n) (size : n ≤ 7859) (range : lo+n ≤ 160000)
    (base : s.getMem (rowAddr t 5) = word lo)
    (fc : s.getMem (rowAddr t 10) = 0) (cc : s.getMem (rowAddr t 11) = 0) :
    ∃ u c, Steps signImage s c c u ∧ c ≤ 21+18*n ∧ Listed s u t lo n := by
  obtain ⟨w,sw,wp,hw,rg,mw⟩ := tip_list_start (k:=lo) (f:=0)
    pc ht row start count pos (by omega) fc base
  have wc : cleanCount w t = 0 := by rw [cleanCount,mem_same mw,cc];rfl
  have p : w.pc = (if n = 0 then 0x41ec else 0x41b8) := by rw [if_neg pos.ne',wp]
  obtain ⟨v,c,wv,bnd,vp,hv,vr,vm⟩ := tip_list_loop p hw ht range (by omega) (by omega)
  obtain ⟨u,vu,up,ok,ur,um⟩ := tip_list_finish vp ht hv.row hv.pos
  refine ⟨u,_,(sw.trans wv).trans vu,by omega,up,ok,
    (ur _ (by decide)).trans ((vr _ (by decide)).trans (rg _ (by decide))),?_⟩
  have eq := vm.trans (listItems_mem mw)
  simp only [um,tipState,MachineState.setMem,eq,Nat.zero_add]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)


open KeyRoot.Search.Batch (write32_range word_away)

structure ArrayFrame (s u : MachineState) (t m : ℕ) : Prop where
  outside : ∀ q : Word, q.toNat < 12022128 ∨ 12710128 ≤ q.toNat →
    q ≠ rowAddr t 10 → q ≠ rowAddr t 11 → u.getMem q = s.getMem q
  first : ∀ j, j < m → u.getWord32 (ptr32 firstBase j) = s.getWord32 (ptr32 firstBase j)
  clean : ∀ j, j < m → u.getWord32 (ptr32 cleanBase j) = s.getWord32 (ptr32 cleanBase j)

variable {s u v : MachineState} {t m n k i : ℕ}

theorem ArrayFrame.refl (s : MachineState) (t m : ℕ) : ArrayFrame s s t m :=
  ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem ArrayFrame.trans (a : ArrayFrame s u t m) (b : ArrayFrame u v t m) : ArrayFrame s v t m :=
  ⟨fun p hp x y => (b.outside p hp x y).trans (a.outside p hp x y),
   fun j hj => (b.first j hj).trans (a.first j hj),
   fun j hj => (b.clean j hj).trans (a.clean j hj)⟩

theorem ArrayFrame.ofMem (mem : u.mem = s.mem) : ArrayFrame s u t m := by
  refine ⟨fun q _ _ _ => mem_same mem q,?_,?_⟩
  all_goals intro j hj;rw [MachineState.getWord32,mem_same mem];rfl

theorem ArrayFrame.row (s : MachineState) (val : Word) (ht : t < 1024)
    (hm : m ≤ 86000) (hk : k = 10 ∨ k = 11) :
    ArrayFrame s (s.setMem (rowAddr t k) val) t m := by
  have st := row_store (s:=s) (k:=k) ht (by omega) val
  refine ⟨?_,fun j hj => st.read32 firstRoom (by omega) (by decide),
    fun j hj => st.read32 cleanRoom (by omega) (by decide)⟩
  intro q _ x y
  exact MachineState.getMem_setMem_ne (by rcases hk with rfl|rfl;exact x;exact y)

theorem ArrayFrame.addFirst (s : MachineState) (i t : ℕ) (hk : m+k < 86000) :
    ArrayFrame s (writeFirst s m k i) t m := by
  have st := write32_range (s:=s) firstRoom hk (BitVec.ofNat 32 i)
  refine ⟨fun q hq _ _ => st q (by unfold firstBase;omega),?_,
    fun j hj => st.read32 cleanRoom (by omega) (by decide)⟩
  intro j hj
  exact word_away firstRoom hk (by omega) (by omega) _

theorem ArrayFrame.addClean (s : MachineState) (i : ℕ) (ht : t < 1024) (hk : m+k < 86000) :
    ArrayFrame s (writeClean s t m k i) t m := by
  let w := s.setMem (rowAddr t 11) (word (k+1))
  apply (ArrayFrame.row s _ ht (by omega : m ≤ 86000) (.inr rfl)).trans
  have st := write32_range (s:=w) cleanRoom hk (BitVec.ofNat 32 i)
  refine ⟨fun q hq _ _ => st q (by unfold cleanBase;omega),
    fun j hj => st.read32 firstRoom (by omega) (by decide),?_⟩
  intro j hj
  exact word_away cleanRoom hk (by omega) (by omega) _

theorem ArrayFrame.items (ht : t < 1024) (hk : m+k+n ≤ 86000)
    (hc : m+cleanCount s t+n ≤ 86000) :
    ArrayFrame s (listItems t m n k i s) t m := by
  induction n generalizing k i s with
  | zero => exact .refl _ _ _
  | succ n ih =>
    have frame : ArrayFrame s (listItem s t m k i) t m := by
      have a := ArrayFrame.addFirst s i t (by omega : m+k < 86000)
      rw [listItem]
      split
      · exact a.trans (ArrayFrame.addClean _ i ht (by omega))
      · exact a
    rw [listItems]
    apply frame.trans
    apply ih (by omega)
    rw [listItem_count ht (by omega) (by omega)]
    split <;> omega

theorem Listed.frame {lo : ℕ} (h : Listed s u t lo n)
    (ht : t < 1024) (hl : lo+n ≤ 160000) (hn : n ≤ 7859) (cc : s.getMem (rowAddr t 11) = 0) :
    ArrayFrame s u t (lo/2) := by
  have hz : cleanCount s t = 0 := by rw [cleanCount,cc];rfl
  have a := ArrayFrame.items (s:=s) (n:=n) (i:=lo) (k:=0) (m:=lo/2) ht (by omega) (by omega)
  exact (a.trans (ArrayFrame.row _ (word n) ht (by omega) (.inl rfl))).trans (.ofMem h.mem)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}

open Memory (ownerAt)
open Unwind (globalSlot)
open SignerFill.Model (Flags)

/-- A batch join reads a child by global record id. Its canonical owner is
the one-based index of the first occurrence in that child's complete ledger. -/
structure Child (s : MachineState) (vs : List Node) (i : ℕ) (v : Node) : Prop where
  bound : i < 160000
  value : SignerInsert.Value s i v
  mem : v ∈ vs
  owner : half s (ownerAt i) = vs.idxOf v + 1

theorem Child.ofBook (store : SignerFill.Model.Stored s base vs) (book : Book s ix base vs)
    (hi : i < vs.length) : Child s vs (base+i) vs[i] := by
  obtain ⟨_,_,rep⟩ := book.tree
  have limit := rep.layout.2.2.2.2
  exact ⟨by omega,store i hi,List.getElem_mem hi,book.owner _ hi⟩

abbrev Key := Node × Node
abbrev Entries := List (Key × Node)

variable {L R : List Node} {p q : Key} {es : Entries} {pt : AVL.Tree}

def Admits (L R : List Node) (p : Key) := p.1 ∈ L ∧ p.2 ∈ R

def pairCode (L R : List Node) (p : Key) := pairId (L.idxOf p.1+1) (R.idxOf p.2+1)

theorem Child.tagEq (cx : Child s L x p.1) (cy : Child s R y p.2) :
    Unwind.pairInput s x y = pairCode L R p := by
  rw [Unwind.pairInput,cx.owner,cy.owner];rfl

theorem index_same {u v : Node} (a : u ∈ vs) (b : v ∈ vs) (eq : vs.idxOf u = vs.idxOf v) :
    u = v := by
  have hu := List.idxOf_lt_length_of_mem a
  have hv := List.idxOf_lt_length_of_mem b
  have val : vs[vs.idxOf u] = u := List.getElem_idxOf hu
  simp only [eq] at val
  exact val.symm.trans (List.getElem_idxOf hv)

theorem tag_inj (bound : R.length ≤ 15718) (hp : Admits L R p) (hq : Admits L R q)
    (same : pairCode L R p = pairCode L R q) : p = q := by
  have right := List.idxOf_lt_length_of_mem hp.2
  have right' := List.idxOf_lt_length_of_mem hq.2
  unfold pairCode at same
  rw [pair_injective (by omega) (by omega)] at same
  exact Prod.ext (index_same hp.1 hq.1 (Nat.succ.inj same.1))
    (index_same hp.2 hq.2 (Nat.succ.inj same.2))

/-- The pair AVL points at the first record, even if the initial lazy
ledger contains the same key more than once. -/
def PairIndex (t : AVL.Tree) (L R : List Node) (es : Entries) :=
  ∀ p, Admits L R p → AVL.lookup t (pairCode L R p) =
    if p ∈ es.map Prod.fst then some ⟨pairCode L R p,(es.map Prod.fst).idxOf p+1⟩ else none

theorem PairIndex.empty : PairIndex .nil L R [] := by
  intro p _
  rw [if_neg (by simp)]
  rfl

theorem tag_position (es : Entries) (p : Key) (v : Node) :
    ((es ++ [(p,v)]).map Prod.fst).idxOf p = (es.map Prod.fst).idxOf p := by
  simp only [List.map_append,List.map_cons,List.map_nil,List.idxOf_append]
  split
  · rfl
  · next ne => simp [List.idxOf_eq_length ne]

theorem PairIndex.pick (h : PairIndex t L R es) (ok : Admits L R p) :
    chosen t ⟨pairCode L R p,es.length+1⟩ =
      ⟨pairCode L R p,(es.map Prod.fst).idxOf p+1⟩ := by
  rw [chosen];dsimp only;rw [h p ok]
  split
  · rfl
  · next ne => rw [List.idxOf_eq_length ne,List.length_map];rfl

theorem PairIndex.push (h : PairIndex t L R es) (valid : Valid es.length t)
    (bound : R.length ≤ 15718) (ok : Admits L R p) (v : Node) :
    PairIndex (insert t ⟨pairCode L R p,es.length+1⟩).tree L R (es++[(p,v)]) := by
  have post := insert_post (e:=⟨pairCode L R p,es.length+1⟩) valid rfl
  intro q hq
  by_cases e : q = p
  · subst q
    rw [show AVL.lookup (insert t ⟨pairCode L R p,es.length+1⟩).tree (pairCode L R p) =
        some (chosen t ⟨pairCode L R p,es.length+1⟩) from post.target,h.pick ok,
        if_pos (by simp),tag_position]
  · have ne : pairCode L R q ≠ pairCode L R p := fun he => e (tag_inj bound hq ok he)
    rw [post.other _ ne,h q hq,List.map_append,List.idxOf_append]
    by_cases b : q ∈ es.map Prod.fst <;> simp [b,e]

theorem absent_key (h : es.lookup p = none) : p ∉ es.map Prod.fst := by
  rintro mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have bad := List.lookup_eq_none_iff.mp h a ha
  simp at bad

theorem present_key (h : es.lookup p = some node) :
    p ∈ es.map Prod.fst ∧ ∃ hi : (es.map Prod.fst).idxOf p < (es.map Prod.snd).length,
      (es.map Prod.snd)[(es.map Prod.fst).idxOf p] = node := by
  obtain ⟨l,r,rfl,hl⟩ := List.lookup_eq_some_iff.mp h
  have absent : p ∉ l.map Prod.fst := absent_key (List.lookup_eq_none_iff.mpr hl)
  have idx : ((l ++ (p,node)::r).map Prod.fst).idxOf p = l.length := by
    simp [List.idxOf_append,absent]
  exact ⟨by simp,by simp only [idx]; simp,by simp only [idx]; simp⟩

def resultEntries (es : Entries) (p : Key) (v : Node) :=
  if (es.lookup p).isSome then es else es ++ [(p,v)]

def pairOracle (c : S2769.Ctx) (k i : ℕ) (es : Entries) (p : Key) : OracleComp HashSpec Node :=
  match es.lookup p with
  | some v => pure v
  | none => merkleNodeOf <$> S2795.Scheme.hQuery (c.ask k i 0 p.1 p.2)

theorem addM_head (c : S2769.Ctx) (k i : ℕ) (es : Entries) (p : Key) (ps : List Key) :
    S2769.addM c k i (p::ps) es = (do
      let v ← pairOracle c k i es p
      S2769.addM c k i ps (resultEntries es p v)) := by
  rw [S2769.addM]
  cases h : es.lookup p <;> simp [pairOracle,resultEntries,h]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

/-- A full word outside the pair AVL's root, key and link arrays. -/
def OffPairs (q : Word) := q.toNat+8 ≤ 9705616 ∨ 9929624 ≤ q.toNat

theorem awayFromPairs {q : Word} (layout : Layout .pairs (n+1)) (room : SignerInsert.Space sp)
    (off : OffPairs q) (safe : q.toNat < 12859520 ∨ sp+192 ≤ q.toNat) :
    OutsideWord .pairs (n+1) sp q := by
  have low := room.below.extra
  have bound := layout.1
  unfold OffPairs at off
  refine ⟨by omega,by simp only [Table.rootAt];omega,by simp only [Table.links];omega,?_⟩
  intro _
  have a := layout.key (i:=n+1) ⟨by omega,le_rfl⟩
  rw [ne_eq,BitVec.toNat_eq,a.1.nat,Table.keyAt];omega

def HitKeeps (s f : MachineState) (sp g : ℕ) :=
  ∀ q : Word, q ≠ addr (childrenAt g) → OffPairs q →
    q.toNat < 12859520 ∨ sp+192 ≤ q.toNat → f.getMem q = s.getMem q

theorem hit_keep (out : SignerInsert.Reused s f sp ix base n x y t pt e)
    (pairs : Rep s .pairs n pt) (hit : AVL.lookup pt (pairInput s x y) = some e) :
    HitKeeps s f sp (globalSlot base e.id) := by
  obtain ⟨w,v,c,u,r,m⟩ := out.trace
  have room := r.pending.frame.space
  have low := room.below.extra
  have pw : Rep w .pairs n pt := pairs.stable (fun q _ hq => r.opened q (.inl (by omega)))
  have hw : AVL.lookup pt (pairInput w x y) = some e := by rw [r.key,hit]
  obtain ⟨owner,_,_,_⟩ := r.batch.verified.matchesRun.hit pw.stored hw
  have b := r.batch.branch
  rw [if_neg (by rw [hw];simp),owner] at b
  obtain ⟨_,_,_,_,_,z,ch,store⟩ := b
  have layout := r.batch.array.layout
  intro q sep off safe
  change f.mem q = _
  rw [m,store]
  exact (MachineState.getMem_setMem_ne sep).trans
    ((ch.frame layout (awayFromPairs layout room off safe)).trans (r.opened q (by omega)))

def PairSparse (ix g : ℕ) (s f : MachineState) :=
  ∀ q : Word, SignerInsert.Away ix g q → OffPairs q → f.getMem q = s.getMem q

theorem miss_sparse (out : SignerInsert.BatchFresh s sp ix base n x y t pt f node) :
    PairSparse ix (base+n) s f := by
  obtain ⟨w,v,c,z,r,ch,u,m,done⟩ := out.trace
  have room := r.pending.frame.space
  have low := room.below.extra
  have layout := r.batch.array.layout
  intro q hq off
  rw [done.sparse room q hq]
  change u.mem q = _
  rw [m]
  exact (ch.frame layout (awayFromPairs layout room off (.inl hq.low))).trans
    (r.opened q (.inl (by have := hq.low;omega)))

theorem HitKeeps.mark (h : HitKeeps s f sp g) (hg : g < 160000) (hi : i < 160000) :
    MarkedAt s f i := by
  obtain ⟨_,_,child,_,up,offset⟩ := valueValid hg
  have own := (owner_valid hi).1.floor
  have dup := (dupValid hi).floor
  have marks (q : Word) (lo : 9225616 ≤ q.toNat) (high : q.toNat+8 ≤ 9705616) :
      f.getMem q = s.getMem q :=
    h q (by rw [ne_eq,BitVec.toNat_eq,child.nat];omega) (.inl high) (.inl (by omega))
  constructor
  · rw [half,MachineState.getHalfword,
      marks _ (by rw [own];unfold ownerAt;omega) (by rw [own];unfold ownerAt;omega)]
    rfl
  · rw [MachineState.getByte,
      marks _ (by rw [dup];unfold dupAt;omega) (by rw [dup];unfold dupAt;omega)]
    rfl

theorem HitKeeps.value (h : HitKeeps s f sp g) (hg : g < 160000) (hi : i < 160000)
    (v : SignerInsert.Value s i node) : SignerInsert.Value f i node := by
  obtain ⟨a,b,_,lo,up,_⟩ := valueValid hi
  have child := (valueValid hg).2.2.1.nat
  have keep (p : ℕ) (ha : Aligned p 8) (ge : valueAt i ≤ p) (lt : p ≤ valueAt i+8) :
      f.getMem (addr p) = s.getMem (addr p) :=
    h _ (by rw [ne_eq,BitVec.toNat_eq,ha.nat,child];unfold childrenAt valueAt at *;omega)
      (.inl (by rw [ha.nat];omega)) (.inl (by rw [ha.nat];omega))
  rw [SignerInsert.Value,SignerInsert.nodeAt,keep _ a le_rfl (by omega),keep _ b (by omega) le_rfl]
  exact v

theorem HitKeeps.dirtyEq (h : HitKeeps s f sp g) (hg : g < 160000) : dirty f = dirty s := by
  apply SignerFill.Model.dirtyEq
  apply h
  · rw [ne_eq,BitVec.toNat_eq,(valueValid hg).2.2.1.nat]
    change 1891688 ≠ childrenAt g;unfold childrenAt;omega
  · exact .inl (by decide)
  · exact .inl (by decide)

theorem HitKeeps.above (h : HitKeeps s f sp g) (hg : g < 160000)
    (room : SignerInsert.Space sp) (q : Word) (hi : sp+192 ≤ q.toNat) :
    f.getMem q = s.getMem q := by
  have low := room.below.extra
  obtain ⟨_,_,child,_,up,offset⟩ := valueValid hg
  exact h _ (by rw [ne_eq,BitVec.toNat_eq,child.nat];omega) (.inr (by omega)) (.inr hi)

theorem PairSparse.value (h : PairSparse ix g s f) (hi : ix < 1024) (id : i < 160000)
    (ne : i ≠ g) (hv : SignerInsert.Value s i node) : SignerInsert.Value f i node := by
  obtain ⟨a,b,_,lo,up,_⟩ := valueValid id
  have j := tree_valid hi (f:=7) (by decide)
  have keep (p : ℕ) (ha : Aligned p 8) (ge : valueAt i ≤ p) (lt : p ≤ valueAt i+8) :
      f.getMem (addr p) = s.getMem (addr p) := by
    refine h _ ?_ (.inl (by rw [ha.nat];omega))
    constructor
    all_goals try rw [ha.nat]
    · omega
    · rw [ne_eq,BitVec.toNat_eq,ha.nat,j.1.nat];omega
    · unfold dirtyFlag;omega
    · omega
    · unfold valueAt at *;omega
    · omega
    · omega
  rw [SignerInsert.Value,SignerInsert.nodeAt,keep _ a le_rfl (by omega),keep _ b (by omega) le_rfl]
  exact hv

theorem hit_other {ix' base' k : ℕ} {tree : AVL.Tree}
    (out : SignerInsert.Reused s f sp ix base n x y t pt e)
    (pairs : Rep s .pairs n pt) (hit : AVL.lookup pt (pairInput s x y) = some e)
    (rep : Rep s (.seen ix' base') k tree) : Rep f (.seen ix' base') k tree := by
  obtain ⟨w,v,c,u,r,m⟩ := out.trace
  have room := r.pending.frame.space
  have low := room.below.extra
  have pw : Rep w .pairs n pt := pairs.stable (fun q _ hq => r.opened q (.inl (by omega)))
  have hw : AVL.lookup pt (pairInput w x y) = some e := by rw [r.key,hit]
  obtain ⟨owner,_,_,_⟩ := r.batch.verified.matchesRun.hit pw.stored hw
  have b := r.batch.branch
  rw [if_neg (by rw [hw];simp),owner] at b
  obtain ⟨_,_,_,_,upper,z,ch,store⟩ := b
  have layout := r.batch.array.layout
  have lim := out.seen.layout.2.2.2.2
  have slot : globalSlot base e.id < 160000 := by omega
  obtain ⟨_,_,child,_,up,offset⟩ := valueValid slot
  have rw' : Rep w (.seen ix' base') k tree :=
    rep.stable (fun q _ hq => r.opened q (.inl (by omega)))
  have zrep : Rep z (.seen ix' base') k tree := ch.other room.below layout trivial rw'
  apply Unwind.Rep.sparse zrep
  intro q hq
  change f.mem _ = _
  rw [m,store]
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,child.nat]
  rcases hq with ⟨_,_,ok⟩ | ⟨_,_⟩
  · exact ok _ slot
  · omega

theorem HitKeeps.sparse (h : HitKeeps s f sp g) (hg : g < 160000) :
    PairSparse ix g s f := by
  intro q hq off
  refine h q ?_ off (.inl hq.low)
  have ok := hq.value
  rw [ne_eq,BitVec.toNat_eq,(valueValid hg).2.2.1.nat,(valueValid hg).2.2.2.2.2];omega

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

theorem PairSparse.row {j z : ℕ} (h : PairSparse ix g s f) (hi : ix < 1024) (hj : j < 1024)
    (hz : z < 14) (ne : j ≠ ix ∨ z ≠ 7) :
    f.getMem (addr (treeAt j z)) = s.getMem (addr (treeAt j z)) := by
  have a := tree_valid hi (f:=7) (by decide)
  have c := tree_valid hj hz
  refine h _ ?_ (.inl (by rw [c.1.nat];omega))
  constructor
  all_goals try rw [c.1.nat]
  · omega
  · rw [ne_eq,BitVec.toNat_eq,c.1.nat,a.1.nat];unfold treeAt;omega
  · unfold dirtyFlag;omega
  · omega
  · unfold valueAt;omega
  · omega
  · omega

theorem PairSparse.lists (h : PairSparse ix g s f) (hi : ix < 1024) (hg : g < 160000)
    (q : Word) (lo : 11529624 ≤ q.toNat) (up : q.toNat < 12859520) :
    f.getMem q = s.getMem q := by
  have a := tree_valid hi (f:=7) (by decide)
  · refine h _ ?_ (.inr (by omega))
    constructor
    · exact up
    · rw [ne_eq,BitVec.toNat_eq,a.1.nat];omega
    · unfold dirtyFlag;omega
    · omega
    · unfold valueAt;omega
    · omega
    · omega

theorem PairSparse.children (h : PairSparse ix g s f) (hi : ix < 1024) (id : i < 160000)
    (ne : i ≠ g) : f.getMem (addr (childrenAt i)) = s.getMem (addr (childrenAt i)) := by
  obtain ⟨_,_,a,lo,up,offset⟩ := valueValid id
  have j := tree_valid hi (f:=7) (by decide)
  refine h _ ?_ (.inl (by rw [a.nat];omega))
  constructor
  all_goals try rw [a.nat]
  · omega
  · rw [ne_eq,BitVec.toNat_eq,a.nat,j.1.nat];omega
  · unfold dirtyFlag;omega
  · omega
  · unfold valueAt at *;omega
  · omega
  · omega

theorem PairSparse.globals (h : PairSparse ix g s f) (hi : ix < 1024)
    (q : Word) (low : q.toNat < 1891688) : f.getMem q = s.getMem q := by
  have a := tree_valid hi (f:=7) (by decide)
  exact h q ⟨by omega,by rw [ne_eq,BitVec.toNat_eq,a.1.nat];omega,low.ne,
    .inl (by omega),.inl (by unfold valueAt;omega),.inl (by omega),.inl (by omega)⟩ (.inl (by omega))

structure PairFrame (s f : MachineState) (sp ix base n g : ℕ) : Prop extends TipFrame s f sp where
  hi : ix < 1024
  sparse : PairSparse ix g s f
  other : ∀ {j b k : ℕ} {t : AVL.Tree}, Apart (.seen j b) k (.seen ix base) n →
    Rep s (.seen j b) k t → Rep f (.seen j b) k t
  marks : ∀ {i}, i < 160000 → i < base ∨ base+n ≤ i → MarkedAt s f i

theorem hit_frame (out : SignerInsert.Reused s f sp ix base n x y t pt e)
    (room : SignerInsert.Space sp) (pairs : Rep s .pairs n pt)
    (hit : AVL.lookup pt (pairInput s x y) = some e) :
    PairFrame s f sp ix base n (globalSlot base e.id) := by
  have keep := hit_keep out pairs hit
  have hi := out.seen.layout.2.2.1
  have limit := out.seen.layout.2.2.2.2
  have slot : globalSlot base e.id < 160000 := lt_of_lt_of_le out.bounds.2 limit
  have small := keep.sparse (ix:=ix) slot
  exact ⟨⟨out.returned.regs,keep.above slot room,small.lists hi slot⟩,hi,small,
    fun _ rep => hit_other out pairs hit rep,fun hi _ => keep.mark slot hi⟩

theorem miss_frame (out : SignerInsert.BatchFresh s sp ix base n x y t pt f node)
    (valid : Valid n t) : PairFrame s f sp ix base (n+1) (base+n) := by
  have hi := out.fresh.seen.layout.2.2.1
  have limit := out.fresh.seen.layout.2.2.2.2
  have small := miss_sparse out
  exact ⟨⟨out.returned.regs,out.above,small.lists hi (by omega)⟩,hi,small,
    fun apart rep => out.other apart trivial rep,fun hi off => SignerFill.Model.untouchedMarks
      out.fresh valid hi off⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)

theorem PairFrame.coords {k tr : ℕ} (frame : PairFrame s f sp ix base n g)
    (hj : j < 1024) (old : SignerInsert.Coordinates s j l tr k i) :
    SignerInsert.Coordinates f j l tr k i := by
  have low := frame.sparse.globals frame.hi
  have := old.layer
  exact ⟨old.layer,old.tree,old.positive,old.size,old.width,
    ⟨(low _ (by decide)).trans old.globals.1,
     (low _ (by rw [addr,BitVec.toNat_ofNat];omega)).trans old.globals.2⟩,
    (frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.height,
    (frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.index⟩

theorem PairFrame.static {tr : Tr} (frame : PairFrame s f sp ix base n g) (hj : a.t < 1024)
    (old : Static s pos l tr a) : Static f pos l tr a := by
  exact ⟨(frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.cap,
    (frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.mask,
    frame.coords hj old.coord,
    (frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.flag,
    (frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.base,
    (frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.bid,
    (frame.sparse.row frame.hi hj (by decide) (.inr (by decide))).trans old.slots⟩

/-- Two exact AVL interpretations of the same ledger together with its
value payloads, previous occurrence owners and duplicate badges. -/
structure PairLedger (s : MachineState) (ix base : ℕ) (L R : List Node) (es : Entries) : Prop where
  count : s.getMem (SignerFill.field ix 7) = addr es.length
  stored : SignerFill.Model.Stored s base (es.map Prod.snd)
  book : Book s ix base (es.map Prod.snd)
  pairs : ∃ pt, PairIndex pt L R es ∧ Rep s .pairs es.length pt

theorem PairLedger.lazy {u₁ u₂ : St} {xs' ys' : List VT} {q' : List (VT × VT)}
    (data : Data s pos l (.join b cap lt rt) a (.join es u₁ u₂ xs' ys' q'))
    (ne : a.t ≠ 1) (idx : PairIndex pt L R es) (pairs : Rep s .pairs es.length pt) :
    PairLedger s a.t (Search.Init.base (.join b cap lt rt) a) L R es := by
  have count := (data.history ne).count
  simp only [seen,List.length_map] at count
  exact ⟨count,data.stored ne,data.book ne,pt,idx,pairs⟩

theorem PairLedger.full (old : PairLedger s ix base L R es) :
    ∃ t, First t (es.map Prod.snd) ∧ Rep s (.seen ix base) es.length t := by
  obtain ⟨t,first,rep⟩ := old.book.tree
  rw [List.length_map] at rep
  exact ⟨t,first,rep⟩

theorem PairLedger.reuse (old : PairLedger s ix base L R es) (idx : First t (es.map Prod.snd))
    (known : PairIndex pt L R es) (keep : HitKeeps s f sp (globalSlot base e.id))
    (out : SignerInsert.Reused s f sp ix base es.length x y t pt e) :
    PairLedger f ix base L R es := by
  have limit := out.seen.layout.2.2.2.2
  have hg := lt_of_lt_of_le out.bounds.2 limit
  have range (i : ℕ) (hi : i < (es.map Prod.snd).length) : base+i < 160000 := by
    rw [List.length_map] at hi;omega
  refine ⟨out.count,fun i hi => keep.value hg (range i hi) (old.stored i hi),
    ⟨⟨fun i hi => (keep.mark hg (range i hi)).owner.trans (old.book.owner i hi),
      fun i hi => (keep.mark hg (range i hi)).dup.trans (old.book.dup i hi)⟩,t,idx,?_⟩,
    pt,known,out.pairs⟩
  rw [List.length_map]
  exact out.seen

theorem PairLedger.fresh (old : PairLedger s ix base L R es) (idx : First t (es.map Prod.snd))
    (valid : Valid es.length t) (known : PairIndex pt L R es) (valid' : Valid es.length pt)
    (bound : R.length ≤ 15718) (ok : Admits L R p) (tagEq : pairInput s x y = pairCode L R p)
    (out : SignerInsert.BatchFresh s sp ix base es.length x y t pt f node) :
    PairLedger f ix base L R (es++[(p,node)]) := by
  have raw := out.fresh
  have hi := raw.seen.layout.2.2.1
  have lim := raw.seen.layout.2.2.2.2
  have mem := out.pairs
  rw [tagEq] at mem
  have first : Book f ix base (es.map Prod.snd ++ [node]) := by
    apply SignerFill.Model.bookFresh (t:=t) (x:=x) (y:=y) _ _ old.book.toFlags idx
    · rw [List.length_map];exact raw
    · rw [List.length_map];exact valid
  refine ⟨?_,?_,?_,_,known.push valid' bound ok node,?_⟩
  · rw [List.length_append,List.length_cons,List.length_nil];exact raw.count
  · simp only [List.map_append,List.map_cons,List.map_nil]
    intro j hj
    by_cases oldId : j < (es.map Prod.snd).length
    · rw [List.getElem_append_left oldId]
      have jlt := oldId
      rw [List.length_map] at jlt
      exact (miss_sparse out).value hi (by omega) (by omega) (old.stored j oldId)
    · have eq : j = es.length := by simp only [List.length_append,List.length_cons,List.length_nil,
          List.length_map] at hj oldId;omega
      subst j
      simp only [List.getElem_append_right (by rw [List.length_map] : (es.map Prod.snd).length ≤ es.length),List.length_map,Nat.sub_self,List.getElem_cons_zero]
      exact raw.value
  · simpa only [List.map_append,List.map_cons,List.map_nil] using first
  · simpa only [List.length_append,List.length_cons,List.length_nil] using mem

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)

def pairSlot (base : ℕ) (es : Entries) (p : Key) := base+(es.map Prod.fst).idxOf p

def pairDirty (s : MachineState) (es : Entries) (p : Key) (v : Node) :=
  if (es.lookup p).isSome then dirty s
  else if v ∈ es.map Prod.snd then 1 else dirty s

/-- A completed batch call. Both branches install the two supplied
child witnesses at the index of the first occurrence of the pair. -/
structure PairOutput (s : MachineState) (sp ix base x y : ℕ) (L R : List Node) (es : Entries)
    (p : Key) (f : MachineState) (node : Node) : Prop where
  ret : SignerInsert.Returned s f (pairSlot base es p)
  bounds : base ≤ pairSlot base es p ∧ pairSlot base es p < base+(resultEntries es p node).length
  data : PairLedger f ix base L R (resultEntries es p node)
  value : SignerInsert.Value f (pairSlot base es p) node
  child : f.getMem (addr (childrenAt (pairSlot base es p))) = Unwind.children x y
  flag : dirty f = pairDirty s es p node
  found : (resultEntries es p node).lookup p = some node
  frame : PairFrame s f sp ix base (resultEntries es p node).length (pairSlot base es p)

theorem PairOutput.hit (old : PairLedger s ix base L R es) (idx : First t (es.map Prod.snd))
    (room : SignerInsert.Space sp) (known : PairIndex pt L R es) (pairs : Rep s .pairs es.length pt)
    (h : es.lookup p = some node) (hit : AVL.lookup pt (pairInput s x y) = some e)
    (pos : e.id = (es.map Prod.fst).idxOf p+1)
    (out : SignerInsert.Reused s f sp ix base es.length x y t pt e) :
    PairOutput s sp ix base x y L R es p f node := by
  have keep := hit_keep out pairs hit
  have frame := hit_frame out room pairs hit
  have low := out.seen.layout.2.2.2.1
  have hi := out.seen.layout.2.2.2.2
  have slot := lt_of_lt_of_le out.bounds.2 hi
  have whereAt : pairSlot base es p = globalSlot base e.id := by
    rw [pairSlot,globalSlot,pos];omega
  obtain ⟨_,hi',equal⟩ := present_key h
  have stored : SignerInsert.Value s (pairSlot base es p) node := by
    rw [←equal]
    exact old.stored _ hi'
  have result : resultEntries es p node = es := by simp [resultEntries,h]
  have raw := old.reuse idx known keep out
  rw [whereAt] at stored
  constructor
  · rw [whereAt];exact out.returned
  · rw [result,whereAt];exact out.bounds
  · rw [result];exact raw
  · rw [whereAt];exact keep.value slot slot stored
  · rw [whereAt];exact out.updated
  · simp only [pairDirty,h,Option.isSome_some,if_true];exact keep.dirtyEq slot
  · rw [result];exact h
  · rw [result,whereAt];exact frame

theorem PairOutput.miss (old : PairLedger s ix base L R es) (idx : First t (es.map Prod.snd))
    (valid : Valid es.length t) (known : PairIndex pt L R es) (valid' : Valid es.length pt)
    (bound : R.length ≤ 15718) (ok : Admits L R p) (tagEq : pairInput s x y = pairCode L R p)
    (h : es.lookup p = none)
    (out : SignerInsert.BatchFresh s sp ix base es.length x y t pt f node) :
    PairOutput s sp ix base x y L R es p f node := by
  have whereAt : pairSlot base es p = base+es.length := by
    rw [pairSlot,List.idxOf_eq_length (absent_key h),List.length_map]
  have result : resultEntries es p node = es++[(p,node)] := by simp [resultEntries,h]
  have count : (resultEntries es p node).length = es.length+1 := by simp [result]
  have raw := out.fresh
  constructor
  · rw [whereAt];exact out.returned
  · rw [count,whereAt];omega
  · rw [result];exact old.fresh idx valid known valid' bound ok tagEq out
  · rw [whereAt];exact raw.value
  · rw [whereAt];exact raw.children
  · rw [dirty,raw.dirty,idx node]
    by_cases mem : node ∈ es.map Prod.snd <;> simp [pairDirty,h,dirty,mem]
  · simp [result,List.lookup_append,h]
  · rw [count,whereAt];exact miss_frame out valid

structure PairCall (s : MachineState) (sp ix x y : ℕ) : Prop where
  pc : s.pc = 0x4b08
  rsp : s.getReg .x2 = cell (addr sp) 24
  tree : s.getReg .x10 = addr ix
  left : (s.getReg .x11).toNat % 2^32 = x
  right : (s.getReg .x12).toNat % 2^32 = y
  batch : s.getReg .x13 ≠ 0

def pairCost (es : Entries) (p : Key) := if (es.lookup p).isSome then 400 else 2809

/-- Native insert with batch mode enabled refines the head step of
`S2769.addM`. It hashes only when the pair is absent. -/
theorem PairCall.run (call : PairCall s sp a.t x y) (space : SignerInsert.Space sp)
    (row : Static s pos l (.join b cap lt rt) a)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (old : PairLedger s a.t (Search.Init.base (.join b cap lt rt) a) L R es)
    (room : es.length < 2*cap) (bound : R.length ≤ 15718)
    (cx : Child s L x p.1) (cy : Child s R y p.2) (xs : List Node) :
    Within signImage s (pairOracle (context pos l xs) a.k a.i es p)
      (pairCost es p) (PairOutput s sp a.t (Search.Init.base (.join b cap lt rt) a) x y L R es p) := by
  obtain ⟨t,idx,rep⟩ := old.full
  obtain ⟨pt,known,pairs⟩ := old.pairs
  have layout := AVL.Image.layout (site.room ne) (n:=es.length+1) room
  have source : SignerInsert.Source s sp a.t (Search.Init.base (.join b cap lt rt) a)
      es.length x y t :=
    ⟨space,layout.1,rep,call.pc,call.rsp,call.tree,call.left,call.right,row.base,old.count⟩
  have good : Admits L R p := ⟨cx.mem,cy.mem⟩
  have key := Child.tagEq (p:=p) cx cy
  have flag : s.getMem (addr (treeAt a.t 4)) = 0 := row.flag
  cases h : es.lookup p with
  | some node =>
    have hit : AVL.lookup pt (pairInput s x y) =
        some ⟨pairCode L R p,(es.map Prod.fst).idxOf p+1⟩ := by
      rw [key,known p good,if_pos (present_key h).1]
    obtain ⟨f,c,st,le,out⟩ := source.batchHit cx.bound cy.bound flag call.batch pairs hit
    have result := PairOutput.hit old idx space known pairs h hit rfl out
    simp only [pairOracle,pairCost,h,Option.isSome_some,if_true]
    exact Within.prefix_steps st (Within.ret node result) le le
  | none =>
    have miss : AVL.lookup pt (pairInput s x y) = none := by
      rw [key,known p good,if_neg (absent_key h)]
    have run := source.batchMiss row.coord cx.bound cy.bound flag call.batch pairs miss cx.value cy.value
    simp only [pairOracle,pairCost,h,Option.isSome_none,ite_false,Bool.false_eq_true]
    exact run.weaken le_rfl (fun _ _ out =>
      PairOutput.miss old idx rep.valid known pairs.valid bound good key h out)


end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open KeyRoot.Search.Init (Args)
open S2769 (lone)


def tipResult (n : ℕ) (vs : List Node) : Lists :=
  (vs, lone vs ((List.range n).map fun j => VT.low (vs.getD j 0) j))

theorem tip_queries (pos : Pos) (l : ℕ) (xs : List Node) (a : KeyRoot.Search.Init.Args) (n : ℕ) (vs : List Node) :
    batchM (context pos l xs) (.tip n) a.k a.i (.tip vs) =
      (fun ys => tipResult n (vs++ys)) <$>
        S2795.Scheme.seqM (oracleTip pos l xs a) (n-vs.length) vs.length := by
  rw [batchM,List.range_eq_range',List.drop_range',Nat.mul_one,Nat.zero_add,
    KeyRoot.Search.Batch.for_range,map_eq_bind_pure_comp]
  have eq : oracleTip pos l xs a = (fun j => do
      let c := context pos l xs
      let r ← S2795.Scheme.hQuery (c.ask a.k a.i j (c.lv a.k a.i).1 (c.lv a.k a.i).2)
      pure (S2769.merkleNodeOf r)) := by
    funext j
    simp only [oracleTip,map_eq_bind_pure_comp,Function.comp_def]
  simp only [eq,tipResult,List.range_eq_range',Function.comp_def]

def singles (s : MachineState) (lo n : ℕ) := (List.range n).filter (usable s ∘ (lo+·))

theorem ids_filter (s : MachineState) (lo n : ℕ) :
    (Ids lo n).filter (usable s) = (singles s lo n).map (lo+·) := by
  rw [Ids,List.range'_eq_map_range,List.filter_map];rfl

theorem singles_lt {s : MachineState} {lo n i : ℕ} (hi : i < (singles s lo n).length) :
    (singles s lo n)[i] < n :=
  List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1

theorem singles_bound (s : MachineState) (lo n : ℕ) : (singles s lo n).length ≤ n := by
  simpa only [singles,List.length_range] using List.length_filter_le (usable s ∘ (lo+·)) (List.range n)

theorem flags_filter {s : MachineState} {lo n : ℕ} {vs : List Node}
    (flags : Flags s lo vs) (len : vs.length = n) :
    (tipResult n vs).2 = (singles s lo n).map (fun j => VT.low (vs.getD j 0) j) := by
  simp only [tipResult,lone,List.filter_map,singles]
  congr 1
  apply List.filter_congr
  intro i hi
  have bound : i < vs.length := by rw [len];exact List.mem_range.mp hi
  have flag : flagAddr (lo+i) = addr (Unwind.dupAt (lo+i)) := add_word 9225616 _
  simp only [Function.comp_apply,usable,keepId,flag,flags.dup _ bound,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some,VT.val,
    SignerFill.Model.badge]
  split
  · simp_all
  · rename_i bad
    simp [bad]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)


open SignerFill (field)
open SignerFill.Model (Archive Current Kept)
open Memory (ownerAt)

variable {s u : MachineState} {i t m : ℕ} {v : Node}

theorem ArrayFrame.below (h : ArrayFrame s u t m) (ht : t < 1024)
    (q : Word) (lo : q.toNat < 2531704 ∨ 2646408 ≤ q.toNat)
    (hi : q.toNat < 12022128 ∨ 12710128 ≤ q.toNat) : u.getMem q = s.getMem q := by
  apply h.outside q hi
  all_goals rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide)];omega

theorem ArrayFrame.field (h : ArrayFrame s u t m) (ht : t < 1024)
    {j : ℕ} (hi : i < 1024) (hj : j < 14)
    (a : i ≠ t ∨ j ≠ 10) (b : i ≠ t ∨ j ≠ 11) :
    u.getMem (SignerFill.field i j) = s.getMem (SignerFill.field i j) := by
  change u.getMem (addr (treeAt i j)) = s.getMem (addr (treeAt i j))
  rw [← row_at]
  exact h.outside _ (.inl (by rw [row_nat hi hj];omega))
    (row_distinct hi ht hj (by decide) a) (row_distinct hi ht hj (by decide) b)

theorem ArrayFrame.records (h : ArrayFrame s u t m) (ht : t < 1024)
    (q : ℕ) (lo : 2646408 ≤ q) (hi : q < 12022128) :
    u.getMem (addr q) = s.getMem (addr q) := by
  have e : (addr q).toNat = q := by rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact h.below ht _ (.inr (by omega)) (.inl (by omega))

theorem ArrayFrame.value (h : ArrayFrame s u t m) (ht : t < 1024)
    (hi : i < 160000) (val : SignerInsert.Value s i v) : SignerInsert.Value u i v := by
  rw [SignerInsert.Value,SignerInsert.nodeAt,valueAt,h.records ht _ (by omega) (by omega),
    h.records ht _ (by omega) (by omega)]
  exact val

theorem ArrayFrame.archive (h : ArrayFrame s u t m) (ht : t < 1024) : Archive s u := by
  apply Kept.archive
  have onBase {ix g : ℕ} {x : VT} (c : Current s ix g x) :=
    h.field (j:=5) ht c.bounds.1 (by decide) (.inr (by decide)) (.inr (by decide))
  refine ⟨?_,fun _ _ _ c => onBase c,?_⟩
  · intro ix g x c
    have row := onBase c
    have bound := c.bounds
    refine ⟨h.value ht bound.2.2 c.value,?_⟩
    obtain ⟨l,tr,a,site,e,ne,level,base,lo,hi,cur,kind⟩ := c.origin
    refine ⟨l,tr,a,site,e,ne,(h.below ht _ (.inl (by decide)) (.inl (by decide))).trans level,
      row.trans base,lo,hi,?_,kind⟩
    rw [h.field (j:=7) ht bound.1 (by decide) (.inr (by decide)) (.inr (by decide))]
    exact cur
  · intro ix g x c
    have lim := c.bounds.2.2
    exact h.records ht _ (by unfold childrenAt;omega) (by unfold childrenAt;omega)

theorem ArrayFrame.child {vs : List Node} (h : ArrayFrame s u t m) (ht : t < 1024)
    (c : Child s vs i v) : Child u vs i v := by
  have hi := c.bound
  refine ⟨hi,h.value ht hi c.value,c.mem,?_⟩
  have eq : (alignToDword (addr (ownerAt i))).toNat = ownerAt i - ownerAt i % 8 := by
    rw [alignToDword_toNat,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold ownerAt;omega)]
  unfold half MachineState.getHalfword
  rw [h.below ht _ (.inr (by rw [eq,ownerAt];omega)) (.inl (by rw [eq,ownerAt];omega))]
  exact c.owner

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)


/-- The full ledger includes duplicates. Both arrays contain absolute record IDs. -/
structure RowResult (s : MachineState) (t lo cap : ℕ) (vs : List Node) (z : Lists) : Prop where
  high : t < 1024
  limit : cap ≤ 7859
  range : lo + cap ≤ 160000
  base : s.getMem (rowAddr t 5) = word lo
  fc : s.getMem (rowAddr t 10) = word z.1.length
  cc : s.getMem (rowAddr t 11) = word z.2.length
  fs : z.1.length ≤ cap
  cs : z.2.length ≤ cap
  first : ∀ i, (hi : i < z.1.length) → ∃ g,
    s.getWord32 (ptr32 firstBase (lo/2+i)) = BitVec.ofNat 32 g ∧
    lo ≤ g ∧ g < lo+vs.length ∧ Child s vs g z.1[i]
  clean : ∀ i, (hi : i < z.2.length) → ∃ g,
    s.getWord32 (ptr32 cleanBase (lo/2+i)) = BitVec.ofNat 32 g ∧
    lo ≤ g ∧ g < lo+vs.length ∧ Child s vs g z.2[i].val ∧ Record s t g z.2[i]

variable {s u : MachineState} {t lo n : ℕ} {vs : List Node} {z : Lists}

theorem RowResult.side (h : RowResult s t lo n vs z) (lvl : s.getMem 1891664 = 3) :
    Side s t (lo/2) z.2 := by
  have hl := h.limit
  have hr := h.range
  have hs := h.cs
  refine ⟨⟨by omega,?_⟩,by omega,?_,h.cc⟩
  · intro i hi
    obtain ⟨g,r,_,_,_,recg⟩ := h.clean i hi
    exact ⟨g,r,PathRead.of_record lvl (fun _ _ _ => rfl) recg⟩
  · rw [mid,h.base,BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem listed_rows (lists : Listed s u t lo n) (ht : t < 1024)
    (hl : lo+n ≤ 160000) (size : n ≤ 7859) (len : vs.length = n)
    (base : s.getMem (rowAddr t 5) = word lo) (cc : s.getMem (rowAddr t 11) = 0)
    (hist : Book s t lo vs) (store : SignerFill.Model.Stored s lo vs)
    (records : Examined s t lo (.tip vs)) : RowResult u t lo n vs (tipResult n vs) := by
  have st := lists.frame ht hl size cc
  have row : u.getMem (rowAddr t 5) = word lo := by
    rw [row_at] at base ⊢
    exact (st.field (j:=5) ht ht (by decide) (.inr (by decide)) (.inr (by decide))).trans base
  obtain ⟨fc,arrays,_⟩ := tip_segments ht hl size cc
  have child (i : ℕ) (hi : i < vs.length) : Child u vs (lo+i) vs[i] :=
    st.child ht (Child.ofBook store hist hi)
  have sing := singles_bound s lo n
  have eq := flags_filter hist.toFlags len
  have cs := arrays.clean
  have cnt := arrays.count
  rw [ids_filter] at cs cnt
  refine ⟨ht,size,hl,row,?_,?_,len.le,?_,?_,?_⟩
  · rw [mem_same lists.mem,fc,show (tipResult n vs).1 = vs by rfl,len]
  · rw [mem_same lists.mem,cnt,eq,List.length_map,List.length_map]
  · rw [eq,List.length_map];exact sing
  · intro i hi
    change i < vs.length at hi
    have id := arrays.first i (by simp [Ids];omega)
    simp only [Ids,List.getElem_range',Nat.one_mul] at id
    refine ⟨lo+i,?_,by omega,by omega,child i hi⟩
    rw [MachineState.getWord32,mem_same lists.mem];exact id
  · simp only [eq,List.length_map,List.getElem_map]
    intro i hi
    have id := cs i (by simpa)
    rw [List.getElem_map] at id
    have hk := singles_lt hi
    have hb : (singles s lo n)[i] < vs.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some]
    refine ⟨lo+(singles s lo n)[i],?_,by omega,by omega,child _ hb,st.archive ht _ _ _ (records _ hb)⟩
    rw [MachineState.getWord32,mem_same lists.mem];exact id

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)


variable {s u f : MachineState} {sp l n : ℕ} {a : KeyRoot.Search.Init.Args}
  {xs vs ys : List Node} {pos : Pos}

structure TipDone (s : MachineState) (sp : ℕ) (pos : Pos) (l : ℕ) (xs : List Node)
    (a : KeyRoot.Search.Init.Args) (n : ℕ) (f : MachineState) (z : Lists) : Prop where
  pc : f.pc = 0x477c
  status : f.getReg .x10 = 0
  stack : f.getReg .x2 = s.getReg .x2
  formula : z = tipResult n z.1
  length : z.1.length = n
  rows : RowResult f a.t (tipBase a n) n z.1 z
  trace : ∃ u, TipProgress s sp pos l xs a n z.1 u ∧ ArrayFrame u f a.t (tipBase a n/2)

theorem ReadyLists.finish (h : ReadyLists s sp pos l xs a n vs u ys)
    (site : SignerFill.Model.Site l (.tip n) a) (ne : a.t ≠ 1)
    (hm : s.getReg .x21 = word (tipBase a n/2))
    (fc : s.getMem (rowAddr a.t 10) = 0) (cc : s.getMem (rowAddr a.t 11) = 0) :
    ∃ f c, Steps signImage u c c f ∧ c ≤ 21+18*n ∧
      TipDone s sp pos l xs a n f (tipResult n (vs++ys)) := by
  have room : Alloc.Room a.t (tipBase a n) n := site.room ne
  have range : tipBase a n+n ≤ 160000 := by have := room.last;omega
  have start := (h.saved.regs _ (by decide)).trans hm
  have first := (h.saved.plain site (by decide) (by unfold SignerFill.Model.Plain;decide)).trans fc
  have clean := (h.saved.plain site (by decide) (by unfold SignerFill.Model.Plain;decide)).trans cc
  have base : u.getMem (rowAddr a.t 5) = word (tipBase a n) := by
    rw [row_at];exact h.saved.data.base
  obtain ⟨v,c,uv,bnd,z⟩ := write_lists h.pc site.high h.row start h.count room.positive
    room.limit range base first clean
  have d := h.saved.data
  have out := listed_rows z site.high range room.limit h.rowLength base clean (d.book ne)
    (d.stored ne) (d.examined ne)
  exact ⟨v,c,uv,bnd,z.pc,z.result,z.stack.trans (h.saved.regs _ (by decide)),rfl,h.rowLength,out,
    u,h.saved,z.frame site.high range room.limit clean⟩

theorem run_tip (start : TipAt s a.t vs.length n) (room : SignerInsert.Space sp)
    (rsp : s.getReg .x2 = cell (addr sp) 24) (high : sp+192 ≤ 16773336)
    (site : SignerFill.Model.Site l (.tip n) a) (ne : a.t ≠ 1) (range : TipRange l a)
    (buf : Buffer s l xs) (row : Data s pos l (.tip n) a (.tip vs)) (yes : vs.length ≤ n)
    (hm : s.getReg .x21 = word (tipBase a n/2))
    (fc : s.getMem (rowAddr a.t 10) = 0) (cc : s.getMem (rowAddr a.t 11) = 0) :
    Within signImage s (batchM (context pos l xs) (.tip n) a.k a.i (.tip vs))
      ((n-vs.length)*1680+3+(21+18*n)) (TipDone s sp pos l xs a n) := by
  rw [tip_queries]
  have run := tipBatch start room rsp high site ne range buf row yes
  have seq := run.suffix_steps (e:=21+18*n)
    (Q:=fun f ys => TipDone s sp pos l xs a n f (tipResult n (vs++ys))) (by
      intro u ys hu
      obtain ⟨v,c,st,bnd,hv⟩ := hu.finish site ne hm fc cc
      exact ⟨v,c,c,st,bnd,bnd,hv⟩)
  exact seq.map _ (fun _ _ h => h)

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)


def batchBase (sp : ℕ) := cell (addr sp) 24

structure BatchRoom (sp : ℕ) : Prop where
  insert : SignerInsert.Space sp
  high : sp + 416 ≤ 16773336

theorem batch_nat {sp : ℕ} (h : BatchRoom sp) : (batchBase sp).toNat = sp+192 := by
  rw [batchBase,cell_nat h.insert.stack le_rfl,h.insert.nat]

theorem batch_room {sp : ℕ} (h : BatchRoom sp) : room (batchBase sp) 28 := by
  have lo := h.insert.below.aligned
  have hi := h.high
  unfold room MEMORY_BYTES
  rw [batch_nat h]
  constructor <;> omega

def allArea : Area := ⟨fun _ => True,fun _ => True,fun _ => True,fun _ => True,True⟩

structure EnterTip (s u : MachineState) (sp : ℕ) (pos : Pos) (l : ℕ) (xs : List Node)
    (a : KeyRoot.Search.Init.Args) (n : ℕ) (vs : List Node) : Prop where
  ready : TipAt u a.t vs.length n
  stack : u.getReg .x2 = batchBase sp
  saved : Saved s u (batchBase sp)
  mid : u.getReg .x21 = word (tipBase a n/2)
  first : u.getMem (rowAddr a.t 10) = 0
  clean : u.getMem (rowAddr a.t 11) = 0
  buffer : Buffer u l xs
  row : Data u pos l (.tip n) a (.tip vs)
  mem : Stable s u (sp+312) (sp+416)

variable {s u f : MachineState} {sp l n : ℕ} {a : KeyRoot.Search.Init.Args}
  {xs vs : List Node} {pos : Pos} {link : Word}

theorem enter_tip (call : Call s a.t link) (space : BatchRoom sp)
    (stk : s.getReg .x2 = cell (batchBase sp) 28)
    (site : SignerFill.Model.Site l (.tip n) a) (ne : a.t ≠ 1)
    (buf : Buffer s l xs) (row : Data s pos l (.tip n) a (.tip vs)) (yes : vs.length ≤ n)
    (fc : s.getMem (rowAddr a.t 10) = 0) (cc : s.getMem (rowAddr a.t 11) = 0) :
    ∃ u, Steps signImage s 26 26 u ∧ EnterTip s u sp pos l xs a n vs := by
  have low := space.insert.below.extra
  have high := space.high
  have room : Alloc.Room a.t (tipBase a n) n := site.room ne
  obtain ⟨v,sv,pc,rsp,_,id,tree,_,middle,save,mem,_⟩ := enter_steps call.pc call.tree site.high
    stk (batch_room space) (by rw [batch_nat space];omega)
  rw [batch_nat space] at mem
  have move : Stable s v (sp+312) (sp+416) := mem
  have same : Same s v allArea := Same.stable move (by omega)
  have d := row.move site yes same trivial (fun _ _ _ _ => trivial)
  have flag : s.getMem (rowAddr a.t 4) = 1#64 := by rw [row_at];exact row.flag
  rw [if_neg (by rw [flag];decide : s.getMem (rowAddr a.t 4) ≠ 0#64)] at pc
  have ht := site.high
  have cells (j : ℕ) (hj : j < 14) := move (rowAddr a.t j)
    (.inl (by rw [row_nat site.high hj];omega))
  refine ⟨v,sv,⟨pc,id,tree,?_,?_⟩,rsp,save,?_,(cells _ (by decide)).trans fc,
    (cells _ (by decide)).trans cc,buf.stable site.layer move (by omega) high,d,move⟩
  · rw [row_at]
    exact (SignerFill.ofNat_addr _).symm.trans (congrArg addr (d.header ne).count)
  · rw [row_at];exact d.cap
  · have b : s.getMem (rowAddr a.t 5) = word (tipBase a n) := by rw [row_at];exact row.base
    have lim := room.last
    rw [middle,mid,b,BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)


variable {s u v f : MachineState} {sp l n t lo : ℕ} {a : KeyRoot.Search.Init.Args}
  {xs vs : List Node} {pos : Pos} {link : Word} {z : Lists}

theorem RowResult.same (h : RowResult s t lo n vs z) (mem : u.mem = s.mem) :
    RowResult u t lo n vs z := by
  have ar : ArrayFrame s u t 0 := .ofMem mem
  refine ⟨h.high,h.limit,h.range,(mem_same mem _).trans h.base,(mem_same mem _).trans h.fc,
    (mem_same mem _).trans h.cc,h.fs,h.cs,?_,?_⟩
  · intro j hj
    obtain ⟨g,rd,a,b,c⟩ := h.first j hj
    refine ⟨g,?_,a,b,ar.child h.high c⟩
    rw [MachineState.getWord32,mem_same mem];exact rd
  · intro j hj
    obtain ⟨g,rd,a,b,c,r⟩ := h.clean j hj
    refine ⟨g,?_,a,b,ar.child h.high c,ar.archive h.high _ _ _ r⟩
    rw [MachineState.getWord32,mem_same mem];exact rd

structure TipPost (s : MachineState) (sp : ℕ) (pos : Pos) (l : ℕ) (xs : List Node)
    (a : KeyRoot.Search.Init.Args) (n : ℕ) (f : MachineState) (z : Lists) : Prop where
  returned : Returned s f
  status : f.getReg .x10 = 0
  formula : z = tipResult n z.1
  length : z.1.length = n
  rows : RowResult f a.t (tipBase a n) n z.1 z
  effects : ∃ u w, Stable s u (sp+312) (sp+416) ∧ TipProgress u sp pos l xs a n z.1 w ∧
    ArrayFrame w f a.t (tipBase a n/2)

theorem tip_pop (h : EnterTip s u sp pos l xs a n vs)
    (out : TipDone u sp pos l xs a n v z) (hr : BatchRoom sp)
    (stk : s.getReg .x2 = cell (batchBase sp) 28) (ret : Link (s.getReg .x1)) :
    ∃ f, Steps signImage v 15 15 f ∧ TipPost s sp pos l xs a n f z := by
  obtain ⟨w,p,ar⟩ := out.trace
  have saved : Saved s v (batchBase sp) := by
    apply h.saved.move (batch_room hr)
    intro q hq
    rw [batch_nat hr] at hq
    have low := hr.insert.below.extra
    exact (ar.below out.rows.high q (.inr (by omega)) (.inr (by omega))).trans (p.stack q (by omega))
  obtain ⟨st,r,reg,mem⟩ := pop_steps out.pc (out.stack.trans h.stack) (batch_room hr) saved ret stk
  exact ⟨_,st,r,reg.trans out.status,out.formula,out.length,out.rows.same mem,u,w,h.mem,p,
    ar.trans (.ofMem mem)⟩

def tipCost (n used : ℕ) := 26+((n-used)*1680+3+(21+18*n))+15

/-- The whole batch call on a leaf row, starting at the shared entry and including return. -/
theorem batch_tip (call : Call s a.t link) (ret : Link link) (space : BatchRoom sp)
    (stk : s.getReg .x2 = cell (batchBase sp) 28)
    (site : SignerFill.Model.Site l (.tip n) a) (ne : a.t ≠ 1) (range : TipRange l a)
    (buf : Buffer s l xs) (row : Data s pos l (.tip n) a (.tip vs)) (yes : vs.length ≤ n)
    (fc : s.getMem (rowAddr a.t 10) = 0) (cc : s.getMem (rowAddr a.t 11) = 0) :
    Within signImage s (batchM (context pos l xs) (.tip n) a.k a.i (.tip vs))
      (tipCost n vs.length) (TipPost s sp pos l xs a n) := by
  obtain ⟨u,su,h⟩ := enter_tip call space stk site ne buf row yes fc cc
  have high := space.high
  have run := run_tip h.ready space.insert h.stack (by omega) site ne range h.buffer h.row yes
    h.mid h.first h.clean
  unfold tipCost
  refine (Within.prefix_steps su run le_rfl le_rfl).suffix_steps ?_
  intro v z out
  obtain ⟨w,vw,post⟩ := tip_pop h out space stk (by rw [call.link];exact ret)
  exact ⟨w,15,15,vw,le_rfl,le_rfl,post⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)

def histStoreCode : List (BitVec 32) := [
  0xf3243423#32]
shrincs_block histStoreRun := symRun {noAlias := true} histStoreCode 0x4204#64 1
theorem histStore_at : CodeAt signImage 0x4204#64 histStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histCountCode : List (BitVec 32) := [
  0x038a3503#32, 0x009425b7#32]
shrincs_block histCountRun := symRun {noAlias := true} histCountCode 0x4208#64 2
theorem histCount_at : CodeAt signImage 0x4208#64 histCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histClearCode : List (BitVec 32) := [
  0x88059823#32]
theorem histClear_at : CodeAt signImage 0x4210#64 histClearCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem histClear_fetch (s : MachineState) (h : s.pc = 0x4210) :
    fetch signImage s = some (.base (.SH .x11 .x0 2192)) := by
  rw [CodeAt.fetch_at histClear_at 0 0x88059823#32 rfl s h];rfl

def histBranchCode : List (BitVec 32) := [
  0x00323937#32, 0xd9090913#32, 0x06050663#32]
shrincs_block histBranchRun := symRun {noAlias := true} histBranchCode 0x4214#64 3
theorem histBranch_at : CodeAt signImage 0x4214#64 histBranchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histInitCode : List (BitVec 32) := [
  0x00000993#32, 0x008f3b37#32, 0x690b0b13#32]
shrincs_block histInitRun := symRun {noAlias := true} histInitCode 0x4220#64 3
theorem histInit_at : CodeAt signImage 0x4220#64 histInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def saveHistory (s : MachineState) (sp : ℕ) :=
  s.setMem (cell (addr sp) 1) (s.getReg .x18)

def resetHistory (s : MachineState) (sp : ℕ) :=
  writeH (saveHistory s sp) (Table.pairs.rootAt) 0

def prepTemps : List Reg := [.x10,.x11,.x18,.x19,.x22]

theorem historySave (hp : s.pc = 0x4204) (fp : s.getReg .x8 = cell (addr sp) 28)
    (stack : room (addr sp) 28) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = 0x4208 ∧ RegsPreserved [] s u ∧
      u.mem = (saveHistory s sp).mem := by
  have off : s.getReg .x8 + 18446744073709551400#64 = cell (addr sp) 1 := by
    rw [fp,cell,cell,add_assoc];rfl
  have ob : histStoreRun.res.obligs s := by
    simp only [Result.obligs,histStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact cell_valid stack (by decide)
  let u := histStoreRun.res.toState s
  have st : Steps signImage s 1 1 u := symRun_sound histStoreRun histStore_at s hp ob
  have regs : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  refine ⟨u,st,rfl,regs,?_⟩
  funext q
  change u.getMem q = (s.setMem (cell (addr sp) 1) (s.getReg .x18)).getMem q
  simp only [u,Result.toState,SymState.toState_getMem,histStoreRun.res,memEval,Addr.eval,E.eval,off]
  by_cases he : q = cell (addr sp) 1
  · rw [he,if_pos rfl,MachineState.getMem_setMem_eq]
  · rw [if_neg he,MachineState.getMem_setMem_ne he]

theorem historyBegin (hp : s.pc = 0x4204) (fp : s.getReg .x8 = cell (addr sp) 28)
    (stack : room (addr sp) 28) (area : Unwind.Room sp)
    (row : s.getReg .x20 = rowAddr ix 0) (hi : ix < 1024)
    (count : s.getMem (rowAddr ix 7) = addr n) (hn : n ≤ 15718) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = (if n = 0 then 0x4288 else 0x4220) ∧
      u.getReg .x18 = 3288464 ∧ RegsPreserved prepTemps s u ∧ u.mem = (resetHistory s sp).mem := by
  obtain ⟨v,st,pv,regs,mv⟩ := historySave hp fp stack
  have low := area.extra
  have high := area.high
  have offset : v.getReg .x20 + 56#64 = rowAddr ix 7 := by
    rw [regs _ (by decide),row];exact row_offset ix 7
  have ob : histCountRun.res.obligs v := by
    simp only [Result.obligs,histCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,offset]
    exact row_valid hi (by decide)
  have val : v.getMem (v.getReg .x20 + 56#64) = addr n := by
    rw [offset]
    change v.mem _ = _
    rw [mv]
    refine (MachineState.getMem_setMem_ne ?_).trans count
    rw [ne_eq,BitVec.toNat_eq,row_nat hi (by decide),cell_nat stack (by decide),
      addr,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : sp < 2^64)]
    omega
  let a := histCountRun.res.toState v
  have sa := symRun_sound histCountRun histCount_at v pv ob
  let b := (writeH a Table.pairs.rootAt 0).setPC 0x4214
  have ax : a.getReg .x11 = 0x942000#64 := rfl
  have sb : Steps signImage a 1 1 b := AVL.Image.store (p:=Table.pairs.rootAt) (v:=0)
    (histClear_fetch a rfl) (by rw [ax];decide) ⟨by decide,by decide⟩ rfl
  let c := histBranchRun.res.toState b
  have sc := symRun_sound histBranchRun histBranch_at b rfl (by trivial)
  refine ⟨c,((st.trans sa).trans sb).trans sc,?_,rfl,?_,?_⟩
  · change (if v.getMem (v.getReg .x20+56#64) == 0#64 then 0x4288#64 else 0x4220#64) = _
    rw [val]
    have iff : addr n = 0#64 ↔ n = 0 := by
      rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat,BitVec.toNat_zero];omega
    simp only [beq_iff_eq,iff];rfl
  · have ra : RegsPreserved prepTemps v a := SymState.regsPreserved rfl v _
    have rc : RegsPreserved prepTemps b c := SymState.regsPreserved rfl b _
    exact fun r hr => (rc r hr).trans ((ra r hr).trans (regs r (by simp)))
  · change (writeH v Table.pairs.rootAt 0).mem = _
    simp only [resetHistory,writeH,MachineState.setHalfword,MachineState.setMem,MachineState.getMem,mv]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)

def histLoadCode : List (BitVec 32) := [
  0x028a3503#32, 0x00a98533#32, 0x00351593#32, 0x00551513#32,
  0x40b50533#32, 0x00a90533#32]
shrincs_block histLoadRun := symRun {noAlias := true} histLoadCode 0x422c#64 6
theorem histLoad_at : CodeAt signImage 0x422c#64 histLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histKeysCode : List (BitVec 32) := [
  0x01056583#32, 0x01456503#32]
shrincs_block histKeysRun := symRun {noAlias := true} histKeysCode 0x4244#64 2
theorem histKeys_at : CodeAt signImage 0x4244#64 histKeysCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histOwnerACode : List (BitVec 32) := [
  0x00159593#32, 0x00bb05b3#32]
shrincs_block histOwnerARun := symRun {noAlias := true} histOwnerACode 0x424c#64 2
theorem histOwnerA_at : CodeAt signImage 0x424c#64 histOwnerACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histLoadACode : List (BitVec 32) := [
  0x0005d583#32]
theorem histLoadA_at : CodeAt signImage 0x4254#64 histLoadACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem histLoadA_fetch (s : MachineState) (h : s.pc = 0x4254) :
    fetch signImage s = some (.base (.LHU .x11 .x11 0)) := by
  rw [CodeAt.fetch_at histLoadA_at 0 0x0005d583#32 rfl s h];rfl

def histOwnerBCode : List (BitVec 32) := [
  0x00151513#32, 0x00ab0533#32]
shrincs_block histOwnerBRun := symRun {noAlias := true} histOwnerBCode 0x4258#64 2
theorem histOwnerB_at : CodeAt signImage 0x4258#64 histOwnerBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histLoadBCode : List (BitVec 32) := [
  0x00055503#32]
theorem histLoadB_at : CodeAt signImage 0x4260#64 histLoadBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem histLoadB_fetch (s : MachineState) (h : s.pc = 0x4260) :
    fetch signImage s = some (.base (.LHU .x10 .x10 0)) := by
  rw [CodeAt.fetch_at histLoadB_at 0 0x00055503#32 rfl s h];rfl

def histCallCode : List (BitVec 32) := [
  0x01059593#32, 0x00a5e533#32, 0x00198993#32, 0x03099593#32,
  0x0305d593#32, 0x00001097#32, 0xbd4080e7#32]
shrincs_block histCallRun := symRun {noAlias := true} histCallCode 0x4264#64 7
theorem histCall_at : CodeAt signImage 0x4264#64 histCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def histNextCode : List (BitVec 32) := [
  0x038a3503#32, 0xfaa9e4e3#32]
shrincs_block histNextRun := symRun {noAlias := true} histNextCode 0x4280#64 2
theorem histNext_at : CodeAt signImage 0x4280#64 histNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem historyLoad (hp : s.pc = 0x422c) (row : s.getReg .x20 = rowAddr ix 0)
    (hi : ix < 1024) (baseMem : s.getMem (rowAddr ix 5) = addr base)
    (table : s.getReg .x18 = 3288464) (iter : s.getReg .x19 = addr i) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x4244 ∧ u.getReg .x10 = addr (valueAt (base+i)) ∧
      RegsPreserved [.x10,.x11] s u ∧ u.mem = s.mem := by
  have off : s.getReg .x20 + 40#64 = rowAddr ix 5 := by rw [row];exact row_offset ix 5
  have ob : histLoadRun.res.obligs s := by
    simp only [Result.obligs,histLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid hi (by decide)
  let u := histLoadRun.res.toState s
  have regs : RegsPreserved [.x10,.x11] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound histLoadRun histLoad_at s hp ob,rfl,?_,regs,rfl⟩
  let z := s.getReg .x19 + s.getMem (s.getReg .x20+40#64)
  change s.getReg .x18 + ((z <<< 5) - (z <<< 3)) = _
  have hz : z = addr (base+i) := by unfold z;rw [off,baseMem,iter,Walk.plus,Nat.add_comm]
  rw [table,hz]
  exact SignerInsert.childAddr _

theorem child_unsigned (hx : x < 160000) : (BitVec.ofNat 32 x).zeroExtend 64 = addr x := by
  rw [BitVec.toNat_eq,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,addr,BitVec.toNat_ofNat]
  omega

theorem historyPair {q : Word} (hx : x < 160000) (hy : y < 160000)
    (up : q.toNat < 7128464) (ha : q.toNat % 8 = 0)
    (raw : s.getMem q = Unwind.children x y) :
    accessValid q 4 = true ∧ accessValid (q+4#64) 4 = true ∧
    (extractWord32 (s.getMem q) 0).zeroExtend 64 = addr x ∧
    (extractWord32 (s.getMem q) 1).zeroExtend 64 = addr y := by
  have e : (q+4#64).toNat = q.toNat+4 := by
    rw [BitVec.toNat_add,show (4#64).toNat = 4 by rfl];omega
  refine ⟨?_,?_,?_⟩
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  · rw [raw,
        ← Unwind.pack_children 0,
        KeyRoot.Search.replace32_read _ _ _ _ (by decide) (by decide),
        KeyRoot.Search.replace32_read _ _ _ _ (by decide) (by decide),
        KeyRoot.Search.replace32_read _ _ _ _ (by decide) (by decide)]
    simp only [show (0:ℕ) ≠ 1 by decide,if_false,if_true,child_unsigned hx,child_unsigned hy,and_self]

theorem historyKeys (hp : s.pc = 0x4244) (id : s.getReg .x10 = addr (valueAt g))
    (hg : g < 160000) (hx : x < 160000) (hy : y < 160000)
    (raw : s.getMem (addr (childrenAt g)) = Unwind.children x y) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x424c ∧ u.getReg .x11 = addr x ∧
      u.getReg .x10 = addr y ∧ RegsPreserved [.x10,.x11] s u ∧ u.mem = s.mem := by
  have first : s.getReg .x10 + 16#64 = addr (childrenAt g) := by
    rw [id]; exact Walk.plus _ 16
  have second : s.getReg .x10 + 20#64 = addr (childrenAt g)+4#64 := by
    rw [←first,add_assoc];rfl
  obtain ⟨_,_,c,_,up,offset⟩ := valueValid hg
  obtain ⟨a,b,lx,ly⟩ := historyPair hx hy (by rw [c.nat];omega) (by rw [c.nat];exact c.mod) raw
  have ob : histKeysRun.res.obligs s := by
    simp only [Result.obligs,histKeysRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,first,second]
    exact ⟨b,by rw [id,(valueValid hg).1.nat];exact (valueValid hg).1.mod,a⟩
  let u := histKeysRun.res.toState s
  have regs : RegsPreserved [.x10,.x11] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound histKeysRun histKeys_at s hp ob,rfl,?_,?_,regs,rfl⟩
  · change (extractWord32 (s.getMem (s.getReg .x10+16#64)) 0).zeroExtend 64 = _
    rw [first];exact lx
  · change (extractWord32 (s.getMem (s.getReg .x10+16#64)) 1).zeroExtend 64 = _
    rw [first];exact ly

theorem ownerAddr (_hx : x < 160000) : 9385616#64 + (addr x <<< 1) = addr (ownerAt x) := by
  simp only [ownerAt,addr,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem historyOwners (hp : s.pc = 0x424c) (baseReg : s.getReg .x22 = 9385616)
    (left : s.getReg .x11 = addr x) (right : s.getReg .x10 = addr y)
    (hx : x < 160000) (hy : y < 160000) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x4264 ∧
      u.getReg .x11 = addr (half s (ownerAt x)) ∧ u.getReg .x10 = addr (half s (ownerAt y)) ∧
      RegsPreserved [.x10,.x11] s u ∧ u.mem = s.mem := by
  let a := histOwnerARun.res.toState s
  have sa : Steps signImage s 2 2 a :=
    symRun_sound histOwnerARun histOwnerA_at s hp (by trivial)
  have ax : a.getReg .x11 = addr (ownerAt x) := by
    change s.getReg .x22 + (s.getReg .x11 <<< 1) = _
    rw [baseReg,left];exact ownerAddr hx
  let b := (a.setReg .x11 (addr (half s (ownerAt x)))).setPC 0x4258
  have sb : Steps signImage a 1 1 b := AVL.Image.load (histLoadA_fetch a rfl) ax (owner_valid hx).1
  let c := histOwnerBRun.res.toState b
  have sc : Steps signImage b 2 2 c :=
    symRun_sound histOwnerBRun histOwnerB_at b rfl (by trivial)
  have cx : c.getReg .x10 = addr (ownerAt y) := by
    change s.getReg .x22 + (s.getReg .x10 <<< 1) = _
    rw [baseReg,right];exact ownerAddr hy
  let d := (c.setReg .x10 (addr (half s (ownerAt y)))).setPC 0x4264
  have sd : Steps signImage c 1 1 d := AVL.Image.load (histLoadB_fetch c rfl) cx (owner_valid hy).1
  refine ⟨d,((sa.trans sb).trans sc).trans sd,rfl,rfl,rfl,?_,rfl⟩
  have ra : RegsPreserved [.x10,.x11] s a := SymState.regsPreserved rfl s _
  have rc : RegsPreserved [.x10,.x11] b c := SymState.regsPreserved rfl b _
  intro r hr
  have nx : Reg.x10 ≠ r := fun e => hr (e ▸ (by decide : Reg.x10 ∈ [.x10,.x11]))
  have ny : Reg.x11 ≠ r := fun e => hr (e ▸ (by decide : Reg.x11 ∈ [.x10,.x11]))
  exact (MachineState.getReg_setReg_ne _ _ _ _ nx).trans
    ((rc r hr).trans ((MachineState.getReg_setReg_ne _ _ _ _ ny).trans (ra r hr)))

theorem historyCall (hp : s.pc = 0x4264) (first : s.getReg .x11 = addr x)
    (second : s.getReg .x10 = addr y) (hx : x < 2^16) (hy : y < 2^16)
    (iter : s.getReg .x19 = addr i) (hi : i < 15718) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x4e4c ∧ u.getReg .x1 = 0x4280 ∧
      u.getReg .x10 = addr (pairId x y) ∧ u.getReg .x11 = addr (i+1) ∧
      u.getReg .x19 = addr (i+1) ∧
      RegsPreserved [.x1,.x10,.x11,.x19] s u ∧ u.mem = s.mem := by
  let u := histCallRun.res.toState s
  have regs : RegsPreserved [.x1,.x10,.x11,.x19] s u := SymState.regsPreserved rfl s _
  have next : s.getReg .x19 + 1#64 = addr (i+1) := by
    rw [iter];exact Walk.plus _ 1
  refine ⟨u,symRun_sound histCallRun histCall_at s hp (by trivial),rfl,rfl,?_,?_,next,regs,rfl⟩
  · change (s.getReg .x11 <<< 16) ||| s.getReg .x10 = _
    rw [first,second];exact AVL.Image.owner_pair_bits hx hy
  · change ((s.getReg .x19 + 1#64) <<< 48 >>> 48) = _
    rw [next,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat]
    omega

theorem historyTest (hp : s.pc = 0x4280) (row : s.getReg .x20 = rowAddr ix 0)
    (hi : ix < 1024) (iter : s.getReg .x19 = addr i)
    (count : s.getMem (rowAddr ix 7) = addr n) (hn : n ≤ 15718) (le : i ≤ n) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if i < n then 0x422c else 0x4288) ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  have off : s.getReg .x20 + 56#64 = rowAddr ix 7 := by rw [row];exact row_offset ix 7
  have ob : histNextRun.res.obligs s := by
    simp only [Result.obligs,histNextRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid hi (by decide)
  let u := histNextRun.res.toState s
  have regs : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound histNextRun histNext_at s hp ob,?_,regs,rfl⟩
  change (if (s.getReg .x19).ult (s.getMem (s.getReg .x20+56#64)) then 0x422c#64 else 0x4288#64) = _
  rw [off,count,iter]
  have iff : (addr i).ult (addr n) = true ↔ i < n := by
    rw [BitVec.ult_iff_toNat_lt,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  simp only [iff];rfl

theorem historyInit (hp : s.pc = 0x4220) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x422c ∧
      u.getReg .x19 = addr 0 ∧ u.getReg .x22 = 9385616 ∧
      RegsPreserved [.x19,.x22] s u ∧ u.mem = s.mem := by
  let u := histInitRun.res.toState s
  have regs : RegsPreserved [.x19,.x22] s u := SymState.regsPreserved rfl s _
  exact ⟨u,symRun_sound histInitRun histInit_at s hp (by trivial),rfl,rfl,rfl,regs,rfl⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
/-- Every saved pair has two child witnesses. Only the owner words and
the packed child references are consulted while rebuilding pairRoot. -/
def HistoryKeys (s : MachineState) (base : ℕ) (L R : List Node) (es : Entries) :=
  ∀ i, (hi : i < es.length) →
    Admits L R es[i].1 ∧ ∃ x y : ℕ, x < 160000 ∧ y < 160000 ∧
      s.getMem (addr (childrenAt (base+i))) = Unwind.children x y ∧
      pairInput s x y = pairCode L R es[i].1

structure PairMemory (s f : MachineState) : Prop where
  off : ∀ q : Word, OffPairs q → q.toNat < 12859520 → f.getMem q = s.getMem q
  other : ∀ {j b k : ℕ} {t : AVL.Tree}, Rep s (.seen j b) k t → Rep f (.seen j b) k t

theorem PairMemory.refl (s : MachineState) : PairMemory s s :=
  ⟨fun _ _ _ => rfl,fun r => r⟩

theorem PairMemory.trans (h : PairMemory s u) (post : PairMemory u f) : PairMemory s f :=
  ⟨fun q a b => (post.off q a b).trans (h.off q a b),fun r => post.other (h.other r)⟩

theorem PairMemory.congr (h : PairMemory s u) (m : f.mem = u.mem) : PairMemory s f :=
  ⟨fun q a b => (congrFun m q).trans (h.off q a b),fun r => rep_mem (h.other r) m⟩

theorem PairMemory.before (h : PairMemory s f) (q : Word) (lo : q.toNat+8 ≤ 9705616) :
    f.getMem q = s.getMem q := h.off q (.inl lo) (by omega)

theorem PairMemory.row (h : PairMemory s f) (hi : ix < 1024) (hj : j < 14) :
    f.getMem (rowAddr ix j) = s.getMem (rowAddr ix j) :=
  h.before _ (by rw [row_nat hi hj];omega)

theorem PairMemory.mark (h : PairMemory s f) (hi : i < 160000) : SignerFill.Model.MarkedAt s f i := by
  have own := (owner_valid hi).1.floor
  have dup := (dupValid hi).floor
  constructor
  · rw [half,MachineState.getHalfword,h.before _ (by rw [own];unfold ownerAt;omega)]
    rfl
  · rw [MachineState.getByte,h.before _ (by rw [dup];unfold dupAt;omega)]
    rfl

theorem PairMemory.keys (h : PairMemory s f) (old : HistoryKeys s base L R es)
    (limit : base+es.length ≤ 160000) : HistoryKeys f base L R es := by
  intro i hi
  obtain ⟨ok,x,y,hx,hy,mem,eq⟩ := old i hi
  obtain ⟨_,_,c,_,up,offset⟩ := valueValid (g:=base+i) (by omega)
  refine ⟨ok,x,y,hx,hy,(h.before _ (by rw [c.nat];omega)).trans mem,?_⟩
  rw [pairInput,(h.mark hx).owner,(h.mark hy).owner];exact eq

theorem PairMemory.value (h : PairMemory s f) (hi : i < 160000)
    (old : SignerInsert.Value s i node) : SignerInsert.Value f i node :=
  old.move hi (fun _ valid _ up => h.before _ (by rw [valid.nat];omega))

theorem PairMemory.book (h : PairMemory s f) (old : Book s ix base vs) : Book f ix base vs := by
  obtain ⟨_,_,rep⟩ := old.tree
  have lim := rep.layout.2.2.2.2
  exact old.move (fun _ hj => h.mark (by omega)) (fun _ r => h.other r)

theorem PairMemory.change (space : Unwind.Room sp) (layout : Layout .pairs (n+1))
    (ch : Changes .pairs (n+1) sp sp s f) : PairMemory s f := by
  have low := space.extra
  have lim := layout.1
  refine ⟨?_,fun r => ch.other space layout trivial r⟩
  intro q off small
  unfold OffPairs at off
  apply ch.frame layout
  refine ⟨by omega,by simp only [Table.rootAt];omega,by simp only [Table.links];omega,?_⟩
  intro _
  have a := layout.key (i:=n+1) ⟨by omega,le_rfl⟩
  rw [ne_eq,BitVec.toNat_eq,a.1.nat,Table.keyAt];omega

structure HistorySetup (s u : MachineState) (sp : ℕ) : Prop where
  low : PairMemory s u
  stack : ∀ q : Word, sp ≤ q.toNat → u.getMem q = (saveHistory s sp).getMem q
  reset : Rep u .pairs 0 .nil

theorem historySetup (stack : room (addr sp) 28) (area : Unwind.Room sp)
    (m : u.mem = (resetHistory s sp).mem) : HistorySetup s u sp := by
  have low := area.extra
  have high := area.high
  have root : Layout .pairs 0 := ⟨by decide,trivial⟩
  have ptr := root.root.1.floor
  have slot : (cell (addr sp) 1).toNat = sp+8 := by
    rw [cell_nat stack (by decide),addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : sp < 2^64)]
  have reset : Rep (resetHistory s sp) .pairs 0 .nil := by
    apply empty_rep root
    rw [resetHistory,half_write _ root.root.1 root.root.1 0 (by decide),if_pos rfl]
  have keep (q : Word) (off : OffPairs q) :
      u.getMem q = (saveHistory s sp).getMem q := by
    change u.mem _ = _
    rw [m]
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,ptr,Table.rootAt]
    unfold OffPairs at off;omega
  refine ⟨⟨?_,?_⟩,fun q hq => keep q (.inr (by omega)),rep_mem reset m⟩
  · intro q off small
    exact (keep q off).trans (MachineState.getMem_setMem_ne
      (by rw [ne_eq,BitVec.toNat_eq,slot];omega))
  · intro j b k t old
    have rep : Rep (saveHistory s sp) (.seen j b) k t := old.stable (fun q _ hq =>
      MachineState.getMem_setMem_ne (by rw [ne_eq,BitVec.toNat_eq,slot];omega))
    exact rep_mem (rep.otherRoot root trivial (by decide : 0 < 2^16)) m

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)

def historyTemps : List Reg := .x1 :: .x19 :: Unwind.clobbers

structure HistoryAt (s : MachineState) (sp ix base i n : ℕ) : Prop where
  pc : s.pc = (if i < n then 0x422c else 0x4288)
  rsp : s.getReg .x2 = addr sp
  table : s.getReg .x18 = 3288464
  iter : s.getReg .x19 = addr i
  row : s.getReg .x20 = rowAddr ix 0
  owners : s.getReg .x22 = 9385616
  baseMem : s.getMem (rowAddr ix 5) = addr base
  count : s.getMem (rowAddr ix 7) = addr n

structure HistoryCall (s u : MachineState) (i x y : ℕ) : Prop where
  pc : u.pc = 0x4e4c
  link : u.getReg .x1 = 0x4280
  key : u.getReg .x10 = addr (pairInput s x y)
  next : u.getReg .x11 = addr (i+1)
  iter : u.getReg .x19 = addr (i+1)
  regs : RegsPreserved historyTemps s u
  mem : u.mem = s.mem

theorem HistoryAt.call (start : HistoryAt s sp ix base i n) (hi : ix < 1024)
    (lim : base+n ≤ 160000) (hn : n ≤ 15718) (lt : i < n)
    (hx : x < 160000) (hy : y < 160000)
    (raw : s.getMem (addr (childrenAt (base+i))) = Unwind.children x y) :
    ∃ u, Steps signImage s 21 21 u ∧ HistoryCall s u i x y := by
  obtain ⟨a,sa,pa,id,ra,ma⟩ := historyLoad (start.pc.trans (if_pos lt)) start.row
    hi start.baseMem start.table start.iter
  obtain ⟨b,sb,pb,bx,by',rb,mb⟩ := historyKeys pa id (by omega) hx hy
    ((congrFun ma _).trans raw)
  obtain ⟨c,sc,pc,cx,cy,rc,mc⟩ := historyOwners pb
    ((rb _ (by decide)).trans ((ra _ (by decide)).trans start.owners)) bx by' hx hy
  have it := (rc _ (by decide : Reg.x19 ∉ [.x10,.x11])).trans
    ((rb _ (by decide)).trans ((ra _ (by decide)).trans start.iter))
  have small (z : ℕ) : half b (ownerAt z) < 2^16 := (b.getHalfword _).isLt
  obtain ⟨u,su,pu,link,key,next,iter,ru,mu⟩ :=
    historyCall pc cx cy (small _) (small _) it (by omega)
  have m : b.mem = s.mem := mb.trans ma
  have pair : pairInput b x y = pairInput s x y := by
    simp only [pairInput,half,MachineState.getHalfword,MachineState.getMem,m]
  refine ⟨u,((sa.trans sb).trans sc).trans su,pu,link,?_,next,iter,?_,mu.trans (mc.trans m)⟩
  · rw [key];exact congrArg addr pair
  · exact (ra.trans rb (by simp) (by simp) (c:=[.x10,.x11]) |>.trans rc
      (c:=[.x10,.x11]) (by simp) (by simp)).trans ru
      (by simp [historyTemps,Unwind.clobbers]) (by simp [historyTemps,Unwind.clobbers])

structure HistoryEffect (s f : MachineState) (sp : ℕ) : Prop where
  regs : RegsPreserved historyTemps s f
  stack : ∀ q : Word, sp ≤ q.toNat → f.getMem q = s.getMem q
  data : PairMemory s f

theorem HistoryEffect.trans (h : HistoryEffect s u sp) (next : HistoryEffect u f sp) :
    HistoryEffect s f sp :=
  ⟨fun _ off => (next.regs _ off).trans (h.regs _ off),
    fun q hi => (next.stack q hi).trans (h.stack q hi),h.data.trans next.data⟩

theorem HistoryAt.iterate (start : HistoryAt s sp ix base i n) (hi : ix < 1024)
    (lim : base+n ≤ 160000) (hn : n ≤ 15718) (lt : i < n)
    (hx : x < 160000) (hy : y < 160000)
    (raw : s.getMem (addr (childrenAt (base+i))) = Unwind.children x y)
    (area : Unwind.Room sp) (rep : Rep s .pairs i t) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 1146 ∧
      (AVL.lookup t (pairInput s x y) ≠ none → c ≤ 351) ∧ HistoryAt f sp ix base (i+1) n ∧
      Rep f .pairs (i+1) (insert t ⟨pairInput s x y,i+1⟩).tree ∧ HistoryEffect s f sp := by
  obtain ⟨v,sv,call⟩ := start.call hi lim hn lt hx hy raw
  have small : pairInput s x y < 2^64 := by
    have sz (j : ℕ) : half s (ownerAt j) < 2^16 := (s.getHalfword _).isLt
    have := sz x
    have := sz y
    unfold pairInput pairId;omega
  have low := area.extra
  obtain ⟨u,c,steps,cost,fast,out⟩ := lookupPair_call area call.pc
    ((call.regs _ (by decide)).trans start.rsp) call.key call.next small (by omega)
    (rep_mem rep call.mem)
  have back : u.pc = 0x4280 := by rw [out.pc,call.link];rfl
  have earlier : PairMemory s v := (PairMemory.refl s).congr call.mem
  have after := earlier.trans (PairMemory.change area out.array.layout out.writes)
  have kept : RegsPreserved historyTemps s u := call.regs.trans out.kept
    (by simp) (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  obtain ⟨f,sf,pf,rf,mf⟩ := historyTest back ((kept _ (by decide)).trans start.row) hi
    ((out.kept _ (by decide)).trans call.iter)
    ((after.row hi (by decide)).trans start.count) hn (by omega)
  have regs : RegsPreserved historyTemps s f := kept.trans rf (by simp)
    (by simp [historyTemps,Unwind.clobbers])
  have data := after.congr mf
  refine ⟨f,_,(sv.trans steps).trans sf,by omega,fun h => by have := fast h;omega,
    ⟨pf,(regs _ (by decide)).trans start.rsp,(regs _ (by decide)).trans start.table,
      (rf _ (by decide)).trans ((out.kept _ (by decide)).trans call.iter),
      (regs _ (by decide)).trans start.row,(regs _ (by decide)).trans start.owners,
      (data.row hi (by decide)).trans start.baseMem,(data.row hi (by decide)).trans start.count⟩,
    rep_mem out.dictionary mf,regs,?_,data⟩
  intro q up
  exact (congrFun mf q).trans ((out.writes.word out.array.layout q (.inr up)
    (.inr (by omega))).trans (congrFun call.mem q))

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)

/-- At each iteration, the AVL describes the prefix of entries already
processed. The first appearance of a key determines its stored local ID. -/
theorem historyLoop (hi : ix < 1024) (lim : base+es.length ≤ 160000) (hn : es.length ≤ 15718)
    (area : Unwind.Room sp) (bound : R.length ≤ 15718) (k : ℕ)
    (count : i+k = es.length) (start : HistoryAt s sp ix base i es.length)
    (keys : HistoryKeys s base L R es) (rep : Rep s .pairs i t)
    (known : PairIndex t L R (es.take i)) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 1146*k ∧
      HistoryAt f sp ix base es.length es.length ∧ HistoryEffect s f sp ∧
      ∃ pt, PairIndex pt L R es ∧ Rep f .pairs es.length pt := by
  induction k generalizing s i t with
  | zero =>
    have eq : i = es.length := by omega
    subst i
    rw [List.take_length] at known
    exact ⟨s,0,Steps.refl _,by omega,start,⟨RegsPreserved.refl _ _,fun _ _ => rfl,.refl _⟩,
      t,known,rep⟩
  | succ k ih =>
    have lt : i < es.length := by omega
    obtain ⟨ok,x,y,hx,hy,raw,key⟩ := keys i lt
    obtain ⟨u,c,st,cost,_,next,dict,effect⟩ := start.iterate hi lim hn lt hx hy raw area rep
    rw [key] at dict
    have len : (es.take i).length = i := by rw [List.length_take,Nat.min_eq_left lt.le]
    have post := known.push (by rw [len];exact rep.valid) bound ok es[i].2
    rw [len,Prod.mk.eta,←List.take_succ_eq_append_getElem lt] at post
    obtain ⟨f,d,rest,le,final,saved,idx⟩ :=
      ih (by omega) next (effect.data.keys keys lim) dict post
    exact ⟨f,_,st.trans rest,by omega,final,effect.trans saved,idx⟩

def historyScratch : List Reg := .x18 :: .x22 :: historyTemps

structure HistoryOutput (s f : MachineState) (sp : ℕ) (L R : List Node) (es : Entries) : Prop where
  pc : f.pc = 0x4288
  table : f.getReg .x18 = 3288464
  regs : RegsPreserved historyScratch s f
  stack : ∀ q : Word, sp ≤ q.toNat → f.getMem q = (saveHistory s sp).getMem q
  data : PairMemory s f
  pairs : ∃ pt, PairIndex pt L R es ∧ Rep f .pairs es.length pt

theorem HistoryOutput.saved (h : HistoryOutput s f sp L R es) (stack : room (addr sp) 28)
    (area : Unwind.Room sp) : f.getMem (cell (addr sp) 1) = s.getReg .x18 := by
  rw [h.stack _ (by
    have := area.high
    rw [cell_nat stack (by decide),addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : sp < 2^64)]
    omega),saveHistory,MachineState.getMem_setMem_eq]

theorem HistoryOutput.above (h : HistoryOutput s f sp L R es) (stack : room (addr sp) 28)
    (area : Unwind.Room sp) (q : Word) (high : sp+16 ≤ q.toNat) : f.getMem q = s.getMem q := by
  rw [h.stack q (by omega),saveHistory]
  apply MachineState.getMem_setMem_ne
  have := area.high
  rw [ne_eq,BitVec.toNat_eq,cell_nat stack (by decide),addr,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : sp < 2^64)]
  omega

/-- The non-root join rebuilds the pair dictionary from all old entries.
When the history is empty, only the stack save, reset and test are executed. -/
theorem rebuildHistory (hp : s.pc = 0x4204) (fp : s.getReg .x8 = cell (addr sp) 28)
    (rsp : s.getReg .x2 = addr sp) (stack : room (addr sp) 28) (area : Unwind.Room sp)
    (row : s.getReg .x20 = rowAddr ix 0) (hi : ix < 1024)
    (baseMem : s.getMem (rowAddr ix 5) = addr base) (count : s.getMem (rowAddr ix 7) = addr es.length)
    (lim : base+es.length ≤ 160000) (hn : es.length ≤ 15718) (bound : R.length ≤ 15718)
    (keys : HistoryKeys s base L R es) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 10+1146*es.length ∧ HistoryOutput s f sp L R es := by
  obtain ⟨u,st,pc,table,regs,m⟩ := historyBegin hp fp stack area row hi count hn
  have setup := historySetup stack area m
  have rh : RegsPreserved historyScratch s u := regs.mono
    (by simp [prepTemps,historyScratch,historyTemps,Unwind.clobbers])
  by_cases e : es.length = 0
  · rw [if_pos e] at pc
    obtain rfl := List.length_eq_zero_iff.mp e
    exact ⟨u,7,st,by omega,pc,table,rh,setup.stack,setup.low,_,.empty,setup.reset⟩
  · obtain ⟨v,sv,pv,iter,owners,rv,mv⟩ := historyInit (pc.trans (if_neg e))
    have mem := setup.low.congr mv
    have beginAt : HistoryAt v sp ix base 0 es.length :=
      ⟨pv.trans (if_pos (by omega)).symm,
        (rv _ (by decide)).trans ((regs _ (by decide)).trans rsp),
        (rv _ (by decide)).trans table,iter,
        (rv _ (by decide)).trans ((regs _ (by decide)).trans row),owners,
        (mem.row hi (by decide)).trans baseMem,(mem.row hi (by decide)).trans count⟩
    have idx : PairIndex .nil L R (es.take 0) := by rw [List.take_zero];exact .empty
    obtain ⟨f,c,run,cost,last,saved,dict⟩ := historyLoop hi lim hn area bound es.length
      (by omega) beginAt (mem.keys keys lim) (rep_mem setup.reset mv) idx
    refine ⟨f,_,(st.trans sv).trans run,by omega,last.pc.trans (if_neg (by omega)),last.table,
      ?_,?_,mem.trans saved.data,dict⟩
    · exact rh.trans (rv.trans saved.regs (c:=historyScratch)
        (by simp [historyScratch,historyTemps])
        (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        (by simp) (by simp)
    · intro q low
      exact (saved.stack q low).trans ((congrFun mv q).trans (setup.stack q low))


end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory Unwind
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {entry : MachineState} {lt rt tr : Tr} {b : ℕ} {st st₁ st₂ : St}
  {us : List Node} {ws zs : List VT} {q : List (VT × VT)}
open KeyRoot.Search.Init (left right)

/-- What the join needs from a completed child for old lookups. A child's
physical ledger can have grown past its lazy cap, and its links can
have changed, so only the recorded values and their positions are used. -/
def ChildPrefix (entry s : MachineState) (ix : ℕ) (vs : List Node) :=
  ∀ i v, Record entry ix i v → Child s vs i v.val

theorem childPrefix_of_book (row : Data entry pos l tr a st) (ne : a.t ≠ 1)
    (initial : seen st <+: vs) (store : SignerFill.Model.Stored s (Search.Init.base tr a) vs)
    (book : Book s a.t (Search.Init.base tr a) vs) : ChildPrefix entry s a.t vs := by
  intro i v old
  obtain ⟨_,_,_,alloc,_,diff,_,atBase,lo,_,lt,_⟩ := old.current.origin
  have eq := atBase.symm.trans row.base
  have start := (alloc.room diff).last
  obtain ⟨_,_,rep⟩ := book.tree
  have bound := rep.layout.2.2.2.2
  have le := initial.length_le
  rw [BitVec.toNat_eq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
  rw [(row.history ne).count,addr,BitVec.toNat_ofNat] at lt
  have idx : ∃ j, i = Search.Init.base tr a + j ∧ j < (seen st).length :=
    ⟨i - Search.Init.base tr a,by omega,by omega⟩
  obtain ⟨j,rfl,hj⟩ := idx
  have prior := row.stored ne j hj
  have same : v.val = (seen st)[j] :=
    BitVec.eq_of_toNat_eq ((Triple.value old.value).trans (Triple.value prior).symm)
  rw [same,initial.getElem hj]
  exact Child.ofBook store book (Nat.le_trans hj le)

theorem historyKeys_of_children
    (old : Examined entry ix base (.join es st₁ st₂ ws zs q))
    (rows : ∀ i, i < es.length →
      s.getMem (addr (childrenAt (base+i))) = entry.getMem (addr (childrenAt (base+i))))
    (lhs : ChildPrefix entry s (2*ix) L) (rhs : ChildPrefix entry s (2*ix+1) R) :
    HistoryKeys s base L R es := by
  intro i hi
  obtain ⟨x,y,parent,lval,rval⟩ := old i hi
  cases parent with
  | @up _ _ a b _ _ _ _ links left right =>
    have cx := lhs a x left
    have cy := rhs b y right
    rw [lval] at cx
    rw [rval] at cy
    exact ⟨⟨cx.mem,cy.mem⟩,a,b,cx.bound,cy.bound,(rows i hi).trans links,
      Child.tagEq (p:=es[i].1) cx cy⟩

/-- The parent row survives both recursive child calls, including the
links to previously examined child IDs. -/
structure LazyLedger (entry s : MachineState) (ix base : ℕ) (es : Entries) : Prop where
  count : s.getMem (SignerFill.field ix 7) = addr es.length
  stored : SignerFill.Model.Stored s base (es.map Prod.snd)
  book : Book s ix base (es.map Prod.snd)
  links : ∀ i, i < es.length →
    s.getMem (addr (childrenAt (base+i))) = entry.getMem (addr (childrenAt (base+i)))

theorem LazyLedger.initial (row : Data s pos l (.join b cap lt rt) a (.join es st₁ st₂ ws zs q))
    (ne : a.t ≠ 1) : LazyLedger s s a.t (Search.Init.base (.join b cap lt rt) a) es := by
  have count := (row.history ne).count
  simp only [seen,List.length_map] at count
  exact ⟨count,row.stored ne,row.book ne,fun _ _ => rfl⟩

theorem HistoryOutput.ledger (out : HistoryOutput s f sp L R es)
    (old : LazyLedger entry s ix base es) : PairLedger f ix base L R es := by
  obtain ⟨_,_,rep⟩ := old.book.tree
  have lim := rep.layout.2.2.2.2
  have hi := rep.layout.2.2.1
  refine ⟨?_,fun j hj => out.data.value (by omega) (old.stored j hj),out.data.book old.book,out.pairs⟩
  have h := out.data.row hi (j:=7) (by decide)
  rw [row_at] at h
  exact h.trans old.count

theorem PairMemory.static (m : PairMemory s f) (site : SignerFill.Model.Site l tr a)
    (row : SignerFill.Model.Static s pos l tr a) : SignerFill.Model.Static f pos l tr a := by
  have hi := site.high
  have kept (j : ℕ) (hj : j < 14) :
      f.getMem (SignerFill.field a.t j) = s.getMem (SignerFill.field a.t j) := by
    have h := m.row hi hj
    rw [row_at] at h
    exact h
  exact ⟨(kept 0 (by decide)).trans row.cap,(kept 1 (by decide)).trans row.mask,
    row.coord.move hi (fun q lo => m.before q (by omega)),(kept 4 (by decide)).trans row.flag,
    (kept 5 (by decide)).trans row.base,(kept 12 (by decide)).trans row.bid,
    (kept 13 (by decide)).trans row.slots⟩

theorem rebuildLedger (hp : s.pc = 0x4204) (fp : s.getReg .x8 = cell (addr sp) 28)
    (rsp : s.getReg .x2 = addr sp) (stack : room (addr sp) 28) (area : Unwind.Room sp)
    (row : s.getReg .x20 = rowAddr a.t 0) (site : SignerFill.Model.Site l (.join b cap lt rt) a)
    (ne : a.t ≠ 1) (stat : SignerFill.Model.Static s pos l (.join b cap lt rt) a)
    (prior : Data entry pos l (.join b cap lt rt) a (.join es st₁ st₂ ws zs q))
    (old : LazyLedger entry s a.t (Search.Init.base (.join b cap lt rt) a) es)
    (lhs : ChildPrefix entry s (2*a.t) L) (rhs : ChildPrefix entry s (2*a.t+1) R)
    (rightBook : Book s (2*a.t+1) base R) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 10+1146*es.length ∧
      HistoryOutput s f sp L R es ∧ SignerFill.Model.Static f pos l (.join b cap lt rt) a ∧
      PairLedger f a.t (Search.Init.base (.join b cap lt rt) a) L R es := by
  obtain ⟨_,_,rightRep⟩ := rightBook.tree
  obtain ⟨_,_,rep⟩ := old.book.tree
  have layout := rep.layout
  rw [List.length_map] at layout
  have keys := historyKeys_of_children (prior.examined ne) old.links lhs rhs
  obtain ⟨f,c,st,cost,out⟩ := rebuildHistory hp fp rsp stack area row site.high
    (by rw [row_at];exact stat.base) (by rw [row_at];exact old.count)
    layout.2.2.2.2 layout.1 rightRep.layout.1 keys
  exact ⟨f,c,st,cost,out,out.data.static site stat,out.ledger old⟩


end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)

def joinFirstTestCode : List (BitVec 32) := [
  0x060d1e63#32]
shrincs_block joinFirstTestRun := symRun {noAlias := true} joinFirstTestCode 0x4930#64 1
theorem joinFirstTest_at : CodeAt signImage 0x4930#64 joinFirstTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinFirstBoundCode : List (BitVec 32) := [
  0x000a3503#32, 0xf8a672e3#32]
shrincs_block joinFirstBoundRun := symRun {noAlias := true} joinFirstBoundCode 0x49ac#64 2
theorem joinFirstBound_at : CodeAt signImage 0x49ac#64 joinFirstBoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanTestCode : List (BitVec 32) := [
  0x300b0463#32]
shrincs_block joinCleanTestRun := symRun {noAlias := true} joinCleanTestCode 0x4444#64 1
theorem joinCleanTest_at : CodeAt signImage 0x4444#64 joinCleanTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanSetupCode : List (BitVec 32) := [
  0x00090c1b#32, 0x0540006f#32]
shrincs_block joinCleanSetupRun := symRun {noAlias := true} joinCleanSetupCode 0x4448#64 2
theorem joinCleanSetup_at : CodeAt signImage 0x4448#64 joinCleanSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanIndexCode : List (BitVec 32) := [
  0x002b1b13#32, 0x016d8533#32]
shrincs_block joinCleanIndexRun := symRun {noAlias := true} joinCleanIndexCode 0x44a0#64 2
theorem joinCleanIndex_at : CodeAt signImage 0x44a0#64 joinCleanIndexCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanReadCode : List (BitVec 32) := [
  0x00056603#32]
theorem joinCleanRead_at : CodeAt signImage 0x44a8#64 joinCleanReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem joinCleanRead_fetch (s : MachineState) (h : s.pc = 0x44a8) :
    fetch signImage s = some (.base (.LWU .x12 .x10 0)) := by
  rw [CodeAt.fetch_at joinCleanRead_at 0 0x00056603#32 rfl s h];rfl

def joinCleanCheckCode : List (BitVec 32) := [
  0x00100513#32, 0xfaa490e3#32]
shrincs_block joinCleanCheckRun := symRun {noAlias := true} joinCleanCheckCode 0x44ac#64 2
theorem joinCleanCheck_at : CodeAt signImage 0x44ac#64 joinCleanCheckCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanCallCode : List (BitVec 32) := [
  0x0006061b#32, 0x00100693#32, 0x00048513#32, 0x000c0593#32,
  0x00000097#32, 0x6a8080e7#32]
shrincs_block joinCleanCallRun := symRun {noAlias := true} joinCleanCallCode 0x4450#64 6
theorem joinCleanCall_at : CodeAt signImage 0x4450#64 joinCleanCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinFirstIndexCode : List (BitVec 32) := [
  0x002d1d13#32, 0x01ac0533#32]
shrincs_block joinFirstIndexRun := symRun {noAlias := true} joinFirstIndexCode 0x49b4#64 2
theorem joinFirstIndex_at : CodeAt signImage 0x49b4#64 joinFirstIndexCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinFirstReadCode : List (BitVec 32) := [
  0x00052603#32]
theorem joinFirstRead_at : CodeAt signImage 0x49bc#64 joinFirstReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem joinFirstRead_fetch (s : MachineState) (h : s.pc = 0x49bc) :
    fetch signImage s = some (.base (.LW .x12 .x10 0)) := by
  rw [CodeAt.fetch_at joinFirstRead_at 0 0x00052603#32 rfl s h];rfl

def joinOrderCode : List (BitVec 32) := [
  0xfa0c92e3#32]
shrincs_block joinOrderRun := symRun {noAlias := true} joinOrderCode 0x49c0#64 1
theorem joinOrder_at : CodeAt signImage 0x49c0#64 joinOrderCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinOrderACode : List (BitVec 32) := [
  0x000b8593#32, 0xfa5ff06f#32]
shrincs_block joinOrderARun := symRun {noAlias := true} joinOrderACode 0x49c4#64 2
theorem joinOrderA_at : CodeAt signImage 0x49c4#64 joinOrderACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinOrderBCode : List (BitVec 32) := [
  0x00060593#32, 0x000b8613#32]
shrincs_block joinOrderBRun := symRun {noAlias := true} joinOrderBCode 0x4964#64 2
theorem joinOrderB_at : CodeAt signImage 0x4964#64 joinOrderBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinFirstCallCode : List (BitVec 32) := [
  0x0005859b#32, 0x0006061b#32, 0x00100693#32, 0x00048513#32,
  0x00000097#32, 0x18c080e7#32]
shrincs_block joinFirstCallRun := symRun {noAlias := true} joinFirstCallCode 0x496c#64 6
theorem joinFirstCall_at : CodeAt signImage 0x496c#64 joinFirstCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanWriteCode : List (BitVec 32) := [
  0x058a3603#32, 0x00160593#32, 0x04ba3c23#32, 0x01560633#32,
  0x00261613#32, 0x00cd8633#32]
shrincs_block joinCleanWriteRun := symRun {noAlias := true} joinCleanWriteCode 0x4468#64 6
theorem joinCleanWrite_at : CodeAt signImage 0x4468#64 joinCleanWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanStoreCode : List (BitVec 32) := [
  0x00a62023#32]
theorem joinCleanStore_at : CodeAt signImage 0x4480#64 joinCleanStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem joinCleanStore_fetch (s : MachineState) (h : s.pc = 0x4480) :
    fetch signImage s = some (.base (.SW .x12 .x10 0)) := by
  rw [CodeAt.fetch_at joinCleanStore_at 0 0x00a62023#32 rfl s h];rfl

def joinCleanBoundCode : List (BitVec 32) := [
  0x000a3503#32, 0x2ca58263#32]
shrincs_block joinCleanBoundRun := symRun {noAlias := true} joinCleanBoundCode 0x4484#64 2
theorem joinCleanBound_at : CodeAt signImage 0x4484#64 joinCleanBoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanNextCode : List (BitVec 32) := [
  0x00286537#32, 0x18050513#32, 0x01650b33#32]
shrincs_block joinCleanNextRun := symRun {noAlias := true} joinCleanNextCode 0x448c#64 3
theorem joinCleanNext_at : CodeAt signImage 0x448c#64 joinCleanNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinCleanLinkCode : List (BitVec 32) := [
  0x000b6b03#32]
theorem joinCleanLink_at : CodeAt signImage 0x4498#64 joinCleanLinkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem joinCleanLink_fetch (s : MachineState) (h : s.pc = 0x4498) :
    fetch signImage s = some (.base (.LWU .x22 .x22 0)) := by
  rw [CodeAt.fetch_at joinCleanLink_at 0 0x000b6b03#32 rfl s h];rfl

def joinCleanDoneCode : List (BitVec 32) := [
  0x2a0b0863#32]
shrincs_block joinCleanDoneRun := symRun {noAlias := true} joinCleanDoneCode 0x449c#64 1
theorem joinCleanDone_at : CodeAt signImage 0x449c#64 joinCleanDoneCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinFirstWriteCode : List (BitVec 32) := [
  0x050a3583#32, 0x00158613#32, 0x04ca3823#32, 0x01ad8d33#32]
shrincs_block joinFirstWriteRun := symRun {noAlias := true} joinFirstWriteCode 0x4984#64 4
theorem joinFirstWrite_at : CodeAt signImage 0x4984#64 joinFirstWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinFirstLinkCode : List (BitVec 32) := [
  0x000d6d03#32]
theorem joinFirstLink_at : CodeAt signImage 0x4994#64 joinFirstLinkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem joinFirstLink_fetch (s : MachineState) (h : s.pc = 0x4994) :
    fetch signImage s = some (.base (.LWU .x26 .x26 0)) := by
  rw [CodeAt.fetch_at joinFirstLink_at 0 0x000d6d03#32 rfl s h];rfl

def joinFirstPlaceCode : List (BitVec 32) := [
  0x015585b3#32, 0x00259593#32, 0x00bc05b3#32]
shrincs_block joinFirstPlaceRun := symRun {noAlias := true} joinFirstPlaceCode 0x4998#64 3
theorem joinFirstPlace_at : CodeAt signImage 0x4998#64 joinFirstPlaceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def joinFirstStoreCode : List (BitVec 32) := [
  0x00a5a023#32]
theorem joinFirstStore_at : CodeAt signImage 0x49a4#64 joinFirstStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem joinFirstStore_fetch (s : MachineState) (h : s.pc = 0x49a4) :
    fetch signImage s = some (.base (.SW .x11 .x10 0)) := by
  rw [CodeAt.fetch_at joinFirstStore_at 0 0x00a5a023#32 rfl s h];rfl

def joinFirstDoneCode : List (BitVec 32) := [
  0xf80d06e3#32]
shrincs_block joinFirstDoneRun := symRun {noAlias := true} joinFirstDoneCode 0x49a8#64 1
theorem joinFirstDone_at : CodeAt signImage 0x49a8#64 joinFirstDoneCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def nextBase : ℕ := 2646400
theorem nextRoom : room32 nextBase 160000 := by unfold room32;decide

theorem idSigned (hi : i < 160000) : ((addr i).truncate 32).signExtend 64 = addr i := by
  have h : ((addr i).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false h,BitVec.toNat_eq,
    BitVec.toNat_setWidth,BitVec.truncate,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]
  omega

theorem idSign32 (hi : i < 160000) : (BitVec.ofNat 32 i).signExtend 64 = addr i := by
  rw [← trunc_word];exact idSigned hi

theorem idNonzero (hi : i < 160000) : addr i = 0#64 ↔ i = 0 := by
  rw [BitVec.toNat_eq,addr,BitVec.toNat_ofNat,BitVec.toNat_zero];omega

theorem readUnsigned {r d : Reg} {q : Word}
    (hf : fetch signImage s = some (.base (.LWU r d 0))) (ptr : s.getReg d = q)
    (read : s.getWord32 q = BitVec.ofNat 32 i) (ok : accessValid q 4 = true) (hi : i < 160000) :
    Steps signImage s 1 1 ((s.setReg r (addr i)).setPC (s.pc+4#64)) := by
  have ho : ordinaryStep s (.base (.LWU r d 0)) =
      some ((s.setReg r (addr i)).setPC (s.pc+4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 0 = (0 : Word) from rfl,add_zero,ptr,ok,read,child_unsigned hi]
    rfl
  exact Steps.step hf ho (Steps.refl _)

theorem readSigned {r d : Reg} {q : Word}
    (hf : fetch signImage s = some (.base (.LW r d 0))) (ptr : s.getReg d = q)
    (read : s.getWord32 q = BitVec.ofNat 32 i) (ok : accessValid q 4 = true) (hi : i < 160000) :
    Steps signImage s 1 1 ((s.setReg r (addr i)).setPC (s.pc+4#64)) := by
  have ho : ordinaryStep s (.base (.LW r d 0)) =
      some ((s.setReg r (addr i)).setPC (s.pc+4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      show signExtend12 0 = (0 : Word) from rfl,add_zero,ptr,ok,read,idSign32 hi]
    rfl
  exact Steps.step hf ho (Steps.refl _)

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)


structure ResetRange (s u : MachineState) (b n : ℕ) : Prop where
  stable : Stable s u 1891688 2531692
  status : u.getByte 1891688 = s.getByte 1891688
  read : ∀ j, j < 160000 → entry u j = if b ≤ j ∧ j < b+n then 0 else entry s j

def oneClear (s : MachineState) (b : ℕ) := s.setWord32 (ptr32 1891692 b) 0

theorem reset_one {b : ℕ} (s : MachineState) (hb : b < 160000) :
    ResetRange s (oneClear s b) b 1 := by
  refine ⟨?_,dirty_step hb,?_⟩
  · rw [oneClear,key_ptr]
    exact Stable.store room_keys (by omega)
  · intro j hj
    by_cases h : j = b
    · subst j
      rw [if_pos (by omega)]
      exact store32_same _ _ _
    · rw [if_neg (by omega)]
      change (s.setWord32 (ptr32 1891692 b) 0).getWord32 (ptr32 1891692 j) = _
      rw [store32_other _ _ _ _ (by rw [key_nat hb.le];omega)
        (by rw [key_nat hj.le];omega)
        (by rw [ne_eq,BitVec.toNat_eq,key_nat hb.le,key_nat hj.le];omega)]
      rfl

theorem ResetRange.empty (s : MachineState) (b : ℕ) : ResetRange s s b 0 := by
  refine ⟨fun _ _ => rfl,rfl,?_⟩
  intro j _
  rw [if_neg (by omega)]

theorem ResetRange.cons {s v : MachineState} {b n : ℕ}
    (r : ResetRange (oneClear s b) v (b+1) n) (hb : b < 160000) : ResetRange s v b (n+1) := by
  have a := reset_one s hb
  refine ⟨a.stable.trans r.stable,r.status.trans a.status,?_⟩
  intro j hj
  rw [r.read j hj,a.read j hj]
  split_ifs <;> first | rfl | omega

theorem ResetRange.mem {s u v : MachineState} {b n : ℕ}
    (r : ResetRange s u b n) (m : v.mem = u.mem) : ResetRange s v b n := by
  refine ⟨r.stable.trans (stable_mem m),?_,?_⟩
  · rw [MachineState.getByte,mem_same m];exact r.status
  · intro j hj
    rw [SignerFill.entry,MachineState.getWord32,mem_same m];exact r.read j hj

def ClearStep (pc exit : Word) (d c : Reg) :=
  ∀ {s : MachineState} {b n : ℕ}, s.pc = pc → s.getReg d = ptr32 1891692 b →
    s.getReg c = word (n+1) → b+(n+1) ≤ 160000 →
    ∃ v, Steps signImage s 4 4 v ∧ v.pc = (if n = 0 then exit else pc) ∧
      v.getReg d = ptr32 1891692 (b+1) ∧ v.getReg c = word n ∧
      RegsPreserved [.x10,.x11] s v ∧ v.mem = (oneClear s b).mem

theorem clear_range {s : MachineState} {b n : ℕ} {pc exit : Word} {d c : Reg}
    (step : ClearStep pc exit d c)
    (hpc : s.pc = if n = 0 then exit else pc) (dst : s.getReg d = ptr32 1891692 b)
    (count : s.getReg c = word n) (room : b+n ≤ 160000) :
    ∃ v, Steps signImage s (4*n) (4*n) v ∧ v.pc = exit ∧
      RegsPreserved [.x10,.x11] s v ∧ ResetRange s v b n := by
  induction n generalizing s b with
  | zero => exact ⟨s,Steps.refl _,hpc,.refl _ _,.empty _ _⟩
  | succ n ih =>
    obtain ⟨u,su,up,ud,uc,r,mem⟩ := step hpc dst count room
    obtain ⟨v,uv,vp,vr,reset⟩ := ih up ud uc (by omega)
    have pre : ResetRange (oneClear s b) v (b+1) n := by
      refine ⟨(stable_mem mem).trans reset.stable,?_,?_⟩
      · rw [reset.status,MachineState.getByte,mem_same mem];rfl
      · intro j hj
        rw [reset.read _ hj,show entry u j = entry (oneClear s b) j by
          rw [SignerFill.entry,MachineState.getWord32,mem_same mem];rfl]
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨v,su.trans uv,vp,r.trans vr (by decide) (by decide),pre.cons (by omega)⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 3 instructions, 3 ordinary cycles. -/
def jFirstIncCode : List (BitVec 32) := [
  0xfff50513#32, 0x00458593#32, 0xfe051ae3#32]

shrincs_block jFirstIncRun := symRun {noAlias := true} jFirstIncCode 0x42a4#64 3

theorem jFirstInc_at : CodeAt signImage 0x42a4#64 jFirstIncCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jSecondIncCode : List (BitVec 32) := [
  0xfff50513#32, 0x00458593#32, 0xfe051ae3#32]

shrincs_block jSecondIncRun := symRun {noAlias := true} jSecondIncCode 0x42d4#64 3

theorem jSecondInc_at : CodeAt signImage 0x42d4#64 jSecondIncCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jUniqueIncCode : List (BitVec 32) := [
  0xfff58593#32, 0x00450513#32, 0xfe059ae3#32]

shrincs_block jUniqueIncRun := symRun {noAlias := true} jUniqueIncCode 0x430c#64 3

theorem jUniqueInc_at : CodeAt signImage 0x430c#64 jUniqueIncCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def jFirstCode : List (BitVec 32) := [
  0x0005a023#32]

theorem jFirst_at : CodeAt signImage 0x42a0#64 jFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jSecondCode : List (BitVec 32) := [
  0x0005a023#32]

theorem jSecond_at : CodeAt signImage 0x42d0#64 jSecondCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jUniqueCode : List (BitVec 32) := [
  0x00052023#32]

theorem jUnique_at : CodeAt signImage 0x4308#64 jUniqueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem clearFirst : ClearStep 0x42a0 0x42b0 .x11 .x10 := by
  intro s b n pc dst count room
  have hf : fetch signImage s = some (.base (.SW .x11 .x0 0)) :=
    CodeAt.fetch_at jFirst_at 0 0x0005a023#32 rfl s pc
  let w := (oneClear s b).setPC 0x42a4
  have hw : Steps signImage s 1 1 w := by
    have st := sw_zero hf dst (by rw [key_ptr];exact ptr32_valid room_keys (by omega))
    rw [pc] at st
    exact st
  have hv := symRun_sound jFirstIncRun jFirstInc_at w rfl (by trivial)
  have cnt : w.getReg .x10 + 18446744073709551615#64 = word n := by
    rw [show w.getReg .x10 = _ from count,word_back]
  have zero : word n = 0#64 ↔ n = 0 := by
    rw [word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have reg : RegsPreserved [.x10,.x11] w (jFirstIncRun.res.toState w) :=
    SymState.regsPreserved rfl w _
  refine ⟨_,hw.trans hv,?_,?_,cnt,fun r hr => reg r hr,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,jFirstIncRun.res,E.eval,BinOp.eval,CmpOp.eval,
      cnt,bne_iff_ne,ne_eq,zero]
    by_cases e : n = 0 <;> simp only [e,not_true_eq_false,if_true,if_false,not_false_eq_true] <;> rfl
  · change s.getReg .x11 + 4#64 = _
    rw [dst,ptr32_next]

theorem clearSecond : ClearStep 0x42d0 0x42e0 .x11 .x10 := by
  intro s b n pc dst count room
  have hf : fetch signImage s = some (.base (.SW .x11 .x0 0)) :=
    CodeAt.fetch_at jSecond_at 0 0x0005a023#32 rfl s pc
  let w := (oneClear s b).setPC 0x42d4
  have hw : Steps signImage s 1 1 w := by
    have st := sw_zero hf dst (by rw [key_ptr];exact ptr32_valid room_keys (by omega))
    rw [pc] at st
    exact st
  have hv := symRun_sound jSecondIncRun jSecondInc_at w rfl (by trivial)
  have cnt : w.getReg .x10 + 18446744073709551615#64 = word n := by
    rw [show w.getReg .x10 = _ from count,word_back]
  have zero : word n = 0#64 ↔ n = 0 := by
    rw [word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have reg : RegsPreserved [.x10,.x11] w (jSecondIncRun.res.toState w) :=
    SymState.regsPreserved rfl w _
  refine ⟨_,hw.trans hv,?_,?_,cnt,fun r hr => reg r hr,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,jSecondIncRun.res,E.eval,BinOp.eval,CmpOp.eval,
      cnt,bne_iff_ne,ne_eq,zero]
    by_cases e : n = 0 <;> simp only [e,not_true_eq_false,if_true,if_false,not_false_eq_true] <;> rfl
  · change s.getReg .x11 + 4#64 = _
    rw [dst,ptr32_next]

theorem clearUnique : ClearStep 0x4308 0x4318 .x10 .x11 := by
  intro s b n pc dst count room
  have hf : fetch signImage s = some (.base (.SW .x10 .x0 0)) :=
    CodeAt.fetch_at jUnique_at 0 0x00052023#32 rfl s pc
  let w := (oneClear s b).setPC 0x430c
  have hw : Steps signImage s 1 1 w := by
    have st := sw_zero hf dst (by rw [key_ptr];exact ptr32_valid room_keys (by omega))
    rw [pc] at st
    exact st
  have hv := symRun_sound jUniqueIncRun jUniqueInc_at w rfl (by trivial)
  have cnt : w.getReg .x11 + 18446744073709551615#64 = word n := by
    rw [show w.getReg .x11 = _ from count,word_back]
  have zero : word n = 0#64 ↔ n = 0 := by
    rw [word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have reg : RegsPreserved [.x10,.x11] w (jUniqueIncRun.res.toState w) :=
    SymState.regsPreserved rfl w _
  refine ⟨_,hw.trans hv,?_,?_,cnt,fun r hr => reg r hr,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,jUniqueIncRun.res,E.eval,BinOp.eval,CmpOp.eval,
      cnt,bne_iff_ne,ne_eq,zero]
    by_cases e : n = 0 <;> simp only [e,not_true_eq_false,if_true,if_false,not_false_eq_true] <;> rfl
  · change s.getReg .x10 + 4#64 = _
    rw [dst,ptr32_next]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 3 instructions, 3 ordinary cycles. -/
def jLCountCode : List (BitVec 32) := [
  0xf3043603#32, 0x06863503#32, 0x02050063#32]

shrincs_block jLCountRun := symRun {noAlias := true} jLCountCode 0x4288#64 3

theorem jLCount_at : CodeAt signImage 0x4288#64 jLCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jLPtrCode : List (BitVec 32) := [
  0x06063583#32, 0x00259593#32, 0x00bd05b3#32]

shrincs_block jLPtrRun := symRun {noAlias := true} jLPtrCode 0x4294#64 3

theorem jLPtr_at : CodeAt signImage 0x4294#64 jLPtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure BucketRow (s : MachineState) (t b n : ℕ) : Prop where
  high : t < 1024
  pos : 0 < n
  limit : b+n ≤ 160000
  base : s.getMem (rowAddr t 12) = word b
  size : s.getMem (rowAddr t 13) = word n

variable {s u v : MachineState} {p : Word} {t b n : ℕ}

theorem BucketRow.ne (h : BucketRow s t b n) : word n ≠ 0#64 := by
  have := h.limit
  have := h.pos
  rw [ne_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem BucketRow.move (h : BucketRow s t b n) (mem : Stable s u 1891688 2531692) :
    BucketRow u t b n := by
  refine ⟨h.high,h.pos,h.limit,?_,?_⟩
  · exact (mem _ (.inr (by rw [row_nat h.high (by decide : 12 < 14)];omega))).trans h.base
  · exact (mem _ (.inr (by rw [row_nat h.high (by decide : 13 < 14)];omega))).trans h.size

theorem ResetRange.prev (h : ResetRange u v b n) (mem : u.mem = s.mem) : ResetRange s v b n := by
  refine ⟨(stable_mem mem).trans h.stable,?_,?_⟩
  · rw [h.status,MachineState.getByte,mem_same mem];rfl
  · intro j hj
    rw [h.read _ hj,show SignerFill.entry u j = SignerFill.entry s j by
      rw [SignerFill.entry,MachineState.getWord32,mem_same mem];rfl]

theorem slot2 (p : Word) : cell p 28 + 18446744073709551408#64 = cell p 2 := by
  rw [cell,add_assoc];rfl

theorem slot1 (p : Word) : cell p 28 + 18446744073709551400#64 = cell p 1 := by
  rw [cell,add_assoc];rfl

theorem first_count_read (pc : s.pc = 0x4288) (fp : s.getReg .x8 = cell p 28) (r : room p 28)
    (ptr : s.getMem (cell p 2) = rowAddr t 0) (h : BucketRow s t b n) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x4294 ∧ u.getReg .x12 = rowAddr t 0 ∧
      u.getReg .x10 = word n ∧ RegsPreserved [.x10,.x12] s u ∧ u.mem = s.mem := by
  have rd : s.getMem (s.getReg .x8 + 18446744073709551408#64) = rowAddr t 0 := by
    rw [fp,slot2,ptr]
  have off : rowAddr t 0 + 104#64 = rowAddr t 13 := row_offset t 13
  have ho : jLCountRun.res.obligs s := by
    simp only [Result.obligs,jLCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
       off,fp,slot2,ptr]
    exact ⟨row_valid h.high (by decide),cell_valid r (by decide)⟩
  have load : s.getMem (s.getMem (s.getReg .x8 + 18446744073709551408#64) + 104#64) = word n := by
    rw [rd,off,h.size]
  refine ⟨_,symRun_sound jLCountRun jLCount_at s pc ho,?_,rd,load,
    SymState.regsPreserved (st:=jLCountRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,jLCountRun.res,E.eval,BinOp.eval,CmpOp.eval,
    load,beq_iff_eq,if_neg h.ne]
  rfl

theorem first_ptr (pc : s.pc = 0x4294) (row : s.getReg .x12 = rowAddr t 0)
    (keys : s.getReg .x26 = 1891692) (h : BucketRow s t b n) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x42a0 ∧ u.getReg .x11 = ptr32 1891692 b ∧
      RegsPreserved [.x11] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 96#64 = rowAddr t 12 := row_offset t 12
  have ho : jLPtrRun.res.obligs s := by
    simp only [Result.obligs,jLPtrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,off]
    exact row_valid h.high (by decide)
  refine ⟨_,symRun_sound jLPtrRun jLPtr_at s pc ho,rfl,?_,
    SymState.regsPreserved (st:=jLPtrRun.res.st) rfl _ _,rfl⟩
  change s.getReg .x26 + (s.getMem (s.getReg .x12 + 96#64) <<< 2) = _
  rw [keys,row,off,h.base,add_comm]
  exact ptr_word 1891692 b

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 5 instructions, 5 ordinary cycles. -/
def jRCountCode : List (BitVec 32) := [
  0x068bb503#32, 0x0026a837#32, 0x17880813#32, 0xf2843883#32, 0x02050063#32]

shrincs_block jRCountRun := symRun {noAlias := true} jRCountCode 0x42b0#64 5

theorem jRCount_at : CodeAt signImage 0x42b0#64 jRCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jRPtrCode : List (BitVec 32) := [
  0x060bb583#32, 0x00259593#32, 0x00bd05b3#32]

shrincs_block jRPtrRun := symRun {noAlias := true} jRPtrCode 0x42c4#64 3

theorem jRPtr_at : CodeAt signImage 0x42c4#64 jRPtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def jUCountCode : List (BitVec 32) := [
  0x068bb683#32, 0x02068263#32]

shrincs_block jUCountRun := symRun {noAlias := true} jUCountCode 0x42f0#64 2

theorem jUCount_at : CodeAt signImage 0x42f0#64 jUCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def jUPtrCode : List (BitVec 32) := [
  0x060bb503#32, 0x00251513#32, 0x00ad0533#32, 0x00068593#32]

shrincs_block jUPtrRun := symRun {noAlias := true} jUPtrCode 0x42f8#64 4

theorem jUPtr_at : CodeAt signImage 0x42f8#64 jUPtrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


variable {s : MachineState} {p : Word} {t b n : ℕ}

theorem second_count_read (pc : s.pc = 0x42b0) (fp : s.getReg .x8 = cell p 28) (r : room p 28)
    (row : s.getReg .x23 = rowAddr t 0) (h : BucketRow s t b n) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = 0x42c4 ∧ u.getReg .x10 = word n ∧
      u.getReg .x16 = 2531704 ∧ u.getReg .x17 = s.getMem (cell p 1) ∧
      RegsPreserved [.x10,.x16,.x17] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 104#64 = rowAddr t 13 := row_offset t 13
  have ho : jRCountRun.res.obligs s := by
    simp only [Result.obligs,jRCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off,fp,slot1,row]
    exact ⟨cell_valid r (by decide),row_valid h.high (by decide)⟩
  have load : s.getMem (s.getReg .x23 + 104#64) = word n := by rw [row,off,h.size]
  refine ⟨_,symRun_sound jRCountRun jRCount_at s pc ho,?_,load,rfl,?_,
    SymState.regsPreserved (st:=jRCountRun.res.st) rfl _ _,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,jRCountRun.res,E.eval,BinOp.eval,CmpOp.eval,
      load,beq_iff_eq,if_neg h.ne]
    rfl
  · change s.getMem (s.getReg .x8 + 18446744073709551400#64) = _
    rw [fp,slot1]

theorem second_ptr (pc : s.pc = 0x42c4) (row : s.getReg .x23 = rowAddr t 0)
    (keys : s.getReg .x26 = 1891692) (h : BucketRow s t b n) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x42d0 ∧ u.getReg .x11 = ptr32 1891692 b ∧
      RegsPreserved [.x11] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 96#64 = rowAddr t 12 := row_offset t 12
  have ho : jRPtrRun.res.obligs s := by
    simp only [Result.obligs,jRPtrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,off]
    exact row_valid h.high (by decide)
  refine ⟨_,symRun_sound jRPtrRun jRPtr_at s pc ho,rfl,?_,
    SymState.regsPreserved (st:=jRPtrRun.res.st) rfl _ _,rfl⟩
  change s.getReg .x26 + (s.getMem (s.getReg .x23 + 96#64) <<< 2) = _
  rw [keys,row,off,h.base,add_comm]
  exact ptr_word 1891692 b


theorem unique_count_read (pc : s.pc = 0x42f0) (row : s.getReg .x23 = rowAddr t 0)
    (h : BucketRow s t b n) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x42f8 ∧ u.getReg .x13 = word n ∧
      RegsPreserved [.x13] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 104#64 = rowAddr t 13 := row_offset t 13
  have ho : jUCountRun.res.obligs s := by
    simp only [Result.obligs,jUCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,off]
    exact row_valid h.high (by decide)
  have load : s.getMem (s.getReg .x23 + 104#64) = word n := by rw [row,off,h.size]
  refine ⟨_,symRun_sound jUCountRun jUCount_at s pc ho,?_,load,
    SymState.regsPreserved (st:=jUCountRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,jUCountRun.res,E.eval,BinOp.eval,CmpOp.eval,
    load,beq_iff_eq,if_neg h.ne]
  rfl

theorem unique_ptr (pc : s.pc = 0x42f8) (row : s.getReg .x23 = rowAddr t 0)
    (keys : s.getReg .x26 = 1891692) (h : BucketRow s t b n) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x4308 ∧ u.getReg .x10 = ptr32 1891692 b ∧
      u.getReg .x11 = s.getReg .x13 ∧ RegsPreserved [.x10,.x11] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 96#64 = rowAddr t 12 := row_offset t 12
  have ho : jUPtrRun.res.obligs s := by
    simp only [Result.obligs,jUPtrRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,off]
    exact row_valid h.high (by decide)
  refine ⟨_,symRun_sound jUPtrRun jUPtr_at s pc ho,rfl,?_,rfl,
    SymState.regsPreserved (st:=jUPtrRun.res.st) rfl _ _,rfl⟩
  change s.getReg .x26 + (s.getMem (s.getReg .x23 + 96#64) <<< 2) = _
  rw [keys,row,off,h.base,add_comm]
  exact ptr_word 1891692 b


end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)


variable {s : MachineState} {p : Word} {t b n : ℕ}

theorem erase_left (pc : s.pc = 0x4288) (fp : s.getReg .x8 = cell p 28) (r : room p 28)
    (ptr : s.getMem (cell p 2) = rowAddr t 0) (h : BucketRow s t b n)
    (keys : s.getReg .x26 = 1891692) :
    ∃ v, Steps signImage s (6+4*n) (6+4*n) v ∧ v.pc = 0x42b0 ∧
      v.getReg .x12 = rowAddr t 0 ∧ RegsPreserved [.x10,.x11,.x12] s v ∧ ResetRange s v b n := by
  obtain ⟨u,su,pcu,row,sz,r1,m1⟩ := first_count_read pc fp r ptr h
  obtain ⟨w,uw,pcw,dst,r2,m2⟩ := first_ptr pcu row ((r1 _ (by decide)).trans keys)
    (h.move (stable_mem m1))
  have cnt := (r2 _ (by decide)).trans sz
  obtain ⟨v,wv,pv,r3,reset⟩ := clear_range clearFirst (n:=n) (by rw [if_neg h.pos.ne'];exact pcw)
    dst cnt h.limit
  have rg := r1.trans r2 (c:=[.x10,.x11,.x12]) (by decide) (by decide)
  exact ⟨v,(su.trans uw).trans wv,pv,(r3 _ (by decide)).trans ((r2 _ (by decide)).trans row),
    rg.trans r3 (by decide) (by decide),reset.prev (m2.trans m1)⟩

theorem erase_right (pc : s.pc = 0x42b0) (fp : s.getReg .x8 = cell p 28) (r : room p 28)
    (row : s.getReg .x23 = rowAddr t 0) (h : BucketRow s t b n)
    (keys : s.getReg .x26 = 1891692) :
    ∃ v, Steps signImage s (8+4*n) (8+4*n) v ∧ v.pc = 0x42e0 ∧
      v.getReg .x16 = 2531704 ∧ v.getReg .x17 = s.getMem (cell p 1) ∧
      RegsPreserved [.x10,.x11,.x16,.x17] s v ∧ ResetRange s v b n := by
  obtain ⟨u,su,pcu,sz,table,ix,r1,m1⟩ := second_count_read pc fp r row h
  obtain ⟨w,uw,pcw,dst,r2,m2⟩ := second_ptr pcu ((r1 _ (by decide)).trans row)
    ((r1 _ (by decide)).trans keys) (h.move (stable_mem m1))
  have cnt := (r2 _ (by decide)).trans sz
  obtain ⟨v,wv,pv,r3,reset⟩ := clear_range clearSecond (n:=n) (by rw [if_neg h.pos.ne'];exact pcw)
    dst cnt h.limit
  have rg := r1.trans r2 (c:=[.x10,.x11,.x16,.x17]) (by decide) (by decide)
  have rt := r2.trans r3 (c:=[.x10,.x11]) (by decide) (by decide)
  exact ⟨v,(su.trans uw).trans wv,pv,(rt _ (by decide)).trans table,(rt _ (by decide)).trans ix,
    rg.trans r3 (by decide) (by decide),reset.prev (m2.trans m1)⟩

theorem erase_clean (pc : s.pc = 0x42f0) (row : s.getReg .x23 = rowAddr t 0)
    (h : BucketRow s t b n) (keys : s.getReg .x26 = 1891692) :
    ∃ v, Steps signImage s (6+4*n) (6+4*n) v ∧ v.pc = 0x4318 ∧
      v.getReg .x13 = word n ∧ RegsPreserved [.x10,.x11,.x13] s v ∧ ResetRange s v b n := by
  obtain ⟨u,su,pcu,sz,r1,m1⟩ := unique_count_read pc row h
  obtain ⟨w,uw,pcw,dst,cnt,r2,m2⟩ := unique_ptr pcu ((r1 _ (by decide)).trans row)
    ((r1 _ (by decide)).trans keys) (h.move (stable_mem m1))
  obtain ⟨v,wv,pv,r3,reset⟩ := clear_range clearUnique (n:=n) (by rw [if_neg h.pos.ne'];exact pcw)
    dst (cnt.trans sz) h.limit
  have rg := r1.trans r2 (c:=[.x10,.x11,.x13]) (by decide) (by decide)
  exact ⟨v,(su.trans uw).trans wv,pv,(r3 _ (by decide)).trans ((r2 _ (by decide)).trans sz),
    rg.trans r3 (by decide) (by decide),reset.prev (m2.trans m1)⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)


/-- A zero-extended 32-bit decrement in the batch loops is followed by a 32-bit mask. -/
def bucketIndex (n start : ℕ) (v : Word) :=
  (((word n + 4294967295#64) &&& v) + word start) &&& 4294967295#64

theorem bucket_index {start n : ℕ} (pos : 0 < n) (room : start+n ≤ 160000) (v : Word) :
    bucketIndex n start v = SignerFill.slotWord (word n) (word start) v := by
  have r := SignerFill.slotBounds (value:=v) pos room
  have trunc : ((word n + 4294967295#64).toNat % 2^32) = n-1 := by
    rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have lo : (word start).toNat = start := by rw [word,BitVec.toNat_ofNat];omega
  have band : (n-1) &&& v.toNat < 160000 := by have : (n-1) &&& v.toNat ≤ n-1 := Nat.and_le_left;omega
  have small : (n-1) &&& v.toNat % 2^32 = (n-1) &&& v.toNat := by
    have e := Nat.and_mod_two_pow (a:=n-1) (b:=v.toNat) (n:=32)
    rw [Nat.mod_eq_of_lt (by omega : (n-1) &&& v.toNat < 2^32),
        Nat.mod_eq_of_lt (by omega : n-1 < 2^32)] at e
    exact e.symm
  rw [BitVec.toNat_eq,bucketIndex,BitVec.toNat_and,show (4294967295#64).toNat = 2^32-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_add,BitVec.toNat_and,
    Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^32 ∣ 2^64),
    Nat.add_mod,Nat.and_mod_two_pow,trunc,small,lo]
  exact (show _ = ((n-1) &&& v.toNat)+start by omega).trans r.1.symm

theorem index_value {s : MachineState} {i b start : ℕ} {x : Node}
    (h : SignerInsert.Value s i x) (hb : b ≤ 10) (room : start+2^b ≤ 160000) :
    bucketIndex (2^b) start (s.getMem (addr (valueAt i))) = word (start+x.toNat % 2^b) := by
  rw [bucket_index (Nat.two_pow_pos _) room]
  apply BitVec.eq_of_toNat_eq
  have r := SignerFill.slotBounds (value:=s.getMem (addr (valueAt i))) (Nat.two_pow_pos b) room
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,
    ← SignerFill.Geometry.storedMod h (by omega),Nat.add_comm] at r
  conv_rhs => unfold word
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toNat (Nat.two_pow_pos b);omega)]
  exact r.1

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 5 instructions, 5 ordinary cycles. -/
def jUTestCode : List (BitVec 32) := [
  0x058bb703#32, 0xf3043983#32, 0x00323f37#32, 0xd90f0f13#32, 0x0a070a63#32]

shrincs_block jUTestRun := symRun {noAlias := true} jUTestCode 0x4318#64 5

theorem jUTest_at : CodeAt signImage 0x4318#64 jUTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def jUSetupCode : List (BitVec 32) := [
  0x028bb583#32, 0xfff00513#32, 0x02055513#32, 0x0015d593#32, 0x060bb603#32,
  0x00a686b3#32, 0x00b70733#32, 0x00bcb7b7#32, 0x13078793#32, 0x00a63837#32,
  0x99880813#32, 0x002868b7#32, 0x18088893#32, 0x00058293#32, 0x0240006f#32]

shrincs_block jUSetupRun := symRun {noAlias := true} jUSetupCode 0x432c#64 15

theorem jUSetup_at : CodeAt signImage 0x432c#64 jUSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}

theorem clean_test (pc : s.pc = 0x4318) (fp : s.getReg .x8 = cell p 28) (r : room p 28)
    (row : s.getReg .x23 = rowAddr t 0) (ht : t < 1024)
    (cc : s.getMem (rowAddr t 11) = word count) (hc : count ≤ 7859) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if count = 0 then 0x43dc else 0x432c) ∧
      u.getReg .x14 = word count ∧ u.getReg .x19 = s.getMem (cell p 2) ∧
      u.getReg .x30 = 3288464 ∧ RegsPreserved [.x14,.x19,.x30] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 88#64 = rowAddr t 11 := row_offset t 11
  have ho : jUTestRun.res.obligs s := by
    simp only [Result.obligs,jUTestRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off,fp,slot2,row]
    exact ⟨cell_valid r (by decide),row_valid ht (by decide)⟩
  have load : s.getMem (s.getReg .x23 + 88#64) = word count := by rw [row,off,cc]
  refine ⟨_,symRun_sound jUTestRun jUTest_at s pc ho,?_,load,?_,rfl,
    SymState.regsPreserved (st:=jUTestRun.res.st) rfl _ _,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,jUTestRun.res,E.eval,BinOp.eval,CmpOp.eval,
      load,beq_iff_eq,word_eq_zero (show count < 65536 by omega)]
    split <;> rfl
  · change s.getMem (s.getReg .x8 + 18446744073709551408#64) = _
    rw [fp,slot2]

structure PushRegs (s : MachineState) (start n i stop : ℕ) : Prop where
  id : s.getReg .x5 = word i
  mask : s.getReg .x10 = 4294967295
  idx : s.getReg .x11 = word i
  startReg : s.getReg .x12 = word start
  slots : s.getReg .x13 = word n + 4294967295#64
  bound : s.getReg .x14 = word stop
  ids : s.getReg .x15 = word cleanBase
  tails : s.getReg .x16 = 10889624
  next : s.getReg .x17 = 2646400
  keys : s.getReg .x26 = 1891692
  vals : s.getReg .x30 = 3288464

theorem clean_setup (pc : s.pc = 0x432c) (row : s.getReg .x23 = rowAddr t 0)
    (h : BucketRow s t start n) (base : s.getMem (rowAddr t 5) = word lo)
    (hl : lo ≤ 160000) (cc : s.getReg .x14 = word count) (slots : s.getReg .x13 = word n)
    (keys : s.getReg .x26 = 1891692) (vals : s.getReg .x30 = 3288464) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = 0x4388 ∧ PushRegs u start n (lo/2) (lo/2+count) ∧
      RegsPreserved [.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17] s u ∧ u.mem = s.mem := by
  have off : rowAddr t 0 + 40#64 = rowAddr t 5 := row_offset t 5
  have off' : rowAddr t 0 + 96#64 = rowAddr t 12 := row_offset t 12
  have ho : jUSetupRun.res.obligs s := by
    simp only [Result.obligs,jUSetupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off,off',row]
    exact ⟨row_valid h.high (by decide),row_valid h.high (by decide)⟩
  have a : s.getMem (s.getReg .x23 + 40#64) >>> 1 = word (lo/2) := by
    rw [row,off,base,BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have d : s.getMem (s.getReg .x23 + 96#64) = word start := by rw [row,off',h.base]
  refine ⟨_,symRun_sound jUSetupRun jUSetup_at s pc ho,rfl,⟨a,rfl,a,d,?_,?_,rfl,rfl,rfl,keys,vals⟩,
    SymState.regsPreserved (st:=jUSetupRun.res.st) rfl _ _,rfl⟩
  · exact congrArg (· + 4294967295#64) slots
  · change s.getReg .x14 + (s.getMem (s.getReg .x23 + 40#64) >>> 1) = _
    rw [cc,a,add_word,Nat.add_comm]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 3 instructions, 3 ordinary cycles. -/
def jUAddrCode : List (BitVec 32) := [
  0x00a2f333#32, 0x00231313#32, 0x006783b3#32]

shrincs_block jUAddrRun := symRun {noAlias := true} jUAddrCode 0x4388#64 3

theorem jUAddr_at : CodeAt signImage 0x4388#64 jUAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def jUValueCode : List (BitVec 32) := [
  0x00339e13#32, 0x00539393#32, 0x41c383b3#32, 0x007f03b3#32, 0x0003b383#32,
  0x0076f3b3#32, 0x00c383b3#32, 0x00a3f3b3#32, 0x00239393#32, 0x007d0e33#32]

shrincs_block jUValueRun := symRun {noAlias := true} jUValueCode 0x4398#64 10

theorem jUValue_at : CodeAt signImage 0x4398#64 jUValueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def jUIdCode : List (BitVec 32) := [
  0x0003e383#32]

theorem jUId_at : CodeAt signImage 0x4394#64 jUIdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jUHeadCode : List (BitVec 32) := [
  0x000e2e83#32]

theorem jUHead_at : CodeAt signImage 0x43c0#64 jUHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jUTailCode : List (BitVec 32) := [
  0x000e6e03#32]

theorem jUTail_at : CodeAt signImage 0x43cc#64 jUTailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}

theorem clean_index (pc : s.pc = 0x4388) (rs : PushRegs s start (2^b) i count)
    (hi : i < 86000) (read : s.getWord32 (ptr32 cleanBase i) = BitVec.ofNat 32 g)
    (hg : g < 160000) (val : SignerInsert.Value s g x)
    (hb : b ≤ 10) (room : start+2^b ≤ 160000) (eq : k = start+x.toNat % 2^b) :
    ∃ u, Steps signImage s 14 14 u ∧ u.pc = 0x43c0 ∧ u.getReg .x6 = addr (4*i) ∧
      u.getReg .x7 = addr (4*k) ∧ u.getReg .x28 = key k ∧
      RegsPreserved [.x6,.x7,.x28] s u ∧ u.mem = s.mem := by
  have hk : k < 160000 := by have := Nat.mod_lt x.toNat (Nat.two_pow_pos b);omega
  let v := jUAddrRun.res.toState s
  have vs := symRun_sound jUAddrRun jUAddr_at s pc (by trivial)
  have ptr : v.getReg .x7 = ptr32 cleanBase i := by
    change s.getReg .x15 + ((s.getReg .x5 &&& s.getReg .x10) <<< 2) = _
    rw [rs.ids,rs.id,rs.mask,mask_id (by omega),add_comm,ptr_word]
  have hf : fetch signImage v = some (.base (.LWU .x7 .x7 0)) :=
    CodeAt.fetch_at jUId_at 0 0x0003e383#32 rfl v rfl
  have sw := readUnsigned hf ptr read (ptr32_valid cleanRoom hi) hg
  let w := (v.setReg .x7 (addr g)).setPC (v.pc+4#64)
  have lo : w.getReg .x30 + ((w.getReg .x7 <<< 5) - (w.getReg .x7 <<< 3)) = addr (valueAt g) := by
    rw [show w.getReg .x7 = word g from rfl,show w.getReg .x30 = _ from rs.vals]
    exact low_addr hg
  have ho : jUValueRun.res.obligs w := by
    simp only [Result.obligs,jUValueRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (w.getReg .x30 + ((w.getReg .x7 <<< 5) - (w.getReg .x7 <<< 3)) + (0:Word)) 8 = true
    rw [add_zero,lo,← PathRead.stored_at hg]
    exact (PathRead.node_read hg val).room
  let u := jUValueRun.res.toState w
  have idx : u.getReg .x7 = addr (4*k) := by
    change ((((w.getReg .x13 &&& w.getMem (w.getReg .x30 + ((w.getReg .x7 <<< 5) -
      (w.getReg .x7 <<< 3)))) + w.getReg .x12) &&& w.getReg .x10) <<< 2) = _
    rw [lo,show w.getReg .x13 = _ from rs.slots,show w.getReg .x12 = _ from rs.startReg,
      show w.getReg .x10 = _ from rs.mask]
    change (bucketIndex (2^b) start (s.getMem (addr (valueAt g))) <<< 2) = _
    rw [index_value val hb room,← eq]
    exact shift4addr hk
  have r1 : RegsPreserved [.x6,.x7,.x28] s v := SymState.regsPreserved rfl _ _
  have r2 : RegsPreserved [.x6,.x7,.x28] v w :=
    setReg_regsPreserved (clob:=[.x6,.x7,.x28]) (rd:=.x7) (by decide) v (addr g)
  have r3 : RegsPreserved [.x6,.x7,.x28] w u := SymState.regsPreserved rfl _ _
  refine ⟨u,(vs.trans sw).trans (symRun_sound jUValueRun jUValue_at w rfl ho),rfl,?_,idx,?_,
    (r1.trans r2 (c:=[.x6,.x7,.x28]) (by decide) (by decide)).trans r3 (by decide) (by decide),rfl⟩
  · change ((s.getReg .x5 &&& s.getReg .x10) <<< 2) = _
    rw [rs.id,rs.mask,mask_id (by omega)]
    exact shift4addr (by omega)
  · change s.getReg .x26 + u.getReg .x7 = _
    rw [rs.keys,idx];exact Walk.plus keysBase (4*k)

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 1 instructions, 1 ordinary cycles. -/
def jUBranchCode : List (BitVec 32) := [
  0xfa0e82e3#32]

shrincs_block jUBranchRun := symRun {noAlias := true} jUBranchCode 0x43c4#64 1

theorem jUBranch_at : CodeAt signImage 0x43c4#64 jUBranchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jUTargetCode : List (BitVec 32) := [
  0x00780e33#32]

shrincs_block jUTargetRun := symRun {noAlias := true} jUTargetCode 0x43c8#64 1

theorem jUTarget_at : CodeAt signImage 0x43c8#64 jUTargetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jULinkCode : List (BitVec 32) := [
  0x002e1e13#32, 0x01c88e33#32, 0xf91ff06f#32]

shrincs_block jULinkRun := symRun {noAlias := true} jULinkCode 0x43d0#64 3

theorem jULink_at : CodeAt signImage 0x43d0#64 jULinkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}

theorem clean_dest (pc : s.pc = 0x43c0) (off : s.getReg .x7 = addr (4*k))
    (keyAt : s.getReg .x28 = key k) (tails : s.getReg .x16 = 10889624)
    (next : s.getReg .x17 = 2646400) (hk : k < 160000)
    (ht : BoundedTail s k) (he : (entry s k).toNat < 160000) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 7 ∧ u.pc = 0x4368 ∧ u.getReg .x28 = dest s k ∧
      RegsPreserved [.x28,.x29] s u ∧ u.mem = s.mem := by
  have hf : fetch signImage s = some (.base (.LW .x29 .x28 0)) :=
    CodeAt.fetch_at jUHead_at 0 0x000e2e83#32 rfl s pc
  have read : s.getWord32 (key k) = BitVec.ofNat 32 (entry s k).toNat :=
    by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl
  have sw := readSigned hf keyAt read (SignerFill.keyBounds hk).1.valid he
  let v := (s.setReg .x29 (addr (entry s k).toNat)).setPC (s.pc+4#64)
  have pv : v.pc = 0x43c4 := by change s.pc + 4#64 = _;rw [pc];rfl
  have bs := symRun_sound jUBranchRun jUBranch_at v pv (by trivial)
  let w := jUBranchRun.res.toState v
  have branch : w.pc = if entry s k = 0 then 0x4368 else 0x43c8 := by
    change (if addr (entry s k).toNat == 0#64 then 0x4368#64 else 0x43c8#64) = _
    have eq : (entry s k).toNat = 0 ↔ entry s k = 0 := by rw [BitVec.toNat_eq];rfl
    simp only [beq_iff_eq,idNonzero he,eq];split <;> rfl
  have av : RegsPreserved [.x28,.x29] s v :=
    setReg_regsPreserved (clob:=[.x28,.x29]) (rd:=.x29) (by decide) s (addr (entry s k).toNat)
  have aw : RegsPreserved [.x28,.x29] v w := SymState.regsPreserved rfl _ _
  have a := av.trans aw (c:=[.x28,.x29]) (by decide) (by decide)
  by_cases e : entry s k = 0
  · rw [if_pos e] at branch
    exact ⟨w,2,sw.trans bs,by decide,branch,by rw [dest,if_pos e];exact keyAt,a,rfl⟩
  rw [if_neg e] at branch
  have tgt := symRun_sound jUTargetRun jUTarget_at w branch (by trivial)
  let z := jUTargetRun.res.toState w
  have ptr : z.getReg .x28 = tail k := by
    change s.getReg .x16 + s.getReg .x7 = _
    rw [tails,off];exact Walk.plus SignerFill.hitsBase (4*k)
  have f : fetch signImage z = some (.base (.LWU .x28 .x28 0)) :=
    CodeAt.fetch_at jUTail_at 0 0x000e6e03#32 rfl z rfl
  have read' : z.getWord32 (tail k) = BitVec.ofNat 32 (lastId s k) :=
    by rw [lastId,BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl
  have lw := readUnsigned f ptr read' (SignerFill.tailBounds hk).1.valid (ht e)
  let y := (z.setReg .x28 (addr (lastId s k))).setPC (z.pc+4#64)
  have l := symRun_sound jULinkRun jULink_at y rfl (by trivial)
  have b : RegsPreserved [.x28,.x29] w z := SymState.regsPreserved rfl _ _
  have c : RegsPreserved [.x28,.x29] z y :=
    setReg_regsPreserved (clob:=[.x28,.x29]) (rd:=.x28) (by decide) z (addr (lastId s k))
  have d : RegsPreserved [.x28,.x29] y (jULinkRun.res.toState y) := SymState.regsPreserved rfl _ _
  refine ⟨_,7,(((sw.trans bs).trans tgt).trans lw).trans l,by decide,rfl,?_,?_,rfl⟩
  · change s.getReg .x17 + (addr (lastId s k) <<< 2) = _
    rw [next,shift4addr (ht e),dest,if_neg e]
    exact Walk.plus SignerFill.nextBase _
  · exact (a.trans b (c:=[.x28,.x29]) (by decide) (by decide)).trans
      (c.trans d (c:=[.x28,.x29]) (by decide) (by decide)) (by decide) (by decide)

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 1 instructions, 1 ordinary cycles. -/
def jUHitCode : List (BitVec 32) := [
  0x007803b3#32]

shrincs_block jUHitRun := symRun {noAlias := true} jUHitCode 0x436c#64 1

theorem jUHit_at : CodeAt signImage 0x436c#64 jUHitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jUNextCode : List (BitVec 32) := [
  0x00688333#32]

shrincs_block jUNextRun := symRun {noAlias := true} jUNextCode 0x4374#64 1

theorem jUNext_at : CodeAt signImage 0x4374#64 jUNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jUIncCode : List (BitVec 32) := [
  0x00128293#32, 0x00158593#32, 0x04e28c63#32]

shrincs_block jUIncRun := symRun {noAlias := true} jUIncCode 0x437c#64 3

theorem jUInc_at : CodeAt signImage 0x437c#64 jUIncCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def jUWriteCode : List (BitVec 32) := [
  0x00be2023#32]

theorem jUWrite_at : CodeAt signImage 0x4368#64 jUWriteCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jUPostCode : List (BitVec 32) := [
  0x00b3a023#32]

theorem jUPost_at : CodeAt signImage 0x4370#64 jUPostCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jUZeroCode : List (BitVec 32) := [
  0x00032023#32]

theorem jUZero_at : CodeAt signImage 0x4378#64 jUZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}

theorem clean_put (pc : s.pc = 0x4368) (dst : s.getReg .x28 = dest s k)
    (idx : s.getReg .x11 = word i) (off : s.getReg .x7 = addr (4*k))
    (src : s.getReg .x6 = addr (4*i)) (tails : s.getReg .x16 = 10889624)
    (next : s.getReg .x17 = 2646400) (hi : i < 86000) (hk : k < 160000) (ht : BoundedTail s k) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = 0x437c ∧
      RegsPreserved [.x6,.x7] s u ∧ u.mem = (enqueue s k i).mem := by
  have hf : fetch signImage s = some (.base (.SW .x28 .x11 0)) :=
    CodeAt.fetch_at jUWrite_at 0 0x00be2023#32 rfl s pc
  have sw := sw_step hf (a:=dest s k)
    (by rw [show signExtend12 0 = (0:Word) by rfl,add_zero,dst]) idx (SignerFill.destValid hk ht).1
  rw [pc,trunc_word] at sw
  let v := (SignerFill.link s k i).setPC 0x436c
  let w := jUHitRun.res.toState v
  have h := symRun_sound jUHitRun jUHit_at v rfl (by trivial)
  have ptr : w.getReg .x7 = tail k := by
    change s.getReg .x16 + s.getReg .x7 = _
    rw [tails,off];exact Walk.plus SignerFill.hitsBase (4*k)
  have f : fetch signImage w = some (.base (.SW .x7 .x11 0)) :=
    CodeAt.fetch_at jUPost_at 0 0x00b3a023#32 rfl w rfl
  have st := sw_step f (a:=tail k) (by rw [show signExtend12 0 = (0:Word) by rfl,add_zero,ptr])
    (show w.getReg .x11 = _ from idx) (SignerFill.tailBounds hk).1.valid
  rw [trunc_word] at st
  let y := (SignerFill.setTail w k i).setPC 0x4374
  let z := jUNextRun.res.toState y
  have l := symRun_sound jUNextRun jUNext_at y rfl (by trivial)
  have lk : z.getReg .x6 = linkAt i := by
    change s.getReg .x17 + s.getReg .x6 = _
    rw [next,src];exact Walk.plus SignerFill.nextBase (4*i)
  have hf' : fetch signImage z = some (.base (.SW .x6 .x0 0)) :=
    CodeAt.fetch_at jUZero_at 0 0x00032023#32 rfl z rfl
  have endStep := sw_zero hf' lk (SignerFill.linkBounds (by omega : i < 160000)).1.valid
  have a : RegsPreserved [.x6,.x7] v w := SymState.regsPreserved rfl _ _
  have b : RegsPreserved [.x6,.x7] y z := SymState.regsPreserved rfl _ _
  refine ⟨_,(((sw.trans h).trans st).trans l).trans endStep,rfl,?_,rfl⟩
  intro r hr
  exact (b r hr).trans (a r hr)

theorem clean_inc (pc : s.pc = 0x437c) (rs : PushRegs s start n i count)
    (hi : i < count) (hc : count ≤ 86000) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if i+1 = count then 0x43dc else 0x4388) ∧
      PushRegs u start n (i+1) count ∧ RegsPreserved [.x5,.x11] s u ∧ u.mem = s.mem := by
  have sw := symRun_sound jUIncRun jUInc_at s pc (by trivial)
  have eq : word (i+1) = word count ↔ i+1 = count := by
    rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have id : s.getReg .x5 + 1#64 = word (i+1) := by rw [rs.id];exact add_word i 1
  have idx : s.getReg .x11 + 1#64 = word (i+1) := by rw [rs.idx];exact add_word i 1
  refine ⟨_,sw,?_,⟨id,rs.mask,idx,rs.startReg,rs.slots,rs.bound,rs.ids,rs.tails,rs.next,rs.keys,rs.vals⟩,
    SymState.regsPreserved (st:=jUIncRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,jUIncRun.res,E.eval,BinOp.eval,CmpOp.eval,
    id,rs.bound,beq_iff_eq,eq]
  split <;> rfl

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}

def pushTemps : List Reg := [.x6,.x7,.x28,.x29]

theorem PushRegs.move (h : PushRegs s start n i stop) (m : RegsPreserved pushTemps s u) :
    PushRegs u start n i stop :=
  ⟨(m _ (by decide)).trans h.id,
    (m _ (by decide)).trans h.mask,
    (m _ (by decide)).trans h.idx,
    (m _ (by decide)).trans h.startReg,
    (m _ (by decide)).trans h.slots,
    (m _ (by decide)).trans h.bound,
    (m _ (by decide)).trans h.ids,
    (m _ (by decide)).trans h.tails,
    (m _ (by decide)).trans h.next,
    (m _ (by decide)).trans h.keys,
    (m _ (by decide)).trans h.vals⟩

theorem clean_tick (pc : s.pc = 0x4388) (rs : PushRegs s start (2^b) i stop)
    (hi : i < stop) (hs : stop ≤ 86000)
    (read : s.getWord32 (ptr32 cleanBase i) = BitVec.ofNat 32 g)
    (hg : g < 160000) (val : SignerInsert.Value s g x)
    (hb : b ≤ 10) (room : start+2^b ≤ 160000) (eq : k = start+x.toNat % 2^b)
    (ht : BoundedTail s k) (he : (entry s k).toNat < 160000) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 29 ∧ u.pc = (if i+1 = stop then 0x43dc else 0x4388) ∧
      PushRegs u start (2^b) (i+1) stop ∧ RegsPreserved [.x5,.x6,.x7,.x11,.x28,.x29] s u ∧
      u.mem = (enqueue s k i).mem := by
  have hk : k < 160000 := by have := Nat.mod_lt x.toNat (Nat.two_pow_pos b);omega
  obtain ⟨v,sv,pv,src,off,keyAt,r1,m1⟩ := clean_index pc rs (by omega) read hg val hb room eq
  have tail (w : MachineState) (m : w.mem = s.mem) : BoundedTail w k := by
    simp only [BoundedTail,SignerFill.entry,lastId,MachineState.getWord32,MachineState.getMem,m]
    exact ht
  have head : (entry v k).toNat < 160000 := by
    simp only [SignerFill.entry,MachineState.getWord32,MachineState.getMem,m1];exact he
  obtain ⟨w,d,vw,hd,pw,dst,r2,m2⟩ := clean_dest pv off keyAt ((r1 _ (by decide)).trans rs.tails)
    ((r1 _ (by decide)).trans rs.next) hk (tail _ m1) head
  have r := r1.trans r2 (c:=pushTemps) (by decide) (by decide)
  have ws := rs.move r
  have dw : w.getReg .x28 = dest w k := by
    simp only [dst,dest,SignerFill.entry,lastId,MachineState.getWord32,MachineState.getMem,m2]
  obtain ⟨z,wz,pz,r3,m3⟩ := clean_put pw dw ws.idx ((r2 _ (by decide)).trans off)
    ((r2 _ (by decide)).trans src) ws.tails ws.next (by omega) hk (tail _ (m2.trans m1))
  have rz := r.trans r3 (c:=pushTemps) (by decide) (by decide)
  obtain ⟨u,zu,pu,ru,r4,m4⟩ := clean_inc pz (rs.move rz) hi hs
  refine ⟨u,14+d+5+3,((sv.trans vw).trans wz).trans zu,by omega,pu,ru,
    rz.trans r4 (by decide) (by decide),?_⟩
  rw [m4,m3]
  simp only [enqueue,SignerFill.clearLink,SignerFill.setTail,SignerFill.link,dest,SignerFill.entry,lastId,
    MachineState.setWord32,MachineState.setMem,MachineState.getWord32,MachineState.getMem,m2,m1]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)

theorem firstBegin (pc : s.pc = 0x4930) (key : s.getReg .x26 = addr k) (small : k < 86000) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = (if k = 0 then 0x4934 else 0x49ac) ∧
      RegsPreserved [] s u ∧ u.mem = s.mem := by
  let u := joinFirstTestRun.res.toState s
  have regs : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound joinFirstTestRun joinFirstTest_at s pc (by trivial),?_,regs,rfl⟩
  change (if s.getReg .x26 != 0#64 then 0x49ac#64 else 0x4934#64) = _
  rw [key]
  simp only [bne_iff_ne,ne_eq,idNonzero (by omega : k < 160000),ite_not];rfl

theorem firstBound (pc : s.pc = 0x49ac) (row : s.getReg .x20 = rowAddr ix 0)
    (hi : ix < 1024) (pos : s.getReg .x12 = addr j) (too : j ≤ cap)
    (size : s.getMem (rowAddr ix 0) = addr cap) (limit : cap ≤ 7859) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if j < cap then 0x49b4 else 0x4934) ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  have ob : joinFirstBoundRun.res.obligs s := by
    simp only [Result.obligs,joinFirstBoundRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,
      show 0#64 = (0:Word) from rfl,add_zero]
    exact row_valid hi (by decide)
  let u := joinFirstBoundRun.res.toState s
  have regs : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound joinFirstBoundRun joinFirstBound_at s pc ob,?_,regs,rfl⟩
  change (if !(s.getReg .x12).ult (s.getMem (s.getReg .x20)) then 0x4934#64 else 0x49b4#64) = _
  rw [row,size,pos]
  have iff : (addr j).ult (addr cap) = true ↔ j < cap := by
    rw [BitVec.ult_iff_toNat_lt,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  simp only [Bool.not_eq_eq_eq_not,Bool.not_true,← Bool.not_eq_true,iff]
  by_cases low : j < cap <;> simp only [low,not_true_eq_false,not_false_eq_true,if_pos,if_neg] <;> rfl

theorem cleanBegin (pc : s.pc = 0x4444) (key : s.getReg .x22 = addr k) (small : k < 86000) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = (if k = 0 then 0x474c else 0x4448) ∧
      RegsPreserved [] s u ∧ u.mem = s.mem := by
  let u := joinCleanTestRun.res.toState s
  have regs : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound joinCleanTestRun joinCleanTest_at s pc (by trivial),?_,regs,rfl⟩
  change (if s.getReg .x22 == 0#64 then 0x474c#64 else 0x4448#64) = _
  rw [key]
  simp only [beq_iff_eq,idNonzero (by omega : k < 160000)];rfl

theorem cleanSetup (pc : s.pc = 0x4448) (localId : s.getReg .x18 = addr x) (hx : x < 160000) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x44a0 ∧ u.getReg .x24 = addr x ∧
      RegsPreserved [.x24] s u ∧ u.mem = s.mem := by
  let u := joinCleanSetupRun.res.toState s
  have regs : RegsPreserved [.x24] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound joinCleanSetupRun joinCleanSetup_at s pc (by trivial),rfl,?_,regs,rfl⟩
  change (((s.getReg .x18).truncate 32 + 0#32)).signExtend 64 = _
  rw [localId,show 0#32 = (0:BitVec 32) from rfl,add_zero,idSigned hx]

theorem cleanSelect (pc : s.pc = 0x44a0) (list : s.getReg .x27 = word cleanBase)
    (key : s.getReg .x22 = addr k) (small : k < 86000)
    (read : s.getWord32 (ptr32 cleanBase k) = BitVec.ofNat 32 y) (hy : y < 160000) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if s.getReg .x9 = 1 then 0x44b4 else 0x4450) ∧
      u.getReg .x22 = addr k <<< 2 ∧ u.getReg .x12 = addr y ∧
      RegsPreserved [.x10,.x12,.x22] s u ∧ u.mem = s.mem := by
  let v := joinCleanIndexRun.res.toState s
  have sv : Steps signImage s 2 2 v :=
    symRun_sound joinCleanIndexRun joinCleanIndex_at s pc (by trivial)
  have rv : RegsPreserved [.x10,.x12,.x22] s v := SymState.regsPreserved rfl s _
  have ptr : v.getReg .x10 = ptr32 cleanBase k := by
    change s.getReg .x27 + (s.getReg .x22 <<< 2) = _
    rw [list,key,add_comm];exact ptr_word _ _
  let w := (v.setReg .x12 (addr y)).setPC 0x44ac
  have sw : Steps signImage v 1 1 w :=
    readUnsigned (joinCleanRead_fetch v rfl) ptr read (ptr32_valid cleanRoom small) hy
  let u := joinCleanCheckRun.res.toState w
  have su := symRun_sound joinCleanCheckRun joinCleanCheck_at w rfl (by trivial)
  have ru : RegsPreserved [.x10,.x12,.x22] w u := SymState.regsPreserved rfl w _
  refine ⟨u,(sv.trans sw).trans su,?_,?_,rfl,?_,rfl⟩
  · change (if s.getReg .x9 != 1#64 then 0x4450#64 else 0x44b4#64) = _
    simp only [bne_iff_ne,ne_eq,ite_not];rfl
  · change s.getReg .x22 <<< 2 = _
    rw [key]
  · intro r hr
    have ne : Reg.x12 ≠ r := fun e => hr (e ▸ (by decide : Reg.x12 ∈ [.x10,.x12,.x22]))
    exact (ru r hr).trans ((MachineState.getReg_setReg_ne _ _ _ _ ne).trans (rv r hr))

theorem firstSelect (pc : s.pc = 0x49b4) (list : s.getReg .x24 = word firstBase)
    (key : s.getReg .x26 = addr k) (small : k < 86000)
    (read : s.getWord32 (ptr32 firstBase k) = BitVec.ofNat 32 y) (hy : y < 160000) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x49c0 ∧
      u.getReg .x26 = addr k <<< 2 ∧ u.getReg .x12 = addr y ∧
      RegsPreserved [.x10,.x12,.x26] s u ∧ u.mem = s.mem := by
  let v := joinFirstIndexRun.res.toState s
  have sv : Steps signImage s 2 2 v :=
    symRun_sound joinFirstIndexRun joinFirstIndex_at s pc (by trivial)
  have rv : RegsPreserved [.x10,.x12,.x26] s v := SymState.regsPreserved rfl s _
  have ptr : v.getReg .x10 = ptr32 firstBase k := by
    change s.getReg .x24 + (s.getReg .x26 <<< 2) = _
    rw [list,key,add_comm];exact ptr_word _ _
  let u := (v.setReg .x12 (addr y)).setPC 0x49c0
  have su : Steps signImage v 1 1 u :=
    readSigned (joinFirstRead_fetch v rfl) ptr read (ptr32_valid firstRoom small) hy
  refine ⟨u,sv.trans su,rfl,?_,rfl,?_,rfl⟩
  · change s.getReg .x26 <<< 2 = _
    rw [key]
  · intro r hr
    have ne : Reg.x12 ≠ r := fun e => hr (e ▸ (by decide : Reg.x12 ∈ [.x10,.x12,.x26]))
    exact (MachineState.getReg_setReg_ne _ _ _ _ ne).trans (rv r hr)
variable {flip : Bool}

theorem firstOrder (pc : s.pc = 0x49c0) (side : s.getReg .x25 = if flip then 1 else 0)
    (cur : s.getReg .x23 = addr (if flip then y else x))
    (peer : s.getReg .x12 = addr (if flip then x else y)) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x496c ∧ u.getReg .x11 = addr x ∧
      u.getReg .x12 = addr y ∧ RegsPreserved [.x11,.x12] s u ∧ u.mem = s.mem := by
  let v := joinOrderRun.res.toState s
  have sv : Steps signImage s 1 1 v := symRun_sound joinOrderRun joinOrder_at s pc (by trivial)
  have rv : RegsPreserved [.x11,.x12] s v := SymState.regsPreserved rfl s _
  have pv : v.pc = if flip then 0x4964 else 0x49c4 := by
    change (if s.getReg .x25 != 0#64 then 0x4964#64 else 0x49c4#64) = _
    rw [side];cases flip <;> rfl
  cases flip with
  | false =>
    let u := joinOrderARun.res.toState v
    have su : Steps signImage v 2 2 u :=
      symRun_sound joinOrderARun joinOrderA_at v pv (by trivial)
    have ru : RegsPreserved [.x11,.x12] v u := SymState.regsPreserved rfl v _
    exact ⟨u,sv.trans su,rfl,cur,peer,fun r hr => (ru r hr).trans (rv r hr),rfl⟩
  | true =>
    let u := joinOrderBRun.res.toState v
    have su : Steps signImage v 2 2 u :=
      symRun_sound joinOrderBRun joinOrderB_at v pv (by trivial)
    have ru : RegsPreserved [.x11,.x12] v u := SymState.regsPreserved rfl v _
    exact ⟨u,sv.trans su,rfl,peer,cur,fun r hr => (ru r hr).trans (rv r hr),rfl⟩

theorem idArg (hi : i < 160000) : (addr i).toNat % 2^32 = i := by
  rw [addr,BitVec.toNat_ofNat];omega

theorem firstInvoke (pc : s.pc = 0x496c) (spReg : s.getReg .x2 = cell (addr sp) 24)
    (tree : s.getReg .x9 = addr ix) (lhs : s.getReg .x11 = addr x) (rhs : s.getReg .x12 = addr y)
    (hx : x < 160000) (hy : y < 160000) :
    ∃ u, Steps signImage s 6 6 u ∧ PairCall u sp ix x y ∧ u.getReg .x1 = 0x4984 ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s u ∧ u.mem = s.mem := by
  let u := joinFirstCallRun.res.toState s
  have st : Steps signImage s 6 6 u :=
    symRun_sound joinFirstCallRun joinFirstCall_at s pc (by trivial)
  have regs : RegsPreserved [.x1,.x10,.x11,.x12,.x13] s u := SymState.regsPreserved rfl s _
  have left : u.getReg .x11 = addr x := by
    change ((s.getReg .x11).truncate 32 + 0#32).signExtend 64 = _
    rw [lhs,show 0#32 = (0:BitVec 32) from rfl,add_zero,idSigned hx]
  have right : u.getReg .x12 = addr y := by
    change ((s.getReg .x12).truncate 32 + 0#32).signExtend 64 = _
    rw [rhs,show 0#32 = (0:BitVec 32) from rfl,add_zero,idSigned hy]
  exact ⟨u,st,⟨rfl,spReg,tree,by rw [left,idArg hx],by rw [right,idArg hy],
    by change (1:Word) ≠ 0;decide⟩,rfl,regs,rfl⟩

theorem cleanInvoke (pc : s.pc = 0x4450) (spReg : s.getReg .x2 = cell (addr sp) 24)
    (tree : s.getReg .x9 = addr ix) (lhs : s.getReg .x24 = addr x) (rhs : s.getReg .x12 = addr y)
    (hx : x < 160000) (hy : y < 160000) :
    ∃ u, Steps signImage s 6 6 u ∧ PairCall u sp ix x y ∧ u.getReg .x1 = 0x4468 ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s u ∧ u.mem = s.mem := by
  let u := joinCleanCallRun.res.toState s
  have st : Steps signImage s 6 6 u :=
    symRun_sound joinCleanCallRun joinCleanCall_at s pc (by trivial)
  have regs : RegsPreserved [.x1,.x10,.x11,.x12,.x13] s u := SymState.regsPreserved rfl s _
  have right : u.getReg .x12 = addr y := by
    change ((s.getReg .x12).truncate 32 + 0#32).signExtend 64 = _
    rw [rhs,show 0#32 = (0:BitVec 32) from rfl,add_zero,idSigned hy]
  have left : u.getReg .x11 = addr x := lhs
  exact ⟨u,st,⟨rfl,spReg,tree,by rw [left,idArg hx],by rw [right,idArg hy],
    by change (1:Word) ≠ 0;decide⟩,rfl,regs,rfl⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
/-- The discovery and clean passes each maintain a list of 32-bit IDs.
The length at row field 10 or 11 is incremented before the ID is stored. -/
def listPublish (s : MachineState) (ix field array m j g : ℕ) :=
  (s.setMem (rowAddr ix field) (word (j+1))).setWord32 (ptr32 array (m+j)) (BitVec.ofNat 32 g)

theorem cleanPublish (pc : s.pc = 0x4468) (hi : ix < 1024) (row : s.getReg .x20 = rowAddr ix 0)
    (mid : s.getReg .x21 = word m) (item : s.getReg .x10 = word g)
    (list : s.getReg .x27 = word cleanBase) (count : s.getMem (rowAddr ix 11) = word j)
    (room : m+j < 86000) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x4484 ∧ u.getReg .x11 = word (j+1) ∧
      RegsPreserved [.x11,.x12] s u ∧ u.mem = (listPublish s ix 11 cleanBase m j g).mem := by
  let v := joinCleanWriteRun.res.toState s
  have off : s.getReg .x20 + 88#64 = rowAddr ix 11 := by rw [row];exact row_offset ix 11
  have ob : joinCleanWriteRun.res.obligs s := by
    simp only [Result.obligs,joinCleanWriteRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid hi (by decide)
  have sv : Steps signImage s 6 6 v := symRun_sound joinCleanWriteRun joinCleanWrite_at s pc ob
  have ptr : v.getReg .x12 + signExtend12 0 = ptr32 cleanBase (m+j) := by
    change (s.getReg .x27 + ((s.getMem (s.getReg .x20 + 88#64) + s.getReg .x21) <<< 2)) + 0#64 = _
    rw [list,off,count,mid,add_comm (word j) (word m),add_word,
      show 0#64 = (0:Word) from rfl,add_zero,add_comm,ptr_word]
  have regs : RegsPreserved [.x11,.x12] s v := SymState.regsPreserved rfl s _
  have plus : word j + 1#64 = word (j+1) := add_word _ _
  have next : v.getReg .x11 = word (j+1) := by
    change s.getMem (s.getReg .x20 + 88#64) + 1#64 = _
    rw [off,count,plus]
  have mem : v.mem = (s.setMem (rowAddr ix 11) (word (j+1))).mem := by
    funext q
    change v.getMem q = (s.setMem (rowAddr ix 11) (word (j+1))).getMem q
    simp only [v,Result.toState,SymState.toState_getMem,joinCleanWriteRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,off,count,plus]
    by_cases e : q = rowAddr ix 11
    · rw [e,if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg e,MachineState.getMem_setMem_ne e]
  let u := (v.setWord32 (ptr32 cleanBase (m+j)) (BitVec.ofNat 32 g)).setPC 0x4484
  have su : Steps signImage v 1 1 u := by
    have st := sw_step (joinCleanStore_fetch v rfl) ptr ((regs _ (by decide)).trans item)
      (ptr32_valid cleanRoom room)
    rw [trunc_word] at st
    exact st
  refine ⟨u,sv.trans su,rfl,next,regs,?_⟩
  change (v.setWord32 (ptr32 cleanBase (m+j)) (BitVec.ofNat 32 g)).mem = _
  simp only [MachineState.setWord32,MachineState.setMem,MachineState.getMem,listPublish,mem]

theorem cleanBound (pc : s.pc = 0x4484) (hi : ix < 1024) (row : s.getReg .x20 = rowAddr ix 0)
    (next : s.getReg .x11 = addr j) (size : s.getMem (rowAddr ix 0) = addr cap)
    (hj : j ≤ cap) (hc : cap ≤ 7859) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if j = cap then 0x474c else 0x448c) ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  have ob : joinCleanBoundRun.res.obligs s := by
    simp only [Result.obligs,joinCleanBoundRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,
      show 0#64 = (0:Word) from rfl,add_zero]
    exact row_valid hi (by decide)
  let u := joinCleanBoundRun.res.toState s
  have regs : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
  refine ⟨u,symRun_sound joinCleanBoundRun joinCleanBound_at s pc ob,?_,regs,rfl⟩
  change (if s.getReg .x11 == s.getMem (s.getReg .x20) then 0x474c#64 else 0x448c#64) = _
  rw [row,size,next]
  have iff : addr j = addr cap ↔ j = cap := by
    rw [BitVec.toNat_eq,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  simp only [beq_iff_eq,iff];rfl

theorem cleanAdvance (pc : s.pc = 0x448c) (index : s.getReg .x22 = addr k <<< 2)
    (small : k < 86000) (read : s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d)
    (hd : d < 86000) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if d = 0 then 0x474c else 0x44a0) ∧
      u.getReg .x22 = addr d ∧ RegsPreserved [.x10,.x22] s u ∧ u.mem = s.mem := by
  let v := joinCleanNextRun.res.toState s
  have sv : Steps signImage s 3 3 v :=
    symRun_sound joinCleanNextRun joinCleanNext_at s pc (by trivial)
  have rv : RegsPreserved [.x10,.x22] s v := SymState.regsPreserved rfl s _
  have ptr : v.getReg .x22 = ptr32 nextBase k := by
    simp only [v,Result.toState,SymState.toState_getReg,joinCleanNextRun.res,RegFile.get,E.eval,BinOp.eval,index]
    exact ptr_word nextBase k
  let w := (v.setReg .x22 (addr d)).setPC 0x449c
  have sw : Steps signImage v 1 1 w := readUnsigned (joinCleanLink_fetch v rfl) ptr read
    (ptr32_valid nextRoom (by omega)) (by omega)
  let u := joinCleanDoneRun.res.toState w
  have su := symRun_sound joinCleanDoneRun joinCleanDone_at w rfl (by trivial)
  have ru : RegsPreserved [.x10,.x22] w u := SymState.regsPreserved rfl w _
  refine ⟨u,(sv.trans sw).trans su,?_,rfl,?_,rfl⟩
  · change (if addr d == 0#64 then 0x474c#64 else 0x44a0#64) = _
    simp only [beq_iff_eq,idNonzero (by omega : d < 160000)];rfl
  · intro r hr
    have ne : Reg.x22 ≠ r := fun e => hr (e ▸ (by decide : Reg.x22 ∈ [.x10,.x22]))
    exact (ru r hr).trans ((MachineState.getReg_setReg_ne _ _ _ _ ne).trans (rv r hr))

theorem publishCap {field array : ℕ} (hi : ix < 1024) (ne : field ≠ 0) (low : field < 14)
    (room : room32 array 86000) (far : 12022128 ≤ array) (valid : m+j < 86000) :
    (listPublish s ix field array m j g).getMem (rowAddr ix 0) = s.getMem (rowAddr ix 0) := by
  rw [listPublish,MachineState.setWord32,MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_ne]
  · rw [ne_eq,BitVec.toNat_eq,row_nat hi (by decide),row_nat hi low];omega
  · rw [ne_eq,BitVec.toNat_eq,row_nat hi (by decide),alignToDword_toNat,
      ptr32_nat room valid.le];omega

theorem publishLink {field array : ℕ} (hi : ix < 1024) (low : field < 14)
    (room : room32 array 86000) (far : 12022128 ≤ array) (valid : m+j < 86000) (hk : k < 86000) :
    (listPublish s ix field array m j g).getWord32 (ptr32 nextBase k) =
      s.getWord32 (ptr32 nextBase k) := by
  rw [MachineState.getWord32,MachineState.getWord32,listPublish,MachineState.setWord32,
    MachineState.getMem_setMem_ne,MachineState.getMem_setMem_ne]
  · rw [ne_eq,BitVec.toNat_eq,row_nat hi low,alignToDword_toNat,
      ptr32_nat nextRoom (by omega)];unfold nextBase;omega
  · rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,alignToDword_toNat,
      ptr32_nat room valid.le,ptr32_nat nextRoom (by omega)];unfold nextBase;omega

theorem cleanFinish (pc : s.pc = 0x4468) (hi : ix < 1024) (row : s.getReg .x20 = rowAddr ix 0)
    (mid : s.getReg .x21 = word m) (item : s.getReg .x10 = word g)
    (list : s.getReg .x27 = word cleanBase) (count : s.getMem (rowAddr ix 11) = word j)
    (room : m+j < 86000) (size : s.getMem (rowAddr ix 0) = addr cap)
    (hj : j < cap) (hc : cap ≤ 7859) (index : s.getReg .x22 = addr k <<< 2)
    (small : k < 86000) (read : j+1 < cap → s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d)
    (hd : d < 86000) :
    ∃ u c, Steps signImage s c c u ∧ c ≤ 14 ∧
      u.pc = (if j+1 = cap ∨ d = 0 then 0x474c else 0x44a0) ∧
      (j+1 < cap → u.getReg .x22 = addr d) ∧
      RegsPreserved [.x10,.x11,.x12,.x22] s u ∧
      u.mem = (listPublish s ix 11 cleanBase m j g).mem := by
  obtain ⟨v,sv,pv,next,rv,mv⟩ := cleanPublish pc hi row mid item list count room
  have eq := publishCap (g:=g) (field:=11) (s:=s) hi (by decide) (by decide)
    cleanRoom (by decide) room
  have capAt : v.getMem (rowAddr ix 0) = addr cap := (congrFun mv _).trans (eq.trans size)
  obtain ⟨w,sw,pw,rw',mw⟩ := cleanBound pv hi ((rv _ (by decide)).trans row) next capAt hj hc
  have regs : RegsPreserved [.x10,.x11,.x12] s w := rv.trans rw' (by simp) (by simp)
  have mem := mw.trans mv
  by_cases full : j+1 = cap
  · exact ⟨w,_,sv.trans sw,by decide,pw.trans ((if_pos full).trans (if_pos (.inl full)).symm),
      fun h => by omega,regs.mono (by simp),mem⟩
  · have link := publishLink (g:=g) (field:=11) (s:=s) hi (by decide)
      cleanRoom (by decide) room small
    have eq : w.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d := by
      have keep : w.getWord32 (ptr32 nextBase k) =
          (listPublish s ix 11 cleanBase m j g).getWord32 (ptr32 nextBase k) := by
        simp only [MachineState.getWord32,MachineState.getMem,mem]
      exact keep.trans (link.trans (read (by omega)))
    obtain ⟨u,su,pu,id,ru,mu⟩ := cleanAdvance (pw.trans (if_neg full))
      ((regs _ (by decide : Reg.x22 ∉ [.x10,.x11,.x12])).trans index) small eq hd
    exact ⟨u,_,(sv.trans sw).trans su,by decide,by simpa only [full,false_or] using pu,
      fun _ => id,regs.trans ru (by simp) (by simp),mu.trans mem⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)

theorem firstPublish (pc : s.pc = 0x4984) (hi : ix < 1024) (row : s.getReg .x20 = rowAddr ix 0)
    (index : s.getReg .x26 = addr k <<< 2) (next : s.getReg .x27 = word nextBase)
    (count : s.getMem (rowAddr ix 10) = word j) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x4994 ∧ u.getReg .x11 = word j ∧
      u.getReg .x12 = word (j+1) ∧ u.getReg .x26 = ptr32 nextBase k ∧
      RegsPreserved [.x11,.x12,.x26] s u ∧ u.mem = (s.setMem (rowAddr ix 10) (word (j+1))).mem := by
  let u := joinFirstWriteRun.res.toState s
  have off : s.getReg .x20 + 80#64 = rowAddr ix 10 := by rw [row];exact row_offset ix 10
  have ob : joinFirstWriteRun.res.obligs s := by
    simp only [Result.obligs,joinFirstWriteRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
    exact row_valid hi (by decide)
  have su : Steps signImage s 4 4 u := symRun_sound joinFirstWriteRun joinFirstWrite_at s pc ob
  have regs : RegsPreserved [.x11,.x12,.x26] s u := SymState.regsPreserved rfl s _
  have plus : word j + 1#64 = word (j+1) := add_word _ _
  have atCount : s.getMem (s.getReg .x20 + 80#64) = word j := by rw [off,count]
  refine ⟨u,su,rfl,atCount,?_,?_,regs,?_⟩
  · change s.getMem (s.getReg .x20 + 80#64) + 1#64 = _
    rw [atCount,plus]
  · change s.getReg .x27 + s.getReg .x26 = _
    rw [next,index,add_comm];exact ptr_word _ _
  · funext q
    change u.getMem q = (s.setMem (rowAddr ix 10) (word (j+1))).getMem q
    simp only [u,Result.toState,SymState.toState_getMem,joinFirstWriteRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,off,count,plus]
    by_cases e : q = rowAddr ix 10
    · rw [e,if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg e,MachineState.getMem_setMem_ne e]

theorem firstPlace (pc : s.pc = 0x4998) (mid : s.getReg .x21 = word m)
    (list : s.getReg .x24 = word firstBase) (item : s.getReg .x10 = word g)
    (count : s.getReg .x11 = word j) (room : m+j < 86000)
    (link : s.getReg .x26 = addr d) (hd : d < 86000) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if d = 0 then 0x4934 else 0x49ac) ∧
      RegsPreserved [.x11] s u ∧
      u.mem = (s.setWord32 (ptr32 firstBase (m+j)) (BitVec.ofNat 32 g)).mem := by
  let v := joinFirstPlaceRun.res.toState s
  have sv : Steps signImage s 3 3 v :=
    symRun_sound joinFirstPlaceRun joinFirstPlace_at s pc (by trivial)
  have rv : RegsPreserved [.x11] s v := SymState.regsPreserved rfl s _
  have ptr : v.getReg .x11 + signExtend12 0 = ptr32 firstBase (m+j) := by
    change (s.getReg .x24 + ((s.getReg .x11 + s.getReg .x21) <<< 2)) + 0#64 = _
    rw [list,count,mid,add_comm (word j) (word m),add_word,
      show 0#64 = (0:Word) from rfl,add_zero,add_comm,ptr_word]
  let w := (v.setWord32 (ptr32 firstBase (m+j)) (BitVec.ofNat 32 g)).setPC 0x49a8
  have sw : Steps signImage v 1 1 w := by
    have st := sw_step (joinFirstStore_fetch v rfl) ptr ((rv _ (by decide)).trans item)
      (ptr32_valid firstRoom room)
    rw [trunc_word] at st
    exact st
  let u := joinFirstDoneRun.res.toState w
  have su := symRun_sound joinFirstDoneRun joinFirstDone_at w rfl (by trivial)
  have ru : RegsPreserved [.x11] w u := SymState.regsPreserved rfl w _
  refine ⟨u,(sv.trans sw).trans su,?_,fun r h => (ru r h).trans (rv r h),rfl⟩
  change (if s.getReg .x26 == 0#64 then 0x4934#64 else 0x49ac#64) = _
  rw [link]
  simp only [beq_iff_eq,idNonzero (by omega : d < 160000)];rfl

theorem firstFinish (pc : s.pc = 0x4984) (hi : ix < 1024) (row : s.getReg .x20 = rowAddr ix 0)
    (mid : s.getReg .x21 = word m) (item : s.getReg .x10 = word g)
    (list : s.getReg .x24 = word firstBase) (count : s.getMem (rowAddr ix 10) = word j)
    (room : m+j < 86000) (index : s.getReg .x26 = addr k <<< 2)
    (next : s.getReg .x27 = word nextBase)
    (small : k < 86000) (read : s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d) (hd : d < 86000) :
    ∃ u, Steps signImage s 10 10 u ∧ u.pc = (if d = 0 then 0x4934 else 0x49ac) ∧
      u.getReg .x26 = addr d ∧ u.getReg .x12 = word (j+1) ∧
      RegsPreserved [.x11,.x12,.x26] s u ∧
      u.mem = (listPublish s ix 10 firstBase m j g).mem := by
  obtain ⟨v,sv,pv,used,more,ptr,rv,mv⟩ := firstPublish pc hi row index next count
  have link : v.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d := by
    have eq : v.getWord32 (ptr32 nextBase k) =
        (s.setMem (rowAddr ix 10) (word (j+1))).getWord32 (ptr32 nextBase k) := by
      simp only [MachineState.getWord32,MachineState.getMem,mv]
    rw [eq,MachineState.getWord32,MachineState.getMem_setMem_ne]
    · exact read
    · rw [ne_eq,BitVec.toNat_eq,row_nat hi (by decide),alignToDword_toNat,
        ptr32_nat nextRoom (by omega)];unfold nextBase;omega
  let w := (v.setReg .x26 (addr d)).setPC 0x4998
  have sw : Steps signImage v 1 1 w := by
    have step := readUnsigned (joinFirstLink_fetch v pv) ptr link (ptr32_valid nextRoom (by omega))
      (by omega)
    rw [pv] at step
    exact step
  obtain ⟨u,su,pu,ru,mu⟩ := firstPlace (s:=w) rfl ((rv _ (by decide : Reg.x21 ∉ [.x11,.x12,.x26])).trans mid)
    ((rv _ (by decide : Reg.x24 ∉ [.x11,.x12,.x26])).trans list)
    ((rv _ (by decide : Reg.x10 ∉ [.x11,.x12,.x26])).trans item) used room rfl hd
  refine ⟨u,(sv.trans sw).trans su,pu,ru _ (by decide), (ru _ (by decide)).trans more,?_,?_⟩
  · intro r hr
    have ne : Reg.x26 ≠ r := fun e => hr (e ▸ (by decide : Reg.x26 ∈ [.x11,.x12,.x26]))
    exact (ru r (by simp only [List.mem_singleton];intro h;subst r;exact hr (by decide))).trans
      ((MachineState.getReg_setReg_ne _ _ _ _ ne).trans (rv r hr))
  · rw [mu]
    change (v.setWord32 (ptr32 firstBase (m+j)) (BitVec.ofNat 32 g)).mem = _
    simp only [listPublish,MachineState.setWord32,MachineState.setMem,MachineState.getMem,mv]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
/-- Orientation is fixed while scanning a bucket. Discovery can extend
either child list, while the clean pass always scans right children. -/
inductive Pass
  | first (flip : Bool)
  | clean
deriving DecidableEq

namespace Pass

def current (pass : Pass) (x y : ℕ) := match pass with
  | .first true => y
  | _ => x

def peer (pass : Pass) (x y : ℕ) := match pass with
  | .first true => x
  | _ => y

def array : Pass → ℕ
  | .first _ => firstBase
  | .clean => cleanBase

def counter : Pass → ℕ
  | .first _ => 10
  | .clean => 11

def pointer : Pass → Reg
  | .first _ => .x26
  | .clean => .x22

def entry : Pass → Word
  | .first _ => 0x49ac
  | .clean => 0x44a0

def stop : Pass → Word
  | .first _ => 0x4934
  | .clean => 0x474c

def link : Pass → Word
  | .first _ => 0x4984
  | .clean => 0x4468

def fee : Pass → ℕ
  | .first _ => 26
  | .clean => 25

def setup : Pass → ℕ
  | .first _ => 14
  | .clean => 11

def temps (pass : Pass) : List Reg :=
  pass.pointer :: .x1 :: Unwind.clobbers

theorem room (pass : Pass) : room32 pass.array 86000 := by
  cases pass with | first => exact firstRoom | clean => exact cleanRoom

theorem far (pass : Pass) : 12022128 ≤ pass.array ∧ pass.array ≤ 12366128 := by
  cases pass <;> simp only [array] <;> decide

theorem field (pass : Pass) : pass.counter = 10 ∨ pass.counter = 11 := by
  cases pass <;> simp only [counter] <;> decide

theorem peer_lt (pass : Pass) (hx : x < 160000) (hy : y < 160000) :
    pass.peer x y < 160000 := by
  cases pass with
  | clean => exact hy
  | first flip => cases flip <;> assumption

end Pass

variable {pass : Pass}

structure Fixed (pass : Pass) (s : MachineState) (sp ix m z : ℕ) : Prop where
  rsp : s.getReg .x2 = cell (addr sp) 24
  tree : s.getReg .x9 = addr ix
  row : s.getReg .x20 = rowAddr ix 0
  mid : s.getReg .x21 = word m
  stage : match pass with
    | .first flip => s.getReg .x23 = addr z ∧ s.getReg .x24 = word firstBase ∧
        s.getReg .x25 = (if flip then 1 else 0) ∧ s.getReg .x27 = word nextBase
    | .clean => s.getReg .x24 = addr z ∧ s.getReg .x27 = word cleanBase

structure JoinReady (pass : Pass) (s : MachineState) (sp ix m z j k : ℕ) : Prop extends
    Fixed pass s sp ix m z where
  pc : s.pc = pass.entry
  ptr : s.getReg pass.pointer = addr k
  count : ∀ flip, pass = .first flip → s.getReg .x12 = addr j

structure Entered (pass : Pass) (s u : MachineState) (sp ix x y k : ℕ) : Prop where
  call : PairCall u sp ix x y
  link : u.getReg .x1 = pass.link
  ptr : u.getReg pass.pointer = addr k <<< 2
  saved : RegsPreserved pass.temps s u
  mem : u.mem = s.mem

theorem Fixed.move (args : Fixed pass s sp ix m z) (regs : RegsPreserved pass.temps s f) :
    Fixed pass f sp ix m z := by
  cases pass with
  | first flip =>
    obtain ⟨item,list,side,next⟩ := args.stage
    exact ⟨(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.rsp,(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.tree,
      (regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.row,(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.mid,
      (regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans item,(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans list,
      (regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans side,(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans next⟩
  | clean =>
    obtain ⟨item,list⟩ := args.stage
    exact ⟨(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.rsp,(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.tree,
      (regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.row,(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans args.mid,
      (regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans item,(regs _ (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])).trans list⟩

theorem JoinReady.invoke
    (ready : JoinReady pass s sp ix m (pass.current x y) j k)
    (hi : ix < 1024) (ne : ix ≠ 1) (yes : j < cap) (limit : cap ≤ 7859)
    (size : s.getMem (rowAddr ix 0) = addr cap) (small : k < 86000)
    (read : s.getWord32 (ptr32 pass.array k) = BitVec.ofNat 32 (pass.peer x y))
    (hx : x < 160000) (hy : y < 160000) :
    ∃ u, Steps signImage s pass.setup pass.setup u ∧ Entered pass s u sp ix x y k := by
  cases pass with
  | clean =>
    obtain ⟨item,list⟩ := ready.stage
    obtain ⟨v,sv,pv,ptr,id,rv,mv⟩ := cleanSelect ready.pc list ready.ptr small read hy
    have notRoot : s.getReg .x9 ≠ 1 := by
      rw [ready.tree,ne_eq,BitVec.toNat_eq,addr,BitVec.toNat_ofNat]
      change ix % 2^64 ≠ 1;omega
    obtain ⟨u,su,entered,link,ru,mu⟩ := cleanInvoke (pv.trans (if_neg notRoot))
      ((rv _ (by decide)).trans ready.rsp) ((rv _ (by decide)).trans ready.tree)
      ((rv _ (by decide : Reg.x24 ∉ [.x10,.x12,.x22])).trans item) id hx hy
    exact ⟨u,sv.trans su,entered,link,(ru _ (by decide : Reg.x22 ∉ [.x1,.x10,.x11,.x12,.x13])).trans ptr,
      rv.trans ru (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])
        (by simp [Pass.temps,Pass.pointer,Unwind.clobbers]),mu.trans mv⟩
  | first flip =>
    obtain ⟨item,list,side,_⟩ := ready.stage
    obtain ⟨a,sa,pa,ra,ma⟩ := firstBound ready.pc ready.row hi (ready.count flip rfl) yes.le size limit
    have peer : Pass.peer (.first flip) x y = if flip then x else y := by cases flip <;> rfl
    have cur : Pass.current (.first flip) x y = if flip then y else x := by cases flip <;> rfl
    rw [cur] at item
    have matchAt : a.getWord32 (ptr32 firstBase k) = BitVec.ofNat 32 (if flip then x else y) := by
      rw [←peer]
      unfold MachineState.getWord32 MachineState.getMem
      rw [ma];exact read
    obtain ⟨b,sb,pb,ptr,id,rb,mb⟩ := firstSelect (pa.trans (if_pos yes))
      ((ra _ (by decide)).trans list) ((ra _ (by decide : Reg.x26 ∉ [.x10])).trans ready.ptr)
      small matchAt (by split <;> assumption)
    have rab : RegsPreserved [.x10,.x12,.x26] s b := ra.trans rb (by simp) (by simp)
    obtain ⟨v,sv,pv,lhs,rhs,rv,mv⟩ := firstOrder pb
      ((rab _ (by decide)).trans side) ((rab _ (by decide)).trans item) id
    have rsv : RegsPreserved [.x10,.x11,.x12,.x26] s v := rab.trans rv (by simp) (by simp)
    obtain ⟨u,su,entered,link,ru,mu⟩ := firstInvoke pv
      ((rsv _ (by decide)).trans ready.rsp) ((rsv _ (by decide)).trans ready.tree) lhs rhs hx hy
    refine ⟨u,((sa.trans sb).trans sv).trans su,entered,link,?_,
      rsv.trans ru (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])
        (by simp [Pass.temps,Pass.pointer,Unwind.clobbers]),mu.trans (mv.trans (mb.trans ma))⟩
    exact (ru _ (by decide : Reg.x26 ∉ [.x1,.x10,.x11,.x12,.x13])).trans
      ((rv _ (by decide : Reg.x26 ∉ [.x11,.x12])).trans ptr)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}

structure Stopped (pass : Pass) (s : MachineState) (sp ix m z j : ℕ) : Prop extends
    Fixed pass s sp ix m z where
  pc : s.pc = pass.stop
  count : ∀ flip, pass = .first flip → s.getReg .x12 = addr j

def Cursor (pass : Pass) (s : MachineState) (sp ix m z j cap k : ℕ) :=
  if j = cap ∨ k = 0 then Stopped pass s sp ix m z j
  else JoinReady pass s sp ix m z j k

def Pass.publish (pass : Pass) (s : MachineState) (ix m j g : ℕ) :=
  listPublish s ix pass.counter pass.array m j g

structure Advanced (pass : Pass) (s f : MachineState) (sp ix m z j cap d g : ℕ) : Prop where
  regs : RegsPreserved pass.temps s f
  cursor : Cursor pass f sp ix m z (j+1) cap d
  mem : f.mem = (pass.publish s ix m j g).mem

theorem Fixed.resumeClean (args : Fixed .clean s sp ix m z) (pc : s.pc = 0x4468)
    (hi : ix < 1024) (item : s.getReg .x10 = addr g) (count : s.getMem (rowAddr ix 11) = word j)
    (room : m+j < 86000) (size : s.getMem (rowAddr ix 0) = addr cap)
    (hj : j < cap) (hc : cap ≤ 7859) (idx : s.getReg .x22 = addr k <<< 2)
    (small : k < 86000) (read : s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d)
    (hd : d < 86000) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 14 ∧ Advanced .clean s f sp ix m z j cap d g := by
  obtain ⟨_,list⟩ := args.stage
  obtain ⟨f,c,st,cost,pf,id,rf,mf⟩ := cleanFinish pc hi args.row args.mid item list count room
    size hj hc idx small (fun _ => read) hd
  have regs : RegsPreserved Pass.clean.temps s f :=
    rf.mono (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])
  refine ⟨f,c,st,cost,regs,?_,mf⟩
  rw [Cursor]
  split
  · next full => exact ⟨args.move regs,pf.trans (if_pos full),by intro _ h;cases h⟩
  · next more =>
    exact ⟨args.move regs,pf.trans (if_neg more),id (by omega),by intro _ h;cases h⟩

theorem Fixed.resumeFirst {flip : Bool} (args : Fixed (.first flip) s sp ix m z)
    (pc : s.pc = 0x4984) (hi : ix < 1024) (item : s.getReg .x10 = addr g)
    (count : s.getMem (rowAddr ix 10) = word j) (room : m+j < 86000)
    (size : s.getMem (rowAddr ix 0) = addr cap) (hj : j < cap) (hc : cap ≤ 7859)
    (idx : s.getReg .x26 = addr k <<< 2) (small : k < 86000)
    (read : s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d) (hd : d < 86000) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 12 ∧ Advanced (.first flip) s f sp ix m z j cap d g := by
  obtain ⟨_,list,_,next⟩ := args.stage
  obtain ⟨u,st,pu,id,used,ru,mu⟩ := firstFinish pc hi args.row args.mid item list count room
    idx next small read hd
  have regs : RegsPreserved (Pass.first flip).temps s u :=
    ru.mono (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])
  have fixed := args.move regs
  by_cases no : d = 0
  · refine ⟨u,10,st,by decide,regs,?_,mu⟩
    rw [Cursor,if_pos (.inr no)]
    exact ⟨fixed,pu.trans (if_pos no),fun _ _ => used⟩
  by_cases full : j+1 = cap
  · have eq := publishCap (g:=g) (field:=10) (s:=s) hi (by decide) (by decide)
      firstRoom (by decide) room
    have capAt : u.getMem (rowAddr ix 0) = addr cap := (congrFun mu _).trans (eq.trans size)
    obtain ⟨f,sf,pf,rf,mf⟩ :=
      firstBound (pu.trans (if_neg no)) fixed.row hi used hj capAt hc
    have allRegs : RegsPreserved (Pass.first flip).temps s f := regs.trans rf
      (by simp) (by simp [Pass.temps,Pass.pointer,Unwind.clobbers])
    refine ⟨f,_,st.trans sf,by decide,allRegs,?_,mf.trans mu⟩
    rw [Cursor,if_pos (.inl full)]
    exact ⟨args.move allRegs,pf.trans (if_neg (by omega)),fun _ _ => (rf _ (by decide)).trans used⟩
  · refine ⟨u,10,st,by decide,regs,?_,mu⟩
    rw [Cursor,if_neg (by omega)]
    exact ⟨fixed,pu.trans (if_neg no),id,fun _ _ => used⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)

/-- The low byte of the first key word is the dirty flag. Updating it
must preserve the 32-bit head of bucket zero at offset four. -/
theorem pairMiss_keepsFirst (out : SignerInsert.BatchFresh s sp ix base n x y t pt f node) :
    SignerInsert.firstKey f = SignerInsert.firstKey s := by
  obtain ⟨w,v,c,z,r,ch,u,m,done⟩ := out.trace
  have room := r.pending.frame.space
  apply (done.first room).trans
  apply SignerInsert.firstKey_eq
  exact (congrFun m _).trans (r.low ch _ (by decide))

theorem pairHit_keepsFirst (out : SignerInsert.Reused s f sp ix base n x y t pt e)
    (pairs : Rep s .pairs n pt) (hit : AVL.lookup pt (pairInput s x y) = some e) :
    SignerInsert.firstKey f = SignerInsert.firstKey s := by
  have slot := lt_of_lt_of_le out.bounds.2 out.seen.layout.2.2.2.2
  apply SignerInsert.firstKey_eq
  apply hit_keep out pairs hit
  · rw [ne_eq,BitVec.toNat_eq,(Unwind.valueValid slot).2.2.1.nat]
    change 1891688 ≠ childrenAt _;unfold childrenAt;omega
  · exact .inl (by decide)
  · exact .inl (by decide)

structure InsertResult (s : MachineState) (sp ix base x y : ℕ) (L R : List Node) (es : Entries)
    (p : Key) (f : MachineState) (node : Node) : Prop extends
    PairOutput s sp ix base x y L R es p f node where
  key0 : SignerInsert.firstKey f = SignerInsert.firstKey s

theorem PairCall.runKey (call : PairCall s sp a.t x y) (space : SignerInsert.Space sp)
    (row : Static s pos l (.join b cap lt rt) a)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (old : PairLedger s a.t (Search.Init.base (.join b cap lt rt) a) L R es)
    (room : es.length < 2*cap) (bound : R.length ≤ 15718)
    (cx : Child s L x p.1) (cy : Child s R y p.2) (xs : List Node) :
    Within signImage s (pairOracle (context pos l xs) a.k a.i es p)
      (pairCost es p) (InsertResult s sp a.t (Search.Init.base (.join b cap lt rt) a) x y L R es p) := by
  obtain ⟨t,idx,rep⟩ := old.full
  obtain ⟨pt,known,pairs⟩ := old.pairs
  have layout := AVL.Image.layout (site.room ne) (n:=es.length+1) room
  have source : SignerInsert.Source s sp a.t (Search.Init.base (.join b cap lt rt) a)
      es.length x y t :=
    ⟨space,layout.1,rep,call.pc,call.rsp,call.tree,call.left,call.right,row.base,old.count⟩
  have good : Admits L R p := ⟨cx.mem,cy.mem⟩
  have key := Child.tagEq (p:=p) cx cy
  have flag : s.getMem (addr (treeAt a.t 4)) = 0 := row.flag
  cases h : es.lookup p with
  | some node =>
    have hit : AVL.lookup pt (pairInput s x y) =
        some ⟨pairCode L R p,(es.map Prod.fst).idxOf p+1⟩ := by
      rw [key,known p good,if_pos (present_key h).1]
    obtain ⟨f,c,st,le,out⟩ := source.batchHit cx.bound cy.bound flag call.batch pairs hit
    have result := PairOutput.hit old idx space known pairs h hit rfl out
    simp only [pairOracle,pairCost,h,Option.isSome_some,if_true]
    exact Within.prefix_steps st (Within.ret node ⟨result,pairHit_keepsFirst out pairs hit⟩) le le
  | none =>
    have miss : AVL.lookup pt (pairInput s x y) = none := by
      rw [key,known p good,if_neg (absent_key h)]
    have run := source.batchMiss row.coord cx.bound cy.bound flag call.batch pairs miss cx.value cy.value
    simp only [pairOracle,pairCost,h,Option.isSome_none,ite_false,Bool.false_eq_true]
    exact run.weaken le_rfl (fun _ _ out =>
      ⟨PairOutput.miss old idx rep.valid known pairs.valid bound good key h out,pairMiss_keepsFirst out⟩)

open Memory (tree_valid)
open Unwind (dirtyFlag valueAt)
open SignerInsert (firstKey)

theorem PairSparse.next (h : PairSparse ix g s f) (hi : ix < 1024) (id : i < 160000) :
    f.getWord32 (ptr32 nextBase i) = s.getWord32 (ptr32 nextBase i) := by
  have a := tree_valid hi (f:=7) (by decide)
  have ok := (SignerFill.linkBounds id).1.floor
  change f.getWord32 (addr (SignerFill.nextBase+4*i)) = s.getWord32 (addr (SignerFill.nextBase+4*i))
  unfold MachineState.getWord32
  rw [h]
  · constructor
    all_goals try rw [ok]
    · unfold SignerFill.nextBase;omega
    · rw [ne_eq,BitVec.toNat_eq,ok,a.1.nat];unfold SignerFill.nextBase;omega
    · unfold dirtyFlag SignerFill.nextBase;omega
    · unfold SignerFill.nextBase;omega
    · unfold SignerFill.nextBase valueAt;omega
    · unfold SignerFill.nextBase;omega
    · unfold SignerFill.nextBase;omega
  · exact .inl (by rw [ok];unfold SignerFill.nextBase;omega)

theorem PairSparse.entry (h : PairSparse ix g s f) (hi : ix < 1024)
    (eq : firstKey f = firstKey s) {i : ℕ} (id : i < 160000) :
    SignerFill.entry f i = SignerFill.entry s i := by
  by_cases e : i = 0
  · subst i;exact eq
  have a := tree_valid hi (f:=7) (by decide)
  have ok := (SignerFill.keyBounds id).1.floor
  unfold SignerFill.entry MachineState.getWord32 SignerFill.key
  rw [h]
  constructor
  all_goals try rw [ok]
  · unfold SignerFill.keysBase;omega
  · rw [ne_eq,BitVec.toNat_eq,ok,a.1.nat];unfold SignerFill.keysBase;omega
  · unfold dirtyFlag SignerFill.keysBase;omega
  · unfold SignerFill.keysBase;omega
  · unfold SignerFill.keysBase valueAt;omega
  · unfold SignerFill.keysBase;omega
  · unfold SignerFill.keysBase;omega
  · exact .inl (by rw [ok];unfold SignerFill.keysBase;omega)

theorem PairSparse.lastId (h : PairSparse ix g s f) (hi : ix < 1024) (hg : g < 160000)
    {i : ℕ} (id : i < 160000) : SignerFill.lastId f i = SignerFill.lastId s i := by
  have a := tree_valid hi (f:=7) (by decide)
  have ok := (SignerFill.tailBounds id).1.floor
  unfold SignerFill.lastId MachineState.getWord32 SignerFill.tail
  rw [h]
  constructor
  all_goals try rw [ok]
  · unfold SignerFill.hitsBase;omega
  · rw [ne_eq,BitVec.toNat_eq,ok,a.1.nat];unfold SignerFill.hitsBase;omega
  · unfold dirtyFlag SignerFill.hitsBase;omega
  · unfold SignerFill.hitsBase;omega
  · unfold SignerFill.hitsBase valueAt;omega
  · unfold SignerFill.hitsBase;omega
  · unfold SignerFill.hitsBase;omega
  · exact .inr (by rw [ok];unfold SignerFill.hitsBase;omega)


end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)

def Pass.tailCost : Pass → ℕ
  | .first _ => 12
  | .clean => 14

theorem Pass.feeEq (pass : Pass) (fee : ℕ) :
    pass.fee+fee = pass.setup+(fee+pass.tailCost) := by
  cases pass <;> simp only [Pass.fee,setup,tailCost] <;> omega

theorem PairLedger.congr (old : PairLedger s ix base L R es) (eq : u.mem = s.mem) :
    PairLedger u ix base L R es := by
  have keep := (PairMemory.refl s).congr eq
  obtain ⟨_,_,values⟩ := old.book.tree
  have bound := values.layout.2.2.2.2
  obtain ⟨pt,idx,rep⟩ := old.pairs
  exact ⟨(congrFun eq _).trans old.count,fun j hj => keep.value (by omega) (old.stored j hj),
    keep.book old.book,pt,idx,Unwind.rep_mem rep eq⟩

theorem Child.congr (old : Child s vs i node) (eq : u.mem = s.mem) : Child u vs i node := by
  have keep := (PairMemory.refl s).congr eq
  exact ⟨old.bound,keep.value old.bound old.value,old.mem,(keep.mark old.bound).owner.trans old.owner⟩

theorem Pass.safe (pass : Pass) : pass.pointer ∉ Unwind.clobbers := by
  cases pass <;> simp [pointer,Unwind.clobbers]

theorem Entered.after (insertion : Entered pass s u sp ix x y k)
    (ready : JoinReady pass s sp ix m z j k)
    (post : InsertResult u sp ix base x y L R es p w node)
    (used : s.getMem (rowAddr ix pass.counter) = word j)
    (room : m+j < 86000) (size : s.getMem (rowAddr ix 0) = addr cap)
    (hj : j < cap) (hc : cap ≤ 7859) (small : k < 86000)
    (read : s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d) (hd : d < 86000) :
    ∃ f c, Steps signImage w c c f ∧ c ≤ pass.tailCost ∧
      Advanced pass w f sp ix m z j cap d (pairSlot base es p) := by
  have hi := post.frame.hi
  have kept : RegsPreserved pass.temps s w :=
    insertion.saved.trans post.frame.regs (by simp)
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have args := ready.toFixed.move kept
  have ptr := (post.frame.regs _ pass.safe).trans insertion.ptr
  have row (i : ℕ) (bound : i < 14) (ne : i ≠ 7) :
      w.getMem (rowAddr ix i) = s.getMem (rowAddr ix i) := by
    rw [row_at]
    exact (post.frame.sparse.row hi hi bound (.inr ne)).trans (congrFun insertion.mem _)
  have fields := pass.field
  have count := (row pass.counter (by omega) (by omega)).trans used
  have capAt := (row 0 (by decide) (by decide)).trans size
  have next : w.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d := by
    rw [post.frame.sparse.next hi (by omega)]
    unfold MachineState.getWord32 MachineState.getMem
    rw [insertion.mem];exact read
  have pc : w.pc = pass.link := by
    rw [post.ret.pc,insertion.link];cases pass <;> simp only [Pass.link] <;> decide
  cases pass with
  | clean =>
    exact args.resumeClean pc hi post.ret.result count room capAt hj hc ptr small next hd
  | first flip =>
    exact args.resumeFirst pc hi post.ret.result count room capAt hj hc ptr small next hd

structure Played (pass : Pass) (s : MachineState) (sp ix base m z j cap d x y : ℕ)
    (L R : List Node) (es : Entries) (p : Key) (f : MachineState) (node : Node) : Prop where
  regs : RegsPreserved pass.temps s f
  cursor : Cursor pass f sp ix m z (j+1) cap d
  trace : ∃ u w, u.mem = s.mem ∧ InsertResult u sp ix base x y L R es p w node ∧
    f.mem = (pass.publish w ix m j (pairSlot base es p)).mem

theorem JoinReady.play (ready : JoinReady pass s sp a.t m (pass.current x y) j k)
    (space : SignerInsert.Space sp) (row : Static s pos l (.join b cap lt rt) a)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (old : PairLedger s a.t (Search.Init.base (.join b cap lt rt) a) L R es)
    (room : es.length < 2*cap) (bound : R.length ≤ 15718)
    (cx : Child s L x p.1) (cy : Child s R y p.2) (xs : List Node)
    (used : s.getMem (rowAddr a.t pass.counter) = word j)
    (valid : m+j < 86000) (yes : j < cap) (small : k < 86000)
    (read : s.getWord32 (ptr32 pass.array k) = BitVec.ofNat 32 (pass.peer x y))
    (next : s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 d) (hd : d < 86000) :
    Within signImage s (pairOracle (context pos l xs) a.k a.i es p)
      (pass.fee+pairCost es p)
      (Played pass s sp a.t (Search.Init.base (.join b cap lt rt) a) m (pass.current x y)
        j cap d x y L R es p) := by
  have size : s.getMem (rowAddr a.t 0) = addr cap := by rw [row_at];exact row.cap
  have limit : cap ≤ 7859 := (site.room ne).limit
  obtain ⟨u,st,entered⟩ := ready.invoke site.high ne yes limit size small read cx.bound cy.bound
  have fixed := ((PairMemory.refl s).congr entered.mem).static site row
  have run := entered.call.runKey space fixed site ne (old.congr entered.mem) room bound
    (cx.congr entered.mem) (cy.congr entered.mem) xs
  rw [Pass.feeEq]
  refine Within.prefix_steps st (run.suffix_steps ?_) le_rfl le_rfl
  intro w node post
  obtain ⟨f,c,sf,le,out⟩ := entered.after ready post used valid size yes limit small next hd
  have keep : RegsPreserved pass.temps s w :=
    entered.saved.trans post.frame.regs (by simp)
      (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  exact ⟨f,c,c,sf,le,le,fun _ h => (out.regs _ h).trans (keep _ h),out.cursor,
    u,w,entered.mem,post,out.mem⟩


end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)


structure Posted (pass : Pass) (s f : MachineState) (ix m j g : ℕ) : Prop where
  hi : ix < 1024
  valid : m+j < 86000
  mem : f.mem = (pass.publish s ix m j g).mem

theorem Posted.off (post : Posted pass s f ix m j g) (q : Word) (ne : q ≠ rowAddr ix pass.counter)
    (away : q.toNat < 12022128 ∨ 12710128 ≤ q.toNat) : f.getMem q = s.getMem q := by
  have bound := pass.far
  have valid := post.valid
  change f.mem _ = _
  rw [post.mem]
  refine (MachineState.getMem_setMem_ne ?_).trans (MachineState.getMem_setMem_ne ne)
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat pass.room valid.le]
  omega

theorem Posted.row (post : Posted pass s f ix m j g) (hi : i < 1024) (hk : k < 14)
    (ne : i ≠ ix ∨ k ≠ pass.counter) :
    f.getMem (rowAddr i k) = s.getMem (rowAddr i k) := by
  have field := pass.field
  have ixh := post.hi
  exact post.off _ (by rw [ne_eq,BitVec.toNat_eq,row_nat hi hk,row_nat post.hi (by omega)];omega)
    (.inl (by rw [row_nat hi hk];omega))

theorem Posted.entry (post : Posted pass s f ix m j g) (hi : i < 1024) (hk : k < 14)
    (ne : i ≠ ix ∨ k ≠ pass.counter) :
    f.getMem (SignerFill.field i k) = s.getMem (SignerFill.field i k) := by
  have eq := post.row hi hk ne
  rw [row_at] at eq
  exact eq

theorem Posted.count (post : Posted pass s f ix m j g) :
    f.getMem (rowAddr ix pass.counter) = word (j+1) := by
  have field := pass.field
  have valid := post.valid
  have far := pass.far
  have high := post.hi
  change f.mem _ = _
  rw [post.mem]
  refine (MachineState.getMem_setMem_ne ?_).trans (MachineState.getMem_setMem_eq ..)
  rw [ne_eq,BitVec.toNat_eq,row_nat high (by omega),alignToDword_toNat,ptr32_nat pass.room valid.le]
  omega

theorem Posted.current (post : Posted pass s f ix m j g) :
    f.getWord32 (ptr32 pass.array (m+j)) = BitVec.ofNat 32 g := by
  have eq : f.getWord32 (ptr32 pass.array (m+j)) =
      (pass.publish s ix m j g).getWord32 (ptr32 pass.array (m+j)) := by
    simp only [MachineState.getWord32,MachineState.getMem,post.mem]
  rw [eq];exact Search.store32_same _ _ _

theorem Posted.elsewhere {other : Pass} (post : Posted pass s f ix m j g)
    (hi : i < 86000) (ne : other.array ≠ pass.array ∨ i ≠ m+j) :
    f.getWord32 (ptr32 other.array i) = s.getWord32 (ptr32 other.array i) := by
  have valid := post.valid
  have a := ptr32_nat pass.room valid.le
  have c := ptr32_nat other.room hi.le
  have modA := pass.room.1
  have modC := other.room.1
  have sep : ptr32 other.array i ≠ ptr32 pass.array (m+j) := by
    rw [ne_eq,BitVec.toNat_eq,a,c]
    cases pass <;> cases other <;> simp only [Pass.array,firstBase,cleanBase] at ne ⊢ <;> omega
  have eq : f.getWord32 (ptr32 other.array i) =
      (pass.publish s ix m j g).getWord32 (ptr32 other.array i) := by
    simp only [MachineState.getWord32,MachineState.getMem,post.mem]
  rw [eq,Pass.publish,listPublish,Search.store32_other _ _ _
    _ (by rw [a];omega) (by rw [c];omega) sep]
  have fields := pass.field
  have far := other.far
  have top := post.hi
  rw [MachineState.getWord32,MachineState.getMem_setMem_ne]
  · rfl
  · rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,c,row_nat top (by omega)];omega

theorem Posted.tables (post : Posted pass s f ix m j g) (q : Word)
    (lo : 2646392 ≤ q.toNat) (hi : q.toNat < 12022128) : f.getMem q = s.getMem q := by
  have fields := pass.field
  have top := post.hi
  exact post.off q (by rw [ne_eq,BitVec.toNat_eq,row_nat top (by omega)];omega) (.inl hi)

theorem Posted.globals (post : Posted pass s f ix m j g) (q : Word) (lo : q.toNat < 2531704) :
    f.getMem q = s.getMem q := by
  have fields := pass.field
  exact post.off q (by rw [ne_eq,BitVec.toNat_eq,row_nat post.hi (by omega)];omega)
    (.inl (by omega))

theorem Posted.next (post : Posted pass s f ix m j g) (small : k < 86000) :
    f.getWord32 (ptr32 nextBase k) = s.getWord32 (ptr32 nextBase k) := by
  have p := ptr32_nat nextRoom (i:=k) (by omega)
  rw [MachineState.getWord32,post.tables _ (by rw [alignToDword_toNat,p];unfold nextBase;omega)
    (by rw [alignToDword_toNat,p];unfold nextBase;omega)]
  rfl

theorem Posted.rep {tab : Table} (post : Posted pass s f ix m j g)
    (old : Rep s tab n t) : Rep f tab n t :=
  old.stable (fun q lo hi => post.tables q (by omega) (by omega))

theorem Posted.value (post : Posted pass s f ix m j g) (hi : i < 160000)
    (old : SignerInsert.Value s i node) : SignerInsert.Value f i node :=
  old.move hi (fun _ a lo up => post.tables _ (by rw [a.nat];omega) (by rw [a.nat];omega))

theorem Posted.mark (post : Posted pass s f ix m j g) (hi : i < 160000) : MarkedAt s f i :=
  .isolated hi (fun q lo hi => post.tables q (by omega) (by omega))

theorem Posted.book (post : Posted pass s f ix m j g) (book : Book s i base vs) :
    Book f i base vs := by
  obtain ⟨_,_,rep⟩ := book.tree
  have lim := rep.layout.2.2.2.2
  exact book.move (fun _ hj => post.mark (by omega)) (fun _ old => post.rep old)

theorem Posted.ledger (post : Posted pass s f ix m j g) (old : PairLedger s ix base L R es) :
    PairLedger f ix base L R es := by
  obtain ⟨_,_,rep⟩ := old.book.tree
  obtain ⟨pt,known,mem⟩ := old.pairs
  have lim := rep.layout.2.2.2.2
  have fields := pass.field
  exact ⟨(post.entry post.hi (by decide) (.inr (by omega))).trans old.count,
    fun _ hi => post.value (by omega) (old.stored _ hi),post.book old.book,pt,known,post.rep mem⟩

theorem Posted.coords {k tr : ℕ} (post : Posted pass s f ix m j g) (hi : i < 1024)
    (old : SignerInsert.Coordinates s i l tr k n) : SignerInsert.Coordinates f i l tr k n := by
  have := old.layer
  have fields := pass.field
  exact ⟨old.layer,old.tree,old.positive,old.size,old.width,
    ⟨(post.globals _ (by decide)).trans old.globals.1,
     (post.globals _ (by rw [addr,BitVec.toNat_ofNat];omega)).trans old.globals.2⟩,
    (post.entry hi (by decide) (.inr (by omega))).trans old.height,
    (post.entry hi (by decide) (.inr (by omega))).trans old.index⟩

theorem Posted.static {tree : Tr} (post : Posted pass s f ix m j g) (hi : a.t < 1024)
    (old : Static s pos l tree a) : Static f pos l tree a := by
  have fields := pass.field
  exact ⟨(post.entry hi (by decide) (.inr (by omega))).trans old.cap,
    (post.entry hi (by decide) (.inr (by omega))).trans old.mask,post.coords hi old.coord,
    (post.entry hi (by decide) (.inr (by omega))).trans old.flag,
    (post.entry hi (by decide) (.inr (by omega))).trans old.base,
    (post.entry hi (by decide) (.inr (by omega))).trans old.bid,
    (post.entry hi (by decide) (.inr (by omega))).trans old.slots⟩

theorem Posted.children (post : Posted pass s f ix m j g) (id : i < 160000) :
    f.getMem (addr (childrenAt i)) = s.getMem (addr (childrenAt i)) := by
  obtain ⟨_,_,ptr,lo,up,offset⟩ := Unwind.valueValid id
  exact post.tables _ (by rw [ptr.nat];omega) (by rw [ptr.nat];omega)

theorem Posted.outer (post : Posted pass s f ix m j g) (q : Word) (up : 12710128 ≤ q.toNat) :
    f.getMem q = s.getMem q := by
  have fields := pass.field
  have top := post.hi
  exact post.off _ (by rw [ne_eq,BitVec.toNat_eq,row_nat top (by omega)];omega) (.inr up)

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)

variable {other : Pass}

structure Passage (pass : Pass) (s f : MachineState) (sp ix base m j n g : ℕ) : Prop where
  valid : m+j < 86000
  slot : base ≤ g ∧ g < base+n
  bound : base+n ≤ 160000
  regs : RegsPreserved pass.temps s f
  between : ∃ u w, u.mem = s.mem ∧ PairFrame u w sp ix base n g ∧
    SignerInsert.firstKey w = SignerInsert.firstKey u ∧ Posted pass w f ix m j g

theorem Played.passage (out : Played pass s sp ix base m z j cap d x y L R es p f node)
    (valid : m+j < 86000) :
    Passage pass s f sp ix base m j (resultEntries es p node).length (pairSlot base es p) := by
  obtain ⟨u,w,h,post,mf⟩ := out.trace
  obtain ⟨_,_,rep⟩ := post.data.full
  exact ⟨valid,post.bounds,rep.layout.2.2.2.2,out.regs,u,w,h,post.frame,post.key0,post.frame.hi,valid,mf⟩

theorem Played.ledger (out : Played pass s sp ix base m z j cap d x y L R es p f node)
    (valid : m+j < 86000) : PairLedger f ix base L R (resultEntries es p node) := by
  obtain ⟨u,w,h,post,mf⟩ := out.trace
  have write : Posted pass w f ix m j (pairSlot base es p) := ⟨post.frame.hi,valid,mf⟩
  exact write.ledger post.data

theorem Played.link (out : Played pass s sp ix base m z j cap d x y L R es p f node)
    (valid : m+j < 86000) :
    f.getMem (addr (childrenAt (pairSlot base es p))) = Unwind.children x y := by
  obtain ⟨u,w,h,post,mf⟩ := out.trace
  obtain ⟨_,_,rep⟩ := post.data.full
  have slot := lt_of_lt_of_le post.bounds.2 rep.layout.2.2.2.2
  have write : Posted pass w f ix m j (pairSlot base es p) := ⟨post.frame.hi,valid,mf⟩
  exact (write.children slot).trans post.child

theorem Passage.static {tree : Tr} (run : Passage pass s f sp ix base m j n g)
    (site : SignerFill.Model.Site l tree a) (old : Static s pos l tree a) :
    Static f pos l tree a := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  exact write.static site.high (frame.static site.high (((PairMemory.refl s).congr mu).static site old))

theorem Passage.count (run : Passage pass s f sp ix base m j n g) :
    f.getMem (rowAddr ix pass.counter) = word (j+1) := by
  obtain ⟨_,_,_,_,_,write⟩ := run.between
  exact write.count

theorem Passage.current (run : Passage pass s f sp ix base m j n g) :
    f.getWord32 (ptr32 pass.array (m+j)) = BitVec.ofNat 32 g := by
  obtain ⟨_,_,_,_,_,write⟩ := run.between
  exact write.current

theorem Passage.next (run : Passage pass s f sp ix base m j n g) (hk : k < 86000) :
    f.getWord32 (ptr32 nextBase k) = s.getWord32 (ptr32 nextBase k) := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  rw [write.next hk,frame.sparse.next frame.hi (by omega)]
  simp only [MachineState.getWord32,MachineState.getMem,mu]

theorem Passage.elsewhere (run : Passage pass s f sp ix base m j n g)
    (hk : k < 86000) (ne : other.array ≠ pass.array ∨ k ≠ m+j) :
    f.getWord32 (ptr32 other.array k) = s.getWord32 (ptr32 other.array k) := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  have addr := ptr32_nat other.room hk.le
  have far := other.far
  rw [write.elsewhere hk ne,MachineState.getWord32,frame.lists _
    (by rw [alignToDword_toNat,addr];omega) (by rw [alignToDword_toNat,addr];omega)]
  simp only [MachineState.getWord32,MachineState.getMem,mu]

theorem Passage.mark (run : Passage pass s f sp ix base m j n g)
    (id : i < 160000) (off : i < base ∨ base+n ≤ i) : MarkedAt s f i := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  exact (((PairMemory.refl s).congr mu).mark id).trans ((frame.marks id off).trans (write.mark id))

theorem Passage.value (run : Passage pass s f sp ix base m j n g)
    (id : i < 160000) (ne : i ≠ g) (old : SignerInsert.Value s i node) :
    SignerInsert.Value f i node := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  exact write.value id (frame.sparse.value frame.hi id ne (((PairMemory.refl s).congr mu).value id old))

theorem Passage.child (run : Passage pass s f sp ix base m j n g)
    (low : i < base) (old : Child s vs i node) : Child f vs i node := by
  have ne : i ≠ g := by have := run.slot.1;omega
  exact ⟨old.bound,run.value old.bound ne old.value,old.mem,
    (run.mark old.bound (.inl low)).owner.trans old.owner⟩

theorem Played.found (out : Played pass s sp ix base m z j cap d x y L R es p f node) :
    (resultEntries es p node).lookup p = some node := by
  obtain ⟨_,_,_,res,_⟩ := out.trace
  exact res.found

theorem Passage.row (run : Passage pass s f sp ix base m j n g) (hi : i < 1024)
    (hk : k < 14) (away : i ≠ ix ∨ (k ≠ 7 ∧ k ≠ pass.counter)) :
    f.getMem (rowAddr i k) = s.getMem (rowAddr i k) := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  rw [write.row hi hk (away.imp_right And.right),row_at]
  exact (frame.sparse.row frame.hi hi hk (away.imp_right And.left)).trans (congrFun mu _)

theorem Passage.children (run : Passage pass s f sp ix base m j n g)
    (id : i < 160000) (ne : i ≠ g) :
    f.getMem (addr (childrenAt i)) = s.getMem (addr (childrenAt i)) := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  rw [write.children id,frame.sparse.children frame.hi id ne]
  exact congrFun mu _

theorem Passage.rep (run : Passage pass s f sp ix base m j n g)
    {b : ℕ} (sep : Memory.Apart (.seen i b) k (.seen ix base) n) (old : Rep s (.seen i b) k t) :
    Rep f (.seen i b) k t := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  exact write.rep (frame.other sep (Unwind.rep_mem old mu))

theorem Passage.globals (run : Passage pass s f sp ix base m j n g)
    (q : Word) (lo : q.toNat < 1891688) : f.getMem q = s.getMem q := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  rw [write.globals _ (by omega),frame.sparse.globals frame.hi q lo]
  exact congrFun mu _

theorem Passage.stack (run : Passage pass s f sp ix base m j n g)
    (space : SignerInsert.Space sp) (q : Word) (hi : sp+192 ≤ q.toNat) :
    f.getMem q = s.getMem q := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  have := space.below.extra
  rw [write.outer q (by omega),frame.stack q hi]
  exact congrFun mu _

theorem Passage.head (run : Passage pass s f sp ix base m j n g) (hi : i < 160000) :
    SignerFill.entry f i = SignerFill.entry s i := by
  obtain ⟨u,w,mu,frame,eq,write⟩ := run.between
  have ok := (SignerFill.keyBounds hi).1.floor
  have keep : SignerFill.entry f i = SignerFill.entry w i := by
    unfold SignerFill.entry MachineState.getWord32 SignerFill.key
    rw [write.globals _ (by rw [ok];unfold SignerFill.keysBase;omega)]
  rw [keep,frame.sparse.entry frame.hi eq hi]
  simp only [SignerFill.entry,MachineState.getWord32,MachineState.getMem,mu]

theorem Passage.tail (run : Passage pass s f sp ix base m j n g) (hi : i < 160000) :
    SignerFill.lastId f i = SignerFill.lastId s i := by
  obtain ⟨u,w,mu,frame,_,write⟩ := run.between
  have ok := (SignerFill.tailBounds hi).1.floor
  have keep : SignerFill.lastId f i = SignerFill.lastId w i := by
    unfold SignerFill.lastId MachineState.getWord32 SignerFill.tail
    rw [write.tables _ (by rw [ok];unfold SignerFill.hitsBase;omega)
      (by rw [ok];unfold SignerFill.hitsBase;omega)]
  rw [keep,frame.sparse.lastId frame.hi (lt_of_lt_of_le run.slot.2 run.bound) hi]
  simp only [SignerFill.lastId,MachineState.getWord32,MachineState.getMem,mu]

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)

variable {other : Pass}


/-- One bucket visit, with the ordered key, child IDs, and next list index.
The index in the bucket is an index into the corresponding global array. -/
structure Visit where
  key : Key
  x : ℕ
  y : ℕ
  next : ℕ

variable {vst : Visit} {visits : List Visit}

structure VisitAt (pass : Pass) (s : MachineState) (base m z k : ℕ) (L R : List Node)
    (vst : Visit) : Prop where
  nonzero : k ≠ 0
  before : k < m
  small : k < 86000
  next : vst.next < 86000
  active : pass.current vst.x vst.y = z
  left : vst.x < base
  right : vst.y < base
  cx : Child s L vst.x vst.key.1
  cy : Child s R vst.y vst.key.2
  target : s.getWord32 (ptr32 pass.array k) = BitVec.ofNat 32 (pass.peer vst.x vst.y)
  link : s.getWord32 (ptr32 nextBase k) = BitVec.ofNat 32 vst.next

def Route (pass : Pass) (s : MachineState) (base m z cap : ℕ) (L R : List Node) :
    ℕ → ℕ → List Visit → Prop
  | j,k,[] => j = cap ∨ k = 0
  | j,k,v::vs => j < cap ∧ VisitAt pass s base m z k L R v ∧
      Route pass s base m z cap L R (j+1) v.next vs

theorem VisitAt.move (old : VisitAt pass s base m z k L R vst)
    (post : Passage pass s f sp ix base m j n g) : VisitAt pass f base m z k L R vst := by
  have before := old.before
  exact ⟨old.nonzero,old.before,old.small,old.next,old.active,old.left,old.right,
    post.child old.left old.cx,post.child old.right old.cy,
    (post.elsewhere (other:=pass) old.small (.inr (by omega))).trans old.target,
    (post.next old.small).trans old.link⟩

theorem Route.move (old : Route pass s base m z cap L R j k visits)
    (post : Passage pass s f sp ix base m j0 n g) :
    Route pass f base m z cap L R j k visits := by
  induction visits generalizing j k with
  | nil => exact old
  | cons hd tl ih => exact ⟨old.1,old.2.1.move post,ih old.2.2⟩

theorem Route.bound (r : Route pass s base m z cap L R j k visits) (le : j ≤ cap) :
    j+visits.length ≤ cap := by
  induction visits generalizing j k with
  | nil => simpa using le
  | cons hd tl ih =>
    rw [Route] at r
    have rest := ih r.2.2 r.1
    rw [List.length_cons];omega

theorem Route.congr (old : Route pass s base m z cap L R j k visits) (eq : f.mem = s.mem) :
    Route pass f base m z cap L R j k visits := by
  induction visits generalizing j k with
  | nil => exact old
  | cons hd tl ih =>
    obtain ⟨le,h,tail⟩ := old
    exact ⟨le,⟨h.nonzero,h.before,h.small,h.next,h.active,h.left,h.right,
      h.cx.congr eq,h.cy.congr eq,by
        simp only [MachineState.getWord32,MachineState.getMem,eq];exact h.target,
      by simp only [MachineState.getWord32,MachineState.getMem,eq];exact h.link⟩,ih tail⟩

/-- The concrete insertions and list stores, in execution order. -/
inductive Journal (pass : Pass) (sp ix base m z cap : ℕ) (L R : List Node) :
    MachineState → ℕ → Entries → List Visit → MachineState → Entries → Prop where
  | nil {s : MachineState} {j : ℕ} {es : Entries} : Journal pass sp ix base m z cap L R s j es [] s es
  | step {s u f : MachineState} {j : ℕ} {es final : Entries} {tail : List Visit} {node : Node} {vis : Visit} (valid : m+j < 86000)
      (out : Played pass s sp ix base m z j cap vis.next vis.x vis.y L R es vis.key u node)
      (rest : Journal pass sp ix base m z cap L R u (j+1) (resultEntries es vis.key node)
        tail f final) :
      Journal pass sp ix base m z cap L R s j es (vis::tail) f final

abbrev joinBase (a : Search.Init.Args) (b cap : ℕ) (lt rt : Tr) :=
  Search.Init.base (.join b cap lt rt) a

structure InnerResult (pass : Pass) (s : MachineState) (sp m z j : ℕ) (pos : Pos) (l : ℕ)
    (a : Search.Init.Args) (b cap : ℕ) (lt rt : Tr) (L R : List Node)
    (es : Entries) (visits : List Visit) (f : MachineState) (final : Entries) : Prop where
  stop : Stopped pass f sp a.t m z (j+visits.length)
  count : f.getMem (rowAddr a.t pass.counter) = word (j+visits.length)
  row : Static f pos l (.join b cap lt rt) a
  data : PairLedger f a.t (joinBase a b cap lt rt) L R final
  trace : Journal pass sp a.t (joinBase a b cap lt rt) m z cap L R s j es visits f final

theorem resultEntries.len : (resultEntries es p node).length ≤ es.length+1 := by
  unfold resultEntries
  split <;> simp

def Pass.rate (pass : Pass) := pass.fee+2809

theorem Pass.rate_le (pass : Pass) : pass.rate ≤ 2835 := by
  cases pass <;> simp only [Pass.rate,Pass.fee] <;> decide

/-- One complete non-root bucket scan, through the exit to either the outer
loop or the next pass. The semantic computation is precisely the given
segment of `addM`, including keys that cause no oracle query. -/
theorem runInner (xs : List Node) (space : SignerInsert.Space sp)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (row : Static s pos l (.join b cap lt rt) a)
    (old : PairLedger s a.t (joinBase a b cap lt rt) L R es)
    (bound : R.length ≤ 15718) (seats : m+cap ≤ 86000)
    (room : es.length+visits.length ≤ 2*cap)
    (used : s.getMem (rowAddr a.t pass.counter) = word j)
    (go : Cursor pass s sp a.t m z j cap k)
    (route : Route pass s (joinBase a b cap lt rt) m z cap L R j k visits) :
    Within signImage s (S2769.addM (context pos l xs) a.k a.i (visits.map Visit.key) es)
      (pass.rate*visits.length)
      (InnerResult pass s sp m z j pos l a b cap lt rt L R es visits) := by
  induction visits generalizing s es j k with
  | nil =>
    rw [Route] at route
    rw [Cursor,if_pos route] at go
    rw [List.map_nil,S2769.addM,List.length_nil,Nat.mul_zero]
    exact Within.ret es ⟨go,used,row,old,.nil⟩
  | cons vis tail ih =>
    rw [Route] at route
    obtain ⟨yes,here,rest⟩ := route
    rw [Cursor,if_neg (by have := here.nonzero;omega),←here.active] at go
    have valid : m+j < 86000 := by omega
    rw [List.length_cons] at room
    have run := go.play space row site ne old (by omega) bound here.cx here.cy xs used valid yes
      here.small here.target here.link here.next
    rw [List.map_cons,addM_head,List.length_cons,Nat.mul_succ,Nat.add_comm]
    have cost : pass.fee + pairCost es vis.key ≤ pass.rate := by
      unfold Pass.rate pairCost;split <;> omega
    refine (run.weaken cost (fun _ _ r => r)).bind ?_
    intro u node post
    rw [here.active] at post
    have frame := post.passage valid
    have newBound := resultEntries.len (es:=es) (p:=vis.key) (node:=node)
    have next := ih (frame.static site row) (post.ledger valid) (by omega) frame.count
      post.cursor (rest.move frame)
    refine next.weaken le_rfl ?_
    intro f final done
    have len : j+(vis::tail).length = j+1+tail.length := by rw [List.length_cons];omega
    exact ⟨by rw [len];exact done.stop,by rw [len];exact done.count,
      done.row,done.data,.step valid post done.trace⟩


end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels
open S2769 (Tr)
open KeyRoot.Search.Init (word rows fan values buckets mask Below)
open Memory (addr half treeAt)
set_option maxRecDepth 3600
set_option maxHeartbeats 410000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Batch
open S2769 (VT St Half Tr batchM pairs merkleNodeOf)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot
open KeyRoot.Search.Replay (seen)
open SignerFill (field)
open SignerFill.Model (Archive Data Site Permit Same Installed Writes Buffer Ranges TipRange First
  Book Record Examined Physical)
open Memory (Rep)
set_option autoImplicit false

variable {s u v w f : MachineState} {sp ix base n cap l i j x y : ℕ} {a : KeyRoot.Search.Init.Args}
  {pos : Pos} {node : Node} {xs vs : List Node} {t : AVL.Tree}
open Memory (ownerAt Table Layout)
open Unwind (children childrenAt)
open SignerFill.Model (MarkedAt Flags dirty)
variable {L R : List Node} {p : Key} {es : Entries} {pt : AVL.Tree} {e : AVL.Entry} {g : ℕ}

variable {j0 k : ℕ}
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
variable {m d z : ℕ}
open KeyRoot.Search (sw_step trunc_word)
variable {pass : Pass}
variable {lt rt : Tr} {b : ℕ}
open SignerFill.Model (Static)
open Unwind (pairInput)

variable {other : Pass}

variable {final : Entries} {vst : Visit} {visits : List Visit}

def Pass.beginAt : Pass → Word
  | .first _ => 0x4930
  | .clean => 0x4444

def Pass.allTemps : Pass → List Reg
  | .first flip => (Pass.first flip).temps
  | .clean => .x24 :: Pass.clean.temps

theorem Pass.sub (pass : Pass) : ∀ r ∈ pass.temps, r ∈ pass.allTemps := by
  cases pass with
  | first _ => exact fun _ h => h
  | clean => exact fun _ h => List.mem_cons_of_mem _ h

theorem Journal.regs (h : Journal pass sp ix base m z cap L R s j es visits f final) :
    RegsPreserved pass.temps s f := by
  induction h with
  | nil => exact RegsPreserved.refl _ _
  | step _ out _ ih => exact fun _ r => (ih _ r).trans (out.regs _ r)

/-- Boundary immediately after appending to the first-pass source bucket,
or after finding the head of the right bucket for the clean pass. -/
structure BucketStart (pass : Pass) (s : MachineState) (sp ix m z j k : ℕ) : Prop where
  pc : s.pc = pass.beginAt
  rsp : s.getReg .x2 = cell (addr sp) 24
  tree : s.getReg .x9 = addr ix
  row : s.getReg .x20 = rowAddr ix 0
  mid : s.getReg .x21 = word m
  ptr : s.getReg pass.pointer = addr k
  stage : match pass with
    | .first flip => s.getReg .x23 = addr z ∧ s.getReg .x24 = word firstBase ∧
        s.getReg .x25 = (if flip then 1 else 0) ∧ s.getReg .x27 = word nextBase ∧
        s.getReg .x12 = addr j
    | .clean => s.getReg .x18 = addr z ∧ s.getReg .x27 = word cleanBase

theorem BucketStart.nonempty (h : BucketStart pass s sp ix m z j k)
    (hit : k ≠ 0) (small : k < 86000) (hz : z < 160000) :
    ∃ u c, Steps signImage s c c u ∧ c ≤ 3 ∧ JoinReady pass u sp ix m z j k ∧
      RegsPreserved pass.allTemps s u ∧ u.mem = s.mem := by
  cases pass with
  | first flip =>
    obtain ⟨item,list,dir,next,count⟩ := h.stage
    obtain ⟨u,st,pc,regs,mem⟩ := firstBegin h.pc h.ptr small
    refine ⟨u,1,st,by decide,⟨⟨?_,?_,?_,?_,?_⟩,pc.trans (if_neg hit),?_,?_⟩,
      regs.mono (by simp),mem⟩
    · exact (regs _ (by decide)).trans h.rsp
    · exact (regs _ (by decide)).trans h.tree
    · exact (regs _ (by decide)).trans h.row
    · exact (regs _ (by decide)).trans h.mid
    · exact ⟨(regs _ (by decide)).trans item,(regs _ (by decide)).trans list,
        (regs _ (by decide)).trans dir,(regs _ (by decide)).trans next⟩
    · exact (regs _ (by simp)).trans h.ptr
    · exact fun _ _ => (regs _ (by decide)).trans count
  | clean =>
    obtain ⟨item,list⟩ := h.stage
    obtain ⟨v,sv,pv,rv,mv⟩ := cleanBegin h.pc h.ptr small
    obtain ⟨u,su,pu,id,ru,mu⟩ := cleanSetup (pv.trans (if_neg hit))
      ((rv _ (by decide)).trans item) hz
    have regs : RegsPreserved [.x24] s u := rv.trans ru (by simp) (by simp)
    exact ⟨u,_,sv.trans su,by decide,
      ⟨⟨(regs _ (by decide)).trans h.rsp,(regs _ (by decide)).trans h.tree,
        (regs _ (by decide)).trans h.row,(regs _ (by decide)).trans h.mid,
        id,(regs _ (by decide : Reg.x27 ∉ [.x24])).trans list⟩,
       pu,(regs _ (by decide)).trans h.ptr,by intro _ e;cases e⟩,
      regs.mono (by simp [Pass.allTemps]),mu.trans mv⟩

theorem BucketStart.empty (h : BucketStart pass s sp ix m z j k)
    (hi : ix < 1024) (size : s.getMem (rowAddr ix 0) = addr cap)
    (limit : cap ≤ 7859) (small : k < 86000)
    (nil : j = cap ∨ k = 0) (ok : pass = .clean → j < cap) :
    ∃ u c, Steps signImage s c c u ∧ c ≤ 3 ∧ u.pc = pass.stop ∧
      (∀ flip, pass = .first flip → u.getReg .x12 = addr j) ∧
      RegsPreserved pass.allTemps s u ∧ u.mem = s.mem := by
  cases pass with
  | clean =>
    have e : k = 0 := by have := ok rfl;omega
    obtain ⟨v,sv,pv,rv,mv⟩ := cleanBegin h.pc h.ptr small
    exact ⟨v,1,sv,by decide,pv.trans (if_pos e),(fun _ no => nomatch no),rv.mono (by simp),mv⟩
  | first flip =>
    obtain ⟨_,_,_,_,count⟩ := h.stage
    obtain ⟨v,sv,pv,rv,mv⟩ := firstBegin h.pc h.ptr small
    have cnt := (rv _ (by decide)).trans count
    by_cases zero : k = 0
    · exact ⟨v,1,sv,by decide,pv.trans (if_pos zero),fun _ _ => cnt,rv.mono (by simp),mv⟩
    have full : j = cap := by omega
    obtain ⟨f,sf,pf,rf,mf⟩ := firstBound (pv.trans (if_neg zero))
      ((rv _ (by decide)).trans h.row) hi cnt full.le ((congrFun mv _).trans size) limit
    exact ⟨f,_,sv.trans sf,by decide,pf.trans (if_neg (by omega)),
      fun _ _ => (rf _ (by decide)).trans cnt,
      rv.trans rf (by simp) (by simp [Pass.allTemps,Pass.temps,Pass.pointer,Unwind.clobbers]),mf.trans mv⟩

structure BucketResult (pass : Pass) (s : MachineState) (sp m z j : ℕ) (pos : Pos) (l : ℕ)
    (a : Search.Init.Args) (b cap : ℕ) (lt rt : Tr) (L R : List Node)
    (es : Entries) (visits : List Visit) (f : MachineState) (final : Entries) : Prop where
  pc : f.pc = pass.stop
  counter : ∀ flip, pass = .first flip → f.getReg .x12 = addr (j+visits.length)
  regs : RegsPreserved pass.allTemps s f
  count : f.getMem (rowAddr a.t pass.counter) = word (j+visits.length)
  row : Static f pos l (.join b cap lt rt) a
  data : PairLedger f a.t (joinBase a b cap lt rt) L R final
  trace : ∃ u, u.mem = s.mem ∧ Journal pass sp a.t (joinBase a b cap lt rt)
    m z cap L R u j es visits f final

/-- Full inner bucket loop from the post-push discovery branch (0x4930) or
clean head test (0x4444), including null heads and discovery at capacity. -/
theorem runBucket (xs : List Node) (space : SignerInsert.Space sp)
    (site : SignerFill.Model.Site l (.join b cap lt rt) a) (ne : a.t ≠ 1)
    (row : Static s pos l (.join b cap lt rt) a)
    (old : PairLedger s a.t (joinBase a b cap lt rt) L R es)
    (bound : R.length ≤ 15718) (seats : m+cap ≤ 86000)
    (room : es.length+visits.length ≤ 2*cap)
    (used : s.getMem (rowAddr a.t pass.counter) = word j)
    (start : BucketStart pass s sp a.t m z j k)
    (small : k < 86000) (hz : z < 160000) (openClean : pass = .clean → j < cap)
    (route : Route pass s (joinBase a b cap lt rt) m z cap L R j k visits) :
    Within signImage s (S2769.addM (context pos l xs) a.k a.i (visits.map Visit.key) es)
      (3+pass.rate*visits.length)
      (BucketResult pass s sp m z j pos l a b cap lt rt L R es visits) := by
  by_cases empty : visits = []
  · subst visits
    have size : s.getMem (rowAddr a.t 0) = addr cap := by rw [row_at];exact row.cap
    obtain ⟨f,c,st,le,pc,cnt,regs,mem⟩ := start.empty site.high size (site.room ne).limit
      small route openClean
    rw [List.map_nil,S2769.addM,List.length_nil,Nat.mul_zero]
    exact Within.prefix_steps st (Within.ret es ⟨pc,cnt,regs,(congrFun mem _).trans used,
      ((PairMemory.refl s).congr mem).static site row,old.congr mem,f,mem,.nil⟩) le le
  · have yes : j < cap ∧ k ≠ 0 := by
      cases visits with
      | nil => contradiction
      | cons v vs => rw [Route] at route;exact ⟨route.1,route.2.1.nonzero⟩
    obtain ⟨u,c,st,le,ready,regs,mem⟩ := start.nonempty yes.2 small hz
    have go : Cursor pass u sp a.t m z j cap k := by rw [Cursor,if_neg (by omega)];exact ready
    have run := runInner xs space site ne (((PairMemory.refl s).congr mem).static site row)
      (old.congr mem) bound seats room ((congrFun mem _).trans used) go (route.congr mem)
    refine Within.prefix_steps st (run.weaken le_rfl ?_) le le
    intro f final result
    exact ⟨result.stop.pc,result.stop.count,regs.trans result.trace.regs (by simp) pass.sub,
      result.count,result.row,result.data,u,mem,result.trace⟩


end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}

/-- The two child queues are reused, but the value table, pair index, result lists and stack survive. -/
structure BucketFrame (s u : MachineState) (start n base endId : ℕ) : Prop where
  mem : ∀ q : Word, q.toNat < 1891688 ∨ 2531696 ≤ q.toNat ∧ q.toNat < 2646400 ∨
    3286400 ≤ q.toNat ∧ q.toNat < 10889624 ∨ 11529624 ≤ q.toNat → u.getMem q = s.getMem q
  status : u.getByte 1891688 = s.getByte 1891688
  keys : ∀ j, j < 160000 → ¬ (start ≤ j ∧ j < start+n) → entry u j = entry s j
  tails : ∀ j, j < 160000 → ¬ (start ≤ j ∧ j < start+n) → lastId u j = lastId s j
  links : ∀ j, j < 160000 → ¬ (base ≤ j ∧ j < endId) → SignerFill.nextId u j = SignerFill.nextId s j

theorem BucketFrame.ofMem (h : u.mem = s.mem) : BucketFrame s u start n base endId := by
  constructor <;> intros <;> simp only [SignerFill.entry,lastId,SignerFill.nextId,MachineState.getWord32,
    MachineState.getByte,MachineState.getMem,h]

theorem BucketFrame.trans (h : BucketFrame s u start n base endId)
    (g : BucketFrame u v start n base endId) : BucketFrame s v start n base endId :=
  ⟨fun q p => (g.mem q p).trans (h.mem q p),g.status.trans h.status,
   fun j hj no => (g.keys j hj no).trans (h.keys j hj no),
   fun j hj no => (g.tails j hj no).trans (h.tails j hj no),
   fun j hj no => (g.links j hj no).trans (h.links j hj no)⟩

theorem ResetRange.frame (h : ResetRange s u start n) : BucketFrame s u start n base endId := by
  refine ⟨fun q p => h.stable q (by omega),h.status,fun j hj no => by rw [h.read _ hj,if_neg no],?_,?_⟩
  · intro j hj _
    change (u.getWord32 (ptr32 SignerFill.hitsBase j)).toNat = _
    rw [h.stable.read32 (by unfold room32 SignerFill.hitsBase;decide : room32 SignerFill.hitsBase 160000)
      hj (by decide)]
    rfl
  · intro j hj _
    rw [SignerFill.nextId,h.stable.read32 (show room32 SignerFill.nextBase 160000 from nextRoom) hj (by decide)];rfl

theorem BucketFrame.push {ids : List ℕ} (h : Chain s k ids)
    (range : start ≤ k ∧ k < start+n) (hg : base ≤ i ∧ i < endId)
    (rest : ∀ j ∈ ids, base ≤ j ∧ j < endId)
    (hi : i < 160000) (hk : k < 160000) : BucketFrame s (enqueue s k i) start n base endId := by
  have ht := h.tail_bound
  refine ⟨?_,dirtyEnqueue hk hi ht,?_,?_,?_⟩
  · intro q p
    have link (j : ℕ) (hj : j < 160000) : q ≠ alignToDword (linkAt j) := by
      have ok := SignerFill.linkBounds hj
      rw [ne_eq,BitVec.toNat_eq,linkAt,ok.1.floor];omega
    have hit : q ≠ alignToDword (tail k) := by
      have ok := SignerFill.tailBounds hk
      rw [ne_eq,BitVec.toNat_eq,tail,ok.1.floor];omega
    have target : q ≠ alignToDword (dest s k) := by
      unfold dest
      split
      · have ok := SignerFill.keyBounds hk
        rw [ne_eq,BitVec.toNat_eq,key,ok.1.floor];omega
      · next ne => exact link _ (ht ne)
    simp only [enqueue,SignerFill.clearLink,SignerFill.setTail,SignerFill.link,MachineState.setWord32,
      MachineState.getMem_setMem_ne (link i hi),MachineState.getMem_setMem_ne hit,
      MachineState.getMem_setMem_ne target]
  · intro j hj no
    have ne : j ≠ k := by omega
    rw [enqueue_keys hi hk hj ht,if_neg (fun e => ne e.2)]
  · intro j hj no
    change ((enqueue s k i).getWord32 (ptr32 SignerFill.hitsBase j)).toNat = _
    rw [enqueue_hits hi hk hj ht,if_neg (by omega : j ≠ k)];rfl
  · intro j hj no
    have diff : ¬ (entry s k ≠ 0#32 ∧ j = lastId s k) := by
      rintro ⟨ne,rfl⟩
      have hn := (bucket_nonzero h).mp ne
      apply no
      apply rest
      rw [h.tail hn]
      cases ids with
      | nil => contradiction
      | cons y ys => rw [List.getLastD_cons];exact List.getLastD_mem_cons
    rw [SignerFill.nextId,enqueue_next hi hk hj ht,if_neg (by omega : j ≠ i),if_neg diff];rfl

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}

variable {j : ℕ} {xv : VT}

theorem buckets_same (h : Buckets s start base b xs) (m : u.mem = s.mem) :
    Buckets u start base b xs := by
  apply h.move
  all_goals intros; simp only [SignerFill.entry,lastId,SignerFill.nextId,MachineState.getWord32,
    MachineState.getMem,m]

theorem clean_push (pc : s.pc = 0x4388) (rs : PushRegs s start (2^b) (base+j) (base+xs.length))
    (hi : j < xs.length) (hs : base+xs.length ≤ 86000) (pos : 0 < base)
    (read : s.getWord32 (ptr32 cleanBase (base+j)) = BitVec.ofNat 32 g)
    (hg : g < 160000) (val : SignerInsert.Value s g xs[j].val)
    (hb : b ≤ 10) (room : start+2^b ≤ 160000) (h : Buckets s start base b (xs.take j)) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 29 ∧ u.pc = (if j+1 = xs.length then 0x43dc else 0x4388) ∧
      PushRegs u start (2^b) (base+(j+1)) (base+xs.length) ∧
      RegsPreserved [.x5,.x6,.x7,.x11,.x28,.x29] s u ∧
      Buckets u start base b (xs.take (j+1)) ∧ BucketFrame s u start (2^b) base (base+xs.length) := by
  let k := start+xs[j].val.toNat % 2^b
  have hm := Nat.mod_lt xs[j].val.toNat (Nat.two_pow_pos b)
  have chain := h _ hm
  obtain ⟨u,d,su,hd,pu,ru,pres,mem⟩ := clean_tick pc rs (by omega) hs read hg val hb room
    (rfl : k = _) chain.tail_bound chain.bound
  have len : (xs.take j).length = j := by rw [List.length_take,Nat.min_eq_left hi.le]
  have step := h.push (x:=xs[j]) pos (by omega) room
  rw [len] at step
  have frame : BucketFrame s (enqueue s k (base+j)) start (2^b) base (base+xs.length) := by
    refine BucketFrame.push chain ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ?_ (by omega) (by omega)
    intro a ha
    have := group_range ha
    omega
  simp only [Nat.add_assoc, Nat.add_left_cancel_iff] at pu
  rw [Nat.add_assoc] at ru
  rw [List.take_succ_eq_append_getElem hi]
  exact ⟨u,d,su,hd,pu,ru,pres,buckets_same step mem,frame.trans (.ofMem mem)⟩

def CleanInput (s : MachineState) (base : ℕ) (xs : List VT) :=
  ∀ j, (hj : j < xs.length) → ∃ g, s.getWord32 (ptr32 cleanBase (base+j)) = BitVec.ofNat 32 g ∧
    g < 160000 ∧ SignerInsert.Value s g xs[j].val

theorem CleanInput.move (h : CleanInput s base xs) (f : BucketFrame s u start n base (base+xs.length))
    (lim : base+xs.length ≤ 86000) : CleanInput u base xs := by
  intro j hj
  obtain ⟨g,read,hg,hv⟩ := h _ hj
  refine ⟨g,?_,hg,hv.move hg (fun q a lo hi => f.mem _ (by rw [a.nat];omega))⟩
  have st : Stable s u 1891688 11529624 := fun q x => f.mem _ (by omega)
  rw [st.read32 cleanRoom (by omega) (by decide),read]

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}

variable {j : ℕ}

def queueTemps : List Reg := [.x5,.x6,.x7,.x11,.x28,.x29]

theorem clean_run (pc : s.pc = (if j = xs.length then 0x43dc else 0x4388))
    (rs : PushRegs s start (2^b) (base+j) (base+xs.length)) (hi : j ≤ xs.length)
    (hs : base+xs.length ≤ 86000) (pos : 0 < base) (input : CleanInput s base xs)
    (hb : b ≤ 10) (room : start+2^b ≤ 160000) (h : Buckets s start base b (xs.take j))
    (left : ℕ) (len : j+left = xs.length) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 29*left ∧ u.pc = 0x43dc ∧
      RegsPreserved queueTemps s u ∧ Buckets u start base b xs ∧
      BucketFrame s u start (2^b) base (base+xs.length) := by
  induction left generalizing s j with
  | zero =>
    rw [Nat.add_zero] at len
    rw [if_pos len] at pc
    rw [len,List.take_length] at h
    exact ⟨s,0,Steps.refl _,Nat.zero_le _,pc,fun _ _ => rfl,h,.ofMem rfl⟩
  | succ left ih =>
    have jlt : j < xs.length := by omega
    rw [if_neg jlt.ne] at pc
    obtain ⟨g,read,hg,val⟩ := input _ jlt
    obtain ⟨v,d,sv,hd,pv,rv,pres,buckets,f⟩ := clean_push pc rs jlt hs pos read hg val hb room h
    obtain ⟨u,e,vu,he,pu,ru,result,out⟩ :=
      ih pv rv jlt (input.move f hs) buckets (by omega)
    exact ⟨u,d+e,sv.trans vu,by omega,pu,pres.trans ru (by decide) (by decide),result,f.trans out⟩

theorem RowResult.input {vs : List Node} {z : Lists} (h : RowResult s t lo n vs z) :
    CleanInput s (lo/2) z.2 := by
  intro i hi
  obtain ⟨g,read,_,_,child,_⟩ := h.clean i hi
  exact ⟨g,read,child.bound,child.value⟩

theorem RowResult.end_bound {vs : List Node} {z : Lists} (h : RowResult s t lo n vs z) :
    lo/2+z.2.length ≤ 86000 := by
  have := h.cs
  have := h.limit
  have := h.range
  omega

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}

def buildTemps : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x19,.x28,.x29,.x30]

theorem build_clean {vs : List Node} {z : Lists} (pc : s.pc = 0x42f0)
    (fp : s.getReg .x8 = cell p 28) (r : room p 28) (stack : 2531696 ≤ (cell p 2).toNat)
    (row : s.getReg .x23 = rowAddr t 0) (keys : s.getReg .x26 = 1891692)
    (h : BucketRow s t start (2^b)) (hb : b ≤ 10) (res : RowResult s t lo n vs z)
    (pos : 0 < lo/2) :
    ∃ u d, Steps signImage s d d u ∧ d ≤ 26+4*2^b+29*z.2.length ∧ u.pc = 0x43dc ∧
      u.getReg .x19 = s.getMem (cell p 2) ∧ u.getReg .x30 = 3288464 ∧
      RegsPreserved buildTemps s u ∧ Buckets u start (lo/2) b z.2 ∧
      BucketFrame s u start (2^b) (lo/2) (lo/2+z.2.length) := by
  have hc := res.cs.trans res.limit
  have hr := h.limit
  obtain ⟨v,sv,pv,sz,r1,f⟩ := erase_clean pc row h keys
  have ro := (r1 _ (by decide)).trans row
  have read := (f.stable _ (.inr (by rw [row_nat h.high (by decide : 11 < 14)];omega))).trans res.cc
  obtain ⟨w,vw,pw,cnt,ptr,vals,r2,mw⟩ :=
    clean_test pv ((r1 _ (by decide)).trans fp) r ro h.high read hc
  have reset := f.mem mw
  have heads : Buckets w start (lo/2) b [] := by
    apply Buckets.empty
    intro j hj
    rw [reset.read _ (by omega),if_pos (by omega)]
  have ptr' := ptr.trans (f.stable _ (.inr (by omega)))
  have rt := r1.trans r2 (c:=buildTemps) (by decide) (by decide)
  by_cases e : z.2.length = 0
  · rw [if_pos e] at pw
    exact ⟨w,6+4*2^b+5,sv.trans vw,by omega,pw,ptr',vals,rt,
      by rw [List.eq_nil_of_length_eq_zero e];exact heads,reset.frame⟩
  rw [if_neg e] at pw
  have baseReg := (reset.stable _ (.inr (by rw [row_nat h.high (by decide : 5 < 14)];omega))).trans res.base
  obtain ⟨y,wy,py,ry,r3,my⟩ :=
    clean_setup pw ((r2 _ (by decide)).trans ro) (h.move reset.stable) baseReg
      (Nat.le_of_add_right_le res.range) cnt ((r2 _ (by decide)).trans sz)
      ((rt _ (by decide)).trans keys) vals
  have input := res.input.move (reset.mem my).frame res.end_bound
  obtain ⟨u,d,yu,hd,pu,r4,result,out⟩ :=
    clean_run (j:=0) (by rw [if_neg (Ne.symm e)];exact py) ry (Nat.zero_le _) res.end_bound pos
      input hb hr (buckets_same heads my) z.2.length (Nat.zero_add _)
  have keep := r3.trans r4 (c:=[.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29])
    (by decide) (by decide)
  exact ⟨u,6+4*2^b+5+15+d,((sv.trans vw).trans wy).trans yu,by omega,pu,
    (keep _ (by decide)).trans ptr',(keep _ (by decide)).trans vals,
    rt.trans keep (by decide) (by decide),result,(reset.mem my).frame.trans out⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

/-- 2 instructions, 2 ordinary cycles. -/
def jCTopCode : List (BitVec 32) := [
  0x0589b503#32, 0x38050663#32]

shrincs_block jCTopRun := symRun {noAlias := true} jCTopCode 0x43dc#64 2

theorem jCTop_at : CodeAt signImage 0x43dc#64 jCTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def jCBootCode : List (BitVec 32) := [
  0x00000d13#32, 0x00bcbdb7#32, 0x130d8d93#32]

shrincs_block jCBootRun := symRun {noAlias := true} jCBootCode 0x43e4#64 3

theorem jCBoot_at : CodeAt signImage 0x43e4#64 jCBootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def jCReadCode : List (BitVec 32) := [
  0x0289b503#32, 0x00155513#32, 0x01a50533#32, 0x00251513#32, 0x00ad8533#32]

shrincs_block jCReadRun := symRun {noAlias := true} jCReadCode 0x43f0#64 5

theorem jCRead_at : CodeAt signImage 0x43f0#64 jCReadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def jCSlotCode : List (BitVec 32) := [
  0x00391513#32, 0x00591593#32, 0x40a585b3#32, 0x00bf0cb3#32, 0x068bb503#32,
  0x000cb583#32, 0x060bb603#32, 0xfff50513#32, 0x00b57533#32, 0x00c50533#32,
  0x00251513#32, 0x001ce5b7#32, 0xd6c58593#32, 0x00a58533#32]

shrincs_block jCSlotRun := symRun {noAlias := true} jCSlotCode 0x4408#64 14

theorem jCSlot_at : CodeAt signImage 0x4408#64 jCSlotCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


/-- 1 instructions, 1 ordinary cycles. -/
def jCIdCode : List (BitVec 32) := [
  0x00056903#32]

theorem jCId_at : CodeAt signImage 0x4404#64 jCIdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def jCHeadCode : List (BitVec 32) := [
  0x00056b03#32]

theorem jCHead_at : CodeAt signImage 0x4440#64 jCHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}

theorem clean_begin (pc : s.pc = 0x43dc) (left : s.getReg .x19 = rowAddr a 0) (ha : a < 1024)
    (cc : s.getMem (rowAddr a 11) = word count) (hc : count ≤ 7859) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = (if count = 0 then 0x476c else 0x43e4) ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  have off : rowAddr a 0 + 88#64 = rowAddr a 11 := row_offset a 11
  have ho : jCTopRun.res.obligs s := by
    simp only [Result.obligs,jCTopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,left,off]
    exact row_valid ha (by decide)
  have load : s.getMem (s.getReg .x19 + 88#64) = word count := by rw [left,off,cc]
  refine ⟨_,symRun_sound jCTopRun jCTop_at s pc ho,?_,
    SymState.regsPreserved (st:=jCTopRun.res.st) rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_pc,jCTopRun.res,E.eval,BinOp.eval,CmpOp.eval,
    load,beq_iff_eq,word_eq_zero (show count < 65536 by omega)]
  split <;> rfl

theorem clean_boot (pc : s.pc = 0x43e4) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x43f0 ∧ u.getReg .x26 = word 0 ∧
      u.getReg .x27 = word cleanBase ∧ RegsPreserved [.x26,.x27] s u ∧ u.mem = s.mem :=
  ⟨_,symRun_sound jCBootRun jCBoot_at s pc (by trivial),rfl,rfl,rfl,
    SymState.regsPreserved (st:=jCBootRun.res.st) rfl _ _,rfl⟩

end Batch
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
namespace Batch
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open S2769 (VT St Half Tr batchM pairs)
open KeyRoot (Within)
open KeyRoot.Search (Stable)
open KeyRoot.Search (ptr32 room32 ptr32_nat ptr32_valid)
open KeyRoot.Search (sw_step trunc_word)
open SignerFill (bucket bucketBounds)
open Memory (Aligned writeH half_write)
open PathRead (Linked)
open Unwind (valueAt childrenAt)
open S2769 (agree)
open KeyRoot.Search (subTree ctx batchTop)
open KeyRoot (origin)
open TopBatch (Fallback Filled batching batch_mem batchPost)
open SignerFill.Model (Data Buffer Book Examined Record Flags)
open S2769 (lone)
open SignerFill.Model (TipRange)
open SignerFill.Model (Same Area)
open KeyRoot.Search (sw_zero store32_same store32_other ptr32_next)
open SignerFill (entry key keysBase)

open SignerFill (tail lastId linkAt enqueue dest shift4addr)
open SignerFill.Model (Buckets BoundedTail)
variable {s u v : MachineState} {p : Word} {t b n start i g k lo count : ℕ} {x : Node}
variable {stop : ℕ}
open SignerFill.Model (Chain group group_range bucket_nonzero dirtyEnqueue enqueue_keys enqueue_hits enqueue_next)
variable {base endId : ℕ} {xs : List VT}
open KeyRoot.Search (headId)
variable {a j : ℕ} {ys : List VT}

theorem clean_read (pc : s.pc = 0x43f0) (left : s.getReg .x19 = rowAddr a 0) (ha : a < 1024)
    (off : s.getMem (rowAddr a 5) = word lo) (hl : lo ≤ 160000)
    (cursor : s.getReg .x26 = word j) (list : s.getReg .x27 = word cleanBase)
    (hj : lo/2+j < 86000) (read : s.getWord32 (ptr32 cleanBase (lo/2+j)) = BitVec.ofNat 32 g)
    (hg : g < 160000) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x4408 ∧ u.getReg .x18 = addr g ∧
      RegsPreserved [.x10,.x18] s u ∧ u.mem = s.mem := by
  have d : rowAddr a 0 + 40#64 = rowAddr a 5 := row_offset a 5
  have ho : jCReadRun.res.obligs s := by
    simp only [Result.obligs,jCReadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,left,d]
    exact row_valid ha (by decide)
  let v := jCReadRun.res.toState s
  have r : RegsPreserved [.x10,.x18] s v := SymState.regsPreserved rfl _ _
  have sp := symRun_sound jCReadRun jCRead_at s pc ho
  have ptr : v.getReg .x10 = ptr32 cleanBase (lo/2+j) := by
    change s.getReg .x27 + (((s.getMem (s.getReg .x19 + 40#64) >>> 1) + s.getReg .x26) <<< 2) = _
    have e : word lo >>> 1 = word (lo/2) := by
      rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
        word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
    rw [list,left,d,off,e,cursor,add_comm (word cleanBase),add_word (lo/2) j,ptr_word]
  have hf : fetch signImage v = some (.base (.LWU .x18 .x10 0)) :=
    CodeAt.fetch_at jCId_at 0 0x00056903#32 rfl v rfl
  have w := readUnsigned hf ptr read (ptr32_valid cleanRoom hj) hg
  have rr := setReg_regsPreserved (clob:=[.x10,.x18]) (rd:=.x18) (by decide) v (addr g)
  exact ⟨_,sp.trans w,rfl,rfl,r.trans rr (by decide) (by decide),rfl⟩

end Batch
end ShrincsGolfCandidate.Match.Tapered.Native.AVL.TreeInit
