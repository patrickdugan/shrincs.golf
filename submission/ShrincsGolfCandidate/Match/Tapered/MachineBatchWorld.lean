import ShrincsGolfCandidate.Match.Tapered.MachineBatchPlan

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace Search
namespace BatchPlan
open Init (word rowAddr row_valid row_offset row_nat)
open S2769 (VT pairs agree)
open Replay (Entry)
open BatchRoot
set_option maxHeartbeats 1200000

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)

/-- A split of the postorder traversal at the current record. Completed
rows on the left can occupy twice their capacity. On the right only IDs
from lazy evaluation have been allocated. -/
structure Cut where
  pre : List SlotRow
  here : SlotRow
  post : List SlotRow
  count : SlotRow → ℕ
  order : (pre++here::post).Pairwise (fun p q => p.lo+2*p.cap ≤ q.lo)
  past : ∀ r ∈ pre, count r ≤ 2*r.cap
  future : ∀ r ∈ post, count r ≤ r.cap
  active : count here ≤ here.cap

def Cut.rows (x : Cut) := x.pre++x.here::x.post
def Cut.allocated (x : Cut) (i : ℕ) := ∃ r ∈ x.rows, r.Contains (x.count r) i
def Cut.schedule (x : Cut) : Schedule :=
  ⟨slotsProfile x.pre,slotsProfile x.post,x.here.side,x.here.bits,x.here.cap,x.count x.here,
    (x.pre.map x.count).sum+(x.post.map x.count).sum⟩

theorem Cut.gap (x : Cut) {i : ℕ} (h : x.allocated i) :
    i < x.here.lo+x.count x.here ∨ x.here.lo+2*x.here.cap ≤ i := by
  by_cases e : i < x.here.lo+x.count x.here
  · exact Or.inl e
  obtain ⟨r,hr,hi⟩ := h
  have ht := Budget.row_after_of_id x.order x.past hr hi (Nat.le_of_not_lt e)
  have ho := (List.pairwise_cons.mp (List.pairwise_append.mp x.order).2.1).1 _ ht
  exact Or.inr (ho.trans hi.1)

theorem Cut.total (x : Cut) {ids : List ℕ} (unique : ids.Nodup)
    (cover : ∀ i ∈ ids, x.allocated i) :
    ids.length ≤ x.schedule.other + x.count x.here := by
  let pool := x.rows.flatMap (fun r => List.range' r.lo (x.count r))
  have sub : ids ⊆ pool := by
    intro i hi
    obtain ⟨r,hr,span⟩ := cover i hi
    obtain ⟨low,high⟩ := span
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_range'.mpr ⟨i-r.lo,by omega,by omega⟩⟩
  have bound := unique.length_le_of_subset sub
  have len (rs : List SlotRow) :
      (rs.flatMap fun r => List.range' r.lo (x.count r)).length = (rs.map x.count).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.flatMap_cons,List.length_append,List.length_range',ih,List.map_cons,List.sum_cons]
  unfold pool at bound
  rw [len,Cut.rows,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at bound
  unfold Cut.schedule
  dsimp only
  omega


theorem Cut.local_length (x : Cut) {ids : List ℕ} (unique : ids.Nodup)
    (cover : ∀ i ∈ ids, x.allocated i) :
    (ids.filter (Seen.localId ⟨x.here.lo,x.here.lo+2*x.here.cap,0,0⟩)).length ≤ x.count x.here := by
  have hs : ids.filter (Seen.localId ⟨x.here.lo,x.here.lo+2*x.here.cap,0,0⟩) ⊆
      List.range' x.here.lo (x.count x.here) := by
    intro i hi
    obtain ⟨mem,valid⟩ := List.mem_filter.mp hi
    change decide (x.here.lo ≤ i ∧ i < x.here.lo+2*x.here.cap) = true at valid
    have g := x.gap (cover _ mem)
    have p := of_decide_eq_true valid
    exact List.mem_range'.mpr ⟨i-x.here.lo,by omega,by omega⟩
  simpa only [List.length_range'] using (unique.filter _).length_le_of_subset hs

theorem Cut.spare {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop} (x : Cut)
    (h : Queue.World.SeenPartition s owner used) (sub : ∀ i, used i → x.allocated i) :
    Spare s x.here.lo (x.here.lo+x.count x.here) (x.here.lo+2*x.here.cap)
      (x.schedule.fee (2*x.here.cap)) := by
  intro z hz
  obtain ⟨ids,head,links,unique,idx⟩ := h.lists z hz
  have cover (i : ℕ) (hi : i ∈ ids) := sub _ ((idx _).mp hi).1
  refine ⟨ids,head,links,fun i hi => x.gap (cover i hi),?_⟩
  have active := x.active
  have total := x.total unique cover
  have localLen := x.local_length unique cover
  have later := Budget.seen_chain_after x.order unique x.past x.future cover
  let p : Seen.Params := ⟨x.here.lo,x.here.lo+2*x.here.cap,0,0⟩
  have late : (ids.filter (Seen.future p)).length ≤ x.schedule.post.lazySlots := by
    refine le_trans ?_ later
    apply (unique.filter _).length_le_of_subset
    intro i hit
    obtain ⟨mem,hi⟩ := List.mem_filter.mp hit
    refine List.mem_filter.mpr ⟨mem,?_⟩
    change decide (x.here.lo+2*x.here.cap ≤ i) = true at hi
    exact decide_eq_true (by have := of_decide_eq_true hi;omega)
  rw [Seen.fee_sum p (Nat.le_add_right _ _)]
  unfold Schedule.fee Budget.seenCharge
  dsimp only [p] at late ⊢
  omega



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)

def Cut.owns (x : Cut) (s : MachineState) (z i : ℕ) :=
  ∃ r ∈ x.rows, r.Contains (x.count r) i ∧ r.tip = false ∧
    agree r.bits (Pairs.pairAt s i).1 (Pairs.pairAt s i).2 = true ∧
    bucket r.tree (Pairs.pairAt s i) = z

def Cut.directory (x : Cut) (s : MachineState) :=
  ∀ z, z < 65536 → ∃ ids, Bucket s z ids ∧ ids.Nodup ∧ ∀ i ∈ ids, x.owns s z i

structure Cut.At (x : Cut) (c : Shape) (m : List Entry) : Prop where
  lo : x.here.lo = c.lo
  cap : x.here.cap = c.cap
  bits : x.here.bits = c.bits
  tree : x.here.tree = c.t
  count : x.count x.here = m.length

theorem Cut.compatible {x : Cut} {c : Shape} {m : List Entry} {s : MachineState} {z i : ℕ}
    (h : Cut.At x c m) (route : routes c z) (owns : x.owns s z i) :
    ∃ r ∈ x.rows, r.Compatible x.here.side x.here.bits ∧ r.Contains (x.count r) i := by
  obtain ⟨r,hr,span,join,matchBits,eq⟩ := owns
  refine ⟨r,hr,⟨join,?_⟩,span⟩
  rcases route with zero|side
  · exact Or.inl (h.bits.trans zero)
  by_cases n : r.bits = 0
  · exact .inr (.inl n)
  have parity := bucket_parity (t:=r.tree) (by omega : 0 < r.bits) matchBits
  rw [eq,side] at parity
  exact .inr (.inr (by rw [SlotRow.side,SlotRow.side,h.tree,parity]))

theorem Cut.zone {x : Cut} {s : MachineState} {c : Shape} {m : List Entry} {z : ℕ}
    {ids : List ℕ} (h : Cut.At x c m) (route : routes c z)
    (data : Bucket s z ids) (unique : ids.Nodup) (all : ∀ i ∈ ids, x.owns s z i)
    (keys : (ids.filter (localIds c.lo (c.lo+m.length))).map (Pairs.pairAt s) =
      (m.map Prod.fst).reverse.filter (inBucket c.t z)) :
    Zone c s c.lo x.schedule m z ids := by
  refine ⟨data,?_,?_,?_,keys⟩
  · intro i hi
    obtain ⟨r,hr,span,_⟩ := all i hi
    have a := x.gap (i:=i) ⟨r,hr,span⟩
    rw [h.count,h.cap,h.lo] at a
    exact a
  · refine Budget.earlier_compatible_ids (unique.filter _) x.past ?_
    intro i hi
    obtain ⟨mem,low⟩ := List.mem_filter.mp hi
    obtain ⟨r,hr,ok,span⟩ := Cut.compatible h route (all _ mem)
    exact ⟨r,Budget.row_before_of_id x.order hr span (by rw [h.lo];exact of_decide_eq_true low),ok,span⟩
  · refine Budget.later_compatible_ids (unique.filter _) x.future ?_
    intro i hi
    obtain ⟨mem,high⟩ := List.mem_filter.mp hi
    obtain ⟨r,hr,ok,span⟩ := Cut.compatible h route (all _ mem)
    exact ⟨r,Budget.row_after_of_id x.order x.past hr span (by
      rw [h.lo,h.count];exact of_decide_eq_true high),ok,span⟩


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)

/-- Inside each pair bucket the local IDs were allocated in increasing
order and linked at the head. Foreign rows can be interleaved. -/
structure Order (s : MachineState) (t lo n z : ℕ) (ids : List ℕ) : Prop where
  sorted : (ids.filter (localIds lo (lo+n))).Pairwise (· > ·)
  local_mem : ∀ i, lo ≤ i → i < lo+n → (i ∈ ids ↔ bucket t (Pairs.pairAt s i) = z)

theorem range_ok (lo n i : ℕ) : i ∈ List.range' lo n ↔ lo ≤ i ∧ i < lo+n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨j,hj,e⟩;omega
  · intro h; exact ⟨i-lo,by omega,by omega⟩

theorem Order.local_eq {s : MachineState} {t lo n z : ℕ} {ids : List ℕ}
    (h : Order s t lo n z ids) :
    ids.filter (localIds lo (lo+n)) =
      (List.range' lo n).reverse.filter (fun i => inBucket t z (Pairs.pairAt s i)) := by
  have gt : (List.range' lo n).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range' 1
  apply h.sorted.eq_of_mem_iff (gt.filter _)
  intro i
  simp only [List.mem_filter,List.mem_reverse,range_ok,inBucket,localIds,decide_eq_true_eq]
  exact ⟨fun ⟨hi,l,r⟩ => ⟨⟨l,r⟩,(h.local_mem i l r).mp hi⟩,
    fun ⟨⟨l,r⟩,eq⟩ => ⟨(h.local_mem i l r).mpr eq,l,r⟩⟩

theorem Order.keys {s : MachineState} {t lo z : ℕ} {m : List Entry} {ids : List ℕ}
    (h : Order s t lo m.length z ids)
    (code : (List.range' lo m.length).map (Pairs.pairAt s) = m.map Prod.fst) :
    (ids.filter (localIds lo (lo+m.length))).map (Pairs.pairAt s) =
      (m.map Prod.fst).reverse.filter (inBucket t z) := by
  rw [h.local_eq,← code,← List.map_reverse,List.filter_map]
  rfl

structure Content (s : MachineState) (lo : ℕ) (m : List Entry) : Prop where
  pair : ∀ j (hj : j < m.length), Pairs.pairAt s (lo+j) = m[j].1
  prior : ∀ j, j < m.length → ∀ side, Pairs.child s (lo+j) side < lo

theorem Content.entries {s : MachineState} {t lo : ℕ} {m : List Entry}
    (h : Content s lo m) (ledger : Ledger s t lo (m.map Prod.snd)) : LocalEntries s lo m := by
  constructor
  · intro i l r side
    simpa only [Nat.add_sub_of_le l] using h.prior (i-lo) (by omega) side
  · intro i l r
    have he : lo+(i-lo) = i := by omega
    have hi : i-lo < m.length := by omega
    have hv := ledger.slot (i-lo) (by rwa [List.length_map])
    rw [List.getElem_map] at hv
    have hp := h.pair _ hi
    rw [he] at hp hv
    rw [hp,hv]
    exact List.getElem_mem hi

theorem Content.order {s : MachineState} {lo : ℕ} {m : List Entry}
    (h : Content s lo m) :
    (List.range' lo m.length).map (Pairs.pairAt s) = m.map Prod.fst := by
  apply List.ext_getElem
  · simp
  intro i hi hr
  rw [List.getElem_map,List.getElem_range',List.getElem_map,one_mul]
  exact h.pair _ (by simpa using hr)

/-- The directory invariant shared by lazy creation and fallback, with
each local sublist ordered independently. -/
structure Directory (s : MachineState) (rows : List SlotRow) (count : SlotRow → ℕ) : Prop where
  chain : ∀ z, z < 65536 → ∃ ids, Bucket s z ids ∧ ids.Nodup ∧
    (∀ i ∈ ids, ∃ r ∈ rows, r.Contains (count r) i ∧ r.tip = false ∧
      agree r.bits (Pairs.pairAt s i).1 (Pairs.pairAt s i).2 = true ∧
      bucket r.tree (Pairs.pairAt s i) = z) ∧
    (∀ r ∈ rows, r.tip = false → Order s r.tree r.lo (count r) z ids)

theorem Cut.bank {x : Cut} {s : MachineState} {c : Shape} {m : List Entry}
    (a : Cut.At x c m) (join : x.here.tip = false) (d : Directory s x.rows x.count)
    (h : Content s c.lo m) (ledger : Ledger s c.t c.lo (m.map Prod.snd)) :
    Bank c s c.lo x.schedule m := by
  refine ⟨h.entries ledger,?_⟩
  intro z hz route
  obtain ⟨ids,chain,nd,own,order⟩ := d.chain z hz
  have ord := order x.here (List.mem_append_right _ List.mem_cons_self) join
  rw [a.tree,a.lo,a.count] at ord
  exact ⟨ids,Cut.zone a route chain nd own (ord.keys h.order)⟩


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (NodeRows KeyEnvironment SeenPartition)
open S2769 (Tr)

/-- Reconstruct the cache interface from the two shared tables, with
the record count and the immutable fields read at the actual tree address. -/
theorem Cut.index {x : Cut} {s e : MachineState} {c : Shape} {m : List Entry}
    {a : Init.Args} {l r : Tr} {owner : ℕ → ℕ} {used : ℕ → Prop} {xs : List Leaf}
    (atRow : Cut.At x c m) (join : x.here.tip = false)
    (site : Site c e a c.lo) (layout : Init.layout (.join c.bits c.cap l r) a = true)
    (base : Init.base (.join c.bits c.cap l r) a = c.lo)
    (hdr : NodeRows s (.join c.bits c.cap l r) a m.length)
    (env : KeyEnvironment s xs) (seen : SeenPartition s owner used)
    (cover : ∀ i, used i → x.allocated i)
    (d : Directory s x.rows x.count) (content : Content s c.lo m)
    (ledger : Ledger s c.t c.lo (m.map Prod.snd)) : Index c a c.lo x.schedule s m := by
  have sp := x.spare seen cover
  rw [atRow.lo,atRow.cap,atRow.count] at sp
  have active := x.active
  rw [atRow.count,atRow.cap] at active
  have sz := site.endId
  have field (j : ℕ) (hj : j ≤ 5) := hdr.header j (by omega) (.inl hj)
  have nt := (Init.layout_join.mp layout).2.1
  refine ⟨⟨?_,?_,?_,by omega,?_,?_,env.level,?_⟩,sp,Cut.bank atRow join d content ledger⟩
  · rw [← site.tree,field _ (by decide),Init.header,if_neg (by simp [nt])];rfl
  · rw [← site.tree,field _ (by decide),Init.header,base]
  · rw [← site.tree];exact hdr.countWord
  · rw [← site.tree];exact field _ (by decide)
  · rw [← site.tree];exact field _ (by decide)
  · have limit : x.schedule.limit = c.cap := atRow.cap
    rw [← limit] at sp
    exact reserve_buckets sp (by omega)

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
