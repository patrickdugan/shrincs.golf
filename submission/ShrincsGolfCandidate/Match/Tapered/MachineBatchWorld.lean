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


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)

theorem Order.move {s u : MachineState} {t lo k z : ℕ} {ids : List ℕ}
    (h : Order s t lo k z ids) (keep : retain s u lo k) : Order u t lo k z ids :=
  ⟨h.sorted,fun i hl hr => by rw [keep i hl hr];exact h.local_mem i hl hr⟩

theorem Order.foreign {s : MachineState} {t lo k z n i : ℕ} {ids : List ℕ}
    (h : Order s t lo k z ids) (safe : ¬ (lo ≤ i ∧ i < lo+k)) :
    Order s t lo k z (attach z n i ids) := by
  unfold attach
  split
  · have hf : localIds lo (lo+k) i = false := decide_eq_false safe
    refine ⟨by rw [List.filter_cons,if_neg (by rw [hf];decide)];exact h.sorted,?_⟩
    intro j l r
    have ne : j ≠ i := by intro e;subst j;exact safe ⟨l,r⟩
    rw [List.mem_cons,or_iff_right ne]
    exact h.local_mem j l r
  · exact h

theorem Order.expand {s u : MachineState} {t lo k z n : ℕ} {ids : List ℕ}
    (h : Order s t lo k z ids) (keep : retain s u lo k) (vacant : lo+k ∉ ids)
    (key : bucket t (Pairs.pairAt u (lo+k)) = n) :
    Order u t lo (k+1) z (attach z n (lo+k) ids) := by
  have same : ids.filter (localIds lo (lo+(k+1))) = ids.filter (localIds lo (lo+k)) := by
    apply List.filter_congr
    intro i hi
    have ne : i ≠ lo+k := by intro e;subst i;contradiction
    simp only [localIds,decide_eq_decide]
    omega
  constructor
  · rw [attach]
    split
    · rw [List.filter_cons,if_pos (by unfold localIds;exact decide_eq_true (by omega)),
        same,List.pairwise_cons]
      refine ⟨?_,h.sorted⟩
      intro i hi
      exact (of_decide_eq_true (List.mem_filter.mp hi).2).2
    · rw [same];exact h.sorted
  · intro i l r
    by_cases he : i = lo+k
    · subst i
      rw [key,attach]
      split
      · rename_i eq;rw [eq];simp
      · rename_i ne;simp [vacant,Ne.symm ne]
    · have lt : i < lo+k := by omega
      rw [keep i l lt,← h.local_mem i l lt,attach]
      split <;> simp [he]



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)

theorem Directory.empty {s : MachineState} (rows : List SlotRow) (h : EmptyTables s) :
    Directory s rows (fun _ => 0) := by
  constructor
  intro z hz
  refine ⟨[],⟨h.seen z hz,trivial⟩,List.nodup_nil,by simp,?_⟩
  intro r _ _
  exact ⟨by simp,by intro i l h;omega⟩

def Keeps (s u : MachineState) (rows : List SlotRow) (count : SlotRow → ℕ) :=
  ∀ r ∈ rows, r.tip = false → retain s u r.lo (count r)

theorem Directory.transfer {s u : MachineState} {rows : List SlotRow} {count : SlotRow → ℕ}
    (h : Directory s rows count) (same : ChainsSame s u) (keep : Keeps s u rows count) :
    Directory u rows count := by
  constructor
  intro z hz
  obtain ⟨ids,chain,nd,own,order⟩ := h.chain z hz
  refine ⟨ids,same.bucket hz chain,nd,?_,fun r hr tip => (order r hr tip).move (keep r hr tip)⟩
  intro i hi
  obtain ⟨r,hr,inRow,tip,agree,hash⟩ := own i hi
  refine ⟨r,hr,inRow,tip,?_⟩
  rw [keep r hr tip i inRow.1 inRow.2]
  exact ⟨agree,hash⟩

/-- Increment just one record count, at a previously unused slot. -/
structure Allocation (rows : List SlotRow) (count next : SlotRow → ℕ) (r : SlotRow) : Prop where
  member : r ∈ rows
  succ : next r = count r+1
  rest : ∀ q ∈ rows, q ≠ r → next q = count q
  fresh : ∀ q ∈ rows, ¬ q.Contains (count q) (r.lo+count r)

theorem Allocation.old {rows : List SlotRow} {count next : SlotRow → ℕ} {r q : SlotRow}
    {i : ℕ} (a : Allocation rows count next r) (member : q ∈ rows)
    (span : q.Contains (count q) i) : q.Contains (next q) i := by
  rcases Classical.em (q = r) with he | he
  · subst q
    rw [a.succ]
    unfold SlotRow.Contains at *
    omega
  · rw [a.rest q member he];exact span

theorem Allocation.new {rows : List SlotRow} {count next : SlotRow → ℕ} {r : SlotRow}
    (a : Allocation rows count next r) : r.Contains (next r) (r.lo+count r) := by
  rw [a.succ]
  unfold SlotRow.Contains
  omega

theorem Directory.extend {s u : MachineState} {rows : List SlotRow} {count next : SlotRow → ℕ}
    {r : SlotRow} {z seed : ℕ} (h : Directory s rows count)
    (a : Allocation rows count next r) (tip : r.tip = false)
    (pos : 0 < r.lo+count r) (bound : r.lo+count r < 160000)
    (keep : Keeps s u rows count)
    (head : s.getWord32 (ptr32 722072 z) = BitVec.ofNat 32 seed) (small : seed < 160000)
    (chain : ChainWrite s u z (r.lo+count r) seed)
    (eq : bucket r.tree (Pairs.pairAt u (r.lo+count r)) = z)
    (matched : agree r.bits (Pairs.pairAt u (r.lo+count r)).1
      (Pairs.pairAt u (r.lo+count r)).2 = true) :
    Directory u rows next := by
  constructor
  intro k hk
  obtain ⟨ids,b,nd,own,order⟩ := h.chain k hk
  have fresh : r.lo+count r ∉ ids := by
    intro hi
    obtain ⟨q,hq,span,_⟩ := own _ hi
    exact a.fresh q hq span
  have prev (he : k = z) : seed = headId ids := by
    subst k
    have equal := head.symm.trans b.head
    have := head_bounded b.links
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at equal
    omega
  refine ⟨_,chain.bucket hk b bound pos fresh prev,?_,?_,?_⟩
  · unfold attach;split
    · exact List.nodup_cons.mpr ⟨fresh,nd⟩
    · exact nd
  · intro i hi
    by_cases he : i = r.lo+count r
    · subst i
      rw [attach] at hi
      split at hi
      · rename_i hz
        exact ⟨r,a.member,a.new,tip,matched,eq.trans hz.symm⟩
      · contradiction
    · have old : i ∈ ids := by
        rw [attach] at hi
        split at hi
        · exact (List.mem_cons.mp hi).resolve_left he
        · exact hi
      obtain ⟨q,hq,span,nt,agree,hash⟩ := own _ old
      refine ⟨q,hq,a.old hq span,nt,?_⟩
      rw [keep q hq nt i span.1 span.2]
      exact ⟨agree,hash⟩
  · intro q hq nt
    rcases Classical.em (q = r) with he | he
    · subst q
      rw [a.succ]
      exact (order r hq nt).expand (keep _ hq nt) fresh eq
    · rw [a.rest _ hq he]
      exact ((order q hq nt).move (keep _ hq nt)).foreign (a.fresh q hq)



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)

def Used (rows : List SlotRow) (count : SlotRow → ℕ) (i : ℕ) :=
  ∃ r ∈ rows, r.Contains (count r) i

section
variable {s u : MachineState} {rows : List SlotRow} {count next : SlotRow → ℕ}
  {r : SlotRow} {owner : ℕ → ℕ} {used : ℕ → Prop}

theorem Allocation.used_eq (a : Allocation rows count next r) :
    Used rows next = fun i => Used rows count i ∨ i = r.lo + count r := by
  funext i
  apply propext
  constructor
  · rintro ⟨q,hq,l,hi⟩
    rcases Classical.em (q = r) with he | he
    · subst q
      rw [a.succ] at hi
      by_cases h : i = r.lo + count r
      · exact Or.inr h
      exact Or.inl ⟨r,hq,l,by omega⟩
    · rw [a.rest _ hq he] at hi
      exact Or.inl ⟨q,hq,l,hi⟩
  · rintro (⟨q,hq,span⟩|rfl)
    · exact ⟨q,hq,a.old hq span⟩
    exact ⟨r,a.member,a.new⟩

theorem Allocation.free (a : Allocation rows count next r) :
    ¬ Used rows count (r.lo + count r) := by
  rintro ⟨q,hq,span⟩
  exact a.fresh _ hq span

theorem Directory.tip (h : Directory s rows count) (a : Allocation rows count next r)
    (tip : r.tip = true) (same : ChainsSame s u) (keep : Keeps s u rows count) :
    Directory u rows next := by
  constructor
  intro z hz
  obtain ⟨ids,chain,nd,own,order⟩ := (h.transfer same keep).chain z hz
  refine ⟨ids,chain,nd,?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,span,props⟩ := own _ hi
    exact ⟨q,hq,a.old hq span,props⟩
  · intro q hq nt
    rw [a.rest q hq (by intro he;subst q;simp [tip] at nt)]
    exact order q hq nt

theorem Shield.seen (h : Shield s u) (p : SeenPartition s owner used) :
    SeenPartition u owner used := by
  refine p.move (fun _ hz => h.head hz) ?_ (fun i hi => h.low _ (p.bounded i hi).2)
  intro i hi
  rw [MachineState.getWord32,h.links]
  · rfl
  all_goals rw [alignToDword_toNat,ptr32_nat Seen.roomNext hi.le];omega

/-- During lazy evaluation every child already has an allocated record.
During the fallback traversal all slots strictly below the current row
are frozen, so those IDs also suffice for stability of the pair keys. -/
def Protected (rows : List SlotRow) (count : SlotRow → ℕ) (floor i : ℕ) :=
  i < floor ∨ Used rows count i

structure Family (s : MachineState) (rows : List SlotRow) (count : SlotRow → ℕ)
    (owner : ℕ → ℕ) (floor : ℕ) : Prop where
  pairs : Directory s rows count
  seen : SeenPartition s owner (Used rows count)
  children : ∀ r ∈ rows, r.tip = false → ∀ i, r.Contains (count r) i → ∀ b,
    Pairs.child s i b < r.lo ∧ Protected rows count floor (Pairs.child s i b)

variable {floor ceil : ℕ}

theorem Family.raise (h : Family s rows count owner floor) (le : floor ≤ ceil) :
    Family s rows count owner ceil := by
  refine ⟨h.pairs,h.seen,?_⟩
  intro r hr nt i hi b
  obtain ⟨l,hc⟩ := h.children r hr nt i hi b
  exact ⟨l,hc.imp_left (fun low => Nat.lt_of_lt_of_le low le)⟩

theorem Family.move (h : Family s rows count owner floor) (same : ChainsSame s u)
    (shield : Shield s u)
    (child : ∀ i, i < 160000 → ∀ b, Pairs.child u i b = Pairs.child s i b) :
    Family u rows count owner floor := by
  refine ⟨h.pairs.transfer same ?_,shield.seen h.seen,?_⟩
  · intro q hq nt i l hi
    have bound := (h.seen.bounded i ⟨q,hq,l,hi⟩).2
    have step (b : Bool) : value u (Pairs.child u i b) = value s (Pairs.child s i b) := by
      have := (h.children q hq nt i ⟨l,hi⟩ b).1
      rw [child i bound b,shield.value_eq _ (by omega)]
    exact Prod.ext (step false) (step true)
  · intro q hq nt i hi b
    rw [child i (h.seen.bounded _ ⟨q,hq,hi⟩).2]
    exact h.children q hq nt i hi b

theorem Family.post {c : Shape} (h : Family s rows count owner floor) (pub : Posted c s u) :
    Family u rows count owner floor :=
  h.move pub.maps.1 pub.shield pub.maps.2

end


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
section
variable {s u : MachineState} {rows : List SlotRow} {count next : SlotRow → ℕ}
  {r : SlotRow} {owner : ℕ → ℕ} {floor : ℕ}

theorem Allocation.span (a : Allocation rows count next r)
    {q : SlotRow} (hq : q ∈ rows) {i : ℕ} (inRow : q.Contains (next q) i) :
    q.Contains (count q) i ∨ (q = r ∧ i = r.lo+count r) := by
  rcases Classical.em (q = r) with he|he
  · subst q
    rw [a.succ] at inRow
    have ⟨l,u⟩ := inRow
    by_cases e : i = r.lo+count r
    · exact Or.inr ⟨rfl,e⟩
    exact Or.inl ⟨l,by omega⟩
  · rw [a.rest q hq he] at inRow; exact Or.inl inRow

theorem Allocation.still (a : Allocation rows count next r) {i : ℕ}
    (sp : Protected rows count floor i) : Protected rows next floor i := by
  unfold Protected
  rw [a.used_eq]
  exact sp.imp_right Or.inl

theorem Allocation.protected_ne (a : Allocation rows count next r) {i : ℕ}
    (le : floor ≤ r.lo) (sp : Protected rows count floor i) :
    i ≠ r.lo+count r := by
  rintro rfl
  exact a.free (sp.resolve_left (by omega))

theorem Family.keep (h : Family s rows count owner floor) (a : Allocation rows count next r)
    (le : floor ≤ r.lo)
    (unchanged : ∀ i, i < 160000 → i ≠ r.lo+count r → ∀ b, Pairs.child u i b = Pairs.child s i b)
    (values : ∀ j, j < 160000 → j ≠ r.lo+count r → value u j = value s j) :
    Keeps s u rows count := by
  intro q hq nt i l hi
  have bound := (h.seen.bounded i ⟨q,hq,l,hi⟩).2
  have ne : i ≠ r.lo + count r := fun eq => a.fresh q hq (eq ▸ (show q.Contains (count q) i from ⟨l,hi⟩))
  have step (b : Bool) : value u (Pairs.child u i b) = value s (Pairs.child s i b) := by
    obtain ⟨low,safe⟩ := h.children q hq nt i ⟨l,hi⟩ b
    rw [unchanged i bound ne b,values _ (by omega) (a.protected_ne le safe)]
  exact Prod.ext (step false) (step true)

theorem Family.extend (h : Family s rows count owner floor) (a : Allocation rows count next r)
    (dir : Directory u rows next) (seen : SeenPartition u owner (Used rows next))
    (unchanged : ∀ i, i < 160000 → i ≠ r.lo+count r → ∀ b, Pairs.child u i b = Pairs.child s i b)
    (fresh : r.tip = false → ∀ b, Pairs.child u (r.lo+count r) b < r.lo ∧
      Protected rows count floor (Pairs.child u (r.lo+count r) b)) :
    Family u rows next owner floor := by
  refine ⟨dir,seen,?_⟩
  intro q hq nt i hi b
  rcases a.span hq hi with old | ⟨rfl,rfl⟩
  · have ne : i ≠ r.lo + count r := fun eq => a.fresh _ hq (eq ▸ old)
    rw [unchanged i (seen.bounded i ⟨q,hq,hi⟩).2 ne]
    obtain ⟨low,safe⟩ := h.children q hq nt i old b
    exact ⟨low,a.still safe⟩
  · obtain ⟨low,safe⟩ := fresh nt b
    exact ⟨low,a.still safe⟩

theorem Family.miss {args : Init.Args} {is : List ℕ} {p : Word} {x : Node}
    (h : Family s rows count owner floor) (a : Allocation rows count next r)
    (tip : r.tip = false) (le : floor ≤ r.lo) (pos : 0 < r.lo)
    (hi : r.lo+count r < 160000) (tree : args.t = r.tree) (ht : args.t < 1024)
    (own : owner (r.lo+count r) = args.t) (hp : 7281064 ≤ p.toNat)
    (src : Chain s r.tree (input s r.lo (count r)) is)
    (low : ∀ b, argId s b < r.lo)
    (safe : ∀ b, Protected rows count floor (argId s b))
    (agreeKey : agree r.bits (Pairs.key (input s r.lo (count r))).1
      (Pairs.key (input s r.lo (count r))).2 = true)
    (hw : MissResult s p args (input s r.lo (count r)) is u x) :
    Family u rows next owner floor := by
  obtain ⟨redirect,chains⟩ := redirect_miss hw ht hp hi
  change Redirect s u (r.lo+count r) at redirect
  rw [tree] at chains
  obtain ⟨fr,_,_⟩ := miss_preserved hw hp ht hi
  have key := redirect.key (n:=count r) low (fun j hj => fr.values j (by omega)
    (show j ≠ r.lo+count r from by omega))
  have keep := h.keep a le redirect.old fr.values
  refine h.extend a ?_ ?_ redirect.old ?_
  · refine h.pairs.extend a tip (by omega) hi keep src.head (head_bounded src.links) chains ?_ ?_
    · rw [key,bucket_key]
    · rw [key]; exact agreeKey
  · obtain ⟨v,b,c⟩ := miss_before hw hi
    rw [a.used_eq]
    exact ((b.shield hp).seen h.seen).publish a.free own ⟨by omega,hi⟩ ht c
  · intro _ b
    rw [redirect.now]
    exact ⟨low b,safe b⟩

end


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
section
variable {s u : MachineState} {rows : List SlotRow} {count next : SlotRow → ℕ}
  {r : SlotRow} {owner : ℕ → ℕ} {floor : ℕ}

theorem Family.hit {p : Word} {i : ℕ}
    (h : Family s rows count owner floor) (hp : 7281064 ≤ p.toNat)
    (hi : i < 160000) (low : ∀ b, argId s b < r.lo)
    (safe : ∀ b, Protected rows count floor (argId s b))
    (only : ∀ q ∈ rows, q.Contains (count q) i → q = r)
    (old : Pairs.pairAt s i = Pairs.key (input s r.lo (count r)))
    (hw : HitResult s u p i) : Family u rows count owner floor := by
  obtain ⟨redirect,maps⟩ := redirect_hit hw hp hi
  have shield := hit_shield hw hp hi
  refine ⟨h.pairs.transfer maps ?_,shield.seen h.seen,?_⟩
  · intro q hq nt k l u'
    have bound := (h.seen.bounded k ⟨q,hq,l,u'⟩).2
    by_cases e : k = i
    · subst k
      have eq := only q hq ⟨l,u'⟩
      subst q
      exact (redirect.key low (fun j hj => shield.value_eq j (by omega))).trans old.symm
    · have step (b : Bool) : value u (Pairs.child u k b) = value s (Pairs.child s k b) := by
        have := (h.children q hq nt k ⟨l,u'⟩ b).1
        rw [redirect.old k bound e b,shield.value_eq _ (by omega)]
      exact Prod.ext (step false) (step true)
  · intro q hq nt k hk b
    by_cases eq : k = i
    · subst k
      rw [only q hq hk,redirect.now]
      exact ⟨low b,safe b⟩
    rw [redirect.old k (h.seen.bounded _ ⟨q,hq,hk⟩).2 eq]
    exact h.children q hq nt k hk b
end

noncomputable def Cut.fill (x : Cut) (n : ℕ) (q : SlotRow) :=
  @ite ℕ (q = x.here) (Classical.propDecidable _) n (x.count q)

theorem Cut.self_fill (x : Cut) (n : ℕ) : x.fill n x.here = n := by
  unfold Cut.fill; rw [if_pos rfl]

theorem Cut.other_fill {x : Cut} {q : SlotRow} (n : ℕ) (hne : q ≠ x.here) :
    x.fill n q = x.count q := by unfold Cut.fill;rw [if_neg hne]

theorem Cut.start_fill (x : Cut) : x.fill (x.count x.here) = x.count := by
  funext q
  rcases Classical.em (q = x.here) with e|e
  · subst q; exact x.self_fill _
  exact other_fill _ e

theorem Cut.is_member (x : Cut) : x.here ∈ x.rows :=
  List.mem_append_right _ List.mem_cons_self

theorem Cut.unique {x : Cut} {n i : ℕ}
    (lo : x.here.lo ≤ i) (hi : i < x.here.lo + 2*x.here.cap)
    (q : SlotRow) (mem : q ∈ x.rows) (span : q.Contains (x.fill n q) i) : q = x.here := by
  apply Classical.byContradiction
  intro ne
  rw [other_fill n ne] at span
  obtain ⟨l,h⟩ := span
  rcases List.mem_append.mp mem with before|rest
  · have := (List.pairwise_append.mp x.order).2.2 q before x.here List.mem_cons_self
    have := x.past q before
    omega
  · have after := (List.mem_cons.mp rest).resolve_left ne
    have := (List.pairwise_cons.mp (List.pairwise_append.mp x.order).2.1).1 q after
    omega

theorem Cut.advance (x : Cut) {n : ℕ} (room : n < 2*x.here.cap) :
    Allocation x.rows (x.fill n) (x.fill (n+1)) x.here := by
  refine ⟨x.is_member,by rw [x.self_fill,x.self_fill],
    fun _ _ ne => (other_fill _ ne).trans (other_fill _ ne).symm,?_⟩
  intro q hq span
  rw [x.self_fill] at span
  have he := Cut.unique (Nat.le_add_right _ n) (Nat.add_lt_add_left room _) q hq span
  subst q
  rw [x.self_fill] at span
  exact Nat.lt_irrefl _ span.2

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)

structure Position (x : Cut) (c : Shape) (owner : ℕ → ℕ) : Prop where
  lo : x.here.lo = c.lo
  cap : x.here.cap = c.cap
  bits : x.here.bits = c.bits
  tree : x.here.tree = c.t
  join : x.here.tip = false
  assigned : ∀ n, n < 2*c.cap → owner (c.lo+n) = c.t

theorem Position.probe {x : Cut} {owner : ℕ → ℕ} {c : Shape} {s w u : MachineState}
    {d r fee : ℕ} {a : Init.Args} {m z : List Entry} {is : List ℕ}
    {key : Node × Node} {ps : List (Node × Node)}
    (atRow : Position x c owner) (ct : Context c a c.lo)
    (h : Family s x.rows (x.fill m.length) owner c.lo) (small : m.length ≤ 2*c.cap)
    (ev : Event c s (key::ps) fee) (src : Chain s c.t (input s c.lo m.length) is)
    (effect : Effect s (slot c) a (input s c.lo m.length) is m
      (x.schedule.fee m.length) d w z r)
    (pub : Posted c w u) (size : z.length ≤ 2*c.cap) :
    Family u x.rows (x.fill z.length) owner c.lo := by
  have hp := (slot_eq ct.above).2.2
  have low : ∀ b, argId s b < x.here.lo := by rw [atRow.lo];exact event_prior ev
  have safe (b : Bool) : Protected x.rows (x.fill m.length) c.lo (argId s b) :=
    Or.inl (event_prior ev b)
  apply Family.post _ pub
  obtain ⟨i,_,hi,hit|miss⟩ := effect
  · obtain ⟨v,_,_,⟨hw,look⟩,eq,_⟩ := hit
    subst z
    obtain ⟨l,r,old⟩ := hit_local look
    change c.lo ≤ i at l
    change i < c.lo + m.length at r
    refine h.hit hp hi low safe (Cut.unique ?_ ?_) ?_ hw
    · rw [atRow.lo];exact l
    · rw [atRow.lo,atRow.cap];omega
    · rw [x.self_fill,atRow.lo];exact old
  · obtain ⟨v,_,rfl,hw,eq,_⟩ := miss
    subst z
    rw [List.length_append,List.length_singleton] at size ⊢
    have room : m.length < 2*c.cap := by omega
    have ad := x.advance (n:=m.length) (by rw [atRow.cap];exact room)
    have ht : a.t < 1024 := by rw [ct.tree];exact c.toConfig.range
    refine h.miss (args:=a) (p:=slot c) (is:=is) (x:=v) ad atRow.join atRow.lo.ge
      (by rw [atRow.lo];exact ct.pos) ?_ (ct.tree.trans atRow.tree.symm) ht ?_ hp ?_ low safe ?_ ?_
    · rw [x.self_fill,atRow.lo];exact hi
    · rw [x.self_fill,atRow.lo,ct.tree];exact atRow.assigned _ room
    · rw [x.self_fill,atRow.lo,atRow.tree];exact src
    · rw [x.self_fill,atRow.lo,atRow.bits,(event_port ev).actual]
      exact (event_port ev).compatible
    · rw [x.self_fill,atRow.lo];exact hw

def Global (x : Cut) (c : Shape) (a : Init.Args) (owner : ℕ → ℕ) : World :=
  fun s m => Index c a c.lo x.schedule s m ∧ Family s x.rows (x.fill m.length) owner c.lo

theorem Position.support {x : Cut} {owner : ℕ → ℕ} {c : Shape} {a : Init.Args} {e : MachineState}
    (atRow : Position x c owner) (site : Site c e a c.lo) :
    Support c a c.lo x.schedule (Global x c a owner) := by
  have small : x.schedule.prior ≤ x.schedule.limit := x.active
  have loc := BatchPlan.support site small atRow.cap
  refine ⟨loc.prior,loc.cap,fun _ _ h => loc.data _ _ h.1,fun _ _ h => loc.spare _ _ h.1,
    fun _ _ _ _ _ h => loc.chain _ _ _ _ _ h.1,?_⟩
  intro s w u m z key ps fee d r is i h ev src ad effect pub size
  exact ⟨loc.update _ _ _ _ _ _ _ _ _ _ _ _ h.1 ev src ad effect pub size,
    atRow.probe site.toContext h.2 (ad.old.length_le.trans size) ev src effect pub size⟩

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin
section
variable {s u : MachineState} {rows : List SlotRow} {count next : SlotRow → ℕ}
  {r : SlotRow} {owner : ℕ → ℕ} {floor : ℕ}

def Untouched (s u : MachineState) :=
  ∀ d : Word, (d.toNat < 1246360 ∨ 1361064 ≤ d.toNat) → d.toNat < 7281064 →
    u.getMem d = s.getMem d

theorem Untouched.shield (h : Untouched s u) : Shield s u := by
  refine ⟨fun q l r => h q (by omega) (by omega),fun q l r => h q (by omega) (by omega),
    fun q l r => h q (by omega) (by omega),?_,?_⟩
  · intro i hi;apply h <;> rw [value_nat hi] <;> omega
  · intro i hi;apply h <;> rw [second_nat hi] <;> omega

theorem Family.static (h : Family s rows count owner floor) (mem : Untouched s u) :
    Family u rows count owner floor := by
  refine h.move ⟨?_,?_⟩ mem.shield ?_
  · intro k hk
    rw [MachineState.getWord32,mem]
    · rfl
    all_goals rw [alignToDword_toNat,ptr32_nat Pairs.roomHead hk.le];omega
  · intro k hk
    rw [MachineState.getWord32,mem]
    · rfl
    all_goals rw [alignToDword_toNat,ptr32_nat Pairs.roomNext hk.le];omega
  · intro i hi side
    rw [Pairs.child,MachineState.getWord32,mem]
    · rfl
    all_goals rw [child_align hi side];omega

theorem Family.initial (h : EmptyTables s) (rs : List SlotRow) (own : ℕ → ℕ) :
    Family s rs (fun _ => 0) own 0 := by
  have empty : Used rs (fun _ => 0) = fun _ => False := by
    funext i
    apply propext
    simp [Used,SlotRow.Contains]
  refine ⟨Directory.empty rs h,?_,?_⟩
  · rw [empty];exact SeenPartition.initial h own
  · intro q _ _ i hi
    obtain ⟨l,r⟩ := hi
    omega
end

theorem untouched_result {s u : MachineState} {t m n : ℕ} {ys : List ℕ}
    (h : ResultAt s u t m n ys) (ht : t < 1024) : Untouched s u := by
  intro d hd hi
  apply h.frame
  · rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide)];omega
  · left;unfold cleanBase;omega

theorem Closed.family {x : Cut} {c : Shape} {e u : MachineState} {keep r : ℕ}
    {m : List Entry} {a : Init.Args} {owner : ℕ → ℕ}
    (h : Closed c e x.schedule (Global x c a owner) keep u m r) :
    Family u x.rows (x.fill m.length) owner c.lo := by
  obtain ⟨s,v,is,⟨_,fam⟩,mem,out,_⟩ := h.endState
  apply fam.static
  intro d hd hi
  exact (untouched_result out c.toConfig.range d hd hi).trans (congrFun mem d)

def Extra (c : Shape) (a : Init.Args) (x : Cut) (P : World) :=
  ∀ s w u m z key ps fee d r is i, P s m → Event c s (key::ps) fee →
    Chain s c.t (input s c.lo m.length) is → Added c s w c.lo m z i key →
    Effect s (slot c) a (input s c.lo m.length) is m
      (x.schedule.fee m.length) d w z r → Posted c w u → z.length ≤ 2*c.cap → P u z

theorem Position.with_extra {x : Cut} {owner : ℕ → ℕ} {c : Shape} {a : Init.Args}
    {e : MachineState} {P : World} (atRow : Position x c owner) (site : Site c e a c.lo)
    (keep : Extra c a x P) :
    Support c a c.lo x.schedule (fun s m => Global x c a owner s m ∧ P s m) := by
  have loc := atRow.support site
  refine ⟨loc.prior,loc.cap,fun _ _ h => loc.data _ _ h.1,fun _ _ h => loc.spare _ _ h.1,
    fun _ _ _ _ _ h => loc.chain _ _ _ _ _ h.1,?_⟩
  intro s w u m z key ps fee d r is i h ev src ad effect pub size
  exact ⟨loc.update _ _ _ _ _ _ _ _ _ _ _ _ h.1 ev src ad effect pub size,
    keep _ _ _ _ _ _ _ _ _ _ _ _ h.2 ev src ad effect pub size⟩

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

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
namespace BatchTip
open Init (word rowAddr row_nat row_distinct)
open Queue.World
open S2769 (Tr VT)

/-- The fixed fee includes room for the remaining installations to extend
any one of the seen chains. -/
def fee (n total later : ℕ) : ℕ := Budget.seenCharge total n later+16*(12-n)

def charge (n total later : ℕ) : ℕ := (12-n)*(fee n total later+294)+290

theorem charge_fits {n total later : ℕ} (hn : n ≤ 12) :
    charge n total later + 5*Budget.tri total + 11*Budget.tri n ≤
    5*Budget.tri (total+(12-n)) + 11*Budget.tri 12 + (12-n)*later + 8000*12 := by
  let d := 12-n
  have hnd : n+d = 12 := Nat.add_sub_of_le hn
  have hd : d ≤ 12 := by omega
  have hm : d*(16*d+294) ≤ 12*(16*12+294) :=
    Nat.mul_le_mul hd (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hd) 294)
  have h1 := Budget.tri_add total d
  have h2 := Budget.tri_add n d
  rw [hnd] at h2
  change d*(Budget.seenCharge total n later+16*d+294)+290 + 5*Budget.tri total +
    11*Budget.tri n ≤ 5*Budget.tri (total+d)+11*Budget.tri 12+d*later+8000*12
  rw [h1,h2]
  unfold Budget.seenCharge
  calc
    _ = 5*(Budget.tri total+total*d) + 11*(Budget.tri n+n*d) + d*later +
          d*(16*d+294)+290 := by ring
    _ ≤ _ := by omega

/-- All possible oracle buckets are contained in the actual allocation
pool, and the still unallocated part of this tip interval is disjoint. -/
theorem spare_of_pool {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {lo n total later : ℕ} {pool : List ℕ} (hn : n ≤ 12)
    (hseen : SeenPartition s owner used) (hp : ∀ i, used i → i ∈ pool)
    (hsize : pool.length ≤ total)
    (hlater : (pool.filter fun i => decide (lo+12 ≤ i)).length ≤ later)
    (hfresh : ∀ i, lo+n ≤ i → i < lo+12 → ¬ used i) :
    Batch.Spare s lo (lo+n) (lo+12) (fee n total later) := by
  intro z hz
  obtain ⟨ids,hhead,hlinks,hnd,hm⟩ := hseen.lists z hz
  have hu (i : ℕ) (hi : i ∈ ids) : used i := ((hm i).1 hi).1
  have hfree : ∀ i ∈ ids, i < lo+n ∨ lo+12 ≤ i := by
    intro i hi
    by_cases h1 : i < lo+n
    · exact Or.inl h1
    · exact Or.inr (Nat.le_of_not_gt (fun h2 => hfresh i (Nat.le_of_not_gt h1) h2 (hu i hi)))
  have ht : ids.length ≤ total := (hnd.length_le_of_subset (fun i hi => hp i (hu i hi))).trans hsize
  have hlocal : (ids.filter (Seen.localId ⟨lo,lo+12,0,0⟩)).length ≤ n := by
    have hsub : ids.filter (Seen.localId ⟨lo,lo+12,0,0⟩) ⊆ List.range' lo n := by
      intro i hi
      obtain ⟨hi,hsite⟩ := List.mem_filter.mp hi
      have hsite' := of_decide_eq_true hsite
      change lo ≤ i ∧ i < lo+12 at hsite'
      have hno := hfree i hi
      exact List.mem_range'_1.mpr ⟨hsite'.1,by omega⟩
    simpa only [List.length_range'] using (hnd.filter _).length_le_of_subset hsub
  have hf : (ids.filter (Seen.future ⟨lo,lo+12,0,0⟩)).length ≤ later := by
    apply le_trans ((hnd.filter _).length_le_of_subset _) hlater
    intro i hi
    obtain ⟨hi,hf⟩ := List.mem_filter.mp hi
    exact List.mem_filter.mpr ⟨hp i (hu i hi),hf⟩
  refine ⟨ids,hhead,hlinks,hfree,?_⟩
  rw [Seen.fee_sum _ (by simp)]
  rw [show lo+12-(lo+n) = 12-n by omega]
  unfold fee Budget.seenCharge
  omega

theorem ledger_of_prefix {s : MachineState} {lo t : ℕ} {vs : List Node}
    {owner : ℕ → ℕ} {used : ℕ → Prop} (hseen : SeenPartition s owner used)
    (hprefix : RecordPrefix s lo vs) (hlocal : ∀ i, lo ≤ i → i < lo+vs.length → used i ∧ owner i = t)
    (hkeep : ∀ j (hj : j < vs.length), Batch.keepId s (lo+j) ↔ vs.count vs[j] = 1) :
    Batch.Ledger s t lo vs :=
  ⟨fun i hi => (hprefix i hi).1,hkeep,(hseen.history hprefix hlocal).cover⟩

structure Stack (p : Word) : Prop where
  insert : room p 20
  batch : room (cell p 20) 16
  lower : 8609064 ≤ p.toNat
  upper : p.toNat+288 ≤ 16776888

def insertFrame (sp : Word) := word (sp.toNat-288)

theorem stack_of_sp {sp : Word} (hlo : 8609352 ≤ sp.toNat) (hhi : sp.toNat ≤ 16776888)
    (halign : sp.toNat % 8 = 0) :
    Stack (insertFrame sp) ∧ cell (cell (insertFrame sp) 20) 16 = sp := by
  have hp : (insertFrame sp).toNat = sp.toNat-288 := by
    unfold insertFrame word
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := sp.isLt;omega)]
  have ha : room (insertFrame sp) 20 := by
    unfold room MEMORY_BYTES
    rw [hp]
    exact ⟨by omega,by omega⟩
  have hb : room (cell (insertFrame sp) 20) 16 := by
    unfold room MEMORY_BYTES
    rw [cell_nat ha le_rfl,hp]
    exact ⟨by omega,by omega⟩
  refine ⟨⟨ha,hb,by omega,by omega⟩,?_⟩
  rw [BitVec.toNat_eq,cell_nat hb le_rfl,cell_nat ha le_rfl,hp]
  omega

theorem horizontal_of_subtree {whole tr : Tr} {root a : Init.Args}
    (h : SubtreeAt whole root tr a) (hl : Init.layout whole root = true)
    (hp : Insert.Horizontal root) : Insert.Horizontal a := by
  induction h with
  | here => exact hp
  | @left b n l r tr a sub h ih =>
    obtain ⟨_,ht,_,_,hl,_⟩ := Init.layout_join.mp hl
    exact ih hl (hp.children ht b l).1
  | @right b n l r tr a sub h ih =>
    obtain ⟨_,ht,_,_,_,hr⟩ := Init.layout_join.mp hl
    exact ih hr (hp.children ht b l).2

theorem input_of_rows {s : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf}
    {n f : ℕ} (hal : Init.layout (.tip 12) a = true) (hh : Insert.Horizontal a)
    (hframe : Stack p) (hpc : s.pc = 0x2308) (ht : s.getReg .x10 = word a.t)
    (hsp : s.getReg .x2 = cell (cell p 20) 16) (hl : Batch.Link (s.getReg .x1))
    (hr : NodeRows s (.tip 12) a n) (he : KeyEnvironment s xs) (hn : n ≤ 12)
    (hpos : 0 < Init.base (.tip 12) a) (hlim : Init.base (.tip 12) a+12 ≤ 160000)
    (hfirst : s.getMem (rowAddr a.t 10) = 0) (hclean : s.getMem (rowAddr a.t 11) = 0)
    (hs : Batch.Spare s (Init.base (.tip 12) a) (Init.base (.tip 12) a+n) (Init.base (.tip 12) a+12) f) :
    Batch.TipInput s p a xs (Init.base (.tip 12) a) n f := by
  obtain ⟨ha,hkind,_,_⟩ := Init.layout_tip.mp hal
  exact ⟨hpc,hsp,ht,hl,hframe.insert,hframe.batch,hframe.lower,hframe.upper,
    ha,hh,hkind,hpos,hlim,hn,hr.header 0 (by decide) (Or.inl (by decide)),
    by simpa [Init.header,hkind,word] using hr.header 4 (by decide) (Or.inl (by decide)),
    hr.header 5 (by decide) (Or.inl (by decide)),hr.countWord,
    hr.header 2 (by decide) (Or.inl (by decide)),hr.header 3 (by decide) (Or.inl (by decide)),
    he.level,he.leaves,he.deep,hfirst,hclean,hs⟩

private theorem tipList_size (vs : List Node) : (Batch.tipList vs).2.length ≤ 12 := by
  have h := List.length_filter_le (fun v : VT => (vs.count v.val == 1))
    ((List.range 12).map fun i => S2769.VT.low (vs.getD i 0) i)
  simpa [Batch.tipList,S2769.lone] using h

private theorem word_half {lo : ℕ} (h : lo < 160000) : (word lo) >>> 1 = word (lo/2) := by
  simp only [word,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : lo < 2^64),Nat.mod_eq_of_lt (by omega : lo/2 < 2^64),Nat.shiftRight_eq_div_pow]

private theorem item_row {s : MachineState} {t v j m k i : ℕ}
    (hv : v < 1024) (hj : j < 14) (hk : m+k < 86000) (hc : m+Batch.cleanCount s t < 86000)
    (hne : rowAddr v j ≠ rowAddr t 11) :
    (Batch.listItem s t m k i).getMem (rowAddr v j) = s.getMem (rowAddr v j) := by
  have hrow := row_nat hv hj
  let u := Batch.writeFirst s m k i
  have hu : Stable s u 7921064 8265064 := Batch.write32_range Batch.firstRoom hk _
  unfold Batch.listItem
  split
  · change (Batch.writeClean u t m (Batch.cleanCount s t) i).getMem (rowAddr v j) = _
    unfold Batch.writeClean
    have hw := Batch.write32_range (s:=u.setMem (rowAddr t 11) (word (Batch.cleanCount s t+1)))
      Batch.cleanRoom hc (BitVec.ofNat 32 i)
    exact (hw _ (Or.inl (by unfold Batch.cleanBase;omega))).trans
      ((MachineState.getMem_setMem_ne hne).trans (hu _ (Or.inl (by omega))))
  · exact hu _ (Or.inl (by omega))

private theorem items_row {s : MachineState} {t v j m i n : ℕ} {xs ys : List ℕ}
    (h : Batch.Arrays s t m xs ys) (ht : t < 1024) (hv : v < 1024) (hj : j < 14)
    (hk : m+xs.length+n ≤ 86000) (hc : m+ys.length+n ≤ 86000)
    (hne : rowAddr v j ≠ rowAddr t 11) :
    (Batch.listItems t m n xs.length i s).getMem (rowAddr v j) = s.getMem (rowAddr v j) := by
  induction n generalizing s i xs ys with
  | zero => rfl
  | succ n ih =>
    let w := Batch.listItem s t m xs.length i
    let zs := ys++(if Batch.usable s i then [i] else [])
    have he : Batch.cleanCount s t = ys.length := by
      rw [Batch.cleanCount,h.count,word,BitVec.toNat_ofNat]
      omega
    have hs : w.getMem (rowAddr v j) = s.getMem (rowAddr v j) :=
      item_row hv hj (by omega) (by rw [he];omega) hne
    have hz : zs.length ≤ ys.length+1 := by
      unfold zs
      split <;> simp
    have ha : Batch.Arrays w t m (xs++[i]) zs := h.item ht (by omega) (by omega)
    simpa only [Batch.listItems,List.length_append,List.length_singleton] using
      (ih (i:=i+1) ha (by simp;omega) (by omega)).trans hs

/-- The finishing loop writes only the two list counters in the active
row. Every other row field survives. -/
theorem tipState_row {s : MachineState} {t lo v j : ℕ} (ht : t < 1024) (hv : v < 1024)
    (hj : j < 14) (hlim : lo+12 ≤ 160000) (hc : s.getMem (rowAddr t 11) = 0)
    (h10 : v ≠ t ∨ j ≠ 10) (h11 : v ≠ t ∨ j ≠ 11) :
    (Batch.tipState s t lo).getMem (rowAddr v j) = s.getMem (rowAddr v j) := by
  have h : Batch.Arrays s t (lo/2) [] [] := ⟨hc,by simp [Batch.Segment],by simp [Batch.Segment]⟩
  rw [Batch.tipState,MachineState.getMem_setMem_ne (row_distinct hv ht hj (by decide) h10)]
  exact items_row h ht hv hj (by simp;omega) (by simp;omega) (row_distinct hv ht hj (by decide) h11)

/-- Oracle trials change the current row's record count, and leave all
row headers and every other row's counts unchanged. -/
theorem installs_row {s u : MachineState} {p : Word} {a : Init.Args} {lo n j : ℕ} {ys : List Node}
    (hp : Stack p) (ht : a.t < 1024) (hl : lo+12 < 160000) (hn : n+j ≤ 12)
    (htrace : Batch.Installs s p a lo n j ys u) {v k : ℕ} (hv : v < 1024) (hk : k < 14)
    (hne : v ≠ a.t ∨ k ≠ 7) : u.getMem (rowAddr v k) = s.getMem (rowAddr v k) := by
  have ha := cell_nat hp.insert le_rfl
  have hrow := row_nat hv hk
  have hlow := hp.lower
  induction htrace with
  | start hm => exact hm _ (Or.inl (by omega))
  | @next q zs w x out node _ hm _ he ih =>
    obtain ⟨mid,hmiddle,_,_,hc⟩ := he
    have hpub := completed_publication hc ht (by omega) (by omega)
    exact (hpub.rest _ (by omega) (by omega) (row_distinct hv ht hk (by decide) hne) (Or.inl (by omega))).trans
      ((hmiddle _ (Or.inl (by omega))).trans ((congrFun hm _).trans (ih (by omega))))

theorem done_row {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f : ℕ} (h : Batch.TipInput s p a xs lo n f) (hl : lo+12 < 160000)
    (hdone : Batch.TipDone s p a lo n f u ys) {v k : ℕ} (hv : v < 1024) (hk : k < 14)
    (h7 : v ≠ a.t ∨ k ≠ 7) (h10 : v ≠ a.t ∨ k ≠ 10) (h11 : v ≠ a.t ∨ k ≠ 11) :
    u.getMem (rowAddr v k) = s.getMem (rowAddr v k) := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  exact (congrFun hm _).trans ((tipState_row ht hv hk h.limit hc h10 h11).trans
    ((congrFun hmem _).trans (installs_row ⟨h.insertRoom,h.batchRoom,h.lower,h.upper⟩ ht hl
      (by have := h.count;omega) loop.trace hv hk h7)))

theorem done_count {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f : ℕ} (h : Batch.TipInput s p a xs lo n f) (hdone : Batch.TipDone s p a lo n f u ys) :
    u.getMem (rowAddr a.t 7) = word 12 := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,hcount,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  exact (congrFun hm _).trans ((tipState_row ht ht (by decide) h.limit hc (Or.inr (by decide))
    (Or.inr (by decide))).trans ((congrFun hmem _).trans hcount.seen))

private theorem pair_read_after_create {s v u : MachineState} {p : Word} {t lo id : ℕ} {x : Node}
    {b n i : ℕ} (h : Insert.Created s v u p t lo id x) (ht : t < 1024) (hi : id < 160000)
    (hr : room32 b n) (hj : i < n) (hd0 : b+4*n ≤ 1361064 ∨ 6001064 ≤ b)
    (hd1 : b+4*n ≤ 6641064 ∨ 7281064 ≤ b) (hd2 : b+4*n ≤ 984216 ∨ 1246360 ≤ b)
    (hd3 : b+4*n ≤ 1246360 ∨ 1361064 ≤ b) :
    u.getWord32 (ptr32 b i) = v.getWord32 (ptr32 b i) := by
  obtain ⟨a,is,_,he,_,_,_,hm⟩ := h.effect
  have hh : a.hi < 160000 := by rwa [he]
  let z := Seen.hash a.x t
  let w := Batch.flaggedState v a is
  let n' := w.setWord32 (ptr32 6641064 a.hi) (BitVec.ofNat 32 (headId is))
  let h' := n'.setWord32 (ptr32 984216 z) (BitVec.ofNat 32 a.hi)
  have hm' : u.mem = (h'.setMem (rowAddr t 7) (w.getMem (rowAddr t 7)+1#64)).mem := hm
  have hw : Stable v w 1361064 6001064 := Batch.flags_range v hh is
  have hn : Stable w n' 6641064 7281064 := Batch.write32_range Seen.roomNext hh _
  have hk : Stable n' h' 984216 1246360 := Batch.write32_range Seen.roomHead (Seen.hash_lt a.x t) _
  have hs : Stable h' (h'.setMem (rowAddr t 7) (w.getMem (rowAddr t 7)+1#64)) 1246360 1361064 :=
    Batch.row_store ht (by decide) _
  rw [show u.getWord32 (ptr32 b i) =
    (h'.setMem (rowAddr t 7) (w.getMem (rowAddr t 7)+1#64)).getWord32 (ptr32 b i) from by
      simp only [MachineState.getWord32,MachineState.getMem,hm'],
    hs.read32 hr hj hd3,hk.read32 hr hj hd2,hn.read32 hr hj hd1,hw.read32 hr hj hd0]

private theorem pair_after_tip {s u : MachineState} {p : Word} {a : Init.Args}
    {lo n : ℕ} {x : Node} {paired : ℕ → Prop} (h : PairIndex s paired)
    (ht : a.t < 1024) (hp : 7281064 ≤ p.toNat) (hi : lo+n < 160000) (hf : ¬ paired (lo+n))
    (res : Insert.TipResult s p a lo n u x) : PairIndex u paired := by
  obtain ⟨mid,hmem,_,_,pre,hhash,hcreated⟩ := res
  have hP := (h.stack hmem (by omega)).stack hhash.mem (by omega)
  have hpub := created_publication hcreated ht hi
  refine hP.move ?_ ?_ ?_
  · intro z hz
    exact pair_read_after_create hcreated ht hi Pairs.roomHead hz (by decide) (by decide) (by decide) (by decide)
  · intro j hj
    exact pair_read_after_create hcreated ht hi Pairs.roomNext hj (by decide) (by decide) (by decide) (by decide)
  · intro j hj side
    have hb := (hP.bounded j hj).2
    have hn : j ≠ lo+n := fun e => hf (e ▸ hj)
    have ha := child_align hb side
    have hr := row_nat ht (by decide : 7 < 14)
    have hne : alignToDword (childPtr j side) ≠ rowAddr a.t 7 := by
      rw [ne_eq,BitVec.toNat_eq,ha,hr]
      omega
    unfold Pairs.child
    rw [MachineState.getWord32,hpub.rest _ (by omega) (by omega) hne (by omega)]
    rfl

def Extended (used : ℕ → Prop) (lo n j i : ℕ) : Prop := used i ∨ lo+n ≤ i ∧ i < lo+n+j

/-- Record ownership is fixed over the whole unfilled part of the tip row. -/
structure Allocation (owner : ℕ → ℕ) (used paired : ℕ → Prop) (t lo n : ℕ) : Prop where
  owner_at : ∀ i, lo+n ≤ i → i < lo+12 → owner i = t
  free : ∀ i, lo+n ≤ i → i < lo+12 → ¬ used i
  free_pair : ∀ i, lo+n ≤ i → i < lo+12 → ¬ paired i

theorem installs_tables {s u : MachineState} {p : Word} {a : Init.Args} {lo n j : ℕ} {ys : List Node}
    {owner : ℕ → ℕ} {marks : TableMarks} (hp : Stack p) (ht : a.t < 1024) (hlo : 0 < lo)
    (hlim : lo+12 < 160000) (htables : Tables s owner marks)
    (hall : Allocation owner marks.seen marks.pairs a.t lo n) (hn : n+j ≤ 12)
    (htrace : Batch.Installs s p a lo n j ys u) :
    Tables u owner ⟨Extended marks.seen lo n j,marks.pairs⟩ := by
  have ha := cell_nat hp.insert le_rfl
  have hb := hp.lower
  induction htrace with
  | start hm =>
    have he : Extended marks.seen lo n 0 = marks.seen := by
      funext i
      apply propext
      unfold Extended
      rw [Nat.add_zero]
      exact ⟨fun h => h.elim id (fun h => (Nat.not_lt_of_ge h.1 h.2).elim),Or.inl⟩
    rw [he]
    exact ⟨htables.seen.stack hm (by omega),htables.pairs.stack hm (by omega)⟩
  | @next q zs w x out node _ hm _ he ih =>
    obtain ⟨hseen,hpair⟩ := ih (by omega)
    have hseen' := hseen.memEq hm
    have hpair' := hpair.memEq hm
    have hf : ¬ Extended marks.seen lo n q (lo+(n+q)) := by
      have hnew := hall.free (lo+(n+q)) (by omega) (by omega)
      intro h
      rcases h with hu | ⟨_,hhi⟩
      · exact hnew hu
      · omega
    have hp' := pair_after_tip hpair' ht (by omega) (by omega)
      (hall.free_pair _ (by omega) (by omega)) he
    obtain ⟨mid,hmem,_,_,hdone⟩ := he
    have hs := (hseen'.stack hmem (by omega)).completed hf (hall.owner_at _ (by omega) (by omega))
      ⟨by omega,by omega⟩ ht (by omega) hdone
    have he : Extended marks.seen lo n (q+1) = (fun i => Extended marks.seen lo n q i ∨ i = lo+(n+q)) := by
      funext i
      apply propext
      unfold Extended
      constructor
      · rintro (h | ⟨hl,hh⟩)
        · exact Or.inl (Or.inl h)
        · by_cases he : i < lo+n+q
          · exact Or.inl (Or.inr ⟨hl,he⟩)
          · exact Or.inr (by omega)
      · rintro ((h | ⟨hl,hh⟩) | rfl)
        · exact Or.inl h
        · exact Or.inr ⟨hl,by omega⟩
        · exact Or.inr ⟨by omega,by omega⟩
    rw [he]
    exact ⟨hs,hp'⟩

private theorem read32_range {s u : MachineState} {b n i lo hi : ℕ}
    (hr : room32 b n) (hb : i < n) (hl : lo ≤ b) (hh : b+4*n ≤ hi)
    (hm : ∀ q : Word, lo ≤ q.toNat → q.toNat < hi → u.getMem q = s.getMem q) :
    u.getWord32 (ptr32 b i) = s.getWord32 (ptr32 b i) := by
  have ha := hr.1
  have hv := ptr32_nat hr hb.le
  rw [MachineState.getWord32,hm _] <;> try rfl
  all_goals rw [alignToDword_toNat,hv];omega

theorem tipState_tables {s : MachineState} {t lo : ℕ} {owner : ℕ → ℕ} {marks : TableMarks}
    (h : Tables s owner marks) (ht : t < 1024) (hlim : lo+12 ≤ 160000)
    (hc : s.getMem (rowAddr t 11) = 0) : Tables (Batch.tipState s t lo) owner marks := by
  have hz : Batch.cleanCount s t = 0 := by rw [Batch.cleanCount,hc];rfl
  have hm := Batch.tipState_rest ht hlim hz
  have hlow (q : Word) (_ : 0 ≤ q.toNat) (hh : q.toNat < 1246360) :
      (Batch.tipState s t lo).getMem q = s.getMem q := hm q (Or.inl hh)
  obtain ⟨_,_,hhigh⟩ := Batch.tip_segments ht hlim hc
  refine ⟨h.seen.move (fun z hz => read32_range Seen.roomHead hz (by decide) (by decide) hlow)
    (fun i hi => read32_range Seen.roomNext hi (by decide) (by decide) hhigh) ?_,
    h.pairs.move (fun z hz => read32_range Pairs.roomHead hz (by decide) (by decide) hlow)
      (fun i hi => read32_range Pairs.roomNext hi (by decide) (by decide) hhigh) ?_⟩
  · intro i hi
    have hb := (h.seen.bounded i hi).2
    have ha := value_nat hb
    exact hhigh _ (by omega) (by omega)
  · intro i hi side
    have hb := (h.pairs.bounded i hi).2
    have ha := child_align hb side
    unfold Pairs.child
    rw [MachineState.getWord32,hhigh _ (by omega) (by omega)]
    rfl

/-- The finished tip extends only the seen table, at its owned consecutive
record IDs, and keeps the pair index intact. -/
theorem done_tables {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f : ℕ} {owner : ℕ → ℕ} {marks : TableMarks}
    (h : Batch.TipInput s p a xs lo n f) (hlim : lo+12 < 160000)
    (htables : Tables s owner marks) (hall : Allocation owner marks.seen marks.pairs a.t lo n)
    (hdone : Batch.TipDone s p a lo n f u ys) :
    Tables u owner ⟨Extended marks.seen lo n (12-n),marks.pairs⟩ := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  have hp := installs_tables (j:=12-n) ⟨h.insertRoom,h.batchRoom,h.lower,h.upper⟩ ht h.nonzero hlim
    htables hall (by have := h.count;omega) loop.trace
  exact (tipState_tables (hp.memEq hmem) ht h.limit hc).memEq hm

theorem done_static {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f : ℕ} (h : Batch.TipInput s p a xs lo n f) (hdone : Batch.TipDone s p a lo n f u ys) :
    Stable s u 722072 (p.toNat+288) := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hrow : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  have hc : Batch.cleanCount w a.t = 0 := by rw [Batch.cleanCount,hrow];rfl
  have hrest := Batch.tipState_rest ht h.limit hc
  intro q hq
  have hlow := h.lower
  exact (congrFun hm q).trans ((hrest q (by omega)).trans ((congrFun hmem q).trans (loop.rest q hq)))

theorem done_ledger {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {vs ys : List Node}
    {lo f : ℕ} (h : Batch.TipInput s p a xs lo vs.length f) (hlim : lo+12 < 160000)
    (hlt : Batch.Ledger s a.t lo vs) (hdone : Batch.TipDone s p a lo vs.length f u ys) :
    Batch.Ledger u a.t lo (vs++ys) := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have hn := h.count
  have ht := Init.Args.tree h.ok
  obtain ⟨_,_,hw⟩ := Batch.ledger_trace h hlim hlt rfl loop.trace (by omega)
  have len : (vs++ys).length = 12 := by rw [List.length_append,filled.length];omega
  have h' := hw.move (by omega) (l:=7281064) (r:=7281064) (fun q _ => congrFun hmem q) le_rfl
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  have hz : Batch.cleanCount w a.t = 0 := by rw [Batch.cleanCount,hc];rfl
  obtain ⟨_,_,hband⟩ := Batch.tip_segments ht h.limit hc
  have hrest := Batch.tipState_rest ht h.limit hz
  have hv (q : Word) (ha : 1361064 ≤ q.toNat) (hb : q.toNat < 7921064) :
      u.getMem q = w.getMem q := (congrFun hm q).trans (hband q ha hb)
  have hv0 (i : ℕ) (hi : i < 160000) : u.getMem (valPtr i) = w.getMem (valPtr i) := by
    exact hv _ (by rw [value_nat hi];omega) (by rw [value_nat hi];omega)
  have hlow (q : Word) (_ : 0 ≤ q.toNat) (hh : q.toNat < 1246360) :
      u.getMem q = w.getMem q := (congrFun hm q).trans (hrest q (Or.inl hh))
  have hlinks (is : List ℕ) (hs : Links w 6641064 is) : Links u 6641064 is := by
    induction is with
    | nil => trivial
    | cons i is ih =>
      exact ⟨hs.1,hs.2.1,(read32_range Seen.roomNext hs.2.1 (by decide) (by decide) hv).trans hs.2.2.1,
        ih hs.2.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hi : lo+j < 160000 := by omega
    rw [Insert.value,hv0 _ hi,hv _ (by rw [second_nat hi];omega) (by rw [second_nat hi];omega)]
    exact h'.slot j hj
  · intro j hj
    unfold Batch.keepId
    rw [Insert.byte_unchanged (i:=lo+j) (s:=w) (by omega) (fun q hl hu => hv q (by omega) (by omega))]
    exact h'.keep j hj
  · intro z hz
    obtain ⟨is,hhead,hl,hcov⟩ := h'.cover z hz
    refine ⟨is,(read32_range Seen.roomHead hz (by decide) (by decide) hlow).trans hhead, hlinks is hl,?_⟩
    intro i hi hupper hh
    exact hcov i hi hupper (by rwa [hv0 _ (by omega)] at hh)

theorem rows_of_subtree {s : MachineState} {whole tr : Tr} {root a : Init.Args} {counts : ℕ → ℕ}
    (hs : SubtreeAt whole root tr a) (h : RuntimeForest s counts whole root) : NodeRows s tr a (counts a.t) := by
  induction hs with
  | here tr a => cases tr <;> first | exact h | exact h.1
  | left _ ih => exact ih h.2.1
  | right _ ih => exact ih h.2.2

theorem layout_of_subtree {whole tr : Tr} {root a : Init.Args}
    (hs : SubtreeAt whole root tr a) (h : Init.layout whole root = true) : Init.layout tr a = true := by
  induction hs with
  | here => exact h
  | left _ ih => exact ih (Init.layout_join.mp h).2.2.2.2.1
  | right _ ih => exact ih (Init.layout_join.mp h).2.2.2.2.2

theorem done_forest {s u : MachineState} {p : Word} {a root : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f : ℕ} {whole : Tr} {counts : ℕ → ℕ}
    (h : Batch.TipInput s p a xs lo n f) (hlim : lo+12 < 160000)
    (hdone : Batch.TipDone s p a lo n f u ys) (hl : Init.layout whole root = true)
    (hf : RuntimeForest s counts whole root) :
    RuntimeForest u (fun t => if t = a.t then 12 else counts t) whole root := by
  have hrow {tr : Tr} {arg : Init.Args} (hr : NodeRows s tr arg (counts arg.t)) (ht : arg.t < 1024) :
      NodeRows u tr arg (if arg.t = a.t then 12 else counts arg.t) := by
    refine ⟨?_ ,?_⟩
    · intro j hj hjs
      exact (done_row h hlim hdone ht hj (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inr (by omega))).trans (hr.header j hj hjs)
    · by_cases he : arg.t = a.t
      · rw [if_pos he,he]
        exact done_count h hdone
      · rw [if_neg he]
        exact (done_row h hlim hdone ht (by decide) (Or.inl he) (Or.inl he) (Or.inl he)).trans hr.countWord
  induction whole generalizing root with
  | tip n => exact hrow hf (Init.Args.tree (Init.layout_tip.mp hl).1)
  | join b n l r ihl ihr =>
    obtain ⟨hok,_,_,_,hL,hR⟩ := Init.layout_join.mp hl
    exact ⟨hrow hf.1 (Init.Args.tree hok),ihl hL hf.2.1,ihr hR hf.2.2⟩

theorem tip_range {a : Init.Args} (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) :
    0 < Init.base (.tip 12) a ∧ Init.base (.tip 12) a+12 < 160000 := by
  have hne := (Init.layout_tip.mp (layout_of_subtree hs Init.top_layout)).2.2.2
  have hr := hs.ranges (own_range_mem (tr:=.tip 12) hne)
  obtain ⟨hlo,hhi⟩ := record_range_bounds hr
  change 2 ≤ (ownRange (.tip 12) a).first at hlo
  have hsum : Init.root.tid+Init.values (treeShape 3) = Init.nextId (treeShape 3) Init.root+2 := by
    rw [root_shape]
    change 2+(Init.values (subTree 0)+Init.values (subTree 1)+2) =
      2+(Init.values (subTree 0)+Init.values (subTree 1)+2-2)+2
    omega
  rw [hsum,Init.top_sizes.2.1] at hhi
  rw [Init.base,if_neg hne]
  change (ownRange (.tip 12) a).last ≤ 103838+2 at hhi
  have he : (ownRange (.tip 12) a).last = (ownRange (.tip 12) a).first+24 := rfl
  rw [he] at hhi
  exact ⟨by change 0 < (ownRange (.tip 12) a).first;omega,
    by change (ownRange (.tip 12) a).first+12 < 160000;omega⟩

def RootUsed (counts : ℕ → ℕ) := RecordsUsed (treeShape 3) Init.root (fun r => counts r.tree)
def RootOwner := recordOwner (treeShape 3) Init.root

theorem root_allocation {a : Init.Args} {n : ℕ} {counts : ℕ → ℕ} {paired : ℕ → Prop}
    (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hn : counts a.t = n)
    (hpair : ∀ i, paired i → RootUsed counts i) :
    Allocation RootOwner (RootUsed counts) paired a.t (Init.base (.tip 12) a) n := by
  have hne := (Init.layout_tip.mp (layout_of_subtree hs Init.top_layout)).2.2.2
  let lo := Init.base (.tip 12) a
  have each (i : ℕ) (hl : lo+n ≤ i) (hh : i < lo+12) : RootOwner i = a.t ∧ ¬ RootUsed counts i := by
    let future : ℕ → ℕ := fun t => if t = a.t then i-lo else counts t
    have hf : future a.t = i-lo := by simp [future]
    have hk : future a.t < 2*(Tr.tip 12).cap := by rw [hf];change i-lo < 24;omega
    have hnew := hs.next_record (count:=future) hne hk
    dsimp only at hnew
    change RootOwner (lo+future a.t) = a.t ∧ ¬ RootUsed future (lo+future a.t) at hnew
    rw [hf,Nat.add_sub_of_le (by omega)] at hnew
    refine ⟨hnew.1,?_⟩
    rintro ⟨r,hr,hspan,hcount⟩
    refine hnew.2 ⟨r,hr,hspan,?_⟩
    change i < r.first+counts r.tree at hcount
    by_cases he : r.tree = a.t
    · simp only [future,if_pos he]
      rw [he,hn] at hcount
      omega
    · simpa only [future,if_neg he] using hcount
  exact ⟨fun i hl hh => (each i hl hh).1,fun i hl hh => (each i hl hh).2,
    fun i hl hh hp => (each i hl hh).2 (hpair i hp)⟩

theorem root_local_prefix {a : Init.Args} {n : ℕ} {counts : ℕ → ℕ}
    (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hn : counts a.t = n) (hcap : n ≤ 12) :
    ∀ i, Init.base (.tip 12) a ≤ i → i < Init.base (.tip 12) a+n → RootUsed counts i ∧ RootOwner i = a.t := by
  have hne := (Init.layout_tip.mp (layout_of_subtree hs Init.top_layout)).2.2.2
  let r := ownRange (.tip 12) a
  have hr := hs.ranges (own_range_mem (tr:=.tip 12) hne)
  have he : Init.base (.tip 12) a = r.first := if_neg hne
  intro i hl hh
  rw [he] at hl hh
  have hb : r.Has i := ⟨hl,by change i < r.first+24;omega⟩
  refine ⟨⟨r,hr,hb,?_⟩,record_owner_at hr hb⟩
  change i < r.first+counts a.t
  rwa [hn]

/-- This range is enough to transport both physical pair arrays across the
native trace. The final list-writing pass preserves them as well. -/
private theorem installs_read32 {s u : MachineState} {p : Word} {a : Init.Args}
    {lo n j b size i : ℕ} {ys : List Node}
    (hp : Stack p) (ht : a.t < 1024) (hl : lo+12 < 160000) (hn : n+j ≤ 12)
    (htrace : Batch.Installs s p a lo n j ys u) (hr : room32 b size) (hi : i < size)
    (hbase : b+4*size ≤ 8609064) (hd0 : b+4*size ≤ 1361064 ∨ 6001064 ≤ b)
    (hd1 : b+4*size ≤ 6641064 ∨ 7281064 ≤ b) (hd2 : b+4*size ≤ 984216 ∨ 1246360 ≤ b)
    (hd3 : b+4*size ≤ 1246360 ∨ 1361064 ≤ b) :
    u.getWord32 (ptr32 b i) = s.getWord32 (ptr32 b i) := by
  have ha := cell_nat hp.insert le_rfl
  have hb := hp.lower
  induction htrace with
  | start hm => exact hm.read32 hr hi (Or.inl (by omega))
  | @next k zs w x out node _ hm _ he ih =>
    obtain ⟨mid,hmem,_,_,before,hhash,hc⟩ := he
    have hpost := pair_read_after_create hc ht (by omega) hr hi hd0 hd1 hd2 hd3
    rw [hpost,hhash.mem.read32 hr hi (Or.inl (by omega)),hmem.read32 hr hi (Or.inl (by omega))]
    exact (show x.getWord32 (ptr32 b i) = w.getWord32 (ptr32 b i) from by
      simp only [MachineState.getWord32,MachineState.getMem,hm]).trans (ih (by omega))

structure PairReads (s u : MachineState) : Prop where
  head : ∀ z < 65536, u.getWord32 (ptr32 722072 z) = s.getWord32 (ptr32 722072 z)
  next : ∀ i < 160000, u.getWord32 (ptr32 6001064 i) = s.getWord32 (ptr32 6001064 i)

theorem done_pair_reads {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f : ℕ} (h : Batch.TipInput s p a xs lo n f) (hlim : lo+12 < 160000)
    (hdone : Batch.TipDone s p a lo n f u ys) : PairReads s u := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  have hz : Batch.cleanCount w a.t = 0 := by rw [Batch.cleanCount,hc];rfl
  have hr := Batch.tipState_rest ht h.limit hz
  obtain ⟨_,_,hband⟩ := Batch.tip_segments ht h.limit hc
  have hl (q : Word) (_ : 0 ≤ q.toNat) (hf : q.toNat < 1246360) :
      (Batch.tipState w a.t lo).getMem q = w.getMem q := hr q (Or.inl hf)
  have ha {b i : ℕ} : u.getWord32 (ptr32 b i) = (Batch.tipState w a.t lo).getWord32 (ptr32 b i) := by
    simp only [MachineState.getWord32,MachineState.getMem,hm]
  have hb {b i : ℕ} : w.getWord32 (ptr32 b i) = before.getWord32 (ptr32 b i) := by
    simp only [MachineState.getWord32,MachineState.getMem,hmem]
  have hs {b size i : ℕ} := installs_read32 (b:=b) (size:=size) (i:=i) ⟨h.insertRoom,h.batchRoom,h.lower,h.upper⟩ ht hlim
    (show n+(12-n) ≤ 12 by have := h.count;omega) loop.trace
  refine ⟨?_,?_⟩
  · intro z hz
    exact ha.trans ((read32_range Pairs.roomHead hz (by decide) (by decide) hl).trans
      (hb.trans (hs Pairs.roomHead hz (by decide) (by decide) (by decide) (by decide) (by decide))))
  · intro i hi
    exact ha.trans ((read32_range Pairs.roomNext hi (by decide) (by decide) hband).trans
      (hb.trans (hs Pairs.roomNext hi (by decide) (by decide) (by decide) (by decide) (by decide))))

private theorem installs_old_record {s u : MachineState} {p : Word} {a : Init.Args}
    {lo n k i : ℕ} {ys : List Node}
    (hp : Stack p) (ht : a.t < 1024) (hl : lo+12 < 160000) (hn : n+k ≤ 12)
    (htrace : Batch.Installs s p a lo n k ys u) (hi : i < 160000) (hne : i < lo+n ∨ lo+12 ≤ i)
    (q : Word) (hlo : 1361064+24*i ≤ q.toNat) (hhi : q.toNat < 1361064+24*(i+1)) :
    u.getMem q = s.getMem q := by
  have ha := cell_nat hp.insert le_rfl
  have hb := hp.lower
  induction htrace with
  | start hm => exact hm q (Or.inl (by omega))
  | @next j zs w x out node _ hm _ he ih =>
    obtain ⟨mid,hmem,_,_,hc⟩ := he
    have hpub := completed_publication hc ht (by omega) (by omega)
    have hr := row_nat ht (by decide : 7 < 14)
    have hs : q ≠ rowAddr a.t 7 := by rw [ne_eq,BitVec.toNat_eq,hr];omega
    exact (hpub.rest q (by omega) (by omega) hs (by omega)).trans
      ((hmem q (Or.inl (by omega))).trans ((congrFun hm q).trans (ih (by omega))))

/-- Node words and child pointers outside the new allocation are unchanged,
including the records already allocated by the lazy phase of this tip. -/
theorem done_old_record {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f i : ℕ} (h : Batch.TipInput s p a xs lo n f) (hl : lo+12 < 160000)
    (hdone : Batch.TipDone s p a lo n f u ys) (hi : i < 160000) (hne : i < lo+n ∨ lo+12 ≤ i) :
    KeyRoot.stored u i = KeyRoot.stored s i ∧ ∀ side, Pairs.child u i side = Pairs.child s i side := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  obtain ⟨_,_,hband⟩ := Batch.tip_segments ht h.limit hc
  have keep (q : Word) (hlo : 1361064+24*i ≤ q.toNat) (hhi : q.toNat < 1361064+24*(i+1)) :
      u.getMem q = s.getMem q := (congrFun hm q).trans ((hband q (by omega) (by omega)).trans
        ((congrFun hmem q).trans (installs_old_record ⟨h.insertRoom,h.batchRoom,h.lower,h.upper⟩ ht hl
          (by have := h.count;omega) loop.trace hi hne q hlo hhi)))
  constructor
  · unfold KeyRoot.stored
    rw [keep _ (by rw [value_nat hi]) (by rw [value_nat hi];omega),
      keep _ (by rw [second_nat hi];omega) (by rw [second_nat hi];omega)]
  · intro side
    unfold Pairs.child
    rw [MachineState.getWord32,keep _ (by rw [child_align hi];omega) (by rw [child_align hi];omega)]
    rfl

theorem created_flag_outside {s v u : MachineState} {p : Word} {t lo id i : ℕ} {x : Node}
    (ht : t < 1024) (hi : i < 160000) (hid : id < 160000) (horder : lo ≤ id) (hne : i < lo ∨ id < i)
    (h : Insert.Created s v u p t lo id x) : u.getByte (Seen.flag i) = v.getByte (Seen.flag i) := by
  obtain ⟨a,is,hlo,hidx,_,_,_,hm⟩ := h.effect
  have hh : a.hi < 160000 := by rwa [hidx]
  have hne' : i < a.lo ∨ a.hi < i := by simpa [hlo,hidx] using hne
  let w := Batch.flaggedState v a is
  let saved := Seen.save v a (v.getReg .x15) (v.getReg .x14)
  have hm' : u.mem = (Seen.publish w t a.hi (Seen.hash a.x t) (headId is)).mem := hm
  have hp : u.getByte (Seen.flag i) = (Seen.publish w t a.hi (Seen.hash a.x t) (headId is)).getByte (Seen.flag i) := by
    simp only [MachineState.getByte,MachineState.getMem,hm']
  have hs : Stable v saved (1361064+24*a.hi) (1361064+24*(a.hi+1)) := Seen.save_stable hh rfl
  have hs' := Insert.byte_unchanged (i:=i) hi (fun q hl hu => hs q (by omega))
  have he : Insert.checkedState v a = Seen.clear saved a.hi := rfl
  have hh' : (Insert.checkedState v a).getByte (Seen.flag i) = saved.getByte (Seen.flag i) := by
    rw [he,Seen.clear,getByte_setByte_ne _ _ _ _ (by
      rw [ne_eq,BitVec.toNat_eq,Seen.flag_nat hh,Seen.flag_nat hi]
      have hlohi : a.lo ≤ a.hi := by rw [hlo,hidx];omega
      omega)]
  have hf : w.getByte (Seen.flag i) = (Insert.checkedState v a).getByte (Seen.flag i) := by
    change (Seen.marked (Insert.checkedState v a) a.hi
      (is.find? (Seen.twin (Insert.checkedState v a) a))).getByte (Seen.flag i) = _
    cases hj : is.find? (Seen.twin (Insert.checkedState v a) a) with
    | none => rfl
    | some j =>
      have hlocal := (Batch.hit_info hj).1
      have hji := hlocal.2.trans hh
      have hne1 : i ≠ a.hi := by omega
      have hne2 : i ≠ j := by omega
      rw [Seen.marked,Seen.mark_byte _ hh hji hi,if_neg (not_or.mpr ⟨hne1,hne2⟩)]
  rw [hp,Insert.byte_unchanged (i:=i) hi (fun q hl hu =>
    Batch.published_range ht hh (Seen.hash_lt a.x t) _ q (by omega) hu),hf,hh',hs']

private theorem installs_flags {s u : MachineState} {p : Word} {a : Init.Args} {lo n j i : ℕ}
    {ys : List Node} (hp : Stack p) (ht : a.t < 1024) (hl : lo+12 < 160000) (hn : n+j ≤ 12)
    (htrace : Batch.Installs s p a lo n j ys u) (hi : i < 160000) (hne : i < lo ∨ lo+12 ≤ i) :
    u.getByte (Seen.flag i) = s.getByte (Seen.flag i) := by
  have hb := hp.lower
  induction htrace with
  | start hm =>
    have ha := cell_nat hp.insert le_rfl
    exact Insert.byte_unchanged hi (fun q hl hu => hm q (Or.inl (by omega)))
  | @next k zs w x out node _ hm _ he ih =>
    obtain ⟨mid,hmem,_,_,before,hhash,hc⟩ := he
    rw [created_flag_outside ht hi (by omega) (by omega) (by omega) hc,
      Insert.byte_unchanged hi (fun q hl hu => hhash.mem q (Or.inl (by omega))),
      Insert.byte_unchanged hi (fun q hl hu => hmem q (Or.inl (by omega)))]
    exact (show x.getByte (Seen.flag i) = w.getByte (Seen.flag i) from by
      simp only [MachineState.getByte,MachineState.getMem,hm]).trans (ih (by omega))

/-- A successful or duplicate tip trial updates flags only inside its
own record row. Other rows retain their individual flag bytes. -/
theorem done_flags {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f i : ℕ} (h : Batch.TipInput s p a xs lo n f) (hlim : lo+12 < 160000)
    (hdone : Batch.TipDone s p a lo n f u ys) (hi : i < 160000) (hne : i < lo ∨ lo+12 ≤ i) :
    u.getByte (Seen.flag i) = s.getByte (Seen.flag i) := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  obtain ⟨_,_,hband⟩ := Batch.tip_segments ht h.limit hc
  rw [show u.getByte (Seen.flag i) = (Batch.tipState w a.t lo).getByte (Seen.flag i) from by
      simp only [MachineState.getByte,MachineState.getMem,hm],
    Insert.byte_unchanged hi (fun q hl hu => hband q (by omega) (by omega)),
    show w.getByte (Seen.flag i) = before.getByte (Seen.flag i) from by
      simp only [MachineState.getByte,MachineState.getMem,hmem]]
  exact installs_flags ⟨h.insertRoom,h.batchRoom,h.lower,h.upper⟩ ht hlim
    (by have := h.count;omega) loop.trace hi hne

private theorem item_previous_array {s : MachineState} {t m k i b j : ℕ} (ht : t < 1024)
    (hb : b = Batch.firstBase ∨ b = Batch.cleanBase) (hj : j < m) (hk : m+k < 86000)
    (hc : m+Batch.cleanCount s t < 86000) :
    (Batch.listItem s t m k i).getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
  let w := Batch.writeFirst s m k i
  have hw : w.getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
    rcases hb with rfl|rfl
    · exact Batch.word_away Batch.firstRoom hk (by omega) (by omega) _
    · exact (Batch.write32_range (s:=s) Batch.firstRoom hk (BitVec.ofNat 32 i)).read32
        Batch.cleanRoom (by omega) (by decide)
  unfold Batch.listItem
  split
  · let v := w.setMem (rowAddr t 11) (word (Batch.cleanCount s t+1))
    have hv : v.getWord32 (ptr32 b j) = w.getWord32 (ptr32 b j) := by
      have h := Batch.row_store (s:=w) ht (k:=11) (by decide) (word (Batch.cleanCount s t+1))
      rcases hb with rfl|rfl
      · exact h.read32 Batch.firstRoom (by omega) (by decide)
      · exact h.read32 Batch.cleanRoom (by omega) (by decide)
    have hu : (Batch.writeClean w t m (Batch.cleanCount s t) i).getWord32 (ptr32 b j) = v.getWord32 (ptr32 b j) := by
      rcases hb with rfl|rfl
      · exact (Batch.write32_range (s:=v) Batch.cleanRoom hc (BitVec.ofNat 32 i)).read32
          Batch.firstRoom (by omega) (by decide)
      · exact Batch.word_away Batch.cleanRoom hc (by omega) (by omega) _
    exact hu.trans (hv.trans hw)
  · exact hw

private theorem items_previous_array {s : MachineState} {t m i n b j : ℕ} {xs ys : List ℕ}
    (h : Batch.Arrays s t m xs ys) (ht : t < 1024)
    (hb : b = Batch.firstBase ∨ b = Batch.cleanBase) (hj : j < m)
    (hx : m+xs.length+n ≤ 86000) (hy : m+ys.length+n ≤ 86000) :
    (Batch.listItems t m n xs.length i s).getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
  induction n generalizing s i xs ys with
  | zero => rfl
  | succ n ih =>
    let w := Batch.listItem s t m xs.length i
    let zs := ys++(if Batch.usable s i then [i] else [])
    have he : Batch.cleanCount s t = ys.length := by
      rw [Batch.cleanCount,h.count,word,BitVec.toNat_ofNat]
      omega
    have hw : w.getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) :=
      item_previous_array ht hb hj (by omega) (by rw [he];omega)
    have hz : zs.length ≤ ys.length+1 := by
      unfold zs
      split <;> simp
    have ha : Batch.Arrays w t m (xs++[i]) zs := h.item ht (by omega) (by omega)
    simpa only [Batch.listItems,List.length_append,List.length_singleton] using
      (ih (i:=i+1) ha (by simp;omega) (by omega)).trans hw

theorem tipState_previous_array {s : MachineState} {t lo b j : ℕ} (ht : t < 1024) (hlim : lo+12 ≤ 160000)
    (hclean : s.getMem (rowAddr t 11) = 0) (hb : b = Batch.firstBase ∨ b = Batch.cleanBase)
    (hj : j < lo/2) : (Batch.tipState s t lo).getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
  have ha : Batch.Arrays s t (lo/2) [] [] := ⟨hclean,by simp [Batch.Segment],by simp [Batch.Segment]⟩
  have hmem := items_previous_array (i:=lo) (n:=12) ha ht hb hj (by simp;omega) (by simp;omega)
  have hrow := Batch.row_store (s:=Batch.listItems t (lo/2) 12 0 lo s) ht (k:=10) (by decide) (word 12)
  have hkeep : (Batch.tipState s t lo).getWord32 (ptr32 b j) =
      (Batch.listItems t (lo/2) 12 0 lo s).getWord32 (ptr32 b j) := by
    rcases hb with rfl|rfl
    · exact hrow.read32 Batch.firstRoom (by omega) (by decide)
    · exact hrow.read32 Batch.cleanRoom (by omega) (by decide)
  exact hkeep.trans hmem

/-- The write loop leaves all entries before this row's midpoint intact,
including an adjacent entry in the same 64-bit word. -/
theorem done_previous_array {s u : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {ys : List Node}
    {lo n f b j : ℕ} (h : Batch.TipInput s p a xs lo n f) (hl : lo+12 < 160000)
    (hdone : Batch.TipDone s p a lo n f u ys) (hb : b = Batch.firstBase ∨ b = Batch.cleanBase)
    (hj : j < lo/2) : u.getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
  obtain ⟨_,_,w,filled,hm⟩ := hdone
  obtain ⟨before,_,loop,_,hmem⟩ := filled.ready
  have ht := Init.Args.tree h.ok
  have hc : w.getMem (rowAddr a.t 11) = 0 :=
    (congrFun hmem _).trans ((loop.rows _ (by decide) (by decide)).trans h.clean)
  have h1 : u.getWord32 (ptr32 b j) = (Batch.tipState w a.t lo).getWord32 (ptr32 b j) := by
    simp only [MachineState.getWord32,MachineState.getMem,hm]
  have h2 : w.getWord32 (ptr32 b j) = before.getWord32 (ptr32 b j) := by
    simp only [MachineState.getWord32,MachineState.getMem,hmem]
  have hcap : n+(12-n) ≤ 12 := by have := h.count;omega
  have hm' : before.getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
    rcases hb with rfl|rfl
    · exact installs_read32 ⟨h.insertRoom,h.batchRoom,h.lower,h.upper⟩ ht hl hcap loop.trace
        Batch.firstRoom (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact installs_read32 ⟨h.insertRoom,h.batchRoom,h.lower,h.upper⟩ ht hl hcap loop.trace
        Batch.cleanRoom (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h1.trans ((tipState_previous_array ht h.limit hc hb hj).trans (h2.trans hm'))

/-- The finished native tip represents both ideal output lists in the
batch row arrays. The budget couples to any reserved continuation. -/
theorem reserves {s : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf} {vs : List Node}
    {lo f d keep : ℕ} (h : Batch.TipInput s p a xs lo vs.length f) (hlim : lo+12 < 160000)
    (hledger : Batch.Ledger s a.t lo vs) (hcost : (12-vs.length)*(f+294)+290+keep ≤ d) :
    Reserves keygenImage s (S2769.batchM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
    (fun u z r => r = keep ∧ Batch.Returned s u ∧ u.getReg .x10 = 0 ∧
      BatchJoin.Rows u a.t (lo/2) z) := by
  have hwithin := Batch.batch_tip h
  exact (Reserves.of_within (e:=keep) hwithin (P:=fun u z r => r = keep ∧ Batch.Returned s u ∧
    u.getReg .x10 = 0 ∧ BatchJoin.Rows u a.t (lo/2) z) (by
      rintro u z ⟨ys,hdone,heq⟩
      have hm := (done_row h hlim hdone (Init.Args.tree h.ok) (by decide : 5 < 14)
        (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))).trans h.base
      have hmid : u.getMem (rowAddr a.t 5) >>> 1 = word (lo/2) := by rw [hm,word_half (by omega)]
      have hex := Batch.tip_exact h hlim hledger hdone
      rw [heq]
      exact ⟨rfl,hdone.1,hdone.2.1,BatchJoin.tip_rows (tipList_size _) hex h.nonzero h.limit hmid⟩)).spend
    hcost (fun _ _ r hr => ⟨r,hr,by omega⟩)

/-- The same record allocation used by lazy search moves forward exactly
one contiguous span when a tip finishes in batch. -/
theorem root_used_span {a : Init.Args} {counts : ℕ → ℕ} {j : ℕ}
    (ha : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hj : counts a.t+j ≤ 12) :
    RootUsed (fun t => if t = a.t then counts t+j else counts t) =
      Extended (RootUsed counts) (Init.base (.tip 12) a) (counts a.t) j := by
  have hne := (Init.layout_tip.mp (layout_of_subtree ha Init.top_layout)).2.2.2
  let r := ownRange (.tip 12) a
  have hr := ha.ranges (own_range_mem (tr:=.tip 12) hne)
  have hbase : Init.base (.tip 12) a = r.first := if_neg hne
  induction j with
  | zero =>
    have he : (fun t => if t = a.t then counts t+0 else counts t) = counts := by
      funext t
      simp
    rw [he]
    funext i
    apply propext
    unfold Extended
    rw [Nat.add_zero]
    exact ⟨Or.inl,fun h => h.elim id (fun h => (Nat.not_lt_of_ge h.1 h.2).elim)⟩
  | succ j ih =>
    let count' : ℕ → ℕ := fun t => if t = a.t then counts t+j else counts t
    have hcount : count' r.tree = counts a.t+j := by
      change (if a.t = a.t then counts a.t+j else counts a.t) = counts a.t+j
      exact if_pos rfl
    have hh : count' r.tree < r.size := by rw [hcount];change counts a.t+j < 24;omega
    have he (t : ℕ) : (if t = r.tree then count' t+1 else count' t) =
        if t = a.t then counts t+(j+1) else counts t := by
      change (if t = a.t then count' t+1 else count' t) = _
      by_cases ht : t = a.t <;> simp [count',ht,Nat.add_assoc]
    have hp : RootUsed (fun t => if t = r.tree then count' t+1 else count' t) =
        RootUsed (fun t => if t = a.t then counts t+(j+1) else counts t) := congrArg RootUsed (funext he)
    rw [← hp]
    funext i
    apply propext
    have hs := records_advance_count (count:=count') (show 0 < Init.root.t by decide) hr hh i
    change RootUsed (fun t => if t = r.tree then count' t+1 else count' t) i ↔
      RootUsed count' i ∨ i = r.first+count' r.tree at hs
    rw [hs,hcount,← hbase,show RootUsed count' = _ from ih (by omega)]
    unfold Extended
    constructor
    · rintro ((h | ⟨hl,hh⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨hl,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
    · rintro (h | ⟨hl,hh⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hi : i < Init.base (.tip 12) a+counts a.t+j
        · exact Or.inl (Or.inr ⟨hl,hi⟩)
        · exact Or.inr (by omega)

def finishedCounts (counts : ℕ → ℕ) (t : ℕ) := fun i => if i = t then 12 else counts i

theorem root_used_finished {a : Init.Args} {counts : ℕ → ℕ} {n : ℕ}
    (ha : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hc : counts a.t = n) (hn : n ≤ 12) :
    RootUsed (finishedCounts counts a.t) =
      Extended (RootUsed counts) (Init.base (.tip 12) a) n (12-n) := by
  have he : (fun t => if t = a.t then counts t+(12-n) else counts t) = finishedCounts counts a.t := by
    funext t
    unfold finishedCounts
    by_cases ht : t = a.t <;> simp [ht,hc,Nat.add_sub_of_le hn]
  have hs := root_used_span (counts:=counts) (j:=12-n) ha (by omega)
  rwa [he,hc] at hs

structure Ready (s : MachineState) (a : Init.Args) (xs : List Leaf) (vs : List Node)
    (counts : ℕ → ℕ) (paired : ℕ → Prop) : Prop where
  site : SubtreeAt (treeShape 3) Init.root (.tip 12) a
  pc : s.pc = 0x2308
  arg : s.getReg .x10 = word a.t
  link : Batch.Link (s.getReg .x1)
  stack_low : 8609352 ≤ (s.getReg .x2).toNat
  stack_high : (s.getReg .x2).toNat ≤ 16776888
  align : (s.getReg .x2).toNat % 8 = 0
  forest : RuntimeForest s counts (treeShape 3) Init.root
  localCount : counts a.t = vs.length
  capacity : vs.length ≤ 12
  environment : KeyEnvironment s xs
  tables : Tables s RootOwner ⟨RootUsed counts,paired⟩
  paired_used : ∀ i, paired i → RootUsed counts i
  values : RecordPrefix s (Init.base (.tip 12) a) vs
  flags : ∀ j (hj : j < vs.length), Batch.keepId s (Init.base (.tip 12) a+j) ↔ vs.count vs[j] = 1
  first : s.getMem (rowAddr a.t 10) = 0
  clean : s.getMem (rowAddr a.t 11) = 0

structure Result (s u : MachineState) (a : Init.Args) (out : Batch.Cache.Output)
    (counts : ℕ → ℕ) (paired : ℕ → Prop) : Prop where
  returned : Batch.Returned s u
  status : u.getReg .x10 = 0
  rows : BatchJoin.Rows u a.t (Init.base (.tip 12) a/2) out
  ledger : Batch.Ledger u a.t (Init.base (.tip 12) a) out.1
  length : out.1.length = 12
  forest : RuntimeForest u (finishedCounts counts a.t) (treeShape 3) Init.root
  tables : Tables u RootOwner ⟨RootUsed (finishedCounts counts a.t),paired⟩
  otherRows : ∀ v k, v < 1024 → k < 14 → v ≠ a.t → u.getMem (rowAddr v k) = s.getMem (rowAddr v k)
  stack : Queue.KeepsAbove (s.getReg .x2).toNat s u
  tipLists : Batch.TipLists s u a.t (Init.base (.tip 12) a) out
  priorArray : ∀ b j, (b = Batch.firstBase ∨ b = Batch.cleanBase) → j < Init.base (.tip 12) a/2 →
    u.getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j)
  lowerMemory : ∀ q : Word, q.toNat < 722072 → u.getMem q = s.getMem q
  pairReads : PairReads s u
  oldRecord : ∀ i < 160000,
    (i < Init.base (.tip 12) a+counts a.t ∨ Init.base (.tip 12) a+12 ≤ i) →
    KeyRoot.stored u i = KeyRoot.stored s i ∧ ∀ side, Pairs.child u i side = Pairs.child s i side
  otherFlags : ∀ i < 160000, (i < Init.base (.tip 12) a ∨ Init.base (.tip 12) a+12 ≤ i) →
    u.getByte (Seen.flag i) = s.getByte (Seen.flag i)

/-- A concrete tip from the lazy forest, record prefix and table world.
The shared allocator owns the new records, and the exact batch rows are
available at return with the caller's reserve intact. -/
theorem from_lazy {s : MachineState} {a : Init.Args} {xs : List Leaf} {vs : List Node}
    {counts : ℕ → ℕ} {paired : ℕ → Prop} {total later d keep : ℕ}
    (h : Ready s a xs vs counts paired)
    (hsize : (recordPool (treeShape 3) Init.root (fun r => counts r.tree)).length ≤ total)
    (hlater : ((recordPool (treeShape 3) Init.root (fun r => counts r.tree)).filter
      (fun i => decide (Init.base (.tip 12) a+12 ≤ i))).length ≤ later)
    (hcost : charge vs.length total later+keep ≤ d) :
    Reserves keygenImage s (S2769.batchM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (fun u z r => r = keep ∧ Result s u a z counts paired) := by
  have ⟨hframe,hsp⟩ := stack_of_sp h.stack_low h.stack_high h.align
  have hal := layout_of_subtree h.site Init.top_layout
  have hh := horizontal_of_subtree h.site Init.top_layout Insert.horizontal_root
  have ⟨hpos,hlim⟩ := tip_range h.site
  have hrows := rows_of_subtree h.site h.forest
  rw [h.localCount] at hrows
  have halloc := root_allocation h.site h.localCount h.paired_used
  have hspare := spare_of_pool h.capacity h.tables.seen (fun i hi => mem_record_pool.mpr hi)
    hsize hlater halloc.free
  have hin := input_of_rows hal hh hframe h.pc h.arg hsp.symm h.link hrows h.environment h.capacity
    hpos hlim.le h.first h.clean hspare
  have hl := ledger_of_prefix h.tables.seen h.values (root_local_prefix h.site h.localCount h.capacity) h.flags
  have hwithin := Batch.batch_tip hin
  have hres := Reserves.of_within (e:=keep) hwithin (P:=fun u z r => r = keep ∧ Result s u a z counts paired) (by
    rintro u z ⟨ys,hdone,rfl⟩
    have hex := Batch.tip_exact hin hlim hl hdone
    have ht := Init.Args.tree hin.ok
    have hrow := done_row hin hlim hdone ht (by decide : 5 < 14)
      (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))
    have hmid : u.getMem (rowAddr a.t 5) >>> 1 = word (Init.base (.tip 12) a/2) := by
      rw [hrow,hin.base,word_half (by omega)]
    have hr := BatchJoin.tip_rows (tipList_size _) hex hpos hlim.le hmid
    have hL := done_ledger hin hlim hl hdone
    have hF := done_forest hin hlim hdone Init.top_layout h.forest
    have hT := done_tables hin hlim h.tables halloc hdone
    rw [← root_used_finished h.site h.localCount h.capacity] at hT
    have hlen : (vs++ys).length = 12 := by
      obtain ⟨_,_,_,hfill,_⟩ := hdone
      rw [List.length_append,hfill.length]
      have := h.capacity
      omega
    have hsa := congrArg BitVec.toNat hsp
    rw [cell_nat hframe.batch le_rfl,cell_nat hframe.insert le_rfl] at hsa
    refine ⟨rfl,hdone.1,hdone.2.1,hr,hL,hlen,hF,hT,?_,?_,hex,?_,?_,done_pair_reads hin hlim hdone,?_,?_⟩
    · intro v k hv hk hn
      exact done_row hin hlim hdone hv hk (Or.inl hn) (Or.inl hn) (Or.inl hn)
    · intro q hq
      exact done_static hin hdone q (Or.inr (by omega))
    · intro b j hb hj
      exact done_previous_array hin hlim hdone hb hj
    · intro q hq
      exact done_static hin hdone q (Or.inl hq)
    · intro i hi hne
      rw [h.localCount] at hne
      exact done_old_record hin hlim hdone hi hne
    · intro i hi hne
      exact done_flags hin hlim hdone hi hne)
  exact hres.spend hcost (fun _ _ r hr => ⟨r,hr,by unfold charge at hcost;omega⟩)

/-- Every record present in the incoming allocation retains its node and
both child pointers. -/
theorem Result.original_record {s u : MachineState} {a : Init.Args} {out : Batch.Cache.Output}
    {counts : ℕ → ℕ} {paired : ℕ → Prop} {xs : List Leaf} {vs : List Node} {i : ℕ}
    (h : Result s u a out counts paired) (before : Ready s a xs vs counts paired)
    (hi : RootUsed counts i) : KeyRoot.stored u i = KeyRoot.stored s i ∧
      ∀ side, Pairs.child u i side = Pairs.child s i side := by
  have ha := root_allocation before.site (n:=counts a.t) rfl before.paired_used
  apply h.oldRecord i (before.tables.seen.bounded i hi).2
  by_cases hb : i < Init.base (.tip 12) a+counts a.t
  · exact Or.inl hb
  · exact Or.inr (Nat.le_of_not_gt (fun hc => ha.free i (Nat.le_of_not_gt hb) hc hi))

end BatchTip
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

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
open Queue.World (SeenPartition)
open BatchJoin

/-- Every ID actually returned in either array belongs to the advertised row. -/
def LocalArray (s : MachineState) (t m b k lo hi : ℕ) :=
  ∃ ids, s.getMem (rowAddr t k) = word ids.length ∧ ids.length ≤ 86000 ∧
    Batch.Segment s b m ids ∧ ∀ i ∈ ids, lo ≤ i ∧ i < hi

structure WithinRow (s : MachineState) (t m lo hi : ℕ) : Prop where
  first : LocalArray s t m firstBase 10 lo hi
  clean : LocalArray s t m cleanBase 11 lo hi

theorem LocalArray.all {s : MachineState} {t m b k lo hi : ℕ} {ids : List ℕ}
    (h : LocalArray s t m b k lo hi) (lim : hi ≤ 160000)
    (cnt : s.getMem (rowAddr t k) = word ids.length) (size : m+ids.length ≤ 86000)
    (seg : Batch.Segment s b m ids) (ok : ∀ i ∈ ids, i < 160000) :
    ∀ i ∈ ids, lo ≤ i ∧ i < hi := by
  obtain ⟨js,eq,sz,data,span⟩ := h
  have len := cnt.symm.trans eq
  rw [word,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at len
  intro i hi'
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi'
  have hj' : j < js.length := by omega
  have e := (seg j hj).symm.trans (data j hj')
  rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at e
  have h1 := ok _ (List.getElem_mem hj)
  have h2 := span _ (List.getElem_mem hj')
  omega

theorem tip_local {s u : MachineState} {t lo : ℕ} {out : Batch.Cache.Output}
    (size : out.2.length ≤ 12) (h : TipLists s u t lo out) :
    WithinRow u t (lo/2) lo (lo+12) := by
  obtain ⟨_,_,cnt,live,a,incl,rfl⟩ := h
  have len : (Ids lo).length = 12 := by simp [Ids]
  have span (i : ℕ) (h : i ∈ Ids lo) : lo ≤ i ∧ i < lo+12 := by
    have := List.mem_range'.mp h
    omega
  have hl : live.length ≤ 12 := by simpa using size
  exact ⟨⟨Ids lo,by rw [len];exact cnt,by omega,a.first,span⟩,
    ⟨live,a.count,by omega,a.clean,fun i hi => span i (incl _ hi)⟩⟩


theorem WithinRow.child {s : MachineState} {t m lo hi : ℕ} {c : Shape}
    {xs : List Node} {ys : List VT}
    (h : WithinRow s t m lo hi) (rows : BatchJoin.Rows s t m (xs,ys))
    (bound : hi ≤ 160000) (before : hi ≤ c.lo)
    (first : m+xs.length ≤ c.mid) (clean : m+ys.length ≤ c.mid) :
    ∃ fs is, Child c s t m fs is xs ys := by
  obtain ⟨fs,cnt,fit,seg,ok,vals⟩ := rows.first
  obtain ⟨is,view⟩ := rows.clean
  have l : fs.length = xs.length := by rw [← List.length_map (f:=value s),vals]
  have li : is.length = ys.length := view.len
  have all := h.first.all bound cnt fit seg (fun i hi => (ok i hi).2)
  have valid (i : ℕ) (hi : i ∈ is) : i < 160000 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    exact (view.nodes j hj _ (List.getElem?_eq_getElem (by rw [← view.len];exact hj))).2.1
  have allClean := h.clean.all bound view.count view.bound view.segment valid
  exact ⟨fs,is,cnt,seg,vals,fun i hi => ⟨(ok i hi).1,(ok i hi).2,
    (all _ hi).2.trans_le before⟩,by omega,view,
    fun _ hi => (allClean _ hi).2.trans_le before,by omega⟩


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin

/-- Footprint of a traversal. Rows not in the subtree, prior array
entries and untouched record intervals are usable by its caller. -/
structure Frame (s u : MachineState) (changed : ℕ → Prop) (lo hi mid sp : ℕ) : Prop where
  lower : ∀ q : Word, q.toNat < 722072 → u.getMem q = s.getMem q
  stack : Queue.KeepsAbove sp s u
  rows : ∀ t k, t < 1024 → k < 14 → ¬ changed t →
    u.getMem (rowAddr t k) = s.getMem (rowAddr t k)
  arrays : ∀ b j, (b = firstBase ∨ b = cleanBase) → j < mid →
    u.getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j)
  values : ∀ i < 160000, i < lo ∨ hi ≤ i → value u i = value s i
  children : ∀ i < 160000, i < lo ∨ hi ≤ i → ∀ side, Pairs.child u i side = Pairs.child s i side
  flags : ∀ i < 160000, i < lo ∨ hi ≤ i → u.getByte (Seen.flag i) = s.getByte (Seen.flag i)

section
variable {s v u : MachineState} {lo hi mid sp : ℕ} {changed : ℕ → Prop}

theorem Frame.ident (mem : u.mem = s.mem) : Frame s u changed lo hi mid sp := by
  refine ⟨fun q _ => congrFun mem q,fun q _ => congrFun mem q,
    fun _ _ _ _ _ => congrFun mem _,?_,?_,?_,?_⟩
  all_goals intros; simp only [MachineState.getWord32,MachineState.getByte,Pairs.child,value,
    MachineState.getMem,mem]

theorem Frame.trans (a : Frame s v changed lo hi mid sp) (b : Frame v u changed lo hi mid sp) :
    Frame s u changed lo hi mid sp :=
  ⟨fun q h => (b.lower q h).trans (a.lower q h),a.stack.trans b.stack,
    fun i j l r ne => (b.rows i j l r ne).trans (a.rows i j l r ne),
    fun i j l r => (b.arrays i j l r).trans (a.arrays i j l r),
    fun i l r => (b.values i l r).trans (a.values i l r),
    fun i l r k => (b.children i l r k).trans (a.children i l r k),
    fun i l r => (b.flags i l r).trans (a.flags i l r)⟩

theorem Frame.expand {lo' hi' mid' sp' : ℕ} {touched : ℕ → Prop}
    (a : Frame s u changed lo hi mid sp)
    (rows : ∀ t, changed t → touched t)
    (l : lo' ≤ lo) (r : hi ≤ hi') (arr : mid' ≤ mid) (stack : sp ≤ sp') :
    Frame s u touched lo' hi' mid' sp' :=
  ⟨a.lower,fun q h => a.stack q (stack.trans h),
    fun i j v w ne => a.rows i j v w (fun c => ne (rows i c)),
    fun i j v w => a.arrays i j v (w.trans_le arr),
    fun i v w => a.values i v (by omega),
    fun i v w => a.children i v (by omega),
    fun i v w => a.flags i v (by omega)⟩

theorem Frame.above (a : Frame s u changed lo hi mid sp) {b j : ℕ} {ids : List ℕ}
    (base : b = firstBase ∨ b = cleanBase) (endPos : j+ids.length ≤ mid)
    (h : Batch.Segment s b j ids) : Batch.Segment u b j ids :=
  fun i hi => (a.arrays _ _ base (by omega)).trans (h i hi)
end

def Fixed (c : Shape) (s u : MachineState) :=
  Frame s u (fun i => i = c.t) c.lo (c.lo+2*c.cap) c.mid c.p.toNat

theorem Shield.byte {s u : MachineState} (h : Shield s u) {i : ℕ} (hi : i < 160000) :
    u.getByte (Seen.flag i) = s.getByte (Seen.flag i) :=
  byte_unchanged hi h.flags

theorem write_prior {s u : MachineState} {t k n i m d : ℕ}
    (ht : t < 1024) (hk : k < 14) (fit : m+n < 86000)
    (hd : d = firstBase ∨ d = cleanBase)
    (hu : u.mem = ((s.setMem (rowAddr t k) (word (n+1))).setWord32 (ptr32 d (m+n))
      (BitVec.ofNat 32 i)).mem)
    (b j : ℕ) (hb : b = firstBase ∨ b = cleanBase) (hj : j < m) :
    u.getWord32 (ptr32 b j) = s.getWord32 (ptr32 b j) := by
  have rb : room32 b 86000 := hb.elim (fun e => e.symm ▸ firstRoom) (fun e => e.symm ▸ cleanRoom)
  have rd : room32 d 86000 := hd.elim (fun e => e.symm ▸ firstRoom) (fun e => e.symm ▸ cleanRoom)
  have row : Stable s (s.setMem (rowAddr t k) (word (n+1))) 1246360 1361064 := by
    intro q hq
    have := row_nat ht hk
    exact MachineState.getMem_setMem_ne (by rw [ne_eq,BitVec.toNat_eq];omega)
  change (u.getWord32 _) = _
  have replace : u.getWord32 (ptr32 b j) =
      ((s.setMem (rowAddr t k) (word (n+1))).setWord32 (ptr32 d (m+n))
        (BitVec.ofNat 32 i)).getWord32 (ptr32 b j) := by
    simp only [MachineState.getWord32,MachineState.getMem,hu]
  rw [replace]
  have lower : 1361064 ≤ b := by unfold firstBase cleanBase at hb;omega
  refine Eq.trans ?_ (row.read32 rb (show j < 86000 by omega) (.inr lower))
  by_cases e : b = d
  · subst d;exact Batch.word_away rb fit (by omega) (by omega) _
  have keep := Batch.write32_range (s:=s.setMem (rowAddr t k) (word (n+1))) rd fit (BitVec.ofNat 32 i)
  apply Stable.read32 keep rb (by omega)
  unfold firstBase cleanBase at hb hd
  omega

theorem fixed_post {s u : MachineState} {c : Shape} (pub : Posted c s u)
    (hp : 8609064 ≤ c.p.toNat) : Fixed c s u := by
  obtain ⟨j,b,hj,_,hb,high,wr⟩ := pub.frame
  have ht := c.toConfig.range
  refine ⟨fun q h => wr q (by rw [ne_eq,BitVec.toNat_eq,row_nat ht hj];omega) (.inl (by omega)),
    wr.stack hj high hp,fun t k l r ne => wr.row hj hb l r (.inl ne),?_,
    fun i hi _ => pub.shield.value_eq i hi,fun i hi _ => pub.maps.2 i hi,
    fun i hi _ => pub.shield.byte hi⟩
  have fit := c.fits
  cases pub with
  | @first k i hk hm =>
    exact write_prior (k:=10) (i:=i) (n:=k) ht (by decide) (by omega) (Or.inl rfl) hm
  | @clean k i hk hm =>
    exact write_prior (k:=11) (i:=i) (n:=k) ht (by decide) (by omega) (Or.inr rfl) hm


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin

theorem fixed_result {s u : MachineState} {c : Shape} {n : ℕ} {ys : List ℕ}
    (h : ResultAt s u c.t c.mid n ys) (hp : 8609064 ≤ c.p.toNat) : Fixed c s u := by
  have ht := c.toConfig.range
  have wr : Write c s u 11 cleanBase := h.frame
  have shield := (untouched_result h ht).shield
  have fit := c.fits
  refine ⟨fun q hh => untouched_result h ht q (by omega) (by omega),
    wr.stack (by decide) (by decide) hp,fun t k ht hk ne => wr.row (by decide) (by decide) ht hk (.inl ne),
    ?_,fun i hi _ => shield.value_eq i hi,?_,fun _ hi _ => shield.byte hi⟩
  · rintro b j (rfl|rfl) hj
    · rw [MachineState.getWord32,h.records ht]
      · rfl
      all_goals rw [alignToDword_toNat,ptr32_nat firstRoom (by omega)]
      all_goals unfold firstBase;try unfold cleanBase
      all_goals omega
    exact h.other _ (by omega) (.inl hj)
  · intro i hi _ side
    rw [Pairs.child,MachineState.getWord32,h.records ht]
    · rfl
    all_goals rw [child_align hi side];try unfold cleanBase
    all_goals omega

theorem fixed_effect {s w : MachineState} {c : Shape} {a : Init.Args}
    {id i : ℕ} (ct : Context c a c.lo) (f : Preserved s w (slot c) c.t id)
    (lo : c.lo ≤ i) (hi : i < c.lo+2*c.cap) (red : Redirect s w i)
    (valueEq : ∀ j, j < 160000 → j ≠ i → value w j = value s j)
    (flagEq : ∀ j, j < 160000 → j < c.lo ∨ i < j →
      w.getByte (Seen.flag j) = s.getByte (Seen.flag j)) : Fixed c s w := by
  have top := ct.floor
  have ht := c.toConfig.range
  refine ⟨fun q l => f.common q (.inl l) (by omega),f.stack ct.above,?_,?_,
    fun j hj span => valueEq j hj (by omega),fun j hj span => red.old j hj (by omega),
    fun j hj span => flagEq j hj (by omega)⟩
  · intro t k lt lk ne
    have := row_nat lt lk
    exact f.rows _ (by omega) (by omega) (Init.row_distinct lt ht lk (by decide) (.inl ne))
  · intro b j hb hj
    have fit := c.fits
    have rm : room32 b 86000 :=
      hb.elim (fun e => e.symm ▸ firstRoom) (fun e => e.symm ▸ cleanRoom)
    rw [MachineState.getWord32,f.common]
    · rfl
    all_goals rw [alignToDword_toNat,ptr32_nat rm (by omega)]
    all_goals unfold firstBase cleanBase at hb;omega

theorem fixed_hit {s w : MachineState} {c : Shape} {a : Init.Args} {i id : ℕ}
    (ct : Context c a c.lo) (f : Preserved s w (slot c) c.t id)
    (lo : c.lo ≤ i) (hi : i < c.lo+2*c.cap) (lim : i < 160000)
    (hit : HitResult s w (slot c) i) : Fixed c s w := by
  have hp := (slot_eq ct.above).2.2
  have shield := hit_shield hit hp lim
  exact fixed_effect ct f lo hi (redirect_hit hit hp lim).1
    (fun j hj _ => shield.value_eq j hj) (fun _ hj _ => shield.byte hj)


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin
theorem fixed_probe {s w u : MachineState} {c : Shape} {a : Init.Args}
    {i d fee r : ℕ} {key : Node × Node} {is : List ℕ} {m z : List Entry}
    (ct : Context c a c.lo) (add : Added c s w c.lo m z i key)
    (effect : Effect s (slot c) a (input s c.lo m.length) is m fee d w z r)
    (pub : Posted c w u) (size : z.length ≤ 2*c.cap) : Fixed c s u := by
  refine Frame.trans ?_ (fixed_post pub ct.above)
  obtain ⟨j,_,hj,hit|miss⟩ := effect
  · obtain ⟨_,_,_,⟨hw,look⟩,eq,_⟩ := hit
    subst z
    have ⟨l,u,_⟩ := hit_local look
    change j < c.lo + m.length at u
    exact fixed_hit ct add.saved l (by omega) hj hw
  · obtain ⟨x,_,rfl,hw,rfl,_⟩ := miss
    have hp := (slot_eq ct.above).2.2
    have ht : a.t < 1024 := by rw [ct.tree];exact c.toConfig.range
    obtain ⟨red,_⟩ := redirect_miss hw ht hp hj
    rw [List.length_append,List.length_singleton] at size
    refine fixed_effect (i:=c.lo+m.length) ct add.saved (Nat.le_add_right _ _)
      (by omega) red add.saved.values ?_
    intro j hj' span
    obtain ⟨v,pre,create⟩ := miss_before hw hj
    exact (BatchTip.created_flag_outside ht hj' hj (Nat.le_add_right _ _) span create).trans
      ((pre.shield hp).byte hj')

theorem fixed_extra {c : Shape} {a : Init.Args} {x : Cut}
    (ct : Context c a c.lo) (start : MachineState) :
    Extra c a x (fun s _ => Fixed c start s) := by
  intro s w u m z key ps fee d r is i h ev src add effect pub size
  exact Frame.trans h (fixed_probe ct add effect pub size)

theorem Closed.local_rows {c : Shape} {e u : MachineState} {keep r : ℕ}
    {m : List Entry} {b : Schedule} {W : World}
    (h : Closed c e b W keep u m r) :
    WithinRow u c.t c.mid c.lo (c.lo+m.length) := by
  obtain ⟨s,v,is,_,mem,res,fs,done⟩ := h.endState
  have ht := c.toConfig.range
  have sz := done.fit
  refine ⟨⟨fs,?_,by omega,res.first ht (BatchJoin.seg_mem done.first mem) done.fit,done.localIds⟩,
    ⟨_,res.count,?_,res.entries,?_⟩⟩
  · rw [res.frame _ (Init.row_distinct ht ht (by decide) (by decide)
      (Or.inr (by decide))) (Or.inl (by rw [row_nat ht (show 10 < 14 by decide)]
                                        unfold cleanBase;omega))]
    exact (congrFun mem _).trans done.count
  · have size : is.length ≤ c.cap := by
      rw [done.clean.length_eq,lifted,List.length_map,List.length_take]
      exact Nat.min_le_left _ _
    have := c.fits
    have := List.length_filter_le (usable v) is
    omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hi).1
    have len := done.clean.length_eq
    have he := matched_at done.clean j hj _ (List.getElem?_eq_getElem (by omega))
    exact ⟨he.1,he.2.1⟩

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin
open Queue.World (NodeRows RuntimeForest)
open S2769 (Tr)

def replaceCount (counts : ℕ → ℕ) (t n : ℕ) := fun j => if j = t then n else counts j

def Fields (s u : MachineState) (t n : ℕ) :=
  (∀ j, j < 14 → j ≤ 5 ∨ 12 ≤ j → u.getMem (rowAddr t j) = s.getMem (rowAddr t j)) ∧
    u.getMem (rowAddr t 7) = word n

theorem next_forest {s u : MachineState} {t n : ℕ} {counts : ℕ → ℕ} {tr : Tr} {a : Init.Args}
    (layout : Init.layout tr a = true) (h : RuntimeForest s counts tr a)
    (other : ∀ v k, v < 1024 → k < 14 → v ≠ t → u.getMem (rowAddr v k) = s.getMem (rowAddr v k))
    (fields : Fields s u t n) :
    RuntimeForest u (replaceCount counts t n) tr a := by
  have row (r : Tr) (b : Init.Args) (hb : b.t < 1024)
      (hs : NodeRows s r b (counts b.t)) :
      NodeRows u r b (replaceCount counts t n b.t) := by
    by_cases e : b.t = t
    · subst t
      exact ⟨fun j hj span => (fields.1 _ hj span).trans (hs.header j hj span),
        by rw [replaceCount,if_pos rfl];exact fields.2⟩
    · exact ⟨fun j hj span => (other _ _ hb hj e).trans (hs.header j hj span),
        by rw [replaceCount,if_neg e];exact (other _ _ hb (by decide) e).trans hs.countWord⟩
  induction tr generalizing a with
  | tip n => exact row _ _ (Init.Args.tree (Init.layout_tip.mp layout).1) h
  | join b n l r ihl ihr =>
    obtain ⟨ha,_,_,_,hl,hr⟩ := Init.layout_join.mp layout
    exact ⟨row _ _ (Init.Args.tree ha) h.1,ihl hl h.2.1,ihr hr h.2.2⟩

structure Trace (c : Shape) (start : MachineState) (old : ℕ) (s : MachineState) (m : List Entry) : Prop where
  frame : Fixed c start s
  header : Fields start s c.t m.length
  grows : old ≤ m.length
  retained : ∀ i < 160000, i < c.lo+old → value s i = value start i

theorem Trace.begin {c : Shape} {s u : MachineState} {m : List Entry} (mem : u.mem = s.mem)
    (cnt : s.getMem (rowAddr c.t 7) = word m.length) :
    Trace c s m.length u m :=
  ⟨Frame.ident mem,⟨fun _ _ _ => congrFun mem _,(congrFun mem _).trans cnt⟩,le_rfl,
   fun i _ _ => by simp only [value,MachineState.getMem,mem]⟩

theorem trace_extra {c : Shape} {a : Init.Args} {x : Cut}
    (ct : Context c a c.lo) (start : MachineState) :
    ∀ old, Extra c a x (Trace c start old) := by
  intro old s w u m z key ps fee d r is i h ev src add effect pub size
  obtain ⟨j,b,hj,low,hb,_,wr⟩ := pub.frame
  have ht := c.toConfig.range
  refine ⟨Frame.trans h.frame (fixed_probe ct add effect pub size),⟨?_,
    (wr.row hj hb ht (by decide) (.inr (by omega))).trans add.count⟩,
    h.grows.trans add.old.length_le,?_⟩
  case refine_2 =>
    intro k hk low
    have := h.grows
    exact (pub.shield.value_eq k hk).trans
      ((add.saved.values k hk (by omega)).trans (h.retained k hk low))
  intro k hk span
  refine Eq.trans ?_ ((add.saved.row hk (by omega)).trans (h.header.1 k hk span))
  cases pub with
  | first hk' hm =>
    have w : Write c w u 10 firstBase := Discover.written_frame hm hk'
    exact w.row (by decide) (by decide) ht hk (.inr (by omega))
  | clean hk' hm =>
    have w : Write c w u 11 cleanBase := CleanScan.written_frame hm hk'
    exact w.row (by decide) (by decide) ht hk (.inr (by omega))


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin
open Queue.World (RuntimeForest)
open S2769 (Tr St)

theorem Trace.finish {c : Shape} {e s v u : MachineState} {m : List Entry} {n : ℕ}
    {ys : List ℕ} {old : ℕ} (h : Trace c e old s m) (hp : 8609064 ≤ c.p.toNat) (mem : v.mem = s.mem)
    (res : ResultAt v u c.t c.mid n ys) : Trace c e old u m := by
  have wr : Write c v u 11 cleanBase := res.frame
  have ht := c.toConfig.range
  have row (j : ℕ) (hj : j < 14) (ne : j ≠ 11) :=
    (wr.row (by decide) (by decide) ht hj (.inr ne)).trans (congrFun mem _)
  refine ⟨Frame.trans (Frame.trans h.frame (Frame.ident mem)) (fixed_result res hp),⟨
    fun j hj span => (row j hj (by omega)).trans (h.header.1 j hj span),
    (row 7 (by decide) (by decide)).trans h.header.2⟩,h.grows,?_⟩
  intro i hi low
  rw [res.value_eq ht hi,show value v i = value s i by simp only [value,MachineState.getMem,mem]]
  exact h.retained i hi low

structure Paid (x : Cut) (c : Shape) (owner : ℕ → ℕ) (e s u : MachineState)
    (out : Batch.Cache.Output) (keep r n : ℕ) : Prop where
  returned : Batch.Returned e u
  status : u.getReg .x10 = 0
  rows : Rows u c.t c.mid out
  ids : WithinRow u c.t c.mid c.lo (c.lo+n)
  frame : Fixed c (spillLeft s c) u
  header : Fields (spillLeft s c) u c.t n
  grows : x.count x.here ≤ n
  retained : ∀ i < 160000, i < c.lo+x.count x.here → value u i = value (spillLeft s c) i
  family : Family u x.rows (x.fill n) owner c.lo
  cap : n ≤ 2*c.cap
  residual : keep ≤ r
  credit : keep + 5*Budget.tri (x.schedule.other+2*c.cap) ≤ r + 5*Budget.tri (x.schedule.other+n)

theorem Shape.cost_tight (c : Shape) {l r : ℕ} (cl : c.l.length ≤ l) (cr : c.r.length ≤ r)
    (xl : c.xs.length ≤ l) (yr : c.ys.length ≤ r) (hl : 3 ≤ l) (hr : 3 ≤ r) :
    c.initialCost ≤ 95*(l*r) + 1692*(2*c.cap) := by
  have prod := Nat.mul_le_mul xl yr
  have prod' := Nat.mul_le_mul cl cr
  have le : 3*l ≤ l*r := by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ hr
  have re : 3*r ≤ l*r := Nat.mul_le_mul_right _ hl
  have positive := c.positive
  have a : c.first.length ≤ c.cap := by
    simp only [Shape.first,S2769.dl,List.length_take];exact Nat.min_le_left _ _
  have b : c.pairs.length ≤ c.cap := by
    simp only [Shape.pairs,CleanScan.candidates,List.length_take];exact Nat.min_le_left _ _
  rw [Shape.initialCost,Discover.fuel_start,Discover.Config.count,Shape.cleanCost,
    CleanScan.rectangle,Shape.exitCost]
  change 24 + (45*(c.xs.length+c.ys.length)+26*(c.xs.length*c.ys.length)) +
    21*c.first.length + (8+(18*c.r.length+26)*c.l.length+20*c.pairs.length+
    (30+13*c.cap)) ≤ _
  rw [Nat.add_mul, Nat.mul_assoc 18,Nat.mul_comm c.r.length]
  omega

theorem cost_tight {c : Shape} {a : Init.Args} {l r : Tr} {sched : Batch.Cache.Schedule}
    (hl : Init.layout (.join c.bits c.cap l r) a = true)
    (left : c.l.length ≤ l.cap) (right : c.r.length ≤ r.cap)
    (xl : c.xs.length ≤ l.cap) (yr : c.ys.length ≤ r.cap)
    (prior : sched.prior ≤ sched.limit) (lim : sched.limit = c.cap) :
    sched.full + c.initialCost ≤
      Budget.share sched.pre (Budget.record sched.side sched.bits sched.limit (l.cap*r.cap)) sched.post - 6000*(2*sched.limit) +
        5*Budget.tri (sched.other+2*sched.limit) := by
  obtain ⟨_,_,_,_,ll,rr⟩ := Init.layout_join.mp hl
  have low := min_cap ll (by simp [Init.left])
  have high := min_cap rr (by simp [Init.right])
  have bound := c.cost_tight left right xl yr low high
  have fit := sched.fits (l.cap*r.cap) prior
  omega

theorem Position.discounted {x : Cut} {c : Shape} {owner : ℕ → ℕ} {e s : MachineState}
    {a : Init.Args} {d keep : ℕ} {m : List Entry} {l r : Tr} {u v : St} {live : Bool}
    {X Y : List VT} {q : List (VT × VT)}
    (atRow : Position x c owner) (site : Site c e a c.lo) (xs : List Leaf)
    (layout : Init.layout (.join c.bits c.cap l r) a = true)
    (well : Replay.Well (.join c.bits c.cap l r) live (.join m u v X Y q))
    (left : Replay.Completed l u c.L) (right : Replay.Completed r v c.R)
    (cl : c.l.length ≤ l.cap) (cr : c.r.length ≤ r.cap)
    (ready : Ready c s) (row : Row c e (spillLeft s c) c.lo m)
    (first : (spillLeft s c).getMem (rowAddr c.t 10) = 0)
    (clean : (spillLeft s c).getMem (rowAddr c.t 11) = 0)
    (initial : Index c a c.lo x.schedule (spillLeft s c) m)
    (family : Family (spillLeft s c) x.rows x.count owner c.lo)
    (prior : x.count x.here = m.length)
    (funds : Budget.share x.schedule.pre
      (Budget.record x.schedule.side x.schedule.bits x.schedule.limit (l.cap*r.cap)) x.schedule.post - 6000*(2*x.schedule.limit) +
      5*Budget.tri (x.schedule.other+2*x.schedule.limit) + keep ≤ x.schedule.work 0 m.length + d) :
    Reserves keygenImage s (Cache.merge xs a c.bits c.cap c.L c.R m) d
      (fun w out k => ∃ n, Paid x c owner e s w out keep k n) := by
  have start : Entrance c e s c.lo m := ⟨ready,row,first,clean,
    (Replay.replay_order well left right).1,Replay.probes_prefix well left right⟩
  have limit : x.schedule.limit = c.cap := atRow.cap
  have size : x.schedule.prior ≤ x.schedule.limit := x.active
  have ok := cost_tight layout cl cr left.cap right.cap size limit
  have paid : x.schedule.funded 0 m.length d (c.initialCost+keep) := by
    unfold Schedule.funded;omega
  have sup := atRow.with_extra site (trace_extra site.toContext (spillLeft s c) m.length)
  have full := merged site sup xs start (fun _ hm =>
    ⟨⟨initial.copy hm,by rw [← prior,x.start_fill];exact family.static (fun _ _ _ => congrFun hm _)⟩,
     Trace.begin hm row.count⟩) prior paid
  refine full.spend le_rfl ?_
  rintro w out k ⟨z,h,_,rfl⟩
  obtain ⟨j,hj,hz,hf⟩ := h.funds
  obtain ⟨q,v,is,⟨⟨_,fam⟩,tr⟩,mem,res,_⟩ := h.endState
  have finish := tr.finish site.above mem res
  have frame : Untouched q w := fun d hd hu =>
    (untouched_result res c.toConfig.range d hd hu).trans (congrFun mem d)
  have credit := h.reserve
  rw [limit] at credit hz
  exact ⟨k,⟨z.length,h.returned,h.status,h.rows,h.local_rows,finish.frame,finish.header,
    by rw [prior];exact finish.grows,by rw [prior];exact finish.retained,
    fam.static frame,hz,Schedule.remaining hf hj (by rw [limit];exact hz),credit⟩,le_rfl⟩

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
