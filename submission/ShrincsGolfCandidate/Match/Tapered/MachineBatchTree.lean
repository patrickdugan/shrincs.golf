import ShrincsGolfCandidate.Match.Tapered.MachineBatchWorld
import ShrincsGolfCandidate.Match.Tapered.MachineQueuePlan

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
namespace PoolBridge
open Budget (SlotRow topSlots slotsProfile)
open Queue.World
open BatchPlan (Cut Used Family Directory Protected)
open S2769 (Tr)

/-- The postorder budget row owns exactly its native allocation interval. -/
def rangeOf (r : SlotRow) : RecordRange := ⟨r.tree,r.lo,2*r.cap⟩

theorem ranges_of_slots (tr : Tr) (a : Init.Args) (ha : 1 < a.t) :
    (Budget.slots tr a).map rangeOf = recordRanges tr a := by
  induction tr generalizing a with
  | tip n => simp [Budget.slots,recordRanges,rangeOf,ownRange,Tr.cap,show a.t ≠ 1 by omega]
  | join b n l r ihl ihr =>
    have hl : 1 < (Init.left a b).t := by change 1 < 2*a.t;omega
    have hr : 1 < (Init.right a b l).t := by change 1 < 2*a.t+1;omega
    simp [Budget.slots,recordRanges,rangeOf,ownRange,Tr.cap,show a.t ≠ 1 by omega,ihl _ hl,ihr _ hr]

theorem ranges_of_top : topSlots.map rangeOf = recordRanges (treeShape 3) Init.root := by
  rw [Budget.topSlots,List.map_append,ranges_of_slots _ _ (by decide),ranges_of_slots _ _ (by decide)]
  rw [root_shape,recordRanges,if_pos (by rfl : Init.root.t = 1),List.append_nil]

private theorem record_trees_pairwise (tr : Tr) (a : Init.Args) (ht : 0 < a.t) :
    (recordRanges tr a).Pairwise (fun x y => x.tree ≠ y.tree) := by
  induction tr generalizing a with
  | tip n => unfold recordRanges;split <;> simp
  | join b n l r ihl ihr =>
    rw [recordRanges,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ihl _ (by change 0 < 2*a.t;omega),ihr _ (by change 0 < 2*a.t+1;omega),?_⟩,?_,?_⟩
    · intro x hx y hy he
      have hx' : Init.Below (2*a.t) x.tree := record_range_descendant hx
      have hy' : Init.Below (2*a.t+1) y.tree := record_range_descendant hy
      exact Init.Below.disjoint ht hx' (he.symm ▸ hy')
    · split <;> simp
    · intro x hx y hy
      split at hy
      · cases hy
      · obtain rfl := List.mem_singleton.mp hy
        change x.tree ≠ a.t
        rcases List.mem_append.mp hx with hx | hx
        · have hb : Init.Below (2*a.t) x.tree := record_range_descendant hx
          have := hb.le
          omega
        · have hb : Init.Below (2*a.t+1) x.tree := record_range_descendant hx
          have := hb.le
          omega

theorem top_tree_nodup : (topSlots.map SlotRow.tree).Nodup := by
  have h := record_trees_pairwise (treeShape 3) Init.root (by decide)
  rw [← ranges_of_top,List.pairwise_map] at h
  rw [List.Nodup,List.pairwise_map]
  exact h

theorem top_row_unique {r q : SlotRow} (hr : r ∈ topSlots) (hq : q ∈ topSlots)
    (he : r.tree = q.tree) : r = q := List.inj_on_of_nodup_map top_tree_nodup hr hq he

/-- Keygen omits the root's output row, so this equality is independent
of the count stored at root ID one. -/
theorem used_eq_root (counts : ℕ → ℕ) (hc : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap) :
    Used topSlots (fun r => counts r.tree) = BatchTip.RootUsed counts := by
  funext i
  apply propext
  constructor
  · rintro ⟨r,hr,hl,hi⟩
    have hm : rangeOf r ∈ recordRanges (treeShape 3) Init.root :=
      ranges_of_top ▸ List.mem_map_of_mem hr
    exact ⟨rangeOf r,hm,⟨hl,hi.trans_le (Nat.add_le_add_left (hc _ hr) _)⟩,hi⟩
  · rintro ⟨q,hq,hl,hi⟩
    rw [← ranges_of_top] at hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact ⟨r,hr,hl.1,hi⟩

theorem root_owner {r : SlotRow} {i : ℕ} (hr : r ∈ topSlots) (hi : r.Contains (2*r.cap) i) :
    BatchTip.RootOwner i = r.tree := by
  have hm : rangeOf r ∈ recordRanges (treeShape 3) Init.root := ranges_of_top ▸ List.mem_map_of_mem hr
  exact record_owner_at hm hi

def updateCount (counts : ℕ → ℕ) (t n : ℕ) := fun i => if i = t then n else counts i

/-- Changing a heap-numbered row agrees with `Cut.fill` on the allocated
list of actual rows. -/
theorem cut_fill_of_tree {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree) (n : ℕ) :
    ∀ r ∈ x.rows, x.fill n r = updateCount counts x.here.tree n r.tree := by
  intro r hr
  have hh := x.is_member
  by_cases he : r.tree = x.here.tree
  · have h := top_row_unique (hx ▸ hr) (hx ▸ hh) he
    subst r
    rw [x.self_fill,updateCount,if_pos rfl]
  · rw [x.other_fill n (fun h => he (congrArg SlotRow.tree h)),updateCount,if_neg he,hc r hr]

theorem used_congr {rows : List SlotRow} {c d : SlotRow → ℕ} (h : ∀ r ∈ rows, c r = d r) :
    Used rows c = Used rows d := by
  funext i
  apply propext
  constructor <;> rintro ⟨r,hr,hi⟩
  · exact ⟨r,hr,h r hr ▸ hi⟩
  · exact ⟨r,hr,(h r hr).symm ▸ hi⟩

theorem family_count_congr {s : MachineState} {rows : List SlotRow} {count count' : SlotRow → ℕ}
    {owner : ℕ → ℕ} {floor : ℕ} (f : Family s rows count owner floor)
    (h : ∀ r ∈ rows, count r = count' r) : Family s rows count' owner floor := by
  have hu := used_congr h
  have hd : Directory s rows count' := by
    constructor
    intro z hz
    obtain ⟨ids,hs,hnd,hm,ho⟩ := f.pairs.chain z hz
    refine ⟨ids,hs,hnd,?_,?_⟩
    · intro i hi
      obtain ⟨r,hr,hspan,ht,ha,hkey⟩ := hm i hi
      exact ⟨r,hr,h r hr ▸ hspan,ht,ha,hkey⟩
    · intro r hr ht
      rw [← h r hr]
      exact ho r hr ht
  refine ⟨hd,hu ▸ f.seen,?_⟩
  intro r hr nt i hi side
  obtain ⟨hb,hp⟩ := f.children r hr nt i ((h r hr).symm ▸ hi) side
  exact ⟨hb,by simpa only [Protected,hu] using hp⟩

theorem family_after_fill {s : MachineState} {x : Cut} {counts : ℕ → ℕ} {n floor : ℕ}
    (hx : x.rows = topSlots) (hc : ∀ r ∈ x.rows, x.count r = counts r.tree)
    (h : Family s x.rows (x.fill n) BatchTip.RootOwner floor) :
    Family s topSlots (fun r => updateCount counts x.here.tree n r.tree) BatchTip.RootOwner floor := by
  have f := family_count_congr h (cut_fill_of_tree hx hc n)
  rwa [hx] at f

/-- Paired records can be identified by the allocated non-tip intervals,
independently of the chain order and the protected memory floor. -/
def Paired (counts : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ r ∈ topSlots, r.Contains (counts r.tree) i ∧ r.tip = false

theorem paired_used {counts : ℕ → ℕ} (hc : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap) :
    ∀ i, Paired counts i → BatchTip.RootUsed counts i := by
  intro i hi
  obtain ⟨r,hr,hm,_⟩ := hi
  rw [← used_eq_root counts hc]
  exact ⟨r,hr,hm⟩

private theorem row_upper {r : SlotRow} (hr : r ∈ topSlots) : r.lo+2*r.cap ≤ 103838 := by
  have h := (Budget.top_slots_range hr).2
  rwa [← root_shape,Init.top_sizes.2.1] at h

theorem directory_pair_index {s : MachineState} {counts : ℕ → ℕ}
    (h : Directory s topSlots (fun r => counts r.tree))
    (hids : ∀ i, Used topSlots (fun r => counts r.tree) i → 0 < i ∧ i < 160000)
    (hchild : ∀ r ∈ topSlots, r.tip = false → ∀ i, r.Contains (counts r.tree) i →
      ∀ b, Pairs.child s i b < r.lo) : PairIndex s (Paired counts) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨ids,hb,hnd,hc,_⟩ := h.chain z hz
    refine ⟨ids,hb.head,hb.links,hnd,?_⟩
    intro i hi
    obtain ⟨r,hr,hs,ht,_,_⟩ := hc i hi
    exact ⟨r,hr,hs,ht⟩
  · intro i hi
    obtain ⟨r,hr,hs,_⟩ := hi
    exact hids i ⟨r,hr,hs⟩
  · intro i hi side
    obtain ⟨r,hr,hs,ht⟩ := hi
    have hp := hchild r hr ht i hs side
    have hu := row_upper hr
    exact hp.trans (by omega)

theorem family_pair_index {s : MachineState} {counts : ℕ → ℕ} {floor : ℕ}
    (h : Family s topSlots (fun r => counts r.tree) BatchTip.RootOwner floor) :
    PairIndex s (Paired counts) :=
  directory_pair_index h.pairs h.seen.bounded (fun r hr ht i hi b => (h.children r hr ht i hi b).1)

theorem family_tables {s : MachineState} {counts : ℕ → ℕ} {floor : ℕ}
    (h : Family s topSlots (fun r => counts r.tree) BatchTip.RootOwner floor)
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap) :
    Tables s BatchTip.RootOwner ⟨BatchTip.RootUsed counts,Paired counts⟩ :=
  ⟨used_eq_root counts hc ▸ h.seen,family_pair_index h⟩

/-- Concatenate the occupied prefix from each postorder record interval. -/
def slotPool (rows : List SlotRow) (count : SlotRow → ℕ) : List ℕ :=
  rows.flatMap (fun r => (List.range (count r)).map (r.lo+·))

theorem mem_slotPool {rows : List SlotRow} {count : SlotRow → ℕ} {i : ℕ} :
    i ∈ slotPool rows count ↔ Used rows count i := by
  simp only [slotPool,List.mem_flatMap,List.mem_map,List.mem_range,Used,SlotRow.Contains]
  constructor
  · rintro ⟨r,hr,j,hj,rfl⟩
    exact ⟨r,hr,by omega,by omega⟩
  · rintro ⟨r,hr,hl,hh⟩
    exact ⟨r,hr,i-r.lo,by omega,by omega⟩

theorem slotPool_length (rows : List SlotRow) (count : SlotRow → ℕ) :
    (slotPool rows count).length = (rows.map count).sum := by
  rw [slotPool,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro r _
  simp

private theorem slotPool_count_congr {rows : List SlotRow} {count next : SlotRow → ℕ}
    (h : ∀ r ∈ rows, count r = next r) : slotPool rows count = slotPool rows next := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [slotPool,List.flatMap_cons]
    rw [h r List.mem_cons_self]
    exact congrArg (_ ++ ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem slotPool_nodup {rows : List SlotRow} {count : SlotRow → ℕ}
    (horder : rows.Pairwise (fun r q => r.lo+2*r.cap ≤ q.lo))
    (hcount : ∀ r ∈ rows, count r ≤ 2*r.cap) : (slotPool rows count).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    obtain ⟨hsep,htail⟩ := List.pairwise_cons.mp horder
    have hcap := hcount r List.mem_cons_self
    have hn : ((List.range (count r)).map (r.lo+·)).Nodup :=
      List.nodup_range.map (fun _ _ he => by omega)
    rw [slotPool,List.flatMap_cons]
    refine hn.append (ih htail (fun q hq => hcount q (List.mem_cons_of_mem _ hq))) ?_
    rw [List.disjoint_left]
    intro i hi hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    have hk' := List.mem_range.mp hk
    obtain ⟨q,hq,hspan⟩ := mem_slotPool.mp hj
    have hqlo := hspan.1
    have hsep' := hsep q hq
    omega

theorem root_pool_eq {counts : ℕ → ℕ} (hc : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap) :
    recordPool (treeShape 3) Init.root (fun r => counts r.tree) = slotPool topSlots (fun r => counts r.tree) := by
  unfold recordPool slotPool
  rw [← ranges_of_top,List.flatMap_map]
  have flatMap_eq (rows : List SlotRow) (h : ∀ r ∈ rows, counts r.tree ≤ 2*r.cap) :
      (rows.flatMap fun r => (List.range (min (2*r.cap) (counts r.tree))).map (r.lo+·)) =
      rows.flatMap fun r => (List.range (counts r.tree)).map (r.lo+·) := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,Nat.min_eq_right (h r List.mem_cons_self),
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
  exact flatMap_eq topSlots hc

theorem cut_capacity (x : Cut) : ∀ r ∈ x.rows, x.count r ≤ 2*r.cap := by
  intro r hr
  rcases List.mem_append.mp hr with hp | ht
  · exact x.past r hp
  rcases List.mem_cons.mp ht with rfl | hf
  · have h := x.active
    omega
  · have h := x.future r hf
    omega

theorem cut_root_capacity {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree) : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap := by
  intro r hr
  rw [← hx] at hr
  rw [← hc r hr]
  exact cut_capacity x r hr

theorem root_pool_at_cut {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree) :
    recordPool (treeShape 3) Init.root (fun r => counts r.tree) = slotPool x.rows x.count := by
  rw [root_pool_eq (cut_root_capacity hx hc),← hx,slotPool_count_congr hc]

theorem cut_pool_length (x : Cut) : (slotPool x.rows x.count).length = x.schedule.other+x.count x.here := by
  rw [slotPool_length,Cut.rows,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  simp only [Cut.schedule]
  omega

private theorem slots_tip_cap {tr : Tr} {a : Init.Args} {r : SlotRow} (hl : Init.layout tr a = true)
    (hr : r ∈ Budget.slots tr a) (ht : r.tip = true) : r.cap = 12 := by
  induction tr generalizing a with
  | tip n =>
    rw [Budget.slots,List.mem_singleton] at hr
    subst r
    exact (Init.layout_tip.mp hl).2.2.1
  | join b n l q ihl ihr =>
    obtain ⟨_,_,_,_,hL,hR⟩ := Init.layout_join.mp hl
    rw [Budget.slots,List.mem_append,List.mem_append] at hr
    rcases hr with (hr|hr)|hr
    · exact ihl hL hr
    · exact ihr hR hr
    · rw [List.mem_singleton] at hr
      subst r
      cases ht

theorem top_tip_cap {r : SlotRow} (hr : r ∈ topSlots) (ht : r.tip = true) : r.cap = 12 := by
  apply slots_tip_cap Init.top_layout _ ht
  rw [root_shape,Budget.slots]
  exact List.mem_append_left _ hr

/-- The later coverage bound includes tips and is valid for the actual
record pool, without a duplicate-free premise on the lazy history itself. -/
theorem cut_tip_pool {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree) (ht : x.here.tip = true) :
    (recordPool (treeShape 3) Init.root (fun r => counts r.tree)).length = x.schedule.other+x.count x.here ∧
    ((recordPool (treeShape 3) Init.root (fun r => counts r.tree)).filter
      (fun i => decide (x.here.lo+12 ≤ i))).length ≤ x.schedule.post.lazySlots := by
  rw [root_pool_at_cut hx hc]
  refine ⟨cut_pool_length x,?_⟩
  have hn := slotPool_nodup x.order (cut_capacity x)
  have ht12 := top_tip_cap (hx ▸ x.is_member) ht
  have hle : x.count x.here ≤ 12 := ht12 ▸ x.active
  have hseen := Budget.seen_chain_after x.order hn x.past x.future
    (fun i hi => mem_slotPool.mp hi)
  have hsub : (slotPool x.rows x.count).filter (fun i => decide (x.here.lo+12 ≤ i)) ⊆
      (slotPool x.rows x.count).filter (fun i => decide (x.here.lo+x.count x.here ≤ i)) := by
    intro i hi
    obtain ⟨hi,hh⟩ := List.mem_filter.mp hi
    exact List.mem_filter.mpr ⟨hi,decide_eq_true ((Nat.add_le_add_left hle _).trans (of_decide_eq_true hh))⟩
  exact ((hn.filter _).length_le_of_subset hsub).trans hseen

private theorem slots_subtree {whole tr : Tr} {root a : Init.Args} (h : SubtreeAt whole root tr a) :
    Budget.slots tr a ⊆ Budget.slots whole root := by
  induction h with
  | here => exact fun _ h => h
  | left _ ih =>
    intro r hr
    exact List.mem_append_left _ (List.mem_append_left _ (ih hr))
  | right _ ih =>
    intro r hr
    exact List.mem_append_left _ (List.mem_append_right _ (ih hr))

/-- The single insertion row belonging to a non-root subtree. -/
def slotOf (tr : Tr) (a : Init.Args) : SlotRow :=
  match tr with
  | .tip n => ⟨a.t,0,Init.base tr a,n,true,0⟩
  | .join b n l r => ⟨a.t,b,Init.base tr a,n,false,l.cap*r.cap⟩

@[simp] theorem slotOf_tree (tr : Tr) (a : Init.Args) : (slotOf tr a).tree = a.t := by cases tr <;> rfl

@[simp] theorem slotOf_base (tr : Tr) (a : Init.Args) : (slotOf tr a).lo = Init.base tr a := by cases tr <;> rfl

@[simp] theorem slotOf_cap (tr : Tr) (a : Init.Args) : (slotOf tr a).cap = tr.cap := by cases tr <;> rfl

theorem slot_of_subtree {tr : Tr} {a : Init.Args} (h : SubtreeAt (treeShape 3) Init.root tr a)
    (hne : a.t ≠ 1) : slotOf tr a ∈ topSlots := by
  have hs : slotOf tr a ∈ Budget.slots tr a := by
    cases tr <;> simp [slotOf,Budget.slots,Init.base,hne]
  have hm := slots_subtree h hs
  rw [root_shape,Budget.slots,List.mem_append] at hm
  rcases hm with hm | hm
  · exact hm
  · rw [List.mem_singleton] at hm
    have he := congrArg SlotRow.tree hm
    rw [slotOf_tree] at he
    exact (hne he).elim

theorem cut_here_slot {x : Cut} {tr : Tr} {a : Init.Args} (hx : x.rows = topSlots)
    (hs : SubtreeAt (treeShape 3) Init.root tr a) (hne : a.t ≠ 1) (ht : x.here.tree = a.t) :
    x.here = slotOf tr a :=
  top_row_unique (hx ▸ x.is_member) (slot_of_subtree hs hne) (by simpa only [slotOf_tree] using ht)

abbrev tipSlot (a : Init.Args) := slotOf (.tip 12) a

theorem tip_slot_member {a : Init.Args} (h : SubtreeAt (treeShape 3) Init.root (.tip 12) a) :
    tipSlot a ∈ topSlots :=
  slot_of_subtree h (Init.layout_tip.mp (BatchTip.layout_of_subtree h Init.top_layout)).2.2.2

/-- The exact total and future capacities required by `BatchTip.from_lazy`
for the tip identified by the current heap row number. -/
theorem cut_tip_bounds {x : Cut} {counts : ℕ → ℕ} {a : Init.Args}
    (hx : x.rows = topSlots) (hc : ∀ r ∈ x.rows, x.count r = counts r.tree)
    (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (ha : x.here.tree = a.t) :
    (recordPool (treeShape 3) Init.root (fun r => counts r.tree)).length ≤ x.schedule.other+counts a.t ∧
    ((recordPool (treeShape 3) Init.root (fun r => counts r.tree)).filter
      (fun i => decide (Init.base (.tip 12) a+12 ≤ i))).length ≤ x.schedule.post.lazySlots := by
  have htip := top_row_unique (hx ▸ x.is_member) (tip_slot_member hs) ha
  have hcap : x.here.tip = true := congrArg SlotRow.tip htip
  have hbase : x.here.lo = Init.base (.tip 12) a := congrArg SlotRow.lo htip
  obtain ⟨htotal,hlater⟩ := cut_tip_pool hx hc hcap
  rw [hbase] at hlater
  rw [hc _ x.is_member,ha] at htotal
  exact ⟨htotal.le,hlater⟩

end PoolBridge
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
namespace BatchBudget
open Budget (SlotRow Profile tri slotsProfile topSlots)
open BatchPlan (Cut)
open PoolBridge (updateCount)
open S2769 (Tr)

/-- All committed record allocations across the fallback traversal. -/
def totalCount (counts : ℕ → ℕ) : ℕ := (topSlots.map (fun q => counts q.tree)).sum

def rowDebit (n later : ℕ) : ℕ := 11*tri n+n*later

/-- The earlier lazy visits already paid the local and later seen-chain
terms for the occupied prefix of each row still to be completed. -/
def seenDebit (counts : ℕ → ℕ) : List SlotRow → ℕ
  | [] => 0
  | r::rs => rowDebit (counts r.tree) (slotsProfile rs).lazySlots+seenDebit counts rs

def remainingShare (pre todo : List SlotRow) (counts : ℕ → ℕ) : ℕ :=
  Budget.share (slotsProfile pre) (slotsProfile todo) Budget.empty -
    5500*(slotsProfile todo).values - seenDebit counts todo

/-- The global triangular seen charge, the remaining postorder share,
and the credit already allocated to lazy search and setup. -/
def need (pre todo : List SlotRow) (counts : ℕ → ℕ) : ℕ :=
  5*tri Budget.top.values - 5*tri (totalCount counts) + remainingShare pre todo counts

private theorem append_empty_slots (rs : List SlotRow) :
    Budget.append (slotsProfile rs) Budget.empty = slotsProfile rs := by
  simpa only [List.append_nil,Budget.slotsProfile] using (Budget.slotsProfile_append rs []).symm

theorem profile_value_sum (rows : List SlotRow) :
    (slotsProfile rows).values = (rows.map (fun r => r.profile.values)).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [Budget.slotsProfile,Budget.append,ih,List.map_cons,List.sum_cons]

private theorem sum_counts_le (rows : List SlotRow) (counts : ℕ → ℕ)
    (h : ∀ r ∈ rows, counts r.tree ≤ r.profile.values) :
    (rows.map fun q => counts q.tree).sum ≤ (slotsProfile rows).values := by
  induction rows with
  | nil => exact le_rfl
  | cons r rs ih =>
    have h₁ := h r List.mem_cons_self
    have h₂ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact Nat.add_le_add h₁ h₂

theorem total_le_top {counts : ℕ → ℕ} (h : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) :
    totalCount counts ≤ Budget.top.values := by
  simpa only [totalCount,Budget.top_slots_profile] using sum_counts_le topSlots counts h

private theorem row_share_covers (r : SlotRow) (pre post : Profile) (n : ℕ)
    (hn : n ≤ r.profile.values) :
    8000*r.profile.values+rowDebit n post.lazySlots ≤ Budget.share pre r.profile post := by
  cases ht : r.tip with
  | false =>
    have hr : r.profile = Budget.record r.side r.bits r.cap r.product := by simp [SlotRow.profile,ht]
    have hc : n ≤ 2*r.cap := by simpa [hr,Budget.record] using hn
    have ht := Budget.tri_mono hc
    have hm := Nat.mul_le_mul_right post.lazySlots hc
    rw [hr,Budget.share_record]
    simp only [Budget.record,rowDebit]
    omega
  | true =>
    have hr : r.profile = Budget.profile (.tip r.cap) r.side := by simp [SlotRow.profile,ht]
    have hc : n ≤ r.cap := by simpa [hr,Budget.profile] using hn
    have ht := Budget.tri_mono hc
    have hm := Nat.mul_le_mul_right post.lazySlots hc
    rw [hr,Budget.share_tip]
    simp only [Budget.profile,rowDebit]
    omega

private theorem share_cons (pre : Profile) (r : SlotRow) (rs : List SlotRow) :
    Budget.share pre (slotsProfile (r::rs)) Budget.empty =
      Budget.share pre r.profile (slotsProfile rs) +
        Budget.share (Budget.append pre r.profile) (slotsProfile rs) Budget.empty := by
  rw [Budget.slotsProfile,Budget.share_append,append_empty_slots]

private theorem seen_debit_bound (pre : Profile) (rows : List SlotRow) (counts : ℕ → ℕ)
    (h : ∀ r ∈ rows, counts r.tree ≤ r.profile.values) :
    8000*(slotsProfile rows).values+seenDebit counts rows ≤ Budget.share pre (slotsProfile rows) Budget.empty := by
  induction rows generalizing pre with
  | nil => simp [Budget.slotsProfile,seenDebit,Budget.empty,Budget.share,Budget.mapBudget,Budget.cross,Budget.Tags.total]
  | cons r rs ih =>
    have h₁ := row_share_covers r pre (slotsProfile rs) (counts r.tree) (h _ List.mem_cons_self)
    have h₂ := ih (Budget.append pre r.profile) (fun q hq => h _ (List.mem_cons_of_mem _ hq))
    rw [share_cons]
    change 8000*(r.profile.values+(slotsProfile rs).values)+
      (rowDebit (counts r.tree) (slotsProfile rs).lazySlots+seenDebit counts rs) ≤ _
    rw [Nat.mul_add]
    omega

theorem remaining_share_eq (pre todo : List SlotRow) (counts : ℕ → ℕ)
    (h : ∀ r ∈ todo, counts r.tree ≤ r.profile.values) :
    remainingShare pre todo counts+5500*(slotsProfile todo).values+seenDebit counts todo =
      Budget.share (slotsProfile pre) (slotsProfile todo) Budget.empty := by
  have hs := seen_debit_bound (slotsProfile pre) todo counts h
  unfold remainingShare
  omega

/-- At a bounded cursor both debits fit in its share. -/
theorem need_formula (pre todo : List SlotRow) (counts : ℕ → ℕ)
    (h : ∀ r ∈ todo, counts r.tree ≤ r.profile.values) :
    need pre todo counts = 5*tri Budget.top.values - 5*tri (totalCount counts) +
      Budget.share (slotsProfile pre) (slotsProfile todo) Budget.empty -
        5500*(slotsProfile todo).values - seenDebit counts todo := by
  have hs := remaining_share_eq pre todo counts h
  unfold need
  omega

theorem need_start (counts : ℕ → ℕ) (h : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) :
    need [] topSlots counts = 5*tri Budget.top.values - 5*tri (totalCount counts) +
      Budget.share Budget.empty Budget.top Budget.empty - 5500*Budget.top.values - seenDebit counts topSlots := by
  simpa only [Budget.slotsProfile,Budget.top_slots_profile] using need_formula [] topSlots counts h

theorem need_finish (pre : List SlotRow) (counts : ℕ → ℕ) :
    need pre [] counts = 5*tri Budget.top.values - 5*tri (totalCount counts) := by
  simp [need,remainingShare,Budget.slotsProfile,seenDebit,Budget.empty,Budget.share,Budget.mapBudget,
    Budget.cross,Budget.Tags.total]

theorem need_eq (pre todo : List SlotRow) (counts : ℕ → ℕ)
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) :
    need pre todo counts+5*tri (totalCount counts) = 5*tri Budget.top.values+remainingShare pre todo counts := by
  have h := Nat.mul_le_mul_left 5 (Budget.tri_mono (total_le_top hc))
  unfold need
  omega

private theorem need_row_split (pre post : List SlotRow) (r : SlotRow) (counts : ℕ → ℕ)
    (hc : ∀ q ∈ topSlots, counts q.tree ≤ q.profile.values)
    (ht : ∀ q ∈ r::post, counts q.tree ≤ q.profile.values) :
    need pre (r::post) counts+5*tri (totalCount counts)+5500*r.profile.values+
        rowDebit (counts r.tree) (slotsProfile post).lazySlots =
      5*tri Budget.top.values+Budget.share (slotsProfile pre) r.profile (slotsProfile post)+
        remainingShare (pre++[r]) post counts := by
  have hneed := need_eq pre (r::post) counts hc
  have hrow := remaining_share_eq pre (r::post) counts ht
  have htail := remaining_share_eq (pre++[r]) post counts (fun q hq => ht _ (List.mem_cons_of_mem _ hq))
  rw [share_cons] at hrow
  rw [Budget.slotsProfile_append,Budget.slotsProfile_one] at htail
  change remainingShare pre (r::post) counts + 5500*(r.profile.values+(slotsProfile post).values)+
    (rowDebit (counts r.tree) (slotsProfile post).lazySlots+seenDebit counts post) = _ at hrow
  rw [Nat.mul_add] at hrow
  omega

private theorem before_tree_ne {x : Cut} (hx : x.rows = topSlots) {r : SlotRow} (hr : r ∈ x.pre) :
    r.tree ≠ x.here.tree := by
  have hn := PoolBridge.top_tree_nodup
  rw [← hx,Cut.rows,List.map_append,List.map_cons,List.nodup_append'] at hn
  intro he
  exact List.disjoint_left.mp hn.2.2 (List.mem_map_of_mem hr) (he.symm ▸ List.mem_cons_self)

private theorem after_tree_ne {x : Cut} (hx : x.rows = topSlots) {r : SlotRow} (hr : r ∈ x.post) :
    r.tree ≠ x.here.tree := by
  have hn := PoolBridge.top_tree_nodup
  rw [← hx,Cut.rows,List.map_append,List.map_cons,List.nodup_append'] at hn
  have he := (List.nodup_cons.mp hn.2.1).1
  exact fun h => he (h ▸ List.mem_map_of_mem hr)

theorem total_at_cut {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree) : totalCount counts = x.schedule.other+counts x.here.tree := by
  unfold totalCount
  rw [← hx,List.map_congr_left (fun r hr => (hc r hr).symm)]
  rw [← PoolBridge.slotPool_length,PoolBridge.cut_pool_length,hc _ x.is_member]

theorem total_after_row {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree) (n : ℕ) :
    totalCount (updateCount counts x.here.tree n) = x.schedule.other+n := by
  have hpre : (x.pre.map (fun r => updateCount counts x.here.tree n r.tree)) = x.pre.map x.count := by
    apply List.map_congr_left
    intro r hr
    rw [updateCount,if_neg (before_tree_ne hx hr),hc _ (List.mem_append_left _ hr)]
  have hpost : (x.post.map (fun r => updateCount counts x.here.tree n r.tree)) = x.post.map x.count := by
    apply List.map_congr_left
    intro r hr
    rw [updateCount,if_neg (after_tree_ne hx hr),hc _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr))]
  unfold totalCount
  rw [← hx,Cut.rows,List.map_append,List.map_cons,hpre,hpost,List.sum_append,List.sum_cons]
  rw [updateCount,if_pos rfl]
  simp only [Cut.schedule]
  omega

private theorem seen_debit_congr {counts counts' : ℕ → ℕ} {rows : List SlotRow}
    (h : ∀ r ∈ rows, counts r.tree = counts' r.tree) : seenDebit counts rows = seenDebit counts' rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [seenDebit,seenDebit,h r List.mem_cons_self,ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem after_row_share {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots) (n : ℕ) :
    remainingShare (x.pre++[x.here]) x.post (updateCount counts x.here.tree n) =
      remainingShare (x.pre++[x.here]) x.post counts := by
  unfold remainingShare
  rw [seen_debit_congr (fun r hr => by rw [updateCount,if_neg (after_tree_ne hx hr)])]

theorem updated_capacity {x : Cut} {counts : ℕ → ℕ} {n : ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) (hn : n ≤ x.here.profile.values) :
    ∀ r ∈ topSlots, updateCount counts x.here.tree n r.tree ≤ r.profile.values := by
  intro r hr
  by_cases h : r.tree = x.here.tree
  · have e := PoolBridge.top_row_unique hr (hx ▸ x.is_member) h
    subst r
    rwa [updateCount,if_pos rfl]
  · rw [updateCount,if_neg h]
    exact hc r hr

/-- The successor reserve after the actual allocation count is known. -/
def successorNeed (x : Cut) (counts : ℕ → ℕ) (n : ℕ) : ℕ :=
  need (x.pre++[x.here]) x.post (updateCount counts x.here.tree n)

theorem successor_need_eq {x : Cut} {counts : ℕ → ℕ} {n : ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree)
    (hcap : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) (hn : n ≤ x.here.profile.values) :
    successorNeed x counts n + 5*tri (x.schedule.other+n) =
      5*tri Budget.top.values+remainingShare (x.pre++[x.here]) x.post counts := by
  have h := need_eq (x.pre++[x.here]) x.post (updateCount counts x.here.tree n) (updated_capacity hx hcap hn)
  rwa [total_after_row hx hc,after_row_share hx] at h

theorem current_need_eq {x : Cut} {counts : ℕ → ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree)
    (hcap : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) :
    need x.pre (x.here::x.post) counts + 5*tri (x.schedule.other+counts x.here.tree) + 5500*x.here.profile.values +
        rowDebit (counts x.here.tree) x.schedule.post.lazySlots =
      5*tri Budget.top.values + Budget.share x.schedule.pre x.here.profile x.schedule.post +
        remainingShare (x.pre++[x.here]) x.post counts := by
  have h := need_row_split x.pre x.post x.here counts hcap
    (fun r hr => hcap r (hx ▸ List.mem_append_right _ hr))
  rwa [total_at_cut hx hc] at h

private theorem tip_charge_bound {n other later : ℕ} (hn : n ≤ 12) :
    512+BatchTip.charge n (other+n) later+5*tri (other+n)+rowDebit n later ≤
      5*tri (other+12)+rowDebit 12 later+2500*12 := by
  let delta := 12-n
  have hd : delta ≤ 12 := by omega
  have he : n+delta = 12 := Nat.add_sub_of_le hn
  have ht := Budget.tri_add (other+n) delta
  have hs := Budget.tri_add n delta
  rw [show other+n+delta = other+12 by omega] at ht
  rw [he] at hs
  have hm : delta*(16*delta+294) ≤ 12*(16*12+294) :=
    Nat.mul_le_mul hd (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hd) 294)
  unfold BatchTip.charge BatchTip.fee Budget.seenCharge rowDebit
  rw [ht,hs]
  change 512+(delta*(5*(other+n)+11*n+later+16*delta+294)+290)+5*tri (other+n)+(11*tri n+n*later) ≤ _
  calc
    _ = 5*(tri (other+n)+(other+n)*delta)+11*(tri n+n*delta)+(n+delta)*later+delta*(16*delta+294)+802 := by ring
    _ ≤ _ := by rw [he];omega

/-- The tip's uniform seen-bucket fee and 512 ordinary cycles fit
and leave the successor cursor funded at the same continuation floor. -/
theorem tip_paid {x : Cut} {counts : ℕ → ℕ} {d keep : ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree)
    (hcap : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) (ht : x.here.tip = true)
    (hd : need x.pre (x.here::x.post) counts+keep ≤ d) :
    512 + BatchTip.charge (counts x.here.tree) (x.schedule.other+counts x.here.tree) x.schedule.post.lazySlots +
      successorNeed x counts 12 + keep ≤ d := by
  have ht12 := PoolBridge.top_tip_cap (hx ▸ x.is_member) ht
  have hprofile : x.here.profile = Budget.profile (.tip 12) x.here.side := by
    simp [SlotRow.profile,ht,ht12]
  have hv : x.here.profile.values = 12 := congrArg Profile.values hprofile
  have hn : counts x.here.tree ≤ 12 := by
    have h := hcap x.here (hx ▸ x.is_member)
    omega
  have hcur := current_need_eq hx hc hcap
  rw [hv,hprofile,Budget.share_tip] at hcur
  have hsucc := successor_need_eq hx hc hcap (show 12 ≤ x.here.profile.values by rw [hv])
  have hu := tip_charge_bound (other:=x.schedule.other) (later:=x.schedule.post.lazySlots) hn
  unfold rowDebit at hu hcur
  omega

private theorem slots_cap_pos {tr : Tr} {a : Init.Args} {r : SlotRow}
    (hl : Init.layout tr a = true) (hr : r ∈ Budget.slots tr a) : 0 < r.cap := by
  induction tr generalizing a with
  | tip n =>
    rw [Budget.slots,List.mem_singleton] at hr
    subst r
    have h := (Init.layout_tip.mp hl).2.2.1
    change 0 < n
    omega
  | join b n l q ihl ihr =>
    obtain ⟨_,_,_,hn,hL,hR⟩ := Init.layout_join.mp hl
    rw [Budget.slots,List.mem_append,List.mem_append] at hr
    rcases hr with (hr|hr)|hr
    · exact ihl hL hr
    · exact ihr hR hr
    · rw [List.mem_singleton] at hr
      subst r
      change 0 < n
      by_cases hd : 0 < a.d
      · have h := BatchPlan.min_cap hl hd
        change 3 ≤ n at h
        omega
      · have he : a.d = 0 := by omega
        simp [hn,Init.cap,he]

theorem top_cap_pos {r : SlotRow} (hr : r ∈ topSlots) : 0 < r.cap := by
  apply slots_cap_pos Init.top_layout
  rw [root_shape,Budget.slots]
  exact List.mem_append_left _ hr

private theorem work_start (x : Cut) (n : ℕ) :
    x.schedule.work 0 n = 5*tri (x.schedule.other+n)+rowDebit n x.schedule.post.lazySlots+222*n := by
  simp [Batch.Cache.Schedule.work,Batch.Cache.spent,Budget.seenSpent,rowDebit,Budget.pairs_zero,Nat.add_assoc]

/-- Reserve the remaining rows at the maximum possible record count. Any
unspent triangular seen credit returns with the actual count. -/
def joinReserve (x : Cut) (counts : ℕ → ℕ) (keep : ℕ) : ℕ :=
  successorNeed x counts (2*x.here.cap)+keep

theorem join_funded {x : Cut} {counts : ℕ → ℕ} {d keep : ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree)
    (hcap : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) (ht : x.here.tip = false)
    (hd : need x.pre (x.here::x.post) counts+keep ≤ d) :
    100 ≤ d ∧
      Budget.share x.schedule.pre (Budget.record x.schedule.side x.schedule.bits x.schedule.limit x.here.product)
        x.schedule.post - 6000*x.here.profile.values + 5*tri (x.schedule.other+2*x.schedule.limit) +
          joinReserve x counts keep ≤ x.schedule.work 0 (counts x.here.tree)+(d-100) := by
  have hprofile : x.here.profile = Budget.record x.schedule.side x.schedule.bits x.schedule.limit x.here.product := by
    simp [SlotRow.profile,ht,Cut.schedule]
  have hv : x.here.profile.values = 2*x.here.cap := congrArg Profile.values hprofile
  have hpos := top_cap_pos (hx ▸ x.is_member)
  have hr := row_share_covers x.here x.schedule.pre x.schedule.post (counts x.here.tree)
    (hcap _ (hx ▸ x.is_member))
  have hcur := current_need_eq hx hc hcap
  have htri := Nat.mul_le_mul_left 5 (Budget.tri_mono (total_le_top hcap))
  rw [total_at_cut hx hc] at htri
  have hpay : 100 ≤ d := by omega
  have hsucc := successor_need_eq hx hc hcap (show 2*x.here.cap ≤ x.here.profile.values by rw [hv])
  have hlim : x.schedule.limit = x.here.cap := rfl
  refine ⟨hpay,?_⟩
  rw [← hprofile,hlim,work_start]
  unfold joinReserve
  omega

/-- Credit reported by the native join at its actual count suffices for
all remaining rows. -/
theorem join_close {x : Cut} {counts : ℕ → ℕ} {n k keep : ℕ} (hx : x.rows = topSlots)
    (hc : ∀ q ∈ x.rows, x.count q = counts q.tree)
    (hcap : ∀ q ∈ topSlots, counts q.tree ≤ q.profile.values) (ht : x.here.tip = false) (hn : n ≤ 2*x.here.cap)
    (hcredit : joinReserve x counts keep + 5*tri (x.schedule.other+2*x.here.cap) ≤ k + 5*tri (x.schedule.other+n)) :
    successorNeed x counts n+keep ≤ k := by
  have hv : x.here.profile.values = 2*x.here.cap := by simp [SlotRow.profile,ht,Budget.record]
  have hfull := successor_need_eq hx hc hcap (show 2*x.here.cap ≤ x.here.profile.values by rw [hv])
  have hsmall := successor_need_eq hx hc hcap (show n ≤ x.here.profile.values by rwa [hv])
  unfold joinReserve at hcredit
  omega

end BatchBudget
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
open Queue.World (RuntimeForest)
open S2769 (Tr St)

theorem value_stored {s u : MachineState} {i : ℕ} (h : KeyRoot.stored u i = KeyRoot.stored s i) :
    value u i = value s i := by
  change registers (KeyRoot.stored u i).low (KeyRoot.stored u i).middle 0 =
    registers (KeyRoot.stored s i).low (KeyRoot.stored s i).middle 0
  rw [h]

theorem Family.tips {s u : MachineState} {rows : List SlotRow} {count next : SlotRow → ℕ}
    {owner : ℕ → ℕ} {floor : ℕ} (h : Family s rows count owner floor)
    (same : ChainsSame s u) (seen : SeenPartition u owner (Used rows next))
    (mono : ∀ i, Used rows count i → Used rows next i)
    (unchanged : ∀ q ∈ rows, q.tip = false → next q = count q)
    (prior : ∀ i, Protected rows count floor i → i < 160000 →
      KeyRoot.stored u i = KeyRoot.stored s i ∧ ∀ side, Pairs.child u i side = Pairs.child s i side) :
    Family u rows next owner floor := by
  have keep : Keeps s u rows count := by
    intro q hq nt i l r
    have mem : Used rows count i := ⟨q,hq,l,r⟩
    have bound := (h.seen.bounded i mem).2
    have step (b : Bool) : value u (Pairs.child u i b) = value s (Pairs.child s i b) := by
      obtain ⟨hi,safe⟩ := h.children q hq nt i ⟨l,r⟩ b
      rw [(prior i (Or.inr mem) bound).2 b]
      exact value_stored (prior _ safe (by omega)).1
    exact Prod.ext (step false) (step true)
  refine ⟨⟨?_⟩,seen,?_⟩
  · intro z hz
    obtain ⟨ids,b,nd,own,order⟩ := (h.pairs.transfer same keep).chain z hz
    refine ⟨ids,b,nd,?_,?_⟩
    · intro i hi
      obtain ⟨q,hq,span,tip,rest⟩ := own i hi
      exact ⟨q,hq,by rw [unchanged q hq tip];exact span,tip,rest⟩
    · intro q hq nt
      rw [unchanged q hq nt];exact order _ hq nt
  · intro q hq nt i hi b
    rw [unchanged q hq nt] at hi
    have used : Used rows count i := ⟨q,hq,hi⟩
    rw [(prior i (.inr used) (h.seen.bounded _ used).2).2 b]
    obtain ⟨low,safe⟩ := h.children q hq nt i hi b
    exact ⟨low,safe.imp_right (mono _)⟩

theorem tip_frame {s u : MachineState} {a : Init.Args} {out : Batch.Cache.Output}
    {counts : ℕ → ℕ} {paired : ℕ → Prop}
    (h : BatchTip.Result s u a out counts paired) :
    Frame s u (fun i => i = a.t) (Init.base (.tip 12) a) (Init.base (.tip 12) a+12)
      (Init.base (.tip 12) a/2) (s.getReg .x2).toNat :=
  ⟨h.lowerMemory,h.stack,h.otherRows,h.priorArray,
    fun i hi span => value_stored (h.oldRecord i hi (by omega)).1,
    fun i hi span => (h.oldRecord i hi (by omega)).2,h.otherFlags⟩



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

abbrev Store (s : MachineState) (counts : ℕ → ℕ) (floor : ℕ) :=
  Family s topSlots (fun r => counts r.tree) RootOwner floor

structure Progress (s : MachineState) (counts : ℕ → ℕ) (floor : ℕ) (xs : List Leaf) : Prop where
  forest : RuntimeForest s counts (treeShape 3) Init.root
  family : Store s counts floor
  environment : KeyEnvironment s xs
  bounds : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap
  tip_bound : ∀ r ∈ topSlots, r.tip = true → counts r.tree ≤ r.cap

theorem improved_bounds {a : Init.Args} {counts : ℕ → ℕ}
    (h : SubtreeAt (treeShape 3) Init.root (.tip 12) a)
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap) :
    ∀ r ∈ topSlots, BatchTip.finishedCounts counts a.t r.tree ≤ 2*r.cap := by
  intro r hr
  by_cases eq : r.tree = a.t
  · have he := top_row_unique hr (tip_slot_member h) (show r.tree = (tipSlot a).tree from eq)
    subst r
    rw [BatchTip.finishedCounts,if_pos eq]
    exact (by decide : 12 ≤ 2*12)
  rw [BatchTip.finishedCounts,if_neg eq];exact hc r hr

theorem store_after_tip {s u : MachineState} {a : Init.Args} {out : Batch.Cache.Output}
    {counts : ℕ → ℕ} {paired : ℕ → Prop} {vs : List Node} {xs : List Leaf}
    (st : Progress s counts (Init.base (.tip 12) a) xs)
    (ready : BatchTip.Ready s a xs vs counts paired)
    (h : BatchTip.Result s u a out counts paired) :
    Store u (BatchTip.finishedCounts counts a.t) (Init.base (.tip 12) a) := by
  have here := tip_slot_member ready.site
  have small : counts a.t ≤ 12 := ready.localCount ▸ ready.capacity
  refine st.family.tips ⟨h.pairReads.head,h.pairReads.next⟩ ?_ ?_ ?_ ?_
  · rw [used_eq_root _ (improved_bounds ready.site st.bounds)]
    exact h.tables.seen
  · rintro i ⟨q,hq,l,r⟩
    refine ⟨q,hq,l,?_⟩
    dsimp only at r ⊢
    unfold BatchTip.finishedCounts
    split
    · rename_i he;rw [he] at r;omega
    exact r
  · intro q hq nt
    rw [BatchTip.finishedCounts,if_neg]
    intro he
    have eq := top_row_unique hq here (show q.tree = (tipSlot a).tree from he)
    subst q
    exact Bool.noConfusion nt
  · intro i safe hi
    rcases safe with low|mem
    · exact h.oldRecord i hi (.inl (by omega))
    rw [used_eq_root _ st.bounds] at mem
    exact h.original_record ready mem



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

theorem Frame.environment {s u : MachineState} {lo hi mid sp : ℕ} {changed : ℕ → Prop}
    {xs : List Leaf} (h : Frame s u changed lo hi mid sp)
    (env : KeyEnvironment s xs) (top : sp ≤ 16776888) : KeyEnvironment u xs := by
  refine ⟨⟨env.leaves.len,?_⟩,?_,(h.stack 16776888 top).trans env.deep⟩
  · intro i hi
    rw [leafWords,h.lower _ (by rw [leaf_addr hi.le];omega),
      h.lower _ (by rw [leaf_mid hi];omega)]
    exact env.leaves.data i hi
  · rw [MachineState.getByte,h.lower _ (by decide)]
    exact env.level

theorem progress_tip {s u : MachineState} {a : Init.Args} {out : Batch.Cache.Output}
    {counts : ℕ → ℕ} {paired : ℕ → Prop} {vs : List Node} {xs : List Leaf}
    (st : Progress s counts (Init.base (.tip 12) a) xs)
    (ready : BatchTip.Ready s a xs vs counts paired)
    (h : BatchTip.Result s u a out counts paired) :
    Progress u (BatchTip.finishedCounts counts a.t) (Init.nextId (.tip 12) a) xs := by
  have high : Init.base (.tip 12) a ≤ Init.nextId (.tip 12) a := by
    rw [Init.base,Init.nextId];split
    · omega
    · unfold Init.before;omega
  refine ⟨h.forest,(store_after_tip st ready h).raise high,
    (tip_frame h).environment st.environment ready.stack_high,improved_bounds ready.site st.bounds,?_⟩
  intro r hr tip
  by_cases eq : r.tree = a.t
  · rw [BatchTip.finishedCounts,if_pos eq,top_tip_cap hr tip]
  rw [BatchTip.finishedCounts,if_neg eq]
  exact st.tip_bound _ hr tip

theorem position_from_slot {x : Cut} {c : Shape} {a : Init.Args} {l r : Tr}
    (hx : x.rows = topSlots) (site : SubtreeAt (treeShape 3) Init.root (.join c.bits c.cap l r) a)
    (ha : a.t = c.t) (base : Init.base (.join c.bits c.cap l r) a = c.lo)
    (tree : x.here.tree = a.t) : Position x c RootOwner := by
  have := c.branch
  have eq := cut_here_slot hx site (by omega) tree
  refine ⟨by rw [eq];exact base,by rw [eq];rfl,by rw [eq];rfl,tree.trans ha,
    by rw [eq];rfl,?_⟩
  intro n hn
  apply Eq.trans _ (tree.trans ha)
  apply root_owner (hx ▸ x.is_member)
  rw [eq]
  change Init.base (.join c.bits c.cap l r) a ≤ _ ∧ _ < Init.base (.join c.bits c.cap l r) a + 2*c.cap
  rw [base];omega

theorem progress_join {x : Cut} {c : Shape} {counts : ℕ → ℕ} {xs : List Leaf}
    {e s u : MachineState} {out : Batch.Cache.Output} {keep r n : ℕ}
    (hx : x.rows = topSlots) (hc : ∀ q ∈ x.rows, x.count q = counts q.tree)
    (atRow : Position x c RootOwner) (top : c.p.toNat ≤ 16776888)
    (st : Progress (spillLeft s c) counts c.lo xs)
    (h : Paid x c RootOwner e s u out keep r n) :
    Progress u (replaceCount counts c.t n) (c.lo+2*c.cap) xs := by
  have later := family_after_fill hx hc h.family
  rw [atRow.tree] at later
  refine ⟨next_forest Init.top_layout st.forest h.frame.rows h.header,
    later.raise (Nat.le_add_right _ _),h.frame.environment st.environment top,?_,?_⟩
  · intro q hq
    rw [replaceCount]
    split
    · rename_i he
      have e := top_row_unique hq (hx ▸ x.is_member) (he.trans atRow.tree.symm)
      rw [e,atRow.cap]
      exact h.cap
    exact st.bounds q hq
  · intro q hq tip
    have ne : q.tree ≠ c.t := by
      intro he
      have e := top_row_unique hq (hx ▸ x.is_member) (he.trans atRow.tree.symm)
      rw [e,atRow.join] at tip
      contradiction
    rw [replaceCount,if_neg ne];exact st.tip_bound q hq tip


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

def CleanBound (tr : Tr) (out : Batch.Cache.Output) := out.2.length ≤ tr.cap

theorem clean_bound (c : S2769.Ctx) (tr : Tr) (k i : ℕ) (s : St) :
    PathInv (CleanBound tr) (S2769.batchM c tr k i s) := by
  cases tr with
  | tip n =>
    cases s with
    | join => rw [S2769.batchM] <;> first | exact Nat.zero_le _ | simp
    | tip vs =>
      rw [S2769.batchM]
      refine PathInv.bind (Out.all _) ?_
      intro ys _
      have hl : ∀ (v : List Node) (l : List VT), l.length ≤ n → (S2769.lone v l).length ≤ n :=
        fun _ _ h => le_trans (List.length_filter_le _ _) h
      apply hl
      simp
  | join b n l r =>
    cases s with
    | tip => rw [S2769.batchM] <;> first | exact Nat.zero_le _ | simp
    | join es u v xs ys q =>
      rw [S2769.batchM]
      refine PathInv.bind (Out.all _) ?_
      intro L _
      refine PathInv.bind (Out.all _) ?_
      intro R _
      refine PathInv.bind (Out.all _) ?_
      intro z _
      have hl : ∀ (v : List Node) (ls : List VT), ls.length ≤ n → (S2769.lone v ls).length ≤ n :=
        fun _ _ h => le_trans (List.length_filter_le _ _) h
      apply hl
      simp

theorem carry_inv {s : MachineState} {d : ℕ} {α : Type} {p : OracleComp HashSpec α}
    {P : MachineState → α → ℕ → Prop} {Q : α → Prop}
    (h : Reserves keygenImage s p d P) (inv : PathInv Q p) :
    Reserves keygenImage s p d (fun u z k => P u z k ∧ Q z) := by
  refine SimRun.conseq (SimRun.inv h inv) le_rfl ?_
  rintro w z c ⟨⟨r,hp,a,b⟩,hq⟩ _
  exact ⟨r,⟨hp,hq⟩,a,b⟩



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

def touched (tr : Tr) (a : Init.Args) (t : ℕ) := ∃ q ∈ Budget.slots tr a, q.tree = t

def Crossed (tr : Tr) (a : Init.Args) (s u : MachineState) :=
  Frame s u (touched tr a) a.tid (Init.nextId tr a) (a.tid/2) (s.getReg .x2).toNat

/-- Shared interface of the two recursive call sites. Every returned array
slot points inside the output row, and the caller's earlier rows survive. -/
structure Delivered (tr : Tr) (a : Init.Args) (xs : List Leaf) (arg : St)
    (counts after : ℕ → ℕ) (s u : MachineState) (out : Batch.Cache.Output) : Prop where
  returned : Batch.Returned s u
  status : u.getReg .x10 = 0
  rows : Rows u a.t (Init.base tr a/2) out
  localIds : WithinRow u a.t (Init.base tr a/2) (Init.base tr a) (Init.nextId tr a)
  frame : Crossed tr a s u
  kept : ∀ t, ¬ touched tr a t → after t = counts t
  progress : Progress u after (Init.nextId tr a) xs
  replay : Replay.Completed tr arg out
  clean : CleanBound tr out
  grows : ∀ t, counts t ≤ after t
  retained : ∀ i, Used topSlots (fun q => counts q.tree) i → value u i = value s i

theorem WithinRow.weaken {s : MachineState} {t m lo n k : ℕ} (h : WithinRow s t m lo n)
    (le : n ≤ k) : WithinRow s t m lo k := by
  have aux {b j : ℕ} (a : LocalArray s t m b j lo n) : LocalArray s t m b j lo k := by
    obtain ⟨ids,cnt,lim,seg,prior⟩ := a
    exact ⟨_,cnt,lim,seg,fun i hi => ⟨(prior i hi).1,(prior i hi).2.trans_le le⟩⟩
  exact ⟨aux h.first,aux h.clean⟩

theorem tip_geometry {a : Init.Args}
    (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) :
    Init.base (.tip 12) a = a.tid ∧ Init.nextId (.tip 12) a = a.tid+24 := by
  have hne := (Init.layout_tip.mp (BatchTip.layout_of_subtree hs Init.top_layout)).2.2.2
  simp [Init.base,Init.before,Init.nextId,Init.values,Tr.cap,hne]

theorem tip_return {s u : MachineState} {a : Init.Args} {out : Batch.Cache.Output}
    {counts : ℕ → ℕ} {paired : ℕ → Prop} {vs : List Node} {xs : List Leaf}
    (st : Progress s counts (Init.base (.tip 12) a) xs)
    (ready : BatchTip.Ready s a xs vs counts paired)
    (h : BatchTip.Result s u a out counts paired)
    (replay : Replay.Completed (.tip 12) (.tip vs) out) (cap : CleanBound (.tip 12) out) :
    Delivered (.tip 12) a xs (.tip vs) counts (BatchTip.finishedCounts counts a.t) s u out := by
  have ⟨l,r⟩ := tip_geometry ready.site
  have he : touched (.tip 12) a a.t := by
    unfold touched Budget.slots
    exact ⟨_,List.mem_cons_self,rfl⟩
  refine ⟨h.returned,h.status,h.rows,(tip_local cap h.tipLists).weaken (by omega),
    (tip_frame h).expand ?_ (by omega) (by omega) (by omega) le_rfl,?_,
    progress_tip st ready h,replay,cap,?_,?_⟩
  · intro t eq
    exact eq.symm ▸ he
  · intro t ht
    rw [BatchTip.finishedCounts,if_neg (by intro eq;subst t;contradiction)]
  · intro t
    rw [BatchTip.finishedCounts]
    split
    · rename_i eq;rw [eq,ready.localCount];exact ready.capacity
    exact le_rfl
  · intro i hi
    rw [used_eq_root _ st.bounds] at hi
    exact value_stored (h.original_record ready hi).1

theorem tip_paid {s : MachineState} {a : Init.Args} {counts : ℕ → ℕ} {paired : ℕ → Prop}
    {vs : List Node} {xs : List Leaf} {x : Cut} {d keep : ℕ} {live : Bool}
    (hx : x.rows = topSlots) (hc : ∀ q ∈ x.rows, x.count q = counts q.tree)
    (tree : x.here.tree = a.t)
    (st : Progress s counts (Init.base (.tip 12) a) xs)
    (well : Replay.Well (.tip 12) live (.tip vs))
    (ready : BatchTip.Ready s a xs vs counts paired)
    (funds : BatchTip.charge (counts a.t) (x.schedule.other+counts a.t)
      x.schedule.post.lazySlots + keep ≤ d) :
    Reserves keygenImage s (S2769.batchM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (fun u out k => k = keep ∧
        Delivered (.tip 12) a xs (.tip vs) counts (BatchTip.finishedCounts counts a.t) s u out) := by
  have ⟨size,later⟩ := cut_tip_bounds hx hc ready.site tree
  have total := BatchTip.from_lazy (d:=d) (keep:=keep) ready size later
    (by rw [← ready.localCount];exact funds)
  have hist := carry_inv total (Replay.complete _ _ _ _ _ well)
  refine (carry_inv hist (clean_bound _ _ _ _ _)).spend le_rfl ?_
  rintro u out k ⟨⟨⟨eq,h⟩,replay⟩,cap⟩
  exact ⟨k,⟨eq,tip_return st ready h replay cap⟩,le_rfl⟩


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

theorem Progress.allocated {s : MachineState} {counts : ℕ → ℕ} {floor : ℕ} {xs : List Leaf}
    (st : Progress s counts floor xs) : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values := by
  intro r hr
  unfold SlotRow.profile
  split
  · exact st.tip_bound r hr (by assumption)
  exact st.bounds r hr

def Remainder (pre todo : List SlotRow) (counts : ℕ → ℕ) (keep : ℕ) :=
  BatchBudget.need pre todo counts + keep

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
namespace RootCredit
open Budget (SlotRow slotsProfile topSlots tri)
open Queue.Plan (SeenAllowance seenAllowances rootSeenAllowances seenAllocation seenRemaining seenRowSpent countSum)
open S2769 (Tr)

/-- Annotate the fallback postorder rows with the matching lazy ledger
capacity and the number of lazy slots strictly after each row. -/
def allowances (rows : List SlotRow) (later : ℕ) : List SeenAllowance :=
  match rows with
  | [] => []
  | r::rs => ⟨r.tree,r.profile.values,later+(slotsProfile rs).lazySlots⟩ :: allowances rs later

theorem allowances_append (xs ys : List SlotRow) (later : ℕ) :
    allowances (xs++ys) later = allowances xs (later+(slotsProfile ys).lazySlots)++allowances ys later := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,allowances,ih,Budget.slotsProfile_append,Budget.append]
    simp [Nat.add_assoc,Nat.add_comm]

private theorem right_side (a : Init.Args) (b : ℕ) (l : Tr) : decide ((Init.right a b l).t%2=1) = true := by
  simp [Init.right]

theorem allowances_at_tree (tr : Tr) (a : Init.Args) (later : ℕ) :
    allowances (Budget.slots tr a) later = seenAllowances tr a later := by
  induction tr generalizing a later with
  | tip n => simp [Budget.slots,allowances,seenAllowances,SlotRow.profile,Budget.slotsProfile,Budget.profile,Budget.empty]
  | join b n l r ihl ihr =>
    rw [Budget.slots,allowances_append,allowances_append,Budget.slotsProfile_one]
    simp only [SlotRow.profile,if_false,Bool.false_eq_true,Budget.record]
    rw [Budget.profile_slots,right_side,ihl,ihr,seenAllowances]
    simp [allowances,Budget.slotsProfile,Budget.empty,SlotRow.profile,Budget.record]

theorem root_allowances : allowances topSlots 0 = rootSeenAllowances := by
  rw [Budget.topSlots,allowances_append,Budget.profile_slots,right_side,allowances_at_tree,allowances_at_tree]
  simp [rootSeenAllowances]

private theorem allowances_total (rows : List SlotRow) (later : ℕ) (counts : ℕ → ℕ) :
    countSum (allowances rows later) counts = (rows.map (fun r => counts r.tree)).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [countSum,allowances,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]

theorem root_count_sum (counts : ℕ → ℕ) : countSum rootSeenAllowances counts = BatchBudget.totalCount counts := by
  rw [← root_allowances,allowances_total,BatchBudget.totalCount]

private theorem allowances_spent (rows : List SlotRow) (later : ℕ) (counts : ℕ → ℕ) :
    ((allowances rows later).map (fun r => seenRowSpent r (counts r.tree))).sum =
      BatchBudget.seenDebit counts rows + ((rows.map (fun r => counts r.tree)).sum)*later := by
  induction rows with
  | nil => simp [allowances,BatchBudget.seenDebit]
  | cons r rs ih =>
    simp only [allowances,List.map_cons,List.sum_cons]
    rw [ih]
    simp only [seenRowSpent,BatchBudget.seenDebit,BatchBudget.rowDebit,Nat.add_mul,Nat.mul_add]
    omega

theorem root_seen_debit (counts : ℕ → ℕ) : Queue.Plan.seenDebit rootSeenAllowances counts =
    5*tri (BatchBudget.totalCount counts)+BatchBudget.seenDebit counts topSlots := by
  rw [Queue.Plan.seenDebit,root_count_sum,← root_allowances,allowances_spent,Nat.mul_zero,Nat.add_zero]

private theorem allowance_bounds {rows : List SlotRow} {later : ℕ} {counts : ℕ → ℕ}
    (h : ∀ r ∈ rows, counts r.tree ≤ r.profile.values) :
    ∀ a ∈ allowances rows later, counts a.tree ≤ a.capacity := by
  induction rows with
  | nil => simp [allowances]
  | cons r rs ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · exact h r List.mem_cons_self
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) a ht

private theorem value_capacity (r : SlotRow) : r.cap ≤ r.profile.values := by
  cases h : r.tip with
  | false =>
    simp only [SlotRow.profile,h,Bool.false_eq_true,if_false,Budget.record]
    omega
  | true => simp [SlotRow.profile,h,Budget.profile]

theorem root_remaining_add {counts : ℕ → ℕ} (h : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) :
    seenRemaining rootSeenAllowances counts+Queue.Plan.seenDebit rootSeenAllowances counts = Budget.seenBudget Budget.top := by
  have ha := allowance_bounds (later:=0) h
  rw [root_allowances] at ha
  have hf := Queue.Plan.seenLedger_fits ha
  unfold seenRemaining
  rw [Queue.Plan.root_seen_allocation] at hf ⊢
  omega

private theorem share_top : Budget.share Budget.empty Budget.top Budget.empty =
    11*Budget.top.localSeen+Budget.top.later+Budget.mapBudget Budget.top+95*Budget.top.products+8000*Budget.top.values := by
  simp [Budget.share,Budget.empty,Budget.cross,Budget.Tags.total]

/-- The lazy seen ledger and fallback pay for exactly the same remaining
allocations. The overlap is precisely the reserved 5500 cycles per slot. -/
theorem fallback_identity {counts : ℕ → ℕ} (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) :
    BatchBudget.need [] topSlots counts + 5500*Budget.top.values =
      seenRemaining rootSeenAllowances counts + Budget.mapBudget Budget.top +
        95*Budget.top.products + 8000*Budget.top.values := by
  have hn := BatchBudget.need_eq [] topSlots counts hc
  have hs := BatchBudget.remaining_share_eq [] topSlots counts hc
  change BatchBudget.remainingShare [] topSlots counts+5500*(slotsProfile topSlots).values+
    BatchBudget.seenDebit counts topSlots = Budget.share Budget.empty (slotsProfile topSlots) Budget.empty at hs
  rw [Budget.top_slots_profile,share_top] at hs
  have hr := root_remaining_add hc
  rw [root_seen_debit] at hr
  unfold Budget.seenBudget at hr
  omega

theorem fallback_identity_lazy {counts : ℕ → ℕ} (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.cap) :
    BatchBudget.need [] topSlots counts + 5500*Budget.top.values =
      seenRemaining rootSeenAllowances counts + Budget.mapBudget Budget.top +
        95*Budget.top.products + 8000*Budget.top.values :=
  fallback_identity (fun r hr => (hc r hr).trans (value_capacity r))

/-- After both child batches, the real root comparison loop and epilogue
fit the reserve at the two subtree capacities. -/
theorem root_scan_bound {n m : ℕ} (hl : n ≤ (subTree 0).cap) (hr : m ≤ (subTree 1).cap) :
    26+BatchRoot.scanCost n m ≤ 32*Queue.Plan.rootPairs+45 := by
  have hr' : 60 ≤ 14*(subTree 1).cap := by decide
  have hfactor : 18*m+60 ≤ 32*(subTree 1).cap := by omega
  have hm := Nat.mul_le_mul hfactor hl
  unfold BatchRoot.scanCost Queue.Plan.rootPairs
  rw [Nat.mul_assoc] at hm
  rw [Nat.mul_comm (subTree 1).cap] at hm
  omega

/-- Root Batch setup is 31 cycles before the left child and three before
the right child. The final native scan includes the common return. -/
def rootBatchReserve : ℕ := 32*Queue.Plan.rootPairs+79

theorem root_batch_bound {n m : ℕ} (hl : n ≤ (subTree 0).cap) (hr : m ≤ (subTree 1).cap) :
    31+3+26+BatchRoot.scanCost n m ≤ rootBatchReserve := by
  have h := root_scan_bound hl hr
  unfold rootBatchReserve
  omega

/-- The unused ordinary allowance covers the lazy-vs-fallback comparison
overlap even if every row has used its maximum comparison allocation. -/
theorem comparison_overlap_margin : 23*Budget.top.products+31454452 ≤ 2000*Budget.top.values := by
  obtain ⟨hv,_,_,_,_,_,hp,_,_⟩ := Budget.top_numbers
  rw [hv,hp]

theorem fallback_funded {counts : ℕ → ℕ} {overhead : ℕ}
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) (hfee : overhead ≤ 31454452) :
    BatchBudget.need [] topSlots counts + 3500*Budget.top.values + (32*Queue.Plan.rootPairs+overhead) ≤
      seenRemaining rootSeenAllowances counts+Budget.mapBudget Budget.top+8000*Budget.top.values+
        Queue.Plan.fallbackComparisons := by
  have h := fallback_identity hc
  have hm := comparison_overlap_margin
  unfold Queue.Plan.fallbackComparisons
  omega

/-- The same inequality expressed in the original traversal budget, after
charging all lazy comparisons and the actual spent seen ledger. -/
theorem traversal_funded {counts : ℕ → ℕ} {overhead : ℕ}
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.cap) (hfee : overhead ≤ 31454452) :
    BatchBudget.need [] topSlots counts + 3500*Budget.top.values + (32*Queue.Plan.rootPairs+overhead) ≤
      Budget.traversal - 23*(Queue.Plan.rootPairs+Budget.top.products) - Queue.Plan.seenDebit rootSeenAllowances counts := by
  have hc' : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values := fun r hr => (hc r hr).trans (value_capacity r)
  have hf := fallback_funded hc' hfee
  have hs := root_remaining_add hc'
  have hT := Queue.Plan.root_budget_total
  unfold Queue.Plan.rootBudget Queue.Plan.Residual.total at hT
  rw [Queue.Plan.root_seen_initial] at hT
  change 23*(Queue.Plan.rootPairs+Budget.top.products) + Budget.seenBudget Budget.top +
    Budget.mapBudget Budget.top + 8000*Budget.top.values + Queue.Plan.fallbackComparisons = Budget.traversal at hT
  omega

theorem traversal_after_lazy {counts : ℕ → ℕ} {ordinary : ℕ}
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.cap) (ho : ordinary ≤ 3500*Budget.top.values) :
    BatchBudget.need [] topSlots counts+rootBatchReserve ≤
      Budget.traversal - 23*(Queue.Plan.rootPairs+Budget.top.products) -
        Queue.Plan.seenDebit rootSeenAllowances counts - ordinary := by
  have hf := traversal_funded hc (show 79 ≤ 31454452 by decide)
  unfold rootBatchReserve
  omega

/-- At the native fill entry, the root prologue and its own comparison
reserve have already been assigned. The extra reserve alone still funds
the fallback after worst-case descendant comparisons. -/
theorem extra_after_lazy {counts : ℕ → ℕ} {ordinary : ℕ}
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.cap) (ho : ordinary ≤ 3500*Budget.top.values) :
    BatchBudget.need [] topSlots counts+rootBatchReserve ≤
      Queue.Plan.rootExtraBudget - 23*Budget.top.products -
        Queue.Plan.seenDebit rootSeenAllowances counts - ordinary := by
  have hf := traversal_funded hc (show 112 ≤ 31454452 by decide)
  have hp := Queue.Plan.root_extra_fee.2
  change 33+23*Queue.Plan.rootPairs+Queue.Plan.rootExtraBudget = Budget.traversal at hp
  unfold rootBatchReserve
  omega

/-- Saving any comparisons during lazy search only increases the credit
available at the fallback handoff. -/
theorem traversal_after_actual_lazy {counts : ℕ → ℕ} {ordinary comparisons : ℕ}
    (hc : ∀ r ∈ topSlots, counts r.tree ≤ r.cap) (ho : ordinary ≤ 3500*Budget.top.values)
    (hm : comparisons ≤ 23*(Queue.Plan.rootPairs+Budget.top.products)) :
    BatchBudget.need [] topSlots counts+rootBatchReserve ≤
      Budget.traversal - comparisons - Queue.Plan.seenDebit rootSeenAllowances counts - ordinary := by
  have hf := traversal_after_lazy hc ho
  omega

end RootCredit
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
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

/-- Interface for memory outside the part of the tree already visited.
References to an earlier child are stable even across a redirected hit. -/
structure Suffix (s u : MachineState) (counts after : ℕ → ℕ) (cursor : ℕ)
    (todo : List SlotRow) : Prop where
  countsEq : ∀ r ∈ todo, counts r.tree = after r.tree
  rows : ∀ r ∈ todo, ∀ k, k < 14 → u.getMem (rowAddr r.tree k) = s.getMem (rowAddr r.tree k)
  values : ∀ i, Protected topSlots (fun q => counts q.tree) cursor i → i < 160000 →
    value u i = value s i
  children : ∀ r ∈ todo, ∀ i, r.Contains (counts r.tree) i → ∀ b,
    Pairs.child u i b = Pairs.child s i b
  keep : ∀ r ∈ todo, ∀ i, r.Contains (counts r.tree) i →
    u.getByte (Seen.flag i) = s.getByte (Seen.flag i)

theorem Suffix.restrict {s u : MachineState} {counts after : ℕ → ℕ} {cursor : ℕ}
    {todo rs : List SlotRow} (h : Suffix s u counts after cursor todo) (incl : rs ⊆ todo) :
    Suffix s u counts after cursor rs :=
  ⟨fun _ hr => h.countsEq _ (incl hr),fun _ hr => h.rows _ (incl hr),h.values,
    fun _ hr => h.children _ (incl hr),fun _ hr => h.keep _ (incl hr)⟩

structure Waiting (s : MachineState) (counts : ℕ → ℕ) (r : SlotRow) (st : St) : Prop where
  length : counts r.tree = (Replay.seen st).length
  first : s.getMem (rowAddr r.tree 10) = 0
  clean : s.getMem (rowAddr r.tree 11) = 0
  values : RecordPrefix s r.lo (Replay.seen st)
  keep : ∀ j (hj : j < (Replay.seen st).length), Batch.keepId s (r.lo+j) ↔
    (Replay.seen st).count (Replay.seen st)[j] = 1
  keys : ∀ m l u X Y q, st = .join m l u X Y q → r.tip = false ∧ Content s r.lo m

theorem Waiting.move {s u : MachineState} {counts after : ℕ → ℕ} {cursor : ℕ}
    {todo : List SlotRow} {r : SlotRow} {st : St} (old : Store s counts cursor)
    (stable : Suffix s u counts after cursor todo)
    (member : r ∈ topSlots) (hr : r ∈ todo) (h : Waiting s counts r st) :
    Waiting u after r st := by
  have slot (j : ℕ) (hj : j < (Replay.seen st).length) : r.Contains (counts r.tree) (r.lo+j) :=
    ⟨by omega,by rw [h.length];omega⟩
  have live (j : ℕ) (hj : j < (Replay.seen st).length) :
      Used topSlots (fun r => counts r.tree) (r.lo+j) := ⟨r,member,slot j hj⟩
  refine ⟨(stable.countsEq r hr).symm.trans h.length,
    (stable.rows r hr _ (by decide)).trans h.first,
    (stable.rows r hr _ (by decide)).trans h.clean,?_,?_,?_⟩
  · intro j hj
    have mem := live j hj
    exact ⟨(stable.values _ (.inr mem) (old.seen.bounded _ mem).2).trans (h.values j hj).1,
      (h.values j hj).2⟩
  · intro j hj
    rw [Batch.keepId,stable.keep r hr _ (slot j hj)]
    exact h.keep j hj
  · intro m l v X Y q eq
    obtain ⟨nt,content⟩ := h.keys m l v X Y q eq
    have eqLen : m.length = (Replay.seen st).length := by rw [eq,Replay.seen,List.length_map]
    refine ⟨nt,?_,?_⟩
    · intro j hj
      have span := slot j (by omega)
      have step (b : Bool) : value u (Pairs.child u (r.lo+j) b) = value s (Pairs.child s (r.lo+j) b) := by
        obtain ⟨low,safe⟩ := old.children r member nt _ span b
        have bound := (old.seen.bounded _ (live j (by omega))).2
        rw [stable.children r hr _ span b,stable.values _ safe (by omega)]
      exact (show Pairs.pairAt u (r.lo+j) = Pairs.pairAt s (r.lo+j) from
        Prod.ext (step false) (step true)).trans (content.pair j hj)
    · intro j hj b
      rw [stable.children r hr _ (slot j (by omega)) b]
      exact content.prior j hj b


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

def Inputs (s : MachineState) (counts : ℕ → ℕ) : Tr → Init.Args → St → Prop
  | .tip n,a,st => Waiting s counts (slotOf (.tip n) a) st
  | .join b n l r,a,.join m u v X Y q =>
    Waiting s counts (slotOf (.join b n l r) a) (.join m u v X Y q) ∧
    Inputs s counts l (Init.left a b) u ∧ Inputs s counts r (Init.right a b l) v
  | _,_,_ => False

theorem slots_at_tip {a : Init.Args} {n : ℕ} (ha : 1 < a.t) :
    Budget.slots (.tip n) a = [slotOf (.tip n) a] := by
  simp [Budget.slots,slotOf,Init.base,show a.t ≠ 1 by omega]

theorem slots_at_join {a : Init.Args} {b n : ℕ} {l r : Tr} (ha : 1 < a.t) :
    Budget.slots (.join b n l r) a = Budget.slots l (Init.left a b) ++
      Budget.slots r (Init.right a b l) ++ [slotOf (.join b n l r) a] := by
  simp [Budget.slots,slotOf,Init.base,show a.t ≠ 1 by omega]

theorem Inputs.move {s u : MachineState} {counts after : ℕ → ℕ} {cursor : ℕ}
    {todo : List SlotRow} {a : Init.Args} {tr : Tr} {st : St}
    (old : Store s counts cursor) (stable : Suffix s u counts after cursor todo)
    (member : todo ⊆ topSlots) (ha : 1 < a.t) (sub : Budget.slots tr a ⊆ todo)
    (h : Inputs s counts tr a st) : Inputs u after tr a st := by
  induction tr generalizing a st with
  | tip n =>
    rw [slots_at_tip ha] at sub
    have m := sub List.mem_cons_self
    rw [Inputs] at h ⊢
    exact h.move old stable (member m) m
  | join b n l r il ir =>
    rw [slots_at_join ha] at sub
    cases st with
    | tip => simp [Inputs] at h
    | join m l' r' X Y q =>
      rw [Inputs] at h ⊢
      have last := sub (List.mem_append_right _ List.mem_cons_self)
      refine ⟨h.1.move old stable (member last) last,il ?_ ?_ h.2.1,ir ?_ ?_ h.2.2⟩
      · change 1 < 2*a.t;omega
      · exact fun _ hr => sub (List.mem_append_left _ (List.mem_append_left _ hr))
      · change 1 < 2*a.t+1;omega
      · exact fun _ hr => sub (List.mem_append_left _ (List.mem_append_right _ hr))

theorem Progress.stack {s u : MachineState} {counts : ℕ → ℕ} {lo hi floor : ℕ} {xs : List Leaf}
    (h : Progress s counts floor xs) (mem : Stable s u lo hi)
    (space : 8609064 ≤ lo) (limit : hi ≤ 16776888) :
    Progress u counts floor xs := by
  have row (q j : ℕ) (hq : q < 1024) (hj : j < 14) :
      u.getMem (rowAddr q j) = s.getMem (rowAddr q j) :=
    mem _ (.inl (by rw [row_nat hq hj];omega))
  have rows (tr : Tr) (a : Init.Args) (layout : Init.layout tr a = true)
      (start : RuntimeForest s counts tr a) : RuntimeForest u counts tr a := by
    have node (sub : Tr) (t : Init.Args) (ht : t.t < 1024)
        (r : Queue.World.NodeRows s sub t (counts t.t)) : Queue.World.NodeRows u sub t (counts t.t) :=
      ⟨fun j hj span => (row _ _ ht hj).trans (r.header _ hj span),
        (row _ _ ht (by decide)).trans r.countWord⟩
    induction tr generalizing a with
    | tip => exact node _ _ (Init.Args.tree (Init.layout_tip.mp layout).1) start
    | join b n l r il ir =>
      obtain ⟨ha,_,_,_,ll,rr⟩ := Init.layout_join.mp layout
      exact ⟨node _ _ (Init.Args.tree ha) start.1,il _ ll start.2.1,ir _ rr start.2.2⟩
  refine ⟨rows _ _ Init.top_layout h.forest,h.family.static (fun q _ hq => mem q (.inl (by omega))),
    ⟨⟨h.environment.leaves.len,?_⟩,?_,(mem 16776888 (.inr limit)).trans h.environment.deep⟩,
    h.bounds,h.tip_bound⟩
  · intro i hi
    rw [leafWords,mem _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      mem _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact h.environment.leaves.data i hi
  · rw [MachineState.getByte,mem _ (Or.inl (by change 82048 < lo;omega))]
    exact h.environment.level



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

theorem slot_tree_bound {q : SlotRow} (h : q ∈ topSlots) : q.tree < 1024 := by
  have allRows (tr : Tr) (a : Init.Args) (hl : Init.layout tr a = true) :
      ∀ r ∈ Queue.World.recordRanges tr a, r.tree < 1024 := by
    induction tr generalizing a with
    | tip n =>
      have nt := (Init.layout_tip.mp hl).2.2.2
      intro r hr
      rw [Queue.World.recordRanges,if_neg nt,List.mem_singleton] at hr
      subst r
      exact Init.Args.tree (Init.layout_tip.mp hl).1
    | join b n l r il ir =>
      obtain ⟨ok,_,_,_,ll,rr⟩ := Init.layout_join.mp hl
      intro q hq
      rw [Queue.World.recordRanges] at hq
      rcases List.mem_append.mp hq with both | here
      · rcases List.mem_append.mp both with left | right
        · exact il _ ll _ left
        · exact ir _ rr _ right
      split at here
      · contradiction
      · obtain rfl := List.mem_singleton.mp here
        exact Init.Args.tree ok
  apply allRows (treeShape 3) Init.root Init.top_layout (rangeOf q)
  rw [← ranges_of_top];exact List.mem_map_of_mem h

theorem slot_id_bound {q : SlotRow} (h : q ∈ topSlots)
    {n i : ℕ} (hn : n ≤ 2*q.cap) (hi : q.Contains n i) : i < 160000 := by
  have b := (Budget.top_slots_range h).2
  have eq : Init.nextId (.join 19 1 (subTree 0) (subTree 1)) Init.root = 103838 :=
    Init.top_sizes.2.1
  rw [eq] at b
  have := hi.2
  omega

theorem Suffix.stack {s u : MachineState} {counts : ℕ → ℕ} {lo hi cursor : ℕ}
    {todo : List SlotRow} (mem : Stable s u lo hi) (space : 8609064 ≤ lo)
    (inc : todo ⊆ topSlots) (size : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap) :
    Suffix s u counts counts cursor todo := by
  have mem' : Untouched s u := fun q _ l => mem q (.inl (by omega))
  refine ⟨fun _ _ => rfl,?_,fun i _ hi => mem'.shield.value_eq i hi,?_,
    fun q hq i span => mem'.shield.byte (slot_id_bound (inc hq) (size _ (inc hq)) span)⟩
  · intro q hq k hk
    have := slot_tree_bound (inc hq)
    exact mem _ (.inl (by rw [row_nat (slot_tree_bound (inc hq)) hk];omega))
  · intro q hq i span b
    have ht := slot_id_bound (inc hq) (size _ (inc hq)) span
    rw [Pairs.child,MachineState.getWord32,mem]
    · rfl
    left;rw [child_align ht b];omega

theorem Frame.stack_only {s u : MachineState} {changed : ℕ → Prop} {a b m sp p q : ℕ}
    (mem : Stable s u p q) (space : 8609064 ≤ p) (top : q ≤ sp) (arr : m ≤ 86000) :
    Frame s u changed a b m sp := by
  have mem' := (show Untouched s u from fun d _ l => mem d (.inl (by omega))).shield
  refine ⟨fun d l => mem _ (.inl (by omega)),fun d h => mem d (.inr (by omega)),
    fun t k ht hk _ => mem _ (.inl (by rw [row_nat ht hk];omega)),?_,
    fun i hi _ => mem'.value_eq i hi,?_,fun i hi _ => mem'.byte hi⟩
  · rintro d j (rfl|rfl) hj
    · exact mem.read32 firstRoom (by omega) (.inl (by unfold firstBase;omega))
    exact mem.read32 cleanRoom (by omega) (.inl (by unfold cleanBase;omega))
  · intro i hi _ side
    rw [Pairs.child,MachineState.getWord32,mem]
    · rfl
    left;rw [child_align hi side];omega

theorem next_id {a : Init.Args} {tr : Tr} (hne : a.t ≠ 1) :
    Init.nextId tr a = Init.base tr a+2*tr.cap := by
  rw [Init.nextId,Init.base,if_neg hne,if_neg hne,Init.before]
  cases tr <;> simp only [Tr.cap,Init.values] <;> omega



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

structure Slice (tr : Tr) (a : Init.Args) (pre post : List SlotRow) : Prop where
  nonroot : 1 < a.t
  listing : pre ++ Budget.slots tr a ++ post = topSlots

theorem Slice.after {tr : Tr} {a : Init.Args} {pre post : List SlotRow}
    (h : Slice tr a pre post) {q : SlotRow} (hq : q ∈ post) :
    Init.nextId tr a ≤ q.lo ∧ ¬ touched tr a q.tree := by
  have order := Budget.top_slots_order
  rw [← h.listing] at order
  have own := (List.pairwise_append.mp order).2.2
  have later (p : SlotRow) (hp : p ∈ Budget.slots tr a) :
      p.lo+2*p.cap ≤ q.lo := own p (List.mem_append_right _ hp) q hq
  have ne := h.nonroot.ne'
  obtain ⟨p,hp,_,base,cap⟩ := Budget.slots_last (tr:=tr) ne
  constructor
  · rw [next_id ne,← base,← cap]
    exact later _ hp
  · rintro ⟨r,hr,eq⟩
    have qr : q ∈ topSlots := h.listing ▸ List.mem_append_right _ hq
    have rr : r ∈ topSlots := h.listing ▸ List.mem_append_left _ (List.mem_append_right _ hr)
    have he := top_row_unique rr qr eq
    subst r
    have := later q hr
    have := BatchBudget.top_cap_pos qr
    omega

theorem Delivered.suffix {tr : Tr} {a : Init.Args} {pre post : List SlotRow}
    {xs : List Leaf} {arg : St} {counts after : ℕ → ℕ} {s u : MachineState} {out : Batch.Cache.Output}
    (h : Delivered tr a xs arg counts after s u out) (part : Slice tr a pre post)
    (init : Progress s counts a.tid xs) :
    Suffix s u counts after a.tid post := by
  have top (r : SlotRow) (hr : r ∈ post) : r ∈ topSlots :=
    part.listing ▸ List.mem_append_right _ hr
  have bound (r : SlotRow) (hr : r ∈ post) (i : ℕ) (span : r.Contains (counts r.tree) i) :
      i < 160000 := slot_id_bound (top r hr) (init.bounds _ (top r hr)) span
  refine ⟨fun _ hq => (h.kept _ (part.after hq).2).symm,
    fun r hr j hj => h.frame.rows r.tree j (slot_tree_bound (top r hr)) hj (part.after hr).2,
    ?_,?_,?_⟩
  · intro i hi lim
    rcases hi with low|live
    · exact h.frame.values i lim (.inl low)
    exact h.retained _ live
  · intro q hq i span
    exact h.frame.children i (bound q hq _ span) (.inr ((part.after hq).1.trans span.1))
  · intro q hq i span
    exact h.frame.flags i (bound q hq _ span) (.inr ((part.after hq).1.trans span.1))

theorem slice_in {tr : Tr} {a : Init.Args} {pre post : List SlotRow}
    (h : Slice tr a pre post) : Budget.slots tr a ++ post ⊆ topSlots := by
  rw [← h.listing,List.append_assoc]
  exact List.subset_append_right _ _


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

structure Called (s : MachineState) (a : Init.Args) : Prop where
  pc : s.pc = 0x2308
  arg : s.getReg .x10 = word a.t
  link : Batch.Link (s.getReg .x1)
  lower : 8609352 + 128*a.k ≤ (s.getReg .x2).toNat
  upper : (s.getReg .x2).toNat ≤ 16776888
  aligned : (s.getReg .x2).toNat % 8 = 0

def StillLazy (counts : ℕ → ℕ) (rs : List SlotRow) :=
  ∀ q ∈ rs, counts q.tree ≤ q.cap

structure Task (tr : Tr) (a : Init.Args) (pre post : List SlotRow) (xs : List Leaf)
    (arg : St) (counts : ℕ → ℕ) (s : MachineState) (d keep : ℕ) : Prop where
  site : SubtreeAt (treeShape 3) Init.root tr a
  part : Slice tr a pre post
  start : Called s a
  well : Replay.Well tr false arg
  progress : Progress s counts a.tid xs
  waiting : Inputs s counts tr a arg
  lazyCap : StillLazy counts (Budget.slots tr a ++ post)
  paid : Remainder pre (Budget.slots tr a ++ post) counts keep ≤ d

def Done (tr : Tr) (a : Init.Args) (pre post : List SlotRow) (xs : List Leaf)
    (arg : St) (counts : ℕ → ℕ) (s : MachineState) (keep : ℕ)
    (u : MachineState) (out : Batch.Cache.Output) (k : ℕ) :=
  ∃ after, Delivered tr a xs arg counts after s u out ∧
    Remainder (pre++Budget.slots tr a) post after keep ≤ k

def Executes (tr : Tr) :=
  ∀ a pre post xs arg counts s d keep, Task tr a pre post xs arg counts s d keep →
    Reserves keygenImage s (S2769.batchM (ctx xs) tr a.k a.i arg) d
      (Done tr a pre post xs arg counts s keep)

def splitAtRow (pre : List SlotRow) (row : SlotRow) (post : List SlotRow) (counts : ℕ → ℕ)
    (order : pre++row::post = topSlots) (past : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap)
    (future : StillLazy counts (row::post)) : Cut :=
  ⟨pre,row,post,fun r => counts r.tree,by rw [order];exact Budget.top_slots_order,
    fun r hr => past _ (by rw [← order];exact List.mem_append_left _ hr),
    fun r hr => future _ (List.mem_cons_of_mem _ hr),future _ List.mem_cons_self⟩



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

def midpoint (tr : Tr) (a : Init.Args) := Init.base tr a/2

structure BaseCall (tr : Tr) (a : Init.Args) (e : MachineState) (p : Word) : Prop where
  called : Called e a
  layout : Init.layout tr a = true
  site : SubtreeAt (treeShape 3) Init.root tr a
  branch : 1 < a.t
  stack : room p 16
  sp : e.getReg .x2 = cell p 16

theorem BaseCall.low {tr : Tr} {a : Init.Args} {e : MachineState} {p : Word}
    (h : BaseCall tr a e p) : 8609224 ≤ p.toNat := by
  have lower := h.called.lower
  rw [h.sp,cell_nat h.stack le_rfl] at lower
  omega

theorem BaseCall.high {tr : Tr} {a : Init.Args} {e : MachineState} {p : Word}
    (h : BaseCall tr a e p) : p.toNat+128 ≤ 16776888 := by
  have upper := h.called.upper
  rw [h.sp,cell_nat h.stack le_rfl] at upper
  exact upper

theorem BaseCall.bound {tr : Tr} {a : Init.Args} {e : MachineState} {p : Word}
    (h : BaseCall tr a e p) :
    0 < Init.base tr a ∧ Init.base tr a + 2*tr.cap ≤ 103838 := by
  have mem := slot_of_subtree h.site h.branch.ne'
  obtain ⟨l,r⟩ := Budget.top_slots_range mem
  rw [slotOf_base] at l
  rw [slotOf_base,slotOf_cap] at r
  have he : Init.nextId (.join 19 1 (subTree 0) (subTree 1)) Init.root = 103838 :=
    Init.top_sizes.2.1
  rw [he] at r
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < Init.root.tid) l,r⟩

theorem BaseCall.child {tr : Tr} {a child : Init.Args} {e u : MachineState} {p link : Word}
    (h : BaseCall tr a e p) (step : child.k+1 = a.k) (sp : u.getReg .x2 = p)
    (call : Batch.Call u child.t link) (ref : Batch.Link link) : Called u child := by
  have lower := h.called.lower
  rw [h.sp,cell_nat h.stack le_rfl] at lower
  have := h.high
  exact ⟨call.pc,call.tree,by rw [call.link];exact ref,by rw [sp];omega,
    by rw [sp];omega,by rw [sp];exact h.stack.2⟩

structure Suspended (tr : Tr) (a : Init.Args) (e u : MachineState) (p : Word) : Prop where
  sp : u.getReg .x2 = p
  fp : u.getReg .x8 = cell p 16
  tree : u.getReg .x9 = word a.t
  right : u.getReg .x18 = word (2*a.t+1)
  row : u.getReg .x19 = rowAddr a.t 0
  start : u.getReg .x22 = 1246360
  saved : Batch.Saved e u p
  mid : u.getMem (cell p 2) = word (midpoint tr a)

theorem Suspended.back {tr : Tr} {a : Init.Args} {e s u : MachineState} {p : Word}
    (h : Suspended tr a e s p) (stack : room p 16)
    (ret : Batch.Returned s u) (keep : Queue.KeepsAbove (s.getReg .x2).toNat s u) :
    Suspended tr a e u p := by
  rw [h.sp] at keep
  exact ⟨ret.sp.trans h.sp,(ret.saved _ (by decide)).trans h.fp,(ret.saved _ (by decide)).trans h.tree,
    (ret.saved _ (by decide)).trans h.right,(ret.saved _ (by decide)).trans h.row,
    (ret.saved _ (by decide)).trans h.start,h.saved.move stack (fun q hq => keep q (by omega)),
    (keep _ (by rw [cell_nat stack (by decide)];omega)).trans h.mid⟩

theorem Suspended.right_call {tr : Tr} {a : Init.Args} {e s : MachineState} {p : Word}
    (h : Suspended tr a e s p) (pc : s.pc = 0x2384) :
    ∃ u, Steps keygenImage s 3 3 u ∧ Batch.Call u (2*a.t+1) 0x2390 ∧
      u.mem = s.mem ∧ Suspended tr a e u p := by
  obtain ⟨u,st,call,reg,mem⟩ := Batch.right_steps pc h.right
  refine ⟨u,st,call,mem,(reg _ (by decide)).trans h.sp,(reg _ (by decide)).trans h.fp,
    (reg _ (by decide)).trans h.tree,(reg _ (by decide)).trans h.right,
    (reg _ (by decide)).trans h.row,(reg _ (by decide)).trans h.start,?_,(congrFun mem _).trans h.mid⟩
  exact fun j l u => (congrFun mem _).trans (h.saved j l u)

theorem half_word {lo : ℕ} (h : lo ≤ 103838) : word lo >>> 1 = word (lo/2) := by
  simp only [word,BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : lo < 2^64),Nat.mod_eq_of_lt (by omega : lo/2 < 2^64),Nat.shiftRight_eq_div_pow]


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

theorem base_call {tr : Tr} {a : Init.Args} {e : MachineState}
    (site : SubtreeAt (treeShape 3) Init.root tr a) (branch : 1 < a.t) (call : Called e a) :
    ∃ p, BaseCall tr a e p := by
  have lower := call.lower
  obtain ⟨frame,eq⟩ := BatchTip.stack_of_sp (by omega) call.upper call.aligned
  exact ⟨_,call,BatchTip.layout_of_subtree site Init.top_layout,site,branch,frame.batch,eq.symm⟩

theorem launch {a : Init.Args} {e : MachineState} {p : Word} {b n : ℕ} {l r : Tr}
    {counts : ℕ → ℕ} {xs : List Leaf}
    (h : BaseCall (.join b n l r) a e p) (world : Progress e counts a.tid xs) :
    ∃ u, Steps keygenImage e 31 31 u ∧ Suspended (.join b n l r) a e u p ∧
      Batch.Call u (2*a.t) 0x2384 ∧ Stable e u (p.toNat+16) (p.toNat+128) := by
  have ht := Init.Args.tree (Init.layout_join.mp h.layout).1
  have bound := h.bound
  have hl := h.low
  have row := BatchTip.rows_of_subtree h.site world.forest
  have kind : e.getMem (rowAddr a.t 4) = 0 := by
    rw [row.header _ (by decide) (.inl (by decide)),Init.header,
      if_neg (by simp [(Init.layout_join.mp h.layout).2.1])];rfl
  have mid : Batch.mid e a.t = word (midpoint (.join b n l r) a) := by
    rw [Batch.mid,row.header _ (by decide) (.inl (by decide)),Init.header,half_word (by omega)]
    rfl
  obtain ⟨v,st,pc,sp,fp,tree,rw0,table,mi,save,mem,_⟩ :=
    Batch.enter_steps h.called.pc h.called.arg ht h.sp h.stack (by omega)
  rw [kind,if_pos (by rfl : (0 : Word) = 0#64)] at pc
  obtain ⟨u,st',call,right,ms,regs⟩ := Batch.left_steps pc fp tree h.stack
  have keep (q : Word) (hq : q.toNat ≠ p.toNat+16) : u.getMem q = v.getMem q := by
    exact (congrFun ms q).trans (MachineState.getMem_setMem_ne
      (by rw [ne_eq,BitVec.toNat_eq,cell_nat h.stack (by decide)];exact hq))
  have prior : Batch.Saved e u p := save.move h.stack (fun q hq => keep _ (by omega))
  have middle : u.getMem (cell p 2) = word (midpoint (.join b n l r) a) := by
    rw [MachineState.getMem,ms]
    exact (MachineState.getMem_setMem_eq).trans (mi.trans mid)
  exact ⟨u,st.trans st',⟨(regs _ (by decide)).trans sp,(regs _ (by decide)).trans fp,
    (regs _ (by decide)).trans tree,right,(regs _ (by decide)).trans rw0,(regs _ (by decide)).trans table,
    prior,middle⟩,call,fun q hq => (keep q (by omega)).trans (mem q (by omega))⟩

theorem nested {tr sub inner : Tr} {a b c : Init.Args}
    (h : SubtreeAt tr a sub b) (g : SubtreeAt sub b inner c) : SubtreeAt tr a inner c := by
  induction h with
  | here => exact g
  | left _ ih => exact .left (ih g)
  | right _ ih => exact .right (ih g)

theorem base_left (a : Init.Args) (b : ℕ) (l : Tr) (h : 1 < a.t) :
    Init.nextId l (Init.left a b) = (Init.right a b l).tid := by
  rw [Init.nextId,if_neg (by change 2*a.t ≠ 1;omega)];rfl

theorem base_right (a : Init.Args) (b n : ℕ) (l r : Tr) (h : 1 < a.t) :
    Init.nextId r (Init.right a b l) = Init.base (.join b n l r) a := by
  rw [Init.nextId,if_neg (by change 2*a.t+1 ≠ 1;omega),Init.base,if_neg h.ne',Init.before]
  simp only [Init.right,Init.values,Tr.cap]
  omega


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
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

/-- The entry instructions from all ancestors on the current left spine
are paid by its first tip. This also accounts for right-call dispatch. -/
def Prepaid (tr : Tr) :=
  ∀ a pre post xs arg counts s d keep debt,
    Task tr a pre post xs arg counts s d keep → debt + 31*a.k ≤ 310 →
    debt ≤ d ∧ Reserves keygenImage s (S2769.batchM (ctx xs) tr a.k a.i arg) (d-debt)
      (Done tr a pre post xs arg counts s keep)

theorem Prepaid.executes {tr : Tr} (h : Prepaid tr) : Executes tr := by
  intro a pre post xs arg counts s d keep t
  have l := BatchTip.layout_of_subtree t.site Init.top_layout
  have ok : a.ok = true := by
    cases tr with
    | tip => exact (Init.layout_tip.mp l).1
    | join => exact (Init.layout_join.mp l).1
  have := (Init.ok_iff.mp ok).2.2.2.1
  exact (h _ _ _ _ _ _ _ _ _ 0 t (by omega)).2

open BatchBudget
open Budget (tri Profile)

theorem prepay_tip (n : ℕ) : Prepaid (.tip n) := by
  intro a pre post xs arg counts s d keep debt h limit
  have layout := BatchTip.layout_of_subtree h.site Init.top_layout
  have eq := (Init.layout_tip.mp layout).2.2.1
  subst n
  cases arg with
  | join => have := h.well;simp [Replay.Well] at this
  | tip vs =>
    let q := tipSlot a
    have slots : Budget.slots (.tip 12) a = [q] := slots_at_tip h.part.nonroot
    have order := h.part.listing
    have future := h.lazyCap
    have funds := h.paid
    rw [slots,List.append_assoc] at order
    rw [slots] at future funds
    let x := splitAtRow pre q post counts order h.progress.bounds future
    have hx : x.rows = topSlots := order
    have start : Progress s counts (Init.base (.tip 12) a) xs := by
      rw [(tip_geometry h.site).1];exact h.progress
    have table := family_tables start.family start.bounds
    have row : Waiting s counts q (.tip vs) := h.waiting
    have small := h.start.lower
    have len : vs.length ≤ 12 := h.well
    have ready : BatchTip.Ready s a xs vs counts (Paired counts) :=
      ⟨h.site,h.start.pc,h.start.arg,h.start.link,by omega,h.start.upper,h.start.aligned,start.forest,
        row.length,len,start.environment,table,paired_used start.bounds,row.values,row.keep,row.first,row.clean⟩
    have tip : x.here.tip = true := rfl
    have fee := BatchBudget.tip_paid (d:=d) (keep:=keep) hx (counts:=counts) (fun _ _ => rfl) start.allocated tip funds
    change 512+BatchTip.charge (counts a.t) (x.schedule.other+counts a.t) x.schedule.post.lazySlots +
      successorNeed x counts 12 + keep ≤ d at fee
    refine ⟨by omega,?_⟩
    have go := BatchPlan.tip_paid (d:=d-debt) (keep:=successorNeed x counts 12 + keep)
      hx (fun _ _ => rfl) rfl start h.well ready (by omega)
    refine go.spend le_rfl ?_
    rintro u out k ⟨low,res⟩
    refine ⟨k,⟨_,res,?_⟩,le_rfl⟩
    rw [slots,low];exact le_rfl


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

structure Leg (tr : Tr) (a : Init.Args) (e : MachineState)
    (counts after : ℕ → ℕ) (s u : MachineState) : Prop where
  frame : Frame s u (touched tr a) a.tid (Init.nextId tr a) (a.tid/2) (e.getReg .x2).toNat
  kept : ∀ t, ¬ touched tr a t → after t = counts t
  grows : ∀ t, counts t ≤ after t
  retained : ∀ i, Used topSlots (fun q => counts q.tree) i → value u i = value s i

theorem Leg.trans {tr : Tr} {a : Init.Args} {e s v u : MachineState} {before counts after : ℕ → ℕ}
    (l : Leg tr a e before counts s v) (r : Leg tr a e counts after v u) :
    Leg tr a e before after s u := by
  refine ⟨l.frame.trans r.frame,fun t ne => (r.kept _ ne).trans (l.kept _ ne),
    fun t => (l.grows t).trans (r.grows t),?_⟩
  intro i hi
  refine (r.retained i ?_).trans (l.retained i hi)
  obtain ⟨q,hq,low,high⟩ := hi
  exact ⟨q,hq,low,high.trans_le (Nat.add_le_add_left (l.grows q.tree) _)⟩

theorem Leg.stack {tr : Tr} {a : Init.Args} {e s u : MachineState} {counts : ℕ → ℕ}
    {lo hi : ℕ} (mem : Stable s u lo hi) (space : 8609064 ≤ lo)
    (top : hi ≤ (e.getReg .x2).toNat) (len : a.tid ≤ 103838)
    (size : ∀ q ∈ topSlots, counts q.tree ≤ 2*q.cap) : Leg tr a e counts counts s u := by
  refine ⟨Frame.stack_only mem space top (by omega),fun _ _ => rfl,fun _ => le_rfl,?_⟩
  rintro i ⟨q,hq,span⟩
  have lim := slot_id_bound hq (size q hq) span
  have hf : Untouched s u := fun d _ low => mem d (.inl (by omega))
  exact hf.shield.value_eq i lim

theorem Delivered.leg {tr sub : Tr} {a b : Init.Args} {e s u : MachineState} {arg : St}
    {xs : List Leaf} {counts after : ℕ → ℕ} {out : Batch.Cache.Output}
    (d : Delivered sub b xs arg counts after s u out)
    (incl : Budget.slots sub b ⊆ Budget.slots tr a)
    (lo : a.tid ≤ b.tid) (hi : Init.nextId sub b ≤ Init.nextId tr a)
    (sp : (s.getReg .x2).toNat ≤ (e.getReg .x2).toNat) :
    Leg tr a e counts after s u := by
  have subTree (t : ℕ) (h : touched sub b t) : touched tr a t := by
    obtain ⟨q,hq,eq⟩ := h;exact ⟨q,incl hq,eq⟩
  exact ⟨d.frame.expand subTree lo hi (by omega) sp,
    fun t ne => d.kept _ (fun h => ne (subTree t h)),d.grows,d.retained⟩

theorem Paid.leg {x : Cut} {c : Shape} {counts : ℕ → ℕ} {xs : List Leaf}
    {e s u : MachineState} {out : Batch.Cache.Output} {keep r n : ℕ} {l right : Tr}
    {a : Init.Args} (h : Paid x c RootOwner e s u out keep r n)
    (atRow : Position x c RootOwner) (base : Init.base (.join c.bits c.cap l right) a = c.lo)
    (tree : a.t = c.t) (mid : c.mid = c.lo/2) (high : c.p.toNat ≤ (e.getReg .x2).toNat)
    (hx : x.rows = topSlots) (hc : ∀ q ∈ x.rows, x.count q = counts q.tree)
    (st : Progress (spillLeft s c) counts c.lo xs) :
    Leg (.join c.bits c.cap l right) a e counts (replaceCount counts c.t n) (spillLeft s c) u := by
  have branch := c.branch
  have ne : a.t ≠ 1 := by omega
  have next : Init.nextId (.join c.bits c.cap l right) a = c.lo+2*c.cap := by
    rw [next_id ne,base];rfl
  have low : a.tid ≤ c.lo := by rw [← base,Init.base,if_neg ne,Init.before];omega
  have active : touched (.join c.bits c.cap l right) a c.t := by
    obtain ⟨q,hq,e,_⟩ := Budget.slots_last (tr:=.join c.bits c.cap l right) ne
    exact ⟨q,hq,e.trans tree⟩
  have grow := h.grows
  rw [hc _ x.is_member,atRow.tree] at grow
  refine ⟨h.frame.expand (fun t eq => by rw [eq];exact active) low next.ge (by omega) high,?_,?_,?_⟩
  · intro t nt
    rw [replaceCount,if_neg (by intro eq;subst t;contradiction)]
  · intro t;rw [replaceCount];split
    · rename_i he;rw [he];exact grow
    exact le_rfl
  · intro i hi
    have bound := (st.family.seen.bounded i hi).2
    have mem : x.allocated i := by
      obtain ⟨q,hq,span⟩ := hi
      rw [← hx] at hq
      exact ⟨q,hq,by rw [hc _ hq];exact span⟩
    have gap := x.gap mem
    rw [atRow.lo,atRow.cap] at gap
    rcases gap with p|p
    · exact h.retained i bound p
    exact h.frame.values i bound (.inr p)


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

def tailRows (b n : ℕ) (l r : Tr) (a : Init.Args) (post : List SlotRow) :=
  slotOf (.join b n l r) a :: post

def restLeft (b n : ℕ) (l r : Tr) (a : Init.Args) (post : List SlotRow) :=
  Budget.slots r (Init.right a b l) ++ tailRows b n l r a post

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts : ℕ → ℕ} {e s : MachineState} {p : Word} {d keep : ℕ}

theorem Task.left
    (h : Task (.join b n l r) a pre post xs (.join es u v X Y q) counts e d keep)
    (base : BaseCall (.join b n l r) a e p) (wait : Suspended (.join b n l r) a e s p)
    (call : Batch.Call s (2*a.t) 0x2384) (stable : Stable e s (p.toNat+16) (p.toNat+128)) :
    Task l (Init.left a b) pre (restLeft b n l r a post) xs u counts s d keep ∧
    Waiting s counts (slotOf (.join b n l r) a) (.join es u v X Y q) ∧
    Inputs s counts r (Init.right a b l) v := by
  have k := (Init.ok_iff.mp (Init.layout_join.mp base.layout).1).2.2.1
  have br := base.branch
  have inside := slice_in h.part
  have space : 8609064 ≤ p.toNat+16 := by have := base.low;omega
  have suffix := Suffix.stack (cursor:=a.tid) stable space inside h.progress.bounds
  have arg := Inputs.move h.progress.family suffix inside br (List.subset_append_left _ _) h.waiting
  rw [Inputs] at arg
  have w := h.well
  rw [Replay.Well] at w
  have order := h.part.listing
  have paid := h.paid
  have future := h.lazyCap
  simp only [slots_at_join br,List.append_assoc,List.singleton_append] at order paid future
  refine ⟨⟨nested h.site (.left (.here _ _)),⟨by change 1 < 2*a.t;omega,?_⟩,
    base.child (by change a.k-1+1 = _;omega) wait.sp call (.inr (.inl rfl)),w.2.2.2.2.1,
    h.progress.stack stable space base.high,arg.2.1,future,paid⟩,arg.1,arg.2.2⟩
  rw [List.append_assoc];exact order

theorem StillLazy.move {counts after : ℕ → ℕ} {todo : List SlotRow} {cursor : ℕ}
    (hl : StillLazy counts todo) (h : Suffix e s counts after cursor todo) :
    StillLazy after todo := fun row hr => by rw [← h.countsEq _ hr];exact hl _ hr

end Branch


end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace RootCaller
open Init (word rowAddr row_nat)
open S2769 (Tr Half VT)
open Budget (SlotRow topSlots)
open BatchPlan (Slice Progress Store Inputs Called Executes Task Done Delivered StillLazy Crossed touched)
open Queue.World (SubtreeAt record_range_descendant)

abbrev leftTree := subTree 0
abbrev rightTree := subTree 1
abbrev leftArgs := Init.left Init.root 19
abbrev rightArgs := Init.right Init.root 19 leftTree
abbrev leftSlots := Budget.slots leftTree leftArgs
abbrev rightSlots := Budget.slots rightTree rightArgs

def finalReserve := 32*Queue.Plan.rootPairs+45

private theorem left_part : Slice leftTree leftArgs [] rightSlots := ⟨by decide,rfl⟩

private theorem right_part : Slice rightTree rightArgs leftSlots [] := ⟨by decide,by rw [List.append_nil];rfl⟩

private theorem left_site : SubtreeAt (treeShape 3) Init.root leftTree leftArgs := by
  rw [root_shape]
  exact .left (.here _ _)

private theorem right_site : SubtreeAt (treeShape 3) Init.root rightTree rightArgs := by
  rw [root_shape]
  exact .right (.here _ _)

private theorem child_boundary : Init.nextId leftTree leftArgs = rightArgs.tid := by
  rw [Init.nextId,if_neg (by decide)]
  rfl

private theorem left_midpoint : Init.base leftTree leftArgs / 2 + leftTree.cap = rightArgs.tid / 2 := by
  have h := BatchPlan.next_id (tr:=leftTree) (a:=leftArgs) (by decide)
  rw [child_boundary] at h
  omega

private theorem left_limit : Init.nextId leftTree leftArgs ≤ 160000 := by
  have h := Init.top_sizes.2.1
  rw [root_shape] at h
  rw [child_boundary]
  change 2+Init.values leftTree ≤ 160000
  change 2+(Init.values leftTree+Init.values rightTree+2-2) = 103838 at h
  omega

private theorem below_touched {tr : Tr} {a : Init.Args} {t : ℕ} (hne : 1 < a.t)
    (h : touched tr a t) : Init.Below a.t t := by
  obtain ⟨q,hq,rfl⟩ := h
  have hm : PoolBridge.rangeOf q ∈ Queue.World.recordRanges tr a := by
    rw [← PoolBridge.ranges_of_slots tr a hne]
    exact List.mem_map_of_mem hq
  exact record_range_descendant hm

private theorem left_not_root : ¬ touched leftTree leftArgs 1 := by
  intro h
  have he := (below_touched (by decide : 1 < leftArgs.t) h).le
  exact (by decide : ¬ leftArgs.t ≤ 1) he

private theorem right_not_root : ¬ touched rightTree rightArgs 1 := by
  intro h
  have he := (below_touched (by decide : 1 < rightArgs.t) h).le
  exact (by decide : ¬ rightArgs.t ≤ 1) he

private theorem right_not_left : ¬ touched rightTree rightArgs leftArgs.t := by
  intro h
  have he := (below_touched (by decide : 1 < rightArgs.t) h).le
  exact (by decide : ¬ rightArgs.t ≤ leftArgs.t) he

private theorem called_left {e u : MachineState} (h : BatchRoot.Left e u) : Called u leftArgs := by
  refine ⟨h.call.pc,h.call.tree,?_,?_,?_,?_⟩
  · rw [h.call.link]
    exact Or.inr (Or.inl rfl)
  all_goals rw [h.toCaller.frame.sp];decide

private theorem called_right {e u : MachineState} (h : BatchRoot.Caller e u) (hc : Batch.Call u 3 0x2390) :
    Called u rightArgs := by
  refine ⟨hc.pc,hc.tree,?_,?_,?_,?_⟩
  · rw [hc.link]
    exact Or.inr (Or.inr rfl)
  all_goals rw [h.frame.sp];decide

private theorem back {tr : Tr} {a : Init.Args} {xs : List Leaf} {arg : S2769.St} {counts after : ℕ → ℕ}
    {e s u : MachineState} {out : Batch.Cache.Output}
    (h : BatchRoot.Caller e s) (hd : Delivered tr a xs arg counts after s u out) : BatchRoot.Back s u := by
  refine ⟨hd.returned,?_⟩
  intro q hq
  apply hd.frame.stack
  rw [h.frame.sp]
  exact (by decide : BatchRoot.base.toNat ≤ 16776600).trans hq

structure Header (s : MachineState) : Prop where
  mask : s.getMem (rowAddr 1 1) = word (2^19-1)
  cap : s.getMem (rowAddr 1 0) = 1
  clean : s.getMem (rowAddr 1 11) = 0

private theorem initial_header {e : MachineState} {counts : ℕ → ℕ} {xs : List Leaf}
    (h : Progress e counts leftArgs.tid xs) (hc : e.getMem (rowAddr 1 11) = 0) :
    Header e ∧ e.getMem (rowAddr 1 4) = 0 := by
  have row := BatchTip.rows_of_subtree (.here (treeShape 3) Init.root) h.forest
  refine ⟨⟨?_,?_,hc⟩,?_⟩
  · exact row.header 1 (by decide) (Or.inl (by decide))
  · exact row.header 0 (by decide) (Or.inl (by decide))
  · exact row.header 4 (by decide) (Or.inl (by decide))

private theorem Header.move {s u : MachineState} (h : Header s)
    (hm : ∀ j, j < 14 → u.getMem (rowAddr 1 j) = s.getMem (rowAddr 1 j)) : Header u :=
  ⟨(hm _ (by decide)).trans h.mask,(hm _ (by decide)).trans h.cap,(hm _ (by decide)).trans h.clean⟩

structure LeftRows (s : MachineState) (out : Batch.Cache.Output) : Prop where
  rows : BatchJoin.Rows s leftArgs.t (Init.base leftTree leftArgs/2) out
  localIds : BatchPlan.WithinRow s leftArgs.t (Init.base leftTree leftArgs/2)
    (Init.base leftTree leftArgs) (Init.nextId leftTree leftArgs)
  clean : BatchPlan.CleanBound leftTree out

/-- The first subtree's clean segment and the records it references lie
strictly before the right subtree's mutable interval. -/
theorem left_list_after_right {v s u : MachineState} {L : Batch.Cache.Output}
    (h : LeftRows v L) (hm : s.mem = v.mem) (hf : Crossed rightTree rightArgs s u) :
    BatchRoot.Listed u leftArgs.t L.2 := by
  obtain ⟨ids,view⟩ := h.rows.clean
  have stableCounts {k : ℕ} (hk : k < 14) : u.getMem (rowAddr leftArgs.t k) = v.getMem (rowAddr leftArgs.t k) :=
    (hf.rows _ _ (by decide) hk right_not_left).trans (congrFun hm _)
  have len := view.len
  have hmid : Init.base leftTree leftArgs/2+ids.length ≤ rightArgs.tid/2 := by
    have hcap : ids.length ≤ leftTree.cap := len.trans_le h.clean
    have hb := left_midpoint
    omega
  have ids_valid (i : ℕ) (hi : i ∈ ids) : i < 160000 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    exact (view.nodes j hj _ (List.getElem?_eq_getElem (by rw [← len];exact hj))).2.1
  have inside := h.localIds.clean.all left_limit view.count view.bound view.segment ids_valid
  refine ⟨_,ids,⟨view.len,view.bound,?_,?_,?_,?_⟩⟩
  · rw [stableCounts (k:=5) (by decide),view.mid]
  · exact (stableCounts (k:=11) (by decide)).trans view.count
  · intro j hj
    rw [hf.arrays Batch.cleanBase _ (Or.inr rfl) (by omega)]
    simpa only [MachineState.getWord32,MachineState.getMem,hm] using view.segment j hj
  · intro j hj x hx
    obtain ⟨h1,h2,h3⟩ := view.nodes j hj x hx
    have hi := (inside ids[j] (List.getElem_mem hj)).2
    have hv := hf.values ids[j] h2 (Or.inl (by rwa [← child_boundary]))
    have he : Insert.value s ids[j] = Insert.value v ids[j] := by
      simp only [Insert.value,MachineState.getMem,hm]
    exact ⟨h1,h2,⟨(hv.trans he).trans h3.1,h3.2⟩⟩

private def LeftCarry (xs : List Leaf) (h : Half) (s : MachineState) (L : Batch.Cache.Output) (r : ℕ) : Prop :=
  ∃ counts, Progress s counts rightArgs.tid xs ∧ Inputs s counts rightTree rightArgs h.r ∧
    StillLazy counts rightSlots ∧ BatchPlan.Remainder leftSlots rightSlots counts (3+finalReserve) ≤ r ∧
    LeftRows s L ∧ Header s

/-- Run the two subtree simulations in postorder, preserving the left
clean output until the native root comparison loop. -/
theorem children_of_executes {e : MachineState} {xs : List Leaf} {h : Half} {counts : ℕ → ℕ} {d : ℕ}
    (hl : Executes leftTree) (hr : Executes rightTree)
    (hprogress : Progress e counts leftArgs.tid xs)
    (hleft : Inputs e counts leftTree leftArgs h.l) (hright : Inputs e counts rightTree rightArgs h.r)
    (hcursor : Replay.Cursor 19 leftTree rightTree [] false h)
    (hlazy : StillLazy counts topSlots) (hclean : e.getMem (rowAddr 1 11) = 0)
    (hcredit : BatchBudget.need [] topSlots counts + RootCredit.rootBatchReserve ≤ d) :
    Nonempty (BatchRoot.Children e xs h d) := by
  obtain ⟨he,hkind⟩ := initial_header hprogress hclean
  have hbudget : BatchBudget.need [] topSlots counts + (31+(3+finalReserve)) ≤ d := by
    have eq : RootCredit.rootBatchReserve = 31+(3+finalReserve) := by
      unfold RootCredit.rootBatchReserve finalReserve
      omega
    rw [← eq]
    exact hcredit
  refine ⟨⟨LeftCarry xs h,hkind,by omega,?_,?_⟩⟩
  · intro s hs
    have hspace : 8609064 ≤ 16776592 := by decide
    have hlimit : 16776704 ≤ 16776888 := by decide
    have prog := hprogress.stack hs.mem hspace hlimit
    have stable : BatchPlan.Suffix e s counts counts leftArgs.tid topSlots :=
      BatchPlan.Suffix.stack hs.mem hspace (fun _ x => x) hprogress.bounds
    have lSub : leftSlots ⊆ topSlots := List.subset_append_left _ _
    have rSub : rightSlots ⊆ topSlots := List.subset_append_right _ _
    have lstart := BatchPlan.Inputs.move hprogress.family stable (fun _ x => x) left_part.nonroot lSub hleft
    have rstart := BatchPlan.Inputs.move hprogress.family stable (fun _ x => x) right_part.nonroot rSub hright
    have hhead := he.move (fun j hj => hs.mem _ (Or.inl (by rw [row_nat (by decide) hj];omega)))
    have paid : BatchPlan.Remainder [] (leftSlots++rightSlots) counts (3+finalReserve) ≤ d-31 := by
      change BatchBudget.need [] topSlots counts + (3+finalReserve) ≤ d-31
      omega
    have go := hl leftArgs [] rightSlots xs h.l counts s (d-31) (3+finalReserve)
      ⟨left_site,left_part,called_left hs,hcursor.left,prog,lstart,hlazy,paid⟩
    refine go.spend le_rfl ?_
    rintro v L r ⟨after,done,credit⟩
    have suffix := done.suffix left_part prog
    have wait := BatchPlan.Inputs.move prog.family suffix rSub right_part.nonroot (fun _ x => x) rstart
    have lazy' : StillLazy after rightSlots := by
      intro q hq
      rw [← suffix.countsEq q hq]
      exact hlazy _ (rSub hq)
    have next := done.progress
    rw [child_boundary] at next
    have head := hhead.move (fun j hj => done.frame.rows 1 j (by decide) hj left_not_root)
    have h3 : 3 ≤ r := by unfold BatchPlan.Remainder at credit;omega
    exact ⟨r,⟨back hs.toCaller done,h3,after,next,wait,lazy',credit,⟨done.rows,done.localIds,done.clean⟩,head⟩,le_rfl⟩
  · intro v L r s carry h3 caller hcall hm
    obtain ⟨counts',prog,waiting,lazyCap,funds,leftOut,head⟩ := carry
    have mem : Stable v s 8609064 8609064 := fun q _ => congrFun hm q
    have hs := prog.stack mem (by decide) (by decide)
    have incl : rightSlots ⊆ topSlots := List.subset_append_right _ _
    have suffix : BatchPlan.Suffix v s counts' counts' rightArgs.tid rightSlots :=
      BatchPlan.Suffix.stack mem (by decide) incl prog.bounds
    have wait := BatchPlan.Inputs.move prog.family suffix incl right_part.nonroot (fun _ h => h) waiting
    have paid : BatchPlan.Remainder leftSlots (rightSlots++[]) counts' finalReserve ≤ r-3 := by
      rw [List.append_nil]
      unfold BatchPlan.Remainder at funds ⊢
      omega
    have lazy' : StillLazy counts' (rightSlots++[]) := by rwa [List.append_nil]
    have go := hr rightArgs leftSlots [] xs h.r counts' s (r-3) finalReserve
      ⟨right_site,right_part,called_right caller hcall,hcursor.right,hs,wait,lazy',paid⟩
    refine go.spend le_rfl ?_
    rintro w R k ⟨after,done,hkeep⟩
    have leftView := left_list_after_right leftOut hm done.frame
    obtain ⟨rid,rightView⟩ := done.rows.clean
    have hh := head.move (fun j hj => (done.frame.rows 1 j (by decide) hj right_not_root).trans (congrFun hm _))
    have hfee := RootCredit.root_scan_bound leftOut.clean done.clean
    have hk : finalReserve ≤ k := by unfold BatchPlan.Remainder at hkeep;omega
    exact ⟨k,⟨back caller done,⟨leftView,⟨_,rid,rightView⟩,hh.mask,hh.cap,hh.clean,done.progress.environment.level⟩,
      hfee.trans hk⟩,le_rfl⟩

end RootCaller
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
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}

theorem Task.right
    (base : BaseCall (.join b n l r) a e p)
    (well : Replay.Well r false v)
    (leftTask : Task l (Init.left a b) pre (restLeft b n l r a post) xs u counts s d keep)
    (waiting : Waiting s counts (slotOf (.join b n l r) a) (.join es u v X Y q))
    (inputs : Inputs s counts r (Init.right a b l) v)
    (left : Delivered l (Init.left a b) xs u counts after s z out)
    (credit : Remainder (pre++Budget.slots l (Init.left a b)) (restLeft b n l r a post) after keep ≤ k)
    (wait : Suspended (.join b n l r) a e w p)
    (call : Batch.Call w (2*a.t+1) 0x2390) (mem : w.mem = z.mem) :
    Task r (Init.right a b l) (pre++Budget.slots l (Init.left a b)) (tailRows b n l r a post)
      xs v after w k keep ∧
    Waiting w after (slotOf (.join b n l r) a) (.join es u v X Y q) := by
  have br := base.branch
  have high : 1 < (Init.right a b l).t := by change 1 < 2*a.t+1;omega
  have step := (Init.ok_iff.mp (Init.layout_join.mp base.layout).1).2.2.1
  have part : Slice r (Init.right a b l) (pre++Budget.slots l (Init.left a b))
      (tailRows b n l r a post) := by
    refine ⟨high,?_⟩
    rw [List.append_assoc (pre++_)]
    exact leftTask.part.listing
  have sub := slice_in part
  have parent : slotOf (.join b n l r) a ∈ restLeft b n l r a post :=
    List.mem_append_right _ List.mem_cons_self
  have incl : Budget.slots r (Init.right a b l) ⊆ restLeft b n l r a post := List.subset_append_left _ _
  have suff := left.suffix leftTask.part leftTask.progress
  have rdata := Inputs.move leftTask.progress.family suff sub high incl inputs
  have row := waiting.move leftTask.progress.family suff (sub parent) parent
  have still : StillLazy counts (restLeft b n l r a post) :=
    fun row hr => leftTask.lazyCap _ (List.mem_append_right _ hr)
  have progress := left.progress
  rw [base_left a b l br] at progress
  have st : Stable z w 8609064 8609064 := fun q _ => congrFun mem q
  have store := Suffix.stack (cursor:=(Init.right a b l).tid) st le_rfl sub progress.bounds
  exact ⟨⟨nested base.site (.right (.here _ _)),part,
    base.child (by change a.k-1+1 = _;omega) wait.sp call (.inr (.inr rfl)),well,
    progress.stack st le_rfl (by decide),Inputs.move progress.family store sub high incl rdata,
    still.move suff,credit⟩,row.move progress.family store (sub parent) parent⟩

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

theorem Delivered.view {tr : Tr} {a : Init.Args} {xs : List Leaf} {arg : St}
    {counts after : ℕ → ℕ} {s z w : MachineState} {out : Batch.Cache.Output}
    {c : Shape} {changed : ℕ → Prop} {hi sp : ℕ}
    (d : Delivered tr a xs arg counts after s z out)
    (ha : 1 < a.t) (ht : a.t < 1024) (before : Init.nextId tr a ≤ c.lo)
    (mid : c.mid = c.lo/2) (endId : c.lo ≤ 160000)
    (fr : Frame z w changed (Init.nextId tr a) hi (Init.nextId tr a/2) sp)
    (row : ¬ changed a.t) :
    ∃ m fs is, Child c w a.t m fs is out.1 out.2 := by
  have bd := next_id (tr:=tr) ha.ne'
  have vf := d.replay.cap
  have vc : out.2.length ≤ tr.cap := d.clean
  have bound : Init.nextId tr a ≤ 160000 := before.trans endId
  obtain ⟨fs,cnt,fit,seg,ok,vals⟩ := d.rows.first
  obtain ⟨is,view⟩ := d.rows.clean
  have l : fs.length = out.1.length := by rw [← List.length_map (f:=value z),vals]
  have li : is.length = out.2.length := view.len
  have all := d.localIds.first.all bound cnt fit seg (fun i hi => (ok i hi).2)
  have valid (i : ℕ) (hi : i ∈ is) : i < 160000 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    exact (view.nodes j hj _ (List.getElem?_eq_getElem (by rw [← view.len];exact hj))).2.1
  have allClean := d.localIds.clean.all bound view.count view.bound view.segment valid
  have val (i : ℕ) (hi : i ∈ fs) := fr.values i (ok i hi).2 (.inl (all _ hi).2)
  refine ⟨_,fs,is,(fr.rows _ _ ht (by decide) row).trans cnt,?_,
    (List.map_congr_left val).trans vals,fun i hi => ⟨(ok i hi).1,(ok i hi).2,
    (all _ hi).2.trans_le before⟩,by omega,⟨view.len,view.bound,?_,
    (fr.rows _ _ ht (by decide) row).trans view.count,?_,?_⟩,
    fun _ hi => (allClean _ hi).2.trans_le before,by omega⟩
  · intro i h
    exact (fr.arrays _ _ (.inl rfl) (by omega)).trans (seg i h)
  · rw [fr.rows _ _ ht (by decide) row,view.mid]
  · intro i h
    exact (fr.arrays _ _ (.inr rfl) (by omega)).trans (view.segment i h)
  · intro i h x hx
    obtain ⟨pos,lt,node,v⟩ := view.nodes i h x hx
    exact ⟨pos,lt,(fr.values _ lt (.inl (allClean _ (List.getElem_mem h)).2)).trans node,v⟩


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}

theorem BaseCall.pair_bound (h : BaseCall (.join b n l r) a e p) :
    2*a.t+1 < 1024 ∧ b ≤ 64 ∧ 0 < n ∧ midpoint (.join b n l r) a+n ≤ 86000 := by
  have hj := Init.layout_join.mp h.layout
  have ok := Init.ok_iff.mp hj.1
  have cap := BatchBudget.top_cap_pos (slot_of_subtree h.site h.branch.ne')
  have lim := h.bound.2
  change Init.base (.join b n l r) a + 2*n ≤ 103838 at lim
  refine ⟨?_,?_,cap,by unfold midpoint;omega⟩
  · have hr := hj.2.2.2.2.2
    have okr : (Init.right a b l).ok = true := by
      cases r with
      | tip => exact (Init.layout_tip.mp hr).1
      | join => exact (Init.layout_join.mp hr).1
    exact (Init.ok_iff.mp okr).2.1
  · rw [hj.2.2.1,Init.bits]
    split
    · decide
    have hd : a.d ≤ 8 := by omega
    interval_cases a.d <;> decide

def BaseCall.shape (h : BaseCall (.join b n l r) a e p) (L R : Batch.Cache.Output) : Shape :=
  ⟨⟨p,a.t,b,n,midpoint (.join b n l r) a,L.1,R.1,h.stack,h.branch,h.pair_bound.1,
    h.pair_bound.2.1,h.pair_bound.2.2.1,h.pair_bound.2.2.2,Init.base (.join b n l r) a⟩,L.2,R.2⟩

theorem BaseCall.location (h : BaseCall (.join b n l r) a e p) (L R : Batch.Cache.Output) :
    Site (h.shape L R) e a (Init.base (.join b n l r) a) := by
  have up := h.high
  have low := h.low
  have lim := h.bound.2
  change Init.base (.join b n l r) a + 2*n ≤ 103838 at lim
  refine ⟨⟨rfl,rfl,?_,(Init.layout_join.mp h.layout).1,by change 8609064 ≤ p.toNat;omega,
      by change p.toNat ≤ 16776888;omega,h.bound.1⟩,h.sp,h.called.link,?_⟩
  · change 8609064 ≤ (word (p.toNat-160)).toNat
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p.toNat-160 < 2^64)]
    omega
  change Init.base (.join b n l r) a + 2*n < 160000
  omega

theorem spill_stable (c : Shape) (s : MachineState) :
    Stable s (spillLeft s c) (c.p.toNat+8) (c.p.toNat+16) := by
  intro q h
  apply MachineState.getMem_setMem_ne
  rw [ne_eq,BitVec.toNat_eq,cell_nat c.stack (by decide)]
  omega

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

structure Calls (b n : ℕ) (l r : Tr) (a : Init.Args) (pre post : List SlotRow)
    (xs : List Leaf) (es : List Entry) (u v : St) (X Y : List VT) (q : List (VT × VT))
    (counts mid after : ℕ → ℕ) (e s z w y : MachineState) (p : Word)
    (d k keep : ℕ) (L R : Batch.Cache.Output) : Prop where
  base : BaseCall (.join b n l r) a e p
  origin : Progress e counts a.tid xs
  stable : Stable e s (p.toNat+16) (p.toNat+128)
  sp : s.getReg .x2 = p
  left : Delivered l (Init.left a b) xs u counts mid s z L
  mem : w.mem = z.mem
  rightTask : Task r (Init.right a b l) (pre++Budget.slots l (Init.left a b))
      (tailRows b n l r a post) xs v mid w d keep
  parent : Waiting w mid (slotOf (.join b n l r) a) (.join es u v X Y q)
  right : Delivered r (Init.right a b l) xs v mid after w y R
  wait : Suspended (.join b n l r) a e y p
  pc : y.pc = 0x2390
  credit : Remainder (pre++Budget.slots l (Init.left a b)++Budget.slots r (Init.right a b l))
    (tailRows b n l r a post) after keep ≤ k

theorem untouched_left {a : Init.Args} {b : ℕ} {l r : Tr} (br : 1 < a.t) :
    ¬ touched r (Init.right a b l) (Init.left a b).t := by
  rintro ⟨row,hq,he⟩
  have hm : PoolBridge.rangeOf row ∈ Queue.World.recordRanges r (Init.right a b l) := by
    rw [← PoolBridge.ranges_of_slots r _ (by change 1 < 2*a.t+1;omega)]
    exact List.mem_map_of_mem hq
  have le := (Queue.World.record_range_descendant hm).le
  change 2*a.t+1 ≤ row.tree at le
  change row.tree = 2*a.t at he
  omega


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}
variable {mid : ℕ → ℕ} {y : MachineState} {L R : Batch.Cache.Output}
  (h : Calls b n l r a pre post xs es u v X Y q counts mid after e s z w y p d k keep L R)

include h

theorem Calls.atParent :
    Progress y after (Init.base (.join b n l r) a) xs ∧
    Waiting y after (slotOf (.join b n l r) a) (.join es u v X Y q) ∧
    StillLazy after (tailRows b n l r a post) := by
  have suffix := h.right.suffix h.rightTask.part h.rightTask.progress
  have lazyBefore : StillLazy mid (tailRows b n l r a post) :=
    fun row hr => h.rightTask.lazyCap _ (List.mem_append_right _ hr)
  refine ⟨?_,h.parent.move h.rightTask.progress.family suffix
    (slot_of_subtree h.base.site h.base.branch.ne') List.mem_cons_self,lazyBefore.move suffix⟩
  rw [← base_right a b n l r h.base.branch]
  exact h.right.progress

theorem Calls.tables :
    let c := h.base.shape L R
    Tables c (spillLeft y c) := by
  let c := h.base.shape L R
  let g := spillLeft y c
  change Tables c g
  have br := h.base.branch
  have bd := h.base.bound.2
  have low := h.base.low
  have ht := h.base.pair_bound.1
  have hlt : (Init.left a b).t < 1024 := by change 2*a.t < 1024;omega
  have ml := base_left a b l br
  have mr := base_right a b n l r br
  have le : (Init.right a b l).tid ≤ c.lo := by
    change a.tid+Init.values l ≤ Init.base (.join b n l r) a
    rw [Init.base,if_neg br.ne',Init.before,Init.values,Tr.cap];omega
  have size : c.lo ≤ 160000 := by change Init.base (.join b n l r) a ≤ 160000;omega
  have mem : Stable y g (p.toNat+8) (p.toNat+16) := spill_stable c y
  have space : 8609064 ≤ p.toNat+8 := by omega
  have fr : Frame z g (touched r (Init.right a b l)) (Init.nextId l (Init.left a b))
      (Init.nextId r (Init.right a b l)) (Init.nextId l (Init.left a b)/2) (p.toNat+16) := by
    rw [ml]
    refine (Frame.ident h.mem).trans ((h.right.frame.expand (fun _ a => a) le_rfl le_rfl le_rfl
      ?_).trans (Frame.stack_only mem space le_rfl (by omega)))
    rw [← h.right.returned.sp,h.wait.sp];omega

  have fr' : Frame y g (fun _ => False) (Init.nextId r (Init.right a b l)) 160000
      (Init.nextId r (Init.right a b l)/2) (p.toNat+16) :=
    Frame.stack_only mem space le_rfl (by omega)
  have row := BatchTip.rows_of_subtree h.base.site h.atParent.1.forest
  have header (j : ℕ) (hj : j ≤ 5) :
      g.getMem (rowAddr a.t j) = word (Init.header (.join b n l r) a j) :=
    (mem _ (.inl (by rw [row_nat (by omega) (by omega)];omega))).trans
      (row.header _ (by omega) (.inl hj))
  refine ⟨h.left.view (c:=c) (by change 1 < 2*a.t;omega) hlt (ml.le.trans le) rfl size fr
    (untouched_left br),h.right.view (c:=c) h.rightTask.part.nonroot ht mr.le rfl size fr' id,
    header 1 (by decide),header 0 (by decide),MachineState.getMem_setMem_eq,?_⟩
  exact (mem _ (.inr (by rw [cell_nat c.stack (by decide)];exact le_rfl))).trans h.wait.mid

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}
variable {mid : ℕ → ℕ} {y : MachineState} {L R : Batch.Cache.Output}
  (h : Calls b n l r a pre post xs es u v X Y q counts mid after e s z w y p d k keep L R)

include h

theorem Calls.spilled :
    let c := h.base.shape L R
    Progress (spillLeft y c) after c.lo xs ∧
    Waiting (spillLeft y c) after (slotOf (.join b n l r) a) (.join es u v X Y q) := by
  let c := h.base.shape L R
  have st := h.atParent.1
  have mem : Stable y (spillLeft y c) (p.toNat+8) (p.toNat+16) := spill_stable c y
  have low : 8609064 ≤ p.toNat+8 := by have := h.base.low;omega
  have high : p.toNat+16 ≤ 16776888 := by have := h.base.high;omega
  have slot := slot_of_subtree h.base.site h.base.branch.ne'
  have suffix := Suffix.stack (cursor:=c.lo) mem low (show [slotOf (.join b n l r) a] ⊆ topSlots from fun i hi => (List.mem_singleton.mp hi).symm ▸ slot) st.bounds
  exact ⟨st.stack mem low high,h.atParent.2.1.move st.family suffix slot List.mem_cons_self⟩

theorem Calls.length : after a.t = es.length := by
  have len : after a.t = (es.map Prod.snd).length := h.spilled.2.length
  rwa [List.length_map] at len

theorem Calls.row :
    let c := h.base.shape L R
    Row c e (spillLeft y c) c.lo es := by
  let c := h.base.shape L R
  let g := spillLeft y c
  have st : Progress g after c.lo xs := h.spilled.1
  have pending := h.spilled.2
  have hdr := BatchTip.rows_of_subtree h.base.site st.forest
  rw [h.length] at hdr
  have bd := h.base.bound
  have mem : Stable y g (p.toNat+8) (p.toNat+16) := spill_stable c y
  refine ⟨h.wait.saved.move h.base.stack (fun q hq => mem q (.inr (by omega))),?_,
    h.tables,?_,hdr.countWord⟩
  · change g.getMem (rowAddr a.t 5) >>> 1 = word (Init.base (.join b n l r) a/2)
    rw [hdr.header _ (by decide) (.inl (by decide)),Init.header,half_word (by omega)]
  · apply BatchTip.ledger_of_prefix st.family.seen pending.values _ pending.keep
    have slot := slot_of_subtree h.base.site h.base.branch.ne'
    intro i lo hi
    have len : after a.t = (es.map Prod.snd).length := pending.length
    have range : (slotOf (.join b n l r) a).Contains (after a.t) i := ⟨lo,by rw [len];exact hi⟩
    have size : after a.t ≤ 2*(slotOf (.join b n l r) a).cap := st.bounds _ slot
    exact ⟨⟨_,slot,range⟩,root_owner slot
      ⟨range.1,range.2.trans_le (Nat.add_le_add_left size _)⟩⟩

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}
variable {mid : ℕ → ℕ} {y : MachineState} {L R : Batch.Cache.Output}
  (h : Calls b n l r a pre post xs es u v X Y q counts mid after e s z w y p d k keep L R)

include h

theorem Calls.legs :
    Leg (.join b n l r) a e counts after e (spillLeft y (h.base.shape L R)) := by
  have br := h.base.branch
  have low := h.base.low
  have bound := Init.ok_iff.mp (Init.layout_join.mp h.base.layout).1
  have sp : (e.getReg .x2).toNat = p.toNat+128 := by rw [h.base.sp,cell_nat h.base.stack le_rfl]
  have rightSp : w.getReg .x2 = p := h.right.returned.sp.symm.trans h.wait.sp
  have rl := base_left a b l br
  have rr := base_right a b n l r br
  have hh := next_id (tr:=.join b n l r) br.ne'
  have ml : (Init.right a b l).tid ≤ Init.base (.join b n l r) a := by
    change a.tid+Init.values l ≤ Init.base (.join b n l r) a
    rw [Init.base,if_neg br.ne',Init.before,Init.values,Tr.cap];omega
  have same : Stable z w 8609064 8609064 := fun i _ => congrFun h.mem i
  have last : Stable y (spillLeft y (h.base.shape L R)) (p.toNat+8) (p.toNat+16) := spill_stable _ _
  refine (Leg.stack (tr:=.join b n l r) (a:=a) (e:=e) h.stable (by omega) (by omega) (by omega) h.origin.bounds).trans ?_
  refine (h.left.leg (tr:=.join b n l r) (a:=a) (e:=e) ?_ le_rfl (by omega) (by rw [h.sp];omega)).trans ?_
  · rw [slots_at_join br];exact fun _ hr => List.mem_append_left _ (List.mem_append_left _ hr)
  refine (Leg.stack (tr:=.join b n l r) (a:=a) (e:=e) same le_rfl (by omega) (by omega) h.left.progress.bounds).trans ?_
  refine (h.right.leg (tr:=.join b n l r) (a:=a) (e:=e) ?_ (by change a.tid ≤ a.tid+_;omega) (by omega) (by rw [rightSp];omega)).trans ?_
  · rw [slots_at_join br];exact fun _ hr => List.mem_append_left _ (List.mem_append_right _ hr)
  exact Leg.stack (tr:=.join b n l r) (a:=a) (e:=e) last (by omega) (by omega) (by omega) h.right.progress.bounds

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}
variable {mid : ℕ → ℕ} {y : MachineState} {L R : Batch.Cache.Output}
  (h : Calls b n l r a pre post xs es u v X Y q counts mid after e s z w y p d k keep L R)

include h

theorem Calls.merge_inv (well : Replay.Well (.join b n l r) false (.join es u v X Y q)) :
    PathInv (fun out => Replay.Completed (.join b n l r) (.join es u v X Y q) out ∧
      CleanBound (.join b n l r) out) (Batch.Cache.merge xs a b n L R es) := by
  obtain ⟨hn,hp⟩ := Replay.replay_order well h.left.replay h.right.replay
  rw [Batch.Cache.merge,map_eq_bind_pure_comp]
  refine PathInv.bind (Replay.extend_mem _ _ _ _ _) ?_
  intro m hm
  change Replay.Completed _ _ (Batch.Cache.output b n L R m) ∧ CleanBound _ (Batch.Cache.output b n L R m)
  refine ⟨⟨Replay.replay_values hn hp hm,?_⟩,?_⟩
  · simp [Batch.Cache.output,S2769.dl,Tr.cap]
  have hl : ∀ (v : List Node) (ls : List VT), ls.length ≤ n → (S2769.lone v ls).length ≤ n :=
    fun _ _ hh => le_trans (List.length_filter_le _ _) hh
  apply hl
  simp

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}
variable {mid : ℕ → ℕ} {y : MachineState} {L R : Batch.Cache.Output}
  (h : Calls b n l r a pre post xs es u v X Y q counts mid after e s z w y p d k keep L R)

def Calls.cut : Cut :=
  splitAtRow (pre++Budget.slots l (Init.left a b)++Budget.slots r (Init.right a b l))
    (slotOf (.join b n l r) a) post after h.rightTask.part.listing h.atParent.1.bounds h.atParent.2.2

theorem Calls.order : h.cut.rows = topSlots := h.rightTask.part.listing

theorem Calls.position : Position h.cut (h.base.shape L R) RootOwner :=
  position_from_slot h.order h.base.site rfl rfl rfl

theorem Calls.family :
    let c := h.base.shape L R
    Family (spillLeft y c) h.cut.rows h.cut.count RootOwner c.lo := by
  rw [h.order]
  exact h.spilled.1.family

theorem Calls.initial :
    let c := h.base.shape L R
    Index c a c.lo h.cut.schedule (spillLeft y c) es := by
  let c := h.base.shape L R
  have st := h.spilled.1
  have f := h.family
  have loc := h.position
  have row := h.row
  have hdr := BatchTip.rows_of_subtree h.base.site st.forest
  rw [h.length] at hdr
  have atRow : Cut.At h.cut c es := ⟨loc.lo,loc.cap,loc.bits,loc.tree,h.length⟩
  have content := (h.spilled.2.keys _ _ _ _ _ _ rfl).2
  exact Cut.index atRow loc.join (h.base.location L R) h.base.layout rfl hdr st.environment
    f.seen (fun _ hi => hi) f.pairs content row.ledger

theorem Calls.pay (well : Replay.Well (.join b n l r) false (.join es u v X Y q)) :
    Reserves keygenImage y (Batch.Cache.merge xs a b n L R es) k
      (fun t out i => ∃ cnt, Paid h.cut (h.base.shape L R) RootOwner e y t out
        (BatchBudget.joinReserve h.cut after keep) i cnt) := by
  let c := h.base.shape L R
  have st := h.spilled.1
  have waiting := h.spilled.2
  have loc := h.position
  have ready : Ready c y :=
    ⟨h.pc,h.wait.sp,h.wait.fp,h.wait.tree,h.wait.right,h.wait.row,h.wait.start⟩
  obtain ⟨_,fee⟩ := BatchBudget.join_funded (counts:=after) (keep:=keep) (d:=k) h.order
    (fun _ _ => rfl) st.allocated loc.join h.credit
  have prior : after h.cut.here.tree = es.length := h.length
  rw [prior] at fee
  have go := loc.discounted (d:=k-100) (keep:=BatchBudget.joinReserve h.cut after keep)
    (h.base.location L R) xs h.base.layout well h.left.replay h.right.replay h.left.clean h.right.clean
    ready h.row waiting.first waiting.clean h.initial h.family h.length fee
  exact go.spend (Nat.sub_le _ _) (fun _ _ i hi => ⟨i,hi,Nat.add_le_add_right (Nat.sub_le _ _) _⟩)

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

section Branch
variable {b n : ℕ} {l r : Tr} {a : Init.Args} {pre post : List SlotRow} {xs : List Leaf}
  {es : List Entry} {u v : St} {X Y : List VT} {q : List (VT × VT)}
  {counts after : ℕ → ℕ} {e s z w : MachineState} {p : Word} {d k keep : ℕ} {out : Batch.Cache.Output}
variable {mid : ℕ → ℕ} {y : MachineState} {L R : Batch.Cache.Output}
  (h : Calls b n l r a pre post xs es u v X Y q counts mid after e s z w y p d k keep L R)

include h

theorem Calls.finish (well : Replay.Well (.join b n l r) false (.join es u v X Y q)) :
    Reserves keygenImage y (Batch.Cache.merge xs a b n L R es) k
      (Done (.join b n l r) a pre post xs (.join es u v X Y q) counts e keep) := by
  have st := h.spilled.1
  have loc := h.position
  have low := h.base.low
  have high := h.base.high
  have br := h.base.branch
  have hit : (h.base.shape L R).p.toNat ≤ (e.getReg .x2).toNat := by
    rw [h.base.sp,cell_nat h.base.stack le_rfl]
    change p.toNat ≤ p.toNat+128
    omega
  have up : (h.base.shape L R).p.toNat ≤ 16776888 := by change p.toNat ≤ _;omega
  refine (carry_inv (h.pay well) (h.merge_inv well)).spend le_rfl ?_
  rintro t res i ⟨⟨cnt,paid⟩,replay,clean⟩
  have leg := h.legs.trans (paid.leg (l:=l) (right:=r) (a:=a) loc rfl rfl rfl hit
    h.order (fun _ _ => rfl) st)
  have next := progress_join h.order (counts:=after) (fun _ _ => rfl) loc up st paid
  have funds := BatchBudget.join_close (counts:=after) (keep:=keep) h.order (fun _ _ => rfl)
    st.allocated loc.join (n:=cnt) (k:=i) paid.cap paid.credit
  refine ⟨i,⟨replaceCount after a.t cnt,⟨paid.returned,paid.status,paid.rows,?_,leg.frame,leg.kept,
    ?_,replay,clean,leg.grows,leg.retained⟩,?_⟩,le_rfl⟩
  · rw [next_id br.ne']
    exact paid.ids.weaken (Nat.add_le_add_left paid.cap _)
  · rw [next_id br.ne']
    exact next
  · rw [slots_at_join br,← List.append_assoc,← List.append_assoc]
    exact funds

end Branch

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

theorem prepay_join (b n : ℕ) {l r : Tr} (hl : Prepaid l) (hr : Prepaid r) :
    Prepaid (.join b n l r) := by
  intro a pre post xs arg counts e d keep debt h limit
  cases arg with
  | tip => have := h.well;simp [Replay.Well] at this
  | join es u v X Y q =>
    obtain ⟨p,base⟩ := base_call h.site h.part.nonroot h.start
    obtain ⟨s,enter,wait,call,stable⟩ := launch base h.progress
    obtain ⟨start,parent,inputs⟩ := h.left base wait call stable
    have step := (Init.ok_iff.mp (Init.layout_join.mp base.layout).1).2.2.1
    obtain ⟨budget,left⟩ := hl _ _ _ _ _ _ _ _ _ (debt+31) start
      (by change debt+31+31*(a.k-1) ≤ 310;omega)
    refine ⟨by omega,?_⟩
    rw [Batch.Cache.batch_eq,show d-debt = 31+(d-(debt+31)) by omega]
    refine Reserves.prefix_steps (e:=31) enter (left.bind ?_) le_rfl le_rfl
    rintro z L d' ⟨mid,delivered,credit⟩
    have saved := wait.back base.stack delivered.returned delivered.frame.stack
    obtain ⟨w,dispatch,call',mem,wait'⟩ :=
      saved.right_call (delivered.returned.pc.trans call.link)
    have well := h.well
    rw [Replay.Well] at well
    obtain ⟨next,pending⟩ :=
      Task.right base well.2.2.2.2.2 start parent inputs delivered credit wait' call' mem
    obtain ⟨enough,right⟩ := hr _ _ _ _ _ _ _ _ _ 3 next
      (by change 3+31*(a.k-1) ≤ 310;omega)
    refine (Reserves.prefix_steps (e:=3) dispatch (right.bind ?_) le_rfl le_rfl).spend
      (by omega) (fun _ _ i hi => ⟨i,hi,by omega⟩)
    rintro y R k ⟨after,done,remaining⟩
    have back := wait'.back base.stack done.returned done.frame.stack
    have calls : Calls b n l r a pre post xs es u v X Y q counts mid after e s z w y p d' k keep L R :=
      ⟨base,h.progress,stable,wait.sp,delivered,mem,next,pending,done,back,
        done.returned.pc.trans call'.link,remaining⟩
    exact calls.finish h.well

theorem prepaid (tr : Tr) : Prepaid tr := by
  induction tr with
  | tip n => exact prepay_tip n
  | join b n l r hl hr => exact prepay_join b n hl hr

/-- Every non-root batch call returns its first and clean lists and
preserves the postorder reserve for the remaining rows. -/
theorem executes (tr : Tr) : Executes tr := (prepaid tr).executes


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

theorem failure_mem (s : MachineState) (d : Word) (h : d.toNat < 1361048 ∨ 1361064 ≤ d.toNat) :
    (toBatch s).getMem d = s.getMem d := by
  apply batch_mem <;> intro he <;> subst d <;> revert h <;> decide

theorem failure_untouched (s : MachineState) : Untouched s (toBatch s) :=
  fun d h _ => failure_mem s d (by omega)

theorem Progress.fallback {s u : MachineState} {counts : ℕ → ℕ} {floor : ℕ} {xs : List Leaf}
    (h : Progress s counts floor xs) (eq : u = toBatch s) :
    Progress u counts floor xs := by
  subst u
  have mem := failure_mem s
  have row (q j : ℕ) (hq : q < 1024) (hj : j < 14) :
      (toBatch s).getMem (rowAddr q j) = s.getMem (rowAddr q j) :=
    mem _ (.inl (by rw [row_nat hq hj];omega))
  have rows (tr : Tr) (a : Init.Args) (layout : Init.layout tr a = true)
      (start : RuntimeForest s counts tr a) : RuntimeForest (toBatch s) counts tr a := by
    have node (sub : Tr) (t : Init.Args) (ht : t.t < 1024)
        (r : Queue.World.NodeRows s sub t (counts t.t)) : Queue.World.NodeRows (toBatch s) sub t (counts t.t) :=
      ⟨fun j hj span => (row _ _ ht hj).trans (r.header _ hj span),
        (row _ _ ht (by decide)).trans r.countWord⟩
    induction tr generalizing a with
    | tip => exact node _ _ (Init.Args.tree (Init.layout_tip.mp layout).1) start
    | join b n l r il ir =>
      obtain ⟨ha,_,_,_,ll,rr⟩ := Init.layout_join.mp layout
      exact ⟨node _ _ (Init.Args.tree ha) start.1,il _ ll start.2.1,ir _ rr start.2.2⟩
  refine ⟨rows _ _ Init.top_layout h.forest,h.family.static (failure_untouched s),
    ⟨⟨h.environment.leaves.len,?_⟩,?_,(mem 16776888 (.inr (by decide))).trans h.environment.deep⟩,
    h.bounds,h.tip_bound⟩
  · intro i hi
    rw [leafWords,mem _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      mem _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact h.environment.leaves.data i hi
  · rw [MachineState.getByte,mem _ (Or.inl (by decide))]
    exact h.environment.level



open Batch Search.Insert
theorem Suffix.fallback {s u : MachineState} {counts : ℕ → ℕ} {cursor : ℕ}
    {todo : List SlotRow} (eq : u = toBatch s)
    (inc : todo ⊆ topSlots) (size : ∀ r ∈ topSlots, counts r.tree ≤ 2*r.cap) :
    Suffix s u counts counts cursor todo := by
  subst u
  have mem' := failure_untouched s
  have mem := failure_mem s
  refine ⟨fun _ _ => rfl,?_,fun i _ hi => mem'.shield.value_eq i hi,?_,
    fun q hq i span => mem'.shield.byte (slot_id_bound (inc hq) (size _ (inc hq)) span)⟩
  · intro q hq k hk
    have := slot_tree_bound (inc hq)
    exact mem _ (.inl (by rw [row_nat (slot_tree_bound (inc hq)) hk];omega))
  · intro q hq i span b
    have ht := slot_id_bound (inc hq) (size _ (inc hq)) span
    rw [Pairs.child,MachineState.getWord32,mem]
    · rfl
    right;rw [child_align ht b];omega

open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open Budget (SlotRow slotsProfile)
open Queue.World (SeenPartition)
open BatchJoin PoolBridge
open S2769 (Tr St)
open Queue.World (RuntimeForest SubtreeAt KeyEnvironment RecordPrefix)
open BatchTip (RootUsed RootOwner)
open Budget (topSlots)

open RootCaller (leftTree leftArgs leftSlots rightTree rightArgs rightSlots)

/-- At a failed lazy root, the actual forest and the outstanding credit
suffice for the complete native fallback, including the root scan. -/
theorem reserve_at_failure {s : MachineState} {xs : List Leaf} {h : S2769.Half}
    {counts : ℕ → ℕ} {d : ℕ}
    (st : Progress s counts leftArgs.tid xs)
    (l : Inputs s counts leftTree leftArgs h.l) (r : Inputs s counts rightTree rightArgs h.r)
    (cursor : Replay.Cursor 19 leftTree rightTree [] false h)
    (cap : StillLazy counts topSlots) (clean : s.getMem (rowAddr 1 11) = 0)
    (funds : BatchBudget.need [] topSlots counts + RootCredit.rootBatchReserve ≤ d) :
    Queue.Plan.BatchReserve s xs h d := by
  have left : leftSlots ⊆ topSlots := List.subset_append_left _ _
  have right : rightSlots ⊆ topSlots := List.subset_append_right _ _
  have suffix := Suffix.fallback (s:=s) (cursor:=leftArgs.tid) rfl
    (show topSlots ⊆ topSlots from fun _ hi => hi) st.bounds
  exact RootCaller.children_of_executes (executes _) (executes _) (st.fallback rfl)
    (Inputs.move st.family suffix (fun _ x => x) (by decide) left l)
    (Inputs.move st.family suffix (fun _ x => x) (by decide) right r)
    cursor cap ((batch_mem s _ (by decide) (by decide)).trans clean) funds


end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
