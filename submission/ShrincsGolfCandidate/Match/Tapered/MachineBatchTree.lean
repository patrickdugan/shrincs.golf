import ShrincsGolfCandidate.Match.Tapered.MachineBatchWorld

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
    100+BatchTip.charge n (other+n) later+5*tri (other+n)+rowDebit n later ≤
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
  change 100+(delta*(5*(other+n)+11*n+later+16*delta+294)+290)+5*tri (other+n)+(11*tri n+n*later) ≤ _
  calc
    _ = 5*(tri (other+n)+(other+n)*delta)+11*(tri n+n*delta)+(n+delta)*later+delta*(16*delta+294)+390 := by ring
    _ ≤ _ := by rw [he];omega

/-- The tip's uniform seen-bucket fee and a hundred ordinary cycles fit
and leave the successor cursor funded at the same continuation floor. -/
theorem tip_paid {x : Cut} {counts : ℕ → ℕ} {d keep : ℕ} (hx : x.rows = topSlots)
    (hc : ∀ r ∈ x.rows, x.count r = counts r.tree)
    (hcap : ∀ r ∈ topSlots, counts r.tree ≤ r.profile.values) (ht : x.here.tip = true)
    (hd : need x.pre (x.here::x.post) counts+keep ≤ d) :
    100 + BatchTip.charge (counts x.here.tree) (x.schedule.other+counts x.here.tree) x.schedule.post.lazySlots +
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

theorem paid_tip_call {s : MachineState} {a : Init.Args} {counts : ℕ → ℕ} {paired : ℕ → Prop}
    {vs : List Node} {xs : List Leaf} {x : Cut} {d keep : ℕ} {live : Bool}
    (hx : x.rows = topSlots) (hc : ∀ q ∈ x.rows, x.count q = counts q.tree)
    (tree : x.here.tree = a.t)
    (st : Progress s counts (Init.base (.tip 12) a) xs)
    (well : Replay.Well (.tip 12) live (.tip vs))
    (ready : BatchTip.Ready s a xs vs counts paired)
    (funds : Remainder x.pre (x.here::x.post) counts keep ≤ d) :
    Reserves keygenImage s (S2769.batchM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (fun u out k => Remainder (x.pre++[x.here]) x.post (BatchTip.finishedCounts counts a.t) keep ≤ k ∧
        Delivered (.tip 12) a xs (.tip vs) counts (BatchTip.finishedCounts counts a.t) s u out) := by
  have he := top_row_unique (hx ▸ x.is_member) (tip_slot_member ready.site) tree
  have tip : x.here.tip = true := by rw [he];rfl
  have fee := BatchBudget.tip_paid hx hc st.allocated tip funds
  rw [tree] at fee
  have h := tip_paid (d:=d) (keep:=BatchBudget.successorNeed x counts 12 + keep)
    hx hc tree st well ready (by omega)
  refine h.spend le_rfl ?_
  rintro u z r ⟨eq,done⟩
  refine ⟨r,⟨?_,done⟩,le_rfl⟩
  rw [eq,BatchBudget.successorNeed,tree]
  exact le_rfl


end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
