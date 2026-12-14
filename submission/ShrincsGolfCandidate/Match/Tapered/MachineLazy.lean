import ShrincsGolfCandidate.Match.Tapered.MachineBatchTree

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 950000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace Queue
namespace Plan
namespace Storage
open World
open Init (word rowAddr row_nat)
open S2769 (Tr St Half VT)

private theorem full_value_room (tr : Tr) : 2*tr.cap ≤ Init.values tr := by
  cases tr with
  | tip n => exact le_rfl
  | join b n l r => change 2*n ≤ Init.values l+Init.values r+2*n;omega

/-- The checked layout assigns distinct child allocations in postorder. -/
theorem geometry_separation {a : Init.Args} {b n : ℕ} {l r : Tr}
    (hl : Init.layout (.join b n l r) a = true) :
    let g := loopGeometry a b l r
    g.leftStart+2^g.leftBits ≤ g.rightStart ∧ g.leftRecords+g.leftCap ≤ g.rightRecords := by
  obtain ⟨ok,_,_,_,hL,hR⟩ := Init.layout_join.mp hl
  have ht := Init.Args.tree ok
  have hp := (Init.ok_iff.mp ok).1
  have hlt : (Init.left a b).t ≠ 1 := by change 2*a.t ≠ 1;omega
  have hrt : (Init.right a b l).t ≠ 1 := by change 2*a.t+1 ≠ 1;omega
  have hl' := full_value_room l
  constructor
  · change (a.bid+a.slots)+2^min b 10 ≤ a.bid+a.slots+Init.fan b+Init.buckets l
    unfold Init.fan
    omega
  · change Init.base l (Init.left a b)+l.cap ≤ Init.base r (Init.right a b l)
    rw [Init.base,if_neg hlt,Init.base,if_neg hrt]
    simp only [Init.before,Init.left,Init.right]
    omega

theorem layout_width {a : Init.Args} {b n : ℕ} {l r : Tr}
    (hl : Init.layout (.join b n l r) a = true) : b ≤ 64 := by
  obtain ⟨hok,_,hb,_,_,_⟩ := Init.layout_join.mp hl
  have h := Init.ok_iff.mp hok
  have hd : a.d ≤ 8 := by omega
  rw [hb,Init.bits]
  split
  · decide
  · generalize a.d = d at hd ⊢
    interval_cases d <;> decide

private theorem history_cap {tr : Tr} {st : St} {live : Bool} (h : Replay.Well tr live st) :
    (Replay.seen st).length ≤ tr.cap := by
  cases tr <;> cases st
  · exact h
  · cases h
  · cases h
  · simpa [Replay.seen,Tr.cap] using h.1

theorem delivered_history {b : ℕ} {l r : Tr} {es : List Replay.Entry} {h : Half}
    (hc : Replay.Cursor b l r es true h) :
    Replay.values h.xs = Replay.seen h.l ∧ Replay.values h.ys = Replay.seen h.r ∧
      h.xs.length ≤ l.cap ∧ h.ys.length ≤ r.cap := by
  have hl := hc.x.all rfl
  have hr := hc.y.all rfl
  have hx := congrArg List.length hl
  have hy := congrArg List.length hr
  simp only [Replay.values,List.length_map] at hx hy
  exact ⟨hl,hr,hx ▸ history_cap hc.left,hy ▸ history_cap hc.right⟩

def nextRecord (g : BucketGeometry) (h : Half) :=
  if h.xs.length = h.ys.length then g.leftRecords+h.xs.length else g.rightRecords+h.ys.length

/-- The returned x10 is checked against the selected chronological record.
The live cursor makes both history prefixes exactly the delivered values. -/
theorem append_inputs {e s : MachineState} {p : Word} {a : Init.Args} {b n id : ℕ} {l r : Tr}
    {es : List Replay.Entry} {h : Half} {st : St} {x : VT}
    (hl : Init.layout (.join b n l r) a = true) (hrow : NodeRows s (.join b n l r) a es.length)
    (hcount : s.getMem (rowAddr a.t 6) = word (h.xs.length+h.ys.length))
    (hb : LocalBuckets s a.t (loopGeometry a b l r) h)
    (hd : Delivery e s p a.t id h (some x,st))
    (hreg : s.getReg .x10 = word (nextRecord (loopGeometry a b l r) h))
    (hindex : nextRecord (loopGeometry a b l r) h < 160000)
    (hc : Replay.Cursor b l r es true (accept b h x st))
    (hsL : RecordPrefix s (loopGeometry a b l r).leftRecords (Replay.seen (accept b h x st).l))
    (hsR : RecordPrefix s (loopGeometry a b l r).rightRecords (Replay.seen (accept b h x st).r)) :
    AppendInputs s a.t b (loopGeometry a b l r) h st x id := by
  let g := loopGeometry a b l r
  have hg := geometry_separation hl
  have hL := hb.left.count
  have hR := hb.right.count
  obtain ⟨hleft,hright,hlcap,hrcap⟩ := delivered_history hc
  rw [← hleft] at hsL
  rw [← hright] at hsR
  have he : id = nextRecord g h := by
    have hw := hd.reg.symm.trans hreg
    have hlim := hd.limit
    rw [word,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (show nextRecord g h < 2^64 from by
        have h : nextRecord g h < 160000 := hindex
        omega)] at hw
    exact hw
  refine ⟨hb,Or.inl hg.1,Or.inl hg.2,Nat.min_le_left _ _,Nat.min_le_left _ _,layout_width hl,
    hrow.header 1 (by decide) (Or.inl (by decide)),hcount,by omega,hlcap,hrcap,he,?_,?_,?_,
    hc.order.left,hc.order.right⟩
  · by_cases hs : h.xs.length = h.ys.length
    · have hh : h.xs.length < (Replay.values (accept b h x st).xs).length := by simp [Replay.values,accept,hs]
      have hx := hsL h.xs.length hh
      rw [he,nextRecord,if_pos hs]
      simpa [Replay.values,accept,hs,List.getElem_append_right] using hx
    · have hh : h.ys.length < (Replay.values (accept b h x st).ys).length := by simp [Replay.values,accept,hs]
      have hx := hsR h.ys.length hh
      rw [he,nextRecord,if_neg hs]
      simpa [Replay.values,accept,hs,List.getElem_append_right] using hx
  · intro j hj
    have hlen : j < (Replay.values (accept b h x st).xs).length := by
      by_cases hs : h.xs.length = h.ys.length <;> simp [Replay.values,accept,hs] <;> omega
    by_cases hs : h.xs.length = h.ys.length
    · simpa [Replay.values,accept,hs,List.getElem_append_left (by simpa only [List.length_map] using hj : j < (List.map VT.val h.xs).length)] using hsL j hlen
    · simpa [Replay.values,accept,hs] using hsL j hlen
  · intro j hj
    have hlen : j < (Replay.values (accept b h x st).ys).length := by
      by_cases hs : h.xs.length = h.ys.length <;> simp [Replay.values,accept,hs] <;> omega
    by_cases hs : h.xs.length = h.ys.length
    · simpa [Replay.values,accept,hs] using hsR j hlen
    · simpa [Replay.values,accept,hs,List.getElem_append_left (by simpa only [List.length_map] using hj : j < (List.map VT.val h.ys).length)] using hsR j hlen

/-- Rejection need only preserve the parent cursor fields. A recursive
child can allocate records and update its own rows before returning none. -/
theorem rejected_cursor {before child u : MachineState} {t off : ℕ} {ids : List ℕ} {h : Half}
    {st : St} {pick : Pick} (c : CursorMemory before t off ids h pick)
    (he : h.q = []) (hcount : child.getMem (rowAddr t 6) = before.getMem (rowAddr t 6))
    (hoff : child.getMem (rowAddr t 9) = before.getMem (rowAddr t 9))
    (hcur : child.getMem (rowAddr t 8) = 0) (hm : u.mem = child.mem) :
    CursorMemory u t off [] (reject h st) pick := by
  have hq : (reject h st).q = [] := by
    by_cases h : h.xs.length = h.ys.length <;> simp [reject,h,he]
  have hn : (reject h st).xs.length+(reject h st).ys.length = h.xs.length+h.ys.length := by
    by_cases h : h.xs.length = h.ys.length <;> simp [reject,h]
  refine ⟨(congrFun hm _).trans (hoff.trans c.offWord),(congrFun hm _).trans hcur,?_,c.bound,
    fun hf => absurd rfl hf,trivial,?_⟩
  · rw [hn]
    exact (congrFun hm _).trans (hcount.trans c.count)
  · rw [hq]
    rfl

private theorem cursor_row_read {s u : MachineState} {t c i : ℕ} (ht : t < 1024) (hc : c < 1024)
    (hi : i < 14) (hne : c ≠ t ∨ i ≠ 8) (hm : Fill.CursorStable s u t) :
    u.getMem (rowAddr c i) = s.getMem (rowAddr c i) := by
  have he := Init.row_distinct hc ht hi (by decide) hne
  rw [ne_eq,BitVec.toNat_eq,row_nat hc hi,row_nat ht (by decide : 8 < 14)] at he
  apply hm
  rw [row_nat hc hi,row_nat ht (by decide : 8 < 14)]
  omega

/-- A scan only updates the cursor word. Both physical child bucket tables
therefore survive the whole scan, including the successful pop. -/
theorem bucket_table_cursor {s u : MachineState} {t c bid m lo n : ℕ}
    (h : BucketTable s c bid m lo n) (ht : t < 1024) (hc : c < 1024)
    (hm : Fill.CursorStable s u t) : BucketTable u c bid m lo n := by
  have h12 := cursor_row_read ht hc (by decide : 12 < 14) (Or.inr (by decide)) hm
  have h13 := cursor_row_read ht hc (by decide : 13 < 14) (Or.inr (by decide)) hm
  have hrow := row_nat ht (by decide : 8 < 14)
  refine ⟨h12.trans h.offset,h13.trans h.size,h.bits,h.room,h.first,h.count,?_⟩
  intro b hl hb
  have hs : partition u c lo n b = partition s c lo n b := by
    unfold partition
    apply List.filter_congr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have hj' := List.mem_range.mp hj
    have hsize := h.count
    have hval := value_nat (show lo+j < 160000 by omega)
    simp only [Fill.bucket,Fill.bucketWord,h12,h13,hm (valPtr (lo+j)) (Or.inr (by omega))]
  rw [hs]
  obtain ⟨hlink,hhead,htail⟩ := h.lists b hl hb
  have hroom := h.room
  refine ⟨hm.links Fill.roomNext (Or.inr (by unfold Fill.nextBase;omega)) hlink,?_,?_⟩
  · exact (hm.read32 room_keys (by omega) (Or.inl (by omega))).trans hhead
  · intro hnon
    unfold Fill.tailId at *
    rw [hm.read32 Fill.roomHits (by omega) (Or.inr (by unfold Fill.hitsBase;omega))]
    exact htail hnon

theorem local_buckets_cursor {s u : MachineState} {t : ℕ} {g : BucketGeometry} {h : Half}
    (hb : LocalBuckets s t g h) (ht : t < 512) (hm : Fill.CursorStable s u t) : LocalBuckets u t g h :=
  ⟨bucket_table_cursor hb.left (by omega) (by omega) hm,
    bucket_table_cursor hb.right (by omega) (by omega) hm⟩

theorem prefix_cursor {s u : MachineState} {lo t : ℕ} {vs : List Node}
    (h : RecordPrefix s lo vs) (ht : t < 1024) (hl : lo+vs.length ≤ 160000)
    (hm : Fill.CursorStable s u t) : RecordPrefix u lo vs := by
  intro j hj
  have hi : lo+j < 160000 := by omega
  have hrow := row_nat ht (by decide : 8 < 14)
  have hv := value_nat hi
  have hw := second_nat hi
  unfold KeyRoot.stored
  rw [hm _ (Or.inr (by omega)),hm _ (Or.inr (by omega))]
  exact h j hj

theorem prefix_enqueue {e s u : MachineState} {p : Word} {t id lo : ℕ} {vs : List Node}
    {h : Half} {z : Option VT × St} (hl : lo+vs.length ≤ 160000) (hv : RecordPrefix s lo vs)
    (ht : t < 1024) (hd : Delivery e s p t id h z) (hn : id ≠ 0)
    (hm : u.mem = (enqueueChild s t id h).mem) : RecordPrefix u lo vs := by
  intro i hi
  have eq : KeyRoot.stored u (lo+i) = KeyRoot.stored (enqueueChild s t id h) (lo+i) := by
    simp [KeyRoot.stored,MachineState.getMem,hm]
  rw [eq,enqueueChild,enqueue_stored ht hd.limit (hd.own hn) (by omega) (hd.tail hn)]
  exact hv i hi

theorem forest_cursor {s u : MachineState} {whole : Tr} {a : Init.Args} {count : ℕ → ℕ} {t : ℕ}
    (h : RuntimeForest s count whole a) (hl : Init.layout whole a = true)
    (ht : t < 1024) (hm : Fill.CursorStable s u t) : RuntimeForest u count whole a := by
  induction whole generalizing a with
  | tip n => exact NodeRows.cursor h ht (Init.Args.tree (Init.layout_tip.mp hl).1) hm
  | join b n l r ihl ihr =>
    obtain ⟨ok,_,_,_,hL,hR⟩ := Init.layout_join.mp hl
    exact ⟨h.1.cursor ht (Init.Args.tree ok) hm,ihl h.2.1 hL,ihr h.2.2 hR⟩

theorem forest_enqueue {e s u : MachineState} {p : Word} {whole : Tr} {a : Init.Args}
    {count : ℕ → ℕ} {t id : ℕ} {h : Half} {z : Option VT × St}
    (f : RuntimeForest s count whole a) (hl : Init.layout whole a = true) (ht : t < 1024)
    (hd : Delivery e s p t id h z) (hn : id ≠ 0) (hm : u.mem = (enqueueChild s t id h).mem) :
    RuntimeForest u count whole a := by
  have node {tr : Tr} {b : Init.Args} (hb : b.t < 1024) (r : NodeRows s tr b (count b.t)) :
      NodeRows u tr b (count b.t) := by
    have h := r.enqueue ht hb hd.limit (hd.own hn) (hd.tail hn) (opp:=bucketThere s t id h)
    exact ⟨fun j hj e => (congrFun hm _).trans (h.header j hj e),(congrFun hm _).trans h.countWord⟩
  induction whole generalizing a with
  | tip n => exact node (Init.Args.tree (Init.layout_tip.mp hl).1) f
  | join b n l r ihl ihr =>
    obtain ⟨ok,_,_,_,hL,hR⟩ := Init.layout_join.mp hl
    exact ⟨node (Init.Args.tree ok) f.1,ihl f.2.1 hL,ihr f.2.2 hR⟩

theorem record_prefix_restrict {s : MachineState} {lo : ℕ} {xs ys : List Node}
    (h : RecordPrefix s lo ys) (hp : xs <+: ys) : RecordPrefix s lo xs := by
  intro i hi
  rw [hp.getElem hi]
  exact h i (hi.trans_le hp.length_le)

/-- Child histories include a possible final value that was examined but
rejected. The physical prefix retains that value even on a stalled call. -/
structure Histories (s : MachineState) (a : Init.Args) (b : ℕ) (l r : Tr) (h : Half) : Prop where
  leftRow : NodeRows s l (Init.left a b) (Replay.seen h.l).length
  rightRow : NodeRows s r (Init.right a b l) (Replay.seen h.r).length
  left : RecordPrefix s (loopGeometry a b l r).leftRecords (Replay.seen h.l)
  right : RecordPrefix s (loopGeometry a b l r).rightRecords (Replay.seen h.r)

theorem Histories.delivered {s : MachineState} {a : Init.Args} {b : ℕ} {l r : Tr} {h : Half}
    {live : Bool} {es : List Replay.Entry} (hmem : Histories s a b l r h)
    (hc : Replay.Cursor b l r es live h) :
    RecordPrefix s (loopGeometry a b l r).leftRecords (Replay.values h.xs) ∧
      RecordPrefix s (loopGeometry a b l r).rightRecords (Replay.values h.ys) :=
  ⟨record_prefix_restrict hmem.left hc.x.incl,record_prefix_restrict hmem.right hc.y.incl⟩

structure ParentMemory (s : MachineState) (a : Init.Args) (b n : ℕ) (l r : Tr)
    (es : List Replay.Entry) (h : Half) : Prop where
  parent : NodeRows s (.join b n l r) a es.length
  histories : Histories s a b l r h
  buckets : LocalBuckets s a.t (loopGeometry a b l r) h
  consumed : s.getMem (rowAddr a.t 6) = word (h.xs.length+h.ys.length)

theorem ParentMemory.cursor {s u : MachineState} {a : Init.Args} {b n : ℕ} {l r : Tr}
    {es : List Replay.Entry} {h : Half} (mem : ParentMemory s a b n l r es h) (ht : a.t < 512)
    (hL : (loopGeometry a b l r).leftRecords+(Replay.seen h.l).length ≤ 160000)
    (hR : (loopGeometry a b l r).rightRecords+(Replay.seen h.r).length ≤ 160000)
    (hs : Fill.CursorStable s u a.t) : ParentMemory u a b n l r es h := by
  have hlt : (Init.left a b).t < 1024 := by change 2*a.t < 1024;omega
  have hrt : (Init.right a b l).t < 1024 := by change 2*a.t+1 < 1024;omega
  exact ⟨mem.parent.cursor (by omega) (by omega) hs,
    ⟨mem.histories.leftRow.cursor (by omega) hlt hs,mem.histories.rightRow.cursor (by omega) hrt hs,
      prefix_cursor mem.histories.left (by omega) hL hs,prefix_cursor mem.histories.right (by omega) hR hs⟩,
    local_buckets_cursor mem.buckets ht hs,
    (cursor_row_read (t:=a.t) (c:=a.t) (i:=6) (by omega) (by omega)
      (by decide) (Or.inr (by decide)) hs).trans mem.consumed⟩

private theorem rows_memEq {s u : MachineState} {tr : Tr} {a : Init.Args} {n : ℕ}
    (h : NodeRows s tr a n) (hm : u.mem = s.mem) : NodeRows u tr a n :=
  ⟨fun j hj hslot => (congrFun hm _).trans (h.header j hj hslot),(congrFun hm _).trans h.countWord⟩

private theorem rows_after_enqueue {e s u : MachineState} {p : Word} {t id : ℕ}
    {h : Half} {z : Option VT × St} {tr : Tr} {a : Init.Args} {n : ℕ}
    (hr : NodeRows s tr a n) (ha : a.t < 1024) (ht : t < 1024)
    (hd : Delivery e s p t id h z) (hi : id ≠ 0) (hm : u.mem = (enqueueChild s t id h).mem) : NodeRows u tr a n :=
  rows_memEq (hr.enqueue ht ha hd.limit (hd.own hi) (hd.tail hi)) hm

/-- The reply already contains the new records. The append makes the
bucket and consumed-prefix fields agree with the accepted ideal cursor. -/
theorem parent_after_append {e s u : MachineState} {p : Word} {a : Init.Args} {b n id : ℕ} {l r : Tr}
    {es : List Replay.Entry} {h : Half} {st : St} {x : VT} (ht : a.t < 512)
    (hin : AppendInputs s a.t b (loopGeometry a b l r) h st x id)
    (hc : Replay.Cursor b l r es true (accept b h x st))
    (hrow : NodeRows s (.join b n l r) a es.length) (hist : Histories s a b l r (accept b h x st))
    (hd : Delivery e s p a.t id h (some x,st)) (hm : u.mem = (enqueueChild s a.t id h).mem)
    (hb : LocalBuckets u a.t (loopGeometry a b l r) (accept b h x st)) :
    ParentMemory u a b n l r es (accept b h x st) := by
  have hne : id ≠ 0 := by intro he;have := hd.zero.mp he;cases this
  have hL := congrArg List.length (hc.x.all rfl)
  have hR := congrArg List.length (hc.y.all rfl)
  simp only [Replay.values,List.length_map] at hL hR
  have hl : (loopGeometry a b l r).leftRecords+(Replay.seen (accept b h x st).l).length ≤ 160000 :=
    hL ▸ hb.left.count
  have hr : (loopGeometry a b l r).rightRecords+(Replay.seen (accept b h x st).r).length ≤ 160000 :=
    hR ▸ hb.right.count
  have hcount : u.getMem (rowAddr a.t 6) = word (h.xs.length+h.ys.length+1) := by
    rw [show u.getMem (rowAddr a.t 6) = (enqueueChild s a.t id h).getMem (rowAddr a.t 6) from congrFun hm _,
      enqueueChild,enqueue_row (by omega) hd.limit (hd.own hne) (by omega) (by decide : 6 < 14) (hd.tail hne),
      if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl⟩,hin.count]
    exact bv_ofNat_add _ _
  refine ⟨rows_after_enqueue hrow (by omega) (by omega) hd hne hm,
    ⟨rows_after_enqueue hist.leftRow (by change 2*a.t < 1024;omega) (by omega) hd hne hm,
      rows_after_enqueue hist.rightRow (by change 2*a.t+1 < 1024;omega) (by omega) hd hne hm,
      prefix_enqueue hl hist.left (by omega) hd hne hm,prefix_enqueue hr hist.right (by omega) hd hne hm⟩,
    hb,?_⟩
  rw [hcount]
  congr 1
  by_cases hs : h.xs.length = h.ys.length <;> simp [accept,hs] <;> omega

theorem root_post_of_history {R : Search.Reserve} {s u : MachineState} {xs : List Leaf}
    {z : Bool × Half} {d : ℕ} (hm : KeepsAbove 16776704 s u)
    (hist : Histories u Init.root 19 (subTree 0) (subTree 1) z.2)
    (hc : Replay.Cursor 19 (subTree 0) (subTree 1) [] z.1 z.2)
    (hf : z.2.q = [] → Replay.Cursor 19 (subTree 0) (subTree 1) [] false z.2 → R u xs z.2 d) :
    RootPost R s u xs z d := by
  obtain ⟨hL,hR⟩ := hist.delivered hc
  exact ⟨hm,hL,hR,hf⟩

/-- The auxiliary bucket arrays are outside the record-and-row region
covered by Publication. -/
def BucketAux (s u : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 114512 ∨ (7281064 ≤ q.toNat ∧ q.toNat < 7313504) →
    u.getMem q = s.getMem q

/-- The tip trace leaves both bucket arrays untouched, including during
a duplicate publication. -/
theorem tip_bucket_aux {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {lo fee d r : ℕ} {z : Option VT × St} (_hp : ChildStack p) (hstack : 7313504 ≤ (insertStack p).toNat)
    (h : Insert.TipEffect s (insertStack p) a vs lo fee d u z r) : BucketAux s u := by
  intro q hq
  by_cases hv : vs.length < 12
  · obtain ⟨w,x,⟨v,hsv,hpost,_⟩,huw,_⟩ := if_pos hv ▸ h.2
    obtain ⟨m,hvm,_,_,before,hh,hc⟩ := hpost
    exact (congrFun huw q).trans ((hc.stable q (by omega)).trans
      ((hh.mem q (Or.inl (by omega))).trans ((hvm q (Or.inl (by omega))).trans (hsv q (Or.inl (by omega))))))
  · exact congrFun (if_neg hv ▸ h.2).1 q

private theorem aux_word32 {s u : MachineState} {b n i : ℕ} (h : BucketAux s u)
    (hr : room32 b n) (hi : i < n) (hb : b+4*n ≤ 114512 ∨ 7281064 ≤ b ∧ b+4*n ≤ 7313504) :
    u.getWord32 (ptr32 b i) = s.getWord32 (ptr32 b i) := by
  have ha := hr.1
  rw [MachineState.getWord32,h _ (by rw [alignToDword_toNat,ptr32_nat hr hi.le];omega)]
  rfl

/-- Publishing a descendant's record preserves an ancestor bucket table
whenever the fresh ID is outside the ancestor's delivered prefix. -/
theorem bucket_table_publication {s u : MachineState} {t id c bid m lo n : ℕ} {x : Node}
    (h : BucketTable s c bid m lo n) (ht : t < 1024) (hc : c < 1024)
    (hid : id < 160000) (hp : Publication s u t id x) (haux : BucketAux s u) (hout : id < lo ∨ lo+n ≤ id) :
    BucketTable u c bid m lo n := by
  have hrow := row_nat ht (by decide : 7 < 14)
  have row (j : ℕ) (hj : j = 12 ∨ j = 13) : u.getMem (rowAddr c j) = s.getMem (rowAddr c j) := by
    have ha := row_nat hc (by omega : j < 14)
    exact hp.rest _ (by omega) (by omega) (Init.row_distinct hc ht (by omega) (by decide) (Or.inr (by omega)))
      (Or.inl (by omega))
  have hl := h.count
  have val (j : ℕ) (hj : j < n) : u.getMem (valPtr (lo+j)) = s.getMem (valPtr (lo+j)) := by
    have ha := value_nat (show lo+j < 160000 by omega)
    apply hp.rest _ (by omega) (by omega) _ (by omega)
    rw [ne_eq,BitVec.toNat_eq,ha,hrow]
    omega
  have link (i : ℕ) (hi : i < 160000) :
      u.getWord32 (ptr32 Fill.nextBase i) = s.getWord32 (ptr32 Fill.nextBase i) := by
    have ha : (alignToDword (ptr32 Fill.nextBase i)).toNat = 5201064+4*i-(4*i)%8 := by
      rw [alignToDword_toNat,ptr32_nat Fill.roomNext hi.le]
      unfold Fill.nextBase
      omega
    rw [MachineState.getWord32,hp.rest _ (by omega) (by omega) _ (by omega)]
    · rfl
    · rw [ne_eq,BitVec.toNat_eq,ha,hrow]
      omega
  refine ⟨(row 12 (Or.inl rfl)).trans h.offset,(row 13 (Or.inr rfl)).trans h.size,h.bits,h.room,h.first,h.count,?_⟩
  intro b hlow hhigh
  have hs : partition u c lo n b = partition s c lo n b := by
    unfold partition
    apply List.filter_congr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    simp only [Fill.bucket,Fill.bucketWord,row 13 (Or.inr rfl),row 12 (Or.inl rfl),val j (List.mem_range.mp hj)]
  rw [hs]
  obtain ⟨hlinks,hhead,htail⟩ := h.lists b hlow hhigh
  have hb : b < 8110 := hhigh.trans_le h.room
  have preserve (ys : List ℕ) (hy : Links s Fill.nextBase ys) : Links u Fill.nextBase ys := by
    induction ys with
    | nil => trivial
    | cons i is ih => exact ⟨hy.1,hy.2.1,(link i hy.2.1).trans hy.2.2.1,ih hy.2.2.2⟩
  refine ⟨preserve _ hlinks,(aux_word32 haux room_keys hb (by decide)).trans hhead,?_⟩
  · intro hne
    unfold Fill.tailId at *
    rw [aux_word32 haux Fill.roomHits hb (by decide)]
    exact htail hne

theorem tip_preserves_buckets {entry u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {lo fee d r t : ℕ} {z : Option VT × St} {g : BucketGeometry} {h : Half}
    (hp : ChildStack p) (hs : 7313504 ≤ (insertStack p).toNat) (ht : t < 512) (ha : a.t < 1024)
    (hi : lo+vs.length < 160000)
    (hl : lo+vs.length < g.leftRecords ∨ g.leftRecords+h.xs.length ≤ lo+vs.length)
    (hr : lo+vs.length < g.rightRecords ∨ g.rightRecords+h.ys.length ≤ lo+vs.length)
    (hb : LocalBuckets entry t g h) (he : Insert.TipEffect entry (insertStack p) a vs lo fee d u z r) :
    LocalBuckets u t g h := by
  by_cases hfull : vs.length < 12
  · obtain ⟨x,hpub,_,_⟩ := tip_publication hp ha hi he hfull
    have aux := tip_bucket_aux hp hs he
    exact ⟨bucket_table_publication hb.left ha (by omega) hi hpub aux hl,
      bucket_table_publication hb.right ha (by omega) hi hpub aux hr⟩
  · exact local_buckets_cursor hb ht (fun q _ => congrFun (if_neg hfull ▸ he.2).1 q)

/-- The join's post-fill instructions preserve the auxiliary arrays
provided its recursive fill does. Pair bindings are disjoint from both. -/
theorem join_bucket_aux {s u : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo d r : ℕ} {pick : Pick} {F : Insert.FillEffect} {z : Option VT × St}
    (hstack : 7313504 ≤ (insertStack p).toNat) (hi : lo+j.es.length < 160000)
    (h : Insert.JoinEffect s (insertStack p) a j lo d pick F u z r)
    (hfill : ∀ v b k, F v b k → BucketAux s v) : BucketAux s u := by
  intro addr ha
  by_cases hs : j.es.length < j.n
  · rcases if_pos hs ▸ h.2 with ⟨v,b,hf,_,hm,_⟩ | ⟨w,b,x,hc,hm,_⟩
    · exact (congrFun hm _).trans (hfill v b _ hf addr ha)
    · obtain ⟨v,v',h,d',head,tail,fee,q,is,_,_,hf,ready,_,hvv',hmiss,_,_⟩ := hc
      obtain ⟨m,n,hpre,hbind,_,_,before,hh,hcreated⟩ := hmiss
      have hhi : q.hi < 160000 := by rw [ready.upper];exact hi
      have hbound := Insert.bindings (s:=m) hhi (Pairs.hash_lt q a.t) (headId is)
      exact (congrFun hm _).trans ((hcreated.stable addr (by omega)).trans
        ((hh.mem addr (Or.inl (by omega))).trans ((congrFun hbind _).trans
          ((hbound addr (by omega)).trans ((hpre addr (Or.inl (by omega))).trans
            ((congrFun hvv' _).trans (hfill v (true,h) d' hf addr ha)))))))
  · exact congrFun (if_neg hs ▸ h.2).1 addr

/-- The parent still owns the old bucket lists when the requested child
stalls. Its unpublished examination is retained only in the child history. -/
theorem parent_after_reject {s v u : MachineState} {a : Init.Args} {b n off : ℕ} {l r : Tr}
    {es : List Replay.Entry} {h : Half} {st : St} {ids : List ℕ} (ht : a.t < 512)
    (c : CursorMemory s a.t off ids h
      (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords))
    (he : h.q = []) (hp : NodeRows v (.join b n l r) a es.length)
    (hist : Histories v a b l r (reject h st)) (hb : LocalBuckets v a.t (loopGeometry a b l r) h)
    (hcount : v.getMem (rowAddr a.t 6) = s.getMem (rowAddr a.t 6))
    (hoff : v.getMem (rowAddr a.t 9) = s.getMem (rowAddr a.t 9))
    (hcur : v.getMem (rowAddr a.t 8) = 0) (hm : u.mem = v.mem) :
    ParentMemory u a b n l r es (reject h st) ∧
      CursorMemory u a.t off [] (reject h st)
        (contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords) := by
  have cur := rejected_cursor (st:=st) c he hcount hoff hcur hm
  have hs : (reject h st).xs = h.xs ∧ (reject h st).ys = h.ys := by
    by_cases hi : h.xs.length = h.ys.length <;> simp [reject,hi]
  have hb' := local_buckets_cursor hb ht (fun q _ => congrFun hm q)
  exact ⟨⟨rows_memEq hp hm,
    ⟨rows_memEq hist.leftRow hm,rows_memEq hist.rightRow hm,
      fun j hj => by simpa only [KeyRoot.stored,MachineState.getMem,hm] using hist.left j hj,
      fun j hj => by simpa only [KeyRoot.stored,MachineState.getMem,hm] using hist.right j hj⟩,
    ⟨hs.1.symm ▸ hb'.left,hs.2.symm ▸ hb'.right⟩,cur.count⟩,cur⟩

/-- The full allocated range of either child stays below the record limit. -/
theorem geometry_record_room {a : Init.Args} {b n : ℕ} {l r : Tr}
    (ht : 0 < a.t) (hroom : a.tid+Init.values (.join b n l r) ≤ 160000) :
    let g := loopGeometry a b l r
    g.leftRecords+g.leftCap ≤ 160000 ∧ g.rightRecords+g.rightCap ≤ 160000 := by
  have hlt : (Init.left a b).t ≠ 1 := by change 2*a.t ≠ 1;omega
  have hrt : (Init.right a b l).t ≠ 1 := by change 2*a.t+1 ≠ 1;omega
  have hl := (record_range_bounds (own_range_mem (tr:=l) hlt)).2
  have hr := (record_range_bounds (own_range_mem (tr:=r) hrt)).2
  have hl' := full_value_room l
  have hr' := full_value_room r
  simp only [RecordRange.last,ownRange] at hl hr
  simp only [loopGeometry,Init.base,if_neg hlt,if_neg hrt]
  simp only [Init.left,Init.right] at hl hr ⊢
  simp only [Init.values] at hroom
  constructor <;> omega

theorem next_record_room {a : Init.Args} {b n : ℕ} {l r : Tr} {es : List Replay.Entry}
    {h : Half} {st : St} {x : VT}
    (ht : 0 < a.t) (hroom : a.tid+Init.values (.join b n l r) ≤ 160000)
    (hc : Replay.Cursor b l r es true (accept b h x st)) :
    nextRecord (loopGeometry a b l r) h < 160000 := by
  obtain ⟨hl,hr⟩ := geometry_record_room ht hroom
  obtain ⟨_,_,hl',hr'⟩ := delivered_history hc
  by_cases hs : h.xs.length = h.ys.length
  · simp only [accept,if_pos hs,List.length_append,List.length_singleton] at hl'
    rw [nextRecord,if_pos hs]
    change (loopGeometry a b l r).leftRecords+l.cap ≤ 160000 at hl
    omega
  · simp only [accept,if_neg hs,List.length_append,List.length_singleton] at hr'
    rw [nextRecord,if_neg hs]
    change (loopGeometry a b l r).rightRecords+r.cap ≤ 160000 at hr
    omega

end Storage
end Plan
end Queue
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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

/-- Reverse the seen-chain accounting as a lazy record is published.
The rest of the batch credit is unchanged. -/
def reserve (c : ℕ → ℕ) := BatchBudget.need [] topSlots c + rootBatchReserve

def bump (c : ℕ → ℕ) (t : ℕ) := fun i => if i = t then c i+1 else c i

theorem StillLazy.bounded {c : ℕ → ℕ} (h : StillLazy c topSlots) :
    ∀ r ∈ topSlots, c r.tree ≤ 2*r.cap := by
  intro r hr
  have := h r hr;omega

theorem StillLazy.allocated {c : ℕ → ℕ} (h : StillLazy c topSlots) :
    ∀ r ∈ topSlots, c r.tree ≤ r.profile.values := by
  intro r hr
  have := h r hr
  rw [SlotRow.profile]
  split
  · exact this
  simp only [Budget.record];omega

theorem StillLazy.bump {c : ℕ → ℕ} {r : SlotRow} (h : StillLazy c topSlots)
    (hr : r ∈ topSlots) (lt : c r.tree < r.cap) : StillLazy (bump c r.tree) topSlots := by
  intro q hq
  rw [BatchPlan.bump]
  split
  · rename_i eq
    rw [top_row_unique hq hr eq];exact lt
  exact h q hq

theorem charge_debit {c : ℕ → ℕ} {r : SlotRow} {pre post : List SlotRow}
    (h : StillLazy c topSlots) (order : pre++r::post = topSlots) (lt : c r.tree < r.cap) :
    Budget.seenCharge (BatchBudget.totalCount c) (c r.tree) (slotsProfile post).lazySlots +
      reserve (bump c r.tree) = reserve c := by
  have mem : r ∈ topSlots := order ▸ List.mem_append_right _ List.mem_cons_self
  have h' := h.bump mem lt
  let a : Queue.Plan.SeenAllowance := ⟨r.tree,r.profile.values,0+(slotsProfile post).lazySlots⟩
  have ref : a ∈ rootSeenAllowances := by
    rw [← RootCredit.root_allowances,← order,RootCredit.allowances_append]
    exact List.mem_append_right _ List.mem_cons_self
  have step := Queue.Plan.seen_debit_step (count:=c) Queue.Plan.root_seen_unique ref
  change Queue.Plan.seenDebit rootSeenAllowances (bump c r.tree) =
    Queue.Plan.seenDebit rootSeenAllowances c +
      Budget.seenCharge (countSum rootSeenAllowances c) (c r.tree) (0+(slotsProfile post).lazySlots) at step
  rw [RootCredit.root_count_sum,zero_add] at step
  have h₁ := RootCredit.root_remaining_add h.allocated
  have h₂ := RootCredit.root_remaining_add h'.allocated
  have before := RootCredit.fallback_identity_lazy h
  have rest := RootCredit.fallback_identity_lazy h'
  unfold reserve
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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

theorem lazy_scan {c : ℕ → ℕ} {r : SlotRow} {pre post : List SlotRow}
    (h : StillLazy c topSlots) (order : pre++r::post = topSlots) :
    localSeenFee (treeShape 3) Init.root c r.lo (c r.tree) ≤
      Budget.seenCharge (BatchBudget.totalCount c) (c r.tree) (slotsProfile post).lazySlots := by
  let pool := slotPool topSlots (fun q => c q.tree)
  have nodup : pool.Nodup := slotPool_nodup Budget.top_slots_order h.bounded
  have length : pool.length = BatchBudget.totalCount c := slotPool_length _ _
  have later := Budget.seen_chain_after (counts:=fun q => c q.tree) (pre:=pre) (post:=post) (atRow:=r)
    (by rw [order];exact Budget.top_slots_order) nodup
    (fun q hq => h.bounded q (order ▸ List.mem_append_left _ hq))
    (fun q hq => h q (order ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
    (fun i hi => by rw [order];exact mem_slotPool.mp hi)
  have localSize :
      (pool.filter (fun i => decide (r.lo ≤ i ∧ i < r.lo+c r.tree))).length ≤ c r.tree := by
    have incl : (pool.filter (fun i => decide (r.lo ≤ i ∧ i < r.lo+c r.tree))) ⊆
        (List.range (c r.tree)).map (r.lo+·) := by
      intro i hi
      have hh := of_decide_eq_true (List.mem_filter.mp hi).2
      exact List.mem_map.mpr ⟨i-r.lo,List.mem_range.mpr (by omega),by omega⟩
    simpa only [List.length_map,List.length_range] using (nodup.filter _).length_le_of_subset incl
  unfold localSeenFee
  rw [root_pool_eq h.bounded]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ length.le)
    (Nat.mul_le_mul_left _ localSize)) later

theorem reserve_publish {c : ℕ → ℕ} {r : SlotRow}
    (h : StillLazy c topSlots) (hr : r ∈ topSlots) (lt : c r.tree < r.cap) :
    localSeenFee (treeShape 3) Init.root c r.lo (c r.tree) +
      reserve (bump c r.tree) ≤ reserve c := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hr
  exact (Nat.add_le_add_right (lazy_scan h eq.symm) _).trans (charge_debit h eq.symm lt).le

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyCharge

/-- One more attempt remains payable even at capacity. -/
def attempts (cap used : ℕ) := 600*(cap+1-used)

/-- Each dispatch consumes one child position or stops the loop. -/
def calls (l r x y : ℕ) := 100*(l+r+1-(x+y))

def node (cap used l r x y pending L R : ℕ) :=
  attempts cap used + comparisonReserve l r x y pending + calls l r x y + L + R

def fresh : Tr → ℕ
  | .tip n => attempts n 0
  | .join _ n l r => node n 0 l.cap r.cap 0 0 0 (fresh l) (fresh r)

theorem fresh_bound {tr : Tr} {a : Init.Args}
    (site : SubtreeAt (treeShape 3) Init.root tr a) (lt : 1 < a.t) (side : Bool) :
    fresh tr + 100*tr.cap ≤ 2000*(Budget.profile tr side).values +
      23*(Budget.profile tr side).products := by
  have pos := BatchBudget.top_cap_pos (slot_of_subtree site lt.ne')
  rw [slotOf_cap] at pos
  induction tr generalizing a side with
  | tip n =>
    simp only [fresh,attempts,Budget.profile,Tr.cap] at *
    omega
  | join b n l r il ir =>
    have hl : SubtreeAt (treeShape 3) Init.root l (Init.left a b) := nested site (.left (.here _ _))
    have hr : SubtreeAt (treeShape 3) Init.root r (Init.right a b l) := nested site (.right (.here _ _))
    have ltL : 1 < (Init.left a b).t := by change 1 < 2*a.t;omega
    have ltR : 1 < (Init.right a b l).t := by change 1 < 2*a.t+1;omega
    have pl := BatchBudget.top_cap_pos (slot_of_subtree hl ltL.ne')
    have pr := BatchBudget.top_cap_pos (slot_of_subtree hr ltR.ne')
    rw [slotOf_cap] at pl pr
    have lcost := il hl ltL false pl
    have rcost := ir hr ltR true pr
    change 0 < n at pos
    simp only [fresh,node,attempts,comparisonReserve,calls,Budget.profile,Budget.append,Budget.record,show (Tr.join b n l r).cap = n from rfl,
      Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    omega

def loopCost (c : ℕ → ℕ) (k l r x y L R : ℕ) :=
  reserve c + k + calls l r x y + L + R

theorem initial :
    loopCost (fun _ => 0) 0 (subTree 0).cap (subTree 1).cap 0 0
      (fresh (subTree 0)) (fresh (subTree 1)) ≤ Queue.Plan.rootExtraBudget := by
  have left : SubtreeAt (treeShape 3) Init.root (subTree 0) RootCaller.leftArgs := by
    rw [root_shape];exact .left (.here _ _)
  have right : SubtreeAt (treeShape 3) Init.root (subTree 1) RootCaller.rightArgs := by
    rw [root_shape];exact .right (.here _ _)
  have l := fresh_bound left (by decide) false
  have r := fresh_bound right (by decide) true
  have h := RootCredit.fallback_funded (counts:=fun _ => 0) (overhead:=212)
    (fun _ _ => Nat.zero_le _) (by decide)
  have k := Queue.Plan.root_extra_parts
  simp only [Queue.Plan.rootBudget] at k
  unfold loopCost reserve rootBatchReserve calls
  simp only [Budget.top,Budget.append] at h k ⊢
  omega

end LazyCharge

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace BatchPlan
namespace LazyTip
open Init (word rowAddr row_nat)
open Budget (SlotRow topSlots)
open Queue World Search.Insert PoolBridge
open S2769 (Tr St Half VT)
open BatchTip (RootUsed RootOwner)

private theorem row_before_records {t k : ℕ} (ht : t < 1024) (hk : k < 14) :
    (rowAddr t k).toNat < 1361064 := by
  rw [row_nat ht hk]
  omega

theorem publication_row {s u : MachineState} {t i q k : ℕ} {x : Node}
    (h : Publication s u t i x) (ht : t < 1024) (hq : q < 1024) (hk : k < 14)
    (he : q ≠ t ∨ k ≠ 7) :
    u.getMem (rowAddr q k) = s.getMem (rowAddr q k) := by
  have hq' := row_nat hq hk
  exact h.rest _ (by omega) (by omega) (Init.row_distinct hq ht hk (by decide) he) (Or.inl (by omega))

theorem publication_value {s u : MachineState} {t i j : ℕ} {x : Node}
    (h : Publication s u t i x) (ht : t < 1024) (hj : j < 160000) (he : j ≠ i) :
    KeyRoot.stored u j = KeyRoot.stored s j := by
  have hrow := row_before_records ht (by decide : 7 < 14)
  have h0 := value_nat hj
  have h1 := second_nat hj
  have old (q : Word) (ha : 1361064+24*j ≤ q.toNat) (hb : q.toNat < 1361064+24*(j+1)) :
      u.getMem q = s.getMem q := by
    have hn : q ≠ rowAddr t 7 := by rw [ne_eq,BitVec.toNat_eq];omega
    exact h.rest q (by omega) (by omega) hn (by omega)
  simp only [KeyRoot.stored,old _ (by omega : 1361064+24*j ≤ (valPtr j).toNat) (by omega),
    old _ (by omega : 1361064+24*j ≤ (valPtr j+8#64).toNat) (by omega)]

/-- Writes outside the chronological tip's reserved slot and flag prefix. -/
structure Frame (s u : MachineState) (t lo i sp : ℕ) : Prop where
  rows : ∀ q k, q < 1024 → k < 14 → q ≠ t ∨ k ≠ 7 →
    u.getMem (rowAddr q k) = s.getMem (rowAddr q k)
  record : ∀ j, j < 160000 → j ≠ i → KeyRoot.stored u j = KeyRoot.stored s j
  children : ∀ j, j < 160000 → j ≠ i → ∀ side, Pairs.child u j side = Pairs.child s j side
  flags : ∀ j, j < 160000 → j < lo ∨ i < j → u.getByte (Seen.flag j) = s.getByte (Seen.flag j)
  pairs : ChainsSame s u
  next : ∀ j < 160000, u.getWord32 (ptr32 Fill.nextBase j) = s.getWord32 (ptr32 Fill.nextBase j)
  buckets : ∀ q : Word, q.toNat < 114512 ∨ (7281064 ≤ q.toNat ∧ q.toNat < 7313504) →
    u.getMem q = s.getMem q
  above : KeepsAbove sp s u

theorem tip_frame {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {lo f d r : ℕ} {z : Option VT × St} (hp : ChildStack p)
    (space : 7313504 ≤ (insertStack p).toNat) (ht : a.t < 1024) (hi : lo+vs.length < 160000)
    (h : Insert.TipEffect s (insertStack p) a vs lo f d u z r) :
    Frame s u a.t lo (lo+vs.length) p.toNat := by
  by_cases hs : vs.length < 12
  · obtain ⟨x,hpub,_,_⟩ := tip_publication hp ht hi h hs
    obtain ⟨out,x,⟨v,hsv,hpost,_⟩,hm,_⟩ := if_pos hs ▸ h.2
    obtain ⟨m,hvm,_,_,before,hh,hc⟩ := hpost
    have hs' := hp.low
    have old (q : Word) (hq : q.toNat < (insertStack p).toNat) :
        before.getMem q = s.getMem q :=
      (hh.mem q (Or.inl (by omega))).trans ((hvm q (Or.inl (by omega))).trans (hsv q (Or.inl (by omega))))
    have reads {base n : ℕ} (hr : room32 base n) (j : ℕ) (hj : j < n)
        (hb : base+4*n ≤ (insertStack p).toNat)
        (h0 : base+4*n ≤ 1246360 ∨ 6001064 ≤ base)
        (h1 : base+4*n ≤ 1246360 ∨ 1361064 ≤ base)
        (h2 : base+4*n ≤ 984216 ∨ 1246360 ≤ base)
        (h3 : base+4*n ≤ 6641064 ∨ 7281064 ≤ base) :
        u.getWord32 (ptr32 base j) = s.getWord32 (ptr32 base j) := by
      have hout : u.getWord32 (ptr32 base j) = out.getWord32 (ptr32 base j) := by
        simp only [MachineState.getWord32,MachineState.getMem,hm]
      rw [hout,created_pair_reads hc ht hi hr hj h0 h1 h2 h3]
      have mem := old (alignToDword (ptr32 base j)) (by
        rw [alignToDword_toNat,ptr32_nat hr hj.le]
        omega)
      simp only [MachineState.getWord32,mem]
    refine ⟨fun _ _ hq hk he => publication_row hpub ht hq hk he,
      fun _ hj he => publication_value hpub ht hj he,
      fun _ hj he => publication_old_child hpub ht hj he,?_,⟨?_,?_⟩,?_,?_,tip_keeps hp h⟩
    · intro j hj hne
      have hout : u.getByte (Seen.flag j) = out.getByte (Seen.flag j) := by
        simp only [MachineState.getByte,MachineState.getMem,hm]
      rw [hout,BatchTip.created_flag_outside ht hj hi (by omega) hne hc,
        Insert.byte_unchanged hj (fun q _ hq => old q (by omega))]
    · exact fun j hj => reads Pairs.roomHead j hj (by omega) (by decide) (by decide) (by decide) (by decide)
    · exact fun j hj => reads Pairs.roomNext j hj (by omega) (by decide) (by decide) (by decide) (by decide)
    · intro j hj
      have align := alignToDword_toNat (ptr32 Fill.nextBase j)
      rw [ptr32_nat Fill.roomNext hj.le] at align
      change (alignToDword (ptr32 Fill.nextBase j)).toNat = 5201064+4*j-(5201064+4*j)%8 at align
      have hrow := row_before_records ht (by decide : 7 < 14)
      have hf := hpub.rest (alignToDword (ptr32 Fill.nextBase j)) (by rw [align];omega)
        (by rw [align];omega) (by rw [ne_eq,BitVec.toNat_eq,align];omega) (Or.inr (by rw [align];omega))
      simp only [MachineState.getWord32,hf]
    · intro q hq
      exact (congrFun hm q).trans ((hc.stable q (by omega)).trans (old q (by omega)))
  · have hm := (if_neg hs ▸ h.2).1
    exact ⟨fun _ _ _ _ _ => congrFun hm _,fun _ _ _ => by simp only [KeyRoot.stored,MachineState.getMem,hm],
      fun _ _ _ _ => by simp only [Pairs.child,MachineState.getWord32,MachineState.getMem,hm],
      fun _ _ _ => by simp only [MachineState.getByte,MachineState.getMem,hm],
      ⟨fun _ _ => by simp only [MachineState.getWord32,MachineState.getMem,hm],
        fun _ _ => by simp only [MachineState.getWord32,MachineState.getMem,hm]⟩,
      fun _ _ => by simp only [MachineState.getWord32,MachineState.getMem,hm],
      fun _ _ => congrFun hm _,tip_keeps hp h⟩

/-- A native tip publishes whenever the old row has room, including
when its result is suppressed because the value is a duplicate. -/
def countsAfter (counts : ℕ → ℕ) (t n : ℕ) : ℕ → ℕ :=
  if n < 12 then fun q => if q = t then counts q+1 else counts q
  else counts

private theorem base_lower {a : Init.Args} (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) :
    2 ≤ Init.base (.tip 12) a := by
  have h := (Budget.top_slots_range (tip_slot_member hs)).1
  exact h

private theorem used_fresh {a : Init.Args} {counts : ℕ → ℕ} {n : ℕ}
    (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hn : counts a.t = n)
    (hb : n < 12) (bounds : ∀ q ∈ topSlots, counts q.tree ≤ 2*q.cap) :
    RootOwner (Init.base (.tip 12) a+n) = a.t ∧
      ¬ Used topSlots (fun q => counts q.tree) (Init.base (.tip 12) a+n) := by
  have hne := (Init.layout_tip.mp (BatchTip.layout_of_subtree hs Init.top_layout)).2.2.2
  have hsize : counts a.t < 2*(Tr.tip 12).cap := by rw [hn];change n < 24;omega
  have hnew := hs.next_record (count:=counts) hne hsize
  change RootOwner (Init.base (.tip 12) a+counts a.t) = a.t ∧
    ¬ RootUsed counts (Init.base (.tip 12) a+counts a.t) at hnew
  rwa [hn,← used_eq_root counts bounds] at hnew

private theorem allocation {a : Init.Args} {counts : ℕ → ℕ} {n : ℕ}
    (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hn : counts a.t = n) (hb : n < 12)
    (bounds : ∀ q ∈ topSlots, counts q.tree ≤ 2*q.cap) :
    BatchPlan.Allocation topSlots (fun q => counts q.tree)
      (fun q => countsAfter counts a.t n q.tree) (tipSlot a) := by
  have here := tip_slot_member hs
  refine ⟨here,by simp [countsAfter,hb],?_,?_⟩
  · intro q hq hne
    have ht : q.tree ≠ a.t := fun h => hne (top_row_unique hq here h)
    simp [countsAfter,hb,ht]
  · intro q hq h
    apply (used_fresh hs hn hb bounds).2
    rw [← hn]
    exact ⟨q,hq,h⟩

private theorem other_span {a : Init.Args} {counts : ℕ → ℕ} {n i : ℕ} {q : SlotRow}
    (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hb : n ≤ 12)
    (hm : q ∈ topSlots) (ht : q.tree ≠ a.t) (hq : counts q.tree ≤ 2*q.cap)
    (hi : q.Contains (counts q.tree) i) :
    i < Init.base (.tip 12) a ∨ Init.base (.tip 12) a+n < i := by
  by_contra! h
  have own := root_owner hm ⟨hi.1,by have := hi.2;omega⟩
  have eq : RootOwner i = a.t := root_owner (tip_slot_member hs)
    (show Init.base (.tip 12) a ≤ i ∧ i < Init.base (.tip 12) a+24 from ⟨h.1,by omega⟩)
  exact ht (own.symm.trans eq)

theorem Frame.suffix {s u : MachineState} {p : Word} {a : Init.Args} {counts : ℕ → ℕ} {n : ℕ}
    {todo : List SlotRow} {xs : List Leaf}
    (st : Progress s counts 2 xs) (hs : SubtreeAt (treeShape 3) Init.root (.tip 12) a)
    (hn : counts a.t = n) (hb : n ≤ 12) (sub : todo ⊆ topSlots)
    (hne : ∀ q ∈ todo, q.tree ≠ a.t)
    (fr : Frame s u a.t (Init.base (.tip 12) a) (Init.base (.tip 12) a+n) p.toNat) :
    Suffix s u counts (countsAfter counts a.t n) 2 todo := by
  have safe (i : ℕ) (hi : Protected topSlots (fun q => counts q.tree) 2 i) :
      i ≠ Init.base (.tip 12) a+n := by
    rcases hi with low | used
    · have := base_lower hs
      omega
    · rintro rfl
      obtain ⟨q,hq,hl,hh⟩ := used
      by_cases he : q.tree = a.t
      · have eq := top_row_unique hq (tip_slot_member hs) he
        subst q
        change Init.base (.tip 12) a+n < Init.base (.tip 12) a+counts a.t at hh
        omega
      · have := other_span hs hb hq he (st.bounds q hq) ⟨hl,hh⟩
        omega
  refine ⟨?_,?_,fun i hi hid => value_stored (fr.record i hid (safe i hi)),?_,?_⟩
  · intro q hq
    unfold countsAfter
    split
    · dsimp only
      rw [if_neg (hne q hq)]
    · rfl
  · intro q hq k hk
    exact fr.rows q.tree k (slot_tree_bound (sub hq)) hk (.inl (hne q hq))
  · intro q hq i hi side
    have last := other_span hs hb (sub hq) (hne q hq) (st.bounds _ (sub hq)) hi
    exact fr.children i (slot_id_bound (sub hq) (st.bounds _ (sub hq)) hi) (by omega) side
  · intro q hq i hi
    have hq' := sub hq
    exact fr.flags i (slot_id_bound hq' (st.bounds _ hq') hi)
      (other_span hs hb hq' (hne q hq) (st.bounds _ hq') hi)

theorem Frame.environment {s u : MachineState} {t lo i sp : ℕ} {xs : List Leaf}
    (fr : Frame s u t lo i sp) (h : KeyEnvironment s xs) (spHigh : sp ≤ 16776888) :
    KeyEnvironment u xs := by
  refine ⟨⟨h.leaves.len,?_⟩,?_,(fr.above 16776888 spHigh).trans h.deep⟩
  · intro j hj
    rw [leafWords,fr.buckets _ (Or.inl (by rw [leaf_addr hj.le];omega)),
      fr.buckets _ (Or.inl (by rw [leaf_mid hj];omega))]
    exact h.leaves.data j hj
  · rw [MachineState.getByte,fr.buckets _ (Or.inl (by decide))]
    exact h.level

private theorem after_bounds {a : Init.Args} {counts : ℕ → ℕ} {n : ℕ}
    (site : SubtreeAt (treeShape 3) Init.root (.tip 12) a) (hn : counts a.t = n) (hb : n < 12)
    (bound : ∀ q ∈ topSlots, counts q.tree ≤ 2*q.cap)
    (tip_bound : ∀ q ∈ topSlots, q.tip = true → counts q.tree ≤ q.cap) :
    (∀ q ∈ topSlots, countsAfter counts a.t n q.tree ≤ 2*q.cap) ∧
      (∀ q ∈ topSlots, q.tip = true → countsAfter counts a.t n q.tree ≤ q.cap) := by
  have step (q : SlotRow) (hq : q ∈ topSlots) (he : q.tree = a.t) :
      countsAfter counts a.t n q.tree ≤ q.cap := by
    have eq := top_row_unique hq (tip_slot_member site) he
    rw [countsAfter,if_pos hb,if_pos he,he,hn,eq]
    change n+1 ≤ 12
    omega
  refine ⟨?_,?_⟩
  · intro q hq
    by_cases he : q.tree = a.t
    · exact (step q hq he).trans (by omega)
    · rw [countsAfter,if_pos hb,if_neg he]
      exact bound q hq
  · intro q hq htip
    by_cases he : q.tree = a.t
    · exact step q hq he
    · rw [countsAfter,if_pos hb,if_neg he]
      exact tip_bound q hq htip

theorem progress_publish {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {counts : ℕ → ℕ} {xs : List Leaf} {f d r : ℕ} {z : Option VT × St}
    (st : Progress s counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root (.tip 12) a)
    (hn : counts a.t = vs.length) (hb : vs.length < 12) (hp : ChildStack p)
    (fr : Frame s u a.t (Init.base (.tip 12) a) (Init.base (.tip 12) a+vs.length) p.toNat)
    (spHigh : p.toNat ≤ 16776888)
    (he : Insert.TipEffect s (insertStack p) a vs (Init.base (.tip 12) a) f d u z r) :
    Progress u (countsAfter counts a.t vs.length) 2 xs := by
  let lo := Init.base (.tip 12) a
  have ht := Init.Args.tree (Init.layout_tip.mp (BatchTip.layout_of_subtree site Init.top_layout)).1
  obtain ⟨hl,hh⟩ := BatchTip.tip_range site
  have hi : lo+vs.length < 160000 := by omega
  obtain ⟨own,fresh⟩ := used_fresh site hn hb st.bounds
  have hnew := allocation site hn hb st.bounds
  obtain ⟨x,pub,_,_⟩ := tip_publication hp ht hi he hb
  have hseen := st.family.seen.tip_return hp ht ⟨by omega,hi⟩ own fresh he
  have hs : SeenPartition u RootOwner (Used topSlots (fun q => countsAfter counts a.t vs.length q.tree)) := by
    rw [hnew.used_eq,slotOf_tree,slotOf_base,hn]
    simpa only [hb,true_and] using hseen
  obtain ⟨bounds,tip_bound⟩ := after_bounds site hn hb st.bounds st.tip_bound
  refine ⟨?_,st.family.tips fr.pairs hs ?_ ?_ ?_,fr.environment st.environment spHigh,bounds,tip_bound⟩
  · rw [countsAfter,if_pos hb]
    exact st.forest.publication Init.top_layout ht pub
  · intro i hi'
    rw [hnew.used_eq]
    exact Or.inl hi'
  · intro q hq htip
    apply hnew.rest q hq
    rintro rfl
    exact Bool.noConfusion htip
  · intro i hprotected hib
    have hne := hnew.protected_ne (base_lower site) hprotected
    rw [slotOf_tree,slotOf_base,hn] at hne
    exact ⟨fr.record i hib hne,fr.children i hib hne⟩

theorem waiting_publish {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {counts : ℕ → ℕ} {xs : List Leaf} {f d r : ℕ} {z : Option VT × St}
    (st : Progress s counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root (.tip 12) a)
    (old : Waiting s counts (tipSlot a) (.tip vs)) (hb : vs.length < 12) (hp : ChildStack p)
    (he : Insert.TipEffect s (insertStack p) a vs (Init.base (.tip 12) a) f d u z r) :
    Waiting u (countsAfter counts a.t vs.length) (tipSlot a) z.2 := by
  let lo := Init.base (.tip 12) a
  have hn : counts a.t = vs.length := old.length
  have ht := Init.Args.tree (Init.layout_tip.mp (BatchTip.layout_of_subtree site Init.top_layout)).1
  obtain ⟨hl,hh⟩ := BatchTip.tip_range site
  have hi : lo+vs.length < 160000 := by omega
  have seen : SeenPartition s RootOwner (RootUsed counts) := used_eq_root counts st.bounds ▸ st.family.seen
  let pool := recordPool (treeShape 3) Init.root (fun r => counts r.tree)
  let total := pool.length
  let later := (pool.filter (fun i => decide (lo+12 ≤ i))).length
  have ha := BatchTip.root_allocation (paired:=fun _ => False) site hn (fun _ h => h.elim)
  have hspare : Batch.Spare s lo (lo+vs.length) (lo+12) (BatchTip.fee vs.length total later) :=
    BatchTip.spare_of_pool hb.le seen (fun _ h => mem_record_pool.mpr h) le_rfl le_rfl ha.free
  have ledger := BatchTip.ledger_of_prefix seen old.values (BatchTip.root_local_prefix site hn hb.le) old.keep
  obtain ⟨w,x,⟨v,hsv,hpost,_⟩,hm,hz⟩ := if_pos hb ▸ he.2
  have hvl := hp.low
  change Batch.Ledger s a.t lo vs at ledger
  have lj := (ledger.move (by omega) hsv (by omega)).next_tip (fee:=BatchTip.fee vs.length total later)
    rfl (hspare.move hsv (by omega) (Or.inr (by omega))) hvl hl hi (by omega) ht hpost
  have hpub : Publication s u a.t (lo+vs.length) x := by
    obtain ⟨m,hvm,_,_,before,hhash,hcreated⟩ := hpost
    have base := completed_publication ⟨before,hhash,hcreated⟩ ht hi hvl
    refine ⟨?_,?_,?_⟩
    · simpa only [KeyRoot.stored,MachineState.getMem,hm] using base.node
    · rw [show u.getMem (rowAddr a.t 7) = w.getMem (rowAddr a.t 7) from congrFun hm _,
        base.count,hvm _ (.inl (by have := row_nat ht (by decide : 7 < 14);omega)),
        hsv _ (.inl (by have := row_nat ht (by decide : 7 < 14);omega))]
    · intro q hq hq' hn hspan
      exact (congrFun hm _).trans ((base.rest q hq hq' hn hspan).trans
        ((hvm q (.inl (by omega))).trans (hsv q (.inl (by omega)))))
  have hist : z.2 = .tip (vs++[x]) := by rw [hz];rfl
  rw [hist]
  refine ⟨?_,(publication_row hpub ht ht (by decide) (.inr (by decide))).trans old.first,
    (publication_row hpub ht ht (by decide) (.inr (by decide))).trans old.clean,
    old.values.publish hi ht hpub,?_,?_⟩
  · change countsAfter counts a.t vs.length a.t = (vs++[x]).length
    rw [countsAfter,if_pos hb,if_pos rfl,hn]
    simp
  · intro j hj
    change Batch.keepId u (lo+j) ↔ (vs++[x]).count (vs++[x])[j] = 1
    have eq : Batch.keepId u (lo+j) = Batch.keepId w (lo+j) := by
      simp only [Batch.keepId,MachineState.getByte,MachineState.getMem,hm]
    rw [eq]
    exact lj.keep j hj
  · intro _ _ _ _ _ _ h
    cases h

structure Result (s u : MachineState) (a : Init.Args) (vs : List Node) (counts : ℕ → ℕ)
    (xs : List Leaf) (p : Word) (z : Option VT × St) : Prop where
  progress : Progress u (countsAfter counts a.t vs.length) 2 xs
  waiting : Waiting u (countsAfter counts a.t vs.length) (tipSlot a) z.2
  frame : Frame s u a.t (Init.base (.tip 12) a) (Init.base (.tip 12) a+vs.length) p.toNat
  suffix : ∀ todo : List SlotRow, todo ⊆ topSlots → (∀ q ∈ todo, q.tree ≠ a.t) →
    Suffix s u counts (countsAfter counts a.t vs.length) 2 todo
  exactCount : countsAfter counts a.t vs.length a.t = (Replay.seen z.2).length

/-- The exact chronological tip transition for the shared lazy world.
A rejected duplicate increments the row count and records its history. -/
theorem step {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {counts : ℕ → ℕ} {xs : List Leaf} {f d r : ℕ} {z : Option VT × St}
    (st : Progress s counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root (.tip 12) a)
    (old : Waiting s counts (tipSlot a) (.tip vs)) (hp : ChildStack p)
    (space : 7313504 ≤ (insertStack p).toNat) (spHigh : p.toNat ≤ 16776888)
    (he : Insert.TipEffect s (insertStack p) a vs (Init.base (.tip 12) a) f d u z r) :
    Result s u a vs counts xs p z := by
  have here := tip_slot_member site
  have ht := Init.Args.tree (Init.layout_tip.mp (BatchTip.layout_of_subtree site Init.top_layout)).1
  have hb : vs.length ≤ 12 := by
    have h := st.tip_bound _ here rfl
    change counts a.t ≤ 12 at h
    exact old.length ▸ h
  have hi := BatchTip.tip_range site
  have fr := tip_frame hp space ht (by omega) he
  have suffix : ∀ todo : List SlotRow, todo ⊆ topSlots → (∀ q ∈ todo, q.tree ≠ a.t) →
      Suffix s u counts (countsAfter counts a.t vs.length) 2 todo :=
    fun _ hsub hne => fr.suffix st site old.length hb hsub hne
  by_cases room : vs.length < 12
  · have progress := progress_publish st site old.length room hp fr spHigh he
    have waiting := waiting_publish st site old room hp he
    exact ⟨progress,waiting,fr,suffix,waiting.length⟩
  · obtain ⟨hm,_,hz⟩ := if_neg room ▸ he.2
    have mem : Stable s u 8609064 8609064 := fun q _ => congrFun hm q
    have progress := st.stack mem le_rfl (by decide)
    have sub : [tipSlot a] ⊆ topSlots := fun q hq => (List.mem_singleton.mp hq).symm ▸ here
    have frame := Suffix.stack (cursor:=2) mem le_rfl sub st.bounds
    have waiting := Waiting.move st.family frame here List.mem_cons_self old
    rw [hz]
    refine ⟨?_,?_,fr,suffix,?_⟩
    · simpa only [countsAfter,if_neg room] using progress
    · simpa only [countsAfter,if_neg room] using waiting
    · simpa only [countsAfter,if_neg room,slotOf_tree] using waiting.length

theorem Result.other_waiting {s u : MachineState} {a : Init.Args} {xs : List Leaf}
    {vs : List Node} {counts : ℕ → ℕ} {p : Word} {z : Option VT × St} {q : SlotRow} {st : St}
    (h : Result s u a vs counts xs p z) (before : Progress s counts 2 xs) (hq : q ∈ topSlots)
    (hne : q.tree ≠ a.t) (old : Waiting s counts q st) :
    Waiting u (countsAfter counts a.t vs.length) q st := by
  have inc : [q] ⊆ topSlots := fun j hj => (List.mem_singleton.mp hj).symm ▸ hq
  have ne : ∀ j ∈ [q], j.tree ≠ a.t := fun j hj => (List.mem_singleton.mp hj).symm ▸ hne
  exact old.move before.family (h.suffix [q] inc ne) hq List.mem_cons_self

theorem Frame.links {s u : MachineState} {t lo i sp : ℕ} {ids : List ℕ}
    (fr : Frame s u t lo i sp) (h : Links s Fill.nextBase ids) :
    Links u Fill.nextBase ids := by
  induction ids with
  | nil => trivial
  | cons j js ih =>
    exact ⟨h.1,h.2.1,(fr.next j h.2.1).trans h.2.2.1,ih h.2.2.2⟩

theorem Frame.cursor {s u : MachineState} {t lo i sp q off : ℕ} {ids : List ℕ} {h : Half} {pick : Queue.Pick}
    (fr : Frame s u t lo i sp) (hq : q < 1024) (hmem : CursorMemory s q off ids h pick)
    (hoff : off ≠ i) (hids : i ∉ ids) :
    CursorMemory u q off ids h pick := by
  have row (k : ℕ) (hk : k < 14) (hne : k ≠ 7) :=
    fr.rows q k hq hk (Or.inr hne)
  have low (j : ℕ) (hj : j < 160000) (hne : j ≠ i) :
      u.getMem (valPtr j) = s.getMem (valPtr j) :=
    congrArg Triple.low (fr.record j hj hne)
  have eq : fifoPairs u q off ids = fifoPairs s q off ids := by
    have aux (js : List ℕ) (hl : Links s Fill.nextBase js) (hn : i ∉ js) :
        fifoPairs u q off js = fifoPairs s q off js := by
      induction js with
      | nil => rfl
      | cons j js ih =>
        have hem : j ≠ i := fun h => hn (h ▸ List.mem_cons_self)
        have hmatch : Fill.matchBits u q off j = Fill.matchBits s q off j := by
          unfold Fill.matchBits
          rw [low off hmem.bound hoff,low j hl.2.1 hem,row 1 (by decide) (by decide)]
        rw [fifoPairs,fifoPairs,hmatch,ih hl.2.2.2 (fun hm => hn (List.mem_cons_of_mem _ hm))]
        unfold pairAt
        rw [row 6 (by decide) (by decide)]
    exact aux ids hmem.links hids
  exact ⟨(row 9 (by decide) (by decide)).trans hmem.offWord,
    (row 8 (by decide) (by decide)).trans hmem.cursor,(row 6 (by decide) (by decide)).trans hmem.count,
    hmem.bound,hmem.active,fr.links hmem.links,
    hmem.queue.trans eq.symm⟩

private theorem Frame.bucket_read {s u : MachineState} {t lo i sp base n j : ℕ}
    (fr : Frame s u t lo i sp) (hr : room32 base n) (hj : j < n)
    (hregion : base+4*n ≤ 114512 ∨ (7281064 ≤ base ∧ base+4*n ≤ 7313504)) :
    u.getWord32 (ptr32 base j) = s.getWord32 (ptr32 base j) := by
  have hl : base % 8 = 0 := hr.1
  have read := fr.buckets (alignToDword (ptr32 base j)) (by
    rw [alignToDword_toNat,ptr32_nat hr hj.le]
    omega)
  simp only [MachineState.getWord32,read]

theorem Frame.bucket_table {s u : MachineState} {t lo i sp c b m base n : ℕ}
    (fr : Frame s u t lo i sp) (hc : c < 1024)
    (h : BucketTable s c b m base n) (outside : i < base ∨ base+n ≤ i) :
    BucketTable u c b m base n := by
  have ho := fr.rows c 12 hc (by decide) (Or.inr (by decide))
  have hs := fr.rows c 13 hc (by decide) (Or.inr (by decide))
  refine ⟨ho.trans h.offset,hs.trans h.size,h.bits,h.room,h.first,h.count,?_⟩
  intro j hj hj'
  have eq : partition u c base n j = partition s c base n j := by
    unfold partition
    apply List.filter_congr
    intro id hid
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hid
    have limit := List.mem_range.mp hk
    have hn := h.count
    have old := congrArg Triple.low (fr.record (base+k) (by omega) (by omega))
    change u.getMem (valPtr (base+k)) = s.getMem (valPtr (base+k)) at old
    simp only [Fill.bucket,Fill.bucketWord,ho,hs,old]
  rw [eq]
  obtain ⟨links,head,tail⟩ := h.lists j hj hj'
  have hlimit := hj'.trans_le h.room
  refine ⟨fr.links links,(fr.bucket_read room_keys hlimit (by decide)).trans head,?_⟩
  intro hn
  unfold Fill.tailId at *
  rw [fr.bucket_read Fill.roomHits hlimit (by decide)]
  exact tail hn

theorem Frame.local_buckets {s u : MachineState} {t lo i sp q : ℕ} {g : Queue.Plan.BucketGeometry}
    {h : Half} (fr : Frame s u t lo i sp) (hq : q < 512)
    (old : Queue.Plan.LocalBuckets s q g h)
    (left : i < g.leftRecords ∨ g.leftRecords+h.xs.length ≤ i)
    (right : i < g.rightRecords ∨ g.rightRecords+h.ys.length ≤ i) :
    Queue.Plan.LocalBuckets u q g h :=
  ⟨fr.bucket_table (by omega) old.left left,fr.bucket_table (by omega) old.right right⟩

end LazyTip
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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyCharge

def childCost (c : ℕ → ℕ) (x y L R : ℕ) :=
  reserve c + if x = y then L else R

def otherCost (x y L R : ℕ) := if x = y then R else L

/-- The caller keeps the sibling's budget throughout the recursive call. -/
def leftOver (k l r x y L R : ℕ) :=
  k + calls l r x y + otherCost x y L R - 57

theorem split_budget {c : ℕ → ℕ} {k l r x y L R d : ℕ} (lx : x ≤ l) (ry : y ≤ r)
    (le : loopCost c k l r x y L R ≤ d) :
    ∃ rest, childCost c x y L R + 57 + rest = d ∧ 32 ≤ rest ∧ leftOver k l r x y L R ≤ rest := by
  have room : 100 ≤ calls l r x y := by unfold calls;omega
  refine ⟨d-(childCost c x y L R + 57),?_⟩
  unfold loopCost at le
  unfold leftOver otherCost childCost
  split <;> omega

theorem after_some {c : ℕ → ℕ} {k l r x y L R rest d price : ℕ}
    (lx : x ≤ l) (ry : y ≤ r)
    (part : leftOver k l r x y L R ≤ rest)
    (returned : reserve c + price ≤ d) :
    if x = y then loopCost c k l r (x+1) y price R ≤ rest+d
    else loopCost c k l r x (y+1) L price ≤ rest+d := by
  unfold leftOver otherCost calls at part
  simp only [loopCost,calls]
  split <;> rename_i he
  · rw [if_pos he] at part;omega
  rw [if_neg he] at part;omega

theorem after_none {c : ℕ → ℕ} {k l r x y L R rest d : ℕ}
    (lx : x ≤ l) (ry : y ≤ r)
    (part : leftOver k l r x y L R ≤ rest)
    (returned : reserve c ≤ d) :
    reserve c+40 ≤ rest+d := by
  unfold leftOver calls at part
  omega

theorem stop_budget {c : ℕ → ℕ} {k l r x y L R d : ℕ} (lx : x ≤ l) (ry : y ≤ r)
    (le : loopCost c k l r x y L R ≤ d) : reserve c+40 ≤ d := by
  unfold loopCost calls at le
  omega

end LazyCharge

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyCharge

/-- The call takes 19 cycles before the fill and its prologue takes 33. -/
def holding (cap n : ℕ) := attempts cap n - 52

theorem room {c : ℕ → ℕ} {cap n d : ℕ} (le : n ≤ cap) (paid : reserve c + attempts cap n ≤ d) :
    19 ≤ d ∧ reserve c ≤ d-11 := by
  unfold attempts at paid
  omega

theorem tip_budget {c after : ℕ → ℕ} {cap n fee d : ℕ} (le : n < cap)
    (paid : reserve c + attempts cap n ≤ d) (feeBound : fee + reserve after ≤ reserve c) :
    fee + 323 ≤ d ∧ reserve after + attempts cap (n+1) ≤ d-(fee+323) := by
  unfold attempts at *
  omega

theorem start_join {c : ℕ → ℕ} {cap n l r x y pending L R d : ℕ}
    (le : n ≤ cap)
    (paid : reserve c + node cap n l r x y pending L R ≤ d) :
    19 ≤ d ∧ reserve c ≤ d-11 ∧
    33+(comparisonReserve l r x y pending + loopCost c (holding cap n) l r x y L R) ≤ d-19 := by
  unfold node attempts at paid
  unfold loopCost holding attempts
  omega

theorem finish_join {c after : ℕ → ℕ} {cap n fee l r x y pending L R remaining d : ℕ}
    (le : n < cap) (budget : loopCost c (holding cap n) l r x y L R ≤ remaining)
    (credit : comparisonReserve l r x y pending + (remaining-32) ≤ d)
    (feeBound : fee + reserve after ≤ reserve c) :
    fee + 332 ≤ d ∧ reserve after + node cap (n+1) l r x y pending L R ≤ d-(fee+332) := by
  unfold loopCost holding attempts at budget
  unfold node attempts
  omega

theorem finish_stop {c : ℕ → ℕ} {remaining comparisons d : ℕ}
    (budget : reserve c+40 ≤ remaining) (credit : comparisons + (remaining-32) ≤ d) :
    8 ≤ d ∧ reserve c ≤ d-8 := by omega

end LazyCharge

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

def pick (a : Init.Args) (b : ℕ) (l r : Tr) :=
  Queue.contiguousPick (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords

/-- The queue of each paused join is represented by its native linked list.
Its unexamined suffix contributes to the remaining comparison cost. -/
def Loaded (s : MachineState) (c : ℕ → ℕ) : Tr → Init.Args → St → ℕ → Prop
  | .tip n,a,.tip vs,d =>
      Waiting s c (slotOf (.tip n) a) (.tip vs) ∧ d = attempts n vs.length
  | .join b n l r,a,.join es u v X Y q,d =>
      Waiting s c (slotOf (.join b n l r) a) (.join es u v X Y q) ∧
      ∃ off ids L R, CursorMemory s a.t off ids ⟨u,v,X,Y,q⟩ (pick a b l r) ∧
        Queue.Plan.Pending (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords ⟨u,v,X,Y,q⟩ off ids ∧
        X.length ≤ l.cap ∧ Y.length ≤ r.cap ∧
        QueueMembers ⟨u,v,X,Y,q⟩ ∧ LocalBuckets s a.t (loopGeometry a b l r) ⟨u,v,X,Y,q⟩ ∧
        Loaded s c l (Init.left a b) u L ∧ Loaded s c r (Init.right a b l) v R ∧
        d = node n es.length l.cap r.cap X.length Y.length ids.length L R
  | _,_,_,_ => False

theorem Loaded.inputs {s : MachineState} {c : ℕ → ℕ} {tr : Tr} {a : Init.Args} {st : St} {d : ℕ}
    (h : Loaded s c tr a st d) : Inputs s c tr a st := by
  induction tr generalizing a st d with
  | tip => cases st <;> simp only [Loaded,Inputs] at *;exact h.1
  | join b n l r il ir =>
    cases st with
    | tip => exact False.elim (by exact h)
    | join =>
      rw [Loaded] at h
      obtain ⟨row,_,_,_,_,_,_,_,_,_,_,L,R,_⟩ := h
      exact ⟨row,il L,ir R⟩

theorem Loaded.wait {s : MachineState} {c : ℕ → ℕ} {tr : Tr} {a : Init.Args} {st : St} {d : ℕ}
    (h : Loaded s c tr a st d) : Waiting s c (slotOf tr a) st := by
  have z := h.inputs
  cases tr <;> cases st <;> simp only [Inputs] at z
  all_goals first | exact z | exact z.1

end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (Entered rootFrame BucketTable entered_root_bucket)

theorem static_forest {s : MachineState} {tr sub : Tr} {a child : Init.Args}
    (site : SubtreeAt tr a sub child) (h : Init.Forest s tr a) : Init.Forest s sub child := by
  induction site with
  | here => exact h
  | left _ ih => exact ih h.2.1
  | right _ ih => exact ih h.2.2

section
variable {s u : MachineState} {xs : List Leaf} {tr : Tr} {a : Init.Args}
  (h : Init.Ready s xs) (entry : Entered s u rootFrame 1 0)
include h entry

theorem fresh_row (site : SubtreeAt (treeShape 3) Init.root tr a) : Init.Row u tr a := by
  have f := static_forest site h.forest
  have row : Init.Row s tr a := by cases tr with
    | tip => exact f
    | join => exact f.1
  have lay := BatchTip.layout_of_subtree site Init.top_layout
  have ht : a.t < 1024 := by
    cases tr with
    | tip => exact Init.Args.tree (Init.layout_tip.mp lay).1
    | join => exact Init.Args.tree (Init.layout_join.mp lay).1
  intro j hj
  exact (entry.stable _ (.inl (by rw [row_nat ht hj,show rootFrame.toNat = 16776608 by rfl];omega))).trans
    (row j hj)

theorem fresh_buckets {b : ℕ} (site : SubtreeAt (treeShape 3) Init.root tr a)
    (ne : 1 < a.t) (width : a.slots = Init.fan b) :
    BucketTable u a.t a.bid (min b 10) (Init.base tr a) 0 := by
  have lay := BatchTip.layout_of_subtree site Init.top_layout
  have ha : a.ok = true := by
    cases tr with
    | tip => exact (Init.layout_tip.mp lay).1
    | join => exact (Init.layout_join.mp lay).1
  have row := fresh_row h entry site
  have room := (Init.ok_iff.mp ha).2.2.2.2.2.2.2.2
  rw [width,Init.fan] at room
  have limits := Budget.top_slots_range (slot_of_subtree site ne.ne')
  rw [slotOf_base] at limits
  have high : Init.nextId (.join 19 1 (subTree 0) (subTree 1)) Init.root = 103838 := Init.top_sizes.2.1
  have low : Init.root.tid = 2 := by decide
  refine ⟨row 12 (by decide),?_,Nat.min_le_right _ _,room,by omega,by omega,?_⟩
  · rw [row 13 (by decide),Init.header,width];rfl
  intro i _ hi
  exact entered_root_bucket h entry (hi.trans_le room)

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (Entered rootFrame)

theorem fresh_wait {s : MachineState} {tr : Tr} {a : Init.Args} (row : Init.Row s tr a) :
    Waiting s (fun _ => 0) (slotOf tr a) (St.init tr) := by
  have none : Replay.seen (St.init tr) = [] := by cases tr <;> rfl
  refine ⟨by rw [none];rfl,?_,?_,?_,?_,?_⟩
  · rw [slotOf_tree];exact row 10 (by decide)
  · rw [slotOf_tree];exact row 11 (by decide)
  · rw [none];intro i hi;cases hi
  · intro i hi;rw [none] at hi;cases hi
  intro m l r X Y q eq
  cases tr with
  | tip => cases eq
  | join =>
    rw [St.init] at eq
    cases eq
    exact ⟨rfl,⟨fun _ hi => (by cases hi),fun _ hi => (by cases hi)⟩⟩

theorem fresh_loaded {s u : MachineState} {xs : List Leaf} {tr : Tr} {a : Init.Args}
    (h : Init.Ready s xs) (entry : Entered s u rootFrame 1 0)
    (site : SubtreeAt (treeShape 3) Init.root tr a) (ne : 1 < a.t) :
    Loaded u (fun _ => 0) tr a (St.init tr) (fresh tr) := by
  induction tr generalizing a with
  | tip => exact ⟨fresh_wait (fresh_row h entry site),rfl⟩
  | join b n l r il ir =>
    have row := fresh_row h entry site
    have left : SubtreeAt (treeShape 3) Init.root l (Init.left a b) := nested site (.left (.here _ _))
    have right : SubtreeAt (treeShape 3) Init.root r (Init.right a b l) := nested site (.right (.here _ _))
    have ll : 1 < (Init.left a b).t := by change 1 < 2*a.t;omega
    have lr : 1 < (Init.right a b l).t := by change 1 < 2*a.t+1;omega
    rw [St.init,Loaded]
    exact ⟨fresh_wait row,0,[],fresh l,fresh r,⟨row 9 (by decide),row 8 (by decide),row 6 (by decide),
      by decide,fun ne => False.elim (ne rfl),trivial,rfl⟩,fun ne => False.elim (ne rfl),Nat.zero_le _,Nat.zero_le _,QueueMembers.initial rfl,
      ⟨fresh_buckets h entry left ll (b:=b) rfl,fresh_buckets h entry right lr (b:=b) rfl⟩,
      il left ll,ir right lr,rfl⟩

end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue.Plan.Storage (Histories)
open Queue (KeepsAbove)
open Queue.World (NodeRows)

structure Global (s : MachineState) (c : ℕ → ℕ) (xs : List Leaf) : Prop where
  progress : Progress s c Init.root.tid xs
  cap : StillLazy c topSlots

def held (a : Init.Args) (n used : ℕ) := if a.t = 1 then 0 else holding n used

def stateOf (es : List Entry) (h : Half) := St.join es h.l h.r h.xs h.ys h.q

def LoopPaid (live : Bool) (c : ℕ → ℕ) (k l r x y L R d : ℕ) :=
  if live then loopCost c k l r x y L R ≤ d else reserve c+40 ≤ d

/-- The active join keeps the native rows of both children, including the
terminal record on a duplicate. Its cursor itself belongs to PhysicalLoop. -/
structure Active (xs : List Leaf) (entry : MachineState) (p : Word)
    (a : Init.Args) (b n : ℕ) (l r : Tr) (es : List Entry)
    (c : ℕ → ℕ) (live : Bool) (h : Half) (s : MachineState) (d : ℕ) : Prop where
  global : Global s c xs
  saved : KeepsAbove (p.toNat+96) entry s
  parent : Waiting s c (slotOf (.join b n l r) a) (stateOf es h)
  tables : LocalBuckets s a.t (loopGeometry a b l r) h
  consumed : s.getMem (rowAddr a.t 6) = word (h.xs.length+h.ys.length)
  members : QueueMembers h
  leftBound : h.xs.length ≤ l.cap
  rightBound : h.ys.length ≤ r.cap
  children : ∃ L R, Loaded s c l (Init.left a b) h.l L ∧ Loaded s c r (Init.right a b l) h.r R ∧
    LoopPaid live c (held a n es.length) l.cap r.cap h.xs.length h.ys.length L R d

section
variable {xs : List Leaf} {entry s : MachineState} {p : Word} {a : Init.Args}
  {b n d : ℕ} {l r : Tr} {es : List Entry} {c : ℕ → ℕ} {live : Bool} {h : Half}

theorem Loaded.row {tr : Tr} {arg : St} {price : ℕ}
    (loaded : Loaded s c tr a arg price) (g : Global s c xs)
    (site : SubtreeAt (treeShape 3) Init.root tr a) :
    NodeRows s tr a (Replay.seen arg).length ∧ RecordPrefix s (Init.base tr a) (Replay.seen arg) := by
  have fields := BatchTip.rows_of_subtree site g.progress.forest
  have len := loaded.wait.length
  have vals := loaded.wait.values
  rw [slotOf_tree] at len
  rw [slotOf_base] at vals
  exact ⟨len ▸ fields,vals⟩

theorem Active.history (data : Active xs entry p a b n l r es c live h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a) :
    Histories s a b l r h := by
  obtain ⟨_,_,left,right,_⟩ := data.children
  obtain ⟨lr,lv⟩ := left.row data.global (nested site (.left (.here _ _)))
  obtain ⟨rr,rv⟩ := right.row data.global (nested site (.right (.here _ _)))
  exact ⟨lr,rr,lv,rv⟩

theorem Active.stop (data : Active xs entry p a b n l r es c true h s d) :
    Active xs entry p a b n l r es c false h s d := by
  obtain ⟨L,R,ls,rs,paid⟩ := data.children
  exact ⟨data.global,data.saved,data.parent,data.tables,data.consumed,data.members,data.leftBound,
    data.rightBound,L,R,ls,rs,stop_budget (L:=L) (R:=R) (k:=held a n es.length)
      data.leftBound data.rightBound paid⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (Entered rootFrame rootHalf)
open Queue.Plan (rootExtraBudget BatchReserve RootPost)

theorem root_site :
    SubtreeAt (treeShape 3) Init.root (.join 19 1 (subTree 0) (subTree 1)) Init.root := by
  rw [root_shape];exact .here _ _

abbrev AtRoot (xs : List Leaf) (entry : MachineState) :=
  Active xs entry rootFrame Init.root 19 1 (subTree 0) (subTree 1) []

theorem root_boot {s u : MachineState} {xs : List Leaf}
    (hi : Init.Ready s xs) (he : Entered s u rootFrame 1 0) :
    AtRoot xs s (fun _ => 0) true rootHalf u rootExtraBudget := by
  obtain ⟨forest,_,env,l,r⟩ := Queue.Plan.root_entered_storage hi he
  have row := fresh_row hi he root_site
  have mem : Untouched s u :=
    fun q _ hq => he.stable _ (.inl (by change q.toNat < 16776608+8;omega))
  have shared := ((Family.initial hi.empty topSlots RootOwner).static mem).raise
    (Nat.zero_le Init.root.tid)
  have world : Global u (fun _ => 0) xs :=
    ⟨⟨forest,shared,env,fun _ _ => Nat.zero_le _,fun _ _ _ => Nat.zero_le _⟩,fun _ _ => Nat.zero_le _⟩
  have left := fresh_loaded hi he (nested root_site (.left (.here _ _))) (by decide)
  have right := fresh_loaded hi he (nested root_site (.right (.here _ _))) (by decide)
  exact ⟨world,fun i hi => he.stable i (.inr hi),fresh_wait row,⟨l,r⟩,row 6 (by decide),
    QueueMembers.initial rfl,Nat.zero_le _,Nat.zero_le _,_,_,left,right,LazyCharge.initial⟩

theorem root_finish {xs : List Leaf} {e s : MachineState} {c : ℕ → ℕ}
    {z : Bool × Half} {d remaining : ℕ}
    (data : AtRoot xs e c z.1 z.2 s remaining)
    (cursor : Replay.Cursor 19 (subTree 0) (subTree 1) [] z.1 z.2)
    (credit : remaining-32 ≤ d) : RootPost BatchReserve e s xs z d := by
  refine Queue.Plan.Storage.root_post_of_history data.saved (data.history root_site) cursor ?_
  intro _ stopped
  obtain ⟨L,R,left,right,paid⟩ := data.children
  have floor : reserve c+40 ≤ remaining := by
    unfold LoopPaid at paid
    split at paid
    · exact stop_budget data.leftBound data.rightBound paid
    exact paid
  have fee : reserve c ≤ d := by omega
  exact reserve_at_failure data.global.progress left.inputs right.inputs stopped data.global.cap
    data.parent.clean fee

end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (nativeHead BucketTable KeepsAbove)
open Queue.World (CursorMemory)


/-- The heap row, records, queue links, and bucket indices form four
independent regions. A child's own record links belong to its parent. -/
structure Region where
  row : ℕ → Prop
  record : ℕ → Prop
  link : ℕ → Prop
  key : ℕ → Prop

def scope (tr : Tr) (a : Init.Args) : Region :=
  ⟨Init.Below a.t,fun i => a.tid ≤ i ∧ i < a.tid+Init.values tr,
    fun i => a.tid ≤ i ∧ i < Init.before tr a,
    fun j => a.bid+a.slots ≤ j ∧ j < Init.nextBucket tr a⟩

def empty : Region := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩

structure Part (x y : Region) : Prop where
  rows : ∀ i, x.row i → y.row i
  records : ∀ i, x.record i → y.record i
  links : ∀ i, x.link i → y.link i
  keys : ∀ i, x.key i → y.key i

structure Apart (x y : Region) : Prop where
  rows : ∀ i, y.row i → ¬ x.row i
  records : ∀ i, y.record i → ¬ x.record i
  links : ∀ i, y.link i → ¬ x.link i
  keys : ∀ i, y.key i → ¬ x.key i

theorem Apart.flip {x y : Region} (h : Apart x y) : Apart y x :=
  ⟨fun i a b => h.rows i b a,fun i a b => h.records i b a,fun i a b => h.links i b a,
    fun i a b => h.keys i b a⟩

theorem Apart.restrict {x y z : Region} (h : Apart x y) (incl : Part z y) : Apart x z :=
  ⟨fun i a => h.rows i (incl.rows i a),fun i a => h.records i (incl.records i a),
    fun i a => h.links i (incl.links i a),fun i a => h.keys i (incl.keys i a)⟩

structure Change (x : Region) (sp : ℕ) (s u : MachineState) (c f : ℕ → ℕ) : Prop where
  grows : ∀ t, c t ≤ f t
  count : ∀ t, ¬ x.row t → c t = f t
  rows : ∀ t j, t < 1024 → j < 14 → (¬ x.row t ∨ 12 ≤ j) →
    u.getMem (rowAddr t j) = s.getMem (rowAddr t j)
  records : ∀ i < 160000, ¬ x.record i ∨ Protected topSlots (fun r => c r.tree) 2 i →
    KeyRoot.stored u i = KeyRoot.stored s i
  children : ∀ i < 160000, ¬ x.record i → ∀ side, Pairs.child u i side = Pairs.child s i side
  flags : ∀ i < 160000, ¬ x.record i → u.getByte (Seen.flag i) = s.getByte (Seen.flag i)
  links : ∀ i < 160000, ¬ x.link i →
    u.getWord32 (ptr32 Fill.nextBase i) = s.getWord32 (ptr32 Fill.nextBase i)
  keys : ∀ j < 8110, ¬ x.key j → nativeHead u j = nativeHead s j ∧ Fill.tailId u j = Fill.tailId s j
  stack : KeepsAbove sp s u

section
variable {x y : Region} {sp high : ℕ} {s u v : MachineState} {c g f : ℕ → ℕ}

theorem Change.expand (h : Change x sp s u c f) (sub : Part x y) (stack : sp ≤ high) :
    Change y high s u c f :=
  ⟨h.grows,fun i hi => h.count i (fun a => hi (sub.rows i a)),
    fun t _j ht hj w => h.rows _ _ ht hj (w.imp_left fun n a => n (sub.rows t a)),
    fun i hi w => h.records _ hi (w.imp_left fun n a => n (sub.records i a)),
    fun i hi w => h.children i hi (fun a => w (sub.records i a)),
    fun i hi w => h.flags i hi (fun a => w (sub.records i a)),
    fun i hi w => h.links i hi (fun a => w (sub.links i a)),
    fun i hi w => h.keys i hi (fun a => w (sub.keys i a)),h.stack.raise stack⟩

theorem Change.trans (a : Change x sp s u c g) (b : Change x sp u v g f) :
    Change x sp s v c f := by
  refine ⟨fun i => (a.grows i).trans (b.grows i),fun i hi => (a.count i hi).trans (b.count i hi),
    fun t j ht hj w => (b.rows _ _ ht hj w).trans (a.rows _ _ ht hj w),?_,
    fun i hi w side => (b.children i hi w side).trans (a.children i hi w side),
    fun i hi w => (b.flags i hi w).trans (a.flags i hi w),
    fun i hi w => (b.links i hi w).trans (a.links i hi w),
    fun i hi w => ⟨(b.keys i hi w).1.trans (a.keys i hi w).1,
       (b.keys i hi w).2.trans (a.keys i hi w).2⟩,a.stack.trans b.stack⟩
  intro i hi w
  refine (b.records i hi ?_).trans (a.records i hi w)
  refine w.imp_right (fun h => h.imp_right ?_)
  rintro ⟨q,hq,lo,le⟩
  exact ⟨q,hq,lo,le.trans_le (Nat.add_le_add_left (a.grows q.tree) _)⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

theorem cap_fit (tr : Tr) : 2*tr.cap ≤ Init.values tr := by
  cases tr with
  | tip => exact le_rfl
  | join b n l r => change 2*n ≤ Init.values l+Init.values r+2*n;omega

theorem left_part (a : Init.Args) (b n : ℕ) (l r : Tr) :
    Part (scope l (Init.left a b)) (scope (.join b n l r) a) := by
  refine ⟨fun _ h => Init.Below.parent h (.inl rfl),?_,?_,?_⟩
  all_goals (simp only [scope,Init.before,Init.nextBucket,Init.buckets,Init.values,Init.left,
    show (Tr.join b n l r).cap = n from rfl];intros;omega)

theorem right_part (a : Init.Args) (b n : ℕ) (l r : Tr) :
    Part (scope r (Init.right a b l)) (scope (.join b n l r) a) := by
  refine ⟨fun _ h => Init.Below.parent h (.inr rfl),?_,?_,?_⟩
  all_goals (simp only [scope,Init.before,Init.nextBucket,Init.buckets,Init.values,Init.right,
    show (Tr.join b n l r).cap = n from rfl];intros;omega)

theorem siblings {a : Init.Args} (ht : 1 ≤ a.t) (b : ℕ) (l r : Tr) :
    Apart (scope l (Init.left a b)) (scope r (Init.right a b l)) := by
  refine ⟨fun _ hr hl => Init.Below.disjoint ht hl hr,?_,?_,?_⟩
  all_goals (simp only [scope,Init.before,Init.nextBucket,Init.left,Init.right];intros;omega)

theorem child_geometry {a : Init.Args} (ht : 1 ≤ a.t) (b n : ℕ) (l r : Tr)
    {h : Half} (hl : h.xs.length ≤ l.cap) (hr : h.ys.length ≤ r.cap)
    {i : ℕ} (mem : Queue.Plan.inChild (loopGeometry a b l r).leftRecords
      (loopGeometry a b l r).rightRecords h i) :
    (scope (.join b n l r) a).record i ∧ (scope (.join b n l r) a).link i := by
  have L := cap_fit l
  have R := cap_fit r
  have lne : (Init.left a b).t ≠ 1 := by change 2*a.t ≠ 1;omega
  have rne : (Init.right a b l).t ≠ 1 := by change 2*a.t+1 ≠ 1;omega
  simp only [Queue.Plan.inChild,loopGeometry,Init.base,if_neg lne,if_neg rne,Init.before] at mem
  simp only [Init.left,Init.right] at mem
  simp only [scope,Init.before,Init.values,show (Tr.join b n l r).cap = n from rfl]
  omega
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (nativeHead BucketTable KeepsAbove)
open Queue.World (CursorMemory)
open Queue.Plan (Pending inChild)

open Queue (partition mem_partition fifoPairs pairAt)
section
variable {x : Region} {sp : ℕ} {s u : MachineState} {c f : ℕ → ℕ}

theorem Change.chain {ids : List ℕ} (h : Change x sp s u c f)
    (old : Links s Fill.nextBase ids) (apart : ∀ i ∈ ids, ¬ x.link i) :
    Links u Fill.nextBase ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    exact ⟨old.1,old.2.1,(h.links i old.2.1 (apart _ List.mem_cons_self)).trans old.2.2.1,
      ih old.2.2.2 (fun j hj => apart j (List.mem_cons_of_mem _ hj))⟩

theorem Change.table {t b m lo n : ℕ} (h : Change x sp s u c f) (ht : t < 1024)
    (old : BucketTable s t b m lo n)
    (link : ∀ i, lo ≤ i → i < lo+n → ¬ x.link i)
    (record : ∀ i, lo ≤ i → i < lo+n → ¬ x.record i ∨ Protected topSlots (fun q => c q.tree) 2 i)
    (key : ∀ j, b ≤ j → j < b+2^m → ¬ x.key j) :
    BucketTable u t b m lo n := by
  have ho := h.rows t 12 ht (by decide) (.inr (by decide))
  have hs := h.rows t 13 ht (by decide) (.inr (by decide))
  refine ⟨ho.trans old.offset,hs.trans old.size,old.bits,old.room,old.first,old.count,?_⟩
  intro j hj hj'
  have eq : partition u t lo n j = partition s t lo n j := by
    unfold partition
    apply List.filter_congr
    intro id hid
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hid
    have := List.mem_range.mp hk
    have := old.count
    have low := congrArg Triple.low (h.records (lo+k) (by omega) (record _ (by omega) (by omega)))
    change u.getMem (valPtr (lo+k)) = s.getMem (valPtr (lo+k)) at low
    simp only [Fill.bucket,Fill.bucketWord,ho,hs,low]
  rw [eq]
  obtain ⟨chain,head,tail⟩ := old.lists j hj hj'
  have keep := h.keys j (hj'.trans_le old.room) (key j hj hj')
  refine ⟨h.chain chain ?_,keep.1.trans head,fun hn => keep.2.trans (tail hn)⟩
  intro i hi
  obtain ⟨l,r,_⟩ := mem_partition.mp hi
  exact link i l r

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (nativeHead BucketTable KeepsAbove)
open Queue.World (CursorMemory)
open Queue.Plan (Pending inChild)

open Queue (partition mem_partition fifoPairs pairAt)
section
variable {x : Region} {sp : ℕ} {s u : MachineState} {c f : ℕ → ℕ}

theorem Change.cursor {q off lo ro : ℕ} {ids : List ℕ} {h : Half} {fn : Queue.Pick}
    (fr : Change x sp s u c f) (hq : q < 1024) (away : ¬ x.row q)
    (mem : CursorMemory s q off ids h fn) (within : Pending lo ro h off ids)
    (apart : ∀ j, inChild lo ro h j → ¬ x.record j ∧ ¬ x.link j) :
    CursorMemory u q off ids h fn := by
  have row (k : ℕ) (hk : k < 14) := fr.rows q k hq hk (.inl away)
  have low (j : ℕ) (hj : j < 160000) (hj' : inChild lo ro h j) :
      u.getMem (valPtr j) = s.getMem (valPtr j) :=
    congrArg Triple.low (fr.records j hj (.inl (apart _ hj').1))
  have eq : fifoPairs u q off ids = fifoPairs s q off ids := by
    have aux (js : List ℕ) (hl : Links s Fill.nextBase js) (pending : Pending lo ro h off js) :
        fifoPairs u q off js = fifoPairs s q off js := by
      induction js with
      | nil => rfl
      | cons j js ih =>
        obtain ⟨old,members⟩ := pending (by simp)
        have hit : Fill.matchBits u q off j = Fill.matchBits s q off j := by
          unfold Fill.matchBits
          rw [low off mem.bound old,low j hl.2.1 (members _ List.mem_cons_self),row 1 (by decide)]
        rw [fifoPairs,fifoPairs,hit,ih hl.2.2.2 (pending.tail (List.suffix_cons _ _))]
        unfold Queue.pairAt
        rw [row 6 (by decide)]
    exact aux ids mem.links within
  refine ⟨(row 9 (by decide)).trans mem.offWord,(row 8 (by decide)).trans mem.cursor,
    (row 6 (by decide)).trans mem.count,mem.bound,mem.active,fr.chain mem.links ?_,mem.queue.trans eq.symm⟩
  intro i hi
  exact (apart i ((within (List.ne_nil_of_mem hi)).2 i hi)).2

theorem Change.waiting {row : SlotRow} {st : St} {xs : List Leaf} (fr : Change x sp s u c f)
    (g : Global s c xs) (hr : row ∈ topSlots) (away : ¬ x.row row.tree)
    (sep : ∀ i, row.Contains (c row.tree) i → ¬ x.record i)
    (old : Waiting s c row st) : Waiting u f row st := by
  have bound := g.progress.bounds _ hr
  have change : Suffix s u c f 2 [row] := by
    refine ⟨?_,?_,fun i hi lim => value_stored (fr.records i lim (.inr hi)),?_,?_⟩
    all_goals intro q hq;rw [List.mem_singleton] at hq;subst q
    · exact fr.count _ away
    · exact fun k hk => fr.rows _ _ (slot_tree_bound hr) hk (.inl away)
    · exact fun i hi => fr.children i (slot_id_bound hr bound hi) (sep i hi)
    exact fun i hi => fr.flags i (slot_id_bound hr bound hi) (sep i hi)
  exact old.move g.progress.family change hr List.mem_cons_self

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (nativeHead BucketTable KeepsAbove)
open Queue.World (CursorMemory)
open Queue.Plan (Pending inChild)

open Queue (partition mem_partition fifoPairs pairAt)
section
variable {x : Region} {sp : ℕ} {s u : MachineState} {c f : ℕ → ℕ}

theorem Change.tables {a : Init.Args} {b n : ℕ} {l r : Tr} {h : Half}
    (fr : Change x sp s u c f)
    (ht : 1 ≤ a.t) (hi : a.t < 512) (hl : h.xs.length ≤ l.cap) (hr : h.ys.length ≤ r.cap)
    (sep : Apart x (scope (.join b n l r) a))
    (tables : LocalBuckets s a.t (loopGeometry a b l r) h) :
    LocalBuckets u a.t (loopGeometry a b l r) h := by
  have origin (i : ℕ) (hit : inChild (loopGeometry a b l r).leftRecords
      (loopGeometry a b l r).rightRecords h i) : ¬ x.link i ∧ ¬ x.record i := by
    have pair := child_geometry ht b n l r hl hr hit
    exact ⟨sep.links _ pair.2,sep.records _ pair.1⟩
  refine ⟨fr.table (by omega) tables.left
    (fun i lo lt => (origin i (.inl ⟨lo,lt⟩)).1)
    (fun i lo lt => .inl (origin i (.inl ⟨lo,lt⟩)).2) ?_,
    fr.table (by omega) tables.right
      (fun i lo lt => (origin i (.inr ⟨lo,lt⟩)).1)
      (fun i lo lt => .inl (origin i (.inr ⟨lo,lt⟩)).2) ?_⟩
  all_goals
    intro j lo lt
    apply sep.keys
    simp only [scope,Init.nextBucket,Init.buckets,loopGeometry,Init.left,Init.right,Init.fan] at lo lt ⊢
    omega

theorem Change.own_wait {tr : Tr} {a : Init.Args} {st : St} {xs : List Leaf}
    (fr : Change x sp s u c f) (g : Global s c xs)
    (site : SubtreeAt (treeShape 3) Init.root tr a) (ne : 1 < a.t)
    (sep : Apart x (scope tr a)) (h : Waiting s c (slotOf tr a) st) :
    Waiting u f (slotOf tr a) st := by
  have slot := slot_of_subtree site ne.ne'
  refine fr.waiting g slot ?_ ?_ h
  · rw [slotOf_tree];exact sep.rows _ (Init.Below.self _)
  intro i hi
  apply sep.records
  have total := cap_fit tr
  have full := g.progress.bounds _ slot
  rw [slotOf_cap] at full
  unfold SlotRow.Contains at hi
  rw [slotOf_base,Init.base,if_neg ne.ne',Init.before] at hi
  change a.tid ≤ i ∧ i < a.tid+Init.values tr
  omega

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (nativeHead BucketTable KeepsAbove)
open Queue.World (CursorMemory)
open Queue.Plan (Pending inChild)

open Queue (partition mem_partition fifoPairs pairAt)
section
variable {x : Region} {sp : ℕ} {s u : MachineState} {c f : ℕ → ℕ}

theorem small_join {a : Init.Args} {b n : ℕ} {l r : Tr}
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a) : a.t < 512 := by
  have rr := (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).2.2.2.2.2
  have ho : (Init.right a b l).ok = true := by
    cases r with
    | tip => exact (Init.layout_tip.mp rr).1
    | join => exact (Init.layout_join.mp rr).1
  have ht : 2*a.t+1 < 1024 := Init.Args.tree ho
  omega

theorem Loaded.move {tr : Tr} {a : Init.Args} {st : St} {xs : List Leaf} {d : ℕ}
    (data : Loaded s c tr a st d) (fr : Change x sp s u c f) (g : Global s c xs)
    (site : SubtreeAt (treeShape 3) Init.root tr a) (ne : 1 < a.t)
    (sep : Apart x (scope tr a)) : Loaded u f tr a st d := by
  induction tr generalizing a st d with
  | tip n =>
    cases st with
    | join => cases data
    | tip => exact ⟨fr.own_wait g site ne sep data.1,data.2⟩
  | join b n l r il ir =>
    cases st with
    | tip => cases data
    | join m l' r' X Y q =>
      rw [Loaded] at data ⊢
      obtain ⟨row,off,ids,L,R,mem,pending,hl,hr,members,tables,left,right,cost⟩ := data
      have small := small_join site
      have ht : 1 ≤ a.t := by omega
      refine ⟨fr.own_wait g site ne sep row,off,ids,L,R,fr.cursor (by omega)
        (sep.rows _ (Init.Below.self _)) mem pending ?_,pending,hl,hr,members,
        fr.tables ht small hl hr sep tables,
        il left (nested site (.left (.here _ _))) (by change 1 < 2*a.t;omega)
          (sep.restrict (left_part _ _ _ _ _)),
        ir right (nested site (.right (.here _ _))) (by change 1 < 2*a.t+1;omega)
          (sep.restrict (right_part _ _ _ _ _)),cost⟩
      intro j hj
      have zones := child_geometry (h:=⟨l',r',X,Y,q⟩) ht b n l r hl hr hj
      exact ⟨sep.records j zones.1,sep.links j zones.2⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (nativeHead BucketTable KeepsAbove)
open Queue.World (CursorMemory)
open Queue.Plan (Pending inChild)

open LazyTip (countsAfter)

theorem tip_change {s u : MachineState} {a : Init.Args} {xs : List Leaf}
    {vs : List Node} {c : ℕ → ℕ} {p : Word} {z : Option VT × St}
    (result : LazyTip.Result s u a vs c xs p z) (before : Global s c xs)
    (site : SubtreeAt (treeShape 3) Init.root (.tip 12) a)
    (len : c a.t = vs.length) :
    Change (scope (.tip 12) a) p.toNat s u c (countsAfter c a.t vs.length) := by
  have ht := (Init.layout_tip.mp (BatchTip.layout_of_subtree site Init.top_layout)).2.2.2
  have ok := (Init.layout_tip.mp (BatchTip.layout_of_subtree site Init.top_layout)).1
  have low := (Init.ok_iff.mp ok).2.2.2.2.2.2.1
  have cap : c a.t ≤ 12 := before.cap _ (tip_slot_member site)
  have ne := (site.next_record (count:=c) ht (by change c a.t < 24;omega)).2
  change ¬ RootUsed c (Init.base (.tip 12) a + c a.t) at ne
  rw [← used_eq_root c before.cap.bounded,len] at ne
  have base := (tip_geometry site).1
  have fr := result.frame
  have outside (i : ℕ) (out : ¬ (scope (.tip 12) a).record i) :
      i < Init.base (.tip 12) a ∨ Init.base (.tip 12) a+vs.length < i := by
    change ¬ (a.tid ≤ i ∧ i < a.tid+2*12) at out
    omega
  refine ⟨?_,?_,?_,?_,fun i hi out => fr.children i hi (by have := outside i out;omega),
    fun i hi out => fr.flags i hi (outside i out),fun i hi _ => fr.next i hi,?_,fr.above⟩
  · intro j;by_cases h : vs.length < 12
    · simp only [countsAfter,if_pos h];split <;> omega
    · rw [countsAfter,if_neg h]
  · intro j hj
    have nj : j ≠ a.t := by intro e;subst j;exact hj (Init.Below.self _)
    by_cases h : vs.length < 12 <;> simp [countsAfter,nj,h]
  · intro t j h1 h2 h3
    apply fr.rows _ _ h1 h2
    rcases h3 with h3|h3
    · exact .inl (fun e => by subst t;exact h3 (Init.Below.self _))
    exact .inr (by omega)
  · intro i hi h
    apply fr.record i hi
    rcases h with out|lo|mem
    · have := outside i out;omega
    · omega
    intro he
    exact ne (he ▸ mem)
  · intro j hj _
    have keys := fr.buckets (alignToDword (ptr32 Fill.keysBase j)) (.inl (by
      rw [alignToDword_toNat,ptr32_nat (show room32 Fill.keysBase 8110 from room_keys) hj.le]
      unfold Fill.keysBase;omega))
    have tails := fr.buckets (alignToDword (ptr32 Fill.hitsBase j)) (.inr (by
      rw [alignToDword_toNat,ptr32_nat Fill.roomHits hj.le]
      unfold Fill.hitsBase;omega))
    simp only [nativeHead,Fill.tailId,MachineState.getWord32,keys,tails,and_self]

end LazyRun

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace BatchPlan
namespace LazyJoin
open Init (word rowAddr row_nat)
open Budget (SlotRow topSlots)
open Queue World Search.Insert PoolBridge
open S2769 (Tr St Half VT agree)
open BatchTip (RootUsed RootOwner)
open Replay (Entry)

private theorem join_allocation {a : Init.Args} {b n : ℕ} {l r : Tr} {counts : ℕ → ℕ}
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a) (hne : a.t ≠ 1)
    (hc : counts a.t < 2*n) (bounds : ∀ q ∈ topSlots, counts q.tree ≤ 2*q.cap) :
    let row := slotOf (.join b n l r) a
    RootOwner (row.lo+counts a.t) = a.t ∧
      Allocation topSlots (fun q => counts q.tree) (fun q => bump counts a.t q.tree) row := by
  let row := slotOf (.join b n l r) a
  have here := slot_of_subtree site hne
  have fresh := site.next_record (count:=counts) hne hc
  change RootOwner (row.lo+counts a.t) = a.t ∧ ¬ RootUsed counts (row.lo+counts a.t) at fresh
  rw [← used_eq_root counts bounds] at fresh
  refine ⟨fresh.1,here,by simp [bump],?_,?_⟩
  · intro q hq hq'
    have htree : q.tree ≠ a.t := fun eq => hq' (top_row_unique hq here eq)
    simp [bump,htree]
  · intro q hq hi
    exact fresh.2 ⟨q,hq,hi⟩

theorem ready_input {v w : MachineState} {a : Init.Args} {lo n fee : ℕ} {vs : List Node}
    {pair : Word} {key : Node × Node} {q : Pairs.Params} {is : List ℕ}
    (ready : PairReady v a lo n fee vs pair key q is)
    (args : More.InsertArgs w a.t (firstId pair) (secondId pair)) (hm : w.mem = v.mem) :
    q = input w lo n := by
  have table := ready.table args hm
  cases q
  simp only [input]
  congr 1
  · exact ready.lower
  · exact ready.upper
  · exact table.x.symm
  · exact table.y.symm
  · exact table.z.symm
  · exact table.w.symm

theorem child_args {v w : MachineState} {a : Init.Args} {lo n fee : ℕ} {vs : List Node}
    {pair : Word} {key : Node × Node} {q : Pairs.Params} {is : List ℕ}
    (ready : PairReady v a lo n fee vs pair key q is)
    (args : More.InsertArgs w a.t (firstId pair) (secondId pair)) :
    ∀ side : Bool, argId w side = if side then secondId pair else firstId pair := by
  intro side
  cases side
  · change firstId (w.getReg .x11) = firstId pair
    rw [args.left,id_eq ready.left]
  · change firstId (w.getReg .x12) = secondId pair
    rw [args.right,id_eq ready.right]

theorem store_publish {v s w : MachineState} {p : Word} {a : Init.Args}
    {b n m fee : ℕ} {l r : Tr} {q : Pairs.Params} {is : List ℕ}
    {xs : List Leaf} {vs : List Node} {key : Node × Node} {pair : Word} {x : Node} {counts : ℕ → ℕ}
    (st : Progress v counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hne : a.t ≠ 1) (hn : counts a.t = m) (room : m < n) (hp : 7281064 ≤ p.toNat)
    (ready : PairReady v a (Init.base (.join b n l r) a) m fee vs pair key q is)
    (args : More.InsertArgs s a.t (firstId pair) (secondId pair)) (mem : s.mem = v.mem)
    (lower : firstId pair < Init.base (.join b n l r) a ∧ secondId pair < Init.base (.join b n l r) a)
    (live : ∀ id, id = firstId pair ∨ id = secondId pair →
      Used topSlots (fun q => counts q.tree) id)
    (compat : agree b key.1 key.2 = true)
    (miss : MissResult s p a q is w x) :
    Store w (bump counts a.t) 2 := by
  let row := slotOf (.join b n l r) a
  let lo := Init.base (.join b n l r) a
  have here := slot_of_subtree site hne
  have h2 : 2 ≤ lo := (Budget.top_slots_range here).1
  have span : row.Contains (2*n) (lo+counts a.t) := by
    change lo ≤ lo+counts a.t ∧ lo+counts a.t < lo+2*n
    omega
  have hi : lo+counts a.t < 160000 := slot_id_bound here (n:=2*n) (by rfl) span
  have ht : a.t < 1024 := slot_tree_bound here
  obtain ⟨own,alloc⟩ := join_allocation site hne (by omega) st.bounds
  have pre : Progress s counts 2 xs := st.stack (lo:=8609064) (hi:=8609064)
    (fun q _ => congrFun mem q) le_rfl (by decide)
  have eq := ready_input ready args mem
  have table := ready.table args mem
  have chain : Chain s a.t q is := ⟨table.head,table.links,table.children⟩
  have kids := child_args ready args
  have lower' (side : Bool) : argId s side < row.lo := by
    rw [kids]
    cases side <;> first | exact lower.1 | exact lower.2
  have safe (side : Bool) : Protected topSlots (fun q => counts q.tree) 2 (argId s side) := by
    rw [kids]
    exact Or.inr (live _ (by cases side <;> simp))
  have src : Chain s row.tree (input s row.lo (counts row.tree)) is := by
    change Chain s a.t (input s lo (counts a.t)) is
    rw [hn,← eq]
    exact chain
  have agreed : agree row.bits (Pairs.key (input s row.lo (counts row.tree))).1
      (Pairs.key (input s row.lo (counts row.tree))).2 = true := by
    change agree b (Pairs.key (input s lo (counts a.t))).1 (Pairs.key (input s lo (counts a.t))).2 = true
    rw [hn,← eq,ready.exactKey]
    exact compat
  apply pre.family.miss alloc rfl h2 (by omega : 0 < lo) hi rfl ht own hp src lower' safe agreed
  change MissResult s p a (input s lo (counts a.t)) is w x
  rwa [hn,← eq]

/-- The chronological join append adds one record and one pair-chain link.
The frame describes all memory that the pending queues still reference. -/
structure Frame (v s w : MachineState) (p : Word) (t lo i z next : ℕ) (x : Node) : Prop where
  publication : Publication v w t i x
  redirect : Redirect s w i
  pairs : ChainWrite s w z i next
  common : ∀ d : Word, (d.toNat < 722072 ∨ 7281064 ≤ d.toNat) →
    (d.toNat < p.toNat+8 ∨ p.toNat+160 ≤ d.toNat) → w.getMem d = v.getMem d
  flags : ∀ j, j < 160000 → j < lo ∨ i < j → w.getByte (Seen.flag j) = v.getByte (Seen.flag j)
  oldChild : ∀ j, j < 160000 → j ≠ i → ∀ b, Pairs.child w j b = Pairs.child v j b

theorem miss_frame {v s w : MachineState} {p : Word} {a : Init.Args}
    {q : Pairs.Params} {is : List ℕ} {x : Node}
    (mem : s.mem = v.mem) (hp : 7281064 ≤ p.toNat) (ht : a.t < 1024) (hi : q.hi < 160000)
    (hl : q.lo ≤ q.hi) (miss : MissResult s p a q is w x) :
    Frame v s w p a.t q.lo q.hi (Pairs.hash q a.t) (headId is) x := by
  obtain ⟨before,hbefore,hc⟩ := miss_before miss hi
  have pub := created_publication hc ht hi
  have hc7 := row_nat ht (by decide : 7 < 14)
  have beforeVal (addr : Word) (ha : 1246360 ≤ addr.toNat) (hb : addr.toNat < 5841064) :
      before.getMem addr = v.getMem addr :=
    (hbefore addr (by omega) (by omega) (by omega)).trans (congrFun mem _)
  obtain ⟨redirect,chains⟩ := redirect_miss miss ht hp hi
  obtain ⟨preserved,_,_⟩ := miss_preserved miss hp ht hi
  refine ⟨⟨pub.node,by rw [pub.count,beforeVal _ (by omega) (by omega)],
      fun addr ha hb he hn => (pub.rest addr ha hb he hn).trans (beforeVal addr ha hb)⟩,
    redirect,chains,fun addr ha hb => (preserved.common addr ha hb).trans (congrFun mem _),?_,?_⟩
  · intro j hj hne
    have hold : before.getByte (Seen.flag j) = v.getByte (Seen.flag j) :=
      Insert.byte_unchanged hj (fun addr ha hb =>
        (hbefore addr (by omega) (by omega) (by omega)).trans (congrFun mem _))
    exact (BatchTip.created_flag_outside ht hj hi hl hne hc).trans hold
  · intro j hj he side
    exact (redirect.old j hj he side).trans (by simp only [Pairs.child,MachineState.getWord32,MachineState.getMem,mem])

theorem Frame.row {v s w : MachineState} {p : Word} {t lo i z next q k : ℕ} {x : Node}
    (frame : Frame v s w p t lo i z next x) (ht : t < 1024) (hq : q < 1024) (hk : k < 14)
    (he : q ≠ t ∨ k ≠ 7) :
    w.getMem (rowAddr q k) = v.getMem (rowAddr q k) := by
  have hq' := row_nat hq hk
  exact frame.publication.rest _ (by omega) (by omega) (Init.row_distinct hq ht hk (by decide) he) (Or.inl (by omega))

theorem Frame.old_record {v s w : MachineState} {p : Word} {t lo i z next j : ℕ} {x : Node}
    (frame : Frame v s w p t lo i z next x) (ht : t < 1024) (hj : j < 160000) (he : j ≠ i) :
    KeyRoot.stored w j = KeyRoot.stored v j := by
  have hrow := row_nat ht (by decide : 7 < 14)
  have h0 := value_nat hj
  have h1 := second_nat hj
  have old (q : Word) (ha : 1361064+24*j ≤ q.toNat) (hb : q.toNat < 1361064+24*(j+1)) :
      w.getMem q = v.getMem q := by
    have hn : q ≠ rowAddr t 7 := by rw [ne_eq,BitVec.toNat_eq];omega
    exact frame.publication.rest q (by omega) (by omega) hn (by omega)
  simp only [KeyRoot.stored,old _ (by omega : 1361064+24*j ≤ (valPtr j).toNat) (by omega),
    old _ (by omega : 1361064+24*j ≤ (valPtr j+8#64).toNat) (by omega)]

theorem Frame.environment {v s w : MachineState} {p : Word} {t lo i z next : ℕ} {x : Node} {xs : List Leaf}
    (frame : Frame v s w p t lo i z next x) (h : KeyEnvironment v xs)
    (hp : 7281064 ≤ p.toNat) (spHigh : p.toNat+160 ≤ 16776888) :
    KeyEnvironment w xs := by
  refine ⟨⟨h.leaves.len,?_⟩,?_,
    (frame.common 16776888 (by decide) (Or.inr spHigh)).trans h.deep⟩
  · intro j hj
    have h0 := leaf_addr hj.le
    have h1 := leaf_mid hj
    rw [leafWords,frame.common _ (Or.inl (by omega)) (Or.inl (by omega)),
      frame.common _ (Or.inl (by omega)) (Or.inl (by omega))]
    exact h.leaves.data j hj
  · rw [MachineState.getByte,frame.common _ (by decide) (Or.inl (by change 82048 < p.toNat+8;omega))]
    exact h.level

theorem Frame.cursor {v s w : MachineState} {p : Word} {t lo i z next c off : ℕ} {x : Node}
    {ids : List ℕ} {h : Half} {pick : Queue.Pick}
    (frame : Frame v s w p t lo i z next x) (hc : c < 1024) (ht : t < 1024)
    (hi : i < 160000) (old : CursorMemory v c off ids h pick) (hoff : off ≠ i) (hids : i ∉ ids) :
    CursorMemory w c off ids h pick :=
  old.published hc ht frame.publication hi hoff hids

theorem Frame.bucket_table {v s w : MachineState} {p : Word} {t lo i z next c b m base n : ℕ}
    {x : Node} (frame : Frame v s w p t lo i z next x) (ht : t < 1024) (hc : c < 1024)
    (hi : i < 160000) (space : 7313504 ≤ p.toNat) (old : BucketTable v c b m base n)
    (outside : i < base ∨ base+n ≤ i) : BucketTable w c b m base n := by
  apply Queue.Plan.Storage.bucket_table_publication old ht hc hi frame.publication ?_ outside
  intro q hq
  exact frame.common q (by omega) (Or.inl (by omega))

theorem Frame.local_buckets {v s w : MachineState} {p : Word} {t lo i z next c : ℕ}
    {x : Node} {g : Queue.Plan.BucketGeometry} {h : Half}
    (frame : Frame v s w p t lo i z next x) (ht : t < 1024) (hc : c < 512)
    (hi : i < 160000) (space : 7313504 ≤ p.toNat) (old : Queue.Plan.LocalBuckets v c g h)
    (left : i < g.leftRecords ∨ g.leftRecords+h.xs.length ≤ i)
    (right : i < g.rightRecords ∨ g.rightRecords+h.ys.length ≤ i) :
    Queue.Plan.LocalBuckets w c g h :=
  ⟨frame.bucket_table ht (by omega) hi space old.left left,
    frame.bucket_table ht (by omega) hi space old.right right⟩

private theorem join_bound {a : Init.Args} {b n : ℕ} {l r : Tr} {m : ℕ}
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a) (hne : a.t ≠ 1) (room : m < n) :
    2 ≤ Init.base (.join b n l r) a ∧ Init.base (.join b n l r) a+m < 160000 := by
  have here := slot_of_subtree site hne
  refine ⟨(Budget.top_slots_range here).1,slot_id_bound here (n:=2*n) (by rfl) ?_⟩
  change Init.base (.join b n l r) a ≤ Init.base (.join b n l r) a+m ∧
    Init.base (.join b n l r) a+m < Init.base (.join b n l r) a+2*n
  omega

theorem progress_publish {v s w : MachineState} {p : Word} {a : Init.Args}
    {b n m fee : ℕ} {l r : Tr} {q : Pairs.Params} {is : List ℕ}
    {xs : List Leaf} {vs : List Node} {key : Node × Node} {pair : Word} {x : Node} {counts : ℕ → ℕ}
    (st : Progress v counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hne : a.t ≠ 1) (hn : counts a.t = m) (room : m < n) (hp : 7281064 ≤ p.toNat)
    (spHigh : p.toNat+160 ≤ 16776888)
    (ready : PairReady v a (Init.base (.join b n l r) a) m fee vs pair key q is)
    (args : More.InsertArgs s a.t (firstId pair) (secondId pair)) (mem : s.mem = v.mem)
    (lower : firstId pair < Init.base (.join b n l r) a ∧ secondId pair < Init.base (.join b n l r) a)
    (live : ∀ i, i = firstId pair ∨ i = secondId pair → Used topSlots (fun q => counts q.tree) i)
    (compat : agree b key.1 key.2 = true)
    (miss : MissResult s p a q is w x) :
    Progress w (bump counts a.t) 2 xs := by
  have here := slot_of_subtree site hne
  have ht : a.t < 1024 := slot_tree_bound here
  have bound := join_bound site hne room
  have hi : q.hi < 160000 := ready.upper ▸ bound.2
  have hl : q.lo ≤ q.hi := by rw [ready.lower,ready.upper];omega
  have frame := miss_frame mem hp ht hi hl miss
  have family := store_publish st site hne hn room hp ready args mem lower live compat miss
  refine ⟨st.forest.publication Init.top_layout ht frame.publication,family,
    frame.environment st.environment hp spHigh,?_,?_⟩
  · intro r hr
    rw [bump]
    split
    · rename_i he
      have eq := top_row_unique hr here he
      rw [he,hn,eq]
      change m+1 ≤ 2*n
      omega
    · exact st.bounds r hr
  · intro r hr nt
    have tree : r.tree ≠ a.t := by
      intro he
      have eq := top_row_unique hr here he
      subst r
      cases nt
    rw [bump,if_neg tree]
    exact st.tip_bound r hr nt

private theorem spare_at {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop} {lo i : ℕ}
    (seen : SeenPartition s owner used) (hl : lo ≤ i) (fresh : ¬ used i) :
    Batch.Spare s lo i (i+1) (17*160000+16) := by
  intro z hz
  obtain ⟨ls,head,links,nodup,cover⟩ := seen.lists z hz
  have member (j : ℕ) (hj : j ∈ ls) : used j := ((cover j).mp hj).1
  refine ⟨ls,head,links,?_,?_⟩
  · intro j hj
    have ne : j ≠ i := fun eq => fresh (eq ▸ member j hj)
    omega
  · have sub : ls ⊆ List.range 160000 := fun j hj => List.mem_range.mpr (seen.bounded j (member j hj)).2
    have total : ls.length ≤ 160000 := by simpa only [List.length_range] using nodup.length_le_of_subset sub
    let a : Seen.Params := ⟨lo,i+1,0,0⟩
    have lenL := List.length_filter_le (Seen.localId a) ls
    have lenR := List.length_filter_le (Seen.future a) ls
    change Seen.totalFee a ls + 16*(i+1-i) ≤ 17*160000+16
    rw [Seen.fee_sum a (show lo ≤ i+1 by omega)]
    unfold Budget.seenCharge
    omega

theorem Frame.content {v s w : MachineState} {p : Word} {t lo z next : ℕ} {x : Node}
    {es : List Entry} {key : Node × Node}
    (fr : Frame v s w p t lo (lo+es.length) z next x)
    (ht : t < 1024) (hi : lo+es.length < 160000)
    (h : Content v lo es)
    (kids : ∀ side, argId s side < lo)
    (mem : s.mem = v.mem) (newKey : Pairs.key (input s lo es.length) = key) :
    Content w lo (es++[(key,x)]) := by
  have liftValue (j : ℕ) (hj : j < lo) : value w j = value v j :=
    value_stored (fr.old_record ht (by omega) (by omega))
  have hpairs : Pairs.pairAt w (lo+es.length) = key := by
    calc
      _ = (value v (argId s false),value v (argId s true)) := by
        change (value w (Pairs.child w (lo+es.length) false),
          value w (Pairs.child w (lo+es.length) true)) = _
        rw [fr.redirect.now,fr.redirect.now,liftValue _ (kids false),liftValue _ (kids true)]
      _ = _ := by
        rw [← newKey]
        simp [Pairs.key,input,argId,value,MachineState.getMem,mem]
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases hh : j < es.length
    · rw [List.getElem_append_left hh,← h.pair j hh]
      have step (side : Bool) : value w (Pairs.child w (lo+j) side) = value v (Pairs.child v (lo+j) side) := by
        rw [fr.oldChild _ (by omega) (by omega),liftValue _ (h.prior j hh side)]
      exact Prod.ext (step false) (step true)
    · have he : j = es.length := by
        have hj' : j < es.length+1 := by simpa using hj
        omega
      subst j
      simpa [List.getElem_append_right] using hpairs
  · intro j hj side
    by_cases hh : j < es.length
    · rw [fr.oldChild _ (by omega) (by omega)]
      exact h.prior j hh side
    · have he : j = es.length := by
        have hj' : j < es.length+1 := by simpa using hj
        omega
      subst j
      rw [fr.redirect.now]
      exact kids side

theorem waiting_publish {v s w : MachineState} {p : Word} {a : Init.Args}
    {b n fee : ℕ} {l r : Tr} {q : Pairs.Params} {is : List ℕ} {es : List Entry} {h h' : Half}
    {xs : List Leaf} {key : Node × Node} {pair : Word} {x : Node} {counts : ℕ → ℕ}
    (st : Progress v counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hne : a.t ≠ 1) (room : es.length < n) (hp : 7281064 ≤ p.toNat)
    (old : Waiting v counts (slotOf (.join b n l r) a) (joined es h))
    (ready : PairReady v a (Init.base (.join b n l r) a) es.length fee (es.map Prod.snd) pair key q is)
    (args : More.InsertArgs s a.t (firstId pair) (secondId pair)) (mem : s.mem = v.mem)
    (lower : firstId pair < Init.base (.join b n l r) a ∧ secondId pair < Init.base (.join b n l r) a)
    (miss : MissResult s p a q is w x) :
    Waiting w (bump counts a.t) (slotOf (.join b n l r) a) (joined (es++[(key,x)]) h') := by
  let lo := Init.base (.join b n l r) a
  let row := slotOf (.join b n l r) a
  have here := slot_of_subtree site hne
  have ht : a.t < 1024 := slot_tree_bound here
  have hn : counts a.t = es.length := by simpa [joined,Replay.seen] using old.length
  have bound := join_bound site hne room
  have low := bound.1
  have hi := bound.2
  have hi' : q.hi < 160000 := ready.upper ▸ hi
  have hl : q.lo ≤ q.hi := by rw [ready.lower,ready.upper];omega
  have frame := miss_frame mem hp ht hi' hl miss
  have fr : Frame v s w p a.t lo (lo+es.length) (Pairs.hash q a.t) (headId is) x := by
    rw [ready.lower,ready.upper] at frame
    exact frame
  obtain ⟨_,alloc⟩ := join_allocation site hne (by omega) st.bounds
  have fresh : ¬ Used topSlots (fun q => counts q.tree) q.hi := by
    rw [ready.upper,← hn]
    change ¬ Used topSlots (fun q => counts q.tree) (row.lo+counts row.tree)
    exact alloc.free
  have seen : SeenPartition s RootOwner (Used topSlots (fun q => counts q.tree)) :=
    st.family.seen.memEq mem
  have pfx : RecordPrefix v lo (es.map Prod.snd) := old.values
  have hold : RecordPrefix s lo (es.map Prod.snd) := by
    intro i hi'
    simpa only [KeyRoot.stored,MachineState.getMem,mem] using pfx i hi'
  have hkeep (i : ℕ) (hi' : i < (es.map Prod.snd).length) :
      Batch.keepId s (lo+i) ↔ (es.map Prod.snd).count (es.map Prod.snd)[i] = 1 := by
    simp only [Batch.keepId,MachineState.getByte,MachineState.getMem,mem]
    exact old.keep i hi'
  have hloc (i : ℕ) (hli : lo ≤ i) (hi' : i < lo+(es.map Prod.snd).length) :
      Used topSlots (fun q => counts q.tree) i ∧ RootOwner i = a.t := by
    have span : row.Contains (counts row.tree) i := by
      change lo ≤ i ∧ i < lo+counts a.t
      rw [List.length_map] at hi'
      exact ⟨hli,hn ▸ hi'⟩
    refine ⟨⟨row,here,span⟩,root_owner here ?_⟩
    change lo ≤ i ∧ i < lo+2*n
    rw [List.length_map] at hi'
    exact ⟨hli,by omega⟩
  have ledger := BatchTip.ledger_of_prefix seen hold hloc hkeep
  have ledger' : Batch.Ledger w a.t lo ((es.map Prod.snd)++[x]) := by
    have inputLedger : Batch.Ledger s a.t q.lo (es.map Prod.snd) := ready.lower ▸ ledger
    have out := miss_ledger miss hp ht hi' (by rw [ready.lower];omega)
      (by rw [ready.lower,ready.upper,List.length_map]) (show q.hi < q.hi+1 by omega)
      (spare_at seen hl fresh) inputLedger
    rwa [ready.lower] at out
  have argsId := child_args ready args
  have lowKids (side : Bool) : argId s side < lo := by
    rw [argsId]
    cases side <;> first | exact lower.1 | exact lower.2
  have key' : Pairs.key (input s lo es.length) = key :=
    (congrArg Pairs.key (ready_input ready args mem)).symm.trans ready.exactKey
  have content : Content v lo es := (old.keys _ _ _ _ _ _ rfl).2
  have content' := fr.content ht hi content lowKids mem key'
  have hist : Replay.seen (joined (es++[(key,x)]) h') = (es.map Prod.snd)++[x] := by
    simp [joined,Replay.seen]
  refine ⟨?_,(fr.row ht ht (by decide) (.inr (by decide))).trans old.first,
    (fr.row ht ht (by decide) (.inr (by decide))).trans old.clean,?_,?_,?_⟩
  · rw [hist,List.length_append,List.length_map,List.length_singleton,slotOf_tree,bump,if_pos rfl,hn]
  · rw [hist]
    have pub : Publication v w a.t (lo+(es.map Prod.snd).length) x := by
      rw [List.length_map]
      exact fr.publication
    exact pfx.publish (by rwa [List.length_map]) ht pub
  · intro i hi'
    have held := ledger'.keep i (hist ▸ hi')
    simpa only [hist,slotOf_base] using held
  · intro m ll rr X Y q he
    have eq := (St.join.inj he).1
    exact ⟨rfl,eq ▸ content'⟩

theorem Frame.memEq {v s w u : MachineState} {p : Word} {t lo i z next : ℕ} {x : Node}
    (fr : Frame v s w p t lo i z next x) (hm : u.mem = w.mem) :
    Frame v s u p t lo i z next x := by
  have child (j : ℕ) (b : Bool) : Pairs.child u j b = Pairs.child w j b := by
    simp only [Pairs.child,MachineState.getWord32,MachineState.getMem,hm]
  have read (q : Word) : u.getWord32 q = w.getWord32 q := by
    simp only [MachineState.getWord32,MachineState.getMem,hm]
  have byte (q : Word) : u.getByte q = w.getByte q := by
    simp only [MachineState.getByte,MachineState.getMem,hm]
  exact ⟨⟨by simpa only [KeyRoot.stored,MachineState.getMem,hm] using fr.publication.node,
      (congrFun hm _).trans fr.publication.count,
      fun _ ha hb hn hspan => (congrFun hm _).trans (fr.publication.rest _ ha hb hn hspan)⟩,
    ⟨fun b => (child _ b).trans (fr.redirect.now b),
      fun j hj he b => (child j b).trans (fr.redirect.old j hj he b)⟩,
    ⟨fun _ hk => (read _).trans (fr.pairs.heads _ hk),fun _ hk => (read _).trans (fr.pairs.links _ hk)⟩,
    fun _ ha hb => (congrFun hm _).trans (fr.common _ ha hb),
    fun _ hj he => (byte _).trans (fr.flags _ hj he),
    fun j hj he b => (child j b).trans (fr.oldChild j hj he b)⟩

theorem Frame.suffix {v s w : MachineState} {p : Word} {a : Init.Args}
    {b n m z next : ℕ} {l r : Tr} {x : Node} {xs : List Leaf} {counts : ℕ → ℕ}
    {todo : List SlotRow}
    (st : Progress v counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hne : a.t ≠ 1) (hn : counts a.t = m) (room : m < n) (sub : todo ⊆ topSlots)
    (other : ∀ q ∈ todo, q.tree ≠ a.t)
    (fr : Frame v s w p a.t (Init.base (.join b n l r) a) (Init.base (.join b n l r) a+m) z next x) :
    Suffix v w counts (bump counts a.t) 2 todo := by
  let lo := Init.base (.join b n l r) a
  have here := slot_of_subtree site hne
  have ht : a.t < 1024 := slot_tree_bound here
  have bound := join_bound site hne room
  obtain ⟨_,alloc⟩ := join_allocation site hne (by omega) st.bounds
  have safe (j : ℕ) (hj : Protected topSlots (fun q => counts q.tree) 2 j) : j ≠ lo+m := by
    have h := alloc.protected_ne bound.1 hj
    change j ≠ lo+counts a.t at h
    rwa [hn] at h
  have span (q : SlotRow) (hq : q ∈ todo) (i : ℕ) (hi : q.Contains (counts q.tree) i) :
      i < lo ∨ lo+m < i := by
    by_contra! h
    have hother := root_owner (sub hq) ⟨hi.1,by have := hi.2;have := st.bounds q (sub hq);omega⟩
    have this : RootOwner i = a.t := root_owner here
      (show lo ≤ i ∧ i < lo+2*n from ⟨h.1,by omega⟩)
    exact other q hq (hother.symm.trans this)
  refine ⟨?_,?_,fun i hi hb => value_stored (fr.old_record ht hb (safe i hi)),?_,?_⟩
  · intro q hq
    rw [bump,if_neg (other q hq)]
  · intro q hq k hk
    exact fr.row ht (slot_tree_bound (sub hq)) hk (.inl (other q hq))
  · intro q hq i hi side
    have hs := span q hq i hi
    exact fr.oldChild i (slot_id_bound (sub hq) (st.bounds _ (sub hq)) hi) (by omega) side
  · intro q hq i hi
    exact fr.flags i (slot_id_bound (sub hq) (st.bounds _ (sub hq)) hi) (span q hq i hi)

theorem Frame.keeps {v s w : MachineState} {p : Word} {t lo i z next : ℕ} {x : Node}
    (fr : Frame v s w p t lo i z next x) (hp : 7281064 ≤ p.toNat) :
    KeepsAbove (p.toNat+160) v w := by
  intro q hq
  exact fr.common q (Or.inr (by omega)) (Or.inr hq)

structure Result (v s w : MachineState) (p : Word) (a : Init.Args) (j : Join)
    (z next : ℕ) (head : VT × VT) (x : Node) (h' : Half)
    (counts : ℕ → ℕ) (xs : List Leaf) : Prop where
  progress : Progress w (bump counts a.t) 2 xs
  waiting : Waiting w (bump counts a.t) (slotOf j.tree a) (joined (j.es++[(nodes head,x)]) h')
  frame : Frame v s w p a.t (Init.base j.tree a) (Init.base j.tree a+j.es.length) z next x
  suffix : ∀ todo : List SlotRow, todo ⊆ topSlots → (∀ q ∈ todo, q.tree ≠ a.t) →
    Suffix v w counts (bump counts a.t) 2 todo

/-- The native miss updates the shared directories and records the head
pair in chronological order, even if its node value is a duplicate. -/
theorem step {v s w : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {fee : ℕ} {q : Pairs.Params} {is : List ℕ} {h h' : Half} {head : VT × VT}
    {xs : List Leaf} {pair : Word} {x : Node} {counts : ℕ → ℕ}
    (st : Progress v counts 2 xs) (site : SubtreeAt (treeShape 3) Init.root j.tree a)
    (hne : a.t ≠ 1) (room : j.es.length < j.n) (hp : 7281064 ≤ p.toNat)
    (spHigh : p.toNat+160 ≤ 16776888)
    (old : Waiting v counts (slotOf j.tree a) (joined j.es h))
    (ready : PairReady v a (Init.base j.tree a) j.es.length fee (j.es.map Prod.snd) pair (nodes head) q is)
    (args : More.InsertArgs s a.t (firstId pair) (secondId pair)) (mem : s.mem = v.mem)
    (lower : firstId pair < Init.base j.tree a ∧ secondId pair < Init.base j.tree a)
    (live : ∀ i, i = firstId pair ∨ i = secondId pair → Used topSlots (fun q => counts q.tree) i)
    (compat : agree j.b head.1.val head.2.val = true)
    (miss : MissResult s p a q is w x) :
    Result v s w p a j (Pairs.hash q a.t) (headId is) head x h' counts xs := by
  have hn : counts a.t = j.es.length := by simpa [joined,Replay.seen,Join.tree] using old.length
  have bound := join_bound site hne room
  have ht : a.t < 1024 := slot_tree_bound (slot_of_subtree site hne)
  have hi : q.hi < 160000 := ready.upper ▸ bound.2
  have hl : q.lo ≤ q.hi := by rw [ready.lower,ready.upper];omega
  have frame := miss_frame mem hp ht hi hl miss
  rw [ready.lower,ready.upper] at frame
  exact ⟨progress_publish st site hne hn room hp spHigh ready args mem lower live compat miss,
    waiting_publish st site hne room hp old ready args mem lower miss,frame,
    fun _ sub other => frame.suffix st site hne hn room sub other⟩

theorem Result.other_waiting {v s w : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {z next : ℕ} {head : VT × VT} {x : Node} {h : Half} {counts : ℕ → ℕ} {xs : List Leaf}
    {q : SlotRow} {st : St} (hr : Result v s w p a j z next head x h counts xs)
    (before : Progress v counts 2 xs) (hq : q ∈ topSlots) (hne : q.tree ≠ a.t)
    (old : Waiting v counts q st) : Waiting w (bump counts a.t) q st := by
  have sub : [q] ⊆ topSlots := fun r hr => (List.mem_singleton.mp hr).symm ▸ hq
  have other : ∀ r ∈ [q], r.tree ≠ a.t := fun r hr => (List.mem_singleton.mp hr).symm ▸ hne
  exact old.move before.family (hr.suffix [q] sub other) hq List.mem_cons_self

theorem Result.memEq {v s w u : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {z next : ℕ} {head : VT × VT} {x : Node} {h : Half} {counts : ℕ → ℕ} {xs : List Leaf}
    (hr : Result v s w p a j z next head x h counts xs)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (hne : a.t ≠ 1)
    (before : Progress v counts 2 xs) (hn : counts a.t = j.es.length) (room : j.es.length < j.n)
    (hm : u.mem = w.mem) :
    Result v s u p a j z next head x h counts xs := by
  have mem : Stable w u 8609064 8609064 := fun q _ => congrFun hm q
  have here := slot_of_subtree site hne
  have sub : [slotOf j.tree a] ⊆ topSlots := fun q hq => (List.mem_singleton.mp hq).symm ▸ here
  have transport := Suffix.stack (cursor:=2) mem le_rfl sub hr.progress.bounds
  have frame := hr.frame.memEq hm
  exact ⟨hr.progress.stack mem le_rfl (by decide),hr.waiting.move hr.progress.family transport here List.mem_cons_self,
    frame,fun _ sub' other => frame.suffix before site hne hn room sub' other⟩

private theorem full_room (tr : Tr) : 2*tr.cap ≤ Init.values tr := by
  cases tr with
  | tip => exact le_rfl
  | join b n l r => change 2*n ≤ Init.values l+Init.values r+2*n;omega

/-- Every delivered child ID belongs to its allocated prefix, below the
parent record. The proof uses the same contiguous pick as the fill trace. -/
theorem packed_children {a : Init.Args} {b n : ℕ} {l r : Tr} {es : List Entry} {h : Half}
    {head : VT × VT} {tail : List (VT × VT)} {counts : ℕ → ℕ}
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (ht : 1 < a.t) (bounds : ∀ q ∈ topSlots, counts q.tree ≤ 2*q.cap)
    (hl : h.xs.length ≤ counts (Init.left a b).t) (hr : h.ys.length ≤ counts (Init.right a b l).t)
    (ord : Replay.Ordered b es h.xs h.ys h.q) (members : QueueMembers h) (hq : h.q = head::tail) :
    let left := Init.base l (Init.left a b)
    let right := Init.base r (Init.right a b l)
    let pair := Insert.packFill (contiguousPick left right) (true,h)
    (firstId pair < Init.base (.join b n l r) a ∧ secondId pair < Init.base (.join b n l r) a) ∧
      (∀ i, i = firstId pair ∨ i = secondId pair → Used topSlots (fun q => counts q.tree) i) := by
  let left := Init.base l (Init.left a b)
  let right := Init.base r (Init.right a b l)
  have stL : SubtreeAt (treeShape 3) Init.root l (Init.left a b) := nested site (.left (.here _ _))
  have stR : SubtreeAt (treeShape 3) Init.root r (Init.right a b l) := nested site (.right (.here _ _))
  have htL : (Init.left a b).t ≠ 1 := by change 2*a.t ≠ 1;omega
  have htR : (Init.right a b l).t ≠ 1 := by change 2*a.t+1 ≠ 1;omega
  have hL := slot_of_subtree stL htL
  have hR := slot_of_subtree stR htR
  have hleft : 2 ≤ left := by
    change Init.root.tid ≤ Init.base l (Init.left a b)
    rw [← slotOf_base]
    exact (Budget.top_slots_range hL).1
  have hright : 2 ≤ right := by
    change Init.root.tid ≤ Init.base r (Init.right a b l)
    rw [← slotOf_base]
    exact (Budget.top_slots_range hR).1
  have hpriorL : left+2*l.cap ≤ Init.base (.join b n l r) a := by
    change Init.base l (Init.left a b)+2*l.cap ≤ Init.base (.join b n l r) a
    rw [Init.base,if_neg htL,Init.base,if_neg ht.ne']
    simp only [Init.before,Init.left,Init.values,show (Tr.join b n l r).cap = n from rfl]
    have := full_room l
    omega
  have hpriorR : right+2*r.cap ≤ Init.base (.join b n l r) a := by
    change Init.base r (Init.right a b l)+2*r.cap ≤ Init.base (.join b n l r) a
    rw [Init.base,if_neg htR,Init.base,if_neg ht.ne']
    simp only [Init.before,Init.right,Init.values,show (Tr.join b n l r).cap = n from rfl]
    have := full_room r
    omega
  have hm := members head (by rw [hq];simp)
  rcases head with ⟨x,y⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm.1
  obtain ⟨j,hj,hf⟩ := List.mem_iff_getElem.mp hm.2
  change h.xs[i] = x at he
  change h.ys[j] = y at hf
  subst x y
  have leftSpan : (slotOf l (Init.left a b)).Contains (counts (Init.left a b).t) (left+i) := by
    simp only [SlotRow.Contains,slotOf_base]
    change left ≤ left+i ∧ left+i < left+counts (Init.left a b).t
    omega
  have rightSpan : (slotOf r (Init.right a b l)).Contains (counts (Init.right a b l).t) (right+j) := by
    simp only [SlotRow.Contains,slotOf_base]
    change right ≤ right+j ∧ right+j < right+counts (Init.right a b l).t
    omega
  have leftCap : counts (Init.left a b).t ≤ 2*l.cap := by simpa only [slotOf_tree,slotOf_cap] using bounds _ hL
  have rightCap : counts (Init.right a b l).t ≤ 2*r.cap := by simpa only [slotOf_tree,slotOf_cap] using bounds _ hR
  have hli := slot_id_bound hL (by simpa only [slotOf_cap] using leftCap) leftSpan
  have hrj := slot_id_bound hR (by simpa only [slotOf_cap] using rightCap) rightSpan
  have hpair := Fill.pair_ids hli hrj
  have packed : Insert.packFill (contiguousPick left right) (true,h) = Fill.pair (left+i) (right+j) := by
    rw [Insert.packFill,hq]
    change Insert.packedHead (contiguousPick left right) h (h.xs[i],h.ys[j]) = _
    unfold Insert.packedHead
    rw [contiguous_pick_ids ord.left ord.right hi hj,hpair.1,if_neg (by omega)]
  dsimp only
  rw [packed,hpair.1,hpair.2]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  rintro k (rfl | rfl)
  · exact ⟨_,hL,by simpa only [slotOf_tree] using leftSpan⟩
  · exact ⟨_,hR,by simpa only [slotOf_tree] using rightSpan⟩

theorem head_agree {b : ℕ} {es : List Entry} {h : Half} {head : VT × VT}
    {tail : List (VT × VT)} (ord : Replay.Ordered b es h.xs h.ys h.q) (hq : h.q = head::tail) :
    agree b head.1.val head.2.val = true := by
  have member : nodes head ∈ ShrincsGolfCandidate.Match.disc (agree b) (Replay.values h.xs)
      (Replay.values h.ys) (h.xs.length+h.ys.length) := by
    rw [← ord.log,hq]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨head,List.mem_cons_self,rfl⟩)
  have ok (n : ℕ) {k : Node × Node} (hk : k ∈ ShrincsGolfCandidate.Match.disc (agree b)
      (Replay.values h.xs) (Replay.values h.ys) n) : agree b k.1 k.2 = true := by
    induction n with
    | zero => cases hk
    | succ n ih =>
      rw [ShrincsGolfCandidate.Match.disc] at hk
      rcases List.mem_append.mp hk with old | new
      · exact ih old
      · unfold ShrincsGolfCandidate.Match.newp at new
        split at new
        · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp new
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          exact (List.mem_filter.mp hy).2
        · obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp new
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
          exact (List.mem_filter.mp hx).2
  exact ok _ member

/-- Logical and physical facts that the successful fill leaves for the
join insertion. The child counts may have grown during the fill. -/
structure Selected (v : MachineState) (a : Init.Args) (j : Join) (h : Half)
    (counts : ℕ → ℕ) (xs : List Leaf) : Prop where
  progress : Progress v counts 2 xs
  waiting : Waiting v counts (slotOf j.tree a) (joined j.es h)
  order : Replay.Ordered j.b j.es h.xs h.ys h.q
  members : QueueMembers h
  left : h.xs.length ≤ counts (Init.left a j.b).t
  right : h.ys.length ≤ counts (Init.right a j.b j.tl).t

def joinPick (a : Init.Args) (j : Join) : Queue.Pick :=
  contiguousPick (Init.base j.tl (Init.left a j.b)) (Init.base j.tr (Init.right a j.b j.tl))

theorem of_continuation {w u : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {R : ℕ} {F : FillEffect} {b : Option (Bool × Half)} {x : Node} {xs : List Leaf}
    (G : MachineState → Half → ℕ → (ℕ → ℕ) → Prop)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ht : 1 < a.t) (room : j.es.length < j.n)
    (hp : 7281064 ≤ p.toNat) (spHigh : p.toNat+160 ≤ 16776888)
    (trace : JoinContinuation p a j (Init.base j.tree a) (joinPick a j) F b w x R)
    (hm : u.mem = w.mem)
    (fill : ∀ v h d, F v (true,h) d → ∃ counts, Selected v a j h counts xs ∧ G v h d counts) :
    ∃ v s h d head tail fee q is counts,
      b = some (true,h) ∧ h.q = head::tail ∧ F v (true,h) d ∧ G v h d counts ∧
      R = d-(fee+332) ∧
      (∀ k, Buckets v a.t (Init.base j.tree a) (Init.base j.tree a+j.es.length) k → fee ≤ k) ∧
      Result v s u p a j (Pairs.hash q a.t) (headId is) head x {h with q := tail} counts xs ∧
      Waiting u (bump counts a.t) (slotOf j.tree a) (joinOut j (.inserted b x)).2 := by
  obtain ⟨v,s,h,d,head,tail,fee,q,is,hb,hq,hF,ready,args,mem,miss,charge,hr⟩ := trace
  obtain ⟨counts,sel,extra⟩ := fill v h d hF
  have refs := packed_children site ht sel.progress.bounds sel.left sel.right sel.order sel.members hq
  have compat := head_agree sel.order hq
  have hn : counts a.t = j.es.length := by simpa [joined,Replay.seen,Join.tree] using sel.waiting.length
  have step := step (h':={h with q := tail}) (head:=head) sel.progress site ht.ne' room hp spHigh
    sel.waiting ready args mem refs.1 refs.2 compat miss
  have final := step.memEq site ht.ne' sel.progress hn room hm
  refine ⟨v,s,h,d,head,tail,fee,q,is,counts,hb,hq,hF,extra,hr,charge.2,final,?_⟩
  rw [hb,joinOut,hq]
  exact final.waiting

end LazyJoin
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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue.World (RecursiveState returnedId)
open Queue (BucketAccess)

def Access (s : MachineState) (tr : Tr) (a : Init.Args) (c : ℕ → ℕ) :=
  ∀ t h, a.t = Queue.selected t h → ∀ {u sp f}, Change (scope tr a) sp s u c f →
    ∀ id, BucketAccess u t id h

structure Start (xs : List Leaf) (tr : Tr) (a : Init.Args) (c : ℕ → ℕ)
    (st : St) (s : MachineState) (d : ℕ) : Prop where
  global : Global s c xs
  site : SubtreeAt (treeShape 3) Init.root tr a
  branch : 1 < a.t
  access : Access s tr a c
  well : Replay.Well tr true st
  loaded : ∃ cost, Loaded s c tr a st cost ∧ reserve c+cost ≤ d
  space : 7313504+288*a.k ≤ (s.getReg .x2).toNat

structure End (xs : List Leaf) (tr : Tr) (a : Init.Args) (c f : ℕ → ℕ)
    (st : St) (s : MachineState) (z : Option VT × St) (u : MachineState) (r : ℕ) : Prop where
  global : Global u f xs
  changed : Change (scope tr a) (s.getReg .x2).toNat s u c f
  loaded : ∃ cost, Loaded u f tr a z.2 cost ∧ reserve f ≤ r ∧ (z.1.isSome → reserve f+cost ≤ r)
  reg : u.getReg .x10 = word (returnedId z (Init.base tr a+(Replay.seen st).length))

def model (xs : List Leaf) : RecursiveState :=
  ⟨ℕ → ℕ,Start xs,End xs⟩

theorem Start.tip {xs : List Leaf} {a : Init.Args} {c : ℕ → ℕ}
    {vs : List Node} {s : MachineState} {d : ℕ}
    (start : Start xs (.tip 12) a c (.tip vs) s d) :
    Waiting s c (tipSlot a) (.tip vs) ∧ reserve c + attempts 12 vs.length ≤ d := by
  obtain ⟨price,data,funds⟩ := start.loaded
  rw [Loaded] at data
  rw [data.2] at funds
  exact ⟨data.1,funds⟩

end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

def feeAt (tr : Tr) (a : Init.Args) (c : ℕ → ℕ) :=
  localSeenFee (treeShape 3) Init.root c (Init.base tr a) (c a.t)

theorem Global.fee {s : MachineState} {xs : List Leaf} {tr : Tr} {a : Init.Args} {c : ℕ → ℕ}
    (g : Global s c xs) (site : SubtreeAt (treeShape 3) Init.root tr a)
    (ne : 1 < a.t) (lt : c a.t < tr.cap) : feeAt tr a c + reserve (bump c a.t) ≤ reserve c := by
  have bound : c (slotOf tr a).tree < (slotOf tr a).cap := by simpa using lt
  simpa [feeAt] using reserve_publish g.cap (slot_of_subtree site ne.ne') bound

open Queue.World (TipMemory ChildStack insertStack)
open Queue.Plan (tip_transition)
open LazyTip (countsAfter)
section
variable {s u : MachineState} {a : Init.Args} {c : ℕ → ℕ} {xs : List Leaf}
  {d : ℕ} {vs : List Node} {p : Word} (st : Start xs (.tip 12) a c (.tip vs) s d)
include st

theorem Start.tip_memory : TipMemory s a xs vs (Init.base (.tip 12) a) (feeAt (.tip 12) a c) := by
  have data := st.tip.1
  have len : c a.t = vs.length := data.length
  have lim := BatchTip.tip_range st.site
  have cap : vs.length ≤ 12 := st.well
  have w := st.global.progress
  have seen := (family_tables w.family w.bounds).seen
  have hdr := BatchTip.rows_of_subtree st.site w.forest
  rw [len] at hdr
  refine TipMemory.of_rows (BatchTip.layout_of_subtree st.site Init.top_layout)
    (BatchTip.horizontal_of_subtree st.site Init.top_layout Insert.horizontal_root) hdr
    w.environment seen data.values ?_ (by omega) ?_
  · intro i lo hi
    rw [← used_eq_root c w.bounds]
    have slot := tip_slot_member st.site
    exact ⟨⟨_,slot,lo,by change i < Init.base (.tip 12) a+c a.t;omega⟩,
      root_owner slot ⟨lo,by change i < Init.base (.tip 12) a+2*12;omega⟩⟩
  rw [feeAt,len]
  exact seen.duplicates_for_ranges (by omega)

theorem Start.tip_fee (lt : vs.length < 12) :
    feeAt (.tip 12) a c + 323 ≤ d ∧
    reserve (bump c a.t) + attempts 12 (vs.length+1) ≤ d-(feeAt (.tip 12) a c+323) := by
  have len : c a.t = vs.length := st.tip.1.length
  exact tip_budget lt st.tip.2 (st.global.fee st.site st.branch (by rw [len];exact lt))

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue.World (TipMemory ChildStack insertStack)
open Queue.Plan (tip_transition)
open LazyTip (countsAfter)
section
variable {s u : MachineState} {a : Init.Args} {c : ℕ → ℕ} {xs : List Leaf}
  {d : ℕ} {vs : List Node} {p : Word} (st : Start xs (.tip 12) a c (.tip vs) s d)
include st

theorem Start.tip_end {r : ℕ} {z : Option VT × St}
    (hp : ChildStack p) (sp : s.getReg .x2 = p)
    (eff : Insert.TipEffect s (insertStack p) a vs (Init.base (.tip 12) a) (feeAt (.tip 12) a c) d u z r) :
    End xs (.tip 12) a c (countsAfter c a.t vs.length) (.tip vs) s z u r := by
  have ok := (Init.layout_tip.mp (BatchTip.layout_of_subtree st.site Init.top_layout)).1
  have k := (Init.ok_iff.mp ok).2.2.1
  have need := st.space
  rw [sp] at need
  have le : p.toNat ≤ 16776888 := by
    rw [← hp.outside,cell_nat hp.more le_rfl,cell_nat hp.insert le_rfl]
    have := hp.high;omega
  have space : 7313504 ≤ (insertStack p).toNat := by
    have h := hp.outside
    have h' := congrArg BitVec.toNat h
    rw [cell_nat hp.more le_rfl,cell_nat hp.insert le_rfl] at h'
    omega
  have len : c a.t = vs.length := st.tip.1.length
  have lim := BatchTip.tip_range st.site
  have cap : vs.length ≤ 12 := st.well
  have result := LazyTip.step st.global.progress st.site st.tip.1 hp space le eff
  have delta := tip_change result st.global st.site len
  have trans := tip_transition hp (Init.Args.tree ok) (by omega) eff
  have newCap : StillLazy (countsAfter c a.t vs.length) topSlots := by
    unfold countsAfter
    split
    · exact st.global.cap.bump (tip_slot_member st.site)
        (by change c a.t < 12;omega)
    exact st.global.cap
  refine ⟨⟨result.progress,newCap⟩,by rw [sp];exact delta,?_,eff.1.val⟩
  unfold Queue.Plan.TipTransition at trans
  by_cases lt : vs.length < 12
  · rw [if_pos lt] at trans
    obtain ⟨x,_,rfl,rfl⟩ := trans
    have fee := (st.tip_fee lt).2
    have arr : (vs++[x]).length = vs.length+1 := by simp
    refine ⟨attempts 12 (vs++[x]).length,⟨result.waiting,rfl⟩,?_,?_⟩
    · exact (Nat.le_add_right _ _).trans (show reserve (countsAfter c a.t vs.length) +
        attempts 12 (vs.length+1) ≤ _ from by rw [countsAfter,if_pos lt];exact fee)
    intro _
    rw [countsAfter,if_pos lt,arr];exact fee
  rw [if_neg lt] at trans
  obtain ⟨_,rfl,rfl⟩ := trans
  exact ⟨attempts 12 vs.length,⟨result.waiting,rfl⟩,
    by rw [countsAfter,if_neg lt];exact (LazyCharge.room cap st.tip.2).2,by simp⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue.Plan (LocalNext)

theorem tip_next (xs : List Leaf) (a : Init.Args) : LocalNext (model xs) xs (.tip 12) a := by
  intro e s p t d h arg c start call selected hp small
  change ℕ → ℕ at c
  change Start xs (.tip 12) a c arg s d at start
  cases arg with
  | join => have := start.well;simp [Replay.Well] at this
  | tip vs =>
    have pos := (BatchTip.tip_range start.site).1
    have cap : vs.length ≤ 12 := start.well
    have room := (LazyCharge.room cap start.tip.2).1
    refine (Queue.World.tip_child (xs:=xs)
      (P:=fun u z r => End xs (.tip 12) a c (LazyTip.countsAfter c a.t vs.length) (.tip vs) s z u r)
      start.tip_memory call selected hp small pos (by omega)
      (fun lt => (start.tip_fee lt).1) ?_).spend le_rfl ?_
    · intro u z r eff
      have finish := start.tip_end hp call.frame.control.sp eff
      exact ⟨finish,fun _ => start.access t h selected finish.changed _⟩
    rintro u z r ⟨finish,delivered⟩
    exact ⟨r,⟨LazyTip.countsAfter c a.t vs.length,finish,delivered⟩,le_rfl⟩
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}

def lanes (a : Init.Args) (b : ℕ) (l r : Tr) (x : Region) :=
  x = scope l (Init.left a b) ∨ x = scope r (Init.right a b l)

theorem lanes.sub (n : ℕ) (hx : lanes a b l r x) : Part x (scope (.join b n l r) a) := by
  rcases hx with rfl|rfl
  · exact left_part a b n l r
  exact right_part a b n l r

theorem lanes.other (ht : 1 ≤ a.t) (hx : lanes a b l r x) : ¬ x.row a.t := by
  intro h
  rcases hx with rfl|rfl
  · have hn : 2*a.t ≤ a.t := Init.Below.le h
    omega
  · have hn : 2*a.t+1 ≤ a.t := Init.Below.le h
    omega

theorem lanes.limits (ht : 1 ≤ a.t) (hx : lanes a b l r x)
    (hl : h.xs.length ≤ l.cap) (_hr : h.ys.length ≤ r.cap) :
    let g := loopGeometry a b l r
    (∀ i, Queue.Plan.inChild g.leftRecords g.rightRecords h i → ¬ x.link i) ∧
    (∀ j, g.leftStart ≤ j → j < g.leftStart+2^g.leftBits → ¬ x.key j) ∧
    (∀ j, g.rightStart ≤ j → j < g.rightStart+2^g.rightBits → ¬ x.key j) := by
  have ln : (Init.left a b).t ≠ 1 := by change 2*a.t ≠ 1;omega
  have rn : (Init.right a b l).t ≠ 1 := by change 2*a.t+1 ≠ 1;omega
  have fitL := cap_fit l
  have fitR := cap_fit r
  rcases hx with rfl|rfl
  all_goals
    simp only [loopGeometry,Queue.Plan.inChild,Init.base,if_neg ln,if_neg rn,scope,Init.before,Init.nextBucket]
    simp only [Init.right,Init.left,Init.fan]
    refine ⟨?_,?_,?_⟩ <;> intros <;> omega

theorem Loaded.prefix {tr : Tr} {st : St} {Y : List VT}
    (old : Loaded s c tr a st d) (site : SubtreeAt (treeShape 3) Init.root tr a)
    (ne : 1 < a.t) (read : Replay.Read live Y st)
    (i : ℕ) (lo : Init.base tr a ≤ i) (hi : i < Init.base tr a+Y.length) :
    Protected topSlots (fun q => c q.tree) 2 i := by
  have upper := read.incl.length_le
  simp only [Replay.values,List.length_map] at upper
  refine .inr ⟨_,slot_of_subtree site ne.ne',?_⟩
  unfold SlotRow.Contains
  rw [slotOf_base]
  dsimp only
  rw [old.wait.length]
  omega

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}

theorem Active.keep_tables (A : Active xs e p a b n l r es c true h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hc : Replay.Cursor b l r es true h) (hx : lanes a b l r x)
    (fr : Change x sp s u c f) : LocalBuckets u a.t (loopGeometry a b l r) h := by
  have ht := (Init.ok_iff.mp (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1).1
  have hi := small_join site
  obtain ⟨links,lk,rk⟩ := hx.limits ht A.leftBound A.rightBound
  obtain ⟨_,_,L,R,_⟩ := A.children
  refine ⟨fr.table (by omega) A.tables.left (fun i lo lt => links i (.inl ⟨lo,lt⟩))
      (fun i lo lt => .inr (L.prefix (nested site (.left (.here _ _)))
        (by change 1 < 2*a.t;omega) hc.x i lo lt)) lk,
    fr.table (by omega) A.tables.right (fun i lo lt => links i (.inr ⟨lo,lt⟩))
      (fun i lo lt => .inr (R.prefix (nested site (.right (.here _ _)))
        (by change 1 < 2*a.t+1;omega) hc.y i lo lt)) rk⟩

theorem Active.access (A : Active xs e p a b n l r es c true h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hc : Replay.Cursor b l r es true h) :
    Access s l (Init.left a b) c ∧ Access s r (Init.right a b l) c := by
  have sep := (Queue.Plan.Storage.geometry_separation (BatchTip.layout_of_subtree site Init.top_layout)).1
  constructor
  · intro t k eq u sp f fr id
    have tabs := A.keep_tables site hc (.inl rfl) fr
    change 2*a.t = Queue.selected t k at eq
    unfold Queue.selected at eq
    split at eq
    · rename_i he
      have e' : Queue.opposite t k = 2*a.t+1 := by simp only [Queue.opposite,if_pos he];omega
      have e'' : Queue.selected t k = 2*a.t := by simp only [Queue.selected,if_pos he];omega
      exact BucketTable.access (h:=k) (id:=id) (e''.symm ▸ tabs.left) (e'.symm ▸ tabs.right) (.inl sep)
    · omega
  · intro t k eq u sp f fr id
    have tabs := A.keep_tables site hc (.inr rfl) fr
    change 2*a.t+1 = Queue.selected t k at eq
    unfold Queue.selected at eq
    split at eq
    · omega
    · rename_i he
      have e' : Queue.opposite t k = 2*a.t := by simp only [Queue.opposite,if_neg he];omega
      have e'' : Queue.selected t k = 2*a.t+1 := by simp only [Queue.selected,if_neg he];omega
      exact BucketTable.access (h:=k) (id:=id) (e''.symm ▸ tabs.right) (e'.symm ▸ tabs.left) (.inr sep)

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}

structure Allocation (s : MachineState) (a : Init.Args) (b n : ℕ) (l r : Tr)
    (es : List Entry) (c : ℕ → ℕ) (h : Half) (child rest : ℕ) : Prop where
  split : ∃ L R, Loaded s c l (Init.left a b) h.l L ∧ Loaded s c r (Init.right a b l) h.r R ∧
    child = childCost c h.xs.length h.ys.length L R ∧
    leftOver (held a n es.length) l.cap r.cap h.xs.length h.ys.length L R ≤ rest

theorem Active.allocate (A : Active xs e p a b n l r es c true h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hc : Replay.Cursor b l r es true h) (call : Queue.Called e s p a.t h)
    (space : 7313504+288*(a.k-1) ≤ p.toNat) :
    ∃ child rest, child+57+rest = d ∧ 32 ≤ rest ∧ Allocation s a b n l r es c h child rest ∧
      Queue.Plan.ChildPre (model xs) l r a b c h s child := by
  have ht := (Init.ok_iff.mp (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1).1
  obtain ⟨L,R,left,right,paid⟩ := A.children
  obtain ⟨rest,eq,low,budget⟩ := split_budget (c:=c) (k:=held a n es.length) (L:=L) (R:=R) (d:=d)
    A.leftBound A.rightBound paid
  refine ⟨_,rest,eq,low,⟨L,R,left,right,rfl,budget⟩,?_⟩
  rw [← call.frame.control.sp] at space
  unfold Queue.Plan.ChildPre childCost
  split
  · exact ⟨A.global,nested site (.left (.here _ _)),by change 1 < 2*a.t;omega,
      (A.access site hc).1,hc.left,⟨L,left,le_rfl⟩,space⟩
  exact ⟨A.global,nested site (.right (.here _ _)),by change 1 < 2*a.t+1;omega,
    (A.access site hc).2,hc.right,⟨R,right,le_rfl⟩,space⟩

end
end LazyRun

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace BatchPlan
namespace LazyRun
open Init (word rowAddr row_nat)
open Budget (SlotRow topSlots)
open Queue World Search.Insert PoolBridge
open S2769 (Tr St Half VT agree)
open BatchTip (RootUsed RootOwner)
open Replay (Entry)
open Queue.Plan (LoopData PhysicalLoop BucketGeometry loopGeometry LocalBuckets AppendInputs)

namespace PointerWrite

/-- Memory containing the immutable environment, values, and both shared
indices. The three FIFO arrays and row fields are outside this footprint. -/
def Core (s u : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 82072 ∨ (722072 ≤ q.toNat ∧ q.toNat < 1246360) ∨
    (1361064 ≤ q.toNat ∧ q.toNat < 5201064) ∨ (5841064 ≤ q.toNat ∧ q.toNat < 7281064) ∨
    7313504 ≤ q.toNat → u.getMem q = s.getMem q

theorem Core.cursor {s u : MachineState} {t : ℕ} (ht : t < 1024)
    (hm : Fill.CursorStable s u t) : Core s u := by
  intro q hq
  have hrow := row_nat ht (by decide : 8 < 14)
  apply hm q
  omega

theorem Core.shield {s u : MachineState} (h : Core s u) : Shield s u :=
  ⟨fun q l r => h q (by omega),fun q l r => h q (by omega),fun q l r => h q (by omega),
    fun j hj => h _ (by rw [value_nat hj];omega),
    fun j hj => h _ (by rw [second_nat hj];omega)⟩

theorem Core.children {s u : MachineState} (h : Core s u) {j : ℕ} (hj : j < 160000) (side : Bool) :
    Pairs.child u j side = Pairs.child s j side := by
  unfold Pairs.child
  rw [MachineState.getWord32,h _ (by rw [child_align hj side];omega)]
  rfl

theorem Core.pairs {s u : MachineState} (h : Core s u) : ChainsSame s u := by
  constructor <;> intro j hj
  · rw [MachineState.getWord32,h _ (by rw [alignToDword_toNat,ptr32_nat Pairs.roomHead hj.le];omega)]
    rfl
  · rw [MachineState.getWord32,h _ (by rw [alignToDword_toNat,ptr32_nat Pairs.roomNext hj.le];omega)]
    rfl

theorem Core.environment {s u : MachineState} {xs : List Leaf} (h : Core s u)
    (old : KeyEnvironment s xs) : KeyEnvironment u xs := by
  refine ⟨⟨old.leaves.len,?_⟩,?_,(h 16776888 (by decide)).trans old.deep⟩
  · intro i hi
    rw [leafWords,h _ (Or.inl (by rw [leaf_addr hi.le];omega)),h _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact old.leaves.data i hi
  · rw [MachineState.getByte,h _ (by decide)]
    exact old.level

theorem Core.progress {s u : MachineState} {counts : ℕ → ℕ} {xs : List Leaf} (h : Core s u)
    (old : Progress s counts 2 xs) (forest : RuntimeForest u counts (treeShape 3) Init.root) :
    Progress u counts 2 xs :=
  ⟨forest,old.family.move h.pairs h.shield (fun _ hi b => h.children hi b),
    h.environment old.environment,old.bounds,old.tip_bound⟩

theorem Core.waiting {s u : MachineState} {counts : ℕ → ℕ} {row : SlotRow} {st : St}
    (h : Core s u) (old : Waiting s counts row st)
    (bounds : row.lo+(Replay.seen st).length ≤ 160000)
    (first : u.getMem (rowAddr row.tree 10) = s.getMem (rowAddr row.tree 10))
    (clean : u.getMem (rowAddr row.tree 11) = s.getMem (rowAddr row.tree 11)) :
    Waiting u counts row st := by
  refine ⟨old.length,first.trans old.first,clean.trans old.clean,?_,?_,?_⟩
  · intro j hj
    have same := h.shield.value_eq (row.lo+j) (by omega)
    exact ⟨same.trans (old.values j hj).1,(old.values j hj).2⟩
  · intro j hj
    rw [Batch.keepId,h.shield.byte (by omega)]
    exact old.keep j hj
  · intro m l r X Y q eq
    obtain ⟨tip,content⟩ := old.keys m l r X Y q eq
    have len : (Replay.seen st).length = m.length := by rw [eq,Replay.seen,List.length_map]
    refine ⟨tip,?_,?_⟩
    · intro j hj
      have step (side : Bool) : value u (Pairs.child u (row.lo+j) side) =
          value s (Pairs.child s (row.lo+j) side) := by
        have hchild := content.prior j hj side
        rw [h.children (by omega) side,h.shield.value_eq _ (by omega)]
      have same : Pairs.pairAt u (row.lo+j) = Pairs.pairAt s (row.lo+j) := Prod.ext (step false) (step true)
      exact same.trans (content.pair j hj)
    · intro j hj side
      rw [h.children (by omega) side]
      exact content.prior j hj side

theorem cursor_row {s u : MachineState} {t q j : ℕ} (ht : t < 1024) (hq : q < 1024) (hj : j < 14)
    (ne : q ≠ t ∨ j ≠ 8) (hm : Fill.CursorStable s u t) :
    u.getMem (rowAddr q j) = s.getMem (rowAddr q j) := by
  have hne := Init.row_distinct hq ht hj (by decide : 8 < 14) ne
  rw [ne_eq,BitVec.toNat_eq,row_nat hq hj,row_nat ht (by decide : 8 < 14)] at hne
  apply hm
  rw [row_nat hq hj,row_nat ht (by decide : 8 < 14)]
  omega

def cursorRegion (a : Init.Args) : Region := ⟨(· = a.t),fun _ => False,fun _ => False,fun _ => False⟩

theorem change_cursor {s u : MachineState} {c : ℕ → ℕ} {a : Init.Args} {sp : ℕ}
    (ht : a.t < 1024) (hsp : 7313504 ≤ sp) (hm : Fill.CursorStable s u a.t) :
    Change (cursorRegion a) sp s u c c := by
  have hrow := row_nat ht (by decide : 8 < 14)
  have core := Core.cursor ht hm
  refine ⟨fun _ => le_rfl,fun _ _ => rfl,?_,?_,
    fun j hj _ side => core.children hj side,fun j hj _ => core.shield.byte hj,?_,?_,
    cursor_keeps hm ht (by omega)⟩
  · intro q j hq hj he
    apply cursor_row ht hq hj _ hm
    exact he.imp_right (by omega)
  · intro j hj _
    simp only [KeyRoot.stored,core.shield.low j hj,core.shield.high j hj]
  · intro j hj _
    have hnext := ptr32_nat Fill.roomNext hj.le
    have ha := alignToDword_toNat (ptr32 Fill.nextBase j)
    rw [hnext] at ha
    change (alignToDword (ptr32 Fill.nextBase j)).toNat = 5201064+4*j-(5201064+4*j)%8 at ha
    rw [MachineState.getWord32,hm _ (Or.inr (by rw [ha];omega))]
    rfl
  · intro j hj _
    have hk : u.getWord32 (ptr32 Fill.keysBase j) = s.getWord32 (ptr32 Fill.keysBase j) := by
      rw [MachineState.getWord32,hm _ (Or.inl (by
        rw [alignToDword_toNat,ptr32_nat (show room32 Fill.keysBase 8110 from room_keys) hj.le]
        unfold Fill.keysBase
        omega))]
      rfl
    have hh : u.getWord32 (ptr32 Fill.hitsBase j) = s.getWord32 (ptr32 Fill.hitsBase j) := by
      rw [MachineState.getWord32,hm _ (Or.inr (by
        rw [alignToDword_toNat,ptr32_nat Fill.roomHits hj.le]
        unfold Fill.hitsBase
        omega))]
      rfl
    exact ⟨hk,congrArg BitVec.toNat hh⟩

theorem cursor_part (a : Init.Args) (tr : Tr) : Part (cursorRegion a) (scope tr a) :=
  ⟨fun _ he => he ▸ Init.Below.self a.t,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩

theorem cursor_outside {a : Init.Args} (ht : 1 ≤ a.t) (b : ℕ) (l r : Tr) :
    Apart (cursorRegion a) (scope l (Init.left a b)) ∧
      Apart (cursorRegion a) (scope r (Init.right a b l)) := by
  have left (i : ℕ) (hi : Init.Below (Init.left a b).t i) : i ≠ a.t := by
    have hl := hi.le
    change 2*a.t ≤ i at hl
    omega
  have right (i : ℕ) (hi : Init.Below (Init.right a b l).t i) : i ≠ a.t := by
    have hr := hi.le
    change 2*a.t+1 ≤ i at hr
    omega
  exact ⟨⟨left,fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim⟩,
    ⟨right,fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim⟩⟩

private theorem row_waiting_room {s : MachineState} {c : ℕ → ℕ} {a : Init.Args} {tr : Tr} {st : St}
    {xs : List Leaf} (g : Global s c xs) (site : SubtreeAt (treeShape 3) Init.root tr a)
    (h : Waiting s c (slotOf tr a) st) (hr : a.t = 1 → (Replay.seen st).length = 0) :
    (slotOf tr a).lo+(Replay.seen st).length ≤ 160000 := by
  by_cases he : a.t = 1
  · simp [Init.base,he,hr he]
  · have mem := slot_of_subtree site he
    have r := (Budget.top_slots_range mem).2
    have q := g.progress.bounds _ mem
    have lim : Init.nextId (.join 19 1 (subTree 0) (subTree 1)) Init.root = 103838 :=
      Init.top_sizes.2.1
    rw [lim] at r
    have l := h.length
    omega

theorem active_stable {s u : MachineState} {c : ℕ → ℕ} {a : Init.Args}
    {b n : ℕ} {l r : Tr} {xs : List Leaf} {entry : MachineState} {p : Word}
    {es : List Entry} {live : Bool} {h : Half} {d : ℕ}
    (act : Active xs entry p a b n l r es c live h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = [])
    (space : 7313504 ≤ p.toNat) (hm : Fill.CursorStable s u a.t) :
    Active xs entry p a b n l r es c live h u d := by
  have ok := (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1
  have hpos := (Init.ok_iff.mp ok).1
  have small := small_join site
  have ht : a.t < 1024 := by omega
  have core := Core.cursor ht hm
  have fr := change_cursor (c:=c) (sp:=p.toNat) ht space hm
  have forest := Queue.Plan.Storage.forest_cursor act.global.progress.forest Init.top_layout ht hm
  have progress := core.progress act.global.progress forest
  have globals : Global u c xs := ⟨progress,act.global.cap⟩
  have pre := row_waiting_room act.global site act.parent (by
    intro he
    rw [stateOf,Replay.seen,root he]
    rfl)
  have waiting := core.waiting act.parent pre (cursor_row ht ht (by decide) (.inr (by decide)) hm)
    (cursor_row ht ht (by decide) (.inr (by decide)) hm)
  obtain ⟨L,R,left,right,paid⟩ := act.children
  obtain ⟨apartL,apartR⟩ := cursor_outside hpos b l r
  refine ⟨globals,act.saved.trans (fr.stack.raise (by omega)),waiting,
    Queue.Plan.Storage.local_buckets_cursor act.tables small hm,
    (cursor_row ht ht (by decide) (.inr (by decide)) hm).trans act.consumed,
    act.members,act.leftBound,act.rightBound,L,R,?_,?_,paid⟩
  · exact left.move fr act.global (nested site (.left (.here _ _))) (by change 1 < 2*a.t;omega) apartL
  · exact right.move fr act.global (nested site (.right (.here _ _))) (by change 1 < 2*a.t+1;omega) apartR

/-- The words touched by a FIFO append are outside the core transcript.
The bound on the previous tail is needed only in the nonempty case. -/
theorem Core.enqueue {s u : MachineState} {t id b opp : ℕ} (ht : t < 1024)
    (hi : id < 160000) (hb : b < 8110) (tail : Fill.TailBound s b)
    (mem : u.mem = (Fill.enqueue s t id b opp).mem) : Core s u := by
  intro q hq
  have row (j : ℕ) (hj : j < 14) : q ≠ rowAddr t j := by
    rw [ne_eq,BitVec.toNat_eq,row_nat ht hj]
    omega
  have next (j : ℕ) (hj : j < 160000) : q ≠ alignToDword (ptr32 Fill.nextBase j) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Fill.roomNext hj.le]
    unfold Fill.nextBase
    omega
  have hits : q ≠ alignToDword (ptr32 Fill.hitsBase b) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Fill.roomHits hb.le]
    unfold Fill.hitsBase
    omega
  have dest : q ≠ alignToDword (Fill.appendDest s b) := by
    unfold Fill.appendDest
    split
    · rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,
        ptr32_nat (show room32 Fill.keysBase 8110 from room_keys) hb.le]
      unfold Fill.keysBase
      omega
    · rename_i he
      exact next _ (tail he)
  rw [show u.getMem q = (Fill.enqueue s t id b opp).getMem q from congrFun mem q,
    Fill.enqueue,Fill.bucketFinished,MachineState.getMem_setMem_ne (row 8 (by decide)),
    MachineState.setWord32,MachineState.getMem_setMem_ne (next id hi),
    Fill.setHits,MachineState.setWord32,MachineState.getMem_setMem_ne hits,
    Fill.linked,MachineState.setWord32,MachineState.getMem_setMem_ne dest,
    Fill.bookkeep,MachineState.getMem_setMem_ne (row 9 (by decide)),
    MachineState.getMem_setMem_ne (row 6 (by decide))]

theorem enqueue_row_keep {s u : MachineState} {t id b opp q j : ℕ} (ht : t < 1024)
    (hi : id < 160000) (hb : b < 8110) (tail : Fill.TailBound s b)
    (hq : q < 1024) (hj : j < 14)
    (apart : q ≠ t ∨ (j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 9))
    (mem : u.mem = (Fill.enqueue s t id b opp).mem) :
    u.getMem (rowAddr q j) = s.getMem (rowAddr q j) := by
  rw [show u.getMem (rowAddr q j) = (Fill.enqueue s t id b opp).getMem (rowAddr q j) from congrFun mem _,
    enqueue_row ht hi hb hq hj tail,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def enqueueRegion (a : Init.Args) (b : ℕ) (l r : Tr) : Region :=
  let g := loopGeometry a b l r
  ⟨(· = a.t),fun _ => False,
    fun i => (g.leftRecords ≤ i ∧ i < g.leftRecords+g.leftCap) ∨
      (g.rightRecords ≤ i ∧ i < g.rightRecords+g.rightCap),
    fun k => (g.leftStart ≤ k ∧ k < g.leftStart+2^g.leftBits) ∨
      (g.rightStart ≤ k ∧ k < g.rightStart+2^g.rightBits)⟩

theorem change_enqueue {s u : MachineState} {c : ℕ → ℕ} {a : Init.Args} {b bid id opp sp : ℕ}
    {l r : Tr} (ht : a.t < 1024) (hi : id < 160000) (hb : bid < 8110) (tail : Fill.TailBound s bid)
    (space : 7313504 ≤ sp)
    (hid : (enqueueRegion a b l r).link id)
    (hbid : (enqueueRegion a b l r).key bid)
    (htail : nativeHead s bid ≠ 0#32 → (enqueueRegion a b l r).link (Fill.tailId s bid))
    (mem : u.mem = (Fill.enqueue s a.t id bid opp).mem) :
    Change (enqueueRegion a b l r) sp s u c c := by
  have core := Core.enqueue ht hi hb tail mem
  refine ⟨fun _ => le_rfl,fun _ _ => rfl,?_,?_,
    fun j hj _ side => core.children hj side,fun j hj _ => core.shield.byte hj,?_,?_,?_⟩
  · intro q j hq hj near
    exact enqueue_row_keep ht hi hb tail hq hj (near.imp_right (by omega)) mem
  · intro j hj _
    simp only [KeyRoot.stored,core.shield.low j hj,core.shield.high j hj]
  · intro j hj hj'
    have he : j ≠ id := fun eq => hj' (eq ▸ hid)
    have ht' : ¬ (nativeHead s bid ≠ 0#32 ∧ j = Fill.tailId s bid) :=
      fun ⟨hne,eq⟩ => hj' (eq ▸ htail hne)
    have hm : u.getWord32 (ptr32 Fill.nextBase j) = (Fill.enqueue s a.t id bid opp).getWord32
        (ptr32 Fill.nextBase j) := by simp only [MachineState.getWord32,MachineState.getMem,mem]
    rw [hm,enqueue_next ht hi hb hj tail,if_neg he,if_neg ht']
  · intro j hj hj'
    have he : j ≠ bid := fun eq => hj' (eq ▸ hbid)
    constructor
    · have hm : nativeHead u j = nativeHead (Fill.enqueue s a.t id bid opp) j := by
        simp only [nativeHead,MachineState.getWord32,MachineState.getMem,mem]
      rw [hm,enqueue_keys ht hi hb hj tail,if_neg (fun h => he h.2)]
    · have hm : Fill.tailId u j = Fill.tailId (Fill.enqueue s a.t id bid opp) j := by
        simp only [Fill.tailId,MachineState.getWord32,MachineState.getMem,mem]
      rw [hm,Fill.tailId,enqueue_hits ht hi hb hj tail,if_neg he]
      rfl
  · intro q hq
    exact (congrFun mem q).trans (enqueue_keeps ht hi hb tail space q hq)

theorem enqueue_regions {a : Init.Args} (ht : 1 ≤ a.t) (b : ℕ) (l r : Tr) :
    Apart (enqueueRegion a b l r) (scope l (Init.left a b)) ∧
      Apart (enqueueRegion a b l r) (scope r (Init.right a b l)) := by
  have L := cap_fit l
  have R := cap_fit r
  have lne : 2*a.t ≠ 1 := by omega
  have nonzero : a.t ≠ 0 := by omega
  obtain ⟨leftRow,rightRow⟩ := cursor_outside ht b l r
  refine ⟨⟨leftRow.rows,fun _ _ h => h.elim,?_,?_⟩,⟨rightRow.rows,fun _ _ h => h.elim,?_,?_⟩⟩
  all_goals
    intro i hi h
    simp [enqueueRegion,scope,loopGeometry,Init.base,lne,nonzero,
      Init.before,Init.left,Init.right,Init.nextBucket,Init.fan] at hi h
    omega

theorem enqueue_part {a : Init.Args} (ht : 1 ≤ a.t) (b n : ℕ) (l r : Tr) :
    Part (enqueueRegion a b l r) (scope (.join b n l r) a) := by
  have L := cap_fit l
  have R := cap_fit r
  have lne : 2*a.t ≠ 1 := by omega
  have nonzero : a.t ≠ 0 := by omega
  refine ⟨fun _ he => he ▸ Init.Below.self a.t,fun _ h => h.elim,?_,?_⟩
  all_goals
    intro i h
    simp [enqueueRegion,scope,loopGeometry,Init.base,lne,nonzero,Init.before,
      Init.left,Init.right,Init.nextBucket,Init.buckets,Init.fan,Init.values,
      show (Tr.join b n l r).cap = n from rfl] at h ⊢
    omega

theorem bucket_tail_member {s : MachineState} {b : ℕ} {ids : List ℕ}
    (lst : BucketList s b ids) (hn : nativeHead s b ≠ 0#32) : Fill.tailId s b ∈ ids := by
  cases ids with
  | nil => exact False.elim (hn (by simpa [headId] using lst.head))
  | cons i ids =>
    rw [lst.tail (by simp),List.getLastD_cons]
    exact List.getLastD_mem_cons

theorem enqueue_geometry {s : MachineState} {a : Init.Args} {b id : ℕ} {l r : Tr}
    {h : Half} {st : St} {x : VT}
    (prepared : AppendInputs s a.t b (loopGeometry a b l r) h st x id)
    (oldL : h.xs.length ≤ l.cap) (oldR : h.ys.length ≤ r.cap) :
    (enqueueRegion a b l r).link id ∧
      (enqueueRegion a b l r).key (bucketHere s a.t id h) ∧
      (nativeHead s (bucketHere s a.t id h) ≠ 0#32 →
        (enqueueRegion a b l r).link (Fill.tailId s (bucketHere s a.t id h))) := by
  let g := loopGeometry a b l r
  by_cases eq : h.xs.length = h.ys.length
  · have chosen : id = g.leftRecords+h.xs.length := by rw [prepared.selected,if_pos eq]
    have len := prepared.left
    simp only [accept,if_pos eq,List.length_append,List.length_singleton] at len
    have bid := prepared.buckets.left.bucket_range (s.getMem (valPtr id))
    have here : bucketHere s a.t id h = Fill.bucket s (2*a.t) (s.getMem (valPtr id)) := by
      simp only [bucketHere,Queue.selected,eq,ite_true,Nat.add_zero]
    have idx : g.leftRecords ≤ id ∧ id < g.leftRecords+g.leftCap := by
      change h.xs.length+1 ≤ g.leftCap at len
      omega
    refine ⟨Or.inl idx,Or.inl (here.symm ▸ bid),?_⟩
    intro hn
    rw [here] at hn ⊢
    have listed := prepared.buckets.left.lists _ bid.1 bid.2
    have last := mem_partition.mp (bucket_tail_member listed hn)
    exact Or.inl ⟨last.1,last.2.1.trans_le (Nat.add_le_add_left oldL _)⟩
  · have chosen : id = g.rightRecords+h.ys.length := by rw [prepared.selected,if_neg eq]
    have len := prepared.right
    simp only [accept,if_neg eq,List.length_append,List.length_singleton] at len
    have bid := prepared.buckets.right.bucket_range (s.getMem (valPtr id))
    have here : bucketHere s a.t id h = Fill.bucket s (2*a.t+1) (s.getMem (valPtr id)) := by
      simp only [bucketHere,Queue.selected,eq,ite_false]
    have idx : g.rightRecords ≤ id ∧ id < g.rightRecords+g.rightCap := by
      change h.ys.length+1 ≤ g.rightCap at len
      omega
    refine ⟨Or.inr idx,Or.inr (here.symm ▸ bid),?_⟩
    intro hn
    rw [here] at hn ⊢
    have listed := prepared.buckets.right.lists _ bid.1 bid.2
    have last := mem_partition.mp (bucket_tail_member listed hn)
    exact Or.inr ⟨last.1,last.2.1.trans_le (Nat.add_le_add_left oldR _)⟩

/-- A fill changes the queue state without changing the parent log.
Its parent row can be read with the new queue state before appending. -/
theorem waiting_view {s : MachineState} {c : ℕ → ℕ} {row : SlotRow}
    {es : List Entry} {h h' : Half} (old : Waiting s c row (stateOf es h)) :
    Waiting s c row (stateOf es h') := by
  refine ⟨old.length,old.first,old.clean,old.values,old.keep,?_⟩
  intro m l r X Y q he
  obtain ⟨nt,content⟩ := old.keys _ _ _ _ _ _ rfl
  have same := (St.join.inj he).1
  exact ⟨nt,same ▸ content⟩

/-- The child has already returned and may have extended the shared
transcript. The parent FIFO has yet to consume the accepted record. -/
structure AppendState (xs : List Leaf) (entry : MachineState) (p : Word) (a : Init.Args)
    (b n : ℕ) (l r : Tr) (es : List Entry) (c : ℕ → ℕ) (h : Half) (st : St) (x : VT)
    (s : MachineState) (d : ℕ) : Prop where
  global : Global s c xs
  saved : KeepsAbove (p.toNat+96) entry s
  parent : Waiting s c (slotOf (.join b n l r) a) (stateOf es (accept b h x st))
  left : h.xs.length ≤ l.cap
  right : h.ys.length ≤ r.cap
  children : ∃ L R, Loaded s c l (Init.left a b) (accept b h x st).l L ∧
    Loaded s c r (Init.right a b l) (accept b h x st).r R ∧
    LoopPaid true c (held a n es.length) l.cap r.cap (accept b h x st).xs.length
      (accept b h x st).ys.length L R d

theorem AppendState.append {s u entry : MachineState} {p : Word} {a : Init.Args} {xs : List Leaf}
    {b n id d : ℕ} {l r : Tr} {es : List Entry} {c : ℕ → ℕ} {h : Half} {st : St} {x : VT}
    (act : AppendState xs entry p a b n l r es c h st x s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = []) (space : 7313504 ≤ p.toNat)
    (prepared : AppendInputs s a.t b (loopGeometry a b l r) h st x id)
    (delivery : Delivery entry s p a.t id h (some x,st))
    (mem : u.mem = (enqueueChild s a.t id h).mem)
    (tables : LocalBuckets u a.t (loopGeometry a b l r) (accept b h x st)) :
    Active xs entry p a b n l r es c true (accept b h x st) u d := by
  have ok := (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1
  have hpos := (Init.ok_iff.mp ok).1
  have small := small_join site
  have ht : a.t < 1024 := by omega
  have nonempty : id ≠ 0 := by intro e;have := delivery.zero.mp e;cases this
  obtain ⟨idLink,key,tailLink⟩ := enqueue_geometry prepared act.left act.right
  have hb := delivery.own nonempty
  have hi := delivery.limit
  have tail := delivery.tail nonempty
  have core := Core.enqueue ht hi hb tail mem
  have frame := change_enqueue (c:=c) ht hi hb tail space idLink key tailLink mem
  have forest := Queue.Plan.Storage.forest_enqueue act.global.progress.forest Init.top_layout ht delivery nonempty mem
  have globals : Global u c xs := ⟨core.progress act.global.progress forest,act.global.cap⟩
  have pre := row_waiting_room act.global site act.parent (by
    intro he
    rw [stateOf,Replay.seen,root he]
    rfl)
  have waiting := core.waiting act.parent pre
    (enqueue_row_keep ht hi hb tail ht (by decide) (.inr (by decide)) mem)
    (enqueue_row_keep ht hi hb tail ht (by decide) (.inr (by decide)) mem)
  have consumed : u.getMem (rowAddr a.t 6) = word (h.xs.length+h.ys.length+1) := by
    rw [show u.getMem (rowAddr a.t 6) = (enqueueChild s a.t id h).getMem (rowAddr a.t 6) from congrFun mem _,
      enqueueChild,enqueue_row ht hi hb ht (by decide) tail,
      if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,rfl⟩,prepared.count]
    exact bv_ofNat_add _ _
  have size : (accept b h x st).xs.length+(accept b h x st).ys.length = h.xs.length+h.ys.length+1 := by
    by_cases eq : h.xs.length = h.ys.length <;> simp [accept,eq] <;> omega
  obtain ⟨L,R,left,right,paid⟩ := act.children
  obtain ⟨apartL,apartR⟩ := enqueue_regions hpos b l r
  refine ⟨globals,act.saved.trans (frame.stack.raise (by omega)),waiting,tables,size.symm ▸ consumed,
    QueueMembers.accept b h st x,prepared.left,prepared.right,L,R,?_,?_,paid⟩
  · exact left.move frame act.global (nested site (.left (.here _ _))) (by change 1 < 2*a.t;omega) apartL
  · exact right.move frame act.global (nested site (.right (.here _ _))) (by change 1 < 2*a.t+1;omega) apartR

end PointerWrite
end LazyRun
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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}

theorem Active.keep_parent (A : Active xs e p a b n l r es c true h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = []) (hx : lanes a b l r x) (fr : Change x sp s u c f) :
    Waiting u f (slotOf (.join b n l r) a) (stateOf es h) := by
  have ht := (Init.ok_iff.mp (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1).1
  have hn := hx.other ht
  by_cases eq : a.t = 1
  · have z := root eq
    subst es
    have tt := slotOf_tree (.join b n l r) a
    have len := A.parent.length
    have first := A.parent.first
    have clean := A.parent.clean
    rw [tt,fr.count _ hn] at len
    rw [tt] at first clean
    refine ⟨by rw [tt];exact len,?_,?_,fun _ hi => (by cases hi),fun _ hi => (by cases hi),?_⟩
    · rw [tt,fr.rows _ _ (by omega) (by decide) (.inl hn),first]
    · rw [tt,fr.rows _ _ (by omega) (by decide) (.inl hn),clean]
    intro m l' r' X Y q he
    cases he
    exact ⟨rfl,fun _ hi => (by cases hi),fun _ hi => (by cases hi)⟩
  refine fr.waiting A.global (slot_of_subtree site eq) (by rw [slotOf_tree];exact hn) ?_ A.parent
  intro i hi
  unfold SlotRow.Contains at hi
  rw [slotOf_base,Init.base,if_neg eq,Init.before,Init.values,Tr.cap] at hi
  rcases hx with rfl|rfl <;> simp only [scope,Init.left,Init.right] <;> omega

theorem rehalf {row : SlotRow} (h' : Half)
    (w : Waiting s c row (stateOf es h)) : Waiting s c row (stateOf es h') := by
  refine ⟨w.length,w.first,w.clean,w.values,w.keep,?_⟩
  intro m l' r' X Y q he
  cases he
  exact w.keys _ _ _ _ _ _ rfl

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}

def resultHalf (b : ℕ) (h : Half) (z : Option VT × St) : Half :=
  match z.1 with
  | some x => accept b h x z.2
  | none => reject h z.2

def Supplied (s : MachineState) (a : Init.Args) (b n : ℕ) (l r : Tr)
    (es : List Entry) (c : ℕ → ℕ) (live : Bool) (h : Half) (d : ℕ) :=
  ∃ L R, Loaded s c l (Init.left a b) h.l L ∧ Loaded s c r (Init.right a b l) h.r R ∧
    LoopPaid live c (held a n es.length) l.cap r.cap h.xs.length h.ys.length L R d

theorem Allocation.receive (A : Active xs e p a b n l r es c true h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (hc : Replay.Cursor b l r es true h) (alloc : Allocation s a b n l r es c h child rest)
    (post : ChildPost (model xs) l r a b c f h s u z price) :
    Global u f xs ∧ (∃ x, lanes a b l r x ∧ Change x (s.getReg .x2).toNat s u c f) ∧
    u.getReg .x10 = word (returnedId z (nextRecord (loopGeometry a b l r) h)) ∧
    Supplied u a b n l r es f z.1.isSome (resultHalf b h z) (rest+price) := by
  have ht := (Init.ok_iff.mp (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1).1
  obtain ⟨L,R,left,right,_,part⟩ := alloc.split
  have sep := siblings ht b l r
  rw [ChildPost] at post
  split at post <;> rename_i he
  · change End xs l (Init.left a b) c f h.l s z u price at post
    refine ⟨post.global,⟨_,.inl rfl,post.changed⟩,?_,?_⟩
    · have len := congrArg List.length (hc.x.all rfl)
      simp only [Replay.values,List.length_map] at len
      rw [nextRecord,if_pos he,len]
      exact post.reg
    obtain ⟨P,loaded,back,funds⟩ := post.loaded
    have stay := right.move post.changed A.global (nested site (.right (.here _ _)))
      (by change 1 < 2*a.t+1;omega) sep
    rcases z with ⟨_|y,st⟩
    · simp only [resultHalf,reject,if_pos he]
      exact ⟨P,R,loaded,stay,after_none A.leftBound A.rightBound part back⟩
    · have paid := after_some A.leftBound A.rightBound part (funds rfl)
      rw [if_pos he] at paid
      simp only [resultHalf,accept,if_pos he,Supplied,List.length_append,List.length_singleton]
      exact ⟨P,R,loaded,stay,paid⟩
  · change End xs r (Init.right a b l) c f h.r s z u price at post
    refine ⟨post.global,⟨_,.inr rfl,post.changed⟩,?_,?_⟩
    · have len := congrArg List.length (hc.y.all rfl)
      simp only [Replay.values,List.length_map] at len
      rw [nextRecord,if_neg he,len]
      exact post.reg
    obtain ⟨P,loaded,back,funds⟩ := post.loaded
    have stay := left.move post.changed A.global (nested site (.left (.here _ _)))
      (by change 1 < 2*a.t;omega) sep.flip
    rcases z with ⟨_|y,st⟩
    · simp only [resultHalf,reject,if_neg he]
      exact ⟨L,P,stay,loaded,after_none A.leftBound A.rightBound part back⟩
    · have paid := after_some A.leftBound A.rightBound part (funds rfl)
      rw [if_neg he] at paid
      simp only [resultHalf,accept,if_neg he,Supplied,List.length_append,List.length_singleton]
      exact ⟨L,P,stay,loaded,paid⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}

structure Running (xs : List Leaf) (entry : MachineState) (p : Word) (a : Init.Args)
    (b n : ℕ) (l r : Tr) (es : List Entry) (initial c : ℕ → ℕ)
    (live : Bool) (h : Half) (s : MachineState) (d : ℕ) : Prop where
  active : Active xs entry p a b n l r es c live h s d
  changed : Change (scope (.join b n l r) a) (p.toNat+96) entry s initial c

structure Arrived (xs : List Leaf) (entry : MachineState) (p : Word) (a : Init.Args)
    (b n : ℕ) (l r : Tr) (es : List Entry) (initial f : ℕ → ℕ)
    (h : Half) (z : Option VT × St) (s : MachineState) (d : ℕ) : Prop where
  global : Global s f xs
  changed : Change (scope (.join b n l r) a) (p.toNat+96) entry s initial f
  parent : Waiting s f (slotOf (.join b n l r) a) (stateOf es h)
  tables : LocalBuckets s a.t (loopGeometry a b l r) h
  consumed : s.getMem (rowAddr a.t 6) = word (h.xs.length+h.ys.length)
  cursor : s.getMem (rowAddr a.t 8) = 0
  off : ∃ i, s.getMem (rowAddr a.t 9) = word i ∧ i < 160000
  empty : h.q = []
  left : h.xs.length ≤ l.cap
  right : h.ys.length ≤ r.cap
  reg : s.getReg .x10 = word (returnedId z (nextRecord (loopGeometry a b l r) h))
  supplied : Supplied s a b n l r es f z.1.isSome (resultHalf b h z) d

theorem Running.arrive (run : Running xs e p a b n l r es initial c true h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = []) (hc : Replay.Cursor b l r es true h) (empty : h.q = [])
    (call : Queue.Called e s p a.t h) (off : ∃ i, s.getMem (rowAddr a.t 9) = word i ∧ i < 160000)
    (alloc : Allocation s a b n l r es c h child rest)
    (post : ChildPost (model xs) l r a b c f h s u z price) :
    Arrived xs e p a b n l r es initial f h z u (rest+price) := by
  have ht := (Init.ok_iff.mp (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1).1
  have hi := small_join site
  obtain ⟨g,⟨x,hx,fr⟩,reg,supply⟩ := alloc.receive run.active site hc post
  rw [call.frame.control.sp] at fr
  have row := hx.other ht
  obtain ⟨i,eq,bound⟩ := off
  refine ⟨g,run.changed.trans (fr.expand (hx.sub n) (by omega)),
    run.active.keep_parent site root hx fr,run.active.keep_tables site hc hx fr,
    (fr.rows _ _ (by omega) (by decide) (.inl row)).trans run.active.consumed,
    (fr.rows _ _ (by omega) (by decide) (.inl row)).trans call.cursor,
    ⟨i,(fr.rows _ _ (by omega) (by decide) (.inl row)).trans eq,bound⟩,empty,
    run.active.leftBound,run.active.rightBound,reg,supply⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}

theorem index_before_limit {tr : Tr} {i : ℕ}
    (site : SubtreeAt (treeShape 3) Init.root tr a)
    (ne : 1 < a.t) (lt : i < tr.cap) : Init.base tr a+i < 160000 := by
  refine slot_id_bound (slot_of_subtree site ne.ne') (n:=tr.cap) (by rw [slotOf_cap];omega) ?_
  rw [SlotRow.Contains,slotOf_base]
  omega

theorem Arrived.inputs {id : ℕ} {y : VT} {st : St}
    (A : Arrived xs e p a b n l r es initial c h (some y,st) s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (del : Queue.Delivery e s p a.t id h (some y,st))
    (hc : Replay.Cursor b l r es true (accept b h y st)) :
    AppendInputs s a.t b (loopGeometry a b l r) h st y id := by
  have layout := BatchTip.layout_of_subtree site Init.top_layout
  have ht := (Init.ok_iff.mp (Init.layout_join.mp layout).1).1
  have len : c a.t = es.length := by
    have eq := A.parent.length
    rw [slotOf_tree,stateOf,Replay.seen,List.length_map] at eq
    exact eq
  have row := BatchTip.rows_of_subtree site A.global.progress.forest
  rw [len] at row
  obtain ⟨_,_,L,R,_⟩ := A.supplied
  have sl := nested site (.left (.here _ _))
  have sr := nested site (.right (.here _ _))
  refine Queue.Plan.Storage.append_inputs layout row A.consumed A.tables del A.reg ?_ hc
    (L.row A.global sl).2 (R.row A.global sr).2
  obtain ⟨_,_,hl,hr⟩ := delivered_history hc
  unfold nextRecord
  split <;> rename_i he
  · simp only [accept,if_pos he,List.length_append,List.length_singleton] at hl
    exact index_before_limit sl (by change 1 < 2*a.t;omega) hl
  simp only [accept,if_neg he,List.length_append,List.length_singleton] at hr
  exact index_before_limit sr (by change 1 < 2*a.t+1;omega) hr

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}

open PointerWrite

theorem Running.stable (A : Running xs e p a b n l r es initial c live h s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = []) (space : 7313504 ≤ p.toNat)
    (hm : Fill.CursorStable s u a.t) :
    Running xs e p a b n l r es initial c live h u d := by
  have hi := small_join site
  exact ⟨active_stable A.active site root space hm,
    A.changed.trans ((change_cursor (by omega) space hm).expand (cursor_part _ _) (by omega))⟩

theorem Arrived.append {id : ℕ} {y : VT} {st : St}
    (A : Arrived xs e p a b n l r es initial c h (some y,st) s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = []) (space : 7313504 ≤ p.toNat)
    (del : Queue.Delivery e s p a.t id h (some y,st))
    (mem : u.mem = (Queue.enqueueChild s a.t id h).mem)
    (tables : LocalBuckets u a.t (loopGeometry a b l r) (accept b h y st))
    (hc : Replay.Cursor b l r es true (accept b h y st)) :
    Running xs e p a b n l r es initial c true (accept b h y st) u d := by
  have ht := (Init.ok_iff.mp (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1).1
  have hi := small_join site
  have prepared := A.inputs site del hc
  have start : AppendState xs e p a b n l r es c h st y s d :=
    ⟨A.global,A.changed.stack,rehalf _ A.parent,A.left,A.right,A.supplied⟩
  have nonempty : id ≠ 0 := by intro eq;have := del.zero.mp eq;cases this
  obtain ⟨link,key,tail⟩ := enqueue_geometry prepared A.left A.right
  have frame := change_enqueue (c:=c) (by omega) del.limit (del.own nonempty) (del.tail nonempty)
    space link key tail mem
  exact ⟨start.append site root space prepared del mem tables,
    A.changed.trans (frame.expand (enqueue_part ht b n l r) (by omega))⟩

theorem Arrived.reject {st : St}
    (A : Arrived xs e p a b n l r es initial c h (none,st) s d)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = []) (space : 7313504 ≤ p.toNat)
    (mem : u.mem = s.mem) :
    Running xs e p a b n l r es initial c false (Queue.reject h st) u d ∧
    ∃ i, CursorMemory u a.t i [] (Queue.reject h st) (Queue.contiguousPick
      (loopGeometry a b l r).leftRecords (loopGeometry a b l r).rightRecords) := by
  have xeq : (Queue.reject h st).xs = h.xs := by unfold Queue.reject;split <;> rfl
  have yeq : (Queue.reject h st).ys = h.ys := by unfold Queue.reject;split <;> rfl
  have qeq : (Queue.reject h st).q = [] := by unfold Queue.reject;split <;> exact A.empty
  have count : s.getMem (rowAddr a.t 6) =
      word ((Queue.reject h st).xs.length+(Queue.reject h st).ys.length) := by
    rw [xeq,yeq];exact A.consumed
  have start : Running xs e p a b n l r es initial c false (Queue.reject h st) s d := by
    refine ⟨⟨A.global,A.changed.stack,rehalf _ A.parent,?_,count,QueueMembers.initial qeq,
      by rw [xeq];exact A.left,by rw [yeq];exact A.right,A.supplied⟩,A.changed⟩
    exact ⟨by rw [xeq];exact A.tables.left,by rw [yeq];exact A.tables.right⟩
  obtain ⟨i,eq,lt⟩ := A.off
  refine ⟨start.stable site root space (fun j _ => congrFun mem j),
    i,(congrFun mem _).trans eq,(congrFun mem _).trans A.cursor,
    (congrFun mem _).trans count,lt,fun h => absurd rfl h,trivial,?_⟩
  rw [qeq]
  rfl

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}

open Queue.Plan (RecursiveLoop)
open Queue.World (ChildStack)

/-- The same loop handles the root and each resumed internal call. -/
def program (xs : List Leaf) (e : MachineState) (p : Word) (es : List Entry) (initial : ℕ → ℕ)
    (site : SubtreeAt (treeShape 3) Init.root (.join b n l r) a)
    (root : a.t = 1 → es = []) (stack : ChildStack p) (room : 7313504+288*(a.k-1) ≤ p.toNat) :
    RecursiveLoop (model xs) xs e p a b l r es where
  tree := ⟨(Init.ok_iff.mp (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).1).1,
    small_join site⟩
  stack := stack
  above := by omega
  storage := Running xs e p a b n l r es initial
  allocation c h s child rest := Allocation s a b n l r es c h child rest
  arrived := Arrived xs e p a b n l r es initial
  rows _ _ _ _ run := by
    obtain ⟨_,_,L,R,_⟩ := run.active.children
    exact ⟨(L.row run.active.global (nested site (.left (.here _ _)))).1,
      (R.row run.active.global (nested site (.right (.here _ _)))).1⟩
  stable _ _ _ _ _ _ run hm := run.stable site root (by omega) hm
  stop _ _ _ _ run := ⟨run.active.stop,run.changed⟩
  split _ _ _ _ _ run _ hc _ _ call hm :=
    (run.stable site root (by omega) hm).active.allocate site hc call room
  lift _ w _ _ _ _ _ _ _ _ _ run call hm before hc nil _ _ alloc _ post _ := by
    have small := small_join site
    have eq := PointerWrite.cursor_row (t:=a.t) (q:=a.t) (j:=9) (by omega) (by omega)
      (by decide) (.inr (by decide)) hm
    exact (run.stable site root (by omega) hm).arrive site root hc nil call
      ⟨w.off,eq.trans before.memory.offWord,before.memory.bound⟩ alloc post
  inputs _ _ _ _ _ _ _ back del hc := back.inputs site del hc
  appendStorage _ _ _ _ _ _ _ _ back del mem tabs hc := back.append site root (by omega) del mem tabs hc
  rejectStorage _ _ _ _ _ _ back mem := back.reject site root (by omega) mem

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}

open Queue World
variable {lo hi : ℕ}

theorem Change.stack_only (x : Region) (c : ℕ → ℕ)
    (mem : Stable s u lo hi) (space : 7313504 ≤ lo) :
    Change x hi s u c c := by
  have same : Untouched s u := fun q _ hq => mem q (.inl (by omega))
  have read {base n i : ℕ} (hr : room32 base n) (hb : base+4*n ≤ 7313504) (lt : i < n) :
      u.getWord32 (ptr32 base i) = s.getWord32 (ptr32 base i) := by
    rw [MachineState.getWord32,mem _ (Or.inl (by rw [alignToDword_toNat,ptr32_nat hr lt.le];omega))]
    rfl
  refine ⟨fun _ => le_rfl,fun _ _ => rfl,
    fun t j ht hj _ => mem _ (.inl (by rw [row_nat ht hj];omega)),?_,?_,
    fun i lt _ => same.shield.byte lt,fun i lt _ => read Fill.roomNext (by decide) lt,
    fun j hj _ => ⟨read room_keys (by decide) hj,congrArg BitVec.toNat (read Fill.roomHits (by decide) hj)⟩,
    fun q hq => mem _ (.inr hq)⟩
  · intro j hj _
    simp only [KeyRoot.stored,same.shield.low j hj,same.shield.high j hj]
  · intro j hj _ side
    unfold Pairs.child
    rw [MachineState.getWord32,mem _ (Or.inl (by rw [child_align hj side];omega))]
    rfl

theorem Global.stack (g : Global s c xs) (mem : Stable s u lo hi)
    (space : 7313504 ≤ lo) (lim : hi ≤ 16776888) : Global u c xs := by
  have w := g.progress
  have env := w.environment
  refine ⟨⟨Queue.Plan.runtime_stack w.forest Init.top_layout mem (by omega),
    w.family.static (fun q _ hq => mem q (.inl (by omega))),
    ⟨⟨env.leaves.len,?_⟩,?_,(mem 16776888 (.inr lim)).trans env.deep⟩,
    w.bounds,w.tip_bound⟩,g.cap⟩
  · intro i hi
    rw [leafWords,mem _ (Or.inl (by rw [leaf_addr hi.le];omega)),
      mem _ (Or.inl (by rw [leaf_mid hi];omega))]
    exact env.leaves.data i hi
  · rw [MachineState.getByte,mem _ (Or.inl (by change 82048 < lo;omega))]
    exact env.level

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}

open Queue (rootFrame rootHalf)
open Queue.Plan (LocalNext RootPostModel BatchReserve rootLeftArgs rootRightArgs rootExtraBudget)

theorem root_stack : Queue.World.ChildStack rootFrame :=
  Queue.World.child_stack (by unfold rootFrame Routing.room;decide) (by decide) (by decide)

/-- Close the root fill, including its batch fallback, from the two
strictly smaller lazy calls. -/
def at_root (hi : Init.Ready s xs)
    (hl : LocalNext (model xs) xs (subTree 0) rootLeftArgs)
    (hr : LocalNext (model xs) xs (subTree 1) rootRightArgs) :
    RootPostModel BatchReserve s xs := by
  refine RootPostModel.of_recursive_loop
    (program xs s rootFrame [] (fun _ => 0) root_site (fun _ => rfl) root_stack (by decide))
    (fun _ => 0) hl hr ?_ ?_
  · intro u he _ _ _ _ _
    exact ⟨root_boot hi he,Change.stack_only _ _ he.stable (by decide)⟩
  intro u z w r fin
  have data : Running xs s rootFrame Init.root 19 1 (subTree 0) (subTree 1) []
      (fun _ => 0) w.world z.1 z.2 u w.remaining := fin.storage
  obtain ⟨_,_,_,le,_⟩ := fin.cursor
  exact root_finish data.active fin.order (by omega)

end
end LazyRun

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace BatchPlan
namespace LazyRun
open Init (word rowAddr row_nat)
open Budget (SlotRow topSlots)
open Queue World Search.Insert PoolBridge
open S2769 (Tr St Half VT agree)
open BatchTip (RootUsed RootOwner)
open Replay (Entry)
open Queue.Plan (loopGeometry PrimingMemory comparisonReserve)
open LazyCharge

theorem Start.join_memory {s : MachineState} {a : Init.Args} {j : Join}
    {c : ℕ → ℕ} {xs : List Leaf} {d : ℕ}
    (start : Start xs j.tree a c (joined j.es j.h) s d) :
    JoinMemory s a j (Init.base j.tree a) := by
  obtain ⟨price,loaded,_⟩ := start.loaded
  have len : c a.t = j.es.length := by simpa [Join.tree,joined,Replay.seen] using loaded.wait.length
  have size : j.es.length ≤ j.n := start.well.1
  have fields := BatchTip.rows_of_subtree start.site start.global.progress.forest
  rw [len] at fields
  have here := slot_of_subtree start.site start.branch.ne'
  have bound := (Budget.top_slots_range here).2
  have top : Init.nextId (.join 19 1 (subTree 0) (subTree 1)) Init.root = 103838 := Init.top_sizes.2.1
  rw [slotOf_base,slotOf_cap,top] at bound
  change Init.base j.tree a + 2*j.n ≤ 103838 at bound
  exact JoinMemory.of_rows (BatchTip.layout_of_subtree start.site Init.top_layout) fields (by omega) (by omega)

theorem Active.pair_memory {s e : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {c : ℕ → ℕ} {xs : List Leaf} {d : ℕ} {live : Bool} {h : Half}
    (A : Active xs e p a j.b j.n j.tl j.tr j.es c live h s d)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (branch : 1 < a.t) :
    PairMemory s a (Init.base j.tree a) j.es.length (feeAt j.tree a c) (j.es.map Prod.snd) := by
  let lo := Init.base j.tree a
  have len : c a.t = j.es.length := by simpa [Join.tree,stateOf,Replay.seen] using A.parent.length
  have here := slot_of_subtree site branch.ne'
  have cap : c a.t ≤ 2*j.n := A.global.progress.bounds _ here
  have row := BatchTip.rows_of_subtree site A.global.progress.forest
  have row' : NodeRows s j.tree a (j.es.map Prod.snd).length := by simpa [len] using row
  have noTip := (Init.layout_join.mp (BatchTip.layout_of_subtree site Init.top_layout)).2.1
  have tables := family_tables A.global.progress.family A.global.progress.bounds
  suffices PairMemory s a lo (j.es.map Prod.snd).length (feeAt j.tree a c) (j.es.map Prod.snd) by
    simpa only [List.length_map] using this
  refine PairMemory.of_indices (b:=j.b) (n:=j.n) (l:=j.tl) (r:=j.tr)
    row' rfl noTip A.global.progress.environment tables.seen tables.pairs A.parent.values ?_ ?_
  · intro i hl hi
    rw [← used_eq_root c A.global.progress.bounds]
    have inside : (slotOf j.tree a).Contains (c a.t) i := by
      change lo ≤ i ∧ i < lo+c a.t
      rw [List.length_map] at hi
      exact ⟨hl,len ▸ hi⟩
    have inside' : (slotOf j.tree a).Contains (c (slotOf j.tree a).tree) i := by
      rw [slotOf_tree]
      exact inside
    have full : (slotOf j.tree a).Contains (2*(slotOf j.tree a).cap) i := by
      change lo ≤ i ∧ i < lo+2*j.n
      have bound := inside.2
      change i < lo+c a.t at bound
      exact ⟨hl,by omega⟩
    exact ⟨⟨_,here,inside'⟩,root_owner here full⟩
  · rw [List.length_map,feeAt,len]
    exact tables.seen.duplicates_for_ranges (by omega)

theorem Active.prime_budget {s e : MachineState} {p : Word} {a : Init.Args} {j : Join} {z : Bool × Half}
    {c : ℕ → ℕ} {xs : List Leaf} {remaining d pending : ℕ}
    (A : Active xs e p a j.b j.n j.tl j.tr j.es c z.1 z.2 s remaining)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (branch : 1 < a.t)
    (room : j.es.length < j.n) (live : z.1 = true)
    (credit : comparisonReserve j.tl.cap j.tr.cap z.2.xs.length z.2.ys.length pending + (remaining-32) ≤ d) :
    ∃ L R, Loaded s c j.tl (Init.left a j.b) z.2.l L ∧
      Loaded s c j.tr (Init.right a j.b j.tl) z.2.r R ∧
      feeAt j.tree a c + 332 ≤ d ∧ reserve (bump c a.t) +
        node j.n (j.es.length+1) j.tl.cap j.tr.cap z.2.xs.length z.2.ys.length pending L R ≤
          d-(feeAt j.tree a c+332) := by
  obtain ⟨L,R,left,right,paid⟩ := A.children
  have len : c a.t = j.es.length := by simpa [Join.tree,stateOf,Replay.seen] using A.parent.length
  have room' : c a.t < j.tree.cap := by rw [len];exact room
  have fee := A.global.fee site branch room'
  rw [LoopPaid,live,if_pos rfl,held,if_neg branch.ne'] at paid
  obtain ⟨funds,after⟩ := finish_join room paid credit fee
  exact ⟨L,R,left,right,funds,after⟩

theorem Active.prime {s e : MachineState} {p : Word} {a : Init.Args} {j : Join} {z : Bool × Half}
    {c : ℕ → ℕ} {xs : List Leaf} {remaining d pending : ℕ}
    (A : Active xs e p a j.b j.n j.tl j.tr j.es c z.1 z.2 s remaining)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a)
    (branch : 1 < a.t) (room : j.es.length < j.n)
    (status : z.1 = !z.2.q.isEmpty) (order : Replay.Cursor j.b j.tl j.tr j.es z.1 z.2)
    (credit : comparisonReserve j.tl.cap j.tr.cap z.2.xs.length z.2.ys.length pending + (remaining-32) ≤ d) :
    PrimingMemory s a j (Init.base j.tree a) (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords z d := by
  obtain ⟨left,right⟩ := (A.history site).delivered order
  refine ⟨status,?_,A.members,order.order.left,order.order.right,⟨A.tables.left.first,A.tables.left.count⟩,
    ⟨A.tables.right.first,A.tables.right.count⟩,left,right,?_⟩
  · intro he
    have stopped : z.1 = false := by rw [status,he];rfl
    obtain ⟨L,R,left,right,paid⟩ := A.children
    rw [LoopPaid,stopped,if_neg (by decide : false ≠ true)] at paid
    exact (finish_stop paid credit).1
  · intro he
    have live : z.1 = true := by cases hq : z.2.q <;> simp_all
    obtain ⟨L,R,left,right,funds,_⟩ := A.prime_budget site branch room live credit
    exact ⟨_,A.pair_memory site branch,funds⟩

end LazyRun
end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace BatchPlan
namespace LazyRun
open Init (word rowAddr row_nat)
open Budget (SlotRow topSlots)
open Queue World Search.Insert PoolBridge
open S2769 (Tr St Half VT agree)
open BatchTip (RootUsed RootOwner)
open Replay (Entry)
open Queue.Plan (Pending inChild loopGeometry LocalBuckets)

def joinWrite (a : Init.Args) (j : Join) : Region :=
  ⟨(· = a.t),fun i => Init.base j.tree a ≤ i ∧ i ≤ Init.base j.tree a+j.es.length,
    fun _ => False,fun _ => False⟩

theorem join_write_part {a : Init.Args} {j : Join} (hne : a.t ≠ 1) (room : j.es.length < j.n) :
    Part (joinWrite a j) (scope j.tree a) := by
  refine ⟨fun _ he => he ▸ Init.Below.self a.t,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  intro i hi
  have cap := cap_fit j.tree
  change 2*j.n ≤ Init.values j.tree at cap
  change Init.base j.tree a ≤ i ∧ i ≤ Init.base j.tree a+j.es.length at hi
  rw [Init.base,if_neg hne,Init.before] at hi
  change a.tid ≤ i ∧ i < a.tid+Init.values j.tree
  change a.tid+(Init.values j.tree-2*j.n) ≤ i ∧ i ≤ a.tid+(Init.values j.tree-2*j.n)+j.es.length at hi
  omega

theorem join_write_children {a : Init.Args} {j : Join} (ht : 1 < a.t) :
    Apart (joinWrite a j) (scope j.tl (Init.left a j.b)) ∧
      Apart (joinWrite a j) (scope j.tr (Init.right a j.b j.tl)) := by
  have parentBase : Init.base j.tree a = a.tid+Init.values j.tl+Init.values j.tr := by
    rw [Init.base,if_neg ht.ne',Init.before]
    simp only [Join.tree,Init.values,Tr.cap]
    omega
  have leftRow (i : ℕ) (h : Init.Below (Init.left a j.b).t i) : i ≠ a.t := by
    have lo : 2*a.t ≤ i := h.le
    omega
  have rightRow (i : ℕ) (h : Init.Below (Init.right a j.b j.tl).t i) : i ≠ a.t := by
    have lo : 2*a.t+1 ≤ i := h.le
    omega
  refine ⟨⟨leftRow,?_,fun _ _ h => h.elim,fun _ _ h => h.elim⟩,
    ⟨rightRow,?_,fun _ _ h => h.elim,fun _ _ h => h.elim⟩⟩
  · intro i h hi
    change a.tid ≤ i ∧ i < a.tid+Init.values j.tl at h
    change Init.base j.tree a ≤ i ∧ i ≤ Init.base j.tree a+j.es.length at hi
    rw [parentBase] at hi
    omega
  · intro i h hi
    change a.tid+Init.values j.tl ≤ i ∧ i < a.tid+Init.values j.tl+Init.values j.tr at h
    change Init.base j.tree a ≤ i ∧ i ≤ Init.base j.tree a+j.es.length at hi
    rw [parentBase] at hi
    omega

private theorem join_new_id {a : Init.Args} {j : Join} {c : ℕ → ℕ} {s : MachineState} {xs : List Leaf}
    (before : Global s c xs) (site : SubtreeAt (treeShape 3) Init.root j.tree a) (hne : a.t ≠ 1)
    (len : c a.t = j.es.length) (room : j.es.length < j.n) :
    Init.base j.tree a+j.es.length < 160000 ∧
      ¬ Protected topSlots (fun w => c w.tree) 2 (Init.base j.tree a+j.es.length) := by
  have here := slot_of_subtree site hne
  have low := (Budget.top_slots_range here).1
  rw [slotOf_base] at low
  change 2 ≤ Init.base j.tree a at low
  have span : (slotOf j.tree a).Contains (2*j.n) (Init.base j.tree a+j.es.length) := by
    unfold SlotRow.Contains
    rw [slotOf_base]
    omega
  have cap : (slotOf j.tree a).cap = j.n := rfl
  refine ⟨slot_id_bound here (by rw [cap]) span,?_⟩
  have enough : c a.t < 2*j.tree.cap := by
    change c a.t < 2*j.n
    omega
  have vacant := (site.next_record (count:=c) hne enough).2
  change ¬ RootUsed c (Init.base j.tree a+c a.t) at vacant
  rw [← used_eq_root c before.progress.bounds,len] at vacant
  exact fun hs => hs.elim (by intro h;omega) vacant

theorem join_write_change {v s w : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {z next : ℕ} {head : VT × VT} {x : Node} {h : Half} {c : ℕ → ℕ} {xs : List Leaf}
    (result : LazyJoin.Result v s w p a j z next head x h c xs) (before : Global v c xs)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a)
    (hne : a.t ≠ 1) (len : c a.t = j.es.length) (room : j.es.length < j.n)
    (space : 7313504 ≤ p.toNat) :
    Change (joinWrite a j) (p.toNat+160) v w c (bump c a.t) := by
  let lo := Init.base j.tree a
  let i := lo+j.es.length
  have ht : a.t < 1024 := slot_tree_bound (slot_of_subtree site hne)
  obtain ⟨hi,vacant⟩ := join_new_id before site hne len room
  let fr := result.frame
  have outside (k : ℕ) (he : ¬ (joinWrite a j).record k) : k < lo ∨ i < k := by
    change ¬ (lo ≤ k ∧ k ≤ i) at he
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fr.keeps (by omega)⟩
  · intro k
    unfold bump
    split <;> omega
  · intro k he
    exact (if_neg he).symm
  · intro k j' hk hj he
    exact fr.row ht hk hj (he.imp_right (by omega))
  · intro k hk kept
    apply fr.old_record ht hk
    rcases kept with out|safe
    · have := outside k out
      omega
    · exact fun he => vacant (he ▸ safe)
  · intro k hk away b
    apply fr.oldChild k hk _ b
    have := outside k away
    omega
  · exact fun k hk away => fr.flags k hk (outside k away)
  · intro k hk _
    have addr := alignToDword_toNat (ptr32 Fill.nextBase k)
    rw [ptr32_nat Fill.roomNext hk.le] at addr
    change (alignToDword (ptr32 Fill.nextBase k)).toNat =
      5201064+4*k-(5201064+4*k)%8 at addr
    have hrow := row_nat ht (by decide : 7 < 14)
    have mem := fr.publication.rest (alignToDword (ptr32 Fill.nextBase k))
      (by rw [addr];omega) (by rw [addr];omega)
      (by rw [ne_eq,BitVec.toNat_eq,addr];omega) (Or.inr (by rw [addr];omega))
    simp only [MachineState.getWord32,mem]
  · intro k hk _
    have keyNat : (alignToDword (ptr32 Fill.keysBase k)).toNat < 114512 := by
      rw [alignToDword_toNat,ptr32_nat (show room32 Fill.keysBase 8110 from room_keys) hk.le]
      unfold Fill.keysBase
      omega
    have hitNat : 7281064 ≤ (alignToDword (ptr32 Fill.hitsBase k)).toNat ∧
        (alignToDword (ptr32 Fill.hitsBase k)).toNat < 7313504 := by
      rw [alignToDword_toNat,ptr32_nat Fill.roomHits hk.le]
      unfold Fill.hitsBase
      omega
    have keys := fr.common (alignToDword (ptr32 Fill.keysBase k)) (Or.inl (by omega))
      (Or.inl (by omega))
    have hits := fr.common (alignToDword (ptr32 Fill.hitsBase k)) (Or.inr hitNat.1)
      (Or.inl (by omega))
    simp only [nativeHead,Fill.tailId,MachineState.getWord32,keys,hits,and_self]

theorem join_change {v s w : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {z next sp : ℕ} {head : VT × VT} {x : Node} {h : Half} {c : ℕ → ℕ} {xs : List Leaf}
    (result : LazyJoin.Result v s w p a j z next head x h c xs) (before : Global v c xs)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a)
    (hne : a.t ≠ 1) (len : c a.t = j.es.length) (room : j.es.length < j.n)
    (space : 7313504 ≤ p.toNat) (stack : p.toNat+160 ≤ sp) :
    Change (scope j.tree a) sp v w c (bump c a.t) :=
  (join_write_change result before site hne len room space).expand (join_write_part hne room) stack

theorem child_prior {a : Init.Args} {j : Join} (ht : 1 < a.t) {h : Half}
    (left : h.xs.length ≤ j.tl.cap) (right : h.ys.length ≤ j.tr.cap)
    {i : ℕ} (mem : inChild (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords h i) :
    i < Init.base j.tree a := by
  have zone := (child_geometry (by omega : 1 ≤ a.t) j.b j.n j.tl j.tr left right mem).2
  change a.tid ≤ i ∧ i < Init.before j.tree a at zone
  rw [Init.base,if_neg ht.ne']
  exact zone.2

theorem join_buckets {v w : MachineState} {a : Init.Args} {j : Join} {c : ℕ → ℕ} {sp : ℕ}
    {h : Half} (ht : 1 < a.t) (small : a.t < 512)
    (left : h.xs.length ≤ j.tl.cap) (right : h.ys.length ≤ j.tr.cap)
    (fr : Change (joinWrite a j) sp v w c (bump c a.t))
    (old : LocalBuckets v a.t (loopGeometry a j.b j.tl j.tr) h) :
    LocalBuckets w a.t (loopGeometry a j.b j.tl j.tr) h := by
  have keep (i : ℕ) (hi : inChild (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords h i) : ¬ (joinWrite a j).record i := by
    intro he
    exact (Nat.not_lt_of_ge he.1) (child_prior ht left right hi)
  exact ⟨fr.table (by omega) old.left (fun _ _ _ h => h.elim)
      (fun i hl hr => .inl (keep i (.inl ⟨hl,hr⟩))) (fun _ _ _ h => h.elim),
    fr.table (by omega) old.right (fun _ _ _ h => h.elim)
      (fun i hl hr => .inl (keep i (.inr ⟨hl,hr⟩))) (fun _ _ _ h => h.elim)⟩

theorem join_cursor {v s w : MachineState} {a : Init.Args} {j : Join} {p : Word}
    {z next off : ℕ} {ids : List ℕ} {head : VT × VT} {x : Node} {c : ℕ → ℕ} {xs : List Leaf}
    {h : Half} {fn : Queue.Pick}
    (res : LazyJoin.Result v s w p a j z next head x h c xs)
    (before : Global v c xs) (site : SubtreeAt (treeShape 3) Init.root j.tree a)
    (ht : 1 < a.t) (len : c a.t = j.es.length) (room : j.es.length < j.n)
    (left : h.xs.length ≤ j.tl.cap) (right : h.ys.length ≤ j.tr.cap)
    (old : CursorMemory v a.t off ids h fn)
    (pending : Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords h off ids) :
    CursorMemory w a.t off ids h fn := by
  have tree : a.t < 1024 := slot_tree_bound (slot_of_subtree site ht.ne')
  have ix := (join_new_id before site ht.ne' len room).1
  cases ids with
  | nil =>
    exact ⟨(res.frame.row tree tree (by decide) (.inr (by decide))).trans old.offWord,
      (res.frame.row tree tree (by decide) (.inr (by decide))).trans old.cursor,
      (res.frame.row tree tree (by decide) (.inr (by decide))).trans old.count,
      old.bound,old.active,trivial,old.queue⟩
  | cons i ids =>
    obtain ⟨ho,his⟩ := pending (by simp)
    have hoff := child_prior ht left right ho
    refine res.frame.cursor tree tree ix old (by omega) ?_
    intro he
    have prior := child_prior ht left right (his _ he)
    omega

theorem join_children {v w : MachineState} {a : Init.Args} {j : Join} {c : ℕ → ℕ} {sp : ℕ}
    {xs : List Leaf} {h : Half} {L R : ℕ}
    (before : Global v c xs) (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ht : 1 < a.t)
    (frame : Change (joinWrite a j) sp v w c (bump c a.t))
    (left : Loaded v c j.tl (Init.left a j.b) h.l L) (right : Loaded v c j.tr (Init.right a j.b j.tl) h.r R) :
    Loaded w (bump c a.t) j.tl (Init.left a j.b) h.l L ∧
      Loaded w (bump c a.t) j.tr (Init.right a j.b j.tl) h.r R := by
  obtain ⟨aL,aR⟩ := join_write_children (j:=j) ht
  exact ⟨left.move frame before (nested site (.left (.here _ _))) (by change 1 < 2*a.t;omega) aL,
    right.move frame before (nested site (.right (.here _ _))) (by change 1 < 2*a.t+1;omega) aR⟩

theorem join_pending {a : Init.Args} {j : Join} {h : Half} {q : List (VT × VT)}
    {ids : List ℕ} {off : ℕ}
    (old : Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords h off ids) :
    Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords {h with q := q} off ids := old

/-- Publication records the emitted pair in the parent while keeping the
saved cursor at the native FIFO suffix already selected by fill. -/
theorem join_loaded {v s w : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {z next off L R : ℕ} {head : VT × VT} {tail : List (VT × VT)} {x : Node}
    {h : Half} {ids : List ℕ} {c : ℕ → ℕ} {xs : List Leaf}
    (res : LazyJoin.Result v s w p a j z next head x {h with q := tail} c xs)
    (before : Global v c xs) (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ht : 1 < a.t)
    (len : c a.t = j.es.length) (room : j.es.length < j.n) (space : 7313504 ≤ p.toNat)
    (mom : LocalBuckets v a.t (loopGeometry a j.b j.tl j.tr) h)
    (saved : CursorMemory v a.t off ids {h with q := tail} (pick a j.b j.tl j.tr))
    (pending : Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords h off ids)
    (leftLength : h.xs.length ≤ j.tl.cap) (rightLength : h.ys.length ≤ j.tr.cap)
    (members : QueueMembers h) (hq : h.q = head::tail)
    (left : Loaded v c j.tl (Init.left a j.b) h.l L)
    (right : Loaded v c j.tr (Init.right a j.b j.tl) h.r R) :
    Loaded w (bump c a.t) j.tree a (joined (j.es++[(nodes head,x)]) {h with q := tail})
      (LazyCharge.node j.n (j.es.length+1) j.tl.cap j.tr.cap h.xs.length h.ys.length ids.length L R) := by
  have frame := join_write_change res before site ht.ne' len room space
  obtain ⟨l,r⟩ := join_children (h:=h) before site ht frame left right
  have small : a.t < 512 := small_join (a:=a) (b:=j.b) (n:=j.n) (l:=j.tl) (r:=j.tr) site
  have saved' := join_cursor res before site ht len room leftLength rightLength saved (join_pending pending)
  have tables' := join_buckets ht small leftLength rightLength frame mom
  refine ⟨res.waiting,off,ids,L,R,saved',join_pending pending,leftLength,rightLength,
    members.pop hq,⟨tables'.left,tables'.right⟩,l,r,?_⟩
  simp

theorem join_global {v s w : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {z next : ℕ} {head : VT × VT} {x : Node} {h : Half} {c : ℕ → ℕ} {xs : List Leaf}
    (res : LazyJoin.Result v s w p a j z next head x h c xs)
    (before : Global v c xs) (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ht : 1 < a.t)
    (len : c a.t = j.es.length) (room : j.es.length < j.n) :
    Global w (bump c a.t) xs := by
  have here := slot_of_subtree site ht.ne'
  have hcap : c (slotOf j.tree a).tree < (slotOf j.tree a).cap := by simpa only [slotOf_tree,slotOf_cap,Join.tree,Tr.cap,len] using room
  have advanced := before.cap.bump here hcap
  rw [slotOf_tree] at advanced
  exact ⟨res.progress,advanced⟩

theorem join_cursor_words {v s w : MachineState} {p : Word} {a : Init.Args} {j : Join}
    {z next : ℕ} {head : VT × VT} {x : Node} {h : Half} {c : ℕ → ℕ} {xs : List Leaf}
    (res : LazyJoin.Result v s w p a j z next head x h c xs) (tree : a.t < 1024) :
    (w.getMem (rowAddr a.t 6) = v.getMem (rowAddr a.t 6)) ∧
    (w.getMem (rowAddr a.t 8) = v.getMem (rowAddr a.t 8)) ∧
    (w.getMem (rowAddr a.t 9) = v.getMem (rowAddr a.t 9)) :=
  ⟨res.frame.row tree tree (by decide) (.inr (by decide)),
    res.frame.row tree tree (by decide) (.inr (by decide)),
    res.frame.row tree tree (by decide) (.inr (by decide))⟩

end LazyRun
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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

def outer (p : Word) := cell (insertStack p) 20
def inner (p : Word) := fillStack (outer p)

structure Depth (p : Word) (a : Init.Args) : Prop where
  child : ChildStack (inner p)
  lower : 7313504+288*(a.k-1) ≤ (inner p).toNat
  height : (inner p).toNat+96 = (outer p).toNat
  bridge : (insertStack p).toNat+160 = (outer p).toNat
  above : (outer p).toNat+32 = p.toNat
  high : p.toNat ≤ 16776888

theorem Start.depth (start : Start xs j.tree a c (joined j.es j.h) s d)
    (sp : s.getReg .x2 = p) (hp : ChildStack p) : Depth p a := by
  have low := start.space
  rw [sp] at low
  have kpos := (Init.ok_iff.mp (Init.layout_join.mp
    (BatchTip.layout_of_subtree start.site Init.top_layout)).1).2.2.1
  have bridge : (insertStack p).toNat+160 = (outer p).toNat :=
    (cell_nat hp.insert le_rfl).symm
  have above : (outer p).toNat+32 = p.toNat := by
    exact (cell_nat hp.more le_rfl).symm.trans (congrArg BitVec.toNat hp.outside)
  have fill := Queue.fill_stack_room hp.more (by change 1361160 ≤ (outer p).toNat;omega)
  have height : (inner p).toNat+96 = (outer p).toNat :=
    (cell_nat fill.1 le_rfl).symm.trans (congrArg BitVec.toNat fill.2.1)
  have high := hp.high
  exact ⟨Queue.World.child_stack fill.1 (by omega)
    (by omega),by omega,height,bridge,above,by omega⟩

theorem Start.join_cursor (start : Start xs j.tree a c (joined j.es j.h) s d) :
    j.es.length ≤ j.n ∧ Replay.Cursor j.b j.tl j.tr j.es true j.h := by
  have ⟨bound,log,hx,hy,left,right⟩ := start.well
  exact ⟨bound,log,hx,hy,left,right⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

/-- The recursive fill's storage and residual comparison allowance,
with the entire path from the outer call recorded. -/
structure Filled (xs : List Leaf) (a : Init.Args) (j : Join) (c : ℕ → ℕ) (s : MachineState)
    (v : MachineState) (z : Bool × Half) (d : ℕ) : Prop where
  status : z.1 = !z.2.q.isEmpty
  order : Replay.Cursor j.b j.tl j.tr j.es z.1 z.2
  result : ∃ entry p remaining f off ids,
    Active xs entry p a j.b j.n j.tl j.tr j.es f z.1 z.2 v remaining ∧
    Change (scope j.tree a) (s.getReg .x2).toNat s v c f ∧
    CursorMemory v a.t off ids (afterReturn z) (pick a j.b j.tl j.tr) ∧
    comparisonReserve j.tl.cap j.tr.cap z.2.xs.length z.2.ys.length ids.length + (remaining-32) ≤ d ∧
    Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords z.2 off ids

end
end LazyRun

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
namespace BatchPlan
namespace LazyRun
open Init (word)
open Queue World Search.Insert
open S2769 (Tr St Half)
open Queue.Plan (Pending loopGeometry LocalBuckets afterReturn bucket_table_mem)
open LazyCharge

private theorem apart_empty (x : Region) : Apart empty x :=
  ⟨fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id⟩

theorem Start.exhausted {s u : MachineState} {a : Init.Args} {j : Join}
    {c : ℕ → ℕ} {xs : List Leaf} {d r : ℕ}
    (st : Start xs j.tree a c (joined j.es j.h) s d)
    (back : reserve c ≤ r) (mem : u.mem = s.mem) (reg : u.getReg .x10 = 0) :
    End xs j.tree a c c (joined j.es j.h) s (none,joined j.es j.h) u r := by
  have stable (top : ℕ) : Stable s u 7313504 top := fun q _ => congrFun mem q
  have frame := Change.stack_only empty c (stable (s.getReg .x2).toNat) le_rfl
  have unchanged := Change.stack_only (scope j.tree a) c (stable (s.getReg .x2).toNat) le_rfl
  have global' := st.global.stack (stable 7313504) le_rfl (by decide)
  obtain ⟨cost,loaded,_⟩ := st.loaded
  refine ⟨global',unchanged,⟨cost,loaded.move frame st.global st.site st.branch (apart_empty _),
    back,?_⟩,reg⟩
  intro h
  cases h

theorem Filled.stopped {s v u : MachineState} {a : Init.Args} {j : Join} {z : Bool × Half}
    {c : ℕ → ℕ} {xs : List Leaf} {r : ℕ}
    (fill : Filled xs a j c s v z (8+r))
    (nil : z.2.q = []) (mem : u.mem = v.mem) (reg : u.getReg .x10 = 0)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ne : 1 < a.t) :
    ∃ f, End xs j.tree a c f (joined j.es j.h) s (none,joined j.es z.2) u r := by
  obtain ⟨entry,p,remaining,f,off,ids,act,changed,cursor,credit,pending⟩ := fill.result
  have stop : z.1 = false := by rw [fill.status,nil];rfl
  have raw : CursorMemory v a.t off ids z.2 (pick a j.b j.tl j.tr) := by
    simpa only [afterReturn,stop,if_neg (by decide : false ≠ true)] using cursor
  obtain ⟨L,R,left,right,paid⟩ := act.children
  rw [LoopPaid,stop,if_neg (by decide : false ≠ true)] at paid
  have back := (finish_stop paid credit).2
  have budget : reserve f ≤ r := by omega
  have stable (top : ℕ) : Stable v u 7313504 top := fun q _ => congrFun mem q
  have frame := Change.stack_only empty f (stable (s.getReg .x2).toNat) le_rfl
  have unchanged := Change.stack_only (scope j.tree a) f (stable (s.getReg .x2).toNat) le_rfl
  have global' := act.global.stack (stable 7313504) le_rfl (by decide)
  have previous := act.parent
  have wait' := frame.own_wait act.global site ne (apart_empty _) previous
  have lsite := nested site (.left (.here _ _))
  have rsite := nested site (.right (.here _ _))
  have lloaded := left.move frame act.global lsite (by change 1 < 2*a.t;omega) (apart_empty _)
  have rloaded := right.move frame act.global rsite (by change 1 < 2*a.t+1;omega) (apart_empty _)
  have loaded : Loaded u f j.tree a (joined j.es z.2)
      (node j.n j.es.length j.tl.cap j.tr.cap z.2.xs.length z.2.ys.length ids.length L R) :=
    ⟨wait',off,ids,L,R,raw.memEq mem,pending,act.leftBound,act.rightBound,act.members,
      ⟨bucket_table_mem act.tables.left mem,bucket_table_mem act.tables.right mem⟩,lloaded,rloaded,rfl⟩
  refine ⟨f,global',changed.trans unchanged,⟨_,loaded,budget,?_⟩,reg⟩
  intro h
  cases h

theorem Filled.empty_of_zero {s v : MachineState} {a : Init.Args} {j : Join} {z : Bool × Half}
    {c : ℕ → ℕ} {xs : List Leaf} {d : ℕ} {fn : Insert.Pick}
    (fill : Filled xs a j c s v z d) (zero : firstId (Insert.packFill fn z) = 0) :
    z.2.q = [] := by
  rcases z with ⟨live,h⟩
  cases hq : h.q with
  | nil => rfl
  | cons head tail =>
    have yes : live = true := by simpa [hq] using fill.status
    subst live
    rw [Insert.packFill,hq] at zero
    exact False.elim (Insert.nonzero_head fn h head zero)

end LazyRun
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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

structure Prepared (s : MachineState) (a : Init.Args) (j : Join) (w : LoopData (ℕ → ℕ)) : Prop where
  parent : Waiting s w.world (slotOf j.tree a) (joined j.es j.h)
  memory : CursorMemory s a.t w.off w.ids j.h (pick a j.b j.tl j.tr)
  pending : Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords j.h w.off w.ids
  left : j.h.xs.length ≤ j.tl.cap
  right : j.h.ys.length ≤ j.tr.cap
  members : QueueMembers j.h
  tables : LocalBuckets s a.t (loopGeometry a j.b j.tl j.tr) j.h
  children : Supplied s a j.b j.n j.tl j.tr j.es w.world true j.h w.remaining
  overhead : 32 ≤ w.remaining

theorem Start.prepare (st : Start xs j.tree a c (joined j.es j.h) s d) :
    19 ≤ d ∧ reserve c ≤ d-11 ∧ ∃ w : LoopData (ℕ → ℕ), w.world = c ∧
      Prepared s a j w ∧ 33+w.budget j.tl.cap j.tr.cap j.h ≤ d-19 := by
  obtain ⟨cost,data,funds⟩ := st.loaded
  rw [Join.tree,joined,Loaded] at data
  obtain ⟨P,off,ids,L,R,M,pend,hl,hr,mem,tabs,left,right,eq⟩ := data
  subst cost
  obtain ⟨sd,back,budget⟩ := start_join st.join_cursor.1 funds
  let rem := loopCost c (holding j.n j.es.length) j.tl.cap j.tr.cap j.h.xs.length j.h.ys.length L R
  have ge : 100 ≤ calls j.tl.cap j.tr.cap j.h.xs.length j.h.ys.length := by unfold calls;omega
  refine ⟨sd,back,⟨c,off,ids,rem⟩,rfl,⟨P,M,pend,hl,hr,mem,tabs,⟨L,R,left,right,?_⟩,?_⟩,budget⟩
  · simp only [LoopPaid,if_true,held,if_neg st.branch.ne']
    exact le_rfl
  · change 32 ≤ rem
    unfold rem loopCost
    omega

theorem outside (x : Region) : Apart empty x :=
  ⟨fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim⟩

theorem Prepared.move (D : Prepared s a j w)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ne : 1 < a.t)
    (g : Global s w.world xs) (frame : Change empty sp s u w.world w.world) : Prepared u a j w := by
  obtain ⟨L,R,left,right,paid⟩ := D.children
  have hi : a.t < 512 := small_join (b:=j.b) (n:=j.n) (l:=j.tl) (r:=j.tr) site
  refine ⟨frame.own_wait g site ne (outside _) D.parent,
    frame.cursor (by omega) (fun h => h.elim) D.memory D.pending
      (fun _ _ => ⟨fun h => h.elim,fun h => h.elim⟩),D.pending,D.left,D.right,D.members,
    frame.tables (n:=j.n) (by omega) hi D.left D.right (outside _) D.tables,⟨L,R,?_,?_,paid⟩,D.overhead⟩
  · exact left.move frame g (nested site (.left (.here _ _))) (by change 1 < 2*a.t;omega) (outside _)
  exact right.move frame g (nested site (.right (.here _ _))) (by change 1 < 2*a.t+1;omega) (outside _)

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

theorem Prepared.enter (D : Prepared e a j w) (dep : Depth p a)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ne : 1 < a.t)
    (g : Global e w.world xs) (hc : Replay.Cursor j.b j.tl j.tr j.es true j.h)
    (he : Entered e u (inner p) a.t (headId w.ids)) :
    Running xs e (inner p) a j.b j.n j.tl j.tr j.es w.world w.world true j.h u w.remaining ∧
    PhysicalLoop e u (inner p) a.t j.tl.cap j.tr.cap j.h (pick a j.b j.tl j.tr) w := by
  have low := dep.lower
  have limit := dep.high
  have height := dep.height
  have above := dep.above
  have bound : 7313504 ≤ (inner p).toNat+8 := by omega
  have glob := g.stack he.stable bound (by omega)
  have after := D.move site ne g (Change.stack_only empty w.world he.stable bound)
  have change := Change.stack_only (scope j.tree a) w.world he.stable bound
  have lc := D.tables.left.count
  have rc := D.tables.right.count
  refine ⟨⟨⟨glob,change.stack,after.parent,after.tables,after.memory.count,after.members,
    after.left,after.right,after.children⟩,change⟩,
    he.frame,?_,he.head,after.memory,hc.order.balance,by omega,D.left,D.right,D.overhead⟩
  have pc := he.pc
  cases ids : w.ids with
  | nil =>
    right
    rw [ids] at pc
    exact ⟨rfl,pc⟩
  | cons i is =>
    left
    have links := D.memory.links
    rw [ids] at links pc
    have hn : headId (i::is) ≠ 0 := Nat.ne_of_gt links.1
    simpa only [Queue.entryPC,Fill.loopPC,if_neg hn] using pc

theorem Prepared.call (D : Prepared s a j w) (dep : Depth p a)
    (site : SubtreeAt (treeShape 3) Init.root j.tree a) (ne : 1 < a.t)
    (g : Global s w.world xs) (entry : More.FillEntry s e (outer p) a.t) :
    Prepared e a j w ∧ Global e w.world xs ∧ Change (scope j.tree a) p.toNat s e w.world w.world := by
  have height := dep.height
  have above := dep.above
  have lower := dep.lower
  have limit := dep.high
  have bound : 7313504 ≤ (outer p).toNat+8 := by omega
  refine ⟨D.move site ne g (Change.stack_only empty w.world entry.mem bound),
    g.stack entry.mem bound (by omega),?_⟩
  rw [← above]
  exact Change.stack_only _ _ entry.mem bound

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

open Queue.Plan (measured_join_fill_of_recursive_loop measured_fill_spec)
theorem Start.fill_spec (st : Start xs j.tree a c (joined j.es j.h) s d)
    (sp : s.getReg .x2 = p) (hp : ChildStack p)
    (hl : LocalNext (model xs) xs j.tl (Init.left a j.b))
    (hr : LocalNext (model xs) xs j.tr (Init.right a j.b j.tl)) :
    FillSpec s (insertStack p) a j (Init.base j.tree a) d xs (pick a j.b j.tl j.tr)
      (Filled xs a j c s) := by
  have dep := st.depth sp hp
  obtain ⟨_,_,w,eq,D,budget⟩ := st.prepare
  subst c
  apply measured_fill_spec hp
  intro lt e entry
  obtain ⟨E,g,frame⟩ := D.call dep st.site st.branch st.global entry
  have root : a.t = 1 → j.es = [] := fun he => False.elim (st.branch.ne' he)
  let prog := program (b:=j.b) (n:=j.n) (l:=j.tl) (r:=j.tr)
    xs e (inner p) j.es w.world st.site root dep.child dep.lower
  refine ⟨measured_join_fill_of_recursive_loop prog hl hr w E.memory.cursor
    (head_bounded E.memory.links) st.join_cursor.2 E.pending ?_ ?_ budget⟩
  · intro u he
    exact E.enter dep st.site st.branch g st.join_cursor.2 he
  intro u z w' r fin
  have A : Running xs e (inner p) a j.b j.n j.tl j.tr j.es w.world w'.world z.1 z.2 u w'.remaining :=
    fin.storage
  obtain ⟨off,ids,saved,credit,pend⟩ := fin.cursor
  have height := dep.height
  have above := dep.above
  refine ⟨A.active.saved.raise (by change (inner p).toNat+96 ≤ (outer p).toNat+8;omega),
    ⟨fin.status,fin.order,e,inner p,w'.remaining,w'.world,off,ids,A.active,?_,saved,credit,pend⟩,
    Active.prime (j:=j) (z:=z) A.active st.site st.branch lt fin.status fin.order credit⟩
  rw [sp]
  exact frame.trans (A.changed.expand ⟨fun _ a => a,fun _ a => a,fun _ a => a,fun _ a => a⟩
    (by omega))

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

def Witness (xs : List Leaf) (a : Init.Args) (j : Join) (c : ℕ → ℕ) (s : MachineState)
    (v : MachineState) (h : Half) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ entry p remaining off ids,
    Active xs entry p a j.b j.n j.tl j.tr j.es f true h v remaining ∧
    Change (scope j.tree a) (s.getReg .x2).toNat s v c f ∧
    CursorMemory v a.t off ids {h with q := h.q.tail} (pick a j.b j.tl j.tr) ∧
    comparisonReserve j.tl.cap j.tr.cap h.xs.length h.ys.length ids.length + (remaining-32) ≤ d ∧
    Pending (loopGeometry a j.b j.tl j.tr).leftRecords
      (loopGeometry a j.b j.tl j.tr).rightRecords h off ids

theorem Filled.selected (fill : Filled xs a j c s v (true,h) d) :
    ∃ f, LazyJoin.Selected v a j h f xs ∧ Witness xs a j c s v h d f := by
  obtain ⟨e,p,rem,f,off,ids,A,fr,cursor,credit,pend⟩ := fill.result
  refine ⟨f,⟨A.global.progress,A.parent,fill.order.order,A.members,?_,?_⟩,
    e,p,rem,off,ids,A,fr,cursor,credit,pend⟩
  · obtain ⟨_,_,left,_,_⟩ := A.children
    have he := left.wait.length
    rw [slotOf_tree] at he
    have hx := fill.order.x.incl.length_le
    simp only [Replay.values,List.length_map] at hx
    exact hx.trans he.symm.le
  obtain ⟨_,_,_,right,_⟩ := A.children
  have he := right.wait.length
  rw [slotOf_tree] at he
  have hy := fill.order.y.incl.length_le
  simp only [Replay.values,List.length_map] at hy
  exact hy.trans he.symm.le

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

theorem Witness.finish {hash next fee : ℕ} {head : VT × VT} {tail : List (VT × VT)} {y : Node}
    (W : Witness xs a j c s v h d f) (st : Start xs j.tree a c (joined j.es j.h) s k)
    (sp : s.getReg .x2 = p) (dep : Depth p a) (lt : j.es.length < j.n)
    (hq : h.q = head::tail)
    (cheapest : ∀ m, Buckets v a.t (Init.base j.tree a) (Init.base j.tree a+j.es.length) m → fee ≤ m)
    (result : LazyJoin.Result v e u (insertStack p) a j hash next head y {h with q := tail} f xs)
    (reg : u.getReg .x10 = word (returnedId (joinOut j (.inserted (some (true,h)) y))
      (Init.base j.tree a+j.es.length))) :
    End xs j.tree a c (bump f a.t) (joined j.es j.h) s (joinOut j (.inserted (some (true,h)) y))
      u (d-(fee+332)) := by
  obtain ⟨entry,sp',rem,off,ids,A,changed,cursor,credit,pend⟩ := W
  have len : f a.t = j.es.length := by simpa [stateOf,Replay.seen] using A.parent.length
  have le := cheapest _ (Active.pair_memory (j:=j) A st.site st.branch).duplicates
  obtain ⟨L,R,left,right,_,price⟩ := Active.prime_budget (j:=j) (z:=(true,h)) A st.site st.branch lt rfl credit
  dsimp only at price
  have low := st.space
  rw [sp] at low
  have kpos := (Init.ok_iff.mp st.join_memory.ok).2.2.1
  have height := dep.height
  have bridge := dep.bridge
  have above := dep.above
  have space : 7313504 ≤ (insertStack p).toNat := by omega
  have g := join_global result A.global st.site st.branch len lt
  have fr := join_change result A.global st.site st.branch.ne' len lt space
    (show (insertStack p).toNat+160 ≤ (s.getReg .x2).toNat by rw [sp];omega)
  rw [hq,List.tail_cons] at cursor
  have data := join_loaded (h:=h) result A.global st.site st.branch len lt space A.tables cursor pend
    A.leftBound A.rightBound A.members hq left right
  refine ⟨g,changed.trans fr,?_,?_⟩
  · rw [joinOut,hq]
    exact ⟨_,data,by omega,fun _ => by omega⟩
  simpa only [joined,Replay.seen,List.length_map] using reg

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

/-- The caller needs the chronological state for every exit of more(). -/
def JoinReturns : Prop :=
  ∀ {xs : List Leaf} {a : Init.Args} {j : Join} {c : ℕ → ℕ} {s u : MachineState}
    {p : Word} {d k : ℕ} {z : Option VT × St}, Start xs j.tree a c (joined j.es j.h) s d →
    s.getReg .x2 = p → ChildStack p →
    JoinEffect s (insertStack p) a j (Init.base j.tree a) d (pick a j.b j.tl j.tr)
      (Filled xs a j c s) u z k → ∃ f, End xs j.tree a c f (joined j.es j.h) s z u k

theorem join_next (returns : JoinReturns) (xs : List Leaf) (a : Init.Args)
    (b n : ℕ) (l r : Tr)
    (hl : LocalNext (model xs) xs l (Init.left a b))
    (hr : LocalNext (model xs) xs r (Init.right a b l)) :
    LocalNext (model xs) xs (.join b n l r) a := by
  intro e s p t d h arg c start call sel hp small
  change ℕ → ℕ at c
  change Start xs (.join b n l r) a c arg s d at start
  cases arg with
  | tip => have := start.well;simp [Replay.Well] at this
  | join es u v X Y q =>
    let J : Join := ⟨b,n,l,r,es,⟨u,v,X,Y,q⟩⟩
    change Start xs J.tree a c (joined J.es J.h) s d at start
    have mem := start.join_memory
    have limit := mem.limit
    have pos := (Budget.top_slots_range (slot_of_subtree start.site start.branch.ne')).1
    rw [slotOf_base] at pos
    change 2 ≤ Init.base J.tree a at pos
    have ready := start.prepare.1
    have sp := call.frame.control.sp
    refine (next_join (mem.call call sel hp) (by omega) (fun _ => ready)
      (start.fill_spec sp hp hl hr)).spend le_rfl ?_
    intro v z k eff
    obtain ⟨f,finish⟩ := returns (j:=J) start sp hp eff
    have above := finish.changed.stack
    rw [sp] at above
    have send := Queue.World.delivery_of_next (id:=Init.base J.tree a+J.es.length)
      small call eff.1 above ⟨by omega,limit⟩ (fun _ => start.access t h sel finish.changed _)
    exact ⟨k,⟨f,finish,_,send⟩,le_rfl⟩

theorem descend (returns : JoinReturns) (xs : List Leaf) (tr : Tr) (a : Init.Args)
    (site : SubtreeAt (treeShape 3) Init.root tr a) : LocalNext (model xs) xs tr a := by
  induction tr generalizing a with
  | tip n =>
    obtain ⟨_,_,rfl,_⟩ := Init.layout_tip.mp (BatchTip.layout_of_subtree site Init.top_layout)
    exact tip_next xs a
  | join b n l r il ir =>
    exact join_next returns xs a b n l r (il _ (nested site (.left (.here _ _))))
      (ir _ (nested site (.right (.here _ _))))

theorem keygen_of_returns (returns : JoinReturns) (sk : SecretKey) : Body .keygen sk := by
  apply Queue.Plan.keygen_from_post _ sk
  intro s xs _ hi
  exact ⟨at_root hi (descend returns xs _ _ (nested root_site (.left (.here _ _))))
    (descend returns xs _ _ (nested root_site (.right (.here _ _))))⟩

end
end LazyRun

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

open Queue.Plan (localSeenFee rootSeenAllowances countSum comparisonReserve)
open RootCredit (rootBatchReserve)

namespace LazyRun
open Queue.Plan (loopGeometry LocalBuckets)
open Queue.World (CursorMemory QueueMembers)
open S2769 (Half)
open LazyCharge

open Queue (BucketAccess selected opposite BucketTable)
open Queue (accept reject Called Delivery)
open Queue.Plan (ChildPost AppendInputs)
open Queue.World (returnedId)
open Queue.Plan.Storage (nextRecord delivered_history)
open Queue (Entered fillStack KeepsAbove)
open Queue.Plan (LocalNext LoopData PhysicalLoop Pending afterReturn)
open Queue.World (ChildStack insertStack)
section
variable {b n d : ℕ} {a : Init.Args} {l r : Tr} {xs : List Leaf}
  {s u e : MachineState} {p : Word} {c f : ℕ → ℕ}
  {es : List Entry} {h : Half} {live : Bool} {x : Region} {sp : ℕ}
variable {child rest price : ℕ} {v : MachineState} {z : Option VT × St} {initial : ℕ → ℕ}
variable {j : Join} {w : LoopData (ℕ → ℕ)} {out : Bool × Half} {k : ℕ}

open LazyJoin
theorem returns : JoinReturns := by
  intro xs a j c s u p d k z st sp hp eff
  have reg := eff.1.val
  have dep := st.depth sp hp
  have high := hp.high
  by_cases lt : j.es.length < j.n
  · rcases if_pos lt ▸ eff.2 with ⟨v,b,fill,zero,mem,rfl⟩|⟨w,b,y,trace,mem,rfl⟩
    · exact fill.stopped (fill.empty_of_zero zero) mem reg st.site st.branch
    obtain ⟨v,t,h,r,head,tail,fee,q,is,f,hb,hq,_,saved,eq,least,result,_⟩ :=
      LazyJoin.of_continuation (Witness xs a j c s) st.site st.branch lt hp.low (by omega)
        trace mem (fun _ _ _ F => F.selected)
    have beq := Option.some.inj hb
    subst b
    subst k
    exact ⟨_,saved.finish st sp dep lt hq least result reg⟩
  obtain ⟨mem,rfl,rfl⟩ := if_neg lt ▸ eff.2
  exact ⟨c,st.exhausted st.prepare.2.1 mem reg⟩

end

/-- Complete lazy and fallback execution of the 2,748-byte key generator. -/
theorem keygen_body (sk : SecretKey) : Body .keygen sk :=
  keygen_of_returns returns sk

theorem keygen_refines (sk : SecretKey) (h : Hash) : Refines .keygen sk h :=
  refinement .keygen sk (keygen_body sk) h

theorem keygen_cycles (sk : SecretKey) (h : Hash) :
    (evalWithAnswerFn h (candidate.run .keygen sk)).cycles < 68719476736 :=
  (keygen_refines sk h).2.2.2.1

end LazyRun

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
