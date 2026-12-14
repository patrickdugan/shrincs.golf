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
