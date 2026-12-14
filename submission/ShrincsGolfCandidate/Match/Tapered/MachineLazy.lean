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
