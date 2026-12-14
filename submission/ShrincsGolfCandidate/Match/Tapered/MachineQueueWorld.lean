import ShrincsGolfCandidate.Match.Tapered.MachineQueue
import ShrincsGolfCandidate.Match.Tapered.MachineInsert

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 240000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
namespace Search
open Init (word rowAddr row_valid row_nat)
namespace Queue
namespace World
open S2769 (VT Half St Tr nextM fillM)

def insertStack (p : Word) := word (p.toNat-192)

structure ChildStack (p : Word) : Prop where
  insert : room (insertStack p) 20
  more : room (cell (insertStack p) 20) 4
  outside : cell (cell (insertStack p) 20) 4 = p
  low : 7281064 ≤ (insertStack p).toNat
  high : (insertStack p).toNat+192 ≤ 16776888

theorem child_stack {p : Word} (h : room p 12)
    (hlo : 7281256 ≤ p.toNat) (hhi : p.toNat ≤ 16776888) : ChildStack p := by
  have hp : (insertStack p).toNat = p.toNat-192 := by
    unfold insertStack word
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := p.isLt;omega)]
  have hr : room (insertStack p) 20 := by
    unfold room
    rw [hp]
    obtain ⟨hb,hm⟩ := h
    exact ⟨by omega,by omega⟩
  have hc : room (cell (insertStack p) 20) 4 := by
    unfold room
    rw [cell_nat hr le_rfl,hp]
    obtain ⟨hb,hm⟩ := h
    exact ⟨by omega,by omega⟩
  refine ⟨hr,hc,?_,by omega,by omega⟩
  rw [BitVec.toNat_eq,cell_nat hc le_rfl,cell_nat hr le_rfl,hp]
  omega

/-- The memory and history conditions of a tip, independent of the machine's
current entry PC and stack pointer. -/
structure TipMemory (s : MachineState) (a : Init.Args) (xs : List Leaf)
    (vs : List Node) (lo fee : ℕ) : Prop where
  ok : a.ok = true
  pos : Insert.Horizontal a
  tip : Init.tip a = true
  cap : s.getMem (rowAddr a.t 0) = word 12
  height : s.getMem (rowAddr a.t 2) = word a.k
  index : s.getMem (rowAddr a.t 3) = word a.i
  kind : s.getMem (rowAddr a.t 4) = 1
  base : s.getMem (rowAddr a.t 5) = word lo
  size : s.getMem (rowAddr a.t 7) = word vs.length
  level : s.getByte 82048 = 1
  leaves : LeavesAt s xs
  deep : s.getMem 16776888 = 312
  limit : lo+vs.length < 160000
  hist : Insert.History s a.t lo (lo+vs.length) vs
  buckets : Insert.Buckets s a.t lo (lo+vs.length) fee

theorem TipMemory.call {entry s : MachineState} {p : Word} {t lo fee : ℕ}
    {h : Half} {a : Init.Args} {xs : List Leaf} {vs : List Node}
    (hm : TipMemory s a xs vs lo fee) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) :
    Insert.TipCall s (insertStack p) a xs vs lo fee :=
  ⟨hc.pc,hc.child.trans (congrArg word ht.symm),hc.link,
    hc.frame.control.sp.trans hp.outside.symm,hp.insert,hp.more,hp.low,hp.high,
    hm.ok,hm.pos,hm.tip,hm.cap,hm.height,hm.index,hm.kind,hm.base,hm.size,
    hm.level,hm.leaves,hm.deep,hm.limit,hm.hist,hm.buckets⟩

theorem TipMemory.run {entry s : MachineState} {p : Word} {t lo fee d : ℕ}
    {h : Half} {a : Init.Args} {xs : List Leaf} {vs : List Node}
    (hm : TipMemory s a xs vs lo fee) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p)
    (hd : 11 ≤ d) (he : vs.length < 12 → fee+323 ≤ d) :
    Reserves keygenImage s (nextM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (Insert.TipEffect s (insertStack p) a vs lo fee d) :=
  Insert.next_tip (hm.call hc ht hp) hd he

structure JoinMemory (s : MachineState) (a : Init.Args) (j : Insert.Join)
    (lo : ℕ) : Prop where
  ok : a.ok = true
  cap : s.getMem (rowAddr a.t 0) = word j.n
  size : s.getMem (rowAddr a.t 7) = word j.es.length
  kind : s.getMem (rowAddr a.t 4) = 0
  bound : j.n < 160000
  limit : lo+j.es.length < 160000

theorem JoinMemory.call {entry s : MachineState} {p : Word} {t lo : ℕ}
    {h : Half} {a : Init.Args} {j : Insert.Join}
    (hm : JoinMemory s a j lo) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) :
    Insert.JoinCall s (insertStack p) a j lo :=
  ⟨hc.pc,hc.child.trans (congrArg word ht.symm),hc.link,
    hc.frame.control.sp.trans hp.outside.symm,hp.insert,hp.more,hp.low,hp.high,
    hm.ok,hm.cap,hm.size,hm.kind,hm.bound,hm.limit⟩

/-- The wrapper's reserve on a successful fill already includes the
insertion reserve, and the failed branch only takes the epilogue. -/
theorem primed_fee {a : Init.Args} {j : Insert.Join} {lo d : ℕ} {pick : Pick}
    {F : Insert.FillEffect} {s : MachineState} {z : Bool × Half}
    (h : Insert.Primed a j lo pick F s z d) :
    (if firstId (Queue.packFill pick z) = 0 then 8 else 24) ≤ d := by
  have hr := h.2
  change (if firstId (Queue.packFill pick z) = 0 then 8 ≤ d else _) at hr
  split at hr
  · rw [if_pos (by assumption)]
    exact hr
  · rw [if_neg (by assumption)]
    obtain ⟨_,_,fee,_,_,_,_,_,he⟩ := hr
    omega

/-- A native fill plan for an available join. It shares the budget with the
result-dependent pair insertion that follows. -/
structure JoinFillPlan (entry : MachineState) (p : Word) (a : Init.Args) (j : Insert.Join)
    (lo d : ℕ) (xs : List Leaf) (pick : Pick) (F : Insert.FillEffect) where
  W : Type
  w : W
  cur : ℕ
  driver : NativeRelative W entry (fillStack p) a.t j.b pick
    (nextM (ctx xs) j.tl (a.k-1) (2*a.i)) (nextM (ctx xs) j.tr (a.k-1) (2*a.i+1))
  cursor : entry.getMem (rowAddr a.t 8) = word cur
  bound : cur < 160000
  boot : ∀ u, Entered entry u (fillStack p) a.t cur →
    driver.state w (j.tl.cap+j.tr.cap) j.h u
  tail : ∀ u z w' r, driver.final w' z u r →
    KeepsAbove (p.toNat+8) entry u ∧ Insert.Primed a j lo pick F u z r
  fits : 33+driver.bound w (j.tl.cap+j.tr.cap) j.h ≤ d

theorem fill_spec {s : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo d : ℕ} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    (hp : ChildStack p)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (JoinFillPlan u (cell (insertStack p) 20) a j lo (d-19) xs pick F)) :
    Insert.FillSpec s (insertStack p) a j lo d xs pick F := by
  intro he u hu
  obtain ⟨P⟩ := plan he u hu
  have hlo : 1361160 ≤ (cell (insertStack p) 20).toNat := by
    rw [cell_nat hp.insert le_rfl]
    have := hp.low
    omega
  have hres := fill_relative_for_more P.driver hu hp.more hlo P.cursor P.bound P.boot
    (F:=Insert.Primed a j lo pick F) (fun v z w' r h => by
      obtain ⟨hm,hp⟩ := P.tail v z w' r h
      exact ⟨hm,hp,primed_fee hp⟩) P.fits
  refine hres.spend le_rfl ?_
  rintro u z r ⟨hret,hp,_⟩
  exact ⟨r,⟨hret,hp⟩,le_rfl⟩

theorem JoinMemory.run {entry s : MachineState} {p : Word} {t lo d : ℕ}
    {h : Half} {a : Init.Args} {j : Insert.Join} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    (hm : JoinMemory s a j lo) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) (hd : 11 ≤ d)
    (he : j.es.length < j.n → 19 ≤ d)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (JoinFillPlan u (cell (insertStack p) 20) a j lo (d-19) xs pick F)) :
    Reserves keygenImage s (nextM (ctx xs) j.tree a.k a.i (Insert.joined j.es j.h)) d
      (Insert.JoinEffect s (insertStack p) a j lo d pick F) :=
  Insert.next_join (hm.call hc ht hp) hd he (fill_spec hp plan)

/-- Tip insertion and return preserve the outer fill frame, including
when the oracle produces a duplicate. -/
theorem tip_keeps {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {lo fee d r : ℕ} {z : Option VT × St} (hp : ChildStack p)
    (he : Insert.TipEffect s (insertStack p) a vs lo fee d u z r) :
    KeepsAbove p.toNat s u := by
  have hsp := congrArg BitVec.toNat hp.outside
  rw [cell_nat hp.more le_rfl,cell_nat hp.insert le_rfl] at hsp
  have hlo := hp.low
  intro q hq
  by_cases ht : vs.length < 12
  · obtain ⟨w,x,⟨v,hsv,hpost,_⟩,huw,_⟩ := if_pos ht ▸ he.2
    obtain ⟨v',hvv',_,_,hw⟩ := hpost
    exact (congrFun huw q).trans ((hw.rest hlo q (Or.inr (by omega))).trans
      ((hvv' q (Or.inr (by omega))).trans (hsv q (Or.inr (by omega)))))
  · have hm : u.mem = s.mem := (if_neg ht ▸ he.2).1
    exact congrFun hm q

/-- A join preserves the caller's fill frame if its own recursive fill does.
This applies to all three outcomes of more. -/
theorem join_keeps {s u : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo d r : ℕ} {pick : Pick} {F : Insert.FillEffect} {z : Option VT × St}
    (hp : ChildStack p) (hi : lo+j.es.length < 160000)
    (he : Insert.JoinEffect s (insertStack p) a j lo d pick F u z r)
    (hf : ∀ v b r, F v b r → KeepsAbove p.toNat s v) :
    KeepsAbove p.toNat s u := by
  have hsp := congrArg BitVec.toNat hp.outside
  rw [cell_nat hp.more le_rfl,cell_nat hp.insert le_rfl] at hsp
  have hlo := hp.low
  intro q hq
  by_cases ht : j.es.length < j.n
  · rcases if_pos ht ▸ he.2 with ⟨v,b,hF,_,hmem,_⟩ | ⟨w,b,x,hc,huw,_⟩
    · exact (congrFun hmem q).trans (hf v b (8+r) hF q hq)
    · obtain ⟨v,v',h,d,head,tail,fee,params,is,_,_,hF,ready,_,hvv',hw,_,_⟩ := hc
      obtain ⟨m,n,hpre,hbind,_,_,hcompleted⟩ := hw
      have hparams : params.hi < 160000 := by
        rw [ready.upper]
        exact hi
      have hstable : Insert.tableWrite m n := fun q hq =>
        (congrFun hbind q).trans
          (Insert.bindings hparams (Pairs.hash_lt params a.t) (headId is) q hq)
      exact (congrFun huw q).trans ((hcompleted.rest hlo q (Or.inr (by omega))).trans
        ((hstable q (Or.inr (by omega))).trans ((hpre q (Or.inr (by omega))).trans
          ((congrFun hvv' q).trans (hf v (true,h) d hF q hq)))))
  · have hm : u.mem = s.mem := (if_neg ht ▸ he.2).1
    exact congrFun hm q

/-- A recursive next call returns the next contiguous ID or the zero
sentinel, with delivery ready to consume at the exact remaining reserve. -/
def returnedId (z : Option VT × St) (id : ℕ) :=
  if z.1.isSome then id else 0

theorem delivery_of_next {entry s u : MachineState} {p : Word} {t id : ℕ} {h : Half}
    {z : Option VT × St} (ht : t < 512) (hc : Queue.Called entry s p t h)
    (hr : More.Returned s u (word (returnedId z id)))
    (hm : KeepsAbove p.toNat s u) (hi : 0 < id ∧ id < 160000)
    (ha : z.1.isSome → BucketAccess u t id h) :
    Delivery entry u p t (returnedId z id) h z := by
  refine delivery_of_more ht hc hr (hm.raise (by omega)) ?_ ?_ ?_
  · unfold returnedId
    split
    · exact hi.2
    · decide
  · rcases z with ⟨_ | v,a⟩
    · simp [returnedId]
    · simp [returnedId,hi.1.ne']
  · intro hn
    by_cases hs : z.1.isSome = true
    · simpa [returnedId,hs] using ha hs
    · exact False.elim (hn (by simp [returnedId,hs]))


theorem tip_child {entry s : MachineState} {p : Word} {t lo fee d : ℕ}
    {h : Half} {a : Init.Args} {xs : List Leaf} {vs : List Node}
    {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : TipMemory s a xs vs lo fee) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : vs.length < 12 → fee+323 ≤ d)
    (hout : ∀ u z r, Insert.TipEffect s (insertStack p) a vs lo fee d u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+vs.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (fun u z r => P u z r ∧ ∃ id, Delivery entry u p t id h z) := by
  refine (hm.run hc ht hp hd he).spend le_rfl ?_
  intro u z r hret
  obtain ⟨hP,hb⟩ := hout u z r hret
  have hl := hm.limit
  exact ⟨r,⟨hP,_,delivery_of_next htree hc hret.1 (tip_keeps hp hret)
    ⟨by omega,hl⟩ hb⟩,le_rfl⟩

theorem join_child {entry s : MachineState} {p : Word} {t lo d : ℕ}
    {h : Half} {a : Init.Args} {j : Insert.Join} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : JoinMemory s a j lo) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : j.es.length < j.n → 19 ≤ d)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (JoinFillPlan u (cell (insertStack p) 20) a j lo (d-19) xs pick F))
    (hf : ∀ v b r, F v b r → KeepsAbove p.toNat s v)
    (hout : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+j.es.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) j.tree a.k a.i (Insert.joined j.es j.h)) d
      (fun u z r => P u z r ∧ ∃ id, Delivery entry u p t id h z) := by
  refine (hm.run hc ht hp hd he plan).spend le_rfl ?_
  intro u z r hret
  obtain ⟨hP,hb⟩ := hout u z r hret
  have hl := hm.limit
  exact ⟨r,⟨hP,_,delivery_of_next htree hc hret.1 (join_keeps hp hl hret hf)
    ⟨by omega,hl⟩ hb⟩,le_rfl⟩


/-- Memory at a join before inserting a discovered pair. The local history
and bucket chains are independent of the chosen pair. -/
structure PairMemory (s : MachineState) (a : Init.Args) (lo n fee : ℕ) (vs : List Node) : Prop where
  kind : s.getMem (rowAddr a.t 4) = 0
  base : s.getMem (rowAddr a.t 5) = word lo
  size : s.getMem (rowAddr a.t 7) = word n
  height : s.getMem (rowAddr a.t 2) = word a.k
  index : s.getMem (rowAddr a.t 3) = word a.i
  level : s.getByte 82048 = 1
  hist : Insert.History s a.t lo (lo+n) vs
  duplicates : Insert.Buckets s a.t lo (lo+n) fee
  pairs : ∀ z < 65536, ∃ ids,
    s.getWord32 (ptr32 722072 z) = BitVec.ofNat 32 (headId ids) ∧ Links s 6001064 ids ∧
    ∀ i ∈ ids, lo ≤ i → i < lo+n → Pairs.valid s i

theorem PairMemory.ready {s : MachineState} {a : Init.Args} {lo n fee : ℕ} {vs : List Node}
    {w : Word} {p : VT × VT}
    (h : PairMemory s a lo n fee vs) (hb : PairBound w) (hv : PairValues s w p) :
    ∃ q is, Insert.PairReady s a lo n fee vs w (nodes p) q is := by
  let q : Pairs.Params := ⟨lo,lo+n,
    s.getMem (valPtr (firstId w)),s.getMem (valPtr (firstId w)+8#64),
    s.getMem (valPtr (secondId w)),s.getMem (valPtr (secondId w)+8#64)⟩
  obtain ⟨ids,hhead,hlinks,hids⟩ := h.pairs _ (Pairs.hash_lt q a.t)
  refine ⟨q,ids,h.kind,h.base,h.size,h.height,h.index,h.level,h.hist,h.duplicates,
    rfl,rfl,?_,hb.1,hb.2,rfl,rfl,rfl,rfl,hhead,hlinks,?_⟩
  · exact Prod.ext hv.1.1 hv.2.1
  · intro i hi he
    unfold Pairs.localId at he
    exact hids i hi (of_decide_eq_true he).1 (of_decide_eq_true he).2

theorem primed_empty {s : MachineState} {a : Init.Args} {j : Insert.Join}
    {F : Insert.FillEffect} {lo d : ℕ} {pick : Pick} {z : Bool × Half}
    (hF : F s z d) (he : z.2.q = []) (hd : 8 ≤ d) :
    Insert.Primed a j lo pick F s z d := by
  rcases z with ⟨_ | _,h⟩
  · exact ⟨hF,hd⟩
  · change h.q = [] at he
    refine ⟨hF,?_⟩
    rw [Insert.packFill,he]
    exact hd

theorem primed_pair {s : MachineState} {a : Init.Args} {j : Insert.Join}
    {F : Insert.FillEffect} {lo d fee : ℕ} {pick : Pick} {h : Half} {p : VT × VT} {ps : List (VT × VT)}
    (hF : F s (true,h) d) (he : h.q = p :: ps)
    (hm : PairMemory s a lo j.es.length fee (j.es.map Prod.snd))
    (hb : PairBound (packFill pick (true,h))) (hv : PairValues s (packFill pick (true,h)) p)
    (hd : fee+332 ≤ d) : Insert.Primed a j lo pick F s (true,h) d := by
  have hn : firstId (packFill pick (true,h)) ≠ 0 := by
    rw [packFill,he]
    exact packed_head_nonzero pick h p
  obtain ⟨q,is,hq⟩ := hm.ready hb hv
  exact ⟨hF,if_neg hn ▸ ⟨p,ps,fee,q,is,rfl,he,hq,hd⟩⟩


/-- The post-hash publication updates only the count in the row-and-record
region. The duplicate flags and bucket links have disjoint addresses. -/
private theorem post_row_value {s : MachineState} {a : Seen.Params} {t : ℕ} {is : List ℕ}
    {q : Word} (hi : a.hi < 160000)
    (hlo : 1246360 ≤ q.toNat) (hhi : q.toNat < 5841064) :
    (Seen.post s a t is).getMem q =
      if q = rowAddr t 7 then s.getMem q+1#64 else s.getMem q := by
  let u := Seen.clear s a.hi
  let v := Seen.marked u a.hi (is.find? (Seen.twin u a))
  have hc : u.getMem q = s.getMem q :=
    Seen.clear_stable (s:=s) (u:=u) hi rfl q (Or.inl hhi)
  have hm (q : Word) (hq : q.toNat < 5841064) : v.getMem q = u.getMem q := by
    unfold v Seen.marked
    split
    · rfl
    · rename_i j hj
      have hl := List.find?_some hj
      simp only [Seen.twin,Seen.localId,Bool.and_eq_true,decide_eq_true_eq] at hl
      exact Seen.mark_stable u hi (hl.1.2.trans hi) q (Or.inl hq)
  have hn : q ≠ alignToDword (ptr32 6641064 a.hi) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Seen.roomNext hi.le]
    omega
  have hhead : q ≠ alignToDword (ptr32 984216 (Seen.hash a.x t)) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Seen.roomHead (Seen.hash_lt _ _).le]
    have := Seen.hash_lt a.x t
    omega
  change (Seen.publish v t a.hi (Seen.hash a.x t) (headId is)).getMem q = _
  unfold Seen.publish
  by_cases he : q = rowAddr t 7
  · rw [← he,MachineState.getMem_setMem_eq,hm q hhi,hc,if_pos rfl]
  · rw [MachineState.getMem_setMem_ne he,prepend,MachineState.setWord32,
      MachineState.getMem_setMem_ne hhead,MachineState.setWord32,MachineState.getMem_setMem_ne hn,
      hm q hhi,hc,if_neg he]

structure Publication (v u : MachineState) (t idx : ℕ) (x : Node) : Prop where
  node : (KeyRoot.stored u idx).Holds x
  count : u.getMem (rowAddr t 7) = v.getMem (rowAddr t 7)+1#64
  rest : ∀ q : Word, 1246360 ≤ q.toNat → q.toNat < 5841064 →
    q ≠ rowAddr t 7 → (q.toNat < 1361064+24*idx ∨ 1361064+24*(idx+1) ≤ q.toNat) →
      u.getMem q = v.getMem q

theorem created_publication {s v u : MachineState} {p : Word} {t lo idx : ℕ} {x : Node}
    (h : Insert.Created s v u p t lo idx x) (ht : t < 1024) (hi : idx < 160000) :
    Publication v u t idx x := by
  obtain ⟨a,is,_,hidx,hx,_,_,hm⟩ := h.effect
  have hia : a.hi < 160000 := hidx ▸ hi
  let w := Seen.save v a (v.getReg .x15) (v.getReg .x14)
  have hs : Stable v w (1361064+24*a.hi) (1361064+24*(a.hi+1)) :=
    Seen.save_stable (s:=v) hia rfl
  have hp : ∀ q : Word, 1246360 ≤ q.toNat → q.toNat < 5841064 →
      u.getMem q = if q = rowAddr t 7 then w.getMem q+1#64 else w.getMem q := by
    intro q hlo hhi
    exact (congrFun hm q).trans (post_row_value hia hlo hhi)
  have hrow : (rowAddr t 7).toNat < 1361064 := by
    rw [row_nat ht (by decide)]
    omega
  have hv0 : (valPtr idx).toNat = 1361064+24*idx := value_nat hi
  have hv1 : (valPtr idx+8#64).toNat = 1361064+24*idx+8 := second_nat hi
  have hne (q : Word) (hq : 1361064 ≤ q.toNat) : q ≠ rowAddr t 7 := by
    rw [ne_eq,BitVec.toNat_eq]
    omega
  have hw := Seen.save_value hia v (v.getReg .x15) (v.getReg .x14)
  have hval : w.getMem (valPtr idx) = a.x ∧ w.getMem (valPtr idx+8#64) = a.y := by
    have hw' := of_decide_eq_true hw
    rw [hidx] at hw'
    exact hw'
  refine ⟨?_,?_,?_⟩
  · unfold KeyRoot.stored Triple.Holds
    change registers (u.getMem (valPtr idx)) (u.getMem (valPtr idx+8#64)) 0 = x ∧ (0:Word).toNat < 2
    rw [hp _ (by omega) (by omega),hp _ (by omega) (by omega),
      if_neg (hne _ (by omega)),if_neg (hne _ (by omega)),hval.1,hval.2]
    exact ⟨hx,by decide⟩
  · rw [hp _ (by rw [row_nat ht (by decide)];omega) (by omega),if_pos rfl,hs _ (Or.inl (by omega))]
  · intro q hlo hhi hne hs'
    rw [hp _ hlo hhi,if_neg hne,hs _ (by simpa only [hidx] using hs')]

theorem completed_publication {s v u : MachineState} {p : Word} {t lo idx : ℕ} {x : Node}
    (h : Insert.Completed s v p t lo idx u x) (ht : t < 1024) (hi : idx < 160000)
    (hp : 7281064 ≤ p.toNat) : Publication v u t idx x := by
  obtain ⟨w,hhash,hcreated⟩ := h
  have hc := created_publication hcreated ht hi
  refine ⟨hc.node,?_,?_⟩
  · rw [hc.count,hhash.mem _ (Or.inl (by rw [row_nat ht (by decide)];omega))]
  · intro q hlo hhi hne hs
    exact (hc.rest q hlo hhi hne hs).trans (hhash.mem _ (Or.inl (by omega)))


private theorem Publication.before {s v u : MachineState} {t idx : ℕ} {x : Node}
    (h : Publication v u t idx x) (ht : t < 1024)
    (hm : ∀ q : Word, 1246360 ≤ q.toNat → q.toNat < 5841064 → v.getMem q = s.getMem q) :
    Publication s u t idx x := by
  refine ⟨h.node,?_,?_⟩
  · rw [h.count,hm _ (by rw [row_nat ht (by decide)];omega) (by rw [row_nat ht (by decide)];omega)]
  · intro q ha hb hne hidx
    exact (h.rest q ha hb hne hidx).trans (hm q ha hb)

private theorem Publication.after {s v u : MachineState} {t idx : ℕ} {x : Node}
    (h : Publication s v t idx x) (hm : u.mem = v.mem) :
    Publication s u t idx x := by
  refine ⟨?_,(congrFun hm _).trans h.count,?_⟩
  · simpa only [KeyRoot.stored,MachineState.getMem,hm] using h.node
  · intro q hlo hhi hne hs
    exact (congrFun hm q).trans (h.rest q hlo hhi hne hs)

theorem tip_publication {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {lo d fee r : ℕ} {z : Option VT × St}
    (hp : ChildStack p) (ht : a.t < 1024) (hi : lo+vs.length < 160000)
    (he : Insert.TipEffect s (insertStack p) a vs lo fee d u z r)
    (hv : vs.length < 12) :
    ∃ x, Publication s u a.t (lo+vs.length) x ∧
      z = Insert.tipOut vs (.inserted none x) ∧ r = d-(fee+323) := by
  obtain ⟨w,x,⟨v,hsv,hpost,hr⟩,huw,hz⟩ := if_pos hv ▸ he.2
  obtain ⟨m,hvm,_,_,hcomplete⟩ := hpost
  have hlo := hp.low
  have hc := completed_publication hcomplete ht hi hlo
  exact ⟨x,(hc.after huw).before ht (fun q _ hq =>
    (hvm q (Or.inl (by omega))).trans (hsv q (Or.inl (by omega)))),hz,hr⟩

private theorem bind_region {s u : MachineState} {i z j : ℕ}
    (hi : i < 160000) (hz : z < 65536)
    (h : u.mem = (prepend s 6001064 722072 i z j).mem)
    (q : Word) (hlo : 1246360 ≤ q.toNat) (hhi : q.toNat < 5841064) :
    u.getMem q = s.getMem q := by
  have hn : q ≠ alignToDword (ptr32 6001064 i) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomNext hi.le]
    omega
  have hh : q ≠ alignToDword (ptr32 722072 z) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomHead hz.le]
    omega
  rw [show u.getMem q = (prepend s 6001064 722072 i z j).getMem q from congrFun h q,
    prepend,MachineState.setWord32,MachineState.getMem_setMem_ne hh,
    MachineState.setWord32,MachineState.getMem_setMem_ne hn]

theorem join_publication {w : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo r : ℕ} {pick : Pick} {F : Insert.FillEffect} {b : Bool × Half} {x : Node}
    (hp : ChildStack p) (ht : a.t < 1024) (hi : lo+j.es.length < 160000)
    (hc : Insert.JoinContinuation (insertStack p) a j lo pick F (some b) w x r) :
    ∃ s h d head tail fee q is, b = (true,h) ∧ h.q = head :: tail ∧ F s (true,h) d ∧
      Insert.PairReady s a lo j.es.length fee (j.es.map Prod.snd) (packFill pick b) (nodes head) q is ∧
      Publication s w a.t (lo+j.es.length) x ∧ r = d-(fee+332) := by
  obtain ⟨s,_u,h,d,head,tail,fee,q,is,hb,hq,hF,ready,_,hu,hm,_,hr⟩ := hc
  have hb' := Option.some.inj hb
  subst b
  obtain ⟨_v,n,hv,hn,_,_,hc⟩ := hm
  have hi' : q.hi < 160000 := by rw [ready.upper]; exact hi
  have hc' := completed_publication hc ht hi' hp.low
  rw [ready.upper] at hc'
  exact ⟨s,h,d,head,tail,fee,q,is,rfl,hq,hF,ready,hc'.before ht (fun z hlo hhi =>
    (bind_region hi' (Pairs.hash_lt q a.t) hn z hlo hhi).trans
      ((hv z (Or.inl (by have := hp.low;omega))).trans (congrFun hu z))),hr⟩

/-- An indexed prefix retains its existing records through publication. -/
def RecordPrefix (s : MachineState) (lo : ℕ) (vs : List Node) :=
  ∀ i (hi : i < vs.length), (KeyRoot.stored s (lo+i)).Holds vs[i]

theorem RecordPrefix.publish {s u : MachineState} {lo t : ℕ} {x : Node} {vs : List Node}
    (h : RecordPrefix s lo vs) (hi : lo+vs.length < 160000) (ht : t < 1024)
    (hp : Publication s u t (lo+vs.length) x) : RecordPrefix u lo (vs ++ [x]) := by
  intro i hidx
  by_cases he : i < vs.length
  · have hb : lo+i < 160000 := by omega
    have hv0 := value_nat hb
    have hv1 := second_nat hb
    have hr := row_nat ht (by decide : 7 < 14)
    have hm (q : Word) (hq : 1361064+24*(lo+i) ≤ q.toNat)
        (hq' : q.toNat ≤ 1361064+24*(lo+i)+8) : u.getMem q = s.getMem q := by
      apply hp.rest q (by omega) (by omega) _ (Or.inl (by omega))
      rw [ne_eq,BitVec.toNat_eq,hr]
      omega
    have hs : KeyRoot.stored u (lo+i) = KeyRoot.stored s (lo+i) := by
      unfold KeyRoot.stored
      rw [hm _ (by omega) (by omega),hm _ (by omega) (by omega)]
    rw [hs,List.getElem_append_left he]
    exact h i he
  · have he' : i = vs.length := by simp at hidx;omega
    subst i
    simp only [List.getElem_append_right (by omega : vs.length ≤ vs.length),Nat.sub_self,List.getElem_cons_zero]
    exact hp.node


theorem initial_history {s : MachineState} {t lo : ℕ} (he : EmptyTables s) :
    Insert.History s t lo lo [] := by
  constructor
  · intro x
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨i,hlo,hhi,_⟩
    omega
  · intro z hz
    exact ⟨[],he.map z hz,trivial,fun i hlo hhi _ => absurd hhi (Nat.not_lt.mpr hlo)⟩

theorem initial_duplicates {s : MachineState} {t lo : ℕ} (he : EmptyTables s) :
    Insert.Buckets s t lo lo 0 :=
  fun x _ => ⟨[],he.map _ (Seen.hash_lt x t),trivial,by exact Nat.le_refl 0⟩

theorem TipMemory.initial {s : MachineState} {a : Init.Args} {xs : List Leaf}
    (h : Init.Ready s xs) (hr : Init.Row s (.tip 12) a) (ha : Init.layout (.tip 12) a = true)
    (hh : Insert.Horizontal a) :
    TipMemory s a xs [] (Init.base (.tip 12) a) 0 := by
  obtain ⟨hok,ht,_,hne⟩ := Init.layout_tip.mp ha
  have hids := Init.ok_iff.mp hok
  have hlo : Init.base (.tip 12) a = a.tid := by
    rw [Init.base,if_neg hne,Init.before]
    rfl
  refine ⟨hok,hh,ht,hr 0 (by decide),hr 2 (by decide),hr 3 (by decide),?_,
    hr 5 (by decide),hr 7 (by decide),h.level,h.leaves,Init.key_deep h.tables,?_,?_,?_⟩
  · simpa [Init.header,ht,word] using hr 4 (by decide)
  · rw [hlo]
    have := hids.2.2.2.2.2.2.1
    simp
    omega
  · exact initial_history h.empty
  · exact initial_duplicates h.empty

theorem PairMemory.initial {s : MachineState} {a : Init.Args} {b n : ℕ} {l r : Tr}
    {xs : List Leaf} (h : Init.Ready s xs) (hr : Init.Row s (.join b n l r) a)
    (ht : Init.tip a = false) :
    PairMemory s a (Init.base (.join b n l r) a) 0 0 [] := by
  refine ⟨?_,hr 5 (by decide),hr 7 (by decide),hr 2 (by decide),hr 3 (by decide),
    h.level,initial_history h.empty,initial_duplicates h.empty,?_⟩
  · simpa [Init.header,ht,word] using hr 4 (by decide)
  · intro z hz
    exact ⟨[],h.empty.seen z hz,trivial,fun i hi => nomatch hi⟩


def JoinFillPlan.keep_outer {s entry : MachineState} {p : Word}
    {a : Init.Args} {j : Insert.Join} {lo d : ℕ} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    (hp : ChildStack p) (he : More.FillEntry s entry (cell (insertStack p) 20) a.t)
    (P : JoinFillPlan entry (cell (insertStack p) 20) a j lo d xs pick F) :
    JoinFillPlan entry (cell (insertStack p) 20) a j lo d xs pick
      (fun u z r => F u z r ∧ KeepsAbove p.toNat s u) := by
  refine ⟨P.W,P.w,P.cur,P.driver,P.cursor,P.bound,P.boot,?_,P.fits⟩
  intro u z w' r hw
  obtain ⟨hu,hprimed⟩ := P.tail u z w' r hw
  have hs := congrArg BitVec.toNat hp.outside
  rw [cell_nat hp.more le_rfl] at hs
  have hsave : KeepsAbove p.toNat s entry := fun q hq => he.mem q (Or.inr (by omega))
  exact ⟨hu,⟨hprimed.1,hsave.trans (hu.raise (by omega))⟩,hprimed.2⟩

theorem join_effect_weaken {s u : MachineState} {p : Word} {a : Init.Args}
    {j : Insert.Join} {lo d r : ℕ} {pick : Pick} {z : Option VT × St}
    {F G : Insert.FillEffect} (h : Insert.JoinEffect s p a j lo d pick F u z r)
    (hf : ∀ s b d, F s b d → G s b d) :
    Insert.JoinEffect s p a j lo d pick G u z r := by
  refine ⟨h.1,?_⟩
  by_cases he : j.es.length < j.n
  · rw [if_pos he]
    rcases if_pos he ▸ h.2 with ⟨v,b,hF,hz,hm,hr⟩ | ⟨w,b,x,hc,hw,hr⟩
    · exact Or.inl ⟨v,b,hf v b _ hF,hz,hm,hr⟩
    · obtain ⟨v,u',h,d,head,tail,fee,q,is,hb,hq,hF,hp,ha,hm,hw',hd,hr'⟩ := hc
      exact Or.inr ⟨w,b,x,⟨v,u',h,d,head,tail,fee,q,is,hb,hq,hf v (true,h) d hF,hp,
        ha,hm,hw',hd,hr'⟩,hw,hr⟩
  · rw [if_neg he]
    simpa only [if_neg he] using h.2

/-- The recursive queue supplies the child reserve and the insertion
postcondition. Preservation of the outer frame follows from its ABI. -/
theorem join_child_from_plan {entry s : MachineState} {p : Word} {t lo d : ℕ}
    {h : Half} {a : Init.Args} {j : Insert.Join} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : JoinMemory s a j lo) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : j.es.length < j.n → 19 ≤ d)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (JoinFillPlan u (cell (insertStack p) 20) a j lo (d-19) xs pick F))
    (hout : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+j.es.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) j.tree a.k a.i (Insert.joined j.es j.h)) d
      (fun u z r => P u z r ∧ ∃ id, Delivery entry u p t id h z) := by
  refine join_child (pick:=pick) hm hc ht hp htree hlo hd he
    (F:=fun u z r => F u z r ∧ KeepsAbove p.toNat s u) ?_ (fun _ _ _ h => h.2) ?_
  · intro ht u hu
    obtain ⟨J⟩ := plan ht u hu
    exact ⟨J.keep_outer hp hu⟩
  · intro u z r h
    exact hout u z r (join_effect_weaken h (fun _ _ _ h => h.1))


end World
end Queue
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
