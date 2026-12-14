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


/-- The shared seen table owns a partition of the allocated records. The
record owner fixes the hash salt even when calls enter a sibling subtree. -/
structure SeenPartition (s : MachineState) (owner : ℕ → ℕ) (used : ℕ → Prop) : Prop where
  bounded : ∀ i, used i → 0 < i ∧ i < 160000
  lists : ∀ z, z < 65536 → ∃ ids : List ℕ,
    s.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId ids) ∧ Links s 6641064 ids ∧
    ids.Nodup ∧ ∀ i, i ∈ ids ↔ used i ∧ Seen.hash (s.getMem (valPtr i)) (owner i) = z

theorem SeenPartition.initial {s : MachineState} (h : EmptyTables s) (owner : ℕ → ℕ) :
    SeenPartition s owner (fun _ => False) :=
  ⟨fun _ h => h.elim,fun z hz => ⟨[],h.map z hz,trivial,List.nodup_nil,by simp⟩⟩

private def prePublish (s : MachineState) (a : Seen.Params) (is : List ℕ) :=
  let saved := Seen.save s a (s.getReg .x15) (s.getReg .x14)
  let cleared := Seen.clear saved a.hi
  Seen.marked cleared a.hi (is.find? (Seen.twin cleared a))

private theorem prePublish_stable {s : MachineState} {a : Seen.Params} {is : List ℕ}
    (hi : a.hi < 160000) : Stable s (prePublish s a is) 1246360 6001064 := by
  let saved := Seen.save s a (s.getReg .x15) (s.getReg .x14)
  let cleared := Seen.clear saved a.hi
  have hs : Stable s saved (1361064+24*a.hi) (1361064+24*(a.hi+1)) :=
    Seen.save_stable (s:=s) hi rfl
  have hc : Stable saved cleared 5841064 6001064 :=
    Seen.clear_stable hi rfl
  have hm : Stable cleared (prePublish s a is) 5841064 6001064 := by
    change Stable cleared (Seen.marked cleared a.hi (is.find? (Seen.twin cleared a))) _ _
    unfold Seen.marked
    split
    · exact fun _ _ => rfl
    · rename_i j hj
      have hl := List.find?_some hj
      simp only [Seen.twin,Seen.localId,Bool.and_eq_true,decide_eq_true_eq] at hl
      exact Seen.mark_stable cleared hi (hl.1.2.trans hi)
  intro q hq
  exact (hm q (by omega)).trans ((hc q (by omega)).trans (hs q (by omega)))

private theorem seen_ptr_align {base n i : ℕ} (hr : room32 base n) (hi : i ≤ n) :
    (ptr32 base i).toNat % 4 = 0 := by
  rw [ptr32_nat hr hi]
  have := hr.1
  omega

private theorem seen_reads_row {s : MachineState} {t base n i : ℕ} {x : Word}
    (ht : t < 1024) (h : room32 base n) (hi : i ≤ n)
    (hh : base+4*n ≤ 1246360 ∨ 1361064 ≤ base) :
    (s.setMem (rowAddr t 7) x).getWord32 (ptr32 base i) = s.getWord32 (ptr32 base i) := by
  have hn : alignToDword (ptr32 base i) ≠ rowAddr t 7 := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat h hi,row_nat ht (by decide)]
    have := h.1
    omega
  rw [MachineState.getWord32,MachineState.getMem_setMem_ne hn]
  rfl

private theorem seen_head_read {s : MachineState} {t i z j k : ℕ}
    (ht : t < 1024) (hi : i < 160000) (hz : z < 65536) (hk : k < 65536) :
    (Seen.publish s t i z j).getWord32 (ptr32 984216 k) =
      if k = z then BitVec.ofNat 32 i else s.getWord32 (ptr32 984216 k) := by
  unfold Seen.publish prepend
  rw [seen_reads_row ht Seen.roomHead hk.le (by decide)]
  by_cases he : k = z
  · subst k
    rw [if_pos rfl,store32_same]
  · have hhead : ptr32 984216 k ≠ ptr32 984216 z := by
      rw [ne_eq,BitVec.toNat_eq,ptr32_nat Seen.roomHead hk.le,ptr32_nat Seen.roomHead hz.le]
      omega
    have hnext : ptr32 984216 k ≠ ptr32 6641064 i := by
      rw [ne_eq,BitVec.toNat_eq,ptr32_nat Seen.roomHead hk.le,ptr32_nat Seen.roomNext hi.le]
      omega
    rw [if_neg he,store32_other _ _ _ _ (seen_ptr_align Seen.roomHead hz.le)
      (seen_ptr_align Seen.roomHead hk.le) hhead,store32_other _ _ _ _
      (seen_ptr_align Seen.roomNext hi.le) (seen_ptr_align Seen.roomHead hk.le) hnext]

private theorem seen_next_read {s : MachineState} {t i z j k : ℕ}
    (ht : t < 1024) (hi : i < 160000) (hz : z < 65536) (hk : k < 160000) :
    (Seen.publish s t i z j).getWord32 (ptr32 6641064 k) =
      if k = i then BitVec.ofNat 32 j else s.getWord32 (ptr32 6641064 k) := by
  unfold Seen.publish prepend
  have hhead : ptr32 6641064 k ≠ ptr32 984216 z := by
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat Seen.roomHead hz.le,ptr32_nat Seen.roomNext hk.le]
    omega
  rw [seen_reads_row ht Seen.roomNext hk.le (by decide),store32_other _ _ _ _
    (seen_ptr_align Seen.roomHead hz.le) (seen_ptr_align Seen.roomNext hk.le) hhead]
  by_cases he : k = i
  · subst k
    rw [if_pos rfl,store32_same]
  · have hnext : ptr32 6641064 k ≠ ptr32 6641064 i := by
      rw [ne_eq,BitVec.toNat_eq,ptr32_nat Seen.roomNext hk.le,ptr32_nat Seen.roomNext hi.le]
      omega
    rw [if_neg he,store32_other _ _ _ _ (seen_ptr_align Seen.roomNext hi.le)
      (seen_ptr_align Seen.roomNext hk.le) hnext]

private theorem links_readback {s u : MachineState} {base : ℕ} {ids : List ℕ}
    (hl : Links s base ids)
    (h : ∀ i ∈ ids, i < 160000 → u.getWord32 (ptr32 base i) = s.getWord32 (ptr32 base i)) :
    Links u base ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    exact ⟨hl.1,hl.2.1,(h i (by simp) hl.2.1).trans hl.2.2.1,
      ih hl.2.2.2 (fun j hj => h j (List.mem_cons_of_mem i hj))⟩

private theorem created_seen_reads {s v u : MachineState} {p : Word} {t lo id : ℕ} {x : Node}
    (h : Insert.Created s v u p t lo id x) (ht : t < 1024) (hi : id < 160000) :
    ∃ is z, z < 65536 ∧ z = Seen.hash (u.getMem (valPtr id)) t ∧
      v.getWord32 (ptr32 984216 z) = BitVec.ofNat 32 (headId is) ∧ Links v 6641064 is ∧
      (∀ k < 65536, u.getWord32 (ptr32 984216 k) =
        if k = z then BitVec.ofNat 32 id else v.getWord32 (ptr32 984216 k)) ∧
      (∀ k < 160000, u.getWord32 (ptr32 6641064 k) =
        if k = id then BitVec.ofNat 32 (headId is) else v.getWord32 (ptr32 6641064 k)) := by
  obtain ⟨a,is,_,ha,_,hhead,hlinks,hm⟩ := h.effect
  have hi' : a.hi < 160000 := by rw [ha]; exact hi
  let w := prePublish v a is
  let z := Seen.hash a.x t
  have hz : z < 65536 := Seen.hash_lt a.x t
  have hu : u.mem = (Seen.publish w t a.hi z (headId is)).mem := hm
  have hs : Stable v w 1246360 6001064 := prePublish_stable hi'
  have hv : u.getMem (valPtr id) = a.x := by
    have hv0 := value_nat hi
    have hwr := row_nat ht (by decide : 7 < 14)
    have hn : valPtr id ≠ rowAddr t 7 := by rw [ne_eq,BitVec.toNat_eq,hv0,hwr];omega
    have hs := of_decide_eq_true (Seen.save_value hi' v (v.getReg .x15) (v.getReg .x14))
    change (Seen.save v a (v.getReg .x15) (v.getReg .x14)).getMem (valPtr a.hi) = a.x ∧ _ at hs
    rw [ha] at hs
    rw [show u.getMem (valPtr id) = (Seen.install v a t is).getMem (valPtr id) from congrFun hm _,
      Seen.install,post_row_value hi' (by omega) (by omega),if_neg hn,hs.1]
  refine ⟨is,z,hz,by rw [hv],hhead,hlinks,?_,?_⟩
  · intro k hk
    rw [show u.getWord32 (ptr32 984216 k) =
      (Seen.publish w t a.hi z (headId is)).getWord32 (ptr32 984216 k) from by
      simp only [MachineState.getWord32,MachineState.getMem,hu],
      seen_head_read ht hi' hz hk,hs.read32 Seen.roomHead hk (by decide),ha]
  · intro k hk
    rw [show u.getWord32 (ptr32 6641064 k) =
      (Seen.publish w t a.hi z (headId is)).getWord32 (ptr32 6641064 k) from by
      simp only [MachineState.getWord32,MachineState.getMem,hu],
      seen_next_read ht hi' hz hk,hs.read32 Seen.roomNext hk (by decide),ha]

/-- Publishing a record prepends it to exactly its seen bucket and leaves
every previously published record reachable in its bucket. -/
theorem SeenPartition.publish {s v u : MachineState} {p : Word} {t lo id : ℕ} {x : Node}
    {owner : ℕ → ℕ} {used : ℕ → Prop}
    (h : SeenPartition v owner used) (hn : ¬ used id) (ho : owner id = t)
    (hi : 0 < id ∧ id < 160000) (ht : t < 1024) (hc : Insert.Created s v u p t lo id x) :
    SeenPartition u owner (fun j => used j ∨ j = id) := by
  obtain ⟨is,z,hz,hhash,hhead,hlinks,hh,hnx⟩ := created_seen_reads hc ht hi.2
  have hpub := created_publication hc ht hi.2
  have hv (j : ℕ) (hj : used j) : u.getMem (valPtr j) = v.getMem (valPtr j) := by
    have hjb := (h.bounded j hj).2
    have hval := value_nat hjb
    have hrow := row_nat ht (by decide : 7 < 14)
    have hne : j ≠ id := fun he => hn (he ▸ hj)
    apply hpub.rest _ (by omega) (by omega) _ (by omega)
    rw [ne_eq,BitVec.toNat_eq,hval,hrow]
    omega
  refine ⟨?_,?_⟩
  · intro j hj
    rcases hj with hj | rfl
    · exact h.bounded j hj
    · exact hi
  · intro k hk
    obtain ⟨ks,hkhead,hklinks,hkd,hks⟩ := h.lists k hk
    have hf : id ∉ ks := fun he => hn ((hks id).mp he).1
    have hkl : Links u 6641064 ks := links_readback hklinks (fun i hm hi => by
      rw [hnx i hi,if_neg (fun (he : i = id) => hf (he ▸ hm))])
    by_cases he : k = z
    · subst k
      have hsame := Insert.chains_unique hlinks hklinks (hhead.symm.trans hkhead)
      refine ⟨id :: ks,(hh _ hk).trans (if_pos rfl),⟨hi.1,hi.2,?_,hkl⟩,
        List.nodup_cons.mpr ⟨hf,hkd⟩,?_⟩
      · rw [hnx id hi.2,if_pos rfl,hsame]
      · intro j
        by_cases hj : j = id
        · subst j
          simp [ho,← hhash]
        · by_cases hu : used j
          · rw [List.mem_cons,hks j,hv j hu]
            simp [hj,hu]
          · rw [List.mem_cons,hks j]
            simp [hj,hu]
    · refine ⟨ks,(hh _ hk).trans ((if_neg he).trans hkhead),hkl,hkd,?_⟩
      intro j
      by_cases hj : j = id
      · subst j
        simp [hks,hn,ho,← hhash,Ne.symm he]
      · by_cases hu : used j
        · rw [hks j,hv j hu]
          simp [hj,hu]
        · rw [hks j]
          simp [hj,hu]


theorem SeenPartition.move {s u : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    (h : SeenPartition s owner used)
    (hh : ∀ z < 65536, u.getWord32 (ptr32 984216 z) = s.getWord32 (ptr32 984216 z))
    (hn : ∀ i < 160000, u.getWord32 (ptr32 6641064 i) = s.getWord32 (ptr32 6641064 i))
    (hv : ∀ i, used i → u.getMem (valPtr i) = s.getMem (valPtr i)) :
    SeenPartition u owner used := by
  refine ⟨h.bounded,?_⟩
  intro z hz
  obtain ⟨ids,hs,hl,hd,hu⟩ := h.lists z hz
  refine ⟨ids,(hh z hz).trans hs,links_readback hl (fun i _ hi => hn i hi),hd,?_⟩
  intro i
  rw [hu i]
  by_cases he : used i
  · rw [hv i he]
  · simp [he]

theorem SeenPartition.stack {s u : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop} {lo hi : ℕ}
    (h : SeenPartition s owner used) (hs : Stable s u lo hi) (hl : 7281064 ≤ lo) :
    SeenPartition u owner used := by
  refine h.move (fun z hz => hs.read32 Seen.roomHead hz (Or.inl (by omega)))
    (fun i hi => hs.read32 Seen.roomNext hi (Or.inl (by omega))) ?_
  intro i hi'
  have hlim := (h.bounded i hi').2
  exact hs _ (Or.inl (by rw [value_nat hlim];omega))

theorem SeenPartition.completed {s v u : MachineState} {p : Word} {t lo id : ℕ} {x : Node}
    {owner : ℕ → ℕ} {used : ℕ → Prop}
    (hm : SeenPartition v owner used) (hn : ¬ used id) (ho : owner id = t)
    (hi : 0 < id ∧ id < 160000) (ht : t < 1024) (hp : 7281064 ≤ p.toNat)
    (hc : Insert.Completed s v p t lo id u x) :
    SeenPartition u owner (fun j => used j ∨ j = id) := by
  obtain ⟨w,hhash,hcreated⟩ := hc
  exact (hm.stack hhash.mem (by omega)).publish hn ho hi ht hcreated

/-- The globally shared table produces the local duplicate history by
restricting the record interval to the current tree. -/
theorem SeenPartition.history {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {lo t : ℕ} {vs : List Node}
    (h : SeenPartition s owner used) (hv : RecordPrefix s lo vs)
    (hm : ∀ i, lo ≤ i → i < lo+vs.length → used i ∧ owner i = t) :
    Insert.History s t lo (lo+vs.length) vs := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨lo+i,by omega,by omega,(hv i hi).1⟩
    · rintro ⟨j,hj,hj',hx⟩
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
      have hi : i < vs.length := by omega
      have he := (hv i hi).1
      change Insert.value s (lo+i) = vs[i] at he
      rw [← hx,he]
      exact List.getElem_mem hi
  · intro z hz
    obtain ⟨ids,hh,hl,_,ha⟩ := h.lists z hz
    refine ⟨ids,hh,hl,?_⟩
    intro i hi hu he
    obtain ⟨hused,howner⟩ := hm i hi hu
    exact (ha i).2 ⟨hused,howner.symm ▸ he⟩

theorem SeenPartition.duplicates {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {lo n t fee : ℕ} (h : SeenPartition s owner used) (hl : lo ≤ n)
    (hf : ∀ ids : List ℕ, ids.Nodup → (∀ i ∈ ids, used i) →
      Budget.seenCharge ids.length (ids.filter (fun i => decide (lo ≤ i ∧ i < n))).length
        (ids.filter (fun i => decide (n ≤ i))).length ≤ fee) :
    Insert.Buckets s t lo n fee := by
  intro x y
  obtain ⟨ids,hh,hL,hd,hm⟩ := h.lists (Seen.hash x t) (Seen.hash_lt x t)
  refine ⟨ids,hh,hL,?_⟩
  rw [Seen.fee_sum _ hl]
  exact hf ids hd (fun i hi => ((hm i).mp hi).1)


theorem SeenPartition.memEq {s u : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    (h : SeenPartition s owner used) (hm : u.mem = s.mem) : SeenPartition u owner used := by
  apply h.move
  · intro z _
    simp only [MachineState.getWord32,MachineState.getMem,hm]
  · intro i _
    simp only [MachineState.getWord32,MachineState.getMem,hm]
  · intro i _
    exact congrFun hm _

private theorem SeenPartition.separate {s u : MachineState}
    {owner : ℕ → ℕ} {used : ℕ → Prop} {lo hi : ℕ}
    (h : SeenPartition s owner used) (hm : Stable s u lo hi)
    (hh : 1246360 ≤ lo ∨ hi ≤ 984216) (hn : 7281064 ≤ lo ∨ hi ≤ 6641064)
    (hv : 5201064 ≤ lo ∨ hi ≤ 1361064) :
    SeenPartition u owner used := by
  refine h.move (fun z hz => hm.read32 Seen.roomHead hz hh) (fun i hi => hm.read32 Seen.roomNext hi hn) ?_
  intro i hi
  have hi' := (h.bounded i hi).2
  exact hm _ (by rw [value_nat hi'];omega)

private theorem SeenPartition.bind {s u : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {i z j : ℕ} (h : SeenPartition s owner used) (hi : i < 160000) (hz : z < 65536)
    (hm : u.mem = (prepend s 6001064 722072 i z j).mem) :
    SeenPartition u owner used := by
  let v := s.setWord32 (ptr32 6001064 i) (BitVec.ofNat 32 j)
  have hv : Stable s v 6001064 6641064 := by
    intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomNext hi.le]
    omega
  have hu : Stable v u 722072 984216 := by
    intro q hq
    rw [show u.getMem q = (prepend s 6001064 722072 i z j).getMem q from congrFun hm q]
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Pairs.roomHead hz.le]
    omega
  exact (h.separate hv (by decide) (by decide) (by decide)).separate hu (by decide) (by decide) (by decide)


/-- A successful subtree call only allocates records owned by that subtree. -/
structure SeenDelta (owner : ℕ → ℕ) (t : ℕ) (before after : ℕ → Prop) : Prop where
  keeps : ∀ i, before i → after i
  outside : ∀ i, ¬ Init.Below t (owner i) → (after i ↔ before i)

theorem SeenDelta.refl (owner : ℕ → ℕ) (t : ℕ) (used : ℕ → Prop) :
    SeenDelta owner t used used :=
  ⟨fun _ h => h,fun _ _ => Iff.rfl⟩

theorem SeenDelta.trans {owner : ℕ → ℕ} {t : ℕ} {s u v : ℕ → Prop}
    (h : SeenDelta owner t s u) (g : SeenDelta owner t u v) : SeenDelta owner t s v :=
  ⟨fun i hi => g.keeps i (h.keeps i hi),fun i hi => (g.outside i hi).trans (h.outside i hi)⟩

theorem SeenDelta.parent {owner : ℕ → ℕ} {t c : ℕ} {s u : ℕ → Prop}
    (h : SeenDelta owner c s u) (hc : c = 2*t ∨ c = 2*t+1) :
    SeenDelta owner t s u :=
  ⟨h.keeps,fun i hi => h.outside i (fun he => hi (he.parent hc))⟩

theorem SeenDelta.allocate {owner : ℕ → ℕ} {t id : ℕ} {used : ℕ → Prop}
    (h : owner id = t) : SeenDelta owner t used (fun i => used i ∨ i = id) := by
  refine ⟨fun _ h => Or.inl h,fun i hi => ?_⟩
  have hn : i ≠ id := by
    rintro rfl
    exact hi (h.symm ▸ Init.Below.self t)
  simp [hn]

theorem SeenDelta.tip {owner : ℕ → ℕ} {t id n : ℕ} {used : ℕ → Prop}
    (h : owner id = t) : SeenDelta owner t used (fun i => used i ∨ n < 12 ∧ i = id) := by
  by_cases he : n < 12
  · simpa only [he,true_and] using SeenDelta.allocate (used:=used) h
  · simpa only [he,false_and,or_false] using SeenDelta.refl owner t used

theorem SeenDelta.selected {owner : ℕ → ℕ} {t : ℕ} {h : Half} {s u : ℕ → Prop}
    (hd : SeenDelta owner (selected t h) s u) : SeenDelta owner t s u := by
  apply hd.parent
  unfold Queue.selected
  split <;> omega


/-- A fill call can allocate in either child, but does not yet allocate a
record belonging to the current node. -/
structure FillSeenDelta (owner : ℕ → ℕ) (t : ℕ) (before after : ℕ → Prop) : Prop where
  keeps : ∀ i, before i → after i
  outside : ∀ i, ¬ Init.Below (2*t) (owner i) → ¬ Init.Below (2*t+1) (owner i) →
    (after i ↔ before i)

theorem FillSeenDelta.refl (owner : ℕ → ℕ) (t : ℕ) (used : ℕ → Prop) :
    FillSeenDelta owner t used used :=
  ⟨fun _ h => h,fun _ _ _ => Iff.rfl⟩

theorem FillSeenDelta.trans {owner : ℕ → ℕ} {t : ℕ} {s u v : ℕ → Prop}
    (h : FillSeenDelta owner t s u) (g : FillSeenDelta owner t u v) : FillSeenDelta owner t s v :=
  ⟨fun i hi => g.keeps i (h.keeps i hi),
    fun i hleft hright => (g.outside i hleft hright).trans (h.outside i hleft hright)⟩

theorem FillSeenDelta.node {owner : ℕ → ℕ} {t : ℕ} {s u : ℕ → Prop}
    (h : FillSeenDelta owner t s u) : SeenDelta owner t s u :=
  ⟨h.keeps,fun i hi => h.outside i
    (fun he => hi (he.parent (Or.inl rfl))) (fun he => hi (he.parent (Or.inr rfl)))⟩

theorem FillSeenDelta.fresh {owner : ℕ → ℕ} {t id : ℕ} {s u : ℕ → Prop}
    (h : FillSeenDelta owner t s u) (ht : 0 < t) (ho : owner id = t) (hi : ¬ s id) :
    ¬ u id := by
  have hl : ¬ Init.Below (2*t) (owner id) := by
    rw [ho]
    intro he
    have := he.le
    omega
  have hr : ¬ Init.Below (2*t+1) (owner id) := by
    rw [ho]
    intro he
    have := he.le
    omega
  exact fun he => hi ((h.outside id hl hr).mp he)

theorem FillSeenDelta.selected {owner : ℕ → ℕ} {t : ℕ} {h : Half} {s u : ℕ → Prop}
    (hd : SeenDelta owner (selected t h) s u) : FillSeenDelta owner t s u := by
  refine ⟨hd.keeps,fun i hl hr => hd.outside i ?_⟩
  unfold Queue.selected
  split
  · exact hl
  · exact hr

/-- Regardless of duplicate suppression, an available tip publishes
exactly one new record into the shared seen index. -/
theorem SeenPartition.tip_return {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {owner : ℕ → ℕ} {used : ℕ → Prop} {lo fee d r : ℕ} {z : Option VT × St}
    (h : SeenPartition s owner used) (hp : ChildStack p)
    (ht : a.t < 1024) (hi : 0 < lo+vs.length ∧ lo+vs.length < 160000)
    (ho : owner (lo+vs.length) = a.t) (hn : ¬used (lo+vs.length))
    (he : Insert.TipEffect s (insertStack p) a vs lo fee d u z r) :
    SeenPartition u owner (fun i => used i ∨ vs.length < 12 ∧ i = lo+vs.length) := by
  have hlo := hp.low
  by_cases hb : vs.length < 12
  · obtain ⟨w,x,⟨v,hsv,hpost,_⟩,huw,_⟩ := if_pos hb ▸ he.2
    obtain ⟨m,hvm,_,_,hc⟩ := hpost
    have hpub := ((h.stack hsv (by omega)).stack hvm (by omega)).completed hn ho hi ht hlo hc
    simpa only [hb,true_and] using hpub.memEq huw
  · have hm : u.mem = s.mem := (if_neg hb ▸ he.2).1
    simpa only [hb,false_and,or_false] using h.memEq hm

/-- A join may extend the seen index in its recursive fill. If it also
inserts a parent, publication adds exactly the reserved local record. -/
theorem SeenPartition.join_return {s u : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {owner : ℕ → ℕ} {used : ℕ → Prop} {lo d r : ℕ}
    {pick : Pick} {F : Insert.FillEffect} {z : Option VT × St}
    (h : SeenPartition s owner used) (hp : ChildStack p)
    (ht : a.t < 1024) (hi : 0 < lo+j.es.length ∧ lo+j.es.length < 160000)
    (ho : owner (lo+j.es.length) = a.t)
    (he : Insert.JoinEffect s (insertStack p) a j lo d pick F u z r)
    (hf : ∀ v b r, F v b r → ∃ now : ℕ → Prop,
      SeenPartition v owner now ∧ SeenDelta owner a.t used now ∧ ¬now (lo+j.es.length)) :
    ∃ after : ℕ → Prop, SeenPartition u owner after ∧ SeenDelta owner a.t used after := by
  have hlo := hp.low
  by_cases hb : j.es.length < j.n
  · rcases if_pos hb ▸ he.2 with ⟨v,b,hF,_,hmem,_⟩ | ⟨w,b,x,hc,huw,_⟩
    · obtain ⟨now,hnow,hext,_⟩ := hf v b _ hF
      exact ⟨now,hnow.memEq hmem,hext⟩
    · obtain ⟨v,v',h,d,head,tail,fee,q,is,_,_,hF,ready,_,hvv',hw,_,_⟩ := hc
      obtain ⟨m,n,hpre,hbind,_,_,hcompleted⟩ := hw
      obtain ⟨now,hnow,hext,hfresh⟩ := hf v (true,h) d hF
      have hq : q.hi < 160000 := ready.upper.symm ▸ hi.2
      have hs := ((hnow.memEq hvv').stack hpre (by omega)).bind hq (Pairs.hash_lt q a.t) hbind
      rw [ready.upper] at hcompleted
      exact ⟨(fun i => now i ∨ i = lo+j.es.length),
        (hs.completed hfresh ho hi ht hlo hcompleted).memEq huw,hext.trans (SeenDelta.allocate ho)⟩
  · have hm : u.mem = s.mem := (if_neg hb ▸ he.2).1
    exact ⟨used,h.memEq hm,SeenDelta.refl owner a.t used⟩


theorem SeenPartition.cursor {s u : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop} {t : ℕ}
    (h : SeenPartition s owner used) (ht : t < 1024) (hm : Fill.CursorStable s u t) :
    SeenPartition u owner used := by
  have hn := row_nat ht (by decide : 8 < 14)
  exact h.separate hm (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

private theorem enqueue_table_read {s : MachineState} {t id b opp tab len j : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b)
    (hr : room32 tab len) (hj : j < len)
    (hkeys : Fill.keysBase+4*8110 ≤ tab ∨ tab+4*len ≤ Fill.keysBase)
    (hnext : Fill.nextBase+4*160000 ≤ tab ∨ tab+4*len ≤ Fill.nextBase)
    (hhits : Fill.hitsBase+4*8110 ≤ tab ∨ tab+4*len ≤ Fill.hitsBase)
    (hrow : tab+4*len ≤ 1246360 ∨ 1361064 ≤ tab) :
    (Fill.enqueue s t id b opp).getWord32 (ptr32 tab j) = s.getWord32 (ptr32 tab j) := by
  have keyroom : room32 Fill.keysBase 8110 := room_keys
  have haddr {b m i : ℕ} (hm : room32 b m) (hi : i < m)
      (hd : b+4*m ≤ tab ∨ tab+4*len ≤ b) : ptr32 tab j ≠ ptr32 b i := by
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat hr hj.le,ptr32_nat hm hi.le]
    omega
  have hrow' (k : ℕ) (hk : k < 14) : alignToDword (ptr32 tab j) ≠ rowAddr t k := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat hr hj.le,row_nat ht hk]
    have := hr.1
    omega
  have hset {s : MachineState} (k : ℕ) (hk : k < 14) (v : Word) :
      (s.setMem (rowAddr t k) v).getWord32 (ptr32 tab j) = s.getWord32 (ptr32 tab j) := by
    rw [MachineState.getWord32,MachineState.getMem_setMem_ne (hrow' k hk)]
    rfl
  unfold Fill.enqueue Fill.bucketFinished Fill.setHits Fill.linked Fill.appendDest
  have hal := seen_ptr_align hr hj.le
  rw [hset 8 (by decide),store32_other _ _ _ _ (seen_ptr_align Fill.roomNext hi.le) hal
    (haddr Fill.roomNext hi hnext),store32_other _ _ _ _ (seen_ptr_align Fill.roomHits hb.le) hal
    (haddr Fill.roomHits hb hhits)]
  split
  · rw [store32_other _ _ _ _ (seen_ptr_align keyroom hb.le) hal (haddr keyroom hb hkeys)]
    unfold Fill.bookkeep
    rw [hset 9 (by decide),hset 6 (by decide)]
  · rename_i he
    have hp := hTail he
    rw [store32_other _ _ _ _ (seen_ptr_align Fill.roomNext hp.le) hal (haddr Fill.roomNext hp hnext)]
    unfold Fill.bookkeep
    rw [hset 9 (by decide),hset 6 (by decide)]

theorem SeenPartition.enqueue {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {t id b opp : ℕ} (h : SeenPartition s owner used)
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b) :
    SeenPartition (Fill.enqueue s t id b opp) owner used := by
  apply h.move
  · intro z hz
    exact enqueue_table_read ht hi hb hTail Seen.roomHead hz (by decide) (by decide) (by decide) (by decide)
  · intro j hj
    exact enqueue_table_read ht hi hb hTail Seen.roomNext hj (by decide) (by decide) (by decide) (by decide)
  · intro j hj
    exact congrArg Triple.low (enqueue_stored ht hi hb (h.bounded j hj).2 hTail)


/-- The recursive child calls are the only parts of the lazy loop that may
publish entries into the shared seen table. -/
def SeenChild {W : Type} {entry : MachineState} {p : Word} {t b : ℕ} {pick : Pick}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative W entry p t b pick nl nr) (owner : ℕ → ℕ) : Prop :=
  ∀ (w : W) (used : ℕ → Prop) n h s u d, D.state w (n+1) h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    SeenPartition u owner used → D.bound w (n+1) h ≤ d+23*D.scanBound (n+1) h+7 →
    Reserves keygenImage u (request nl nr h) d (fun v z r =>
      ∃ w' now, D.reply w' n h z v r ∧ SeenPartition v owner now ∧
        SeenDelta owner (selected t h) used now ∧ ∃ id, Delivery entry v p t id h z)

/-- Lift a native queue world by a shared seen index. Cursor movement,
exhaustion, and append preserve it through the proved memory projections. -/
def NativeRelative.with_seen {W : Type} {entry : MachineState} {p : Word} {t b : ℕ} {pick : Pick}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative W entry p t b pick nl nr) (owner : ℕ → ℕ) (child : SeenChild D owner)
    (initial : ℕ → Prop) :
    NativeRelative (W × (ℕ → Prop)) entry p t b pick nl nr where
  tree := D.tree
  state w n h s := D.state w.1 n h s ∧ SeenPartition s owner w.2 ∧ FillSeenDelta owner t initial w.2
  reply w n h a s r := D.reply w.1 n h a s r ∧ SeenPartition s owner w.2 ∧ FillSeenDelta owner t initial w.2
  final w a s r := D.final w.1 a s r ∧ SeenPartition s owner w.2 ∧ FillSeenDelta owner t initial w.2
  bound w := D.bound w.1
  scanBound := D.scanBound
  view := fun w n h s hs => D.view w.1 n h s hs.1
  dispatchEnough := fun w n h s hs he => D.dispatchEnough w.1 n h s hs.1 he
  child := by
    intro w n h s u d hs he hc hm hd
    have ht : t < 1024 := by have := D.tree; omega
    refine (child w.1 w.2 n h s u d hs.1 he hc hm (hs.2.1.cursor ht hm) hd).spend le_rfl ?_
    rintro v z r ⟨w',now,hreply,hnow,hdelta,id,hdel⟩
    exact ⟨r,⟨(w',now),⟨hreply,hnow,hs.2.2.trans (FillSeenDelta.selected hdelta)⟩,id,hdel⟩,le_rfl⟩
  noChild := fun w h s u hs he hc hm => D.noChild w.1 h s u hs.1 he hc hm
  onFound := by
    intro w n h s u x ids y ys hs he hb hm hr hc hcur
    obtain ⟨r,hf,hd⟩ := D.onFound w.1 n h s u x ids y ys hs.1 he hb hm hr hc hcur
    exact ⟨r,⟨hf,hs.2.1.cursor (by have := D.tree;omega) hc,hs.2.2⟩,hd⟩
  onZero := by
    intro w h s u hs he hr hm
    obtain ⟨w',r,hf,hd⟩ := D.onZero w.1 h s u hs.1 he hr hm
    exact ⟨(w',w.2),r,⟨hf,hs.2.1.cursor (by have := D.tree;omega) hm,hs.2.2⟩,hd⟩
  onReject := by
    intro w n h a s u d hs hdel hret hm
    obtain ⟨r,hf,hd⟩ := D.onReject w.1 n h a s u d hs.1 hdel hret hm
    exact ⟨r,⟨hf,hs.2.1.memEq hm,hs.2.2⟩,hd⟩
  onAppend := by
    intro w n h x a s u id d hs hdel hpc hpos hctl hp hm
    obtain ⟨hf,hd⟩ := D.onAppend w.1 n h x a s u id d hs.1 hdel hpc hpos hctl hp hm
    have hn : id ≠ 0 := by intro he; have := hdel.zero.mp he; cases this
    have hs' := hs.2.1.enqueue (opp:=bucketThere s t id h) (by have := D.tree;omega : t < 1024) hdel.limit (hdel.own hn) (hdel.tail hn)
    exact ⟨⟨hf,hs'.memEq hm,hs.2.2⟩,hd⟩

theorem native_with_seen {W : Type} {entry s : MachineState} {p : Word}
    {t b n : ℕ} {h : Half} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative W entry p t b pick nl nr) (owner : ℕ → ℕ) (child : SeenChild D owner)
    {w : W} {used : ℕ → Prop} (hs : D.state w n h s) (hm : SeenPartition s owner used) :
    Reserves keygenImage s (fillM b nl nr n h) (D.bound w n h) (fun u z r =>
      ∃ w' now, D.final w' z u r ∧ SeenPartition u owner now ∧ FillSeenDelta owner t used now ∧
        Returned entry u (packFill pick z) ∧ PairBound (packFill pick z)) := by
  have hr := native_relative (NativeRelative.with_seen D owner child used) (w:=(w,used))
    ⟨hs,hm,FillSeenDelta.refl owner t used⟩
  refine hr.spend le_rfl ?_
  rintro u z r ⟨⟨w',now⟩,⟨hf,hseen,hdelta⟩,hret,hb⟩
  exact ⟨r,⟨w',now,hf,hseen,hdelta,hret,hb⟩,le_rfl⟩


theorem tip_child_seen {entry s : MachineState} {p : Word} {t lo fee d : ℕ}
    {h : Half} {a : Init.Args} {xs : List Leaf} {vs : List Node} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : TipMemory s a xs vs lo fee) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : vs.length < 12 → fee+323 ≤ d)
    (hseen : SeenPartition s owner used) (ho : owner (lo+vs.length) = a.t)
    (hnew : ¬ used (lo+vs.length))
    (hout : ∀ u z r, Insert.TipEffect s (insertStack p) a vs lo fee d u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+vs.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (fun u z r => P u z r ∧ ∃ now,
        SeenPartition u owner now ∧ SeenDelta owner (selected t h) used now ∧
          ∃ id, Delivery entry u p t id h z) := by
  let now (i : ℕ) := used i ∨ vs.length < 12 ∧ i = lo+vs.length
  have hrun := tip_child (P:=fun u z r => P u z r ∧ SeenPartition u owner now)
    hm hc ht hp htree hlo hd he (fun u z r h => by
      obtain ⟨hP,hb⟩ := hout u z r h
      have hv := hseen.tip_return hp (Init.Args.tree hm.ok) ⟨by omega,hm.limit⟩ ho hnew h
      exact ⟨⟨hP,hv⟩,hb⟩)
  refine hrun.spend le_rfl ?_
  rintro u z r ⟨⟨hP,hv⟩,id,hdel⟩
  have hdelta : SeenDelta owner (selected t h) used now := ht ▸ SeenDelta.tip ho
  exact ⟨r,⟨hP,now,hv,hdelta,id,hdel⟩,le_rfl⟩

theorem join_child_seen {entry s : MachineState} {p : Word} {t lo d : ℕ}
    {h : Half} {a : Init.Args} {j : Insert.Join} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    {owner : ℕ → ℕ} {used : ℕ → Prop} {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : JoinMemory s a j lo) (hc : Queue.Called entry s p t h)
    (ht : a.t = selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : j.es.length < j.n → 19 ≤ d)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (JoinFillPlan u (cell (insertStack p) 20) a j lo (d-19) xs pick F))
    (hseen : SeenPartition s owner used) (ho : owner (lo+j.es.length) = a.t)
    (hnew : ¬ used (lo+j.es.length))
    (hfill : ∀ v z r, F v z r → ∃ now, SeenPartition v owner now ∧ FillSeenDelta owner a.t used now)
    (hout : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+j.es.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) j.tree a.k a.i (Insert.joined j.es j.h)) d
      (fun u z r => P u z r ∧ ∃ now,
        SeenPartition u owner now ∧ SeenDelta owner (selected t h) used now ∧
          ∃ id, Delivery entry u p t id h z) := by
  have hfun : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
      (P u z r ∧ ∃ now, SeenPartition u owner now ∧ SeenDelta owner a.t used now) ∧
        (z.1.isSome → BucketAccess u t (lo+j.es.length) h) := by
    intro u z r h
    obtain ⟨hP,hb⟩ := hout u z r h
    have ha := Init.ok_iff.mp hm.ok
    have hv := hseen.join_return hp (Init.Args.tree hm.ok) ⟨by omega,hm.limit⟩ ho h
      (fun v z r hz => by
        obtain ⟨now,hv,hd⟩ := hfill v z r hz
        exact ⟨now,hv,hd.node,hd.fresh (by omega) ho hnew⟩)
    exact ⟨⟨hP,hv⟩,hb⟩
  have hrun := join_child_from_plan hm hc ht hp htree hlo hd he plan hfun
  refine hrun.spend le_rfl ?_
  rintro u z r ⟨⟨hP,now,hv,hdelta⟩,id,hdel⟩
  exact ⟨r,⟨hP,now,hv,ht ▸ hdelta,id,hdel⟩,le_rfl⟩

/-- The tree header is immutable after initialization. The consumed and
cursor fields belong to the queue, and the count belongs to insertion. -/
structure NodeRows (s : MachineState) (tr : Tr) (a : Init.Args) (count : ℕ) : Prop where
  header : ∀ j, j < 14 → (j ≤ 5 ∨ 12 ≤ j) →
    s.getMem (rowAddr a.t j) = word (Init.header tr a j)
  countWord : s.getMem (rowAddr a.t 7) = word count

theorem NodeRows.initial {s : MachineState} {tr : Tr} {a : Init.Args} (h : Init.Row s tr a) :
    NodeRows s tr a 0 :=
  ⟨fun j hj _ => h j hj,h 7 (by decide)⟩

private theorem word_next (n : ℕ) : word n+1#64 = word (n+1) := by
  unfold word
  simp only [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_add_mod]

theorem NodeRows.publication {s u : MachineState} {tr : Tr} {a : Init.Args}
    {t id count : ℕ} {x : Node} (h : NodeRows s tr a count)
    (hp : Publication s u t id x) (ha : a.t < 1024) (ht : t < 1024) :
    NodeRows u tr a (if a.t = t then count+1 else count) := by
  have hkeep (j : ℕ) (hj : j < 14) (hne : rowAddr a.t j ≠ rowAddr t 7) :
      u.getMem (rowAddr a.t j) = s.getMem (rowAddr a.t j) := by
    have hr := row_nat ha hj
    exact hp.rest _ (by omega) (by omega) hne (Or.inl (by omega))
  refine ⟨fun j hj hjs =>
    (hkeep j hj (Init.row_distinct ha ht hj (by decide) (Or.inr (by omega)))).trans
      (h.header j hj hjs),?_⟩
  by_cases he : a.t = t
  · rw [if_pos he,he,hp.count,← he,h.countWord,word_next]
  · rw [if_neg he,hkeep 7 (by decide) (Init.row_distinct ha ht (by decide) (by decide) (Or.inl he)),
      h.countWord]

theorem NodeRows.enqueue {s : MachineState} {tr : Tr} {a : Init.Args} {count t id b opp : ℕ}
    (h : NodeRows s tr a count) (ht : t < 1024) (ha : a.t < 1024)
    (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b) :
    NodeRows (Fill.enqueue s t id b opp) tr a count := by
  have hkeep (j : ℕ) (hj : j < 14) (h6 : j ≠ 6) (h8 : j ≠ 8) (h9 : j ≠ 9) :
      (Fill.enqueue s t id b opp).getMem (rowAddr a.t j) = s.getMem (rowAddr a.t j) := by
    rw [enqueue_row ht hi hb ha hj hTail]
    simp [h6,h8,h9]
  exact ⟨fun j hj hjs => (hkeep j hj (by omega) (by omega) (by omega)).trans (h.header j hj hjs),
    (hkeep 7 (by decide) (by decide) (by decide) (by decide)).trans h.countWord⟩

theorem NodeRows.cursor {s u : MachineState} {tr : Tr} {a : Init.Args} {count t : ℕ}
    (h : NodeRows s tr a count) (ht : t < 1024) (ha : a.t < 1024)
    (hm : Fill.CursorStable s u t) : NodeRows u tr a count := by
  have hkeep (j : ℕ) (hj : j < 14) (hne : j ≠ 8) :
      u.getMem (rowAddr a.t j) = s.getMem (rowAddr a.t j) := by
    apply hm
    have hne' := Init.row_distinct ha ht hj (by decide : 8 < 14) (Or.inr hne)
    rw [ne_eq,BitVec.toNat_eq,row_nat ha hj,row_nat ht (by decide)] at hne'
    rw [row_nat ha hj,row_nat ht (by decide)]
    omega
  exact ⟨fun j hj hjs => (hkeep j hj (by omega)).trans (h.header j hj hjs),
    (hkeep 7 (by decide) (by decide)).trans h.countWord⟩

def RuntimeForest (s : MachineState) (count : ℕ → ℕ) : Tr → Init.Args → Prop
  | .tip n,a => NodeRows s (.tip n) a (count a.t)
  | .join b n l r,a => NodeRows s (.join b n l r) a (count a.t) ∧
    RuntimeForest s count l (Init.left a b) ∧ RuntimeForest s count r (Init.right a b l)

theorem RuntimeForest.initial {s : MachineState} {tr : Tr} {a : Init.Args}
    (h : Init.Forest s tr a) : RuntimeForest s (fun _ => 0) tr a := by
  induction tr generalizing a with
  | tip _ => exact NodeRows.initial h
  | join b n l r ihl ihr => exact ⟨NodeRows.initial h.1,ihl h.2.1,ihr h.2.2⟩

theorem RuntimeForest.publication {s u : MachineState} {count : ℕ → ℕ} {tr : Tr} {a : Init.Args}
    {t idx : ℕ} {x : Node} (h : RuntimeForest s count tr a) (hl : Init.layout tr a = true)
    (ht : t < 1024) (hp : Publication s u t idx x) :
    RuntimeForest u (fun j => if j = t then count j+1 else count j) tr a := by
  induction tr generalizing a with
  | tip n => exact NodeRows.publication h hp (Init.Args.tree (Init.layout_tip.mp hl).1) ht
  | join b n l r ihl ihr =>
    obtain ⟨ha,_,_,_,hl,hr⟩ := Init.layout_join.mp hl
    exact ⟨NodeRows.publication h.1 hp (Init.Args.tree ha) ht,ihl h.2.1 hl,ihr h.2.2 hr⟩

/-- The initial leaves and the fixed level constants are available through
a tip call independently of its dynamic history. -/
structure KeyEnvironment (s : MachineState) (xs : List Leaf) : Prop where
  leaves : LeavesAt s xs
  level : s.getByte 82048 = 1
  deep : s.getMem 16776888 = 312

theorem KeyEnvironment.initial {s : MachineState} {xs : List Leaf} (h : Init.Ready s xs) :
    KeyEnvironment s xs :=
  ⟨h.leaves,h.level,Init.key_deep h.tables⟩

theorem TipMemory.of_rows {s : MachineState} {a : Init.Args} {xs : List Leaf} {vs : List Node}
    {owner : ℕ → ℕ} {used : ℕ → Prop} {fee : ℕ}
    (hl : Init.layout (.tip 12) a = true) (hh : Insert.Horizontal a)
    (hr : NodeRows s (.tip 12) a vs.length) (he : KeyEnvironment s xs)
    (hs : SeenPartition s owner used) (hv : RecordPrefix s (Init.base (.tip 12) a) vs)
    (hu : ∀ i, Init.base (.tip 12) a ≤ i → i < Init.base (.tip 12) a+vs.length →
      used i ∧ owner i = a.t)
    (hb : Init.base (.tip 12) a+vs.length < 160000)
    (hfee : Insert.Buckets s a.t (Init.base (.tip 12) a) (Init.base (.tip 12) a+vs.length) fee) :
    TipMemory s a xs vs (Init.base (.tip 12) a) fee := by
  obtain ⟨ha,ht,_,_⟩ := Init.layout_tip.mp hl
  refine ⟨ha,hh,ht,hr.header 0 (by decide) (Or.inl (by decide)),
    hr.header 2 (by decide) (Or.inl (by decide)),hr.header 3 (by decide) (Or.inl (by decide)),?_,
    hr.header 5 (by decide) (Or.inl (by decide)),hr.countWord,
    he.level,he.leaves,he.deep,hb,hs.history hv hu,hfee⟩
  simpa [Init.header,ht,word] using hr.header 4 (by decide) (Or.inl (by decide))

theorem JoinMemory.of_rows {s : MachineState} {a : Init.Args} {j : Insert.Join}
    (hl : Init.layout j.tree a = true) (hr : NodeRows s j.tree a j.es.length)
    (hn : j.n < 160000) (hi : Init.base j.tree a+j.es.length < 160000) :
    JoinMemory s a j (Init.base j.tree a) := by
  obtain ⟨ha,ht,_,_,_,_⟩ := Init.layout_join.mp hl
  refine ⟨ha,hr.header 0 (by decide) (Or.inl (by decide)),hr.countWord,?_,hn,hi⟩
  simpa [Init.header,ht,word] using hr.header 4 (by decide) (Or.inl (by decide))


/-- The pair hash table stores only allocated joins; its chains and the
child pointers are shared by lazy search and the fallback. -/
structure PairIndex (s : MachineState) (paired : ℕ → Prop) : Prop where
  links : ∀ z < 65536, ∃ ids,
    s.getWord32 (ptr32 722072 z) = BitVec.ofNat 32 (headId ids) ∧
      Links s 6001064 ids ∧ ids.Nodup ∧ (∀ i ∈ ids, paired i)
  bounded : ∀ i, paired i → 0 < i ∧ i < 160000
  valid : ∀ i, paired i → Pairs.valid s i

theorem PairIndex.initial {s : MachineState} (h : EmptyTables s) :
    PairIndex s (fun _ => False) :=
  ⟨fun z hz => ⟨[],h.seen z hz,trivial,List.nodup_nil,fun _ h => nomatch h⟩,
    fun _ h => h.elim,fun _ h => h.elim⟩

theorem PairIndex.move {s u : MachineState} {paired : ℕ → Prop}
    (h : PairIndex s paired)
    (hh : ∀ z < 65536, u.getWord32 (ptr32 722072 z) = s.getWord32 (ptr32 722072 z))
    (hn : ∀ i < 160000, u.getWord32 (ptr32 6001064 i) = s.getWord32 (ptr32 6001064 i))
    (hc : ∀ i, paired i → ∀ side, Pairs.child u i side = Pairs.child s i side) :
    PairIndex u paired := by
  refine ⟨?_,h.bounded,?_⟩
  · intro z hz
    obtain ⟨ids,hmem,hlinks,hnd,hp⟩ := h.links z hz
    exact ⟨ids,(hh z hz).trans hmem,links_readback hlinks (fun i _ hi => hn i hi),hnd,hp⟩
  · intro i hi side
    rw [hc i hi side]
    exact h.valid i hi side

theorem PairIndex.memEq {s u : MachineState} {paired : ℕ → Prop}
    (h : PairIndex s paired) (hm : u.mem = s.mem) : PairIndex u paired := by
  apply h.move
  · intro z _
    simp only [MachineState.getWord32,MachineState.getMem,hm]
  · intro i _
    simp only [MachineState.getWord32,MachineState.getMem,hm]
  · intro i _ side
    simp only [Pairs.child,MachineState.getWord32,MachineState.getMem,hm]

theorem PairIndex.stack {s u : MachineState} {paired : ℕ → Prop} {lo hi : ℕ}
    (h : PairIndex s paired) (hs : Stable s u lo hi) (hl : 6641064 ≤ lo) :
    PairIndex u paired := by
  refine h.move (fun z hz => hs.read32 Pairs.roomHead hz (Or.inl (by omega)))
    (fun i hi => hs.read32 Pairs.roomNext hi (Or.inl (by omega))) ?_
  intro i hm side
  have hi := (h.bounded i hm).2
  unfold Pairs.child
  rw [MachineState.getWord32,hs _ (Or.inl (by rw [child_align hi]; omega))]
  rfl

theorem PairIndex.cursor {s u : MachineState} {paired : ℕ → Prop} {t : ℕ}
    (h : PairIndex s paired) (ht : t < 1024) (hs : Fill.CursorStable s u t) :
    PairIndex u paired := by
  have hr := row_nat ht (by decide : 8 < 14)
  refine h.move (fun z hz => hs.read32 Pairs.roomHead hz (Or.inl (by omega)))
    (fun i hi => hs.read32 Pairs.roomNext hi (Or.inr (by omega))) ?_
  intro i hm side
  have hi := (h.bounded i hm).2
  unfold Pairs.child
  rw [MachineState.getWord32,hs _ (Or.inr (by rw [child_align hi]; omega))]
  rfl

private theorem child_ptr32 {i : ℕ} (hi : i < 160000) (b : Bool) :
    childPtr i b = ptr32 1361064 (6*i+(if b then 5 else 4)) := by
  have hr : room32 1361064 960000 := by unfold room32;decide
  rw [BitVec.toNat_eq,child_nat hi,ptr32_nat hr (by split <;> omega)]
  split <;> omega

theorem PairIndex.enqueue {s : MachineState} {paired : ℕ → Prop} {t id b opp : ℕ}
    (h : PairIndex s paired) (ht : t < 1024) (hi : id < 160000) (hb : b < 8110)
    (hTail : Fill.TailBound s b) : PairIndex (Fill.enqueue s t id b opp) paired := by
  apply h.move
  · intro z hz
    exact enqueue_table_read ht hi hb hTail Pairs.roomHead hz (by decide) (by decide) (by decide) (by decide)
  · intro j hj
    exact enqueue_table_read ht hi hb hTail Pairs.roomNext hj (by decide) (by decide) (by decide) (by decide)
  · intro j hj side
    have hj' := (h.bounded j hj).2
    have hr : room32 1361064 960000 := by unfold room32;decide
    unfold Pairs.child
    rw [child_ptr32 hj',enqueue_table_read ht hi hb hTail hr
      (by split <;> omega) (by decide) (by decide) (by decide) (by decide)]

theorem PairMemory.of_indices {s : MachineState} {a : Init.Args} {b n : ℕ} {l r : Tr}
    {owner : ℕ → ℕ} {used paired : ℕ → Prop} {lo fee : ℕ}
    {xs : List Leaf} {vs : List Node} (hrow : NodeRows s (.join b n l r) a vs.length)
    (hbase : Init.base (.join b n l r) a = lo) (ht : Init.tip a = false)
    (henv : KeyEnvironment s xs) (hseen : SeenPartition s owner used) (hpair : PairIndex s paired)
    (hv : RecordPrefix s lo vs) (hu : ∀ i, lo ≤ i → i < lo+vs.length → used i ∧ owner i = a.t)
    (hfee : Insert.Buckets s a.t lo (lo+vs.length) fee) :
    PairMemory s a lo vs.length fee vs := by
  have hbase' := hrow.header 5 (by decide) (Or.inl (by decide))
  change s.getMem (rowAddr a.t 5) = word (Init.base (.join b n l r) a) at hbase'
  rw [hbase] at hbase'
  refine ⟨?_,hbase',hrow.countWord,hrow.header 2 (by decide) (Or.inl (by decide)),
    hrow.header 3 (by decide) (Or.inl (by decide)),
    henv.level,hseen.history hv hu,hfee,?_⟩
  · simpa [Init.header,ht,word] using hrow.header 4 (by decide) (Or.inl (by decide))
  · intro z hz
    obtain ⟨ids,hh,hl,_,hp⟩ := hpair.links z hz
    exact ⟨ids,hh,hl,fun i hi _ _ => hpair.valid i (hp i hi)⟩


private theorem prepend_pair_head {s : MachineState} {i z j k : ℕ}
    (hi : i < 160000) (hz : z < 65536) (hk : k < 65536) :
    (prepend s 6001064 722072 i z j).getWord32 (ptr32 722072 k) =
      if k = z then BitVec.ofNat 32 i else s.getWord32 (ptr32 722072 k) := by
  unfold prepend
  by_cases he : k = z
  · subst k
    rw [if_pos rfl,store32_same]
  · have hh : ptr32 722072 k ≠ ptr32 722072 z := by
      rw [ne_eq,BitVec.toNat_eq,ptr32_nat Pairs.roomHead hk.le,ptr32_nat Pairs.roomHead hz.le]
      omega
    have hn : ptr32 722072 k ≠ ptr32 6001064 i := by
      rw [ne_eq,BitVec.toNat_eq,ptr32_nat Pairs.roomHead hk.le,ptr32_nat Pairs.roomNext hi.le]
      omega
    rw [if_neg he,store32_other _ _ _ _ (seen_ptr_align Pairs.roomHead hz.le)
      (seen_ptr_align Pairs.roomHead hk.le) hh,store32_other _ _ _ _
      (seen_ptr_align Pairs.roomNext hi.le) (seen_ptr_align Pairs.roomHead hk.le) hn]

private theorem prepend_pair_next {s : MachineState} {i z j k : ℕ}
    (hi : i < 160000) (hz : z < 65536) (hk : k < 160000) :
    (prepend s 6001064 722072 i z j).getWord32 (ptr32 6001064 k) =
      if k = i then BitVec.ofNat 32 j else s.getWord32 (ptr32 6001064 k) := by
  unfold prepend
  have hh : ptr32 6001064 k ≠ ptr32 722072 z := by
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat Pairs.roomHead hz.le,ptr32_nat Pairs.roomNext hk.le]
    omega
  rw [store32_other _ _ _ _ (seen_ptr_align Pairs.roomHead hz.le)
    (seen_ptr_align Pairs.roomNext hk.le) hh]
  by_cases he : k = i
  · subst k
    rw [if_pos rfl,store32_same]
  · have hn : ptr32 6001064 k ≠ ptr32 6001064 i := by
      rw [ne_eq,BitVec.toNat_eq,ptr32_nat Pairs.roomNext hk.le,ptr32_nat Pairs.roomNext hi.le]
      omega
    rw [if_neg he,store32_other _ _ _ _ (seen_ptr_align Pairs.roomNext hi.le)
      (seen_ptr_align Pairs.roomNext hk.le) hn]

private theorem created_pair_reads {s v u : MachineState} {p : Word}
    {t lo id : ℕ} {x : Node} (hc : Insert.Created s v u p t lo id x)
    (ht : t < 1024) (hi : id < 160000) {base n k : ℕ} (hr : room32 base n) (hk : k < n)
    (hpre : base+4*n ≤ 1246360 ∨ 6001064 ≤ base)
    (hrow : base+4*n ≤ 1246360 ∨ 1361064 ≤ base)
    (hhead : base+4*n ≤ 984216 ∨ 1246360 ≤ base)
    (hnext : base+4*n ≤ 6641064 ∨ 7281064 ≤ base) :
    u.getWord32 (ptr32 base k) = v.getWord32 (ptr32 base k) := by
  obtain ⟨a,is,_,ha,_,_,_,hm⟩ := hc.effect
  have hi' : a.hi < 160000 := by rw [ha];exact hi
  let w := prePublish v a is
  let z := Seen.hash a.x t
  have hz : z < 65536 := Seen.hash_lt a.x t
  have hu : u.mem = (Seen.publish w t a.hi z (headId is)).mem := hm
  have hs : Stable v w 1246360 6001064 := prePublish_stable hi'
  have hrow' : alignToDword (ptr32 base k) ≠ rowAddr t 7 := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat hr hk.le,row_nat ht (by decide)]
    have := hr.1
    omega
  have hhead' : ptr32 base k ≠ ptr32 984216 z := by
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat hr hk.le,ptr32_nat Seen.roomHead hz.le]
    omega
  have hnext' : ptr32 base k ≠ ptr32 6641064 a.hi := by
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat hr hk.le,ptr32_nat Seen.roomNext hi'.le]
    omega
  have hread : ∀ (s : MachineState) (x : Word),
      (s.setMem (rowAddr t 7) x).getWord32 (ptr32 base k) = s.getWord32 (ptr32 base k) := by
    intro s x
    rw [MachineState.getWord32,MachineState.getMem_setMem_ne hrow']
    rfl
  rw [show u.getWord32 (ptr32 base k) = (Seen.publish w t a.hi z (headId is)).getWord32 (ptr32 base k) from
      by simp only [MachineState.getWord32,MachineState.getMem,hu],
    Seen.publish,hread,prepend,store32_other _ _ _ _
    (seen_ptr_align Seen.roomHead hz.le) (seen_ptr_align hr hk.le) hhead',
    store32_other _ _ _ _ (seen_ptr_align Seen.roomNext hi'.le) (seen_ptr_align hr hk.le) hnext',
    hs.read32 hr hk hpre]

private theorem created_pair_child {s v u : MachineState} {p : Word}
    {t lo id : ℕ} {x : Node} (hc : Insert.Created s v u p t lo id x)
    (ht : t < 1024) (hi : id < 160000) (side : Bool) :
    u.getWord32 (childPtr id side) = (if side then v.getReg .x14 else v.getReg .x15).truncate 32 := by
  obtain ⟨a,is,_,ha,_,_,_,hm⟩ := hc.effect
  have hi' : a.hi < 160000 := by rw [ha]; exact hi
  let w := Seen.save v a (v.getReg .x15) (v.getReg .x14)
  have hv0 := child_align hi side
  have hr := row_nat ht (by decide : 7 < 14)
  have hne : alignToDword (childPtr id side) ≠ rowAddr t 7 := by
    rw [ne_eq,BitVec.toNat_eq,hv0,hr]
    omega
  rw [MachineState.getWord32,
    show u.getMem (alignToDword (childPtr id side)) =
      (Seen.install v a t is).getMem (alignToDword (childPtr id side)) from congrFun hm _,
    Seen.install,post_row_value hi' (by omega) (by omega),if_neg hne]
  change w.getWord32 (childPtr id side) = _
  simpa only [w,Seen.save,ha] using (read_children hi' (Seen.setValue v a) (v.getReg .x15) (v.getReg .x14) side)

private theorem publication_old_child {s u : MachineState} {t id i : ℕ} {x : Node}
    (hp : Publication s u t id x) (ht : t < 1024) (hh : i < 160000) (hne : i ≠ id) :
    ∀ side, Pairs.child u i side = Pairs.child s i side := by
  intro side
  have hv := child_align hh side
  have hr := row_nat ht (by decide : 7 < 14)
  have he : alignToDword (childPtr i side) ≠ rowAddr t 7 := by
    rw [ne_eq,BitVec.toNat_eq,hv,hr]
    omega
  unfold Pairs.child
  rw [MachineState.getWord32,hp.rest _ (by omega) (by omega) he (by omega)]
  rfl

private theorem PairIndex.attach {s u : MachineState} {paired : ℕ → Prop} {id z : ℕ} {ids : List ℕ}
    (h : PairIndex s paired) (hnew : ¬ paired id) (hi : 0 < id ∧ id < 160000)
    (hhead : s.getWord32 (ptr32 722072 z) = BitVec.ofNat 32 (headId ids))
    (hlinks : Links s 6001064 ids) (hvalid : Pairs.valid u id)
    (hold : ∀ i, paired i → Pairs.valid u i)
    (hh : ∀ k < 65536, u.getWord32 (ptr32 722072 k) =
      if k = z then BitVec.ofNat 32 id else s.getWord32 (ptr32 722072 k))
    (hn : ∀ k < 160000, u.getWord32 (ptr32 6001064 k) =
      if k = id then BitVec.ofNat 32 (headId ids) else s.getWord32 (ptr32 6001064 k)) :
    PairIndex u (fun i => paired i ∨ i = id) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    obtain ⟨ks,hkhead,hkl,hkn,hkused⟩ := h.links k hk
    have hf : id ∉ ks := fun hm => hnew (hkused id hm)
    have hl : Links u 6001064 ks := links_readback hkl (fun i hm hi => by
      rw [hn i hi,if_neg (fun (he : i = id) => hf (he ▸ hm))])
    by_cases he : k = z
    · subst k
      have hk' := Insert.chains_unique hlinks hkl (hhead.symm.trans hkhead)
      refine ⟨id :: ks,(hh _ hk).trans (if_pos rfl),⟨hi.1,hi.2,?_,hl⟩,
        List.nodup_cons.mpr ⟨hf,hkn⟩,?_⟩
      · rw [hn id hi.2,if_pos rfl,hk']
      · intro i hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inr rfl
        · exact Or.inl (hkused i hm)
    · exact ⟨ks,(hh k hk).trans ((if_neg he).trans hkhead),hl,hkn,fun i hm => Or.inl (hkused i hm)⟩
  · intro i hi'
    rcases hi' with hh' | rfl
    · exact h.bounded i hh'
    · exact hi
  · intro i hi'
    rcases hi' with hh' | rfl
    · exact hold i hh'
    · exact hvalid

theorem PairIndex.miss {s u : MachineState} {p : Word} {a : Init.Args}
    {q : Pairs.Params} {is : List ℕ} {x : Node} {paired : ℕ → Prop}
    (h : PairIndex s paired) (ht : a.t < 1024) (hp : 7281064 ≤ p.toNat)
    (hi : 0 < q.hi ∧ q.hi < 160000) (hf : ¬ paired q.hi)
    (hl : (s.getReg .x11).toNat < 160000) (hr : (s.getReg .x12).toNat < 160000)
    (hh : s.getWord32 (ptr32 722072 (Pairs.hash q a.t)) = BitVec.ofNat 32 (headId is))
    (hlinks : Links s 6001064 is) (hm : Insert.MissResult s p a q is u x) :
    PairIndex u (fun i => paired i ∨ i = q.hi) := by
  obtain ⟨m,n,hm,hbind,hleft,hright,⟨v,hhash,hcreated⟩⟩ := hm
  let z := Pairs.hash q a.t
  have hz : z < 65536 := Pairs.hash_lt _ _
  have hms := h.stack hm (by omega)
  have hhead : m.getWord32 (ptr32 722072 z) = BitVec.ofNat 32 (headId is) :=
    (hm.read32 Pairs.roomHead hz (Or.inl (by omega))).trans hh
  have hls : Links m 6001064 is := hm.links Pairs.roomNext (Or.inl (by omega)) hlinks
  have hnew : Pairs.valid u q.hi := by
    intro side
    have hva : v.getReg .x14 = s.getReg .x12 := (hhash.regs .x14 (by decide)).trans hright
    have hvb : v.getReg .x15 = s.getReg .x11 := (hhash.regs .x15 (by decide)).trans hleft
    unfold Pairs.child
    rw [created_pair_child hcreated ht hi.2,hva,hvb,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
    split
    · exact (Nat.mod_le _ _).trans_lt hr
    · exact (Nat.mod_le _ _).trans_lt hl
  refine hms.attach hf hi hhead hls hnew ?_ ?_ ?_
  · intro i hi'
    have hb := (hms.bounded i hi').2
    have hne : i ≠ q.hi := fun he => hf (he ▸ hi')
    intro side
    have haddr := child_align hb side
    have hchild : Pairs.child n i side = Pairs.child m i side := by
      unfold Pairs.child
      rw [MachineState.getWord32,bind_region hi.2 hz hbind _ (by omega) (by omega)]
      rfl
    have hpost := completed_publication ⟨v,hhash,hcreated⟩ ht hi.2 hp
    rw [publication_old_child hpost ht hb hne,hchild]
    exact hms.valid i hi' side
  · intro k hk
    rw [created_pair_reads hcreated ht hi.2 Pairs.roomHead hk (by decide) (by decide) (by decide) (by decide),
      hhash.mem.read32 Pairs.roomHead hk (Or.inl (by omega)),
      show n.getWord32 (ptr32 722072 k) = (prepend m 6001064 722072 q.hi z (headId is)).getWord32
        (ptr32 722072 k) from by simp only [MachineState.getWord32,MachineState.getMem,hbind,z],
      prepend_pair_head hi.2 hz hk]
  · intro k hk
    rw [created_pair_reads hcreated ht hi.2 Pairs.roomNext hk (by decide) (by decide) (by decide) (by decide),
      hhash.mem.read32 Pairs.roomNext hk (Or.inl (by omega)),
      show n.getWord32 (ptr32 6001064 k) = (prepend m 6001064 722072 q.hi z (headId is)).getWord32
        (ptr32 6001064 k) from by simp only [MachineState.getWord32,MachineState.getMem,hbind,z],
      prepend_pair_next hi.2 hz hk]


theorem PairIndex.tip_return {s u : MachineState} {p : Word} {a : Init.Args} {vs : List Node}
    {paired : ℕ → Prop} {lo fee d r : ℕ} {z : Option VT × St}
    (h : PairIndex s paired) (hp : ChildStack p)
    (ht : a.t < 1024) (hi : lo+vs.length < 160000) (hf : ¬ paired (lo+vs.length))
    (he : Insert.TipEffect s (insertStack p) a vs lo fee d u z r) :
    PairIndex u paired := by
  have hlo := hp.low
  by_cases hb : vs.length < 12
  · obtain ⟨w,x,⟨v,hsv,hpost,_⟩,huw,_⟩ := if_pos hb ▸ he.2
    obtain ⟨m,hvm,_,_,⟨v',hhash,hcreated⟩⟩ := hpost
    have h := (((h.stack hsv (by omega)).stack hvm (by omega)).stack hhash.mem (by omega))
    refine (h.move ?_ ?_ ?_).memEq huw
    · intro z hz
      exact created_pair_reads hcreated ht hi Pairs.roomHead hz (by decide) (by decide) (by decide) (by decide)
    · intro i hi'
      exact created_pair_reads hcreated ht hi Pairs.roomNext hi' (by decide) (by decide) (by decide) (by decide)
    · intro i hi' side
      exact publication_old_child (created_publication hcreated ht hi) ht (h.bounded i hi').2
        (fun hn => hf (hn ▸ hi')) side
  · exact h.memEq (if_neg hb ▸ he.2).1

theorem PairIndex.join_return {s u : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {owner : ℕ → ℕ} {paired : ℕ → Prop} {lo d r : ℕ}
    {pick : Pick} {F : Insert.FillEffect} {z : Option VT × St}
    (h : PairIndex s paired) (hp : ChildStack p)
    (ht : a.t < 1024) (hi : 0 < lo+j.es.length ∧ lo+j.es.length < 160000)
    (ho : owner (lo+j.es.length) = a.t) (ha : 0 < a.t) (hnew : ¬ paired (lo+j.es.length))
    (he : Insert.JoinEffect s (insertStack p) a j lo d pick F u z r)
    (hf : ∀ v b r, F v b r → ∃ now : ℕ → Prop,
      PairIndex v now ∧ FillSeenDelta owner a.t paired now) :
    ∃ after : ℕ → Prop, PairIndex u after ∧ SeenDelta owner a.t paired after := by
  have hlo := hp.low
  by_cases hb : j.es.length < j.n
  · rcases if_pos hb ▸ he.2 with ⟨v,b,hF,_,hmem,_⟩ | ⟨w,b,x,hc,huw,_⟩
    · obtain ⟨now,hnow,hext⟩ := hf v b _ hF
      exact ⟨now,hnow.memEq hmem,hext.node⟩
    · obtain ⟨v,v',h,d,head,tail,fee,q,is,_,_,hF,ready,hargs,hvv',hw,_,_⟩ := hc
      obtain ⟨now,hnow,hext⟩ := hf v (true,h) d hF
      have hq : 0 < q.hi ∧ q.hi < 160000 := ready.upper.symm ▸ hi
      have hq' : ¬now q.hi := ready.upper.symm ▸ hext.fresh ha ho hnew
      have hl : (v'.getReg .x11).toNat < 160000 := by
        rw [hargs.left,word,BitVec.toNat_ofNat]
        exact (Nat.mod_le _ _).trans_lt ready.left
      have hr : (v'.getReg .x12).toNat < 160000 := by
        rw [hargs.right,word,BitVec.toNat_ofNat]
        exact (Nat.mod_le _ _).trans_lt ready.right
      have hhead : v'.getWord32 (ptr32 722072 (Pairs.hash q a.t)) = BitVec.ofNat 32 (headId is) := by
        simpa only [MachineState.getWord32,MachineState.getMem,hvv'] using ready.head
      have hlinks : Links v' 6001064 is := links_readback ready.links (fun i _ _ => by
        simp only [MachineState.getWord32,MachineState.getMem,hvv'])
      have hh := (hnow.memEq hvv').miss ht hlo hq hq' hl hr hhead hlinks hw
      rw [ready.upper] at hh
      exact ⟨(fun i => now i ∨ i = lo+j.es.length),hh.memEq huw,hext.node.trans (SeenDelta.allocate ho)⟩
  · have hm : u.mem = s.mem := (if_neg hb ▸ he.2).1
    exact ⟨paired,h.memEq hm,SeenDelta.refl owner a.t paired⟩


structure TableMarks where
  seen : ℕ → Prop
  pairs : ℕ → Prop

structure Tables (s : MachineState) (owner : ℕ → ℕ) (marks : TableMarks) : Prop where
  seen : SeenPartition s owner marks.seen
  pairs : PairIndex s marks.pairs

structure TableDelta (owner : ℕ → ℕ) (t : ℕ) (pre post : TableMarks) : Prop where
  seen : SeenDelta owner t pre.seen post.seen
  pairs : SeenDelta owner t pre.pairs post.pairs

structure TableFillDelta (owner : ℕ → ℕ) (t : ℕ) (pre post : TableMarks) : Prop where
  seen : FillSeenDelta owner t pre.seen post.seen
  pairs : FillSeenDelta owner t pre.pairs post.pairs

theorem TableFillDelta.refl (owner : ℕ → ℕ) (t : ℕ) (marks : TableMarks) :
    TableFillDelta owner t marks marks :=
  ⟨FillSeenDelta.refl owner t marks.seen,FillSeenDelta.refl owner t marks.pairs⟩

theorem TableFillDelta.trans {owner : ℕ → ℕ} {t : ℕ} {a b c : TableMarks}
    (h : TableFillDelta owner t a b) (g : TableFillDelta owner t b c) : TableFillDelta owner t a c :=
  ⟨h.seen.trans g.seen,h.pairs.trans g.pairs⟩

theorem TableDelta.selected {owner : ℕ → ℕ} {t : ℕ} {h : Half} {a b : TableMarks}
    (hd : TableDelta owner (Queue.selected t h) a b) : TableFillDelta owner t a b :=
  ⟨FillSeenDelta.selected hd.seen,FillSeenDelta.selected hd.pairs⟩

theorem Tables.initial {s : MachineState} (h : EmptyTables s) (owner : ℕ → ℕ) :
    Tables s owner ⟨(fun _ => False),(fun _ => False)⟩ :=
  ⟨SeenPartition.initial h owner,PairIndex.initial h⟩

theorem Tables.cursor {s u : MachineState} {owner : ℕ → ℕ} {marks : TableMarks} {t : ℕ}
    (h : Tables s owner marks) (ht : t < 1024) (hm : Fill.CursorStable s u t) :
    Tables u owner marks :=
  ⟨h.seen.cursor ht hm,h.pairs.cursor ht hm⟩

theorem Tables.memEq {s u : MachineState} {owner : ℕ → ℕ} {marks : TableMarks}
    (h : Tables s owner marks) (hm : u.mem = s.mem) : Tables u owner marks :=
  ⟨h.seen.memEq hm,h.pairs.memEq hm⟩

theorem Tables.enqueue {s : MachineState} {owner : ℕ → ℕ} {marks : TableMarks}
    {t id b opp : ℕ} (h : Tables s owner marks)
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b) :
    Tables (Fill.enqueue s t id b opp) owner marks :=
  ⟨h.seen.enqueue ht hi hb hTail,h.pairs.enqueue ht hi hb hTail⟩

/-- The two global tables extend only through the selected recursive child.
The local queue operations carry the actual tables unchanged. -/
def TableChild {W : Type} {entry : MachineState} {p : Word} {t b : ℕ} {pick : Pick}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative W entry p t b pick nl nr) (owner : ℕ → ℕ) : Prop :=
  ∀ (w : W) (marks : TableMarks) n h s u d, D.state w (n+1) h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    Tables u owner marks → D.bound w (n+1) h ≤ d+23*D.scanBound (n+1) h+7 →
    Reserves keygenImage u (request nl nr h) d (fun v z r =>
      ∃ w' now, D.reply w' n h z v r ∧ Tables v owner now ∧
        TableDelta owner (Queue.selected t h) marks now ∧ ∃ id, Delivery entry v p t id h z)

def NativeRelative.with_tables {W : Type} {entry : MachineState} {p : Word} {t b : ℕ} {pick : Pick}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative W entry p t b pick nl nr) (owner : ℕ → ℕ) (child : TableChild D owner)
    (initial : TableMarks) :
    NativeRelative (W × TableMarks) entry p t b pick nl nr where
  tree := D.tree
  state w n h s := D.state w.1 n h s ∧ Tables s owner w.2 ∧ TableFillDelta owner t initial w.2
  reply w n h a s r := D.reply w.1 n h a s r ∧ Tables s owner w.2 ∧ TableFillDelta owner t initial w.2
  final w a s r := D.final w.1 a s r ∧ Tables s owner w.2 ∧ TableFillDelta owner t initial w.2
  bound w := D.bound w.1
  scanBound := D.scanBound
  view := fun w n h s hs => D.view w.1 n h s hs.1
  dispatchEnough := fun w n h s hs he => D.dispatchEnough w.1 n h s hs.1 he
  child := by
    intro w n h s u d hs he hc hm hd
    have ht : t < 1024 := by have := D.tree; omega
    refine (child w.1 w.2 n h s u d hs.1 he hc hm (hs.2.1.cursor ht hm) hd).spend le_rfl ?_
    rintro v z r ⟨w',now,hreply,hnow,hdelta,id,hdel⟩
    exact ⟨r,⟨(w',now),⟨hreply,hnow,hs.2.2.trans hdelta.selected⟩,id,hdel⟩,le_rfl⟩
  noChild := fun w h s u hs he hc hm => D.noChild w.1 h s u hs.1 he hc hm
  onFound := by
    intro w n h s u x ids y ys hs he hb hm hr hc hcur
    obtain ⟨r,hf,hd⟩ := D.onFound w.1 n h s u x ids y ys hs.1 he hb hm hr hc hcur
    exact ⟨r,⟨hf,hs.2.1.cursor (by have := D.tree;omega) hc,hs.2.2⟩,hd⟩
  onZero := by
    intro w h s u hs he hr hm
    obtain ⟨w',r,hf,hd⟩ := D.onZero w.1 h s u hs.1 he hr hm
    exact ⟨(w',w.2),r,⟨hf,hs.2.1.cursor (by have := D.tree;omega) hm,hs.2.2⟩,hd⟩
  onReject := by
    intro w n h a s u d hs hdel hret hm
    obtain ⟨r,hf,hd⟩ := D.onReject w.1 n h a s u d hs.1 hdel hret hm
    exact ⟨r,⟨hf,hs.2.1.memEq hm,hs.2.2⟩,hd⟩
  onAppend := by
    intro w n h x a s u id d hs hdel hpc hpos hctl hp hm
    obtain ⟨hf,hd⟩ := D.onAppend w.1 n h x a s u id d hs.1 hdel hpc hpos hctl hp hm
    have hn : id ≠ 0 := by intro he; have := hdel.zero.mp he; cases this
    have ht : t < 1024 := by have := D.tree;omega
    have hs' := hs.2.1.enqueue (opp:=bucketThere s t id h) ht hdel.limit (hdel.own hn) (hdel.tail hn)
    exact ⟨⟨hf,hs'.memEq hm,hs.2.2⟩,hd⟩

theorem native_with_tables {W : Type} {entry s : MachineState} {p : Word}
    {t b n : ℕ} {h : Half} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative W entry p t b pick nl nr) (owner : ℕ → ℕ) (child : TableChild D owner)
    {w : W} {marks : TableMarks} (hs : D.state w n h s) (hm : Tables s owner marks) :
    Reserves keygenImage s (fillM b nl nr n h) (D.bound w n h) (fun u z r =>
      ∃ w' now, D.final w' z u r ∧ Tables u owner now ∧ TableFillDelta owner t marks now ∧
        Returned entry u (packFill pick z) ∧ PairBound (packFill pick z)) := by
  have hr := native_relative (NativeRelative.with_tables D owner child marks) (w:=(w,marks))
    ⟨hs,hm,TableFillDelta.refl owner t marks⟩
  refine hr.spend le_rfl ?_
  rintro u z r ⟨⟨w',now⟩,⟨hf,htables,hdelta⟩,hret,hb⟩
  exact ⟨r,⟨w',now,hf,htables,hdelta,hret,hb⟩,le_rfl⟩


theorem tip_child_tables {entry s : MachineState} {p : Word} {t lo fee d : ℕ}
    {h : Half} {a : Init.Args} {xs : List Leaf} {vs : List Node} {owner : ℕ → ℕ} {marks : TableMarks}
    {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : TipMemory s a xs vs lo fee) (hc : Queue.Called entry s p t h)
    (ht : a.t = Queue.selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : vs.length < 12 → fee+323 ≤ d)
    (htables : Tables s owner marks) (ho : owner (lo+vs.length) = a.t)
    (hnew : ¬marks.seen (lo+vs.length)) (hnew' : ¬marks.pairs (lo+vs.length))
    (hout : ∀ u z r, Insert.TipEffect s (insertStack p) a vs lo fee d u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+vs.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) (.tip 12) a.k a.i (.tip vs)) d
      (fun u z r => P u z r ∧ ∃ now,
        Tables u owner now ∧ TableDelta owner (Queue.selected t h) marks now ∧
          ∃ id, Delivery entry u p t id h z) := by
  let now : TableMarks := ⟨(fun i => marks.seen i ∨ vs.length < 12 ∧ i = lo+vs.length),marks.pairs⟩
  have ha := Init.Args.tree hm.ok
  have hrun := tip_child (P:=fun u z r => P u z r ∧ Tables u owner now)
    hm hc ht hp htree hlo hd he (fun u z r h => by
      obtain ⟨hP,hb⟩ := hout u z r h
      exact ⟨⟨hP,htables.seen.tip_return hp ha ⟨by omega,hm.limit⟩ ho hnew h,
        htables.pairs.tip_return hp ha hm.limit hnew' h⟩,hb⟩)
  refine hrun.spend le_rfl ?_
  rintro u z r ⟨⟨hP,hv⟩,id,hdel⟩
  have hdelta : TableDelta owner (Queue.selected t h) marks now :=
    ⟨ht ▸ SeenDelta.tip ho,SeenDelta.refl _ _ _⟩
  exact ⟨r,⟨hP,now,hv,hdelta,id,hdel⟩,le_rfl⟩

theorem join_child_tables {entry s : MachineState} {p : Word} {t lo d : ℕ}
    {h : Half} {a : Init.Args} {j : Insert.Join} {xs : List Leaf} {pick : Pick} {F : Insert.FillEffect}
    {owner : ℕ → ℕ} {marks : TableMarks} {P : MachineState → Option VT × St → ℕ → Prop}
    (hm : JoinMemory s a j lo) (hc : Queue.Called entry s p t h)
    (ht : a.t = Queue.selected t h) (hp : ChildStack p) (htree : t < 512) (hlo : 0 < lo)
    (hd : 11 ≤ d) (he : j.es.length < j.n → 19 ≤ d)
    (plan : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
      Nonempty (JoinFillPlan u (cell (insertStack p) 20) a j lo (d-19) xs pick F))
    (htables : Tables s owner marks) (ho : owner (lo+j.es.length) = a.t)
    (hnew : ¬ marks.seen (lo+j.es.length)) (hnew' : ¬ marks.pairs (lo+j.es.length))
    (hfill : ∀ v z r, F v z r → ∃ now, Tables v owner now ∧ TableFillDelta owner a.t marks now)
    (hout : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
      P u z r ∧ (z.1.isSome → BucketAccess u t (lo+j.es.length) h)) :
    Reserves keygenImage s (nextM (ctx xs) j.tree a.k a.i (Insert.joined j.es j.h)) d
      (fun u z r => P u z r ∧ ∃ now,
        Tables u owner now ∧ TableDelta owner (Queue.selected t h) marks now ∧
          ∃ id, Delivery entry u p t id h z) := by
  have ha := Init.ok_iff.mp hm.ok
  have hb := Init.Args.tree hm.ok
  have hlim : 0 < lo+j.es.length ∧ lo+j.es.length < 160000 := ⟨by omega,hm.limit⟩
  have hrun := join_child_seen
    (P:=fun u z r => P u z r ∧ ∃ now, PairIndex u now ∧ SeenDelta owner a.t marks.pairs now)
    hm hc ht hp htree hlo hd he plan htables.seen ho hnew
    (fun v z r h => by
      obtain ⟨now,hl,hd⟩ := hfill v z r h
      exact ⟨now.seen,hl.seen,hd.seen⟩)
    (fun u z r h => by
      obtain ⟨hP,hb'⟩ := hout u z r h
      exact ⟨⟨hP,htables.pairs.join_return hp hb hlim ho (by omega) hnew' h
        (fun v z r h => by
          obtain ⟨now,htables,hdelta⟩ := hfill v z r h
          exact ⟨now.pairs,htables.pairs,hdelta.pairs⟩)⟩,hb'⟩)
  refine hrun.spend le_rfl ?_
  rintro u z r ⟨⟨hP,np,hpair,hdp⟩,ns,hseen,hds,id,hdel⟩
  exact ⟨r,⟨hP,⟨ns,np⟩,⟨hseen,hpair⟩,⟨hds,ht ▸ hdp⟩,id,hdel⟩,le_rfl⟩


/-- A traversal world can carry the caller's storage invariant together with
the ideal state and the remaining reserve. The concrete table state is
threaded by the recursive proof itself. -/
structure RecursiveState where
  W : Type
  pre : Tr → Init.Args → W → St → MachineState → ℕ → Prop
  post : Tr → Init.Args → W → W → St → MachineState → (Option VT × St) → MachineState → ℕ → Prop

def RecursiveNext (M : RecursiveState) (xs : List Leaf) (owner : ℕ → ℕ)
    (tr : Tr) (a : Init.Args) : Prop :=
  ∀ {entry s : MachineState} {p : Word} {t d : ℕ} {h : Half} {st : St} {w : M.W} {marks : TableMarks},
    M.pre tr a w st s d → Called entry s p t h → a.t = Queue.selected t h →
    ChildStack p → t < 512 → Tables s owner marks →
    Reserves keygenImage s (nextM (ctx xs) tr a.k a.i st) d (fun u z r =>
      ∃ w' now, M.post tr a w w' st s z u r ∧ Tables u owner now ∧
        TableDelta owner (Queue.selected t h) marks now ∧ ∃ id, Delivery entry u p t id h z)

structure TipInvocation (M : RecursiveState) (xs : List Leaf) (owner : ℕ → ℕ)
    (s : MachineState) (p : Word) (a : Init.Args) (w : M.W) (st : St)
    (d t : ℕ) (h : Half) (marks : TableMarks) where
  vs : List Node
  lo : ℕ
  fee : ℕ
  state : st = .tip vs
  memory : TipMemory s a xs vs lo fee
  positive : 0 < lo
  room : 11 ≤ d
  budget : vs.length < 12 → fee+323 ≤ d
  belongs : owner (lo+vs.length) = a.t
  newSeen : ¬ marks.seen (lo+vs.length)
  newPair : ¬ marks.pairs (lo+vs.length)
  finish : ∀ u z r, Insert.TipEffect s (insertStack p) a vs lo fee d u z r →
    (∃ w', M.post (.tip 12) a w w' st s z u r) ∧
      (z.1.isSome → BucketAccess u t (lo+vs.length) h)

structure JoinInvocation (M : RecursiveState) (xs : List Leaf) (owner : ℕ → ℕ)
    (s : MachineState) (p : Word) (tr : Tr) (a : Init.Args) (w : M.W)
    (st : St) (d t : ℕ) (h : Half) (marks : TableMarks) where
  j : Insert.Join
  lo : ℕ
  pick : Pick
  F : Insert.FillEffect
  shape : j.tree = tr
  state : st = Insert.joined j.es j.h
  memory : JoinMemory s a j lo
  positive : 0 < lo
  room : 11 ≤ d
  budget : j.es.length < j.n → 19 ≤ d
  belongs : owner (lo+j.es.length) = a.t
  newSeen : ¬ marks.seen (lo+j.es.length)
  newPair : ¬ marks.pairs (lo+j.es.length)
  fill : j.es.length < j.n → ∀ u, More.FillEntry s u (cell (insertStack p) 20) a.t →
    Nonempty (JoinFillPlan u (cell (insertStack p) 20) a j lo (d-19) xs pick F)
  indexes : ∀ v z r, F v z r →
    ∃ now, Tables v owner now ∧ TableFillDelta owner a.t marks now
  finish : ∀ u z r, Insert.JoinEffect s (insertStack p) a j lo d pick F u z r →
    (∃ w', M.post tr a w w' st s z u r) ∧
      (z.1.isSome → BucketAccess u t (lo+j.es.length) h)

/-- Induct on the checked tree layout. A join assembles its local queue
plan from the two recursive child contracts and the local storage world. -/
theorem recursive_next (M : RecursiveState) (xs : List Leaf) (owner : ℕ → ℕ)
    (tip : ∀ s p a w st d t h marks, Init.layout (.tip 12) a = true →
      M.pre (.tip 12) a w st s d → a.t = Queue.selected t h →
      Tables s owner marks → Nonempty (TipInvocation M xs owner s p a w st d t h marks))
    (join : ∀ s p b n l r a w st d t h marks, Init.layout (.join b n l r) a = true →
      M.pre (.join b n l r) a w st s d → a.t = Queue.selected t h →
      Tables s owner marks →
      RecursiveNext M xs owner l (Init.left a b) → RecursiveNext M xs owner r (Init.right a b l) →
      Nonempty (JoinInvocation M xs owner s p (.join b n l r) a w st d t h marks))
    {tr : Tr} {a : Init.Args} (ha : Init.layout tr a = true) :
    RecursiveNext M xs owner tr a := by
  induction tr generalizing a with
  | tip n =>
    have hn := (Init.layout_tip.mp ha).2.2.1
    subst n
    intro entry s p t d h st w marks hp hc ht hstk htree htables
    obtain ⟨A⟩ := tip s p a w st d t h marks ha hp ht htables
    have hrun := tip_child_tables A.memory hc ht hstk htree A.positive A.room A.budget htables
      A.belongs A.newSeen A.newPair A.finish
    rw [← A.state] at hrun
    refine hrun.spend le_rfl ?_
    rintro u z r ⟨⟨w',hpost⟩,now,hT,hD,id,hdel⟩
    exact ⟨r,⟨w',now,hpost,hT,hD,id,hdel⟩,le_rfl⟩
  | join b n l r ihl ihr =>
    obtain ⟨_,_,_,_,hleft,hright⟩ := Init.layout_join.mp ha
    intro entry s p t d h st w marks hp hc ht hstk htree htables
    obtain ⟨A⟩ := join s p b n l r a w st d t h marks ha hp ht htables (ihl hleft) (ihr hright)
    have hrun := join_child_tables A.memory hc ht hstk htree A.positive A.room A.budget A.fill
      htables A.belongs A.newSeen A.newPair A.indexes A.finish
    rw [A.shape,← A.state] at hrun
    exact hrun.spend le_rfl (fun u z r ⟨⟨w',hpost⟩,now,hT,hD,id,hdel⟩ =>
      ⟨r,⟨w',now,hpost,hT,hD,id,hdel⟩,le_rfl⟩)


structure RecordRange where
  tree : ℕ
  first : ℕ
  size : ℕ
  deriving DecidableEq

def RecordRange.last (r : RecordRange) := r.first+r.size

def RecordRange.Has (r : RecordRange) (i : ℕ) := r.first ≤ i ∧ i < r.last

instance (r : RecordRange) (i : ℕ) : Decidable (r.Has i) :=
  inferInstanceAs (Decidable (r.first ≤ i ∧ i < r.last))

def ownRange (tr : Tr) (a : Init.Args) : RecordRange :=
  ⟨a.t,Init.before tr a,2*tr.cap⟩

/-- Register the disjoint value intervals in the order of initialization.
The root does not reserve an insertion interval. -/
def recordRanges : Tr → Init.Args → List RecordRange
  | .tip n,a => if a.t = 1 then [] else [ownRange (.tip n) a]
  | .join b n l r,a =>
    (recordRanges l (Init.left a b) ++ recordRanges r (Init.right a b l)) ++
      if a.t = 1 then [] else [ownRange (.join b n l r) a]

private theorem range_last (tr : Tr) (a : Init.Args) :
    (ownRange tr a).last = a.tid+Init.values tr := by
  cases tr <;> simp only [ownRange,RecordRange.last,Init.before,Init.values,Tr.cap] <;> omega

private theorem range_first_tip (n : ℕ) (a : Init.Args) :
    (ownRange (.tip n) a).first = a.tid := by
  simp [ownRange,Init.before,Tr.cap,Init.values]

private theorem range_first_join (b n : ℕ) (l r : Tr) (a : Init.Args) :
    (ownRange (.join b n l r) a).first = a.tid+Init.values l+Init.values r := by
  simp only [ownRange,Init.before,Init.values,Tr.cap]
  omega

theorem record_range_bounds {tr : Tr} {a : Init.Args} {r : RecordRange}
    (h : r ∈ recordRanges tr a) : a.tid ≤ r.first ∧ r.last ≤ a.tid+Init.values tr := by
  induction tr generalizing a with
  | tip n =>
    unfold recordRanges at h
    split at h
    · cases h
    · obtain rfl := List.mem_singleton.mp h
      rw [range_first_tip,range_last]
      exact ⟨le_rfl,le_rfl⟩
  | join b n l r' ihl ihr =>
    rw [recordRanges,List.mem_append,List.mem_append] at h
    rcases h with (hl | hr) | hx
    · have h' := ihl hl
      simp only [Init.left] at h'
      exact ⟨h'.1,by unfold Init.values;omega⟩
    · have h' := ihr hr
      simp only [Init.right] at h'
      exact ⟨by omega,by unfold Init.values;omega⟩
    · split at hx
      · cases hx
      · obtain rfl := List.mem_singleton.mp hx
        rw [range_first_join,range_last]
        exact ⟨by omega,le_rfl⟩

theorem record_range_order (tr : Tr) (a : Init.Args) :
    (recordRanges tr a).Pairwise (fun x y => x.last ≤ y.first) := by
  induction tr generalizing a with
  | tip n => unfold recordRanges; split <;> simp
  | join b n l r ihl ihr =>
    rw [recordRanges,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ihl _,ihr _,?_⟩,?_,?_⟩
    · intro x hx y hy
      have hx' := record_range_bounds hx
      have hy' := record_range_bounds hy
      simp only [Init.left,Init.right] at hx' hy'
      omega
    · split <;> simp
    · intro x hx y hy
      split at hy
      · cases hy
      · obtain rfl := List.mem_singleton.mp hy
        rw [range_first_join]
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have hx' := record_range_bounds hx
          simp only [Init.left] at hx'
          omega
        · have hx' := record_range_bounds hx
          simp only [Init.right] at hx'
          omega

private theorem range_unique {rs : List RecordRange} {i : ℕ} {r s : RecordRange}
    (hs : rs.Pairwise (fun x y => x.last ≤ y.first))
    (hr : r ∈ rs) (hs' : s ∈ rs) (hi : r.Has i) (hj : s.Has i) : r = s := by
  induction rs with
  | nil => cases hr
  | cons v rs ih =>
    obtain ⟨hall,ht⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hr with rfl | hrt
    · rcases List.mem_cons.mp hs' with rfl | hm
      · rfl
      · have hle := hall s hm
        exact False.elim (Nat.not_lt.mpr (hle.trans hj.1) hi.2)
    · rcases List.mem_cons.mp hs' with rfl | hm
      · have hle := hall r hrt
        exact False.elim (Nat.not_lt.mpr (hle.trans hi.1) hj.2)
      · exact ih ht hrt hm

def recordOwner (tr : Tr) (a : Init.Args) (i : ℕ) : ℕ :=
  ((recordRanges tr a).find? (fun r => decide (r.Has i))).elim 0 RecordRange.tree

theorem record_owner_at {tr : Tr} {a : Init.Args} {r : RecordRange} {i : ℕ}
    (hr : r ∈ recordRanges tr a) (hi : r.Has i) :
    recordOwner tr a i = r.tree := by
  have he : ((recordRanges tr a).find? (fun r => decide (r.Has i))).isSome :=
    List.find?_isSome.mpr ⟨r,hr,decide_eq_true hi⟩
  unfold recordOwner
  cases hf : (recordRanges tr a).find? (fun r => decide (r.Has i)) with
  | none => simp [hf] at he
  | some s =>
    have hmem := List.mem_of_find?_eq_some hf
    have hfind : s.Has i := of_decide_eq_true (List.find?_some (p:=fun r : RecordRange => decide (r.Has i)) hf)
    exact congrArg RecordRange.tree (range_unique (record_range_order tr a) hmem hr hfind hi)

def RecordsUsed (tr : Tr) (a : Init.Args) (counts : RecordRange → ℕ) (i : ℕ) : Prop :=
  ∃ r ∈ recordRanges tr a, r.Has i ∧ i < r.first+counts r

theorem records_fresh {tr : Tr} {a : Init.Args} {r : RecordRange} {counts : RecordRange → ℕ}
    (hr : r ∈ recordRanges tr a) (hn : counts r < r.size) :
    ¬ RecordsUsed tr a counts (r.first+counts r) := by
  rintro ⟨s,hs,hm,hlt⟩
  have hh : r.Has (r.first+counts r) := ⟨by omega,by unfold RecordRange.last;omega⟩
  obtain rfl := range_unique (record_range_order tr a) hr hs hh hm
  exact Nat.lt_irrefl _ hlt

theorem records_allocated {tr : Tr} {a : Init.Args} {r : RecordRange} {counts : RecordRange → ℕ}
    (hr : r ∈ recordRanges tr a) (hn : counts r < r.size) (i : ℕ) :
    RecordsUsed tr a (fun s => if s = r then counts s+1 else counts s) i ↔
      RecordsUsed tr a counts i ∨ i = r.first+counts r := by
  constructor
  · rintro ⟨s,hs,hm,hlt⟩
    dsimp only at hlt
    by_cases he : s = r
    · subst s
      rw [if_pos rfl] at hlt
      by_cases hj : i < r.first+counts r
      · exact Or.inl ⟨r,hr,hm,hj⟩
      · exact Or.inr (by omega)
    · rw [if_neg he] at hlt
      exact Or.inl ⟨s,hs,hm,hlt⟩
  · rintro (⟨s,hs,hm,hlt⟩ | rfl)
    · refine ⟨s,hs,hm,?_⟩
      dsimp only
      split <;> omega
    · refine ⟨r,hr,⟨by omega,by unfold RecordRange.last;omega⟩,?_⟩
      dsimp only
      rw [if_pos rfl]
      omega


/-- The relative seen charge can use the sizes of the actual allocation
prefix, its local records, and later records. Buckets contain subsets of
those allocations, each record at most once. -/
theorem SeenPartition.duplicates_for_pool {s : MachineState} {owner : ℕ → ℕ} {used : ℕ → Prop}
    {lo hi t count localCount futureCount : ℕ} {pool : List ℕ}
    (h : SeenPartition s owner used) (hl : lo ≤ hi)
    (hc : ∀ i, used i → i ∈ pool) (hp : pool.length ≤ count)
    (hlocal : (pool.filter fun i => decide (lo ≤ i ∧ i < hi)).length ≤ localCount)
    (hfuture : (pool.filter fun i => decide (hi ≤ i)).length ≤ futureCount) :
    Insert.Buckets s t lo hi (Budget.seenCharge count localCount futureCount) := by
  apply h.duplicates hl
  intro ids hnd hm
  have hsub : ids ⊆ pool := by
    intro i hi
    exact hc i (hm i hi)
  have h₁ := (hnd.length_le_of_subset hsub).trans hp
  have h₂ := ((hnd.filter _).length_le_of_subset
    (List.filter_subset (fun i => decide (lo ≤ i ∧ i < hi)) hsub)).trans hlocal
  have h₃ := ((hnd.filter _).length_le_of_subset
    (List.filter_subset (fun i => decide (hi ≤ i)) hsub)).trans hfuture
  unfold Budget.seenCharge
  omega


theorem own_range_mem {tr : Tr} {a : Init.Args} (ht : a.t ≠ 1) :
    ownRange tr a ∈ recordRanges tr a := by
  cases tr <;> simp [recordRanges,ht]

theorem record_range_descendant {tr : Tr} {a : Init.Args} {r : RecordRange}
    (h : r ∈ recordRanges tr a) : Init.Below a.t r.tree := by
  induction tr generalizing a with
  | tip n =>
    unfold recordRanges at h
    split at h
    · cases h
    · obtain rfl := List.mem_singleton.mp h
      exact Init.Below.self a.t
  | join b n l r' ihl ihr =>
    rw [recordRanges,List.mem_append,List.mem_append] at h
    rcases h with (hl | hr) | hx
    · exact (ihl hl).parent (Or.inl rfl)
    · exact (ihr hr).parent (Or.inr rfl)
    · split at hx
      · cases hx
      · obtain rfl := List.mem_singleton.mp hx
        exact Init.Below.self a.t

private theorem record_tree_order (tr : Tr) (a : Init.Args) (ht : 0 < a.t) :
    (recordRanges tr a).Pairwise (fun x y => x.tree ≠ y.tree) := by
  induction tr generalizing a with
  | tip n => unfold recordRanges; split <;> simp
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
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have hx' : Init.Below (2*a.t) x.tree := record_range_descendant hx
          have := hx'.le
          omega
        · have hx' : Init.Below (2*a.t+1) x.tree := record_range_descendant hx
          have := hx'.le
          omega

private theorem record_tree_unique {tr : Tr} {a : Init.Args} {r s : RecordRange}
    (ht : 0 < a.t) (hr : r ∈ recordRanges tr a) (hs : s ∈ recordRanges tr a)
    (he : r.tree = s.tree) : r = s := by
  have hp := record_tree_order tr a ht
  generalize hl : recordRanges tr a = rs at hp hr hs
  clear hl
  induction rs with
  | nil => cases hr
  | cons v rs ih =>
    obtain ⟨hd,hp⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hr with rfl | hrt
    · rcases List.mem_cons.mp hs with rfl | hst
      · rfl
      · exact False.elim (hd s hst he)
    · rcases List.mem_cons.mp hs with rfl | hst
      · exact False.elim (hd r hrt he.symm)
      · exact ih hp hrt hst

/-- The runtime record counts determine exactly which addresses are allocated
in the native layout. Advancing a record increases the set by one address. -/
theorem records_advance_count {tr : Tr} {a : Init.Args} {r : RecordRange} {count : ℕ → ℕ}
    (ht : 0 < a.t) (hr : r ∈ recordRanges tr a) (hn : count r.tree < r.size) (i : ℕ) :
    RecordsUsed tr a (fun s => if s.tree = r.tree then count s.tree+1 else count s.tree) i ↔
      RecordsUsed tr a (fun s => count s.tree) i ∨ i = r.first+count r.tree := by
  have he (s : RecordRange) (hs : s ∈ recordRanges tr a) :
      (if s.tree = r.tree then count s.tree+1 else count s.tree) =
        if s = r then count s.tree+1 else count s.tree := by
    by_cases ht' : s.tree = r.tree
    · obtain rfl := record_tree_unique ht hs hr ht'
      simp
    · have hn : s ≠ r := fun he => ht' (congrArg RecordRange.tree he)
      simp [ht',hn]
  have hm :
      RecordsUsed tr a (fun s => if s.tree = r.tree then count s.tree+1 else count s.tree) i ↔
      RecordsUsed tr a (fun s => if s = r then count s.tree+1 else count s.tree) i := by
    constructor <;> rintro ⟨s,hs,hidx,hcnt⟩
    · exact ⟨s,hs,hidx,by dsimp only at hcnt ⊢; rw [← he s hs];exact hcnt⟩
    · exact ⟨s,hs,hidx,by dsimp only at hcnt ⊢; rw [he s hs];exact hcnt⟩
  exact hm.trans (records_allocated (counts:=fun s => count s.tree) hr hn i)


theorem records_initial (tr : Tr) (a : Init.Args) (i : ℕ) :
    ¬ RecordsUsed tr a (fun _ => 0) i := by
  rintro ⟨r,_,⟨hi,_⟩,hlt⟩
  simp only [Nat.add_zero] at hlt
  omega

theorem root_tables {s : MachineState} {xs : List Leaf} (h : Init.Ready s xs) :
    Tables s (recordOwner (treeShape 3) Init.root)
      ⟨RecordsUsed (treeShape 3) Init.root (fun _ => 0),fun _ => False⟩ := by
  have he : RecordsUsed (treeShape 3) Init.root (fun _ => 0) = (fun _ => False) :=
    funext fun i => propext ⟨records_initial _ _ i,False.elim⟩
  rw [he]
  exact Tables.initial h.empty _

theorem root_runtime {s : MachineState} {xs : List Leaf} (h : Init.Ready s xs) :
    RuntimeForest s (fun _ => 0) (treeShape 3) Init.root ∧
    Tables s (recordOwner (treeShape 3) Init.root)
      ⟨RecordsUsed (treeShape 3) Init.root (fun _ => 0),fun _ => False⟩ ∧ KeyEnvironment s xs :=
  ⟨RuntimeForest.initial h.forest,root_tables h,KeyEnvironment.initial h⟩


/-- Relate a recursive layout visit to the same allocation map at the root. -/
inductive SubtreeAt : Tr → Init.Args → Tr → Init.Args → Prop
  | here (tr : Tr) (a : Init.Args) : SubtreeAt tr a tr a
  | left {b n : ℕ} {l r tr : Tr} {a sub : Init.Args} :
      SubtreeAt l (Init.left a b) tr sub → SubtreeAt (.join b n l r) a tr sub
  | right {b n : ℕ} {l r tr : Tr} {a sub : Init.Args} :
      SubtreeAt r (Init.right a b l) tr sub → SubtreeAt (.join b n l r) a tr sub

theorem SubtreeAt.ranges {whole tr : Tr} {root a : Init.Args}
    (h : SubtreeAt whole root tr a) :
    recordRanges tr a ⊆ recordRanges whole root := by
  induction h with
  | here => exact fun _ h => h
  | left _ ih =>
    intro r hr
    exact List.mem_append_left _ (List.mem_append_left _ (ih hr))
  | right _ ih =>
    intro r hr
    exact List.mem_append_left _ (List.mem_append_right _ (ih hr))

theorem SubtreeAt.next_record {whole tr : Tr} {root a : Init.Args} {count : ℕ → ℕ}
    (h : SubtreeAt whole root tr a) (ht : a.t ≠ 1) (hc : count a.t < 2*tr.cap) :
    let i := Init.base tr a+count a.t
    recordOwner whole root i = a.t ∧ ¬ RecordsUsed whole root (fun r => count r.tree) i := by
  have hr := h.ranges (own_range_mem (tr:=tr) ht)
  have hb : Init.base tr a = (ownRange tr a).first := if_neg ht
  dsimp only
  rw [hb]
  refine ⟨record_owner_at hr ⟨by omega,?_⟩,records_fresh (counts:=fun r => count r.tree) hr hc⟩
  unfold RecordRange.last
  exact Nat.add_lt_add_left hc _

def recordPool (tr : Tr) (a : Init.Args) (count : RecordRange → ℕ) : List ℕ :=
  (recordRanges tr a).flatMap (fun r => (List.range (min r.size (count r))).map (r.first+·))

theorem mem_record_pool {tr : Tr} {a : Init.Args} {count : RecordRange → ℕ} {i : ℕ} :
    i ∈ recordPool tr a count ↔ RecordsUsed tr a count i := by
  unfold recordPool RecordsUsed
  simp only [List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨r,hr,j,hj,rfl⟩
    have hh := Nat.lt_min.mp hj
    exact ⟨r,hr,⟨by omega,by unfold RecordRange.last;omega⟩,by omega⟩
  · rintro ⟨r,hr,⟨hl,hh⟩,hc⟩
    exact ⟨r,hr,i-r.first,Nat.lt_min.mpr ⟨by unfold RecordRange.last at hh;omega,by omega⟩,by omega⟩

theorem SeenPartition.duplicates_for_ranges {s : MachineState} {tr : Tr} {a : Init.Args}
    {count : RecordRange → ℕ} {owner : ℕ → ℕ} {lo hi t : ℕ}
    (h : SeenPartition s owner (RecordsUsed tr a count)) (hl : lo ≤ hi) :
    let pool := recordPool tr a count
    Insert.Buckets s t lo hi (Budget.seenCharge pool.length
      (pool.filter (fun i => decide (lo ≤ i ∧ i < hi))).length
      (pool.filter (fun i => decide (hi ≤ i))).length) :=
  h.duplicates_for_pool hl (fun _ h => mem_record_pool.mpr h) le_rfl le_rfl le_rfl


/-- The part of an active queue that persists after its caller has popped
the stack frame. A fresh fill entry reconstructs the loop registers. -/
structure CursorMemory (s : MachineState) (t off : ℕ) (ids : List ℕ) (h : Half) (pick : Pick) : Prop where
  offWord : s.getMem (rowAddr t 9) = word off
  cursor : s.getMem (rowAddr t 8) = word (headId ids)
  count : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length)
  bound : off < 160000
  active : ids ≠ [] → 0 < off
  links : Links s Fill.nextBase ids
  queue : h.q.map (pick h) = fifoPairs s t off ids

private theorem fifo_memory {s u : MachineState} {t i : ℕ} {ids : List ℕ}
    (hc : u.getMem (rowAddr t 6) = s.getMem (rowAddr t 6))
    (hm : u.getMem (rowAddr t 1) = s.getMem (rowAddr t 1))
    (hi : u.getMem (valPtr i) = s.getMem (valPtr i))
    (hy : ∀ j ∈ ids, u.getMem (valPtr j) = s.getMem (valPtr j)) :
    fifoPairs u t i ids = fifoPairs s t i ids := by
  induction ids with
  | nil => rfl
  | cons j ids ih =>
    have he : Fill.matchBits u t i j = Fill.matchBits s t i j := by
      unfold Fill.matchBits
      rw [hi,hy j (by simp),hm]
    rw [fifoPairs,fifoPairs,he,ih (fun j hj => hy j (List.mem_cons_of_mem _ hj))]
    unfold pairAt
    rw [hc]

private theorem first_suffix {s : MachineState} {t i j : ℕ} {ids tail : List ℕ}
    (h : Fill.firstMatch s t i ids = some (j,tail)) : tail <:+ ids := by
  induction ids with
  | nil => simp [Fill.firstMatch] at h
  | cons r ids ih =>
    rw [Fill.firstMatch] at h
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact List.suffix_cons _ _
    · exact (ih h).trans (List.suffix_cons _ _)

private theorem links_suffix {s : MachineState} {base : ℕ} {ids tail : List ℕ}
    (h : Links s base ids) (ht : tail <:+ ids) : Links s base tail := by
  obtain ⟨pre,rfl⟩ := ht
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih h.2.2.2

private theorem member_index {s : MachineState} {base : ℕ} {ids : List ℕ} {i : ℕ}
    (hl : Links s base ids) (hm : i ∈ ids) : i < 160000 := by
  induction ids with
  | nil => cases hm
  | cons j ids ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hl.2.1
    · exact ih hl.2.2.2 hm

/-- A successful match changes the cursor to the suffix after the matched
record. When the ideal caller drops the head, the physical and ideal tails
are again aligned. -/
theorem CursorMemory.found_tail {s u : MachineState} {t i j lo ro : ℕ}
    {ids tail : List ℕ} {h : Half} {head : VT × VT} {qs : List (VT × VT)}
    (ht : t < 1024) (hb : Bucket s t i ids h (contiguousPick lo ro))
    (hc : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length))
    (hq : h.q = head :: qs) (hf : Fill.firstMatch s t i ids = some (j,tail))
    (hm : Fill.CursorStable s u t) (hcur : u.getMem (rowAddr t 8) = word (headId tail)) :
    CursorMemory u t i tail {h with q := qs} (contiguousPick lo ro) := by
  have hs := first_suffix hf
  have hl := links_suffix hb.links hs
  have hkeep (k : ℕ) (hk : k < 14) (hne : k ≠ 8) :
      u.getMem (rowAddr t k) = s.getMem (rowAddr t k) := by
    apply hm
    rw [row_nat ht hk,row_nat ht (by decide)]
    omega
  have hval (k : ℕ) (hk : k < 160000) : u.getMem (valPtr k) = s.getMem (valPtr k) := by
    apply hm
    right
    rw [row_nat ht (by decide),value_nat hk]
    omega
  have hq' := hb.queue
  rw [hq,List.map_cons,tail_matches hf] at hq'
  have hstable := fifo_memory (ids:=tail) (hkeep 6 (by decide) (by decide))
    (hkeep 1 (by decide) (by decide)) (hval i hb.limit) (fun j hj => hval j (member_index hl hj))
  refine ⟨(hkeep 9 (by decide) (by decide)).trans hb.off,hcur,
    (hkeep 6 (by decide) (by decide)).trans hc,hb.limit,
    (fun hne => hb.active (fun he => hne (List.eq_nil_of_length_eq_zero (by
      have hlen := hs.length_le
      rw [he] at hlen
      simpa using hlen)))),?_,(List.cons.inj hq').2.trans hstable.symm⟩
  apply Stable.links hm Fill.roomNext _ hl
  right
  rw [row_nat ht (by decide)]
  unfold Fill.nextBase
  omega

theorem CursorMemory.memEq {s u : MachineState} {t off : ℕ} {ids : List ℕ} {h : Half} {pick : Pick}
    (hmem : CursorMemory s t off ids h pick) (hm : u.mem = s.mem) :
    CursorMemory u t off ids h pick := by
  have he (q : Word) : u.getMem q = s.getMem q := congrFun hm q
  exact ⟨(he _).trans hmem.offWord,(he _).trans hmem.cursor,(he _).trans hmem.count,hmem.bound,hmem.active,
    links_readback hmem.links (fun i _ _ => by simp only [MachineState.getWord32,MachineState.getMem,hm]),
    hmem.queue.trans (fifo_memory (he _) (he _) (he _) (fun i _ => he _)).symm⟩

/-- Inserting the parent does not touch the queue's saved cursor or its
child records, which occupy disjoint record slots. -/
theorem CursorMemory.published {s u : MachineState} {t k off id : ℕ} {ids : List ℕ} {h : Half}
    {pick : Pick} {x : Node} (hmem : CursorMemory s t off ids h pick) (ht : t < 1024) (hk : k < 1024)
    (hp : Publication s u k id x) (hi : id < 160000) (ho : off ≠ id) (hf : id ∉ ids) :
    CursorMemory u t off ids h pick := by
  have hrow' := row_nat hk (by decide : 7 < 14)
  have hkeep (j : ℕ) (hj : j < 14) (hne : j ≠ 7) :
      u.getMem (rowAddr t j) = s.getMem (rowAddr t j) := by
    have hrow := row_nat ht hj
    exact hp.rest _ (by omega) (by omega) (Init.row_distinct ht hk hj (by decide) (Or.inr hne))
      (Or.inl (by omega))
  have hval (j : ℕ) (hj : j < 160000) (hne : j ≠ id) :
      u.getMem (valPtr j) = s.getMem (valPtr j) := by
    have hv := value_nat hj
    apply hp.rest _ (by omega) (by omega) _ (by omega)
    rw [ne_eq,BitVec.toNat_eq,hv,hrow']
    omega
  have hnext : Links u Fill.nextBase ids := by
    apply links_readback hmem.links
    intro i _ hi
    have hi' := ptr32_nat Fill.roomNext hi.le
    have he : (alignToDword (ptr32 Fill.nextBase i)).toNat = 5201064 + 4*i - (4*i)%8 := by
      rw [alignToDword_toNat,hi']
      unfold Fill.nextBase
      omega
    rw [MachineState.getWord32,hp.rest _ (by omega) (by omega) _ (Or.inr (by omega))]
    · rfl
    · rw [ne_eq,BitVec.toNat_eq,he,hrow']
      omega
  have hfifo := fifo_memory (ids:=ids) (hkeep 6 (by decide) (by decide)) (hkeep 1 (by decide) (by decide))
    (hval off hmem.bound ho) (fun i hi => hval i (member_index hmem.links hi) (fun (he : i = id) => hf (he ▸ hi)))
  exact ⟨(hkeep 9 (by decide) (by decide)).trans hmem.offWord,
    (hkeep 8 (by decide) (by decide)).trans hmem.cursor,
    (hkeep 6 (by decide) (by decide)).trans hmem.count,hmem.bound,hmem.active,hnext,hmem.queue.trans hfifo.symm⟩

theorem CursorMemory.entry {s u : MachineState} {p : Word} {t off maxScan : ℕ}
    {ids : List ℕ} {h : Half} {pick : Pick}
    (hmem : CursorMemory s t off ids h pick) (he : Entered s u p t (headId ids))
    (ht : t < 1024) (hp : 7313504 ≤ p.toNat) (hb : Balanced h)
    (hn : h.xs.length+h.ys.length < 2^64) (hs : ids.length ≤ maxScan) :
    View s u p t maxScan h pick := by
  have hkeep (k : ℕ) (hk : k < 14) :
      u.getMem (rowAddr t k) = s.getMem (rowAddr t k) :=
    he.stable _ (Or.inl (by rw [row_nat ht hk];omega))
  have hval (j : ℕ) (hj : j < 160000) : u.getMem (valPtr j) = s.getMem (valPtr j) :=
    he.stable _ (Or.inl (by rw [value_nat hj];omega))
  have hlinks := he.stable.links Fill.roomNext (Or.inl (by unfold Fill.nextBase;omega)) hmem.links
  have hfifo := fifo_memory (ids:=ids) (hkeep 6 (by decide)) (hkeep 1 (by decide))
    (hval off hmem.bound) (fun j hj => hval j (member_index hmem.links hj))
  refine ⟨he.frame,hb,hn,(hkeep 6 (by decide)).trans hmem.count,off,ids,?_,hs⟩
  refine ⟨?_,he.head,(hkeep 8 (by decide)).trans hmem.cursor,(hkeep 9 (by decide)).trans hmem.offWord,
    hmem.bound,hmem.active,hlinks,hmem.queue.trans hfifo.symm⟩
  by_cases hn : ids = []
  · exact Or.inr ⟨hn,he.pc.trans (if_pos ((zero_head hmem.links).2 hn))⟩
  · have hz : headId ids ≠ 0 := mt (zero_head hmem.links).1 hn
    have hp' : entryPC (headId ids) = Fill.loopPC (headId ids) := by simp [entryPC,Fill.loopPC,hz]
    exact Or.inl (he.pc.trans hp')


theorem CursorMemory.initial {s : MachineState} {t : ℕ} {h : Half} {pick : Pick}
    (ho : s.getMem (rowAddr t 9) = word 0) (hc : s.getMem (rowAddr t 8) = word 0)
    (hs : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length)) (hq : h.q = []) :
    CursorMemory s t 0 [] h pick :=
  ⟨ho,hc,hs,by decide,fun h => absurd rfl h,trivial,by rw [hq];rfl⟩

theorem CursorMemory.of_view {entry s : MachineState} {p : Word} {t maxScan : ℕ} {h : Half}
    {pick : Pick} (hv : View entry s p t maxScan h pick) :
    ∃ off ids, CursorMemory s t off ids h pick ∧ ids.length ≤ maxScan := by
  obtain ⟨off,ids,hb,hn⟩ := hv.bucket
  exact ⟨off,ids,⟨hb.off,hb.cursor,hv.count,hb.limit,hb.active,hb.links,hb.queue⟩,hn⟩

/-- On successful insertion the next lazy call starts from the tail left by
the native fill return. The parent record is outside the child cursor's
record interval. -/
theorem join_cursor_return {w : MachineState} {p : Word} {a : Init.Args} {j : Insert.Join}
    {lo r : ℕ} {pick : Pick} {F : Insert.FillEffect} {b : Bool × Half} {x : Node}
    (hp : ChildStack p) (ht : a.t < 1024) (hi : lo+j.es.length < 160000)
    (hc : Insert.JoinContinuation (insertStack p) a j lo pick F (some b) w x r)
    (hf : ∀ s h d head tail, F s (true,h) d → h.q = head :: tail →
      ∃ off ids, CursorMemory s a.t off ids {h with q := tail} pick ∧
        off ≠ lo+j.es.length ∧ lo+j.es.length ∉ ids) :
    ∃ h head tail off ids, b = (true,h) ∧ h.q = head :: tail ∧
      CursorMemory w a.t off ids {h with q := tail} pick := by
  obtain ⟨s,h,d,head,tail,fee,q,is,hb,hq,hF,_,hpub,_⟩ := join_publication hp ht hi hc
  obtain ⟨off,ids,hcur,ho,hn⟩ := hf s h d head tail hF hq
  exact ⟨h,head,tail,off,ids,hb,hq,hcur.published ht ht hpub hi ho hn⟩


/-- Assemble the persistent cursor from the exact enqueue writes and the
opposite FIFO computed by the queue comparison. -/
theorem CursorMemory.of_append {s : MachineState} {t c id bucket bid m lo n b : ℕ}
    {h : Half} {a : St} {x : VT} {pick : Pick}
    (ht : t < 1024) (hc : c < 1024) (hne : c ≠ t)
    (hi : 0 < id ∧ id < 160000) (hb : bucket < 8110)
    (hTail : Fill.TailBound s bucket)
    (hd : Fill.bucket s c (s.getMem (valPtr id)) ≠ bucket)
    (hprev : BucketTable s c bid m lo n)
    (hcount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length))
    (hnext : let k := Fill.bucket s c (s.getMem (valPtr id))
      BucketTable (Fill.enqueue s t id bucket k) c bid m lo n)
    (hq : let k := Fill.bucket s c (s.getMem (valPtr id))
      let u := Fill.enqueue s t id bucket k
      let h' := accept b h x a
      h'.q.map (pick h') = fifoPairs u t id (partition u c lo n (Fill.bucket u c (u.getMem (valPtr id))))) :
    let k := Fill.bucket s c (s.getMem (valPtr id))
    let u := Fill.enqueue s t id bucket k
    CursorMemory u t id (partition u c lo n (Fill.bucket u c (u.getMem (valPtr id)))) (accept b h x a) pick := by
  dsimp only
  let k := Fill.bucket s c (s.getMem (valPtr id))
  let u := Fill.enqueue s t id bucket k
  have hcur := opposite_cursor_after_store hprev ht hc hne hi.2 hb hTail hd
  have hc' : (accept b h x a).xs.length+(accept b h x a).ys.length =
      h.xs.length+h.ys.length+1 := by
    unfold accept
    split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
  obtain ⟨hlo,hhi⟩ := hnext.bucket_range (u.getMem (valPtr id))
  refine ⟨?_,?_,?_,hi.2,fun _ => hi.1,(hnext.lists _ hlo hhi).links,hq⟩
  · rw [enqueue_row ht hi.2 hb ht (by decide : 9 < 14) hTail,
      if_neg (by omega : ¬ (t = t ∧ (9:ℕ) = 8)),if_pos ⟨rfl,rfl⟩]
  · rw [enqueue_row ht hi.2 hb ht (by decide : 8 < 14) hTail,if_pos ⟨rfl,rfl⟩,hcur]
  · rw [enqueue_row ht hi.2 hb ht (by decide : 6 < 14) hTail,hc']
    rw [if_neg (by omega : ¬ (t = t ∧ (6:ℕ) = 8)),
      if_neg (by omega : ¬ (t = t ∧ (6:ℕ) = 9)),if_pos ⟨rfl,rfl⟩,hcount]
    exact word_next _


def QueueMembers (h : Half) : Prop :=
  ∀ p ∈ h.q, p.1 ∈ h.xs ∧ p.2 ∈ h.ys

theorem QueueMembers.initial {h : Half} (hq : h.q = []) : QueueMembers h := by
  intro p hp
  rw [hq] at hp
  cases hp

theorem QueueMembers.accept (b : ℕ) (h : Half) (a : St) (x : VT) :
    QueueMembers (Queue.accept b h x a) := by
  intro p hp
  by_cases hb : h.xs.length = h.ys.length
  · simp only [Queue.accept,if_pos hb] at hp ⊢
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact ⟨List.mem_append_right _ (by simp), (List.mem_filter.mp hv).1⟩
  · simp only [Queue.accept,if_neg hb] at hp ⊢
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact ⟨(List.mem_filter.mp hv).1,List.mem_append_right _ (by simp)⟩

theorem QueueMembers.pop {h : Half} {p : VT × VT} {qs : List (VT × VT)}
    (hmem : QueueMembers h) (hq : h.q = p :: qs) : QueueMembers {h with q := qs} := by
  intro z hz
  exact hmem z (hq.symm ▸ List.mem_cons_of_mem p hz)

theorem packed_values {s : MachineState} {h : Half} {lo ro : ℕ}
    {p : VT × VT} {ps : List (VT × VT)}
    (hq : h.q = p :: ps) (hmem : QueueMembers h)
    (hl : (Replay.values h.xs).Nodup) (hr : (Replay.values h.ys).Nodup)
    (hlo : 0 < lo ∧ lo+h.xs.length ≤ 160000) (hro : 0 < ro ∧ ro+h.ys.length ≤ 160000)
    (hleft : RecordPrefix s lo (Replay.values h.xs)) (hright : RecordPrefix s ro (Replay.values h.ys)) :
    let w := packFill (contiguousPick lo ro) (true,h)
    PairBound w ∧ PairValues s w p := by
  have hm := hmem p (by rw [hq];simp)
  rcases p with ⟨x,y⟩
  obtain ⟨i,hi,hix⟩ := List.mem_iff_getElem.mp hm.1
  obtain ⟨j,hj,hjy⟩ := List.mem_iff_getElem.mp hm.2
  change h.xs[i] = x at hix
  change h.ys[j] = y at hjy
  subst x y
  have hvi : i < (Replay.values h.xs).length := by simpa [Replay.values] using hi
  have hvj : j < (Replay.values h.ys).length := by simpa [Replay.values] using hj
  have hli : lo+i < 160000 := by omega
  have hrj : ro+j < 160000 := by omega
  have hpair := Fill.pair_ids hli hrj
  have hp : packFill (contiguousPick lo ro) (true,h) = Fill.pair (lo+i) (ro+j) := by
    rw [packFill,hq]
    change packedHead (contiguousPick lo ro) h (h.xs[i],h.ys[j]) = _
    unfold packedHead
    rw [contiguous_pick_ids hl hr hi hj,hpair.1,if_neg (by omega)]
  have hv := contiguous_pair_values hl hr hi hj hli hrj
    (by simpa only [Replay.values,List.getElem_map] using hleft i hvi)
    (by simpa only [Replay.values,List.getElem_map] using hright j hvj)
  rw [contiguous_pick_ids hl hr hi hj] at hv
  dsimp only
  rw [hp]
  refine ⟨?_,hv⟩
  exact ⟨hpair.1.symm ▸ hli,hpair.2.symm ▸ hrj⟩


end World
end Queue
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
