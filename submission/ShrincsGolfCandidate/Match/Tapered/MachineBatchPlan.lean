import ShrincsGolfCandidate.Match.Tapered.MachineQueueWorld
import ShrincsGolfCandidate.Match.Tapered.MachineBatchRoot
import ShrincsGolfCandidate.Match.Tapered.MachineDiscovery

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

structure Shape extends Discover.Config where
  l : List VT
  r : List VT

abbrev Shape.clean (c : Shape) : CleanScan.Config :=
  ⟨c.p,c.t,c.bits,c.cap,c.mid,c.l,c.r,c.stack,c.branch,c.right,c.mask,c.positive,c.fits,c.lo⟩
def Shape.L (c : Shape) := (c.xs,c.l)
def Shape.R (c : Shape) := (c.ys,c.r)
def Shape.probes (c : Shape) := Replay.probes c.bits c.cap c.L c.R
def spillLeft (s : MachineState) (c : Shape) :=
  s.setMem (cell c.p 1) (rowAddr (2*c.t) 0)

structure Ready (c : Shape) (s : MachineState) : Prop where
  pc : s.pc = 0x2390
  sp : s.getReg .x2 = c.p
  fp : s.getReg .x8 = cell c.p 16
  tree : s.getReg .x9 = word c.t
  right : s.getReg .x18 = word (2*c.t+1)
  row : s.getReg .x19 = rowAddr c.t 0
  start : s.getReg .x22 = 1246360

theorem double (c : Shape) :
    (1246360:Word) + ((word c.t <<< 8) - (word c.t <<< 5)) = rowAddr (2*c.t) 0 := by
  rw [BitVec.toNat_eq,row_nat c.toConfig.left (by decide)]
  have h := c.toConfig.range
  simp only [word,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,show (1246360:Word).toNat = 1246360 by rfl]
  omega

private theorem slot_offset (p : Word) (j : ℕ) (delta : Word)
    (he : delta = word (2^64-128+8*j)) : cell p 16 + delta = cell p j := by
  rw [he]
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem begin_join {c : Shape} {s : MachineState} (h : Ready c s)
    :
    ∃ u, Steps keygenImage s 14 14 u ∧ u.mem = (spillLeft s c).mem ∧
      Discover.Base c.toConfig u ∧ u.pc = 0x2468 ∧ u.getReg .x16 = rowAddr (2*c.t) 0 := by
  let v := brAtRun.res.toState s
  have sv := symRun_sound brAtRun brAt_at s h.pc (by trivial)
  have ne : (word c.t != 1#64) = true := by
    have h1 := c.branch
    have h2 := c.toConfig.range
    rw [bne_iff_ne,ne_eq,BitVec.toNat_eq,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have pv : v.pc = 0x2460 := by
    change (if s.getReg .x9 != 1#64 then 0x2460#64 else 0x23c0#64) = _
    rw [h.tree,ne];rfl
  have left : v.getReg .x16 = rowAddr (2*c.t) 0 := by
    change s.getReg .x22 + ((s.getReg .x9 <<< 8) - (s.getReg .x9 <<< 5)) = _
    rw [h.start,h.tree,double]
  have right : v.getReg .x22 = rowAddr (2*c.t+1) 0 := by
    change s.getReg .x22 + ((s.getReg .x18 <<< 7) - (s.getReg .x18 <<< 4)) = _
    rw [h.start,h.right,Init.address_math c.right]
  have slot : v.getReg .x8 + 0xffffffffffffff88#64 = cell c.p 1 := by
    rw [show v.getReg .x8 = cell c.p 16 from h.fp,slot_offset _ 1 18446744073709551496#64 rfl]
  let u := brSaveRun.res.toState v
  have vu := symRun_sound brSaveRun brSave_at v pv (by
    simp only [Result.obligs,brSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,slot]
    exact cell_valid c.stack (by decide))
  refine ⟨u,sv.trans vu,?_,⟨h.sp,h.fp,h.tree,h.row,right⟩,?_,left⟩
  · funext q
    change u.getMem q = (spillLeft s c).getMem q
    simp only [u,Result.toState,SymState.toState_getMem,brSaveRun.res,memEval,Addr.eval,
      E.eval,slot,left]
    change (if q = cell c.p 1 then rowAddr (2*c.t) 0 else s.getMem q) = _
    by_cases eq : q = cell c.p 1
    · rw [if_pos eq,eq,spillLeft,MachineState.getMem_setMem_eq]
    · rw [if_neg eq,spillLeft,MachineState.getMem_setMem_ne eq]
  · change (if s.getReg .x9 == 1#64 then 0x2478#64 else 0x2468#64) = _
    rw [h.tree,show (word c.t == 1#64) = false from CleanScan.nonroot c.clean];rfl



def Shape.first (c : Shape) := S2769.dl c.bits c.cap c.xs c.ys
def Shape.pairs (c : Shape) := CleanScan.candidates c.clean
def Shape.exitCost (c : Shape) := 30+13*c.cap
def Shape.cleanCost (c : Shape) :=
  8 + CleanScan.rectangle c.clean c.l.length + 20*c.pairs.length + c.exitCost
def Shape.initialCost (c : Shape) :=
  24 + Discover.fuel c.toConfig 0 + 21*c.first.length + c.cleanCost

theorem Shape.probes_eq (c : Shape) : c.probes = c.first ++ Replay.keys c.pairs := rfl

theorem Shape.cost_le (c : Shape) {l r : ℕ} (cl : c.l.length ≤ l) (cr : c.r.length ≤ r)
    (xl : c.xs.length ≤ l) (yr : c.ys.length ≤ r) (hl : 3 ≤ l) (hr : 3 ≤ r) :
    c.initialCost ≤ 95*(l*r) + 7692*(2*c.cap) := by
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




/-- The next native stop inside the row. At either kind of insert the index
in the output array and the exact remainder of the ideal probe list are known.
The last argument reserves the ordinary instructions outside insert. -/
inductive Event (c : Shape) (s : MachineState) : List (Node × Node) → ℕ → Prop
  | finished (base : CleanScan.Base c.clean s) (pc : s.pc = 0x25c4) :
    Event c s [] c.exitCost
  | first {d a b j n : ℕ} {x y : Node} {p : Node × Node} {ps : List (Node × Node)}
    (request : Discover.Requested c.toConfig s d a b j p)
    (active : d < c.toConfig.count)
    (src : (c.toConfig.X d)[d/2]? = some x)
    (dst : (Discover.visible c.toConfig d)[j]? = some y)
    (order : p = Discover.order d x y)
    (tail : ps = (Discover.suffix c.toConfig d j x).take (c.cap-(n+1)))
    (count : s.getMem (rowAddr c.t 10) = word n) (room : n < c.cap) :
    Event c s ((p::ps) ++ Replay.keys c.pairs)
      (21+Discover.remaining c.toConfig d j+21*ps.length+c.cleanCost)
  | clean {i j a b n : ℕ} {p : VT × VT} {ps : List (VT × VT)}
    (request : CleanScan.Requested c.clean s i j a b p)
    (src : c.l[i]? = some p.1) (dst : c.r[j]? = some p.2)
    (tail : ps = (CleanScan.suffix c.clean i j p.1).take (c.cap-(n+1)))
    (count : s.getMem (rowAddr c.t 11) = word n) (room : n < c.cap) :
    Event c s (Replay.keys (p::ps))
      (15+CleanScan.restCharge c.clean i j+20*ps.length+c.exitCost)

theorem clean_event {c : Shape} {s : MachineState} {spent left n : ℕ}
    {zs : List (VT × VT)} (cnt : s.getMem (rowAddr c.t 11) = word n)
    (h : CleanScan.Capped c.clean s spent left (c.cap-n) zs) :
    ∃ fee, Event c s (Replay.keys zs) fee ∧
      spent + fee ≤ left + 20*zs.length + c.exitCost := by
  cases zs with
  | nil =>
    obtain ⟨base,pc,le⟩ := h
    exact ⟨_,.finished base pc,by omega⟩
  | cons p ps =>
    obtain ⟨i,j,a,b,q,hx,hy,tail,le,room⟩ := h
    rw [show c.cap-n-1 = c.cap-(n+1) by omega] at tail
    exact ⟨_,.clean q hx hy tail cnt (by omega),by rw [List.length_cons];omega⟩

structure Second (c : Shape) (s : MachineState) : Prop where
  tables : CleanScan.Memory c.clean s
  zero : s.getMem (rowAddr c.t 11) = 0

theorem Second.move {c : Shape} {s u : MachineState} (h : Second c s) (m : u.mem = s.mem) :
    Second c u := ⟨h.tables.move m,(congrFun m _).trans h.zero⟩

theorem switch {c : Shape} {s : MachineState} (h : Discover.End c.toConfig s)
    (q : Second c s) :
    ∃ u k fee, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Event c u (Replay.keys c.pairs) fee ∧ k + fee ≤ c.cleanCost := by
  have g : CleanScan.Base c.clean s := ⟨h.sp,h.fp,h.tree,h.row,h.right,q.tables⟩
  obtain ⟨u,k,su,mu,eu⟩ := CleanScan.start h.pc g h.left q.zero
  obtain ⟨fee,pt,bd⟩ := clean_event (c:=c) (n:=0) ((congrFun mu _).trans q.zero) eu
  exact ⟨_,_,_,su,mu,pt,bd⟩

theorem first_event {c : Shape} {s : MachineState} {spent left n : ℕ}
    {zs : List (Node × Node)} (cnt : s.getMem (rowAddr c.t 10) = word n)
    (h : Discover.Capped c.toConfig s spent left (c.cap-n) zs) (q : Second c s) :
    ∃ u k fee, Steps keygenImage s k k u ∧ u.mem = s.mem ∧
      Event c u (zs ++ Replay.keys c.pairs) fee ∧
      spent + k + fee ≤ left + 21*zs.length + c.cleanCost := by
  cases zs with
  | nil =>
    obtain ⟨stop,le⟩ := h
    obtain ⟨u,k,fee,su,mu,pt,bd⟩ := switch stop q
    exact ⟨_,_,_,su,mu,pt,by omega⟩
  | cons p ps =>
    obtain ⟨d,a,b,j,x,y,r,hd,hx,hy,eq,tail,le,room⟩ := h
    rw [show c.cap-n-1 = c.cap-(n+1) by omega] at tail
    exact ⟨s,0,_,Steps.refl _,rfl,.first r hd hx hy eq tail cnt (by omega),
      by rw [List.length_cons];omega⟩

theorem initial {c : Shape} {s : MachineState} (h : Ready c s)
    (f : Discover.Memory c.toConfig (spillLeft s c)) (q : Second c (spillLeft s c))
    (zero : (spillLeft s c).getMem (rowAddr c.t 10) = 0) :
    ∃ u k fee, Steps keygenImage s k k u ∧ u.mem = (spillLeft s c).mem ∧
      Event c u c.probes fee ∧ k + fee ≤ c.initialCost := by
  obtain ⟨v,sv,mv,base,pv,l⟩ := begin_join h
  obtain ⟨w,b,vw,mw,ew⟩ := Discover.entry base (f.move mv) pv l ((congrFun mv _).trans zero)
  have eq := mw.trans mv
  obtain ⟨u,k,fee,wu,mu,pt,bd⟩ := first_event (c:=c) (n:=0) (zs:=c.first)
    ((congrFun eq _).trans zero) ew (q.move eq)
  rw [c.probes_eq]
  exact ⟨_,_,_,(sv.trans vw).trans wu,mu.trans eq,pt,by rw [Shape.initialCost];omega⟩


open S2769 (Tr)

theorem min_cap {a : Init.Args} {l : Tr} (layout : Init.layout l a = true)
    (hd : 0 < a.d) : 3 ≤ l.cap := by
  cases l with
  | tip n =>
    have := (Init.layout_tip.mp layout).2.2.1
    change 3 ≤ n
    omega
  | join b n l r =>
    obtain ⟨ok,t,_,h,_,_⟩ := Init.layout_join.mp layout
    have z := Init.ok_iff.mp ok
    have k : a.k ≠ 1 := by intro h1;simp [Init.tip,h1] at t
    have hu : a.d ≤ 7 := by omega
    change 3 ≤ n
    rw [h,Init.cap,if_neg (by omega)]
    generalize a.d = d at hd hu ⊢
    interval_cases d <;> decide

theorem cost_fits {c : Shape} {a : Init.Args} {l r : Tr} {sched : Batch.Cache.Schedule}
    (hl : Init.layout (.join c.bits c.cap l r) a = true)
    (left : c.l.length ≤ l.cap) (right : c.r.length ≤ r.cap)
    (xl : c.xs.length ≤ l.cap) (yr : c.ys.length ≤ r.cap)
    (prior : sched.prior ≤ sched.limit) (lim : sched.limit = c.cap) :
    sched.full + c.initialCost ≤
      Budget.share sched.pre (Budget.record sched.side sched.bits sched.limit (l.cap*r.cap)) sched.post +
        5*Budget.tri (sched.other+2*sched.limit) := by
  obtain ⟨_,_,_,_,ll,rr⟩ := Init.layout_join.mp hl
  have low := min_cap ll (by simp [Init.left])
  have high := min_cap rr (by simp [Init.right])
  have bound := c.cost_le left right xl yr low high
  have fit := sched.fits (l.cap*r.cap) prior
  omega


theorem first_back {c : Shape} {s w : MachineState} {p : Word}
    {d a b j n id : ℕ} {x : Node} {z : Node × Node} {ps : List (Node × Node)}
    (r : Discover.Requested c.toConfig s d a b j z) (hd : d < c.toConfig.count)
    (hx : (c.toConfig.X d)[d/2]? = some x)
    (tail : ps = (Discover.suffix c.toConfig d j x).take (c.cap-(n+1)))
    (sp : cell p 20 = c.p) (ret : Insert.Returned s w p id)
    (hm : Discover.Memory c.toConfig w) (above : 8609064 ≤ c.p.toNat)
    (fr : Discover.Memory c.toConfig (Discover.written w c.toConfig n id))
    (q : Second c (Discover.written w c.toConfig n id))
    (value : (KeyRoot.stored w a).Holds x)
    (cnt : w.getMem (rowAddr c.t 10) = word n) (lim : n < c.cap) :
    ∃ u k fee, Steps keygenImage w k k u ∧
      u.mem = (Discover.written w c.toConfig n id).mem ∧
      Event c u (ps ++ Replay.keys c.pairs) fee ∧
      k + fee ≤ 21+Discover.remaining c.toConfig d j+21*ps.length+c.cleanCost := by
  subst ps
  obtain ⟨v,k,wv,mv,hv⟩ := Discover.after r hd hx sp ret hm above fr value cnt lim
  obtain ⟨u,l,fee,vu,mu,ev,bd⟩ := first_event (c:=c) (Discover.written_count mv lim) hv (q.move mv)
  exact ⟨_,_,_,wv.trans vu,mu.trans mv,ev,bd⟩

theorem clean_back {c : Shape} {s w : MachineState} {p : Word}
    {i j a b n id : ℕ} {z : VT × VT} {ps : List (VT × VT)}
    (r : CleanScan.Requested c.clean s i j a b z) (hi : c.l[i]? = some z.1)
    (tail : ps = (CleanScan.suffix c.clean i j z.1).take (c.cap-(n+1)))
    (sp : cell p 20 = c.p) (ret : Insert.Returned s w p id)
    (hm : CleanScan.Memory c.clean w) (above : 8609064 ≤ c.p.toNat)
    (hl : CleanScan.Separated c.clean w (2*c.t) c.l)
    (hr : CleanScan.Separated c.clean w (2*c.t+1) c.r)
    (left : (KeyRoot.stored w a).Holds z.1.val)
    (cnt : w.getMem (rowAddr c.t 11) = word n) (lim : n < c.cap) :
    ∃ u k fee, Steps keygenImage w k k u ∧
      u.mem = (CleanScan.written w c.clean n id).mem ∧
      Event c u (Replay.keys ps) fee ∧
      k + fee ≤ 15+CleanScan.restCharge c.clean i j+20*ps.length+c.exitCost := by
  subst ps
  obtain ⟨u,k,wu,mu,hu⟩ := CleanScan.after r hi sp ret hm above hl hr left cnt lim
  obtain ⟨fee,ev,bd⟩ := clean_event (c:=c) (CleanScan.written_count mu lim) hu
  exact ⟨_,_,_,wu,mu,ev,bd⟩


open Batch BatchJoin Search.Insert
open Replay (lookupVal)

structure Complete (c : Shape) (e s : MachineState) (lo : ℕ) (z : List Entry)
    (fs is : List ℕ) : Prop where
  saved : Batch.Saved e s c.p
  stack : e.getReg .x2 = cell c.p 16
  link : Batch.Link (e.getReg .x1)
  space : 8609064 ≤ c.p.toNat
  mid : s.getMem (rowAddr c.t 5) >>> 1 = word c.mid
  ledger : Ledger s c.t lo (z.map Prod.snd)
  pos : 0 < lo
  limit : lo+z.length < 160000
  count : s.getMem (rowAddr c.t 10) = word fs.length
  fit : c.mid+fs.length ≤ 86000
  first : Batch.Segment s firstBase c.mid fs
  localIds : ∀ i ∈ fs, lo ≤ i ∧ i < lo+z.length
  contents : fs.map (value s) = c.first.map (lookupVal z)
  clean : List.Forall₂ (Matches s lo z.length) is (lifted c.bits c.cap c.L c.R z)
  total : s.getMem (rowAddr c.t 11) = word is.length
  segment : Batch.Segment s cleanBase c.mid is

theorem Complete.pending {c : Shape} {e s v : MachineState} {lo : ℕ} {z : List Entry}
    {fs is : List ℕ} (h : Complete c e s lo z fs is) (hm : v.mem = s.mem)
    (start : Start v c.p c.t c.mid is) :
    Pending e v c.p c.t c.mid lo c.bits c.cap c.L c.R z fs is := by
  have val : value v = value s := by
    funext i
    simp only [value,MachineState.getMem,hm]
  refine ⟨start,h.saved.move c.stack (fun q _ => congrFun hm q),h.stack,h.link,h.space,
    ?_,?_,h.pos,h.limit.le,(congrFun hm _).trans h.count,h.fit,BatchJoin.seg_mem h.first hm,
    h.localIds,?_,?_⟩
  · exact (congrArg (fun w : Word => w >>> 1) (congrFun hm _)).trans h.mid
  · exact h.ledger.move (by simpa using h.limit) (l:=7281064) (r:=7281064)
      (fun q _ => congrFun hm q) le_rfl
  · rw [val];exact h.contents
  · unfold Matches
    rw [val]
    exact h.clean

theorem finish {c : Shape} {e s : MachineState} {lo fee : ℕ} {z : List Entry}
    {fs is : List ℕ} (h : Complete c e s lo z fs is) (ev : Event c s [] fee) :
    ∃ v u k, v.mem = s.mem ∧ Steps keygenImage s k k u ∧ k ≤ fee ∧
      Batch.Returned e u ∧ u.getReg .x10 = 0 ∧ Rows u c.t c.mid (Cache.output c.bits c.cap c.L c.R z) ∧
      ResultAt v u c.t c.mid is.length (is.filter (usable v)) := by
  cases ev with
  | finished base pc =>
    have size : is.length ≤ c.cap := by
      rw [h.clean.length_eq,lifted,List.length_map,List.length_take]
      exact Nat.min_le_left _ _
    have ok (i : ℕ) (hi : i ∈ is) : i < 160000 := by
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
      have l := h.clean.length_eq
      have hx := matched_at h.clean j hj _ (List.getElem?_eq_getElem (by omega))
      exact hx.2.1.trans h.limit
    have done : CleanScan.Capped c.clean s 0 0 0 [] := ⟨base,pc,le_rfl⟩
    obtain ⟨v,sv,mv,start,_⟩ := CleanScan.leave done size h.total ok h.segment
    obtain ⟨u,k,vu,hk,out⟩ := BatchJoin.output (h.pending mv start)
    exact ⟨v,_,_,mv,sv.trans vu,by rw [Shape.exitCost];omega,out⟩



open Batch BatchJoin Search.Insert
open Replay (Entry lookupVal Probe)
open S2769 (addM)

theorem drop_split {α : Type} {xs : List α} {i : ℕ} {x : α} (hi : xs[i]? = some x) :
    xs.take i ++ (x::xs.drop (i+1)) = xs := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← List.drop_eq_getElem_cons h,List.take_append_drop]

theorem clean_sub {c : Shape} {s : MachineState} {i j a b n : ℕ}
    {p : VT × VT} {ps : List (VT × VT)}
    (r : CleanScan.Requested c.clean s i j a b p)
    (hi : c.l[i]? = some p.1) (hj : c.r[j]? = some p.2)
    (tail : ps = (CleanScan.suffix c.clean i j p.1).take (c.cap-(n+1)))
    (lim : n < c.cap) : ps.length < c.pairs.length := by
  have ha : agree c.bits p.1.val p.2.val = true := r.matchBits
  have h : (CleanScan.suffix c.clean i j p.1).length < (pairs c.bits c.l c.r).length := by
    have l := congrArg (fun v => pairs c.bits v c.r) (drop_split hi)
    have y := congrArg (fun v => Replay.newLeft c.bits p.1 v) (drop_split hj)
    change Replay.newLeft c.bits p.1 _ = _ at y
    rw [Replay.newLeft,List.filter_append,List.filter_cons,if_pos ha,List.map_append,
      List.map_cons] at y
    rw [← l,pairs,List.flatMap_append,List.flatMap_cons]
    change (Replay.newLeft c.bits p.1 (c.r.drop (j+1)) ++ pairs c.bits
      (c.l.drop (i+1)) c.r).length <
      (_ ++ (Replay.newLeft c.bits p.1 c.r ++ _)).length
    rw [← y]
    simp only [List.length_append,List.length_cons,Replay.newLeft,pairs,List.length_map]
    omega
  rw [tail,Shape.pairs,CleanScan.candidates,List.length_take,List.length_take]
  change _ < min c.cap (pairs c.bits c.l c.r).length
  omega


def input (s : MachineState) (lo k : ℕ) : Pairs.Params :=
  let i := firstId (s.getReg .x11)
  let j := firstId (s.getReg .x12)
  ⟨lo,lo+k,s.getMem (valPtr i),s.getMem (valPtr i+8#64),
    s.getMem (valPtr j),s.getMem (valPtr j+8#64)⟩

structure Port (c : Shape) (s : MachineState) (key : Node × Node) : Prop where
  pc : s.pc = 0x295c
  sp : s.getReg .x2 = c.p
  tree : s.getReg .x10 = word c.t
  batch : s.getReg .x13 = 1
  link : Insert.Link (s.getReg .x1)
  left : firstId (s.getReg .x11) < 160000
  right : firstId (s.getReg .x12) < 160000
  actual : ∀ lo k, Pairs.key (input s lo k) = key
  compatible : agree c.bits key.1 key.2 = true

theorem id_eq {a : ℕ} (h : a < 160000) : firstId (word a) = a := by
  rw [firstId,word,BitVec.toNat_ofNat];omega

theorem actual {s : MachineState} {i j : ℕ} {x y : Node} (a : i < 160000)
    (b : j < 160000) (u : s.getReg .x11 = word i) (v : s.getReg .x12 = word j)
    (l : (KeyRoot.stored s i).Holds x) (r : (KeyRoot.stored s j).Holds y) :
    ∀ lo k, Pairs.key (input s lo k) = (x,y) := by
  intro lo k
  simp only [input,u,v,id_eq a,id_eq b,Pairs.key]
  exact Prod.ext l.1 r.1

theorem event_port {c : Shape} {s : MachineState} {fee : ℕ}
    {key : Node × Node} {ps : List (Node × Node)} (h : Event c s (key::ps) fee) :
    Port c s key := by
  cases h with
  | first r _ _ _ _ _ _ _ =>
    exact ⟨r.push.pc,r.push.sp,r.push.treeArg,r.push.batch,Or.inr (Or.inr (Or.inl r.push.link)),
      by rw [r.push.left,id_eq r.left];exact r.left,
      by rw [r.push.rightArg,id_eq r.right];exact r.right,
      actual r.left r.right r.push.left r.push.rightArg r.first r.second,r.matchesKey⟩
  | clean r _ _ _ _ _ =>
    exact ⟨r.push.pc,r.push.sp,r.push.treeArg,r.push.batch,Or.inl r.push.link,
      by rw [r.push.leftArg,id_eq r.left];exact r.left,
      by rw [r.push.rightArg,id_eq r.right];exact r.right,
      actual r.left r.right r.push.leftArg r.push.rightArg r.first r.second,r.matchBits⟩


open Batch BatchJoin Search.Insert
open Replay (Entry lookupVal Probe)
open S2769 (addM)

def slot (c : Shape) := word (c.p.toNat-160)

structure Context (c : Shape) (a : Init.Args) (lo : ℕ) : Prop where
  tree : a.t = c.t
  base : lo = c.lo
  floor : 8609064 ≤ (slot c).toNat
  ok : a.ok = true
  above : 8609064 ≤ c.p.toNat
  high : c.p.toNat ≤ 16776888
  pos : 0 < lo

theorem slot_eq {c : Shape} (h : 8609064 ≤ c.p.toNat) :
    room (slot c) 20 ∧ cell (slot c) 20 = c.p ∧ 7281064 ≤ (slot c).toNat := by
  have hs : (slot c).toNat = c.p.toNat - 160 := by
    rw [slot,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := c.p.isLt;omega)]
  have hr : room (slot c) 20 := by
    obtain ⟨hi,hm⟩ := c.stack
    unfold room
    rw [hs]
    exact ⟨by omega,by omega⟩
  refine ⟨hr,?_,by omega⟩
  rw [BitVec.toNat_eq,cell_nat hr le_rfl];omega

structure Data (c : Shape) (a : Init.Args) (s : MachineState) (lo k fee : ℕ) : Prop where
  kind : s.getMem (rowAddr c.t 4) = 0
  base : s.getMem (rowAddr c.t 5) = word lo
  size : s.getMem (rowAddr c.t 7) = word k
  limit : lo+k < 160000
  height : s.getMem (rowAddr c.t 2) = word a.k
  index : s.getMem (rowAddr c.t 3) = word a.i
  level : s.getByte 82048 = 1
  chains : Buckets s c.t lo (lo+k) fee

theorem source {c : Shape} {a : Init.Args} {s : MachineState} {lo k fee : ℕ}
    {key : Node × Node} (ctx : Context c a lo) (d : Data c a s lo k fee)
    (h : Port c s key) :
    Source s (slot c) a (input s lo k).lo ((input s lo k).hi-(input s lo k).lo) fee false := by
  obtain ⟨hr,he,hb⟩ := slot_eq ctx.above
  have hh := ctx.high
  rw [← he,cell_nat hr le_rfl] at hh
  change Source s (slot c) a lo (lo+k-lo) fee false
  rw [Nat.add_sub_cancel_left]
  refine ⟨⟨⟨?_,?_,?_,?_,?_,d.limit⟩,h.pc,h.sp.trans he.symm,hr,by omega,h.link⟩,
    hb,by omega,ctx.ok,?_,?_,d.level,?_⟩
  all_goals rw [ctx.tree]
  all_goals first | exact h.tree | exact d.kind | exact d.base | exact d.size |
    exact c.toConfig.range | exact d.height | exact d.index | exact d.chains

structure Chain (s : MachineState) (t : ℕ) (q : Pairs.Params) (is : List ℕ) : Prop where
  head : s.getWord32 (ptr32 722072 (Pairs.hash q t)) = BitVec.ofNat 32 (headId is)
  links : Links s 6001064 is
  children : Pairs.children s q is

theorem table {c : Shape} {a : Init.Args} {s : MachineState} {lo k : ℕ}
    {is : List ℕ} {key : Node × Node} (ctx : Context c a lo)
    (d : Chain s c.t (input s lo k) is) (h : Port c s key) :
    PairTable s a (input s lo k) true is :=
  ⟨h.batch,h.left,h.right,rfl,rfl,rfl,rfl,by rw [ctx.tree];exact d.head,d.links,d.children⟩


open Batch Search.Insert

/-- Updating a pair link may change child pointers, but preserves node values
and the dictionary of previously seen values. -/
structure Shield (s u : MachineState) : Prop where
  heads : ∀ q : Word, 984216 ≤ q.toNat → q.toNat < 1246360 → u.getMem q = s.getMem q
  links : ∀ q : Word, 6641064 ≤ q.toNat → q.toNat < 7281064 → u.getMem q = s.getMem q
  flags : ∀ q : Word, 5841064 ≤ q.toNat → q.toNat < 6001064 → u.getMem q = s.getMem q
  low : ∀ i, i < 160000 → u.getMem (valPtr i) = s.getMem (valPtr i)
  high : ∀ i, i < 160000 → u.getMem (valPtr i + 8#64) = s.getMem (valPtr i + 8#64)

theorem Shield.head {s u : MachineState} (h : Shield s u) {z : ℕ} (hz : z < 65536) :
    u.getWord32 (ptr32 984216 z) = s.getWord32 (ptr32 984216 z) := by
  rw [MachineState.getWord32,h.heads]
  · rfl
  all_goals rw [alignToDword_toNat,ptr32_nat Seen.roomHead hz.le];omega

theorem Shield.chain {s u : MachineState} (h : Shield s u) {is : List ℕ}
    (hl : Links s 6641064 is) : Links u 6641064 is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨a,b,c,d⟩ := hl
    refine ⟨a,b,?_,ih d⟩
    rw [MachineState.getWord32,h.links]
    · exact c
    all_goals rw [alignToDword_toNat,ptr32_nat Seen.roomNext b.le];omega

theorem Shield.spare {s u : MachineState} (h : Shield s u) {lo k stop fee : ℕ}
    (hs : Spare s lo k stop fee) : Spare u lo k stop fee := by
  intro z hz
  obtain ⟨is,hd,hl,rest⟩ := hs z hz
  exact ⟨is,(h.head hz).trans hd,h.chain hl,rest⟩

theorem Shield.ledger {s u : MachineState} (h : Shield s u) {t lo : ℕ} {vs : List Node}
    (hl : Ledger s t lo vs) (size : lo+vs.length ≤ 160000) : Ledger u t lo vs := by
  constructor
  · intro j hj
    rw [value,h.low _ (by omega),h.high _ (by omega)]
    exact hl.slot j hj
  · intro j hj
    rw [keepId,byte_unchanged (s:=s) (by omega) h.flags]
    exact hl.keep j hj
  · intro z hz
    obtain ⟨is,hd,he,cov⟩ := hl.cover z hz
    refine ⟨is,(h.head hz).trans hd,h.chain he,?_⟩
    intro j hj hk hjz
    apply cov j hj hk
    rw [← h.low _ (by omega)]
    exact hjz

theorem hit_shield {s w : MachineState} {i : ℕ} {p : Word} (h : HitResult s w p i)
    (hp : 7281064 ≤ p.toNat) (hi : i < 160000) : Shield s w := by
  obtain ⟨v,sv,mw⟩ := h.effect
  have ok (q : Word) (low : q.toNat < 7281064) (ne : q.toNat ≠ 1361064+24*i+16) :
      w.getMem q = s.getMem q :=
    (congrFun mw q).trans ((children_mem hi _ _ _ q ne).trans (sv q (by omega)))
  refine ⟨fun q l r => ok q (by omega) (by omega),
    fun q l r => ok q (by omega) (by omega),fun q l r => ok q (by omega) (by omega),?_,?_⟩
  · intro j hj; apply ok <;> rw [value_nat hj] <;> omega
  · intro j hj; apply ok <;> rw [second_nat hj] <;> omega


open Batch Search.Insert
open Replay (Entry lookupVal Probe)

/-- Before the seen-table update, the pair insertion touches only its own
link and bucket and the insert call frame. -/
def Before (s v : MachineState) (p : Word) :=
  ∀ d : Word, (d.toNat < 722072 ∨ 984216 ≤ d.toNat) →
    (d.toNat < 6001064 ∨ 6641064 ≤ d.toNat) →
    (d.toNat < p.toNat+8 ∨ p.toNat+160 ≤ d.toNat) → v.getMem d = s.getMem d

theorem Before.shield {s v : MachineState} {p : Word} (h : Before s v p)
    (hp : 7281064 ≤ p.toNat) : Shield s v := by
  refine ⟨fun q l r => h q (by omega) (by omega) (by omega),
    fun q l r => h q (by omega) (by omega) (by omega),
    fun q l r => h q (by omega) (by omega) (by omega),?_,?_⟩
  · intro j hj; apply h <;> rw [value_nat hj] <;> omega
  · intro j hj; apply h <;> rw [second_nat hj] <;> omega

theorem miss_before {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {x : Node} (hw : MissResult s p a q is w x) (hi : q.hi < 160000) :
    ∃ v, Before s v p ∧ Created s v w p a.t q.lo q.hi x := by
  obtain ⟨u,y,hu,hy,_,_,v,hv,hc⟩ := hw
  have hz := Pairs.hash_lt q a.t
  have hl := Batch.write32_range (s:=u) Pairs.roomNext hi (BitVec.ofNat 32 (headId is))
  have hh := Batch.write32_range (s:=u.setWord32 (ptr32 6001064 q.hi)
    (BitVec.ofNat 32 (headId is))) Pairs.roomHead hz (BitVec.ofNat 32 q.hi)
  refine ⟨v,?_,hc⟩
  intro d l r stack
  exact (hv.mem d (by omega)).trans ((congrFun hy d).trans
    ((hh d (by omega)).trans ((hl d (by omega)).trans (hu d (by omega)))))

theorem miss_ledger {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {vs : List Node} {x : Node} {stop fee : ℕ}
    (hw : MissResult s p a q is w x) (hp : 7281064 ≤ p.toNat)
    (ht : a.t < 1024) (hi : q.hi < 160000) (hn : 0 < q.lo)
    (le : q.hi = q.lo+vs.length) (he : q.hi < stop)
    (hs : Spare s q.lo q.hi stop fee) (h : Ledger s a.t q.lo vs) :
    Ledger w a.t q.lo (vs++[x]) := by
  obtain ⟨v,b,c⟩ := miss_before hw hi
  have hv := b.shield hp
  have h' := hv.ledger h (by omega)
  obtain ⟨z,ids,hlo,hhi,hx,hd,hl,hm⟩ := c.effect
  rw [← hlo] at h' ⊢
  rw [← hx]
  have sp : Spare v z.lo z.hi stop fee := by rw [hlo,hhi];exact hv.spare hs
  exact h'.insert sp ht (by omega) (by omega) (by omega) (by omega) hd hl hm

/-- Memory outside the changed row and new record, excluding the two
dictionary regions. This includes both result arrays and the parent frame. -/
structure Preserved (s w : MachineState) (p : Word) (t idx : ℕ) : Prop where
  common : ∀ d : Word, (d.toNat < 722072 ∨ 7281064 ≤ d.toNat) →
    (d.toNat < p.toNat+8 ∨ p.toNat+160 ≤ d.toNat) → w.getMem d = s.getMem d
  rows : ∀ d : Word, 1246360 ≤ d.toNat → d.toNat < 1361064 → d ≠ rowAddr t 7 →
    w.getMem d = s.getMem d
  values : ∀ i, i < 160000 → i ≠ idx → value w i = value s i

theorem miss_preserved {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {x : Node} (hw : MissResult s p a q is w x) (hp : 7281064 ≤ p.toNat)
    (ht : a.t < 1024) (hi : q.hi < 160000) :
    Preserved s w p a.t q.hi ∧ value w q.hi = x ∧
      w.getMem (rowAddr a.t 7) = s.getMem (rowAddr a.t 7)+1#64 := by
  obtain ⟨v,b,c⟩ := miss_before hw hi
  have f := Queue.World.created_publication c ht hi
  have r := b.shield hp
  refine ⟨⟨?_,?_,?_⟩,f.node.1,?_⟩
  · intro d h g
    exact (c.stable d (by omega)).trans (b d (by omega) (by omega) g)
  · intro d l h n
    exact (f.rest d l (by omega) n (by omega)).trans (b d (by omega) (by omega) (by omega))
  · intro i hi ne
    have g (d : Word) (hd : d.toNat = 1361064+24*i ∨ d.toNat = 1361064+24*i+8) :
        w.getMem d = v.getMem d := by
      apply f.rest d (by omega) (by omega) _ (by omega)
      rw [ne_eq,BitVec.toNat_eq,row_nat ht (by decide)]
      omega
    rw [value,g _ (Or.inl (value_nat hi)),g _ (Or.inr (second_nat hi)),r.low i hi,r.high i hi]
    rfl
  · have h := row_nat ht (show 7 < 14 by decide)
    rw [f.count,b _ (by omega) (by omega) (by omega)]

theorem hit_preserved {s w : MachineState} {p : Word} {i : ℕ} (h : HitResult s w p i)
    (hp : 7281064 ≤ p.toNat) (hi : i < 160000) (t idx : ℕ) (ht : t < 1024) :
    Preserved s w p t idx ∧ value w i = value s i ∧
      w.getMem (rowAddr t 7) = s.getMem (rowAddr t 7) := by
  have a := hit_shield h hp hi
  have f (j : ℕ) (hj : j < 160000) : value w j = value s j := by
    rw [value,a.low j hj,a.high j hj];rfl
  obtain ⟨v,sv,mw⟩ := h.effect
  have ok (q : Word) (low : q.toNat < p.toNat+8 ∨ p.toNat+160 ≤ q.toNat)
      (ne : q.toNat ≠ 1361064+24*i+16) : w.getMem q = s.getMem q :=
    (congrFun mw q).trans ((children_mem hi _ _ _ q ne).trans (sv q (by omega)))
  have hrow := row_nat ht (show 7 < 14 by decide)
  exact ⟨⟨fun d hd g => ok d g (by omega),fun d l r _ => ok d (by omega) (by omega),
    fun j hj _ => f j hj⟩,f i hi,ok _ (by omega) (by omega)⟩


open Batch BatchJoin Search.Insert
open Replay (Entry lookupVal Probe)
open Cache

def Recorded (s : MachineState) (lo : ℕ) (m : List Entry) (i : ℕ) (p : Node × Node) :=
  lo ≤ i ∧ i < lo+m.length ∧ (p,value s i) ∈ m

structure Added (c : Shape) (s w : MachineState) (lo : ℕ) (m z : List Entry)
    (i : ℕ) (key : Node × Node) : Prop where
  returned : Insert.Returned s w (slot c) i
  old : m <+: z
  count : w.getMem (rowAddr c.t 7) = word z.length
  stored : Recorded w lo z i key
  ledger : Ledger w c.t lo (z.map Prod.snd)
  saved : Preserved s w (slot c) c.t (lo+m.length)

theorem added {c : Shape} {a : Init.Args} {s w : MachineState}
    {lo fee d r stop hold : ℕ} {m z : List Entry} {is : List ℕ}
    (ct : Context c a lo) (h : Data c a s lo m.length fee)
    (b : Ledger s c.t lo (m.map Prod.snd))
    (sp : Spare s lo (lo+m.length) stop hold) (room : lo+m.length < stop)
    (hv : ∃ g, View s (input s lo m.length) is m g)
    (hw : Effect s (slot c) a (input s lo m.length) is m fee d w z r) :
    ∃ i, Added c s w lo m z i (Pairs.key (input s lo m.length)) := by
  have hp := (slot_eq ct.above).2.2
  have ht : a.t < 1024 := by rw [ct.tree];exact c.toConfig.range
  obtain ⟨i,ret,hi,hit|miss⟩ := hw
  · obtain ⟨x,_,_,⟨hit,look⟩,hz,_⟩ := hit
    subst z
    obtain ⟨low,high,eq⟩ := hit_local look
    obtain ⟨_,view⟩ := hv
    have hin := view.entry _ low high
    rw [eq] at hin
    obtain ⟨fr,val,cnt⟩ := hit_preserved hit hp hi c.t (lo+m.length) c.toConfig.range
    refine ⟨i,ret,List.prefix_rfl,cnt.trans h.size,⟨low,high,by rw [val];exact hin⟩,
      (hit_shield hit hp hi).ledger b ?_,fr⟩
    simpa using h.limit.le
  · obtain ⟨x,_,rfl,hw,rfl,rfl⟩ := miss
    obtain ⟨fr,val,cnt⟩ := miss_preserved hw hp ht hi
    have hb : Ledger s a.t lo (m.map Prod.snd) := by rw [ct.tree];exact b
    have he := miss_ledger hw hp ht hi ct.pos (vs:=m.map Prod.snd)
      (by rw [List.length_map];rfl) room sp hb
    rw [ct.tree] at cnt fr he
    refine ⟨_,ret,List.prefix_append _ _,?_,⟨Nat.le_add_right _ _,?_,?_⟩,?_,fr⟩
    · rw [cnt,h.size,List.length_append,List.length_singleton];exact bv_ofNat_add _ _
    · change lo+m.length < _
      rw [List.length_append,List.length_singleton];omega
    · rw [val];simp
    · rw [List.map_append,List.map_singleton];exact he

theorem Added.preserve {c : Shape} {s w : MachineState} {lo id : ℕ} {m z : List Entry}
    {key : Node × Node} (a : Added c s w lo m z id key)
    {i : ℕ} {p : Node × Node} (h : Recorded s lo m i p) (size : lo+m.length < 160000) :
    Recorded w lo z i p := by
  obtain ⟨l,r,mem⟩ := h
  have := a.old.length_le
  refine ⟨l,by omega,?_⟩
  rw [a.saved.values i (by omega) (by omega)]
  exact a.old.subset mem



open Batch BatchJoin Search.Insert
open Replay (Entry lookupVal Probe)

structure Log (c : Shape) (s : MachineState) (lo : ℕ) (m : List Entry) (j : ℕ)
    (ps : List (Node × Node)) (fs is : List ℕ) : Prop where
  size : fs.length + is.length = j
  split : fs.length = min j c.first.length
  done : ∃ qs, qs ++ ps = c.probes ∧ List.Forall₂ (Recorded s lo m) (fs++is) qs

theorem Log.start (c : Shape) (s : MachineState) (lo : ℕ) (m : List Entry) :
    Log c s lo m 0 c.probes [] [] := ⟨rfl,by simp,[],rfl,.nil⟩

theorem Log.length {c : Shape} {s : MachineState} {lo j : ℕ} {m : List Entry}
    {ps : List (Node × Node)} {fs is : List ℕ} (h : Log c s lo m j ps fs is) :
    j+ps.length = c.first.length+c.pairs.length := by
  obtain ⟨qs,e,f⟩ := h.done
  have g := congrArg List.length e
  rw [List.length_append,c.probes_eq,List.length_append,Replay.keys,List.length_map] at g
  rw [← f.length_eq,List.length_append,h.size] at g
  exact g

theorem Log.step {c : Shape} {s w : MachineState} {lo j i : ℕ} {m z : List Entry}
    {key : Node × Node} {ps : List (Node × Node)} {fs is xs ys : List ℕ}
    (h : Log c s lo m j (key::ps) fs is) (a : Added c s w lo m z i key)
    (size : lo+m.length < 160000) (ids : xs++ys = (fs++is)++[i])
    (n : xs.length = min (j+1) c.first.length) :
    Log c w lo z (j+1) ps xs ys := by
  obtain ⟨qs,e,f⟩ := h.done
  have len := congrArg List.length ids
  simp only [List.length_append,List.length_singleton,h.size] at len
  refine ⟨len,n,qs++[key],?_,?_⟩
  · simpa only [List.append_assoc,List.singleton_append] using e
  · rw [ids]
    exact List.rel_append (f.imp (fun _ _ r => a.preserve r size)) (.cons a.stored .nil)

theorem Log.first {c : Shape} {s w : MachineState} {lo j i : ℕ} {m z : List Entry}
    {key : Node × Node} {ps : List (Node × Node)} {fs is : List ℕ}
    (h : Log c s lo m j ((key::ps)++Replay.keys c.pairs) fs is)
    (a : Added c s w lo m z i key) (size : lo+m.length < 160000) :
    Log c w lo z (j+1) (ps++Replay.keys c.pairs) (fs++[i]) is := by
  have g := h.length
  rw [List.length_append,List.length_cons,Replay.keys,List.length_map] at g
  have n := h.split
  have m := h.size
  have empty : is = [] := List.length_eq_zero_iff.mp (by omega)
  exact h.step a size (by simp [empty]) (by rw [List.length_append,List.length_singleton];omega)

theorem Log.clean {c : Shape} {s w : MachineState} {lo j i : ℕ} {m z : List Entry}
    {p : VT × VT} {ps : List (VT × VT)} {fs is : List ℕ}
    (h : Log c s lo m j (Replay.keys (p::ps)) fs is)
    (a : Added c s w lo m z i (nodes p)) (size : lo+m.length < 160000)
    (hl : ps.length < c.pairs.length) :
    Log c w lo z (j+1) (Replay.keys ps) fs (is++[i]) := by
  have g := h.length
  rw [Replay.keys,List.length_map,List.length_cons] at g
  have n := h.split
  exact h.step a size (List.append_assoc _ _ _).symm (by omega)

theorem Recorded.eq {s : MachineState} {lo i : ℕ} {m : List Entry} {p : Node × Node}
    (h : Recorded s lo m i p) (unique : (m.map Prod.fst).Nodup) :
    value s i = lookupVal m p := by
  rw [lookupVal,Replay.lookup_of_unique unique h.2.2];rfl

theorem records {s : MachineState} {lo : ℕ} {m : List Entry} {fs : List ℕ}
    {ps : List (Node × Node)} (h : List.Forall₂ (Recorded s lo m) fs ps)
    (unique : (m.map Prod.fst).Nodup) :
    (∀ i ∈ fs, lo ≤ i ∧ i < lo+m.length) ∧ fs.map (value s) = ps.map (lookupVal m) := by
  induction h with
  | nil => exact ⟨by simp,rfl⟩
  | cons r _ ih =>
    refine ⟨?_,by rw [List.map_cons,List.map_cons,r.eq unique,ih.2]⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨r.1,r.2.1⟩
    · exact ih.1 i hi

theorem Log.end_rows {c : Shape} {s : MachineState} {lo j : ℕ} {m : List Entry}
    {fs is : List ℕ} (h : Log c s lo m j [] fs is) (unique : (m.map Prod.fst).Nodup) :
    (∀ i ∈ fs, lo ≤ i ∧ i < lo+m.length) ∧ fs.map (value s) = c.first.map (lookupVal m) ∧
      List.Forall₂ (Matches s lo m.length) is (lifted c.bits c.cap c.L c.R m) := by
  have l := h.length
  rw [List.length_nil] at l
  have hn : c.first.length = fs.length := by have := h.split;omega
  obtain ⟨qs,e,f⟩ := h.done
  rw [List.append_nil,c.probes_eq] at e
  subst qs
  have hf := List.forall₂_take_append _ _ _ f
  have hi := List.forall₂_drop_append _ _ _ f
  rw [hn,List.take_left] at hf
  rw [hn,List.drop_left,Replay.keys,List.forall₂_map_right_iff] at hi
  have out := records hf unique
  refine ⟨out.1,out.2,?_⟩
  rw [lifted,List.forall₂_map_right_iff]
  exact hi.imp fun i p r => ⟨r.1,r.2.1,r.eq unique⟩

theorem Log.move {c : Shape} {s w : MachineState} {lo j : ℕ} {m : List Entry}
    {ps : List (Node × Node)} {fs is : List ℕ} (h : Log c s lo m j ps fs is)
    (size : lo+m.length ≤ 160000)
    (keep : ∀ i, i < 160000 → value w i = value s i) : Log c w lo m j ps fs is := by
  obtain ⟨qs,e,f⟩ := h.done
  refine ⟨h.size,h.split,qs,e,f.imp ?_⟩
  rintro i p ⟨hl,hr,hp⟩
  exact ⟨hl,hr,by rw [keep i (by omega)];exact hp⟩


open Batch Search.Insert
open Replay (Entry Probe)

theorem Shape.lengths (c : Shape) : c.first.length ≤ c.cap ∧ c.pairs.length ≤ c.cap := by
  simp only [Shape.first,S2769.dl,Shape.pairs,CleanScan.candidates,List.length_take]
  exact ⟨Nat.min_le_left _ _,Nat.min_le_left _ _⟩

theorem Log.bounds {c : Shape} {s : MachineState} {lo j : ℕ} {m : List Entry}
    {ps : List (Node × Node)} {fs is : List ℕ} (h : Log c s lo m j ps fs is) :
    fs.length ≤ c.cap ∧ is.length ≤ c.cap := by
  have a := h.length
  have b := h.split
  have d := h.size
  have x := c.lengths
  omega

structure Lists (c : Shape) (s : MachineState) (fs is : List ℕ) : Prop where
  count : s.getMem (rowAddr c.t 10) = word fs.length
  total : s.getMem (rowAddr c.t 11) = word is.length
  first : Batch.Segment s firstBase c.mid fs
  clean : Batch.Segment s cleanBase c.mid is

theorem Lists.empty {c : Shape} {s : MachineState}
    (f : s.getMem (rowAddr c.t 10) = 0) (q : s.getMem (rowAddr c.t 11) = 0) :
    Lists c s [] [] := ⟨f,q,fun _ h => by simp at h,fun _ h => by simp at h⟩

theorem same_count {c : Shape} {m n : ℕ} {d : Word} (a : d = word m) (b : d = word n)
    (f : m ≤ c.cap) (g : n < c.cap) : m = n := by
  have sz := c.fits
  have e := a.symm.trans b
  rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at e
  omega

theorem Preserved.row {c : Shape} {s w : MachineState} {idx k : ℕ}
    (h : Preserved s w (slot c) c.t idx) (hk : k < 14) (ne : k ≠ 7) :
    w.getMem (rowAddr c.t k) = s.getMem (rowAddr c.t k) := by
  have ht := c.toConfig.range
  have a := row_nat ht hk
  exact h.rows _ (by omega) (by omega) (Init.row_distinct ht ht hk (by decide) (Or.inr ne))

theorem Preserved.segment {c : Shape} {s w : MachineState} {idx b m : ℕ} {xs : List ℕ}
    (h : Preserved s w (slot c) c.t idx) (hp : 8609064 ≤ (slot c).toNat)
    (hxs : Batch.Segment s b m xs) (hb : b = firstBase ∨ b = cleanBase)
    (fit : m+xs.length ≤ 86000) : Batch.Segment w b m xs := by
  have rm : room32 b 86000 := hb.elim (fun e => e.symm ▸ firstRoom) (fun e => e.symm ▸ cleanRoom)
  intro j hj
  rw [MachineState.getWord32,h.common]
  · exact hxs j hj
  all_goals rw [alignToDword_toNat,ptr32_nat rm (by omega)]
  all_goals unfold firstBase cleanBase at hb;omega

theorem Lists.after {c : Shape} {s w : MachineState} {idx : ℕ} {fs is : List ℕ}
    (h : Lists c s fs is) (p : Preserved s w (slot c) c.t idx)
    (hp : 8609064 ≤ (slot c).toNat) (sf : fs.length ≤ c.cap) (si : is.length ≤ c.cap) :
    Lists c w fs is := by
  have sz := c.fits
  exact ⟨(p.row (k:=10) (by decide) (by decide)).trans h.count,
    (p.row (k:=11) (by decide) (by decide)).trans h.total,
    p.segment hp h.first (.inl rfl) (by omega),p.segment hp h.clean (.inr rfl) (by omega)⟩

def Write (c : Shape) (s u : MachineState) (j b : ℕ) :=
  ∀ q : Word, q ≠ rowAddr c.t j → (q.toNat < b ∨ b+4*86000 ≤ q.toNat) →
    u.getMem q = s.getMem q

theorem Write.row {c : Shape} {s u : MachineState} {j b t k : ℕ} (h : Write c s u j b)
    (hj : j < 14) (hb : 7281064 ≤ b) (ht : t < 1024) (hk : k < 14)
    (ne : t ≠ c.t ∨ k ≠ j) : u.getMem (rowAddr t k) = s.getMem (rowAddr t k) := by
  apply h _ (Init.row_distinct ht c.toConfig.range hk hj ne)
  rw [row_nat ht hk]
  omega

theorem Write.segment {c : Shape} {s u : MachineState} {j b d m : ℕ} {xs : List ℕ}
    (h : Write c s u j b) (hj : j < 14)
    (hxs : Batch.Segment s d m xs) (rm : room32 d 86000)
    (away : d+4*86000 ≤ b ∨ b+4*86000 ≤ d) (hi : 7281064 ≤ d)
    (fit : m+xs.length ≤ 86000) : Batch.Segment u d m xs := by
  intro k hk
  rw [MachineState.getWord32,h]
  · exact hxs k hk
  · rw [ne_eq,BitVec.toNat_eq,row_nat c.toConfig.range hj,alignToDword_toNat,
      ptr32_nat rm (by omega)]
    have := c.toConfig.range
    omega
  · have := rm.1
    rw [alignToDword_toNat,ptr32_nat rm (by omega)]
    omega

theorem Write.shield {c : Shape} {s u : MachineState} {j b : ℕ} (h : Write c s u j b)
    (hj : j < 14) (hb : 7281064 ≤ b) : Shield s u := by
  have ht := c.toConfig.range
  have outside (d : Word) (l : d.toNat < 1246360 ∨ 1361064 ≤ d.toNat)
      (r : d.toNat < 7281064) : u.getMem d = s.getMem d :=
    h _ (by rw [ne_eq,BitVec.toNat_eq,row_nat ht hj];omega) (.inl (by omega))
  refine ⟨fun d l r => outside d (by omega) (by omega),
    fun d l r => outside d (by omega) (by omega),fun d l r => outside d (by omega) (by omega),?_,?_⟩
  · intro i hi;apply outside <;> rw [value_nat hi] <;> omega
  · intro i hi;apply outside <;> rw [second_nat hi] <;> omega

theorem Write.stack {c : Shape} {s u : MachineState} {j b : ℕ} (h : Write c s u j b)
    (hj : j < 14) (hb : b+4*86000 ≤ 8609064) (hp : 8609064 ≤ c.p.toNat)
    (d : Word) (hd : c.p.toNat ≤ d.toNat) : u.getMem d = s.getMem d := by
  have ht := c.toConfig.range
  exact h _ (by rw [ne_eq,BitVec.toNat_eq,row_nat ht hj];omega) (.inr (by omega))

theorem Shield.value_eq {s u : MachineState} (h : Shield s u) (i : ℕ) (hi : i < 160000) :
    value u i = value s i := by
  rw [value,h.low i hi,h.high i hi];rfl

theorem Lists.first_write {c : Shape} {s u : MachineState} {i : ℕ} {fs is : List ℕ}
    (h : Lists c s fs is) (sf : fs.length < c.cap) (si : is.length ≤ c.cap)
    (hm : u.mem = (Discover.written s c.toConfig fs.length i).mem) :
    Lists c u (fs++[i]) is := by
  have f : Write c s u 10 firstBase := Discover.written_frame hm sf
  have := c.fits
  exact ⟨by rw [List.length_append,List.length_singleton];exact Discover.written_count hm sf,
    (f.row (by decide) (by decide) c.toConfig.range (by decide) (.inr (by decide))).trans h.total,
    Discover.written_segment hm sf h.first,
    f.segment (by decide) h.clean cleanRoom (by decide) (by decide) (by omega)⟩

theorem Lists.clean_write {c : Shape} {s u : MachineState} {i : ℕ} {fs is : List ℕ}
    (h : Lists c s fs is) (sf : fs.length ≤ c.cap) (si : is.length < c.cap)
    (hm : u.mem = (CleanScan.written s c.clean is.length i).mem) :
    Lists c u fs (is++[i]) := by
  have f : Write c s u 11 cleanBase := CleanScan.written_frame (c:=c.clean) (k:=is.length) (x:=i) (s:=s) hm si
  have := c.fits
  exact ⟨(f.row (by decide) (by decide) c.toConfig.range (by decide) (.inr (by decide))).trans h.count,
    by rw [List.length_append,List.length_singleton];exact CleanScan.written_count (c:=c.clean) (k:=is.length) (x:=i) (s:=s) hm si,
    f.segment (by decide) h.first firstRoom (by decide) (by decide) (by omega),
    CleanScan.written_segment (c:=c.clean) (xs:=is) (x:=i) (s:=s) hm si h.clean⟩


open Batch Search.Insert
open Replay (Entry Probe)

/-- A child row is allocated before the parent record range, both for its
record IDs and for the two arrays indexed by half of the first record ID. -/
structure Child (c : Shape) (s : MachineState) (t m : ℕ) (fs is : List ℕ)
    (xs : List Node) (ys : List VT) : Prop where
  count : s.getMem (rowAddr t 10) = word fs.length
  first : Batch.Segment s firstBase m fs
  values : fs.map (value s) = xs
  ok : ∀ i ∈ fs, 0 < i ∧ i < 160000 ∧ i < c.lo
  first_end : m+fs.length ≤ c.mid
  clean : ListView s t m is ys
  prior : ∀ i ∈ is, i < c.lo
  clean_end : m+is.length ≤ c.mid

structure Tables (c : Shape) (s : MachineState) : Prop where
  left : ∃ m fs is, Child c s (2*c.t) m fs is c.xs c.l
  right : ∃ m fs is, Child c s (2*c.t+1) m fs is c.ys c.r
  mask : s.getMem (rowAddr c.t 1) = word (2^c.bits-1)
  cap : s.getMem (rowAddr c.t 0) = word c.cap
  ptr : s.getMem (cell c.p 1) = rowAddr (2*c.t) 0
  mid : s.getMem (cell c.p 2) = word c.mid

theorem Child.inputs {c : Shape} {s : MachineState} {t m : ℕ} {fs is : List ℕ}
    {xs : List Node} {ys : List VT} (h : Child c s t m fs is xs ys) :
    Discover.Side s t c.lo xs ∧ CleanScan.Child s t c.lo ys ∧
      CleanScan.Separated c.clean s t ys := by
  have := h.first_end
  have := c.fits
  exact ⟨by rw [← h.values]; exact Discover.side h.count h.clean.mid (by omega) h.first h.ok,
    CleanScan.direct h.clean h.prior, m,is,h.clean,h.prior,.inl h.clean_end⟩

theorem Tables.inputs {c : Shape} {s : MachineState} (h : Tables c s) :
    Discover.Memory c.toConfig s ∧ CleanScan.Memory c.clean s ∧
      CleanScan.Separated c.clean s (2*c.t) c.l ∧ CleanScan.Separated c.clean s (2*c.t+1) c.r := by
  obtain ⟨_,_,_,l⟩ := h.left
  obtain ⟨_,_,_,r⟩ := h.right
  obtain ⟨a,b,d⟩ := l.inputs
  obtain ⟨u,v,w⟩ := r.inputs
  exact ⟨⟨a,u,h.mask,h.cap,h.ptr,h.mid⟩,⟨b,v,h.mask,h.cap,h.ptr,h.mid⟩,d,w⟩

theorem Child.lift {c : Shape} {s u : MachineState} {t m : ℕ} {fs is : List ℕ}
    {xs : List Node} {ys : List VT} (h : Child c s t m fs is xs ys)
    (row : ∀ k, k < 14 → u.getMem (rowAddr t k) = s.getMem (rowAddr t k))
    (val : ∀ i, i < 160000 → i < c.lo → value u i = value s i)
    (first : Batch.Segment u firstBase m fs) (clean : Batch.Segment u cleanBase m is) :
    Child c u t m fs is xs ys := by
  have v := h.clean
  refine ⟨(row _ (by decide)).trans h.count,first,?_,h.ok,h.first_end,
    ⟨v.len,v.bound,by rw [row _ (by decide),v.mid],(row _ (by decide)).trans v.count,
    clean,?_⟩,h.prior,h.clean_end⟩
  · exact (List.map_congr_left fun i hi => val _ (h.ok i hi).2.1 (h.ok i hi).2.2).trans h.values
  · intro k hk x hx
    obtain ⟨pos,bound,node⟩ := v.nodes k hk x hx
    exact ⟨pos,bound,(val _ bound (h.prior _ (List.getElem_mem hk))).trans node.1,node.2⟩

theorem Child.after {c : Shape} {s w : MachineState} {t m idx : ℕ} {fs is : List ℕ}
    {xs : List Node} {ys : List VT} (h : Child c s t m fs is xs ys)
    (ht : t < 1024) (ne : t ≠ c.t) (fr : Preserved s w (slot c) c.t idx)
    (hp : 8609064 ≤ (slot c).toNat) (hidx : c.lo ≤ idx) :
    Child c w t m fs is xs ys := by
  have size := c.fits
  have bound := h.first_end
  refine h.lift ?_ (fun i hi l => fr.values i hi (by omega))
    (fr.segment hp h.first (.inl rfl) (by omega)) (fr.segment hp h.clean.segment (.inr rfl) h.clean.bound)
  intro k hk
  have := row_nat ht hk
  exact fr.rows _ (by omega) (by omega)
    (Init.row_distinct ht c.toConfig.range hk (by decide) (.inl ne))

theorem Preserved.stack {c : Shape} {s w : MachineState} {idx : ℕ}
    (fr : Preserved s w (slot c) c.t idx) (hp : 8609064 ≤ c.p.toNat)
    (d : Word) (hd : c.p.toNat ≤ d.toNat) : w.getMem d = s.getMem d := by
  obtain ⟨room,eq,_⟩ := slot_eq hp
  rw [← eq,cell_nat room le_rfl] at hd
  apply fr.common _ _ (by omega)
  rw [← eq,cell_nat room le_rfl] at hp
  omega

theorem Tables.after {c : Shape} {a : Init.Args} {s w : MachineState} {idx lo : ℕ}
    (h : Tables c s) (ct : Context c a lo)
    (fr : Preserved s w (slot c) c.t idx) (hidx : lo ≤ idx) : Tables c w := by
  have ht := c.branch
  have hi := c.right
  have le := ct.base.symm.le.trans hidx
  obtain ⟨_,_,_,l⟩ := h.left
  obtain ⟨_,_,_,r⟩ := h.right
  have stack (k : ℕ) (hk : k ≤ 16) :=
    fr.stack ct.above (cell c.p k) (by rw [cell_nat c.stack hk];omega)
  exact ⟨⟨_,_,_,l.after (by omega) (by omega) fr ct.floor le⟩,
    ⟨_,_,_,r.after hi (by omega) fr ct.floor le⟩,
    (fr.row (k:=1) (by decide) (by decide)).trans h.mask,
    (fr.row (k:=0) (by decide) (by decide)).trans h.cap,
    (stack _ (by decide)).trans h.ptr,(stack _ (by decide)).trans h.mid⟩

theorem earlier {s : MachineState} {m n k x b : ℕ} {ids : List ℕ} {d : Word} (r : room32 b 86000)
    (rows : 1246360 ≤ d.toNat) (hi : d.toNat < 1361064) (above : 1361064 ≤ b)
    (bound : m+ids.length ≤ n) (fit : n+k < 86000) (h : Batch.Segment s b m ids) :
    Batch.Segment ((s.setMem d (word (k+1))).setWord32 (ptr32 b (n+k)) (BitVec.ofNat 32 x))
      b m ids := by
  have stable : Stable s (s.setMem d (word (k+1))) 1246360 1361064 := by
    intro q hq
    exact MachineState.getMem_setMem_ne (by rw [ne_eq,BitVec.toNat_eq];omega)
  intro j hj
  rw [Batch.word_away r (by omega) (by omega) (by omega)]
  exact (stable.read32 r (by omega) (by omega)).trans (h j hj)

inductive Posted (c : Shape) (s u : MachineState) : Prop
  | first {k i : ℕ} (hk : k < c.cap) (hm : u.mem = (Discover.written s c.toConfig k i).mem)
  | clean {k i : ℕ} (hk : k < c.cap) (hm : u.mem = (CleanScan.written s c.clean k i).mem)

theorem Posted.frame {c : Shape} {s u : MachineState} (h : Posted c s u) :
    ∃ j b, j < 14 ∧ 10 ≤ j ∧ 7281064 ≤ b ∧ b+4*86000 ≤ 8609064 ∧ Write c s u j b := by
  cases h with
  | first hk hm => exact ⟨10,firstBase,by decide,by decide,by decide,by decide,Discover.written_frame hm hk⟩
  | clean hk hm => exact ⟨11,cleanBase,by decide,by decide,by decide,by decide,CleanScan.written_frame hm hk⟩

theorem Posted.shield {c : Shape} {s u : MachineState} (h : Posted c s u) : Shield s u := by
  obtain ⟨_,_,hj,_,hb,_,f⟩ := h.frame
  exact f.shield hj hb

theorem Child.post {c : Shape} {s u : MachineState} {t m : ℕ} {fs is : List ℕ}
    {xs : List Node} {ys : List VT} (h : Child c s t m fs is xs ys)
    (ht : t < 1024) (ne : t ≠ c.t) (p : Posted c s u) :
    Child c u t m fs is xs ys := by
  obtain ⟨_,_,hj,_,hb,_,f⟩ := p.frame
  have hr := c.toConfig.range
  have hf := c.fits
  have hl := h.first_end
  refine h.lift (fun k hk => f.row hj hb ht hk (.inl ne)) (fun i hi _ => p.shield.value_eq i hi) ?_ ?_
  · cases p with
    | @first k i hk hm =>
      have := row_nat hr (show 10 < 14 by decide)
      exact Discover.seg_mem (earlier (d:=rowAddr c.t 10) (x:=i) (k:=k) firstRoom (by omega) (by omega) (by decide)
        hl (by omega) h.first) hm
    | @clean k i hk hm =>
      have w : Write c s u 11 cleanBase := CleanScan.written_frame hm hk
      exact w.segment (by decide) h.first firstRoom (by decide) (by decide) (by omega)
  · cases p with
    | @first k i hk hm =>
      have w : Write c s u 10 firstBase := Discover.written_frame hm hk
      exact w.segment (by decide) h.clean.segment cleanRoom (by decide) (by decide) h.clean.bound
    | @clean k i hk hm =>
      have := row_nat hr (show 11 < 14 by decide)
      exact BatchJoin.seg_mem (earlier (d:=rowAddr c.t 11) (x:=i) (k:=k) cleanRoom (by omega) (by omega) (by decide)
        h.clean_end (by omega) h.clean.segment) hm

theorem Tables.post {c : Shape} {s u : MachineState} (h : Tables c s)
    (hp : 8609064 ≤ c.p.toNat) (p : Posted c s u) : Tables c u := by
  obtain ⟨_,_,hj,lo,hb,hi,f⟩ := p.frame
  have h1 := c.branch
  have h2 := c.right
  obtain ⟨_,_,_,l⟩ := h.left
  obtain ⟨_,_,_,r⟩ := h.right
  have stack (k : ℕ) (hk : k ≤ 16) :=
    f.stack hj hi hp (cell c.p k) (by rw [cell_nat c.stack hk];omega)
  have row (k : ℕ) (hk : k ≤ 1) :=
    f.row hj hb c.toConfig.range (k:=k) (by omega) (.inr (by omega))
  exact ⟨⟨_,_,_,l.post (by omega) (by omega) p⟩,⟨_,_,_,r.post h2 (by omega) p⟩,
    (row _ (by decide)).trans h.mask,(row _ (by decide)).trans h.cap,
    (stack _ (by decide)).trans h.ptr,(stack _ (by decide)).trans h.mid⟩



open Batch BatchJoin Search.Insert
open Replay (Entry Probe)

structure Site (c : Shape) (e : MachineState) (a : Init.Args) (lo : ℕ) : Prop
    extends Context c a lo where
  stack : e.getReg .x2 = cell c.p 16
  link : Batch.Link (e.getReg .x1)
  endId : lo+2*c.cap < 160000

structure Row (c : Shape) (e s : MachineState) (lo : ℕ) (m : List Entry) : Prop where
  saved : Batch.Saved e s c.p
  mid : s.getMem (rowAddr c.t 5) >>> 1 = word c.mid
  tables : Tables c s
  ledger : Ledger s c.t lo (m.map Prod.snd)
  count : s.getMem (rowAddr c.t 7) = word m.length

structure Live (c : Shape) (e s : MachineState) (lo : ℕ) (m : List Entry) (j : ℕ)
    (ps : List (Node × Node)) (fee : ℕ) : Prop extends Row c e s lo m where
  event : Event c s ps fee
  arrays : ∃ fs is, Lists c s fs is ∧ Log c s lo m j ps fs is

theorem Row.step {c : Shape} {e s w : MachineState} {lo i : ℕ} {m z : List Entry}
    {a : Init.Args} {key : Node × Node} (h : Row c e s lo m) (ct : Context c a lo)
    (ad : Added c s w lo m z i key) : Row c e w lo z := by
  have fr := ad.saved
  exact ⟨h.saved.move c.stack (fun q hq => fr.stack ct.above q (by omega)),
    by rw [fr.row (k:=5) (by decide) (by decide),h.mid],
    h.tables.after ct fr (by omega),ad.ledger,ad.count⟩

theorem Row.post {c : Shape} {e s u : MachineState} {lo : ℕ} {m : List Entry}
    (h : Row c e s lo m) (hp : 8609064 ≤ c.p.toNat) (bound : lo+m.length ≤ 160000)
    (p : Posted c s u) : Row c e u lo m := by
  obtain ⟨_,_,hj,low,hb,hi,f⟩ := p.frame
  have row (k : ℕ) (hk : k ≤ 7) :=
    f.row hj hb c.toConfig.range (k:=k) (by omega) (.inr (by omega))
  exact ⟨h.saved.move c.stack (fun q hq => f.stack hj hi hp q (by omega)),
    by rw [row _ (by decide),h.mid],h.tables.post hp p,
    p.shield.ledger h.ledger (by simpa using bound),(row _ (by decide)).trans h.count⟩

theorem Live.complete {c : Shape} {e s : MachineState} {lo j fee : ℕ} {m : List Entry}
    {a : Init.Args} (h : Live c e s lo m j [] fee) (site : Site c e a lo)
    (unique : (m.map Prod.fst).Nodup) (sz : m.length ≤ 2*c.cap) :
    ∃ fs is, Complete c e s lo m fs is := by
  obtain ⟨fs,is,arr,log⟩ := h.arrays
  obtain ⟨ok,content,clean⟩ := log.end_rows unique
  have size := site.endId
  have bounds := log.bounds
  have fit := c.fits
  exact ⟨fs,is,h.saved,site.stack,site.link,site.above,h.mid,h.ledger,site.pos,by omega,
    arr.count,by omega,arr.first,ok,content,clean,arr.total,arr.clean⟩

theorem held {c : Shape} {s w : MachineState} {m z : List Entry} {x : Node}
    {i a lo : ℕ} {key : Node × Node} {args : Init.Args} (ct : Context c args lo)
    (ad : Added c s w lo m z i key) (ha : a < c.lo) (lt : a < 160000)
    (v : (KeyRoot.stored s a).Holds x) : (KeyRoot.stored w a).Holds x := by
  have ne : a ≠ lo+m.length := by have := ct.base;omega
  exact ⟨(ad.saved.values a lt ne).trans v.1,v.2⟩

theorem first_id {c : Shape} {s : MachineState} {d a b j : ℕ} {x y : Node}
    (r : Discover.Requested c.toConfig s d a b j (Discover.order d x y)) :
    a < 160000 ∧ (KeyRoot.stored s a).Holds x := by
  by_cases h : d%2 = 0
  · simpa only [Discover.order,if_pos h] using And.intro r.left r.first
  · simpa only [Discover.order,if_neg h] using And.intro r.right r.second



open Batch BatchJoin Search.Insert
open Replay (Entry Probe)

theorem Log.before {c : Shape} {s : MachineState} {lo j : ℕ} {m : List Entry}
    {key : Node × Node} {ps : List (Node × Node)} {fs is : List ℕ}
    (h : Log c s lo m j ((key::ps)++Replay.keys c.pairs) fs is) : is = [] := by
  have g := h.length
  rw [List.length_append,List.length_cons,Replay.keys,List.length_map] at g
  have n := h.split
  have m := h.size
  exact List.length_eq_zero_iff.mp (by omega)

theorem back_first {c : Shape} {e s w : MachineState} {lo j i : ℕ}
    {a : Init.Args} {m z : List Entry} {key : Node × Node} {ps : List (Node × Node)}
    {d arg b k n : ℕ} {x y : Node} {fs is : List ℕ}
    (ct : Context c a lo) (row : Row c e w lo z)
    (ad : Added c s w lo m z i key) (size : lo+m.length < 160000)
    (sz : lo+z.length ≤ 160000)
    (arr : Lists c w fs is) (log : Log c s lo m j ((key::ps)++Replay.keys c.pairs) fs is)
    (r : Discover.Requested c.toConfig s d arg b k key) (hd : d < c.toConfig.count)
    (hx : (c.toConfig.X d)[d/2]? = some x) (ord : key = Discover.order d x y)
    (tail : ps = (Discover.suffix c.toConfig d k x).take (c.cap-(n+1)))
    (count : fs.length = n) (room : n < c.cap) :
    ∃ u l fee, Steps keygenImage w l l u ∧ Posted c w u ∧
      Live c e u lo z (j+1) (ps++Replay.keys c.pairs) fee ∧
      l+fee ≤ 21+Discover.remaining c.toConfig d k+21*ps.length+c.cleanCost := by
  subst n key
  have blank := log.before
  subst is
  have val := first_id r
  have hv := held ct ad r.priorA val.1 val.2
  let v := Discover.written w c.toConfig fs.length i
  have post : Posted c w v := .first room rfl
  have mem := row.tables.post ct.above post
  have lists : Lists c v (fs++[i]) [] := arr.first_write room (by simp) rfl
  have after : Second c v := ⟨mem.inputs.2.1,lists.total⟩
  obtain ⟨u,l,fee,steps,hm,ev,cost⟩ :=
    first_back (c:=c) r hd hx tail (slot_eq ct.above).2.1 ad.returned
      row.tables.inputs.1 ct.above mem.inputs.1 after hv arr.count room
  have pub : Posted c w u := .first room hm
  exact ⟨_,_,_,steps,pub,⟨row.post ct.above sz pub,ev,fs++[i],[],
    arr.first_write room (by simp) hm,(log.first ad size).move sz pub.shield.value_eq⟩,cost⟩

theorem back_clean {c : Shape} {e s w : MachineState} {lo j i : ℕ}
    {a : Init.Args} {m z : List Entry} {p : VT × VT} {ps : List (VT × VT)}
    {d arg b k n : ℕ} {fs is : List ℕ}
    (ct : Context c a lo) (row : Row c e w lo z)
    (ad : Added c s w lo m z i (nodes p)) (size : lo+m.length < 160000)
    (sz : lo+z.length ≤ 160000)
    (arr : Lists c w fs is) (log : Log c s lo m j (Replay.keys (p::ps)) fs is)
    (r : CleanScan.Requested c.clean s d k arg b p) (hd : c.l[d]? = some p.1)
    (hk : c.r[k]? = some p.2)
    (tail : ps = (CleanScan.suffix c.clean d k p.1).take (c.cap-(n+1)))
    (count : is.length = n) (room : n < c.cap) :
    ∃ u l fee, Steps keygenImage w l l u ∧ Posted c w u ∧
      Live c e u lo z (j+1) (Replay.keys ps) fee ∧
      l+fee ≤ 15+CleanScan.restCharge c.clean d k+20*ps.length+c.exitCost := by
  subst n
  have hv := held ct ad r.priorA r.left r.first
  have len := clean_sub (c:=c) r hd hk tail room
  obtain ⟨_,sc,hl,hr⟩ := row.tables.inputs
  obtain ⟨u,l,fee,steps,hm,ev,cost⟩ :=
    clean_back (c:=c) r hd tail (slot_eq ct.above).2.1 ad.returned sc ct.above hl hr hv arr.total room
  have pub : Posted c w u := .clean room hm
  exact ⟨_,_,_,steps,pub,⟨row.post ct.above sz pub,ev,fs,is++[i],
    arr.clean_write log.bounds.1 room hm,(log.clean ad size len).move sz pub.shield.value_eq⟩,cost⟩

theorem Live.back {c : Shape} {e s w : MachineState} {lo j i fee : ℕ}
    {a : Init.Args} {m z : List Entry} {key : Node × Node} {ps : List (Node × Node)}
    (h : Live c e s lo m j (key::ps) fee) (ct : Context c a lo)
    (ad : Added c s w lo m z i key) (size : lo+m.length < 160000)
    (sz : lo+z.length ≤ 160000) :
    ∃ u l f, Steps keygenImage w l l u ∧ Posted c w u ∧ Live c e u lo z (j+1) ps f ∧ l+f ≤ fee := by
  obtain ⟨row,ev,fs,is,arr,log⟩ := h
  have lists := arr.after ad.saved ct.floor log.bounds.1 log.bounds.2
  have nxt := row.step ct ad
  cases ev with
  | first r hd hx _ ord tail count room =>
    exact back_first ct nxt ad size sz lists log r hd hx ord tail
      (same_count (c:=c) arr.count count log.bounds.1 room) room
  | clean r hi hj tail count room =>
    exact back_clean ct nxt ad size sz lists log r hi hj tail
      (same_count (c:=c) arr.total count log.bounds.2 room) room


open Batch BatchJoin Search.Insert
open Replay (Entry Probe)
open Batch.Cache
open S2769 (addM)

/-- The obligations of the shared dictionaries. The scanner supplies the
registers, the active row, the keys, and the first/clean index discipline. -/
abbrev World := MachineState → List Entry → Prop

structure Support (c : Shape) (a : Init.Args) (lo : ℕ) (b : Schedule) (W : World) : Prop where
  prior : b.prior ≤ b.limit
  cap : b.limit = c.cap
  data : ∀ s m, W s m → m.length < 2*c.cap →
    Data c a s lo m.length (b.fee m.length)
  spare : ∀ s m, W s m → m.length < 2*c.cap →
    ∃ fee, Spare s lo (lo+m.length) (lo+2*c.cap) fee
  chain : ∀ s m key ps fee, W s m → m.length < 2*c.cap → Event c s (key::ps) fee →
    ∃ is, Chain s c.t (input s lo m.length) is ∧
      Bounds s (input s lo m.length) is m b.pre b.post b.side b.bits
  update : ∀ s w u m z key ps fee d r is i, W s m → Event c s (key::ps) fee →
    Chain s c.t (input s lo m.length) is → Added c s w lo m z i key →
    Effect s (slot c) a (input s lo m.length) is m
      (b.fee m.length) d w z r → Posted c w u → z.length ≤ 2*c.cap → W u z

structure Closed (c : Shape) (e : MachineState) (b : Schedule) (W : World)
    (keep : ℕ) (u : MachineState) (m : List Entry) (r : ℕ) : Prop where
  returned : Batch.Returned e u
  status : u.getReg .x10 = 0
  rows : Rows u c.t c.mid (Cache.output c.bits c.cap c.L c.R m)
  funds : ∃ j, j ≤ 2*b.limit ∧ m.length ≤ 2*b.limit ∧ b.funded j m.length r keep
  endState : ∃ (s v : MachineState) (is : List ℕ), W s m ∧ v.mem = s.mem ∧
    ResultAt v u c.t c.mid is.length (is.filter (usable v)) ∧
      ∃ fs, Complete c e s c.lo m fs is

theorem run_row {c : Shape} {e s : MachineState} {a : Init.Args} {lo j fee d keep : ℕ}
    {ps : List (Node × Node)} {m : List Entry} {b : Schedule} {W : World}
    (site : Site c e a lo) (world : Support c a lo b W) (xs : List Leaf)
    (h : Live c e s lo m j ps fee) (ws : W s m) (probe : Probe b.prior j m ps)
    (len : j+ps.length ≤ 2*b.limit)
    (fund : b.funded j m.length d (fee+keep)) :
    Reserves keygenImage s (addM (ctx xs) a.k a.i ps m) d (Closed c e b W keep) := by
  have prior := world.prior
  have capEq := world.cap
  induction ps generalizing s m j fee d with
  | nil =>
    have hm := probe.length
    have remain := Schedule.remaining fund (by omega) (by omega)
    obtain ⟨fs,is,complete⟩ := h.complete site probe.unique (by omega)
    obtain ⟨v,u,k,mv,st,hk,ret,status,rows,out⟩ := finish complete h.event
    have done : Closed c e b W keep u m (d-k) := by
      refine ⟨ret,status,rows,⟨j,by omega,by omega,?_⟩,s,v,is,ws,mv,out,fs,site.base ▸ complete⟩
      unfold Schedule.funded at *
      omega
    have go := Reserves.prefix_steps st (Reserves.pure_result m done) le_rfl le_rfl
    rw [Nat.add_sub_of_le (by omega : k ≤ d)] at go
    rw [addM]
    exact go
  | cons key ps ih =>
    rw [List.length_cons] at len
    have hj : j < 2*b.limit := by omega
    have hm := probe.length
    have small : m.length < 2*c.cap := by omega
    have info := world.data s m ws small
    obtain ⟨f,sp⟩ := world.spare s m ws small
    obtain ⟨is,ch,bounds⟩ := world.chain _ _ _ _ _ ws small h.event
    have port := event_port h.event
    have arg := source site.toContext info port
    have pair := table site.toContext ch port
    have eq := port.actual lo m.length
    have low : (input s lo m.length).lo ≤ (input s lo m.length).hi := Nat.le_add_right _ _
    rw [← eq] at probe
    have charge := bounds.charge low probe
    have enough := Schedule.enough prior hj probe fund
    obtain ⟨g,view⟩ := bounds.view
    have call := Cache.run (d:=d) arg low pair view probe.unique (by omega) xs
    rw [eq] at probe call
    rw [add_cons]
    refine call.bind ?_
    intro w z r effect
    have funds := effect.funded charge fund
    rw [← eq] at probe
    have next := effect.probe probe
    have le := next.length
    have sz : z.length ≤ 2*c.cap := by omega
    obtain ⟨i,ad⟩ := added site.toContext info h.ledger sp (by omega) ⟨g,view⟩ effect
    rw [eq] at ad
    have top := site.endId
    obtain ⟨u,k,newFee,st,pub,back,cost⟩ := h.back site.toContext ad info.limit (by omega)
    have wu := world.update _ _ _ _ _ _ _ _ _ _ _ _ ws h.event ch ad effect pub sz
    have balance := Schedule.remaining funds (by omega) (by omega)
    have pay : b.funded (j+1) z.length (r-k) (newFee+keep) := by
      unfold Schedule.funded at *
      omega
    have go := Reserves.prefix_steps st (ih back wu next (by omega) pay) le_rfl le_rfl
    rw [Nat.add_sub_of_le (by omega : k ≤ r)] at go
    exact go


open Batch BatchJoin Search.Insert
open Replay (Entry Probe)
open Batch.Cache
open S2769 (addM)

theorem Row.copy {c : Shape} {e s u : MachineState} {a : Init.Args} {lo : ℕ} {m : List Entry}
    (h : Row c e s lo m) (ct : Context c a lo) (hm : u.mem = s.mem) (sz : lo+m.length < 160000) :
    Row c e u lo m := by
  have fr : Preserved s u (slot c) c.t lo := by
    refine ⟨fun d _ _ => congrFun hm d,fun d _ _ _ => congrFun hm d,?_⟩
    intro i _ _
    simp only [value,MachineState.getMem,hm]
  exact ⟨h.saved.move c.stack (fun q _ => congrFun hm q),
    (congrArg (fun w : Word => w >>> 1) (congrFun hm _)).trans h.mid,h.tables.after ct fr le_rfl,
    h.ledger.move (by simpa using sz) (l:=7281064) (r:=7281064)
      (fun d _ => congrFun hm d) le_rfl,(congrFun hm _).trans h.count⟩

structure Entrance (c : Shape) (e s : MachineState) (lo : ℕ) (m : List Entry) : Prop
    extends Ready c s where
  memory : Row c e (spillLeft s c) lo m
  first : (spillLeft s c).getMem (rowAddr c.t 10) = 0
  clean : (spillLeft s c).getMem (rowAddr c.t 11) = 0
  unique : (m.map Prod.fst).Nodup
  order : (m.map Prod.fst) <+: c.probes

theorem submit {c : Shape} {e s : MachineState} {a : Init.Args} {lo d keep : ℕ}
    {m : List Entry} {b : Schedule} {W : World}
    (site : Site c e a lo) (world : Support c a lo b W) (xs : List Leaf)
    (h : Entrance c e s lo m) (init : ∀ u : MachineState, u.mem = (spillLeft s c).mem → W u m)
    (prior : b.prior = m.length) (fund : b.funded 0 m.length d (c.initialCost+keep)) :
    Reserves keygenImage s (addM (ctx xs) a.k a.i c.probes m) d (Closed c e b W keep) := by
  have capEq := world.cap
  have pr := world.prior
  have endId := site.endId
  obtain ⟨mem,scan,_⟩ := h.memory.tables.inputs
  obtain ⟨u,k,fee,steps,mu,ev,cost⟩ := initial h.toReady mem ⟨scan,h.clean⟩ h.first
  have hu : Live c e u lo m 0 c.probes fee :=
    ⟨h.memory.copy site.toContext mu (by omega),ev,[],[],
      Lists.empty ((congrFun mu _).trans h.first) ((congrFun mu _).trans h.clean),Log.start _ _ _ _⟩
  have start := Replay.probe_start h.unique h.order
  rw [← prior] at start
  have len : 0 + c.probes.length ≤ 2*b.limit := by
    rw [Nat.zero_add,capEq]
    exact Replay.probes_length _ _ _ _
  have hr := Schedule.remaining fund (by omega) (by omega)
  have charge : b.funded 0 m.length (d-k) (fee+keep) := by
    unfold Schedule.funded at *
    omega
  have go := Reserves.prefix_steps steps (run_row site world xs hu (init _ mu) start len charge)
    le_rfl le_rfl
  rw [Nat.add_sub_of_le (by omega : k ≤ d)] at go
  exact go


theorem Closed.reserve {c : Shape} {e u : MachineState} {b : Schedule} {W : World}
    {keep r : ℕ} {m : List Entry} (h : Closed c e b W keep u m r) :
    keep + 5*Budget.tri (b.other+2*b.limit) ≤ r + 5*Budget.tri (b.other+m.length) := by
  obtain ⟨j,hj,hk,hf⟩ := h.funds
  have cmp := b.mono hj (le_refl m.length)
  have tri := Budget.tri_mono hk
  have slots := Nat.mul_le_mul_right b.post.lazySlots hk
  unfold Schedule.funded Schedule.full Schedule.work Budget.seenSpent at hf
  unfold Schedule.work Budget.seenSpent at cmp
  omega

theorem merged {c : Shape} {e s : MachineState} {a : Init.Args} {lo d keep : ℕ}
    {m : List Entry} {b : Schedule} {W : World}
    (site : Site c e a lo) (world : Support c a lo b W) (xs : List Leaf)
    (h : Entrance c e s lo m) (init : ∀ u : MachineState, u.mem = (spillLeft s c).mem → W u m)
    (prior : b.prior = m.length) (fund : b.funded 0 m.length d (c.initialCost+keep)) :
    Reserves keygenImage s (Cache.merge xs a c.bits c.cap c.L c.R m) d
      (fun u out r => ∃ z, Closed c e b W keep u z r ∧ (z.map Prod.fst).Nodup ∧
        out = Cache.output c.bits c.cap c.L c.R z) := by
  have st := submit site world xs h init prior fund
  have inv := (Replay.probe_start h.unique h.order).finish (ctx xs) a.k a.i
  have hr := SimRun.inv st inv
  refine SimRun.conseq (SimRun.map (Cache.output c.bits c.cap c.L c.R) hr) le_rfl ?_
  rintro w z cost ⟨v,⟨⟨k,done,ss,sc⟩,last⟩,rfl⟩ _
  exact ⟨k,⟨v,done,last.unique,rfl⟩,ss,sc⟩


open Batch Search.Insert
open Replay (Entry Probe)
open Batch.Cache

def bucket (t : ℕ) (p : Node × Node) :=
  (p.1.toNat + 293*p.2.toNat + 37*t) % 65536

theorem bucket_key (q : Pairs.Params) (t : ℕ) :
    bucket t (Pairs.key q) = Pairs.hash q t := by
  simp only [bucket,Pairs.key,registers,BitVec.toNat_ofNat,Pairs.hash]
  omega

theorem bucket_parity {t b : ℕ} {p : Node × Node}
    (hb : 0 < b) (h : agree b p.1 p.2 = true) : bucket t p % 2 = t%2 := by
  rw [agree,beq_iff_eq] at h
  exact Budget.tag_parity hb h

def routes (c : Shape) (z : ℕ) := c.bits = 0 ∨ z%2 = c.t%2

def inBucket (t z : ℕ) (p : Node × Node) := decide (bucket t p = z)

def localIds (lo hi : ℕ) (i : ℕ) := decide (lo ≤ i ∧ i < hi)

structure Bucket (s : MachineState) (z : ℕ) (ids : List ℕ) : Prop where
  head : s.getWord32 (ptr32 722072 z) = BitVec.ofNat 32 (headId ids)
  links : Links s 6001064 ids

structure LocalEntries (s : MachineState) (lo : ℕ) (m : List Entry) : Prop where
  children : ∀ i, lo ≤ i → i < lo+m.length → ∀ b, Pairs.child s i b < lo
  keys : ∀ i, lo ≤ i → i < lo+m.length → (Pairs.pairAt s i,value s i) ∈ m

structure Zone (c : Shape) (s : MachineState) (lo : ℕ) (b : Schedule) (m : List Entry)
    (z : ℕ) (ids : List ℕ) : Prop where
  data : Bucket s z ids
  gap : ∀ i ∈ ids, i < lo+m.length ∨ lo+2*c.cap ≤ i
  earlier : (ids.filter fun i => decide (i < lo)).length ≤ Budget.compatible b.side b.bits b.pre.tags
  later : 2*(ids.filter fun i => decide (lo+m.length ≤ i)).length ≤
    Budget.compatible b.side b.bits b.post.tags
  keys : ((ids.filter (localIds lo (lo+m.length))).map (Pairs.pairAt s)) =
    (m.map Prod.fst).reverse.filter (inBucket c.t z)

structure Bank (c : Shape) (s : MachineState) (lo : ℕ) (b : Schedule) (m : List Entry) : Prop
    extends LocalEntries s lo m where
  chains : ∀ z, z < 65536 → routes c z → ∃ ids, Zone c s lo b m z ids


theorem Bank.call {c : Shape} {s : MachineState} {lo : ℕ} {b : Schedule}
    {m : List Entry} {key : Node × Node} (h : Bank c s lo b m) (bound : lo ≤ 160000)
    (port : Port c s key) :
    ∃ is, Chain s c.t (input s lo m.length) is ∧
      Bounds s (input s lo m.length) is m b.pre b.post b.side b.bits := by
  let q := input s lo m.length
  have r : routes c (Pairs.hash q c.t) := by
    rw [← bucket_key,port.actual]
    by_cases hz : c.bits = 0
    · exact .inl hz
    · exact .inr (bucket_parity (by omega : 0 < c.bits) port.compatible)
  obtain ⟨ids,w⟩ := h.chains _ (Pairs.hash_lt q c.t) r
  refine ⟨ids,⟨w.data.head,w.data.links,?_⟩,⟨inBucket c.t (Pairs.hash q c.t),
    ?_,w.keys,h.keys⟩,w.earlier,w.later⟩
  · intro i _ hi v
    change decide (lo ≤ i ∧ i < lo+m.length) = true at hi
    obtain ⟨l,r⟩ := of_decide_eq_true hi
    exact (h.children i l r v).trans_le bound
  · exact decide_eq_true (bucket_key q c.t)


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache

def retain (s w : MachineState) (lo k : ℕ) :=
  ∀ i, lo ≤ i → i < lo+k → Pairs.pairAt w i = Pairs.pairAt s i

theorem retain.map {s w : MachineState} {lo k : ℕ} (keep : retain s w lo k) (ids : List ℕ) :
    (ids.filter (localIds lo (lo+k))).map (Pairs.pairAt w) =
      (ids.filter (localIds lo (lo+k))).map (Pairs.pairAt s) := by
  apply List.map_congr_left
  intro i h
  obtain ⟨l,r⟩ := of_decide_eq_true (List.mem_filter.mp h).2
  exact keep i l r

theorem Zone.same {c : Shape} {s w : MachineState} {lo z : ℕ} {b : Schedule}
    {m : List Entry} {ids : List ℕ} (h : Zone c s lo b m z ids)
    (keep : retain s w lo m.length) (chain : Bucket w z ids) : Zone c w lo b m z ids :=
  ⟨chain,h.gap,h.earlier,h.later,(keep.map ids).trans h.keys⟩

def attach (z n i : ℕ) (ids : List ℕ) := if z = n then i::ids else ids

theorem Zone.add {c : Shape} {s w : MachineState} {lo z : ℕ} {b : Schedule}
    {m : List Entry} {ids : List ℕ} {key : Node × Node} {x : Node}
    (h : Zone c s lo b m z ids) (room : m.length < 2*c.cap)
    (keep : retain s w lo m.length) (now : Pairs.pairAt w (lo+m.length) = key)
    (chain : Bucket w z (attach z (bucket c.t key) (lo+m.length) ids)) :
    Zone c w lo b (m++[(key,x)]) z (attach z (bucket c.t key) (lo+m.length) ids) := by
  have later : (ids.filter fun i => decide (lo+(m.length+1) ≤ i)) =
      (ids.filter fun i => decide (lo+m.length ≤ i)) := by
    apply List.filter_congr
    intro i hi
    have := h.gap i hi
    simp only [decide_eq_decide]
    omega
  have same : ids.filter (localIds lo (lo+(m.length+1))) =
      ids.filter (localIds lo (lo+m.length)) := by
    apply List.filter_congr
    intro i hi
    have := h.gap i hi
    simp only [localIds,decide_eq_decide]
    omega
  have map := (keep.map ids).trans h.keys
  have fresh : localIds lo (lo+(m.length+1)) (lo+m.length) = true := by
    unfold localIds;exact decide_eq_true (by omega)
  have first : decide (lo+m.length < lo) = false := decide_eq_false (by omega)
  have last : decide (lo+(m.length+1) ≤ lo+m.length) = false := decide_eq_false (by omega)
  refine ⟨chain,?_,?_,?_,?_⟩
  · intro i hi
    rw [List.length_append,List.length_singleton]
    unfold attach at hi
    split at hi
    · rcases List.mem_cons.mp hi with rfl|hi
      · omega
      · have := h.gap i hi;omega
    · have := h.gap i hi;omega
  · unfold attach
    split <;> simpa only [List.filter_cons,first,Bool.false_eq_true,if_false] using h.earlier
  · rw [List.length_append,List.length_singleton]
    unfold attach
    split <;> simpa only [List.filter_cons,last,Bool.false_eq_true,if_false,later] using h.later
  · rw [List.length_append,List.length_singleton,List.map_append,List.map_singleton,
      List.reverse_append,List.reverse_singleton,List.singleton_append,List.filter_cons]
    unfold attach
    dsimp only
    by_cases eq : z = bucket c.t key
    · rw [if_pos eq,if_pos (show inBucket c.t z key = true from decide_eq_true eq.symm),List.filter_cons,if_pos fresh,List.map_cons,
        now,same,map]
    · rw [if_neg eq,if_neg (show ¬ inBucket c.t z key = true from by simp [inBucket,Ne.symm eq]),same,map]


open Queue.World Search.Insert

def argId (s : MachineState) (b : Bool) := firstId (s.getReg (if b then .x12 else .x11))

structure Redirect (s w : MachineState) (i : ℕ) : Prop where
  now : ∀ b, Pairs.child w i b = argId s b
  old : ∀ j, j < 160000 → j ≠ i → ∀ b, Pairs.child w j b = Pairs.child s j b

structure ChainWrite (s w : MachineState) (z id next : ℕ) : Prop where
  heads : ∀ k, k < 65536 → w.getWord32 (ptr32 722072 k) =
    (if k = z then BitVec.ofNat 32 id else s.getWord32 (ptr32 722072 k))
  links : ∀ k, k < 160000 → w.getWord32 (ptr32 6001064 k) =
    (if k = id then BitVec.ofNat 32 next else s.getWord32 (ptr32 6001064 k))

structure ChainsSame (s w : MachineState) : Prop where
  heads : ∀ k, k < 65536 → w.getWord32 (ptr32 722072 k) = s.getWord32 (ptr32 722072 k)
  links : ∀ k, k < 160000 → w.getWord32 (ptr32 6001064 k) = s.getWord32 (ptr32 6001064 k)

theorem redirect_hit {s w : MachineState} {p : Word} {i : ℕ}
    (hit : HitResult s w p i) (hp : 7281064 ≤ p.toNat) (hi : i < 160000) :
    Redirect s w i ∧ ChainsSame s w := by
  obtain ⟨v,sv,mw⟩ := hit.effect
  have frame (d : Word) (small : d.toNat < 7281064) (ne : d.toNat ≠ 1361064+24*i+16) :
      w.getMem d = s.getMem d :=
    (congrFun mw d).trans ((children_mem hi _ _ _ d ne).trans (sv d (by omega)))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro b
    have h : w.getWord32 (childPtr i b) =
        (setChildren v i (s.getReg .x11) (s.getReg .x12)).getWord32 (childPtr i b) := by
      simp only [MachineState.getWord32,MachineState.getMem,mw]
    rw [Pairs.child,h,read_children hi,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
    cases b <;> rfl
  · intro j hj hne b
    rw [Pairs.child,MachineState.getWord32,frame]
    · rfl
    all_goals rw [child_align hj b];omega
  · intro k hk
    rw [MachineState.getWord32,frame]
    · rfl
    all_goals rw [alignToDword_toNat,ptr32_nat Pairs.roomHead hk.le];omega
  · intro k hk
    rw [MachineState.getWord32,frame]
    · rfl
    all_goals rw [alignToDword_toNat,ptr32_nat Pairs.roomNext hk.le];omega

theorem redirect_miss {s w : MachineState} {p : Word} {q : Pairs.Params}
    {a : Init.Args} {is : List ℕ} {x : Node} (miss : MissResult s p a q is w x)
    (ht : a.t < 1024) (hp : 7281064 ≤ p.toNat) (hi : q.hi < 160000) :
    Redirect s w q.hi ∧ ChainWrite s w (Pairs.hash q a.t) q.hi (headId is) := by
  obtain ⟨m,n,hm,hbind,hleft,hright,v,hhash,hcreated⟩ := miss
  let z := Pairs.hash q a.t
  have hz : z < 65536 := Pairs.hash_lt _ _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro b
    have hva : v.getReg .x14 = s.getReg .x12 := (hhash.regs .x14 (by decide)).trans hright
    have hvb : v.getReg .x15 = s.getReg .x11 := (hhash.regs .x15 (by decide)).trans hleft
    rw [Pairs.child,created_pair_child hcreated ht hi,hva,hvb,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth]
    cases b <;> rfl
  · intro i hb hne b
    have post := completed_publication ⟨v,hhash,hcreated⟩ ht hi hp
    rw [publication_old_child post ht hb hne b]
    unfold Pairs.child
    have addr := child_align hb b
    rw [MachineState.getWord32,bind_region hi hz hbind _ (by omega) (by omega),
      hm _ (by omega)]
    rfl
  · intro k hk
    rw [created_pair_reads hcreated ht hi Pairs.roomHead hk (by decide) (by decide) (by decide) (by decide),
      hhash.mem.read32 Pairs.roomHead hk (Or.inl (by omega)),
      show n.getWord32 (ptr32 722072 k) = (prepend m 6001064 722072 q.hi z (headId is)).getWord32
        (ptr32 722072 k) from by simp only [MachineState.getWord32,MachineState.getMem,hbind,z],
      prepend_pair_head hi hz hk,hm.read32 Pairs.roomHead hk (Or.inl (by omega))]
  · intro k hk
    rw [created_pair_reads hcreated ht hi Pairs.roomNext hk (by decide) (by decide) (by decide) (by decide),
      hhash.mem.read32 Pairs.roomNext hk (Or.inl (by omega)),
      show n.getWord32 (ptr32 6001064 k) = (prepend m 6001064 722072 q.hi z (headId is)).getWord32
        (ptr32 6001064 k) from by simp only [MachineState.getWord32,MachineState.getMem,hbind,z],
      prepend_pair_next hi hz hk,hm.read32 Pairs.roomNext hk (Or.inl (by omega))]



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache

theorem links_eq {s w : MachineState} {ids : List ℕ}
    (h : Links s 6001064 ids) (same : ∀ i ∈ ids, i < 160000 →
      w.getWord32 (ptr32 6001064 i) = s.getWord32 (ptr32 6001064 i)) :
    Links w 6001064 ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨a,b,c,d⟩ := h
    exact ⟨a,b,(same _ (by simp) b).trans c,ih d (fun j hj => same _ (List.mem_cons_of_mem _ hj))⟩

theorem ChainsSame.bucket {s w : MachineState} {z : ℕ} {ids : List ℕ}
    (h : ChainsSame s w) (hz : z < 65536) (b : Bucket s z ids) : Bucket w z ids :=
  ⟨(h.heads z hz).trans b.head,links_eq b.links (fun i _ => h.links i)⟩

theorem ChainWrite.bucket {s w : MachineState} {z i next k : ℕ} {ids : List ℕ}
    (h : ChainWrite s w z i next) (hz : k < 65536) (b : Bucket s k ids)
    (hi : i < 160000) (pos : 0 < i) (free : i ∉ ids)
    (prev : k = z → next = headId ids) : Bucket w k (attach k z i ids) := by
  have old : Links w 6001064 ids := links_eq b.links (by
    intro j hj bound
    have ne : j ≠ i := by intro he;exact free (he ▸ hj)
    rw [h.links j bound,if_neg ne])
  by_cases eq : k = z
  · rw [attach,if_pos eq]
    exact ⟨by rw [h.heads _ hz,if_pos eq];rfl,pos,hi,by rw [h.links _ hi,if_pos rfl,prev eq],old⟩
  · rw [attach,if_neg eq]
    exact ⟨by rw [h.heads _ hz,if_neg eq];exact b.head,old⟩

theorem Posted.maps {c : Shape} {s u : MachineState} (h : Posted c s u) :
    ChainsSame s u ∧ ∀ i, i < 160000 → ∀ b, Pairs.child u i b = Pairs.child s i b := by
  obtain ⟨j,b,hj,_,hb,_,f⟩ := h.frame
  have ht := c.toConfig.range
  have keep (d : Word) (lo : d.toNat < 1246360 ∨ 1361064 ≤ d.toNat)
      (hi : d.toNat < 7281064) : u.getMem d = s.getMem d :=
    f d (by rw [ne_eq,BitVec.toNat_eq,row_nat ht hj];omega) (.inl (by omega))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k hk
    rw [MachineState.getWord32,keep]
    · rfl
    all_goals rw [alignToDword_toNat,ptr32_nat Pairs.roomHead hk.le];omega
  · intro k hk
    rw [MachineState.getWord32,keep]
    · rfl
    all_goals rw [alignToDword_toNat,ptr32_nat Pairs.roomNext hk.le];omega
  · intro i hi side
    rw [Pairs.child,MachineState.getWord32,keep]
    · rfl
    all_goals rw [child_align hi side];omega

theorem LocalEntries.keep {s w : MachineState} {lo : ℕ} {m : List Entry}
    (h : LocalEntries s lo m) (bound : lo+m.length ≤ 160000)
    (same : ∀ i, lo ≤ i → i < lo+m.length → ∀ b, Pairs.child w i b = Pairs.child s i b)
    (values : ∀ i, i < lo+m.length → value w i = value s i) :
    LocalEntries w lo m ∧ retain s w lo m.length := by
  have keep : retain s w lo m.length := by
    intro i l r
    have step (b : Bool) : value w (Pairs.child w i b) = value s (Pairs.child s i b) := by
      rw [same i l r b,values _ (by have := h.children _ l r b;omega)]
    exact Prod.ext (step false) (step true)
  exact ⟨⟨fun i l r b => (same i l r b).symm ▸ h.children i l r b,fun i l r => by
    rw [keep i l r,values _ r];exact h.keys _ l r⟩,keep⟩

theorem Bank.post {c : Shape} {s u : MachineState} {lo : ℕ} {b : Schedule} {m : List Entry}
    (h : Bank c s lo b m) (bound : lo+m.length ≤ 160000) (pub : Posted c s u) :
    Bank c u lo b m := by
  obtain ⟨maps,children⟩ := pub.maps
  obtain ⟨localEntries,keep⟩ := h.toLocalEntries.keep bound
    (fun i _ hi => children i (by omega)) (fun i hi => pub.shield.value_eq i (by omega))
  refine ⟨localEntries,?_⟩
  intro z hz hr
  obtain ⟨ids,hz'⟩ := h.chains z hz hr
  exact ⟨ids,hz'.same keep (maps.bucket hz hz'.data)⟩


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache

theorem event_prior {c : Shape} {s : MachineState} {fee : ℕ}
    {key : Node × Node} {ps : List (Node × Node)} (h : Event c s (key::ps) fee) :
    ∀ b, argId s b < c.lo := by
  cases h with
  | @first d a b k n x y p ps r _ _ _ _ _ _ _ =>
    have le : (Discover.order d a b).1 < c.lo ∧ (Discover.order d a b).2 < c.lo := by
      unfold Discover.order;split
      · exact ⟨r.priorA,r.priorB⟩
      · exact ⟨r.priorB,r.priorA⟩
    intro side
    cases side
    · change firstId (s.getReg .x11) < _
      rw [r.push.left,id_eq r.left];exact le.1
    · change firstId (s.getReg .x12) < _
      rw [r.push.rightArg,id_eq r.right];exact le.2
  | clean r _ _ _ _ _ =>
    intro side
    cases side
    · change firstId (s.getReg .x11) < _
      rw [r.push.leftArg,id_eq r.left];exact r.priorA
    · change firstId (s.getReg .x12) < _
      rw [r.push.rightArg,id_eq r.right];exact r.priorB

theorem Redirect.key {s w : MachineState} {lo n i : ℕ} (r : Redirect s w i)
    (low : ∀ b, argId s b < lo)
    (val : ∀ j, j < lo → value w j = value s j) :
    Pairs.pairAt w i = Pairs.key (input s lo n) := by
  have step (b : Bool) : value w (Pairs.child w i b) = value s (argId s b) := by
    rw [r.now,val _ (low b)]
  exact Prod.ext (step false) (step true)

theorem Redirect.old_key {s w : MachineState} {lo i k : ℕ} {m : List Entry}
    (r : Redirect s w i) (entries : LocalEntries s lo m)
    (l : lo ≤ k) (hi : k < lo+m.length) (fit : lo+m.length ≤ 160000)
    (ne : k ≠ i) (val : ∀ j, j < lo → value w j = value s j) :
    Pairs.pairAt w k = Pairs.pairAt s k := by
  have step (b : Bool) : value w (Pairs.child w k b) = value s (Pairs.child s k b) := by
    rw [r.old k (by omega) ne b,val _ (entries.children _ l hi b)]
  exact Prod.ext (step false) (step true)

theorem Bank.hit {c : Shape} {s w : MachineState} {lo i : ℕ} {b : Schedule}
    {m : List Entry} (h : Bank c s lo b m) (fit : lo+m.length ≤ 160000)
    (r : Redirect s w i) (maps : ChainsSame s w) (low : ∀ b, argId s b < lo)
    (old : Pairs.pairAt s i = Pairs.key (input s lo m.length))
    (values : ∀ j, j < lo+m.length → value w j = value s j) :
    Bank c w lo b m := by
  have val (j : ℕ) (hj : j < lo) := values j (by omega)
  have keep : retain s w lo m.length := by
    intro k l hi
    by_cases eq : k = i
    · subst k;exact (r.key low val).trans old.symm
    · exact r.old_key h.toLocalEntries l hi fit eq val
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k l hi side
    by_cases eq : k = i
    · subst k;rw [r.now];exact low _
    · rw [r.old k (by omega) eq];exact h.children k l hi side
  · intro k l hi
    rw [keep k l hi,values _ hi];exact h.keys k l hi
  · intro z hz hr
    obtain ⟨ids,zone⟩ := h.chains z hz hr
    exact ⟨ids,zone.same keep (maps.bucket hz zone.data)⟩

theorem Bank.miss {c : Shape} {s w : MachineState} {lo : ℕ} {b : Schedule}
    {m : List Entry} {is : List ℕ} {x : Node}
    (h : Bank c s lo b m) (fit : lo+m.length < 160000) (pos : 0 < lo)
    (room : m.length < 2*c.cap) (r : Redirect s w (lo+m.length))
    (maps : ChainWrite s w (Pairs.hash (input s lo m.length) c.t) (lo+m.length) (headId is))
    (src : Chain s c.t (input s lo m.length) is)
    (low : ∀ b, argId s b < lo) (new : value w (lo+m.length) = x)
    (values : ∀ j, j < lo+m.length → value w j = value s j) :
    Bank c w lo b (m++[(Pairs.key (input s lo m.length),x)]) := by
  have val (j : ℕ) (hj : j < lo) := values j (by omega)
  have key := r.key (n:=m.length) low val
  have same (i : ℕ) (_l : lo ≤ i) (hi : i < lo+m.length) :=
    r.old i (by omega) hi.ne
  obtain ⟨prior,keep⟩ := h.toLocalEntries.keep fit.le same values
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i l hi side
    rw [List.length_append,List.length_singleton] at hi
    by_cases eq : i = lo+m.length
    · subst i;rw [r.now];exact low _
    · exact prior.children _ l (by omega) side
  · intro i l hi
    rw [List.length_append,List.length_singleton] at hi
    by_cases eq : i = lo+m.length
    · subst i;rw [key,new];simp
    · exact List.mem_append_left _ (prior.keys _ l (by omega))
  · intro z hz hr
    obtain ⟨ids,zone⟩ := h.chains _ hz hr
    refine ⟨_,zone.add room keep key ?_⟩
    rw [bucket_key]
    refine maps.bucket hz zone.data fit (by omega) ?_ ?_
    · intro hi
      have := zone.gap _ hi
      omega
    · intro he
      subst z
      have uniq := chains_unique src.links zone.data.links (src.head.symm.trans zone.data.head)
      rw [uniq]


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache

theorem Bank.update {c : Shape} {s w u : MachineState} {lo fee d r : ℕ} {b : Schedule}
    {a : Init.Args} {m z : List Entry} {is : List ℕ} {key : Node × Node} {ps : List (Node × Node)}
    (ct : Context c a lo) (h : Bank c s lo b m) (small : m.length ≤ 2*c.cap)
    (fit : lo+2*c.cap < 160000) (ev : Event c s (key::ps) fee)
    (src : Chain s c.t (input s lo m.length) is)
    (effect : Effect s (slot c) a (input s lo m.length) is m (b.fee m.length) d w z r)
    (pub : Posted c w u) (size : z.length ≤ 2*c.cap) : Bank c u lo b z := by
  have hp := (slot_eq ct.above).2.2
  have low : ∀ b, argId s b < lo := by rw [ct.base];exact event_prior ev
  apply Bank.post _ (by omega) pub
  obtain ⟨i,_,hi,hit|miss⟩ := effect
  · obtain ⟨x,_,_,⟨hw,look⟩,eq,_⟩ := hit
    subst z
    obtain ⟨redirect,chains⟩ := redirect_hit hw hp hi
    exact h.hit (by omega) redirect chains low (hit_local look).2.2
      (fun j hj => (hit_shield hw hp hi).value_eq _ (by omega))
  · obtain ⟨x,_,rfl,hw,eq,_⟩ := miss
    subst z
    have ht : a.t < 1024 := by rw [ct.tree];exact c.toConfig.range
    obtain ⟨redirect,chains⟩ := redirect_miss hw ht hp hi
    rw [ct.tree] at chains
    obtain ⟨fr,new,_⟩ := miss_preserved hw hp ht hi
    rw [List.length_append,List.length_singleton] at size
    exact h.miss (by omega) ct.pos (by omega) redirect chains src low new
      (fun j hj => fr.values j (by omega) (show j ≠ lo+m.length from hj.ne))



open Batch Search.Insert
open Replay (Entry)
open Batch.Cache

/-- Advancing the local high-water mark increases the measured lookup fee
by exactly the sixteen cycles held for that link in the seen-table reserve. -/
theorem reserve_buckets {s : MachineState} {b : Schedule} {lo n t : ℕ}
    (sp : Spare s lo (lo+n) (lo+2*b.limit) (b.fee (2*b.limit))) (le : n ≤ 2*b.limit) :
    Buckets s t lo (lo+n) (b.fee n) := by
  intro x y
  obtain ⟨ids,head,links,space,cost⟩ := sp _ (Seen.hash_lt x t)
  refine ⟨ids,head,links,?_⟩
  have eq : Seen.totalFee ⟨lo,lo+n,x,y⟩ ids =
      Seen.totalFee ⟨lo,lo+2*b.limit,0,0⟩ ids := by
    unfold Seen.totalFee
    congr 1
    apply List.map_congr_left
    intro i hi
    have h := space _ hi
    have same : i < lo+n ↔ i < lo+2*b.limit := by omega
    simp only [Seen.fee,same]
  rw [eq]
  unfold Schedule.fee Budget.seenCharge at *
  omega

theorem reserve_miss {s w : MachineState} {p : Word} {a : Init.Args} {q : Pairs.Params}
    {is : List ℕ} {x : Node} {stop fee : ℕ}
    (hw : MissResult s p a q is w x) (hp : 7281064 ≤ p.toNat)
    (ht : a.t < 1024) (hi : q.hi < 160000) (hn : 0 < q.lo) (le : q.lo ≤ q.hi)
    (he : q.hi < stop) (hs : Spare s q.lo q.hi stop fee) :
    Spare w q.lo (q.hi+1) stop fee := by
  obtain ⟨v,mem,created⟩ := miss_before hw hi
  have hv := (mem.shield hp).spare hs
  obtain ⟨z,ids,hlo,hhi,_,hd,_,hm⟩ := created.effect
  have hc : Spare v z.lo z.hi stop fee := by rw [hlo,hhi];exact hv
  have inst := Batch.installed hc (by omega) (by omega) (by omega) (by omega) ht hd hm
  rw [hlo,hhi] at inst
  exact inst.spare


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache

structure Index (c : Shape) (a : Init.Args) (lo : ℕ) (b : Schedule)
    (s : MachineState) (m : List Entry) : Prop where
  data : Data c a s lo m.length (b.fee m.length)
  spare : Spare s lo (lo+m.length) (lo+2*c.cap) (b.fee (2*c.cap))
  bank : Bank c s lo b m

theorem Index.next {c : Shape} {e s w u : MachineState} {lo fee d r i : ℕ} {b : Schedule}
    {a : Init.Args} {m z : List Entry} {is : List ℕ} {key : Node × Node} {ps : List (Node × Node)}
    (site : Site c e a lo) (lim : b.limit = c.cap) (h : Index c a lo b s m)
    (ev : Event c s (key::ps) fee) (src : Chain s c.t (input s lo m.length) is)
    (ad : Added c s w lo m z i key)
    (effect : Effect s (slot c) a (input s lo m.length) is m (b.fee m.length) d w z r)
    (pub : Posted c w u) (size : z.length ≤ 2*c.cap) : Index c a lo b u z := by
  have cap := site.endId
  have small := ad.old.length_le.trans size
  have hp := (slot_eq site.above).2.2
  have bank := h.bank.update site.toContext small cap ev src effect pub size
  have spare : Spare u lo (lo+z.length) (lo+2*c.cap) (b.fee (2*c.cap)) := by
    apply pub.shield.spare
    obtain ⟨j,_,hj,hit|miss⟩ := effect
    · obtain ⟨_,_,_,⟨hw,_⟩,eq,_⟩ := hit
      subst z
      exact (hit_shield hw hp hj).spare h.spare
    · obtain ⟨x,_,rfl,hw,eq,_⟩ := miss
      subst z
      rw [List.length_append,List.length_singleton] at size ⊢
      rw [← Nat.add_assoc]
      have ht : a.t < 1024 := by rw [site.tree];exact c.toConfig.range
      exact reserve_miss hw hp ht hj site.pos (Nat.le_add_right _ _)
        (show lo+m.length < lo+2*c.cap by omega) h.spare
  obtain ⟨j,k,hj,low,hk,_,post⟩ := pub.frame
  have row (v : ℕ) (hv : v ≤ 7) :=
    post.row hj hk c.toConfig.range (k:=v) (by omega) (.inr (by omega))
  have prev (v : ℕ) (hv : v ≤ 5) :=
    (row v (by omega)).trans (ad.saved.row (by omega) (by omega))
  refine ⟨⟨(prev _ (by decide)).trans h.data.kind,(prev _ (by decide)).trans h.data.base,
    (row _ (by decide)).trans ad.count,by omega,(prev _ (by decide)).trans h.data.height,
    (prev _ (by decide)).trans h.data.index,?_,?_⟩,spare,bank⟩
  · have ht := c.toConfig.range
    have hv : (alignToDword (82048 : Word)).toNat = 82048 := by decide
    have level : u.getMem (alignToDword 82048) = s.getMem (alignToDword 82048) :=
      (post _ (by rw [ne_eq,BitVec.toNat_eq,hv,row_nat ht hj];omega)
        (by omega)).trans (ad.saved.common _ (by omega) (by omega))
    rw [MachineState.getByte,level]
    exact h.data.level
  · rw [← lim] at spare
    exact reserve_buckets spare (by omega)

theorem support {c : Shape} {e : MachineState} {lo : ℕ} {b : Schedule} {a : Init.Args}
    (site : Site c e a lo) (prior : b.prior ≤ b.limit) (lim : b.limit = c.cap) :
    Support c a lo b (Index c a lo b) := by
  have := site.endId
  exact ⟨prior,lim,fun _ _ h _ => h.data,fun _ _ h _ => ⟨_,h.spare⟩,
    fun _ _ _ _ _ h _ ev => h.bank.call (by omega) (event_port ev),
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.next site lim⟩


open Batch Search.Insert
open Replay (Entry)
open Batch.Cache
open S2769 (St Tr)

theorem Index.copy {c : Shape} {s u : MachineState} {lo : ℕ} {b : Schedule}
    {a : Init.Args} {m : List Entry} (h : Index c a lo b s m) (hm : u.mem = s.mem) :
    Index c a lo b u m := by
  have same : Stable s u 7281064 7281064 := fun d _ => congrFun hm d
  have val (i : ℕ) : value u i = value s i := by simp only [value,MachineState.getMem,hm]
  have pointers (i : ℕ) (side : Bool) : Pairs.child u i side = Pairs.child s i side := by
    simp only [Pairs.child,MachineState.getWord32,MachineState.getMem,hm]
  obtain ⟨entries,keep⟩ := h.bank.toLocalEntries.keep h.data.limit.le
    (fun i _ _ => pointers i) (fun i _ => val i)
  refine ⟨⟨(congrFun hm _).trans h.data.kind,(congrFun hm _).trans h.data.base,
    (congrFun hm _).trans h.data.size,h.data.limit,(congrFun hm _).trans h.data.height,
    (congrFun hm _).trans h.data.index,?_,h.data.chains.keep same (by decide) (by decide)⟩,
    h.spare.move same (by decide) (by decide),entries,?_⟩
  · simpa only [MachineState.getByte,MachineState.getMem,hm] using h.data.level
  · intro z hz hr
    obtain ⟨ids,f⟩ := h.bank.chains z hz hr
    exact ⟨ids,f.same keep ⟨(same.read32 Pairs.roomHead hz (by decide)).trans f.data.head,
      same.links Pairs.roomNext (by decide) f.data.links⟩⟩

/-- With the children returned, the native join performs exactly the oracle
program for the parent and leaves the unused part of its record allowance. -/
theorem join_rows {c : Shape} {e s : MachineState} {a : Init.Args} {lo d keep : ℕ}
    {m : List Entry} {b : Schedule} {l r : Tr} {u v : St} {live : Bool}
    {X Y : List VT} {q : List (VT × VT)}
    (site : Site c e a lo) (xs : List Leaf)
    (layout : Init.layout (.join c.bits c.cap l r) a = true)
    (well : Replay.Well (.join c.bits c.cap l r) live (.join m u v X Y q))
    (left : Replay.Completed l u c.L) (right : Replay.Completed r v c.R)
    (cl : c.l.length ≤ l.cap) (cr : c.r.length ≤ r.cap)
    (ready : Ready c s) (row : Row c e (spillLeft s c) lo m)
    (first : (spillLeft s c).getMem (rowAddr c.t 10) = 0)
    (clean : (spillLeft s c).getMem (rowAddr c.t 11) = 0)
    (initial : Index c a lo b (spillLeft s c) m)
    (prior : b.prior = m.length) (limit : b.limit = c.cap)
    (funds : Budget.share b.pre (Budget.record b.side b.bits b.limit (l.cap*r.cap)) b.post +
      5*Budget.tri (b.other+2*b.limit) + keep ≤ b.work 0 m.length + d) :
    Reserves keygenImage s (Cache.merge xs a c.bits c.cap c.L c.R m) d
      (fun w out k => Batch.Returned e w ∧ w.getReg .x10 = 0 ∧
        BatchJoin.Rows w c.t c.mid out ∧ keep ≤ k ∧
        ∃ z, Closed c e b (Index c a lo b) keep w z k ∧ (z.map Prod.fst).Nodup ∧
          out = Cache.output c.bits c.cap c.L c.R z ∧
          keep + 5*Budget.tri (b.other+2*b.limit) ≤ k + 5*Budget.tri (b.other+z.length)) := by
  have start : Entrance c e s lo m := ⟨ready,row,first,clean,
    (Replay.replay_order well left right).1,Replay.probes_prefix well left right⟩
  have size : b.prior ≤ b.limit := by
    rw [limit,prior];rw [Replay.Well] at well;exact well.1
  have ok := cost_fits layout cl cr left.cap right.cap size limit
  have paid : b.funded 0 m.length d (c.initialCost+keep) := by
    unfold Schedule.funded;omega
  have full := merged site (support site size limit) xs start (fun _ => initial.copy) prior paid
  refine full.spend le_rfl ?_
  rintro w out k ⟨z,h,hn,rfl⟩
  obtain ⟨j,hj,hz,hf⟩ := h.funds
  exact ⟨k,⟨h.returned,h.status,h.rows,Schedule.remaining hf hj hz,z,h,hn,rfl,h.reserve⟩,le_rfl⟩


end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native.KeyRoot.Search.Budget
open S2769 (Tr)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option Elab.async false

/-- A row owns a contiguous interval beginning at its output record.
Tips contribute to seen counts and have no pair tags. -/
structure SlotRow where
  tree : ℕ
  bits : ℕ
  lo : ℕ
  cap : ℕ
  tip : Bool
  product : ℕ

def SlotRow.side (r : SlotRow) : Bool := decide (r.tree % 2 = 1)

def SlotRow.profile (r : SlotRow) : Profile :=
  if r.tip then Budget.profile (Tr.tip r.cap) r.side else record r.side r.bits r.cap r.product

def SlotRow.Compatible (r : SlotRow) (side : Bool) (bits : ℕ) : Prop :=
  r.tip = false ∧ (bits = 0 ∨ r.bits = 0 ∨ r.side = side)

instance (r : SlotRow) (side : Bool) (bits : ℕ) : Decidable (r.Compatible side bits) := by
  unfold SlotRow.Compatible
  infer_instance

def SlotRow.Contains (r : SlotRow) (count i : ℕ) : Prop := r.lo ≤ i ∧ i < r.lo+count

/-- Fold the same profile composition used for tree traversal. -/
def slotsProfile : List SlotRow → Profile
  | [] => empty
  | r :: rs => append r.profile (slotsProfile rs)

private theorem tags_plus_assoc (a b c : Tags) :
    (a.plus b).plus c = a.plus (b.plus c) := by
  cases a
  cases b
  cases c
  simp [Tags.plus,Nat.add_assoc]

private theorem profile_append_assoc (a b c : Profile) :
    append (append a b) c = append a (append b c) := by
  unfold append
  congr 1 <;> dsimp only
  · omega
  · omega
  · exact tags_plus_assoc _ _ _
  · omega
  · ring
  · omega
  · rw [cross_left,cross_right];ring
  · omega

private theorem profile_empty_left (p : Profile) : append empty p = p := by
  cases p with
  | mk values lazy tags seen later maps between products =>
    cases tags
    simp [append,empty,Tags.plus,cross]

private theorem profile_empty_right (p : Profile) : append p empty = p := by
  cases p with
  | mk values lazy tags seen later maps between products =>
    cases tags
    simp [append,empty,Tags.plus,cross,Tags.total]

theorem slotsProfile_append (xs ys : List SlotRow) :
    slotsProfile (xs++ys) = append (slotsProfile xs) (slotsProfile ys) := by
  induction xs with
  | nil => exact (profile_empty_left _).symm
  | cons x xs ih => rw [List.cons_append,slotsProfile,ih,slotsProfile,profile_append_assoc]

@[simp] theorem slotsProfile_one (r : SlotRow) : slotsProfile [r] = r.profile :=
  profile_empty_right _

private theorem compatible_plus (side : Bool) (b : ℕ) (a c : Tags) :
    compatible side b (a.plus c) = compatible side b a+compatible side b c := by
  cases side <;> by_cases hb : b = 0 <;>
    simp [compatible,Tags.plus,Tags.total,hb] <;> omega

private theorem compatible_row (r : SlotRow) (side : Bool) (b : ℕ) :
    compatible side b r.profile.tags = if r.Compatible side b then 2*r.cap else 0 := by
  by_cases ht : r.tip = true
  · simp [SlotRow.profile,SlotRow.Compatible,ht,profile,compatible,Tags.total]
  · have ht' : r.tip = false := Bool.eq_false_iff.mpr ht
    cases hq : r.side <;> cases side <;> by_cases hb : b = 0 <;> by_cases hr : r.bits = 0 <;>
      simp [SlotRow.profile,SlotRow.Compatible,ht',hq,record,tagsFor,compatible,Tags.total,hb,hr]

private theorem lazy_row (r : SlotRow) : r.profile.lazySlots = r.cap := by
  unfold SlotRow.profile
  cases r.tip <;> rfl

private def slotsIDs (rows : List SlotRow) (amount : SlotRow → ℕ) : List ℕ :=
  rows.flatMap (fun r => (List.range (amount r)).map (r.lo+·))

private theorem mem_slotsIDs {rows : List SlotRow} {amount : SlotRow → ℕ} {i : ℕ} :
    i ∈ slotsIDs rows amount ↔ ∃ r ∈ rows, r.Contains (amount r) i := by
  simp only [slotsIDs,List.mem_flatMap,List.mem_map,List.mem_range,SlotRow.Contains]
  constructor
  · rintro ⟨r,hr,n,hn,rfl⟩
    exact ⟨r,hr,by omega,by omega⟩
  · rintro ⟨r,hr,lo,hi⟩
    exact ⟨r,hr,i-r.lo,by omega,by omega⟩

private theorem weighted_cover {ids : List ℕ} {rows : List SlotRow} {amount budget : SlotRow → ℕ}
    {weight : ℕ} (hids : ids.Nodup)
    (hcover : ∀ i ∈ ids, ∃ r ∈ rows, r.Contains (amount r) i)
    (hcount : ∀ r ∈ rows, weight*amount r ≤ budget r) :
    weight*ids.length ≤ (rows.map budget).sum := by
  have hin : ids ⊆ slotsIDs rows amount := fun i hi => mem_slotsIDs.mpr (hcover i hi)
  have hlen := Nat.mul_le_mul_left weight (hids.length_le_of_subset hin)
  refine hlen.trans ?_
  clear hlen hin hcover hids
  induction rows with
  | nil => simp [slotsIDs]
  | cons r rows ih =>
    have hr := hcount r List.mem_cons_self
    have hs := ih (fun s hs => hcount s (List.mem_cons_of_mem r hs))
    simp only [slotsIDs,List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.map_cons,List.sum_cons,Nat.mul_add] at hs ⊢
    exact Nat.add_le_add hr hs

private theorem sum_compatible (rows : List SlotRow) (side : Bool) (bits : ℕ) :
    (rows.map fun r => if r.Compatible side bits then 2*r.cap else 0).sum =
      compatible side bits (slotsProfile rows).tags := by
  induction rows with
  | nil => simp [slotsProfile,empty,compatible,Tags.total]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,slotsProfile,append,compatible_plus,ih,compatible_row]

private theorem sum_lazy (rows : List SlotRow) :
    (rows.map SlotRow.cap).sum = (slotsProfile rows).lazySlots := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons,List.sum_cons,slotsProfile,append,lazy_row,ih]

/-- An earlier record can own its full pair interval, a later record at
most its lazy half. `weight` is one for the former and two for the latter. -/
theorem compatible_id_count {ids : List ℕ} {rows : List SlotRow} {counts : SlotRow → ℕ}
    {side : Bool} {bits weight : ℕ} (hids : ids.Nodup)
    (hcount : ∀ r ∈ rows, weight*counts r ≤ 2*r.cap)
    (hcover : ∀ i ∈ ids, ∃ r ∈ rows, r.Compatible side bits ∧ r.Contains (counts r) i) :
    weight*ids.length ≤ compatible side bits (slotsProfile rows).tags := by
  rw [← sum_compatible]
  refine weighted_cover (amount:=fun r => if r.Compatible side bits then counts r else 0) hids ?_ ?_
  · intro i hi
    obtain ⟨r,hr,hcompatible,hslot⟩ := hcover i hi
    exact ⟨r,hr,by simpa only [if_pos hcompatible] using hslot⟩
  · intro r hr
    by_cases hc : r.Compatible side bits
    · simpa only [if_pos hc] using hcount r hr
    · simp [hc]

theorem earlier_compatible_ids {ids : List ℕ} {rows : List SlotRow} {counts : SlotRow → ℕ}
    {side : Bool} {bits : ℕ} (hids : ids.Nodup) (hcount : ∀ r ∈ rows, counts r ≤ 2*r.cap)
    (hcover : ∀ i ∈ ids, ∃ r ∈ rows, r.Compatible side bits ∧ r.Contains (counts r) i) :
    ids.length ≤ compatible side bits (slotsProfile rows).tags := by
  simpa only [Nat.one_mul] using compatible_id_count (weight:=1) hids
    (fun r hr => by simpa only [Nat.one_mul] using hcount r hr) hcover

theorem later_compatible_ids {ids : List ℕ} {rows : List SlotRow} {counts : SlotRow → ℕ}
    {side : Bool} {bits : ℕ} (hids : ids.Nodup) (hcount : ∀ r ∈ rows, counts r ≤ r.cap)
    (hcover : ∀ i ∈ ids, ∃ r ∈ rows, r.Compatible side bits ∧ r.Contains (counts r) i) :
    2*ids.length ≤ compatible side bits (slotsProfile rows).tags :=
  compatible_id_count hids (fun r hr => Nat.mul_le_mul_left 2 (hcount r hr)) hcover

/-- Seen chains include tips and need no restriction by pair-tag parity. -/
theorem later_seen_ids {ids : List ℕ} {rows : List SlotRow} {counts : SlotRow → ℕ}
    (hids : ids.Nodup) (hcount : ∀ r ∈ rows, counts r ≤ r.cap)
    (hcover : ∀ i ∈ ids, ∃ r ∈ rows, r.Contains (counts r) i) :
    ids.length ≤ (slotsProfile rows).lazySlots := by
  rw [← sum_lazy]
  have h := weighted_cover (weight:=1) hids hcover
    (fun r hr => by simpa only [Nat.one_mul] using hcount r hr)
  simpa only [Nat.one_mul] using h

def parityTag (t x y : ℕ) := (x+293*y+37*t)%65536

/-- A row contributing to a shared pair-tag chain is compatible whenever
both the stored pair and the queried pair satisfy their masks. -/
theorem SlotRow.compatible_of_tag {r : SlotRow} {t b x y u v : ℕ}
    (hr : r.tip = false) (hx : x % 2^b = y % 2^b) (hu : u % 2^r.bits = v % 2^r.bits)
    (h : parityTag t x y = parityTag r.tree u v) : r.Compatible (decide (t%2=1)) b := by
  refine ⟨hr,?_⟩
  by_cases hb : b = 0
  · exact Or.inl hb
  by_cases hm : r.bits = 0
  · exact Or.inr (Or.inl hm)
  have hp := tag_parity (t:=t) (Nat.pos_of_ne_zero hb) hx
  have hq := tag_parity (t:=r.tree) (Nat.pos_of_ne_zero hm) hu
  change parityTag t x y % 2 = t % 2 at hp
  change parityTag r.tree u v % 2 = r.tree % 2 at hq
  unfold SlotRow.side
  rw [← hp,← hq,h]
  exact Or.inr (Or.inr rfl)

/-- Postorder follows the actual allocation geometry. `Init.before` is
`Init.base` for a non-root insertion row. -/
def slots : Tr → Init.Args → List SlotRow
  | .tip n,a => [⟨a.t,0,Init.before (.tip n) a,n,true,0⟩]
  | .join b n l r,a =>
    slots l (Init.left a b) ++ slots r (Init.right a b l) ++
      [⟨a.t,b,Init.before (.join b n l r) a,n,false,l.cap*r.cap⟩]

private theorem side_left (a : Init.Args) (b : ℕ) : decide ((Init.left a b).t % 2 = 1) = false := by
  simp [Init.left]

private theorem side_right (a : Init.Args) (b : ℕ) (l : Tr) : decide ((Init.right a b l).t % 2 = 1) = true := by
  simp [Init.right]

theorem profile_slots (tr : Tr) (a : Init.Args) :
    slotsProfile (slots tr a) = profile tr (decide (a.t%2=1)) := by
  induction tr generalizing a with
  | tip n => rw [slots,slotsProfile_one];rfl
  | join b n l r ihl ihr =>
    rw [slots,slotsProfile_append,slotsProfile_append,slotsProfile_one,ihl,ihr,side_left,side_right]
    rfl

theorem slots_range {tr : Tr} {a : Init.Args} {r : SlotRow} (hr : r ∈ slots tr a) :
    a.tid ≤ r.lo ∧ r.lo+2*r.cap ≤ a.tid+Init.values tr := by
  induction tr generalizing a with
  | tip n =>
    rw [slots,List.mem_singleton] at hr
    subst r
    simp [Init.before,Init.values,Tr.cap]
  | join b n l r' ihl ihr =>
    rw [slots,List.mem_append,List.mem_append] at hr
    rcases hr with (hl|hr)|hc
    · have h := ihl hl
      simp only [Init.left] at h
      exact ⟨h.1,by unfold Init.values;omega⟩
    · have h := ihr hr
      simp only [Init.right] at h
      exact ⟨by omega,by unfold Init.values;omega⟩
    · rw [List.mem_singleton] at hc
      subst r
      simp [Init.before,Init.values,Tr.cap]
      omega

theorem slots_order (tr : Tr) (a : Init.Args) :
    (slots tr a).Pairwise (fun x y => x.lo+2*x.cap ≤ y.lo) := by
  induction tr generalizing a with
  | tip n => simp [slots]
  | join b n l r ihl ihr =>
    rw [slots,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ihl _,ihr _,?_⟩,by simp,?_⟩
    · intro x hx y hy
      have hL := (slots_range hx).2
      have hR := (slots_range hy).1
      simpa [Init.left,Init.right] using hL.trans hR
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst y
      simp only [Init.before,Init.values,Tr.cap]
      rw [List.mem_append] at hx
      obtain hx|hx := hx <;> have h := (slots_range hx).2 <;>
        simp only [Init.left,Init.right] at h <;> omega

/-- Every non-root row uses exactly the interval of the corresponding
machine insertion frame. -/
theorem slots_last {tr : Tr} {a : Init.Args} (hne : a.t ≠ 1) :
    ∃ r ∈ slots tr a, r.tree = a.t ∧ r.lo = Init.base tr a ∧ r.cap = tr.cap := by
  cases tr with
  | tip n =>
    exact ⟨⟨a.t,0,Init.before (.tip n) a,n,true,0⟩,by simp only [slots,List.mem_singleton],
      rfl,(if_neg hne).symm,rfl⟩
  | join b n l r =>
    exact ⟨⟨a.t,b,Init.before (.join b n l r) a,n,false,l.cap*r.cap⟩,
      by simp only [slots,List.mem_append,List.mem_singleton,or_true],rfl,(if_neg hne).symm,rfl⟩

/-- Before or after a fixed row in a postorder split, the address test
identifies the corresponding side without knowing the originating row. -/
theorem row_before_of_id {pre post : List SlotRow} {atRow r : SlotRow} {n i : ℕ}
    (horder : (pre++atRow::post).Pairwise (fun x y => x.lo+2*x.cap ≤ y.lo))
    (hr : r ∈ pre++atRow::post) (hi : r.Contains n i) (hbefore : i < atRow.lo) : r ∈ pre := by
  rcases List.mem_append.mp hr with hp | hrest
  · exact hp
  · rcases List.mem_cons.mp hrest with hself | hafter
    · subst r
      exact False.elim (Nat.not_lt_of_ge hi.1 hbefore)
    · have ho := (List.pairwise_cons.mp (List.pairwise_append.mp horder).2.1).1 r hafter
      have hil := hi.1
      omega

theorem row_after_of_id {pre post : List SlotRow} {atRow r : SlotRow} {counts : SlotRow → ℕ} {i : ℕ}
    (horder : (pre++atRow::post).Pairwise (fun x y => x.lo+2*x.cap ≤ y.lo))
    (hcount : ∀ x ∈ pre, counts x ≤ 2*x.cap)
    (hr : r ∈ pre++atRow::post) (hi : r.Contains (counts r) i)
    (hafter : atRow.lo+counts atRow ≤ i) : r ∈ post := by
  rcases List.mem_append.mp hr with hp | hrest
  · have ho := (List.pairwise_append.mp horder).2.2 r hp atRow List.mem_cons_self
    have hc := hcount r hp
    have hir := hi.2
    omega
  · rcases List.mem_cons.mp hrest with hself | hp
    · subst r
      exact False.elim (Nat.not_lt_of_ge hafter hi.2)
    · exact hp

/-- Bounds for the two filtered parts of one pair-tag chain. The row
witness contains the mask equality of the stored pair and its actual tag. -/
theorem pair_chain_slices {pre post : List SlotRow} {atRow : SlotRow} {counts : SlotRow → ℕ}
    {ids : List ℕ} {x y : ℕ}
    (horder : (pre++atRow::post).Pairwise (fun p q => p.lo+2*p.cap ≤ q.lo))
    (hids : ids.Nodup) (hpre : ∀ r ∈ pre, counts r ≤ 2*r.cap)
    (hpost : ∀ r ∈ post, counts r ≤ r.cap)
    (hx : x % 2^atRow.bits = y % 2^atRow.bits)
    (hcover : ∀ i ∈ ids, ∃ r ∈ pre++atRow::post, r.tip = false ∧ r.Contains (counts r) i ∧
      ∃ u v, u % 2^r.bits = v % 2^r.bits ∧ parityTag atRow.tree x y = parityTag r.tree u v) :
    (ids.filter (fun i => decide (i < atRow.lo))).length ≤
        compatible atRow.side atRow.bits (slotsProfile pre).tags ∧
      2*(ids.filter (fun i => decide (atRow.lo+counts atRow ≤ i))).length ≤
        compatible atRow.side atRow.bits (slotsProfile post).tags := by
  constructor
  · refine earlier_compatible_ids (hids.filter _) hpre ?_
    intro i hi
    obtain ⟨hi,hbefore⟩ := List.mem_filter.mp hi
    obtain ⟨r,hr,htip,hspan,u,v,hu,hhash⟩ := hcover i hi
    exact ⟨r,row_before_of_id horder hr hspan (of_decide_eq_true hbefore),
      SlotRow.compatible_of_tag htip hx hu hhash,hspan⟩
  · refine later_compatible_ids (hids.filter _) hpost ?_
    intro i hi
    obtain ⟨hi,hafter⟩ := List.mem_filter.mp hi
    obtain ⟨r,hr,htip,hspan,u,v,hu,hhash⟩ := hcover i hi
    exact ⟨r,row_after_of_id horder hpre hr hspan (of_decide_eq_true hafter),
      SlotRow.compatible_of_tag htip hx hu hhash,hspan⟩

theorem seen_chain_after {pre post : List SlotRow} {atRow : SlotRow} {counts : SlotRow → ℕ} {ids : List ℕ}
    (horder : (pre++atRow::post).Pairwise (fun p q => p.lo+2*p.cap ≤ q.lo))
    (hids : ids.Nodup) (hpre : ∀ r ∈ pre, counts r ≤ 2*r.cap) (hpost : ∀ r ∈ post, counts r ≤ r.cap)
    (hcover : ∀ i ∈ ids, ∃ r ∈ pre++atRow::post, r.Contains (counts r) i) :
    (ids.filter (fun i => decide (atRow.lo+counts atRow ≤ i))).length ≤ (slotsProfile post).lazySlots := by
  refine later_seen_ids (hids.filter _) hpost ?_
  intro i hi
  obtain ⟨hi,hafter⟩ := List.mem_filter.mp hi
  obtain ⟨r,hr,hspan⟩ := hcover i hi
  exact ⟨r,row_after_of_id horder hpre hr hspan (of_decide_eq_true hafter),hspan⟩

/-- The top search allocates records only below the root. -/
def topSlots : List SlotRow :=
  slots (subTree 0) (Init.left Init.root 19) ++ slots (subTree 1) (Init.right Init.root 19 (subTree 0))

theorem top_slots_profile : slotsProfile topSlots = top := by
  rw [topSlots,slotsProfile_append,profile_slots,profile_slots,side_left,side_right]
  rfl

theorem top_slots_order : topSlots.Pairwise (fun p q => p.lo+2*p.cap ≤ q.lo) := by
  have h := slots_order (.join 19 1 (subTree 0) (subTree 1)) Init.root
  rw [slots,List.pairwise_append] at h
  exact h.1

theorem profile_at_slot {pre post : List SlotRow} {atRow : SlotRow}
    (hs : topSlots = pre++atRow::post) :
    top = append (append (slotsProfile pre) atRow.profile) (slotsProfile post) := by
  rw [← top_slots_profile,hs,slotsProfile_append,slotsProfile,profile_append_assoc]

/-- The root omits its own output row. The range of every remaining row
lies within the exact `Init.nextId` allocation. -/
theorem top_slots_range {r : SlotRow} (hr : r ∈ topSlots) :
    Init.root.tid ≤ r.lo ∧ r.lo+2*r.cap ≤ Init.nextId (Tr.join 19 1 (subTree 0) (subTree 1)) Init.root := by
  have hboundary (a : Init.Args) (l r : Tr) (b n : ℕ) (ha : a.t = 1) :
      Init.nextId (.join b n l r) a = a.tid+Init.values l+Init.values r := by
    rw [Init.nextId,if_pos ha,Init.before]
    simp only [Tr.cap,Init.values]
    omega
  rw [hboundary _ _ _ _ _ rfl]
  simp only [topSlots,List.mem_append] at hr
  rcases hr with hr | hr
  · have h := slots_range hr
    simp only [Init.left] at h
    omega
  · have h := slots_range hr
    simp only [Init.right] at h
    omega

/-- Translate the two chain counts directly into the existing map charge. -/
theorem pair_chain_charge {pre post : List SlotRow} {atRow : SlotRow}
    {counts : SlotRow → ℕ} {ids : List ℕ} {x y here L j : ℕ}
    (horder : (pre++atRow::post).Pairwise (fun p q => p.lo+2*p.cap ≤ q.lo))
    (hids : ids.Nodup) (hpre : ∀ r ∈ pre, counts r ≤ 2*r.cap)
    (hpost : ∀ r ∈ post, counts r ≤ r.cap)
    (hx : x % 2^atRow.bits = y % 2^atRow.bits) (hlocal : here ≤ localLimit L j)
    (hcover : ∀ i ∈ ids, ∃ r ∈ pre++atRow::post, r.tip = false ∧ r.Contains (counts r) i ∧
      ∃ u v, u % 2^r.bits = v % 2^r.bits ∧ parityTag atRow.tree x y = parityTag r.tree u v) :
    5*(ids.filter (fun i => decide (i < atRow.lo))).length + 32*here +
      6*(ids.filter (fun i => decide (atRow.lo+counts atRow ≤ i))).length ≤
        mapFixed (slotsProfile pre) (slotsProfile post) atRow.side atRow.bits + 32*localLimit L j := by
  obtain ⟨he,hl⟩ := pair_chain_slices horder hids hpre hpost hx hcover
  exact pair_charge he hlocal hl

end ShrincsGolfCandidate.Match.Tapered.Native.KeyRoot.Search.Budget
