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

def Shape.clean (c : Shape) : CleanScan.Config :=
  ⟨c.p,c.t,c.bits,c.cap,c.mid,c.l,c.r,c.stack,c.branch,c.right,c.mask,c.positive,c.fits⟩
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

end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
