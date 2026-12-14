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


end BatchPlan
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
