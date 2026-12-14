import ShrincsGolfCandidate.Match.Tapered.MachineFill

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
open Init (word rowAddr row_valid row_nat)
namespace Queue
open S2769 (VT Half St agree fillM)

abbrev Pick := Half → VT × VT → Word

def packedHead (pick : Pick) (h : Half) (p : VT × VT) :=
  if firstId (pick h p) = 0 then (1:Word) else pick h p

def packFill (pick : Pick) : Bool × Half → Word
  | (true,h) => match h.q with
    | p :: _ => packedHead pick h p
    | [] => 0
  | _ => 0

def request (nl nr : St → OracleComp HashSpec (Option VT × St)) (h : Half) :=
  if h.xs.length = h.ys.length then nl h.l else nr h.r

def reject (h : Half) (s : St) : Half :=
  if h.xs.length = h.ys.length then { h with l := s } else { h with r := s }

def accept (b : ℕ) (h : Half) (x : VT) (s : St) : Half :=
  if h.xs.length = h.ys.length then
    ⟨s,h.r,h.xs ++ [x],h.ys,(h.ys.filter fun y => agree b x.val y.val).map fun y => (x,y)⟩
  else
    ⟨h.l,s,h.xs,h.ys ++ [x],(h.xs.filter fun y => agree b y.val x.val).map fun y => (y,x)⟩

theorem fill_request (b n : ℕ) (nl nr : St → OracleComp HashSpec (Option VT × St))
    (h : Half) (he : h.q = []) :
    fillM b nl nr (n+1) h = (do
      let (a,s) ← request nl nr h
      match a with
      | none => pure (false,reject h s)
      | some x => fillM b nl nr n (accept b h x s)) := by
  rw [fillM,if_neg (by simp [he])]
  by_cases hb : h.xs.length = h.ys.length <;> simp [request,reject,accept,hb] <;> rfl

/-- Fixed, uniform reserves around one child call. The remainder can cover
either the exhausted return or an append and a recursive call with less fuel. -/
structure Reserve where
  before : ℕ
  child : ℕ
  after : ℕ

/-- Local contracts for a lazy queue. The world covers both child trees and
the data owned by their callers. The call relation and reply relation are the
interface to the child simulation, which may change the world. -/
structure Driver (World : Type) (b : ℕ)
    (nl nr : St → OracleComp HashSpec (Option VT × St)) where
  loop : World → ℕ → Half → MachineState → Prop
  call : World → ℕ → Half → MachineState → Prop
  reply : World → ℕ → Half → (Option VT × St) → MachineState → Prop
  finish : World → (Bool × Half) → MachineState → Prop
  limit : ℕ → Half → ℕ
  reserve : ℕ → Half → Reserve
  available : ∀ n h, h.q = [] →
    (reserve n h).before + (reserve n h).child + (reserve n h).after ≤ limit (n+1) h
  found : ∀ w n h s, loop w n h s → h.q ≠ [] →
    ∃ v k, Steps keygenImage s k k v ∧ k ≤ limit n h ∧ finish w (true,h) v
  outOfFuel : ∀ w h s, loop w 0 h s → h.q = [] →
    ∃ v w' k, Steps keygenImage s k k v ∧ k ≤ limit 0 h ∧ finish w' (false,h) v
  dispatch : ∀ w n h s, loop w (n+1) h s → h.q = [] →
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ (reserve n h).before ∧ call w n h u
  child : ∀ w n h s, call w n h s →
    Within keygenImage s (request nl nr h) (reserve n h).child
      (fun v x => ∃ w', reply w' n h x v)
  rejected : ∀ w n h s a, reply w n h (none,a) s →
    ∃ v k, Steps keygenImage s k k v ∧ k ≤ (reserve n h).after ∧
      finish w (false,reject h a) v
  appended : ∀ w n h s a x, reply w n h (some x,a) s →
    ∃ u k, Steps keygenImage s k k u ∧ k + limit n (accept b h x a) ≤ (reserve n h).after ∧
      loop w n (accept b h x a) u

private theorem pure_steps {α : Type} {s u : MachineState} {x : α} {c d : ℕ}
    (hs : Steps keygenImage s c c u) (hc : c ≤ d) {P : MachineState → α → Prop}
    (h : P u x) : Within keygenImage s (pure x) d P :=
  ((Within.prefix_steps hs (Within.ret x h) hc hc)).weaken (by omega) (fun _ _ e => e)

/-- Induction on the ideal fuel. An empty physical cursor may still require a
bounded deterministic exhaustion check after the ideal fuel reaches zero. -/
theorem run {World : Type} {b : ℕ} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : Driver World b nl nr) {s : MachineState} {w : World} {h : Half} {n : ℕ}
    (hs : D.loop w n h s) :
    Within keygenImage s (fillM b nl nr n h) (D.limit n h)
      (fun u r => ∃ w', D.finish w' r u) := by
  induction n generalizing s w h with
  | zero =>
    rw [fillM]
    by_cases he : h.q = []
    · obtain ⟨u,w',k,hk,hb,hp⟩ := D.outOfFuel w h s hs he
      simpa [he] using (pure_steps hk hb (P:=fun v r => ∃ w', D.finish w' r v) ⟨w',hp⟩)
    · obtain ⟨u,k,hk,hb,hp⟩ := D.found w 0 h s hs he
      have hne : (!h.q.isEmpty) = true := by cases hq : h.q <;> simp_all
      rw [hne]
      exact pure_steps hk hb ⟨w,hp⟩
  | succ n ih =>
    by_cases he : h.q = []
    · rw [fill_request b n nl nr h he]
      let C := D.reserve n h
      obtain ⟨s',k,hk,hb,hp⟩ := D.dispatch w n h s hs he
      have hbody : Within keygenImage s'
          (do let (a,s) ← request nl nr h
              match a with
              | none => pure (false,reject h s)
              | some x => fillM b nl nr n (accept b h x s))
          (C.child+C.after) (fun u r => ∃ w', D.finish w' r u) := by
        refine (D.child w n h s' hp).bind (e:=C.after) ?_
        rintro v ⟨_ | x,a⟩ ⟨w',hw⟩
        · obtain ⟨u,j,hj,hjb,hu⟩ := D.rejected w' n h v a hw
          exact pure_steps hj hjb ⟨w',hu⟩
        · obtain ⟨u,j,hj,hjb,hu⟩ := D.appended w' n h v a x hw
          have hj' : j ≤ j := le_rfl
          exact (Within.prefix_steps hj (ih hu) hj' hj').weaken hjb (fun _ _ e => e)
      exact ((Within.prefix_steps hk hbody hb hb)).weaken
        (by have ha := D.available n h he; unfold C;omega) (fun _ _ e => e)
    · obtain ⟨u,k,hk,hb,hp⟩ := D.found w (n+1) h s hs he
      rw [fillM,if_pos (by simp [he])]
      exact pure_steps hk hb ⟨w,hp⟩

def pairAt (s : MachineState) (t x y : ℕ) : Word :=
  if s.getMem (rowAddr t 6) &&& 1#64 = 0#64 then Fill.pair y x else Fill.pair x y

/-- The pending ideal pairs, in native FIFO order. The hardware cursor also
walks entries in the bucket that fail the full comparison. -/
def fifoPairs (s : MachineState) (t x : ℕ) : List ℕ → List Word
  | [] => []
  | y :: ys => if Fill.matchBits s t x y = 0 then pairAt s t x y :: fifoPairs s t x ys
               else fifoPairs s t x ys

theorem head_matches (s : MachineState) (t x : ℕ) (ys : List ℕ) :
    (fifoPairs s t x ys).head? = (Fill.firstMatch s t x ys).map (fun p => pairAt s t x p.1) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [fifoPairs,Fill.firstMatch]
    split
    · rfl
    · exact ih

theorem tail_matches {s : MachineState} {t x y : ℕ} {ys rest : List ℕ}
    (he : Fill.firstMatch s t x ys = some (y,rest)) :
    fifoPairs s t x ys = pairAt s t x y :: fifoPairs s t x rest := by
  induction ys with
  | nil => simp [Fill.firstMatch] at he
  | cons a ys ih =>
    rw [Fill.firstMatch] at he
    rw [fifoPairs]
    split at he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      rw [if_pos (by assumption)]
    · rw [if_neg (by assumption)]
      exact ih he

theorem first_member {s : MachineState} {t x y : ℕ} {ys tail : List ℕ}
    (h : Fill.firstMatch s t x ys = some (y,tail)) : y ∈ ys := by
  induction ys with
  | nil => simp [Fill.firstMatch] at h
  | cons a ys ih =>
    rw [Fill.firstMatch] at h
    split at h
    · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
      simp
    · exact List.mem_cons_of_mem _ (ih h)

private theorem links_member {s : MachineState} {ys : List ℕ} {y : ℕ}
    (hl : Links s Fill.nextBase ys) (hy : y ∈ ys) : 0 < y ∧ y < 160000 := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hl.1,hl.2.1⟩
    · exact ih hl.2.2.2 hy

structure Bucket (s : MachineState) (t x : ℕ) (ids : List ℕ) (h : Half) (pick : Pick) : Prop where
  pc : s.pc = Fill.loopPC (headId ids) ∨ ids = [] ∧ s.pc = 0x214c
  pos : s.getReg .x13 = word (headId ids)
  cursor : s.getMem (rowAddr t 8) = word (headId ids)
  off : s.getMem (rowAddr t 9) = word x
  limit : x < 160000
  active : ids ≠ [] → 0 < x
  links : Links s Fill.nextBase ids
  queue : h.q.map (pick h) = fifoPairs s t x ids

structure Frame (entry s : MachineState) (p : Word) (t : ℕ) : Prop where
  control : Fill.Control s p t
  stack : room p 12
  above : 1361064 ≤ p.toNat
  saved : Fill.Saved entry s p
  link : Fill.callerLink (entry.getReg .x1)
  caller : entry.getReg .x2 = cell p 12
  outer : ∀ r : Reg, r ∈ [.x26,.x27] → s.getReg r = entry.getReg r

structure Returned (entry u : MachineState) (value : Word) : Prop where
  pc : u.pc = entry.getReg .x1
  regs : Fill.paused entry u
  result : u.getReg .x10 = value

private theorem cursor_slot {p : Word} {t j : ℕ}
    (hr : room p 12) (ha : 1361064 ≤ p.toNat) (ht : t < 1024) (hj : j ≤ 12) :
    (rowAddr t 8).toNat + 8 ≤ (cell p j).toNat := by
  rw [row_nat ht (by decide),cell_nat hr hj]
  omega

private theorem cursor_count {s u : MachineState} {t : ℕ}
    (h : Fill.CursorStable s u t) (ht : t < 1024) :
    u.getMem (rowAddr t 6) = s.getMem (rowAddr t 6) := by
  apply h
  left
  rw [row_nat ht (by decide),row_nat ht (by decide)]
  omega

theorem Frame.move {entry s u : MachineState} {p : Word} {t : ℕ}
    (h : Frame entry s p t) (ht : t < 1024) (hr : Fill.paused s u)
    (hm : Fill.CursorStable s u t) : Frame entry u p t := by
  refine ⟨h.control.move hr,h.stack,h.above,?_,h.link,h.caller,?_⟩
  · intro j ha hb
    exact (hm _ (Or.inr (cursor_slot h.stack h.above ht (by omega)))).trans (h.saved j ha hb)
  · intro r hr'
    exact (hr.2 r (by cases r <;> simp [Fill.callee] at hr' ⊢)).trans (h.outer r hr')

theorem Frame.withMemory {entry s u : MachineState} {p : Word} {t : ℕ}
    (h : Frame entry s p t) (hc : Fill.Control u p t)
    (hr : ∀ r : Reg, r ∈ [.x26,.x27] → u.getReg r = s.getReg r)
    (hm : u.mem = s.mem) : Frame entry u p t :=
  ⟨hc,h.stack,h.above,fun i h₁ h₂ => (congrFun hm _).trans (h.saved i h₁ h₂),
    h.link,h.caller,fun r hr' => (hr r hr').trans (h.outer r hr')⟩

theorem Frame.pop {entry s : MachineState} {p : Word} {t : ℕ} {w : Word}
    (h : Frame entry s p t) (hp : s.pc = 0x22ac) (hw : s.getReg .x10 = w) :
    Steps keygenImage s 13 13 (Fill.restored s) ∧
      Returned entry (Fill.restored s) w ∧ (Fill.restored s).mem = s.mem := by
  obtain ⟨hs,hpc,hr,hx,hm⟩ :=
    Fill.pop_steps hp h.control.sp h.stack h.saved h.link h.caller h.outer
  exact ⟨hs,⟨hpc,hr,hx.trans hw⟩,hm⟩

private theorem nonzero_pair {s : MachineState} {t x y : ℕ}
    (hx : 0 < x ∧ x < 160000) (hy : 0 < y ∧ y < 160000) :
    firstId (pairAt s t x y) ≠ 0 := by
  unfold pairAt
  split
  · rw [(Fill.pair_ids hy.2 hx.2).1]
    omega
  · rw [(Fill.pair_ids hx.2 hy.2).1]
    omega

/-- A pending queue head returns the first matching pair. The stored cursor
points just past that match, while the returned ideal half still names the
delivered match at the front of its queue. -/
theorem found {entry s : MachineState} {p : Word} {t x : ℕ} {ids : List ℕ}
    {h : Half} {pick : Pick} (f : Frame entry s p t) (ht : t < 1024)
    (b : Bucket s t x ids h pick) (he : h.q ≠ []) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23*ids.length+21 ∧
      Returned entry u (packFill pick (true,h)) ∧ Fill.CursorStable s u t ∧
      ∃ y ys, Fill.firstMatch s t x ids = some (y,ys) ∧
        u.getMem (rowAddr t 8) = word (headId ys) := by
  have hh := head_matches s t x ids
  rw [← b.queue] at hh
  cases hq : h.q with
  | nil => exact absurd hq he
  | cons a as =>
    rw [hq] at hh
    have hpc : s.pc = Fill.loopPC (headId ids) := by
      rcases b.pc with hpc | ⟨hz,_⟩
      · exact hpc
      · rw [hz] at hh
        cases hh
    obtain ⟨v,k,hv,hk,hb⟩ := Fill.scan f.control ht b.limit hpc b.pos b.cursor b.off b.links
    cases hp : Fill.firstMatch s t x ids with
    | none => simp [hp] at hh
    | some r =>
      rcases r with ⟨y,ys⟩
      have hmem := first_member hp
      have hy := links_member b.links hmem
      have hxp := b.active (by intro eq; rw [eq] at hmem; cases hmem)
      have hnon := nonzero_pair (t:=t) (s:=s) ⟨hxp,b.limit⟩ hy
      simp only [hp,Option.map_some] at hh
      rw [hp] at hb
      have hpair : pick h a = pairAt s t x y := Option.some.inj hh
      have hpack : packFill pick (true,h) = pairAt s t x y := by
        rw [packFill,hq]
        change packedHead pick h a = pairAt s t x y
        unfold packedHead
        rw [hpair,if_neg hnon]
      have hf := f.move ht hb.2.2.1 hb.1
      obtain ⟨u,hu,hup,hret,hum,hr⟩ := Fill.finish_pair hb.2.2.2.2.1 ht b.limit hy.2 hb.2.2.2.1
      have hf' := hf.withMemory (hf.control.move hr) (fun r hr' =>
        hr.2 r (by cases r <;> simp [Fill.callee] at hr' ⊢)) hum
      have hout : u.getReg .x10 = packFill pick (true,h) := by
        rw [hpack]
        exact hret.trans (by
          unfold pairAt
          rw [cursor_count hb.1 ht])
      obtain ⟨hrun,hret',hmem⟩ := hf'.pop hup hout
      refine ⟨_,k+8+13,(hv.trans hu).trans hrun,by omega,hret',?_,y,ys,rfl,?_⟩
      · exact hb.1.trans (fun q _ => congrFun (hmem.trans hum) q)
      · exact (congrFun (hmem.trans hum) _).trans hb.2.2.2.2.2

def selected (t : ℕ) (h : Half) := 2*t + if h.xs.length = h.ys.length then 0 else 1

def opposite (t : ℕ) (h : Half) := 2*t + if h.xs.length = h.ys.length then 1 else 0

def Balanced (h : Half) := h.xs.length = h.ys.length ∨ h.xs.length = h.ys.length+1

private theorem low_word {n : ℕ} (hn : n < 2^64) :
    (word n &&& 1#64).toNat = n % 2 := by
  rw [BitVec.toNat_and,show (1#64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]

private theorem two_word {t : ℕ} : word (2*t) = word t <<< (1:ℕ) := by
  simp only [word,BitVec.toNat_eq,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem select_index {t : ℕ} {h : Half} (_ht : t < 1024) (hb : Balanced h)
    (hn : h.xs.length+h.ys.length < 2^64) :
    word (2*t) ||| (word (h.xs.length+h.ys.length) &&& 1#64) = word (selected t h) := by
  have hl := low_word hn
  have hm : (word (h.xs.length+h.ys.length) &&& 1#64).toNat < 2^1 := by omega
  rw [two_word,BitVec.or_comm,BitVec.toNat_eq,concatenate _ _ 1 63 rfl hm,hl,
    selected,word,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
  unfold Balanced at hb
  rcases hb with hb|hb
  · rw [if_pos hb]
    omega
  · rw [if_neg (by omega)]
    omega

theorem select_opposite {t : ℕ} {h : Half} (ht : t < 1024) :
    word (selected t h) ^^^ 1#64 = word (opposite t h) := by
  by_cases hb : h.xs.length = h.ys.length
  · simp only [selected,opposite,if_pos hb,Nat.add_zero,word,BitVec.toNat_eq,
      BitVec.toNat_xor,BitVec.toNat_ofNat,show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : 2*t < 2^64),Nat.mod_eq_of_lt (by omega : 2*t+1 < 2^64)]
    exact Nat.xor_one_of_even ⟨t,by omega⟩
  · simp only [selected,opposite,if_neg hb,Nat.add_zero,word,BitVec.toNat_eq,
      BitVec.toNat_xor,BitVec.toNat_ofNat,show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : 2*t+1 < 2^64),Nat.mod_eq_of_lt (by omega : 2*t < 2^64)]
    rw [Nat.xor_one_of_odd ⟨t,rfl⟩]
    omega

structure Called (entry s : MachineState) (p : Word) (t : ℕ) (h : Half) : Prop where
  frame : Frame entry s p t
  pc : s.pc = 0x289c
  link : s.getReg .x1 = 0x2164
  child : s.getReg .x10 = word (selected t h)
  side : s.getReg .x9 = word (selected t h)
  cursor : s.getMem (rowAddr t 8) = 0

private theorem pauseAll {s u : MachineState} (h : RegsPreserved [] s u) : Fill.paused s u :=
  ⟨h _ (by decide),fun r _ => h r (by simp)⟩

/-- Exhaust the physical cursor before opening the next child. Empty ideal
queues may still leave rejected entries in the physical bucket. -/
theorem dispatch {entry s : MachineState} {p : Word} {t x : ℕ} {ids : List ℕ}
    {h : Half} {pick : Pick} (f : Frame entry s p t) (ht : t < 1024)
    (b : Bucket s t x ids h pick) (he : h.q = [])
    (hh : Balanced h) (hn : h.xs.length+h.ys.length < 2^64)
    (hcount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length)) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23*ids.length+7 ∧ Called entry u p t h ∧
      Fill.CursorStable s u t := by
  have hhead := head_matches s t x ids
  rw [← b.queue,he] at hhead
  have he': Fill.firstMatch s t x ids = none := by
    cases hp : Fill.firstMatch s t x ids
    · rfl
    · simp [hp] at hhead
  rcases b.pc with hsPC | ⟨hids,hsPC⟩
  · obtain ⟨v,k,hv,hk,hout⟩ := Fill.scan f.control ht b.limit hsPC b.pos b.cursor b.off b.links
    rw [he'] at hout
    obtain ⟨hvpc,hvy,hvcur⟩ := hout.2.2.2
    have fv := f.move ht hout.2.2.1 hout.1
    obtain ⟨hs,hspc,hsr,hsm⟩ := Fill.restart_empty hvpc hvy
    let w := Fill.testedRestart v
    have fs := fv.withMemory (fv.control.move (pauseAll hsr)) (fun r _ => hsr r (by simp)) hsm
    obtain ⟨hf,hpc,hra,hx,h9,hctl,hm,hregs⟩ := Fill.more_call fs.control hspc ht
    have fc := fs.withMemory hctl (fun r hr => hregs r (by
        cases r <;> simp at hr ⊢)) hm
    have hcx : (Fill.moreCall w).getReg .x10 = word (selected t h) := by
      have hcw : w.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length) :=
        (congrFun hsm _).trans ((cursor_count hout.1 ht).trans hcount)
      rw [hx,hcw]
      exact select_index ht hh hn
    have hcm : (Fill.moreCall w).mem = v.mem := hm.trans hsm
    refine ⟨_,k+1+6,(hv.trans hs).trans hf,by omega,
      ⟨fc,hpc,hra,hcx,h9.trans hcx,(congrFun hcm _).trans hvcur⟩,?_⟩
    exact hout.1.trans (fun q _ => congrFun hcm q)
  · obtain ⟨hs,hpc,hra,hx,h9,hctl,hm,hregs⟩ := Fill.more_call f.control hsPC ht
    have fc := f.withMemory hctl (fun r hr => hregs r (by cases r <;> simp at hr ⊢)) hm
    have hcx : (Fill.moreCall s).getReg .x10 = word (selected t h) := by
      rw [hx,hcount]
      exact select_index ht hh hn
    have hz : s.getMem (rowAddr t 8) = 0 := by rw [b.cursor,hids];rfl
    exact ⟨_,6,hs,by omega,⟨fc,hpc,hra,hcx,h9.trans hcx,(congrFun hm _).trans hz⟩,
      fun q _ => congrFun hm q⟩

/-- A child returning the sentinel follows the failure epilogue and preserves
the state of the caller's register frame. -/
theorem reject_return {entry s : MachineState} {p : Word} {t : ℕ}
    (f : Frame entry s p t) (hp : s.pc = 0x2164) (hzero : s.getReg .x10 = 0) :
    ∃ u, Steps keygenImage s 14 14 u ∧ Returned entry u 0 ∧ u.mem = s.mem := by
  obtain ⟨hs,hpc,hr,hm⟩ := Fill.more_test hp
  have f' := f.withMemory (f.control.move (pauseAll hr)) (fun r _ => hr r (by simp)) hm
  have hp' : (Fill.testedMore s).pc = 0x22ac := hpc.trans (if_pos hzero)
  obtain ⟨hu,hv,hmu⟩ := f'.pop hp' ((hr _ (by decide)).trans hzero)
  exact ⟨_,hs.trans hu,hv,hmu.trans hm⟩

theorem accept_return {s : MachineState} {p : Word} {t c d id : ℕ}
    (h : Fill.Control s p t) (hp : s.pc = 0x2164) (ht : t < 1024) (hc : c < 1024) (hd : d < 1024)
    (hchild : s.getReg .x9 = word c) (hop : word c ^^^ 1#64 = word d)
    (hid : s.getReg .x10 = word id) (hi : id < 160000) (hn : id ≠ 0)
    (hb : Fill.bucket s c (s.getMem (valPtr id)) < 8110)
    (ho : Fill.bucket s d (s.getMem (valPtr id)) < 8110)
    (hTail : Fill.tailId s (Fill.bucket s c (s.getMem (valPtr id))) < 160000)
    (hNext : Fill.oppositeId (Fill.linked s t id (Fill.bucket s c (s.getMem (valPtr id))))
      id (Fill.bucket s c (s.getMem (valPtr id))) (Fill.bucket s d (s.getMem (valPtr id))) < 160000) :
    let v := s.getMem (valPtr id)
    let b := Fill.bucket s c v
    let opp := Fill.bucket s d v
    let z := Fill.oppositeId (Fill.linked s t id b) id b opp
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 50 ∧ u.pc = Fill.loopPC z ∧
      u.getReg .x13 = word z ∧ Fill.Control u p t ∧ u.mem = (Fill.enqueue s t id b opp).mem ∧
      Fill.paused s u := by
  obtain ⟨hs,hpc,hi',hc',hf,hm,hr⟩ := Fill.resume h hchild ⟨rfl,fun _ _ => rfl⟩ hp hid hi
  have hpc' := hpc.trans (if_neg hn)
  have hb' : Fill.bucket (Fill.testedMore s) c ((Fill.testedMore s).getMem (valPtr id)) < 8110 := hb
  have ho' : Fill.bucket (Fill.testedMore s) d ((Fill.testedMore s).getMem (valPtr id)) < 8110 := ho
  obtain ⟨u,k,hk,hkb,hup,huz,hctl,hum,hp⟩ :=
    Fill.append hf hpc' ht hc hd hc' hop hi' hi hb' ho' hTail hNext
  exact ⟨u,1+k,hs.trans hk,by omega,hup,huz,hctl,hum,
    ⟨hp.1.trans hr.1,fun r hx => (hp.2 r hx).trans (hr.2 r hx)⟩⟩

structure View (entry s : MachineState) (p : Word) (t maxScan : ℕ) (h : Half)
    (pick : Pick) : Prop where
  frame : Frame entry s p t
  balance : Balanced h
  countBound : h.xs.length + h.ys.length < 2^64
  count : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length)
  bucket : ∃ x ids, Bucket s t x ids h pick ∧ ids.length ≤ maxScan

def bucketHere (s : MachineState) (t id : ℕ) (h : Half) :=
  Fill.bucket s (selected t h) (s.getMem (valPtr id))
def bucketThere (s : MachineState) (t id : ℕ) (h : Half) :=
  Fill.bucket s (opposite t h) (s.getMem (valPtr id))
def enqueueChild (s : MachineState) (t id : ℕ) (h : Half) :=
  Fill.enqueue s t id (bucketHere s t id h) (bucketThere s t id h)
def nextHead (s : MachineState) (t id : ℕ) (h : Half) :=
  Fill.oppositeId (Fill.linked s t id (bucketHere s t id h)) id
    (bucketHere s t id h) (bucketThere s t id h)

structure Delivery (entry s : MachineState) (p : Word) (t id : ℕ) (h : Half)
    (result : Option VT × St) : Prop where
  frame : Frame entry s p t
  pc : s.pc = 0x2164
  side : s.getReg .x9 = word (selected t h)
  reg : s.getReg .x10 = word id
  limit : id < 160000
  zero : id = 0 ↔ result.1 = none
  own : id ≠ 0 → bucketHere s t id h < 8110
  other : id ≠ 0 → bucketThere s t id h < 8110
  tail : id ≠ 0 → Fill.tailId s (bucketHere s t id h) < 160000
  next : id ≠ 0 → nextHead s t id h < 160000

/-- The model-specific obligations couple the table contents to the child
worlds. The native instruction paths, cursor progress, and caller return
are supplied by the queue implementation. -/
structure NativeDriver (World : Type) (entry : MachineState) (p : Word) (t b : ℕ)
    (pick : Pick) (nl nr : St → OracleComp HashSpec (Option VT × St)) where
  tree : t < 512
  state : World → ℕ → Half → MachineState → Prop
  reply : World → ℕ → Half → (Option VT × St) → MachineState → Prop
  final : World → (Bool × Half) → MachineState → Prop
  scanBound : ℕ → Half → ℕ
  childBound : ℕ → Half → ℕ
  remain : ℕ → Half → ℕ
  silentBound : Half → ℕ
  limit : ℕ → Half → ℕ
  view : ∀ w n h s, state w n h s → View entry s p t (scanBound n h) h pick
  child : ∀ w n h s u, state w (n+1) h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    Within keygenImage u (request nl nr h) (childBound n h)
      (fun v a => ∃ w', reply w' n h a v ∧ ∃ id, Delivery entry v p t id h a)
  silent : ∀ w h s u, state w 0 h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    ∃ v w' k, Steps keygenImage u k k v ∧ k ≤ silentBound h ∧
      Frame entry v p t ∧ v.pc = 0x2164 ∧ v.getReg .x10 = 0 ∧
      (∀ out, Returned entry out 0 → out.mem = v.mem → final w' (false,h) out)
  onFound : ∀ w n h s u x ids y ys, state w n h s → h.q ≠ [] →
    Bucket s t x ids h pick → Fill.firstMatch s t x ids = some (y,ys) →
    Returned entry u (packFill pick (true,h)) → Fill.CursorStable s u t →
    u.getMem (rowAddr t 8) = word (headId ys) → final w (true,h) u
  onReject : ∀ w n h a s u, reply w n h (none,a) s →
    Delivery entry s p t 0 h (none,a) → Returned entry u 0 →
    u.mem = s.mem → final w (false,reject h a) u
  onAppend : ∀ w n h x a s u id, reply w n h (some x,a) s →
    Delivery entry s p t id h (some x,a) →
    u.pc = Fill.loopPC (nextHead s t id h) →
    u.getReg .x13 = word (nextHead s t id h) → Fill.Control u p t →
    Fill.paused s u → u.mem = (enqueueChild s t id h).mem →
    state w n (accept b h x a) u
  enough : ∀ n h, h.q = [] →
    23*scanBound (n+1) h+7+childBound n h+remain n h ≤ limit (n+1) h
  foundEnough : ∀ n h, h.q ≠ [] → 23*scanBound n h+21 ≤ limit n h
  silentEnough : ∀ h, h.q = [] → 23*scanBound 0 h+7+silentBound h+14 ≤ limit 0 h
  rejectEnough : ∀ n h, 14 ≤ remain n h
  appendEnough : ∀ w n h x a s, reply w n h (some x,a) s →
    50 + limit n (accept b h x a) ≤ remain n h

def NativeDriver.driver
    {World : Type} {entry : MachineState} {p : Word} {t b : ℕ} {pick : Pick}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeDriver World entry p t b pick nl nr) : Driver World b nl nr where
  loop := D.state
  call w n h u := ∃ s, D.state w (n+1) h s ∧ h.q = [] ∧
    Called entry u p t h ∧ Fill.CursorStable s u t
  reply w n h a u := D.reply w n h a u ∧ ∃ id, Delivery entry u p t id h a
  finish w r u := D.final w r u ∧ Returned entry u (packFill pick r)
  limit := D.limit
  reserve n h := ⟨23*D.scanBound (n+1) h+7,D.childBound n h,D.remain n h⟩
  available := D.enough
  found := by
    intro w n h s hs he
    have hv := D.view _ _ _ _ hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hret,hm,y,ys,hfirst,hcur⟩ := Queue.found hv.frame (by have := D.tree; omega) hb he
    refine ⟨u,k,hk,?_,D.onFound w n h s u x ids y ys hs he hb hfirst hret hm hcur,hret⟩
    have hh := D.foundEnough n h he
    omega
  outOfFuel := by
    intro w h s hs he
    have hv := D.view _ _ _ _ hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hcall,hm⟩ := Queue.dispatch hv.frame (by have := D.tree;omega)
      hb he hv.balance hv.countBound hv.count
    obtain ⟨v,w',j,hj,hjb,hf,hpc,hzero,hw⟩ := D.silent w h s u hs he hcall hm
    obtain ⟨out,hret,hout,hm'⟩ := reject_return hf hpc hzero
    refine ⟨out,w',k+j+14,(hk.trans hj).trans hret,?_,hw out hout hm',hout⟩
    have hbudget := D.silentEnough h he
    omega
  dispatch := by
    intro w n h s hs he
    have hv := D.view _ _ _ _ hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hcall,hm⟩ :=
      Queue.dispatch hv.frame (by have := D.tree;omega) hb he hv.balance hv.countBound hv.count
    exact ⟨u,k,hk,by change k ≤ 23*D.scanBound (n+1) h+7;omega,s,hs,he,hcall,hm⟩
  child := by
    rintro w n h u ⟨s,hs,he,hcall,hm⟩
    exact D.child w n h s u hs he hcall hm
  rejected := by
    rintro w n h s a ⟨hreply,id,hd⟩
    have hz : id = 0 := hd.zero.mpr rfl
    subst id
    obtain ⟨u,hu,hret,hm⟩ := reject_return hd.frame hd.pc hd.reg
    exact ⟨u,14,hu,D.rejectEnough n h,D.onReject w n h a s u hreply hd hret hm,hret⟩
  appended := by
    rintro w n h s a x ⟨hreply,id,hd⟩
    have hn : id ≠ 0 := by intro h; have := hd.zero.mp h; cases this
    have ht := D.tree
    have hc : selected t h < 1024 := by unfold selected; split <;> omega
    have ho : opposite t h < 1024 := by unfold opposite; split <;> omega
    obtain ⟨u,k,hk,hkb,hpc,hpos,hctl,hm,hpause⟩ :=
      accept_return hd.frame.control hd.pc (by omega) hc ho hd.side (select_opposite (by omega))
        hd.reg hd.limit hn (hd.own hn) (hd.other hn) (hd.tail hn) (hd.next hn)
    refine ⟨u,k,hk,?_,D.onAppend w n h x a s u id hreply hd hpc hpos hctl hpause hm⟩
    have hb := D.appendEnough w n h x a s hreply
    change k + D.limit n (accept b h x a) ≤ D.remain n h
    omega

theorem native {World : Type} {entry s : MachineState} {p : Word} {t b n : ℕ} {h : Half}
    {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeDriver World entry p t b pick nl nr) {w : World} (hs : D.state w n h s) :
    Within keygenImage s (fillM b nl nr n h) (D.limit n h)
      (fun u r => ∃ w', D.final w' r u ∧ Returned entry u (packFill pick r)) :=
  run D.driver hs

def entryPC (cursor : ℕ) : Word := if cursor = 0 then 0x214c else 0x222c

structure Entered (entry s : MachineState) (p : Word) (t cursor : ℕ) : Prop where
  frame : Frame entry s p t
  pc : s.pc = entryPC cursor
  head : s.getReg .x13 = word cursor
  stable : Stable entry s (p.toNat+8) (p.toNat+96)

private theorem word_zero {i : ℕ} (hi : i < 160000) : word i = 0 ↔ i = 0 := by
  simp only [word,BitVec.toNat_eq,BitVec.toNat_ofNat,show (0:Word).toNat = 0 from rfl]
  omega

theorem enter_dispatch {s w : MachineState} {p : Word} {t cur : ℕ}
    (hframe : Frame s w p t) (hwpc : w.pc = Fill.initPC (word cur))
    (hwc : w.getReg .x13 = word cur) (hbound : cur < 160000)
    (hkeep : Stable s w (p.toNat+8) (p.toNat+96)) :
    ∃ u k, Steps keygenImage w k k u ∧ k ≤ 1 ∧ Entered s u p t cur := by
  by_cases hzero : cur = 0
  · have hp : w.pc = entryPC cur := by
      simpa only [Fill.initPC,entryPC,word_zero hbound,if_pos hzero] using hwpc
    exact ⟨w,0,Steps.refl _,by decide,⟨hframe,hp,hwc,hkeep⟩⟩
  · have hprefix : w.pc = 0x2228 := hwpc.trans (if_neg (mt (word_zero hbound).mp hzero))
    obtain ⟨hstep,hp,hreg,hmem⟩ := Fill.cursor_test hprefix hwc hbound
    let u := Fill.testedCursor w
    have hframe' := hframe.withMemory (hframe.control.move (pauseAll hreg))
      (fun r _ => hreg r (by simp)) hmem
    have hp' : u.pc = entryPC cur := by
      simpa only [Fill.loopPC,entryPC,if_neg hzero] using hp
    exact ⟨u,1,hstep,le_rfl,
      ⟨hframe',hp',(hreg _ (by decide)).trans hwc,fun q hq => (congrFun hmem q).trans (hkeep q hq)⟩⟩

/-- Attach the frame setup to the complete queue simulation. The 32-cycle
setup is supplied by the frame-save and initialization contracts. -/
theorem native_entry {World : Type} {s : MachineState} {p : Word} {t b n cur : ℕ} {h : Half}
    {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeDriver World s p t b pick nl nr) {w : World}
    (setup : ∃ u, Steps keygenImage s 32 32 u ∧ Frame s u p t ∧
      u.pc = Fill.initPC (word cur) ∧ u.getReg .x13 = word cur ∧
      Stable s u (p.toNat+8) (p.toNat+96))
    (hbound : cur < 160000)
    (boot : ∀ u, Entered s u p t cur → D.state w n h u) :
    Within keygenImage s (fillM b nl nr n h) (33+D.limit n h)
      (fun u r => ∃ w', D.final w' r u ∧ Returned s u (packFill pick r)) := by
  obtain ⟨u,hs,hf,hpc,hh,hm⟩ := setup
  obtain ⟨v,k,hv,hk,he⟩ := enter_dispatch hf hpc hh hbound hm
  exact Within.prefix_steps (hs.trans hv) (native D (boot v he)) (by omega) (by omega)

end Queue
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
