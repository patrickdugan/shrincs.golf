import ShrincsGolfCandidate.Match.Tapered.MachineFill
import ShrincsGolfCandidate.Match.Tapered.MachineMore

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
namespace Fill
/-- A previous tail is used only when the physical bucket has a head. -/
def TailBound (s : MachineState) (b : ℕ) : Prop :=
  s.getWord32 (ptr32 keysBase b) ≠ 0 → tailId s b < 160000

private theorem keep_frame {s u : MachineState} {r : List Reg} (h : RegsPreserved r s u)
    (hr : ∀ z ∈ r, z ≠ .x2 ∧ ¬ callee z) : paused s u :=
  ⟨h _ (fun he => (hr _ he).1 rfl),fun z hz => h z (fun he => (hr _ he).2 hz)⟩

private theorem paused_trans {s u v : MachineState} (h : paused s u) (g : paused u v) :
    paused s v :=
  ⟨g.1.trans h.1,fun r hr => (g.2 r hr).trans (h.2 r hr)⟩

private theorem append_link_guarded {s : MachineState} {p : Word} {t id b : ℕ}
    (h : Control s p t) (hp : s.pc = 0x21b0) (ht : t < 1024) (hb : b < 8110) (hi : id < 160000)
    (hkey : s.getReg .x14 = ptr32 keysBase b) (hid : s.getReg .x10 = word id)
    (hpacked : s.getReg .x12 = word id <<< 32) (hbuck : s.getReg .x13 = word b <<< 2)
    (hcount : s.getReg .x16 = s.getMem (rowAddr t 6)) (htail : TailBound s b) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 11 ∧ u.pc = 0x21dc ∧
      RegsPreserved [.x12,.x14,.x15,.x16] s u ∧ u.getReg .x12 = word id ∧
      u.mem = (linked s t id b).mem := by
  by_cases he : s.getWord32 (ptr32 keysBase b) = 0
  · let v := (s.setReg .x15 ((s.getWord32 (ptr32 keysBase b)).signExtend 64)).setPC 0x21b4
    have hv := key_read hp hkey hb
    have hreg : RegsPreserved [.x15] s v := by
      intro r hr
      cases r <;> simp at hr <;> rfl
    have hcv := h.move (keep_frame hreg (by intro z hz; cases z <;> simp [callee] at hz ⊢))
    let w := afterCount v
    have hvpacked : v.getReg .x12 = word id <<< 32 := hpacked
    have hvcnt : v.getReg .x16 = s.getMem (rowAddr t 6) := hcount
    obtain ⟨hw,hpc,hidw,hwr,hwm⟩ := append_count hcv ht hi rfl hvpacked hvcnt
    have hwm' : w.mem = (bookkeep s t id (s.getMem (rowAddr t 6))).mem := hwm
    have hphase : RegsPreserved [.x12,.x14,.x15,.x16] s w :=
      hreg.trans hwr (by intro r hr; cases r <;> simp_all) (by intro r hr; cases r <;> simp_all)
    have hz : v.getReg .x15 = 0#64 := by
      change (s.getWord32 (ptr32 keysBase b)).signExtend 64 = 0#64
      rw [he]
      rfl
    have hwpc : w.pc = 0x21d8 := hpc.trans (if_pos hz)
    have haddr : w.getReg .x14 = ptr32 keysBase b :=
      (hwr .x14 (by decide)).trans ((hreg .x14 (by decide)).trans hkey)
    have hs := enqueue_store hwpc haddr ((hphase _ (by decide)).trans hid) (ptr32_valid room_keys hb)
    refine ⟨_,7,hv.trans (hw.trans hs),by decide,rfl,hphase,hidw,?_⟩
    simp only [linked,appendDest,if_pos he,MachineState.setWord32,MachineState.setPC,
      MachineState.setMem,MachineState.getMem,hwm']
  · exact append_link h hp ht hb hi hkey hid hpacked hbuck hcount (htail he)

private theorem linked_rows_guarded {s : MachineState} {t id b other j : ℕ}
    (ht : t < 1024) (hb : b < 8110) (ho : other < 1024) (hj : j = 12 ∨ j = 13)
    (tail : TailBound s b) :
    (linked s t id b).getMem (rowAddr other j) = s.getMem (rowAddr other j) := by
  have hlt : j < 14 := by omega
  have h6 : rowAddr other j ≠ rowAddr t 6 :=
    Init.row_distinct ho ht hlt (by decide) (Or.inr (by omega))
  have h9 : rowAddr other j ≠ rowAddr t 9 :=
    Init.row_distinct ho ht hlt (by decide) (Or.inr (by omega))
  have he : rowAddr other j ≠ alignToDword (appendDest s b) := by
    rw [ne_eq,BitVec.toNat_eq,row_nat ho hlt,appendDest]
    split
    · unfold keysBase
      rw [alignToDword_toNat,ptr32_nat room_keys hb.le]
      omega
    · rename_i hne
      rw [alignToDword_toNat,ptr32_nat roomNext (tail hne).le]
      unfold nextBase
      omega
  rw [linked,MachineState.setWord32,MachineState.getMem_setMem_ne he,bookkeep,
    MachineState.getMem_setMem_ne h9,MachineState.getMem_setMem_ne h6]

private theorem linked_mem {s u : MachineState} (h : u.mem = s.mem) (t id b : ℕ) :
    (linked u t id b).mem = (linked s t id b).mem := by
  simp only [linked,bookkeep,appendDest,tailId,MachineState.getWord32,MachineState.getMem,
    MachineState.setWord32,MachineState.setMem,h]

private theorem opposite_mem {s u : MachineState} (h : u.mem = s.mem) (id b opp : ℕ) :
    oppositeId u id b opp = oppositeId s id b opp := by
  simp only [oppositeId,setHits,MachineState.getWord32,MachineState.getMem,
    MachineState.setWord32,MachineState.setMem,h]

private theorem bucketFinish_mem {s u : MachineState} (h : u.mem = s.mem) (t id b opp : ℕ) :
    (bucketFinished u t id b opp).mem = (bucketFinished s t id b opp).mem := by
  simp only [bucketFinished,opposite_mem h,setHits,MachineState.getMem,
    MachineState.setWord32,MachineState.setMem,h]

theorem append_guarded {s : MachineState} {p : Word} {t c d id : ℕ} (h : Control s p t)
    (hp : s.pc = 0x2168) (ht : t < 1024) (hc : c < 1024) (hd : d < 1024)
    (hchild : s.getReg .x9 = word c) (hop : word c ^^^ 1#64 = word d)
    (hid : s.getReg .x10 = word id) (hi : id < 160000)
    (hb : bucket s c (s.getMem (valPtr id)) < 8110)
    (ho : bucket s d (s.getMem (valPtr id)) < 8110)
    (hTail : TailBound s (bucket s c (s.getMem (valPtr id))))
    (hNext : oppositeId (linked s t id (bucket s c (s.getMem (valPtr id))))
      id (bucket s c (s.getMem (valPtr id))) (bucket s d (s.getMem (valPtr id))) < 160000) :
    let v := s.getMem (valPtr id)
    let b := bucket s c v
    let opp := bucket s d v
    let z := oppositeId (linked s t id b) id b opp
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 49 ∧ u.pc = loopPC z ∧
      u.getReg .x13 = word z ∧ Control u p t ∧ u.mem = (enqueue s t id b opp).mem ∧ paused s u := by
  dsimp only
  let v := s.getMem (valPtr id)
  let b := bucket s c v
  let opp := bucket s d v
  let z := oppositeId (linked s t id b) id b opp
  let q := appendReady s
  obtain ⟨hq,hqp,hval,hshift,hqb,hkey,hcount,hqr,hqm⟩ := append_prepare h hp ht hc hi hchild hid
  have hqpass := keep_frame hqr (by intro r hr; cases r <;> simp [callee] at hr ⊢)
  have htailq : tailId q b = tailId s b := by
    have hqm' : q.mem = s.mem := hqm
    simp only [tailId,MachineState.getWord32,MachineState.getMem,hqm']
  have hcounter : q.getReg .x16 = q.getMem (rowAddr t 6) :=
    hcount.trans (congrFun hqm _).symm
  obtain ⟨w,k,hk,hkb,hwp,hwr,hwn,hwm⟩ :=
    append_link_guarded (h.move hqpass) hqp ht hb hi hkey ((hqr _ (by decide)).trans hid)
      hshift hqb hcounter (by
        intro hne
        rw [htailq]
        exact hTail (by simpa only [MachineState.getWord32,MachineState.getMem,hqm] using hne))
  have hwpass := keep_frame hwr (by intro r hr; cases r <;> simp [callee] at hr ⊢)
  have hws := paused_trans hqpass hwpass
  have hwrow : w.mem = (linked s t id b).mem := hwm.trans (linked_mem hqm t id b)
  have hbuck : bucket w d v = opp := by
    have he (j : ℕ) (hj : j = 12 ∨ j = 13) : w.getMem (rowAddr d j) = s.getMem (rowAddr d j) :=
      (congrFun hwrow _).trans (linked_rows_guarded ht hb hd hj hTail)
    unfold opp bucket bucketWord
    rw [he 12 (Or.inl rfl),he 13 (Or.inr rfl)]
  have hnext : oppositeId w id b (bucket w d v) = z := by
    rw [hbuck,opposite_mem hwrow]
  obtain ⟨u,hu,hup,huz,huc,hum,hupass⟩ := append_finish (h.move hws) ht hwp hd
    ((hws.2 .x9 (by unfold callee; decide)).trans hchild) hop
    ((hwr _ (by decide)).trans hqb) hb ((hwr _ (by decide)).trans ((hqr _ (by decide)).trans hid))
    hwn hi ((hwr _ (by decide)).trans hval) (by rw [hbuck];exact ho)
    (by rw [hnext]; exact hNext)
  refine ⟨u,18+k+20,(hq.trans hk).trans hu,by omega,?_,?_,huc,?_,paused_trans hws hupass⟩
  · rw [hnext] at hup
    exact hup
  · rw [hnext] at huz
    exact huz
  · rw [hbuck] at hum
    exact hum.trans (bucketFinish_mem hwrow t id b opp)

end Fill

namespace Queue
open S2769 (VT Half St agree fillM nextM Tr)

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
    (hTail : Fill.TailBound s (Fill.bucket s c (s.getMem (valPtr id))))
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
    Fill.append_guarded hf hpc' ht hc hd hc' hop hi' hi hb' ho' hTail hNext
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
  tail : id ≠ 0 → Fill.TailBound s (bucketHere s t id h)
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


set_option maxHeartbeats 240000

def fillStack (p : Word) := word (p.toNat - 96)

theorem fill_stack_room {p : Word} (hr : room p 4) (ha : 1361160 ≤ p.toNat) :
    room (fillStack p) 12 ∧ cell (fillStack p) 12 = p ∧ 1361064 ≤ (fillStack p).toNat := by
  have hm := p.isLt
  have hp : (fillStack p).toNat = p.toNat - 96 := by
    simp only [fillStack,word,BitVec.toNat_ofNat]
    omega
  have ho : room (fillStack p) 12 := by
    unfold room
    rw [hp]
    obtain ⟨hb,hmod⟩ := hr
    exact ⟨by omega,by omega⟩
  refine ⟨ho,?_,by rw [hp];omega⟩
  rw [BitVec.toNat_eq,cell_nat ho le_rfl,hp]
  omega

private theorem init_outer (s : MachineState) :
    ∀ r ∈ [.x26,.x27], (Fill.initialized s).getReg r = s.getReg r := by
  have hg : RegsPreserved [.x11,.x12,.x13,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25]
      s (Fill.initialized s) := SymState.regsPreserved (st:=Fill.initRun.res.st) rfl _ _
  intro r hr
  exact hg r (by cases r <;> simp at hr ⊢)

private theorem frame_after_init {s v u : MachineState} {p : Word} {t : ℕ}
    (hc : Fill.Control u p t) (hr : room p 12) (ha : 1361064 ≤ p.toNat)
    (hl : Fill.callerLink (s.getReg .x1)) (hs : s.getReg .x2 = cell p 12)
    (hvs : Fill.Saved s v p) (hvm : u.mem = v.mem)
    (hvr : ∀ r ∈ [.x26,.x27], u.getReg r = s.getReg r) : Frame s u p t := by
  exact ⟨hc,hr,ha,fun j hj ht => (congrFun hvm _).trans (hvs j hj ht),hl,hs,hvr⟩

private theorem setup_prefix {s : MachineState} {p : Word} {t cur : ℕ}
    (hp : s.pc = 0x20cc) (hs : s.getReg .x2 = cell p 12)
    (ht : s.getReg .x10 = word t) (hu : t < 1024) (hr : room p 12)
    (ha : 1361064 ≤ p.toNat)
    (hcur : s.getMem (rowAddr t 8) = word cur) :
    ∃ v, Steps keygenImage s 13 13 v ∧ v.pc = 0x2100 ∧ v.getReg .x2 = p ∧
      v.getReg .x8 = cell p 12 ∧ v.getReg .x10 = word t ∧
      Fill.Saved s v p ∧ Stable s v (p.toNat+8) (p.toNat+96) ∧
      (∀ r ∈ [.x26,.x27], v.getReg r = s.getReg r) ∧
      v.getMem (rowAddr t 8) = word cur := by
  obtain ⟨hv,hsp,hfp,hg,hsv,hmv⟩ := Fill.push_steps hp hs hr
  have hret : (Fill.pushed s).getMem (rowAddr t 8) = word cur := by
    refine (hmv _ (Or.inl ?_)).trans hcur
    rw [row_nat hu (by decide)]
    omega
  refine ⟨Fill.pushed s,hv,rfl,hsp,hfp,(hg .x10 (by decide)).trans ht,hsv,hmv,?_,hret⟩
  intro r h
  exact hg r (by cases r <;> simp at h ⊢)

/-- Run the physical fill prologue through the initial cursor test. -/
theorem fill_setup {s : MachineState} {p : Word} {t cur : ℕ}
    (hp : s.pc = 0x20cc) (hs : s.getReg .x2 = cell p 12)
    (ht : s.getReg .x10 = word t) (hu : t < 1024) (hr : room p 12)
    (ha : 1361064 ≤ p.toNat) (hl : Fill.callerLink (s.getReg .x1))
    (hcur : s.getMem (rowAddr t 8) = word cur) :
    ∃ u, Steps keygenImage s 32 32 u ∧ Frame s u p t ∧
      u.pc = Fill.initPC (word cur) ∧ u.getReg .x13 = word cur ∧
      Stable s u (p.toNat+8) (p.toNat+96) := by
  obtain ⟨v,hv,hpc,hsp,hfp,harg,hsv,hmv,hgr,hcv⟩ := setup_prefix hp hs ht hu hr ha hcur
  obtain ⟨hw,hwpc,hcurw,hc,hm⟩ := Fill.init_steps hpc hsp hfp harg hu
  have hframe := frame_after_init hc hr ha hl hs hsv hm
    (fun r he => (init_outer v r he).trans (hgr r he))
  refine ⟨Fill.initialized v,hv.trans hw,hframe,hwpc.trans (congrArg Fill.initPC hcv),
    hcurw.trans hcv,?_⟩
  intro q hq
  exact (congrFun hm q).trans (hmv q hq)

theorem setup_from_more {s u : MachineState} {p : Word} {t cur : ℕ}
    (h : More.FillEntry s u p t) (ht : t < 1024) (hr : room p 4) (ha : 1361160 ≤ p.toNat)
    (hc : u.getMem (rowAddr t 8) = word cur) :
    ∃ v, Steps keygenImage u 32 32 v ∧ Frame u v (fillStack p) t ∧
      v.pc = Fill.initPC (word cur) ∧ v.getReg .x13 = word cur ∧
      Stable u v ((fillStack p).toNat+8) ((fillStack p).toNat+96) := by
  obtain ⟨hf,he,hh⟩ := fill_stack_room hr ha
  exact fill_setup h.pc (h.sp.trans he.symm) h.arg ht hf hh (Or.inl h.link) hc

/-- A child with a full table is checked and returns independently of the oracle,
including the extra native check made when the ideal fill has no fuel. -/
theorem exhausted_child {entry s : MachineState} {p : Word} {t : ℕ} {h : Half}
    (hc : Called entry s p t h) (ht : t < 512) (hf : ¬ More.available s (selected t h)) :
    ∃ u, Steps keygenImage s 11 11 u ∧ Frame entry u p t ∧
      u.pc = 0x2164 ∧ u.getReg .x10 = 0 ∧ u.mem = s.mem := by
  have hh : selected t h < 1024 := by unfold selected;split <;> omega
  obtain ⟨u,hu,hpc,hzero,hg,hm⟩ := More.exhausted_steps hc.pc hc.child hh hc.link hf
  have hp : Fill.paused s u := by
    refine ⟨hg .x2 (by decide),?_⟩
    intro r he
    exact hg r (by cases r <;> simp [Fill.callee] at he ⊢)
  exact ⟨u,hu,hc.frame.withMemory (hc.frame.control.move hp)
    (fun r he => hg r (by cases r <;> simp at he ⊢)) hm,hpc,hzero,hm⟩

def KeepsAbove (base : ℕ) (s u : MachineState) : Prop :=
  ∀ a : Word, base ≤ a.toNat → u.getMem a = s.getMem a

theorem KeepsAbove.trans {base : ℕ} {s u v : MachineState}
    (h : KeepsAbove base s u) (g : KeepsAbove base u v) : KeepsAbove base s v :=
  fun a ha => (g a ha).trans (h a ha)

theorem KeepsAbove.raise {base lim : ℕ} {s u : MachineState}
    (h : KeepsAbove base s u) (g : base ≤ lim) : KeepsAbove lim s u :=
  fun a ha => h a (g.trans ha)

theorem cursor_keeps {s u : MachineState} {base t : ℕ}
    (hm : Fill.CursorStable s u t) (ht : t < 1024) (hb : 1361064 ≤ base) :
    KeepsAbove base s u := by
  intro q hq
  apply hm
  right
  rw [row_nat ht (by decide)]
  omega

theorem frame_keeps {entry s u : MachineState} {p : Word} {t : ℕ}
    (hf : Frame entry s p t) (hc : Fill.Control u p t)
    (hr : ∀ r ∈ [.x26,.x27], u.getReg r = s.getReg r)
    (hm : KeepsAbove (p.toNat+8) s u) : Frame entry u p t := by
  refine ⟨hc,hf.stack,hf.above,?_,hf.link,hf.caller,?_⟩
  · intro j h1 h2
    exact (hm _ (by rw [cell_nat hf.stack (by omega)];omega)).trans (hf.saved j h1 h2)
  · intro r he
    exact (hr r he).trans (hf.outer r he)

private theorem call_preserved {s u : MachineState} (h : RegsPreserved More.callRegs s u) :
    Fill.paused s u := by
  refine ⟨h .x2 (by decide),?_⟩
  intro r he
  exact h r (by cases r <;> simp [More.callRegs,Fill.callee] at he ⊢)

/-- Reconstruct the fill frame after a recursive more return. -/
theorem called_frame {entry s u : MachineState} {pf : Word} {t id : ℕ} {h : Half}
    (hc : Called entry s pf t h) (hr : More.Returned s u (word id))
    (hm : KeepsAbove (pf.toNat+8) s u) :
    Frame entry u pf t ∧ u.getReg .x9 = word (selected t h) := by
  have houter : ∀ r ∈ [.x26,.x27], u.getReg r = s.getReg r := by
    intro r he
    exact hr.regs r (by cases r <;> simp [More.callRegs] at he ⊢)
  exact ⟨frame_keeps hc.frame (hc.frame.control.move (call_preserved hr.regs)) houter hm,
    (hr.regs .x9 (by decide)).trans hc.side⟩

private theorem ptr_lt_keys {b base : ℕ} {q : Word} (hb : b < 8110)
    (hs : 7313504 ≤ base) (hq : base ≤ q.toNat) :
    q ≠ alignToDword (ptr32 Fill.keysBase b) := by
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,show Fill.keysBase = 82072 from rfl,
    ptr32_nat room_keys hb.le]
  omega

private theorem ptr_lt_hits {b base : ℕ} {q : Word} (hb : b < 8110)
    (hs : 7313504 ≤ base) (hq : base ≤ q.toNat) :
    q ≠ alignToDword (ptr32 Fill.hitsBase b) := by
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Fill.roomHits hb.le]
  unfold Fill.hitsBase at *
  omega

private theorem ptr_lt_next {i base : ℕ} {q : Word} (hi : i < 160000)
    (hs : 7313504 ≤ base) (hq : base ≤ q.toNat) :
    q ≠ alignToDword (ptr32 Fill.nextBase i) := by
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat Fill.roomNext hi.le]
  unfold Fill.nextBase at *
  omega

/-- Queue updates modify only the tree slots and the three bucket/link arrays,
which all end below the caller's stack. -/
theorem enqueue_keeps {s : MachineState} {t id b opp base : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110)
    (htail : Fill.TailBound s b) (hs : 7313504 ≤ base) :
    KeepsAbove base s (Fill.enqueue s t id b opp) := by
  intro q hq
  have hrow (j : ℕ) (hj : j < 14) : q ≠ rowAddr t j := by
    rw [ne_eq,BitVec.toNat_eq,row_nat ht hj]
    omega
  have had : q ≠ alignToDword (Fill.appendDest s b) := by
    unfold Fill.appendDest
    split
    · exact ptr_lt_keys hb hs hq
    · rename_i hne
      exact ptr_lt_next (htail hne) hs hq
  rw [Fill.enqueue,Fill.bucketFinished,MachineState.getMem_setMem_ne (hrow 8 (by decide)),
    MachineState.setWord32,MachineState.getMem_setMem_ne (ptr_lt_next hi hs hq),
    Fill.setHits,MachineState.setWord32,MachineState.getMem_setMem_ne (ptr_lt_hits hb hs hq),
    Fill.linked,MachineState.setWord32,MachineState.getMem_setMem_ne had,
    Fill.bookkeep,MachineState.getMem_setMem_ne (hrow 9 (by decide)),
    MachineState.getMem_setMem_ne (hrow 6 (by decide))]

theorem append_keeps {entry s u : MachineState} {pf : Word} {t id base : ℕ}
    {h : Half} {a : Option VT × St} (hd : Delivery entry s pf t id h a)
    (ht : t < 1024) (hn : id ≠ 0) (hs : 7313504 ≤ base)
    (hm : u.mem = (enqueueChild s t id h).mem) : KeepsAbove base s u := by
  intro q hq
  exact (congrFun hm q).trans (enqueue_keeps ht hd.limit (hd.own hn) (hd.tail hn) hs q hq)

def PairBound (w : Word) : Prop := firstId w < 160000 ∧ secondId w < 160000

private theorem pair_zero : PairBound 0 := by unfold PairBound; decide

private theorem linked_mem_bound {s : MachineState} {b y : ℕ} {ys : List ℕ}
    (hl : Links s b ys) (hy : y ∈ ys) : y < 160000 := by
  induction ys with
  | nil => simp at hy
  | cons i ys ih =>
    rw [List.mem_cons] at hy
    rcases hy with rfl|hh
    · exact hl.2.1
    · exact ih hl.2.2.2 hh

/-- Every ideal head encoded by a physical bucket fits the insert ABI. -/
theorem pack_bound {s : MachineState} {t off : ℕ} {ids : List ℕ} {h : Half}
    {pick : Pick} (hb : Bucket s t off ids h pick) (ok : Bool) : PairBound (packFill pick (ok,h)) := by
  cases ok
  · exact pair_zero
  · cases hq : h.q with
    | nil =>
      rw [packFill,hq]
      exact pair_zero
    | cons a as =>
      have he := head_matches s t off ids
      rw [← hb.queue,hq] at he
      cases hp : Fill.firstMatch s t off ids with
      | none => simp [hp] at he
      | some v =>
        rcases v with ⟨y,ys⟩
        have hy := linked_mem_bound hb.links (first_member hp)
        have hval : pick h a = pairAt s t off y := by
          rw [hp] at he
          exact Option.some.inj he
        rw [packFill,hq]
        change PairBound (packedHead pick h a)
        unfold packedHead
        rw [hval]
        split
        · exact ⟨by decide,by decide⟩
        · unfold pairAt
          split
          · have h := Fill.pair_ids hy hb.limit
            exact ⟨h.1.symm ▸ hy,h.2.symm ▸ hb.limit⟩
          · have h := Fill.pair_ids hb.limit hy
            exact ⟨h.1.symm ▸ hb.limit,h.2.symm ▸ hy⟩

private def NativeDriver.bounded {World : Type} {entry : MachineState} {p : Word}
    {t b : ℕ} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeDriver World entry p t b pick nl nr) : Driver World b nl nr :=
  { D.driver with
    finish w r u := D.driver.finish w r u ∧ PairBound (packFill pick r)
    found := by
      intro w n h s hs he
      obtain ⟨u,k,hk,hd,hf⟩ := D.driver.found w n h s hs he
      obtain ⟨x,ids,hb,hb'⟩ := (D.view w n h s hs).bucket
      exact ⟨u,k,hk,hd,hf,pack_bound hb true⟩
    outOfFuel := by
      intro w h s hs he
      obtain ⟨u,w',k,hk,hd,hf⟩ := D.driver.outOfFuel w h s hs he
      exact ⟨u,w',k,hk,hd,hf,pair_zero⟩
    rejected := by
      intro w n h s a hs
      obtain ⟨u,k,hk,hd,hf⟩ := D.driver.rejected w n h s a hs
      exact ⟨u,k,hk,hd,hf,pair_zero⟩
  }

theorem native_bounded {World : Type} {entry s : MachineState} {p : Word} {t b n : ℕ} {h : Half}
    {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeDriver World entry p t b pick nl nr) {w : World} (hs : D.state w n h s) :
    Within keygenImage s (fillM b nl nr n h) (D.limit n h)
      (fun u r => ∃ w', D.final w' r u ∧ Returned entry u (packFill pick r) ∧
        PairBound (packFill pick r)) := by
  refine (run D.bounded hs).weaken le_rfl ?_
  rintro u r ⟨w',⟨hf,hr⟩,hb⟩
  exact ⟨w',hf,hr,hb⟩

theorem returned_to_more {entry u : MachineState} {p w : Word}
    (hr : room p 4) (hl : entry.getReg .x1 = 0x28fc) (ht : Returned entry u w)
    (hb : PairBound w) (hm : KeepsAbove (p.toNat+8) entry u) :
    More.FillReturn entry u p w := by
  exact ⟨More.CalleeReturn.of_frame hr ht.regs.1 ht.regs.2 hm,ht.pc.trans hl,
    ht.result,hb.1,hb.2⟩

/-- Fully enter fill from more, then return with its ABI contract and a
reserve for the caller's failure or insertion continuation. -/
theorem fill_for_more {World : Type} {s entry : MachineState} {p : Word} {t b n d cur reserve : ℕ}
    {h : Half} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeDriver World entry (fillStack p) t b pick nl nr) {w : World}
    {F : MachineState → Bool × Half → ℕ → Prop}
    (he : More.FillEntry s entry p t) (hr : room p 4) (ha : 1361160 ≤ p.toNat)
    (hc : entry.getMem (rowAddr t 8) = word cur) (hb : cur < 160000)
    (boot : ∀ u, Entered entry u (fillStack p) t cur → D.state w n h u)
    (tail : ∀ u a w', D.final w' a u →
      KeepsAbove (p.toNat+8) entry u ∧ F u a reserve ∧
      (if firstId (packFill pick a) = 0 then 8 else 24) ≤ reserve)
    (fee : 33 + D.limit n h + reserve ≤ d) :
    Reserves keygenImage entry (fillM b nl nr n h) d
      (fun v a r => More.FillReturn entry v p (packFill pick a) ∧ F v a r ∧
        (if firstId (packFill pick a) = 0 then 8 else 24) ≤ r) := by
  obtain ⟨u,hs,hf,hpc,hhead,hm⟩ := setup_from_more he (by have := D.tree;omega) hr ha hc
  obtain ⟨v,k,hv,hk,hentry⟩ := enter_dispatch hf hpc hhead hb hm
  have hc : Within keygenImage entry (fillM b nl nr n h) (33 + D.limit n h)
      (fun u a => ∃ w', D.final w' a u ∧ Returned entry u (packFill pick a) ∧
        PairBound (packFill pick a)) :=
    Within.prefix_steps (hs.trans hv) (native_bounded D (boot v hentry)) (by omega) (by omega)
  have hres := Reserves.of_within (e:=reserve) hc (P:=fun v a r =>
    More.FillReturn entry v p (packFill pick a) ∧ F v a r ∧
      (if firstId (packFill pick a) = 0 then 8 else 24) ≤ r) ?_
  · exact hres.spend fee (fun _ _ r hp => ⟨r,hp,by omega⟩)
  · rintro u a ⟨w',hworld,hreturn,hbounded⟩
    obtain ⟨hsaved,hf,hallow⟩ := tail u a w' hworld
    exact ⟨returned_to_more hr he.link hreturn hbounded hsaved,hf,hallow⟩

/-- The reserve follows the actual child outcome. An append spends only the
cost of the executed append and passes its remaining budget to the next
loop state, rather than committing to a fixed child-plus-tail allocation. -/
structure RelativeDriver (World : Type) (b : ℕ)
    (nl nr : St → OracleComp HashSpec (Option VT × St)) where
  loop : World → ℕ → Half → MachineState → Prop
  call : World → ℕ → Half → MachineState → ℕ → Prop
  reply : World → ℕ → Half → (Option VT × St) → MachineState → ℕ → Prop
  finish : World → (Bool × Half) → MachineState → ℕ → Prop
  bound : World → ℕ → Half → ℕ
  found : ∀ w n h s, loop w n h s → h.q ≠ [] →
    ∃ u k r, Steps keygenImage s k k u ∧ k+r ≤ bound w n h ∧ finish w (true,h) u r
  exhausted : ∀ w h s, loop w 0 h s → h.q = [] →
    ∃ u w' k r, Steps keygenImage s k k u ∧ k+r ≤ bound w 0 h ∧ finish w' (false,h) u r
  dispatch : ∀ w n h s, loop w (n+1) h s → h.q = [] →
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ bound w (n+1) h ∧
      call w n h u (bound w (n+1) h-k)
  child : ∀ w n h s d, call w n h s d →
    Reserves keygenImage s (request nl nr h) d
      (fun u a r => ∃ w', reply w' n h a u r)
  rejected : ∀ w n h s a d, reply w n h (none,a) s d →
    ∃ u k r, Steps keygenImage s k k u ∧ k+r ≤ d ∧
      finish w (false,reject h a) u r
  appended : ∀ w n h s a x d, reply w n h (some x,a) s d →
    ∃ u k, Steps keygenImage s k k u ∧ k+bound w n (accept b h x a) ≤ d ∧
      loop w n (accept b h x a) u

private theorem reserve_ret {α : Type} {s u : MachineState} {x : α} {k r d : ℕ}
    {P : MachineState → α → ℕ → Prop} (hs : Steps keygenImage s k k u)
    (hc : k+r ≤ d) (hp : P u x r) : Reserves keygenImage s (pure x) d P :=
  (Reserves.prefix_steps hs (Reserves.pure_result x hp) le_rfl le_rfl).spend hc
    (fun _ _ r h => ⟨r,h,by omega⟩)

theorem run_relative {World : Type} {b : ℕ} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : RelativeDriver World b nl nr) {s : MachineState} {w : World} {h : Half} {n : ℕ}
    (hstate : D.loop w n h s) :
    Reserves keygenImage s (fillM b nl nr n h) (D.bound w n h)
      (fun u a r => ∃ w', D.finish w' a u r) := by
  induction n generalizing s w h with
  | zero =>
    rw [fillM]
    by_cases he : h.q = []
    · obtain ⟨u,w',k,r,hk,hb,hf⟩ := D.exhausted w h s hstate he
      simpa [he] using (reserve_ret hk hb (P:=fun v a r => ∃ w', D.finish w' a v r) ⟨w',hf⟩)
    · obtain ⟨u,k,r,hk,hb,hf⟩ := D.found w 0 h s hstate he
      have hv : (!h.q.isEmpty) = true := by cases hq : h.q <;> simp_all
      rw [hv]
      exact reserve_ret hk hb ⟨w,hf⟩
  | succ n ih =>
    by_cases he : h.q = []
    · rw [fill_request b n nl nr h he]
      obtain ⟨v,k,hk,hkb,hcall⟩ := D.dispatch w n h s hstate he
      let d := D.bound w (n+1) h
      have hs := D.child w n h v (d-k) hcall
      have htail : ∀ u a r, (∃ w', D.reply w' n h a u r) →
          Reserves keygenImage u
            (match a.1 with
             | none => pure (false,reject h a.2)
             | some x => fillM b nl nr n (accept b h x a.2)) r
            (fun u a r => ∃ w', D.finish w' a u r) := by
        rintro u ⟨_ | x,a⟩ r ⟨w',hw⟩
        · obtain ⟨z,j,r',hj,hjb,hf⟩ := D.rejected w' n h u a r hw
          exact reserve_ret hj hjb ⟨w',hf⟩
        · obtain ⟨z,j,hj,hjb,hf⟩ := D.appended w' n h u a x r hw
          exact (Reserves.prefix_steps hj (ih hf) le_rfl le_rfl).spend hjb
            (fun _ _ r' h => ⟨r',h,by omega⟩)
      have hr := Reserves.prefix_steps hk (hs.bind htail) le_rfl le_rfl
      dsimp only [d] at hr
      rwa [show k+(D.bound w (n+1) h-k) = D.bound w (n+1) h by omega] at hr
    · rw [fillM,if_pos (by simp [he])]
      obtain ⟨u,k,r,hk,hb,hf⟩ := D.found w (n+1) h s hstate he
      exact reserve_ret hk hb ⟨w,hf⟩

private theorem stored_low_mod {s : MachineState} {i b : ℕ} {x : Node}
    (h : (KeyRoot.stored s i).Holds x) (hb : b ≤ 64) :
    x.toNat % 2^b = (s.getMem (valPtr i)).toNat % 2^b := by
  have hd : 2^b ∣ (2:ℕ)^64 := Nat.pow_dvd_pow 2 hb
  have hx := Triple.value h
  change x.toNat = (s.getMem (valPtr i)).toNat +
    ((s.getMem (valPtr i+8#64)).toNat + (0:Word).toNat * 2^64) * 2^64 at hx
  calc
    x.toNat % 2^b = (x.toNat % 2^64) % 2^b := (Nat.mod_mod_of_dvd _ hd).symm
    _ = (s.getMem (valPtr i)).toNat % 2^b := by
      rw [hx,Nat.add_mul_mod_self_right,Nat.mod_mod_of_dvd _ hd]

private theorem xor_nat_zero (x y : ℕ) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro he
    have h := congrArg (fun n : ℕ => x ^^^ n) he
    simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] using h.symm
  · rintro rfl
    exact Nat.xor_self _

/-- A comparison against a correctly initialized mask implements the ideal
agreement test on the two stored nodes. -/
theorem match_agree {s : MachineState} {t i j b : ℕ} {x y : Node}
    (hb : b ≤ 64) (hm : s.getMem (rowAddr t 1) = word (2^b-1))
    (hx : (KeyRoot.stored s i).Holds x) (hy : (KeyRoot.stored s j).Holds y) :
    Fill.matchBits s t i j = 0#64 ↔ agree b x y = true := by
  have hz : 2^b-1 < 2^64 := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) hb
    have := Nat.two_pow_pos b
    omega
  have hm' : (s.getMem (rowAddr t 1)).toNat = 2^b-1 := by
    rw [hm,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hz]
  rw [Fill.matchBits,BitVec.toNat_eq,BitVec.toNat_and,hm',BitVec.toNat_xor,
    Nat.and_two_pow_sub_one_eq_mod,Nat.xor_mod_two_pow,show (0#64).toNat = 0 by rfl,
    xor_nat_zero,← stored_low_mod hx hb,← stored_low_mod hy hb,agree,beq_iff_eq]

theorem fifo_agree {s : MachineState} {t i b : ℕ} {x : VT} {ids : List ℕ} {read : ℕ → VT}
    (hb : b ≤ 64) (hm : s.getMem (rowAddr t 1) = word (2^b-1))
    (hx : (KeyRoot.stored s i).Holds x.val)
    (hy : ∀ j ∈ ids, (KeyRoot.stored s j).Holds (read j).val) :
    fifoPairs s t i ids =
      (ids.filter fun j => agree b x.val (read j).val).map (pairAt s t i) := by
  induction ids with
  | nil => rfl
  | cons j ids ih =>
    have hh := match_agree hb hm hx (hy j (by simp))
    have ht := ih (fun k hk => hy k (List.mem_cons_of_mem _ hk))
    by_cases he : agree b x.val (read j).val = true <;> simp [fifoPairs,hh,he,ht]

private theorem seen_cap {tr : Tr} {s : St} {live : Bool} (h : Replay.Well tr live s) :
    (Replay.seen s).length ≤ tr.cap := by
  cases tr <;> cases s
  · exact h
  · cases h
  · cases h
  · simpa only [Replay.seen,List.length_map,Tr.cap] using h.1

theorem replay_full {b : ℕ} {tl tr : Tr} {es : List Replay.Entry} {h : Half}
    (hc : Replay.Cursor b tl tr es true h)
    (he : h.xs.length + h.ys.length = tl.cap + tr.cap) :
    (Replay.seen h.l).length = tl.cap ∧ (Replay.seen h.r).length = tr.cap := by
  have hL : h.xs.length = (Replay.seen h.l).length := by
    simpa only [Replay.values,List.length_map] using congrArg List.length (hc.x.all rfl)
  have hR : h.ys.length = (Replay.seen h.r).length := by
    simpa only [Replay.values,List.length_map] using congrArg List.length (hc.y.all rfl)
  have hl := seen_cap hc.left
  have hr := seen_cap hc.right
  omega

theorem selected_exhausted {s : MachineState} {t b : ℕ} {tl tr : Tr} {es : List Replay.Entry}
    {h : Half} (hv : Replay.Cursor b tl tr es true h)
    (he : h.xs.length + h.ys.length = tl.cap + tr.cap)
    (hleft : More.available s (2*t) ↔ (Replay.seen h.l).length < tl.cap)
    (hright : More.available s (2*t+1) ↔ (Replay.seen h.r).length < tr.cap) :
    ¬ More.available s (selected t h) := by
  obtain ⟨hl,hr⟩ := replay_full hv he
  by_cases hb : h.xs.length = h.ys.length
  · rw [selected,if_pos hb,Nat.add_zero,hleft,hl]
    exact Nat.lt_irrefl _
  · rw [selected,if_neg hb,hright,hr]
    exact Nat.lt_irrefl _

/-- Terminal handling when the next child has reached its capacity. It uses
only ordinary instructions, including the child check absent from ideal fuel zero. -/
theorem fuel_zero {entry s : MachineState} {p : Word} {t x : ℕ} {ids : List ℕ}
    {h : Half} {pick : Pick} (f : Frame entry s p t) (ht : t < 512)
    (b : Bucket s t x ids h pick) (he : h.q = [])
    (hh : Balanced h) (hn : h.xs.length+h.ys.length < 2^64)
    (hcount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length))
    (hcap : ∀ u, Called entry u p t h → Fill.CursorStable s u t →
      ¬ More.available u (selected t h)) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 23*ids.length+32 ∧
      Returned entry u 0 ∧ Fill.CursorStable s u t := by
  obtain ⟨v,k,hv,hk,hcall,hm⟩ := dispatch f (by omega) b he hh hn hcount
  obtain ⟨r,hr,hf,hpc,hzero,hrm⟩ := exhausted_child hcall ht (hcap v hcall hm)
  obtain ⟨u,hu,hret,hum⟩ := reject_return hf hpc hzero
  have hmem := hum.trans hrm
  exact ⟨u,k+11+14,(hv.trans hr).trans hu,by omega,hret,
    hm.trans (fun q _ => congrFun hmem q)⟩

private theorem key_room : room32 Fill.keysBase 8110 := room_keys

private theorem ptr_align {b n i : ℕ} (h : room32 b n) (hi : i ≤ n) :
    (ptr32 b i).toNat % 4 = 0 := by
  rw [ptr32_nat h hi]
  have he := h.1
  omega

private theorem load32_store64_ne {s : MachineState} {a q v : Word}
    (h : alignToDword q ≠ a) : (s.setMem a v).getWord32 q = s.getWord32 q := by
  rw [MachineState.getWord32,MachineState.getMem_setMem_ne h]
  rfl

private theorem load32_store32_ne {s : MachineState} {a q : Word} {v : BitVec 32}
    (ha : a.toNat % 4 = 0) (hq : q.toNat % 4 = 0) (h : q ≠ a) :
    (s.setWord32 a v).getWord32 q = s.getWord32 q :=
  store32_other s a q v ha hq h

private theorem load32_store32_if {s : MachineState} {base size a q : ℕ} {v : BitVec 32}
    (hr : room32 base size) (ha : a ≤ size) (hq : q ≤ size) :
    (s.setWord32 (ptr32 base a) v).getWord32 (ptr32 base q) =
      if q = a then v else s.getWord32 (ptr32 base q) := by
  by_cases he : q = a
  · subst q
    rw [if_pos rfl,store32_same]
  · rw [if_neg he,load32_store32_ne (ptr_align hr ha) (ptr_align hr hq)]
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat hr ha,ptr32_nat hr hq]
    omega

private theorem ptr_row_ne {base size k t j : ℕ} (hr : room32 base size)
    (hk : k ≤ size) (ht : t < 1024) (hj : j < 14)
    (hd : base+4*size < 1246360 ∨ 1361064 ≤ base) :
    alignToDword (ptr32 base k) ≠ rowAddr t j := by
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,ptr32_nat hr hk,row_nat ht hj]
  have ha := hr.1
  omega

private theorem ptr_ranges_ne {a b na nb i j : ℕ} (ha : room32 a na)
    (hb : room32 b nb) (hi : i ≤ na) (hj : j ≤ nb)
    (hd : a+4*na < b ∨ b+4*nb < a) :
    ptr32 a i ≠ ptr32 b j := by
  rw [ne_eq,BitVec.toNat_eq,ptr32_nat ha hi,ptr32_nat hb hj]
  omega

private theorem load32_bookkeep {s : MachineState} {t id base size j : ℕ} {cnt : Word}
    (hr : room32 base size) (hj : j ≤ size) (ht : t < 1024)
    (hd : base+4*size < 1246360 ∨ 1361064 ≤ base) :
    (Fill.bookkeep s t id cnt).getWord32 (ptr32 base j) = s.getWord32 (ptr32 base j) := by
  rw [Fill.bookkeep,load32_store64_ne (ptr_row_ne hr hj ht (by decide : 9 < 14) hd),
    load32_store64_ne (ptr_row_ne hr hj ht (by decide : 6 < 14) hd)]

def nativeHead (s : MachineState) (b : ℕ) := s.getWord32 (ptr32 Fill.keysBase b)

theorem enqueue_keys {s : MachineState} {t id b opp j : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hj : j < 8110)
    (htail : Fill.TailBound s b) :
    nativeHead (Fill.enqueue s t id b opp) j =
      if nativeHead s b = 0#32 ∧ j = b then BitVec.ofNat 32 id else nativeHead s j := by
  unfold nativeHead
  have hm (k : ℕ) (hk : k < 14) :=
    ptr_row_ne key_room hj.le ht hk (by decide)
  have hn (k : ℕ) (hk : k < 160000) :=
    ptr_ranges_ne key_room Fill.roomNext hj.le hk.le (by decide)
  have hh := ptr_ranges_ne key_room Fill.roomHits hj.le hb.le (by decide)
  rw [Fill.enqueue,Fill.bucketFinished,load32_store64_ne (hm 8 (by decide)),
    load32_store32_ne (ptr_align Fill.roomNext hi.le) (ptr_align key_room hj.le) (hn id hi),
    Fill.setHits,load32_store32_ne (ptr_align Fill.roomHits hb.le) (ptr_align key_room hj.le) hh,
    Fill.linked,Fill.appendDest]
  split <;> rename_i hz
  · rw [load32_store32_if key_room hb.le hj.le,load32_bookkeep key_room hj.le ht (by decide)]
    simp [hz]
  · have ht' := htail hz
    rw [load32_store32_ne (ptr_align Fill.roomNext ht'.le) (ptr_align key_room hj.le)
      (hn (Fill.tailId s b) ht'),load32_bookkeep key_room hj.le ht (by decide)]
    simp [show s.getWord32 (ptr32 Fill.keysBase b) ≠ 0#32 from hz]

theorem enqueue_hits {s : MachineState} {t id b opp j : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hj : j < 8110)
    (htail : Fill.TailBound s b) :
    (Fill.enqueue s t id b opp).getWord32 (ptr32 Fill.hitsBase j) =
      if j = b then BitVec.ofNat 32 id else s.getWord32 (ptr32 Fill.hitsBase j) := by
  have hm (k : ℕ) (hk : k < 14) :=
    ptr_row_ne Fill.roomHits hj.le ht hk (by decide)
  have hn (k : ℕ) (hk : k < 160000) :=
    ptr_ranges_ne Fill.roomHits Fill.roomNext hj.le hk.le (by decide)
  have hh := ptr_ranges_ne Fill.roomHits key_room hj.le hb.le (by decide)
  rw [Fill.enqueue,Fill.bucketFinished,load32_store64_ne (hm 8 (by decide)),
    load32_store32_ne (ptr_align Fill.roomNext hi.le) (ptr_align Fill.roomHits hj.le) (hn id hi),
    Fill.setHits,load32_store32_if Fill.roomHits hb.le hj.le,Fill.linked,Fill.appendDest]
  by_cases he : j = b
  · simp [he]
  · rw [if_neg he,if_neg he]
    split <;> rename_i hz
    · rw [load32_store32_ne (ptr_align key_room hb.le) (ptr_align Fill.roomHits hj.le) hh,
        load32_bookkeep Fill.roomHits hj.le ht (by decide)]
    · have ht' := htail hz
      rw [load32_store32_ne (ptr_align Fill.roomNext ht'.le) (ptr_align Fill.roomHits hj.le)
        (hn (Fill.tailId s b) ht'),load32_bookkeep Fill.roomHits hj.le ht (by decide)]

theorem enqueue_next {s : MachineState} {t id b opp j : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hj : j < 160000)
    (htail : Fill.TailBound s b) :
    (Fill.enqueue s t id b opp).getWord32 (ptr32 Fill.nextBase j) =
      if j = id then 0 else
      if nativeHead s b ≠ 0#32 ∧ j = Fill.tailId s b then BitVec.ofNat 32 id
      else s.getWord32 (ptr32 Fill.nextBase j) := by
  have hm (k : ℕ) (hk : k < 14) :=
    ptr_row_ne Fill.roomNext hj.le ht hk (by decide)
  have hnr := ptr_ranges_ne Fill.roomNext Fill.roomHits hj.le hb.le (by decide)
  have hkr := ptr_ranges_ne Fill.roomNext key_room hj.le hb.le (by decide)
  rw [Fill.enqueue,Fill.bucketFinished,load32_store64_ne (hm 8 (by decide)),
    load32_store32_if Fill.roomNext hi.le hj.le]
  by_cases he : j = id
  · simp [he]
  · rw [if_neg he,if_neg he,Fill.setHits,
      load32_store32_ne (ptr_align Fill.roomHits hb.le) (ptr_align Fill.roomNext hj.le) hnr,
      Fill.linked,Fill.appendDest]
    unfold nativeHead
    split <;> rename_i hz
    · rw [load32_store32_ne (ptr_align key_room hb.le) (ptr_align Fill.roomNext hj.le) hkr,
        load32_bookkeep Fill.roomNext hj.le ht (by decide)]
      simp [hz]
    · rw [load32_store32_if Fill.roomNext (htail hz).le hj.le,
        load32_bookkeep Fill.roomNext hj.le ht (by decide)]
      simp [show s.getWord32 (ptr32 Fill.keysBase b) ≠ 0#32 from hz]

/-- A physical bucket stores the first and last record, and links the intervening FIFO. -/
structure BucketList (s : MachineState) (b : ℕ) (ids : List ℕ) : Prop where
  links : Links s Fill.nextBase ids
  head : nativeHead s b = BitVec.ofNat 32 (headId ids)
  tail : ids ≠ [] → Fill.tailId s b = ids.getLastD 0

private theorem member_bound32 {s : MachineState} {base : ℕ} {ids : List ℕ} {i : ℕ}
    (hs : Links s base ids) (hi : i ∈ ids) : i < 160000 := by
  induction ids with
  | nil => cases hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · exact hs.2.1
    · exact ih hs.2.2.2 hm

private theorem last_bound {s : MachineState} {base : ℕ} {ids : List ℕ}
    (hs : Links s base ids) : ids.getLastD 0 < 160000 := by
  cases ids with
  | nil => decide
  | cons i ids =>
    apply member_bound32 hs
    rw [List.getLastD_cons]
    exact List.getLastD_mem_cons

private theorem last_append_singleton (ids : List ℕ) (i a : ℕ) :
    (ids ++ [i]).getLastD a = i := by
  induction ids generalizing a with
  | nil => rfl
  | cons j ids ih =>
    rw [List.cons_append,List.getLastD_cons]
    exact ih j

private theorem links_append {s u : MachineState} {base id : ℕ} {ids : List ℕ}
    (hs : Links s base ids) (hd : ids.Nodup) (hf : id ∉ ids) (hi : id < 160000) (hn : 0 < id)
    (hnew : u.getWord32 (ptr32 base id) = 0#32)
    (hold : ∀ j ∈ ids, u.getWord32 (ptr32 base j) =
      if j = ids.getLastD 0 then BitVec.ofNat 32 id else s.getWord32 (ptr32 base j)) :
    Links u base (ids ++ [id]) := by
  induction ids with
  | nil => exact ⟨hn,hi,hnew,trivial⟩
  | cons j ids ih =>
    have hj := hold j (by simp)
    rcases hs with ⟨hjp,hjb,hjold,hs⟩
    cases ids with
    | nil =>
      exact ⟨hjp,hjb,hj.trans (if_pos rfl),hn,hi,hnew,trivial⟩
    | cons k ids =>
      have ht : (j :: k :: ids).getLastD 0 = (k :: ids).getLastD 0 := rfl
      have hm : (k :: ids).getLastD 0 ∈ k :: ids := by
        rw [List.getLastD_cons]
        exact List.getLastD_mem_cons
      have he : j ≠ (j :: k :: ids).getLastD 0 := by
        intro he
        exact (List.nodup_cons.mp hd).1 (he ▸ (ht.symm ▸ hm))
      rw [if_neg he,hjold] at hj
      exact ⟨hjp,hjb,hj,ih hs (List.nodup_cons.mp hd).2 (by
        intro hh
        exact hf (List.mem_cons_of_mem _ hh)) (fun i hm => by
          rw [← ht]
          exact hold i (List.mem_cons_of_mem _ hm))⟩

private theorem bucket_nonzero {s : MachineState} {b : ℕ} {ids : List ℕ}
    (h : BucketList s b ids) : nativeHead s b ≠ 0#32 ↔ ids ≠ [] := by
  rw [h.head,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (by have hh := head_bounded h.links; omega),show (0#32).toNat = 0 by rfl,zero_head h.links]

theorem BucketList.tail_bound {s : MachineState} {b : ℕ} {ids : List ℕ}
    (hs : BucketList s b ids) : Fill.TailBound s b := by
  intro hne
  rw [hs.tail ((bucket_nonzero hs).mp hne)]
  exact last_bound hs.links
theorem append_bucket {s : MachineState} {t id b opp : ℕ} {ids : List ℕ}
    (ht : t < 1024) (hi : id < 160000) (hn : 0 < id) (hb : b < 8110)
    (hs : BucketList s b ids) (hd : ids.Nodup) (hf : id ∉ ids) :
    BucketList (Fill.enqueue s t id b opp) b (ids ++ [id]) := by
  have ht' := hs.tail_bound
  have hnext (j : ℕ) (hj : j < 160000) :=
    enqueue_next (s:=s) (opp:=opp) ht hi hb hj ht'
  refine ⟨links_append hs.links hd hf hi hn (by simpa using hnext id hi) ?_,
    ?_,?_⟩
  · intro j hm
    have hnon := List.ne_nil_of_mem hm
    rw [hnext j (member_bound32 hs.links hm),if_neg (fun (he : j = id) => hf (he ▸ hm)),hs.tail hnon]
    have hne := (bucket_nonzero hs).2 hnon
    simp [hne]
  · rw [enqueue_keys ht hi hb hb ht']
    cases ids with
    | nil => simp [hs.head,headId]
    | cons i ids =>
      have hne := (bucket_nonzero hs).2 (List.cons_ne_nil i ids)
      rw [if_neg (fun hh => hne hh.1)]
      exact hs.head
  · intro _
    unfold Fill.tailId
    rw [enqueue_hits ht hi hb hb ht',if_pos rfl,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : id < 2^32)]
    exact (last_append_singleton ids id 0).symm

theorem other_bucket {s : MachineState} {t id b opp j : ℕ} {ids others : List ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hj : j < 8110)
    (hne : j ≠ b) (hs : BucketList s b ids) (ho : BucketList s j others)
    (hf : id ∉ others) (hdis : ∀ i ∈ others, i ∉ ids) :
    BucketList (Fill.enqueue s t id b opp) j others := by
  have ht' := hs.tail_bound
  have hp : ∀ i ∈ others,
      (Fill.enqueue s t id b opp).getWord32 (ptr32 Fill.nextBase i) =
        s.getWord32 (ptr32 Fill.nextBase i) := by
    intro i hm
    rw [enqueue_next ht hi hb (member_bound32 ho.links hm) ht',
      if_neg (fun (he : i = id) => hf (he ▸ hm))]
    by_cases he : ids = []
    · have hz : nativeHead s b = 0#32 := by simpa [he,headId] using hs.head
      simp [hz]
    · have hlast : ids.getLastD 0 ∈ ids := by
        cases ids with
        | nil => contradiction
        | cons k ids => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
      have hneq : i ≠ Fill.tailId s b := by
        rw [hs.tail he]
        intro he
        exact hdis i hm (he ▸ hlast)
      simp [hneq]
  refine ⟨?_,?_,?_⟩
  · generalize hs' : Fill.enqueue s t id b opp = u at hp ⊢
    have hl := ho.links
    clear ho
    induction others with
    | nil => trivial
    | cons i others ih =>
      exact ⟨hl.1,hl.2.1,(hp i (by simp)).trans hl.2.2.1,
        ih (fun h => hf (List.mem_cons_of_mem _ h))
          (fun h hm => hdis h (List.mem_cons_of_mem _ hm))
          (fun h hm => hp h (List.mem_cons_of_mem _ hm)) hl.2.2.2⟩
  · rw [enqueue_keys ht hi hb hj ht']
    simpa [hne] using ho.head
  · intro he
    unfold Fill.tailId at *
    rw [enqueue_hits ht hi hb hj ht',if_neg hne]
    exact ho.tail he

theorem fill_status (b n : ℕ) (nl nr : St → OracleComp HashSpec (Option VT × St))
    (h : Half) : PathInv (fun a => a.1 = !a.2.q.isEmpty) (fillM b nl nr n h) := by
  induction n generalizing h with
  | zero => rw [fillM];rfl
  | succ n ih =>
    by_cases he : h.q = []
    · rw [fill_request b n nl nr h he]
      refine PathInv.bind (Out.all _) ?_
      rintro ⟨_ | x,a⟩ _
      · change false = !(reject h a).q.isEmpty
        by_cases hl : h.xs.length = h.ys.length <;> simp [reject,he,hl]
      · exact ih (accept b h x a)
    · rw [fillM,if_pos (by simp [he])]
      change true = !h.q.isEmpty
      cases hq : h.q <;> simp_all

theorem packed_head_nonzero (pick : Pick) (h : Half) (p : VT × VT) :
    firstId (packedHead pick h p) ≠ 0 := by
  unfold packedHead
  split
  · decide
  · assumption

def rootHalf : Half := ⟨St.init (subTree 0),St.init (subTree 1),[],[],[]⟩
def rootFuel : ℕ := (subTree 0).cap + (subTree 1).cap
def rootFrame : Word := 16776608

theorem root_cursor {s : MachineState} {xs : List Leaf} (h : Init.Ready s xs) :
    s.getMem (rowAddr 1 8) = word 0 := by
  have hf := h.forest
  rw [root_shape] at hf
  exact hf.1 8 (by decide)

theorem setup_root {s : MachineState} {xs : List Leaf} (h : FillStart s)
    (hi : Init.Ready s xs) :
    ∃ u, Steps keygenImage s 32 32 u ∧ Frame s u rootFrame 1 ∧
      u.pc = Fill.initPC (word 0) ∧ u.getReg .x13 = word 0 ∧
      Stable s u (rootFrame.toNat+8) (rootFrame.toNat+96) :=
  fill_setup h.pc h.saved.sp h.tree (by decide) (by unfold rootFrame room;decide)
    (by decide) (Or.inr h.link) (root_cursor hi)

/-- The queue world supplies only the two stored child values on success.
The physical pair bounds, packing and caller frame follow from the native run. -/
def PairValues (s : MachineState) (w : Word) (p : VT × VT) : Prop :=
  (KeyRoot.stored s (firstId w)).Holds p.1.val ∧ (KeyRoot.stored s (secondId w)).Holds p.2.val

private theorem root_saved {s u : MachineState} {w : Word}
    (h : FillStart s) (hu : Returned s u w) (hm : KeepsAbove 16776704 s u) : Search.Saved u :=
  ⟨hu.regs.1.trans h.saved.sp,(hm _ (by decide)).trans h.saved.link,
    (hm _ (by decide)).trans h.saved.fp,(hm _ (by decide)).trans h.saved.outer⟩

theorem returned_to_root {R : Search.Reserve} {s u : MachineState} {xs : List Leaf}
    {a : Bool × Half} {d : ℕ} {pick : Pick} (hs : FillStart s)
    (hu : Returned s u (packFill pick a)) (hb : PairBound (packFill pick a))
    (hm : KeepsAbove 16776704 s u) (hstatus : a.1 = !a.2.q.isEmpty)
    (hf : match a.2.q with
          | p :: _ => PairValues u (packFill pick a) p
          | [] => R u xs a.2 d) :
    Remaining R xs u a (21+d) := by
  have hg : u.getReg .x9 = 1 := (hu.regs.2 .x9 (by unfold Fill.callee;decide)).trans hs.ok
  refine ⟨d,rfl,hu.pc.trans hs.link,root_saved hs hu hm,hg,?_⟩
  cases hq : a.2.q with
  | nil =>
    have hp : packFill pick a = 0 := by
      rcases a with ⟨ok,h⟩
      change h.q = [] at hq
      cases ok
      · rfl
      · rw [packFill,hq]
    exact ⟨hu.result.trans hp,by simpa only [hq] using hf⟩
  | cons p ps =>
    have htrue : a.1 = true := by simpa [hq] using hstatus
    have hn : firstId (packFill pick a) ≠ 0 := by
      rcases a with ⟨ok,h⟩
      change ok = true at htrue
      subst ok
      change h.q = p :: ps at hq
      rw [packFill,hq]
      exact packed_head_nonzero _ _ _
    change Chosen u (u.getReg .x10) p
    rw [hu.result]
    have hf' : PairValues u (packFill pick a) p := by simpa only [hq] using hf
    exact ⟨hn,hb.1,hb.2,hf'.1,hf'.2⟩

theorem root_view {s u : MachineState} {xs : List Leaf} {pick : Pick} {maxScan : ℕ}
    (h : Init.Ready s xs) (he : Entered s u rootFrame 1 0) :
    View s u rootFrame 1 maxScan rootHalf pick := by
  have ht := h.forest
  rw [root_shape] at ht
  have hval (j : ℕ) (hj : j = 6 ∨ j = 8 ∨ j = 9) : u.getMem (rowAddr 1 j) = word 0 := by
    have hra : (rowAddr 1 j).toNat < rootFrame.toNat+8 := by
      rw [row_nat (by decide : 1 < 1024) (by omega),show rootFrame.toNat = 16776608 by rfl]
      omega
    rw [he.stable _ (Or.inl hra)]
    rcases hj with rfl|rfl|rfl
    · exact ht.1 6 (by decide)
    · exact ht.1 8 (by decide)
    · exact ht.1 9 (by decide)
  refine ⟨he.frame,Or.inl rfl,by decide,hval 6 (Or.inl rfl),0,[],?_,Nat.zero_le _⟩
  exact ⟨Or.inr ⟨rfl,he.pc⟩,he.head,hval 8 (Or.inr (Or.inl rfl)),hval 9 (Or.inr (Or.inr rfl)),
    by decide,(fun h => absurd rfl h),trivial,rfl⟩

attribute [local irreducible] fillM

private theorem root_program (xs : List Leaf) :
    fillM 19 (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
      rootFuel rootHalf = lazyTop xs := rfl

attribute [local irreducible] lazyTop

private theorem root_status (xs : List Leaf) :
    PathInv (fun a => a.1 = !a.2.q.isEmpty) (lazyTop xs) := by
  rw [← root_program]
  exact fill_status 19 rootFuel (nextM (ctx xs) (subTree 0) 8 0)
    (nextM (ctx xs) (subTree 1) 8 1) rootHalf

private theorem root_reserve {World : Type} {s : MachineState} {xs : List Leaf}
    {R : Search.Reserve} {budget cost : ℕ} {pick : Pick}
    {Final : World → (Bool × Half) → MachineState → Prop}
    (hs : FillStart s)
    (h : Within keygenImage s (lazyTop xs) cost (fun u a =>
      ∃ w', Final w' a u ∧ Returned s u (packFill pick a) ∧ PairBound (packFill pick a)))
    (fits : cost ≤ budget)
    (tail : ∀ u a w', Final w' a u → ∃ d,
      cost + d ≤ budget ∧ KeepsAbove 16776704 s u ∧
      (match a.2.q with
        | p :: _ => PairValues u (packFill pick a) p
        | [] => R u xs a.2 d)) :
    Reserves keygenImage s (lazyTop xs) (21+budget) (Remaining R xs) := by
  have hv := SimRun.inv (image:=keygenImage) (ideal:=lazyTop xs) (m:=cost) h (root_status xs)
  refine SimRun.conseq (image:=keygenImage) (ideal:=lazyTop xs) hv (by omega) ?_
  rintro u a c ⟨⟨⟨w',hf,hret,hb⟩,hcycles⟩,hstat⟩ hsteps
  obtain ⟨d,hd,hm,hvalues⟩ := tail u a w' hf
  exact ⟨21+d,returned_to_root hs hret hb hm hstat hvalues,by omega,by omega⟩

private theorem root_ready {World : Type} {s : MachineState} {xs : List Leaf} {pick : Pick}
    (D : NativeDriver World s rootFrame 1 19 pick
      (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1))
    {w : World} {v : MachineState} (hs : D.state w rootFuel rootHalf v) :
    Within keygenImage v (lazyTop xs) (D.limit rootFuel rootHalf)
      (fun u a => ∃ w', D.final w' a u ∧ Returned s u (packFill pick a) ∧
        PairBound (packFill pick a)) := by
  rw [← root_program]
  exact native_bounded D hs

/-- A root traversal leaves a relative reserve for the observed search outcome. -/
theorem root_lazy {World : Type} {s : MachineState} {xs : List Leaf}
    {R : Search.Reserve} {budget : ℕ} {pick : Pick}
    (D : NativeDriver World s rootFrame 1 19 pick
      (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1))
    {w : World} (hs : FillStart s) (hi : Init.Ready s xs)
    (boot : ∀ u, Entered s u rootFrame 1 0 → D.state w rootFuel rootHalf u)
    (fits : 33 + D.limit rootFuel rootHalf ≤ budget)
    (tail : ∀ u a w', D.final w' a u → ∃ d,
      33 + D.limit rootFuel rootHalf + d ≤ budget ∧ KeepsAbove 16776704 s u ∧
      (match a.2.q with
        | p :: _ => PairValues u (packFill pick a) p
        | [] => R u xs a.2 d)) :
    Reserves keygenImage s (lazyTop xs) (21+budget) (Remaining R xs) := by
  obtain ⟨u,hu,hf,hpc,hhead,hm⟩ := setup_root hs hi
  obtain ⟨v,k,hv,hk,he⟩ := enter_dispatch hf hpc hhead (by decide) hm
  have hcore := root_ready D (boot v he)
  have hrun := Within.prefix_steps (e:=33) (hu.trans hv) hcore (by omega) (by omega)
  exact root_reserve hs hrun fits tail

/-- The remaining root-specific obligations are initialization and the abstract
world's value/budget return. The machine prologue and caller ABI are included. -/
structure RootPlan (R : Search.Reserve) (budget : ℕ) (s : MachineState)
    (xs : List Leaf) where
  World : Type
  pick : Pick
  w : World
  driver : NativeDriver World s rootFrame 1 19 pick
    (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
  boot : ∀ u, Entered s u rootFrame 1 0 → driver.state w rootFuel rootHalf u
  fits : 33 + driver.limit rootFuel rootHalf ≤ budget
  tail : ∀ u a w', driver.final w' a u → ∃ d,
    33 + driver.limit rootFuel rootHalf + d ≤ budget ∧ KeepsAbove 16776704 s u ∧
    (match a.2.q with
      | p :: _ => PairValues u (packFill pick a) p
      | [] => R u xs a.2 d)

theorem shared_lazy {R : Search.Reserve} {budget : ℕ}
    (solve : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RootPlan R budget s xs)) :
    SharedLazy R budget := by
  intro s xs hs hi
  obtain ⟨r⟩ := solve s xs hs hi
  exact root_lazy r.driver hs hi r.boot r.fits r.tail

/-- A budget for a native loop state can depend on the child world. The only
oracle simulation required is the call of the selected child. The remaining
hypotheses describe storage and the reserve available after ordinary steps. -/
structure NativeRelative (World : Type) (entry : MachineState) (p : Word) (t b : ℕ)
    (pick : Pick) (nl nr : St → OracleComp HashSpec (Option VT × St)) where
  tree : t < 512
  state : World → ℕ → Half → MachineState → Prop
  reply : World → ℕ → Half → (Option VT × St) → MachineState → ℕ → Prop
  final : World → (Bool × Half) → MachineState → ℕ → Prop
  bound : World → ℕ → Half → ℕ
  scanBound : ℕ → Half → ℕ
  view : ∀ w n h s, state w n h s → View entry s p t (scanBound n h) h pick
  dispatchEnough : ∀ w n h s, state w (n+1) h s → h.q = [] →
    23*scanBound (n+1) h+7 ≤ bound w (n+1) h
  child : ∀ w n h s u d, state w (n+1) h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    bound w (n+1) h ≤ d+23*scanBound (n+1) h+7 →
    Reserves keygenImage u (request nl nr h) d
      (fun v a r => ∃ w', reply w' n h a v r ∧ ∃ id, Delivery entry v p t id h a)
  noChild : ∀ w h s u, state w 0 h s → h.q = [] →
    Called entry u p t h → Fill.CursorStable s u t →
    ¬ More.available u (selected t h)
  onFound : ∀ w n h s u x ids y ys, state w n h s → h.q ≠ [] →
    Bucket s t x ids h pick → Fill.firstMatch s t x ids = some (y,ys) →
    Returned entry u (packFill pick (true,h)) → Fill.CursorStable s u t →
    u.getMem (rowAddr t 8) = word (headId ys) →
    ∃ r, final w (true,h) u r ∧ 23*ids.length+21+r ≤ bound w n h
  onZero : ∀ w h s u, state w 0 h s → h.q = [] →
    Returned entry u 0 → Fill.CursorStable s u t →
    ∃ w' r, final w' (false,h) u r ∧ 23*scanBound 0 h+32+r ≤ bound w 0 h
  onReject : ∀ w n h a s u d, reply w n h (none,a) s d →
    Delivery entry s p t 0 h (none,a) → Returned entry u 0 → u.mem = s.mem →
    ∃ r, final w (false,reject h a) u r ∧ 14+r ≤ d
  onAppend : ∀ w n h x a s u id d, reply w n h (some x,a) s d →
    Delivery entry s p t id h (some x,a) →
    u.pc = Fill.loopPC (nextHead s t id h) →
    u.getReg .x13 = word (nextHead s t id h) → Fill.Control u p t →
    Fill.paused s u → u.mem = (enqueueChild s t id h).mem →
    state w n (accept b h x a) u ∧ 50+bound w n (accept b h x a) ≤ d

def NativeRelative.driver {World : Type} {entry : MachineState} {p : Word}
    {t b : ℕ} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative World entry p t b pick nl nr) : RelativeDriver World b nl nr where
  loop := D.state
  call w n h u d := ∃ s, D.state w (n+1) h s ∧ h.q = [] ∧ Called entry u p t h ∧
    Fill.CursorStable s u t ∧ D.bound w (n+1) h ≤ d+23*D.scanBound (n+1) h+7
  reply w n h a u r := D.reply w n h a u r ∧ ∃ id, Delivery entry u p t id h a
  finish w a u r := D.final w a u r ∧ Returned entry u (packFill pick a) ∧ PairBound (packFill pick a)
  bound := D.bound
  found := by
    intro w n h s hs he
    have hv := D.view w n h s hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hret,hm,y,ys,hfirst,hcur⟩ := Queue.found hv.frame (by have := D.tree; omega) hb he
    obtain ⟨r,hf,hd⟩ := D.onFound w n h s u x ids y ys hs he hb hfirst hret hm hcur
    exact ⟨u,k,r,hk,by omega,hf,hret,pack_bound hb true⟩
  exhausted := by
    intro w h s hs he
    have hv := D.view w 0 h s hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hret,hm⟩ := fuel_zero hv.frame D.tree hb he hv.balance hv.countBound hv.count
      (fun v hc hm => D.noChild w h s v hs he hc hm)
    obtain ⟨w',r,hf,hd⟩ := D.onZero w h s u hs he hret hm
    exact ⟨u,w',k,r,hk,by omega,hf,hret,pair_zero⟩
  dispatch := by
    intro w n h s hs he
    have hv := D.view w (n+1) h s hs
    obtain ⟨x,ids,hb,hlen⟩ := hv.bucket
    obtain ⟨u,k,hk,hkb,hcall,hm⟩ := Queue.dispatch hv.frame (by have := D.tree;omega)
      hb he hv.balance hv.countBound hv.count
    have hd := D.dispatchEnough w n h s hs he
    exact ⟨u,k,hk,by omega,s,hs,he,hcall,hm,by omega⟩
  child := by
    rintro w n h u d ⟨s,hs,he,hcall,hm,hd⟩
    exact D.child w n h s u d hs he hcall hm hd
  rejected := by
    rintro w n h s a d ⟨hreply,id,hd⟩
    have hz : id = 0 := hd.zero.mpr rfl
    subst id
    obtain ⟨u,hu,hret,hm⟩ := reject_return hd.frame hd.pc hd.reg
    obtain ⟨r,hf,hc⟩ := D.onReject w n h a s u d hreply hd hret hm
    exact ⟨u,14,r,hu,hc,hf,hret,pair_zero⟩
  appended := by
    rintro w n h s a x d ⟨hreply,id,hd⟩
    have hn : id ≠ 0 := by intro h; have := hd.zero.mp h; cases this
    have ht := D.tree
    have hc : selected t h < 1024 := by unfold selected; split <;> omega
    have ho : opposite t h < 1024 := by unfold opposite; split <;> omega
    obtain ⟨u,k,hk,hkb,hpc,hpos,hctl,hm,hpause⟩ :=
      accept_return hd.frame.control hd.pc (by omega) hc ho hd.side (select_opposite (by omega))
        hd.reg hd.limit hn (hd.own hn) (hd.other hn) (hd.tail hn) (hd.next hn)
    obtain ⟨hf,hbudget⟩ := D.onAppend w n h x a s u id d hreply hd hpc hpos hctl hpause hm
    exact ⟨u,k,hk,by omega,hf⟩

theorem native_relative {World : Type} {entry s : MachineState} {p : Word}
    {t b n : ℕ} {h : Half} {pick : Pick} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative World entry p t b pick nl nr) {w : World} (hs : D.state w n h s) :
    Reserves keygenImage s (fillM b nl nr n h) (D.bound w n h)
      (fun u a r => ∃ w', D.final w' a u r ∧ Returned entry u (packFill pick a) ∧
        PairBound (packFill pick a)) := run_relative D.driver hs

/-- Enter the physical `fill` frame from `more` and keep the reserve selected
by the actual child returns. -/
theorem fill_relative_for_more {World : Type} {s entry : MachineState} {p : Word}
    {t b n d cur : ℕ} {h : Half} {pick : Pick}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (D : NativeRelative World entry (fillStack p) t b pick nl nr) {w : World}
    {F : MachineState → Bool × Half → ℕ → Prop}
    (he : More.FillEntry s entry p t) (hr : room p 4) (ha : 1361160 ≤ p.toNat)
    (hc : entry.getMem (rowAddr t 8) = word cur) (hb : cur < 160000)
    (boot : ∀ u, Entered entry u (fillStack p) t cur → D.state w n h u)
    (tail : ∀ u a w' r, D.final w' a u r →
      KeepsAbove (p.toNat+8) entry u ∧ F u a r ∧
      (if firstId (packFill pick a) = 0 then 8 else 24) ≤ r)
    (fee : 33 + D.bound w n h ≤ d) :
    Reserves keygenImage entry (fillM b nl nr n h) d
      (fun v a r => More.FillReturn entry v p (packFill pick a) ∧ F v a r ∧
        (if firstId (packFill pick a) = 0 then 8 else 24) ≤ r) := by
  obtain ⟨u,hs,hf,hpc,hhead,hm⟩ := setup_from_more he (by have := D.tree;omega) hr ha hc
  obtain ⟨v,k,hv,hk,hentry⟩ := enter_dispatch hf hpc hhead hb hm
  have hc := Reserves.prefix_steps (e:=33) (hs.trans hv)
    (native_relative D (boot v hentry)) (by omega) (by omega)
  refine hc.spend fee ?_
  rintro u a r ⟨w',hworld,hreturn,hbounded⟩
  obtain ⟨hsaved,hf,hallow⟩ := tail u a w' r hworld
  exact ⟨r,⟨returned_to_more hr he.link hreturn hbounded hsaved,hf,hallow⟩,by omega⟩

private theorem relative_root_result {World : Type} {s : MachineState} {xs : List Leaf}
    {R : Search.Reserve} {budget cost : ℕ} {pick : Pick}
    {Final : World → (Bool × Half) → MachineState → ℕ → Prop}
    (hs : FillStart s)
    (h : Reserves keygenImage s (lazyTop xs) cost (fun u a r =>
      ∃ w', Final w' a u r ∧ Returned s u (packFill pick a) ∧ PairBound (packFill pick a)))
    (fits : cost ≤ budget)
    (tail : ∀ u a w' d, Final w' a u d → KeepsAbove 16776704 s u ∧
      (match a.2.q with
        | p :: _ => PairValues u (packFill pick a) p
        | [] => R u xs a.2 d)) :
    Reserves keygenImage s (lazyTop xs) (21+budget) (Remaining R xs) := by
  have hv := SimRun.inv (image:=keygenImage) (ideal:=lazyTop xs) (m:=cost) h (root_status xs)
  refine SimRun.conseq (image:=keygenImage) (ideal:=lazyTop xs) hv (by omega) ?_
  rintro u a c ⟨⟨d,⟨w',hf,hret,hb⟩,hs',hc⟩,hstat⟩ hsteps
  obtain ⟨hm,hvalues⟩ := tail u a w' d hf
  exact ⟨21+d,returned_to_root hs hret hb hm hstat hvalues,by omega,by omega⟩

theorem root_lazy_relative {World : Type} {s : MachineState} {xs : List Leaf}
    {R : Search.Reserve} {budget : ℕ} {pick : Pick}
    (D : NativeRelative World s rootFrame 1 19 pick
      (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1))
    {w : World} (hs : FillStart s) (hi : Init.Ready s xs)
    (boot : ∀ u, Entered s u rootFrame 1 0 → D.state w rootFuel rootHalf u)
    (fits : 33 + D.bound w rootFuel rootHalf ≤ budget)
    (tail : ∀ u a w' d, D.final w' a u d → KeepsAbove 16776704 s u ∧
      (match a.2.q with
        | p :: _ => PairValues u (packFill pick a) p
        | [] => R u xs a.2 d)) :
    Reserves keygenImage s (lazyTop xs) (21+budget) (Remaining R xs) := by
  obtain ⟨u,hu,hf,hpc,hhead,hm⟩ := setup_root hs hi
  obtain ⟨v,k,hv,hk,he⟩ := enter_dispatch hf hpc hhead (by decide) hm
  have hcore := native_relative D (boot v he)
  have hrun := Reserves.prefix_steps (e:=33) (hu.trans hv) hcore (by omega) (by omega)
  rw [root_program] at hrun
  exact relative_root_result hs hrun fits tail

structure RelativeRootPlan (R : Search.Reserve) (budget : ℕ) (s : MachineState)
    (xs : List Leaf) where
  World : Type
  pick : Pick
  w : World
  driver : NativeRelative World s rootFrame 1 19 pick
    (nextM (ctx xs) (subTree 0) 8 0) (nextM (ctx xs) (subTree 1) 8 1)
  boot : ∀ u, Entered s u rootFrame 1 0 → driver.state w rootFuel rootHalf u
  fits : 33 + driver.bound w rootFuel rootHalf ≤ budget
  tail : ∀ u a w' d, driver.final w' a u d → KeepsAbove 16776704 s u ∧
    (match a.2.q with
      | p :: _ => PairValues u (packFill pick a) p
      | [] => R u xs a.2 d)

theorem shared_lazy_relative {R : Search.Reserve} {budget : ℕ}
    (solve : ∀ s xs, FillStart s → Init.Ready s xs → Nonempty (RelativeRootPlan R budget s xs)) :
    SharedLazy R budget := by
  intro s xs hs hi
  obtain ⟨r⟩ := solve s xs hs hi
  exact root_lazy_relative r.driver hs hi r.boot r.fits r.tail

private theorem bookkeep_row {s : MachineState} {t v j id : ℕ} {c : Word}
    (hv : v < 1024) (hj : j < 14) (ht : t < 1024) :
    (Fill.bookkeep s t id c).getMem (rowAddr v j) =
      if v = t ∧ j = 9 then word id
      else if v = t ∧ j = 6 then c+1 else s.getMem (rowAddr v j) := by
  unfold Fill.bookkeep
  by_cases he : v = t
  · subst v
    by_cases hh : j = 9
    · simp [hh,MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Init.row_distinct ht ht hj (by decide) (Or.inr hh))]
      simp only [true_and,if_neg hh]
      by_cases hs : j = 6
      · simp [hs,MachineState.getMem_setMem_eq]
      · rw [if_neg hs,MachineState.getMem_setMem_ne
          (Init.row_distinct ht ht hj (by decide) (Or.inr hs))]
  · rw [MachineState.getMem_setMem_ne (Init.row_distinct hv ht hj (by decide) (Or.inl he)),
      MachineState.getMem_setMem_ne (Init.row_distinct hv ht hj (by decide) (Or.inl he))]
    simp [he]

/-- A bucket uses the low bits of the delivered value and the initialized row offset. -/
theorem bucket_index {s : MachineState} {t bid m : ℕ} {v : Word}
    (h : s.getMem (rowAddr t 12) = word bid) (hn : s.getMem (rowAddr t 13) = word (2^m))
    (hm : m ≤ 10) (hb : bid+2^m ≤ 8110) :
    Fill.bucket s t v = bid + v.toNat % 2^m := by
  have hp := Nat.pow_le_pow_right (n:=2) (by decide) hm
  have hpos := Nat.two_pow_pos m
  have hminus : word (2^m) - 1 = word (2^m-1) := by
    have hb' : (1:Word) ≤ word (2^m) := by
      rw [BitVec.le_def,show (1:Word).toNat = 1 by rfl,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.toNat_eq,BitVec.toNat_sub_of_le hb',show (1:Word).toNat = 1 by rfl,
      word,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have hm' : (word (2^m-1)).toNat = 2^m-1 := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hbid : (word bid).toNat = bid := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold Fill.bucket Fill.bucketWord
  rw [h,hn,hminus,BitVec.toNat_add,BitVec.toNat_and,hm',hbid,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt v.toNat hpos
  rw [Nat.mod_eq_of_lt (by omega),Nat.add_comm]

theorem bucket_bound {s : MachineState} {t bid m : ℕ} {v : Word}
    (h : s.getMem (rowAddr t 12) = word bid) (hn : s.getMem (rowAddr t 13) = word (2^m))
    (hm : m ≤ 10) (hb : bid+2^m ≤ 8110) :
    Fill.bucket s t v < 8110 := by
  rw [bucket_index h hn hm hb]
  have := Nat.mod_lt v.toNat (Nat.two_pow_pos m)
  omega

/-- The opposite lookup reads its previous head even after appending to the
selected child's disjoint bucket. -/
theorem opposite_head {s : MachineState} {t id b opp : ℕ}
    (ht : t < 1024) (hb : b < 8110) (ho : opp < 8110) (hne : opp ≠ b)
    (htail : Fill.TailBound s b) :
    Fill.oppositeId (Fill.linked s t id b) id b opp = (nativeHead s opp).toNat := by
  have hp := ptr_align key_room ho.le
  unfold Fill.oppositeId Fill.setHits nativeHead Fill.linked Fill.appendDest
  rw [store32_other _ _ _ _ (ptr_align Fill.roomHits hb.le) hp
    (ptr_ranges_ne key_room Fill.roomHits ho.le hb.le (by decide))]
  have hk : ptr32 Fill.keysBase opp ≠ ptr32 Fill.keysBase b := by
    rw [ne_eq,BitVec.toNat_eq,ptr32_nat key_room ho.le,ptr32_nat key_room hb.le]
    omega
  split <;> rename_i hne'
  · rw [store32_other _ _ _ _ (ptr_align key_room hb.le) hp hk,
      load32_bookkeep key_room ho.le ht (by decide)]
  · have htail' := htail hne'
    have hnext := ptr_ranges_ne key_room Fill.roomNext ho.le htail'.le (by decide)
    rw [store32_other _ _ _ _ (ptr_align Fill.roomNext htail'.le) hp hnext,
      load32_bookkeep key_room ho.le ht (by decide)]

theorem append_next_head {s : MachineState} {t id b opp : ℕ} {others : List ℕ}
    (ht : t < 1024) (hb : b < 8110) (ho : opp < 8110) (hne : opp ≠ b)
    (hTail : Fill.TailBound s b) (hopp : BucketList s opp others) :
    Fill.oppositeId (Fill.linked s t id b) id b opp = headId others := by
  rw [opposite_head ht hb ho hne hTail,hopp.head,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := head_bounded hopp.links;omega)]

/-- The three mutable row fields after an append, with all other rows retained. -/
theorem enqueue_row {s : MachineState} {t id b opp v j : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110)
    (hv : v < 1024) (hj : j < 14) (htail : Fill.TailBound s b) :
    (Fill.enqueue s t id b opp).getMem (rowAddr v j) =
      if v = t ∧ j = 8 then word (Fill.oppositeId (Fill.linked s t id b) id b opp)
      else if v = t ∧ j = 9 then word id
      else if v = t ∧ j = 6 then s.getMem (rowAddr t 6)+1
      else s.getMem (rowAddr v j) := by
  unfold Fill.enqueue Fill.bucketFinished
  by_cases hcursor : v = t ∧ j = 8
  · obtain ⟨rfl,rfl⟩ := hcursor
    rw [if_pos ⟨rfl,rfl⟩,MachineState.getMem_setMem_eq]
  · have hne : v ≠ t ∨ j ≠ 8 := by omega
    rw [if_neg hcursor,MachineState.getMem_setMem_ne (Init.row_distinct hv ht hj (by decide) hne)]
    unfold Fill.setHits Fill.linked Fill.appendDest MachineState.setWord32
    rw [MachineState.getMem_setMem_ne ((ptr_row_ne Fill.roomNext hi.le hv hj (by decide)).symm),
      MachineState.getMem_setMem_ne ((ptr_row_ne Fill.roomHits hb.le hv hj (by decide)).symm)]
    split <;> rename_i he
    · rw [MachineState.getMem_setMem_ne ((ptr_row_ne key_room hb.le hv hj (by decide)).symm)]
      exact bookkeep_row hv hj ht
    · rw [MachineState.getMem_setMem_ne ((ptr_row_ne Fill.roomNext (htail he).le hv hj (by decide)).symm)]
      exact bookkeep_row hv hj ht

/-- The bucket metadata and the two affected FIFO lists needed for a
nonzero delivery. The append bounds follow from these physical entries. -/
structure BucketAccess (s : MachineState) (t id : ℕ) (h : Half) : Prop where
  leftRoom : bucketHere s t id h < 8110
  rightRoom : bucketThere s t id h < 8110
  separate : bucketThere s t id h ≠ bucketHere s t id h
  leftList : ∃ ids, BucketList s (bucketHere s t id h) ids
  rightList : ∃ ids, BucketList s (bucketThere s t id h) ids

/-- Convert the recursive child ABI to the queue's delivery contract. -/
theorem delivery_of_more {entry s u : MachineState} {p : Word} {t id : ℕ} {h : Half}
    {a : Option VT × St} (ht : t < 512) (hc : Called entry s p t h)
    (hu : More.Returned s u (word id)) (hm : KeepsAbove (p.toNat+8) s u)
    (hi : id < 160000) (hz : id = 0 ↔ a.1 = none)
    (hb : id ≠ 0 → BucketAccess u t id h) :
    Delivery entry u p t id h a := by
  obtain ⟨hf,hs⟩ := called_frame hc hu hm
  have htail (hn : id ≠ 0) : Fill.TailBound u (bucketHere u t id h) := by
    obtain ⟨xs,hx⟩ := (hb hn).leftList
    exact hx.tail_bound
  refine ⟨hf,hu.pc,hs,hu.val,hi,hz,(fun hn => (hb hn).leftRoom),
    (fun hn => (hb hn).rightRoom),htail,?_⟩
  intro hn
  let p := hb hn
  obtain ⟨ys,hy⟩ := p.rightList
  unfold nextHead
  rw [append_next_head (by omega : t < 1024) p.leftRoom p.rightRoom p.separate (htail hn) hy]
  exact head_bounded hy.links




/-- The clear loop initializes every bucket head. Empty buckets impose no
requirements on the old tail word. -/
theorem initial_bucket {s : MachineState} {xs : List Leaf} {b : ℕ}
    (hi : Init.Ready s xs) (hb : b < 8110) : BucketList s b [] :=
  ⟨trivial,hi.empty.keys b hb,fun h => absurd rfl h⟩

theorem entered_root_bucket {s u : MachineState} {xs : List Leaf} {b : ℕ}
    (hi : Init.Ready s xs) (he : Entered s u rootFrame 1 0) (hb : b < 8110) :
    BucketList u b [] := by
  have hq : (alignToDword (ptr32 Fill.keysBase b)).toNat < rootFrame.toNat+8 := by
    rw [alignToDword_toNat,ptr32_nat key_room hb.le,show rootFrame.toNat = 16776608 from rfl]
    change 82072+4*b-(82072+4*b)%8 < 16776608+8
    omega
  have hh : nativeHead u b = nativeHead s b := by
    unfold nativeHead
    rw [MachineState.getWord32,he.stable _ (Or.inl hq)]
    rfl
  exact ⟨trivial,hh.trans (initial_bucket hi hb).head,fun h => absurd rfl h⟩

/-- The pair ABI uses the positions in the two ideal delivered prefixes. -/
def contiguousPick (lo ro : ℕ) : Pick :=
  fun h p => Fill.pair (lo+(Replay.values h.xs).idxOf p.1.val)
    (ro+(Replay.values h.ys).idxOf p.2.val)

theorem contiguous_pick_ids {lo ro i j : ℕ} {h : Half}
    (hl : (Replay.values h.xs).Nodup) (hr : (Replay.values h.ys).Nodup)
    (hi : i < h.xs.length) (hj : j < h.ys.length) :
    contiguousPick lo ro h (h.xs[i],h.ys[j]) = Fill.pair (lo+i) (ro+j) := by
  unfold contiguousPick
  have hix : i < (Replay.values h.xs).length := by simpa [Replay.values] using hi
  have hiy : j < (Replay.values h.ys).length := by simpa [Replay.values] using hj
  have hfindl := hl.idxOf_getElem i hix
  have hfindr := hr.idxOf_getElem j hiy
  simp only [Replay.values,List.getElem_map] at hfindl hfindr
  simp only [Replay.values,hfindl,hfindr]

private theorem val_address {i j : ℕ} (hi : i < 160000) (hj : j ≤ 1) :
    (cell valBase (3*i+j)).toNat = 1361064+24*i+8*j := by
  rw [cell_nat val_room (by omega),show valBase.toNat = 1361064 from rfl]
  omega

private theorem enqueue_cell {s : MachineState} {t id b opp i j : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hh : i < 160000)
    (hj : j ≤ 1) (hTail : Fill.TailBound s b) :
    (Fill.enqueue s t id b opp).getMem (cell valBase (3*i+j)) =
      s.getMem (cell valBase (3*i+j)) := by
  have hrow (k : ℕ) (hk : k < 14) : cell valBase (3*i+j) ≠ rowAddr t k := by
    rw [ne_eq,BitVec.toNat_eq,val_address hh hj,row_nat ht hk]
    omega
  have hptr {base size k : ℕ} (hr : room32 base size) (hk : k ≤ size)
      (hgap : base+4*size < 1361064 ∨ 5201064 ≤ base) :
      cell valBase (3*i+j) ≠ alignToDword (ptr32 base k) := by
    rw [ne_eq,BitVec.toNat_eq,val_address hh hj,alignToDword_toNat,ptr32_nat hr hk]
    have hm := hr.1
    omega
  have had : cell valBase (3*i+j) ≠ alignToDword (Fill.appendDest s b) := by
    unfold Fill.appendDest
    split
    · exact hptr room_keys hb.le (by decide)
    · rename_i he
      exact hptr Fill.roomNext (hTail he).le (by decide)
  rw [Fill.enqueue,Fill.bucketFinished,MachineState.getMem_setMem_ne (hrow 8 (by decide)),
    MachineState.setWord32,MachineState.getMem_setMem_ne (hptr Fill.roomNext hi.le (by decide)),
    Fill.setHits,MachineState.setWord32,MachineState.getMem_setMem_ne (hptr Fill.roomHits hb.le (by decide)),
    Fill.linked,MachineState.setWord32,MachineState.getMem_setMem_ne had,
    Fill.bookkeep,MachineState.getMem_setMem_ne (hrow 9 (by decide)),
    MachineState.getMem_setMem_ne (hrow 6 (by decide))]

theorem enqueue_stored {s : MachineState} {t id b opp i : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hh : i < 160000)
    (hTail : Fill.TailBound s b) :
    KeyRoot.stored (Fill.enqueue s t id b opp) i = KeyRoot.stored s i := by
  unfold KeyRoot.stored valPtr
  rw [cell_next,enqueue_cell ht hi hb hh (j:=1) (by decide) hTail]
  have he := enqueue_cell ht hi hb hh (j:=0) (by decide) (opp:=opp) hTail
  rw [Nat.add_zero] at he
  rw [he]

def partition (s : MachineState) (c lo n b : ℕ) : List ℕ :=
  ((List.range n).map (lo+·)).filter (fun id => Fill.bucket s c (s.getMem (valPtr id)) == b)

theorem mem_partition {s : MachineState} {c lo n b id : ℕ} :
    id ∈ partition s c lo n b ↔
      lo ≤ id ∧ id < lo+n ∧ Fill.bucket s c (s.getMem (valPtr id)) = b := by
  simp only [partition,List.mem_filter,List.mem_map,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,hb⟩
    exact ⟨by omega,by omega,hb⟩
  · rintro ⟨hx,hy,hb⟩
    exact ⟨⟨id-lo,by omega,by omega⟩,hb⟩

theorem partition_nodup (s : MachineState) (c lo n b : ℕ) :
    (partition s c lo n b).Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.map
  · intro x y h
    change lo+x = lo+y at h
    omega
  · exact List.nodup_range

private theorem enqueued_bucket {s : MachineState} {t id b opp c i : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hc : c < 1024)
    (hne : c ≠ t) (hh : i < 160000) (hTail : Fill.TailBound s b) :
    let u := Fill.enqueue s t id b opp
    Fill.bucket u c (u.getMem (valPtr i)) = Fill.bucket s c (s.getMem (valPtr i)) := by
  have he (j : ℕ) (hj : j < 14) :
      (Fill.enqueue s t id b opp).getMem (rowAddr c j) = s.getMem (rowAddr c j) := by
    rw [enqueue_row ht hi hb hc hj hTail]
    simp [hne]
  have hv := enqueue_cell ht hi hb hh (opp:=opp) (j:=0) (by decide) hTail
  rw [Nat.add_zero] at hv
  simp only [Fill.bucket,Fill.bucketWord,he 12 (by decide),he 13 (by decide),valPtr,hv]

theorem partition_enqueue {s : MachineState} {t id b opp c lo n k : ℕ}
    (ht : t < 1024) (hi : id < 160000) (hb : b < 8110) (hc : c < 1024)
    (hne : c ≠ t) (hl : lo+n ≤ 160000) (hTail : Fill.TailBound s b) :
    partition (Fill.enqueue s t id b opp) c lo n k = partition s c lo n k := by
  unfold partition
  apply List.filter_congr
  intro i hi'
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi'
  have hj' := List.mem_range.mp hj
  rw [enqueued_bucket ht hi hb hc hne (by omega : lo+j < 160000) hTail]

/-- All buckets owned by one child are the order-preserving partition of
the delivered record interval. Geometry is immutable during `fill`. -/
structure BucketTable (s : MachineState) (c bid m lo n : ℕ) : Prop where
  offset : s.getMem (rowAddr c 12) = word bid
  size : s.getMem (rowAddr c 13) = word (2^m)
  bits : m ≤ 10
  room : bid+2^m ≤ 8110
  first : 0 < lo
  count : lo+n ≤ 160000
  lists : ∀ b, bid ≤ b → b < bid+2^m → BucketList s b (partition s c lo n b)

theorem BucketTable.bucket_range {s : MachineState} {c bid m lo n : ℕ}
    (hs : BucketTable s c bid m lo n) (v : Word) :
    bid ≤ Fill.bucket s c v ∧ Fill.bucket s c v < bid+2^m := by
  rw [bucket_index hs.offset hs.size hs.bits hs.room]
  have := Nat.mod_lt v.toNat (Nat.two_pow_pos m)
  omega

theorem BucketTable.first_delivery {s : MachineState} {c bid m lo : ℕ} {xs : List Leaf}
    (hi : Init.Ready s xs) (hof : s.getMem (rowAddr c 12) = word bid)
    (hsz : s.getMem (rowAddr c 13) = word (2^m)) (hm : m ≤ 10)
    (hroom : bid+2^m ≤ 8110) (hlo : 0 < lo ∧ lo ≤ 160000) :
    BucketTable s c bid m lo 0 :=
  ⟨hof,hsz,hm,hroom,hlo.1,by omega,fun b _ hb => initial_bucket hi (by omega)⟩

private theorem enqueue_geometry {s : MachineState} {t id b opp c bid m lo n : ℕ}
    (hs : BucketTable s c bid m lo n) (ht : t < 1024) (hc : c < 1024)
    (hne : c ≠ t) (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b) :
    let u := Fill.enqueue s t id b opp
    u.getMem (rowAddr c 12) = word bid ∧ u.getMem (rowAddr c 13) = word (2^m) := by
  dsimp only
  rw [enqueue_row ht hi hb hc (by decide : 12 < 14) hTail,
    enqueue_row ht hi hb hc (by decide : 13 < 14) hTail]
  simp [hne,hs.offset,hs.size]

/-- Allocating the next record extends exactly its selected FIFO. -/
theorem BucketTable.append_store {s : MachineState} {t c bid m lo n opp : ℕ}
    (hs : BucketTable s c bid m lo n) (ht : t < 1024) (hc : c < 1024)
    (hne : c ≠ t) (hi : lo+n < 160000) :
    let id := lo+n
    let b := Fill.bucket s c (s.getMem (valPtr id))
    BucketTable (Fill.enqueue s t id b opp) c bid m lo (n+1) := by
  dsimp only
  let id := lo+n
  let b := Fill.bucket s c (s.getMem (valPtr id))
  obtain ⟨hl,hr⟩ := hs.bucket_range (s.getMem (valPtr id))
  have hbr : b < 8110 := by have := hs.room; change b < bid+2^m at hr; omega
  have hbs := hs.lists b hl hr
  have htail := hbs.tail_bound
  obtain ⟨hof,hsz⟩ := enqueue_geometry hs ht hc hne hi hbr htail
  refine ⟨hof,hsz,hs.bits,hs.room,hs.first,by omega,?_⟩
  intro k hkl hkr
  have hm : k < 8110 := by have := hs.room; omega
  have hold := hs.lists k hkl hkr
  rw [partition_enqueue ht hi hbr hc hne (by omega) htail]
  have hpart : partition s c lo (n+1) k =
      partition s c lo n k ++ if k = b then [id] else [] := by
    unfold partition
    rw [List.range_succ,List.map_append,List.filter_append]
    congr 1
    simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,beq_iff_eq]
    change (if b = k then [id] else []) = if k = b then [id] else []
    by_cases he : k = b
    · simp [he]
    · simp [he,Ne.symm he]
  rw [hpart]
  have hf : ∀ k, id ∉ partition s c lo n k := by
    intro k hh
    exact Nat.lt_irrefl _ (mem_partition.mp hh).2.1
  by_cases he : k = b
  · subst k
    rw [if_pos rfl]
    exact append_bucket ht hi (by have := hs.first; omega) hbr hbs (partition_nodup ..) (hf _)
  · rw [if_neg he,List.append_nil]
    exact other_bucket ht hi hbr hm he hbs hold (hf _) (fun i hi' hj => he
      ((mem_partition.mp hi').2.2.symm.trans (mem_partition.mp hj).2.2))

/-- Buckets and records of a disjoint child survive a single append. -/
theorem BucketTable.other_store {s : MachineState} {t c c' base exp lo n base' exp' lo' n' opp : ℕ}
    (hs : BucketTable s c base exp lo n) (ho : BucketTable s c' base' exp' lo' n')
    (ht : t < 1024) (hc' : c' < 1024) (hne' : c' ≠ t) (hi : lo+n < 160000)
    (br : base+2^exp ≤ base' ∨ base'+2^exp' ≤ base)
    (ir : lo+n < lo' ∨ lo'+n' ≤ lo) :
    let id := lo+n
    let b := Fill.bucket s c (s.getMem (valPtr id))
    BucketTable (Fill.enqueue s t id b opp) c' base' exp' lo' n' := by
  dsimp only
  let id := lo+n
  let b := Fill.bucket s c (s.getMem (valPtr id))
  obtain ⟨hl,hr⟩ := hs.bucket_range (s.getMem (valPtr id))
  change base ≤ b at hl
  change b < base+2^exp at hr
  have hb : b < 8110 := by have := hs.room; omega
  have hbs := hs.lists b hl hr
  have htail := hbs.tail_bound
  obtain ⟨hof,hsz⟩ := enqueue_geometry ho ht hc' hne' hi hb htail
  refine ⟨hof,hsz,ho.bits,ho.room,ho.first,ho.count,?_⟩
  intro k hk hk'
  rw [partition_enqueue ht hi hb hc' hne' ho.count htail]
  refine other_bucket ht hi hb (by have := ho.room;omega) (show k ≠ b from by omega)
    hbs (ho.lists k hk hk') ?_ ?_
  · intro he
    obtain ⟨hlo,hhi,_⟩ := mem_partition.mp he
    change lo' ≤ id at hlo
    change id < lo'+n' at hhi
    unfold id at hlo hhi
    omega
  · intro j hjo hjs
    obtain ⟨hlo,hhi,_⟩ := mem_partition.mp hjo
    obtain ⟨hlo',hhi',_⟩ := mem_partition.mp hjs
    omega

/-- A full match always hashes to the same coarse bucket. Filtering the
selected FIFO therefore discovers all matches in their delivered order. -/
theorem partition_agree {s : MachineState} {c bid m lo n b id : ℕ} {x : VT} {read : ℕ → VT}
    (hc : BucketTable s c bid m lo n) (hb : m ≤ b)
    (hx : (KeyRoot.stored s id).Holds x.val)
    (hy : ∀ i, lo ≤ i → i < lo+n → (KeyRoot.stored s i).Holds (read i).val) :
    let k := Fill.bucket s c (s.getMem (valPtr id))
    (partition s c lo n k).filter (fun i => agree b x.val (read i).val) =
      ((List.range n).map (lo+·)).filter (fun i => agree b x.val (read i).val) := by
  dsimp only
  unfold partition
  rw [List.filter_filter]
  apply List.filter_congr
  intro i hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  have hj' := List.mem_range.mp hj
  by_cases he : agree b x.val (read (lo+j)).val = true
  · simp only [he,Bool.true_and,beq_iff_eq]
    have hlow := congrArg (fun x : ℕ => x % 2^m) (beq_iff_eq.mp he)
    change x.val.toNat % 2^b % 2^m = (read (lo+j)).val.toNat % 2^b % 2^m at hlow
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb),
      stored_low_mod hx (by have := hc.bits;omega),
      stored_low_mod (hy (lo+j) (by omega) (by omega)) (by have := hc.bits;omega)] at hlow
    rw [bucket_index hc.offset hc.size hc.bits hc.room,bucket_index hc.offset hc.size hc.bits hc.room,hlow]
  · have hh : agree b x.val (read (lo+j)).val = false := Bool.eq_false_iff.mpr he
    simp [hh]

/-- Relate the exact hardware bucket scan to filtering the full
opposite record interval by the ideal matcher. -/
theorem fifo_partition {s : MachineState} {t c bid m lo n b id : ℕ}
    {x : VT} {read : ℕ → VT}
    (hc : BucketTable s c bid m lo n) (hb : m ≤ b) (hw : b ≤ 64)
    (hm : s.getMem (rowAddr t 1) = word (2^b-1))
    (hx : (KeyRoot.stored s id).Holds x.val)
    (hy : ∀ i, lo ≤ i → i < lo+n → (KeyRoot.stored s i).Holds (read i).val) :
    let k := Fill.bucket s c (s.getMem (valPtr id))
    fifoPairs s t id (partition s c lo n k) =
      (((List.range n).map (lo+·)).filter (fun i => agree b x.val (read i).val)).map
        (pairAt s t id) := by
  dsimp only
  rw [fifo_agree hw hm hx (read:=read) (fun j hj =>
    hy j (mem_partition.mp hj).1 (mem_partition.mp hj).2.1),
    partition_agree hc hb hx hy]

private theorem prefix_readback (lo : ℕ) (xs : List VT) (d : VT) :
    ((List.range xs.length).map (lo+·)).map (fun i => xs[i-lo]?.getD d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,show lo+i-lo = i by omega,
      List.getElem?_eq_getElem hj,Option.getD_some]

/-- A physical opposite FIFO after a delivery encodes precisely the ideal
queue assembled from the delivered prefix. Only the orientation of packed
IDs, fixed by the parity of the updated count, is a separate hypothesis. -/
theorem fifo_prefix {s : MachineState} {t c bid m lo b id : ℕ}
    {x : VT} {xs : List VT} {encode : VT → Word}
    (hc : BucketTable s c bid m lo xs.length) (hb : m ≤ b) (hw : b ≤ 64)
    (hm : s.getMem (rowAddr t 1) = word (2^b-1))
    (hx : (KeyRoot.stored s id).Holds x.val)
    (hy : ∀ j (hj : j < xs.length), (KeyRoot.stored s (lo+j)).Holds xs[j].val)
    (hp : ∀ j (hj : j < xs.length), agree b x.val xs[j].val = true →
      pairAt s t id (lo+j) = encode xs[j]) :
    let k := Fill.bucket s c (s.getMem (valPtr id))
    fifoPairs s t id (partition s c lo xs.length k) =
      (xs.filter fun v => agree b x.val v.val).map encode := by
  dsimp only
  let read (i : ℕ) := xs[i-lo]?.getD x
  have hread (j : ℕ) (hj : j < xs.length) : read (lo+j) = xs[j] := by
    simp [read,hj]
  have hhold (j : ℕ) (hlo : lo ≤ j) (hhi : j < lo+xs.length) :
      (KeyRoot.stored s j).Holds (read j).val := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlo
    rw [hread k (by omega)]
    exact hy k (by omega)
  rw [fifo_partition hc hb hw hm hx hhold]
  conv => rhs; rw [← prefix_readback lo xs x]
  simp only [List.filter_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i hi
  obtain ⟨hj,he'⟩ := List.mem_filter.mp hi
  have hi' := List.mem_range.mp hj
  change agree b x.val (read (lo+i)).val = true at he'
  change pairAt s t id (lo+i) = encode (read (lo+i))
  rw [hread i hi'] at he' ⊢
  exact hp i hi' he'


private theorem pair_parity {s : MachineState} {t cnt x y : ℕ}
    (h : s.getMem (rowAddr t 6) = word cnt) (hn : cnt < 2^64) :
    pairAt s t x y = if cnt%2 = 0 then Fill.pair y x else Fill.pair x y := by
  unfold pairAt
  rw [h]
  have hlo : (word cnt &&& 1#64).toNat = cnt%2 := by
    rw [BitVec.toNat_and,show (1#64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
      word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  simp only [BitVec.toNat_eq,hlo,show (0#64).toNat = 0 from rfl]

/-- Immediately after a left delivery, the opposite FIFO represents the
new ideal head and its tail, with physical IDs in left/right order. -/
theorem fifo_accept_left {s : MachineState} {t c bid m lo ro b : ℕ}
    {h : Half} {a : St} {x : VT} (he : h.xs.length = h.ys.length)
    (hc : BucketTable s c bid m ro h.ys.length) (hb : m ≤ b) (hw : b ≤ 64)
    (hm : s.getMem (rowAddr t 1) = word (2^b-1))
    (hcount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length+1))
    (hn : h.xs.length+h.ys.length+1 < 2^64)
    (hx : (KeyRoot.stored s (lo+h.xs.length)).Holds x.val)
    (hy : ∀ j (hj : j < h.ys.length), (KeyRoot.stored s (ro+j)).Holds h.ys[j].val)
    (hl : (Replay.values (h.xs ++ [x])).Nodup) (hr : (Replay.values h.ys).Nodup) :
    let id := lo+h.xs.length
    let k := Fill.bucket s c (s.getMem (valPtr id))
    let h' := accept b h x a
    fifoPairs s t id (partition s c ro h.ys.length k) = h'.q.map (contiguousPick lo ro h') := by
  dsimp only
  let h' := accept b h x a
  have hxs : h'.xs = h.xs ++ [x] := by simp [h',accept,he]
  have hys : h'.ys = h.ys := by simp [h',accept,he]
  have hq : h'.q = (h.ys.filter fun v => agree b x.val v.val).map (fun v => (x,v)) := by
    simp [h',accept,he]
  have hi : h.xs.length < h'.xs.length := by simp [hxs]
  have hit : h'.xs[h.xs.length] = x := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi,hxs]
    simp
  have hp : ∀ i (hi' : i < h.ys.length), agree b x.val h.ys[i].val = true →
      pairAt s t (lo+h.xs.length) (ro+i) = contiguousPick lo ro h' (x,h.ys[i]) := by
    intro i hj _
    have hj' : i < h'.ys.length := by simpa only [hys] using hj
    have hey : h'.ys[i] = h.ys[i] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hj',← List.getElem?_eq_getElem hj,hys]
    have hpick := contiguous_pick_ids (lo:=lo) (ro:=ro) (h:=h')
      (by rw [hxs]; exact hl) (by rw [hys]; exact hr) hi hj'
    rw [hit,hey] at hpick
    rw [hpick,pair_parity hcount hn,if_neg (by omega)]
  change _ = h'.q.map _
  rw [hq,List.map_map]
  exact fifo_prefix hc hb hw hm hx hy hp

/-- The right-hand delivery uses the same FIFO comparison with the packed
IDs reversed to keep the left record in the low word. -/
theorem fifo_accept_right {s : MachineState} {t c bid m lo ro b : ℕ}
    {h : Half} {a : St} {x : VT} (he : h.xs.length = h.ys.length+1)
    (hc : BucketTable s c bid m lo h.xs.length) (hb : m ≤ b) (hw : b ≤ 64)
    (hm : s.getMem (rowAddr t 1) = word (2^b-1))
    (hcount : s.getMem (rowAddr t 6) = word (h.xs.length+h.ys.length+1))
    (hn : h.xs.length+h.ys.length+1 < 2^64)
    (hx : (KeyRoot.stored s (ro+h.ys.length)).Holds x.val)
    (hy : ∀ j (hj : j < h.xs.length), (KeyRoot.stored s (lo+j)).Holds h.xs[j].val)
    (hl : (Replay.values h.xs).Nodup) (hr : (Replay.values (h.ys ++ [x])).Nodup) :
    let id := ro+h.ys.length
    let k := Fill.bucket s c (s.getMem (valPtr id))
    let h' := accept b h x a
    fifoPairs s t id (partition s c lo h.xs.length k) = h'.q.map (contiguousPick lo ro h') := by
  dsimp only
  let h' := accept b h x a
  have hf : h.xs.length ≠ h.ys.length := by omega
  have hxs : h'.xs = h.xs := by simp [h',accept,hf]
  have hys : h'.ys = h.ys ++ [x] := by simp [h',accept,hf]
  have hc' (v : VT) : agree b v.val x.val = agree b x.val v.val := by
    unfold agree
    exact Bool.beq_comm
  have hq : h'.q = (h.xs.filter fun v => agree b x.val v.val).map (fun v => (v,x)) := by
    simp [h',accept,hf,hc']
  have hi : h.ys.length < h'.ys.length := by simp [hys]
  have hit : h'.ys[h.ys.length] = x := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi,hys]
    simp
  have hp : ∀ i (hi' : i < h.xs.length), agree b x.val h.xs[i].val = true →
      pairAt s t (ro+h.ys.length) (lo+i) = contiguousPick lo ro h' (h.xs[i],x) := by
    intro i hj _
    have hj' : i < h'.xs.length := by simpa only [hxs] using hj
    have hex : h'.xs[i] = h.xs[i] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hj',← List.getElem?_eq_getElem hj,hxs]
    have hpick := contiguous_pick_ids (lo:=lo) (ro:=ro) (h:=h')
      (by rw [hxs]; exact hl) (by rw [hys]; exact hr) hj' hi
    rw [hex,hit] at hpick
    rw [hpick,pair_parity hcount hn,if_pos (by omega)]
  change _ = h'.q.map _
  rw [hq,List.map_map]
  exact fifo_prefix hc hb hw hm hx hy hp


theorem contiguous_pair_values {s : MachineState} {h : Half} {lo ro i j : ℕ}
    (hl : (Replay.values h.xs).Nodup) (hr : (Replay.values h.ys).Nodup)
    (hi : i < h.xs.length) (hj : j < h.ys.length)
    (hlo : lo+i < 160000) (hro : ro+j < 160000)
    (hx : (KeyRoot.stored s (lo+i)).Holds h.xs[i].val)
    (hy : (KeyRoot.stored s (ro+j)).Holds h.ys[j].val) :
    PairValues s (contiguousPick lo ro h (h.xs[i],h.ys[j])) (h.xs[i],h.ys[j]) := by
  have hp := Fill.pair_ids hlo hro
  unfold PairValues
  rw [contiguous_pick_ids hl hr hi hj,hp.1,hp.2]
  exact ⟨hx,hy⟩

/-- Locate both affected queues from their static child geometry and the
delivered record value. A recursive child need only supply the
representation of each child's bucket interval. -/
theorem BucketTable.access {s : MachineState} {t id leftBase rightBase lm rm ll rl ln rn : ℕ}
    {h : Half}
    (hl : BucketTable s (selected t h) leftBase lm ll ln)
    (hr : BucketTable s (opposite t h) rightBase rm rl rn)
    (hd : leftBase+2^lm ≤ rightBase ∨ rightBase+2^rm ≤ leftBase) :
    BucketAccess s t id h := by
  obtain ⟨hb0,hb1⟩ := hl.bucket_range (s.getMem (valPtr id))
  obtain ⟨hb2,hb3⟩ := hr.bucket_range (s.getMem (valPtr id))
  change leftBase ≤ bucketHere s t id h at hb0
  change bucketHere s t id h < leftBase+2^lm at hb1
  change rightBase ≤ bucketThere s t id h at hb2
  change bucketThere s t id h < rightBase+2^rm at hb3
  exact ⟨by have := hl.room;omega,by have := hr.room;omega,by omega,
    ⟨_,hl.lists _ hb0 hb1⟩,⟨_,hr.lists _ hb2 hb3⟩⟩


theorem opposite_cursor_after_store {s : MachineState} {t c bid m lo n id b : ℕ}
    (hs : BucketTable s c bid m lo n) (ht : t < 1024) (hc : c < 1024)
    (hne : c ≠ t) (hi : id < 160000) (hb : b < 8110) (hTail : Fill.TailBound s b)
    (hd : Fill.bucket s c (s.getMem (valPtr id)) ≠ b) :
    let k := Fill.bucket s c (s.getMem (valPtr id))
    let u := Fill.enqueue s t id b k
    Fill.oppositeId (Fill.linked s t id b) id b k =
        headId (partition u c lo n (Fill.bucket u c (u.getMem (valPtr id)))) := by
  dsimp only
  let k := Fill.bucket s c (s.getMem (valPtr id))
  obtain ⟨hb0,hb1⟩ := hs.bucket_range (s.getMem (valPtr id))
  have hk : k < 8110 := hb1.trans_le hs.room
  rw [enqueued_bucket ht hi hb hc hne hi hTail,partition_enqueue ht hi hb hc hne hs.count hTail]
  exact append_next_head ht hb hk hd hTail (hs.lists _ hb0 hb1)

/-- Read the post-append cursor using the opposite child's bucket
representation. This supplies the native re-entry PC and linked candidates. -/
theorem append_bucket_view {s u : MachineState} {t b c id bid m lo n : ℕ} {h : Half}
    {pick : Pick}
    (hd : BucketTable u c bid m lo n) (hi : 0 < id ∧ id < 160000)
    (hnext : Fill.oppositeId (Fill.linked s t id b) id b
      (Fill.bucket s c (s.getMem (valPtr id))) =
        headId (partition u c lo n (Fill.bucket u c (u.getMem (valPtr id)))))
    (hpc : u.pc = Fill.loopPC (Fill.oppositeId (Fill.linked s t id b) id b
      (Fill.bucket s c (s.getMem (valPtr id)))))
    (hpos : u.getReg .x13 = word (Fill.oppositeId (Fill.linked s t id b) id b
      (Fill.bucket s c (s.getMem (valPtr id)))))
    (hcur : u.getMem (rowAddr t 8) = word (Fill.oppositeId (Fill.linked s t id b) id b
      (Fill.bucket s c (s.getMem (valPtr id)))))
    (hoff : u.getMem (rowAddr t 9) = word id)
    (hq : h.q.map (pick h) = fifoPairs u t id
      (partition u c lo n (Fill.bucket u c (u.getMem (valPtr id))))) :
    Bucket u t id (partition u c lo n (Fill.bucket u c (u.getMem (valPtr id)))) h pick := by
  obtain ⟨hb0,hb1⟩ := hd.bucket_range (u.getMem (valPtr id))
  exact ⟨Or.inl (hpc.trans (congrArg Fill.loopPC hnext)),hpos.trans (congrArg word hnext),
    hcur.trans (congrArg word hnext),hoff,hi.2,fun _ => hi.1,(hd.lists _ hb0 hb1).links,hq⟩

end Queue
end Search
end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
