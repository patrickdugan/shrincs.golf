import ShrincsGolfCandidate.Match.Tapered.MachineAVLMemory

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links Walk AVL.Tree

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-!
# Replaying saved pointers in reverse order

The result of Links.run is a new local root and a new array. At each
intermediate return the root in this pair is the root of a subtree. The
machine publishes it through the incoming pointer, which can name a root
halfword or a parent field. Sequence models precisely those updates,
including early exits. Its stack argument is in ascending address order.
-/

abbrev Store := ℕ × Links.Array

def peek (z : Store) : Slot → ℕ
  | .initial => z.1
  | .low i => (z.2 i).low
  | .high i => (z.2 i).high

def plug (r : ℕ) (p : Slot) (x : Store) : Store :=
  match p with
  | .initial => x
  | .low i => (r,setLeft x.2 i x.1)
  | .high i => (r,setRight x.2 i x.1)

def Outside (p : Slot) (t : Tree) :=
  match p with
  | .initial => True
  | .low i | .high i => Free t i

theorem Outside.congr {p : Slot} {t u : Tree} (h : Outside p t) (e : items t = items u) :
    Outside p u := by
  cases p <;> simp only [Outside,Free,e] at * <;> exact h

theorem peek_kept {p : Slot} {t : Tree} {m v : Links.Array} (r : ℕ)
    (f : Outside p t) (w : Touch m v t) : peek (r,v) p = peek (r,m) p := by
  cases p with
  | initial => rfl
  | low i => exact congrArg Cell.low (w i f)
  | high i => exact congrArg Cell.high (w i f)

theorem plug_same (r : ℕ) (p : Slot) (m : Links.Array) :
    plug r p (peek (r,m) p,m) = (r,m) := by
  cases p with
  | initial => rfl
  | low j =>
    simp only [plug,peek,setLeft,Prod.mk.injEq,true_and]
    funext i
    by_cases eq : i = j
    · subst i;rw [read_put]
    · rw [read_other eq]
  | high j =>
    simp only [plug,peek,setRight,Prod.mk.injEq,true_and]
    funext i
    by_cases eq : i = j
    · subst i;rw [read_put]
    · rw [read_other eq]

theorem slot_succ {n : ℕ} {p : Slot} (h : SlotOK n p) : SlotOK (n+1) p := by
  cases p <;> simp only [SlotOK,Index] at * <;> first | trivial | omega

/-- Local hypotheses for a single rebalance step. The two child subtrees
are valid and stored, only the parent height may be stale. -/
structure Ready (n : ℕ) (z : Store) (p : Slot) (l : Tree) (a : Entry) (r : Tree)
    (old : ℕ) : Prop where
  slot : SlotOK n p
  head : peek z p = a.id
  free : Outside p (node l a r)
  index : Index n a.id
  legal : Legal (node l a r)
  low : Valid n l
  high : Valid n r
  height : old ≤ 19
  pending : Pending z.2 l a r old

/-- The machine sequence in ascending stack order. The tail is processed
first. The head is inspected only if the tail returned live. -/
inductive Sequence (n : ℕ) (initial : Store) :
    List Slot → Store → ℕ → ℕ → Bool → Prop
  | empty : Sequence n initial [] initial 0 0 true
  | skip {xs z v w p} :
      Sequence n initial xs z v w false → Sequence n initial (p::xs) z v w false
  | step {xs z v w p l a r old} :
      Sequence n initial xs z v w true → Ready n z p l a r old →
      Sequence n initial (p::xs) (plug z.1 p (rebalance z.2 a.id).result)
        (v+1) (w+(rebalance z.2 a.id).turns) (rebalance z.2 a.id).live

def leaf (m : Links.Array) (e : Entry) : Store :=
  (e.id,put m e.id ⟨e.key,0,0,1⟩)

def Replay (n : ℕ) (r : ℕ) (m : Links.Array) (p : Slot) (e : Entry) (u : Links.Run) :=
  let q := last p u.moves
  SlotOK n q ∧ peek (r,m) q = 0 ∧
  Sequence (n+1) (plug r q (leaf m e)) (pushed p u.moves)
    (plug r p u.result) u.visits u.turns u.live

theorem ascend {n rootId old : ℕ} {m : Links.Array} {e a : Entry} {l r : Tree}
    {p q : Slot} {u : Links.Run} {v : Links.Array}
    (sub : Replay n rootId m q e u) (child : plug rootId q u.result = (rootId,v))
    (h : Ready (n+1) (rootId,v) p l a r old) :
    Replay n rootId m p e (resume v a.id q u) := by
  obtain ⟨ok,zero,chain⟩ := sub
  rw [child] at chain
  unfold Replay
  rw [resume_moves,last,pushed_cons]
  refine ⟨ok,zero,?_⟩
  cases live : u.live with
  | false =>
    rw [live] at chain
    simp only [resume,live,Bool.false_eq_true,if_false]
    have skip := Sequence.skip (p := p) chain
    have eq := plug_same rootId p v
    rw [h.head] at eq
    rw [eq];exact skip
  | true =>
    rw [live] at chain
    simp only [resume,live,if_true]
    exact Sequence.step chain h

theorem replay {n rootId fuel : ℕ} {t : Tree} {p : Slot} {m : Links.Array} {e : Entry}
    (ht : Valid n t) (st : Stored m t) (id : e.id = n+1) (hn : n < 15718)
    (hf : height t < fuel) (miss : lookup t e.key = none)
    (ok : SlotOK n p) (head : peek (rootId,m) p = root t)
    (free : Outside p (insert t e).tree) :
    Replay n rootId m p e (Links.run fuel m (root t) e) := by
  induction t generalizing fuel p with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [root,Links.run,if_pos rfl]
      exact ⟨ok,head,.empty⟩
  | node l a r il ir =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨hl,hr,ha,hi⟩ := ht.children
      have legal := legal_of_valid (insert_post ht id).valid
      have old := ht.max_height hn.le
      rw [height] at hf
      rw [root] at head ⊢
      simp only [Links.run,if_neg (Nat.ne_of_gt ha),st.1,cell]
      rcases Nat.lt_trichotomy e.key a.key with lt|eq|gt
      · rw [if_neg (Nat.ne_of_lt lt),if_pos lt]
        rw [lookup_left lt] at miss
        rw [insert_left lt] at legal free
        have parent := legal.congr (adjust_items _ _ _ _ _)
        have safe := free.congr (adjust_items _ _ _ _ _)
        have sub := run_correct (e := e) (fuel := fuel) hl st.2.1 id (by omega)
        obtain ⟨pending,writes⟩ := graft_left parent st.pending sub.same.result
        have child := il hl st.2.1 (p := .low a.id) (fuel := fuel) (by omega)
          miss ⟨ha,hi⟩ (congrArg Cell.low st.1) parent.parts.2.2.2.1
        exact ascend child rfl ⟨slot_succ ok,(peek_kept _ safe writes).trans head,
          safe,⟨ha,by omega⟩,parent,(insert_post hl id).valid,hr.weaken (by omega),old,pending⟩
      · simp [lookup,seek,eq,top] at miss
      · rw [if_neg (Nat.ne_of_gt gt),if_neg (Nat.not_lt_of_ge gt.le)]
        rw [lookup_right gt] at miss
        rw [insert_right gt] at legal free
        have parent := legal.congr (adjust_items _ _ _ _ _)
        have safe := free.congr (adjust_items _ _ _ _ _)
        have sub := run_correct (e := e) (fuel := fuel) hr st.2.2 id (by omega)
        obtain ⟨pending,writes⟩ := graft_right parent st.pending sub.same.result
        have child := ir hr st.2.2 (p := .high a.id) (fuel := fuel) (by omega)
          miss ⟨ha,hi⟩ (congrArg Cell.high st.1) parent.parts.2.2.2.2.1
        exact ascend child rfl ⟨slot_succ ok,(peek_kept _ safe writes).trans head,
          safe,⟨ha,by omega⟩,parent,hl.weaken (by omega),(insert_post hr id).valid,old,pending⟩

/-- From first publication of the fresh local ID through the last
rebalance step, every field and the root agree with the recursive array
algorithm used by Memory.publish. No eventual write to the root is needed. -/
theorem replay_root {n : ℕ} {t : Tree} {m : Links.Array} {e : Entry}
    (ht : Valid n t) (st : Stored m t) (id : e.id = n+1) (hn : n < 15718)
    (miss : lookup t e.key = none) :
    let u := Links.run 32 m (root t) e
    let q := last .initial (Walk.moves t e.key)
    SlotOK n q ∧ peek (root t,m) q = 0 ∧
    Sequence (n+1) (plug (root t) q (leaf m e)) (Links.stack (Walk.moves t e.key))
      u.result u.visits u.turns u.live := by
  have height := ht.max_height hn.le
  have h := replay (p := .initial) (rootId := root t) (fuel := 32)
    ht st id hn (by omega) miss trivial rfl trivial
  have mm := run_correct (fuel := 32) ht st id (by omega)
  unfold Replay at h
  rw [mm.moves] at h
  exact h

theorem Ready.frame {n old : ℕ} {z : Store} {p : Slot} {l r : Tree} {a : Entry}
    (h : Ready n z p l a r old) :
    peek (z.1,(rebalance z.2 a.id).result.2) p = a.id := by
  have update := (rebalance_correct h.legal h.pending).result.writes
  exact (peek_kept z.1 (h.free.congr (repair_items _ _ _).symm) update).trans h.head

/-- A step without a rotation does not write the parent pointer. -/
theorem Ready.same {n old : ℕ} {z : Store} {p : Slot} {l r : Tree} {a : Entry}
    (h : Ready n z p l a r old) (eq : (rebalance z.2 a.id).result.1 = a.id) :
    plug z.1 p (rebalance z.2 a.id).result = (z.1,(rebalance z.2 a.id).result.2) := by
  have y := plug_same z.1 p (rebalance z.2 a.id).result.2
  rw [h.frame.trans eq.symm] at y
  exact y

/-! ## The root and all allocated cells, including unused IDs -/

structure Realizes (s : MachineState) (d : Table) (n : ℕ) (z : Store) : Prop where
  layout : Layout d n
  head : half s d.rootAt = z.1
  maps : Maps s d n z.2

theorem Realizes.congr {s u : MachineState} {d : Table} {n : ℕ} {z : Store}
    (h : Realizes s d n z) (m : u.mem = s.mem) : Realizes u d n z := by
  refine ⟨h.layout,?_,?_⟩
  · unfold half MachineState.getHalfword MachineState.getMem;rw [m];exact h.head
  · intro i hi;rw [← h.maps i hi]
    cases d <;> simp only [Memory.read,key,word,half,MachineState.getHalfword,MachineState.getMem,m]

theorem Realizes.stable {s u : MachineState} {d : Table} {n : ℕ} {z : Store}
    (h : Realizes s d n z) (keep : ∀ p : Word, 3286416 ≤ p.toNat → p.toNat < 10889624 →
      u.getMem p = s.getMem p) : Realizes u d n z := by
  have halves (p : ℕ) (hp : Aligned p 2) (a : Aux p) : half u p = half s p := by
    have floor := hp.floor
    unfold Aux at a
    unfold half MachineState.getHalfword
    rw [keep _ (by omega) (by omega)]
  have words (p : ℕ) (hp : Aligned p 8) (a : Payload p) : word u p = word s p := by
    have hn := hp.nat
    unfold Payload at a
    unfold word
    rw [keep _ (by omega) (by omega)]
  have hd := h.layout
  refine ⟨hd,(halves _ hd.root.1 hd.root.2.1).trans h.head,?_⟩
  intro i hi
  have k : key u d i = key s d i := by
    have x := words _ (hd.key hi).1 (hd.key hi).2
    cases d with
    | pairs => exact x
    | seen t b => simp only [key,x,words _ (hd.hiKey hi).1 (hd.hiKey hi).2]
  have each (f : Field) := halves _ (hd.link_valid hi f).1 (hd.link_valid hi f).2.1
  rw [← h.maps i hi];simp only [Memory.read,k,each]

theorem Realizes.peek {s : MachineState} {d : Table} {n : ℕ} {z : Store} {p : Slot}
    (h : Realizes s d n z) (hp : SlotOK n p) : half s (pointer d p) = Unwind.peek z p := by
  cases p with
  | initial => exact h.head
  | low i => exact congrArg Cell.low (h.maps i hp)
  | high i => exact congrArg Cell.high (h.maps i hp)

theorem Realizes.link {s : MachineState} {d : Table} {n j v : ℕ} {z : Store}
    (h : Realizes s d n z) (hj : Index n j) (f : Field) (hv : v < 2^16) :
    Realizes (writeH s (Memory.link d j f) v) d n (z.1,put z.2 j (f.set v (z.2 j))) := by
  refine ⟨h.layout,?_,h.maps.writeLink h.layout hj f hv⟩
  have ok := h.layout.link_valid hj f
  have := h.layout.root.2.2
  rw [half_write s ok.1 h.layout.root.1 _ hv,if_neg (by omega)]
  exact h.head

theorem Realizes.plug {s : MachineState} {d : Table} {n r v : ℕ}
    {m : Links.Array} {p : Slot} (h : Realizes s d n (r,m))
    (ok : SlotOK n p) (hv : v < 2^16) :
    Realizes (writeH s (pointer d p) v) d n (Unwind.plug r p (v,m)) := by
  cases p with
  | initial =>
    have a := h.layout.root
    have low : d.rootAt < 9833624 := by omega
    refine ⟨h.layout,?_,h.maps.writeAux h.layout a.1 a.2.1 hv low⟩
    rw [pointer,half_write s a.1 a.1 v hv,if_pos rfl];rfl
  | low i => exact h.link ok .low hv
  | high i => exact h.link ok .high hv

/-- The root is already in memory, so the postcondition of Memory.publish
can be obtained without modeling an extra store. -/
theorem Realizes.publish {s : MachineState} {d : Table} {n : ℕ} {t : Tree}
    {m : Links.Array} {e : Entry} {u : Links.Run} (h : Realizes s d (n+1) u.result)
    (verified : Verified n m t e u) :
    Rep s d (n+1) (insert t e).tree ∧ key s d u.owner = e.key :=
  ⟨⟨h.layout,verified.valid,h.head.trans verified.root,
    h.maps.stored verified.stored verified.valid⟩,
    (congrArg Cell.key (h.maps _ ⟨verified.owner.1,verified.owner.2.1⟩)).trans verified.value⟩

/-- All stores within the loop target this dictionary's root or a live
link field. Stack-frame writes are confined to the prologue. -/
inductive Edits (d : Table) (n : ℕ) : MachineState → MachineState → Prop
  | same {s u : MachineState} (mem : u.mem = s.mem) : Edits d n s u
  | root {s v} (val : v < 2^16) : Edits d n s (writeH s d.rootAt v)
  | link {s j v} (hj : Index n j) (f : Field) (val : v < 2^16) :
      Edits d n s (writeH s (Memory.link d j f) v)
  | trans {s u v} : Edits d n s u → Edits d n u v → Edits d n s v

theorem Edits.plug {d : Table} {n v : ℕ} {s : MachineState} {p : Slot}
    (hp : SlotOK n p) (hv : v < 2^16) :
    Edits d n s (writeH s (pointer d p) v) := by
  cases p with
  | initial => exact .root hv
  | low i => exact .link hp .low hv
  | high i => exact .link hp .high hv

theorem Edits.other {s u : MachineState} {d e : Table} {n k : ℕ} {t : Tree}
    (h : Edits d n s u) (hd : Layout d n) (ap : Apart e k d n)
    (rep : Rep s e k t) : Rep u e k t := by
  induction h with
  | same m =>
    apply rep.stable
    intro p _ _;unfold MachineState.getMem;rw [m]
  | root val => exact rep.otherRoot hd ap val
  | link hj f val => exact rep.otherLink hd ap hj f val
  | trans _ _ left right => exact right (left rep)

theorem Edits.word {s u : MachineState} {d : Table} {n : ℕ}
    (h : Edits d n s u) (hd : Layout d n) (p : Word)
    (away : p.toNat < 3286416 ∨ 10889624 ≤ p.toNat) : u.getMem p = s.getMem p := by
  have keep (a : MachineState) (q v : ℕ) (ok : Aligned q 2) (aux : Aux q) :
      (writeH a q v).getMem p = a.getMem p := by
    have ne : p ≠ alignToDword (addr q) := by
      rw [ne_eq,BitVec.toNat_eq,ok.floor];unfold Aux at aux;omega
    unfold writeH MachineState.setHalfword
    exact MachineState.getMem_setMem_ne ne
  induction h with
  | same m => unfold MachineState.getMem;rw [m]
  | root val => exact keep _ _ _ hd.root.1 hd.root.2.1
  | link hj f val => exact keep _ _ _ (hd.link_valid hj f).1 (hd.link_valid hj f).2.1
  | trans _ _ left right => exact right.trans left

theorem Edits.stack {s u : MachineState} {d : Table} {n sp i : ℕ} {xs : List Slot}
    (h : Edits d n s u) (hd : Layout d n) (frame : PathFrame sp)
    (cap : i+xs.length ≤ 32) (stack : Walk.Stack s d sp i xs) : Walk.Stack u d sp i xs := by
  intro j x hx
  have lt : j < xs.length := (List.getElem?_eq_some_iff.mp hx).choose
  have a := path_valid frame (j := i+j) (by omega)
  rw [h.word hd _ (.inr (by rw [a.1.nat];have := a.2.2.2;omega))]
  exact stack j x hx

/-! ## Combining concrete loop iterations -/

def changed : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure Loop (s : MachineState) (d : Table) (sp i : ℕ) : Prop where
  pc : s.pc = 0x50c0
  links : s.getReg .x10 = addr d.links
  count : s.getReg .x12 = addr (i+1)
  next : s.getReg .x17 = addr (pathAt sp i)

def Phase (s : MachineState) (d : Table) (sp i : ℕ) (live : Bool) :=
  if live ∧ i ≠ 0 then Loop s d sp (i-1) else s.pc = 0x53f4

theorem phase_succ {s : MachineState} {d : Table} {sp i : ℕ} :
    Phase s d sp (i+1) true ↔ Loop s d sp i := by simp [Phase]

def Effect (d : Table) (n sp i : ℕ) (s : MachineState) (z : Store) (live : Bool)
    (cost : ℕ) :=
  ∃ u c, Steps signImage s c c u ∧ c ≤ cost ∧ Phase u d sp i live ∧
    Realizes u d n z ∧ RegsPreserved changed s u ∧ Edits d n s u

def VisitSound : Prop :=
  ∀ {s : MachineState} {d : Table} {n sp i old : ℕ} {z : Store} {p : Slot}
    {l r : Tree} {a : Entry},
    Ready n z p l a r old → Realizes s d n z → PathFrame sp → i < 32 →
    Loop s d sp i → s.getMem (addr (pathAt sp i)) = addr (pointer d p) →
    let y := rebalance z.2 a.id
    Effect d n sp i s (plug z.1 p y.result) y.live (34 + 60*y.turns)

/-- The number of iterations is exactly the visit count in the recursive
algorithm. The one- or two-turn surcharge is paid only where a rotation
is executed. -/
theorem Sequence.run {n sp i v w : ℕ} {d : Table} {s : MachineState}
    {x z : Store} {xs : List Slot} {live : Bool}
    (h : Sequence n x xs z v w live) (step : VisitSound)
    (rep : Realizes s d n x) (frame : PathFrame sp) (cap : i+xs.length ≤ 32)
    (stack : Walk.Stack s d sp i xs) (start : Phase s d sp (i+xs.length) true) :
    Effect d n sp i s z live (34*v+60*w) := by
  induction h generalizing i with
  | empty => exact ⟨s,0,Steps.refl _,le_rfl,start,rep,RegsPreserved.refl _ _,.same rfl⟩
  | @skip xs z v w p _ ih =>
    rw [List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega] at cap start
    have sub : Walk.Stack s d sp (i+1) xs := by
      intro j y hy
      rw [show i+1+j = i+j.succ by omega]
      exact stack _ _ (by rw [List.getElem?_cons_succ];exact hy)
    obtain ⟨u,c,st,le,stop,out,pres,writes⟩ := ih cap sub start
    exact ⟨u,c,st,le,by simpa [Phase] using stop,out,pres,writes⟩
  | @step xs z v w p l a r old _ ready ih =>
    have cap0 := cap
    rw [List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega] at cap start
    have sub : Walk.Stack s d sp (i+1) xs := by
      intro j y hy
      rw [show i+1+j = i+j.succ by omega]
      exact stack _ _ (by rw [List.getElem?_cons_succ];exact hy)
    obtain ⟨u,c,st,le,phase,out,pres,writes⟩ := ih cap sub start
    have ptr := writes.stack rep.layout frame cap0 stack 0 p rfl
    obtain ⟨f,k,run,limit,next,final,pr,e⟩ := step ready out frame (by omega)
      (phase_succ.mp phase) ptr
    exact ⟨f,_,st.trans run,by omega,next,final,
      fun x hx => (pr x hx).trans (pres x hx),writes.trans e⟩

/-- Complete body of the loop for a failed search. Entry assumes that
the fresh cell has already been written and linked into the dictionary
and that the prologue has established Phase. -/
theorem body {n sp : ℕ} {t : Tree} {e : Entry} {m : Links.Array}
    {d : Table} {s : MachineState} (step : VisitSound)
    (ht : Valid n t) (st : Stored m t) (id : e.id = n+1) (hn : n < 15718)
    (miss : lookup t e.key = none) (frame : PathFrame sp)
    (rep : Realizes s d (n+1) (plug (root t) (last .initial (Walk.moves t e.key)) (leaf m e)))
    (stack : Walk.Stack s d sp 0 (Links.stack (Walk.moves t e.key)))
    (start : Phase s d sp (Walk.moves t e.key).length true) :
    let u := Links.run 32 m (root t) e
    ∃ f c, Steps signImage s c c f ∧ c ≤ 34*u.visits + 60*u.turns ∧
      c ≤ 34*height t + 120 ∧ f.pc = 0x53f4 ∧
      Realizes f d (n+1) u.result ∧ Rep f d (n+1) (insert t e).tree ∧
      key f d u.owner = e.key ∧ RegsPreserved changed s f ∧ Edits d (n+1) s f := by
  obtain ⟨_,_,chain⟩ := replay_root ht st id hn miss
  have bound := ht.max_height hn.le
  have depth : (Walk.moves t e.key).length ≤ height t := by
    rw [Walk.moves,List.length_map];exact path_le ..
  have cert := verified_of_matches ht hn id (run_correct (fuel := 32) ht st id (by omega))
  have len : (Links.stack (Walk.moves t e.key)).length = (Walk.moves t e.key).length :=
    stack_size _
  obtain ⟨f,c,run,le,pc,out,pres,edits⟩ := chain.run step rep frame (by omega) stack
    (by rw [zero_add,len];exact start)
  obtain ⟨final,target⟩ := out.publish cert
  have visits := cert.visits
  rw [stack_size,cert.matchesRun.moves] at visits
  change _ ≤ (Walk.moves t e.key).length at visits
  refine ⟨f,c,run,le,?_,?_,out,final,target,pres,edits⟩
  · have := cert.turns;omega
  · simpa [Phase] using pc

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links Walk AVL.Tree

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Straight-line machine segments within one loop iteration -/

structure Readonly (s u : MachineState) (regs : List Reg) (cost : ℕ) : Prop where
  steps : ∃ c, Steps signImage s c c u ∧ c ≤ cost
  mem : u.mem = s.mem
  pres : RegsPreserved regs s u

theorem Readonly.lift {s u : MachineState} {rs rs' : List Reg} {c k : ℕ}
    (h : Readonly s u rs c) (cost : c ≤ k) (regs : ∀ r ∈ rs, r ∈ rs') :
    Readonly s u rs' k := by
  obtain ⟨v,st,le⟩ := h.steps
  exact ⟨⟨v,st,le.trans cost⟩,h.mem,h.pres.mono regs⟩

theorem Readonly.join {s u v : MachineState} {as bs rs : List Reg} {c k l : ℕ}
    (h : Readonly s u as c) (g : Readonly u v bs k)
    (cost : c+k ≤ l) (a : ∀ r ∈ as, r ∈ rs) (b : ∀ r ∈ bs, r ∈ rs) :
    Readonly s v rs l := by
  obtain ⟨x,left,le⟩ := h.steps
  obtain ⟨y,right,lt⟩ := g.steps
  exact ⟨⟨_,left.trans right,by omega⟩,g.mem.trans h.mem,h.pres.trans g.pres a b⟩

theorem Readonly.pure {s u : MachineState} {rs : List Reg} {c : ℕ}
    (st : Steps signImage s c c u) (mem : u.mem = s.mem)
    (pres : RegsPreserved rs s u) : Readonly s u rs c :=
  ⟨⟨_,st,le_rfl⟩,mem,pres⟩

theorem readH {s : MachineState} {p v : ℕ} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch signImage s = some (.base (.LHU rd rs off)))
    (ha : s.getReg rs + signExtend12 off = addr p) (hp : Aligned p 2)
    (value : half s p = v) :
    Readonly s ((s.setReg rd (addr v)).setPC (s.pc+4#64)) [rd] 1 := by
  have eq : (s.getHalfword (addr p)).zeroExtend 64 = addr v := by
    rw [← value]
    simp only [BitVec.toNat_eq,BitVec.zeroExtend,BitVec.toNat_setWidth,half,addr,BitVec.toNat_ofNat]
  have hs : ordinaryStep s (.base (.LHU rd rs off)) =
      some ((s.setReg rd (addr v)).setPC (s.pc+4#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,ha,hp.valid,execInstrBr,eq]
  refine .pure (Steps.step hf hs (Steps.refl _)) (by cases rd <;> rfl) ?_
  intro x hx
  rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by simp at hx;exact Ne.symm hx)]

theorem field_offset (d : Table) (j : ℕ) (f : Field) :
    addr (Memory.link d j .low) + addr f.offset = addr (Memory.link d j f) := by
  rw [plus];rfl

theorem link_base (d : Table) (j : ℕ) :
    addr d.links + ((addr j <<< 3) - (addr j <<< 1)) = addr (Memory.link d j .low) := by
  have h := Image.link_index d j .low
  change _ + 0#64 = _ at h
  rwa [BitVec.add_zero] at h

theorem addr_small {i : ℕ} (hi : i ≤ 65536) : (addr i).toNat = i := by
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem addr_zero {i : ℕ} (hi : i ≤ 65536) :
    addr i = 0#64 ↔ i = 0 := by rw [BitVec.toNat_eq,addr_small hi];rfl

theorem branch_lt {i j : ℕ} (hi : i ≤ 65536) (hj : j ≤ 65536) :
    (addr i).ult (addr j) = true ↔ i < j := by
  rw [BitVec.ult,decide_eq_true_eq,addr_small hi,addr_small hj]

theorem branch_ge {i j : ℕ} (hi : i ≤ 65536) (hj : j ≤ 65536) :
    (!(addr i).ult (addr j)) = true ↔ j ≤ i := by
  rw [Bool.not_eq_true',← Bool.not_eq_true,branch_lt hi hj];omega

theorem addr_eq {i j : ℕ} (hi : i ≤ 65536) (hj : j ≤ 65536) :
    addr i = addr j ↔ i = j := by rw [BitVec.toNat_eq,addr_small hi,addr_small hj]
def bodyCode : List (BitVec 32) := [
  0x36060063#32, 0xff010113#32, 0x00113423#32, 0x00813023#32,
  0x01010413#32, 0x00361693#32, 0x00b685b3#32, 0xff858893#32,
  0x0008b583#32, 0x0005d683#32, 0x00169713#32, 0x00369793#32,
  0x40e78733#32, 0x00e50733#32, 0x00075803#32, 0x04080063#32,
  0x00181793#32, 0x00381293#32, 0x40f287b3#32, 0x00f507b3#32,
  0x0047d283#32, 0x00275783#32, 0x02078863#32, 0x00179313#32,
  0x00379393#32, 0x40638333#32, 0x00650333#32, 0x00435303#32,
  0x00130393#32, 0x0253f063#32, 0x04c0006f#32, 0x00000293#32,
  0x00275783#32, 0xfc079ce3#32, 0x00000313#32, 0x00100393#32,
  0x0253ea63#32, 0x00128813#32, 0x12686063#32, 0x00536463#32,
  0x00030293#32, 0x00475583#32, 0x00128293#32, 0x2ab28463#32,
  0xfff60613#32, 0x00571223#32, 0xff888893#32, 0xf60612e3#32,
  0x2940006f#32, 0x00181613#32, 0x00381793#32, 0x40c787b3#32,
  0x00f507b3#32, 0x0007d603#32, 0x1a060663#32, 0x00161893#32,
  0x00361613#32, 0x41160633#32, 0x00c50633#32, 0x00465883#32,
  0x0027d603#32, 0x18060e63#32, 0x00161293#32, 0x00361313#32,
  0x405302b3#32, 0x005502b3#32, 0x0042d283#32, 0x1858f463#32,
  0x00161893#32, 0x00361293#32, 0x411288b3#32, 0x011508b3#32,
  0x0008d303#32, 0x01089023#32, 0x0007d283#32, 0x00679123#32,
  0x00028c63#32, 0x00129393#32, 0x00329293#32, 0x407282b3#32,
  0x005502b3#32, 0x0042d283#32, 0x00030c63#32, 0x00131393#32,
  0x00331313#32, 0x40730333#32, 0x00650333#32, 0x00435303#32,
  0x00183813#32, 0x00536463#32, 0x00030293#32, 0x00128313#32,
  0x00679223#32, 0x0028d283#32, 0xfff80813#32, 0x006877b3#32,
  0x03079793#32, 0x0307d793#32, 0x1e028c63#32, 0x00129813#32,
  0x00329293#32, 0x41028833#32, 0x01050833#32, 0x00485803#32,
  0x00f86463#32, 0x00080793#32, 0x00178793#32, 0x00f89223#32,
  0x00c71023#32, 0x0e40006f#32, 0x00179613#32, 0x00379813#32,
  0x40c80833#32, 0x01050833#32, 0x00285603#32, 0x18060c63#32,
  0x00161893#32, 0x00361613#32, 0x41160633#32, 0x00c50633#32,
  0x00465883#32, 0x00085603#32, 0x18060463#32, 0x00161293#32,
  0x00361313#32, 0x405302b3#32, 0x005502b3#32, 0x0042d283#32,
  0x1658fa63#32, 0x00161893#32, 0x00361293#32, 0x411288b3#32,
  0x011508b3#32, 0x0028d283#32, 0x00581023#32, 0x00f89123#32,
  0x16028663#32, 0x00129313#32, 0x00329293#32, 0x406282b3#32,
  0x005502b3#32, 0x0042d303#32, 0x00285283#32, 0x00028c63#32,
  0x00129393#32, 0x00329293#32, 0x407282b3#32, 0x005502b3#32,
  0x0042d283#32, 0x0062e463#32, 0x00028313#32, 0x0008d283#32,
  0x00130313#32, 0x00681223#32, 0x12028a63#32, 0x00129813#32,
  0x00329393#32, 0x41038833#32, 0x01050833#32, 0x00485803#32,
  0x1200006f#32, 0x00000893#32, 0x0027d603#32, 0xe60616e3#32,
  0xe808e0e3#32, 0x00080613#32, 0x00161793#32, 0x00361813#32,
  0x40f807b3#32, 0x00f507b3#32, 0x0027d803#32, 0x01071023#32,
  0x00d79123#32, 0x00080c63#32, 0x00181893#32, 0x00381813#32,
  0x41180833#32, 0x01050833#32, 0x00485803#32, 0x00275883#32,
  0x00088c63#32, 0x00189293#32, 0x00389893#32, 0x405888b3#32,
  0x011508b3#32, 0x0048d883#32, 0x0108e463#32, 0x00088813#32,
  0x0007d783#32, 0x00180813#32, 0x01071223#32, 0x00078e63#32,
  0x00179713#32, 0x00379793#32, 0x40e787b3#32, 0x00f507b3#32,
  0x0047d703#32, 0x0080006f#32, 0x00000713#32, 0x0016b693#32,
  0xfff68693#32, 0x0106f6b3#32, 0x03069693#32, 0x0306d693#32,
  0x00e6e463#32, 0x00068713#32, 0x00170713#32, 0x00161693#32,
  0x00361793#32, 0x40d787b3#32, 0x00f50533#32, 0x00e51223#32,
  0x00c59023#32, 0x00813083#32, 0x00013403#32, 0x01010113#32,
  0x00008067#32, 0x00000893#32, 0x00085603#32, 0xe80610e3#32,
  0xe808eae3#32, 0x00060293#32, 0x00078613#32, 0x04c0006f#32,
  0x00000813#32, 0xe2f070e3#32, 0xe21ff06f#32, 0x00000313#32,
  0x00285283#32, 0xea0296e3#32, 0xebdff06f#32, 0x00000813#32,
  0x0017b793#32, 0xfff78793#32, 0x0067f7b3#32, 0x03079793#32,
  0x0307d793#32, 0x0107e463#32, 0x00078813#32, 0x00180813#32,
  0x01089223#32, 0x00c71123#32, 0x00161793#32, 0x00361813#32,
  0x40f807b3#32, 0x00f507b3#32, 0x00d79023#32, 0x00075803#32,
  0x00571123#32, 0x00080c63#32, 0x00181893#32, 0x00381813#32,
  0x41180833#32, 0x01050833#32, 0x00485803#32, 0x06028063#32,
  0x00129893#32, 0x00329293#32, 0x411288b3#32, 0x011508b3#32,
  0x0048d883#32, 0x0108e463#32, 0x00088813#32, 0x00180813#32,
  0x01071223#32, 0x0016b713#32, 0x0027d683#32, 0xfff70713#32,
  0x01077733#32, 0x03071713#32, 0x03075713#32, 0x00068c63#32,
  0x00169793#32, 0x00369693#32, 0x40f686b3#32, 0x00d506b3#32,
  0x0046d683#32, 0xeee6f0e3#32, 0xee1ff06f#32, 0x00000893#32,
  0xfb007ce3#32, 0xfb9ff06f#32]
theorem body_at : CodeAt signImage 0x50a0#64 bodyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b50c0Code : List (BitVec 32) := [
  0x0008b583#32]
shrincs_block b50c0 := symRun {noAlias := true} b50c0Code 0x50c0#64 1
theorem b50c0_at : CodeAt signImage 0x50c0#64 b50c0Code :=
  CodeAt.sub body_at 8 1 (by decide)

theorem b50c4 (s : MachineState) (h : s.pc = 0x50c4) :
    fetch signImage s = some (.base (.LHU .x13 .x11 0)) := by
  rw [CodeAt.fetch_at body_at 9 0x0005d683#32 rfl s h];rfl

def b50c8Code : List (BitVec 32) := [
  0x00169713#32, 0x00369793#32, 0x40e78733#32, 0x00e50733#32]
shrincs_block b50c8 := symRun {noAlias := true} b50c8Code 0x50c8#64 4
theorem b50c8_at : CodeAt signImage 0x50c8#64 b50c8Code :=
  CodeAt.sub body_at 10 4 (by decide)

theorem b50d8 (s : MachineState) (h : s.pc = 0x50d8) :
    fetch signImage s = some (.base (.LHU .x16 .x14 0)) := by
  rw [CodeAt.fetch_at body_at 14 0x00075803#32 rfl s h];rfl

def b50dcCode : List (BitVec 32) := [
  0x04080063#32]
shrincs_block b50dc := symRun {noAlias := true} b50dcCode 0x50dc#64 1
theorem b50dc_at : CodeAt signImage 0x50dc#64 b50dcCode :=
  CodeAt.sub body_at 15 1 (by decide)

def b50e0Code : List (BitVec 32) := [
  0x00181793#32, 0x00381293#32, 0x40f287b3#32, 0x00f507b3#32]
shrincs_block b50e0 := symRun {noAlias := true} b50e0Code 0x50e0#64 4
theorem b50e0_at : CodeAt signImage 0x50e0#64 b50e0Code :=
  CodeAt.sub body_at 16 4 (by decide)

theorem b50f0 (s : MachineState) (h : s.pc = 0x50f0) :
    fetch signImage s = some (.base (.LHU .x5 .x15 4)) := by
  rw [CodeAt.fetch_at body_at 20 0x0047d283#32 rfl s h];rfl

theorem b50f4 (s : MachineState) (h : s.pc = 0x50f4) :
    fetch signImage s = some (.base (.LHU .x15 .x14 2)) := by
  rw [CodeAt.fetch_at body_at 21 0x00275783#32 rfl s h];rfl

def b50f8Code : List (BitVec 32) := [
  0x02078863#32]
shrincs_block b50f8 := symRun {noAlias := true} b50f8Code 0x50f8#64 1
theorem b50f8_at : CodeAt signImage 0x50f8#64 b50f8Code :=
  CodeAt.sub body_at 22 1 (by decide)

def b50fcCode : List (BitVec 32) := [
  0x00179313#32, 0x00379393#32, 0x40638333#32, 0x00650333#32]
shrincs_block b50fc := symRun {noAlias := true} b50fcCode 0x50fc#64 4
theorem b50fc_at : CodeAt signImage 0x50fc#64 b50fcCode :=
  CodeAt.sub body_at 23 4 (by decide)

theorem b510c (s : MachineState) (h : s.pc = 0x510c) :
    fetch signImage s = some (.base (.LHU .x6 .x6 4)) := by
  rw [CodeAt.fetch_at body_at 27 0x00435303#32 rfl s h];rfl

def b5110Code : List (BitVec 32) := [
  0x00130393#32, 0x0253f063#32]
shrincs_block b5110 := symRun {noAlias := true} b5110Code 0x5110#64 2
theorem b5110_at : CodeAt signImage 0x5110#64 b5110Code :=
  CodeAt.sub body_at 28 2 (by decide)

def b5118Code : List (BitVec 32) := [
  0x04c0006f#32]
shrincs_block b5118 := symRun {noAlias := true} b5118Code 0x5118#64 1
theorem b5118_at : CodeAt signImage 0x5118#64 b5118Code :=
  CodeAt.sub body_at 30 1 (by decide)

def b511cCode : List (BitVec 32) := [
  0x00000293#32]
shrincs_block b511c := symRun {noAlias := true} b511cCode 0x511c#64 1
theorem b511c_at : CodeAt signImage 0x511c#64 b511cCode :=
  CodeAt.sub body_at 31 1 (by decide)

theorem b5120 (s : MachineState) (h : s.pc = 0x5120) :
    fetch signImage s = some (.base (.LHU .x15 .x14 2)) := by
  rw [CodeAt.fetch_at body_at 32 0x00275783#32 rfl s h];rfl

def b5124Code : List (BitVec 32) := [
  0xfc079ce3#32]
shrincs_block b5124 := symRun {noAlias := true} b5124Code 0x5124#64 1
theorem b5124_at : CodeAt signImage 0x5124#64 b5124Code :=
  CodeAt.sub body_at 33 1 (by decide)

def b5128Code : List (BitVec 32) := [
  0x00000313#32, 0x00100393#32, 0x0253ea63#32]
shrincs_block b5128 := symRun {noAlias := true} b5128Code 0x5128#64 3
theorem b5128_at : CodeAt signImage 0x5128#64 b5128Code :=
  CodeAt.sub body_at 34 3 (by decide)

def b5134Code : List (BitVec 32) := [
  0x00128813#32, 0x12686063#32]
shrincs_block b5134 := symRun {noAlias := true} b5134Code 0x5134#64 2
theorem b5134_at : CodeAt signImage 0x5134#64 b5134Code :=
  CodeAt.sub body_at 37 2 (by decide)

def b513cCode : List (BitVec 32) := [
  0x00536463#32]
shrincs_block b513c := symRun {noAlias := true} b513cCode 0x513c#64 1
theorem b513c_at : CodeAt signImage 0x513c#64 b513cCode :=
  CodeAt.sub body_at 39 1 (by decide)

def b5140Code : List (BitVec 32) := [
  0x00030293#32]
shrincs_block b5140 := symRun {noAlias := true} b5140Code 0x5140#64 1
theorem b5140_at : CodeAt signImage 0x5140#64 b5140Code :=
  CodeAt.sub body_at 40 1 (by decide)

theorem b5144 (s : MachineState) (h : s.pc = 0x5144) :
    fetch signImage s = some (.base (.LHU .x11 .x14 4)) := by
  rw [CodeAt.fetch_at body_at 41 0x00475583#32 rfl s h];rfl

def b5148Code : List (BitVec 32) := [
  0x00128293#32, 0x2ab28463#32]
shrincs_block b5148 := symRun {noAlias := true} b5148Code 0x5148#64 2
theorem b5148_at : CodeAt signImage 0x5148#64 b5148Code :=
  CodeAt.sub body_at 42 2 (by decide)

def b5150Code : List (BitVec 32) := [
  0xfff60613#32]
shrincs_block b5150 := symRun {noAlias := true} b5150Code 0x5150#64 1
theorem b5150_at : CodeAt signImage 0x5150#64 b5150Code :=
  CodeAt.sub body_at 44 1 (by decide)

theorem b5154 (s : MachineState) (h : s.pc = 0x5154) :
    fetch signImage s = some (.base (.SH .x14 .x5 4)) := by
  rw [CodeAt.fetch_at body_at 45 0x00571223#32 rfl s h];rfl

def b5158Code : List (BitVec 32) := [
  0xff888893#32, 0xf60612e3#32]
shrincs_block b5158 := symRun {noAlias := true} b5158Code 0x5158#64 2
theorem b5158_at : CodeAt signImage 0x5158#64 b5158Code :=
  CodeAt.sub body_at 46 2 (by decide)

def b5160Code : List (BitVec 32) := [
  0x2940006f#32]
shrincs_block b5160 := symRun {noAlias := true} b5160Code 0x5160#64 1
theorem b5160_at : CodeAt signImage 0x5160#64 b5160Code :=
  CodeAt.sub body_at 48 1 (by decide)

def value (f : Field) (c : Cell) : ℕ :=
  match f with
  | .low => c.low
  | .high => c.high
  | .height => c.h

theorem Realizes.field {s : MachineState} {d : Table} {n : ℕ} {z : Store}
    (h : Realizes s d n z) {i : ℕ} (hi : Index n i) (f : Field) :
    half s (Memory.link d i f) = value f (z.2 i) := by
  rw [← h.maps i hi]
  cases f <;> rfl

theorem readField {s : MachineState} {d : Table} {n : ℕ} {z : Store}
    {i : ℕ} {rd rs : Reg} (h : Realizes s d n z) (hi : Index n i) (f : Field)
    (hf : fetch signImage s = some (.base (.LHU rd rs (BitVec.ofNat 12 f.offset))))
    (ha : s.getReg rs = addr (Memory.link d i .low)) :
    Readonly s ((s.setReg rd (addr (value f (z.2 i)))).setPC (s.pc+4#64)) [rd] 1 := by
  apply readH hf _ (h.layout.link_valid hi f).1 (h.field hi f)
  rw [ha,show signExtend12 (BitVec.ofNat 12 f.offset) = addr f.offset from by cases f <;> rfl]
  exact field_offset d i f

theorem readHeight {s : MachineState} {d : Table} {n : ℕ} {z : Store}
    {i : ℕ} {rd rs : Reg} (h : Realizes s d n z) (hi : Index n i)
    (hf : fetch signImage s = some (.base (.LHU rd rs 4)))
    (ha : s.getReg rs = addr (Memory.link d i .low)) :
    Readonly s ((s.setReg rd (addr (Links.ht z.2 i))).setPC (s.pc+4#64)) [rd] 1 := by
  rw [Links.ht,if_neg (Nat.ne_of_gt hi.1)]
  exact readField h hi .height hf ha

theorem Realizes.ht {s : MachineState} {d : Table} {n i : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : i ≤ n) : Links.ht z.2 i < 2^16 := by
  rw [Links.ht];split
  · decide
  · next ne =>
    have eq : half s (Memory.link d i .height) = (z.2 i).h :=
      h.field ⟨by omega,hi⟩ .height
    rw [← eq];exact (s.getHalfword _).isLt

theorem Realizes.short {s : MachineState} {d : Table} {n i : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : i ≤ n) : i ≤ 65536 :=
  hi.trans (h.layout.1.trans (by decide))

theorem bit_true {i : ℕ} (hi : i ≤ 65536) :
    (addr i == 0#64) = true ↔ i = 0 := by rw [beq_iff_eq,addr_zero hi]

theorem bit_false {i : ℕ} (hi : i ≤ 65536) :
    (addr i != 0#64) = true ↔ i ≠ 0 := by rw [bne_iff_ne,ne_eq,addr_zero hi]

theorem add1 (i : ℕ) : addr i + 1#64 = addr (i+1) := plus i 1

/-- Load path[--len], the parent ID, and its left child ID. -/
theorem pop {s : MachineState} {d : Table} {n sp i j : ℕ} {z : Store} {p : Slot}
    (h : Realizes s d n z) (loop : Loop s d sp i) (ok : Aligned (pathAt sp i) 8)
    (stack : s.getMem (addr (pathAt sp i)) = addr (pointer d p))
    (slot : SlotOK n p) (head : peek z p = j) (hj : Index n j) :
    ∃ u, Readonly s u [.x11,.x13,.x14,.x15,.x16] 7 ∧ u.pc = 0x50dc ∧
      u.getReg .x11 = addr (pointer d p) ∧ u.getReg .x13 = addr j ∧
      u.getReg .x14 = addr (Memory.link d j .low) ∧ u.getReg .x16 = addr (z.2 j).low := by
  have ob : b50c0.res.obligs s := by
    simp only [Result.obligs,b50c0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,loop.next,
      BitVec.add_zero]
    exact ok.valid
  let a := b50c0.res.toState s
  have sa : Readonly s a [.x11] 1 := .pure (symRun_sound b50c0 b50c0_at s loop.pc ob)
    rfl (SymState.regsPreserved rfl s _)
  have ptr : a.getReg .x11 = addr (pointer d p) := by
    change s.getMem (s.getReg .x17) = _
    rw [loop.next,stack]
  let b := (a.setReg .x13 (addr j)).setPC (a.pc + 4#64)
  have sb : Readonly a b [.x13] 1 := readH (b50c4 a rfl)
    (by rw [ptr,show signExtend12 0 = 0#64 from rfl,BitVec.add_zero])
    (pointer_valid h.layout slot).1 ((h.congr sa.mem).peek slot |>.trans head)
  let c := b50c8.res.toState b
  have sc : Readonly b c [.x14,.x15] 4 :=
    .pure (symRun_sound b50c8 b50c8_at b rfl (by trivial)) rfl (SymState.regsPreserved rfl b _)
  have base : c.getReg .x14 = addr (Memory.link d j .low) := by
    change s.getReg .x10 + ((addr j <<< 3) - (addr j <<< 1)) = _
    rw [loop.links,link_base]
  have sd := readField (h.congr (sc.mem.trans (sb.mem.trans sa.mem))) hj .low
    (b50d8 c rfl) base
  have ab : Readonly s b [.x11,.x13] 2 := sa.join sb le_rfl (by simp) (by simp)
  have ac : Readonly s c [.x11,.x13,.x14,.x15] 6 := ab.join sc le_rfl (by simp) (by simp)
  exact ⟨_,ac.join sd le_rfl (by simp) (by simp),rfl,ptr,rfl,base,rfl⟩

theorem scanLow {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hj : Index n j)
    (low : (z.2 j).low ≤ n) (high : (z.2 j).high ≤ n)
    (pc : s.pc = 0x50dc) (base : s.getReg .x10 = addr d.links)
    (ptr : s.getReg .x14 = addr (Memory.link d j .low))
    (ix : s.getReg .x16 = addr (z.2 j).low) :
    ∃ u, Readonly s u [.x5,.x15] 8 ∧
      u.pc = (if (z.2 j).high = 0 then 0x5128 else 0x50fc) ∧
      u.getReg .x5 = addr (Links.ht z.2 (z.2 j).low) ∧
      u.getReg .x15 = addr (z.2 j).high := by
  let a := b50dc.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b50dc b50dc_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if (z.2 j).low = 0 then 0x511c else 0x50e0 := by
    change (if s.getReg .x16 == 0#64 then 0x511c else 0x50e0) = _
    simp only [ix,bit_true (h.short low)]
  by_cases empty : (z.2 j).low = 0
  · rw [if_pos empty] at pa
    let b := b511c.res.toState a
    have sb : Readonly a b [.x5] 1 := .pure (symRun_sound b511c b511c_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    let c := (b.setReg .x15 (addr (z.2 j).high)).setPC (b.pc+4#64)
    have sc : Readonly b c [.x15] 1 := readField (h.congr (sb.mem.trans sa.mem))
      hj .high (b5120 b rfl) ptr
    let u := b5124.res.toState c
    have su : Readonly c u [] 1 := .pure (symRun_sound b5124 b5124_at c rfl (by trivial))
      rfl (SymState.regsPreserved rfl c _)
    have ab : Readonly s b [.x5] 2 := sa.join sb le_rfl (by simp) (by simp)
    have ac : Readonly s c [.x5,.x15] 3 := ab.join sc le_rfl (by simp) (by simp)
    refine ⟨u,ac.join su (by decide) (by simp) (by simp),?_,?_,rfl⟩
    · change (if addr (z.2 j).high != 0#64 then 0x50fc else 0x5128) = _
      simp only [bit_false (h.short high),ne_eq,ite_not]
    · rw [Links.ht,if_pos empty];rfl
  · rw [if_neg empty] at pa
    let b := b50e0.res.toState a
    have sb : Readonly a b [.x5,.x15] 4 := .pure (symRun_sound b50e0 b50e0_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    have pb : b.getReg .x15 = addr (Memory.link d (z.2 j).low .low) := by
      change s.getReg .x10 + ((s.getReg .x16 <<< 3) - (s.getReg .x16 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x5 (addr (Links.ht z.2 (z.2 j).low))).setPC (b.pc+4#64)
    have hb := h.congr (sb.mem.trans sa.mem)
    have sc : Readonly b c [.x5] 1 := readHeight hb ⟨by omega,low⟩ (b50f0 b rfl) pb
    let t := (c.setReg .x15 (addr (z.2 j).high)).setPC (c.pc+4#64)
    have st : Readonly c t [.x15] 1 := readField (hb.congr sc.mem) hj .high (b50f4 c rfl) ptr
    let u := b50f8.res.toState t
    have su : Readonly t u [] 1 := .pure (symRun_sound b50f8 b50f8_at t rfl (by trivial))
      rfl (SymState.regsPreserved rfl t _)
    have ab : Readonly s b [.x5,.x15] 5 := sa.join sb le_rfl (by simp) (by simp)
    have ac : Readonly s c [.x5,.x15] 6 := ab.join sc le_rfl (by simp) (by simp)
    have at' : Readonly s t [.x5,.x15] 7 := ac.join st le_rfl (by simp) (by simp)
    refine ⟨u,at'.join su le_rfl (by simp) (by simp),?_,rfl,rfl⟩
    change (if addr (z.2 j).high == 0#64 then 0x5128 else 0x50fc) = _
    simp only [bit_true (h.short high)]

theorem scanHigh {s : MachineState} {d : Table} {n j x : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (small : x < 2^16)
    (pc : s.pc = if j = 0 then 0x5128 else 0x50fc)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x15 = addr j)
    (left : s.getReg .x5 = addr x) :
    let y := Links.ht z.2 j
    ∃ u, Readonly s u [.x6,.x7] (7 + if x > y+1 then 1 else 0) ∧
      u.pc = (if x > y+1 then 0x5164 else 0x5134) ∧ u.getReg .x6 = addr y := by
  have xs : x ≤ 65536 := by omega
  by_cases empty : j = 0
  · rw [if_pos empty] at pc
    let u := b5128.res.toState s
    have su : Readonly s u [.x6,.x7] 3 := .pure (symRun_sound b5128 b5128_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    simp only [Links.ht,if_pos empty]
    refine ⟨u,su.lift (by omega) (by simp),?_,rfl⟩
    change (if (addr 1).ult (s.getReg .x5) then 0x5164 else 0x5134) = _
    simp only [left,branch_lt (by decide : 1 ≤ 65536) xs]
  · rw [if_neg empty] at pc
    let y := Links.ht z.2 j
    have ys : y+1 ≤ 65536 := h.ht hi
    let a := b50fc.res.toState s
    have sa : Readonly s a [.x6,.x7] 4 := .pure (symRun_sound b50fc b50fc_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    have pa : a.getReg .x6 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x15 <<< 3) - (s.getReg .x15 <<< 1)) = _
      rw [base,ix,link_base]
    let b := (a.setReg .x6 (addr y)).setPC (a.pc+4#64)
    have sb : Readonly a b [.x6] 1 := readHeight (h.congr sa.mem) ⟨by omega,hi⟩ (b510c a rfl) pa
    let c := b5110.res.toState b
    have sc : Readonly b c [.x6,.x7] 2 := .pure (symRun_sound b5110 b5110_at b rfl (by trivial))
      rfl (SymState.regsPreserved rfl b _)
    have ab : Readonly s b [.x6,.x7] 5 := sa.join sb le_rfl (by simp) (by simp)
    have ac : Readonly s c [.x6,.x7] 7 := ab.join sc le_rfl (by simp) (by simp)
    have cp : c.pc = if x ≤ y+1 then 0x5134 else 0x5118 := by
      change (if (!(addr y + 1#64).ult (s.getReg .x5)) then 0x5134 else 0x5118) = _
      simp only [add1,left,branch_ge ys xs]
    dsimp only
    by_cases heavy : x > y+1
    · rw [if_neg (Nat.not_le_of_lt heavy)] at cp
      rw [if_pos heavy,if_pos heavy]
      let u := b5118.res.toState c
      have su : Readonly c u [] 1 := .pure (symRun_sound b5118 b5118_at c cp (by trivial))
        rfl (SymState.regsPreserved rfl c _)
      exact ⟨u,ac.join su le_rfl (by simp) (by simp),rfl,rfl⟩
    · rw [if_pos (Nat.le_of_not_lt heavy)] at cp
      rw [if_neg heavy,if_neg heavy]
      exact ⟨c,ac,cp,rfl⟩

structure View (s : MachineState) (d : Table) (sp i : ℕ) (p : Slot)
    (l : Tree) (j : ℕ) (r : Tree) : Prop where
  pc : s.pc = if height l > height r + 1 then 0x5164 else
    if height r > height l + 1 then 0x5258 else 0x513c
  low : s.getReg .x5 = addr (height l)
  high : s.getReg .x6 = addr (height r)
  base : s.getReg .x10 = addr d.links
  ptr : s.getReg .x11 = addr (pointer d p)
  count : s.getReg .x12 = addr (i+1)
  id : s.getReg .x13 = addr j
  link : s.getReg .x14 = addr (Memory.link d j .low)
  right : s.getReg .x15 = addr (root r)
  left : height l > height r + 1 → s.getReg .x16 = addr (root l)
  next : s.getReg .x17 = addr (pathAt sp i)

theorem inspect {s : MachineState} {d : Table} {n sp i old : ℕ}
    {z : Store} {p : Slot} {l r : Tree} {a : Entry}
    (ready : Ready n z p l a r old) (h : Realizes s d n z) (loop : Loop s d sp i)
    (ok : Aligned (pathAt sp i) 8) (stack : s.getMem (addr (pathAt sp i)) = addr (pointer d p)) :
    ∃ u, Readonly s u changed 24 ∧ View u d sp i p l a.id r := by
  obtain ⟨b,sb,pc,ptr,id,link,ix⟩ := pop h loop ok stack ready.slot ready.head ready.index
  have base : b.getReg .x10 = addr d.links := (sb.pres .x10 (by decide)).trans loop.links
  have low : (z.2 a.id).low = root l := congrArg Cell.low ready.pending.root
  have high : (z.2 a.id).high = root r := congrArg Cell.high ready.pending.root
  obtain ⟨c,sc,pc',lh,ri⟩ := scanLow (h.congr sb.mem) ready.index
    (low.trans_le (root_bound ready.low)) (high.trans_le (root_bound ready.high)) pc base link ix
  have base' : c.getReg .x10 = addr d.links := (sc.pres .x10 (by decide)).trans base
  have ac : Readonly s c [.x5,.x11,.x13,.x14,.x15,.x16] 15 :=
    sb.join sc le_rfl (by simp) (by simp)
  have xl := ready.low.max_height h.layout.1
  have xr := ready.high.max_height h.layout.1
  rw [low,ready.pending.low.ht_eq ready.legal.parts.1] at lh
  rw [high] at pc' ri
  rw [low] at ix
  obtain ⟨u,su,up,uh⟩ := scanHigh (h.congr ac.mem) (root_bound ready.high)
    (by omega : height l < 2^16) pc' base' ri lh
  rw [ready.pending.high.ht_eq ready.legal.parts.2.1] at su up uh
  have ub := (su.pres .x10 (by decide)).trans base'
  have ul := (su.pres .x5 (by decide)).trans lh
  have ui := (su.pres .x13 (by decide)).trans ((sc.pres _ (by decide)).trans id)
  have uq := (su.pres .x11 (by decide)).trans ((sc.pres _ (by decide)).trans ptr)
  have ud := (su.pres .x14 (by decide)).trans ((sc.pres _ (by decide)).trans link)
  have ur := (su.pres .x15 (by decide)).trans ri
  have un' := (su.pres .x12 (by decide)).trans ((ac.pres _ (by decide)).trans loop.count)
  have un := (su.pres .x17 (by decide)).trans ((ac.pres _ (by decide)).trans loop.next)
  by_cases heavy : height l > height r + 1
  · rw [if_pos heavy] at up su
    have left := (su.pres .x16 (by decide)).trans ((sc.pres _ (by decide)).trans ix)
    exact ⟨u,ac.join su (by decide) (by simp [changed]) (by simp [changed]),
      ⟨by rw [if_pos heavy];exact up,ul,uh,ub,uq,un',ui,ud,ur,fun _ => left,un⟩⟩
  · rw [if_neg heavy] at up su
    let v := b5134.res.toState u
    have sv : Readonly u v [.x16] 2 := .pure (symRun_sound b5134 b5134_at u up (by trivial))
      rfl (SymState.regsPreserved rfl u _)
    have au : Readonly s u changed 22 :=
      ac.join su le_rfl (by simp [changed]) (by simp [changed])
    refine ⟨v,au.join sv le_rfl (by simp) (by simp [changed]),
      ⟨?_,ul,uh,ub,uq,un',ui,ud,ur,fun eq => False.elim (heavy eq),un⟩⟩
    change (if (u.getReg .x5 + 1#64).ult (u.getReg .x6) then 0x5258 else 0x513c) = _
    simp only [ul,uh,add1,branch_lt (by omega : height l + 1 ≤ 65536)
      (by omega : height r ≤ 65536),if_neg heavy]

structure Action (d : Table) (n : ℕ) (s u : MachineState) (c : ℕ) : Prop where
  steps : ∃ k, Steps signImage s k k u ∧ k ≤ c
  pres : RegsPreserved changed s u
  edits : Edits d n s u

theorem Action.join {s u v : MachineState} {d : Table} {n a b : ℕ}
    (h : Action d n s u a) (g : Action d n u v b) :
    Action d n s v (a+b) := by
  obtain ⟨x,hx,le⟩ := h.steps
  obtain ⟨y,hy,lt⟩ := g.steps
  exact ⟨⟨_,hx.trans hy,by omega⟩,fun r hr => (g.pres r hr).trans (h.pres r hr),
    h.edits.trans g.edits⟩

theorem Readonly.act {s u : MachineState} {d : Table} {n c : ℕ} {rs : List Reg}
    (h : Readonly s u rs c) (regs : ∀ r ∈ rs, r ∈ changed) :
    Action d n s u c := ⟨h.steps,h.pres.mono regs,.same h.mem⟩

theorem Action.effect {s u : MachineState} {d : Table} {n sp i cost c : ℕ} {z : Store}
    {live : Bool} (h : Action d n s u c) (le : c ≤ cost)
    (pc : Phase u d sp i live) (rep : Realizes u d n z) :
    Effect d n sp i s z live cost := by
  obtain ⟨k,st,hk⟩ := h.steps
  exact ⟨u,k,st,hk.trans le,pc,rep,h.pres,h.edits⟩

theorem Action.pre {s u : MachineState} {d : Table} {n sp i cost c lim : ℕ} {z : Store}
    {live : Bool} (h : Action d n s u c) (le : c + cost ≤ lim)
    (e : Effect d n sp i u z live cost) :
    Effect d n sp i s z live lim := by
  obtain ⟨f,k,run,hk,pc,rep,pres,edits⟩ := e
  obtain ⟨j,st,hj⟩ := h.steps
  exact ⟨f,_,st.trans run,by omega,pc,rep,
    fun r hr => (pres r hr).trans (h.pres r hr),h.edits.trans edits⟩

theorem writeField {s : MachineState} {d : Table} {n i v : ℕ}
    {rd rs : Reg} (h : Layout d n) (hi : Index n i) (f : Field)
    (hf : fetch signImage s = some (.base (.SH rd rs (BitVec.ofNat 12 f.offset))))
    (ha : s.getReg rd = addr (Memory.link d i .low)) (hx : s.getReg rs = addr v)
    (hv : v < 2^16) :
    Action d n s ((writeH s (Memory.link d i f) v).setPC (s.pc+4#64)) 1 := by
  have eq : s.getReg rd + signExtend12 (BitVec.ofNat 12 f.offset) =
      addr (Memory.link d i f) := by
    rw [ha,show signExtend12 (BitVec.ofNat 12 f.offset) = addr f.offset from by cases f <;> rfl]
    exact field_offset d i f
  have val : (s.getReg rs).toNat % 2^16 = v := by
    rw [hx,addr_small (by omega),Nat.mod_eq_of_lt hv]
  have st := Image.store hf eq (h.link_valid hi f).1 val
  exact ⟨⟨1,st,le_rfl⟩,fun _ _ => rfl,(Edits.link hi f hv).trans (.same rfl)⟩

theorem writeSlot {s : MachineState} {d : Table} {n v : ℕ} {p : Slot}
    {rd rs : Reg} (h : Layout d n) (hp : SlotOK n p)
    (hf : fetch signImage s = some (.base (.SH rd rs 0)))
    (ha : s.getReg rd = addr (pointer d p)) (hx : s.getReg rs = addr v)
    (hv : v < 2^16) :
    Action d n s ((writeH s (pointer d p) v).setPC (s.pc+4#64)) 1 := by
  have val : (s.getReg rs).toNat % 2^16 = v := by
    rw [hx,addr_small (by omega),Nat.mod_eq_of_lt hv]
  have st := Image.store hf
    (by rw [ha,show signExtend12 0 = 0#64 from rfl,BitVec.add_zero])
    (pointer_valid h hp).1 val
  exact ⟨⟨1,st,le_rfl⟩,fun _ _ => rfl,(Edits.plug hp hv).trans (.same rfl)⟩

theorem chooseMax {s : MachineState} {x y : ℕ} (pc : s.pc = 0x513c)
    (hx : s.getReg .x5 = addr x) (hy : s.getReg .x6 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x5] 2 ∧ u.pc = 0x5144 ∧ u.getReg .x5 = addr (max x y) := by
  let a := b513c.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b513c b513c_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x5144 else 0x5140 := by
    change (if (s.getReg .x6).ult (s.getReg .x5) then 0x5144 else 0x5140) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b5140.res.toState a
    have sb : Readonly a b [.x5] 1 := .pure (symRun_sound b5140 b5140_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩

theorem back1 (i : ℕ) : addr (i+1) + (-1#64) = addr i := by
  rw [← add1,BitVec.add_assoc,show 1#64 + (-1#64) = 0#64 from rfl,BitVec.add_zero]

theorem back8 (sp i : ℕ) :
    addr (pathAt sp (i+1)) + (-8#64) = addr (pathAt sp i) := by
  rw [← plus8,BitVec.add_assoc,show 8#64 + (-8#64) = 0#64 from rfl,BitVec.add_zero]

theorem continueLoop {s : MachineState} {d : Table} {sp i : ℕ} (hi : i < 32)
    (pc : s.pc = 0x5158) (base : s.getReg .x10 = addr d.links)
    (count : s.getReg .x12 = addr i) (next : s.getReg .x17 = addr (pathAt sp i)) :
    ∃ u, Readonly s u [.x17] 3 ∧ Phase u d sp i true := by
  let a := b5158.res.toState s
  have sa : Readonly s a [.x17] 2 := .pure (symRun_sound b5158 b5158_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if i ≠ 0 then 0x50c0 else 0x5160 := by
    change (if s.getReg .x12 != 0#64 then 0x50c0 else 0x5160) = _
    simp only [count,bit_false (by omega : i ≤ 65536)]
  cases i with
  | zero =>
    rw [if_neg (not_not.mpr rfl)] at pa
    let b := b5160.res.toState a
    have sb : Readonly a b [] 1 := .pure (symRun_sound b5160 b5160_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),by simp [Phase];rfl⟩
  | succ i =>
    rw [if_pos (Nat.succ_ne_zero _)] at pa
    refine ⟨a,sa.lift (by decide) (by simp),phase_succ.mpr ⟨pa,base,count,?_⟩⟩
    change s.getReg .x17 + (-8#64) = _
    rw [next,back8]

theorem refresh {s : MachineState} {d : Table} {n sp i old : ℕ} {z : Store}
    {p : Slot} {l r : Tree} {a : Entry}
    (h : Ready n z p l a r old) (rep : Realizes s d n z)
    (v : View s d sp i p l a.id r) (hi : i < 32)
    (nl : ¬ height l > height r+1) (nr : ¬ height r > height l+1) :
    let y := rebalance z.2 a.id
    Effect d n sp i s (plug z.1 p y.result) y.live 10 := by
  have pc := v.pc
  rw [if_neg nl,if_neg nr] at pc
  have xl := h.low.max_height rep.layout.1
  have xr := h.high.max_height rep.layout.1
  have xo := h.height
  let fresh := max (height l) (height r) + 1
  have small : fresh < 2^16 := by unfold fresh;omega
  obtain ⟨b,sb,bp,bx⟩ := chooseMax pc v.low v.high (by omega) (by omega)
  let c := (b.setReg .x11 (addr (z.2 a.id).h)).setPC (b.pc+4#64)
  have sc : Readonly b c [.x11] 1 := readField (rep.congr sb.mem) h.index .height
    (b5144 b bp) ((sb.pres .x14 (by decide)).trans v.link)
  have cp : c.pc = 0x5148 := by
    change b.pc + 4#64 = _
    rw [bp];rfl
  let f := b5148.res.toState c
  have sf : Readonly c f [.x5] 2 := .pure (symRun_sound b5148 b5148_at c cp (by trivial))
    rfl (SymState.regsPreserved rfl c _)
  have fp : f.pc = if old = fresh then 0x53f4 else 0x5150 := by
    change (if (b.getReg .x5 + 1#64) == addr (z.2 a.id).h then 0x53f4 else 0x5150) = _
    rw [bx,add1,h.pending.root]
    change (if addr fresh == addr old then 0x53f4 else 0x5150) = _
    simp only [beq_iff_eq,addr_eq (by omega : fresh ≤ 65536)
      (by omega : old ≤ 65536),eq_comm (a := fresh)]
  have bs : Readonly s c [.x5,.x11] 3 := sb.join sc le_rfl (by simp) (by simp)
  have fs : Readonly s f [.x5,.x11] 5 := bs.join sf le_rfl (by simp) (by simp)
  have fa : Action d n s f 5 := fs.act (by simp [changed])
  have data := rep.congr fs.mem
  have lht := h.pending.low.ht_eq h.legal.parts.1
  have rht := h.pending.high.ht_eq h.legal.parts.2.1
  have eq : (rebalance z.2 a.id).result.1 = a.id := by
    simp only [rebalance,h.pending.root,cell,lht,rht,if_neg nl,if_neg nr]
    split <;> rfl
  dsimp only
  rw [h.same eq]
  simp only [rebalance,h.pending.root,cell,lht,rht,if_neg nl,if_neg nr]
  by_cases stop : old = fresh
  · rw [if_pos stop] at fp ⊢
    exact fa.effect (by decide) (by simp [Phase,fp]) data
  · rw [if_neg stop] at fp ⊢
    let g := b5150.res.toState f
    have sg : Readonly f g [.x12] 1 := .pure (symRun_sound b5150 b5150_at f fp (by trivial))
      rfl (SymState.regsPreserved rfl f _)
    have cur := data.congr sg.mem
    have cnt : g.getReg .x12 = addr i := by
      change f.getReg .x12 + (-1#64) = _
      rw [fs.pres .x12 (by decide),v.count,back1]
    have gx : g.getReg .x5 = addr fresh := by
      change b.getReg .x5 + 1#64 = _
      rw [bx,add1]
    have gl : g.getReg .x14 = addr (Memory.link d a.id .low) := (fs.pres _ (by decide)).trans v.link
    let w := (writeH g (Memory.link d a.id .height) fresh).setPC (g.pc+4#64)
    have sw : Action d n g w 1 := writeField rep.layout h.index .height
      (b5154 g rfl) gl gx small
    have nt := (fs.pres .x17 (by decide)).trans v.next
    have bl := (fs.pres .x10 (by decide)).trans v.base
    obtain ⟨u,su,done⟩ := continueLoop (s := w) hi rfl bl cnt nt
    have action := ((fa.join (sg.act (by simp [changed]))).join sw).join (su.act (by simp [changed]))
    refine action.effect le_rfl done ?_
    have now : Realizes w d n (z.1,put z.2 a.id (Field.height.set fresh (z.2 a.id))) :=
      (cur.link h.index .height small).congr rfl
    have fixed : Links.fix z.2 a.id = put z.2 a.id (Field.height.set fresh (z.2 a.id)) := by
      simp only [Links.fix,h.pending.root,cell,lht,rht];rfl
    rw [fixed]
    exact now.congr su.mem

def Heavy (low : Bool) : Prop :=
  ∀ {s : MachineState} {d : Table} {n sp i old : ℕ} {z : Store} {p : Slot}
    {l r : Tree} {a : Entry},
    Ready n z p l a r old → Realizes s d n z → View s d sp i p l a.id r →
    (if low then height l > height r + 1 else height r > height l + 1) →
    let y := rebalance z.2 a.id
    Effect d n sp i s (plug z.1 p y.result) y.live (10 + 60*y.turns)

theorem visit (left : Heavy true) (right : Heavy false) : VisitSound := by
  intro s d n sp i old z p l r a h rep frame hi loop stack
  obtain ⟨u,st,v⟩ := inspect h rep loop (path_valid frame hi).1 stack
  have pre : Action d n s u 24 := st.act (by simp)
  have data := rep.congr st.mem
  by_cases hl : height l > height r + 1
  · exact pre.pre (by omega) (left h data v hl)
  by_cases hr : height r > height l + 1
  · exact pre.pre (by omega) (right h data v hr)
  · exact pre.pre (by omega) (refresh h data v hi hl hr)

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links Walk AVL.Tree

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-!
# Rotation operands

A double rotation passes the outer turn a subtree which has already
been rewired. Its height can exceed the input height by one. Only
root bounds and the local legal-order conditions are required here.
-/

structure SmallRoot (n : ℕ) (t : Tree) : Prop where
  index : root t ≤ n
  height : AVL.height t ≤ 20

theorem SmallRoot.of_valid {n : ℕ} {t : Tree} (h : Valid n t) (hn : n ≤ 15718) :
    SmallRoot n t := ⟨root_bound h,(h.max_height hn).trans (by decide)⟩

theorem SmallRoot.parent {n : ℕ} {l r : Tree} {e : Entry} (h : Valid n l) (g : Valid n r)
    (i : Index n e.id) (hn : n ≤ 15718) :
    SmallRoot n (node l e r) := by
  refine ⟨i.2,?_⟩
  have := h.max_height hn
  have := g.max_height hn
  rw [AVL.height];omega

structure LeftArg (n : ℕ) (m : Links.Array) (a : Tree) (i : Entry) (b : Tree)
    (j : Entry) (c : Tree) (old : ℕ) : Prop where
  indexI : Index n i.id
  indexJ : Index n j.id
  first : SmallRoot n a
  middle : SmallRoot n b
  last : SmallRoot n c
  ok : Legal (node a i (node b j c))
  data : Pending m a i (node b j c) old

structure RightArg (n : ℕ) (m : Links.Array) (a : Tree) (j : Entry) (b : Tree)
    (i : Entry) (c : Tree) (old : ℕ) : Prop where
  indexI : Index n i.id
  indexJ : Index n j.id
  first : SmallRoot n a
  middle : SmallRoot n b
  last : SmallRoot n c
  ok : Legal (node (node a j b) i c)
  data : Pending m (node a j b) i c old

/-- The image stores the promoted node's low pointer first in both
left turns. This order of writes commutes with the array model. -/
def edgeL (m : Links.Array) (i j b : ℕ) :=
  setRight (setLeft m j i) i b

def edgeR (m : Links.Array) (i j b : ℕ) :=
  setRight (setLeft m i b) j i

theorem commute {i j : ℕ} (ne : i ≠ j) (m : Links.Array) (x y : Cell) :
    put (put m i x) j y = put (put m j y) i x := by
  funext k
  by_cases e : k = i
  · subst k;rw [read_other ne,read_put,read_put]
  · by_cases g : k = j
    · subst k;rw [read_put,read_other ne.symm,read_put]
    · rw [read_other e,read_other g,read_other g,read_other e]

theorem LeftArg.rewire {n old : ℕ} {m : Links.Array} {a b c : Tree} {i j : Entry}
    (h : LeftArg n m a i b j c old) :
    let v := edgeL m i.id j.id (root b)
    Links.left m i.id = (j.id,Links.fix (Links.fix v i.id) j.id) ∧
    Pending v a i b old ∧
    Pending (Links.fix v i.id) (node a i b) j c (height (node b j c)) ∧
    Legal (node (node a i b) j c) ∧ i.id ≠ j.id := by
  have ok' : Legal (node (node a i b) j c) := h.ok.congr (turnLeft_items _).symm
  obtain ⟨_,_,_,fa,bc,_⟩ := h.ok.parts
  obtain ⟨fb,ji,fc⟩ := free_node.mp bc
  obtain ⟨okI,_,_,ab,gc,_⟩ := ok'.parts
  obtain ⟨ga,ij,gb⟩ := free_node.mp ab
  let u := put m i.id (cell a i b old)
  let v := put u j.id (cell (node a i b) j c (height (node b j c)))
  have same : edgeL m i.id j.id (root b) = v := by
    simp only [edgeL,setRight,setLeft,read_other ij,h.data.root,h.data.high.1,cell,root]
    rw [commute ji];rfl
  have eval : Links.left m i.id = (j.id,Links.fix (Links.fix v i.id) j.id) := by
    simp only [Links.left,h.data.root,cell,root,h.data.high.1,read_other ji];rfl
  have inner : Pending v a i b old :=
    ⟨(read_other ij ..).trans (read_put ..),
      (h.data.low.update fa _).update ga _,(h.data.high.2.1.update fb _).update gb _⟩
  have outer : Pending (Links.fix v i.id) (node a i b) j c (height (node b j c)) :=
    ⟨(read_other ji ..).trans (read_put ..),inner.fix_ok okI,
      ((h.data.high.2.2.update fc _).update gc _).update fc _⟩
  rw [same]
  exact ⟨eval,inner,outer,ok',ij⟩

theorem RightArg.rewire {n old : ℕ} {m : Links.Array} {a b c : Tree} {i j : Entry}
    (h : RightArg n m a j b i c old) :
    let v := edgeR m i.id j.id (root b)
    Links.right m i.id = (j.id,Links.fix (Links.fix v i.id) j.id) ∧
    Pending v b i c old ∧
    Pending (Links.fix v i.id) a j (node b i c) (height (node a j b)) ∧
    Legal (node a j (node b i c)) ∧ i.id ≠ j.id := by
  have ok' : Legal (node a j (node b i c)) := h.ok.congr (turnRight_items _).symm
  obtain ⟨_,_,_,ab,gc,_⟩ := h.ok.parts
  obtain ⟨ga,ji,gb⟩ := free_node.mp ab
  obtain ⟨_,okI,_,fa,bc,_⟩ := ok'.parts
  obtain ⟨fb,ij,fc⟩ := free_node.mp bc
  let u := put m i.id (cell b i c old)
  let v := put u j.id (cell a j (node b i c) (height (node a j b)))
  have same : edgeR m i.id j.id (root b) = v := by
    simp only [edgeR,setRight,setLeft,read_other ji,h.data.root,h.data.low.1,cell,root];rfl
  have eval : Links.right m i.id = (j.id,Links.fix (Links.fix v i.id) j.id) := by
    simp only [Links.right,h.data.root,cell,root,h.data.low.1,read_other ji];rfl
  have inner : Pending v b i c old :=
    ⟨(read_other ij ..).trans (read_put ..),
      (h.data.low.2.2.update gb _).update fb _,(h.data.high.update gc _).update fc _⟩
  have outer : Pending (Links.fix v i.id) a j (node b i c) (height (node a j b)) :=
    ⟨(read_other ji ..).trans (read_put ..),
      ((h.data.low.2.1.update ga _).update fa _).update ga _,inner.fix_ok okI⟩
  rw [same]
  exact ⟨eval,inner,outer,ok',ij⟩

theorem Realizes.fix {s : MachineState} {d : Table} {n r old : ℕ}
    {m : Links.Array} {l t : Tree} {a : Entry} (h : Realizes s d n (r,m))
    (ha : Index n a.id) (data : Pending m l a t old) (ok : Legal (node l a t))
    (small : height (node l a t) < 2^16) :
    Realizes (writeH s (Memory.link d a.id .height) (height (node l a t)))
      d n (r,Links.fix m a.id) := by
  have eq : Links.fix m a.id = put m a.id (Field.height.set (height (node l a t)) (m a.id)) := by
    simp only [Links.fix,data.root,cell,data.low.ht_eq ok.parts.1,data.high.ht_eq ok.parts.2.1]
    rfl
  rw [eq];exact h.link ha .height small

def b51d0Code : List (BitVec 32) := [
  0x00028c63#32]
shrincs_block b51d0 := symRun {noAlias := true} b51d0Code 0x51d0#64 1
theorem b51d0_at : CodeAt signImage 0x51d0#64 b51d0Code :=
  CodeAt.sub body_at 76 1 (by decide)

def b51d4Code : List (BitVec 32) := [
  0x00129393#32, 0x00329293#32, 0x407282b3#32, 0x005502b3#32]
shrincs_block b51d4 := symRun {noAlias := true} b51d4Code 0x51d4#64 4
theorem b51d4_at : CodeAt signImage 0x51d4#64 b51d4Code :=
  CodeAt.sub body_at 77 4 (by decide)

theorem b51e4 (s : MachineState) (h : s.pc = 0x51e4) :
    fetch signImage s = some (.base (.LHU .x5 .x5 4)) := by
  rw [CodeAt.fetch_at body_at 81 0x0042d283#32 rfl s h];rfl

def b51e8Code : List (BitVec 32) := [
  0x00030c63#32]
shrincs_block b51e8 := symRun {noAlias := true} b51e8Code 0x51e8#64 1
theorem b51e8_at : CodeAt signImage 0x51e8#64 b51e8Code :=
  CodeAt.sub body_at 82 1 (by decide)

def b51ecCode : List (BitVec 32) := [
  0x00131393#32, 0x00331313#32, 0x40730333#32, 0x00650333#32]
shrincs_block b51ec := symRun {noAlias := true} b51ecCode 0x51ec#64 4
theorem b51ec_at : CodeAt signImage 0x51ec#64 b51ecCode :=
  CodeAt.sub body_at 83 4 (by decide)

theorem b51fc (s : MachineState) (h : s.pc = 0x51fc) :
    fetch signImage s = some (.base (.LHU .x6 .x6 4)) := by
  rw [CodeAt.fetch_at body_at 87 0x00435303#32 rfl s h];rfl

def b5228Code : List (BitVec 32) := [
  0x1e028c63#32]
shrincs_block b5228 := symRun {noAlias := true} b5228Code 0x5228#64 1
theorem b5228_at : CodeAt signImage 0x5228#64 b5228Code :=
  CodeAt.sub body_at 98 1 (by decide)

def b522cCode : List (BitVec 32) := [
  0x00129813#32, 0x00329293#32, 0x41028833#32, 0x01050833#32]
shrincs_block b522c := symRun {noAlias := true} b522cCode 0x522c#64 4
theorem b522c_at : CodeAt signImage 0x522c#64 b522cCode :=
  CodeAt.sub body_at 99 4 (by decide)

theorem b523c (s : MachineState) (h : s.pc = 0x523c) :
    fetch signImage s = some (.base (.LHU .x16 .x16 4)) := by
  rw [CodeAt.fetch_at body_at 103 0x00485803#32 rfl s h];rfl

def b5420Code : List (BitVec 32) := [
  0x00000813#32]
shrincs_block b5420 := symRun {noAlias := true} b5420Code 0x5420#64 1
theorem b5420_at : CodeAt signImage 0x5420#64 b5420Code :=
  CodeAt.sub body_at 224 1 (by decide)

def b52c0Code : List (BitVec 32) := [
  0x16028663#32]
shrincs_block b52c0 := symRun {noAlias := true} b52c0Code 0x52c0#64 1
theorem b52c0_at : CodeAt signImage 0x52c0#64 b52c0Code :=
  CodeAt.sub body_at 136 1 (by decide)

def b52c4Code : List (BitVec 32) := [
  0x00129313#32, 0x00329293#32, 0x406282b3#32, 0x005502b3#32]
shrincs_block b52c4 := symRun {noAlias := true} b52c4Code 0x52c4#64 4
theorem b52c4_at : CodeAt signImage 0x52c4#64 b52c4Code :=
  CodeAt.sub body_at 137 4 (by decide)

theorem b52d4 (s : MachineState) (h : s.pc = 0x52d4) :
    fetch signImage s = some (.base (.LHU .x6 .x5 4)) := by
  rw [CodeAt.fetch_at body_at 141 0x0042d303#32 rfl s h];rfl

def b542cCode : List (BitVec 32) := [
  0x00000313#32]
shrincs_block b542c := symRun {noAlias := true} b542cCode 0x542c#64 1
theorem b542c_at : CodeAt signImage 0x542c#64 b542cCode :=
  CodeAt.sub body_at 227 1 (by decide)

def b5308Code : List (BitVec 32) := [
  0x12028a63#32]
shrincs_block b5308 := symRun {noAlias := true} b5308Code 0x5308#64 1
theorem b5308_at : CodeAt signImage 0x5308#64 b5308Code :=
  CodeAt.sub body_at 154 1 (by decide)

def b530cCode : List (BitVec 32) := [
  0x00129813#32, 0x00329393#32, 0x41038833#32, 0x01050833#32]
shrincs_block b530c := symRun {noAlias := true} b530cCode 0x530c#64 4
theorem b530c_at : CodeAt signImage 0x530c#64 b530cCode :=
  CodeAt.sub body_at 155 4 (by decide)

theorem b531c (s : MachineState) (h : s.pc = 0x531c) :
    fetch signImage s = some (.base (.LHU .x16 .x16 4)) := by
  rw [CodeAt.fetch_at body_at 159 0x00485803#32 rfl s h];rfl

def b5320Code : List (BitVec 32) := [
  0x1200006f#32]
shrincs_block b5320 := symRun {noAlias := true} b5320Code 0x5320#64 1
theorem b5320_at : CodeAt signImage 0x5320#64 b5320Code :=
  CodeAt.sub body_at 160 1 (by decide)

def b543cCode : List (BitVec 32) := [
  0x00000813#32]
shrincs_block b543c := symRun {noAlias := true} b543cCode 0x543c#64 1
theorem b543c_at : CodeAt signImage 0x543c#64 b543cCode :=
  CodeAt.sub body_at 231 1 (by decide)

def b5354Code : List (BitVec 32) := [
  0x00080c63#32]
shrincs_block b5354 := symRun {noAlias := true} b5354Code 0x5354#64 1
theorem b5354_at : CodeAt signImage 0x5354#64 b5354Code :=
  CodeAt.sub body_at 173 1 (by decide)

def b5358Code : List (BitVec 32) := [
  0x00181893#32, 0x00381813#32, 0x41180833#32, 0x01050833#32]
shrincs_block b5358 := symRun {noAlias := true} b5358Code 0x5358#64 4
theorem b5358_at : CodeAt signImage 0x5358#64 b5358Code :=
  CodeAt.sub body_at 174 4 (by decide)

theorem b5368 (s : MachineState) (h : s.pc = 0x5368) :
    fetch signImage s = some (.base (.LHU .x16 .x16 4)) := by
  rw [CodeAt.fetch_at body_at 178 0x00485803#32 rfl s h];rfl

def b5370Code : List (BitVec 32) := [
  0x00088c63#32]
shrincs_block b5370 := symRun {noAlias := true} b5370Code 0x5370#64 1
theorem b5370_at : CodeAt signImage 0x5370#64 b5370Code :=
  CodeAt.sub body_at 180 1 (by decide)

def b5374Code : List (BitVec 32) := [
  0x00189293#32, 0x00389893#32, 0x405888b3#32, 0x011508b3#32]
shrincs_block b5374 := symRun {noAlias := true} b5374Code 0x5374#64 4
theorem b5374_at : CodeAt signImage 0x5374#64 b5374Code :=
  CodeAt.sub body_at 181 4 (by decide)

theorem b5384 (s : MachineState) (h : s.pc = 0x5384) :
    fetch signImage s = some (.base (.LHU .x17 .x17 4)) := by
  rw [CodeAt.fetch_at body_at 185 0x0048d883#32 rfl s h];rfl

def b539cCode : List (BitVec 32) := [
  0x00078e63#32]
shrincs_block b539c := symRun {noAlias := true} b539cCode 0x539c#64 1
theorem b539c_at : CodeAt signImage 0x539c#64 b539cCode :=
  CodeAt.sub body_at 191 1 (by decide)

def b53a0Code : List (BitVec 32) := [
  0x00179713#32, 0x00379793#32, 0x40e787b3#32, 0x00f507b3#32]
shrincs_block b53a0 := symRun {noAlias := true} b53a0Code 0x53a0#64 4
theorem b53a0_at : CodeAt signImage 0x53a0#64 b53a0Code :=
  CodeAt.sub body_at 192 4 (by decide)

theorem b53b0 (s : MachineState) (h : s.pc = 0x53b0) :
    fetch signImage s = some (.base (.LHU .x14 .x15 4)) := by
  rw [CodeAt.fetch_at body_at 196 0x0047d703#32 rfl s h];rfl

def b53b4Code : List (BitVec 32) := [
  0x0080006f#32]
shrincs_block b53b4 := symRun {noAlias := true} b53b4Code 0x53b4#64 1
theorem b53b4_at : CodeAt signImage 0x53b4#64 b53b4Code :=
  CodeAt.sub body_at 197 1 (by decide)

def b53b8Code : List (BitVec 32) := [
  0x00000713#32]
shrincs_block b53b8 := symRun {noAlias := true} b53b8Code 0x53b8#64 1
theorem b53b8_at : CodeAt signImage 0x53b8#64 b53b8Code :=
  CodeAt.sub body_at 198 1 (by decide)

def b5484Code : List (BitVec 32) := [
  0x00080c63#32]
shrincs_block b5484 := symRun {noAlias := true} b5484Code 0x5484#64 1
theorem b5484_at : CodeAt signImage 0x5484#64 b5484Code :=
  CodeAt.sub body_at 249 1 (by decide)

def b5488Code : List (BitVec 32) := [
  0x00181893#32, 0x00381813#32, 0x41180833#32, 0x01050833#32]
shrincs_block b5488 := symRun {noAlias := true} b5488Code 0x5488#64 4
theorem b5488_at : CodeAt signImage 0x5488#64 b5488Code :=
  CodeAt.sub body_at 250 4 (by decide)

theorem b5498 (s : MachineState) (h : s.pc = 0x5498) :
    fetch signImage s = some (.base (.LHU .x16 .x16 4)) := by
  rw [CodeAt.fetch_at body_at 254 0x00485803#32 rfl s h];rfl

def b549cCode : List (BitVec 32) := [
  0x06028063#32]
shrincs_block b549c := symRun {noAlias := true} b549cCode 0x549c#64 1
theorem b549c_at : CodeAt signImage 0x549c#64 b549cCode :=
  CodeAt.sub body_at 255 1 (by decide)

def b54a0Code : List (BitVec 32) := [
  0x00129893#32, 0x00329293#32, 0x411288b3#32, 0x011508b3#32]
shrincs_block b54a0 := symRun {noAlias := true} b54a0Code 0x54a0#64 4
theorem b54a0_at : CodeAt signImage 0x54a0#64 b54a0Code :=
  CodeAt.sub body_at 256 4 (by decide)

theorem b54b0 (s : MachineState) (h : s.pc = 0x54b0) :
    fetch signImage s = some (.base (.LHU .x17 .x17 4)) := by
  rw [CodeAt.fetch_at body_at 260 0x0048d883#32 rfl s h];rfl

def b54fcCode : List (BitVec 32) := [
  0x00000893#32]
shrincs_block b54fc := symRun {noAlias := true} b54fcCode 0x54fc#64 1
theorem b54fc_at : CodeAt signImage 0x54fc#64 b54fcCode :=
  CodeAt.sub body_at 279 1 (by decide)

def b54dcCode : List (BitVec 32) := [
  0x00068c63#32]
shrincs_block b54dc := symRun {noAlias := true} b54dcCode 0x54dc#64 1
theorem b54dc_at : CodeAt signImage 0x54dc#64 b54dcCode :=
  CodeAt.sub body_at 271 1 (by decide)

def b54e0Code : List (BitVec 32) := [
  0x00169793#32, 0x00369693#32, 0x40f686b3#32, 0x00d506b3#32]
shrincs_block b54e0 := symRun {noAlias := true} b54e0Code 0x54e0#64 4
theorem b54e0_at : CodeAt signImage 0x54e0#64 b54e0Code :=
  CodeAt.sub body_at 272 4 (by decide)

theorem b54f0 (s : MachineState) (h : s.pc = 0x54f0) :
    fetch signImage s = some (.base (.LHU .x13 .x13 4)) := by
  rw [CodeAt.fetch_at body_at 276 0x0046d683#32 rfl s h];rfl

def b5178Code : List (BitVec 32) := [
  0x1a060663#32]
shrincs_block b5178 := symRun {noAlias := true} b5178Code 0x5178#64 1
theorem b5178_at : CodeAt signImage 0x5178#64 b5178Code :=
  CodeAt.sub body_at 54 1 (by decide)

def b517cCode : List (BitVec 32) := [
  0x00161893#32, 0x00361613#32, 0x41160633#32, 0x00c50633#32]
shrincs_block b517c := symRun {noAlias := true} b517cCode 0x517c#64 4
theorem b517c_at : CodeAt signImage 0x517c#64 b517cCode :=
  CodeAt.sub body_at 55 4 (by decide)

theorem b518c (s : MachineState) (h : s.pc = 0x518c) :
    fetch signImage s = some (.base (.LHU .x17 .x12 4)) := by
  rw [CodeAt.fetch_at body_at 59 0x00465883#32 rfl s h];rfl

def b5324Code : List (BitVec 32) := [
  0x00000893#32]
shrincs_block b5324 := symRun {noAlias := true} b5324Code 0x5324#64 1
theorem b5324_at : CodeAt signImage 0x5324#64 b5324Code :=
  CodeAt.sub body_at 161 1 (by decide)

def b526cCode : List (BitVec 32) := [
  0x18060c63#32]
shrincs_block b526c := symRun {noAlias := true} b526cCode 0x526c#64 1
theorem b526c_at : CodeAt signImage 0x526c#64 b526cCode :=
  CodeAt.sub body_at 115 1 (by decide)

def b5270Code : List (BitVec 32) := [
  0x00161893#32, 0x00361613#32, 0x41160633#32, 0x00c50633#32]
shrincs_block b5270 := symRun {noAlias := true} b5270Code 0x5270#64 4
theorem b5270_at : CodeAt signImage 0x5270#64 b5270Code :=
  CodeAt.sub body_at 116 4 (by decide)

theorem b5280 (s : MachineState) (h : s.pc = 0x5280) :
    fetch signImage s = some (.base (.LHU .x17 .x12 4)) := by
  rw [CodeAt.fetch_at body_at 120 0x00465883#32 rfl s h];rfl

def b5404Code : List (BitVec 32) := [
  0x00000893#32]
shrincs_block b5404 := symRun {noAlias := true} b5404Code 0x5404#64 1
theorem b5404_at : CodeAt signImage 0x5404#64 b5404Code :=
  CodeAt.sub body_at 217 1 (by decide)

theorem height51d0 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x51d0)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x5 = addr j) :
    ∃ u, Readonly s u [.x5,.x7] 6 ∧ u.pc = 0x51e8 ∧
      u.getReg .x5 = addr (Links.ht z.2 j) := by
  let a := b51d0.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b51d0 b51d0_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x51e8 else 0x51d4 := by
    change (if s.getReg .x5 == 0#64 then 0x51e8 else 0x51d4) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    rw [empty] at ix
    exact ⟨a,sa.lift (by decide) (by simp),pa,ix⟩
  · rw [if_neg empty] at pa
    let b := b51d4.res.toState a
    have sb : Readonly a b [.x5,.x7] 4 :=
      .pure (symRun_sound b51d4 b51d4_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x5 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x5 <<< 3) - (s.getReg .x5 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x5 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x5] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b51e4 b rfl) ptr
    have ab : Readonly s b [.x5,.x7] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height51e8 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x51e8)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x6 = addr j) :
    ∃ u, Readonly s u [.x6,.x7] 6 ∧ u.pc = 0x5200 ∧
      u.getReg .x6 = addr (Links.ht z.2 j) := by
  let a := b51e8.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b51e8 b51e8_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x5200 else 0x51ec := by
    change (if s.getReg .x6 == 0#64 then 0x5200 else 0x51ec) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    rw [empty] at ix
    exact ⟨a,sa.lift (by decide) (by simp),pa,ix⟩
  · rw [if_neg empty] at pa
    let b := b51ec.res.toState a
    have sb : Readonly a b [.x6,.x7] 4 :=
      .pure (symRun_sound b51ec b51ec_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x6 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x6 <<< 3) - (s.getReg .x6 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x6 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x6] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b51fc b rfl) ptr
    have ab : Readonly s b [.x6,.x7] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height5228 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x5228)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x5 = addr j) :
    ∃ u, Readonly s u [.x5,.x16] 6 ∧ (u.pc = 0x5240 ∨ (u.pc = 0x5424 ∧ u.getReg .x16 = 0#64)) ∧
      u.getReg .x16 = addr (Links.ht z.2 j) := by
  let a := b5228.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5228 b5228_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x5420 else 0x522c := by
    change (if s.getReg .x5 == 0#64 then 0x5420 else 0x522c) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    let u := b5420.res.toState a
    have su : Readonly a u [.x16] 1 := .pure (symRun_sound b5420 b5420_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨u,sa.join su (by decide) (by simp) (by simp),.inr ⟨rfl,rfl⟩,rfl⟩
  · rw [if_neg empty] at pa
    let b := b522c.res.toState a
    have sb : Readonly a b [.x5,.x16] 4 :=
      .pure (symRun_sound b522c b522c_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x16 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x5 <<< 3) - (s.getReg .x5 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x16 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x16] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b523c b rfl) ptr
    have ab : Readonly s b [.x5,.x16] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),.inl rfl,rfl⟩

theorem height52c0 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x52c0)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x5 = addr j) :
    ∃ u, Readonly s u [.x5,.x6] 6 ∧ (u.pc = 0x52d8 ∨ (u.pc = 0x5430 ∧ u.getReg .x6 = 0#64)) ∧
      u.getReg .x6 = addr (Links.ht z.2 j) := by
  let a := b52c0.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b52c0 b52c0_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x542c else 0x52c4 := by
    change (if s.getReg .x5 == 0#64 then 0x542c else 0x52c4) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    let u := b542c.res.toState a
    have su : Readonly a u [.x6] 1 := .pure (symRun_sound b542c b542c_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨u,sa.join su (by decide) (by simp) (by simp),.inr ⟨rfl,rfl⟩,rfl⟩
  · rw [if_neg empty] at pa
    let b := b52c4.res.toState a
    have sb : Readonly a b [.x5,.x6] 4 :=
      .pure (symRun_sound b52c4 b52c4_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x5 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x5 <<< 3) - (s.getReg .x5 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x6 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x6] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b52d4 b rfl) ptr
    have ab : Readonly s b [.x5,.x6] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),.inl rfl,rfl⟩

theorem height5308 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x5308)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x5 = addr j) :
    ∃ u, Readonly s u [.x7,.x16] 7 ∧ u.pc = 0x5440 ∧
      u.getReg .x16 = addr (Links.ht z.2 j) := by
  let a := b5308.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5308 b5308_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x543c else 0x530c := by
    change (if s.getReg .x5 == 0#64 then 0x543c else 0x530c) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    let u := b543c.res.toState a
    have su : Readonly a u [.x16] 1 := .pure (symRun_sound b543c b543c_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨u,sa.join su (by decide) (by simp) (by simp),rfl,rfl⟩
  · rw [if_neg empty] at pa
    let b := b530c.res.toState a
    have sb : Readonly a b [.x7,.x16] 4 :=
      .pure (symRun_sound b530c b530c_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x16 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x5 <<< 3) - (s.getReg .x5 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x16 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x16] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b531c b rfl) ptr
    have ab : Readonly s b [.x7,.x16] 5 := sa.join sb le_rfl (by simp) (by simp)
    have ac : Readonly s c [.x7,.x16] 6 := ab.join sc le_rfl (by simp) (by simp)
    let u := b5320.res.toState c
    have su : Readonly c u [] 1 :=
      .pure (symRun_sound b5320 b5320_at c rfl (by trivial)) rfl (SymState.regsPreserved rfl c _)
    exact ⟨u,ac.join su le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height5354 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x5354)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x16 = addr j) :
    ∃ u, Readonly s u [.x16,.x17] 6 ∧ u.pc = 0x536c ∧
      u.getReg .x16 = addr (Links.ht z.2 j) := by
  let a := b5354.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5354 b5354_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x536c else 0x5358 := by
    change (if s.getReg .x16 == 0#64 then 0x536c else 0x5358) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    rw [empty] at ix
    exact ⟨a,sa.lift (by decide) (by simp),pa,ix⟩
  · rw [if_neg empty] at pa
    let b := b5358.res.toState a
    have sb : Readonly a b [.x16,.x17] 4 :=
      .pure (symRun_sound b5358 b5358_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x16 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x16 <<< 3) - (s.getReg .x16 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x16 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x16] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b5368 b rfl) ptr
    have ab : Readonly s b [.x16,.x17] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height5370 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x5370)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x17 = addr j) :
    ∃ u, Readonly s u [.x5,.x17] 6 ∧ u.pc = 0x5388 ∧
      u.getReg .x17 = addr (Links.ht z.2 j) := by
  let a := b5370.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5370 b5370_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x5388 else 0x5374 := by
    change (if s.getReg .x17 == 0#64 then 0x5388 else 0x5374) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    rw [empty] at ix
    exact ⟨a,sa.lift (by decide) (by simp),pa,ix⟩
  · rw [if_neg empty] at pa
    let b := b5374.res.toState a
    have sb : Readonly a b [.x5,.x17] 4 :=
      .pure (symRun_sound b5374 b5374_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x17 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x17 <<< 3) - (s.getReg .x17 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x17 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x17] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b5384 b rfl) ptr
    have ab : Readonly s b [.x5,.x17] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height539c {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x539c)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x15 = addr j) :
    ∃ u, Readonly s u [.x14,.x15] 7 ∧ u.pc = 0x53bc ∧
      u.getReg .x14 = addr (Links.ht z.2 j) := by
  let a := b539c.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b539c b539c_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x53b8 else 0x53a0 := by
    change (if s.getReg .x15 == 0#64 then 0x53b8 else 0x53a0) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    let u := b53b8.res.toState a
    have su : Readonly a u [.x14] 1 := .pure (symRun_sound b53b8 b53b8_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨u,sa.join su (by decide) (by simp) (by simp),rfl,rfl⟩
  · rw [if_neg empty] at pa
    let b := b53a0.res.toState a
    have sb : Readonly a b [.x14,.x15] 4 :=
      .pure (symRun_sound b53a0 b53a0_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x15 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x15 <<< 3) - (s.getReg .x15 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x14 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x14] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b53b0 b rfl) ptr
    have ab : Readonly s b [.x14,.x15] 5 := sa.join sb le_rfl (by simp) (by simp)
    have ac : Readonly s c [.x14,.x15] 6 := ab.join sc le_rfl (by simp) (by simp)
    let u := b53b4.res.toState c
    have su : Readonly c u [] 1 :=
      .pure (symRun_sound b53b4 b53b4_at c rfl (by trivial)) rfl (SymState.regsPreserved rfl c _)
    exact ⟨u,ac.join su le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height5484 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x5484)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x16 = addr j) :
    ∃ u, Readonly s u [.x16,.x17] 6 ∧ u.pc = 0x549c ∧
      u.getReg .x16 = addr (Links.ht z.2 j) := by
  let a := b5484.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5484 b5484_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x549c else 0x5488 := by
    change (if s.getReg .x16 == 0#64 then 0x549c else 0x5488) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    rw [empty] at ix
    exact ⟨a,sa.lift (by decide) (by simp),pa,ix⟩
  · rw [if_neg empty] at pa
    let b := b5488.res.toState a
    have sb : Readonly a b [.x16,.x17] 4 :=
      .pure (symRun_sound b5488 b5488_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x16 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x16 <<< 3) - (s.getReg .x16 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x16 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x16] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b5498 b rfl) ptr
    have ab : Readonly s b [.x16,.x17] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height549c {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x549c)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x5 = addr j) :
    ∃ u, Readonly s u [.x5,.x17] 6 ∧ (u.pc = 0x54b4 ∨ (u.pc = 0x5500 ∧ u.getReg .x17 = 0#64)) ∧
      u.getReg .x17 = addr (Links.ht z.2 j) := by
  let a := b549c.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b549c b549c_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x54fc else 0x54a0 := by
    change (if s.getReg .x5 == 0#64 then 0x54fc else 0x54a0) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    let u := b54fc.res.toState a
    have su : Readonly a u [.x17] 1 := .pure (symRun_sound b54fc b54fc_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨u,sa.join su (by decide) (by simp) (by simp),.inr ⟨rfl,rfl⟩,rfl⟩
  · rw [if_neg empty] at pa
    let b := b54a0.res.toState a
    have sb : Readonly a b [.x5,.x17] 4 :=
      .pure (symRun_sound b54a0 b54a0_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x17 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x5 <<< 3) - (s.getReg .x5 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x17 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x17] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b54b0 b rfl) ptr
    have ab : Readonly s b [.x5,.x17] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),.inl rfl,rfl⟩

theorem height54dc {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x54dc)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x13 = addr j) :
    ∃ u, Readonly s u [.x13,.x15] 6 ∧ u.pc = 0x54f4 ∧
      u.getReg .x13 = addr (Links.ht z.2 j) := by
  let a := b54dc.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b54dc b54dc_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x54f4 else 0x54e0 := by
    change (if s.getReg .x13 == 0#64 then 0x54f4 else 0x54e0) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    rw [empty] at ix
    exact ⟨a,sa.lift (by decide) (by simp),pa,ix⟩
  · rw [if_neg empty] at pa
    let b := b54e0.res.toState a
    have sb : Readonly a b [.x13,.x15] 4 :=
      .pure (symRun_sound b54e0 b54e0_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x13 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x13 <<< 3) - (s.getReg .x13 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x13 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x13] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b54f0 b rfl) ptr
    have ab : Readonly s b [.x13,.x15] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩

theorem height5178 {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x5178)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x12 = addr j) :
    ∃ u, Readonly s u [.x12,.x17] 6 ∧ (u.pc = 0x5190 ∨ (u.pc = 0x5328 ∧ u.getReg .x17 = 0#64)) ∧
      u.getReg .x17 = addr (Links.ht z.2 j) := by
  let a := b5178.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5178 b5178_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x5324 else 0x517c := by
    change (if s.getReg .x12 == 0#64 then 0x5324 else 0x517c) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    let u := b5324.res.toState a
    have su : Readonly a u [.x17] 1 := .pure (symRun_sound b5324 b5324_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨u,sa.join su (by decide) (by simp) (by simp),.inr ⟨rfl,rfl⟩,rfl⟩
  · rw [if_neg empty] at pa
    let b := b517c.res.toState a
    have sb : Readonly a b [.x12,.x17] 4 :=
      .pure (symRun_sound b517c b517c_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x12 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x17 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x17] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b518c b rfl) ptr
    have ab : Readonly s b [.x12,.x17] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),.inl rfl,rfl⟩

theorem height526c {s : MachineState} {d : Table} {n j : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : j ≤ n) (pc : s.pc = 0x526c)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x12 = addr j) :
    ∃ u, Readonly s u [.x12,.x17] 6 ∧ (u.pc = 0x5284 ∨ (u.pc = 0x5408 ∧ u.getReg .x17 = 0#64)) ∧
      u.getReg .x17 = addr (Links.ht z.2 j) := by
  let a := b526c.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b526c b526c_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if j = 0 then 0x5404 else 0x5270 := by
    change (if s.getReg .x12 == 0#64 then 0x5404 else 0x5270) = _
    simp only [ix,bit_true (h.short hi)]
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    let u := b5404.res.toState a
    have su : Readonly a u [.x17] 1 := .pure (symRun_sound b5404 b5404_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨u,sa.join su (by decide) (by simp) (by simp),.inr ⟨rfl,rfl⟩,rfl⟩
  · rw [if_neg empty] at pa
    let b := b5270.res.toState a
    have sb : Readonly a b [.x12,.x17] 4 :=
      .pure (symRun_sound b5270 b5270_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have ptr : b.getReg .x12 = addr (Memory.link d j .low) := by
      change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
      rw [base,ix,link_base]
    let c := (b.setReg .x17 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x17] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hi⟩ (b5280 b rfl) ptr
    have ab : Readonly s b [.x12,.x17] 5 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),.inl rfl,rfl⟩

def b5204Code : List (BitVec 32) := [
  0x00536463#32]
shrincs_block b5204 := symRun {noAlias := true} b5204Code 0x5204#64 1
theorem b5204_at : CodeAt signImage 0x5204#64 b5204Code :=
  CodeAt.sub body_at 89 1 (by decide)

def b5208Code : List (BitVec 32) := [
  0x00030293#32]
shrincs_block b5208 := symRun {noAlias := true} b5208Code 0x5208#64 1
theorem b5208_at : CodeAt signImage 0x5208#64 b5208Code :=
  CodeAt.sub body_at 90 1 (by decide)

def b5240Code : List (BitVec 32) := [
  0x00f86463#32]
shrincs_block b5240 := symRun {noAlias := true} b5240Code 0x5240#64 1
theorem b5240_at : CodeAt signImage 0x5240#64 b5240Code :=
  CodeAt.sub body_at 104 1 (by decide)

def b5244Code : List (BitVec 32) := [
  0x00080793#32]
shrincs_block b5244 := symRun {noAlias := true} b5244Code 0x5244#64 1
theorem b5244_at : CodeAt signImage 0x5244#64 b5244Code :=
  CodeAt.sub body_at 105 1 (by decide)

def b5424Code : List (BitVec 32) := [
  0xe2f070e3#32]
shrincs_block b5424 := symRun {noAlias := true} b5424Code 0x5424#64 1
theorem b5424_at : CodeAt signImage 0x5424#64 b5424Code :=
  CodeAt.sub body_at 225 1 (by decide)

def b5428Code : List (BitVec 32) := [
  0xe21ff06f#32]
shrincs_block b5428 := symRun {noAlias := true} b5428Code 0x5428#64 1
theorem b5428_at : CodeAt signImage 0x5428#64 b5428Code :=
  CodeAt.sub body_at 226 1 (by decide)

def b52f4Code : List (BitVec 32) := [
  0x0062e463#32]
shrincs_block b52f4 := symRun {noAlias := true} b52f4Code 0x52f4#64 1
theorem b52f4_at : CodeAt signImage 0x52f4#64 b52f4Code :=
  CodeAt.sub body_at 149 1 (by decide)

def b52f8Code : List (BitVec 32) := [
  0x00028313#32]
shrincs_block b52f8 := symRun {noAlias := true} b52f8Code 0x52f8#64 1
theorem b52f8_at : CodeAt signImage 0x52f8#64 b52f8Code :=
  CodeAt.sub body_at 150 1 (by decide)

def b5454Code : List (BitVec 32) := [
  0x0107e463#32]
shrincs_block b5454 := symRun {noAlias := true} b5454Code 0x5454#64 1
theorem b5454_at : CodeAt signImage 0x5454#64 b5454Code :=
  CodeAt.sub body_at 237 1 (by decide)

def b5458Code : List (BitVec 32) := [
  0x00078813#32]
shrincs_block b5458 := symRun {noAlias := true} b5458Code 0x5458#64 1
theorem b5458_at : CodeAt signImage 0x5458#64 b5458Code :=
  CodeAt.sub body_at 238 1 (by decide)

def b5388Code : List (BitVec 32) := [
  0x0108e463#32]
shrincs_block b5388 := symRun {noAlias := true} b5388Code 0x5388#64 1
theorem b5388_at : CodeAt signImage 0x5388#64 b5388Code :=
  CodeAt.sub body_at 186 1 (by decide)

def b538cCode : List (BitVec 32) := [
  0x00088813#32]
shrincs_block b538c := symRun {noAlias := true} b538cCode 0x538c#64 1
theorem b538c_at : CodeAt signImage 0x538c#64 b538cCode :=
  CodeAt.sub body_at 187 1 (by decide)

def b53d0Code : List (BitVec 32) := [
  0x00e6e463#32]
shrincs_block b53d0 := symRun {noAlias := true} b53d0Code 0x53d0#64 1
theorem b53d0_at : CodeAt signImage 0x53d0#64 b53d0Code :=
  CodeAt.sub body_at 204 1 (by decide)

def b53d4Code : List (BitVec 32) := [
  0x00068713#32]
shrincs_block b53d4 := symRun {noAlias := true} b53d4Code 0x53d4#64 1
theorem b53d4_at : CodeAt signImage 0x53d4#64 b53d4Code :=
  CodeAt.sub body_at 205 1 (by decide)

def b54b4Code : List (BitVec 32) := [
  0x0108e463#32]
shrincs_block b54b4 := symRun {noAlias := true} b54b4Code 0x54b4#64 1
theorem b54b4_at : CodeAt signImage 0x54b4#64 b54b4Code :=
  CodeAt.sub body_at 261 1 (by decide)

def b54b8Code : List (BitVec 32) := [
  0x00088813#32]
shrincs_block b54b8 := symRun {noAlias := true} b54b8Code 0x54b8#64 1
theorem b54b8_at : CodeAt signImage 0x54b8#64 b54b8Code :=
  CodeAt.sub body_at 262 1 (by decide)

def b5500Code : List (BitVec 32) := [
  0xfb007ce3#32]
shrincs_block b5500 := symRun {noAlias := true} b5500Code 0x5500#64 1
theorem b5500_at : CodeAt signImage 0x5500#64 b5500Code :=
  CodeAt.sub body_at 280 1 (by decide)

def b5504Code : List (BitVec 32) := [
  0xfb9ff06f#32]
shrincs_block b5504 := symRun {noAlias := true} b5504Code 0x5504#64 1
theorem b5504_at : CodeAt signImage 0x5504#64 b5504Code :=
  CodeAt.sub body_at 281 1 (by decide)

def b54f4Code : List (BitVec 32) := [
  0xeee6f0e3#32]
shrincs_block b54f4 := symRun {noAlias := true} b54f4Code 0x54f4#64 1
theorem b54f4_at : CodeAt signImage 0x54f4#64 b54f4Code :=
  CodeAt.sub body_at 277 1 (by decide)

def b54f8Code : List (BitVec 32) := [
  0xee1ff06f#32]
shrincs_block b54f8 := symRun {noAlias := true} b54f8Code 0x54f8#64 1
theorem b54f8_at : CodeAt signImage 0x54f8#64 b54f8Code :=
  CodeAt.sub body_at 278 1 (by decide)
theorem max5204 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x5204)
    (hx : s.getReg .x5 = addr x) (hy : s.getReg .x6 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x5] 2 ∧ u.pc = 0x520c ∧ u.getReg .x5 = addr (max x y) := by
  let a := b5204.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5204 b5204_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x520c else 0x5208 := by
    change (if (s.getReg .x6).ult (s.getReg .x5) then 0x520c else 0x5208) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b5208.res.toState a
    have sb : Readonly a b [.x5] 1 := .pure (symRun_sound b5208 b5208_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩

theorem max5240 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x5240)
    (hx : s.getReg .x15 = addr x) (hy : s.getReg .x16 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x15] 2 ∧ u.pc = 0x5248 ∧ u.getReg .x15 = addr (max x y) := by
  let a := b5240.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5240 b5240_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x5248 else 0x5244 := by
    change (if (s.getReg .x16).ult (s.getReg .x15) then 0x5248 else 0x5244) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b5244.res.toState a
    have sb : Readonly a b [.x15] 1 := .pure (symRun_sound b5244 b5244_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩


theorem both5240 {s : MachineState} {x y : ℕ}
    (pc : s.pc = 0x5240 ∨ (s.pc = 0x5424 ∧ s.getReg .x16 = 0#64))
    (hx : s.getReg .x15 = addr x) (hy : s.getReg .x16 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) (pos : 0 < x) :
    ∃ u, Readonly s u [.x15] 2 ∧ u.pc = 0x5248 ∧ u.getReg .x15 = addr (max x y) := by
  rcases pc with pc|⟨pc,zero⟩
  · exact max5240 pc hx hy xs ys
  · have eq := (addr_zero ys).mp (hy.symm.trans zero)
    rw [eq,max_eq_left (Nat.zero_le _)]
    let a := b5424.res.toState s
    have sa : Readonly s a [] 1 := .pure (symRun_sound b5424 b5424_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    have pa : a.pc = 0x5428 := by
      change (if (!(addr 0).ult (s.getReg .x15)) then 0x5244 else 0x5428) = _
      simp only [hx,branch_ge (by decide : 0 ≤ 65536) xs,if_neg (Nat.not_le_of_lt pos)]
    let b := b5428.res.toState a
    have sb : Readonly a b [] 1 := .pure
      (symRun_sound b5428 b5428_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hx⟩

theorem max52f4 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x52f4)
    (hx : s.getReg .x6 = addr x) (hy : s.getReg .x5 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x6] 2 ∧ u.pc = 0x52fc ∧ u.getReg .x6 = addr (max x y) := by
  let a := b52f4.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b52f4 b52f4_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x52fc else 0x52f8 := by
    change (if (s.getReg .x5).ult (s.getReg .x6) then 0x52fc else 0x52f8) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b52f8.res.toState a
    have sb : Readonly a b [.x6] 1 := .pure (symRun_sound b52f8 b52f8_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩

theorem max5454 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x5454)
    (hx : s.getReg .x16 = addr x) (hy : s.getReg .x15 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x16] 2 ∧ u.pc = 0x545c ∧ u.getReg .x16 = addr (max x y) := by
  let a := b5454.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5454 b5454_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x545c else 0x5458 := by
    change (if (s.getReg .x15).ult (s.getReg .x16) then 0x545c else 0x5458) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b5458.res.toState a
    have sb : Readonly a b [.x16] 1 := .pure (symRun_sound b5458 b5458_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩

theorem max5388 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x5388)
    (hx : s.getReg .x16 = addr x) (hy : s.getReg .x17 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x16] 2 ∧ u.pc = 0x5390 ∧ u.getReg .x16 = addr (max x y) := by
  let a := b5388.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5388 b5388_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x5390 else 0x538c := by
    change (if (s.getReg .x17).ult (s.getReg .x16) then 0x5390 else 0x538c) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b538c.res.toState a
    have sb : Readonly a b [.x16] 1 := .pure (symRun_sound b538c b538c_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩

theorem max53d0 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x53d0)
    (hx : s.getReg .x14 = addr x) (hy : s.getReg .x13 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x14] 2 ∧ u.pc = 0x53d8 ∧ u.getReg .x14 = addr (max x y) := by
  let a := b53d0.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b53d0 b53d0_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x53d8 else 0x53d4 := by
    change (if (s.getReg .x13).ult (s.getReg .x14) then 0x53d8 else 0x53d4) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b53d4.res.toState a
    have sb : Readonly a b [.x14] 1 := .pure (symRun_sound b53d4 b53d4_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩

theorem max54b4 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x54b4)
    (hx : s.getReg .x16 = addr x) (hy : s.getReg .x17 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x16] 2 ∧ u.pc = 0x54bc ∧ u.getReg .x16 = addr (max x y) := by
  let a := b54b4.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b54b4 b54b4_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if y < x then 0x54bc else 0x54b8 := by
    change (if (s.getReg .x17).ult (s.getReg .x16) then 0x54bc else 0x54b8) = _
    simp only [hx,hy,branch_lt ys xs]
  by_cases lt : y < x
  · rw [if_pos lt] at pa
    rw [max_eq_left lt.le]
    exact ⟨a,sa.lift (by decide) (by simp),pa,hx⟩
  · rw [if_neg lt] at pa
    rw [max_eq_right (Nat.le_of_not_lt lt)]
    let b := b54b8.res.toState a
    have sb : Readonly a b [.x16] 1 := .pure (symRun_sound b54b8 b54b8_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩


theorem both54b4 {s : MachineState} {x y : ℕ}
    (pc : s.pc = 0x54b4 ∨ (s.pc = 0x5500 ∧ s.getReg .x17 = 0#64))
    (hx : s.getReg .x16 = addr x) (hy : s.getReg .x17 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) (pos : 0 < x) :
    ∃ u, Readonly s u [.x16] 2 ∧ u.pc = 0x54bc ∧ u.getReg .x16 = addr (max x y) := by
  rcases pc with pc|⟨pc,zero⟩
  · exact max54b4 pc hx hy xs ys
  · have eq := (addr_zero ys).mp (hy.symm.trans zero)
    rw [eq,max_eq_left (Nat.zero_le _)]
    let a := b5500.res.toState s
    have sa : Readonly s a [] 1 := .pure (symRun_sound b5500 b5500_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    have pa : a.pc = 0x5504 := by
      change (if (!(addr 0).ult (s.getReg .x16)) then 0x54b8 else 0x5504) = _
      simp only [hx,branch_ge (by decide : 0 ≤ 65536) xs,if_neg (Nat.not_le_of_lt pos)]
    let b := b5504.res.toState a
    have sb : Readonly a b [] 1 := .pure
      (symRun_sound b5504 b5504_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hx⟩


theorem max54f4 {s : MachineState} {x y : ℕ} (pc : s.pc = 0x54f4)
    (hx : s.getReg .x14 = addr x) (hy : s.getReg .x13 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x14] 2 ∧ u.pc = 0x53d8 ∧ u.getReg .x14 = addr (max x y) := by
  let a := b54f4.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b54f4 b54f4_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = if x ≤ y then 0x53d4 else 0x54f8 := by
    change (if (!(s.getReg .x13).ult (s.getReg .x14)) then 0x53d4 else 0x54f8) = _
    simp only [hx,hy,branch_ge ys xs]
  by_cases le : x ≤ y
  · rw [if_pos le] at pa
    rw [max_eq_right le]
    let b := b53d4.res.toState a
    have sb : Readonly a b [.x14] 1 := .pure (symRun_sound b53d4 b53d4_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩
  · rw [if_neg le] at pa
    rw [max_eq_left (Nat.le_of_not_ge le)]
    let b := b54f8.res.toState a
    have sb : Readonly a b [] 1 := .pure (symRun_sound b54f8 b54f8_at a pa (by trivial))
      rfl (SymState.regsPreserved rfl a _)
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hx⟩

theorem nonnull {n i : ℕ} (hi : Index n i) (hn : n ≤ 15718) :
    (if (addr i).ult 1#64 then 1#64 else 0#64) = 0#64 := by
  obtain ⟨pos,le⟩ := hi
  change (if (addr i).ult (addr 1) then 1#64 else 0#64) = _
  simp only [branch_lt (by omega : i ≤ 65536) (by decide : 1 ≤ 65536),if_neg (by omega : ¬ i < 1)]

theorem restored {h : ℕ} (hh : h < 2^16) :
    masked ((0#64 + (-1#64)) &&& addr h) = addr h := by
  rw [show 0#64 + (-1#64) = BitVec.allOnes 64 from rfl,BitVec.and_comm,BitVec.and_allOnes]
  exact masked_id hh

theorem Action.lift {s u : MachineState} {d : Table} {n a b : ℕ}
    (h : Action d n s u a) (le : a ≤ b) : Action d n s u b := by
  obtain ⟨k,run,cost⟩ := h.steps
  exact ⟨⟨k,run,cost.trans le⟩,h.pres,h.edits⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind
