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
