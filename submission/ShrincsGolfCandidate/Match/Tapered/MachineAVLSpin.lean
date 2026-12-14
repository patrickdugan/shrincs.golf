import ShrincsGolfCandidate.Match.Tapered.MachineAVLVisit

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links Walk AVL.Tree

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! ## Memory effects of the dictionary functions -/

/-- All non-stack writes are dictionary link edits or publication of the
fresh pair key. Remember uses a payload already installed by its caller. -/
inductive Changes (d : Table) (n sp top : ℕ) : MachineState → MachineState → Prop
  | links {s u} : Edits d n s u → Changes d n sp top s u
  | payload {s : MachineState} {v : ℕ} (eq : d = .pairs) (ok : Index n n)
      (small : v < 2^64) : Changes d n sp top s (writeKey s .pairs n v)
  | stack {s u : MachineState}
      (keep : ∀ q : Word, q.toNat < sp-304 ∨ top ≤ q.toNat → u.getMem q = s.getMem q) :
      Changes d n sp top s u
  | trans {s u v} : Changes d n sp top s u → Changes d n sp top u v → Changes d n sp top s v

theorem Changes.same {d : Table} {n sp top : ℕ} {s u : MachineState} (m : u.mem = s.mem) :
    Changes d n sp top s u := .links (.same m)

theorem Changes.weaken {d : Table} {n sp top high : ℕ} {s u : MachineState}
    (h : Changes d n sp top s u) (le : top ≤ high) : Changes d n sp high s u := by
  induction h with
  | links e => exact .links e
  | payload eq ok small => exact .payload eq ok small
  | stack keep => exact .stack (fun q hq => keep q (by omega))
  | trans _ _ a b => exact a.trans b

theorem Changes.other {s u : MachineState} {d e : Table} {n k sp top : ℕ} {t : Tree}
    (h : Changes d n sp top s u) (room : Room sp) (hd : Layout d n)
    (ap : Apart e k d n) (rep : Rep s e k t) : Rep u e k t := by
  induction h with
  | links e => exact e.other hd ap rep
  | payload eq ok small =>
    subst d;exact rep.otherKey hd ap ok small
  | stack keep =>
    apply rep.stable
    intro q _ hi
    exact keep _ (.inl (by have := room.extra;omega))
  | trans _ _ a b => exact b (a rep)

theorem Changes.word {s u : MachineState} {d : Table} {n sp top : ℕ}
    (h : Changes d n sp top s u) (hd : Layout d n) (q : Word)
    (away : q.toNat < sp-304 ∨ top ≤ q.toNat)
    (body : q.toNat < 3286416 ∨ 10889624 ≤ q.toNat) : u.getMem q = s.getMem q := by
  induction h with
  | links e => exact e.word hd q body
  | payload eq ok small =>
    subst d
    obtain ⟨a,b⟩ := hd.key ok
    have ne : q ≠ addr (Table.keyAt .pairs n) := by
      rw [ne_eq,BitVec.toNat_eq,a.nat];unfold Payload at b;omega
    exact MachineState.getMem_setMem_ne ne
  | stack keep => exact keep q away
  | trans _ _ a b => exact b.trans a

theorem Changes.path {s u : MachineState} {d : Table} {n sp : ℕ} {xs : List Slot}
    (h : Changes d n sp (sp-304) s u) (hd : Layout d n)
    (room : Room sp) (len : xs.length ≤ 32) (stack : Walk.Stack s d sp 0 xs) :
    Walk.Stack u d sp 0 xs := by
  intro j x hx
  have lt := (List.getElem?_eq_some_iff.mp hx).choose
  have ok := path_valid room.toPathFrame (j := 0+j) (by omega)
  rw [h.word hd _ (by omega) (.inr (by rw [ok.1.nat];have := ok.2.2.2;omega))]
  exact stack j x hx

theorem Changes.repaired {s u : MachineState} {sp n count : ℕ} {d : Table}
    (h : Edits d n (callFrame s sp count) u) (r : Room sp) :
    Changes d n sp (sp-24) s u := by
  refine Changes.trans (.stack ?_) (.links h)
  intro q hq
  exact callFrame_out r s count q (by omega)

def plant (s : MachineState) (d : Table) (p : Slot) (j k : ℕ) :=
  let u := writeLinks (writeH s (pointer d p) j) d j ⟨0,0,0,1⟩
  match d with
  | .seen _ _ => u
  | .pairs => writeKey u d j k

theorem leaf_order {p : Slot} {n : ℕ} (ok : SlotOK n p)
    (m : Links.Array) (r k : ℕ) :
    let z := plug r p (n+1,m)
    z.2 (n+1) = m (n+1) ∧
    (z.1,put z.2 (n+1) ⟨k,0,0,1⟩) = plug r p (leaf m ⟨k,n+1⟩) := by
  cases p with
  | initial => exact ⟨rfl,rfl⟩
  | low j =>
    have hj : Index n j := ok
    have ne : n+1 ≠ j := by unfold Index at hj;omega
    simp only [plug,setLeft,leaf,read_other ne,read_other ne.symm,commute ne.symm]
    constructor <;> trivial
  | high j =>
    have hj : Index n j := ok
    have ne : n+1 ≠ j := by unfold Index at hj;omega
    simp only [plug,setRight,leaf,read_other ne,read_other ne.symm,commute ne.symm]
    constructor <;> trivial

theorem planted {s : MachineState} {d : Table} {n r k sp top : ℕ} {p : Slot} {m : Links.Array}
    (h : Realizes s d (n+1) (r,m)) (slot : SlotOK n p) (small : keyOK d k)
    (seen : ∀ a b, d = .seen a b → (m (n+1)).key = k) :
    Realizes (plant s d p (n+1) k) d (n+1) (plug r p (leaf m ⟨k,n+1⟩)) ∧
    Changes d (n+1) sp top s (plant s d p (n+1) k) := by
  have hi : Index (n+1) (n+1) := ⟨by omega,le_rfl⟩
  have hn : n+1 < 2^16 := by have := h.layout.1;omega
  have hp := slot_succ slot
  have data := h.plug hp hn
  let a := writeH s (pointer d p) (n+1)
  let b := writeLinks a d (n+1) ⟨0,0,0,1⟩
  let z := plug r p (n+1,m)
  obtain ⟨fresh,eq⟩ := leaf_order slot m r k
  have root : half b d.rootAt = z.1 := by
    have x := data.link hi .low (by decide : 0 < 2^16)
    have y := x.link hi .high (by decide : 0 < 2^16)
    exact (y.link hi .height (by decide : 1 < 2^16)).head
  have effects : Edits d (n+1) s b :=
    (Edits.plug hp hn).trans ((Edits.link hi .low (by decide : 0 < 2^16)).trans
      ((Edits.link hi .high (by decide : 0 < 2^16)).trans (.link hi .height (by decide : 1 < 2^16))))
  rw [← eq]
  cases d with
  | pairs =>
    have x := data.maps.pairLeaf h.layout hi (v := k) small
    have y := half_writeKey b k h.layout hi h.layout.root.1 h.layout.root.2.1
    exact ⟨⟨h.layout,y.trans root,x⟩,(Changes.links effects).trans (.payload rfl hi small)⟩
  | seen t base =>
    have x := data.maps.linksWrite h.layout hi (c := ⟨0,0,0,1⟩)
      ⟨by decide,by decide,by decide⟩
    rw [fresh,seen t base rfl] at x
    exact ⟨⟨h.layout,root,x⟩,.links effects⟩

def b4ed0Code : List (BitVec 32) := [
  0x0080006f#32]
shrincs_block b4ed0Run := symRun {noAlias := true} b4ed0Code 0x4ed0#64 1
theorem b4ed0_at : CodeAt signImage 0x4ed0#64 b4ed0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4ed8Code : List (BitVec 32) := [
  0x00b81023#32]
theorem b4ed8_at : CodeAt signImage 0x4ed8#64 b4ed8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b4ed8_fetch (s : MachineState) (h : s.pc = 0x4ed8) :
    fetch signImage s = some (.base (.SH .x16 .x11 0)) := by
  rw [CodeAt.fetch_at b4ed8_at 0 0x00b81023#32 rfl s h];rfl

def b4edcCode : List (BitVec 32) := [
  0x00159793#32, 0x00359813#32, 0x40f807b3#32, 0x00f507b3#32]
shrincs_block b4edcRun := symRun {noAlias := true} b4edcCode 0x4edc#64 4
theorem b4edc_at : CodeAt signImage 0x4edc#64 b4edcCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4efcCode : List (BitVec 32) := [
  0x01070733#32, 0x00d73023#32, 0x00058493#32, 0xee840593#32,
  0x00000097#32, 0x194080e7#32]
shrincs_block b4efcRun := symRun {noAlias := true} b4efcCode 0x4efc#64 6
theorem b4efc_at : CodeAt signImage 0x4efc#64 b4efcCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4f14Code : List (BitVec 32) := [
  0x00048793#32]
shrincs_block b4f14Run := symRun {noAlias := true} b4f14Code 0x4f14#64 1
theorem b4f14_at : CodeAt signImage 0x4f14#64 b4f14Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b5048Code : List (BitVec 32) := [
  0x40d585bb#32, 0x03059493#32, 0x0304d493#32]
shrincs_block b5048Run := symRun {noAlias := true} b5048Code 0x5048#64 3
theorem b5048_at : CodeAt signImage 0x5048#64 b5048Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b5054Code : List (BitVec 32) := [
  0x00b71023#32]
theorem b5054_at : CodeAt signImage 0x5054#64 b5054Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b5054_fetch (s : MachineState) (h : s.pc = 0x5054) :
    fetch signImage s = some (.base (.SH .x14 .x11 0)) := by
  rw [CodeAt.fetch_at b5054_at 0 0x00b71023#32 rfl s h];rfl

def b5058Code : List (BitVec 32) := [
  0x00149593#32, 0x00349693#32, 0x40b686b3#32, 0x00d506b3#32]
shrincs_block b5058Run := symRun {noAlias := true} b5058Code 0x5058#64 4
theorem b5058_at : CodeAt signImage 0x5058#64 b5058Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b5078Code : List (BitVec 32) := [
  0xee840593#32, 0x00000097#32, 0x024080e7#32]
shrincs_block b5078Run := symRun {noAlias := true} b5078Code 0x5078#64 3
theorem b5078_at : CodeAt signImage 0x5078#64 b5078Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def temporary : List Reg := [.x1,.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29]

def source (d : Table) (n : ℕ) :=
  match d with
  | .pairs => n+1
  | .seen _ base => base+n

def leafPC : Table → Word
  | .pairs => 0x4ed8
  | .seen _ _ => 0x5048

def afterCall : Table → Word
  | .pairs => 0x4f14
  | .seen _ _ => 0x5084

structure Null (s : MachineState) (d : Table) (n sp k count : ℕ) (p : Slot) : Prop where
  pc : s.pc = leafPC d
  rsp : s.getReg .x2 = addr (sp-288)
  fp : s.getReg .x8 = addr sp
  links : s.getReg .x10 = addr d.links
  input : s.getReg .x11 = addr (source d n)
  depth : s.getReg .x12 = addr count
  args : match d with
    | .pairs => s.getReg .x13 = addr k ∧ s.getReg .x14 = addr (d.keyAt 0) ∧
        s.getReg .x16 = addr (pointer d p)
    | .seen _ base => s.getReg .x13 = addr (base-1) ∧ s.getReg .x14 = addr (pointer d p)

def Installed (s : MachineState) (d : Table) (n sp k count : ℕ) (p : Slot) (budget : ℕ) :=
  ∃ u, Steps signImage s budget budget u ∧ Call u d sp count ∧
    u.getReg .x1 = afterCall d ∧ u.getReg .x9 = addr (n+1) ∧
    RegsPreserved temporary s u ∧ u.mem = (plant s d p (n+1) k).mem

theorem pathAddr {sp : ℕ} (room : Room sp) :
    addr sp + (-280#64) = addr (pathAt sp 0) := by
  exact minus_offset (a := 0) (b := 280) (by have := room.extra;omega) (by decide)

theorem seenLocal {base n : ℕ} (hb : 2 ≤ base) (sm : base+n+1 ≤ 160000) :
    ((addr (base+n)).truncate 32 - (addr (base-1)).truncate 32).signExtend 64 = addr (n+1) := by
  have eq : (addr (base+n)).truncate 32 - (addr (base-1)).truncate 32 =
      (addr (n+1)).truncate 32 := by
    simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [eq]
  have hm : ((addr (n+1)).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm,BitVec.toNat_eq,
    BitVec.toNat_setWidth,BitVec.truncate,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]
  omega

theorem installPair {s : MachineState} {n sp k count : ℕ} {p : Slot}
    (h : Null s .pairs n sp k count p) (layout : Layout .pairs (n+1))
    (ok : SlotOK n p) (room : Room sp) : Installed s .pairs n sp k count p 15 := by
  obtain ⟨key,base,ptr⟩ := h.args
  have hi : Index (n+1) (n+1) := ⟨by omega,le_rfl⟩
  have small : n+1 < 2^16 := by have := layout.1;omega
  have id : s.getReg .x11 = addr (n+1) := h.input
  let a := (writeH s (pointer .pairs p) (n+1)).setPC (s.pc+4#64)
  have sa : Steps signImage s 1 1 a := Image.store (b4ed8_fetch s h.pc)
    (by rw [ptr,show signExtend12 0 = 0#64 from rfl,BitVec.add_zero])
    (pointer_valid layout (slot_succ ok)).1
    (by rw [id,addr_small (by omega),Nat.mod_eq_of_lt small])
  have pa : a.pc = 0x4edc := by
    change s.pc + 4#64 = _;rw [h.pc];rfl
  let b := b4edcRun.res.toState a
  have sb : Steps signImage a 4 4 b := symRun_sound b4edcRun b4edc_at a pa (by trivial)
  have rb : RegsPreserved temporary a b := SymState.regsPreserved rfl a _
  have pb : b.getReg .x15 = addr (Memory.link .pairs (n+1) .low) := by
    change s.getReg .x10 + ((s.getReg .x11 <<< 3) - (s.getReg .x11 <<< 1)) = _
    rw [h.links,id,link_base]
  obtain ⟨c,sc,pc,_,rc,mc⟩ := Image.pair_link layout hi (s := b) rfl pb
  have adr : c.getReg .x14 + c.getReg .x16 = addr (Table.keyAt .pairs (n+1)) := by
    rw [rc .x14 (by decide),rc .x16 (by decide)]
    change s.getReg .x14 + (s.getReg .x11 <<< 3) = _
    rw [base,id,pair_ptr]
  have ob : b4efcRun.res.obligs c := by
    simp only [Result.obligs,b4efcRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      BitVec.add_zero,adr]
    exact (layout.key hi).1.valid
  let u := b4efcRun.res.toState c
  have su : Steps signImage c 6 6 u := symRun_sound b4efcRun b4efc_at c pc ob
  have ru : RegsPreserved temporary c u := SymState.regsPreserved rfl c _
  refine ⟨u,((sa.trans sb).trans sc).trans su,
    ⟨rfl,(rc .x2 (by decide)).trans h.rsp,(rc .x10 (by decide)).trans h.links,
      ?_,(rc .x12 (by decide)).trans h.depth⟩,rfl,(rc .x11 (by decide)).trans id,?_,?_⟩
  · change c.getReg .x8 + (-280#64) = _
    rw [rc .x8 (by decide)]
    exact (congrArg (· + (-280#64)) h.fp).trans (pathAddr room)
  · intro x hx
    have ne : x ≠ .x17 := fun eq => hx (eq ▸ (by decide : Reg.x17 ∈ temporary))
    exact (ru x hx).trans ((rc x ne).trans (rb x hx))
  · funext z
    have input : c.getReg .x13 = addr k := (rc _ (by decide)).trans key
    change (if z = (c.getReg .x14 + c.getReg .x16) + 0#64 then c.getReg .x13 else c.getMem z) = _
    rw [BitVec.add_zero,adr,input,writeW_val,writeW_congr mc];rfl

theorem installSeen {s : MachineState} {t b n sp k count : ℕ} {p : Slot}
    (h : Null s (.seen t b) n sp k count p) (layout : Layout (.seen t b) (n+1))
    (ok : SlotOK n p) (room : Room sp) : Installed s (.seen t b) n sp k count p 15 := by
  let d := Table.seen t b
  obtain ⟨base,ptr⟩ := h.args
  have hi : Index (n+1) (n+1) := ⟨by omega,le_rfl⟩
  have small : n+1 < 2^16 := by have := layout.1;omega
  have input : s.getReg .x11 = addr (b+n) := h.input
  let a := b5048Run.res.toState s
  have sa : Steps signImage s 3 3 a := symRun_sound b5048Run b5048_at s h.pc (by trivial)
  have ra : RegsPreserved temporary s a := SymState.regsPreserved rfl s _
  have ax : a.getReg .x11 = addr (n+1) := by
    change ((s.getReg .x11).truncate 32 - (s.getReg .x13).truncate 32).signExtend 64 = _
    obtain ⟨_,_,_,hb,cap⟩ := layout
    rw [input,base,seenLocal hb (by omega)]
  have ay : a.getReg .x9 = addr (n+1) := by
    change masked (a.getReg .x11) = _
    rw [ax,masked_id small]
  let v := (writeH a (pointer d p) (n+1)).setPC (a.pc+4#64)
  have sv : Steps signImage a 1 1 v := Image.store (b5054_fetch a rfl)
    (by change s.getReg .x14 + 0#64 = _;rw [ptr,BitVec.add_zero])
    (pointer_valid layout (slot_succ ok)).1
    (by rw [ax,addr_small (by omega),Nat.mod_eq_of_lt small])
  let w := b5058Run.res.toState v
  have sw : Steps signImage v 4 4 w := symRun_sound b5058Run b5058_at v rfl (by trivial)
  have rw' : RegsPreserved temporary v w := SymState.regsPreserved rfl v _
  have pw : w.getReg .x13 = addr (Memory.link d (n+1) .low) := by
    change s.getReg .x10 + ((a.getReg .x9 <<< 3) - (a.getReg .x9 <<< 1)) = _
    rw [h.links,ay,link_base]
  obtain ⟨c,sc,pc,_,rc,mc⟩ := Image.seen_link layout hi (s := w) rfl pw
  let u := b5078Run.res.toState c
  have su : Steps signImage c 3 3 u := symRun_sound b5078Run b5078_at c pc (by trivial)
  have ru : RegsPreserved temporary c u := SymState.regsPreserved rfl c _
  refine ⟨u,(((sa.trans sv).trans sw).trans sc).trans su,
    ⟨rfl,(rc .x2 (by decide)).trans h.rsp,(rc .x10 (by decide)).trans h.links,
      ?_,(rc .x12 (by decide)).trans h.depth⟩,rfl,(rc .x9 (by decide)).trans ay,?_,mc⟩
  · change c.getReg .x8 + (-280#64) = _
    rw [rc .x8 (by decide)]
    exact (congrArg (· + (-280#64)) h.fp).trans (pathAddr room)
  · intro x hx
    have ne : x ≠ .x11 := fun eq => hx (eq ▸ (by decide : Reg.x11 ∈ temporary))
    exact (ru x hx).trans ((rc x ne).trans ((rw' x hx).trans (ra x hx)))

theorem install {s : MachineState} {d : Table} {n sp k count : ℕ} {p : Slot}
    (h : Null s d n sp k count p) (layout : Layout d (n+1))
    (ok : SlotOK n p) (room : Room sp) : Installed s d n sp k count p 15 := by
  cases d with
  | pairs => exact installPair h layout ok room
  | seen t b => exact installSeen h layout ok room

def resultReg : Table → Reg
  | .pairs => .x15
  | .seen _ _ => .x9

def returnPC : Table → Word
  | .pairs => 0x4f18
  | .seen _ _ => 0x5084

structure Exit (s : MachineState) (d : Table) (sp owner : ℕ) : Prop where
  pc : s.pc = returnPC d
  rsp : s.getReg .x2 = addr (sp-288)
  id : s.getReg (resultReg d) = addr owner

theorem after_balance {s : MachineState} {d : Table} {sp id : ℕ}
    (pc : s.pc = afterCall d) (rsp : s.getReg .x2 = addr (sp-288))
    (owner : s.getReg .x9 = addr id) :
    ∃ f, Readonly s f temporary 1 ∧ Exit f d sp id := by
  cases d with
  | pairs =>
    have st := symRun_sound b4f14Run b4f14_at s pc (by trivial)
    exact ⟨_,.pure st rfl (SymState.regsPreserved rfl s _),⟨rfl,rsp,owner⟩⟩
  | seen t b =>
    exact ⟨s,⟨⟨0,Steps.refl _,by decide⟩,rfl,RegsPreserved.refl _ _⟩,⟨pc,rsp,owner⟩⟩

def outcome (s : MachineState) (d : Table) (n sp : ℕ) (u : Links.Run) (budget : ℕ) :=
  ∃ f c, Steps signImage s c c f ∧ c ≤ budget ∧ Exit f d sp u.owner ∧
    Realizes f d (n+1) u.result ∧ RegsPreserved temporary s f ∧ Changes d (n+1) sp (sp-24) s f

theorem outcome.pre {s v : MachineState} {d : Table} {n sp k lim cost : ℕ} {u : Links.Run}
    (st : Steps signImage s k k v) (pres : RegsPreserved temporary s v)
    (mem : Changes d (n+1) sp (sp-24) s v) (le : k + cost ≤ lim)
    (out : outcome v d n sp u cost) : outcome s d n sp u lim := by
  obtain ⟨f,c,run,cc,ex,rep,keep,edits⟩ := out
  exact ⟨f,_,st.trans run,by omega,ex,rep,
    fun x hx => (keep x hx).trans (pres x hx),mem.trans edits⟩

/-- Machine insertion from the null-link branch until the dictionary
epilogue. Both dictionaries initialize the fresh link in 15 cycles.
The pair dictionary needs one additional move after the call. -/
theorem null_insert {s : MachineState} {d : Table} {n sp k : ℕ}
    {t : Tree} {m : Links.Array} (ht : Valid n t) (st : Stored m t)
    (room : Room sp) (small : keyOK d k) (miss : lookup t k = none)
    (rep : Realizes s d (n+1) (root t,m))
    (seen : ∀ a b, d = .seen a b → (m (n+1)).key = k)
    (cur : Null s d n sp k (Walk.moves t k).length (last .initial (Walk.moves t k)))
    (stack : Walk.Stack s d sp 0 (Links.stack (Walk.moves t k))) :
    let u := Links.run 32 m (root t) ⟨k,n+1⟩
    outcome s d n sp u (148 + 34*height t) := by
  let e : Entry := ⟨k,n+1⟩
  have hn : n < 15718 := rep.layout.1
  have cert := dictionary st ht hn k
  have own : (Links.run 32 m (root t) e).owner = n+1 := by
    rw [cert.matchesRun.owner,chosen,miss];rfl
  have ok := (replay_root (e := e) ht st rfl hn miss).1
  obtain ⟨u,su,entry,ret9,id9,pres,mem⟩ := install cur rep.layout ok room
  obtain ⟨data,edits⟩ := planted (sp := sp) (top := sp-304) rep ok small seen
  have writes := edits.trans (Changes.same mem)
  have cap : (Links.stack (Walk.moves t k)).length ≤ 32 := by
    rw [stack_size,Walk.moves,List.length_map]
    have := ht.max_height hn.le
    have := path_le t k
    omega
  have path := writes.path rep.layout room cap stack
  obtain ⟨v,c,sv,_,bound,pv,out,_,_,pr,es⟩ := rebalance_call (e := e)
    ht st rfl hn miss room (data.congr mem) path entry
  rw [ret9,show afterCall d &&& ~~~1#64 = afterCall d from by cases d <;> simp only [afterCall] <;> decide] at pv
  obtain ⟨f,sf,ex⟩ := after_balance pv ((pr .x2 (by decide)).trans entry.rsp)
    ((pr .x9 (by decide)).trans id9)
  obtain ⟨w,run,le⟩ := sf.steps
  have changes := (writes.weaken (show sp-304 ≤ sp-24 by omega)).trans (Changes.repaired es room)
  have tmp : RegsPreserved temporary u v := pr.mono (by simp [temporary,changed])
  refine ⟨f,_,(su.trans sv).trans run,by omega,?_,out.congr sf.mem,
    fun x hx => (sf.pres x hx).trans ((tmp x hx).trans (pres x hx)),
    changes.trans (.same sf.mem)⟩
  rw [own]
  exact ex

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

def b4e80Code : List (BitVec 32) := [
  0x04078a63#32]
shrincs_block b4e80Run := symRun {noAlias := true} b4e80Code 0x4e80#64 1
theorem b4e80_at : CodeAt signImage 0x4e80#64 b4e80Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4e84Code : List (BitVec 32) := [
  0x00942837#32, 0x89080813#32, 0xee840893#32]
shrincs_block b4e84Run := symRun {noAlias := true} b4e84Code 0x4e84#64 3
theorem b4e84_at : CodeAt signImage 0x4e84#64 b4e84Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4ed4Code : List (BitVec 32) := [
  0x89080813#32]
shrincs_block b4ed4Run := symRun {noAlias := true} b4ed4Code 0x4ed4#64 1
theorem b4ed4_at : CodeAt signImage 0x4ed4#64 b4ed4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4f98Code : List (BitVec 32) := [
  0x0a048663#32]
shrincs_block b4f98Run := symRun {noAlias := true} b4f98Code 0x4f98#64 1
theorem b4f98_at : CodeAt signImage 0x4f98#64 b4f98Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4f9cCode : List (BitVec 32) := [
  0x02059613#32, 0x01d65793#32, 0x01b65613#32, 0x40f60633#32,
  0x003237b7#32, 0xd9078793#32, 0x00c78633#32, 0x00063803#32,
  0x00863883#32, 0x00000613#32, 0xee840293#32, 0x0340006f#32]
shrincs_block b4f9cRun := symRun {noAlias := true} b4f9cCode 0x4f9c#64 12
theorem b4f9c_at : CodeAt signImage 0x4f9c#64 b4f9cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b5044Code : List (BitVec 32) := [
  0x00000613#32]
shrincs_block b5044Run := symRun {noAlias := true} b5044Code 0x5044#64 1
theorem b5044_at : CodeAt signImage 0x5044#64 b5044Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def firstPC : Table → Word
  | .pairs => 0x4e4c
  | .seen _ _ => 0x4f34

def beginPC : Table → Word
  | .pairs => 0x4e60
  | .seen _ _ => 0x4f48

def sourceArg : Table → ℕ → ℕ
  | .pairs,k => k
  | .seen t _,_ => t

def basis (s : MachineState) : Table → Prop
  | .pairs => True
  | .seen t b => s.getMem (addr (treeAt t 5)) = addr b

def startCost : Table → ℕ
  | .pairs => 12
  | .seen _ _ => 33

structure Begin (s : MachineState) (d : Table) (n sp k : ℕ) : Prop where
  pc : s.pc = beginPC d
  rsp : s.getReg .x2 = addr (sp-288)
  fp : s.getReg .x8 = addr sp
  arg : s.getReg .x10 = addr (sourceArg d k)
  input : s.getReg .x11 = addr (source d n)
  basis : Unwind.basis s d

def AtRoot (s : MachineState) (d : Table) (n sp k j : ℕ) :=
  if j = 0 then Null s d n sp k 0 .initial
  else s.pc = startPC d j ∧ Cursor d sp k 0 .initial j s ∧
    s.getReg .x11 = addr (source d n)

def Started (s : MachineState) (d : Table) (n sp k j : ℕ) :=
  ∃ u, Readonly s u temporary (startCost d) ∧ AtRoot u d n sp k j

theorem same_end {s u v : MachineState} {a b c : ℕ}
    (h : Steps signImage s a b u) (g : Steps signImage s a c v) : u = v := by
  induction h generalizing c with
  | refl => cases g;rfl
  | @step s t u i a b hf he tail ih =>
    cases g with
    | @step _ t' _ i' _ _ hf' he' rest =>
      rw [hf] at hf'
      cases Option.some.inj hf'
      rw [he] at he'
      cases Option.some.inj he'
      exact ih rest

theorem pair_begin {s : MachineState} {n sp k j : ℕ}
    (h : Begin s .pairs n sp k) (room : Room sp)
    (root : half s (Table.rootAt .pairs) = j) :
    Started s .pairs n sp k j := by
  let a := Image.pairEnterRun.res.toState s
  have sa : Readonly s a temporary 8 := .pure
    (symRun_sound Image.pairEnterRun Image.pairEnter_at s h.pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have aj : a.getReg .x15 = addr j := by
    change (s.getHalfword 9705616).zeroExtend 64 = _
    rw [← root]
    simp only [BitVec.toNat_eq,BitVec.zeroExtend,BitVec.toNat_setWidth,half,addr,BitVec.toNat_ofNat]
    rfl
  let b := b4e80Run.res.toState a
  have sb : Readonly a b temporary 1 :=
    .pure (symRun_sound b4e80Run b4e80_at a rfl (by trivial)) rfl (SymState.regsPreserved rfl a _)
  have pb : b.pc = if j = 0 then 0x4ed4 else 0x4e84 := by
    change (if a.getReg .x15 == 0#64 then 0x4ed4 else 0x4e84) = _
    rw [aj,← root]
    simp only [beq_iff_eq,half_zero]
  have ab : Readonly s b temporary 9 := sa.join sb le_rfl (by simp) (by simp)
  by_cases zero : j = 0
  · rw [if_pos zero] at pb
    let c := b4ed4Run.res.toState b
    have sc : Readonly b c temporary 1 := .pure
      (symRun_sound b4ed4Run b4ed4_at b pb (by trivial)) rfl (SymState.regsPreserved rfl b _)
    refine ⟨c,ab.join sc (by decide) (by simp) (by simp),?_⟩
    rw [AtRoot,if_pos zero]
    refine ⟨rfl,h.rsp,h.fp,rfl,h.input,rfl,⟨h.arg,rfl,?_⟩⟩
    change (0x942000#64 + (-1904#64)) = addr (Table.rootAt .pairs)
    decide
  · rw [if_neg zero] at pb
    let c := b4e84Run.res.toState b
    have sc : Readonly b c temporary 3 := .pure
      (symRun_sound b4e84Run b4e84_at b pb (by trivial)) rfl (SymState.regsPreserved rfl b _)
    refine ⟨c,ab.join sc le_rfl (by simp) (by simp),?_⟩
    rw [AtRoot,if_neg zero,startPC,if_neg zero]
    exact ⟨rfl,⟨rfl,rfl,h.arg,rfl,aj,rfl,(congrArg (· + (-280#64)) h.fp).trans (pathAddr room)⟩,h.input⟩

/-- The pre-existing seen initializer also preserves the caller's
frame registers. Determinism identifies its state with the one reached
by the register-preservation certificates below. -/
theorem seen_prefix {s : MachineState} {t b n sp k : ℕ}
    (h : Begin s (.seen t b) n sp k) (hd : Layout (.seen t b) (n+1)) :
    let d := Table.seen t b
    ∃ u, Readonly s u temporary 20 ∧ u.pc = 0x4f98 ∧
      u.getReg .x10 = addr d.links ∧ u.getReg .x13 = addr (b-1) ∧
      u.getReg .x14 = addr d.rootAt ∧ u.getReg .x9 = addr (half s d.rootAt) ∧
      u.getReg .x11 = addr (b+n) := by
  have hx : s.getReg .x10 = addr t := h.arg
  have bound : b < 160000 := by have := hd.2.2.2.2;omega
  obtain ⟨u,st,pc,links,low,head,root,id,mem⟩ := Image.seen_start h.pc hd bound hx h.basis
  have ok := (tree_valid hd.2.2.1 (f := 5) (by decide)).1
  have index : (addr t <<< 7) - (addr t <<< 4) = addr (112*t) := by
    simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,addr,
      BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have entry : addr (112*t) + 2531744#64 = addr (treeAt t 5) := by
    change addr (112*t) + addr 2531744 = _
    rw [plus,show 112*t + 2531744 = treeAt t 5 by unfold treeAt;omega]
  have ob : Image.seenPreRun.res.obligs s := by
    simp only [Result.obligs,Image.seenPreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hx]
    change ((addr t <<< 7) - (addr t <<< 4)).toNat % 8 = 0 ∧
      accessValid (((addr t <<< 7) - (addr t <<< 4)) + 2531744#64) 4 = true
    rw [index,entry]
    refine ⟨?_,accessValid_of_nat _ _ ?_ ?_⟩
    · rw [addr,BitVec.toNat_ofNat];omega
    · rw [ok.nat];unfold MEMORY_BYTES;have := ok.space;omega
    · rw [ok.nat];have := ok.mod;omega
  let a := Image.seenPreRun.res.toState s
  have sa : Steps signImage s 14 14 a :=
    symRun_sound Image.seenPreRun Image.seenPre_at s h.pc ob
  have ptr : a.getReg .x14 = addr (Table.rootAt (.seen t b)) := by
    change (s.getReg .x10 <<< 1) + 3286416#64 = _
    rw [hx,add_comm,addr,BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 1 = BitVec.ofNat 64 2 from rfl,BitVec.ofNat_mul_ofNat,Nat.mul_comm t 2]
    exact (BitVec.ofNat_add 3286416 (2*t)).symm
  let v := (a.setReg .x9 (addr (half a (Table.rootAt (.seen t b))))).setPC 0x4f84
  have sv : Steps signImage a 1 1 v :=
    Image.load (Image.seenRoot_fetch a rfl) ptr hd.root.1
  let w := Image.seenPostRun.res.toState v
  have sw : Steps signImage v 5 5 w :=
    symRun_sound Image.seenPostRun Image.seenPost_at v rfl (by trivial)
  have ra : RegsPreserved temporary s a := SymState.regsPreserved rfl s _
  have rw' : RegsPreserved temporary v w := SymState.regsPreserved rfl v _
  refine ⟨u,⟨⟨20,st,le_rfl⟩,mem,?_⟩,pc,links,low,head,root,id.trans h.input⟩
  rw [same_end st ((sa.trans sv).trans sw)]
  intro x hx
  have ne : Reg.x9 ≠ x := fun eq => hx (eq ▸ (by decide : Reg.x9 ∈ temporary))
  rw [rw' _ hx]
  change (a.setReg .x9 _).getReg x = _
  rw [MachineState.getReg_setReg_ne _ _ _ _ ne,ra _ hx]

def payloadOffset (x : Word) := ((x <<< 32 >>> 27) - (x <<< 32 >>> 29))

theorem payload_addr {t b n : ℕ} (h : Layout (.seen t b) (n+1)) :
    payloadOffset (addr (b+n)) + 3288464#64 = addr (Table.keyAt (.seen t b) (n+1)) ∧
    payloadOffset (addr (b+n)) + 3288472#64 = addr (Table.keyAt (.seen t b) (n+1)+8) := by
  have hi : Index (n+1) (n+1) := ⟨by omega,le_rfl⟩
  have hb := h.2.2.2.1
  have eq := seen_ptr h hi
  rw [keyAddr,masked_id (by have := h.1;omega),plus,show b-1+(n+1) = b+n by omega,
    add_comm] at eq
  refine ⟨eq,?_⟩
  rw [← plus (Table.keyAt (.seen t b) (n+1)) 8,← eq]
  rw [BitVec.add_assoc];rfl

theorem seen_begin {s : MachineState} {n sp k j t base : ℕ}
    (h : Begin s (.seen t base) n sp k) (room : Room sp)
    (root : half s (Table.rootAt (.seen t base)) = j)
    (layout : Layout (.seen t base) (n+1)) (payload : key s (.seen t base) (n+1) = k) :
    Started s (.seen t base) n sp k j := by
  obtain ⟨a,sa,pa,links,low,head,root9,id⟩ := seen_prefix h layout
  rw [root] at root9
  let b := b4f98Run.res.toState a
  have sb : Readonly a b temporary 1 :=
    .pure (symRun_sound b4f98Run b4f98_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
  have pb : b.pc = if j = 0 then 0x5044 else 0x4f9c := by
    change (if a.getReg .x9 == 0#64 then 0x5044 else 0x4f9c) = _
    rw [root9,← root]
    simp only [beq_iff_eq,half_zero]
  have ab : Readonly s b temporary 21 := sa.join sb le_rfl (by simp) (by simp)
  have fp := (sa.pres .x8 (by decide)).trans h.fp
  by_cases zero : j = 0
  · rw [if_pos zero] at pb
    let c := b5044Run.res.toState b
    have sc : Readonly b c temporary 1 := .pure
      (symRun_sound b5044Run b5044_at b pb (by trivial)) rfl (SymState.regsPreserved rfl b _)
    refine ⟨c,ab.join sc (by simp [startCost]) (by simp) (by simp),?_⟩
    rw [AtRoot,if_pos zero]
    exact ⟨rfl,(sa.pres _ (by decide)).trans h.rsp,fp,links,id,rfl,low,head⟩
  · rw [if_neg zero] at pb
    have hi : Index (n+1) (n+1) := ⟨by omega,le_rfl⟩
    obtain ⟨lo,up⟩ := payload_addr layout
    have ob : b4f9cRun.res.obligs b := by
      simp only [Result.obligs,b4f9cRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
      change accessValid (payloadOffset (a.getReg .x11)+3288472#64) 8 = true ∧
        accessValid (payloadOffset (a.getReg .x11)+3288464#64) 8 = true
      rw [id,lo,up]
      exact ⟨(layout.hiKey hi).1.valid,(layout.key hi).1.valid⟩
    let c := b4f9cRun.res.toState b
    have sc : Readonly b c temporary 12 := .pure
      (symRun_sound b4f9cRun b4f9c_at b pb ob) rfl (SymState.regsPreserved rfl b _)
    refine ⟨c,ab.join sc le_rfl (by simp) (by simp),?_⟩
    rw [AtRoot,if_neg zero,startPC,if_neg zero]
    refine ⟨rfl,⟨links,rfl,(congrArg (· + (-280#64)) fp).trans (pathAddr room),
      root9,low,head,rfl,?_⟩,id⟩
    change (a.getMem (payloadOffset (a.getReg .x11)+3288464#64)).toNat +
      (a.getMem (payloadOffset (a.getReg .x11)+3288472#64)).toNat * 2^64 = k
    rw [id,lo,up];unfold MachineState.getMem;rw [sa.mem];exact payload

theorem begin_search {s : MachineState} {d : Table} {n sp k j : ℕ}
    (h : Begin s d n sp k) (room : Room sp)
    (root : half s d.rootAt = j) (layout : Layout d (n+1))
    (seen : ∀ a b, d = .seen a b → key s d (n+1) = k) :
    Started s d n sp k j := by
  cases d with
  | pairs => exact pair_begin h room root
  | seen t base => exact seen_begin h room root layout (seen _ _ rfl)

theorem saved_changes {s u : MachineState} {d : Table} {n sp : ℕ} {xs : List Slot}
    (h : Walk.Saved s u d sp 0 xs) (room : Room sp) (cap : xs.length ≤ 32) :
    Changes d n sp (sp-24) s u := by
  apply Changes.stack
  intro q away
  have := room.extra
  exact h.rest q (by unfold pathAt;omega)

theorem hit_exit {s : MachineState} {d : Table} {sp k count j : ℕ} {p : Slot}
    (pc : s.pc = endPC d j) (cur : Cursor d sp k count p j s)
    (rsp : s.getReg .x2 = addr (sp-288)) (ne : j ≠ 0) : Exit s d sp j := by
  cases d with
  | pairs =>
    rw [endPC,if_neg ne] at pc
    exact ⟨pc,rsp,cur.2.2.2.2.1⟩
  | seen _ _ =>
    rw [endPC,if_neg ne] at pc
    exact ⟨pc,rsp,cur.2.2.2.1⟩

theorem null_jump {s : MachineState} {d : Table} {n sp k count : ℕ} {p : Slot}
    (pc : s.pc = endPC d 0) (cur : Cursor d sp k count p 0 s)
    (rsp : s.getReg .x2 = addr (sp-288)) (fp : s.getReg .x8 = addr sp)
    (input : s.getReg .x11 = addr (source d n)) :
    ∃ u, Readonly s u temporary 1 ∧ Null u d n sp k count p := by
  cases d with
  | pairs =>
    obtain ⟨hb,hi,hk,ha,_,hp,_⟩ := cur
    have st := symRun_sound b4ed0Run b4ed0_at s pc (by trivial)
    exact ⟨_,.pure st rfl (SymState.regsPreserved rfl s _),
      ⟨rfl,rsp,fp,hb,input,hi,hk,ha,hp⟩⟩
  | seen _ _ =>
    obtain ⟨hb,hi,_,_,ha,hp,_⟩ := cur
    exact ⟨s,⟨⟨0,Steps.refl _,by decide⟩,rfl,RegsPreserved.refl _ _⟩,
      ⟨pc,rsp,fp,hb,input,hi,ha,hp⟩⟩

theorem search_rep {s : MachineState} {d : Table} {n : ℕ} {m : Links.Array} {t : Tree}
    (h : Realizes s d (n+1) (root t,m)) (v : Valid n t) (st : Stored m t) : Rep s d n t :=
  ⟨h.layout.shrink (by omega),v,h.head,h.maps.stored st (v.weaken (by omega))⟩

theorem allow_temp {s u : MachineState} {d : Table}
    (h : RegsPreserved (Walk.changed d) s u) : RegsPreserved temporary s u :=
  h.mono (by cases d <;> simp [Walk.changed,temporary])

def charge (d : Table) (t : Tree) (k : ℕ) :=
  startCost d + per d * height t +
    if lookup t k = none then 149 + 34*height t else 0

theorem evaluate {s : MachineState} {d : Table} {n sp k : ℕ}
    {t : Tree} {m : Links.Array} (ht : Valid n t) (st : Stored m t)
    (room : Room sp) (small : keyOK d k)
    (rep : Realizes s d (n+1) (root t,m))
    (seen : ∀ a b, d = .seen a b → (m (n+1)).key = k)
    (args : Begin s d n sp k) :
    outcome s d n sp (Links.run 32 m (root t) ⟨k,n+1⟩) (charge d t k) := by
  let e : Entry := ⟨k,n+1⟩
  have hn : n < 15718 := rep.layout.1
  have heightBound := ht.max_height hn.le
  have cert := dictionary st ht hn k
  have payload : ∀ a b, d = .seen a b → key s d (n+1) = k := by
    intro a b eq
    exact (congrArg Cell.key (rep.maps _ ⟨by omega,le_rfl⟩)).trans (seen a b eq)
  obtain ⟨u,su,cur⟩ := begin_search args room rep.head rep.layout payload
  have data := rep.congr su.mem
  obtain ⟨c,steps,le⟩ := su.steps
  have edits : Changes d (n+1) sp (sp-24) s u := .same su.mem
  by_cases empty : root t = 0
  · rw [AtRoot,if_pos empty] at cur
    have no : t = nil := by
      cases t with
      | nil => rfl
      | node l a r => exact False.elim (Nat.ne_of_gt ht.children.2.2.1 empty)
    subst t
    have miss : lookup nil k = none := rfl
    have stack : Walk.Stack u d sp 0 (Links.stack (Walk.moves nil k)) := by
      intro j x hx
      change ([] : List Slot)[j]? = some x at hx
      simp at hx
    have post := null_insert ht st room small miss data seen cur stack
    exact outcome.pre steps su.pres edits (by rw [charge,if_pos miss];omega) post
  rw [AtRoot,if_neg empty] at cur
  obtain ⟨pc,regs,input⟩ := cur
  obtain ⟨v,w,sv,limit,pv,rg,pr,save⟩ :=
    descent (search_rep data ht st) room.toPathFrame small pc regs
  have walkCost := limit.trans (cost_le t d k)
  have cap : (pushed .initial (Walk.moves t k)).length ≤ 32 := by
    rw [pushed_len,Walk.moves,List.length_map]
    have := path_le t k;omega
  have rep' := data.stable (fun q _ hi => save.body room.toPathFrame q (by omega))
  have change := edits.trans (saved_changes save room cap)
  have keep := allow_temp pr
  have pres : RegsPreserved temporary s v := fun x hx => (keep x hx).trans (su.pres x hx)
  have rsp := (pres .x2 (by decide)).trans args.rsp
  have fp := (pres .x8 (by decide)).trans args.fp
  have x11 := (pr .x11 (by cases d <;> simp [Walk.changed])).trans input
  rw [zero_add] at rg
  cases old : lookup t k with
  | some a =>
    have id : root (seek t k).here = a.id := by
      unfold lookup at old
      cases found : (seek t k).here with
      | nil => rw [found,top] at old;cases old
      | node l b r => rw [found,top] at old;cases old;rfl
    rw [id] at pv rg
    have positive := (ht.ids a ((lookup_iff ht.ordered _ _).mp old).1).1
    obtain ⟨owner,out,_⟩ := cert.matchesRun.hit st old
    refine ⟨v,_,steps.trans sv,?_,?_,?_,pres,change⟩
    · rw [charge,old,if_neg (by simp : ¬ some a = none)];omega
    · rw [owner];exact hit_exit pv rg rsp (Nat.ne_of_gt positive)
    · rw [out];exact rep'
  | none =>
    have id : root (seek t k).here = 0 := by
      unfold lookup at old
      cases found : (seek t k).here with
      | nil => rfl
      | node l b r => rw [found,top] at old;cases old
    rw [id] at pv rg
    obtain ⟨a,sa,node⟩ := null_jump pv rg rsp fp x11
    obtain ⟨x,sx,hx⟩ := sa.steps
    have stack : Walk.Stack a d sp 0 (Links.stack (Walk.moves t k)) := by
      intro j y hj
      unfold MachineState.getMem;rw [sa.mem]
      exact save.stack j y hj
    have post := null_insert ht st room small old (rep'.congr sa.mem) seen node stack
    exact outcome.pre ((steps.trans sv).trans sx)
      (fun x hx => (sa.pres x hx).trans (pres x hx)) (change.trans (.same sa.mem))
      (by rw [charge,if_pos old];omega) post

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

def b4e4cCode : List (BitVec 32) := [
  0xee010113#32, 0x10113c23#32, 0x10813823#32, 0x10913423#32,
  0x12010413#32]
shrincs_block b4e4cRun := symRun {noAlias := true} b4e4cCode 0x4e4c#64 5
theorem b4e4c_at : CodeAt signImage 0x4e4c#64 b4e4cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4f34Code : List (BitVec 32) := [
  0xee010113#32, 0x10113c23#32, 0x10813823#32, 0x10913423#32,
  0x12010413#32]
shrincs_block b4f34Run := symRun {noAlias := true} b4f34Code 0x4f34#64 5
theorem b4f34_at : CodeAt signImage 0x4f34#64 b4f34Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4f18Code : List (BitVec 32) := [
  0x03079513#32, 0x03055513#32, 0x11813083#32, 0x11013403#32,
  0x10813483#32, 0x12010113#32, 0x00008067#32]
shrincs_block b4f18Run := symRun {noAlias := true} b4f18Code 0x4f18#64 7
theorem b4f18_at : CodeAt signImage 0x4f18#64 b4f18Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b5084Code : List (BitVec 32) := [
  0x03049513#32, 0x03055513#32, 0x11813083#32, 0x11013403#32,
  0x10813483#32, 0x12010113#32, 0x00008067#32]
shrincs_block b5084Run := symRun {noAlias := true} b5084Code 0x5084#64 7
theorem b5084_at : CodeAt signImage 0x5084#64 b5084Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## ABI of the two dictionary routines -/

def saveOuter (s : MachineState) (sp : ℕ) :=
  ((s.setMem (addr (sp-8)) (s.getReg .x1)).setMem (addr (sp-16)) (s.getReg .x8)).setMem
    (addr (sp-24)) (s.getReg .x9)

theorem outer_eq (s : MachineState) (sp : ℕ) (q : Word) :
    (saveOuter s sp).getMem q =
      if q = addr (sp-24) then s.getReg .x9 else
      if q = addr (sp-16) then s.getReg .x8 else
      if q = addr (sp-8) then s.getReg .x1 else s.getMem q := by
  rw [mem_store,mem_store,mem_store];rfl

theorem outer_frame {s u : MachineState} {sp : ℕ} (room : Room sp)
    (m : u.mem = (saveOuter s sp).mem) (q : Word)
    (away : q.toNat < sp-304 ∨ sp ≤ q.toNat) : u.getMem q = s.getMem q := by
  have lo := room.extra
  have small (i : ℕ) (hi : i ≤ 24) (pos : 8 ≤ i) (md : i%8 = 0) : q ≠ addr (sp-i) := by
    rw [ne_eq,BitVec.toNat_eq,(room.word md pos (by omega)).nat];omega
  have eq : u.getMem q = (saveOuter s sp).getMem q := by unfold MachineState.getMem;rw [m]
  rw [eq,outer_eq,if_neg (small 24 (by decide) (by decide) (by decide)),
    if_neg (small 16 (by decide) (by decide) (by decide)),
    if_neg (small 8 (by decide) (by decide) (by decide))]

structure SavedRegs (s u : MachineState) (sp : ℕ) : Prop where
  ret : u.getMem (addr (sp-8)) = s.getReg .x1
  fp : u.getMem (addr (sp-16)) = s.getReg .x8
  id : u.getMem (addr (sp-24)) = s.getReg .x9

theorem saves {s u : MachineState} {sp : ℕ} (room : Room sp)
    (m : u.mem = (saveOuter s sp).mem) : SavedRegs s u sp := by
  have a := (room.word (k := 8) (by decide) (by decide) (by decide)).nat
  have b := (room.word (k := 16) (by decide) (by decide) (by decide)).nat
  have c := (room.word (k := 24) (by decide) (by decide) (by decide)).nat
  have := room.extra
  have eq (q : Word) : u.getMem q = (saveOuter s sp).getMem q := by
    unfold MachineState.getMem;rw [m]
  constructor
  · rw [eq,outer_eq,if_neg (by rw [BitVec.toNat_eq,a,c];omega),
      if_neg (by rw [BitVec.toNat_eq,a,b];omega),if_pos rfl]
  · rw [eq,outer_eq,if_neg (by rw [BitVec.toNat_eq,b,c];omega),if_pos rfl]
  · rw [eq,outer_eq,if_pos rfl]

theorem SavedRegs.transfer {s u v : MachineState} {d : Table} {n sp : ℕ}
    (h : SavedRegs s u sp) (hd : Layout d n) (room : Room sp)
    (m : Changes d n sp (sp-24) u v) : SavedRegs s v sp := by
  have eq (i : ℕ) (hi : i ≤ 24) (pos : 8 ≤ i) (md : i%8 = 0) :
      v.getMem (addr (sp-i)) = u.getMem (addr (sp-i)) := by
    have hn := (room.word md pos (by omega)).nat
    have lo := room.extra
    exact m.word hd _ (.inr (by omega)) (.inr (by omega))
  exact ⟨(eq 8 (by decide) (by decide) (by decide)).trans h.ret,
    (eq 16 (by decide) (by decide) (by decide)).trans h.fp,
    (eq 24 (by decide) (by decide) (by decide)).trans h.id⟩

theorem enter {s : MachineState} {d : Table} {sp : ℕ} (room : Room sp)
    (pc : s.pc = firstPC d) (rsp : s.getReg .x2 = addr sp) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = beginPC d ∧
      u.getReg .x2 = addr (sp-288) ∧ u.getReg .x8 = addr sp ∧
      RegsPreserved [.x2,.x8] s u ∧ u.mem = (saveOuter s sp).mem := by
  have lo := room.extra
  have eq8 : s.getReg .x2 + (-8#64) = addr (sp-8) := by
    rw [rsp];exact minus_offset (a := 0) (b := 8) (by omega) (by decide)
  have eq16 : s.getReg .x2 + (-16#64) = addr (sp-16) := by
    rw [rsp];exact minus_offset (a := 0) (b := 16) (by omega) (by decide)
  have eq24 : s.getReg .x2 + (-24#64) = addr (sp-24) := by
    rw [rsp];exact minus_offset (a := 0) (b := 24) (by omega) (by decide)
  have eq288 : s.getReg .x2 + (-288#64) = addr (sp-288) := by
    rw [rsp];exact minus_offset (a := 0) (b := 288) (by omega) (by decide)
  have ob : b4e4cRun.res.obligs s := by
    simp only [Result.obligs,b4e4cRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    change accessValid (s.getReg .x2 + (-24#64)) 8 = true ∧
      accessValid (s.getReg .x2 + (-16#64)) 8 = true ∧ accessValid (s.getReg .x2 + (-8#64)) 8 = true
    rw [eq8,eq16,eq24]
    exact ⟨(room.word (by decide) (by decide) (by decide)).valid,
      (room.word (by decide) (by decide) (by decide)).valid,
      (room.word (by decide) (by decide) (by decide)).valid⟩
  have mem : (b4e4cRun.res.toState s).mem = (saveOuter s sp).mem := by
    funext q
    change (if q = s.getReg .x2 + (-24#64) then s.getReg .x9 else
        if q = s.getReg .x2 + (-16#64) then s.getReg .x8 else
        if q = s.getReg .x2 + (-8#64) then s.getReg .x1 else s.getMem q) = _
    rw [eq8,eq16,eq24,← outer_eq];rfl
  cases d with
  | pairs =>
    have run := symRun_sound b4e4cRun b4e4c_at s pc ob
    exact ⟨_,run,rfl,eq288,rsp,SymState.regsPreserved rfl s _,mem⟩
  | seen t b =>
    have run := symRun_sound b4f34Run b4f34_at s pc ob
    exact ⟨_,run,rfl,eq288,rsp,SymState.regsPreserved rfl s _,mem⟩

def clobbers : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29]

theorem leave {s u v : MachineState} {d : Table} {sp owner : ℕ}
    (room : Room sp) (rsp : s.getReg .x2 = addr sp)
    (entry : RegsPreserved [.x2,.x8] s u) (body : RegsPreserved temporary u v)
    (state : Exit v d sp owner) (small : owner < 2^16) (saved : SavedRegs s v sp) :
    ∃ f, Steps signImage v 7 7 f ∧ f.pc = s.getReg .x1 &&& ~~~1#64 ∧
      f.getReg .x10 = addr owner ∧ RegsPreserved clobbers s f ∧ f.mem = v.mem := by
  have lo := room.extra
  have a8 : v.getReg .x2 + 280#64 = addr (sp-8) := by
    rw [state.rsp];exact plus_offset (a := 288) (b := 8) (by omega) (by decide)
  have a16 : v.getReg .x2 + 272#64 = addr (sp-16) := by
    rw [state.rsp];exact plus_offset (a := 288) (b := 16) (by omega) (by decide)
  have a24 : v.getReg .x2 + 264#64 = addr (sp-24) := by
    rw [state.rsp];exact plus_offset (a := 288) (b := 24) (by omega) (by decide)
  have ob : b4f18Run.res.obligs v := by
    simp only [Result.obligs,b4f18Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    rw [a8,a16,a24]
    exact ⟨(room.word (by decide) (by decide) (by decide)).valid,
      (room.word (by decide) (by decide) (by decide)).valid,
      (room.word (by decide) (by decide) (by decide)).valid⟩
  have r1 : v.getMem (v.getReg .x2 + 280#64) = s.getReg .x1 := by rw [a8,saved.ret]
  have r8 : v.getMem (v.getReg .x2 + 272#64) = s.getReg .x8 := by rw [a16,saved.fp]
  have r9 : v.getMem (v.getReg .x2 + 264#64) = s.getReg .x9 := by rw [a24,saved.id]
  have r2 : v.getReg .x2 + 288#64 = s.getReg .x2 := by
    rw [state.rsp,rsp];exact plus_offset (a := 288) (b := 0) (by omega) (by decide)
  have tail :
      ∃ f, Steps signImage v 7 7 f ∧ f.pc = v.getMem (v.getReg .x2 + 280#64) &&& ~~~1#64 ∧
        f.getReg .x10 = masked (v.getReg (resultReg d)) ∧
        f.getReg .x1 = s.getReg .x1 ∧ f.getReg .x2 = s.getReg .x2 ∧
        f.getReg .x8 = s.getReg .x8 ∧ f.getReg .x9 = s.getReg .x9 ∧
        RegsPreserved [.x1,.x2,.x8,.x9,.x10] v f ∧ f.mem = v.mem := by
    cases d with
    | pairs =>
      have z := symRun_sound b4f18Run b4f18_at v state.pc ob
      exact ⟨_,z,rfl,rfl,r1,r2,r8,r9,SymState.regsPreserved rfl v _,rfl⟩
    | seen t b =>
      have z := symRun_sound b5084Run b5084_at v state.pc ob
      exact ⟨_,z,rfl,rfl,r1,r2,r8,r9,SymState.regsPreserved rfl v _,rfl⟩
  obtain ⟨f,z,pc,id,f1,f2,f8,f9,pres,mem⟩ := tail
  rw [r1] at pc
  rw [state.id,masked_id small] at id
  refine ⟨f,z,pc,id,?_,mem⟩
  intro x hx
  by_cases saved : x ∈ [.x1,.x2,.x8,.x9]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
    rcases saved with rfl|rfl|rfl|rfl
    · exact f1
    · exact f2
    · exact f8
    · exact f9
  · have ht : x ∉ temporary := by simp [clobbers,temporary] at saved hx ⊢;tauto
    have he : x ∉ [.x2,.x8] := by simp at saved ⊢;tauto
    have hf : x ∉ [.x1,.x2,.x8,.x9,.x10] := by simp [clobbers] at saved hx ⊢;tauto
    exact (pres x hf).trans ((body x ht).trans (entry x he))

/-- Inputs required by lookupPair and remember. For remember, the
global payload of the candidate has been installed before entry. -/
structure Request (s : MachineState) (d : Table) (n sp k : ℕ) (t : Tree) : Prop where
  room : Room sp
  pc : s.pc = firstPC d
  rsp : s.getReg .x2 = addr sp
  arg : s.getReg .x10 = addr (sourceArg d k)
  input : s.getReg .x11 = addr (source d n)
  base : basis s d
  payload : ∀ a b, d = .seen a b → key s d (n+1) = k
  small : keyOK d k
  layout : Layout d (n+1)
  rep : Rep s d n t

/-- Postcondition at return. The abstract result includes every link
field up through the new high-water mark. Existing keys may leave gaps. -/
structure Answer (s f : MachineState) (d : Table) (n sp k : ℕ) (t : Tree)
    (u : Links.Run) : Prop where
  pc : f.pc = s.getReg .x1 &&& ~~~1#64
  id : f.getReg .x10 = addr u.owner
  verified : Verified n (Memory.read s d) t ⟨k,n+1⟩ u
  array : Realizes f d (n+1) u.result
  dictionary : Rep f d (n+1) (insert t ⟨k,n+1⟩).tree
  payload : key f d u.owner = k
  kept : RegsPreserved clobbers s f
  writes : Changes d (n+1) sp sp s f

theorem run_dictionary {s : MachineState} {d : Table} {n sp k : ℕ} {t : Tree}
    (h : Request s d n sp k t) :
    let u := Links.run 32 (Memory.read s d) (root t) ⟨k,n+1⟩
    ∃ f c, Steps signImage s c c f ∧ c ≤ 12 + charge d t k ∧ Answer s f d n sp k t u := by
  obtain ⟨v,sv,pc,ptr,fp,regs,mem⟩ := enter h.room h.pc h.rsp
  have stack := outer_frame h.room mem
  have basisV : basis v d := by
    have base := h.base
    have layout := h.layout
    cases d with
    | pairs => trivial
    | seen a b =>
      have ok := tree_valid layout.2.2.1 (f := 5) (by decide)
      have low := h.room.extra
      rw [basis,stack _ (.inl (by rw [ok.1.nat];omega))]
      exact base
  have start : Begin v d n sp k := ⟨pc,ptr,fp,(regs .x10 (by decide)).trans h.arg,
    (regs .x11 (by decide)).trans h.input,basisV⟩
  have init : Realizes s d (n+1) (root t,Memory.read s d) :=
    ⟨h.layout,h.rep.head,Maps.refl s d (n+1)⟩
  have data : Realizes v d (n+1) (root t,Memory.read s d) :=
    init.stable (fun q _ hi => stack _ (.inl (by have := h.room.extra;omega)))
  have cert := dictionary h.rep.stored h.rep.valid h.layout.1 k
  obtain ⟨w,c,sw,cost,ex,arr,pres,edits⟩ :=
    evaluate h.rep.valid h.rep.stored h.room h.small data h.payload start
  have frame := (saves h.room mem).transfer h.layout h.room edits
  obtain ⟨f,sf,pcf,id,keep,mf⟩ := leave h.room h.rsp regs pres ex cert.owner.2.2.2 frame
  have final := arr.congr mf
  obtain ⟨out,target⟩ := final.publish cert
  have saved : Changes d (n+1) sp sp s v := .stack stack
  exact ⟨f,_,(sv.trans sw).trans sf,by omega,
    ⟨pcf,id,cert,final,out,target,keep,
      saved.trans ((edits.weaken (by omega)).trans (.same mf))⟩⟩

def maxCost : Table → ℕ
  | .pairs => 1123
  | .seen _ _ => 1391

def hitCost : Table → ℕ
  | .pairs => 328
  | .seen _ _ => 596

theorem charge_bound {n : ℕ} {t : Tree} (ht : Valid n t) (hn : n ≤ 15718)
    (d : Table) (k : ℕ) :
    12 + charge d t k ≤ maxCost d ∧
    (lookup t k ≠ none → 12 + charge d t k ≤ hitCost d) := by
  have height := ht.max_height hn
  by_cases miss : lookup t k = none <;> cases d <;>
    simp [charge,per,startCost,maxCost,hitCost,miss] <;> omega

theorem Request.execute {s : MachineState} {d : Table} {n sp k : ℕ} {t : Tree}
    (h : Request s d n sp k t) :
    let u := Links.run 32 (Memory.read s d) (root t) ⟨k,n+1⟩
    ∃ f c, Steps signImage s c c f ∧ c ≤ maxCost d ∧
      (lookup t k ≠ none → c ≤ hitCost d) ∧ Answer s f d n sp k t u := by
  obtain ⟨f,c,run,le,out⟩ := run_dictionary h
  have b := charge_bound h.rep.valid h.rep.layout.1 d k
  exact ⟨f,c,run,le.trans b.1,fun hit => le.trans (b.2 hit),out⟩

theorem Answer.hit {s f : MachineState} {d : Table} {n sp k : ℕ} {t : Tree}
    {u : Links.Run} {a : Entry} (h : Answer s f d n sp k t u)
    (old : Rep s d n t) (hit : lookup t k = some a) :
    f.getReg .x10 = addr a.id ∧ half f d.rootAt = half s d.rootAt ∧
      Maps f d (n+1) (Memory.read s d) ∧ u.visits = 0 ∧ u.turns = 0 := by
  obtain ⟨id,same,visits,turns⟩ := h.verified.matchesRun.hit old.stored hit
  have out := h.array
  rw [same] at out
  exact ⟨h.id.trans (congrArg addr id),out.head.trans old.head.symm,out.maps,visits,turns⟩

theorem Answer.miss {s f : MachineState} {d : Table} {n sp k : ℕ} {t : Tree}
    {u : Links.Run} (h : Answer s f d n sp k t u) (miss : lookup t k = none) :
    f.getReg .x10 = addr (n+1) ∧ key f d (n+1) = k := by
  have fresh : u.owner = n+1 := by
    rw [h.verified.matchesRun.owner,chosen,miss];rfl
  rw [← fresh]
  exact ⟨h.id,h.payload⟩

/-- Address exclusion for an arbitrary 64-bit memory word. Each
halfword store is contained in the aligned word that contains its
target. The pair-key store is a full word at the fresh ID. -/
structure OutsideWord (d : Table) (n sp : ℕ) (q : Word) : Prop where
  stack : q.toNat < sp-304 ∨ sp ≤ q.toNat
  head : q.toNat+8 ≤ d.rootAt ∨ d.rootAt+2 ≤ q.toNat
  links : q.toNat+8 ≤ d.links+6 ∨ d.links+6*n+6 ≤ q.toNat
  payload : d = .pairs → q ≠ addr (Table.keyAt .pairs n)

theorem Edits.frame {s u : MachineState} {d : Table} {n sp : ℕ} {q : Word}
    (h : Edits d n s u) (hd : Layout d n) (away : OutsideWord d n sp q) :
    u.getMem q = s.getMem q := by
  have keep (s : MachineState) (p v : ℕ) (hp : Aligned p 2)
      (sep : q.toNat+8 ≤ p ∨ p+2 ≤ q.toNat) : (writeH s p v).getMem q = s.getMem q := by
    have ne : q ≠ alignToDword (addr p) := by rw [ne_eq,BitVec.toNat_eq,hp.floor];omega
    exact MachineState.getMem_setMem_ne ne
  induction h with
  | same m => unfold MachineState.getMem;rw [m]
  | root _ => exact keep _ _ _ hd.root.1 away.head
  | @link s j v hj f _ =>
    apply keep _ _ _ (hd.link_valid hj f).1
    have offset : f.offset ≤ 4 := by cases f <;> decide
    have := away.links
    unfold Memory.link
    unfold Index at hj
    omega
  | trans _ _ a b => exact b.trans a

theorem Changes.frame {s u : MachineState} {d : Table} {n sp : ℕ} {q : Word}
    (h : Changes d n sp sp s u) (hd : Layout d n) (away : OutsideWord d n sp q) :
    u.getMem q = s.getMem q := by
  induction h with
  | links e => exact e.frame hd away
  | payload eq _ _ => exact MachineState.getMem_setMem_ne (away.payload eq)
  | stack keep => exact keep q away.stack
  | trans _ _ a b => exact b.trans a

theorem Answer.owner {s f : MachineState} {d : Table} {n sp k i : ℕ} {t : Tree}
    {u : Links.Run} (h : Answer s f d n sp k t u) (room : Room sp) (hi : i < 160000) :
    half f (ownerAt i) = half s (ownerAt i) := by
  have a := owner_valid hi
  have eq := a.1.floor
  have low := room.extra
  have hd := h.array.layout
  have head := hd.root.2.2
  have link : 9833624 ≤ d.links := by cases d <;> simp [Table.links]; omega
  have away : OutsideWord d (n+1) sp (alignToDword (addr (ownerAt i))) := by
    refine ⟨by omega,by omega,by omega,?_⟩
    intro pairs
    subst d
    have addrOk := (hd.key (i := n+1) ⟨by omega,le_rfl⟩).1.nat
    rw [ne_eq,BitVec.toNat_eq,addrOk]
    rw [Table.keyAt];omega
  unfold half MachineState.getHalfword
  rw [h.writes.frame hd away]

theorem Answer.valueWords {s f : MachineState} {d : Table} {n sp k : ℕ} {t : Tree}
    {u : Links.Run} (h : Answer s f d n sp k t u) (room : Room sp)
    {p : ℕ} (addrOk : Aligned p 8) (low : 3288464 ≤ p) (high : p+8 ≤ 7128464) :
    f.getMem (addr p) = s.getMem (addr p) := by
  have hd := h.array.layout
  have head := hd.root.2.2
  have link : 9833624 ≤ d.links := by cases d <;> simp [Table.links]; omega
  have stack := room.extra
  have := addrOk.nat
  refine h.writes.frame hd ⟨by omega,by omega,by omega,?_⟩
  intro pairs
  subst d
  rw [ne_eq,BitVec.toNat_eq,addrOk.nat,(hd.key (i := n+1) ⟨by omega,le_rfl⟩).1.nat]
  rw [Table.keyAt];omega

/-- lookupPair accepts a packed key in a0 and the candidate local ID in a1. -/
theorem lookupPair_call {s : MachineState} {n sp k : ℕ} {t : Tree}
    (room : Room sp) (pc : s.pc = 0x4e4c) (rsp : s.getReg .x2 = addr sp)
    (key : s.getReg .x10 = addr k) (id : s.getReg .x11 = addr (n+1))
    (small : k < 2^64) (hn : n < 15718) (rep : Rep s .pairs n t) :
    let u := Links.run 32 (Memory.read s .pairs) (root t) ⟨k,n+1⟩
    ∃ f c, Steps signImage s c c f ∧ c ≤ 1123 ∧
      (lookup t k ≠ none → c ≤ 328) ∧ Answer s f .pairs n sp k t u := by
  have req : Request s .pairs n sp k t :=
    ⟨room,pc,rsp,key,id,trivial,(by intro _ _ h;cases h),small,⟨hn,trivial⟩,rep⟩
  exact req.execute

/-- remember accepts a tree index in a0 and the corresponding global
value slot in a1. The payload resides in the first two words of that slot. -/
theorem remember_call {s : MachineState} {index base n sp k : ℕ} {t : Tree}
    (room : Room sp) (pc : s.pc = 0x4f34) (rsp : s.getReg .x2 = addr sp)
    (tree : s.getReg .x10 = addr index) (id : s.getReg .x11 = addr (base+n))
    (row : s.getMem (addr (treeAt index 5)) = addr base)
    (payload : key s (.seen index base) (n+1) = k)
    (layout : Layout (.seen index base) (n+1)) (rep : Rep s (.seen index base) n t) :
    let d := Table.seen index base
    let u := Links.run 32 (Memory.read s d) (root t) ⟨k,n+1⟩
    ∃ f c, Steps signImage s c c f ∧ c ≤ 1391 ∧
      (lookup t k ≠ none → c ≤ 596) ∧ Answer s f d n sp k t u := by
  have small : k < 2^128 := by
    rw [← payload,key,word,word]
    have lo := (s.getMem (addr (Table.keyAt (.seen index base) (n+1)))).isLt
    have hi := (s.getMem (addr (Table.keyAt (.seen index base) (n+1)+8))).isLt
    omega
  have req : Request s (.seen index base) n sp k t :=
    ⟨room,pc,rsp,tree,id,row,fun _ _ _ => payload,small,layout,rep⟩
  exact req.execute

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind
