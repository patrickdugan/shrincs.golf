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

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links Walk AVL.Tree

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def b4bc8Code : List (BitVec 32) := [
  0x00170713#32, 0x03071593#32, 0x0305d593#32, 0x00000097#32,
  0x278080e7#32]
shrincs_block b4bc8Run := symRun {noAlias := true} b4bc8Code 0x4bc8#64 5
theorem b4bc8_at : CodeAt signImage 0x4bc8#64 b4bc8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4bdcCode : List (BitVec 32) := [
  0x028ab583#32, 0x00a58533#32, 0xfff5051b#32, 0x24951263#32]
shrincs_block b4bdcRun := symRun {noAlias := true} b4bdcCode 0x4bdc#64 4
theorem b4bdc_at : CodeAt signImage 0x4bdc#64 b4bdcCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4becCode : List (BitVec 32) := [
  0x020c5593#32, 0x020cd513#32, 0x0640006f#32]
shrincs_block b4becRun := symRun {noAlias := true} b4becCode 0x4bec#64 3
theorem b4bec_at : CodeAt signImage 0x4bec#64 b4becCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4e2cCode : List (BitVec 32) := [
  0x02051593#32, 0x01d5d613#32, 0x01b5d593#32, 0x40c585b3#32,
  0x00bb85b3#32, 0x0145a823#32, 0x0135aa23#32, 0xfb1ff06f#32]
shrincs_block b4e2cRun := symRun {noAlias := true} b4e2cCode 0x4e2c#64 8
theorem b4e2c_at : CodeAt signImage 0x4e2c#64 b4e2cCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4da8Code : List (BitVec 32) := [
  0x00090513#32, 0x00048593#32, 0x00000097#32, 0x184080e7#32]
shrincs_block b4da8Run := symRun {noAlias := true} b4da8Code 0x4da8#64 4
theorem b4da8_at : CodeAt signImage 0x4da8#64 b4da8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4db8Code : List (BitVec 32) := [
  0x038ab583#32, 0x01fc5613#32, 0x00cb0633#32, 0x00158593#32]
shrincs_block b4db8Run := symRun {noAlias := true} b4db8Code 0x4db8#64 4
theorem b4db8_at : CodeAt signImage 0x4db8#64 b4db8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4dccCode : List (BitVec 32) := [
  0x02a58263#32]
shrincs_block b4dccRun := symRun {noAlias := true} b4dccCode 0x4dcc#64 1
theorem b4dcc_at : CodeAt signImage 0x4dcc#64 b4dccCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4df0Code : List (BitVec 32) := [
  0x02babc23#32, 0x00048513#32]
shrincs_block b4df0Run := symRun {noAlias := true} b4df0Code 0x4df0#64 2
theorem b4df0_at : CodeAt signImage 0x4df0#64 b4df0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ## Dispatch in insert after the batch/nonbatch decision -/

theorem read_mem {s u : MachineState} (m : u.mem = s.mem) (d : Table) :
    Memory.read u d = Memory.read s d := by
  funext i
  cases d <;> simp only [Memory.read,key,half,word,MachineState.getHalfword,MachineState.getMem,m]

theorem rep_mem {s u : MachineState} {d : Table} {t : Tree} {n : ℕ}
    (h : Rep s d n t) (m : u.mem = s.mem) : Rep u d n t := by
  apply h.stable
  intro q _ _;unfold MachineState.getMem;rw [m]

theorem key_mem {s u : MachineState} (m : u.mem = s.mem) (d : Table) (j : ℕ) :
    key u d j = key s d j :=
  congrArg Cell.key (congrFun (read_mem m d) j)

theorem row5 {s : MachineState} {i : ℕ} (reg : s.getReg .x21 = addr (treeAt i 0)) :
    s.getReg .x21 + 40#64 = addr (treeAt i 5) := by
  rw [reg,show 40#64 = addr 40 from rfl,plus];rfl

theorem row7 {s : MachineState} {i : ℕ} (reg : s.getReg .x21 = addr (treeAt i 0)) :
    s.getReg .x21 + 56#64 = addr (treeAt i 7) := by
  rw [reg,show 56#64 = addr 56 from rfl,plus];rfl

theorem Changes.row {s u : MachineState} {d : Table} {n sp top i field : ℕ}
    (h : Changes d n sp top s u) (hd : Layout d n) (frame : Room sp)
    (hi : i < 1024) (hf : field < 14) :
    u.getMem (addr (treeAt i field)) = s.getMem (addr (treeAt i field)) := by
  have ok := tree_valid hi hf
  have := frame.extra
  exact h.word hd _ (.inl (by rw [ok.1.nat];omega)) (.inl (by rw [ok.1.nat];omega))

theorem low32 {x : Word} {i : ℕ} (hi : i < 160000) (eq : x.toNat % 2^32 = i) :
    (x <<< 32 >>> 32) = addr i := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,addr,BitVec.toNat_ofNat];omega

def pairInput (s : MachineState) (x y : ℕ) := pairId (half s (ownerAt x)) (half s (ownerAt y))

theorem pair_small (s : MachineState) (x y : ℕ) : pairInput s x y < 2^64 := by
  unfold pairInput half pairId
  have := (s.getHalfword (addr (ownerAt x))).isLt
  have := (s.getHalfword (addr (ownerAt y))).isLt
  omega

structure BatchArgs (s : MachineState) (sp ix base n x y : ℕ) (t : Tree) : Prop where
  room : Room sp
  layout : Layout (.seen ix base) (n+1)
  pairs : Rep s .pairs n t
  pc : s.pc = 0x4ba0
  rsp : s.getReg .x2 = addr sp
  slot : s.getReg .x9 = addr (base+n)
  depth : s.getReg .x14 = addr n
  row : s.getReg .x21 = addr (treeAt ix 0)
  owners : s.getReg .x22 = 9385616
  values : s.getReg .x23 = 3288464
  baseMem : s.getMem (addr (treeAt ix 5)) = addr base
  lx : x < 160000
  ry : y < 160000
  left : (s.getReg .x20).toNat % 2^32 = x
  right : (s.getReg .x19).toNat % 2^32 = y

def batchTemps : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x24,.x25,.x28,.x29]

theorem BatchArgs.load {s : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : BatchArgs s sp ix base n x y t) :
    ∃ u, Readonly s u [.x10,.x11,.x24,.x25] 10 ∧ u.pc = 0x4bc8 ∧
      u.getReg .x10 = addr (pairInput s x y) ∧
      u.getReg .x24 = s.getReg .x20 <<< 32 ∧ u.getReg .x25 = s.getReg .x19 <<< 32 := by
  obtain ⟨u,st,pc,val,mem,keep⟩ := Image.owner_pair h.lx h.ry h.pc h.owners h.left h.right
  let a := Image.ownerARun.res.toState s
  have sa : Steps signImage s 3 3 a :=
    symRun_sound Image.ownerARun Image.ownerA_at s h.pc (by trivial)
  have ax : a.getReg .x10 = addr (ownerAt x) := by
    change s.getReg .x22 + ((s.getReg .x20 <<< 32) >>> 31) = _
    rw [h.owners];exact Image.owner_index _ _ h.lx h.left
  let b := (a.setReg .x10 (addr (half s (ownerAt x)))).setPC 0x4bb0
  have sb : Steps signImage a 1 1 b :=
    Image.load (Image.ownerFirst_fetch a rfl) ax (owner_valid h.lx).1
  let c := Image.ownerBRun.res.toState b
  have sc : Steps signImage b 3 3 c :=
    symRun_sound Image.ownerBRun Image.ownerB_at b rfl (by trivial)
  have cy : c.getReg .x11 = addr (ownerAt y) := by
    change s.getReg .x22 + ((s.getReg .x19 <<< 32) >>> 31) = _
    rw [h.owners];exact Image.owner_index _ _ h.ry h.right
  let d := (c.setReg .x11 (addr (half s (ownerAt y)))).setPC 0x4bc0
  have sd : Steps signImage c 1 1 d :=
    Image.load (Image.ownerSecond_fetch c rfl) cy (owner_valid h.ry).1
  have se := symRun_sound Image.ownerPackRun Image.ownerPack_at d rfl (by trivial)
  refine ⟨u,.pure st mem keep,pc,val,?_⟩
  rw [same_end st ((((sa.trans sb).trans sc).trans sd).trans se)]
  exact ⟨rfl,rfl⟩

theorem BatchArgs.setup {s : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : BatchArgs s sp ix base n x y t) :
    ∃ u, Readonly s u batchTemps 15 ∧ u.pc = 0x4e4c ∧ u.getReg .x1 = 0x4bdc ∧
      u.getReg .x10 = addr (pairInput s x y) ∧ u.getReg .x11 = addr (n+1) ∧
      u.getReg .x24 = s.getReg .x20 <<< 32 ∧ u.getReg .x25 = s.getReg .x19 <<< 32 := by
  obtain ⟨a,sa,pc,k,left,right⟩ := h.load
  let b := b4bc8Run.res.toState a
  have sb : Readonly a b batchTemps 5 :=
    .pure (symRun_sound b4bc8Run b4bc8_at a pc (by trivial)) rfl (SymState.regsPreserved rfl a _)
  refine ⟨b,sa.join sb le_rfl (by simp [batchTemps]) (by simp),rfl,rfl,k,?_,left,right⟩
  change masked (a.getReg .x14 + 1#64) = _
  rw [sa.pres .x14 (by decide),h.depth,add1,masked_id (by have := h.layout.1;omega)]

theorem BatchArgs.query {s : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : BatchArgs s sp ix base n x y t) :
    let k := pairInput s x y
    let u := Links.run 32 (Memory.read s .pairs) (root t) ⟨k,n+1⟩
    ∃ v f c, Steps signImage s c c f ∧ c ≤ 1138 ∧
      (lookup t k ≠ none → c ≤ 343) ∧ v.mem = s.mem ∧
      Answer v f .pairs n sp k t u ∧ f.pc = 0x4bdc ∧ RegsPreserved batchTemps s f ∧
      f.getReg .x24 = s.getReg .x20 <<< 32 ∧ f.getReg .x25 = s.getReg .x19 <<< 32 := by
  obtain ⟨v,st,pc,ra,key,id,l,r⟩ := h.setup
  have rep := rep_mem h.pairs st.mem
  obtain ⟨f,c,run,le,hit,out⟩ := lookupPair_call h.room pc
    ((st.pres _ (by decide)).trans h.rsp) key id (pair_small ..) h.layout.1 rep
  rw [read_mem st.mem] at out
  obtain ⟨p,pre,budget⟩ := st.steps
  exact ⟨v,f,_,pre.trans run,by omega,fun ht => by have := hit ht;omega,st.mem,out,
    by rw [out.pc,ra];decide,st.pres.trans out.kept (by simp) (by simp [batchTemps,clobbers]),
    (out.kept _ (by decide)).trans l,(out.kept _ (by decide)).trans r⟩

def globalSlot (base owner : ℕ) := base - 1 + owner

theorem globalSlot_w {base j : ℕ} (hb : 2 ≤ base) (sm : base+j ≤ 160000) :
    ((addr base + addr j).truncate 32 + (-1#32)).signExtend 64 =
      addr (globalSlot base j) := by
  unfold globalSlot
  have eq : (addr base + addr j).truncate 32 + (-1#32) =
      (addr (base-1+j)).truncate 32 := by
    rw [plus,BitVec.toNat_eq,BitVec.toNat_add,show (-1#32).toNat = 4294967295 from rfl]
    simp only [BitVec.truncate,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]; omega
  rw [eq]
  have hm : ((addr (base-1+j)).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.truncate,BitVec.toNat_setWidth,
      addr,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm,BitVec.toNat_eq,
    BitVec.toNat_setWidth,BitVec.truncate,BitVec.toNat_setWidth,addr,BitVec.toNat_ofNat]
  omega

theorem globalSlot_eq {ix base n j : ℕ} (h : Layout (.seen ix base) (n+1))
    (le : j ≤ n+1) : addr (globalSlot base j) = addr (base+n) ↔ j = n+1 := by
  obtain ⟨_,_,_,hb,hi⟩ := h
  simp only [globalSlot,BitVec.toNat_eq,addr,BitVec.toNat_ofNat];omega

theorem batchBranch {s : MachineState} {ix base n j : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1)
    (pc : s.pc = 0x4bdc) (src : s.getReg .x10 = addr j)
    (slot : s.getReg .x9 = addr (base+n))
    (row : s.getReg .x21 = addr (treeAt ix 0))
    (val : s.getMem (addr (treeAt ix 5)) = addr base) :
    ∃ u, Readonly s u [.x10,.x11] 4 ∧
      u.pc = (if j = n+1 then 0x4bec else 0x4e2c) ∧
      u.getReg .x10 = addr (globalSlot base j) := by
  have ob : b4bdcRun.res.obligs s := by
    change accessValid (s.getReg .x21 + 40#64) 8 = true
    rw [row5 row]; exact (tree_valid h.2.2.1 (by decide)).1.valid
  let u := b4bdcRun.res.toState s
  have st : Readonly s u [.x10,.x11] 4 :=
    .pure (symRun_sound b4bdcRun b4bdc_at s pc ob) rfl (SymState.regsPreserved rfl s _)
  have out : u.getReg .x10 = addr (globalSlot base j) := by
    change ((s.getMem (s.getReg .x21 + 40#64) + s.getReg .x10).truncate 32 +
      ((18446744073709551615#64).truncate 32)).signExtend 64 = _
    rw [show (18446744073709551615#64).truncate 32 = -1#32 by decide]
    rw [row5 row,val,src,globalSlot_w h.2.2.2.1 (by have := h.2.2.2.2;omega)]
  refine ⟨u,st,?_,out⟩
  change (if u.getReg .x10 != s.getReg .x9 then 0x4e2c else 0x4bec) = _
  simp only [out,slot,bne_iff_ne,ne_eq,globalSlot_eq h le,ite_not]

def childrenAt (g : ℕ) := 3288464 + 24*g + 16
def children (x y : ℕ) : Word := BitVec.ofNat 32 y ++ BitVec.ofNat 32 x

theorem pack_children (w : Word) (x y : ℕ) :
    replaceWord32 (replaceWord32 w 0 (BitVec.ofNat 32 x)) 1 (BitVec.ofNat 32 y)
      = children x y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask (j : ℕ) (hj : j < 64) :
      (4294967295#64).getLsbD j = decide (j < 32) := by
    rw [show 4294967295#64 = BitVec.ofNat 64 (2^32-1) by rfl,BitVec.getLsbD_ofNat]
    simp only [hj,decide_true,Bool.true_and,Nat.testBit_two_pow_sub_one]
  have lo : i-32 < 32 := by omega
  simp only [children,replaceWord32,BitVec.getLsbD_append,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    Nat.zero_mul,Nat.one_mul,Nat.sub_zero,mask i hi,mask (i-32) (by omega)]
  by_cases h : i < 32 <;> simp [hi,h,lo,show i-32 < 64 by omega]

theorem truncate_eq {x : Word} {i : ℕ} (h : x.toNat % 2^32 = i) :
    x.truncate 32 = BitVec.ofNat 32 i := by
  rw [BitVec.toNat_eq,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat,← h,Nat.mod_mod]

theorem payload_ptr {g : ℕ} (hg : g < 160000) (lo : 2 ≤ g) :
    3288464#64 + payloadOffset (addr g) = addr (3288464 + 24*g) := by
  have layout : Layout (.seen 2 g) 1 := ⟨by decide,by decide,by decide,lo,by omega⟩
  have eq := seen_ptr layout (hi := (show Index 1 1 from ⟨by decide,le_rfl⟩))
  rw [keyAddr,masked_id (by decide),plus,Table.keyAt,show g-1+1 = g by omega] at eq
  exact eq

theorem children_store {s : MachineState} {g x y : ℕ}
    (hg : g < 160000) (lo : 2 ≤ g) (pc : s.pc = 0x4e2c) (id : s.getReg .x10 = addr g)
    (values : s.getReg .x23 = 3288464)
    (left : (s.getReg .x20).toNat % 2^32 = x) (right : (s.getReg .x19).toNat % 2^32 = y) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x4df8 ∧ u.getReg .x10 = addr g ∧
      RegsPreserved [.x11,.x12] s u ∧
      u.mem = (s.setMem (addr (childrenAt g)) (children x y)).mem := by
  let a := s.getReg .x23 + payloadOffset (s.getReg .x10)
  have ptr : a = addr (3288464 + 24*g) := by unfold a; rw [values,id];exact payload_ptr hg lo
  have child : a + 16#64 = addr (childrenAt g) := by rw [ptr];exact plus _ 16
  have ob : b4e2cRun.res.obligs s := by
    change accessValid (a + 20#64) 4 = true ∧ a.toNat%8 = 0 ∧
      accessValid (a + 16#64) 4 = true
    rw [child,ptr,show 20#64 = addr 20 from rfl,plus]
    exact ⟨Aligned.valid ⟨by omega,by omega⟩,by rw [addr,BitVec.toNat_ofNat];omega,
      Aligned.valid ⟨by unfold childrenAt;omega,by unfold childrenAt;omega⟩⟩
  let u := b4e2cRun.res.toState s
  have st : Steps signImage s 8 8 u := symRun_sound b4e2cRun b4e2c_at s pc ob
  refine ⟨u,st,rfl,id,SymState.regsPreserved rfl s _,?_⟩
  funext z
  change (if z = a+16#64 then replaceWord32
    (replaceWord32 (s.getMem (a+16#64)) 0 ((s.getReg .x20).truncate 32))
      1 ((s.getReg .x19).truncate 32) else s.getMem z) = _
  rw [child,truncate_eq left,truncate_eq right,pack_children]
  exact mem_store s _ _ z

/-- Reading an AVL table never consults owner[], dup[], or the child
word of a stored value. Either table survives writes to these locations. -/
def TableWord (q : Word) : Prop :=
  (3286416 ≤ q.toNat ∧ q.toNat < 7128464 ∧
    ∀ i : ℕ, i < 160000 → q.toNat ≠ childrenAt i) ∨
  (9705616 ≤ q.toNat ∧ q.toNat < 10889624)

theorem Realizes.sparse {s u : MachineState} {d : Table} {n : ℕ} {z : Store}
    (h : Realizes s d n z) (keep : ∀ p, TableWord p → u.getMem p = s.getMem p) :
    Realizes u d n z := by
  have hd := h.layout
  have before (q : Word) (lo : 3286416 ≤ q.toNat) (hi : q.toNat < 3288464) :
      TableWord q :=
    .inl ⟨lo,by omega,by intro i _;unfold childrenAt;omega⟩
  have head : half u d.rootAt = half s d.rootAt := by
    have valid := hd.root
    have floor := valid.1.floor
    have aux := valid.2.1
    have bounds := valid.2.2
    unfold Aux at aux
    unfold half MachineState.getHalfword
    rw [keep _ (by
      rcases bounds with l|r
      · exact before _ (by omega) (by omega)
      · right;omega)]
  refine ⟨hd,head.trans h.head,?_⟩
  intro i hi
  have each (f : Field) : half u (Memory.link d i f) = half s (Memory.link d i f) := by
    obtain ⟨valid,_,low,high⟩ := hd.link_valid hi f
    have := valid.floor
    unfold half MachineState.getHalfword
    rw [keep _ (.inr (by omega))]
  have k : key u d i = key s d i := by
    have valid := hd.key hi
    cases d with
    | pairs =>
      unfold key word
      rw [keep _ (.inr (by
        rw [valid.1.nat,Table.keyAt];have := hi.2;have := hd.1;omega))]
    | seen t b =>
      have high := hd.hiKey hi
      unfold key word
      rw [keep _ (.inl (by
        rw [valid.1.nat,Table.keyAt]
        have := hi.2;have := hd.2.2.2.1;have := hd.2.2.2.2
        exact ⟨by omega,by omega,by intro j _;unfold childrenAt;omega⟩)),
        keep _ (.inl (by
        rw [high.1.nat,Table.keyAt]
        have := hi.2;have := hd.2.2.2.1;have := hd.2.2.2.2
        exact ⟨by omega,by omega,by intro j _;unfold childrenAt;omega⟩))]
  rw [← h.maps i hi];simp only [Memory.read,k,each]

theorem Realizes.setChildren {s u : MachineState} {d : Table} {n g : ℕ} {z : Store}
    {v : Word} (h : Realizes s d n z) (hg : g < 160000)
    (mem : u.mem = (s.setMem (addr (childrenAt g)) v).mem) : Realizes u d n z := by
  apply h.sparse
  intro p hp
  have ok : Aligned (childrenAt g) 8 := ⟨by unfold childrenAt;omega,by unfold childrenAt;omega⟩
  have ne : p ≠ addr (childrenAt g) := by
    rw [ne_eq,BitVec.toNat_eq,ok.nat]
    rcases hp with a | b
    · exact a.2.2 g hg
    · unfold childrenAt;omega
  change u.mem p = _
  rw [mem]
  exact MachineState.getMem_setMem_ne ne

theorem Rep.sparse {s u : MachineState} {d : Table} {n : ℕ} {t : Tree}
    (h : Rep s d n t) (keep : ∀ p, TableWord p → u.getMem p = s.getMem p) :
    Rep u d n t := by
  have before : Realizes s d n (root t,Memory.read s d) := ⟨h.layout,h.head,.refl s d n⟩
  have after := before.sparse keep
  exact ⟨h.layout,h.valid,after.head,after.maps.stored h.stored h.valid⟩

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

/-- Complete batch dispatch in insert, from owner[] reads to the common
hash path on a fresh pair, or to the epilogue on an existing pair. -/
structure BatchResult (s f : MachineState) (sp base n x y c : ℕ)
    (t : Tree) (u : Links.Run) : Prop where
  steps : Steps signImage s c c f
  cost : c ≤ 1145
  regs : RegsPreserved batchTemps s f
  verified : Verified n (Memory.read s .pairs) t ⟨pairInput s x y,n+1⟩ u
  array : Realizes f .pairs (n+1) u.result
  dictionary : Rep f .pairs (n+1) (insert t ⟨pairInput s x y,n+1⟩).tree
  branch : if lookup t (pairInput s x y) = none then
      f.pc = 0x4c58 ∧ f.getReg .x11 = addr x ∧ f.getReg .x10 = addr y ∧
      Changes .pairs (n+1) sp sp s f
    else
      c ≤ 355 ∧ f.pc = 0x4df8 ∧ f.getReg .x10 = addr (globalSlot base u.owner) ∧
      base ≤ globalSlot base u.owner ∧ globalSlot base u.owner < base+n ∧
      ∃ a, Changes .pairs (n+1) sp sp s a ∧
        f.mem = (a.setMem (addr (childrenAt (globalSlot base u.owner))) (children x y)).mem

theorem BatchArgs.finish {s v w : MachineState} {sp ix base n x y c : ℕ} {t : Tree}
    {u : Links.Run} (h : BatchArgs s sp ix base n x y t)
    (st : Steps signImage s c c w) (le : c ≤ 1138)
    (hit : lookup t (pairInput s x y) ≠ none → c ≤ 343) (m : v.mem = s.mem)
    (out : Answer v w .pairs n sp (pairInput s x y) t u) (pc : w.pc = 0x4bdc)
    (regs : RegsPreserved batchTemps s w)
    (left : w.getReg .x24 = s.getReg .x20 <<< 32)
    (right : w.getReg .x25 = s.getReg .x19 <<< 32) :
    ∃ f c, BatchResult s f sp base n x y c t u := by
  let k := pairInput s x y
  have cert : Verified n (Memory.read s .pairs) t ⟨k,n+1⟩ u := by
    have r := out.verified; rw [read_mem m] at r;exact r
  have ch : Changes .pairs (n+1) sp sp s w := (.trans (.same m) out.writes)
  have layout : Layout .pairs (n+1) := ⟨h.layout.1,trivial⟩
  have baseMem : w.getMem (addr (treeAt ix 5)) = addr base :=
    (ch.row layout h.room h.layout.2.2.1 (by decide)).trans h.baseMem
  obtain ⟨a,sa,pa,ga⟩ := batchBranch h.layout cert.owner.2.1 pc out.id
    ((regs _ (by decide)).trans h.slot) ((regs _ (by decide)).trans h.row) baseMem
  have ra : RegsPreserved batchTemps s a :=
    regs.trans sa.pres (by simp) (by simp [batchTemps])
  have ca : Changes .pairs (n+1) sp sp s a := ch.trans (.same sa.mem)
  have arr := out.array.congr sa.mem
  obtain ⟨p,run,charge⟩ := sa.steps
  have reuse : u.owner ≠ n+1 ↔ lookup t k ≠ none := cert.reused
  by_cases miss : lookup t k = none
  · have fresh : u.owner = n+1 := by by_contra ne;exact reuse.mp ne miss
    rw [if_pos fresh] at pa
    let f := b4becRun.res.toState a
    have sf : Steps signImage a 3 3 f := symRun_sound b4becRun b4bec_at a pa (by trivial)
    have rf : RegsPreserved batchTemps a f := SymState.regsPreserved rfl a _
    have mf : f.mem = a.mem := rfl
    have endArray := arr.congr mf
    refine ⟨f,_,(st.trans run).trans sf,by omega,ra.trans rf (by simp) (by simp),cert,
      endArray,(endArray.publish cert).1,?_⟩
    rw [if_pos miss]
    refine ⟨rfl,?_,?_,ca.trans (.same mf)⟩
    · change a.getReg .x24 >>> 32 = _
      rw [sa.pres _ (by decide),left];exact low32 h.lx h.left
    · change a.getReg .x25 >>> 32 = _
      rw [sa.pres _ (by decide),right];exact low32 h.ry h.right
  · have old := reuse.mpr miss
    rw [if_neg old] at pa
    have tight := hit miss
    have hb := h.layout.2.2.2.1
    have hi := h.layout.2.2.2.2
    have oj := cert.owner
    have lo : base ≤ globalSlot base u.owner := by unfold globalSlot;omega
    have upper : globalSlot base u.owner < base+n := by unfold globalSlot;omega
    have good : globalSlot base u.owner < 160000 := by omega
    obtain ⟨f,sf,pf,id,rf,mf⟩ := children_store good (by omega) pa ga
      ((ra _ (by decide)).trans h.values)
      (by rw [ra _ (by decide)];exact h.left : (a.getReg .x20).toNat % 2^32 = x)
      (by rw [ra _ (by decide)];exact h.right : (a.getReg .x19).toNat % 2^32 = y)
    have endArray := arr.setChildren good mf
    refine ⟨f,_,(st.trans run).trans sf,by omega,
      ra.trans rf (by simp) (by simp [batchTemps]),cert,endArray,(endArray.publish cert).1,?_⟩
    rw [if_neg miss]
    exact ⟨by omega,pf,id,lo,upper,a,ca,mf⟩

theorem BatchArgs.dispatch {s : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : BatchArgs s sp ix base n x y t) :
    let u := Links.run 32 (Memory.read s .pairs) (root t) ⟨pairInput s x y,n+1⟩
    ∃ f c, BatchResult s f sp base n x y c t u := by
  obtain ⟨v,w,c,st,le,hit,m,out,pc,regs,left,right⟩ := h.query
  exact h.finish st le hit m out pc regs left right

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

def b4dd0Code : List (BitVec 32) := [
  0x028ab603#32, 0x01460633#32, 0x00c50533#32, 0x00100613#32]
shrincs_block b4dd0Run := symRun {noAlias := true} b4dd0Code 0x4dd0#64 4
theorem b4dd0_at : CodeAt signImage 0x4dd0#64 b4dd0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4de0Code : List (BitVec 32) := [
  0xfec50fa3#32]
theorem b4de0_at : CodeAt signImage 0x4de0#64 b4de0Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b4de0_fetch (s : MachineState) (h : s.pc = 0x4de0) :
    fetch signImage s = some (.base (.SB .x10 .x12 4095)) := by
  rw [CodeAt.fetch_at b4de0_at 0 0xfec50fa3#32 rfl s h];rfl

def b4de4Code : List (BitVec 32) := [
  0x00c98023#32]
theorem b4de4_at : CodeAt signImage 0x4de4#64 b4de4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b4de4_fetch (s : MachineState) (h : s.pc = 0x4de4) :
    fetch signImage s = some (.base (.SB .x19 .x12 0)) := by
  rw [CodeAt.fetch_at b4de4_at 0 0x00c98023#32 rfl s h];rfl

def b4de8Code : List (BitVec 32) := [
  0x001ce537#32]
shrincs_block b4de8Run := symRun {noAlias := true} b4de8Code 0x4de8#64 1
theorem b4de8_at : CodeAt signImage 0x4de8#64 b4de8Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4decCode : List (BitVec 32) := [
  0xd6c50423#32]
theorem b4dec_at : CodeAt signImage 0x4dec#64 b4decCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b4dec_fetch (s : MachineState) (h : s.pc = 0x4dec) :
    fetch signImage s = some (.base (.SB .x10 .x12 3432)) := by
  rw [CodeAt.fetch_at b4dec_at 0 0xd6c50423#32 rfl s h];rfl

def flag (s : MachineState) (p v : ℕ) := s.setByte (addr p) (BitVec.ofNat 8 v)

theorem storeFlag {s : MachineState} {p v : ℕ} {a b : Reg} {off : BitVec 12}
    (hf : fetch signImage s = some (.base (.SB a b off)))
    (ha : s.getReg a + signExtend12 off = addr p) (hp : p < 16777216)
    (hb : (s.getReg b).toNat % 2^8 = v) :
    Steps signImage s 1 1 ((flag s p v).setPC (s.pc+4#64)) := by
  have eq : (s.getReg b).truncate 8 = BitVec.ofNat 8 v := by
    rw [← hb,BitVec.toNat_eq,BitVec.truncate,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,Nat.mod_mod]
  have valid : Aligned p 1 := ⟨by omega,by omega⟩
  have hs : ordinaryStep s (.base (.SB a b off)) =
      some ((flag s p v).setPC (s.pc+4#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,ha,valid.valid,execInstrBr,flag,eq]
  exact Steps.step hf hs (Steps.refl _)

def dupAt (i : ℕ) := 9225616 + i
def dirtyFlag : ℕ := 1891688

def mark (s : MachineState) (old fresh : ℕ) :=
  flag (flag (flag s (dupAt old) 1) (dupAt fresh) 1) dirtyFlag 1

def rememberTemps : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29]

theorem dupAddr {base j : ℕ} (hb : 2 ≤ base) :
    addr j + (addr base + 9225616#64) + signExtend12 4095 =
      addr (dupAt (globalSlot base j)) := by
  rw [show 9225616#64 = addr 9225616 from rfl,plus,plus,
    show signExtend12 4095 = -addr 1 by decide]
  have eq := minus_offset (sp := j+(base+9225616)) (a := 0) (b := 1) (by omega) (by decide)
  rw [show dupAt (globalSlot base j) = j+(base+9225616)-1 by unfold dupAt globalSlot;omega]
  exact eq

theorem doMark {s : MachineState} {ix base n j : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1)
    (pc : s.pc = 0x4dd0) (src : s.getReg .x10 = addr j)
    (row : s.getReg .x21 = addr (treeAt ix 0))
    (val : s.getMem (addr (treeAt ix 5)) = addr base)
    (dup : s.getReg .x20 = 9225616) (atId : s.getReg .x19 = addr (dupAt (base+n))) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x4df0 ∧
      RegsPreserved [.x10,.x12] s u ∧
      u.mem = (mark s (globalSlot base j) (base+n)).mem := by
  have ob : b4dd0Run.res.obligs s := by
    change accessValid (s.getReg .x21 + 40#64) 8 = true
    rw [row5 row]; exact (tree_valid h.2.2.1 (by decide)).1.valid
  let a := b4dd0Run.res.toState s
  have sa : Steps signImage s 4 4 a := symRun_sound b4dd0Run b4dd0_at s pc ob
  have ra : RegsPreserved [.x10,.x12] s a := SymState.regsPreserved rfl s _
  have cap := h.2.2.2.2
  have k : a.getReg .x10 + signExtend12 4095 = addr (dupAt (globalSlot base j)) := by
    change s.getReg .x10 + (s.getMem (s.getReg .x21 + 40#64) + s.getReg .x20) + _ = _
    rw [row5 row,val,src,dup];exact dupAddr h.2.2.2.1
  let b := (flag a (dupAt (globalSlot base j)) 1).setPC 0x4de4
  have sb : Steps signImage a 1 1 b :=
    storeFlag (b4de0_fetch a rfl) k (by unfold dupAt globalSlot;omega) rfl
  have q : b.getReg .x19 + signExtend12 0 = addr (dupAt (base+n)) := by
    change s.getReg .x19 + 0#64 = _
    rw [atId,BitVec.add_zero]
  let c := (flag b (dupAt (base+n)) 1).setPC 0x4de8
  have sc : Steps signImage b 1 1 c :=
    storeFlag (b4de4_fetch b rfl) q (by unfold dupAt;omega) rfl
  let d := b4de8Run.res.toState c
  have sd : Steps signImage c 1 1 d := symRun_sound b4de8Run b4de8_at c rfl (by trivial)
  have rd : RegsPreserved [.x10,.x12] c d := SymState.regsPreserved rfl c _
  let u := (flag d dirtyFlag 1).setPC 0x4df0
  have su : Steps signImage d 1 1 u :=
    storeFlag (p := dirtyFlag) (v := 1) (b4dec_fetch d rfl) (by change 0x1ce000#64 + signExtend12 3432 = _;decide) (by decide : dirtyFlag < 16777216) rfl
  refine ⟨u,(((sa.trans sb).trans sc).trans sd).trans su,rfl,?_,rfl⟩
  intro r hr
  have eq : u.getReg r = d.getReg r := by cases r <;> rfl
  have eq' : c.getReg r = a.getReg r := by cases r <;> rfl
  rw [eq,rd r hr,eq',ra r hr]

theorem dupValid {i : ℕ} (h : i < 160000) : Aligned (dupAt i) 1 :=
  ⟨by omega,by unfold dupAt;omega⟩

theorem dirtyValid : Aligned dirtyFlag 1 := ⟨by decide,by decide⟩

theorem mark_read (s : MachineState) {i j z : ℕ}
    (hi : i < 160000) (hj : j < 160000) (hz : z < 160000) :
    (mark s i j).getByte (addr (dupAt z)) =
      if z = i ∨ z = j then 1 else s.getByte (addr (dupAt z)) := by
  unfold mark flag
  rw [getByte_setByte_ne _ _ _ _ (by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hz).nat,dirtyValid.nat];unfold dupAt dirtyFlag;omega)]
  by_cases h : z = j
  · rw [h,getByte_setByte_eq,if_pos (Or.inr rfl)];rfl
  rw [getByte_setByte_ne _ _ _ _ (by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hj).nat,(dupValid hz).nat];unfold dupAt;omega)]
  by_cases g : z = i
  · rw [g,getByte_setByte_eq,if_pos (Or.inl rfl)];rfl
  rw [if_neg (not_or.mpr ⟨g,h⟩),getByte_setByte_ne _ _ _ _ (by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hi).nat,(dupValid hz).nat];unfold dupAt;omega)]

theorem mark_dirty (s : MachineState) (i j : ℕ) :
    (mark s i j).getByte (addr dirtyFlag) = 1 := by
  unfold mark flag;rw [getByte_setByte_eq];rfl

theorem mark_keep (s : MachineState) {i j : ℕ} (hi : i < 160000) (hj : j < 160000)
    (q : Word) (d : q.toNat ≠ dirtyFlag) (off : q.toNat < 9225616 ∨ 9385616 ≤ q.toNat) :
    (mark s i j).getMem q = s.getMem q := by
  have ne (k : ℕ) (hk : k < 160000) : q ≠ alignToDword (addr (dupAt k)) := by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hk).floor];unfold dupAt;omega
  have nd : q ≠ alignToDword (addr dirtyFlag) := by
    rw [ne_eq,BitVec.toNat_eq,dirtyValid.floor,show dirtyFlag%8 = 0 by decide,Nat.sub_zero]
    exact d
  unfold mark flag
  rw [getMem_setByte_ne _ _ _ _ nd,getMem_setByte_ne _ _ _ _ (ne j hj),
    getMem_setByte_ne _ _ _ _ (ne i hi)]

def marked (s : MachineState) (base n j : ℕ) :=
  if j = n+1 then s else mark s (globalSlot base j) (base+n)

theorem marked_keep (s : MachineState) {base n j : ℕ} (cap : base+(n+1) ≤ 160000)
    (le : j ≤ n+1) (q : Word) (d : q.toNat ≠ dirtyFlag)
    (off : q.toNat < 9225616 ∨ 9385616 ≤ q.toNat) :
    (marked s base n j).getMem q = s.getMem q := by
  unfold marked
  split
  · rfl
  · exact mark_keep s (by unfold globalSlot;omega) (by omega) q d off

theorem chooseMark {s : MachineState} {ix base n j : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1)
    (pc : s.pc = 0x4dcc) (src : s.getReg .x10 = addr j)
    (next : s.getReg .x11 = addr (n+1))
    (row : s.getReg .x21 = addr (treeAt ix 0))
    (val : s.getMem (addr (treeAt ix 5)) = addr base)
    (dup : s.getReg .x20 = 9225616) (atId : s.getReg .x19 = addr (dupAt (base+n))) :
    ∃ u c, Steps signImage s c c u ∧ c ≤ 9 ∧ (j = n+1 → c ≤ 1) ∧ u.pc = 0x4df0 ∧
      RegsPreserved [.x10,.x12] s u ∧ u.mem = (marked s base n j).mem := by
  let a := b4dccRun.res.toState s
  have sa : Steps signImage s 1 1 a := symRun_sound b4dccRun b4dcc_at s pc (by trivial)
  have ra : RegsPreserved [.x10,.x12] s a := SymState.regsPreserved rfl s _
  have pa : a.pc = if j = n+1 then 0x4df0 else 0x4dd0 := by
    change (if s.getReg .x11 == s.getReg .x10 then 0x4df0 else 0x4dd0) = _
    have eq : addr (n+1) = addr j ↔ j = n+1 := by
      have := h.1
      simp only [BitVec.toNat_eq,addr,BitVec.toNat_ofNat];omega
    simp only [next,src,beq_iff_eq,eq]
  by_cases fresh : j = n+1
  · rw [if_pos fresh] at pa
    exact ⟨a,1,sa,by decide,fun _ => le_rfl,pa,ra,by rw [marked,if_pos fresh];rfl⟩
  · rw [if_neg fresh] at pa
    obtain ⟨u,st,p,r,m⟩ := doMark h le pa src row val dup atId
    exact ⟨u,_,sa.trans st,by decide,fun e => False.elim (fresh e),p,
      ra.trans r (by simp) (by simp),by rw [marked,if_neg fresh];exact m⟩

theorem countStore {s : MachineState} {ix base n : ℕ} (hi : ix < 1024)
    (pc : s.pc = 0x4df0) (slot : s.getReg .x9 = addr (base+n))
    (row : s.getReg .x21 = addr (treeAt ix 0))
    (next : s.getReg .x11 = addr (n+1)) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x4df8 ∧ u.getReg .x10 = addr (base+n) ∧
      RegsPreserved [.x10] s u ∧ u.mem = (writeW s (treeAt ix 7) (n+1)).mem := by
  have ob : b4df0Run.res.obligs s := by
    change accessValid (s.getReg .x21 + 56#64) 8 = true
    rw [row7 row]; exact (tree_valid hi (by decide)).1.valid
  let u := b4df0Run.res.toState s
  have st : Steps signImage s 2 2 u := symRun_sound b4df0Run b4df0_at s pc ob
  refine ⟨u,st,rfl,slot,SymState.regsPreserved rfl s _,?_⟩
  funext q
  change (if q = (s.getReg .x21 + 56#64) then s.getReg .x11 else s.getMem q) = _
  rw [row7 row,next];exact mem_store s _ _ q

/-! ## Effects of remember on the caller's metadata and flags -/

def publishSeen (s : MachineState) (ix base n j : ℕ) :=
  writeW (marked (writeH s (ownerAt (base+n)) j) base n j) (treeAt ix 7) (n+1)

theorem publishSeen_count (s : MachineState) (ix base n j : ℕ) :
    (publishSeen s ix base n j).getMem (addr (treeAt ix 7)) = addr (n+1) := by
  exact MachineState.getMem_setMem_eq ..

theorem publishSeen_keep (s : MachineState) {ix base n j : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1)
    (q : Word) (offRow : q ≠ addr (treeAt ix 7)) (dirty : q.toNat ≠ dirtyFlag)
    (off : q.toNat < 9225616 ∨ 9705616 ≤ q.toNat) :
    (publishSeen s ix base n j).getMem q = s.getMem q := by
  have cap := h.2.2.2.2
  have ok := owner_valid (i := base+n) (by omega)
  have ne : q ≠ alignToDword (addr (ownerAt (base+n))) := by
    rw [ne_eq,BitVec.toNat_eq,ok.1.floor];omega
  rw [publishSeen,writeW,MachineState.getMem_setMem_ne offRow,
    marked_keep _ cap le q dirty (by omega),writeH,MachineState.setHalfword,
    MachineState.getMem_setMem_ne ne]

theorem publishSeen_sparse (s : MachineState) {ix base n j : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1) (q : Word) (hq : TableWord q) :
    (publishSeen s ix base n j).getMem q = s.getMem q := by
  have a := tree_valid h.2.2.1 (f := 7) (by decide)
  unfold TableWord at hq
  exact publishSeen_keep s h le q (by rw [ne_eq,BitVec.toNat_eq,a.1.nat];omega)
    (by unfold dirtyFlag;omega) (by omega)

theorem publishSeen_owner (s : MachineState) {ix base n j i : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1) (hi : i < 160000) :
    half (publishSeen s ix base n j) (ownerAt i) =
      if i = base+n then j else half s (ownerAt i) := by
  have cap := h.2.2.2.2
  have ok := owner_valid hi
  have atQ := ok.1.floor
  have a := tree_valid h.2.2.1 (f := 7) (by decide)
  have ne : alignToDword (addr (ownerAt i)) ≠ addr (treeAt ix 7) := by
    rw [ne_eq,BitVec.toNat_eq,a.1.nat];omega
  have eq : half (publishSeen s ix base n j) (ownerAt i) =
      half (writeH s (ownerAt (base+n)) j) (ownerAt i) := by
    unfold half MachineState.getHalfword publishSeen writeW
    rw [MachineState.getMem_setMem_ne ne,
      marked_keep _ cap le _ (by unfold dirtyFlag;omega) (by omega)]
  simp only [eq,half_write s (owner_valid (i := base+n) (by omega)).1 ok.1 j
    (by have := h.1;omega),owner_eq]

theorem publishSeen_dup (s : MachineState) {ix base n j i : ℕ}
    (h : Layout (.seen ix base) (n+1)) (le : j ≤ n+1) (hi : i < 160000) :
    (publishSeen s ix base n j).getByte (addr (dupAt i)) =
      if j ≠ n+1 ∧ (i = globalSlot base j ∨ i = base+n) then 1
      else s.getByte (addr (dupAt i)) := by
  have cap := h.2.2.2.2
  have atQ := (dupValid hi).floor
  have a := tree_valid h.2.2.1 (f := 7) (by decide)
  have ne : alignToDword (addr (dupAt i)) ≠ addr (treeAt ix 7) := by
    rw [ne_eq,BitVec.toNat_eq,a.1.nat,atQ];unfold dupAt;omega
  have ok := owner_valid (i := base+n) (by omega)
  have sep : alignToDword (addr (dupAt i)) ≠ alignToDword (addr (ownerAt (base+n))) := by
    rw [ne_eq,BitVec.toNat_eq,ok.1.floor,atQ];unfold dupAt;omega
  let w := writeH s (ownerAt (base+n)) j
  have eq : (publishSeen s ix base n j).getByte (addr (dupAt i)) =
      (marked w base n j).getByte (addr (dupAt i)) := by
    rw [MachineState.getByte,publishSeen,writeW,MachineState.getMem_setMem_ne ne];rfl
  have old : w.getByte (addr (dupAt i)) = s.getByte (addr (dupAt i)) := by
    unfold w
    rw [MachineState.getByte,
      writeH,MachineState.setHalfword,MachineState.getMem_setMem_ne sep];rfl
  rw [eq,marked]
  by_cases fresh : j = n+1
  · rw [if_pos fresh,old,if_neg (fun a => a.1 fresh)]
  · rw [if_neg fresh,mark_read _ (by unfold globalSlot;omega) (by omega) hi,old]
    simp only [fresh,ne_eq,not_false_eq_true,true_and]

theorem publishSeen_dirty (s : MachineState) {ix base n j : ℕ}
    (h : Layout (.seen ix base) (n+1)) :
    (publishSeen s ix base n j).getByte (addr dirtyFlag) =
      if j = n+1 then s.getByte (addr dirtyFlag) else 1 := by
  have cap := h.2.2.2.2
  have atQ := dirtyValid.floor
  have a := tree_valid h.2.2.1 (f := 7) (by decide)
  have ne : alignToDword (addr dirtyFlag) ≠ addr (treeAt ix 7) := by
    rw [ne_eq,BitVec.toNat_eq,a.1.nat,atQ];unfold dirtyFlag;omega
  have ok := owner_valid (i := base+n) (by omega)
  have sep : alignToDword (addr dirtyFlag) ≠ alignToDword (addr (ownerAt (base+n))) := by
    rw [ne_eq,BitVec.toNat_eq,ok.1.floor,atQ];unfold dirtyFlag;omega
  have eq : (publishSeen s ix base n j).getByte (addr dirtyFlag) =
      (marked (writeH s (ownerAt (base+n)) j) base n j).getByte (addr dirtyFlag) := by
    rw [MachineState.getByte,publishSeen,writeW,MachineState.getMem_setMem_ne ne];rfl
  rw [eq,marked]
  split
  · rw [MachineState.getByte,writeH,MachineState.setHalfword,MachineState.getMem_setMem_ne sep];rfl
  · exact mark_dirty ..

structure SeenExit (s : MachineState) (ix base n j : ℕ) : Prop where
  pc : s.pc = 0x4db8
  id : s.getReg .x10 = addr j
  slot : s.getReg .x9 = addr (base+n)
  row : s.getReg .x21 = addr (treeAt ix 0)
  owners : s.getReg .x22 = 9385616
  shifted : s.getReg .x24 = addr (base+n) <<< 32
  dup : s.getReg .x20 = 9225616
  atId : s.getReg .x19 = addr (dupAt (base+n))
  baseMem : s.getMem (addr (treeAt ix 5)) = addr base
  count : s.getMem (addr (treeAt ix 7)) = addr n

theorem SeenExit.assign {s : MachineState} {ix base n j : ℕ}
    (h : SeenExit s ix base n j) (layout : Layout (.seen ix base) (n+1))
    (le : j ≤ n+1) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = 0x4dcc ∧ u.getReg .x10 = addr j ∧
      u.getReg .x11 = addr (n+1) ∧ RegsPreserved [.x11,.x12] s u ∧
      u.mem = (writeH s (ownerAt (base+n)) j).mem := by
  have ob : b4db8Run.res.obligs s := by
    change accessValid (s.getReg .x21 + 56#64) 8 = true
    rw [row7 h.row];exact (tree_valid layout.2.2.1 (by decide)).1.valid
  let a := b4db8Run.res.toState s
  have sa : Steps signImage s 4 4 a := symRun_sound b4db8Run b4db8_at s h.pc ob
  have ra : RegsPreserved [.x11,.x12] s a := SymState.regsPreserved rfl s _
  have cap := layout.2.2.2.2
  have bound := layout.1
  have count : a.getReg .x11 = addr (n+1) := by
    change s.getMem (s.getReg .x21 + 56#64) + 1#64 = _
    rw [row7 h.row,h.count,add1]
  have atId : a.getReg .x12 = addr (ownerAt (base+n)) := by
    change s.getReg .x22 + (s.getReg .x24 >>> 31) = _
    rw [h.owners,h.shifted]
    exact Image.owner_index _ _ (by omega) (by rw [addr,BitVec.toNat_ofNat];omega)
  have data : (a.getReg .x10).toNat = j := by
    rw [ra .x10 (by decide),h.id,addr,BitVec.toNat_ofNat];omega
  have st := Image.owner_store (by omega) rfl atId data (by omega)
  refine ⟨_,sa.trans st,rfl,h.id,count,?_,rfl⟩
  intro r hr
  have eq : ((writeH a (ownerAt (base+n)) j).setPC 0x4dcc).getReg r = a.getReg r := by
    cases r <;> rfl
  exact eq.trans (ra _ hr)

theorem marked_congr {s v : MachineState} (m : v.mem = s.mem) (base n j : ℕ) :
    (marked v base n j).mem = (marked s base n j).mem := by
  unfold marked
  split
  · exact m
  · simp only [mark,flag,MachineState.setByte,MachineState.setMem,MachineState.getMem,m]

theorem SeenExit.finish {s : MachineState} {ix base n j : ℕ}
    (h : SeenExit s ix base n j) (layout : Layout (.seen ix base) (n+1))
    (le : j ≤ n+1) :
    ∃ u c, Steps signImage s c c u ∧ c ≤ 16 ∧ (j = n+1 → c ≤ 8) ∧ u.pc = 0x4df8 ∧
      u.getReg .x10 = addr (base+n) ∧ RegsPreserved rememberTemps s u ∧
      u.mem = (publishSeen s ix base n j).mem := by
  obtain ⟨a,st,pc,src,next,regs,m⟩ := h.assign layout le
  have cap := layout.2.2.2.2
  have val : a.getMem (addr (treeAt ix 5)) = addr base := by
    have old := owner_valid (i := base+n) (by omega)
    have row := tree_valid layout.2.2.1 (f := 5) (by decide)
    have sep : addr (treeAt ix 5) ≠ alignToDword (addr (ownerAt (base+n))) := by
      rw [ne_eq,BitVec.toNat_eq,row.1.nat,old.1.floor];omega
    change a.mem _ = _
    rw [m];exact (MachineState.getMem_setMem_ne sep).trans h.baseMem
  have row := (regs .x21 (by decide)).trans h.row
  have slot := (regs .x9 (by decide)).trans h.slot
  obtain ⟨b,c,sb,cb,tight,pb,rb,mb⟩ := chooseMark layout le pc src next row val
    ((regs .x20 (by decide)).trans h.dup) ((regs .x19 (by decide)).trans h.atId)
  obtain ⟨u,su,pu,id,ru,mu⟩ := countStore layout.2.2.1 pb
    ((rb .x9 (by decide)).trans slot) ((rb .x21 (by decide)).trans row)
    ((rb .x11 (by decide)).trans next)
  have together : RegsPreserved rememberTemps s b :=
    regs.trans rb (by simp [rememberTemps]) (by simp [rememberTemps])
  refine ⟨u,_,(st.trans sb).trans su,by omega,fun eq => by have := tight eq;omega,pu,id,
    together.trans ru (by simp) (by simp [rememberTemps]),?_⟩
  exact mu.trans (writeW_congr (mb.trans (marked_congr m _ _ _)) _ _)

theorem Changes.dup {s v : MachineState} {ix base n i sp : ℕ}
    (ch : Changes (.seen ix base) n sp sp s v) (layout : Layout (.seen ix base) n)
    (room : Room sp) (hi : i < 160000) :
    v.getByte (addr (dupAt i)) = s.getByte (addr (dupAt i)) := by
  have a := (dupValid hi).floor
  have stack := room.extra
  have root := layout.root.2.2
  have link : 9833624 ≤ (Table.seen ix base).links := by
    simp only [Table.links];omega
  have eq : dupAt i = 9225616 + i := rfl
  rw [MachineState.getByte,ch.frame layout
    ⟨by omega,by omega,by omega,by intro e;cases e⟩];rfl

theorem Changes.dirty {s v : MachineState} {d : Table} {n sp : ℕ}
    (ch : Changes d n sp sp s v) (layout : Layout d n) (room : Room sp) :
    v.getByte (addr dirtyFlag) = s.getByte (addr dirtyFlag) := by
  have a := dirtyValid.floor
  have stack := room.extra
  have eq : dirtyFlag = 1891688 := rfl
  rw [MachineState.getByte,ch.word layout _ (.inl (by omega)) (.inl (by omega))];rfl

structure RememberArgs (s : MachineState) (sp ix base n k : ℕ) (t : Tree) : Prop where
  room : Room sp
  layout : Layout (.seen ix base) (n+1)
  seen : Rep s (.seen ix base) n t
  payload : key s (.seen ix base) (n+1) = k
  pc : s.pc = 0x4da8
  rsp : s.getReg .x2 = addr sp
  slot : s.getReg .x9 = addr (base+n)
  tree : s.getReg .x18 = addr ix
  row : s.getReg .x21 = addr (treeAt ix 0)
  owners : s.getReg .x22 = 9385616
  shifted : s.getReg .x24 = addr (base+n) <<< 32
  dup : s.getReg .x20 = 9225616
  atId : s.getReg .x19 = addr (dupAt (base+n))
  baseMem : s.getMem (addr (treeAt ix 5)) = addr base
  count : s.getMem (addr (treeAt ix 7)) = addr n

structure Remembered (s w : MachineState) (sp ix base n k c : ℕ) (t : Tree)
    (u : Links.Run) : Prop where
  steps : Steps signImage s c c w
  cost : c ≤ 1395
  hit : lookup t k ≠ none → c ≤ 600
  exit : SeenExit w ix base n u.owner
  regs : RegsPreserved rememberTemps s w
  verified : Verified n (Memory.read s (.seen ix base)) t ⟨k,n+1⟩ u
  array : Realizes w (.seen ix base) (n+1) u.result
  writes : Changes (.seen ix base) (n+1) sp sp s w
  owners : ∀ i, i < 160000 → half w (ownerAt i) = half s (ownerAt i)

theorem RememberArgs.query {s : MachineState} {sp ix base n k : ℕ} {t : Tree}
    (h : RememberArgs s sp ix base n k t) :
    let u := Links.run 32 (Memory.read s (.seen ix base)) (root t) ⟨k,n+1⟩
    ∃ w c, Remembered s w sp ix base n k c t u := by
  let v := b4da8Run.res.toState s
  have st : Steps signImage s 4 4 v := symRun_sound b4da8Run b4da8_at s h.pc (by trivial)
  have regs : RegsPreserved rememberTemps s v := SymState.regsPreserved rfl s _
  have m : v.mem = s.mem := rfl
  have ra : v.getReg .x1 = 0x4db8 := rfl
  obtain ⟨w,c,run,le,hit,out⟩ := remember_call (s := v) h.room rfl h.rsp
    h.tree h.slot h.baseMem (payload := h.payload) h.layout (rep_mem h.seen m)
  rw [read_mem m] at out
  have reg : RegsPreserved rememberTemps s w :=
    regs.trans out.kept (by simp) (by simp [rememberTemps,clobbers])
  have ch : Changes (.seen ix base) (n+1) sp sp s w := .trans (.same m) out.writes
  have cert := out.verified
  rw [read_mem m] at cert
  exact ⟨w,_,st.trans run,by omega,fun old => by have := hit old;omega,
    ⟨by rw [out.pc,ra];decide,out.id,(reg _ (by decide)).trans h.slot,
      (reg _ (by decide)).trans h.row,(reg _ (by decide)).trans h.owners,
      (reg _ (by decide)).trans h.shifted,(reg _ (by decide)).trans h.dup,
      (reg _ (by decide)).trans h.atId,
      (ch.row h.layout h.room h.layout.2.2.1 (by decide)).trans h.baseMem,
      (ch.row h.layout h.room h.layout.2.2.1 (by decide)).trans h.count⟩,
    reg,cert,out.array,ch,fun i hi => out.owner h.room hi⟩

/-- The seen counter advances even on a duplicate. The real owner stays
in the table, and the stored value is returned at the new global slot. -/
structure SeenResult (s f : MachineState) (sp ix base n k c : ℕ) (t : Tree)
    (u : Links.Run) : Prop where
  steps : Steps signImage s c c f
  cost : c ≤ 1403
  hit : lookup t k ≠ none → c ≤ 616
  pc : f.pc = 0x4df8
  id : f.getReg .x10 = addr (base+n)
  regs : RegsPreserved rememberTemps s f
  verified : Verified n (Memory.read s (.seen ix base)) t ⟨k,n+1⟩ u
  array : Realizes f (.seen ix base) (n+1) u.result
  dictionary : Rep f (.seen ix base) (n+1) (insert t ⟨k,n+1⟩).tree
  payload : key f (.seen ix base) u.owner = k
  count : f.getMem (addr (treeAt ix 7)) = addr (n+1)
  owners : ∀ i, i < 160000 → half f (ownerAt i) =
    if i = base+n then u.owner else half s (ownerAt i)
  dirty : f.getByte (addr dirtyFlag) =
    if lookup t k = none then s.getByte (addr dirtyFlag) else 1
  flags : ∀ i, i < 160000 → f.getByte (addr (dupAt i)) =
    if lookup t k ≠ none ∧ (i = globalSlot base u.owner ∨ i = base+n)
    then 1 else s.getByte (addr (dupAt i))
  writes : ∃ w, Changes (.seen ix base) (n+1) sp sp s w ∧
    f.mem = (publishSeen w ix base n u.owner).mem

theorem Remembered.finish {s w : MachineState} {sp ix base n k c : ℕ} {t : Tree}
    {u : Links.Run} (r : Remembered s w sp ix base n k c t u) (room : Room sp) :
    ∃ f z, SeenResult s f sp ix base n k z t u := by
  have layout := r.array.layout
  have le := r.verified.owner.2.1
  obtain ⟨f,l,st,cost,fresh,pc,id,reg,mem⟩ := r.exit.finish layout le
  have bound := r.cost
  have reused : u.owner ≠ n+1 ↔ lookup t k ≠ none := r.verified.reused
  have eq : u.owner = n+1 ↔ lookup t k = none := not_iff_not.mp reused
  have arr := (r.array.sparse (publishSeen_sparse w layout le)).congr mem
  obtain ⟨rep,payload⟩ := arr.publish r.verified
  have byte (q : Word) : f.getByte q = (publishSeen w ix base n u.owner).getByte q := by
    unfold MachineState.getByte MachineState.getMem;rw [mem]
  refine ⟨f,_,r.steps.trans st,?_,fun seen => by have := r.hit seen;omega,pc,id,
    r.regs.trans reg (by simp) (by simp),r.verified,arr,rep,payload,?_,?_,?_,?_,w,r.writes,mem⟩
  · by_cases old : lookup t k = none
    · have := fresh (eq.mpr old);omega
    · have := r.hit old;omega
  · change f.mem _ = _
    rw [mem];exact publishSeen_count ..
  · intro i hi
    have halfmem : half f (ownerAt i) = half (publishSeen w ix base n u.owner) (ownerAt i) := by
      unfold half MachineState.getHalfword MachineState.getMem;rw [mem]
    rw [halfmem,publishSeen_owner w layout le hi,r.owners i hi]
  · rw [byte,publishSeen_dirty w layout,r.writes.dirty layout room]
    simp only [eq]
  · intro i hi
    rw [byte,publishSeen_dup w layout le hi,r.writes.dup layout room hi]
    simp only [reused]

theorem RememberArgs.dispatch {s : MachineState} {sp ix base n k : ℕ} {t : Tree}
    (h : RememberArgs s sp ix base n k t) :
    let u := Links.run 32 (Memory.read s (.seen ix base)) (root t) ⟨k,n+1⟩
    ∃ f c, SeenResult s f sp ix base n k c t u := by
  obtain ⟨w,c,r⟩ := h.query
  exact r.finish h.room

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

def b4d70Code : List (BitVec 32) := [
  0x02049c13#32, 0x020c5613#32, 0x01dc5693#32, 0x01bc5713#32,
  0x40d70733#32, 0x00eb8733#32]
shrincs_block b4d70Run := symRun {noAlias := true} b4d70Code 0x4d70#64 6
theorem b4d70_at : CodeAt signImage 0x4d70#64 b4d70Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4d88Code : List (BitVec 32) := [
  0x00b73023#32, 0x00a73423#32, 0x01472823#32, 0x01372a23#32]
shrincs_block b4d88Run := symRun {noAlias := true} b4d88Code 0x4d88#64 4
theorem b4d88_at : CodeAt signImage 0x4d88#64 b4d88Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4d98Code : List (BitVec 32) := [
  0x008cca37#32, 0x590a0a13#32, 0x00ca09b3#32]
shrincs_block b4d98Run := symRun {noAlias := true} b4d98Code 0x4d98#64 3
theorem b4d98_at : CodeAt signImage 0x4d98#64 b4d98Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def b4da4Code : List (BitVec 32) := [
  0x00098023#32]
theorem b4da4_at : CodeAt signImage 0x4da4#64 b4da4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem b4da4_fetch (s : MachineState) (h : s.pc = 0x4da4) :
    fetch signImage s = some (.base (.SB .x19 .x0 0)) := by
  rw [CodeAt.fetch_at b4da4_at 0 0x00098023#32 rfl s h];rfl

/-! ## Storing the candidate and clearing dup[id] before remember -/

def valueAt (g : ℕ) := 3288464 + 24*g

def writeValue (s : MachineState) (g x y : ℕ) (l h : Word) :=
  ((s.setMem (addr (valueAt g)) l).setMem (addr (valueAt g+8)) h).setMem
    (addr (childrenAt g)) (children x y)

def stage (s : MachineState) (g x y : ℕ) (l h : Word) :=
  flag (writeValue s g x y l h) (dupAt g) 0

theorem valueValid {g : ℕ} (hg : g < 160000) :
    Aligned (valueAt g) 8 ∧ Aligned (valueAt g+8) 8 ∧ Aligned (childrenAt g) 8 ∧
    3288464 ≤ valueAt g ∧ valueAt g+24 ≤ 7128464 ∧ childrenAt g = valueAt g+16 := by
  unfold childrenAt valueAt
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,by omega,rfl⟩

theorem writeValue_mem (s : MachineState) (g x y : ℕ) (l h q : Word) :
    (writeValue s g x y l h).getMem q =
      if q = addr (childrenAt g) then children x y else
      if q = addr (valueAt g+8) then h else
      if q = addr (valueAt g) then l else s.getMem q := by
  rw [writeValue,mem_store,mem_store,mem_store]

theorem stage_mem (s : MachineState) {g : ℕ} (hg : g < 160000) (x y : ℕ) (l h q : Word)
    (away : q.toNat < 9225616 ∨ 9385616 ≤ q.toNat) :
    (stage s g x y l h).getMem q =
      if q = addr (childrenAt g) then children x y else
      if q = addr (valueAt g+8) then h else
      if q = addr (valueAt g) then l else s.getMem q := by
  have sep : q ≠ alignToDword (addr (dupAt g)) := by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hg).floor];unfold dupAt;omega
  rw [stage,flag,getMem_setByte_ne _ _ _ _ sep,writeValue_mem]

theorem stage_data (s : MachineState) {g : ℕ} (hg : g < 160000) (x y : ℕ) (l h : Word) :
    (stage s g x y l h).getMem (addr (valueAt g)) = l ∧
    (stage s g x y l h).getMem (addr (valueAt g+8)) = h ∧
    (stage s g x y l h).getMem (addr (childrenAt g)) = children x y ∧
    (stage s g x y l h).getByte (addr (dupAt g)) = 0 := by
  obtain ⟨a,b,c,_,hi,ptr⟩ := valueValid hg
  have low := a.nat
  have up := b.nat
  have child := c.nat
  refine ⟨?_,?_,?_,?_⟩
  · rw [stage_mem s hg _ _ _ _ _ (.inl (by omega)),
      if_neg (by rw [BitVec.toNat_eq];omega),
      if_neg (by rw [BitVec.toNat_eq];omega),if_pos rfl]
  · rw [stage_mem s hg _ _ _ _ _ (.inl (by omega)),
      if_neg (by rw [BitVec.toNat_eq];omega),if_pos rfl]
  · rw [stage_mem s hg _ _ _ _ _ (.inl (by omega)),if_pos rfl]
  · rw [stage,flag,getByte_setByte_eq];rfl

theorem stage_keep (s : MachineState) {g : ℕ} (hg : g < 160000) (x y : ℕ) (l h q : Word)
    (away : q.toNat < 9225616 ∨ 9385616 ≤ q.toNat)
    (clear : q.toNat < valueAt g ∨ valueAt g+24 ≤ q.toNat) :
    (stage s g x y l h).getMem q = s.getMem q := by
  obtain ⟨a,b,c,_,_,ptr⟩ := valueValid hg
  rw [stage_mem s hg _ _ _ _ _ away,
    if_neg (by rw [BitVec.toNat_eq,c.nat];omega),
    if_neg (by rw [BitVec.toNat_eq,b.nat];omega),
    if_neg (by rw [BitVec.toNat_eq,a.nat];omega)]

theorem stage_key (s : MachineState) {ix base n : ℕ}
    (layout : Layout (.seen ix base) (n+1)) (x y : ℕ) (l h : Word) :
    key (stage s (base+n) x y l h) (.seen ix base) (n+1) = joined l h := by
  obtain ⟨_,_,_,hb,cap⟩ := layout
  obtain ⟨a,b,_⟩ := stage_data s (g := base+n) (by omega) x y l h
  rw [key,show Table.keyAt (.seen ix base) (n+1) = valueAt (base+n) by
    simp only [Table.keyAt,valueAt];omega,word,word,a,b];rfl

def Unused (d : Table) (n g : ℕ) : Prop :=
  ∀ i, Index n i → d.keyAt i + (if keyWidth d = 128 then 16 else 8) ≤ valueAt g ∨
    valueAt g + 24 ≤ d.keyAt i

theorem Unused.seen (ix base n : ℕ) (hb : 2 ≤ base) : Unused (.seen ix base) n (base+n) := by
  intro i hi
  left
  have := hi.2
  simp only [keyWidth,if_true,Table.keyAt,valueAt];omega

theorem Unused.pairs {g : ℕ} (hg : g < 160000) (n : ℕ) : Unused .pairs n g := by
  intro i _
  right
  simp only [Table.keyAt,valueAt];omega

theorem Rep.stage {s : MachineState} {d : Table} {n g : ℕ} {t : Tree}
    (rep : Rep s d n t) (hg : g < 160000) (free : Unused d n g) (x y : ℕ) (l h : Word) :
    Rep (Unwind.stage s g x y l h) d n t := by
  obtain ⟨a,b,c,lo,hi,ptr⟩ := valueValid hg
  have store {s : MachineState} {p : ℕ} (old : Rep s d n t) (v : Word)
      (ok : Aligned p 8) (low : valueAt g ≤ p) (up : p+8 ≤ valueAt g+24) :
      Rep (s.setMem (addr p) v) d n t := by
    have saved := old.keepWord ok (.inl (by omega)) v.isLt
      (fun i hi => by have := free i hi;omega)
    rw [writeW,addr,addr,BitVec.ofNat_toNat] at saved
    exact saved
  have r : Rep (writeValue s g x y l h) d n t :=
    store (store (store rep l a le_rfl (by omega)) h b (by omega) (by omega))
      (children x y) c (by omega) (by omega)
  apply Rep.sparse r
  intro q hq
  have sep : q ≠ alignToDword (addr (dupAt g)) := by
    rw [ne_eq,BitVec.toNat_eq,(dupValid hg).floor];unfold dupAt;unfold TableWord at hq;omega
  exact getMem_setByte_ne _ _ _ _ sep

theorem valueStores {s : MachineState} {g x y : ℕ} (hg : g < 160000)
    (pc : s.pc = 0x4d88) (ptr : s.getReg .x14 = addr (valueAt g))
    (left : (s.getReg .x20).toNat % 2^32 = x)
    (right : (s.getReg .x19).toNat % 2^32 = y) :
    ∃ u, Steps signImage s 4 4 u ∧ u.pc = 0x4d98 ∧ RegsPreserved [] s u ∧
      u.mem = (writeValue s g x y (s.getReg .x11) (s.getReg .x10)).mem := by
  obtain ⟨a,b,c,_,hi,_⟩ := valueValid hg
  have child : s.getReg .x14 + 16#64 = addr (childrenAt g) := by rw [ptr];exact plus _ 16
  have upper : s.getReg .x14 + 8#64 = addr (valueAt g+8) := by rw [ptr];exact plus _ 8
  have ob : b4d88Run.res.obligs s := by
    change accessValid (s.getReg .x14 + 20#64) 4 = true ∧ (s.getReg .x14).toNat%8 = 0 ∧
      accessValid (s.getReg .x14 + 16#64) 4 = true ∧
      accessValid (s.getReg .x14 + 8#64) 8 = true ∧ accessValid (s.getReg .x14 + 0#64) 8 = true
    rw [child,upper,ptr,BitVec.add_zero,show 20#64 = addr 20 from rfl,plus]
    exact ⟨Aligned.valid ⟨by unfold valueAt;omega,by omega⟩,by rw [a.nat];exact a.mod,
      Aligned.valid ⟨by unfold childrenAt;omega,by unfold childrenAt;omega⟩,b.valid,a.valid⟩
  let u := b4d88Run.res.toState s
  have st : Steps signImage s 4 4 u := symRun_sound b4d88Run b4d88_at s pc ob
  refine ⟨u,st,rfl,SymState.regsPreserved rfl s _,?_⟩
  funext z
  change (if z = s.getReg .x14+16#64 then replaceWord32
    (replaceWord32 (s.getMem (s.getReg .x14+16#64)) 0 ((s.getReg .x20).truncate 32))
      1 ((s.getReg .x19).truncate 32) else
      if z = s.getReg .x14 + 8#64 then s.getReg .x10 else
      if z = s.getReg .x14 + 0#64 then s.getReg .x11 else s.getMem z) = _
  rw [child,upper,BitVec.add_zero,ptr,truncate_eq left,truncate_eq right,pack_children]
  exact (writeValue_mem s _ _ _ _ _ z).symm

def stageTemps : List Reg := [.x12,.x13,.x14,.x19,.x20,.x24]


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
theorem stageExec {s : MachineState} {g x y : ℕ}
    (hg : g < 160000) (lo : 2 ≤ g) (pc : s.pc = 0x4d70) (slot : s.getReg .x9 = addr g)
    (values : s.getReg .x23 = 3288464)
    (left : (s.getReg .x20).toNat % 2^32 = x)
    (right : (s.getReg .x19).toNat % 2^32 = y) :
    ∃ u, Steps signImage s 14 14 u ∧ u.pc = 0x4da8 ∧
      RegsPreserved stageTemps s u ∧ u.getReg .x20 = 9225616 ∧
      u.getReg .x19 = addr (dupAt g) ∧ u.getReg .x24 = addr g <<< 32 ∧
      u.mem = (stage s g x y (s.getReg .x11) (s.getReg .x10)).mem := by
  let a := b4d70Run.res.toState s
  have sa : Steps signImage s 6 6 a := symRun_sound b4d70Run b4d70_at s pc (by trivial)
  have ra : RegsPreserved stageTemps s a := SymState.regsPreserved rfl s _
  have ptr : a.getReg .x14 = addr (valueAt g) := by
    change s.getReg .x23 + payloadOffset (s.getReg .x9) = _
    rw [values,slot];exact payload_ptr hg lo
  have aid : a.getReg .x12 = addr g := by
    change s.getReg .x9 <<< 32 >>> 32 = _
    rw [slot];exact low32 hg (by rw [addr,BitVec.toNat_ofNat];omega)
  obtain ⟨b,sb,pb,rb,mb⟩ := valueStores hg (s := a) rfl ptr left right
  let c := b4d98Run.res.toState b
  have sc : Steps signImage b 3 3 c := symRun_sound b4d98Run b4d98_at b pb (by trivial)
  have rc : RegsPreserved stageTemps b c := SymState.regsPreserved rfl b _
  have atId : c.getReg .x19 = addr (dupAt g) := by
    change b.getReg .x12 + 9225616#64 = _
    rw [rb _ (by simp),aid,add_comm];exact plus 9225616 g
  let u := (flag c (dupAt g) 0).setPC 0x4da8
  have su : Steps signImage c 1 1 u :=
    storeFlag (p := dupAt g) (v := 0) (b4da4_fetch c rfl) (by change c.getReg .x19 + 0#64 = _;rw [BitVec.add_zero,atId])
      (by unfold dupAt;omega) rfl
  refine ⟨u,((sa.trans sb).trans sc).trans su,rfl,?_,rfl,atId,?_,?_⟩
  · intro r hr
    have eq : u.getReg r = c.getReg r := by cases r <;> rfl
    rw [eq,rc _ hr,rb _ (by simp),ra _ hr]
  · change b.getReg .x24 = _
    rw [rb _ (by simp)]
    change s.getReg .x9 <<< 32 = _
    rw [slot]
  · have mem : b.mem = (writeValue s g x y (s.getReg .x11) (s.getReg .x10)).mem := mb
    change (flag b (dupAt g) 0).mem = _
    simp only [flag,stage,MachineState.setByte,MachineState.setMem,MachineState.getMem,mem]

structure StageArgs (s : MachineState) (sp ix base n x y : ℕ) (t : Tree) : Prop where
  room : Room sp
  layout : Layout (.seen ix base) (n+1)
  seen : Rep s (.seen ix base) n t
  pc : s.pc = 0x4d70
  rsp : s.getReg .x2 = addr sp
  slot : s.getReg .x9 = addr (base+n)
  tree : s.getReg .x18 = addr ix
  row : s.getReg .x21 = addr (treeAt ix 0)
  owners : s.getReg .x22 = 9385616
  values : s.getReg .x23 = 3288464
  left : (s.getReg .x20).toNat % 2^32 = x
  right : (s.getReg .x19).toNat % 2^32 = y
  baseMem : s.getMem (addr (treeAt ix 5)) = addr base
  count : s.getMem (addr (treeAt ix 7)) = addr n

def stageKey (s : MachineState) := joined (s.getReg .x11) (s.getReg .x10)
def staged (s : MachineState) (g x y : ℕ) :=
  stage s g x y (s.getReg .x11) (s.getReg .x10)

theorem StageArgs.setup {s : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : StageArgs s sp ix base n x y t) :
    ∃ u, Steps signImage s 14 14 u ∧ u.mem = (staged s (base+n) x y).mem ∧
      RegsPreserved stageTemps s u ∧ RememberArgs u sp ix base n (stageKey s) t := by
  have cap := h.layout.2.2.2.2
  have lo := h.layout.2.2.2.1
  have hg : base+n < 160000 := by omega
  obtain ⟨u,st,pc,r,dup,ptr,shift,m⟩ :=
    stageExec hg (by omega) h.pc h.slot h.values h.left h.right
  have row (f : ℕ) (hf : f < 14) :
      u.getMem (addr (treeAt ix f)) = s.getMem (addr (treeAt ix f)) := by
    have good := tree_valid h.layout.2.2.1 hf
    have a := good.1.nat
    change u.mem _ = _
    rw [m]
    exact stage_keep s hg _ _ _ _ _ (.inl (by omega)) (.inl (by unfold valueAt;omega))
  have data := rep_mem (Rep.stage h.seen hg (Unused.seen ix base n lo) x y
    (s.getReg .x11) (s.getReg .x10)) m
  exact ⟨u,st,m,r,h.room,h.layout,data,(key_mem m _ _).trans (stage_key s h.layout x y _ _),
    pc,(r _ (by decide)).trans h.rsp,(r _ (by decide)).trans h.slot,
    (r _ (by decide)).trans h.tree,(r _ (by decide)).trans h.row,
    (r _ (by decide)).trans h.owners,shift,dup,ptr,
    (row _ (by decide)).trans h.baseMem,(row _ (by decide)).trans h.count⟩

theorem SeenResult.value {s f : MachineState} {sp ix base n k c p : ℕ} {t : Tree}
    {u : Links.Run} (r : SeenResult s f sp ix base n k c t u) (room : Room sp)
    (valid : Aligned p 8) (low : 3288464 ≤ p) (high : p+8 ≤ 7128464) :
    f.getMem (addr p) = s.getMem (addr p) := by
  obtain ⟨w,ch,m⟩ := r.writes
  have layout := r.array.layout
  have row := tree_valid layout.2.2.1 (f := 7) (by decide)
  have val := valid.nat
  have keep := publishSeen_keep w layout r.verified.owner.2.1 (addr p)
    (by rw [ne_eq,BitVec.toNat_eq,row.1.nat];omega) (by unfold dirtyFlag;omega) (.inl (by omega))
  have head := layout.root.2.2
  have link : 9833624 ≤ (Table.seen ix base).links := by simp only [Table.links];omega
  have beyond := room.extra
  change f.mem _ = _
  rw [m]
  exact keep.trans (ch.frame layout ⟨by omega,by omega,by omega,by intro e;cases e⟩)

def installedTemps : List Reg :=
  [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x19,.x20,.x24,.x28,.x29]

structure StageResult (s f : MachineState) (sp ix base n x y c : ℕ) (t : Tree)
    (u : Links.Run) : Prop where
  steps : Steps signImage s c c f
  cost : c ≤ 1417
  hit : lookup t (stageKey s) ≠ none → c ≤ 630
  pc : f.pc = 0x4df8
  id : f.getReg .x10 = addr (base+n)
  regs : RegsPreserved installedTemps s f
  first : f.getMem (addr (valueAt (base+n))) = s.getReg .x11
  second : f.getMem (addr (valueAt (base+n)+8)) = s.getReg .x10
  child : f.getMem (addr (childrenAt (base+n))) = children x y
  dup : f.getByte (addr (dupAt (base+n))) = if lookup t (stageKey s) = none then 0 else 1
  body : ∃ v a, v.mem = (staged s (base+n) x y).mem ∧
    SeenResult v f sp ix base n (stageKey s) a t u

theorem StageArgs.finish {s v f : MachineState} {sp ix base n x y c : ℕ} {t : Tree}
    {u : Links.Run} (h : StageArgs s sp ix base n x y t)
    (st : Steps signImage s 14 14 v) (m : v.mem = (staged s (base+n) x y).mem)
    (reg : RegsPreserved stageTemps s v) (r : SeenResult v f sp ix base n (stageKey s) c t u) :
    StageResult s f sp ix base n x y (14+c) t u := by
  have cap := h.layout.2.2.2.2
  have hg : base+n < 160000 := by omega
  obtain ⟨a,b,d,lo,hi,ptr⟩ := valueValid hg
  obtain ⟨first,second,child,dup⟩ := stage_data s hg x y (s.getReg .x11) (s.getReg .x10)
  have read (q : Word) : v.getMem q = (staged s (base+n) x y).getMem q := by
    unfold MachineState.getMem;rw [m]
  have byte : v.getByte (addr (dupAt (base+n))) = 0 := by
    unfold MachineState.getByte MachineState.getMem;rw [m];exact dup
  refine ⟨st.trans r.steps,by have := r.cost;omega,fun hit => by have := r.hit hit;omega,
    r.pc,r.id,reg.trans r.regs (by simp [stageTemps,installedTemps])
      (by simp [rememberTemps,installedTemps]),?_,?_,?_,?_,v,c,m,r⟩
  · rw [r.value h.room a lo (by omega),read];exact first
  · rw [r.value h.room b (by omega) (by omega),read];exact second
  · rw [r.value h.room d (by omega) (by omega),read];exact child
  · rw [r.flags _ hg,byte];simp only [or_true,and_true,ne_eq,ite_not]

theorem StageArgs.dispatch {s : MachineState} {sp ix base n x y : ℕ} {t : Tree}
    (h : StageArgs s sp ix base n x y t) :
    let d := Table.seen ix base
    let v := staged s (base+n) x y
    let u := Links.run 32 (Memory.read v d) (root t) ⟨stageKey s,n+1⟩
    ∃ f c, StageResult s f sp ix base n x y c t u := by
  obtain ⟨v,st,m,r,start⟩ := h.setup
  obtain ⟨f,c,seen⟩ := start.dispatch
  rw [read_mem m] at seen
  exact ⟨f,_,h.finish st m r seen⟩

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind
