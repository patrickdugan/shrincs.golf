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

namespace ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Memory Links Walk AVL.Tree

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def b5338Code : List (BitVec 32) := [
  0x00161793#32, 0x00361813#32, 0x40f807b3#32, 0x00f507b3#32]
shrincs_block b5338 := symRun {noAlias := true} b5338Code 0x5338#64 4
theorem b5338_at : CodeAt signImage 0x5338#64 b5338Code :=
  CodeAt.sub body_at 166 4 (by decide)

theorem b5348 (s : MachineState) (h : s.pc = 0x5348) :
    fetch signImage s = some (.base (.LHU .x16 .x15 2)) := by
  rw [CodeAt.fetch_at body_at 170 0x0027d803#32 rfl s h];rfl

theorem b534c (s : MachineState) (h : s.pc = 0x534c) :
    fetch signImage s = some (.base (.SH .x14 .x16 0)) := by
  rw [CodeAt.fetch_at body_at 171 0x01071023#32 rfl s h];rfl

theorem b5350 (s : MachineState) (h : s.pc = 0x5350) :
    fetch signImage s = some (.base (.SH .x15 .x13 2)) := by
  rw [CodeAt.fetch_at body_at 172 0x00d79123#32 rfl s h];rfl

theorem b536c (s : MachineState) (h : s.pc = 0x536c) :
    fetch signImage s = some (.base (.LHU .x17 .x14 2)) := by
  rw [CodeAt.fetch_at body_at 179 0x00275883#32 rfl s h];rfl

theorem b5390 (s : MachineState) (h : s.pc = 0x5390) :
    fetch signImage s = some (.base (.LHU .x15 .x15 0)) := by
  rw [CodeAt.fetch_at body_at 188 0x0007d783#32 rfl s h];rfl

def b5394Code : List (BitVec 32) := [
  0x00180813#32]
shrincs_block b5394 := symRun {noAlias := true} b5394Code 0x5394#64 1
theorem b5394_at : CodeAt signImage 0x5394#64 b5394Code :=
  CodeAt.sub body_at 189 1 (by decide)

theorem b5398 (s : MachineState) (h : s.pc = 0x5398) :
    fetch signImage s = some (.base (.SH .x14 .x16 4)) := by
  rw [CodeAt.fetch_at body_at 190 0x01071223#32 rfl s h];rfl

def b53bcCode : List (BitVec 32) := [
  0x0016b693#32]
shrincs_block b53bc := symRun {noAlias := true} b53bcCode 0x53bc#64 1
theorem b53bc_at : CodeAt signImage 0x53bc#64 b53bcCode :=
  CodeAt.sub body_at 199 1 (by decide)

def b53c0Code : List (BitVec 32) := [
  0xfff68693#32, 0x0106f6b3#32, 0x03069693#32, 0x0306d693#32]
shrincs_block b53c0 := symRun {noAlias := true} b53c0Code 0x53c0#64 4
theorem b53c0_at : CodeAt signImage 0x53c0#64 b53c0Code :=
  CodeAt.sub body_at 200 4 (by decide)

def b53d8Code : List (BitVec 32) := [
  0x00170713#32, 0x00161693#32, 0x00361793#32, 0x40d787b3#32,
  0x00f50533#32]
shrincs_block b53d8 := symRun {noAlias := true} b53d8Code 0x53d8#64 5
theorem b53d8_at : CodeAt signImage 0x53d8#64 b53d8Code :=
  CodeAt.sub body_at 206 5 (by decide)

theorem b53ec (s : MachineState) (h : s.pc = 0x53ec) :
    fetch signImage s = some (.base (.SH .x10 .x14 4)) := by
  rw [CodeAt.fetch_at body_at 211 0x00e51223#32 rfl s h];rfl

theorem b53f0 (s : MachineState) (h : s.pc = 0x53f0) :
    fetch signImage s = some (.base (.SH .x11 .x12 0)) := by
  rw [CodeAt.fetch_at body_at 212 0x00c59023#32 rfl s h];rfl

def b5468Code : List (BitVec 32) := [
  0x00161793#32, 0x00361813#32, 0x40f807b3#32, 0x00f507b3#32]
shrincs_block b5468 := symRun {noAlias := true} b5468Code 0x5468#64 4
theorem b5468_at : CodeAt signImage 0x5468#64 b5468Code :=
  CodeAt.sub body_at 242 4 (by decide)

theorem b5478 (s : MachineState) (h : s.pc = 0x5478) :
    fetch signImage s = some (.base (.SH .x15 .x13 0)) := by
  rw [CodeAt.fetch_at body_at 246 0x00d79023#32 rfl s h];rfl

theorem b547c (s : MachineState) (h : s.pc = 0x547c) :
    fetch signImage s = some (.base (.LHU .x16 .x14 0)) := by
  rw [CodeAt.fetch_at body_at 247 0x00075803#32 rfl s h];rfl

theorem b5480 (s : MachineState) (h : s.pc = 0x5480) :
    fetch signImage s = some (.base (.SH .x14 .x5 2)) := by
  rw [CodeAt.fetch_at body_at 248 0x00571123#32 rfl s h];rfl

def b54bcCode : List (BitVec 32) := [
  0x00180813#32]
shrincs_block b54bc := symRun {noAlias := true} b54bcCode 0x54bc#64 1
theorem b54bc_at : CodeAt signImage 0x54bc#64 b54bcCode :=
  CodeAt.sub body_at 263 1 (by decide)

theorem b54c0 (s : MachineState) (h : s.pc = 0x54c0) :
    fetch signImage s = some (.base (.SH .x14 .x16 4)) := by
  rw [CodeAt.fetch_at body_at 264 0x01071223#32 rfl s h];rfl

def b54c4Code : List (BitVec 32) := [
  0x0016b713#32]
shrincs_block b54c4 := symRun {noAlias := true} b54c4Code 0x54c4#64 1
theorem b54c4_at : CodeAt signImage 0x54c4#64 b54c4Code :=
  CodeAt.sub body_at 265 1 (by decide)

theorem b54c8 (s : MachineState) (h : s.pc = 0x54c8) :
    fetch signImage s = some (.base (.LHU .x13 .x15 2)) := by
  rw [CodeAt.fetch_at body_at 266 0x0027d683#32 rfl s h];rfl

def b54ccCode : List (BitVec 32) := [
  0xfff70713#32, 0x01077733#32, 0x03071713#32, 0x03075713#32]
shrincs_block b54cc := symRun {noAlias := true} b54ccCode 0x54cc#64 4
theorem b54cc_at : CodeAt signImage 0x54cc#64 b54ccCode :=
  CodeAt.sub body_at 267 4 (by decide)

/-- The outside subtree can be empty when both heights are zero. -/
theorem both54b4_all {s : MachineState} {x y : ℕ}
    (pc : s.pc = 0x54b4 ∨ (s.pc = 0x5500 ∧ s.getReg .x17 = 0#64))
    (hx : s.getReg .x16 = addr x) (hy : s.getReg .x17 = addr y)
    (xs : x ≤ 65536) (ys : y ≤ 65536) :
    ∃ u, Readonly s u [.x16] 2 ∧ u.pc = 0x54bc ∧ u.getReg .x16 = addr (max x y) := by
  by_cases pos : 0 < x
  · exact both54b4 pc hx hy xs ys pos
  rcases pc with pc|⟨pc,_⟩
  · exact max54b4 pc hx hy xs ys
  have zero : x = 0 := by omega
  rw [max_eq_right (by omega : x ≤ y)]
  let a := b5500.res.toState s
  have sa : Readonly s a [] 1 := .pure (symRun_sound b5500 b5500_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have pa : a.pc = 0x54b8 := by
    change (if (!(addr 0).ult (s.getReg .x16)) then 0x54b8 else 0x5504) = _
    rw [hx,zero];rfl
  let b := b54b8.res.toState a
  have sb : Readonly a b [.x16] 1 :=
    .pure (symRun_sound b54b8 b54b8_at a pa (by trivial))
    rfl (SymState.regsPreserved rfl a _)
  exact ⟨b,sa.join sb le_rfl (by simp) (by simp),rfl,hy⟩

def b52e0Code : List (BitVec 32) := [
  0x00129393#32, 0x00329293#32, 0x407282b3#32, 0x005502b3#32]
shrincs_block b52e0 := symRun {noAlias := true} b52e0Code 0x52e0#64 4
theorem b52e0_at : CodeAt signImage 0x52e0#64 b52e0Code :=
  CodeAt.sub body_at 144 4 (by decide)

theorem b52f0 (s : MachineState) (h : s.pc = 0x52f0) :
    fetch signImage s = some (.base (.LHU .x5 .x5 4)) := by
  rw [CodeAt.fetch_at body_at 148 0x0042d283#32 rfl s h];rfl

def b51b0Code : List (BitVec 32) := [
  0x00161893#32, 0x00361293#32, 0x411288b3#32, 0x011508b3#32]
shrincs_block b51b0 := symRun {noAlias := true} b51b0Code 0x51b0#64 4
theorem b51b0_at : CodeAt signImage 0x51b0#64 b51b0Code :=
  CodeAt.sub body_at 68 4 (by decide)

theorem b51c0 (s : MachineState) (h : s.pc = 0x51c0) :
    fetch signImage s = some (.base (.LHU .x6 .x17 0)) := by
  rw [CodeAt.fetch_at body_at 72 0x0008d303#32 rfl s h];rfl

theorem b51c4 (s : MachineState) (h : s.pc = 0x51c4) :
    fetch signImage s = some (.base (.SH .x17 .x16 0)) := by
  rw [CodeAt.fetch_at body_at 73 0x01089023#32 rfl s h];rfl

theorem b51c8 (s : MachineState) (h : s.pc = 0x51c8) :
    fetch signImage s = some (.base (.LHU .x5 .x15 0)) := by
  rw [CodeAt.fetch_at body_at 74 0x0007d283#32 rfl s h];rfl

theorem b51cc (s : MachineState) (h : s.pc = 0x51cc) :
    fetch signImage s = some (.base (.SH .x15 .x6 2)) := by
  rw [CodeAt.fetch_at body_at 75 0x00679123#32 rfl s h];rfl

def b5200Code : List (BitVec 32) := [
  0x00183813#32]
shrincs_block b5200 := symRun {noAlias := true} b5200Code 0x5200#64 1
theorem b5200_at : CodeAt signImage 0x5200#64 b5200Code :=
  CodeAt.sub body_at 88 1 (by decide)

def b520cCode : List (BitVec 32) := [
  0x00128313#32]
shrincs_block b520c := symRun {noAlias := true} b520cCode 0x520c#64 1
theorem b520c_at : CodeAt signImage 0x520c#64 b520cCode :=
  CodeAt.sub body_at 91 1 (by decide)

theorem b5210 (s : MachineState) (h : s.pc = 0x5210) :
    fetch signImage s = some (.base (.SH .x15 .x6 4)) := by
  rw [CodeAt.fetch_at body_at 92 0x00679223#32 rfl s h];rfl

theorem b5214 (s : MachineState) (h : s.pc = 0x5214) :
    fetch signImage s = some (.base (.LHU .x5 .x17 2)) := by
  rw [CodeAt.fetch_at body_at 93 0x0028d283#32 rfl s h];rfl

def b5218Code : List (BitVec 32) := [
  0xfff80813#32, 0x006877b3#32, 0x03079793#32, 0x0307d793#32]
shrincs_block b5218 := symRun {noAlias := true} b5218Code 0x5218#64 4
theorem b5218_at : CodeAt signImage 0x5218#64 b5218Code :=
  CodeAt.sub body_at 94 4 (by decide)

def b5248Code : List (BitVec 32) := [
  0x00178793#32]
shrincs_block b5248 := symRun {noAlias := true} b5248Code 0x5248#64 1
theorem b5248_at : CodeAt signImage 0x5248#64 b5248Code :=
  CodeAt.sub body_at 106 1 (by decide)

theorem b524c (s : MachineState) (h : s.pc = 0x524c) :
    fetch signImage s = some (.base (.SH .x17 .x15 4)) := by
  rw [CodeAt.fetch_at body_at 107 0x00f89223#32 rfl s h];rfl

theorem b5250 (s : MachineState) (h : s.pc = 0x5250) :
    fetch signImage s = some (.base (.SH .x14 .x12 0)) := by
  rw [CodeAt.fetch_at body_at 108 0x00c71023#32 rfl s h];rfl

def b5254Code : List (BitVec 32) := [
  0x0e40006f#32]
shrincs_block b5254 := symRun {noAlias := true} b5254Code 0x5254#64 1
theorem b5254_at : CodeAt signImage 0x5254#64 b5254Code :=
  CodeAt.sub body_at 109 1 (by decide)

def b52a4Code : List (BitVec 32) := [
  0x00161893#32, 0x00361293#32, 0x411288b3#32, 0x011508b3#32]
shrincs_block b52a4 := symRun {noAlias := true} b52a4Code 0x52a4#64 4
theorem b52a4_at : CodeAt signImage 0x52a4#64 b52a4Code :=
  CodeAt.sub body_at 129 4 (by decide)

theorem b52b4 (s : MachineState) (h : s.pc = 0x52b4) :
    fetch signImage s = some (.base (.LHU .x5 .x17 2)) := by
  rw [CodeAt.fetch_at body_at 133 0x0028d283#32 rfl s h];rfl

theorem b52b8 (s : MachineState) (h : s.pc = 0x52b8) :
    fetch signImage s = some (.base (.SH .x16 .x5 0)) := by
  rw [CodeAt.fetch_at body_at 134 0x00581023#32 rfl s h];rfl

theorem b52bc (s : MachineState) (h : s.pc = 0x52bc) :
    fetch signImage s = some (.base (.SH .x17 .x15 2)) := by
  rw [CodeAt.fetch_at body_at 135 0x00f89123#32 rfl s h];rfl

theorem b52fc (s : MachineState) (h : s.pc = 0x52fc) :
    fetch signImage s = some (.base (.LHU .x5 .x17 0)) := by
  rw [CodeAt.fetch_at body_at 151 0x0008d283#32 rfl s h];rfl

def b5300Code : List (BitVec 32) := [
  0x00130313#32]
shrincs_block b5300 := symRun {noAlias := true} b5300Code 0x5300#64 1
theorem b5300_at : CodeAt signImage 0x5300#64 b5300Code :=
  CodeAt.sub body_at 152 1 (by decide)

theorem b5304 (s : MachineState) (h : s.pc = 0x5304) :
    fetch signImage s = some (.base (.SH .x16 .x6 4)) := by
  rw [CodeAt.fetch_at body_at 153 0x00681223#32 rfl s h];rfl

def b5440Code : List (BitVec 32) := [
  0x0017b793#32]
shrincs_block b5440 := symRun {noAlias := true} b5440Code 0x5440#64 1
theorem b5440_at : CodeAt signImage 0x5440#64 b5440Code :=
  CodeAt.sub body_at 232 1 (by decide)

def b5444Code : List (BitVec 32) := [
  0xfff78793#32, 0x0067f7b3#32, 0x03079793#32, 0x0307d793#32]
shrincs_block b5444 := symRun {noAlias := true} b5444Code 0x5444#64 4
theorem b5444_at : CodeAt signImage 0x5444#64 b5444Code :=
  CodeAt.sub body_at 233 4 (by decide)

def b545cCode : List (BitVec 32) := [
  0x00180813#32]
shrincs_block b545c := symRun {noAlias := true} b545cCode 0x545c#64 1
theorem b545c_at : CodeAt signImage 0x545c#64 b545cCode :=
  CodeAt.sub body_at 239 1 (by decide)

theorem b5460 (s : MachineState) (h : s.pc = 0x5460) :
    fetch signImage s = some (.base (.SH .x17 .x16 4)) := by
  rw [CodeAt.fetch_at body_at 240 0x01089223#32 rfl s h];rfl

theorem b5464 (s : MachineState) (h : s.pc = 0x5464) :
    fetch signImage s = some (.base (.SH .x14 .x12 2)) := by
  rw [CodeAt.fetch_at body_at 241 0x00c71123#32 rfl s h];rfl

theorem b52d8 (s : MachineState) (h : s.pc = 0x52d8) :
    fetch signImage s = some (.base (.LHU .x5 .x16 2)) := by
  rw [CodeAt.fetch_at body_at 142 0x00285283#32 rfl s h];rfl

def b52dcCode : List (BitVec 32) := [
  0x00028c63#32]
shrincs_block b52dc := symRun {noAlias := true} b52dcCode 0x52dc#64 1
theorem b52dc_at : CodeAt signImage 0x52dc#64 b52dcCode :=
  CodeAt.sub body_at 143 1 (by decide)

theorem b5430 (s : MachineState) (h : s.pc = 0x5430) :
    fetch signImage s = some (.base (.LHU .x5 .x16 2)) := by
  rw [CodeAt.fetch_at body_at 228 0x00285283#32 rfl s h];rfl

def b5434Code : List (BitVec 32) := [
  0xea0296e3#32]
shrincs_block b5434 := symRun {noAlias := true} b5434Code 0x5434#64 1
theorem b5434_at : CodeAt signImage 0x5434#64 b5434Code :=
  CodeAt.sub body_at 229 1 (by decide)

def b5438Code : List (BitVec 32) := [
  0xebdff06f#32]
shrincs_block b5438 := symRun {noAlias := true} b5438Code 0x5438#64 1
theorem b5438_at : CodeAt signImage 0x5438#64 b5438Code :=
  CodeAt.sub body_at 230 1 (by decide)

theorem second52d8 {s : MachineState} {d : Table} {n j i : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : Index n i) (hj : j ≤ n)
    (read : (z.2 i).high = j)
    (pc : s.pc = 0x52d8 ∨ (s.pc = 0x5430 ∧ s.getReg .x6 = 0#64))
    (ptr : s.getReg .x16 = addr (Memory.link d i .low)) :
    ∃ u, Readonly s u [.x5] 3 ∧
      u.pc = (if j = 0 then 0x52f4 else 0x52e0) ∧ u.getReg .x5 = addr j := by
  let a := (s.setReg .x5 (addr j)).setPC (s.pc+4#64)
  have sa : Readonly s a [.x5] 1 := by
    have f : fetch signImage s = some (.base (.LHU .x5 .x16 2)) := by
      rcases pc with p|⟨p,_⟩
      · exact b52d8 s p
      · exact b5430 s p
    have run := readField h hi .high f ptr
    rw [show value .high (z.2 i) = j from read] at run
    exact run
  rcases pc with pc|⟨pc,_⟩
  · have pa : a.pc = 0x52dc := by change s.pc + 4#64 = _;rw [pc];rfl
    let b := b52dc.res.toState a
    have sb : Readonly a b [] 1 :=
      .pure (symRun_sound b52dc b52dc_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    refine ⟨b,sa.join sb (by decide) (by simp) (by simp),?_,rfl⟩
    change (if addr j == 0#64 then 0x52f4 else 0x52e0) = _
    simp only [bit_true (h.short hj)]
  · have pa : a.pc = 0x5434 := by change s.pc + 4#64 = _;rw [pc];rfl
    let b := b5434.res.toState a
    have sb : Readonly a b [] 1 :=
      .pure (symRun_sound b5434 b5434_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have pb : b.pc = if j = 0 then 0x5438 else 0x52e0 := by
      change (if addr j != 0#64 then 0x52e0 else 0x5438) = _
      simp only [bit_false (h.short hj),ne_eq,ite_not]
    by_cases eq : j = 0
    · rw [if_pos eq] at pb ⊢
      let c := b5438.res.toState b
      have sc : Readonly b c [] 1 :=
        .pure (symRun_sound b5438 b5438_at b pb (by trivial)) rfl (SymState.regsPreserved rfl b _)
      have ab : Readonly s b [.x5] 2 := sa.join sb le_rfl (by simp) (by simp)
      exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩
    · rw [if_neg eq] at pb ⊢
      exact ⟨b,sa.join sb (by decide) (by simp) (by simp),pb,rfl⟩

theorem height52d8 {s : MachineState} {d : Table} {n j i : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : Index n i) (hj : j ≤ n)
    (read : (z.2 i).high = j)
    (pc : s.pc = 0x52d8 ∨ (s.pc = 0x5430 ∧ s.getReg .x6 = 0#64))
    (base : s.getReg .x10 = addr d.links) (ptr : s.getReg .x16 = addr (Memory.link d i .low)) :
    ∃ u, Readonly s u [.x5,.x7] 8 ∧ u.pc = 0x52f4 ∧
      u.getReg .x5 = addr (Links.ht z.2 j) := by
  obtain ⟨a,sa,pa,ax⟩ := second52d8 h hi hj read pc ptr
  by_cases empty : j = 0
  · rw [if_pos empty] at pa
    rw [Links.ht,if_pos empty]
    rw [empty] at ax
    exact ⟨a,sa.lift (by decide) (by simp),pa,ax⟩
  · rw [if_neg empty] at pa
    let b := b52e0.res.toState a
    have sb : Readonly a b [.x5,.x7] 4 :=
      .pure (symRun_sound b52e0 b52e0_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have addrB : b.getReg .x5 = addr (Memory.link d j .low) := by
      change a.getReg .x10 + ((a.getReg .x5 <<< 3) - (a.getReg .x5 <<< 1)) = _
      rw [sa.pres .x10 (by decide),base,ax,link_base]
    let c := (b.setReg .x5 (addr (Links.ht z.2 j))).setPC (b.pc+4#64)
    have sc : Readonly b c [.x5] 1 := readHeight (h.congr (sb.mem.trans sa.mem))
      ⟨by omega,hj⟩ (b52f0 b rfl) addrB
    have ab : Readonly s b [.x5,.x7] 7 := sa.join sb le_rfl (by simp) (by simp)
    exact ⟨c,ab.join sc le_rfl (by simp) (by simp),rfl,rfl⟩

theorem outerR {s : MachineState} {d : Table} {n r old : ℕ} {m : Links.Array}
    {a b c : Tree} {i j : Entry} {p : Slot}
    (h : RightArg n m a j b i c old)
    (rep : Realizes s d n (r,m)) (slot : SlotOK n p)
    (pc : s.pc = 0x5338)
    (base : s.getReg .x10 = addr d.links)
    (ptr : s.getReg .x11 = addr (pointer d p))
    (idJ : s.getReg .x12 = addr j.id)
    (idI : s.getReg .x13 = addr i.id)
    (ptrI : s.getReg .x14 = addr (Memory.link d i.id .low))
    : ∃ u, Action d n s u 48 ∧ u.pc = 0x53f4 ∧
      Realizes u d n (plug r p (Links.right m i.id)) := by
  obtain ⟨eval,inner,outer,legal,ne⟩ := h.rewire
  let v := edgeR m i.id j.id (root b)
  have ha := h.first.height
  have hb := h.middle.height
  have hc := h.last.height
  have hi : height (node b i c) < 2^16 := by rw [height];omega
  have hj : height (node a j (node b i c)) < 2^16 := by simp only [height];omega
  have li := legal.parts.2.1
  have ni : i.id < 2^16 := by have := h.indexI.2;have := rep.layout.1;omega
  have nj : j.id < 2^16 := by have := h.indexJ.2;have := rep.layout.1;omega
  have nb : root b < 2^16 := by have := h.middle.index;have := rep.layout.1;omega
  let w1 := b5338.res.toState s
  have q1 : Readonly s w1 [.x15,.x16] 4 :=
    .pure (symRun_sound b5338 b5338_at s pc (by trivial)) rfl (SymState.regsPreserved rfl s _)
  have m1 := rep.congr q1.mem
  have arg1_10 : s.getReg .x10 = addr d.links := base
  have arg1_12 : s.getReg .x12 = addr j.id := idJ
  have t_1_15 : w1.getReg .x15 = addr (Memory.link d j.id .low) := by
    change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
    rw [arg1_10,arg1_12,link_base]
  have arg2_15 : w1.getReg .x15 = addr (Memory.link d j.id .low) := t_1_15
  let w2 := (w1.setReg .x16 (addr (root b))).setPC (w1.pc+4#64)
  have q2 : Readonly w1 w2 [.x16] 1 := by
    have step := readField m1 h.indexJ .high (b5348 w1 rfl) arg2_15
    have elem : value .high (m j.id) = (root b) := by
      exact congrArg Cell.high h.data.low.1
    rw [elem] at step
    exact step
  have m2 := m1.congr q2.mem
  have t_2_16 : w2.getReg .x16 = addr (root b) := rfl
  have arg3_14 : w2.getReg .x14 = addr (Memory.link d i.id .low) := ptrI
  have arg3_16 : w2.getReg .x16 = addr (root b) := t_2_16
  let w3 := (writeH w2 (Memory.link d i.id .low) (root b)).setPC (w2.pc+4#64)
  have q3 : Action d n w2 w3 1 :=
    writeField rep.layout h.indexI .low (b534c w2 rfl) arg3_14 arg3_16 nb
  have m3 : Realizes w3 d n (r,setLeft m i.id (root b)) :=
    (m2.link h.indexI .low nb).congr rfl
  have arg4_15 : w3.getReg .x15 = addr (Memory.link d j.id .low) := arg2_15
  have arg4_13 : w3.getReg .x13 = addr i.id := idI
  let w4 := (writeH w3 (Memory.link d j.id .high) i.id).setPC (w3.pc+4#64)
  have q4 : Action d n w3 w4 1 :=
    writeField rep.layout h.indexJ .high (b5350 w3 rfl) arg4_15 arg4_13 ni
  have m4 : Realizes w4 d n (r,v) :=
    (m3.link h.indexJ .high ni).congr rfl
  have arg5_10 : w4.getReg .x10 = addr d.links := arg1_10
  have arg5_16 : w4.getReg .x16 = addr (root b) := arg3_16
  obtain ⟨w5,q5,pc5,val5⟩ := height5354 m4 h.middle.index
    rfl arg5_10 arg5_16
  rw [inner.low.ht_eq li.parts.1] at val5
  have m5 := m4.congr q5.mem
  have arg6_14 : w5.getReg .x14 = addr (Memory.link d i.id .low) := ((q5.pres .x14 (by decide)).trans arg3_14)
  let w6 := (w5.setReg .x17 (addr (root c))).setPC (w5.pc+4#64)
  have q6 : Readonly w5 w6 [.x17] 1 := by
    have step := readField m5 h.indexI .high (b536c w5 pc5) arg6_14
    have elem : value .high (v i.id) = (root c) := by
      exact congrArg Cell.high inner.root
    rw [elem] at step
    exact step
  have m6 := m5.congr q6.mem
  have pc6 : w6.pc = 0x5370 := by
    change w5.pc + 4#64 = _
    rw [pc5];rfl
  have t_6_17 : w6.getReg .x17 = addr (root c) := rfl
  have arg7_10 : w6.getReg .x10 = addr d.links := ((q5.pres .x10 (by decide)).trans arg5_10)
  have arg7_17 : w6.getReg .x17 = addr (root c) := t_6_17
  obtain ⟨w7,q7,pc7,val7⟩ := height5370 m6 h.last.index
    pc6 arg7_10 arg7_17
  rw [inner.high.ht_eq li.parts.2.1] at val7
  have m7 := m6.congr q7.mem
  have arg8_16 : w7.getReg .x16 = addr (height b) := ((q7.pres .x16 (by decide)).trans val5)
  have arg8_17 : w7.getReg .x17 = addr (height c) := val7
  obtain ⟨w8,q8,pc8,val8⟩ := max5388
    pc7 arg8_16 arg8_17
    (by omega) (by omega)
  have m8 := m7.congr q8.mem
  have arg9_15 : w8.getReg .x15 = addr (Memory.link d j.id .low) := ((q8.pres .x15 (by decide)).trans ((q7.pres .x15 (by decide)).trans ((q5.pres .x15 (by decide)).trans arg4_15)))
  let w9 := (w8.setReg .x15 (addr (root a))).setPC (w8.pc+4#64)
  have q9 : Readonly w8 w9 [.x15] 1 := by
    have step := readField m8 h.indexJ .low (b5390 w8 pc8) arg9_15
    have elem : value .low (v j.id) = (root a) := by
      change (v j.id).low = _;unfold v edgeR setRight;rw [read_put];exact congrArg Cell.low (show setLeft m i.id (root b) j.id = _ from (read_other ne.symm ..).trans h.data.low.1)
    rw [elem] at step
    exact step
  have m9 := m8.congr q9.mem
  have pc9 : w9.pc = 0x5394 := by
    change w8.pc + 4#64 = _
    rw [pc8];rfl
  have t_9_15 : w9.getReg .x15 = addr (root a) := rfl
  let w10 := b5394.res.toState w9
  have q10 : Readonly w9 w10 [.x16] 1 :=
    .pure (symRun_sound b5394 b5394_at w9 pc9 (by trivial)) rfl (SymState.regsPreserved rfl w9 _)
  have m10 := m9.congr q10.mem
  have arg10_16 : w9.getReg .x16 = addr (max (height b) (height c)) := val8
  have t_10_16 : w10.getReg .x16 = addr (height (node b i c)) := by
    change w9.getReg .x16 + 1#64 = _
    rw [arg10_16,add1]
    rfl
  have arg11_14 : w10.getReg .x14 = addr (Memory.link d i.id .low) := ((q8.pres .x14 (by decide)).trans ((q7.pres .x14 (by decide)).trans arg6_14))
  have arg11_16 : w10.getReg .x16 = addr (height (node b i c)) := t_10_16
  let w11 := (writeH w10 (Memory.link d i.id .height) (height (node b i c))).setPC (w10.pc+4#64)
  have q11 : Action d n w10 w11 1 :=
    writeField rep.layout h.indexI .height (b5398 w10 rfl) arg11_14 arg11_16 hi
  have m11 : Realizes w11 d n (r,Links.fix v i.id) :=
    (m10.fix h.indexI inner li hi).congr rfl
  have arg12_10 : w11.getReg .x10 = addr d.links := ((q8.pres .x10 (by decide)).trans ((q7.pres .x10 (by decide)).trans arg7_10))
  have arg12_15 : w11.getReg .x15 = addr (root a) := t_9_15
  obtain ⟨w12,q12,pc12,val12⟩ := height539c m11 h.first.index
    rfl arg12_10 arg12_15
  rw [outer.low.ht_eq legal.parts.1] at val12
  have m12 := m11.congr q12.mem
  let w13 := b53bc.res.toState w12
  have q13 : Readonly w12 w13 [.x13] 1 :=
    .pure (symRun_sound b53bc b53bc_at w12 pc12 (by trivial)) rfl (SymState.regsPreserved rfl w12 _)
  have m13 := m12.congr q13.mem
  have arg13_13 : w12.getReg .x13 = addr i.id := ((q12.pres .x13 (by decide)).trans ((q8.pres .x13 (by decide)).trans ((q7.pres .x13 (by decide)).trans ((q5.pres .x13 (by decide)).trans arg4_13))))
  have t_13_13 : w13.getReg .x13 = 0#64 := by
    change (if (w12.getReg .x13).ult 1#64 then 1#64 else 0#64) = _
    rw [arg13_13,nonnull h.indexI rep.layout.1]
  let w14 := b53c0.res.toState w13
  have q14 : Readonly w13 w14 [.x13] 4 :=
    .pure (symRun_sound b53c0 b53c0_at w13 rfl (by trivial)) rfl (SymState.regsPreserved rfl w13 _)
  have m14 := m13.congr q14.mem
  have arg14_13 : w13.getReg .x13 = 0#64 := t_13_13
  have arg14_16 : w13.getReg .x16 = addr (height (node b i c)) := ((q12.pres .x16 (by decide)).trans arg11_16)
  have t_14_13 : w14.getReg .x13 = addr (height (node b i c)) := by
    change masked ((w13.getReg .x13 + (-1#64)) &&& w13.getReg .x16) = _
    rw [arg14_13,arg14_16,restored hi]
  have arg15_14 : w14.getReg .x14 = addr (height a) := val12
  have arg15_13 : w14.getReg .x13 = addr (height (node b i c)) := t_14_13
  obtain ⟨w15,q15,pc15,val15⟩ := max53d0
    rfl arg15_14 arg15_13
    (by omega) (by omega)
  have m15 := m14.congr q15.mem
  have arg16_14 : w15.getReg .x14 = addr (max (height a) (height (node b i c))) := val15
  have arg16_10 : w15.getReg .x10 = addr d.links := ((q15.pres .x10 (by decide)).trans ((q12.pres .x10 (by decide)).trans arg12_10))
  have arg16_12 : w15.getReg .x12 = addr j.id := ((q15.pres .x12 (by decide)).trans ((q12.pres .x12 (by decide)).trans ((q8.pres .x12 (by decide)).trans ((q7.pres .x12 (by decide)).trans ((q5.pres .x12 (by decide)).trans arg1_12)))))
  let w16 := b53d8.res.toState w15
  have q16 : Readonly w15 w16 [.x10,.x13,.x14,.x15] 5 :=
    .pure (symRun_sound b53d8 b53d8_at w15 pc15 (by trivial)) rfl (SymState.regsPreserved rfl w15 _)
  have m16 := m15.congr q16.mem
  have valJ : w16.getReg .x14 = addr (height (node a j (node b i c))) := by
    change w15.getReg .x14 + 1#64 = _
    rw [arg16_14,add1];rfl
  have ptrJ : w16.getReg .x10 = addr (Memory.link d j.id .low) := by
    change w15.getReg .x10 + ((w15.getReg .x12 <<< 3) - (w15.getReg .x12 <<< 1)) = _
    rw [arg16_10,arg16_12,link_base]
  have arg17_10 : w16.getReg .x10 = addr (Memory.link d j.id .low) := ptrJ
  have arg17_14 : w16.getReg .x14 = addr (height (node a j (node b i c))) := valJ
  let w17 := (writeH w16 (Memory.link d j.id .height) (height (node a j (node b i c)))).setPC (w16.pc+4#64)
  have q17 : Action d n w16 w17 1 :=
    writeField rep.layout h.indexJ .height (b53ec w16 rfl) arg17_10 arg17_14 hj
  have m17 : Realizes w17 d n (r,Links.fix (Links.fix v i.id) j.id) :=
    (m16.fix h.indexJ outer legal hj).congr rfl
  have arg18_11 : w17.getReg .x11 = addr (pointer d p) := ((q15.pres .x11 (by decide)).trans ((q12.pres .x11 (by decide)).trans ((q8.pres .x11 (by decide)).trans ((q7.pres .x11 (by decide)).trans ((q5.pres .x11 (by decide)).trans ptr)))))
  have arg18_12 : w17.getReg .x12 = addr j.id := arg16_12
  let w18 := (writeH w17 (pointer d p) j.id).setPC (w17.pc+4#64)
  have q18 : Action d n w17 w18 1 :=
    writeSlot rep.layout slot (b53f0 w17 rfl) arg18_11 arg18_12 nj
  have m18 : Realizes w18 d n (plug r p (j.id,Links.fix (Links.fix v i.id) j.id)) :=
    (m17.plug slot nj).congr rfl
  have done : w18.pc = 0x53f4 := rfl
  have run : Action d n s w18 48 :=
    ((((((((((((((((((q1.act (by simp [changed])).join
      (q2.act (by simp [changed]))).join
      q3).join
      q4).join
      (q5.act (by simp [changed]))).join
      (q6.act (by simp [changed]))).join
      (q7.act (by simp [changed]))).join
      (q8.act (by simp [changed]))).join
      (q9.act (by simp [changed]))).join
      (q10.act (by simp [changed]))).join
      q11).join
      (q12.act (by simp [changed]))).join
      (q13.act (by simp [changed]))).join
      (q14.act (by simp [changed]))).join
      (q15.act (by simp [changed]))).join
      (q16.act (by simp [changed]))).join
      q17).join
      q18).lift (by decide)
  rw [eval]
  exact ⟨w18,run,done,m18⟩

theorem outerL {s : MachineState} {d : Table} {n r old : ℕ} {m : Links.Array}
    {a b c : Tree} {i j : Entry} {p : Slot}
    (h : LeftArg n m a i b j c old)
    (rep : Realizes s d n (r,m)) (slot : SlotOK n p)
    (pc : s.pc = 0x5468)
    (pivot : s.getReg .x5 = addr (root b))
    (base : s.getReg .x10 = addr d.links)
    (ptr : s.getReg .x11 = addr (pointer d p))
    (idJ : s.getReg .x12 = addr j.id)
    (idI : s.getReg .x13 = addr i.id)
    (ptrI : s.getReg .x14 = addr (Memory.link d i.id .low))
    : ∃ u, Action d n s u 48 ∧ u.pc = 0x53f4 ∧
      Realizes u d n (plug r p (Links.left m i.id)) := by
  obtain ⟨eval,inner,outer,legal,ne⟩ := h.rewire
  let v := edgeL m i.id j.id (root b)
  have ha := h.first.height
  have hb := h.middle.height
  have hc := h.last.height
  have hi : height (node a i b) < 2^16 := by rw [height];omega
  have hj : height (node (node a i b) j c) < 2^16 := by simp only [height];omega
  have li := legal.parts.1
  have ni : i.id < 2^16 := by have := h.indexI.2;have := rep.layout.1;omega
  have nj : j.id < 2^16 := by have := h.indexJ.2;have := rep.layout.1;omega
  have nb : root b < 2^16 := by have := h.middle.index;have := rep.layout.1;omega
  let w1 := b5468.res.toState s
  have q1 : Readonly s w1 [.x15,.x16] 4 :=
    .pure (symRun_sound b5468 b5468_at s pc (by trivial)) rfl (SymState.regsPreserved rfl s _)
  have m1 := rep.congr q1.mem
  have arg1_10 : s.getReg .x10 = addr d.links := base
  have arg1_12 : s.getReg .x12 = addr j.id := idJ
  have t_1_15 : w1.getReg .x15 = addr (Memory.link d j.id .low) := by
    change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
    rw [arg1_10,arg1_12,link_base]
  have arg2_15 : w1.getReg .x15 = addr (Memory.link d j.id .low) := t_1_15
  have arg2_13 : w1.getReg .x13 = addr i.id := idI
  let w2 := (writeH w1 (Memory.link d j.id .low) i.id).setPC (w1.pc+4#64)
  have q2 : Action d n w1 w2 1 :=
    writeField rep.layout h.indexJ .low (b5478 w1 rfl) arg2_15 arg2_13 ni
  have m2 : Realizes w2 d n (r,setLeft m j.id i.id) :=
    (m1.link h.indexJ .low ni).congr rfl
  have arg3_14 : w2.getReg .x14 = addr (Memory.link d i.id .low) := ptrI
  let w3 := (w2.setReg .x16 (addr (root a))).setPC (w2.pc+4#64)
  have q3 : Readonly w2 w3 [.x16] 1 := by
    have step := readField m2 h.indexI .low (b547c w2 rfl) arg3_14
    have elem : value .low ((setLeft m j.id i.id) i.id) = (root a) := by
      change (setLeft m j.id i.id i.id).low = _;unfold setLeft;rw [read_other ne];exact congrArg Cell.low h.data.root
    rw [elem] at step
    exact step
  have m3 := m2.congr q3.mem
  have t_3_16 : w3.getReg .x16 = addr (root a) := rfl
  have arg4_14 : w3.getReg .x14 = addr (Memory.link d i.id .low) := arg3_14
  have arg4_5 : w3.getReg .x5 = addr (root b) := pivot
  let w4 := (writeH w3 (Memory.link d i.id .high) (root b)).setPC (w3.pc+4#64)
  have q4 : Action d n w3 w4 1 :=
    writeField rep.layout h.indexI .high (b5480 w3 rfl) arg4_14 arg4_5 nb
  have m4 : Realizes w4 d n (r,v) :=
    (m3.link h.indexI .high nb).congr rfl
  have arg5_10 : w4.getReg .x10 = addr d.links := arg1_10
  have arg5_16 : w4.getReg .x16 = addr (root a) := t_3_16
  obtain ⟨w5,q5,pc5,val5⟩ := height5484 m4 h.first.index
    rfl arg5_10 arg5_16
  rw [inner.low.ht_eq li.parts.1] at val5
  have m5 := m4.congr q5.mem
  have arg6_10 : w5.getReg .x10 = addr d.links := ((q5.pres .x10 (by decide)).trans arg5_10)
  have arg6_5 : w5.getReg .x5 = addr (root b) := ((q5.pres .x5 (by decide)).trans arg4_5)
  obtain ⟨w6,q6,pc6,val6⟩ := height549c m5 h.middle.index
    pc5 arg6_10 arg6_5
  rw [inner.high.ht_eq li.parts.2.1] at val6
  have m6 := m5.congr q6.mem
  have arg7_16 : w6.getReg .x16 = addr (height a) := ((q6.pres .x16 (by decide)).trans val5)
  have arg7_17 : w6.getReg .x17 = addr (height b) := val6
  obtain ⟨w7,q7,pc7,val7⟩ := both54b4_all
    pc6 arg7_16 arg7_17
    (by omega) (by omega)
  have m7 := m6.congr q7.mem
  let w8 := b54bc.res.toState w7
  have q8 : Readonly w7 w8 [.x16] 1 :=
    .pure (symRun_sound b54bc b54bc_at w7 pc7 (by trivial)) rfl (SymState.regsPreserved rfl w7 _)
  have m8 := m7.congr q8.mem
  have arg8_16 : w7.getReg .x16 = addr (max (height a) (height b)) := val7
  have t_8_16 : w8.getReg .x16 = addr (height (node a i b)) := by
    change w7.getReg .x16 + 1#64 = _
    rw [arg8_16,add1]
    rfl
  have arg9_14 : w8.getReg .x14 = addr (Memory.link d i.id .low) := ((q7.pres .x14 (by decide)).trans ((q6.pres .x14 (by decide)).trans ((q5.pres .x14 (by decide)).trans arg4_14)))
  have arg9_16 : w8.getReg .x16 = addr (height (node a i b)) := t_8_16
  let w9 := (writeH w8 (Memory.link d i.id .height) (height (node a i b))).setPC (w8.pc+4#64)
  have q9 : Action d n w8 w9 1 :=
    writeField rep.layout h.indexI .height (b54c0 w8 rfl) arg9_14 arg9_16 hi
  have m9 : Realizes w9 d n (r,Links.fix v i.id) :=
    (m8.fix h.indexI inner li hi).congr rfl
  let w10 := b54c4.res.toState w9
  have q10 : Readonly w9 w10 [.x14] 1 :=
    .pure (symRun_sound b54c4 b54c4_at w9 rfl (by trivial)) rfl (SymState.regsPreserved rfl w9 _)
  have m10 := m9.congr q10.mem
  have arg10_13 : w9.getReg .x13 = addr i.id := ((q7.pres .x13 (by decide)).trans ((q6.pres .x13 (by decide)).trans ((q5.pres .x13 (by decide)).trans arg2_13)))
  have t_10_14 : w10.getReg .x14 = 0#64 := by
    change (if (w9.getReg .x13).ult 1#64 then 1#64 else 0#64) = _
    rw [arg10_13,nonnull h.indexI rep.layout.1]
  have arg11_15 : w10.getReg .x15 = addr (Memory.link d j.id .low) := ((q7.pres .x15 (by decide)).trans ((q6.pres .x15 (by decide)).trans ((q5.pres .x15 (by decide)).trans arg2_15)))
  let w11 := (w10.setReg .x13 (addr (root c))).setPC (w10.pc+4#64)
  have q11 : Readonly w10 w11 [.x13] 1 := by
    have step := readField m10 h.indexJ .high (b54c8 w10 rfl) arg11_15
    have elem : value .high ((Links.fix v i.id) j.id) = (root c) := by
      exact congrArg Cell.high outer.root
    rw [elem] at step
    exact step
  have m11 := m10.congr q11.mem
  have t_11_13 : w11.getReg .x13 = addr (root c) := rfl
  let w12 := b54cc.res.toState w11
  have q12 : Readonly w11 w12 [.x14] 4 :=
    .pure (symRun_sound b54cc b54cc_at w11 rfl (by trivial)) rfl (SymState.regsPreserved rfl w11 _)
  have m12 := m11.congr q12.mem
  have arg12_14 : w11.getReg .x14 = 0#64 := t_10_14
  have arg12_16 : w11.getReg .x16 = addr (height (node a i b)) := arg9_16
  have t_12_14 : w12.getReg .x14 = addr (height (node a i b)) := by
    change masked ((w11.getReg .x14 + (-1#64)) &&& w11.getReg .x16) = _
    rw [arg12_14,arg12_16,restored hi]
  have arg13_10 : w12.getReg .x10 = addr d.links := ((q7.pres .x10 (by decide)).trans ((q6.pres .x10 (by decide)).trans arg6_10))
  have arg13_13 : w12.getReg .x13 = addr (root c) := t_11_13
  obtain ⟨w13,q13,pc13,val13⟩ := height54dc m12 h.last.index
    rfl arg13_10 arg13_13
  rw [outer.high.ht_eq legal.parts.2.1] at val13
  have m13 := m12.congr q13.mem
  have arg14_14 : w13.getReg .x14 = addr (height (node a i b)) := ((q13.pres .x14 (by decide)).trans t_12_14)
  have arg14_13 : w13.getReg .x13 = addr (height c) := val13
  obtain ⟨w14,q14,pc14,val14⟩ := max54f4
    pc13 arg14_14 arg14_13
    (by omega) (by omega)
  have m14 := m13.congr q14.mem
  have arg15_14 : w14.getReg .x14 = addr (max (height (node a i b)) (height c)) := val14
  have arg15_10 : w14.getReg .x10 = addr d.links := ((q14.pres .x10 (by decide)).trans ((q13.pres .x10 (by decide)).trans arg13_10))
  have arg15_12 : w14.getReg .x12 = addr j.id := ((q14.pres .x12 (by decide)).trans ((q13.pres .x12 (by decide)).trans ((q7.pres .x12 (by decide)).trans ((q6.pres .x12 (by decide)).trans ((q5.pres .x12 (by decide)).trans arg1_12)))))
  let w15 := b53d8.res.toState w14
  have q15 : Readonly w14 w15 [.x10,.x13,.x14,.x15] 5 :=
    .pure (symRun_sound b53d8 b53d8_at w14 pc14 (by trivial)) rfl (SymState.regsPreserved rfl w14 _)
  have m15 := m14.congr q15.mem
  have valJ : w15.getReg .x14 = addr (height (node (node a i b) j c)) := by
    change w14.getReg .x14 + 1#64 = _
    rw [arg15_14,add1];rfl
  have ptrJ : w15.getReg .x10 = addr (Memory.link d j.id .low) := by
    change w14.getReg .x10 + ((w14.getReg .x12 <<< 3) - (w14.getReg .x12 <<< 1)) = _
    rw [arg15_10,arg15_12,link_base]
  have arg16_10 : w15.getReg .x10 = addr (Memory.link d j.id .low) := ptrJ
  have arg16_14 : w15.getReg .x14 = addr (height (node (node a i b) j c)) := valJ
  let w16 := (writeH w15 (Memory.link d j.id .height) (height (node (node a i b) j c))).setPC (w15.pc+4#64)
  have q16 : Action d n w15 w16 1 :=
    writeField rep.layout h.indexJ .height (b53ec w15 rfl) arg16_10 arg16_14 hj
  have m16 : Realizes w16 d n (r,Links.fix (Links.fix v i.id) j.id) :=
    (m15.fix h.indexJ outer legal hj).congr rfl
  have arg17_11 : w16.getReg .x11 = addr (pointer d p) := ((q14.pres .x11 (by decide)).trans ((q13.pres .x11 (by decide)).trans ((q7.pres .x11 (by decide)).trans ((q6.pres .x11 (by decide)).trans ((q5.pres .x11 (by decide)).trans ptr)))))
  have arg17_12 : w16.getReg .x12 = addr j.id := arg15_12
  let w17 := (writeH w16 (pointer d p) j.id).setPC (w16.pc+4#64)
  have q17 : Action d n w16 w17 1 :=
    writeSlot rep.layout slot (b53f0 w16 rfl) arg17_11 arg17_12 nj
  have m17 : Realizes w17 d n (plug r p (j.id,Links.fix (Links.fix v i.id) j.id)) :=
    (m16.plug slot nj).congr rfl
  have done : w17.pc = 0x53f4 := rfl
  have run : Action d n s w17 48 :=
    (((((((((((((((((q1.act (by simp [changed])).join
      q2).join
      (q3.act (by simp [changed]))).join
      q4).join
      (q5.act (by simp [changed]))).join
      (q6.act (by simp [changed]))).join
      (q7.act (by simp [changed]))).join
      (q8.act (by simp [changed]))).join
      q9).join
      (q10.act (by simp [changed]))).join
      (q11.act (by simp [changed]))).join
      (q12.act (by simp [changed]))).join
      (q13.act (by simp [changed]))).join
      (q14.act (by simp [changed]))).join
      (q15.act (by simp [changed]))).join
      q16).join
      q17).lift (by decide)
  rw [eval]
  exact ⟨w17,run,done,m17⟩

theorem innerL {s : MachineState} {d : Table} {n r old : ℕ} {m : Links.Array}
    {a b c : Tree} {i j : Entry} {k : ℕ}
    (h : LeftArg n m a i b j c old)
    (rep : Realizes s d n (r,m)) (ik : Index n k)
    (pc : s.pc = 0x51b0)
    (base : s.getReg .x10 = addr d.links)
    (idJ : s.getReg .x12 = addr j.id)
    (ptrK : s.getReg .x14 = addr (Memory.link d k .low))
    (ptrI : s.getReg .x15 = addr (Memory.link d i.id .low))
    (idI : s.getReg .x16 = addr i.id)
    : ∃ u, Action d n s u 50 ∧ u.pc = 0x5338 ∧
      Realizes u d n (r,setLeft (Links.left m i.id).2 k (Links.left m i.id).1) ∧
      u.getReg .x10 = addr d.links ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = addr j.id ∧ u.getReg .x13 = s.getReg .x13 ∧
      u.getReg .x14 = addr (Memory.link d k .low) := by
  obtain ⟨eval,inner,outer,legal,ne⟩ := h.rewire
  let v := edgeL m i.id j.id (root b)
  have ha := h.first.height
  have hb := h.middle.height
  have hc := h.last.height
  have hi : height (node a i b) < 2^16 := by rw [height];omega
  have hj : height (node (node a i b) j c) < 2^16 := by simp only [height];omega
  have li := legal.parts.1
  have ni : i.id < 2^16 := by have := h.indexI.2;have := rep.layout.1;omega
  have nj : j.id < 2^16 := by have := h.indexJ.2;have := rep.layout.1;omega
  have nb : root b < 2^16 := by have := h.middle.index;have := rep.layout.1;omega
  let w1 := b51b0.res.toState s
  have q1 : Readonly s w1 [.x17,.x5] 4 :=
    .pure (symRun_sound b51b0 b51b0_at s pc (by trivial)) rfl (SymState.regsPreserved rfl s _)
  have m1 := rep.congr q1.mem
  have arg1_10 : s.getReg .x10 = addr d.links := base
  have arg1_12 : s.getReg .x12 = addr j.id := idJ
  have t_1_17 : w1.getReg .x17 = addr (Memory.link d j.id .low) := by
    change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
    rw [arg1_10,arg1_12,link_base]
  have arg2_17 : w1.getReg .x17 = addr (Memory.link d j.id .low) := t_1_17
  let w2 := (w1.setReg .x6 (addr (root b))).setPC (w1.pc+4#64)
  have q2 : Readonly w1 w2 [.x6] 1 := by
    have step := readField m1 h.indexJ .low (b51c0 w1 rfl) arg2_17
    have elem : value .low (m j.id) = (root b) := by
      exact congrArg Cell.low h.data.high.1
    rw [elem] at step
    exact step
  have m2 := m1.congr q2.mem
  have t_2_6 : w2.getReg .x6 = addr (root b) := rfl
  have arg3_17 : w2.getReg .x17 = addr (Memory.link d j.id .low) := arg2_17
  have arg3_16 : w2.getReg .x16 = addr i.id := idI
  let w3 := (writeH w2 (Memory.link d j.id .low) i.id).setPC (w2.pc+4#64)
  have q3 : Action d n w2 w3 1 :=
    writeField rep.layout h.indexJ .low (b51c4 w2 rfl) arg3_17 arg3_16 ni
  have m3 : Realizes w3 d n (r,setLeft m j.id i.id) :=
    (m2.link h.indexJ .low ni).congr rfl
  have arg4_15 : w3.getReg .x15 = addr (Memory.link d i.id .low) := ptrI
  let w4 := (w3.setReg .x5 (addr (root a))).setPC (w3.pc+4#64)
  have q4 : Readonly w3 w4 [.x5] 1 := by
    have step := readField m3 h.indexI .low (b51c8 w3 rfl) arg4_15
    have elem : value .low ((setLeft m j.id i.id) i.id) = (root a) := by
      change (setLeft m j.id i.id i.id).low = _;unfold setLeft;rw [read_other ne];exact congrArg Cell.low h.data.root
    rw [elem] at step
    exact step
  have m4 := m3.congr q4.mem
  have t_4_5 : w4.getReg .x5 = addr (root a) := rfl
  have arg5_15 : w4.getReg .x15 = addr (Memory.link d i.id .low) := arg4_15
  have arg5_6 : w4.getReg .x6 = addr (root b) := t_2_6
  let w5 := (writeH w4 (Memory.link d i.id .high) (root b)).setPC (w4.pc+4#64)
  have q5 : Action d n w4 w5 1 :=
    writeField rep.layout h.indexI .high (b51cc w4 rfl) arg5_15 arg5_6 nb
  have m5 : Realizes w5 d n (r,v) :=
    (m4.link h.indexI .high nb).congr rfl
  have arg6_10 : w5.getReg .x10 = addr d.links := arg1_10
  have arg6_5 : w5.getReg .x5 = addr (root a) := t_4_5
  obtain ⟨w6,q6,pc6,val6⟩ := height51d0 m5 h.first.index
    rfl arg6_10 arg6_5
  rw [inner.low.ht_eq li.parts.1] at val6
  have m6 := m5.congr q6.mem
  have arg7_10 : w6.getReg .x10 = addr d.links := ((q6.pres .x10 (by decide)).trans arg6_10)
  have arg7_6 : w6.getReg .x6 = addr (root b) := ((q6.pres .x6 (by decide)).trans arg5_6)
  obtain ⟨w7,q7,pc7,val7⟩ := height51e8 m6 h.middle.index
    pc6 arg7_10 arg7_6
  rw [inner.high.ht_eq li.parts.2.1] at val7
  have m7 := m6.congr q7.mem
  let w8 := b5200.res.toState w7
  have q8 : Readonly w7 w8 [.x16] 1 :=
    .pure (symRun_sound b5200 b5200_at w7 pc7 (by trivial)) rfl (SymState.regsPreserved rfl w7 _)
  have m8 := m7.congr q8.mem
  have arg8_16 : w7.getReg .x16 = addr i.id := ((q7.pres .x16 (by decide)).trans ((q6.pres .x16 (by decide)).trans arg3_16))
  have t_8_16 : w8.getReg .x16 = 0#64 := by
    change (if (w7.getReg .x16).ult 1#64 then 1#64 else 0#64) = _
    rw [arg8_16,nonnull h.indexI rep.layout.1]
  have arg9_5 : w8.getReg .x5 = addr (height a) := ((q7.pres .x5 (by decide)).trans val6)
  have arg9_6 : w8.getReg .x6 = addr (height b) := val7
  obtain ⟨w9,q9,pc9,val9⟩ := max5204
    rfl arg9_5 arg9_6
    (by omega) (by omega)
  have m9 := m8.congr q9.mem
  let w10 := b520c.res.toState w9
  have q10 : Readonly w9 w10 [.x6] 1 :=
    .pure (symRun_sound b520c b520c_at w9 pc9 (by trivial)) rfl (SymState.regsPreserved rfl w9 _)
  have m10 := m9.congr q10.mem
  have arg10_5 : w9.getReg .x5 = addr (max (height a) (height b)) := val9
  have t_10_6 : w10.getReg .x6 = addr (height (node a i b)) := by
    change w9.getReg .x5 + 1#64 = _
    rw [arg10_5,add1]
    rfl
  have arg11_15 : w10.getReg .x15 = addr (Memory.link d i.id .low) := ((q9.pres .x15 (by decide)).trans ((q7.pres .x15 (by decide)).trans ((q6.pres .x15 (by decide)).trans arg5_15)))
  have arg11_6 : w10.getReg .x6 = addr (height (node a i b)) := t_10_6
  let w11 := (writeH w10 (Memory.link d i.id .height) (height (node a i b))).setPC (w10.pc+4#64)
  have q11 : Action d n w10 w11 1 :=
    writeField rep.layout h.indexI .height (b5210 w10 rfl) arg11_15 arg11_6 hi
  have m11 : Realizes w11 d n (r,Links.fix v i.id) :=
    (m10.fix h.indexI inner li hi).congr rfl
  have arg12_17 : w11.getReg .x17 = addr (Memory.link d j.id .low) := ((q9.pres .x17 (by decide)).trans ((q7.pres .x17 (by decide)).trans ((q6.pres .x17 (by decide)).trans arg3_17)))
  let w12 := (w11.setReg .x5 (addr (root c))).setPC (w11.pc+4#64)
  have q12 : Readonly w11 w12 [.x5] 1 := by
    have step := readField m11 h.indexJ .high (b5214 w11 rfl) arg12_17
    have elem : value .high ((Links.fix v i.id) j.id) = (root c) := by
      exact congrArg Cell.high outer.root
    rw [elem] at step
    exact step
  have m12 := m11.congr q12.mem
  have t_12_5 : w12.getReg .x5 = addr (root c) := rfl
  let w13 := b5218.res.toState w12
  have q13 : Readonly w12 w13 [.x16,.x15] 4 :=
    .pure (symRun_sound b5218 b5218_at w12 rfl (by trivial)) rfl (SymState.regsPreserved rfl w12 _)
  have m13 := m12.congr q13.mem
  have arg13_16 : w12.getReg .x16 = 0#64 := ((q9.pres .x16 (by decide)).trans t_8_16)
  have arg13_6 : w12.getReg .x6 = addr (height (node a i b)) := arg11_6
  have t_13_15 : w13.getReg .x15 = addr (height (node a i b)) := by
    change masked ((w12.getReg .x16 + (-1#64)) &&& w12.getReg .x6) = _
    rw [arg13_16,arg13_6,restored hi]
  have arg14_10 : w13.getReg .x10 = addr d.links := ((q9.pres .x10 (by decide)).trans ((q7.pres .x10 (by decide)).trans arg7_10))
  have arg14_5 : w13.getReg .x5 = addr (root c) := t_12_5
  obtain ⟨w14,q14,pc14,val14⟩ := height5228 m13 h.last.index
    rfl arg14_10 arg14_5
  rw [outer.high.ht_eq legal.parts.2.1] at val14
  have m14 := m13.congr q14.mem
  have arg15_15 : w14.getReg .x15 = addr (height (node a i b)) := ((q14.pres .x15 (by decide)).trans t_13_15)
  have arg15_16 : w14.getReg .x16 = addr (height c) := val14
  obtain ⟨w15,q15,pc15,val15⟩ := both5240
    pc14 arg15_15 arg15_16
    (by omega) (by omega) (by rw [height];omega)
  have m15 := m14.congr q15.mem
  let w16 := b5248.res.toState w15
  have q16 : Readonly w15 w16 [.x15] 1 :=
    .pure (symRun_sound b5248 b5248_at w15 pc15 (by trivial)) rfl (SymState.regsPreserved rfl w15 _)
  have m16 := m15.congr q16.mem
  have arg16_15 : w15.getReg .x15 = addr (max (height (node a i b)) (height c)) := val15
  have t_16_15 : w16.getReg .x15 = addr (height (node (node a i b) j c)) := by
    change w15.getReg .x15 + 1#64 = _
    rw [arg16_15,add1]
    rfl
  have arg17_17 : w16.getReg .x17 = addr (Memory.link d j.id .low) := ((q15.pres .x17 (by decide)).trans ((q14.pres .x17 (by decide)).trans arg12_17))
  have arg17_15 : w16.getReg .x15 = addr (height (node (node a i b) j c)) := t_16_15
  let w17 := (writeH w16 (Memory.link d j.id .height) (height (node (node a i b) j c))).setPC (w16.pc+4#64)
  have q17 : Action d n w16 w17 1 :=
    writeField rep.layout h.indexJ .height (b524c w16 rfl) arg17_17 arg17_15 hj
  have m17 : Realizes w17 d n (r,Links.fix (Links.fix v i.id) j.id) :=
    (m16.fix h.indexJ outer legal hj).congr rfl
  have arg18_14 : w17.getReg .x14 = addr (Memory.link d k .low) := ((q15.pres .x14 (by decide)).trans ((q14.pres .x14 (by decide)).trans ((q9.pres .x14 (by decide)).trans ((q7.pres .x14 (by decide)).trans ((q6.pres .x14 (by decide)).trans ptrK)))))
  have arg18_12 : w17.getReg .x12 = addr j.id := ((q15.pres .x12 (by decide)).trans ((q14.pres .x12 (by decide)).trans ((q9.pres .x12 (by decide)).trans ((q7.pres .x12 (by decide)).trans ((q6.pres .x12 (by decide)).trans arg1_12)))))
  let w18 := (writeH w17 (Memory.link d k .low) j.id).setPC (w17.pc+4#64)
  have q18 : Action d n w17 w18 1 :=
    writeField rep.layout ik .low (b5250 w17 rfl) arg18_14 arg18_12 nj
  have m18 : Realizes w18 d n (r,setLeft (Links.fix (Links.fix v i.id) j.id) k j.id) :=
    (m17.link ik .low nj).congr rfl
  let w19 := b5254.res.toState w18
  have q19 : Readonly w18 w19 [] 1 :=
    .pure (symRun_sound b5254 b5254_at w18 rfl (by trivial)) rfl (SymState.regsPreserved rfl w18 _)
  have m19 := m18.congr q19.mem
  have done : w19.pc = 0x5338 := rfl
  have run : Action d n s w19 50 :=
    (((((((((((((((((((q1.act (by simp [changed])).join
      (q2.act (by simp [changed]))).join
      q3).join
      (q4.act (by simp [changed]))).join
      q5).join
      (q6.act (by simp [changed]))).join
      (q7.act (by simp [changed]))).join
      (q8.act (by simp [changed]))).join
      (q9.act (by simp [changed]))).join
      (q10.act (by simp [changed]))).join
      q11).join
      (q12.act (by simp [changed]))).join
      (q13.act (by simp [changed]))).join
      (q14.act (by simp [changed]))).join
      (q15.act (by simp [changed]))).join
      (q16.act (by simp [changed]))).join
      q17).join
      q18).join
      (q19.act (by simp [changed]))).lift (by decide)
  rw [eval]
  have arg19_10 : w19.getReg .x10 = addr d.links := ((q15.pres .x10 (by decide)).trans ((q14.pres .x10 (by decide)).trans arg14_10))
  have arg19_11 : w19.getReg .x11 = s.getReg .x11 := ((q15.pres .x11 (by decide)).trans ((q14.pres .x11 (by decide)).trans ((q9.pres .x11 (by decide)).trans ((q7.pres .x11 (by decide)).trans ((q6.pres .x11 (by decide)).trans rfl)))))
  have arg19_12 : w19.getReg .x12 = addr j.id := arg18_12
  have arg19_13 : w19.getReg .x13 = s.getReg .x13 := ((q15.pres .x13 (by decide)).trans ((q14.pres .x13 (by decide)).trans ((q9.pres .x13 (by decide)).trans ((q7.pres .x13 (by decide)).trans ((q6.pres .x13 (by decide)).trans rfl)))))
  have arg19_14 : w19.getReg .x14 = addr (Memory.link d k .low) := arg18_14
  exact ⟨w19,run,done,m19,arg19_10,arg19_11,arg19_12,arg19_13,arg19_14⟩

theorem innerR {s : MachineState} {d : Table} {n r old : ℕ} {m : Links.Array}
    {a b c : Tree} {i j : Entry} {k : ℕ}
    (h : RightArg n m a j b i c old)
    (rep : Realizes s d n (r,m)) (ik : Index n k)
    (pc : s.pc = 0x52a4)
    (base : s.getReg .x10 = addr d.links)
    (idJ : s.getReg .x12 = addr j.id)
    (ptrK : s.getReg .x14 = addr (Memory.link d k .low))
    (idI : s.getReg .x15 = addr i.id)
    (ptrI : s.getReg .x16 = addr (Memory.link d i.id .low))
    : ∃ u, Action d n s u 50 ∧ u.pc = 0x5468 ∧
      Realizes u d n (r,setRight (Links.right m i.id).2 k (Links.right m i.id).1) ∧
      u.getReg .x10 = addr d.links ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = addr j.id ∧ u.getReg .x13 = s.getReg .x13 ∧
      u.getReg .x14 = addr (Memory.link d k .low) ∧ u.getReg .x5 = addr (root a) := by
  obtain ⟨eval,inner,outer,legal,ne⟩ := h.rewire
  let v := edgeR m i.id j.id (root b)
  have ha := h.first.height
  have hb := h.middle.height
  have hc := h.last.height
  have hi : height (node b i c) < 2^16 := by rw [height];omega
  have hj : height (node a j (node b i c)) < 2^16 := by simp only [height];omega
  have li := legal.parts.2.1
  have ni : i.id < 2^16 := by have := h.indexI.2;have := rep.layout.1;omega
  have nj : j.id < 2^16 := by have := h.indexJ.2;have := rep.layout.1;omega
  have nb : root b < 2^16 := by have := h.middle.index;have := rep.layout.1;omega
  let w1 := b52a4.res.toState s
  have q1 : Readonly s w1 [.x17,.x5] 4 :=
    .pure (symRun_sound b52a4 b52a4_at s pc (by trivial)) rfl (SymState.regsPreserved rfl s _)
  have m1 := rep.congr q1.mem
  have arg1_10 : s.getReg .x10 = addr d.links := base
  have arg1_12 : s.getReg .x12 = addr j.id := idJ
  have t_1_17 : w1.getReg .x17 = addr (Memory.link d j.id .low) := by
    change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
    rw [arg1_10,arg1_12,link_base]
  have arg2_17 : w1.getReg .x17 = addr (Memory.link d j.id .low) := t_1_17
  let w2 := (w1.setReg .x5 (addr (root b))).setPC (w1.pc+4#64)
  have q2 : Readonly w1 w2 [.x5] 1 := by
    have step := readField m1 h.indexJ .high (b52b4 w1 rfl) arg2_17
    have elem : value .high (m j.id) = (root b) := by
      exact congrArg Cell.high h.data.low.1
    rw [elem] at step
    exact step
  have m2 := m1.congr q2.mem
  have t_2_5 : w2.getReg .x5 = addr (root b) := rfl
  have arg3_16 : w2.getReg .x16 = addr (Memory.link d i.id .low) := ptrI
  have arg3_5 : w2.getReg .x5 = addr (root b) := t_2_5
  let w3 := (writeH w2 (Memory.link d i.id .low) (root b)).setPC (w2.pc+4#64)
  have q3 : Action d n w2 w3 1 :=
    writeField rep.layout h.indexI .low (b52b8 w2 rfl) arg3_16 arg3_5 nb
  have m3 : Realizes w3 d n (r,setLeft m i.id (root b)) :=
    (m2.link h.indexI .low nb).congr rfl
  have arg4_17 : w3.getReg .x17 = addr (Memory.link d j.id .low) := arg2_17
  have arg4_15 : w3.getReg .x15 = addr i.id := idI
  let w4 := (writeH w3 (Memory.link d j.id .high) i.id).setPC (w3.pc+4#64)
  have q4 : Action d n w3 w4 1 :=
    writeField rep.layout h.indexJ .high (b52bc w3 rfl) arg4_17 arg4_15 ni
  have m4 : Realizes w4 d n (r,v) :=
    (m3.link h.indexJ .high ni).congr rfl
  have arg5_10 : w4.getReg .x10 = addr d.links := arg1_10
  have arg5_5 : w4.getReg .x5 = addr (root b) := arg3_5
  obtain ⟨w5,q5,pc5,val5⟩ := height52c0 m4 h.middle.index
    rfl arg5_10 arg5_5
  rw [inner.low.ht_eq li.parts.1] at val5
  have m5 := m4.congr q5.mem
  have arg6_10 : w5.getReg .x10 = addr d.links := ((q5.pres .x10 (by decide)).trans arg5_10)
  have arg6_16 : w5.getReg .x16 = addr (Memory.link d i.id .low) := ((q5.pres .x16 (by decide)).trans arg3_16)
  obtain ⟨w6,q6,pc6,val6⟩ := height52d8 m5 h.indexI h.last.index
    (congrArg Cell.high inner.root) pc5 arg6_10 arg6_16
  rw [inner.high.ht_eq li.parts.2.1] at val6
  have m6 := m5.congr q6.mem
  have arg7_6 : w6.getReg .x6 = addr (height b) := ((q6.pres .x6 (by decide)).trans val5)
  have arg7_5 : w6.getReg .x5 = addr (height c) := val6
  obtain ⟨w7,q7,pc7,val7⟩ := max52f4
    pc6 arg7_6 arg7_5
    (by omega) (by omega)
  have m7 := m6.congr q7.mem
  have arg8_17 : w7.getReg .x17 = addr (Memory.link d j.id .low) := ((q7.pres .x17 (by decide)).trans ((q6.pres .x17 (by decide)).trans ((q5.pres .x17 (by decide)).trans arg4_17)))
  let w8 := (w7.setReg .x5 (addr (root a))).setPC (w7.pc+4#64)
  have q8 : Readonly w7 w8 [.x5] 1 := by
    have step := readField m7 h.indexJ .low (b52fc w7 pc7) arg8_17
    have elem : value .low (v j.id) = (root a) := by
      change (v j.id).low = _;unfold v edgeR setRight;rw [read_put];exact congrArg Cell.low (show setLeft m i.id (root b) j.id = _ from (read_other ne.symm ..).trans h.data.low.1)
    rw [elem] at step
    exact step
  have m8 := m7.congr q8.mem
  have pc8 : w8.pc = 0x5300 := by
    change w7.pc + 4#64 = _
    rw [pc7];rfl
  have t_8_5 : w8.getReg .x5 = addr (root a) := rfl
  let w9 := b5300.res.toState w8
  have q9 : Readonly w8 w9 [.x6] 1 :=
    .pure (symRun_sound b5300 b5300_at w8 pc8 (by trivial)) rfl (SymState.regsPreserved rfl w8 _)
  have m9 := m8.congr q9.mem
  have arg9_6 : w8.getReg .x6 = addr (max (height b) (height c)) := val7
  have t_9_6 : w9.getReg .x6 = addr (height (node b i c)) := by
    change w8.getReg .x6 + 1#64 = _
    rw [arg9_6,add1]
    rfl
  have arg10_16 : w9.getReg .x16 = addr (Memory.link d i.id .low) := ((q7.pres .x16 (by decide)).trans ((q6.pres .x16 (by decide)).trans arg6_16))
  have arg10_6 : w9.getReg .x6 = addr (height (node b i c)) := t_9_6
  let w10 := (writeH w9 (Memory.link d i.id .height) (height (node b i c))).setPC (w9.pc+4#64)
  have q10 : Action d n w9 w10 1 :=
    writeField rep.layout h.indexI .height (b5304 w9 rfl) arg10_16 arg10_6 hi
  have m10 : Realizes w10 d n (r,Links.fix v i.id) :=
    (m9.fix h.indexI inner li hi).congr rfl
  have arg11_10 : w10.getReg .x10 = addr d.links := ((q7.pres .x10 (by decide)).trans ((q6.pres .x10 (by decide)).trans arg6_10))
  have arg11_5 : w10.getReg .x5 = addr (root a) := t_8_5
  obtain ⟨w11,q11,pc11,val11⟩ := height5308 m10 h.first.index
    rfl arg11_10 arg11_5
  rw [outer.low.ht_eq legal.parts.1] at val11
  have m11 := m10.congr q11.mem
  let w12 := b5440.res.toState w11
  have q12 : Readonly w11 w12 [.x15] 1 :=
    .pure (symRun_sound b5440 b5440_at w11 pc11 (by trivial)) rfl (SymState.regsPreserved rfl w11 _)
  have m12 := m11.congr q12.mem
  have arg12_15 : w11.getReg .x15 = addr i.id := ((q11.pres .x15 (by decide)).trans ((q7.pres .x15 (by decide)).trans ((q6.pres .x15 (by decide)).trans ((q5.pres .x15 (by decide)).trans arg4_15))))
  have t_12_15 : w12.getReg .x15 = 0#64 := by
    change (if (w11.getReg .x15).ult 1#64 then 1#64 else 0#64) = _
    rw [arg12_15,nonnull h.indexI rep.layout.1]
  let w13 := b5444.res.toState w12
  have q13 : Readonly w12 w13 [.x15] 4 :=
    .pure (symRun_sound b5444 b5444_at w12 rfl (by trivial)) rfl (SymState.regsPreserved rfl w12 _)
  have m13 := m12.congr q13.mem
  have arg13_15 : w12.getReg .x15 = 0#64 := t_12_15
  have arg13_6 : w12.getReg .x6 = addr (height (node b i c)) := ((q11.pres .x6 (by decide)).trans arg10_6)
  have t_13_15 : w13.getReg .x15 = addr (height (node b i c)) := by
    change masked ((w12.getReg .x15 + (-1#64)) &&& w12.getReg .x6) = _
    rw [arg13_15,arg13_6,restored hi]
  have arg14_16 : w13.getReg .x16 = addr (height a) := val11
  have arg14_15 : w13.getReg .x15 = addr (height (node b i c)) := t_13_15
  obtain ⟨w14,q14,pc14,val14⟩ := max5454
    rfl arg14_16 arg14_15
    (by omega) (by omega)
  have m14 := m13.congr q14.mem
  let w15 := b545c.res.toState w14
  have q15 : Readonly w14 w15 [.x16] 1 :=
    .pure (symRun_sound b545c b545c_at w14 pc14 (by trivial)) rfl (SymState.regsPreserved rfl w14 _)
  have m15 := m14.congr q15.mem
  have arg15_16 : w14.getReg .x16 = addr (max (height a) (height (node b i c))) := val14
  have t_15_16 : w15.getReg .x16 = addr (height (node a j (node b i c))) := by
    change w14.getReg .x16 + 1#64 = _
    rw [arg15_16,add1]
    rfl
  have arg16_17 : w15.getReg .x17 = addr (Memory.link d j.id .low) := ((q14.pres .x17 (by decide)).trans ((q11.pres .x17 (by decide)).trans arg8_17))
  have arg16_16 : w15.getReg .x16 = addr (height (node a j (node b i c))) := t_15_16
  let w16 := (writeH w15 (Memory.link d j.id .height) (height (node a j (node b i c)))).setPC (w15.pc+4#64)
  have q16 : Action d n w15 w16 1 :=
    writeField rep.layout h.indexJ .height (b5460 w15 rfl) arg16_17 arg16_16 hj
  have m16 : Realizes w16 d n (r,Links.fix (Links.fix v i.id) j.id) :=
    (m15.fix h.indexJ outer legal hj).congr rfl
  have arg17_14 : w16.getReg .x14 = addr (Memory.link d k .low) := ((q14.pres .x14 (by decide)).trans ((q11.pres .x14 (by decide)).trans ((q7.pres .x14 (by decide)).trans ((q6.pres .x14 (by decide)).trans ((q5.pres .x14 (by decide)).trans ptrK)))))
  have arg17_12 : w16.getReg .x12 = addr j.id := ((q14.pres .x12 (by decide)).trans ((q11.pres .x12 (by decide)).trans ((q7.pres .x12 (by decide)).trans ((q6.pres .x12 (by decide)).trans ((q5.pres .x12 (by decide)).trans arg1_12)))))
  let w17 := (writeH w16 (Memory.link d k .high) j.id).setPC (w16.pc+4#64)
  have q17 : Action d n w16 w17 1 :=
    writeField rep.layout ik .high (b5464 w16 rfl) arg17_14 arg17_12 nj
  have m17 : Realizes w17 d n (r,setRight (Links.fix (Links.fix v i.id) j.id) k j.id) :=
    (m16.link ik .high nj).congr rfl
  have done : w17.pc = 0x5468 := rfl
  have run : Action d n s w17 50 :=
    (((((((((((((((((q1.act (by simp [changed])).join
      (q2.act (by simp [changed]))).join
      q3).join
      q4).join
      (q5.act (by simp [changed]))).join
      (q6.act (by simp [changed]))).join
      (q7.act (by simp [changed]))).join
      (q8.act (by simp [changed]))).join
      (q9.act (by simp [changed]))).join
      q10).join
      (q11.act (by simp [changed]))).join
      (q12.act (by simp [changed]))).join
      (q13.act (by simp [changed]))).join
      (q14.act (by simp [changed]))).join
      (q15.act (by simp [changed]))).join
      q16).join
      q17).lift (by decide)
  rw [eval]
  have arg17_10 : w17.getReg .x10 = addr d.links := ((q14.pres .x10 (by decide)).trans ((q11.pres .x10 (by decide)).trans arg11_10))
  have arg17_11 : w17.getReg .x11 = s.getReg .x11 := ((q14.pres .x11 (by decide)).trans ((q11.pres .x11 (by decide)).trans ((q7.pres .x11 (by decide)).trans ((q6.pres .x11 (by decide)).trans ((q5.pres .x11 (by decide)).trans rfl)))))
  have arg17_13 : w17.getReg .x13 = s.getReg .x13 := ((q14.pres .x13 (by decide)).trans ((q11.pres .x13 (by decide)).trans ((q7.pres .x13 (by decide)).trans ((q6.pres .x13 (by decide)).trans ((q5.pres .x13 (by decide)).trans rfl)))))
  have arg17_5 : w17.getReg .x5 = addr (root a) := ((q14.pres .x5 (by decide)).trans ((q11.pres .x5 (by decide)).trans arg11_5))
  exact ⟨w17,run,done,m17,arg17_10,arg17_11,arg17_12,arg17_13,arg17_14,arg17_5⟩

theorem b5190 (s : MachineState) (h : s.pc = 0x5190) :
    fetch signImage s = some (.base (.LHU .x12 .x15 2)) := by
  rw [CodeAt.fetch_at body_at 60 0x0027d603#32 rfl s h];rfl

def b5194Code : List (BitVec 32) := [
  0x18060e63#32]
shrincs_block b5194 := symRun {noAlias := true} b5194Code 0x5194#64 1
theorem b5194_at : CodeAt signImage 0x5194#64 b5194Code :=
  CodeAt.sub body_at 61 1 (by decide)

theorem b5328 (s : MachineState) (h : s.pc = 0x5328) :
    fetch signImage s = some (.base (.LHU .x12 .x15 2)) := by
  rw [CodeAt.fetch_at body_at 162 0x0027d603#32 rfl s h];rfl

def b532cCode : List (BitVec 32) := [
  0xe60616e3#32]
shrincs_block b532c := symRun {noAlias := true} b532cCode 0x532c#64 1
theorem b532c_at : CodeAt signImage 0x532c#64 b532cCode :=
  CodeAt.sub body_at 163 1 (by decide)

theorem b5284 (s : MachineState) (h : s.pc = 0x5284) :
    fetch signImage s = some (.base (.LHU .x12 .x16 0)) := by
  rw [CodeAt.fetch_at body_at 121 0x00085603#32 rfl s h];rfl

def b5288Code : List (BitVec 32) := [
  0x18060463#32]
shrincs_block b5288 := symRun {noAlias := true} b5288Code 0x5288#64 1
theorem b5288_at : CodeAt signImage 0x5288#64 b5288Code :=
  CodeAt.sub body_at 122 1 (by decide)

theorem b5408 (s : MachineState) (h : s.pc = 0x5408) :
    fetch signImage s = some (.base (.LHU .x12 .x16 0)) := by
  rw [CodeAt.fetch_at body_at 218 0x00085603#32 rfl s h];rfl

def b540cCode : List (BitVec 32) := [
  0xe80610e3#32]
shrincs_block b540c := symRun {noAlias := true} b540cCode 0x540c#64 1
theorem b540c_at : CodeAt signImage 0x540c#64 b540cCode :=
  CodeAt.sub body_at 219 1 (by decide)

theorem second5190 {s : MachineState} {d : Table} {n j i : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : Index n i) (hj : j ≤ n)
    (read : (z.2 i).high = j)
    (pc : s.pc = 0x5190 ∨ (s.pc = 0x5328 ∧ s.getReg .x17 = 0#64))
    (ptr : s.getReg .x15 = addr (Memory.link d i .low)) :
    ∃ u, Readonly s u [.x12] 2 ∧
      u.pc = (if j = 0 then 0x5330 else 0x5198) ∧ u.getReg .x12 = addr j := by
  let a := (s.setReg .x12 (addr j)).setPC (s.pc+4#64)
  have sa : Readonly s a [.x12] 1 := by
    have f : fetch signImage s = some (.base (.LHU .x12 .x15 2)) := by
      rcases pc with p|⟨p,_⟩
      · exact b5190 s p
      · exact b5328 s p
    have run := readField h hi .high f ptr
    rw [show value .high (z.2 i) = j from read] at run
    exact run
  rcases pc with pc|⟨pc,_⟩
  · have pa : a.pc = 0x5194 := by change s.pc + 4#64 = _;rw [pc];rfl
    let b := b5194.res.toState a
    have sb : Readonly a b [] 1 :=
      .pure (symRun_sound b5194 b5194_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    refine ⟨b,sa.join sb (by decide) (by simp) (by simp),?_,rfl⟩
    change (if addr j == 0#64 then 0x5330 else 0x5198) = _
    simp only [bit_true (h.short hj)]
  · have pa : a.pc = 0x532c := by change s.pc + 4#64 = _;rw [pc];rfl
    let b := b532c.res.toState a
    have sb : Readonly a b [] 1 :=
      .pure (symRun_sound b532c b532c_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have pb : b.pc = if j = 0 then 0x5330 else 0x5198 := by
      change (if addr j != 0#64 then 0x5198 else 0x5330) = _
      simp only [bit_false (h.short hj),ne_eq,ite_not]
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),pb,rfl⟩

theorem second5284 {s : MachineState} {d : Table} {n j i : ℕ} {z : Store}
    (h : Realizes s d n z) (hi : Index n i) (hj : j ≤ n)
    (read : (z.2 i).low = j)
    (pc : s.pc = 0x5284 ∨ (s.pc = 0x5408 ∧ s.getReg .x17 = 0#64))
    (ptr : s.getReg .x16 = addr (Memory.link d i .low)) :
    ∃ u, Readonly s u [.x12] 2 ∧
      u.pc = (if j = 0 then 0x5410 else 0x528c) ∧ u.getReg .x12 = addr j := by
  let a := (s.setReg .x12 (addr j)).setPC (s.pc+4#64)
  have sa : Readonly s a [.x12] 1 := by
    have f : fetch signImage s = some (.base (.LHU .x12 .x16 0)) := by
      rcases pc with p|⟨p,_⟩
      · exact b5284 s p
      · exact b5408 s p
    have run := readField h hi .low f ptr
    rw [show value .low (z.2 i) = j from read] at run
    exact run
  rcases pc with pc|⟨pc,_⟩
  · have pa : a.pc = 0x5288 := by change s.pc + 4#64 = _;rw [pc];rfl
    let b := b5288.res.toState a
    have sb : Readonly a b [] 1 :=
      .pure (symRun_sound b5288 b5288_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    refine ⟨b,sa.join sb (by decide) (by simp) (by simp),?_,rfl⟩
    change (if addr j == 0#64 then 0x5410 else 0x528c) = _
    simp only [bit_true (h.short hj)]
  · have pa : a.pc = 0x540c := by change s.pc + 4#64 = _;rw [pc];rfl
    let b := b540c.res.toState a
    have sb : Readonly a b [] 1 :=
      .pure (symRun_sound b540c b540c_at a pa (by trivial)) rfl (SymState.regsPreserved rfl a _)
    have pb : b.pc = if j = 0 then 0x5410 else 0x528c := by
      change (if addr j != 0#64 then 0x528c else 0x5410) = _
      simp only [bit_false (h.short hj),ne_eq,ite_not]
    exact ⟨b,sa.join sb le_rfl (by simp) (by simp),pb,rfl⟩

def b5164Code : List (BitVec 32) := [
  0x00181613#32, 0x00381793#32, 0x40c787b3#32, 0x00f507b3#32]
shrincs_block b5164 := symRun {noAlias := true} b5164Code 0x5164#64 4
theorem b5164_at : CodeAt signImage 0x5164#64 b5164Code :=
  CodeAt.sub body_at 49 4 (by decide)

theorem b5174 (s : MachineState) (h : s.pc = 0x5174) :
    fetch signImage s = some (.base (.LHU .x12 .x15 0)) := by
  rw [CodeAt.fetch_at body_at 53 0x0007d603#32 rfl s h];rfl

def b5198Code : List (BitVec 32) := [
  0x00161293#32, 0x00361313#32, 0x405302b3#32, 0x005502b3#32]
shrincs_block b5198 := symRun {noAlias := true} b5198Code 0x5198#64 4
theorem b5198_at : CodeAt signImage 0x5198#64 b5198Code :=
  CodeAt.sub body_at 62 4 (by decide)

theorem b51a8 (s : MachineState) (h : s.pc = 0x51a8) :
    fetch signImage s = some (.base (.LHU .x5 .x5 4)) := by
  rw [CodeAt.fetch_at body_at 66 0x0042d283#32 rfl s h];rfl

def b51acCode : List (BitVec 32) := [
  0x1858f463#32]
shrincs_block b51ac := symRun {noAlias := true} b51acCode 0x51ac#64 1
theorem b51ac_at : CodeAt signImage 0x51ac#64 b51acCode :=
  CodeAt.sub body_at 67 1 (by decide)

def b5330Code : List (BitVec 32) := [
  0xe808e0e3#32]
shrincs_block b5330 := symRun {noAlias := true} b5330Code 0x5330#64 1
theorem b5330_at : CodeAt signImage 0x5330#64 b5330Code :=
  CodeAt.sub body_at 164 1 (by decide)

def b5334Code : List (BitVec 32) := [
  0x00080613#32]
shrincs_block b5334 := symRun {noAlias := true} b5334Code 0x5334#64 1
theorem b5334_at : CodeAt signImage 0x5334#64 b5334Code :=
  CodeAt.sub body_at 165 1 (by decide)

def b5258Code : List (BitVec 32) := [
  0x00179613#32, 0x00379813#32, 0x40c80833#32, 0x01050833#32]
shrincs_block b5258 := symRun {noAlias := true} b5258Code 0x5258#64 4
theorem b5258_at : CodeAt signImage 0x5258#64 b5258Code :=
  CodeAt.sub body_at 110 4 (by decide)

theorem b5268 (s : MachineState) (h : s.pc = 0x5268) :
    fetch signImage s = some (.base (.LHU .x12 .x16 2)) := by
  rw [CodeAt.fetch_at body_at 114 0x00285603#32 rfl s h];rfl

def b528cCode : List (BitVec 32) := [
  0x00161293#32, 0x00361313#32, 0x405302b3#32, 0x005502b3#32]
shrincs_block b528c := symRun {noAlias := true} b528cCode 0x528c#64 4
theorem b528c_at : CodeAt signImage 0x528c#64 b528cCode :=
  CodeAt.sub body_at 123 4 (by decide)

theorem b529c (s : MachineState) (h : s.pc = 0x529c) :
    fetch signImage s = some (.base (.LHU .x5 .x5 4)) := by
  rw [CodeAt.fetch_at body_at 127 0x0042d283#32 rfl s h];rfl

def b52a0Code : List (BitVec 32) := [
  0x1658fa63#32]
shrincs_block b52a0 := symRun {noAlias := true} b52a0Code 0x52a0#64 1
theorem b52a0_at : CodeAt signImage 0x52a0#64 b52a0Code :=
  CodeAt.sub body_at 128 1 (by decide)

def b5410Code : List (BitVec 32) := [
  0xe808eae3#32]
shrincs_block b5410 := symRun {noAlias := true} b5410Code 0x5410#64 1
theorem b5410_at : CodeAt signImage 0x5410#64 b5410Code :=
  CodeAt.sub body_at 220 1 (by decide)

def b5414Code : List (BitVec 32) := [
  0x00060293#32, 0x00078613#32, 0x04c0006f#32]
shrincs_block b5414 := symRun {noAlias := true} b5414Code 0x5414#64 3
theorem b5414_at : CodeAt signImage 0x5414#64 b5414Code :=
  CodeAt.sub body_at 221 3 (by decide)

theorem classifyL {s : MachineState} {d : Table} {n x : ℕ} {z : Store} {t : Tree}
    (h : Realizes s d n z) (ok : Valid n t) (st : Stored z.2 t)
    (pc : s.pc = if root t = 0 then 0x5330 else 0x5198)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x12 = addr (root t))
    (first : s.getReg .x17 = addr x) (small : x ≤ 19) :
    ∃ u, Readonly s u [.x5,.x6] 6 ∧
      u.pc = (if x < height t then 0x51b0 else 0x5334) := by
  by_cases empty : root t = 0
  · rw [if_pos empty] at pc
    let a := b5330.res.toState s
    have sa : Readonly s a [] 1 := .pure (symRun_sound b5330 b5330_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    have ht : height t = 0 := by
      rw [← st.ht_eq (legal_of_valid ok),Links.ht,if_pos empty]
    refine ⟨a,sa.lift (by decide) (by simp),?_⟩
    change (if (s.getReg .x17).ult 0#64 then 0x51b0 else 0x5334) = _
    rw [ht];simp [BitVec.ult]
  · rw [if_neg empty] at pc
    let a := b5198.res.toState s
    have sa : Readonly s a [.x5,.x6] 4 := .pure (symRun_sound b5198 b5198_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    have ptr : a.getReg .x5 = addr (Memory.link d (root t) .low) := by
      change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
      rw [base,ix,link_base]
    let b := (a.setReg .x5 (addr (Links.ht z.2 (root t)))).setPC (a.pc+4#64)
    have sb : Readonly a b [.x5] 1 := readHeight (h.congr sa.mem)
      ⟨by omega,root_bound ok⟩ (b51a8 a rfl) ptr
    let u := b51ac.res.toState b
    have su : Readonly b u [] 1 := .pure (symRun_sound b51ac b51ac_at b rfl (by trivial))
      rfl (SymState.regsPreserved rfl b _)
    have ab : Readonly s b [.x5,.x6] 5 := sa.join sb le_rfl (by simp) (by simp)
    refine ⟨u,ab.join su le_rfl (by simp) (by simp),?_⟩
    have sz := ok.max_height h.layout.1
    change (if (!(s.getReg .x17).ult (addr (Links.ht z.2 (root t)))) then 0x5334 else 0x51b0) = _
    simp only [first,st.ht_eq (legal_of_valid ok),branch_ge (by omega : x ≤ 65536)
      (by omega : height t ≤ 65536)]
    split <;> split <;> first | rfl | omega

theorem pickL {s : MachineState} {d : Table} {n : ℕ} {z : Store}
    {a b : Tree} {j : Entry}
    (h : Realizes s d n z) (ok : Valid n (node a j b)) (st : Stored z.2 (node a j b))
    (pc : s.pc = 0x5164) (base : s.getReg .x10 = addr d.links)
    (child : s.getReg .x16 = addr j.id) :
    ∃ u, Readonly s u [.x5,.x6,.x12,.x15,.x17] 20 ∧
      u.pc = (if height a < height b then 0x51b0 else 0x5338) ∧
      u.getReg .x15 = addr (Memory.link d j.id .low) ∧
      u.getReg .x12 = addr (if height a < height b then root b else j.id) := by
  obtain ⟨va,vb,pos,le⟩ := ok.children
  let q := b5164.res.toState s
  have sq : Readonly s q [.x12,.x15] 4 := .pure (symRun_sound b5164 b5164_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have ptr : q.getReg .x15 = addr (Memory.link d j.id .low) := by
    change s.getReg .x10 + ((s.getReg .x16 <<< 3) - (s.getReg .x16 <<< 1)) = _
    rw [base,child,link_base]
  let r := (q.setReg .x12 (addr (root a))).setPC (q.pc+4#64)
  have sr : Readonly q r [.x12] 1 := by
    have step := readField (h.congr sq.mem) ⟨pos,le⟩ .low (b5174 q rfl) ptr
    rw [show value .low (z.2 j.id) = root a from congrArg Cell.low st.1] at step
    exact step
  have qr : Readonly s r [.x12,.x15] 5 := sq.join sr le_rfl (by simp) (by simp)
  obtain ⟨t,rt,pt,first⟩ := height5178 (h.congr qr.mem) (root_bound va) rfl base rfl
  rw [st.2.1.ht_eq (legal_of_valid va)] at first
  have qt : Readonly s t [.x12,.x15,.x17] 11 := qr.join rt le_rfl (by simp) (by simp)
  have tx := (rt.pres .x15 (by decide)).trans ptr
  obtain ⟨w,tw,pw,second⟩ := second5190 (h.congr qt.mem) ⟨pos,le⟩ (root_bound vb)
    (congrArg Cell.high st.1) pt tx
  have qw : Readonly s w [.x12,.x15,.x17] 13 := qt.join tw le_rfl (by simp) (by simp)
  obtain ⟨f,wf,pf⟩ := classifyL (h.congr qw.mem) vb st.2.2 pw
    ((qw.pres .x10 (by decide)).trans base) second ((tw.pres .x17 (by decide)).trans first)
    (va.max_height h.layout.1)
  have qf : Readonly s f [.x5,.x6,.x12,.x15,.x17] 19 := qw.join wf le_rfl (by simp) (by simp)
  have fx := (wf.pres .x15 (by decide)).trans ((tw.pres .x15 (by decide)).trans tx)
  have rx := (wf.pres .x12 (by decide)).trans second
  by_cases heavy : height a < height b
  · rw [if_pos heavy] at pf
    rw [if_pos heavy,if_pos heavy]
    exact ⟨f,qf.lift (by decide) (by simp),pf,fx,rx⟩
  · rw [if_neg heavy] at pf
    rw [if_neg heavy,if_neg heavy]
    let u := b5334.res.toState f
    have fu : Readonly f u [.x12] 1 :=
      .pure (symRun_sound b5334 b5334_at f pf (by trivial)) rfl (SymState.regsPreserved rfl f _)
    exact ⟨u,qf.join fu le_rfl (by simp) (by simp),rfl,fx,
      (qf.pres .x16 (by decide)).trans child⟩

theorem classifyR {s : MachineState} {d : Table} {n x : ℕ} {z : Store} {t : Tree}
    (h : Realizes s d n z) (ok : Valid n t) (st : Stored z.2 t)
    (pc : s.pc = if root t = 0 then 0x5410 else 0x528c)
    (base : s.getReg .x10 = addr d.links) (ix : s.getReg .x12 = addr (root t))
    (first : s.getReg .x17 = addr x) (small : x ≤ 19) :
    ∃ u, Readonly s u [.x5,.x6] 6 ∧
      u.pc = (if x < height t then 0x52a4 else 0x5414) := by
  by_cases empty : root t = 0
  · rw [if_pos empty] at pc
    let a := b5410.res.toState s
    have sa : Readonly s a [] 1 := .pure (symRun_sound b5410 b5410_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    have ht : height t = 0 := by
      rw [← st.ht_eq (legal_of_valid ok),Links.ht,if_pos empty]
    refine ⟨a,sa.lift (by decide) (by simp),?_⟩
    change (if (s.getReg .x17).ult 0#64 then 0x52a4 else 0x5414) = _
    rw [ht];simp [BitVec.ult]
  · rw [if_neg empty] at pc
    let a := b528c.res.toState s
    have sa : Readonly s a [.x5,.x6] 4 := .pure (symRun_sound b528c b528c_at s pc (by trivial))
      rfl (SymState.regsPreserved rfl s _)
    have ptr : a.getReg .x5 = addr (Memory.link d (root t) .low) := by
      change s.getReg .x10 + ((s.getReg .x12 <<< 3) - (s.getReg .x12 <<< 1)) = _
      rw [base,ix,link_base]
    let b := (a.setReg .x5 (addr (Links.ht z.2 (root t)))).setPC (a.pc+4#64)
    have sb : Readonly a b [.x5] 1 := readHeight (h.congr sa.mem)
      ⟨by omega,root_bound ok⟩ (b529c a rfl) ptr
    let u := b52a0.res.toState b
    have su : Readonly b u [] 1 := .pure (symRun_sound b52a0 b52a0_at b rfl (by trivial))
      rfl (SymState.regsPreserved rfl b _)
    have ab : Readonly s b [.x5,.x6] 5 := sa.join sb le_rfl (by simp) (by simp)
    refine ⟨u,ab.join su le_rfl (by simp) (by simp),?_⟩
    have sz := ok.max_height h.layout.1
    change (if (!(s.getReg .x17).ult (addr (Links.ht z.2 (root t)))) then 0x5414 else 0x52a4) = _
    simp only [first,st.ht_eq (legal_of_valid ok),branch_ge (by omega : x ≤ 65536)
      (by omega : height t ≤ 65536)]
    split <;> split <;> first | rfl | omega

theorem pickR {s : MachineState} {d : Table} {n : ℕ} {z : Store}
    {a b : Tree} {j : Entry}
    (h : Realizes s d n z) (ok : Valid n (node a j b)) (st : Stored z.2 (node a j b))
    (pc : s.pc = 0x5258) (base : s.getReg .x10 = addr d.links)
    (child : s.getReg .x15 = addr j.id) :
    ∃ u, Readonly s u [.x5,.x6,.x12,.x16,.x17] 22 ∧
      u.pc = (if height b < height a then 0x52a4 else 0x5468) ∧
      u.getReg .x16 = addr (Memory.link d j.id .low) ∧
      u.getReg .x12 = addr (if height b < height a then root a else j.id) ∧
      (¬ height b < height a → u.getReg .x5 = addr (root a)) := by
  obtain ⟨va,vb,pos,le⟩ := ok.children
  let q := b5258.res.toState s
  have sq : Readonly s q [.x12,.x16] 4 := .pure (symRun_sound b5258 b5258_at s pc (by trivial))
    rfl (SymState.regsPreserved rfl s _)
  have ptr : q.getReg .x16 = addr (Memory.link d j.id .low) := by
    change s.getReg .x10 + ((s.getReg .x15 <<< 3) - (s.getReg .x15 <<< 1)) = _
    rw [base,child,link_base]
  let r := (q.setReg .x12 (addr (root b))).setPC (q.pc+4#64)
  have sr : Readonly q r [.x12] 1 := by
    have step := readField (h.congr sq.mem) ⟨pos,le⟩ .high (b5268 q rfl) ptr
    rw [show value .high (z.2 j.id) = root b from congrArg Cell.high st.1] at step
    exact step
  have qr : Readonly s r [.x12,.x16] 5 := sq.join sr le_rfl (by simp) (by simp)
  obtain ⟨t,rt,pt,first⟩ := height526c (h.congr qr.mem) (root_bound vb) rfl base rfl
  rw [st.2.2.ht_eq (legal_of_valid vb)] at first
  have qt : Readonly s t [.x12,.x16,.x17] 11 := qr.join rt le_rfl (by simp) (by simp)
  have tx := (rt.pres .x16 (by decide)).trans ptr
  obtain ⟨w,tw,pw,second⟩ := second5284 (h.congr qt.mem) ⟨pos,le⟩ (root_bound va)
    (congrArg Cell.low st.1) pt tx
  have qw : Readonly s w [.x12,.x16,.x17] 13 := qt.join tw le_rfl (by simp) (by simp)
  obtain ⟨f,wf,pf⟩ := classifyR (h.congr qw.mem) va st.2.1 pw
    ((qw.pres .x10 (by decide)).trans base) second ((tw.pres .x17 (by decide)).trans first)
    (vb.max_height h.layout.1)
  have qf : Readonly s f [.x5,.x6,.x12,.x16,.x17] 19 := qw.join wf le_rfl (by simp) (by simp)
  have fx := (wf.pres .x16 (by decide)).trans ((tw.pres .x16 (by decide)).trans tx)
  have rx := (wf.pres .x12 (by decide)).trans second
  by_cases heavy : height b < height a
  · rw [if_pos heavy] at pf
    rw [if_pos heavy,if_pos heavy]
    exact ⟨f,qf.lift (by decide) (by simp),pf,fx,rx,fun nh => (nh heavy).elim⟩
  · rw [if_neg heavy] at pf
    rw [if_neg heavy,if_neg heavy]
    let u := b5414.res.toState f
    have fu : Readonly f u [.x5,.x12] 3 :=
      .pure (symRun_sound b5414 b5414_at f pf (by trivial)) rfl (SymState.regsPreserved rfl f _)
    exact ⟨u,qf.join fu le_rfl (by simp) (by simp),rfl,fx,
      (qf.pres .x15 (by decide)).trans child,fun _ => rx⟩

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

/-- Left-heavy visit. The deeper child determines whether the first
turn is skipped. The promoted node is published through the popped slot. -/
theorem heavyLeft : Heavy true := by
  intro s d n sp ix old z p l r k h rep v more
  change height l > height r + 1 at more
  cases z with
  | mk rootId m =>
    cases l with
    | nil => simp [height] at more
    | node a i b =>
      have pc := v.pc
      rw [if_pos more] at pc
      have non : node a i b ≠ nil := by simp
      have cand := h.pending.low
      have valid := h.low
      obtain ⟨va,vb,ip,il⟩ := valid.children
      have okI : Index n i.id := ⟨ip,il⟩
      have lim := rep.layout.1
      obtain ⟨u,su,pu,iptr,child⟩ := pickL rep valid cand pc v.base (v.left more)
      have pre : Action d n s u 20 := su.act (by simp [changed])
      have data := rep.congr su.mem
      have ub := (su.pres .x10 (by decide)).trans v.base
      have up := (su.pres .x11 (by decide)).trans v.ptr
      have uk := (su.pres .x13 (by decide)).trans v.id
      have uq := (su.pres .x14 (by decide)).trans v.link
      have ui : u.getReg .x16 = addr i.id := (su.pres .x16 (by decide)).trans (v.left more)
      have eval : rebalance m k.id =
          if height a < height b then
            let t := Links.left m i.id
            ⟨Links.right (setLeft t.2 k.id t.1) k.id,false,2⟩
          else ⟨Links.right m k.id,false,1⟩ := by
        have rootEq : m k.id = cell (node a i b) k r old := h.pending.root
        have st : Stored m (node a i b) := cand
        have sr : Stored m r := h.pending.high
        simp only [rebalance,rootEq,cell,st.ht_eq h.legal.parts.1,
          sr.ht_eq h.legal.parts.2.1,if_pos more,st.low_ht h.legal.parts.1 non,
          st.high_ht h.legal.parts.1 non]
        rfl
      dsimp only
      rw [eval]
      by_cases double : height a < height b
      · rw [if_pos double] at pu child ⊢
        cases b with
        | nil => simp [height] at double
        | node bl j br =>
          obtain ⟨vl,vr,jp,jl⟩ := vb.children
          have okJ : Index n j.id := ⟨jp,jl⟩
          have inside : LeftArg n m a i bl j br (height (node a i (node bl j br))) :=
            ⟨okI,okJ,.of_valid va lim,.of_valid vl lim,.of_valid vr lim,
              h.legal.parts.1,cand.pending⟩
          obtain ⟨w,sw,pw,dw,wb,wp,wj,wk,wq⟩ := innerL inside data h.index pu ub child uq iptr ui
          have good : Legal (node (node (node a i bl) j br) k r) := h.legal.congr (by
            change items (node a i (node bl j br)) ++ k :: items r =
              items (node (node a i bl) j br) ++ k :: items r
            rw [show items (node a i (node bl j br)) = items (node (node a i bl) j br)
              from (turnLeft_items (node a i (node bl j br))).symm])
          have after := (graft_left good h.pending (turn_left inside.ok inside.data)).1
          have outside : RightArg n
              (setLeft (Links.left m i.id).2 k.id (Links.left m i.id).1)
              (node a i bl) j br k r old :=
            ⟨h.index,okJ,.parent va vl okI lim,.of_valid vr lim,.of_valid h.high lim,good,after⟩
          obtain ⟨f,sf,pf,out⟩ := outerR outside dw h.slot pw wb (wp.trans up) wj (wk.trans uk) wq
          exact ((pre.join sw).join sf).effect (show 118 ≤ 130 by decide) (by simp [Phase,pf]) out
      · rw [if_neg double] at pu child ⊢
        have outside : RightArg n m a i b k r old :=
          ⟨h.index,okI,.of_valid va lim,.of_valid vb lim,.of_valid h.high lim,h.legal,h.pending⟩
        obtain ⟨f,sf,pf,out⟩ := outerR outside data h.slot pu ub up child uk uq
        exact (pre.join sf).effect (show 68 ≤ 70 by decide) (by simp [Phase,pf]) out

/-- Symmetric visit when the right subtree has grown too tall. -/
theorem heavyRight : Heavy false := by
  intro s d n sp ix old z p l r k h rep v more
  change height r > height l + 1 at more
  cases z with
  | mk rootId m =>
    cases r with
    | nil => simp [height] at more
    | node a i b =>
      have light : ¬ height l > height (node a i b) + 1 := by omega
      have pc := v.pc
      rw [if_neg light,if_pos more] at pc
      have non : node a i b ≠ nil := by simp
      have cand := h.pending.high
      have valid := h.high
      obtain ⟨va,vb,ip,il⟩ := valid.children
      have okI : Index n i.id := ⟨ip,il⟩
      have lim := rep.layout.1
      obtain ⟨u,su,pu,iptr,child,extra⟩ := pickR rep valid cand pc v.base v.right
      have pre : Action d n s u 22 := su.act (by simp [changed])
      have data := rep.congr su.mem
      have ub := (su.pres .x10 (by decide)).trans v.base
      have up := (su.pres .x11 (by decide)).trans v.ptr
      have uk := (su.pres .x13 (by decide)).trans v.id
      have uq := (su.pres .x14 (by decide)).trans v.link
      have ui : u.getReg .x15 = addr i.id := (su.pres .x15 (by decide)).trans v.right
      have eval : rebalance m k.id =
          if height b < height a then
            let t := Links.right m i.id
            ⟨Links.left (setRight t.2 k.id t.1) k.id,false,2⟩
          else ⟨Links.left m k.id,false,1⟩ := by
        have rootEq : m k.id = cell l k (node a i b) old := h.pending.root
        have st : Stored m (node a i b) := cand
        have sl : Stored m l := h.pending.low
        simp only [rebalance,rootEq,cell,st.ht_eq h.legal.parts.2.1,
          sl.ht_eq h.legal.parts.1,if_neg light,if_pos more,st.low_ht h.legal.parts.2.1 non,
          st.high_ht h.legal.parts.2.1 non]
        rfl
      dsimp only
      rw [eval]
      by_cases double : height b < height a
      · rw [if_pos double] at pu child ⊢
        cases a with
        | nil => simp [height] at double
        | node al j ar =>
          obtain ⟨vl,vr,jp,jl⟩ := va.children
          have okJ : Index n j.id := ⟨jp,jl⟩
          have inside : RightArg n m al j ar i b (height (node (node al j ar) i b)) :=
            ⟨okI,okJ,.of_valid vl lim,.of_valid vr lim,.of_valid vb lim,
              h.legal.parts.2.1,cand.pending⟩
          obtain ⟨w,sw,pw,dw,wb,wp,wj,wk,wq,wx⟩ := innerR inside data h.index pu ub child uq ui iptr
          have good : Legal (node l k (node al j (node ar i b))) := h.legal.congr (by
            change items l ++ k :: items (node (node al j ar) i b) =
              items l ++ k :: items (node al j (node ar i b))
            rw [show items (node (node al j ar) i b) = items (node al j (node ar i b))
              from (turnRight_items (node (node al j ar) i b)).symm])
          have after := (graft_right good h.pending (turn_right inside.ok inside.data)).1
          have outside : LeftArg n
              (setRight (Links.right m i.id).2 k.id (Links.right m i.id).1)
              l k al j (node ar i b) old :=
            ⟨h.index,okJ,.of_valid h.low lim,.of_valid vl lim,.parent vr vb okI lim,good,after⟩
          obtain ⟨f,sf,pf,out⟩ := outerL outside dw h.slot pw wx wb (wp.trans up) wj (wk.trans uk) wq
          exact ((pre.join sw).join sf).effect (show 120 ≤ 130 by decide) (by simp [Phase,pf]) out
      · rw [if_neg double] at pu child ⊢
        have outside : LeftArg n m l k a i b old :=
          ⟨h.index,okI,.of_valid h.low lim,.of_valid va lim,.of_valid vb lim,h.legal,h.pending⟩
        obtain ⟨f,sf,pf,out⟩ := outerL outside data h.slot pu (extra double) ub up child uk uq
        exact (pre.join sf).effect (show 70 ≤ 70 by decide) (by simp [Phase,pf]) out

theorem visitSound : VisitSound := visit heavyLeft heavyRight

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

def b50a0Code : List (BitVec 32) := [
  0x36060063#32]
shrincs_block b50a0 := symRun {noAlias := true} b50a0Code 0x50a0#64 1
theorem b50a0_at : CodeAt signImage 0x50a0#64 b50a0Code :=
  CodeAt.sub body_at 0 1 (by decide)

def b50a4Code : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32,
  0x00361693#32, 0x00b685b3#32, 0xff858893#32]
shrincs_block b50a4 := symRun {noAlias := true} b50a4Code 0x50a4#64 7
theorem b50a4_at : CodeAt signImage 0x50a4#64 b50a4Code :=
  CodeAt.sub body_at 1 7 (by decide)

def b53f4Code : List (BitVec 32) := [
  0x00813083#32, 0x00013403#32, 0x01010113#32]
shrincs_block b53f4 := symRun {noAlias := true} b53f4Code 0x53f4#64 3
theorem b53f4_at : CodeAt signImage 0x53f4#64 b53f4Code :=
  CodeAt.sub body_at 213 3 (by decide)

def b5400Code : List (BitVec 32) := [
  0x00008067#32]
shrincs_block b5400 := symRun {noAlias := true} b5400Code 0x5400#64 1
theorem b5400_at : CodeAt signImage 0x5400#64 b5400Code :=
  CodeAt.sub body_at 216 1 (by decide)

/-! ## Rebalance call frame and callee registers -/

structure Room (sp : ℕ) : Prop extends PathFrame sp where
  extra : 12859520 + 304 ≤ sp

theorem Room.word {sp : ℕ} (h : Room sp) {k : ℕ} (mod : k % 8 = 0) (a : 8 ≤ k)
    (b : k ≤ 304) : Aligned (sp-k) 8 := by
  have := h.aligned
  have := h.extra
  have := h.high
  exact ⟨by omega,by omega⟩

theorem minus_offset {sp a b : ℕ} (h : b ≤ sp) (le : a ≤ b) :
    addr (sp-a) + (-addr (b-a)) = addr (sp-b) := by
  have eq : addr (sp-b) + addr (b-a) = addr (sp-a) := by
    rw [plus,show sp-b + (b-a) = sp-a by omega]
  rw [← eq,add_neg_cancel_right]

theorem plus_offset {sp a b : ℕ} (h : a ≤ sp) (le : b ≤ a) :
    addr (sp-a) + addr (a-b) = addr (sp-b) := by
  rw [plus,show sp-a + (a-b) = sp-b by omega]

def save (s : MachineState) (sp : ℕ) :=
  (s.setMem (addr (sp-296)) (s.getReg .x1)).setMem (addr (sp-304)) (s.getReg .x8)

theorem save_first {sp : ℕ} (h : Room sp) (s : MachineState) :
    (save s sp).getMem (addr (sp-296)) = s.getReg .x1 := by
  have a := h.word (k := 296) (by decide) (by decide) (by decide)
  have b := h.word (k := 304) (by decide) (by decide) (by decide)
  have ne : addr (sp-296) ≠ addr (sp-304) := by
    rw [ne_eq,BitVec.toNat_eq,a.nat,b.nat];have := h.extra;omega
  rw [save,MachineState.getMem_setMem_ne ne,MachineState.getMem_setMem_eq]

theorem save_second (sp : ℕ) (s : MachineState) :
    (save s sp).getMem (addr (sp-304)) = s.getReg .x8 :=
  MachineState.getMem_setMem_eq

theorem save_out {sp : ℕ} (h : Room sp) (s : MachineState) (q : Word)
    (away : q.toNat < sp-304 ∨ sp-288 ≤ q.toNat) : (save s sp).getMem q = s.getMem q := by
  have a := h.word (k := 296) (by decide) (by decide) (by decide)
  have b := h.word (k := 304) (by decide) (by decide) (by decide)
  have := h.extra
  have x : q ≠ addr (sp-296) := by rw [ne_eq,BitVec.toNat_eq,a.nat];omega
  have y : q ≠ addr (sp-304) := by rw [ne_eq,BitVec.toNat_eq,b.nat];omega
  rw [save,MachineState.getMem_setMem_ne y,MachineState.getMem_setMem_ne x]

theorem save_stack {sp : ℕ} {s u : MachineState} {xs : List Slot} {d : Table}
    (h : Room sp) (m : u.mem = (save s sp).mem)
    (len : xs.length ≤ 32) (stack : Walk.Stack s d sp 0 xs) : Walk.Stack u d sp 0 xs := by
  intro j x hx
  have lt := (List.getElem?_eq_some_iff.mp hx).choose
  have ok := path_valid h.toPathFrame (j := 0+j) (by omega)
  have keep := save_out h s (addr (pathAt sp (0+j))) (.inr (by rw [ok.1.nat];omega))
  unfold MachineState.getMem
  rw [m]
  exact keep.trans (stack j x hx)

theorem mem_store (s : MachineState) (a x z : Word) :
    (if z = a then x else s.getMem z) = (s.setMem a x).getMem z := by
  split
  · subst z;exact MachineState.getMem_setMem_eq.symm
  · next h => exact (MachineState.getMem_setMem_ne h).symm

theorem path_end (sp i : ℕ) :
    (addr i <<< 3) + addr (pathAt sp 0) = addr (pathAt sp i) := by
  rw [show addr i <<< 3 = addr (8*i) from by
    unfold addr;rw [BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl,BitVec.ofNat_mul_ofNat,Nat.mul_comm]]
  rw [add_comm,plus];rfl

structure Call (s : MachineState) (d : Table) (sp count : ℕ) : Prop where
  pc : s.pc = 0x50a0
  rsp : s.getReg .x2 = addr (sp-288)
  base : s.getReg .x10 = addr d.links
  path : s.getReg .x11 = addr (pathAt sp 0)
  depth : s.getReg .x12 = addr count

def savedRegs : List Reg := [.x2,.x8,.x11,.x13,.x17]

theorem pushFrame {s : MachineState} {d : Table} {sp i : ℕ}
    (e : Call s d sp (i+1)) (room : Room sp) (small : i+1 ≤ 32) :
    ∃ u, Steps signImage s 8 8 u ∧ Loop u d sp i ∧ u.getReg .x2 = addr (sp-304) ∧
      RegsPreserved savedRegs s u ∧ u.mem = (save s sp).mem := by
  let a := b50a0.res.toState s
  have sa : Steps signImage s 1 1 a := symRun_sound b50a0 b50a0_at s e.pc (by trivial)
  have pa : a.pc = 0x50a4 := by
    change (if s.getReg .x12 == 0#64 then 0x5400 else 0x50a4) = _
    simp only [e.depth,bit_true (by omega : i+1 ≤ 65536),if_neg (Nat.succ_ne_zero i)]
  have first : s.getReg .x2 + (-8#64) = addr (sp-296) := by
    rw [e.rsp]
    exact minus_offset (a := 288) (b := 296) (by have := room.extra;omega) (by decide)
  have second : s.getReg .x2 + (-16#64) = addr (sp-304) := by
    rw [e.rsp]
    exact minus_offset (a := 288) (b := 304) (by have := room.extra;omega) (by decide)
  have ob : b50a4.res.obligs a := by
    simp only [Result.obligs,b50a4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    change accessValid (s.getReg .x2 + (-16#64)) 8 = true ∧
      accessValid (s.getReg .x2 + (-8#64)) 8 = true
    rw [second,first]
    exact ⟨(room.word (by decide) (by decide) (by decide)).valid,
      (room.word (by decide) (by decide) (by decide)).valid⟩
  let u := b50a4.res.toState a
  have su : Steps signImage a 7 7 u := symRun_sound b50a4 b50a4_at a pa ob
  have ra : RegsPreserved savedRegs s a := SymState.regsPreserved rfl s _
  have ru : RegsPreserved savedRegs a u := SymState.regsPreserved rfl a _
  refine ⟨u,sa.trans su,⟨rfl,e.base,e.depth,?_⟩,second,fun x hx => (ru x hx).trans (ra x hx),?_⟩
  · change (s.getReg .x12 <<< 3) + s.getReg .x11 + (-8#64) = _
    rw [e.depth,e.path,path_end,back8]
  · funext z
    change (if z = s.getReg .x2 + (-16#64) then s.getReg .x8
        else if z = s.getReg .x2 + (-8#64) then s.getReg .x1 else s.getMem z) = _
    rw [first,second,mem_store,mem_store];rfl

theorem ret {s : MachineState} (pc : s.pc = 0x5400) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ r, u.getReg r = s.getReg r) ∧ u.mem = s.mem := by
  have run := symRun_sound b5400 b5400_at s pc (by trivial)
  have keep : RegsPreserved [] s (b5400.res.toState s) := SymState.regsPreserved rfl s _
  exact ⟨_,run,rfl,fun r => keep r (by simp),rfl⟩

theorem popFrame {s u v : MachineState} {d : Table} {sp n : ℕ}
    (room : Room sp) (hd : Layout d n)
    (pc : v.pc = 0x53f4) (rsp : s.getReg .x2 = addr (sp-288))
    (stack : u.getReg .x2 = addr (sp-304))
    (saved : u.mem = (save s sp).mem) (writes : Edits d n u v)
    (push : RegsPreserved savedRegs s u) (run : RegsPreserved changed u v) :
    ∃ f, Steps signImage v 4 4 f ∧ f.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved changed s f ∧ f.mem = v.mem := by
  have lo := room.extra
  have first := room.word (k := 296) (by decide) (by decide) (by decide)
  have second := room.word (k := 304) (by decide) (by decide) (by decide)
  have ptr : v.getReg .x2 = addr (sp-304) := (run .x2 (by decide)).trans stack
  have prev : v.getReg .x2 + 8#64 = addr (sp-296) := by
    rw [ptr];exact plus_offset (a := 304) (b := 296) (by omega) (by decide)
  have ob : b53f4.res.obligs v := by
    simp only [Result.obligs,b53f4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BitVec.add_zero]
    rw [prev,ptr]
    exact ⟨second.valid,first.valid⟩
  let a := b53f4.res.toState v
  have sa : Steps signImage v 3 3 a := symRun_sound b53f4 b53f4_at v pc ob
  have ra : RegsPreserved [.x1,.x2,.x8] v a := SymState.regsPreserved rfl v _
  have r1 : a.getReg .x1 = s.getReg .x1 := by
    change v.getMem (v.getReg .x2 + 8#64) = _
    rw [prev,writes.word hd _ (.inr (by rw [first.nat];omega))]
    unfold MachineState.getMem;rw [saved];exact save_first room s
  have r2 : a.getReg .x2 = s.getReg .x2 := by
    change v.getReg .x2 + 16#64 = _
    rw [ptr,rsp];exact plus_offset (a := 304) (b := 288) (by omega) (by decide)
  have r8 : a.getReg .x8 = s.getReg .x8 := by
    change v.getMem (v.getReg .x2) = _
    rw [ptr,writes.word hd _ (.inr (by rw [second.nat];omega))]
    unfold MachineState.getMem;rw [saved];exact save_second sp s
  obtain ⟨f,sf,pf,rf,mf⟩ := ret (s := a) rfl
  rw [r1] at pf
  refine ⟨f,sa.trans sf,pf,?_,mf⟩
  intro x hx
  rw [rf]
  by_cases other : x ∈ [.x1,.x2,.x8]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl|rfl|rfl
    · exact r1
    · exact r2
    · exact r8
  · have safe : x ∉ savedRegs := by
      simp [savedRegs,changed] at hx other ⊢
      tauto
    exact (ra _ other).trans ((run x hx).trans (push x safe))

def callFrame (s : MachineState) (sp count : ℕ) :=
  if count = 0 then s else save s sp

theorem callFrame_out {sp : ℕ} (h : Room sp) (s : MachineState) (count : ℕ) (q : Word)
    (away : q.toNat < sp-304 ∨ sp-288 ≤ q.toNat) :
    (callFrame s sp count).getMem q = s.getMem q := by
  unfold callFrame
  split
  · rfl
  · exact save_out h s q away

theorem Sequence.call {n sp v w : ℕ} {d : Table} {s : MachineState}
    {x z : Store} {xs : List Slot} {live : Bool}
    (h : Sequence n x xs z v w live) (rep : Realizes s d n x)
    (room : Room sp) (cap : xs.length ≤ 32)
    (stack : Walk.Stack s d sp 0 xs) (entry : Call s d sp xs.length) :
    ∃ f c, Steps signImage s c c f ∧ c ≤ 12 + 34*v + 60*w ∧
      f.pc = s.getReg .x1 &&& ~~~1#64 ∧ Realizes f d n z ∧
      RegsPreserved changed s f ∧ Edits d n (callFrame s sp xs.length) f := by
  cases xs with
  | nil =>
    cases h
    let a := b50a0.res.toState s
    have sa : Steps signImage s 1 1 a := symRun_sound b50a0 b50a0_at s entry.pc (by trivial)
    have ra : RegsPreserved changed s a := SymState.regsPreserved rfl s _
    have pa : a.pc = 0x5400 := by
      change (if s.getReg .x12 == 0#64 then 0x5400 else 0x50a4) = _
      rw [entry.depth];rfl
    obtain ⟨f,sf,pf,rf,mf⟩ := ret pa
    exact ⟨f,_,sa.trans sf,by decide,pf,rep.congr mf,
      fun x hx => (rf x).trans (ra x hx),.same mf⟩
  | cons p xs =>
    have len : xs.length+1 ≤ 32 := cap
    obtain ⟨u,su,loop,ptr,r,m⟩ := pushFrame entry room len
    have sub : Realizes u d n x := by
      apply rep.stable
      intro q _ high
      unfold MachineState.getMem;rw [m]
      exact save_out room s q (.inl (by have := room.extra;omega))
    obtain ⟨t,ct,st,le,stop,data,pres,edits⟩ := h.run visitSound sub room.toPathFrame
      (by rw [zero_add];exact cap) (save_stack room m cap stack)
      (by rw [zero_add,List.length_cons];exact phase_succ.mpr loop)
    have pc : t.pc = 0x53f4 := by simp [Phase] at stop;exact stop
    obtain ⟨f,sf,pf,rf,mf⟩ := popFrame room rep.layout pc entry.rsp ptr m edits r pres
    exact ⟨f,_,(su.trans st).trans sf,by omega,pf,data.congr mf,rf,
      (Edits.same m).trans (edits.trans (.same mf))⟩

/-- Complete rebalance call from its first branch through its return.
This includes the empty path, both stack saves and restores, and every
active iteration. The final array includes untouched IDs and unused cells. -/
theorem rebalance_call {n sp : ℕ} {d : Table} {s : MachineState} {t : Tree}
    {m : Links.Array} {e : Entry}
    (ht : Valid n t) (st : Stored m t) (id : e.id = n+1) (hn : n < 15718)
    (miss : lookup t e.key = none) (room : Room sp)
    (rep : Realizes s d (n+1) (plug (root t) (last .initial (Walk.moves t e.key)) (leaf m e)))
    (stack : Walk.Stack s d sp 0 (Links.stack (Walk.moves t e.key)))
    (entry : Call s d sp (Walk.moves t e.key).length) :
    let u := Links.run 32 m (root t) e
    ∃ f c, Steps signImage s c c f ∧ c ≤ 12 + 34*u.visits + 60*u.turns ∧
      c ≤ 34*height t + 132 ∧ f.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Realizes f d (n+1) u.result ∧ Rep f d (n+1) (insert t e).tree ∧
      key f d u.owner = e.key ∧ RegsPreserved changed s f ∧
      Edits d (n+1) (callFrame s sp (Walk.moves t e.key).length) f := by
  obtain ⟨_,_,chain⟩ := replay_root ht st id hn miss
  have bound := ht.max_height hn.le
  have depth : (Walk.moves t e.key).length ≤ height t := by
    rw [Walk.moves,List.length_map];exact path_le ..
  have cert := verified_of_matches ht hn id (run_correct (fuel := 32) ht st id (by omega))
  have len := stack_size (Walk.moves t e.key)
  obtain ⟨f,c,run,le,pc,out,pres,edits⟩ := chain.call rep room (by omega) stack
    (by rw [len];exact entry)
  rw [len] at edits
  obtain ⟨final,target⟩ := out.publish cert
  have visits := cert.visits
  rw [stack_size,cert.matchesRun.moves] at visits
  change _ ≤ (Walk.moves t e.key).length at visits
  refine ⟨f,c,run,le,?_,pc,out,final,target,pres,edits⟩
  have := cert.turns;omega

end ShrincsGolfCandidate.Match.Tapered.Native.AVL.Unwind
