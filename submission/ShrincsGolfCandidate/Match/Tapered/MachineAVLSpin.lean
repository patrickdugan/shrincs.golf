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
