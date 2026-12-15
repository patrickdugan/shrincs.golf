import ShrincsGolfCandidate.Match.Tapered.Native
import ShrincsGolfCandidate.Match.Tapered.UnsentBud60Gen
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Transfer

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (zSign countBlocks ev_bind ev_map
  evalWithAnswerFn_countBlocks withRandomOracle_event_le expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (calls security_of_ideal IdealSecure)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Contest
open scoped ENNReal

set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! Execution of the entry stub. Both stores are checked against the actual data
base of the selected image. No condition on input bytes or oracle answers. -/

def stack : Program → Word
  | .keygen => 16776864
  | .sign => 16773168
  | .verify => 16320816

def bodyPC : Program → Word
  | .keygen => 0x109c
  | _ => 0x1098

def callOffset : Program → BitVec 12
  | .keygen => 140
  | _ => 136

theorem initial_regs (p : Program) (i : Input candidate.sizes p) :
    (initialState candidate p i).pc = 0x1000 ∧
    (initialState candidate p i).getReg .x2 = stack p := by
  constructor
  · have load (xs : List (Nat × List Byte)) (s : MachineState) :
        (xs.foldl (fun u x => u.writeBytesAsWords (BitVec.ofNat 64 x.1) x.2) s).pc = s.pc := by
      induction xs generalizing s with
      | nil => rfl
      | cons x xs ih => rw [List.foldl_cons, ih, MachineState.pc_writeBytesAsWords]
    simp only [initialState, MachineState.pc_setReg, load, MachineState.pc_writeBytesAsWords]
    rfl
  · unfold initialState
    rw [MachineState.getReg_setReg_eq (by decide)]
    cases p <;> simp only [candidate, keygen_base, sign_base, verify_base] <;> rfl

def enter (p : Program) (s : MachineState) : MachineState :=
  let t := execInstrBr s (.ADDI .x2 .x2 4080)
  let t := execInstrBr t (.SD .x2 .x1 8)
  let t := execInstrBr t (.SD .x2 .x8 0)
  let t := execInstrBr t (.ADDI .x8 .x2 16)
  let t := execInstrBr t (.AUIPC .x1 0)
  execInstrBr t (.JALR .x1 .x1 (callOffset p))

private theorem fetch_pc (p : Program) (s : MachineState) (pc : Word) (i : Instruction)
    (h : s.pc = pc) (hi : fetch (candidate.image p) (initialMachine.setPC pc) = some i) :
    fetch (candidate.image p) s = some i := by
  unfold fetch
  rw [h]
  exact hi

private theorem store (s : MachineState) (r : Reg) (d : BitVec 12)
    (hv : accessValid (s.getReg .x2 + signExtend12 d) 8 = true) :
    ordinaryStep s (.base (.SD .x2 r d)) = some (execInstrBr s (.SD .x2 r d)) := by
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, hv, ↓reduceIte]

theorem entry_steps (p : Program) (s : MachineState)
    (pc : s.pc = 0x1000) (sp : s.getReg .x2 = stack p) :
    Steps (candidate.image p) s 6 6 (enter p s) := by
  let t₁ := execInstrBr s (.ADDI .x2 .x2 4080)
  let t₂ := execInstrBr t₁ (.SD .x2 .x1 8)
  let t₃ := execInstrBr t₂ (.SD .x2 .x8 0)
  let t₄ := execInstrBr t₃ (.ADDI .x8 .x2 16)
  let t₅ := execInstrBr t₄ (.AUIPC .x1 0)
  refine Steps.step (i := .base (.ADDI .x2 .x2 4080)) (t := t₁) (k := 5) (c := 5)
    (fetch_pc p s _ _ pc (by cases p <;> rfl)) rfl ?_
  have pc₁ : t₁.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have sp₁ : t₁.getReg .x2 = stack p + signExtend12 4080 := by
    change s.getReg .x2 + signExtend12 4080 = _
    rw [sp]
  refine Steps.step (i := .base (.SD .x2 .x1 8)) (t := t₂) (k := 4) (c := 4)
    (fetch_pc p t₁ _ _ pc₁ (by cases p <;> rfl)) ?_ ?_
  · have hv : accessValid (t₁.getReg .x2 + signExtend12 8) 8 = true := by
      rw [sp₁]; cases p <;> decide
    exact store t₁ .x1 8 hv
  have pc₂ : t₂.pc = 0x1008 := by change t₁.pc + 4 = _; rw [pc₁]; rfl
  refine Steps.step (i := .base (.SD .x2 .x8 0)) (t := t₃) (k := 3) (c := 3)
    (fetch_pc p t₂ _ _ pc₂ (by cases p <;> rfl)) ?_ ?_
  · have hv : accessValid (t₁.getReg .x2 + signExtend12 0) 8 = true := by
      rw [sp₁]; cases p <;> decide
    exact store t₂ .x8 0 hv
  have pc₃ : t₃.pc = 0x100c := by change t₂.pc + 4 = _; rw [pc₂]; rfl
  refine Steps.step (i := .base (.ADDI .x8 .x2 16)) (t := t₄) (k := 2) (c := 2)
    (fetch_pc p t₃ _ _ pc₃ (by cases p <;> rfl)) rfl ?_
  have pc₄ : t₄.pc = 0x1010 := by change t₃.pc + 4 = _; rw [pc₃]; rfl
  refine Steps.step (i := .base (.AUIPC .x1 0)) (t := t₅) (k := 1) (c := 1)
    (fetch_pc p t₄ _ _ pc₄ (by cases p <;> rfl)) rfl ?_
  have pc₅ : t₅.pc = 0x1014 := by change t₄.pc + 4 = _; rw [pc₄]; rfl
  exact Steps.step (i := .base (.JALR .x1 .x1 (callOffset p))) (t := enter p s)
    (fetch_pc p t₅ _ _ pc₅ (by cases p <;> rfl)) rfl (.refl _)

def bodyStart (p : Program) (i : Input candidate.sizes p) : MachineState :=
  enter p (initialState candidate p i)

theorem boot (p : Program) (i : Input candidate.sizes p) :
    Steps (candidate.image p) (initialState candidate p i) 6 6 (bodyStart p i) :=
  entry_steps p _ (initial_regs p i).1 (initial_regs p i).2


theorem entry_regs (p : Program) (s : MachineState) (pc : s.pc = 0x1000)
    (sp : s.getReg .x2 = stack p) :
    (enter p s).pc = bodyPC p ∧ (enter p s).getReg .x1 = 0x1018 ∧
    (enter p s).getReg .x2 = stack p - 16 ∧ (enter p s).getReg .x8 = stack p := by
  simp only [enter, execInstrBr, MachineState.setPC,
    MachineState.setReg, MachineState.setMem, MachineState.getReg] at *
  rw [sp, pc]
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
  cases p <;> decide

def exitSteps : Program → Nat
  | .keygen => 2
  | _ => 1

def finish (p : Program) (s : MachineState) : MachineState :=
  let t := execInstrBr s (.ADDI .x5 .x0 1)
  match p with
  | .keygen => execInstrBr t (.ADDI .x10 .x0 0)
  | _ => t

theorem exit_steps (p : Program) (s : MachineState) (pc : s.pc = 0x1018) :
    Steps (candidate.image p) s (exitSteps p) (exitSteps p) (finish p s) := by
  let t := execInstrBr s (.ADDI .x5 .x0 1)
  have pc₁ : t.pc = 0x101c := by change s.pc + 4 = _; rw [pc]; rfl
  have hf := fetch_pc p s _ (.base (.ADDI .x5 .x0 1)) pc (by cases p <;> rfl)
  cases p with
  | keygen =>
    exact Steps.step (t := t) hf rfl
      (Steps.step (t := finish .keygen s)
        (fetch_pc .keygen t _ (.base (.ADDI .x10 .x0 0)) pc₁ rfl) rfl (.refl _))
  | sign | verify => exact Steps.step (t := t) hf rfl (.refl _)

theorem exit_halt (p : Program) (s : MachineState) (pc : s.pc = 0x1018) :
    fetch (candidate.image p) (finish p s) = some (.base .ECALL) ∧
      (finish p s).getReg .x5 = 1 := by
  constructor
  · cases p with
    | keygen =>
      refine fetch_pc .keygen _ 0x1020 _ ?_ rfl
      change s.pc + 4 + 4 = _
      rw [pc]; rfl
    | sign | verify =>
      refine fetch_pc _ _ 0x101c _ ?_ rfl
      change s.pc + 4 = _
      rw [pc]; rfl
  · cases p <;> rfl
def station (pc sp : Word) (s : MachineState) : MachineState :=
  (s.setReg .x2 sp).setPC pc

theorem at_station {s : MachineState} {pc sp : Word}
    (hp : s.pc = pc) (hs : s.getReg .x2 = sp) : station pc sp s = s := by
  subst pc sp
  have h : (fun r => if (r == Reg.x2) = true then s.regs .x2 else s.regs r) = s.regs := by
    funext r
    cases r <;> rfl
  simp only [station, MachineState.setReg,MachineState.setPC,MachineState.getReg,h]

def frameSize : Program → Word
  | .keygen => 112
  | .sign => 3680
  | .verify => 464

def frameSP (p : Program) := stack p - 16 - frameSize p

def firstCall : Program → Word
  | .keygen => 0x119c
  | .sign => 0x17a4
  | .verify => 0x18c4

def firstReturn : Program → Word
  | .keygen => 0x10b4
  | .sign => 0x10e0
  | .verify => 0x10dc

def setupCost : Program → ℕ
  | .keygen => 6
  | .sign => 18
  | .verify => 17

def finalPC : Program → Word
  | .keygen => 0x118c
  | .sign => 0x175c
  | .verify => 0x1888

def restoreCost : Program → ℕ
  | .keygen => 4
  | .sign => 16
  | .verify => 15

def Frame (p : Program) (s : MachineState) : Prop :=
  s.getReg .x2 = frameSP p ∧ s.getMem (stack p - 24) = 0x1018


/-- One single-cycle base instruction, with the PC checked separately from
the concrete instruction fetch to keep arbitrary memory symbolic. -/
private theorem unitStep {p : Program} {s u : MachineState} {n : ℕ}
    (pc : Word) (i : Instr) (hpc : s.pc = pc)
    (hf : fetch (candidate.image p) (initialMachine.setPC pc) = some (.base i))
    (ho : ordinaryStep s (.base i) = some (execInstrBr s i)) (hc : instructionCycles (.base i) = 1)
    (ht : Steps (candidate.image p) (execInstrBr s i) n n u) :
    Steps (candidate.image p) s (n+1) (n+1) u :=
  (Steps.step (fetch_pc p s pc _ hpc hf) ho ht).of_eq rfl (by omega)

private theorem saveWord {s : MachineState} {r : Reg} {d : BitVec 12} (sp : Word)
    (hs : s.getReg .x2 = sp) (hv : accessValid (sp + signExtend12 d) 8 = true) :
    ordinaryStep s (.base (.SD .x2 r d)) = some (execInstrBr s (.SD .x2 r d)) :=
  store s r d (by rw [hs]; exact hv)

private theorem loadWord {s : MachineState} {r : Reg} {d : BitVec 12} (sp : Word)
    (hs : s.getReg .x2 = sp) (hv : accessValid (sp + signExtend12 d) 8 = true) :
    ordinaryStep s (.base (.LD r .x2 d)) = some (execInstrBr s (.LD r .x2 d)) := by
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, hs, hv, ↓reduceIte]


/-- A straight-line instruction list with an explicit PC and stack pointer.
Each instruction is fetched from the actual linked image. -/
private def Straight (p : Program) (pc sp : Word) (ops : List Instr) : Prop :=
  ∀ s : MachineState, s.pc = pc → s.getReg .x2 = sp →
    Steps (candidate.image p) s ops.length ops.length (ops.foldl execInstrBr s)

private theorem consStep {p : Program} {pc sp : Word} {i : Instr} {ops : List Instr}
    (sp' : Word)
    (fetchOk : fetch (candidate.image p) (initialMachine.setPC pc) = some (.base i))
    (cost : instructionCycles (.base i) = 1)
    (valid : ∀ s : MachineState, s.getReg .x2 = sp →
      ordinaryStep s (.base i) = some (execInstrBr s i))
    (next : ∀ s : MachineState, s.getReg .x2 = sp →
      (execInstrBr s i).pc = s.pc + 4 ∧ (execInstrBr s i).getReg .x2 = sp')
    (tail : Straight p (pc + 4) sp' ops) :
    Straight p pc sp (i :: ops) := by
  intro s hpc hsp
  exact unitStep pc i hpc fetchOk (valid s hsp) cost
    (tail _ ((next s hsp).1.trans (congrArg (· + 4) hpc)) (next s hsp).2)

private theorem lastStep {p : Program} {pc sp : Word} {i : Instr}
    (fetchOk : fetch (candidate.image p) (initialMachine.setPC pc) = some (.base i))
    (cost : instructionCycles (.base i) = 1)
    (valid : ∀ s : MachineState, ordinaryStep s (.base i) = some (execInstrBr s i)) :
    Straight p pc sp [i] :=
  fun s hpc _ => unitStep pc i hpc fetchOk (valid s) cost (.refl _)

def setupOps : Program → List Instr
  | .keygen => [
    .ADDI .x2 .x2 3984, .SD .x2 .x1 104, .SD .x2 .x8 96,
    .ADDI .x8 .x2 112, .AUIPC .x1 0, .JALR .x1 .x1 240]
  | .sign => [
    .ADDI .x2 .x2 2064, .SD .x2 .x1 2024, .SD .x2 .x8 2016,
    .SD .x2 .x9 2008, .SD .x2 .x18 2000, .SD .x2 .x19 1992,
    .SD .x2 .x20 1984, .SD .x2 .x21 1976, .SD .x2 .x22 1968,
    .SD .x2 .x23 1960, .SD .x2 .x24 1952, .SD .x2 .x25 1944,
    .SD .x2 .x26 1936, .SD .x2 .x27 1928, .ADDI .x8 .x2 2032,
    .ADDI .x2 .x2 2448, .AUIPC .x1 0, .JALR .x1 .x1 1740]
  | .verify => [
    .ADDI .x2 .x2 3632, .SD .x2 .x1 456, .SD .x2 .x8 448,
    .SD .x2 .x9 440, .SD .x2 .x18 432, .SD .x2 .x19 424,
    .SD .x2 .x20 416, .SD .x2 .x21 408, .SD .x2 .x22 400,
    .SD .x2 .x23 392, .SD .x2 .x24 384, .SD .x2 .x25 376,
    .SD .x2 .x26 368, .SD .x2 .x27 360, .ADDI .x8 .x2 464,
    .AUIPC .x1 0, .JALR .x1 .x1 2032]

def setup (p : Program) (s : MachineState) : MachineState :=
  (setupOps p).foldl execInstrBr (station (bodyPC p) (stack p - 16) s)

private theorem setup_code (p : Program) : Straight p (bodyPC p) (stack p - 16) (setupOps p) := by
  cases p with
  | keygen =>
    rw [setupOps]
    refine consStep 16776736 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 3984 = _
      rw [hs]; decide) ?_
    refine consStep 16776736 rfl rfl (fun _ hs => saveWord 16776736 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16776736 rfl rfl (fun _ hs => saveWord 16776736 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16776736 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16776736 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
    exact lastStep rfl rfl (fun _ => rfl)
  | sign =>
    rw [setupOps]
    refine consStep 16771120 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 2064 = _
      rw [hs]; decide) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => saveWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16769472 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 2448 = _
      rw [hs]; decide) ?_
    refine consStep 16769472 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
    exact lastStep rfl rfl (fun _ => rfl)
  | verify =>
    rw [setupOps]
    refine consStep 16320336 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 3632 = _
      rw [hs]; decide) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => saveWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
    exact lastStep rfl rfl (fun _ => rfl)

theorem setup_ok (p : Program) (s : MachineState) :
    Steps (candidate.image p) (station (bodyPC p) (stack p - 16) s)
      (setupCost p) (setupCost p) (setup p s) := by
  exact (setup_code p (station (bodyPC p) (stack p - 16) s) rfl rfl).of_eq
    (by cases p <;> rfl) (by cases p <;> rfl)


def restoreOps : Program → List Instr
  | .keygen => [
    .LD .x1 .x2 104, .LD .x8 .x2 96, .ADDI .x2 .x2 112,
    .JALR .x0 .x1 0]
  | .sign => [
    .ADDI .x2 .x2 1648, .LD .x1 .x2 2024,
    .LD .x8 .x2 2016, .LD .x9 .x2 2008, .LD .x18 .x2 2000,
    .LD .x19 .x2 1992, .LD .x20 .x2 1984, .LD .x21 .x2 1976,
    .LD .x22 .x2 1968, .LD .x23 .x2 1960, .LD .x24 .x2 1952,
    .LD .x25 .x2 1944, .LD .x26 .x2 1936, .LD .x27 .x2 1928,
    .ADDI .x2 .x2 2032, .JALR .x0 .x1 0]
  | .verify => [
    .LD .x1 .x2 456, .LD .x8 .x2 448, .LD .x9 .x2 440,
    .LD .x18 .x2 432, .LD .x19 .x2 424, .LD .x20 .x2 416,
    .LD .x21 .x2 408, .LD .x22 .x2 400, .LD .x23 .x2 392,
    .LD .x24 .x2 384, .LD .x25 .x2 376, .LD .x26 .x2 368,
    .LD .x27 .x2 360, .ADDI .x2 .x2 464, .JALR .x0 .x1 0]

def restore (p : Program) (s : MachineState) : MachineState :=
  (restoreOps p).foldl execInstrBr (station (finalPC p) (frameSP p) s)

private theorem restore_code (p : Program) : Straight p (finalPC p) (frameSP p) (restoreOps p) := by
  cases p with
  | keygen =>
    rw [restoreOps]
    refine consStep 16776736 rfl rfl (fun _ hs => loadWord 16776736 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16776736 rfl rfl (fun _ hs => loadWord 16776736 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16776848 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 112 = _
      rw [hs]; decide) ?_
    exact lastStep rfl rfl (fun _ => rfl)
  | sign =>
    rw [restoreOps]
    refine consStep 16771120 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 1648 = _
      rw [hs]; decide) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771120 rfl rfl (fun _ hs => loadWord 16771120 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16773152 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 2032 = _
      rw [hs]; decide) ?_
    exact lastStep rfl rfl (fun _ => rfl)
  | verify =>
    rw [restoreOps]
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320336 rfl rfl (fun _ hs => loadWord 16320336 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16320800 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 464 = _
      rw [hs]; decide) ?_
    exact lastStep rfl rfl (fun _ => rfl)

theorem restore_ok (p : Program) (s : MachineState) :
    Steps (candidate.image p) (station (finalPC p) (frameSP p) s)
      (restoreCost p) (restoreCost p) (restore p s) := by
  exact (restore_code p (station (finalPC p) (frameSP p) s) rfl rfl).of_eq
    (by cases p <;> rfl) (by cases p <;> rfl)


private def Ready (p : Program) (s : MachineState) :=
  s.pc = firstCall p ∧ s.getReg .x1 = firstReturn p ∧
  s.getReg .x8 = stack p - 16 ∧ Frame p s

private def SaveTail (p : Program) (pc sp : Word) (ops : List Instr) :=
  ∀ s : MachineState, s.pc = pc → s.getReg .x2 = sp →
    s.getMem (stack p - 24) = 0x1018 → Ready p (ops.foldl execInstrBr s)

private theorem saveTailStep {p : Program} {pc sp : Word} {r : Reg} {off : BitVec 12}
    {ops : List Instr} (hne : (stack p - 24 == sp + signExtend12 off) = false)
    (ht : SaveTail p (pc+4) sp ops) : SaveTail p pc sp (.SD .x2 r off :: ops) := by
  intro s hpc hsp hm
  refine ht (execInstrBr s (.SD .x2 r off)) (congrArg (· + 4) hpc) hsp ?_
  change (if (stack p - 24 == s.getReg .x2 + signExtend12 off) then s.getReg r
    else s.getMem (stack p - 24)) = _
  rw [hsp,hne]
  exact hm

private theorem saveHead (p : Program) (s : MachineState) (adj off : BitVec 12)
    (ops : List Instr) (hra : s.getReg .x1 = 0x1018)
    (slot : stack p - 24 = stack p - 16 + signExtend12 adj + signExtend12 off)
    (ht : SaveTail p (bodyPC p + 4 + 4) (stack p - 16 + signExtend12 adj) ops) :
    Ready p ((.ADDI .x2 .x2 adj :: .SD .x2 .x1 off :: ops).foldl execInstrBr
      (station (bodyPC p) (stack p - 16) s)) := by
  let t := execInstrBr (station (bodyPC p) (stack p - 16) s) (.ADDI .x2 .x2 adj)
  refine ht (execInstrBr t (.SD .x2 .x1 off)) rfl rfl ?_
  change (if (stack p - 24 == stack p - 16 + signExtend12 adj + signExtend12 off) then
    s.getReg .x1 else s.getMem (stack p - 24)) = _
  rw [if_pos (beq_iff_eq.mpr slot),hra]

theorem setup_regs (p : Program) (s : MachineState) (hra : s.getReg .x1 = 0x1018) :
    (setup p s).pc = firstCall p ∧ (setup p s).getReg .x1 = firstReturn p ∧
    (setup p s).getReg .x8 = stack p - 16 ∧ Frame p (setup p s) := by
  change Ready p (setup p s)
  unfold setup
  cases p <;> rw [setupOps] <;> refine saveHead _ s _ _ _ hra (by decide) ?_
  all_goals
    repeat refine saveTailStep (by decide) ?_
    intro t hpc hsp hm
    simp only [Ready,Frame,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg,MachineState.getMem,
      MachineState.setPC,MachineState.setReg,beq_iff_eq,reduceCtorEq,↓reduceIte] at *
    simp only [hpc,hsp,hm]
    decide
theorem setup_steps (p : Program) (i : Input candidate.sizes p) :
    let s := bodyStart p i
    Steps (candidate.image p) s (setupCost p) (setupCost p) (setup p s) ∧
      (setup p s).pc = firstCall p ∧ (setup p s).getReg .x1 = firstReturn p ∧
      (setup p s).getReg .x8 = stack p - 16 ∧ Frame p (setup p s) := by
  obtain ⟨hpc,hra,hsp,_⟩ := entry_regs p _ (initial_regs p i).1 (initial_regs p i).2
  have he := setup_ok p (bodyStart p i)
  rw [at_station (s := bodyStart p i) hpc hsp] at he
  exact ⟨he, setup_regs p _ hra⟩

private def Restored (s t : MachineState) :=
  t.pc = 0x1018 ∧ t.getReg .x10 = s.getReg .x10 ∧ t.mem = s.mem

private def LoadTail (ops : List Instr) :=
  ∀ t : MachineState, t.getReg .x1 = 0x1018 → Restored t (ops.foldl execInstrBr t)

private theorem loadTailStep {r : Reg} {off : BitVec 12} {ops : List Instr}
    (hr : r ≠ .x1) (ha : r ≠ .x10)
    (ht : LoadTail ops) : LoadTail (.LD r .x2 off :: ops) := by
  intro t hra
  let u := execInstrBr t (.LD r .x2 off)
  have h1 : u.getReg .x1 = 0x1018 := by
    simp only [u,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hr,hra]
  have h10 : u.getReg .x10 = t.getReg .x10 := by
    simp only [u,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ ha]
  have hmem : u.mem = t.mem := by cases r <;> rfl
  obtain ⟨pc,reg,mem⟩ := ht u h1
  exact ⟨pc,reg.trans h10,mem.trans hmem⟩

private theorem loadEnd (n : BitVec 12) :
    LoadTail [.ADDI .x2 .x2 n, .JALR .x0 .x1 0] := by
  intro s hra
  refine ⟨?_,rfl,rfl⟩
  change (s.getReg .x1 + signExtend12 0 &&& ~~~1#64) = _
  rw [hra]
  rfl

private theorem loadHead (p : Program) (s t : MachineState) (off : BitVec 12) (ops : List Instr)
    (hslot : t.getReg .x2 + signExtend12 off = stack p - 24)
    (hr : s.getMem (stack p - 24) = 0x1018) (hm : t.mem = s.mem)
    (ha : t.getReg .x10 = s.getReg .x10) (ht : LoadTail ops) :
    Restored s ((.LD .x1 .x2 off :: ops).foldl execInstrBr t) := by
  let u := execInstrBr t (.LD .x1 .x2 off)
  have h1 : u.getReg .x1 = 0x1018 := by
    change t.mem (t.getReg .x2 + signExtend12 off) = _
    rw [hslot,hm]
    exact hr
  obtain ⟨pc,reg,mem⟩ := ht u h1
  exact ⟨pc,reg.trans ha,mem.trans hm⟩

theorem restore_steps (p : Program) (s : MachineState) (pc : s.pc = finalPC p) (hf : Frame p s) :
    Steps (candidate.image p) s (restoreCost p) (restoreCost p) (restore p s) ∧
      (restore p s).pc = 0x1018 ∧ (restore p s).getReg .x10 = s.getReg .x10 ∧
      (restore p s).mem = s.mem := by
  have he := restore_ok p s
  rw [at_station pc hf.1] at he
  refine ⟨he,?_⟩
  change Restored s (restore p s)
  unfold restore
  cases p with
  | sign =>
    rw [restoreOps,List.foldl_cons]
    refine loadHead .sign s _ _ _ ?_ hf.2 rfl rfl ?_
    · change frameSP .sign + signExtend12 1648 + signExtend12 2024 = _
      decide
    repeat refine loadTailStep (by decide) (by decide) ?_
    exact loadEnd _
  | keygen | verify =>
    rw [restoreOps]
    refine loadHead _ s _ _ _ ?_ hf.2 rfl rfl ?_
    · rw [show ∀ pc sp, (station pc sp s).getReg .x2 = sp from fun _ _ => rfl]
      decide
    repeat refine loadTailStep (by decide) (by decide) ?_
    exact loadEnd _
/-- The two immediate failure branches leave the stack frame intact. -/
theorem early_fail (p : Program) (hp : p ≠ .keygen) (s : MachineState)
    (pc : s.pc = firstReturn p) (hz : s.getReg .x10 = 0) (hf : Frame p s) :
    ∃ t, Steps (candidate.image p) s 2 2 t ∧ t.pc = finalPC p ∧
      t.getReg .x10 = 1 ∧ Frame p t := by
  have take (off : BitVec 13) : execInstrBr s (.BEQ .x10 .x0 off) =
      s.setPC (s.pc + signExtend13 off) := by
    simp only [execInstrBr, hz, show s.getReg .x0 = 0 from rfl, beq_self_eq_true, ↓reduceIte]
  cases p with
  | keygen => contradiction
  | sign =>
    let t := s.setPC 0x1758
    refine ⟨execInstrBr t (.ADDI .x10 .x0 1),?_,rfl,rfl,hf.1,hf.2⟩
    refine unitStep (n := 1) 0x10e0 (.BEQ .x10 .x0 0x678) pc rfl rfl rfl ?_
    rw [take,pc]
    exact unitStep 0x1758 (.ADDI .x10 .x0 1) rfl rfl rfl rfl (.refl _)
  | verify =>
    let t := s.setPC 0x1884
    refine ⟨execInstrBr t (.ADDI .x10 .x0 1),?_,rfl,rfl,hf.1,hf.2⟩
    refine unitStep (n := 1) 0x10dc (.BEQ .x10 .x0 0x7a8) pc rfl rfl rfl ?_
    rw [take,pc]
    exact unitStep 0x1884 (.ADDI .x10 .x0 1) rfl rfl rfl rfl (.refl _)

/-! The charged body ends just before the exit stub. Separate the cost of
ordinary instructions from the 130 cycles per compression. -/

def returned (p : Program) (t : MachineState) : Option (Output candidate.sizes p) :=
  if (finish p t).getReg .x10 = 0 then some (readOutput candidate.sizes candidate.layout p (finish p t))
  else none

theorem verify_return (s : MachineState) :
    returned .verify s = if s.getReg .x10 = 0 then some () else none := rfl

theorem keygen_return (s : MachineState) :
    returned .keygen s = some (readBuffer s 32 16) := rfl

theorem sign_return (s : MachineState) :
    returned .sign s = if s.getReg .x10 = 0 then some (readBuffer s 80 SZ) else none := rfl

def bodyPost (p : Program) (t : MachineState) (a : Option (Output candidate.sizes p))
    (c : ExecCost) : Prop :=
  t.pc = 0x1018 ∧ returned p t = a ∧
    if p = .verify then c.cycles ≤ 130 * c.blocks + 256572
    else c.cycles + 7 + exitSteps p < CYCLE_LIMIT

/-- A reordered implementation can use a different oracle program, provided
it preserves results, charged blocks and the number of calls for every hash. -/
def Body (p : Program) (i : Input candidate.sizes p) : Prop :=
  ∃ tr : OracleComp HashSpec (Option (Output candidate.sizes p)),
    SimRun (candidate.image p) (bodyStart p i) tr (CYCLE_LIMIT - 9) (bodyPost p) ∧
    ∀ h : Hash, evalWithAnswerFn h tr = evalWithAnswerFn h (idealProgram p i) ∧
      compBlocks h tr = compBlocks h (idealProgram p i) ∧
      calls h (idealProgram p i) ≤ calls h tr

theorem body_of_lockstep (p : Program) (i : Input candidate.sizes p)
    (hs : SimRun (candidate.image p) (bodyStart p i) (idealProgram p i)
      (CYCLE_LIMIT - 9) (bodyPost p)) : Body p i :=
  ⟨_,hs,fun _ => ⟨rfl,rfl,le_rfl⟩⟩

def execPost (p : Program) (e : Execution) (a : Option (Output candidate.sizes p))
    (b _ : Nat) : Prop :=
  (if e.exit = .success then some (readOutput candidate.sizes candidate.layout p e.state)
    else none) = a ∧ e.compressions = b ∧
    if p = .verify then e.cycles ≤ 130 * b + 256580 else e.cycles < CYCLE_LIMIT

theorem run_from_body (p : Program) (i : Input candidate.sizes p)
    (tr : OracleComp HashSpec (Option (Output candidate.sizes p)))
    (hs : SimRun (candidate.image p) (bodyStart p i) tr (CYCLE_LIMIT - 9) (bodyPost p)) :
    ExecSim (execPost p) (Riscv.execute (candidate.image p) CYCLE_LIMIT
      (initialState candidate p i)) tr := by
  have he := SimRun.then_steps (f := finish p) (k := exitSteps p) (cyc := exitSteps p)
    hs (fun t _ _ post _ => exit_steps p t post.1)
  refine (SimRun.steps_then (boot p i) he).halt (by cases p <;> decide) ?_
  rintro u a c ⟨_,⟨t,d,⟨pc,ho,hcy⟩,_,rfl,rfl⟩,_,rfl⟩ _
  obtain ⟨hf,ht⟩ := exit_halt p t pc
  refine ⟨hf,ht,?_,rfl,?_⟩
  · dsimp only
    unfold returned at ho
    split <;> simp_all only [↓reduceIte, reduceCtorEq]
  · simp only [ExecCost.add, Nat.add_zero, Nat.zero_add]
    by_cases hp : p = .verify
    · subst p
      simp only [↓reduceIte, exitSteps] at hcy ⊢
      omega
    · rw [if_neg hp] at hcy ⊢
      omega

def Refines (p : Program) (i : Input candidate.sizes p) (h : Hash) : Prop :=
  let e := evalWithAnswerFn h (candidate.run p i)
  e.output = evalWithAnswerFn h (idealProgram p i) ∧
  e.compressions = compBlocks h (idealProgram p i) ∧
  calls h (idealProgram p i) ≤ calls h (candidate.run p i) ∧
  e.cycles < CYCLE_LIMIT ∧ (p = .verify → e.cycles ≤ 549600)

theorem verify_blocks (h : Hash) (i : Input candidate.sizes .verify) :
    compBlocks h (idealProgram .verify i) ≤ 2254 := by
  have hv := Contest.verify_comps_le_limit h i
  change 5024 * compBlocks h (idealProgram .verify i) ≤ 4121 * 2748 at hv
  omega

theorem refinement (p : Program) (i : Input candidate.sizes p) (hb : Body p i)
    (h : Hash) : Refines p i h := by
  obtain ⟨tr,hs,htr⟩ := hb
  obtain ⟨hout,hblocks,hcalls⟩ := htr h
  have hr := run_from_body p i tr hs
  obtain ⟨ho,hb,hcy⟩ := hr.eval h
  unfold Refines Submission.run
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, S2795.Transfer.calls_bind,
    S2795.Transfer.calls_pure, Nat.add_zero]
  refine ⟨ho.trans hout,hb.trans hblocks,?_,?_⟩
  · exact hcalls.trans_eq (hr.hashCalls_eq h).symm
  · rw [hblocks] at hcy
    by_cases hp : p = .verify
    · subst p
      rw [if_pos rfl] at hcy
      have hv := verify_blocks h i
      unfold CYCLE_LIMIT at *
      constructor <;> intros <;> omega
    · exact ⟨by rw [if_neg hp] at hcy; exact hcy, fun eq => False.elim (hp eq)⟩

def innerStart (p : Program) (i : Input candidate.sizes p) := setup p (bodyStart p i)

def innerPost (p : Program) (t : MachineState) (a : Option (Output candidate.sizes p))
    (c : ExecCost) : Prop :=
  t.pc = finalPC p ∧ Frame p t ∧ returned p t = a ∧
    if p = .verify then c.cycles ≤ 130 * c.blocks + 256540
    else setupCost p + c.cycles + restoreCost p + 7 + exitSteps p < CYCLE_LIMIT

private theorem read_eq (s t : MachineState) (hm : t.mem = s.mem) (a len : ℕ) :
    readBuffer t a len = readBuffer s a len := by
  cases s; cases t
  dsimp only at hm
  subst_vars
  rfl

theorem returned_restore (p : Program) (s : MachineState)
    (pc : s.pc = finalPC p) (hf : Frame p s) :
    returned p (restore p s) = returned p s := by
  obtain ⟨_,_,ha,hm⟩ := restore_steps p s pc hf
  cases p with
  | keygen => rw [keygen_return,keygen_return,read_eq s _ hm]
  | sign => rw [sign_return,sign_return,ha,read_eq s _ hm]
  | verify => rw [verify_return,verify_return,ha]

theorem inner_to_body (p : Program) (i : Input candidate.sizes p)
    (tr : OracleComp HashSpec (Option (Output candidate.sizes p))) (m : ℕ)
    (hm : setupCost p + (m + restoreCost p) ≤ CYCLE_LIMIT - 9)
    (hs : SimRun (candidate.image p) (innerStart p i) tr m (innerPost p)) :
    SimRun (candidate.image p) (bodyStart p i) tr (CYCLE_LIMIT - 9) (bodyPost p) := by
  have hr := hs.then_steps (f := restore p) (k := restoreCost p) (cyc := restoreCost p)
    (fun t _ _ h _ => (restore_steps p t h.1 h.2.1).1)
  refine (SimRun.steps_then (setup_steps p i).1 hr).conseq hm ?_
  rintro u a c ⟨_,⟨t,d,⟨pc,hf,ho,hcy⟩,_,rfl,rfl⟩,_,rfl⟩ _
  refine ⟨(restore_steps p t pc hf).2.1,(returned_restore p t pc hf).trans ho,?_⟩
  simp only [ExecCost.add, Nat.add_zero, Nat.zero_add]
  by_cases hp : p = .verify
  · subst p
    simp only [↓reduceIte, setupCost, restoreCost] at hcy ⊢
    omega
  · rw [if_neg hp] at hcy ⊢
    omega

attribute [local irreducible] decode layout HT.verifyDigest HT.verifyIdeal Contest.verifyIdeal

private theorem outside_wire (m : Message) (pk : PublicKey) (sig : Sig)
    (hd : decode sig = none) : idealProgram .verify (m,pk,sig) = pure none := by
  have he : HT.verifyIdeal ask pk m sig = pure false := by
    unfold HT.verifyIdeal
    exact congrArg (fun u : Option ParsedSig =>
      match u with
      | none => (pure false : OracleComp HashSpec Bool)
      | some x => do
        let a ← ask (msgBlock (x.1.1,x.1.2.1) m)
        HT.verifyDigest ask pk x a) hd
  rw [idealProgram,Contest.verifyIdeal,he,map_pure]
  rfl

/-- If unpack returns zero, the branch at 0x10dc rejects immediately.
No HASH or examination of the public key occurs on this path. -/
theorem noncanonical (m : Message) (pk : PublicKey) (sig : Sig)
    (high : layout.size ≤ sig.toNat) {k c : ℕ} {t : MachineState}
    (hu : Steps verifyImage (innerStart .verify (m,pk,sig)) k c t)
    (ht : t.pc = 0x10dc) (hz : t.getReg .x10 = 0) (hf : Frame .verify t)
    (hk : k ≤ 256538) (hc : c ≤ 256538) :
    Body .verify (m,pk,sig) := by
  obtain ⟨u,hs,pc,one,fr⟩ := early_fail .verify (by decide) t ht hz hf
  have hideal := outside_wire m pk sig ((reject_high sig).mpr high)
  apply body_of_lockstep
  refine inner_to_body .verify _ _ (k+2) ?_ ?_
  · change 17 + (k + 2 + 15) ≤ 2^36 - 9
    omega
  · rw [hideal]
    refine (SimRun.of_steps_val none (hu.trans hs)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨pc,fr,?_,?_⟩
    · rw [verify_return,one,if_neg (by decide)]
    · change c + 2 ≤ 130 * 0 + 256540
      omega

/-! Transfer the Gate 1 theorems to the contest's honest experiment. The same
hash is used for all programs, including across messages. -/

def Bodies : Prop := ∀ p i, Body p i

theorem honest_refines (hb : Bodies) (h : Hash) (sk : SecretKey) (m : Message) :
    let r := evalWithAnswerFn h (candidate.honest sk m)
    r.success = evalWithAnswerFn h (Completeness.honest sk m) ∧
    r.compressions .keygen = compBlocks h (idealProgram .keygen sk) ∧
    r.compressions .sign = compBlocks h (idealProgram .sign (sk,m)) := by
  have kr := refinement .keygen sk (hb _ _) h
  have sr := refinement .sign (sk,m) (hb _ _) h
  have k := kr.1
  have kc := kr.2.1
  have sc := sr.2.1
  have ko : evalWithAnswerFn h (idealProgram .keygen sk) =
      some (evalWithAnswerFn h (keygenIdeal sk)) := by
    change evalWithAnswerFn h (some <$> keygenIdeal sk) = _
    rw [evalWithAnswerFn_map]
  simp only [Submission.honest,Completeness.honest,evalWithAnswerFn_bind,k,ko,sr.1]
  cases hs : evalWithAnswerFn h (idealProgram .sign (sk,m)) with
  | none => simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte,
      kc, sc, and_self]
  | some sig =>
    have vr := refinement .verify (m,evalWithAnswerFn h (keygenIdeal sk),sig) (hb _ _) h
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Function.update_apply,reduceCtorEq,
      ↓reduceIte,vr.1,kc,sc,and_self]

theorem complete_of_bodies (hb : Bodies) : candidate.Completeness := by
  intro sk
  apply le_trans (Contest.ideal_completeness sk)
  rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput]
  refine withRandomOracle_event_le _ _ _ _ fun h hh => ?_
  have good (m : Message) : (evalWithAnswerFn h (candidate.honest sk m)).success = true :=
    (honest_refines hb h sk m).1.trans ((Completeness.allOf_iff h _).mp hh m)
  have loop : ∀ (xs : List Message),
      evalWithAnswerFn h (forIn xs true fun m ok => do
        let r ← candidate.honest sk m
        pure (ForInStep.yield (ok && r.success))) = true := by
    intro xs
    induction xs with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons m ms ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, good, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

private theorem moment {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α)
    (hon : OracleComp HashSpec HonestResult) (p : Program)
    (href : ∀ h : Hash, (evalWithAnswerFn h hon).compressions p = compBlocks h oa) :
    expectedValue (withRandomOracle hon) (fun r => z ^ r.compressions p) = S2795.Budgets.V z oa ∅ := by
  have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions p) <$> hon) =
      evalWithAnswerFn h (Prod.snd <$> countBlocks oa) := by
    intro h
    rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
    exact href h
  have hm : withRandomOracle ((fun r => r.compressions p) <$> hon) =
      (fun r => r.compressions p) <$> withRandomOracle hon := by
    simp only [withRandomOracle,simulateQ_map,StateT.run'_eq,StateT.run_map,Functor.map_map]
  have e := expectedValue_withRandomOracle_congr _ _ heq (fun n => z ^ n)
  rw [hm,ev_map] at e
  refine e.trans ?_
  rw [withRandomOracle,StateT.run'_eq,simulateQ_map,StateT.run_map,Functor.map_map,ev_map]
  rfl

theorem budgets_of_bodies (hb : Bodies) : candidate.CompressionBudgets := by
  intro sk p budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro m
  cases p with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have powEq (n : Nat) : (2 : ENNReal) ^
        ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / ShrincsGolf.BUDGET_KEYGEN) =
        Budget.keyRate ^ n := by
      unfold Budget.keyRate
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [powEq]
    rw [moment Budget.keyRate (idealProgram .keygen sk) _ .keygen
      (fun h => (honest_refines hb h sk m).2.1)]
    exact V_keygen_program sk
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have powEq (n : Nat) : (2 : ENNReal) ^
        ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / ShrincsGolf.BUDGET_SIGN) = zSign ^ n := by
      unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [powEq]
    rw [moment zSign (idealProgram .sign (sk,m)) _ .sign
      (fun h => (honest_refines hb h sk m).2.2)]
    exact V_sign_program sk m

/-- Conditional assembly of the certificate. Both hypotheses must be discharged
before this can supply the submission. -/
theorem certificate_of_bodies (hb : Bodies) (hs : IdealSecure idealProgram) :
    Certificate candidate 549600 where
  admission := admission
  completeness := complete_of_bodies hb
  compressionBudgets := budgets_of_bodies hb
  verificationCycles h i := (refinement .verify i (hb _ _) h).2.2.2.2 rfl
  verificationCycleLimit := by decide
  verificationCompressionLimit h i := by
    rw [(refinement .verify i (hb _ _) h).2.1]
    exact Contest.verify_comps_le_limit h i
  security := security_of_ideal hs (fun h p i => (refinement p i (hb _ _) h).1)
    (fun h p i => (refinement p i (hb _ _) h).2.2.1)
  termination h p i := (refinement p i (hb _ _) h).2.2.2.1


/-! Recover the high coefficient from the full 256-bit answer. The fast
135-way path replaces 68*d by floor(d/2) + 68*(d%2), avoiding overflow.
A modulus applied to only the third word would not implement this scheme. -/
namespace Limbs

def b (x : Answer) : Word := x.extractLsb' 64 64
def c (x : Answer) : Word := x.extractLsb' 128 64
def d (x : Answer) : Word := x.extractLsb' 192 64

def chainHigh (x : Answer) :=
  let t := ((rv64_remu (c x) 135) <<< 7) ||| (b x >>> 57)
  let bias := (-(d x &&& 1)) &&& 68
  rv64_remu (t + bias + (d x >>> 1)) 135

def guardHigh (x : Answer) :=
  rv64_remu ((b x >>> 57) + (rv64_remu (c x) 143 <<< 7) +
    46 * rv64_remu (d x) 143) 143

def merkleHigh (x : Answer) :=
  rv64_remu ((b x >>> 56) + (rv64_remu (c x) 135 <<< 8) +
    rv64_remu (d x) 135) 135

private theorem highWords (x : Answer) (k j : ℕ) (hkj : k+j = 64) :
    x.toNat / 2^(64+k) =
      (b x).toNat / 2^k + (c x).toNat * 2^j + (d x).toNat * 2^(64+j) := by
  have hd : x.toNat / 2^192 < 2^64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide),← pow_add]
    exact x.isLt
  simp only [b,c,d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hd]
  have hb : x.toNat / 2^64 % 2^64 / 2^k = x.toNat / 2^(64+k) % 2^j := by
    rw [pow_add 2 64 k, ← Nat.div_div_eq_div_mul]
    exact (show x.toNat / 2^64 % 2^64 / 2^k = x.toNat / 2^64 % (2^k * 2^j) / 2^k by
      rw [← pow_add,hkj]).trans (Nat.mod_mul_right_div_self ..)
  rw [hb,pow_add 2 64 j]
  have h1 := Nat.mod_add_div (x.toNat / 2^(64+k)) (2^j)
  rw [Nat.div_div_eq_div_mul,← pow_add, Nat.add_assoc 64, hkj] at h1
  have h2 := Nat.mod_add_div (x.toNat / 2^128) (2^64)
  rw [Nat.div_div_eq_div_mul,← pow_add] at h2
  refine h1.symm.trans ?_
  conv => lhs; rhs; rhs; rw [← h2]
  ring

private theorem bias (w : Word) :
    ((-(w &&& 1)) &&& 68).toNat = w.toNat % 2 * 68 := by
  have he : (w &&& 1).toNat = w.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  rcases (show w.toNat % 2 = 0 ∨ w.toNat % 2 = 1 by omega) with h|h
  · rw [show w &&& 1 = 0 by exact BitVec.eq_of_toNat_eq (he.trans h),h]; decide
  · rw [show w &&& 1 = 1 by exact BitVec.eq_of_toNat_eq (he.trans h),h]; decide

private theorem highPrefix (x : Answer) :
    (((rv64_remu (c x) 135) <<< 7) ||| (b x >>> 57)).toNat =
      (b x).toNat / 2^57 + (c x).toNat % 135 * 2^7 := by
  have hb : (b x).toNat / 2^57 < 2^7 := by
    rw [Nat.div_lt_iff_lt_mul (by decide),← pow_add]
    exact (b x).isLt
  have hc : (c x).toNat % 135 * 2^7 < 2^64 := by omega
  rw [BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    rv64_remu_toNat _ _ (by decide),Nat.shiftRight_eq_div_pow]
  change (b x).toNat / 2^57 ||| ((((c x).toNat % 135) <<< 7) % 2^64) = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt hc,← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift hb,Nat.shiftLeft_eq]

private theorem tailEq (n : ℕ) :
    n % 2 * 68 + n / 2 ≡ n * 2^71 [MOD 135] := by
  have h : 1 ≡ 2 * 68 [MOD 135] := by decide
  have u : 68 ≡ 2^71 [MOD 135] := by decide
  have hz := h.mul_left (n / 2)
  rw [Nat.mul_one] at hz
  refine ((Nat.ModEq.refl (n % 2 * 68)).add hz).trans ?_
  rw [← Nat.mul_assoc,← Nat.add_mul, Nat.mul_comm (n / 2),Nat.mod_add_div]
  exact u.mul_left n

theorem chain_high (x : Answer) :
    (chainHigh x).toNat = x.toNat / 2^121 % 135 := by
  have hd := (d x).isLt
  have hb := (b x).isLt
  have hw := highWords x 57 7 rfl
  rw [chainHigh,rv64_remu_toNat _ _ (by decide),BitVec.toNat_add,BitVec.toNat_add,
    highPrefix,bias,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change (_ : ℕ) % 135 = x.toNat / 2^(64+57) % 135
  have h1 : (b x).toNat / 2^57 + (c x).toNat % 135 * 2^7 +
      (d x).toNat % 2 * 68 < 2^64 := by omega
  have h2 : (b x).toNat / 2^57 + (c x).toNat % 135 * 2^7 +
      (d x).toNat % 2 * 68 + (d x).toNat / 2^1 < 2^64 := by omega
  rw [hw,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.add_assoc _ (_ * 68)]
  exact ((Nat.ModEq.refl _).add ((Nat.mod_modEq _ _).mul_right _)).add (tailEq _)

theorem guard_high (x : Answer) :
    (guardHigh x).toNat = x.toNat / 2^121 % 143 := by
  have hb := (b x).isLt
  have hw := highWords x 57 7 rfl
  rw [guardHigh,rv64_remu_toNat _ _ (by decide),BitVec.toNat_add,BitVec.toNat_add,
    BitVec.toNat_mul,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    rv64_remu_toNat _ _ (by decide),rv64_remu_toNat _ _ (by decide),
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]

  change (_ : ℕ) % 143 = x.toNat / 2^(64+57) % 143
  change (((b x).toNat / 2^57 + (c x).toNat % 143 * 2^7 % 2^64) % 2^64 +
    (46 * ((d x).toNat % 143)) % 2^64) % 2^64 % 143 = _
  rw [hw,Nat.mod_eq_of_lt (show (c x).toNat % 143 * 2^7 < 2^64 by omega),
    Nat.mod_eq_of_lt (show (b x).toNat / 2^57 + (c x).toNat % 143 * 2^7 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 46 * ((d x).toNat % 143) < 2^64 by omega),
    Nat.mod_eq_of_lt (show (b x).toNat / 2^57 + (c x).toNat % 143 * 2^7 +
      46 * ((d x).toNat % 143) < 2^64 by omega),Nat.mul_comm 46]
  have e : 46 ≡ 2^71 [MOD 143] := by decide
  exact ((Nat.ModEq.refl _).add ((Nat.mod_modEq _ _).mul_right _)).add
    ((Nat.mod_modEq _ _).mul e)

theorem merkle_high (x : Answer) :
    (merkleHigh x).toNat = x.toNat / 2^120 % 135 := by
  have hb := (b x).isLt
  have hw := highWords x 56 8 rfl
  rw [merkleHigh,rv64_remu_toNat _ _ (by decide),BitVec.toNat_add,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    rv64_remu_toNat _ _ (by decide),rv64_remu_toNat _ _ (by decide),
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]

  change (_ : ℕ) % 135 = x.toNat / 2^(64+56) % 135
  change (((b x).toNat / 2^56 + (c x).toNat % 135 * 2^8 % 2^64) % 2^64 +
    (d x).toNat % 135) % 2^64 % 135 = _
  rw [hw,Nat.mod_eq_of_lt (show (c x).toNat % 135 * 2^8 < 2^64 by omega),
    Nat.mod_eq_of_lt (show (b x).toNat / 2^56 + (c x).toNat % 135 * 2^8 < 2^64 by omega),
    Nat.mod_eq_of_lt (show (b x).toNat / 2^56 + (c x).toNat % 135 * 2^8 +
      (d x).toNat % 135 < 2^64 by omega)]
  have e : 1 ≡ 2^72 [MOD 135] := by decide
  have he := (Nat.mod_modEq (d x).toNat 135).mul e
  rw [Nat.mul_one] at he
  exact ((Nat.ModEq.refl _).add ((Nat.mod_modEq _ _).mul_right _)).add he

/-- The three little-endian registers are combined without discarding
the extra bit of a chain value. -/
def registers (lo mid hi : Word) : Node :=
  BitVec.ofNat 129 (lo.toNat + (mid.toNat + hi.toNat * 2^64) * 2^64)

private theorem packUpper (k j : ℕ) (hk : k+j = 64) (a q : Word) :
    ((a &&& BitVec.ofNat 64 (2^k-1)) ||| (q <<< k)).toNat +
      (q >>> j).toNat * 2^64 = a.toNat % 2^k + q.toNat * 2^k := by
  have hm : 2^k - 1 < 2^64 := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 64 by omega)
    omega
  have h64 : (2:ℕ)^64 = 2^j * 2^k := by rw [← pow_add,Nat.add_comm j,hk]
  have he : q.toNat <<< k % 2^64 = ((q.toNat % 2^j) <<< k) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,h64,Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hm,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_shiftLeft,he,
    nat_lor_eq_add_of_shift (Nat.mod_lt _ (by positivity)),BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,h64, Nat.add_assoc,← Nat.mul_assoc,← Nat.add_mul,
    Nat.mul_comm (_ / _), Nat.mod_add_div]

private theorem packed (x : Answer) (r k j : ℕ) (hk : k+j = 64) (q : Word)
    (hq : q.toNat = x.toNat / 2^(64+k) % r) :
    registers (x.extractLsb' 0 64) ((b x &&& BitVec.ofNat 64 (2^k-1)) ||| (q <<< k))
      (q >>> j) = reduce (r * 2^(64+k)) x := by
  have hb : (b x).toNat % 2^k = x.toNat / 2^64 % 2^k := by
    rw [b,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k ≤ 64))]
  unfold registers reduce
  rw [packUpper k j hk, hb, hq, BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
    Nat.mul_comm r, Nat.mod_mul]
  rw [pow_add, Nat.mod_mul]
  congr 1
  ring

theorem chain (x : Answer) :
    registers (x.extractLsb' 0 64) ((b x &&& 0x01ffffffffffffff) ||| (chainHigh x <<< 57))
      (chainHigh x >>> 7) = reduce chainRadix x :=
  packed x 135 57 7 rfl _ (chain_high x)

theorem guard (x : Answer) :
    registers (x.extractLsb' 0 64) ((b x &&& 0x01ffffffffffffff) ||| (guardHigh x <<< 57))
      (guardHigh x >>> 7) = reduce guardRadix x :=
  packed x 143 57 7 rfl _ (guard_high x)

theorem merkle (x : Answer) :
    registers (x.extractLsb' 0 64) ((b x &&& 0x00ffffffffffffff) ||| (merkleHigh x <<< 56))
      0 = reduce merkleRadix x := by
  have h : merkleHigh x >>> 8 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,merkle_high]
    exact Nat.div_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 135)) (by decide))
  exact h ▸ packed x 135 56 8 rfl _ (merkle_high x)

end Limbs

/-! The readback and reduction at the fast WOTS loop. Verification and
signing use identical words. Key generation has a different register
allocation. Each block costs 25 ordinary cycles, including two REMUs. -/
namespace Fast
open Limbs

def sharedCode : List (BitVec 32) := [
    0x00063683#32, 0x00863803#32, 0x01063303#32, 0x01863383#32, 0x03237333#32,
    0x00731313#32, 0x03985e13#32, 0x01c36333#32, 0x0013fe13#32, 0x41c00e33#32,
    0x044e7e13#32, 0x01c30333#32, 0x0013d393#32, 0x00730333#32, 0x03237333#32,
    0x00987833#32, 0x03931393#32, 0x00786833#32, 0x00735893#32]

shrincs_block sharedRun := symRun {} sharedCode 0x1000#64 19

def kgCode : List (BitVec 32) := [
    0x00063783#32, 0x00863e83#32, 0x01063303#32, 0x01863383#32, 0x03237333#32,
    0x00731313#32, 0x039ede13#32, 0x01c36333#32, 0x0013fe13#32, 0x41c00e33#32,
    0x044e7e13#32, 0x01c30333#32, 0x0013d393#32, 0x00730333#32, 0x03237333#32,
    0x009efeb3#32, 0x03931393#32, 0x007eeeb3#32, 0x00735813#32]

shrincs_block kgRun := symRun {} kgCode 0x1000#64 19

theorem verify_at : CodeAt verifyImage 0x30a0#64 sharedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem sign_at : CodeAt signImage 0x37a8#64 sharedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem keygen_at : CodeAt keygenImage 0x1be0#64 kgCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

private theorem validOutputs (s : MachineState) (hv : hashArgumentsValid s = true)
    (n : ℕ) (hn : n ≤ 24) (hal : n % 8 = 0) :
    accessValid (s.getReg .x12 + BitVec.ofNat 64 n) 8 = true := by
  simp only [hashArgumentsValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have h1 := hv.1.2
  have h2 := hv.2
  unfold MEMORY_BYTES at h2
  have e : (s.getReg .x12 + BitVec.ofNat 64 n).toNat = (s.getReg .x12).toNat + n := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat
  · rw [e]; unfold MEMORY_BYTES; omega
  · rw [e]; omega

theorem readback {image : Image} {pc : Word} (hc : CodeAt image pc sharedCode)
    (s : MachineState) (ans : Answer) (hpc : s.pc + 4 = pc)
    (hv : hashArgumentsValid s = true)
    (ha : s.getReg .x18 = 135) (hm : s.getReg .x9 = 0x01ffffffffffffff) :
    ∃ t, Steps image (writeHash s ans) 19 25 t ∧ t.pc = pc + 76 ∧
      registers (t.getReg .x13) (t.getReg .x16) (t.getReg .x17) = reduce chainRadix ans ∧
      RegsPreserved [.x13,.x16,.x17,.x6,.x7,.x28] s t ∧
      (t.getReg .x17).toNat < 2 ∧ ∀ a, t.getMem a = (writeHash s ans).getMem a := by
  have ho : sharedRun.res.obligs (writeHash s ans) := by
    simp only [Result.obligs,sharedRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,writeHash_getReg]
    exact ⟨validOutputs s hv 24 (by decide) rfl,validOutputs s hv 16 (by decide) rfl,
      validOutputs s hv 8 (by decide) rfl,validOutputs s hv 0 (by decide) rfl⟩
  have hst := symRun_reloc sharedRun rfl hc (writeHash s ans) hpc ho
  obtain ⟨e0,e8,e16,e24⟩ := writeHash_getMem_words s ans
  refine ⟨_,hst.of_eq rfl rfl,?_,?_,?_,?_,?_⟩
  · simp only [SymState.toState_pc,sharedRun.res,E.eval]
    exact bv_reloc_eq pc _ _ rfl
  · rw [← Limbs.chain]
    simp only [SymState.toState_getReg,sharedRun.res,RegFile.get,E.eval,BinOp.eval,
      writeHash_getReg,ha,hm,e0,e8,e16,e24]
    rfl
  · intro r hr
    exact (SymState.regsPreserved (st := sharedRun.res.st) rfl (writeHash s ans) _ r hr).trans
      (writeHash_getReg ..)
  · simp only [SymState.toState_getReg,sharedRun.res,RegFile.get,E.eval,BinOp.eval,
      writeHash_getReg,ha,e8,e16,e24]
    change (chainHigh ans >>> 7).toNat < 2
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,chain_high]
    omega
  · intro a
    rfl
theorem keyReadback {image : Image} {pc : Word} (hc : CodeAt image pc kgCode)
    (s : MachineState) (ans : Answer) (hpc : s.pc + 4 = pc)
    (hv : hashArgumentsValid s = true)
    (ha : s.getReg .x18 = 135) (hm : s.getReg .x9 = 0x01ffffffffffffff) :
    ∃ t, Steps image (writeHash s ans) 19 25 t ∧ t.pc = pc + 76 ∧
      registers (t.getReg .x15) (t.getReg .x29) (t.getReg .x16) = reduce chainRadix ans ∧
      RegsPreserved [.x15,.x29,.x16,.x6,.x7,.x28] s t ∧
      (t.getReg .x16).toNat < 2 ∧ ∀ a, t.getMem a = (writeHash s ans).getMem a := by
  have ho : kgRun.res.obligs (writeHash s ans) := by
    simp only [Result.obligs,kgRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,writeHash_getReg]
    exact ⟨validOutputs s hv 24 (by decide) rfl,validOutputs s hv 16 (by decide) rfl,
      validOutputs s hv 8 (by decide) rfl,validOutputs s hv 0 (by decide) rfl⟩
  have hst := symRun_reloc kgRun rfl hc (writeHash s ans) hpc ho
  obtain ⟨e0,e8,e16,e24⟩ := writeHash_getMem_words s ans
  refine ⟨_,hst.of_eq rfl rfl,?_,?_,?_,?_,?_⟩
  · simp only [SymState.toState_pc,kgRun.res,E.eval]
    exact bv_reloc_eq pc _ _ rfl
  · rw [← Limbs.chain]
    simp only [SymState.toState_getReg,kgRun.res,RegFile.get,E.eval,BinOp.eval,
      writeHash_getReg,ha,hm,e0,e8,e16,e24]
    rfl
  · intro r hr
    exact (SymState.regsPreserved (st := kgRun.res.st) rfl (writeHash s ans) _ r hr).trans
      (writeHash_getReg ..)
  · simp only [SymState.toState_getReg,kgRun.res,RegFile.get,E.eval,BinOp.eval,
      writeHash_getReg,ha,e8,e16,e24]
    change (chainHigh ans >>> 7).toNat < 2
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,chain_high]
    omega
  · intro a
    rfl

def sharedPre : List (BitVec 32) := [
    0x01e53023#32, 0x00275313#32, 0x02869393#32, 0x00736333#32, 0x00653423#32,
    0x0186d313#32, 0x02881393#32, 0x00736333#32, 0x00653823#32, 0x01885313#32,
    0x02889393#32, 0x00736333#32, 0x00653c23#32]

shrincs_block sharedPreRun := symRun {} sharedPre 0x1000#64 13

def sharedInc : List (BitVec 32) := [
    0x00170713#32, 0x01ff0f33#32, 0xf6f71ae3#32]

shrincs_block sharedIncRun := symRun {} sharedInc 0x1000#64 3

def kgPre : List (BitVec 32) := [
    0x01e53023#32, 0x0026d313#32, 0x02879393#32, 0x00736333#32, 0x00653423#32,
    0x0187d313#32, 0x028e9393#32, 0x00736333#32, 0x00653823#32, 0x018ed313#32,
    0x02881393#32, 0x00736333#32, 0x00653c23#32]

shrincs_block kgPreRun := symRun {} kgPre 0x1000#64 13

def kgInc : List (BitVec 32) := [
    0x00168693#32, 0x01ff0f33#32, 0xf6e69ae3#32]

shrincs_block kgIncRun := symRun {} kgInc 0x1000#64 3

def start : Program → Word
  | .verify => 0x3068
  | .sign => 0x3770
  | .keygen => 0x1ba8

def choose (p : Program) {α : Type} (kg normal : α) : α :=
  match p with
  | .keygen => kg
  | _ => normal

def indexReg (p : Program) := choose p Reg.x13 Reg.x14
def endReg (p : Program) := choose p Reg.x14 Reg.x15

def valueRegs (p : Program) (s : MachineState) :=
  registers (s.getReg (choose p .x15 .x13)) (s.getReg (choose p .x29 .x16))
    (s.getReg (choose p .x16 .x17))

def temps (p : Program) : List Reg :=
  choose p [.x15,.x29,.x16,.x6,.x7,.x28] [.x13,.x16,.x17,.x6,.x7,.x28]

theorem pre_at (p : Program) :
    CodeAt (candidate.image p) (start p) (choose p kgPre sharedPre) := by
  cases p <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem hash_at (p : Program) (s : MachineState) (pc : s.pc = start p + 52) :
    fetch (candidate.image p) s = some (.base .ECALL) := by
  apply fetch_pc p _ _ _ pc
  cases p <;> rfl

theorem inc_at (p : Program) :
    CodeAt (candidate.image p) (start p + 132) (choose p kgInc sharedInc) := by
  cases p <;> exact CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def ready (p : Program) (s : MachineState) : MachineState :=
  (choose p kgPreRun.res sharedPreRun.res).st.toState s (start p + 52)

private theorem validInputs (s : MachineState) (hv : hashArgumentsValid s = true)
    (hb : s.getReg .x11 = 64) (n : ℕ) (hn : n ≤ 24) (hal : n % 8 = 0) :
    accessValid (s.getReg .x10 + BitVec.ofNat 64 n) 8 = true := by
  simp only [hashArgumentsValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,hb] at hv
  have h1 := hv.1.1.1.1
  have h2 := hv.1.1.2
  change (s.getReg .x10).toNat + 64 ≤ MEMORY_BYTES at h2
  unfold MEMORY_BYTES at h2
  have e : (s.getReg .x10 + BitVec.ofNat 64 n).toNat = (s.getReg .x10).toNat + n := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat
  · rw [e]; unfold MEMORY_BYTES; omega
  · rw [e]; omega

theorem prepare (p : Program) (s : MachineState) (pc : s.pc = start p)
    (hv : hashArgumentsValid s = true) (hb : s.getReg .x11 = 64) :
    Steps (candidate.image p) s 13 13 (ready p s) ∧
    RegsPreserved [.x6,.x7] s (ready p s) := by
  cases p with
  | keygen =>
    have ho : kgPreRun.res.obligs s := by
      simp only [Result.obligs,kgPreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨validInputs s hv hb 24 (by decide) rfl,validInputs s hv hb 16 (by decide) rfl,
        validInputs s hv hb 8 (by decide) rfl,validInputs s hv hb 0 (by decide) rfl⟩
    exact ⟨symRun_reloc kgPreRun rfl (pre_at .keygen) s pc ho,
      SymState.regsPreserved (st := kgPreRun.res.st) rfl s _⟩
  | sign =>
    have ho : sharedPreRun.res.obligs s := by
      simp only [Result.obligs,sharedPreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨validInputs s hv hb 24 (by decide) rfl,validInputs s hv hb 16 (by decide) rfl,
        validInputs s hv hb 8 (by decide) rfl,validInputs s hv hb 0 (by decide) rfl⟩
    exact ⟨symRun_reloc sharedPreRun rfl (pre_at .sign) s pc ho,
      SymState.regsPreserved (st := sharedPreRun.res.st) rfl s _⟩
  | verify =>
    have ho : sharedPreRun.res.obligs s := by
      simp only [Result.obligs,sharedPreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨validInputs s hv hb 24 (by decide) rfl,validInputs s hv hb 16 (by decide) rfl,
        validInputs s hv hb 8 (by decide) rfl,validInputs s hv hb 0 (by decide) rfl⟩
    exact ⟨symRun_reloc sharedPreRun rfl (pre_at .verify) s pc ho,
      SymState.regsPreserved (st := sharedPreRun.res.st) rfl s _⟩

theorem bump (p : Program) (s : MachineState) (pc : s.pc = start p + 132) :
    ∃ t, Steps (candidate.image p) s 3 3 t ∧
      t.pc = (if s.getReg (indexReg p) + 1 = s.getReg (endReg p) then
        start p + 144 else start p) ∧
      t.getReg (indexReg p) = s.getReg (indexReg p) + 1 ∧
      t.getReg .x30 = s.getReg .x30 + s.getReg .x31 ∧
      RegsPreserved [indexReg p,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  cases p with
  | keygen =>
    have he := symRun_reloc kgIncRun rfl (inc_at .keygen) s pc (by simp [Result.obligs,kgIncRun.res,Oblig.all])
    refine ⟨_,he,?_,rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩
    simp only [SymState.toState_pc,kgIncRun.res,E.eval,CmpOp.eval,BinOp.eval,
      bne_iff_ne,indexReg,endReg,choose]
    split <;> split <;> first | rfl | contradiction
  | sign =>
    have he := symRun_reloc sharedIncRun rfl (inc_at .sign) s pc (by simp [Result.obligs,sharedIncRun.res,Oblig.all])
    refine ⟨_,he,?_,rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩
    simp only [SymState.toState_pc,sharedIncRun.res,E.eval,CmpOp.eval,BinOp.eval,
      bne_iff_ne,indexReg,endReg,choose]
    split <;> split <;> first | rfl | contradiction
  | verify =>
    have he := symRun_reloc sharedIncRun rfl (inc_at .verify) s pc (by simp [Result.obligs,sharedIncRun.res,Oblig.all])
    refine ⟨_,he,?_,rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩
    simp only [SymState.toState_pc,sharedIncRun.res,E.eval,CmpOp.eval,BinOp.eval,
      bne_iff_ne,indexReg,endReg,choose]
    split <;> split <;> first | rfl | contradiction
def highReg (p : Program) := choose p Reg.x16 Reg.x17
def midReg (p : Program) := choose p Reg.x29 Reg.x16
def lowReg (p : Program) := choose p Reg.x15 Reg.x13


theorem readback_at (p : Program) (s : MachineState) (ans : Answer)
    (hpc : s.pc = start p + 52) (hv : hashArgumentsValid s = true)
    (ha : s.getReg .x18 = 135) (hm : s.getReg .x9 = 0x01ffffffffffffff) :
    ∃ t, Steps (candidate.image p) (writeHash s ans) 19 25 t ∧ t.pc = start p + 132 ∧
      valueRegs p t = reduce chainRadix ans ∧ RegsPreserved (temps p) s t ∧
      (t.getReg (highReg p)).toNat < 2 ∧ ∀ a, t.getMem a = (writeHash s ans).getMem a := by
  cases p with
  | keygen => exact keyReadback keygen_at s ans (by rw [hpc]; rfl) hv ha hm
  | sign => exact readback sign_at s ans (by rw [hpc]; rfl) hv ha hm
  | verify => exact readback verify_at s ans (by rw [hpc]; rfl) hv ha hm

theorem kept_value (p : Program) {t u : MachineState}
    (h : RegsPreserved [indexReg p,.x30] t u) : valueRegs p u = valueRegs p t := by
  unfold valueRegs
  rw [h _ (by cases p <;> decide), h _ (by cases p <;> decide), h _ (by cases p <;> decide)]

def clobbers (p : Program) := indexReg p :: Reg.x30 :: temps p

def nextPC (p : Program) (s : MachineState) :=
  if s.getReg (indexReg p) + 1 = s.getReg (endReg p) then start p + 144 else start p

structure Iterated (p : Program) (s t : MachineState) (ans : Answer) : Prop where
  pc : t.pc = nextPC p s
  index : t.getReg (indexReg p) = s.getReg (indexReg p) + 1
  address : t.getReg .x30 = s.getReg .x30 + s.getReg .x31
  node : valueRegs p t = reduce chainRadix ans
  high : (t.getReg (highReg p)).toNat < 2
  regs : RegsPreserved (clobbers p) s t
  mem : ∀ a, t.getMem a = (writeHash (ready p s) ans).getMem a

structure Inputs (p : Program) (s : MachineState) : Prop where
  pc : s.pc = start p
  valid : hashArgumentsValid s = true
  bytes : s.getReg .x11 = 64
  sys : s.getReg .x5 = 0
  modulus : s.getReg .x18 = 135
  mask : s.getReg .x9 = 0x01ffffffffffffff

theorem ready_valid (p : Program) {s : MachineState} (h : Inputs p s)
    (hr : RegsPreserved [.x6,.x7] s (ready p s)) : hashArgumentsValid (ready p s) = true := by
  unfold hashArgumentsValid
  rw [hr .x10 (by decide),hr .x11 (by decide),hr .x12 (by decide)]
  exact h.valid

private theorem afterHash (p : Program) (s : MachineState) (h : Inputs p s)
    (hr : RegsPreserved [.x6,.x7] s (ready p s)) (ans : Answer) :
    ∃ u, Steps (candidate.image p) (writeHash (ready p s) ans) 22 28 u ∧ Iterated p s u ans := by
  obtain ⟨t,hs,pc,node,reg,hiBit,mem⟩ := readback_at p (ready p s) ans rfl (ready_valid p h hr)
    ((hr _ (by decide)).trans h.modulus) ((hr _ (by decide)).trans h.mask)
  obtain ⟨u,hu,hpc,hi,ha,hr',hm⟩ := bump p t pc
  have rg : RegsPreserved (temps p) s t := hr.trans reg
    (by cases p <;> simp [temps,choose]) (fun _ e => e)
  have i := rg (indexReg p) (by cases p <;> decide)
  have e := rg (endReg p) (by cases p <;> decide)
  refine ⟨u,hs.trans hu,?_,?_,?_,(kept_value p hr').trans node,?_,?_,fun a => (hm a).trans (mem a)⟩
  · rw [hpc,i,e]; rfl
  · rw [hi,i]
  · rw [ha,rg .x30 (by cases p <;> decide),rg .x31 (by cases p <;> decide)]
  · rw [hr' _ (by cases p <;> decide)]; exact hiBit
  · exact rg.trans hr' (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      (by simp [clobbers])

/-- One complete iteration, including four query stores, HASH, the
full-width reduction and both outcomes of the loop branch. -/
theorem iteration (p : Program) (s : MachineState) (h : Inputs p s)
    (blk : Block) (hq : hashInput (ready p s) = asQuery blk) :
    SimRun (candidate.image p) s (ask blk) 36
      (fun t ans cost => Iterated p s t ans ∧ cost = ⟨36,171,1,1⟩) := by
  obtain ⟨hp,hr⟩ := prepare p s h.pc h.valid h.bytes
  have hh := SimRun.of_hash (hash_at p (ready p s) rfl)
    ((hr _ (by decide)).trans h.sys) (ready_valid p h hr) hq
  have ht := hh.then_steps_var (M := 22)
    (Q := fun t ans cost => Iterated p s t ans ∧ cost = ⟨23,158,1,1⟩) (by
      rintro _ ans _ ⟨rfl,rfl⟩ _
      obtain ⟨u,hu,hi⟩ := afterHash p s h hr ans
      exact ⟨22,28,u,le_rfl,hu,hi,rfl⟩)
  refine (SimRun.steps_then hp ht).conseq le_rfl ?_
  rintro _ _ _ ⟨_,⟨hi,rfl⟩,_,rfl⟩ _
  exact ⟨hi,rfl⟩

def joinWord (x y : Word) := (x >>> 24) ||| (y <<< 40)
def wordAt (s : MachineState) (i : ℕ) := s.getMem (s.getReg .x10 + BitVec.ofNat 64 (8*i))
def Pad (s : MachineState) := ∀ i, 4 ≤ i → i < 8 → wordAt s i = 0

theorem ready_mem (p : Program) (s : MachineState) (a : Word) :
    (ready p s).getMem a =
      if a = s.getReg .x10 + 24 then joinWord (s.getReg (midReg p)) (s.getReg (highReg p))
      else if a = s.getReg .x10 + 16 then joinWord (s.getReg (lowReg p)) (s.getReg (midReg p))
      else if a = s.getReg .x10 + 8 then (s.getReg (indexReg p) >>> 2) ||| (s.getReg (lowReg p) <<< 40)
      else if a = s.getReg .x10 + 0 then s.getReg .x30 else s.getMem a := by
  cases p <;> rfl

theorem ready_pad (p : Program) (s : MachineState) (i : ℕ) (hi : 4 ≤ i) (hj : i < 8) :
    (ready p s).getMem (s.getReg .x10 + BitVec.ofNat 64 (8*i)) = wordAt s i := by
  rw [ready_mem,wordAt]
  simp only [BitVec.add_right_inj]
  interval_cases i <;> rfl

private theorem eight (w : ℕ → Word) (a b c d : Word)
    (h0 : w 0 = a) (h1 : w 1 = b) (h2 : w 2 = c) (h3 : w 3 = d)
    (hz : ∀ i, 4 ≤ i → i < 8 → w i = 0) :
    (S2795.Wire.packWords 8 w).toNat = a.toNat + b.toNat * 2^64 + c.toNat * 2^128 +
      d.toNat * 2^192 := by
  simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero,
    h0,h1,h2,h3,hz 4 (by decide) (by decide),hz 5 (by decide) (by decide),
    hz 6 (by decide) (by decide),hz 7 (by decide) (by decide)]
  norm_num [show (0 : Word).toNat = 0 from rfl]

theorem ready_words (p : Program) (s : MachineState) (hp : Pad s) :
    let w := fun i => (ready p s).getMem (s.getReg .x10 + BitVec.ofNat 64 (8*i))
    (S2795.Wire.packWords 8 w).toNat = (s.getReg .x30).toNat +
      ((s.getReg (indexReg p) >>> 2) ||| (s.getReg (lowReg p) <<< 40)).toNat * 2^64 +
      (joinWord (s.getReg (lowReg p)) (s.getReg (midReg p))).toNat * 2^128 +
      (joinWord (s.getReg (midReg p)) (s.getReg (highReg p))).toNat * 2^192 := by
  apply eight
  · rw [ready_mem]; simp only [BitVec.add_right_inj,Nat.reduceMul,BitVec.reduceEq,if_true,if_false]
  · rw [ready_mem]; simp only [BitVec.add_right_inj,Nat.reduceMul,BitVec.reduceEq,if_true,if_false]
  · rw [ready_mem]; simp only [BitVec.add_right_inj,Nat.reduceMul,BitVec.reduceEq,if_true,if_false]
  · rw [ready_mem]; simp only [BitVec.add_right_inj,Nat.reduceMul,BitVec.reduceEq,if_true,if_false]
  · exact fun i hi hj => (ready_pad p s i hi hj).trans (hp i hi hj)

private theorem blend (u v : Word) (k : ℕ) (hu : u.toNat / 2^k < 2^40) :
    ((u >>> k) ||| (v <<< 40)).toNat = u.toNat / 2^k + v.toNat % 2^24 * 2^40 := by
  have hv : (v.toNat <<< 40) % 2^64 = (v.toNat % 2^24) <<< 40 := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (2:ℕ)^64 = 2^24 * 2^40 from rfl,Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_shiftLeft,hv,nat_lor_eq_add_of_shift hu]

private theorem joined (u v : Word) :
    (joinWord u v).toNat = u.toNat / 2^24 + v.toNat % 2^24 * 2^40 := by
  refine blend u v 24 ?_
  rw [Nat.div_lt_iff_lt_mul (by decide),← pow_add]
  exact u.isLt

def headerWord (u : Pos) (l j st : ℕ) : ℕ :=
  5 + 256 * (l + 4 * (HT.tree u l + 2^37 * (HT.leaf u l + 1024 * (j + 32 * st))))

theorem header_step (u : Pos) (l j st : ℕ) :
    headerWord u l j (st+1) = headerWord u l j st + 2^62 := by
  unfold headerWord
  ring

theorem header_split (u : Pos) (l j st : ℕ) (hl : l < 4) (hj : j < 32) :
    headerWord u l j st % 2^64 + st / 4 * 2^64 = headerWord u l j st := by
  have ht := Address.tree_lt u l
  have hi := Address.leaf_lt u l
  unfold headerWord
  omega

theorem value_nat (p : Program) (s : MachineState) (h : (s.getReg (highReg p)).toNat < 2) :
    (valueRegs p s).toNat = (s.getReg (lowReg p)).toNat +
      ((s.getReg (midReg p)).toNat + (s.getReg (highReg p)).toNat * 2^64) * 2^64 := by
  change (registers (s.getReg (lowReg p)) (s.getReg (midReg p)) (s.getReg (highReg p))).toNat = _
  rw [registers,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have ha := (s.getReg (lowReg p)).isLt
  have hb := (s.getReg (midReg p)).isLt
  omega

structure WalkState (p : Program) (s : MachineState) (u : Pos) (l j st last : ℕ) (x : Node)
    extends Inputs p s where
  ctr : (s.getReg (indexReg p)).toNat = st
  stop : (s.getReg (endReg p)).toNat = last
  inc : s.getReg .x31 = 2^62
  header : s.getReg .x30 = BitVec.ofNat 64 (headerWord u l j st)
  high : (s.getReg (highReg p)).toNat < 2
  node : valueRegs p s = x
  clear : Pad s
  dst : s.getReg .x12 + 32 = s.getReg .x10

theorem query_value (p : Program) (s : MachineState) (u : Pos) (l j st last : ℕ) (x : Node)
    (hl : l < 4) (hj : j < L l - 3) (hst : st < 128)
    (h : WalkState p s u l j st last x) (ends : List Node) :
    hashInput (ready p s) = asQuery (HT.step u l j st ends x) := by
  have hj' : j < 32 := by interval_cases l <;> simp [L] at hj <;> omega
  have hf : Address.Fits 5 l (HT.tree u l) (HT.leaf u l) j st 0 :=
    ⟨by decide,hl,Address.tree_lt _ _,Address.leaf_lt _ _,hj',hst,by decide⟩
  have hr := (prepare p s h.pc h.valid h.bytes).2
  have hv := h.valid
  simp only [hashArgumentsValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,h.bytes] at hv
  have hal := hv.1.1.1.1
  have hb := hv.1.1.2
  change (s.getReg .x10).toNat + 64 ≤ 2^24 at hb
  unfold hashInput
  rw [hr .x11 (by decide), h.bytes,hr .x10 (by decide)]
  simp only [HT.step, if_pos hj]
  apply congrArg (fun block : Block => asQuery block)
  apply BitVec.eq_of_toNat_eq
  have he := readBuffer_eq_packWords (ready p s) (s.getReg .x10) 8 hal (by omega)
  change (readBuffer _ _ (8*8)).toNat = _
  rw [he,BitVec.toNat_cast,ready_words p s h.clear,Address.exact_block hf,
    blend _ _ _ (by rw [h.ctr];omega),joined,joined,h.ctr,h.header,BitVec.toNat_ofNat,
    ← h.node,value_nat p s h.high]
  have hhw := header_split u l j st hl hj'
  have hh := h.high
  unfold headerWord at *
  simp only [show (0 : Node).toNat = 0 from rfl]
  omega

/-- The answer and the four low words of the query occupy eight adjacent
words. The four padding words lie outside this interval. -/
def Unchanged (s t : MachineState) := ∀ a : Word,
  (∀ i : ℕ, i < 8 → a ≠ s.getReg .x12 + BitVec.ofNat 64 (8*i)) → t.getMem a = s.getMem a

theorem writes (p : Program) {s t : MachineState} {ans : Answer} (h : Inputs p s)
    (dst : s.getReg .x12 + 32 = s.getReg .x10) (e : Iterated p s t ans) : Unchanged s t := by
  intro a ha
  have hr := (prepare p s h.pc h.valid h.bytes).2
  have out : a ≠ s.getReg .x12 := by simpa using ha 0 (by decide)
  rw [e.mem,writeHash_getMem_ne _ _ _ (by rw [hr _ (by decide)]; exact out)
      (by rw [hr _ (by decide)]; exact ha 1 (by decide))
      (by rw [hr _ (by decide)]; exact ha 2 (by decide))
      (by rw [hr _ (by decide)]; exact ha 3 (by decide)),ready_mem,← dst]
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc,
    if_neg (show a ≠ s.getReg .x12 + (32 + 24) from ha 7 (by decide)),if_neg (show a ≠ s.getReg .x12 + (32 + 16) from ha 6 (by decide)),if_neg (show a ≠ s.getReg .x12 + (32 + 8) from ha 5 (by decide)),
    if_neg (show a ≠ s.getReg .x12 + (32 + 0) from ha 4 (by decide))]

theorem keep_pad {s t : MachineState} (w : Unchanged s t)
    (hs : t.getReg .x10 = s.getReg .x10) (hd : s.getReg .x12 + 32 = s.getReg .x10)
    (hp : Pad s) : Pad t := by
  intro i hi hj
  unfold wordAt
  rw [hs,w]
  · exact hp i hi hj
  intro k hk
  rw [← hd,BitVec.add_assoc,ne_eq,BitVec.add_right_inj]
  interval_cases i <;> interval_cases k <;> decide

structure Arrived (p : Program) (t : MachineState) (last : ℕ) (out : Node) : Prop where
  pc : t.pc = start p + 144
  index : (t.getReg (indexReg p)).toNat = last
  high : (t.getReg (highReg p)).toNat < 2
  node : valueRegs p t = out

def At (p : Program) (s : MachineState) (u : Pos) (l j st last : ℕ) (x : Node) :=
  if st = last then Arrived p s last x else WalkState p s u l j st last x

theorem advanceLoop (p : Program) {s t : MachineState} {ans : Answer}
    {u : Pos} {l j st last : ℕ} {x : Node}
    (h : WalkState p s u l j st last x) (e : Iterated p s t ans)
    (hl : st < last) (hb : last ≤ 128) :
    At p t u l j (st+1) last (reduce chainRadix ans) := by
  have hh : (s.getReg (indexReg p) + 1).toNat = st+1 := by
    rw [BitVec.toNat_add,h.ctr]
    change (st + 1) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have iffLast : s.getReg (indexReg p) + 1 = s.getReg (endReg p) ↔ st + 1 = last :=
    ⟨fun eq => hh.symm.trans ((congrArg BitVec.toNat eq).trans h.stop),
      fun eq => BitVec.eq_of_toNat_eq (hh.trans (eq.trans h.stop.symm))⟩
  have hi : (t.getReg (indexReg p)).toNat = st+1 := by rw [e.index,hh]
  have hpc := e.pc
  rw [nextPC] at hpc
  unfold At
  split
  · rename_i he
    rw [if_pos (iffLast.mpr he)] at hpc
    exact ⟨hpc,hi.trans he,e.high,e.node⟩
  · rename_i he
    rw [if_neg (mt iffLast.mp he)] at hpc
    have h10 := e.regs .x10 (by cases p <;> decide)
    have h11 := e.regs .x11 (by cases p <;> decide)
    have h12 := e.regs .x12 (by cases p <;> decide)
    have h31 := e.regs .x31 (by cases p <;> decide)
    refine ⟨⟨hpc,?_,h11.trans h.bytes, (e.regs .x5 (by cases p <;> decide)).trans h.sys,
      (e.regs .x18 (by cases p <;> decide)).trans h.modulus,
      (e.regs .x9 (by cases p <;> decide)).trans h.mask⟩,hi,?_,h31.trans h.inc,?_,
      e.high,e.node,keep_pad (writes p h.toInputs h.dst e) h10 h.dst h.clear,?_⟩
    · unfold hashArgumentsValid
      rw [h10,h11,h12]; exact h.valid
    · rw [e.regs _ (by cases p <;> decide),h.stop]
    · rw [e.address,h.header,h.inc,header_step,BitVec.ofNat_add]
      rfl
    · rw [h12,h10,h.dst]

structure Done (p : Program) (s : MachineState) (last n : ℕ)
    (t : MachineState) (y : Node) (cost : ExecCost) : Prop where
  out : Arrived p t last y
  regs : RegsPreserved (clobbers p) s t
  mem : Unchanged s t
  spent : cost = ⟨36*n,171*n,n,n⟩

/-- From the first store until the fall-through of the last BNE. This
includes all answer-dependent behavior. The last three chains of each
layer have extra endpoints and take a separate path in the executable. -/
theorem walk (p : Program) (u : Pos) (l j last : ℕ) (ends : List Node)
    (hl : l < 4) (hj : j < L l - 3) (hb : last ≤ 128)
    (n st : ℕ) (s : MachineState) (x : Node)
    (hs : st + n = last) (ha : At p s u l j st last x) :
    SimRun (candidate.image p) s (HT.walkM ask u l j ends n st x) (36*n)
      (Done p s last n) := by
  induction n generalizing s st x with
  | zero =>
    rw [Nat.add_zero] at hs
    rw [At,if_pos hs] at ha
    rw [HT.walkM]
    refine (SimRun.of_steps_val x (Steps.refl _)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨ha,.refl _ _,fun _ _ => rfl,rfl⟩
  | succ n ih =>
    have ht : st < last := by omega
    rw [At,if_neg (ne_of_lt ht)] at ha
    have hq := query_value p s u l j st last x hl hj (by omega) ha ends
    have h1 := iteration p s ha.toInputs _ hq
    rw [HT.walkM]
    refine (SimRun.bind (m₂ := 36*n)
      (P₂ := fun t _ _ => Done p t last n) h1 ?_).conseq (by omega) ?_
    · rintro t ans _ ⟨he,_⟩ _
      exact ih (st+1) t _ (by omega) (advanceLoop p ha he ht hb)
    · rintro t y c ⟨v,ans,_,_,⟨he,rfl⟩,_,hd,_,rfl⟩ _
      refine ⟨hd.out, he.regs.trans hd.regs (fun _ m => m) (fun _ m => m),?_,?_⟩
      · intro a hne
        rw [hd.mem a (by rw [he.regs .x12 (by cases p <;> decide)]; exact hne)]
        exact writes p ha.toInputs ha.dst he a hne
      · rw [hd.spent]
        simp only [ExecCost.add, Nat.mul_succ]
        congr 1 <;> omega

end Fast

end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-! Signer scan at 0x1370. Decompose the answer at bit 29 and reduce
the upper 227 bits in base 2^32. This gives both the carry and the
position before the expensive route decoding. -/
namespace Scan
open Limbs

def a (x : Answer) : Word := x.extractLsb' 0 64

def push (r w : Word) : Word :=
  rv64_remu ((r <<< 32) ||| (w &&& 0xffffffff)) 30732625

def feed (r u v : Word) : Word :=
  push (push r ((u <<< 3) ||| (v >>> 61))) (v >>> 29)

def residue (x : Answer) : Word :=
  let r := rv64_remu (d x >>> 29) 30732625
  let r := feed r (d x) (c x)
  let r := feed r (c x) (b x)
  let r := feed r (b x) (a x)
  (r <<< 29) ||| ((a x <<< 35) >>> 35)

private theorem push_spec (r w : Word) (n : ℕ) (hr : r.toNat = n % 30732625) :
    (push r w).toNat = (w.toNat % 2^32 + n * 2^32) % 30732625 := by
  have h : r.toNat * 2^32 < 2^64 := by omega
  rw [push,rv64_remu_toNat _ _ (by decide),BitVec.or_comm, BitVec.toNat_or, BitVec.toNat_and,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,Nat.mod_eq_of_lt h]
  change (w.toNat &&& (2^32 - 1) ||| (r.toNat * 2^32)) % 30732625 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,← Nat.shiftLeft_eq,
    nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)),hr]
  exact (Nat.ModEq.refl _).add ((Nat.mod_modEq ..).mul_right _)

private theorem splice (u v : Word) :
    ((u <<< 3) ||| (v >>> 61)).toNat % 2^32 =
      v.toNat / 2^61 + u.toNat % 2^29 * 8 := by
  have hv : v.toNat / 2^61 < 2^3 := by have := v.isLt; omega
  rw [BitVec.or_comm, BitVec.toNat_or, BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    show (2:ℕ)^64 = 2^61 * 2^3 from rfl,Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift hv]
  omega

private theorem feed_spec (r u v : Word) (n : ℕ)
    (hr : r.toNat = n / 2^29 % 30732625) (hu : u.toNat = n % 2^64) :
    (feed r u v).toNat = (v.toNat + n * 2^64) / 2^29 % 30732625 := by
  rw [feed, push_spec _ _ _ (push_spec _ _ _ hr),splice,hu,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have := v.isLt
  congr 1
  omega

private theorem feed_limb (r u v : Word) (n : ℕ)
    (hr : r.toNat = n / 2^64 / 2^29 % 30732625)
    (hu : u.toNat = n / 2^64 % 2^64) (hv : v.toNat = n % 2^64) :
    (feed r u v).toNat = n / 2^29 % 30732625 := by
  rw [feed_spec _ _ _ _ hr hu, hv,Nat.mul_comm (n / _),Nat.mod_add_div]

private theorem head (x : Answer) :
    (rv64_remu (d x >>> 29) 30732625).toNat = x.toNat / 2^192 / 2^29 % 30732625 := by
  have h : x.toNat / 2^192 < 2^64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide),← pow_add]
    exact x.isLt
  rw [rv64_remu_toNat _ _ (by decide),BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt h]
  rfl

theorem residue_spec (x : Answer) :
    (residue x).toNat = x.toNat % (HMSG_T * positions) := by
  have h1 := feed_limb _ (d x) (c x) (x.toNat / 2^128)
    (by rw [Nat.div_div_eq_div_mul x.toNat,← pow_add]; exact head x)
    (by rw [Nat.div_div_eq_div_mul,← pow_add,d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow])
    (by rw [c,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow])
  have h2 := feed_limb _ (c x) (b x) (x.toNat / 2^64)
    (by rw [Nat.div_div_eq_div_mul x.toNat,← pow_add]; exact h1)
    (by rw [Nat.div_div_eq_div_mul,← pow_add,c,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow])
    (by rw [b,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow])
  have h3 := feed_limb _ (b x) (a x) x.toNat h2
    (by rw [b,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow])
    (by rw [a,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one])
  have low : ((a x <<< 35) >>> 35).toNat = x.toNat % 2^29 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,a,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    omega
  have h : x.toNat / 2^29 % 30732625 * 2^29 < 2^64 := by omega
  dsimp only [residue]
  rw [BitVec.or_comm,BitVec.toNat_or, low, BitVec.toNat_shiftLeft,h3, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h,← Nat.shiftLeft_eq,nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)),
     show HMSG_T * positions = 2^29 * 30732625 from rfl,Nat.mod_mul]
  rw [Nat.mul_comm _ (2^29)]

def position (x : Answer) : Word := rv64_divu (residue x) 154000

def bucket (x : Answer) : Word :=
  rv64_mulhu (position x >>> 14) 595056260442243601

def top (x : Answer) : Word := bucket x >>> 9

def carry (x : Answer) : Word := position x * (-154000) + residue x

theorem position_spec (x : Answer) :
    (position x).toNat = x.toNat / HMSG_T % positions := by
  rw [position,rv64_divu_toNat _ _ (by decide),residue_spec]
  exact Nat.mod_mul_right_div_self ..

theorem carry_spec (x : Answer) : (carry x).toNat = x.toNat % HMSG_T := by
  have h : carry x = residue x - position x * 154000 := by
    unfold carry
    rw [mul_neg,add_comm,sub_eq_add_neg]
  rw [h,BitVec.toNat_sub,BitVec.toNat_mul,residue_spec,position_spec]
  change (2^64 - ((x.toNat / 154000 % 107139301376) * 154000 % 2^64) +
      x.toNat % (154000 * 107139301376)) % 2^64 = x.toNat % 154000
  rw [Nat.mod_mul, Nat.mod_eq_of_lt (show x.toNat / 154000 % 107139301376 * 154000 < 2^64 by omega)]
  omega

theorem bucket_spec (x : Answer) :
    (bucket x).toNat = (position x).toNat / (512 * 992) := by
  have hp : (position x).toNat < 107139301376 := by
    rw [position_spec]; exact Nat.mod_lt _ (by decide : 0 < positions)
  have hmul (v : Word) :
      (rv64_mulhu v 595056260442243601).toNat = v.toNat * 595056260442243601 / 2^64 := by
    unfold rv64_mulhu
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    change (v.toNat % 2^128 * (595056260442243601 % 2^128) % 2^128 / 2^64) % 2^64 = _
    have := v.isLt
    rw [Nat.mod_eq_of_lt (show v.toNat < 2^128 by omega),
      Nat.mod_eq_of_lt (show 595056260442243601 < 2^128 by decide),
      Nat.mod_eq_of_lt (show v.toNat * 595056260442243601 < 2^128 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [bucket,hmul,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem indices (x : Answer) :
    (bucket x).toNat < 512 * 412 ∧ (top x).toNat < 412 ∧
    (bucket x).toNat = 512 * (top x).toNat + (position x).toNat / (512 * 992) % 512 := by
  rw [top,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bucket_spec,position_spec]
  change x.toNat / HMSG_T % 107139301376 / (512 * 992) < 512 * 412 ∧
    x.toNat / HMSG_T % 107139301376 / (512 * 992) / 2^9 < 412 ∧ _
  have hp : x.toNat / HMSG_T % positions < 107139301376 :=
    Nat.mod_lt _ (by decide : 0 < positions)
  omega

/-- The low limb of the exclusive bound is zero. The branch at 0x1358
compares against the largest allowed second limb, hence a strict test here. -/
def inRange (x : Answer) : Prop :=
  if d x ≠ 0xffffffffffffd437 then d x < 0xffffffffffffd437
  else if c x ≠ 0x60a3aa450eaaf4b8 then c x < 0x60a3aa450eaaf4b8
  else b x < 0x8204ddafda000000

theorem inRange_spec (x : Answer) : inRange x ↔ x.toNat < digestLayout.size := by
  have bound : digestLayout.size = 0xffffffffffffd43760a3aa450eaaf4b88204ddafda0000000000000000000000 := by
    decide +kernel
  have hx := x.isLt
  rw [bound]
  simp only [inRange,d,c,b, ne_eq, BitVec.lt_def,BitVec.toNat_eq,
    BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rw [show (0xffffffffffffd437 : Word).toNat = 0xffffffffffffd437 from rfl,
    show (0x60a3aa450eaaf4b8 : Word).toNat = 0x60a3aa450eaaf4b8 from rfl,
    show (0x8204ddafda000000 : Word).toNat = 0x8204ddafda000000 from rfl]
  split_ifs <;> omega

theorem fields {x : Answer} {k : Carry} {q : Digest}
    (hd : decodeHMsg x = some (k,q)) :
    inRange x ∧ (carry x).toNat = k.val ∧ (position x).toNat = q.1.val ∧
    (top x).toNat = HT.leaf q.1 3 ∧
    (bucket x).toNat = 512 * HT.leaf q.1 3 + HT.leaf q.1 2 := by
  have hr : inRange x := by
    rw [inRange_spec]
    unfold decodeHMsg Radix.fromBits at hd
    split at hd
    · assumption
    · contradiction
  have hh := (inRange_spec x).mp hr
  unfold decodeHMsg Radix.fromBits at hd
  rw [dif_pos hh, Option.map_some, Option.some.injEq] at hd
  have he : (x.toNat % HMSG_T, x.toNat / HMSG_T % positions) = (k.val, q.1.val) := by
    rw [← Nat.mod_mod_of_dvd (x.toNat / HMSG_T) (dvd_mul_right positions routes)]
    exact congrArg (fun w : Carry × Digest => (w.1.val,w.2.1.val)) hd
  obtain ⟨hk,hp⟩ := Prod.mk.inj he
  have hb := bucket_spec x
  rw [position_spec,hp] at hb
  refine ⟨hr,(carry_spec x).trans hk,(position_spec x).trans hp,?_,?_⟩
  · rw [top, BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hb]
    change q.1.val / (512*992) / 2^9 = q.1.val / (512*992*512) % 412
    have hq : q.1.val < 107139301376 := q.1.isLt
    omega
  · rw [hb]
    change q.1.val / (512*992) = 512 * (q.1.val / (512*992*512) % 412) +
      q.1.val / (512*992) % 512
    have hq : q.1.val < 107139301376 := q.1.isLt
    omega

open Contest

/-- Table invariants for the two flag arrays. The bucket key is the top
leaf followed by nine bits for the leaf at layer 2. -/
structure Tables (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ))
    (needed : ℕ → Word) (flag3 flag2 : ℕ → Bool) : Prop where
  target : ∀ p, (needed (HT.leaf p 3)).toNat = (topTarget t p).val
  marked3 : ∀ i, i < 412 → flag3 i = bad3.contains i
  marked2 : ∀ i j, i < 412 → j < 512 → flag2 (512*i+j) = bad2.contains (i,j)

def accepted (needed : ℕ → Word) (flag3 flag2 : ℕ → Bool) (x : Answer) : Prop :=
  inRange x ∧ carry x = needed (top x).toNat ∧
    flag3 (top x).toNat = false ∧ flag2 (bucket x).toNat = false

def eligible (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (x : Answer) : Prop :=
  ∃ q, decodeHMsgTarget (topTarget t) x = some q ∧
    (bad3.contains (HT.leaf q.1 3) || bad2.contains (HT.leaf q.1 3, HT.leaf q.1 2)) = false

theorem accepted_iff (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ))
    (needed : ℕ → Word) (flag3 flag2 : ℕ → Bool)
    (ht : Tables t bad3 bad2 needed flag3 flag2) (x : Answer) :
    accepted needed flag3 flag2 x ↔ eligible t bad3 bad2 x := by
  unfold eligible accepted decodeHMsgTarget
  cases hd : decodeHMsg x with
  | none =>
    have hn : ¬ inRange x := by
      intro hr
      unfold decodeHMsg Radix.fromBits at hd
      rw [dif_pos ((inRange_spec x).mp hr), Option.map_some] at hd
      contradiction
    simp [hn]
  | some w =>
    rcases w with ⟨k,q⟩
    obtain ⟨hr,hc,_,hi,hj⟩ := fields hd
    have he : carry x = needed (top x).toNat ↔ k = topTarget t q.1 := by
      rw [BitVec.toNat_eq,hc,hi,ht.target,Fin.ext_iff]
    have h3 : HT.leaf q.1 3 < 412 := Nat.mod_lt _ (by decide : 0 < N 3)
    have h2 : HT.leaf q.1 2 < 512 := Nat.mod_lt _ (by decide : 0 < N 2)
    rw [he,hi,hj,ht.marked3 _ h3, ht.marked2 _ _ h3 h2]
    by_cases h : k = topTarget t q.1 <;> simp [h,hr]

theorem tables_empty (t : Top) (needed : ℕ → Word)
    (h : ∀ p, (needed (HT.leaf p 3)).toNat = (topTarget t p).val) :
    Tables t [] [] needed (fun _ => false) (fun _ => false) :=
  ⟨h,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem tables_mark (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ))
    (needed : ℕ → Word) (flag3 flag2 : ℕ → Bool)
    (ht : Tables t bad3 bad2 needed flag3 flag2)
    (l i j : ℕ) (hj : j < 512) :
    Tables t (if l = 3 then i :: bad3 else bad3)
      (if l = 2 then (i,j) :: bad2 else bad2) needed
      (fun k => if l = 3 ∧ k = i then true else flag3 k)
      (fun k => if l = 2 ∧ k = 512*i+j then true else flag2 k) := by
  refine ⟨ht.target,?_,?_⟩
  · intro k hk
    rw [ht.marked3 _ hk]
    by_cases hl : l = 3 <;> by_cases he : k = i <;> simp [hl,he]
  · intro k m hk hm
    have he : 512*k+m = 512*i+j ↔ k = i ∧ m = j := by omega
    rw [ht.marked2 _ _ hk hm]
    by_cases hl : l = 2 <;> by_cases h1 : k = i <;> by_cases h2 : m = j <;>
      simp [hl,he,h1,h2]

def reduceCode : List (BitVec 32) := [
    0x01d6d713#32, 0x03777733#32, 0x02071713#32, 0x03d65793#32, 0x00369813#32,
    0x00f867b3#32, 0x0127f7b3#32, 0x00f76733#32, 0x03777733#32, 0x02071713#32,
    0x01d65793#32, 0x0127f7b3#32, 0x00f76733#32, 0x03777733#32, 0x02071713#32,
    0x03d55793#32, 0x00361813#32, 0x00f867b3#32, 0x0127f7b3#32, 0x00f76733#32,
    0x03777733#32, 0x02071713#32, 0x01d55793#32, 0x0127f7b3#32, 0x00f76733#32,
    0x03777733#32, 0x02071713#32, 0x03d5d793#32, 0x00351813#32, 0x00f867b3#32,
    0x0127f7b3#32, 0x00f76733#32, 0x03777733#32, 0x02071713#32, 0x01d5d793#32,
    0x0127f7b3#32, 0x00f76733#32, 0x03777733#32, 0x01d71713#32, 0x02359793#32,
    0x0237d793#32, 0x00f767b3#32, 0x0347d833#32, 0x00e85713#32, 0x03e73733#32,
    0x00975d93#32]

shrincs_block reduceRun := symRun {} reduceCode 0x1000#64 46

theorem reduce_at : CodeAt signImage 0x1370#64 reduceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def Loaded (s : MachineState) (x : Answer) : Prop :=
  s.getReg .x11 = a x ∧ s.getReg .x10 = b x ∧ s.getReg .x12 = c x ∧
  s.getReg .x13 = d x ∧ s.getReg .x23 = 30732625 ∧ s.getReg .x18 = 0xffffffff ∧
  s.getReg .x20 = 154000 ∧ s.getReg .x30 = 595056260442243601

theorem reduce_steps (s : MachineState) (x : Answer) (hs : s.pc = 0x1370) (hl : Loaded s x) :
    ∃ t, Steps signImage s 46 73 t ∧ t.pc = 0x1428 ∧
      t.getReg .x15 = residue x ∧ t.getReg .x16 = position x ∧
      t.getReg .x14 = bucket x ∧ t.getReg .x27 = top x ∧
      RegsPreserved [.x14,.x15,.x16,.x27] s t ∧ t.mem = s.mem := by
  have ho : reduceRun.res.obligs s := by simp only [Result.obligs,reduceRun.res,Oblig.all]
  have h := symRun_reloc reduceRun rfl reduce_at s hs ho
  obtain ⟨ha,hb,hc,hd,hm,h32,ht,hq⟩ := hl
  refine ⟨_,h,rfl,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  all_goals
    simp only [SymState.toState_getReg,reduceRun.res,RegFile.get,E.eval,BinOp.eval,
      ha,hb,hc,hd,hm,h32,ht,hq]
    rfl

def compareCode : List (BitVec 32) := [
    0x003d9893#32, 0x011088b3#32, 0x0008b883#32, 0x03f80833#32, 0x00f807b3#32,
    0xe9179ae3#32]

shrincs_block compareRun := symRun {} compareCode 0x1000#64 6

theorem compare_at : CodeAt signImage 0x1428#64 compareCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def neededAddr (i : Word) := (16769744 : Word) + (i <<< 3)

theorem compare_steps (s : MachineState) (x : Answer) (hs : s.pc = 0x1428)
    (h1 : s.getReg .x1 = 16769744) (h31 : s.getReg .x31 = -154000)
    (h15 : s.getReg .x15 = residue x) (h16 : s.getReg .x16 = position x)
    (h27 : s.getReg .x27 = top x) :
    ∃ t, Steps signImage s 6 9 t ∧
      t.pc = (if carry x = s.getMem (neededAddr (top x)) then 0x1440 else 0x12d0) ∧
      RegsPreserved [.x15,.x16,.x17] s t ∧ t.mem = s.mem := by
  have hv : accessValid (neededAddr (top x)) 8 = true := by
    have hi := (indices x).2.1
    have ha : (neededAddr (top x)).toNat = 16769744 + (top x).toNat * 8 := by
      rw [neededAddr,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
      change (16769744 + ((top x).toNat * 2^3) % 2^64) % 2^64 = _
      omega
    apply accessValid_of_nat
    · rw [ha]; unfold MEMORY_BYTES; omega
    · rw [ha]; omega
  have ho : compareRun.res.obligs s := by
    simp only [Result.obligs,compareRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h1,h27]
    rw [show 0#64 = (0 : Word) from rfl,add_zero]
    exact hv
  have h := symRun_reloc compareRun rfl compare_at s hs ho
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,compareRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,
    h1,h27,h15,h16,h31]
  split <;> split <;> first | rfl | contradiction

def addr3 (i : Word) : Word := 0x1f4b0 + i
def addr2 (i : Word) : Word := 0x1f64c + i

private theorem flagStep (s : MachineState) (rd rs : Reg) (hd : rd ≠ .x0)
    (off : BitVec 13) (hf : fetch signImage s = some (.base (.LBU rd rs 0)))
    (hb : fetch signImage (initialMachine.setPC (s.pc + 4)) = some (.base (.BNE rd .x0 off)))
    (hv : accessValid (s.getReg rs) 1 = true) :
    ∃ u, Steps signImage s 2 2 u ∧
      u.pc = (if s.getByte (s.getReg rs) = 0 then s.pc + 8 else s.pc + 4 + signExtend13 off) ∧
      RegsPreserved [rd] s u ∧ u.mem = s.mem ∧
      u.getReg rd = (s.getByte (s.getReg rs)).zeroExtend 64 := by
  have h0 : s.getReg rs + signExtend12 0 = s.getReg rs := by
    rw [show signExtend12 0 = (0 : Word) from rfl,add_zero]
  have h := Steps.of_lbu hf (by rw [h0]; exact hv)
  rw [h0] at h
  let v := (s.getByte (s.getReg rs)).zeroExtend 64
  let t := (s.setReg rd v).setPC (s.pc + 4)
  have hf' : fetch signImage t = some (.base (.BNE rd .x0 off)) := hb
  have h2 : Steps signImage t 1 1 (execInstrBr t (.BNE rd .x0 off)) :=
    Steps.step hf' rfl (.refl _)
  refine ⟨_,h.trans h2,?_,?_,?_,?_⟩
  · have he : v = 0 ↔ s.getByte (s.getReg rs) = 0 := by
      rw [BitVec.toNat_eq, BitVec.toNat_eq (x := s.getByte _)]
      simp [v]
      have := (s.getByte (s.getReg rs)).isLt
      omega
    have hr : t.getReg rd = v := by
      unfold t; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hd]
    have hz : t.getReg .x0 = 0 := rfl
    have hp : t.pc = s.pc + 4 := rfl
    simp only [execInstrBr,hr,hz,hp,bne_iff_ne, ne_eq,he]
    split_ifs <;> first | rfl | change s.pc + 4 + 4 = s.pc + 8; rw [add_assoc]; rfl
  · intro r hr
    suffices h : t.getReg r = s.getReg r by
      simp only [execInstrBr]; split <;> exact h
    simp only [t,MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s _ _ _ (fun h => hr (by simp [h]))
  · simp only [execInstrBr,t,MachineState.setPC,MachineState.setReg]; split <;> rfl
  · have hr : t.getReg rd = v := by
      unfold t; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq hd]
    simp only [execInstrBr]; split <;> exact hr

def test3Code : List (BitVec 32) := [0x0001f7b7#32, 0x4b078793#32, 0x01b78db3#32]

shrincs_block test3Run := symRun {} test3Code 0x1000#64 3

theorem test3_at : CodeAt signImage 0x1440#64 test3Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem test3_steps (s : MachineState) (x : Answer) (hs : s.pc = 0x1440)
    (hi : s.getReg .x27 = top x) :
    ∃ u, Steps signImage s 5 5 u ∧
      u.pc = (if s.getByte (addr3 (top x)) = 0 then 0x1454 else 0x12d0) ∧
      RegsPreserved [.x15,.x27] s u ∧ u.mem = s.mem ∧ u.getReg .x27 = addr3 (top x) := by
  have hv : accessValid (addr3 (top x)) 1 = true := by
    have hx := (indices x).2.1
    apply accessValid_of_nat
    · rw [addr3,BitVec.toNat_add]
      change (128176 + (top x).toNat) % 2^64 + 1 ≤ 16777216
      omega
    · omega
  let t := test3Run.res.st.toState s (test3Run.res.pc.eval s + (0x1440 - 0x1000#64))
  have h : Steps signImage s 3 3 t :=
    symRun_reloc test3Run rfl test3_at s hs (by simp only [Result.obligs,test3Run.res,Oblig.all])
  have ha : t.getReg .x27 = addr3 (top x) := by
    simp only [t, SymState.toState_getReg,test3Run.res,RegFile.get,E.eval,BinOp.eval,hi]
    exact add_comm _ _
  have hr : RegsPreserved [.x15,.x27] s t :=
    SymState.regsPreserved (st := test3Run.res.st) rfl s _
  obtain ⟨u,hu,hp,hru,hmu,_⟩ := flagStep t .x15 .x27 (by decide) 7808 (by unfold fetch; rw [show t.pc = 0x144c from rfl]; rfl) (by rw [show t.pc = 0x144c from rfl]; rfl) (by rw [ha]; exact hv)
  refine ⟨u,h.trans hu,?_,hr.trans hru (by simp) (by simp),hmu,(hru _ (by decide)).trans ha⟩
  rw [ha, show t.pc = 0x144c from rfl, show t.getByte = s.getByte from rfl] at hp
  rw [hp]; split <;> rfl

def test2Code : List (BitVec 32) := [0x0001f7b7#32, 0x64c78793#32, 0x00e787b3#32]

shrincs_block test2Run := symRun {} test2Code 0x1000#64 3

theorem test2_at : CodeAt signImage 0x1454#64 test2Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem test2_steps (s : MachineState) (x : Answer) (hs : s.pc = 0x1454)
    (hi : s.getReg .x14 = bucket x) :
    ∃ u, Steps signImage s 5 5 u ∧
      u.pc = (if s.getByte (addr2 (bucket x)) = 0 then 0x1468 else 0x12d0) ∧
      RegsPreserved [.x15,.x14] s u ∧ u.mem = s.mem ∧
      u.getReg .x15 = addr2 (bucket x) ∧
      u.getReg .x14 = (s.getByte (addr2 (bucket x))).zeroExtend 64 := by
  have hv : accessValid (addr2 (bucket x)) 1 = true := by
    have hx := (indices x).1
    apply accessValid_of_nat
    · rw [addr2,BitVec.toNat_add]
      change (128588 + (bucket x).toNat) % 2^64 + 1 ≤ 16777216
      omega
    · omega
  let t := test2Run.res.st.toState s (test2Run.res.pc.eval s + (0x1454 - 0x1000#64))
  have h : Steps signImage s 3 3 t :=
    symRun_reloc test2Run rfl test2_at s hs (by simp only [Result.obligs,test2Run.res,Oblig.all])
  have ha : t.getReg .x15 = addr2 (bucket x) := by
    simp only [t, SymState.toState_getReg,test2Run.res,RegFile.get,E.eval,BinOp.eval,hi]
    exact add_comm _ _
  have hr : RegsPreserved [.x15] s t :=
    SymState.regsPreserved (st := test2Run.res.st) rfl s _
  obtain ⟨u,hu,hp,hru,hmu,hrd⟩ := flagStep t .x14 .x15 (by decide) 7788 (by unfold fetch; rw [show t.pc = 0x1460 from rfl]; rfl) (by rw [show t.pc = 0x1460 from rfl]; rfl) (by rw [ha]; exact hv)
  refine ⟨u,h.trans hu,?_,hr.trans hru (by simp) (by simp),hmu,(hru _ (by decide)).trans ha,?_⟩
  · rw [ha, show t.pc = 0x1460 from rfl, show t.getByte = s.getByte from rfl] at hp
    rw [hp]; split <;> rfl
  rw [ha,show t.getByte = s.getByte from rfl] at hrd
  exact hrd

open Contest

def required (s : MachineState) (i : ℕ) := s.getMem (neededAddr (BitVec.ofNat 64 i))
def excluded3 (s : MachineState) (i : ℕ) := s.getByte (addr3 (BitVec.ofNat 64 i)) != 0
def excluded2 (s : MachineState) (i : ℕ) := s.getByte (addr2 (BitVec.ofNat 64 i)) != 0

def ReadyTables (s : MachineState) (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) : Prop :=
  Tables t bad3 bad2 (required s) (excluded3 s) (excluded2 s)

theorem choices (s : MachineState) (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ))
    (ht : ReadyTables s t bad3 bad2) (x : Answer) :
    eligible t bad3 bad2 x ↔ inRange x ∧
      carry x = s.getMem (neededAddr (top x)) ∧ s.getByte (addr3 (top x)) = 0 ∧
      s.getByte (addr2 (bucket x)) = 0 := by
  rw [← accepted_iff _ _ _ _ _ _ ht]
  simp [accepted,required,excluded3,excluded2]

def selected (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (x : Answer) (pc : Word) : Prop :=
  (pc = 0x1468 ∧ eligible t bad3 bad2 x) ∨ (pc = 0x12d0 ∧ ¬ eligible t bad3 bad2 x)

private theorem bytes {s u : MachineState} (hm : u.mem = s.mem) :
    u.getByte = s.getByte := by
  cases u; cases s; cases hm; rfl

def scratch : List Reg := [.x14,.x15,.x16,.x17,.x27]

/-- The selected path preserves all answer words. It leaves a zero accumulator
and both exclusion byte addresses for the attempt and retry code. -/
def Pointers (s : MachineState) (x : Answer) : Prop :=
  s.getReg .x14 = 0 ∧ s.getReg .x15 = addr2 (bucket x) ∧ s.getReg .x27 = addr3 (top x)

theorem select_steps (s : MachineState) (x : Answer) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (ht : ReadyTables s t bad3 bad2)
    (hs : s.pc = 0x1370) (hl : Loaded s x) (hx : inRange x)
    (h1 : s.getReg .x1 = 16769744) (h31 : s.getReg .x31 = -154000) :
    ∃ u k c, Steps signImage s k c u ∧ c ≤ 92 ∧ selected t bad3 bad2 x u.pc ∧
      RegsPreserved scratch s u ∧ u.mem = s.mem ∧ (eligible t bad3 bad2 x → Pointers u x) := by
  obtain ⟨v,hv,pv,h15,h16,h14,h27,rv,mv⟩ := reduce_steps s x hs hl
  obtain ⟨w,hw,pw,rw',mw⟩ := compare_steps v x pv ((rv _ (by decide)).trans h1)
    ((rv _ (by decide)).trans h31) h15 h16 h27
  have regs : RegsPreserved scratch s w :=
    rv.trans rw' (by simp [scratch]) (by simp [scratch])
  have mem := mw.trans mv
  have em : v.getMem = s.getMem := by cases v; cases s; cases mv; rfl
  rw [em] at pw
  have ec := choices s t bad3 bad2 ht x
  by_cases h : carry x = s.getMem (neededAddr (top x))
  · rw [if_pos h] at pw
    obtain ⟨z,hz,pz,rz,mz,z27⟩ := test3_steps w x pw ((rw' _ (by decide)).trans h27)
    have regs' : RegsPreserved scratch s z :=
      regs.trans rz (fun _ h => h) (by simp [scratch])
    have mem' := mz.trans mem
    rw [bytes mem] at pz
    by_cases h3 : s.getByte (addr3 (top x)) = 0
    · rw [if_pos h3] at pz
      obtain ⟨u,hu,pu,ru,mu,u15,u14⟩ := test2_steps z x pz
        ((rz _ (by decide)).trans ((rw' _ (by decide)).trans h14))
      refine ⟨u,_,_,((hv.trans hw).trans hz).trans hu,by decide,?_,
        regs'.trans ru (fun _ h => h) (by simp [scratch]),mu.trans mem',?_⟩
      · rw [bytes mem'] at pu
        by_cases h2 : s.getByte (addr2 (bucket x)) = 0
        · rw [if_pos h2] at pu
          exact .inl ⟨pu,ec.mpr ⟨hx,h,h3,h2⟩⟩
        · rw [if_neg h2] at pu
          exact .inr ⟨pu,fun e => h2 (ec.mp e).2.2.2⟩
      · intro e
        rw [bytes mem',(ec.mp e).2.2.2] at u14
        exact ⟨u14,u15,(ru _ (by decide)).trans z27⟩
    · rw [if_neg h3] at pz
      exact ⟨z,_,_,(hv.trans hw).trans hz,by decide,
        .inr ⟨pz,fun e => h3 (ec.mp e).2.2.1⟩,regs',mem',fun e => (h3 (ec.mp e).2.2.1).elim⟩
  · rw [if_neg h] at pw
    exact ⟨w,_,_,hv.trans hw,by decide,.inr ⟨pw,fun e => h (ec.mp e).2.1⟩,regs,mem,
      fun e => (h (ec.mp e).2.1).elim⟩

/-- Branches comparing the three high words against the exact endpoint
of the full copies of the digest space. -/
private theorem jump (s : MachineState) (pc : Word) (i : Instr)
    (hf : fetch signImage (initialMachine.setPC pc) = some (.base i))
    (ho : ordinaryStep (s.setPC pc) (.base i) = some (execInstrBr (s.setPC pc) i))
    (hc : instructionCycles (.base i) = 1) :
    Steps signImage (s.setPC pc) 1 1 (execInstrBr (s.setPC pc) i) :=
  (Steps.step (s := s.setPC pc) hf ho (.refl _)).of_eq rfl (by rw [hc])

theorem range_steps (s : MachineState) (x : Answer)
    (hb : s.getReg .x10 = b x) (hc : s.getReg .x12 = c x) (hd : s.getReg .x13 = d x)
    (h26 : s.getReg .x26 = 0xffffffffffffd437) (h28 : s.getReg .x28 = 0x60a3aa450eaaf4b8)
    (h29 : s.getReg .x29 = 0x8204ddafd9ffffff) :
    ∃ n, n ≤ 4 ∧
      ((inRange x ∧ Steps signImage (s.setPC 0x1350) n n (s.setPC 0x136c)) ∨
      (¬ inRange x ∧ Steps signImage (s.setPC 0x1350) n n (s.setPC 0x12d0))) := by
  have h0 := jump s 0x1350 (.BNE .x13 .x26 16) rfl rfl rfl
  have h1 := jump s 0x1354 (.BNE .x12 .x28 20) rfl rfl rfl
  have h2 := jump s 0x1358 (.BLTU .x29 .x10 8056) rfl rfl rfl
  have h3 := jump s 0x135c (.JAL .x0 16) rfl rfl rfl
  have h4 := jump s 0x1360 (.BGEU .x13 .x26 8048) rfl rfl rfl
  have h5 := jump s 0x1364 (.JAL .x0 8) rfl rfl rfl
  have h6 := jump s 0x1368 (.BGEU .x12 .x28 8040) rfl rfl rfl
  simp only [execInstrBr,MachineState.getReg_setPC,hd,hc,hb,h26,h28,h29,bne_iff_ne,
    BitVec.ult_iff_lt] at h0 h1 h2 h4 h6
  change Steps signImage _ 1 1 (s.setPC 0x136c) at h3 h5
  unfold inRange
  by_cases ed : d x ≠ 0xffffffffffffd437
  · rw [if_pos ed] at h0 ⊢
    by_cases ld : d x < 0xffffffffffffd437
    · rw [if_neg (not_not.mpr ld)] at h4
      exact ⟨3,by decide,.inl ⟨ld,(h0.trans h4).trans h5⟩⟩
    · rw [if_pos ld] at h4
      rw [show (s.setPC 0x1360).pc + signExtend13 8048 = 0x12d0 by change (0x1360 : Word) + _ = _; decide] at h4
      exact ⟨2,by decide,.inr ⟨ld,h0.trans h4⟩⟩
  · rw [if_neg ed] at h0 ⊢
    by_cases ec : c x ≠ 0x60a3aa450eaaf4b8
    · rw [if_pos ec] at h1 ⊢
      by_cases lc : c x < 0x60a3aa450eaaf4b8
      · rw [if_neg (not_not.mpr lc)] at h6
        exact ⟨3,by decide,.inl ⟨lc,(h0.trans h1).trans h6⟩⟩
      · rw [if_pos lc] at h6
        rw [show (s.setPC 0x1368).pc + signExtend13 8040 = 0x12d0 by change (0x1368 : Word) + _ = _; decide] at h6
        exact ⟨3,by decide,.inr ⟨lc,(h0.trans h1).trans h6⟩⟩
    · rw [if_neg ec] at h1 ⊢
      have he : 0x8204ddafd9ffffff < b x ↔ ¬ b x < 0x8204ddafda000000 := by
        rw [BitVec.lt_def,BitVec.lt_def,
          show (0x8204ddafd9ffffff : Word).toNat = 0x8204ddafd9ffffff from rfl,
          show (0x8204ddafda000000 : Word).toNat = 0x8204ddafda000000 from rfl]
        omega
      by_cases lb : b x < 0x8204ddafda000000
      · rw [if_neg (he.not.mpr (not_not.mpr lb))] at h2
        exact ⟨4,by decide,.inl ⟨lb,((h0.trans h1).trans h2).trans h3⟩⟩
      · rw [if_pos (he.mpr lb)] at h2
        rw [show (s.setPC 0x1358).pc + signExtend13 8056 = 0x12d0 by change (0x1358 : Word) + _ = _; decide] at h2
        exact ⟨3,by decide,.inr ⟨lb,(h0.trans h1).trans h2⟩⟩


def highCode : List (BitVec 32) := [0x0509b503#32,0x0609b683#32,0x0589b603#32]
def lowCode : List (BitVec 32) := [0x0489b583#32]

shrincs_block highRun := symRun {} highCode 0x1000#64 3
shrincs_block lowRun := symRun {} lowCode 0x1000#64 1

theorem high_at : CodeAt signImage 0x1344#64 highCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem low_at : CodeAt signImage 0x136c#64 lowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Constants (s : MachineState) : Prop where
  base : s.getReg .x19 = 16769544
  boundD : s.getReg .x26 = 0xffffffffffffd437
  boundC : s.getReg .x28 = 0x60a3aa450eaaf4b8
  boundB : s.getReg .x29 = 0x8204ddafd9ffffff
  modulus : s.getReg .x23 = 30732625
  mask : s.getReg .x18 = 0xffffffff
  target : s.getReg .x20 = 154000
  recip : s.getReg .x30 = 595056260442243601
  stackBase : s.getReg .x1 = 16769744
  negTarget : s.getReg .x31 = -154000

def touched : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x27]

theorem check_range (s : MachineState) (x : Answer)
    (hs : s.pc = 0x1340) (hdest : s.getReg .x12 = 16769616) (h : Constants s) :
    ∃ u n, Steps signImage (writeHash s x) n n u ∧ n ≤ 8 ∧
      ((inRange x ∧ u.pc = 0x1370 ∧ Loaded u x) ∨ (¬ inRange x ∧ u.pc = 0x12d0)) ∧
      RegsPreserved touched s u ∧ u.mem = (writeHash s x).mem := by
  have hp : (writeHash s x).pc = 0x1344 := by change s.pc + 4 = _; rw [hs]; rfl
  have ho : highRun.res.obligs (writeHash s x) := by
    simp only [Result.obligs,highRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      writeHash_getReg,h.base]
    decide
  let v := highRun.res.st.toState (writeHash s x) 0x1350
  have hv : Steps signImage (writeHash s x) 3 3 v :=
    symRun_reloc highRun rfl high_at _ hp ho
  have rv : RegsPreserved [.x10,.x12,.x13] s v := by
    intro r hr
    exact (SymState.regsPreserved (st := highRun.res.st) rfl (writeHash s x) _ r hr).trans
      (writeHash_getReg ..)
  obtain ⟨e0,e8,e16,e24⟩ := writeHash_getMem_words s x
  rw [hdest] at e0 e8 e16 e24
  have hb : v.getReg .x10 = b x := by
    simp only [v, SymState.toState_getReg,highRun.res,RegFile.get,E.eval,writeHash_getReg,h.base]
    exact e8
  have hc : v.getReg .x12 = c x := by
    simp only [v, SymState.toState_getReg,highRun.res,RegFile.get,E.eval,writeHash_getReg,h.base]
    exact e16
  have hd : v.getReg .x13 = d x := by
    simp only [v, SymState.toState_getReg,highRun.res,RegFile.get,E.eval,writeHash_getReg,h.base]
    exact e24
  obtain ⟨k,hk,hr⟩ := range_steps v x hb hc hd ((rv _ (by decide)).trans h.boundD)
    ((rv _ (by decide)).trans h.boundC) ((rv _ (by decide)).trans h.boundB)
  have hv' : Steps signImage (writeHash s x) 3 3 (v.setPC 0x1350) := hv
  rcases hr with ⟨hx,hj⟩|⟨hx,hj⟩
  · let w := v.setPC 0x136c
    have hw : w.getReg .x19 = 16769544 := (rv _ (by decide)).trans h.base
    have lo : lowRun.res.obligs w := by
      simp only [Result.obligs,lowRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hw]
      decide
    let u := lowRun.res.st.toState w 0x1370
    have hu : Steps signImage w 1 1 u := symRun_reloc lowRun rfl low_at w rfl lo
    have ru : RegsPreserved [.x11] v u := SymState.regsPreserved (st := lowRun.res.st) rfl w _
    have rp : RegsPreserved touched s u :=
      rv.trans ru (by simp [touched]) (by simp [touched])
    refine ⟨u,_,(hv'.trans hj).trans hu,by omega,.inl ⟨hx,rfl,?_⟩,rp,rfl⟩
    refine ⟨?_,(ru _ (by decide)).trans hb,(ru _ (by decide)).trans hc,
      (ru _ (by decide)).trans hd,(rp _ (by decide)).trans h.modulus,
      (rp _ (by decide)).trans h.mask,(rp _ (by decide)).trans h.target,
      (rp _ (by decide)).trans h.recip⟩
    simp only [u, SymState.toState_getReg,lowRun.res,RegFile.get,E.eval,hw]
    exact e0
  · refine ⟨_,_,hv'.trans hj,by omega,.inr ⟨hx,rfl⟩,?_,rfl⟩
    exact rv.mono (by simp [touched])


open Contest

/-- The scan writes its nonce, query and answer, all outside the flag
arrays and the target table. -/
def saved (s u : MachineState) : Prop :=
  MemEqOutside [(128160,128176),(16769552,16769648)] s u

theorem ReadyTables.keep {s u : MachineState} {t : Top} {bad3 : List ℕ}
    {bad2 : List (ℕ × ℕ)} (ht : ReadyTables s t bad3 bad2) (hm : saved s u) :
    ReadyTables u t bad3 bad2 := by
  have hal : ∀ r ∈ ([(128160,128176),(16769552,16769648)] : List (ℕ × ℕ)),
      r.1 % 8 = 0 ∧ r.2 % 8 = 0 := by simp
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [← ht.target p,required,required,hm]
    have hi : HT.leaf p 3 < 412 := Nat.mod_lt _ (by decide : 0 < N 3)
    have hj : (neededAddr (BitVec.ofNat 64 (HT.leaf p 3))).toNat = 16769744 + HT.leaf p 3 * 8 := by
      rw [neededAddr,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      change (16769744 + HT.leaf p 3 % 2^64 * 2^3 % 2^64) % 2^64 = _
      omega
    simp only [hj,List.mem_cons,List.not_mem_nil,or_false]
    rintro r (rfl|rfl) <;> right <;> dsimp <;> omega
  · intro i hi
    rw [← ht.marked3 i hi,excluded3,excluded3,MemEqOutside.getByte hm hal]
    have hj : (addr3 (BitVec.ofNat 64 i)).toNat = 128176 + i := by
      rw [addr3,BitVec.toNat_add,BitVec.toNat_ofNat]
      change (128176 + i % 2^64) % 2^64 = _
      omega
    simp [hj]; omega
  · intro i j hi hj
    rw [← ht.marked2 i j hi hj,excluded2,excluded2,MemEqOutside.getByte hm hal]
    have hk : (addr2 (BitVec.ofNat 64 (512*i+j))).toNat = 128588 + (512*i+j) := by
      rw [addr2,BitVec.toNat_add,BitVec.toNat_ofNat]
      change (128588 + (512*i+j) % 2^64) % 2^64 = _
      omega
    simp [hk]; omega

theorem saved_hash (s : MachineState) (x : Answer) (hd : s.getReg .x12 = 16769616) :
    saved s (writeHash s x) := by
  intro a ha
  have h : a.toNat < 16769552 ∨ 16769648 ≤ a.toNat := ha (16769552,16769648) (by simp)
  apply writeHash_getMem_ne
  all_goals rw [hd]; intro he; rw [he] at h; revert h; decide

/-- Every answer, including every out-of-range digest and repeated failed
subtree, takes at most 100 ordinary cycles from the ECALL return. -/
theorem after_hash (s : MachineState) (x : Answer) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (ht : ReadyTables s t bad3 bad2)
    (hs : s.pc = 0x1340) (hd : s.getReg .x12 = 16769616) (h : Constants s) :
    ∃ u k c, Steps signImage (writeHash s x) k c u ∧ c ≤ 100 ∧
      selected t bad3 bad2 x u.pc ∧ RegsPreserved touched s u ∧
      u.mem = (writeHash s x).mem ∧ ReadyTables u t bad3 bad2 ∧
      (eligible t bad3 bad2 x → Loaded u x ∧ Pointers u x) := by
  obtain ⟨v,n,hv,hn,hr,rv,mv⟩ := check_range s x hs hd h
  have keep (u : MachineState) (hu : u.mem = (writeHash s x).mem) : ReadyTables u t bad3 bad2 := by
    apply ht.keep
    have he : u.getMem = (writeHash s x).getMem := by
      unfold MachineState.getMem
      rw [hu]
    intro a ha
    rw [he]
    exact saved_hash s x hd a ha
  rcases hr with ⟨hx,hp,hl⟩ | ⟨hx,hp⟩
  · obtain ⟨u,k,c,hu,hc,hs',ru,mu,ptr⟩ := select_steps v x t bad3 bad2 (keep v mv) hp hl hx
      ((rv _ (by decide)).trans h.stackBase) ((rv _ (by decide)).trans h.negTarget)
    refine ⟨u,_,_,hv.trans hu,by omega,hs',
      rv.trans ru (fun _ h => h) (by simp [scratch,touched]),mu.trans mv, keep u (mu.trans mv),?_⟩
    intro he
    refine ⟨?_,ptr he⟩
    unfold Loaded
    rw [ru .x11 (by decide),ru .x10 (by decide),ru .x12 (by decide),ru .x13 (by decide),
      ru .x23 (by decide),ru .x18 (by decide),ru .x20 (by decide),ru .x30 (by decide)]
    exact hl
  · exact ⟨v,_,_,hv,by omega,.inr ⟨hp,fun e => hx ((choices s t bad3 bad2 ht x).mp e).1⟩,
      rv,mv,keep v mv,fun e => (hx ((choices s t bad3 bad2 ht x).mp e).1).elim⟩

end Scan
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Scan
open Limbs Contest

def queryCode : List (BitVec 32) := [
    0x009a8533#32, 0x015535b3#32, 0x00bb05b3#32, 0x01f59593#32, 0x01f5d593#32,
    0x4aac3023#32, 0x4abc3423#32, 0x0079b423#32, 0x00a9b823#32, 0x00b9bc23#32,
    0x03003503#32, 0x03803583#32, 0x04003603#32, 0x04803683#32, 0x02a9b023#32,
    0x02b9b423#32, 0x02c9b823#32, 0x02d9bc23#32, 0x0599b023#32, 0x80040513#32,
    0x9f050513#32, 0x04000593#32, 0x80040613#32, 0xa3060613#32, 0x000c8293#32]

shrincs_block queryRun := symRun {noAlias := true} queryCode 0x1000#64 25

theorem query_at : CodeAt signImage 0x12dc#64 queryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def tickCode : List (BitVec 32) := [
    0x00148493#32, 0x04000537#32, 0x48a48063#32]

shrincs_block tickRun := symRun {noAlias := true} tickCode 0x1000#64 3

theorem tick_at : CodeAt signImage 0x12d0#64 tickCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def lo (s : MachineState) := s.getReg .x21 + s.getReg .x9
def hi (s : MachineState) :=
  let c : Word := if BitVec.ult (lo s) (s.getReg .x21) then 1 else 0
  ((s.getReg .x22 + c) <<< 31) >>> 31

def message (s : MachineState) (msg : Answer) : Prop :=
  (s.getMem 48).toNat + (s.getMem 56).toNat * 2^64 +
    (s.getMem 64).toNat * 2^128 + (s.getMem 72).toNat * 2^192 = msg.toNat

structure Loop (s : MachineState) (r : Salt) (msg : Answer) (i : ℕ) : Prop extends Constants s where
  mark : s.getReg .x7 = 3
  sp : s.getReg .x8 = 16773152
  global : s.getReg .x24 = 0x1f000
  zero : s.getReg .x25 = 0
  salt : ((s.getReg .x21).toNat + (s.getReg .x22).toNat * 2^64) % 2^97 = r.val
  trial : (s.getReg .x9).toNat = i
  input : message s msg

def queryState (s : MachineState) := queryRun.res.st.toState s 0x1340

theorem prepare (s : MachineState) (r : Salt) (msg : Answer) (i : ℕ) (hl : Loop s r msg i)
    (hp : s.pc = 0x12dc) :
    Steps signImage s 25 25 (queryState s) ∧
    RegsPreserved [.x5,.x10,.x11,.x12,.x13] s (queryState s) ∧
    saved s (queryState s) := by
  have ho : queryRun.res.obligs s := by
    simp only [Result.obligs,queryRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      hl.base,hl.global]
    decide
  refine ⟨symRun_reloc queryRun rfl query_at s hp ho,
    SymState.regsPreserved (st := queryRun.res.st) rfl s _,?_⟩
  apply SymState.memEqOutside (st := queryRun.res.st)
  intro kv hk z hz
  have hz1 : z.toNat < 128160 ∨ 128176 ≤ z.toNat := hz (128160,128176) (by simp)
  have hz2 : z.toNat < 16769552 ∨ 16769648 ≤ z.toNat := hz (16769552,16769648) (by simp)
  simp only [queryRun.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Addr.eval,E.eval,hl.base,hl.global] <;> intro he <;>
    rw [he] at hz1 hz2 <;> first | exact absurd hz1 (by decide) | exact absurd hz2 (by decide)

theorem nonce (s : MachineState) (r : Salt) (m : Answer) (i : Trial)
    (hl : Loop s r m i.val) :
    (lo s).toNat + (hi s).toNat * 2^64 = nonceNum (trialNonce r i) := by
  have hs := hl.salt
  have ht := hl.trial
  have h := (s.getReg .x21).isLt
  have h' := (s.getReg .x22).isLt
  have hi' : i.val < 2^26 := i.isLt
  dsimp only [hi,lo]
  rw [trial_number]
  unfold SALT_BITS
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_add,BitVec.toNat_add]
  simp only [BitVec.ult_iff_toNat_lt,BitVec.toNat_add]
  split <;> simp only [show (0 : Word).toNat = 0 from rfl,show (1 : Word).toNat = 1 from rfl] <;>
    omega

theorem query_regs (s : MachineState) (r : Salt) (m : Answer) (i : ℕ)
    (h : Loop s r m i) :
    (queryState s).getReg .x10 = 16769552 ∧ (queryState s).getReg .x11 = 64 ∧
    (queryState s).getReg .x12 = 16769616 ∧ (queryState s).getReg .x5 = 0 := by
  simp only [queryState,SymState.toState_getReg,queryRun.res,RegFile.get,E.eval,BinOp.eval,
    h.sp,h.zero]
  exact ⟨rfl,rfl,rfl,trivial⟩

def inputAt (s : MachineState) (i : ℕ) :=
  (queryState s).getMem ((16769552 : Word) + BitVec.ofNat 64 (8*i))

theorem query_words (s : MachineState) (r : Salt) (m : Answer) (i : ℕ)
    (h : Loop s r m i) :
    inputAt s 0 = 3 ∧ inputAt s 1 = lo s ∧ inputAt s 2 = hi s ∧
    inputAt s 3 = s.getMem 48 ∧ inputAt s 4 = s.getMem 56 ∧
    inputAt s 5 = s.getMem 64 ∧ inputAt s 6 = s.getMem 72 ∧ inputAt s 7 = 0 := by
  simp only [inputAt,queryState,SymState.toState_getMem,queryRun.res,memEval,Addr.eval,
    E.eval,BinOp.eval,h.global,h.base,h.mark,h.zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


set_option exponentiation.threshold 1024 in
theorem ask_exact (s : MachineState) (r : Salt) (m : Answer) (i : Trial)
    (hl : Loop s r m i.val) :
    hashInput (queryState s) = asQuery (msgBlock (trialNonce r i) m) := by
  obtain ⟨ha,hb,_,_⟩ := query_regs _ _ _ _ hl
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := query_words _ _ _ _ hl
  unfold hashInput
  rw [ha,hb]
  apply congrArg (fun block : Block => asQuery block)
  apply BitVec.eq_of_toNat_eq
  have he := readBuffer_eq_packWords (queryState s) 16769552 8 (by decide) (by decide)
  change (readBuffer _ _ (8*8)).toNat = _
  rw [he,BitVec.toNat_cast,msgBlock_exact]
  change (S2795.Wire.packWords 8 (inputAt s)).toNat = _
  simp only [S2795.Wire.packWords_toNat,Finset.sum_range_succ,Finset.sum_range_zero,
    e0,e1,e2,e3,e4,e5,e6,e7]
  have hm := hl.input
  unfold message at hm
  rw [← hm,← nonce _ _ _ _ hl]
  norm_num [show (0 : Word).toNat = 0 from rfl,show (3 : Word).toNat = 3 from rfl]
  ring

private theorem count {s t : MachineState} {k c : ℕ} (h : Steps signImage s k c t) : k ≤ c := by
  induction h with
  | refl => exact le_rfl
  | @step s t u i k c _ _ _ ih =>
    have he : 0 < instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

theorem tick (s : MachineState) (i : ℕ) (hi : i < 2^26) (hs : s.pc = 0x12d0)
    (h9 : (s.getReg .x9).toNat = i) :
    ∃ u, Steps signImage s 3 3 u ∧
      u.pc = (if i+1 = 2^26 then 0x1758 else 0x12dc) ∧
      (u.getReg .x9).toNat = i+1 ∧ RegsPreserved [.x9,.x10] s u ∧ u.mem = s.mem := by
  have he : (s.getReg .x9 + 1#64).toNat = i+1 := by
    rw [BitVec.toNat_add,h9,show (1#64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have h := symRun_reloc tickRun rfl tick_at s hs (by simp only [Result.obligs,tickRun.res,Oblig.all])
  refine ⟨_,h,?_,he,SymState.regsPreserved rfl s _,rfl⟩
  simp only [SymState.toState_pc,tickRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,
    BitVec.toNat_eq,he,show (67108864#64).toNat = 2^26 from rfl]
  split <;> rfl


def volatileRegs : List Reg := [.x5,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x27]

theorem Loop.kept {s u : MachineState} {r : Salt} {msg : Answer} {i j : ℕ}
    (h : Loop s r msg i) (hr : RegsPreserved volatileRegs s u) (hm : saved s u)
    (hj : (u.getReg .x9).toNat = j) : Loop u r msg j := by
  have he (a : Word) (ha : a.toNat ≤ 72) : u.getMem a = s.getMem a := by
    apply hm
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl|rfl) <;> left <;> dsimp <;> omega
  refine ⟨⟨(hr _ (by decide)).trans h.base,(hr _ (by decide)).trans h.boundD,
    (hr _ (by decide)).trans h.boundC,(hr _ (by decide)).trans h.boundB,
    (hr _ (by decide)).trans h.modulus,(hr _ (by decide)).trans h.mask,
    (hr _ (by decide)).trans h.target,(hr _ (by decide)).trans h.recip,
    (hr _ (by decide)).trans h.stackBase,(hr _ (by decide)).trans h.negTarget⟩,
    (hr _ (by decide)).trans h.mark,(hr _ (by decide)).trans h.sp,
    (hr _ (by decide)).trans h.global,(hr _ (by decide)).trans h.zero,?_,hj,?_⟩
  · rw [hr .x21 (by decide),hr .x22 (by decide)]; exact h.salt
  · rw [message,he 48 (by decide),he 56 (by decide),he 64 (by decide),he 72 (by decide)]
    exact h.input

private theorem mem_same {s u : MachineState} (hm : u.mem = s.mem) : saved s u := by
  intro a _
  unfold MachineState.getMem
  rw [hm]

structure Decision (s u : MachineState) (t : Top) (bad3 : List ℕ)
    (bad2 : List (ℕ × ℕ)) (x : Answer) (cost : ExecCost) : Prop where
  destination : selected t bad3 bad2 x u.pc
  regs : RegsPreserved volatileRegs s u
  counter : u.getReg .x9 = s.getReg .x9
  mem : saved s u
  cycles : cost.cycles ≤ 255
  blocks : cost.blocks = 1
  calls : cost.calls = 1
  answerMem : u.mem = (writeHash (queryState s) x).mem
  ready : eligible t bad3 bad2 x → Loaded u x ∧ Pointers u x

/-- From the first nonce addition to the branch into the signing attempt
or the retry increment. No assumption on the answer supplied by HASH. -/
theorem trial (s : MachineState) (r : Salt) (m : Answer) (i : Trial) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (ht : ReadyTables s t bad3 bad2)
    (hl : Loop s r m i.val) (hp : s.pc = 0x12dc) :
    SimRun signImage s (ask (msgBlock (trialNonce r i) m)) 126
      (fun u x cost => Decision s u t bad3 bad2 x cost) := by
  obtain ⟨hpre,hr,hm⟩ := prepare _ _ _ _ hl hp
  obtain ⟨ha,hb,hd,hz⟩ := query_regs _ _ _ _ hl
  have hf : fetch signImage (queryState s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (queryState s).pc = 0x1340 from rfl]
    rfl
  have hv : hashArgumentsValid (queryState s) = true := by
    unfold hashArgumentsValid
    rw [ha,hb,hd]
    decide
  have hq : Loop (queryState s) r m i.val :=
    hl.kept (hr.mono (by simp [volatileRegs])) hm (by rw [hr .x9 (by decide),hl.trial])
  have hh := SimRun.of_hash hf hz hv (ask_exact _ _ _ _ hl)
  have hrun := hh.then_steps_var (M := 100)
    (Q := fun u x cost => Decision s u t bad3 bad2 x (ExecCost.add ⟨25,25,0,0⟩ cost)) (by
      rintro _ x _ ⟨rfl,rfl⟩ _
      obtain ⟨u,k,c,hu,hc,hs,ru,mu,_,ready⟩ := after_hash (queryState s) x _ _ _
        (ht.keep hm) rfl hd hq.toConstants
      refine ⟨k,c,u,(count hu).trans hc,hu,hs,
        hr.trans ru (by simp [volatileRegs]) (by simp [volatileRegs,touched]),
        (ru _ (by decide)).trans (hr _ (by decide)),?_,?_,rfl,rfl,mu,ready⟩
      · exact MemEqOutside.trans hm (MemEqOutside.trans (saved_hash _ _ hd) (mem_same mu))
      · change 25 + (130+c) ≤ 255; omega)
  refine (SimRun.steps_then hpre hrun).conseq le_rfl ?_
  rintro _ _ _ ⟨_,he,_,rfl⟩ _
  exact he


def current (fuel : ℕ) : Trial :=
  ⟨(2^CAP_POW - fuel) % 2^CAP_POW, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def chooseDigest (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (x : Answer) : Option Digest :=
  match decodeHMsgTarget (topTarget t) x with
  | none => none
  | some q =>
    if bad3.contains (HT.leaf q.1 3) || bad2.contains (HT.leaf q.1 3,HT.leaf q.1 2)
    then none else some q

theorem choose_spec (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (x : Answer) :
    eligible t bad3 bad2 x ↔ ∃ q, chooseDigest t bad3 bad2 x = some q := by
  unfold eligible chooseDigest
  cases decodeHMsgTarget (topTarget t) x with
  | none => simp
  | some q => split <;> simp_all

structure Hit where
  rest : ℕ
  answer : Answer
  digest : Digest

def first (m : Answer) (r : Salt) (t : Top) (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) :
    ℕ → OracleComp HashSpec (Option Hit)
  | 0 => pure none
  | f+1 => do
    let x ← ask (msgBlock (trialNonce r (current (f+1))) m)
    match chooseDigest t bad3 bad2 x with
    | none => first m r t bad3 bad2 f
    | some q => pure (some ⟨f,x,q⟩)

def resume (seed : Seed) (m : Answer) (r : Salt) (t : Top) (left : ℕ)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) :
    Option Hit → OracleComp HashSpec (Option Sig)
  | none => pure none
  | some h => do
    let n := trialNonce r (current (h.rest+1))
    let i := HT.leaf h.digest.1 3
    let j := HT.leaf h.digest.1 2
    match ← attemptM seed t n h.digest with
    | .inr sig => pure (some sig)
    | .inl l =>
      if stopRetry left bad3.length bad2.length l then pure none
      else
        signLoopM seed m t r h.rest (left-1) (if l = 3 then i::bad3 else bad3)
          (if l = 2 then (i,j)::bad2 else bad2)

/-- Factor the existing oracle program at the first admissible digest.
The suffix retains the unused trial budget, including after a failure. -/
theorem signLoop_eq (seed : Seed) (m : Answer) (r : Salt) (t : Top) (left fuel : ℕ)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) :
    signLoopM seed m t r fuel left bad3 bad2 =
      first m r t bad3 bad2 fuel >>= resume seed m r t left bad3 bad2 := by
  induction fuel with
  | zero => rw [signLoopM,first,pure_bind]; rfl
  | succ f ih =>
    rw [signLoopM,first,bind_assoc]
    apply congrArg (Bind.bind (ask (msgBlock (trialNonce r (current (f+1))) m)))
    funext x
    unfold chooseDigest
    cases decodeHMsgTarget (topTarget t) x with
    | none => exact ih
    | some q =>
      by_cases h : (bad3.contains (HT.leaf q.1 3) ||
        bad2.contains (HT.leaf q.1 3,HT.leaf q.1 2)) = true
      · simp only [h,↓reduceIte]; exact ih
      · simp only [h,Bool.false_eq_true,↓reduceIte,pure_bind]; rfl


def unused : Option Hit → ℕ
  | none => 0
  | some h => h.rest

def exitState (u : MachineState) (m : Answer) (r : Salt) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (fuel : ℕ) : Option Hit → Prop
  | none => u.pc = 0x1758 ∧ Loop u r m (2^26)
  | some h =>
    u.pc = 0x1468 ∧ h.rest < fuel ∧ Loop u r m (2^26 - (h.rest+1)) ∧
      chooseDigest t bad3 bad2 h.answer = some h.digest ∧
      (Loaded u h.answer ∧ Pointers u h.answer) ∧
      ∃ prev, Loop prev r m (2^26-(h.rest+1)) ∧
        u.mem = (writeHash (queryState prev) h.answer).mem

structure ResultAt (s : MachineState) (m : Answer) (r : Salt) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (fuel : ℕ)
    (u : MachineState) (a : Option Hit) (cost : ExecCost) : Prop where
  done : exitState u m r t bad3 bad2 fuel a
  regs : RegsPreserved volatileRegs s u
  mem : saved s u
  tables : ReadyTables u t bad3 bad2
  used : cost.calls + unused a = fuel
  blocks : cost.blocks = cost.calls
  cycles : cost.cycles ≤ 258 * cost.calls

private theorem ResultAt.retry {s v u : MachineState} {m : Answer} {r : Salt} {t : Top}
    {bad3 : List ℕ} {bad2 : List (ℕ × ℕ)} {f : ℕ} {a : Option Hit}
    {cost fee : ExecCost} (h : ResultAt v m r t bad3 bad2 f u a cost)
    (hr : RegsPreserved volatileRegs s v) (hm : saved s v)
    (hc : fee.cycles ≤ 255) (hb : fee.blocks = 1) (hq : fee.calls = 1) :
    ResultAt s m r t bad3 bad2 (f+1) u a (fee.add ((ExecCost.mk 3 3 0 0).add cost)) := by
  have hu := h.used
  have hv := h.cycles
  have hbl := h.blocks
  refine ⟨?_,hr.trans h.regs (fun _ e => e) (fun _ e => e),
    MemEqOutside.trans hm h.mem,h.tables,?_,?_,?_⟩
  · have he := h.done
    cases a with
    | none => exact he
    | some x => exact ⟨he.1,Nat.lt_succ_of_lt he.2.1,he.2.2⟩
  all_goals simp only [ExecCost.add]; omega

private theorem Decision.hit {s u : MachineState} {m : Answer} {r : Salt} {t : Top}
    {bad3 : List ℕ} {bad2 : List (ℕ × ℕ)} {f : ℕ} {q : Digest} {x : Answer}
    {fee : ExecCost} (h : Decision s u t bad3 bad2 x fee)
    (ht : ReadyTables s t bad3 bad2) (hl : Loop s r m (2^26-(f+1)))
    (hx : chooseDigest t bad3 bad2 x = some q) :
    ResultAt s m r t bad3 bad2 (f+1) u (some ⟨f,x,q⟩) (fee.add ⟨0,0,0,0⟩) := by
  have he := (choose_spec _ _ _ _).mpr ⟨_,hx⟩
  have hp : u.pc = 0x1468 := h.destination.elim And.left (fun e => (e.2 he).elim)
  have hc := h.cycles
  refine ⟨⟨hp,Nat.lt_succ_self _,hl.kept h.regs h.mem (by rw [h.counter,hl.trial]),hx,h.ready he,s,hl,h.answerMem⟩,
    h.regs,h.mem,ht.keep h.mem,?_,?_,?_⟩
  all_goals simp only [ExecCost.add,unused,h.calls,h.blocks] <;> omega

/-- Repeated misses and exclusions consume exactly one call and one block
per trial. The bound includes nonce wraparound and the last failed trial. -/
theorem scan (s : MachineState) (m : Answer) (r : Salt) (t : Top)
    (bad3 : List ℕ) (bad2 : List (ℕ × ℕ)) (f : ℕ) (hf : f ≤ 2^26)
    (ht : ReadyTables s t bad3 bad2) (hl : Loop s r m (2^26-f))
    (hp : s.pc = if f = 0 then 0x1758 else 0x12dc) :
    SimRun signImage s (first m r t bad3 bad2 f) (129*f)
      (ResultAt s m r t bad3 bad2 f) := by
  induction f generalizing s with
  | zero =>
    rw [first]
    refine (SimRun.of_steps_val none (Steps.refl (image := signImage) s)).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨hp,hl⟩, RegsPreserved.refl _ _,MemEqOutside.refl _ _,ht,rfl,rfl,le_rfl⟩
  | succ f ih =>
    have ei : (current (f+1)).val = 2^26-(f+1) := by
      change (2^26-(f+1)) % 2^26 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hi : 2^26-(f+1) < 2^26 := by omega
    have hq := trial s r m (current (f+1)) t bad3 bad2 ht (ei.symm ▸ hl) hp
    rw [first]
    refine (SimRun.bind (m₂ := 3+129*f)
      (P₂ := fun _ _ fee u a cost => ResultAt s m r t bad3 bad2 (f+1) u a (fee.add cost))
      hq ?_).conseq (by omega) ?_
    · intro v x fee h _
      cases he : chooseDigest t bad3 bad2 x with
      | some q =>
        refine (SimRun.of_steps_val _ (Steps.refl (image := signImage) v)).conseq (by omega) ?_
        rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
        exact h.hit ht hl he
      | none =>
        have hn : ¬ eligible t bad3 bad2 x := by rw [choose_spec,he]; simp
        have pv : v.pc = 0x12d0 := h.destination.elim (fun e => (hn e.2).elim) And.left
        obtain ⟨w,hw,pw,cw,rw',mw⟩ := tick v _ hi pv (by rw [h.counter,hl.trial])
        have reg : RegsPreserved volatileRegs s w :=
          h.regs.trans rw' (fun _ he => he) (by simp [volatileRegs])
        have mm : saved s w := by
          have e : w.getMem = v.getMem := by unfold MachineState.getMem; rw [mw]
          intro addr ha
          rw [e]
          exact h.mem _ ha
        have idx : (w.getReg .x9).toNat = 2^26-f := by omega
        have pc : w.pc = if f = 0 then 0x1758 else 0x12dc := by
          rw [pw]; split_ifs <;> first | rfl | omega
        have hr := ih w (by omega) (ht.keep mm) (hl.kept reg mm idx) pc
        refine (SimRun.steps_then hw hr).conseq le_rfl ?_
        rintro u a _ ⟨cost,post,_,rfl⟩ _
        exact post.retry reg mm h.cycles h.blocks h.calls
    · rintro _ _ _ ⟨_,_,_,_,_,_,post,_,rfl⟩ _
      exact post

theorem scan_cost {s u : MachineState} {m : Answer} {r : Salt} {t : Top}
    {bad3 : List ℕ} {bad2 : List (ℕ × ℕ)} {f : ℕ} {a : Option Hit} {cost : ExecCost}
    (h : ResultAt s m r t bad3 bad2 f u a cost) (hf : f ≤ 2^26) :
    cost.cycles + 258 * unused a ≤ 17314086912 ∧ cost.blocks + unused a = f := by
  have := h.used
  have := h.cycles
  have := h.blocks
  omega


theorem hit_payload {s u : MachineState} {m : Answer} {r : Salt} {t : Top}
    {bad3 : List ℕ} {bad2 : List (ℕ × ℕ)} {f : ℕ} {hit : Hit} {cost : ExecCost}
    (h : ResultAt s m r t bad3 bad2 f u (some hit) cost) :
    u.getMem 16769616 = a hit.answer ∧ u.getMem 16769624 = b hit.answer ∧
    u.getMem 16769632 = c hit.answer ∧ u.getMem 16769640 = d hit.answer ∧
    (u.getMem 128160).toNat + (u.getMem 128168).toNat * 2^64 =
      nonceNum (trialNonce r (current (hit.rest+1))) := by
  obtain ⟨_,_,_,_,_,v,hv,hm⟩ := h.done
  have em : u.getMem = (writeHash (queryState v) hit.answer).getMem := by
    unfold MachineState.getMem; rw [hm]
  have hd := (query_regs _ _ _ _ hv).2.2.1
  obtain ⟨e0,e8,e16,e24⟩ := writeHash_getMem_words (queryState v) hit.answer
  rw [hd] at e0 e8 e16 e24
  rw [em]
  refine ⟨e0,e8,e16,e24,?_⟩
  have global (p : Word) (hp : p = 128160 ∨ p = 128168) :
      (writeHash (queryState v) hit.answer).getMem p = (queryState v).getMem p := by
    apply writeHash_getMem_ne
    all_goals rw [hd]; rcases hp with rfl|rfl <;> decide
  rw [global 128160 (.inl rfl),global 128168 (.inr rfl)]
  have ht : (current (hit.rest+1)).val = 2^26-(hit.rest+1) := by
    change (2^26-(hit.rest+1)) % 2^26 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hl : (queryState v).getMem 128160 = lo v := by
    simp only [queryState,SymState.toState_getMem,queryRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,hv.global,hv.base]; rfl
  have hh : (queryState v).getMem 128168 = hi v := by
    simp only [queryState,SymState.toState_getMem,queryRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,hv.global,hv.base]; rfl
  rw [hl,hh]
  exact nonce v r m _ (ht.symm ▸ hv)

end Scan
end ShrincsGolfCandidate.Match.Tapered.Native
