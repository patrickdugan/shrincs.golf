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
  | .sign => 16773184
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
  | .sign => 4096
  | .verify => 464

def frameSP (p : Program) := stack p - 16 - frameSize p

def firstCall : Program → Word
  | .keygen => 0x119c
  | .sign => 0x18fc
  | .verify => 0x18c4

def firstReturn : Program → Word
  | .keygen => 0x10b4
  | .sign => 0x10e4
  | .verify => 0x10dc

def setupCost : Program → ℕ
  | .keygen => 6
  | .sign => 19
  | .verify => 17

def finalPC : Program → Word
  | .keygen => 0x118c
  | .sign => 0x18b0
  | .verify => 0x1888

def restoreCost : Program → ℕ
  | .keygen => 4
  | .sign => 17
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
    .ADDI .x2 .x2 2048, .ADDI .x2 .x2 4080, .AUIPC .x1 1,
    .JALR .x1 .x1 2080]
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
    refine consStep 16771136 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 2064 = _
      rw [hs]; decide) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => saveWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16769088 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 2048 = _
      rw [hs]; decide) ?_
    refine consStep 16769072 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 4080 = _
      rw [hs]; decide) ?_
    refine consStep 16769072 rfl rfl (fun _ _ => rfl) (fun _ hs => ⟨rfl,hs⟩) ?_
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
    .ADDI .x2 .x2 2032, .ADDI .x2 .x2 32, .LD .x1 .x2 2024,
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
    refine consStep 16771104 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 2032 = _
      rw [hs]; decide) ?_
    refine consStep 16771136 rfl rfl (fun _ _ => rfl) (by
      intro s hs
      refine ⟨rfl,?_⟩
      change s.getReg .x2 + signExtend12 32 = _
      rw [hs]; decide) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16771136 rfl rfl (fun _ hs => loadWord 16771136 hs (by decide)) (fun _ hs => ⟨rfl,hs⟩) ?_
    refine consStep 16773168 rfl rfl (fun _ _ => rfl) (by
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
    rw [restoreOps,List.foldl_cons,List.foldl_cons]
    refine loadHead .sign s _ _ _ ?_ hf.2 rfl rfl ?_
    · change frameSP .sign + signExtend12 2032 + signExtend12 32 + signExtend12 2024 = _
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
    let t := s.setPC 0x18ac
    refine ⟨execInstrBr t (.ADDI .x10 .x0 1),?_,rfl,rfl,hf.1,hf.2⟩
    refine unitStep (n := 1) 0x10e4 (.BEQ .x10 .x0 0x7c8) pc rfl rfl rfl ?_
    rw [take,pc]
    exact unitStep 0x18ac (.ADDI .x10 .x0 1) rfl rfl rfl rfl (.refl _)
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

end ShrincsGolfCandidate.Match.Tapered.Native
