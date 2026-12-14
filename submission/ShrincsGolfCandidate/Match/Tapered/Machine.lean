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

theorem sign_at : CodeAt signImage 0x3368#64 sharedCode :=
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
  | .sign => 0x3330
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
