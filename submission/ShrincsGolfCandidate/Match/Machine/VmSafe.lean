import ShrincsGolfCandidate.M167_2832.Machine.Rv
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-!
# Scoped VM-safe execution (`VmSafe.lean`)

Provides `SafeSteps` (memory accesses stay outside `[VM_LO, VM_HI)`) and inductive `SafeSimRun0` /
`SafeSimRun` (with `SafeHash` on oracle queries) **without modifying `Rv.lean` or `S2795/Machine/Base.lean`**,
so `Verify*` and `Sign*` proofs remain completely untouched.
-/

namespace ShrincsGolfCandidate.S2769.Machine.VmSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

abbrev VM_LO : Nat := 0xe00000
abbrev VM_HI : Nat := 0xe10000

/-- A memory address outside the VM's private `[0xe00000, 0xe10000)` window. -/
def SafeWord (a : Word) : Prop := a.toNat < VM_LO ∨ VM_HI ≤ a.toNat

def safeWordBool (a : Word) : Bool := decide (a.toNat < VM_LO) || decide (VM_HI ≤ a.toNat)

def safeAccessValid (a : Word) (w : Nat) : Bool := accessValid a w && safeWordBool a

theorem safeWordBool_iff {a : Word} : safeWordBool a = true ↔ SafeWord a := by
  simp only [safeWordBool, SafeWord, Bool.or_eq_true, decide_eq_true_eq]

theorem safeAccessValid_accessValid {a : Word} {w : Nat} (h : safeAccessValid a w = true) :
    accessValid a w = true := by
  simp only [safeAccessValid, Bool.and_eq_true] at h; exact h.1

theorem safeAccessValid_safeWord {a : Word} {w : Nat} (h : safeAccessValid a w = true) :
    SafeWord a := by
  simp only [safeAccessValid, safeWordBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem safeAccessValid_of_accessValid {a : Word} {w : Nat}
    (hv : accessValid a w = true) (hs : SafeWord a) : safeAccessValid a w = true := by
  simp only [safeAccessValid, safeWordBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨hv, hs⟩

theorem safeAccessValid_of_nat (a : Word) (w : Nat) (h1 : a.toNat + w ≤ MEMORY_BYTES)
    (h2 : a.toNat % w = 0) (hs : SafeWord a) : safeAccessValid a w = true :=
  safeAccessValid_of_accessValid (accessValid_of_nat a w h1 h2) hs

theorem safeAccessValid_of_align8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES)
    (hs : a < VM_LO ∨ VM_HI ≤ a) : safeAccessValid (BitVec.ofNat 64 a) 8 = true := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hn : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  exact safeAccessValid_of_nat _ 8 (by omega) (by omega) (by unfold SafeWord; omega)

/-- A guest instruction whose data memory access (if any) stays outside `[0xe00000, 0xe10000)`. -/
def SafeInstr (s : MachineState) : Instruction → Prop
  | .base i =>
    match memAccess s i with
    | some (addr, _, _) => SafeWord addr
    | none => True
  | .word _ _ _ _ => True
  | .sraiw _ _ _ => True

/-- A guest `HASH` ecall whose input and output buffers stay outside `[0xe00000, 0xe10000)`. -/
def SafeHash (s : MachineState) : Prop :=
  ((s.getReg .x10).toNat + (s.getReg .x11).toNat ≤ VM_LO ∨ VM_HI ≤ (s.getReg .x10).toNat) ∧
  ((s.getReg .x12).toNat + 32 ≤ VM_LO ∨ VM_HI ≤ (s.getReg .x12).toNat)

theorem SafeInstr_setPC {s : MachineState} {pc : Word} {i : Instruction} (h : SafeInstr s i) :
    SafeInstr (s.setPC pc) i := by
  cases i with
  | base j => cases j <;> simp only [SafeInstr, memAccess, MachineState.getReg_setPC] at h ⊢ <;> exact h
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

/-- Multi-step execution where every instruction's memory access stays outside `[VM_LO, VM_HI)`. -/
inductive SafeSteps (image : Image) : MachineState → Nat → Nat → MachineState → Prop where
  | refl (s : MachineState) : SafeSteps image s 0 0 s
  | step {s t u : MachineState} {i : Instruction} {k c : Nat}
      (hf : fetch image s = some i) (hs : ordinaryStep s i = some t)
      (hsafe : SafeInstr s i) (tail : SafeSteps image t k c u) :
      SafeSteps image s (k + 1) (instructionCycles i + c) u

theorem SafeSteps.of_eq {image : Image} {s t : MachineState} {k c k' c' : Nat}
    (h : SafeSteps image s k c t) (hk : k = k') (hc : c = c') : SafeSteps image s k' c' t := by
  subst hk hc; exact h

theorem SafeSteps.trans {image : Image} {s t u : MachineState} {k₁ c₁ k₂ c₂ : Nat}
    (h₁ : SafeSteps image s k₁ c₁ t) (h₂ : SafeSteps image t k₂ c₂ u) :
    SafeSteps image s (k₁ + k₂) (c₁ + c₂) u := by
  induction h₁ with
  | refl => simpa using h₂
  | @step s t u i k c hf hs hsafe _ ih =>
    exact SafeSteps.of_eq (SafeSteps.step hf hs hsafe (ih h₂)) (by omega) (by omega)

theorem SafeSteps.toSteps {image : Image} {s t : MachineState} {k c : Nat}
    (h : SafeSteps image s k c t) : Steps image s k c t := by
  induction h with
  | refl s => exact .refl s
  | step hf hs _ _ ih => exact .step hf hs ih

theorem SafeSteps.execute {image : Image} {s t : MachineState} {k c : Nat}
    (h : SafeSteps image s k c t) (fuel : Nat) :
    Riscv.execute image (fuel + k) s = (fun r => r.charge c 0) <$> Riscv.execute image fuel t :=
  h.toSteps.execute fuel

theorem SafeSteps.of_ret {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    SafeSteps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

theorem SafeSteps.of_jal_ra {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) :
    SafeSteps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

/-! ### Safe symbolic execution (`Oblig.holdsSafe`, `symRun_safe_sound`, `symRun_safe_reloc`) -/

end ShrincsGolfCandidate.S2769.Machine.VmSafe

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

def Oblig.holdsSafe (s : MachineState) : Oblig → Prop
  | .valid a w => safeAccessValid (a.eval s) w = true
  | .align8 b => (b.eval s).toNat % 8 = 0
  | .ne a b => a.eval s ≠ b.eval s

theorem Oblig.holdsSafe_toHolds {s : MachineState} {o : Oblig} (h : o.holdsSafe s) : o.holds s := by
  cases o with
  | valid a w => exact safeAccessValid_accessValid h
  | align8 _ => exact h
  | ne _ _ => exact h

def Oblig.allSafe (s : MachineState) : List Oblig → Prop
  | [] => True
  | [o] => o.holdsSafe s
  | o :: os => o.holdsSafe s ∧ Oblig.allSafe s os

theorem Oblig.allSafe_iff (s : MachineState) (os : List Oblig) :
    Oblig.allSafe s os ↔ ∀ o ∈ os, o.holdsSafe s := by
  induction os with
  | nil => simp [Oblig.allSafe]
  | cons o os ih =>
    cases os with
    | nil => simp [Oblig.allSafe]
    | cons o' os' => simp only [Oblig.allSafe] at ih ⊢; simp [ih]

def Result.obligsSafe (r : Result) (s : MachineState) : Prop := Oblig.allSafe s r.st.obl

theorem Oblig.holdsSafe_setPC (s : MachineState) (pc : Word) (o : Oblig) :
    o.holdsSafe (s.setPC pc) ↔ o.holdsSafe s := by
  cases o <;> simp only [Oblig.holdsSafe, Addr.eval_setPC, E.eval_setPC]

theorem Oblig.allSafe_setPC (s : MachineState) (pc : Word) (os : List Oblig) :
    Oblig.allSafe (s.setPC pc) os ↔ Oblig.allSafe s os := by
  rw [Oblig.allSafe_iff, Oblig.allSafe_iff]
  exact forall_congr' fun o => forall_congr' fun _ => Oblig.holdsSafe_setPC s pc o

def Micro.safe (s : MachineState) : Micro → Prop
  | .load _ _ rs off => SafeWord (s.getReg rs + off)
  | .store _ rs1 _ off => SafeWord (s.getReg rs1 + off)
  | _ => True

end ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolfCandidate.S2769.Machine.VmSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1000000 in
theorem classify_safe {i : Instruction} {m : Micro} (h : classify i = some m)
    {s : MachineState} (hs : m.safe s) : SafeInstr s i := by
  cases i with
  | base i =>
    cases i <;> simp only [classify, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first | trivial | exact hs
  | word _ _ _ _ => trivial
  | sraiw _ _ _ => trivial

/-- Compile-time check that any constant (`a.base = none`) memory access in `symMicro` is safe. -/
def symMicroConstSafe (σ : SymState) : Micro → Bool
  | .load _ _ rs off =>
    let a := norm (mkAdd (σ.regs.get rs) (.c off))
    match a.base with | none => safeWordBool a.off | some _ => true
  | .store _ rs1 _ off =>
    let a := norm (mkAdd (σ.regs.get rs1) (.c off))
    match a.base with | none => safeWordBool a.off | some _ => true
  | _ => true

def symRunConstSafe (cfg : Config) : List (BitVec 32) → Word → Nat → SymState → Bool
  | [], _, _, _ => true
  | _, _, 0, _ => true
  | w :: ws, pc, fuel + 1, σ =>
    match decodeInstruction w with
    | none => false
    | some i =>
      if isEcall i then true
      else match classify i with
      | none => false
      | some m =>
        symMicroConstSafe σ m &&
        match symMicro cfg pc σ m with
        | none => false
        | some (σ', none) => symRunConstSafe cfg ws (pc + 4) fuel σ'
        | some (_, some _) => true

theorem subKey_sub {σ σ₂ : SymState} {a key : Addr} {bo : Nat}
    (h : subKey σ a = (σ₂, key, bo)) : σ.obl ⊆ σ₂.obl := by
  unfold subKey at h
  cases ha : a.base <;> simp only [ha, Prod.mk.injEq] at h
  · rw [← h.1]; exact List.Subset.refl _
  · rw [← h.1]; exact SymState.addObl_sub σ _

theorem checkValid_safe {σ σ₁ : SymState} {a : Addr} {w : Nat} (h : checkValid σ a w = some σ₁)
    (hcs : match a.base with | none => safeWordBool a.off = true | some _ => True)
    (s : MachineState) (hobl : ∀ o ∈ σ₁.obl, o.holdsSafe s) :
    SafeWord (a.eval s) := by
  unfold checkValid at h
  cases hb : a.base with
  | none =>
    simp only [hb] at h hcs
    simp only [Addr.eval, hb]
    exact safeWordBool_iff.mp hcs
  | some b =>
    simp only [hb, Option.some.injEq] at h; subst h
    exact safeAccessValid_safeWord (hobl _ (SymState.addObl_mem_obl _ _))

theorem symMicro_safe {cfg : Config} {pc : Word} {σ σ' : SymState} {m : Micro} {ctl : Option E}
    (h : symMicro cfg pc σ m = some (σ', ctl)) (hcs : symMicroConstSafe σ m = true)
    (s : MachineState) (hobl : ∀ o ∈ σ'.obl, o.holdsSafe s) :
    m.safe (σ.toState s pc) := by
  cases m with
  | load k rd rs off =>
    simp only [symMicro] at h
    split at h
    · cases h
    · rename_i σ₁ hcv
      have haddr : (norm (mkAdd (σ.regs.get rs) (.c off))).eval s = (σ.toState s pc).getReg rs + off := by
        rw [norm_eval, mkAdd_eval]; simp [E.eval]
      have hcs' : match (norm (mkAdd (σ.regs.get rs) (.c off))).base with
          | none => safeWordBool (norm (mkAdd (σ.regs.get rs) (.c off))).off = true
          | some _ => True := by
        simp only [symMicroConstSafe] at hcs
        cases hb : (norm (mkAdd (σ.regs.get rs) (.c off))).base <;> simp [hb] at hcs ⊢
        exact hcs
      simp only [Micro.safe, ← haddr]
      split at h
      · split at h
        · cases h
        · rename_i v os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₁ os ho))
      · generalize hsk : subKey σ₁ (norm (mkAdd (σ.regs.get rs) (E.c off))) = p at h
        obtain ⟨σ₂, key, bo⟩ := p; simp only at h
        split at h
        · cases h
        · rename_i w os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₂ os (subKey_sub hsk ho)))
  | store k rs1 rs2 off =>
    simp only [symMicro] at h
    split at h
    · cases h
    · rename_i σ₁ hcv
      have haddr : (norm (mkAdd (σ.regs.get rs1) (.c off))).eval s = (σ.toState s pc).getReg rs1 + off := by
        rw [norm_eval, mkAdd_eval]; simp [E.eval]
      have hcs' : match (norm (mkAdd (σ.regs.get rs1) (.c off))).base with
          | none => safeWordBool (norm (mkAdd (σ.regs.get rs1) (.c off))).off = true
          | some _ => True := by
        simp only [symMicroConstSafe] at hcs
        cases hb : (norm (mkAdd (σ.regs.get rs1) (.c off))).base <;> simp [hb] at hcs ⊢
        exact hcs
      simp only [Micro.safe, ← haddr]
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact checkValid_safe hcv hcs' s hobl
      · generalize hsk : subKey σ₁ (norm (mkAdd (σ.regs.get rs1) (E.c off))) = p at h
        obtain ⟨σ₂, key, bo⟩ := p; simp only at h
        split at h
        · cases h
        · rename_i old os hr; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₂ os (subKey_sub hsk ho)))
  | _ => trivial

theorem symRunAux_safe_sound (cfg : Config) (image : Image) (s : MachineState) :
    ∀ (code : List (BitVec 32)) (pc : Word) (fuel : Nat) (σ : SymState) (r : Result),
      symRunAux cfg code pc fuel σ = some r →
      symRunConstSafe cfg code pc fuel σ = true →
      CodeAt image pc code →
      (∀ o ∈ r.st.obl, o.holdsSafe s) →
      SafeSteps image (σ.toState s pc) r.steps r.cycles (r.toState s) ∧ σ.obl ⊆ r.st.obl ∧
        (r.stop = .ecall → fetch image (r.toState s) = some (.base .ECALL)) := by
  intro code
  induction code with
  | nil =>
    intro pc fuel σ r h _ _ _
    cases fuel <;> simp only [symRunAux, Option.some.injEq] at h <;> subst h <;>
      exact ⟨SafeSteps.refl _, List.Subset.refl _, by simp⟩
  | cons w ws ih =>
    intro pc fuel σ r h hcs hcode hobl
    cases fuel with
    | zero =>
      simp only [symRunAux, Option.some.injEq] at h; subst h
      exact ⟨SafeSteps.refl _, List.Subset.refl _, by simp⟩
    | succ f =>
      simp only [symRunAux] at h
      simp only [symRunConstSafe] at hcs
      split at h
      · cases h
      · rename_i i hdec
        simp only [hdec] at hcs
        split at h
        · rename_i he
          simp only [Option.some.injEq] at h; subst h
          refine ⟨SafeSteps.refl _, List.Subset.refl _, fun _ => ?_⟩
          rw [hcode.fetch _ rfl, hdec, isEcall_eq he]
        · rename_i hne
          simp only [hne] at hcs
          split at h
          · cases h
          · rename_i m hcl
            simp only [hcl] at hcs
            have ⟨hcs_m, hcs_rest⟩ : symMicroConstSafe σ m = true ∧
                (match symMicro cfg pc σ m with | none => false | some (σ', none) => symRunConstSafe cfg ws (pc + 4) f σ' | some (_, some _) => true) = true := by
              cases hmcs : symMicroConstSafe σ m
              · simp [hmcs] at hcs
              · simp only [hmcs, Bool.true_and] at hcs; exact ⟨rfl, hcs⟩
            split at h
            · cases h
            · rename_i σ' hm
              simp only [hm] at hcs_rest
              split at h
              · cases h
              · rename_i r' hr'
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨hsteps, hsub, hec⟩ := ih (pc + 4) f σ' r' hr' hcs_rest hcode.tail hobl
                obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o (hsub ho)))
                have hsafe := symMicro_safe hm hcs_m s (fun o ho => hobl o (hsub ho))
                refine ⟨?_, List.Subset.trans hsub' hsub, hec⟩
                refine SafeSteps.step ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) hsteps
                rw [classify_sound hcl, hexec]; rfl
            · rename_i σ' t hm
              simp only [Option.some.injEq] at h; subst h
              obtain ⟨hsub', hexec⟩ := symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o ho))
              have hsafe := symMicro_safe hm hcs_m s hobl
              refine ⟨?_, hsub', ?_⟩
              · refine SafeSteps.step (i := i) ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) (SafeSteps.refl _)
                rw [classify_sound hcl, hexec]; rfl
              · intro hst; cases m <;> cases hst

theorem symRun_safe_sound {cfg : Config} {image : Image} {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result} (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt image pc code) (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg code pc fuel SymState.init = true := by decide) :
    SafeSteps image s r.steps r.cycles (r.toState s) := by
  have := (symRunAux_safe_sound cfg image s code pc fuel _ r hrun hcs hcode
    ((Oblig.allSafe_iff s _).mp hobl)).1
  rwa [← hpc, SymState.init_toState] at this

theorem SafeSteps.relocate {image : Image} {sub : List (BitVec 32)} {pc : Word}
    (hcode : CodeAt image pc sub) (hindep : allPcIndep sub = true)
    {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps ⟨sub, []⟩ s k cyc t) :
    SafeSteps image (s.setPC (s.pc + (pc - 0x1000#64))) k cyc (t.setPC (t.pc + (pc - 0x1000#64))) := by
  induction h with
  | refl u => exact SafeSteps.refl _
  | @step u v w i k c hf hs hsafe _ ih =>
    unfold Riscv.fetch at hf
    split_ifs at hf with hpc
    cases hget : sub[(u.pc.toNat - 0x1000) / 4]? with
    | none => rw [hget] at hf; cases hf
    | some word =>
      rw [hget] at hf; dsimp only at hf
      have hmem : word ∈ sub := List.mem_of_getElem? hget
      have hind : pcIndep i = true := by
        have hall := List.all_eq_true.mp hindep word hmem
        simpa [hf] using hall
      set idx := (u.pc.toNat - 0x1000) / 4
      have hupc : u.pc.toNat = 0x1000 + 4 * idx := by omega
      have hidx_lt : idx < sub.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
      have hpc_eq : u.pc + (pc - 0x1000#64) = pc + BitVec.ofNat 64 (4 * idx) := by
        have hb1 := hcode.1; have hb3 := hcode.2.2.1
        have hsub_toNat : (pc - 0x1000#64).toNat = pc.toNat - 0x1000 := by
          rw [BitVec.toNat_sub]
          have h1000 : (0x1000#64).toNat = 0x1000 := rfl
          have hblt := pc.isLt; rw [h1000]; omega
        have h4i : 4 * idx < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsub_toNat, hupc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h4i]
        have heq : 0x1000 + 4 * idx + (pc.toNat - 0x1000) = pc.toNat + 4 * idx := by omega
        rw [heq]
      have hf' : fetch image (u.setPC (u.pc + (pc - 0x1000#64))) = some i := by
        rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq, hf]
      exact SafeSteps.step hf' (ordinaryStep_reloc (pc - 0x1000#64) hind hs) (SafeInstr_setPC hsafe) ih

theorem symRun_safe_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    SafeSteps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hcode0 : CodeAt ⟨sub, []⟩ 0x1000#64 sub := by
    refine ⟨by decide, by decide, ?_, by simp⟩
    have h1 := hcode.1; have h3 := hcode.2.2.1; have h4 : (0x1000#64 : Word).toNat = 0x1000 := rfl; omega
  have hsteps := symRun_safe_sound hrun hcode0 (s.setPC 0x1000#64) rfl
    ((Oblig.allSafe_setPC s 0x1000#64 r.st.obl).mpr hobl) hcs
  have hrel := SafeSteps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

/-! ### Inductive `SafeSimRun0` and `SafeSimRun` -/

def headQBase {β : Type} : OracleComp HashSpec β → Option (Query × (BitVec 256 → OracleComp HashSpec β))
  | .pure _ => none
  | .liftBind q c => some (q, c)

theorem headQBase_query {β : Type} (q : Query) (g : BitVec 256 → OracleComp HashSpec β) :
    headQBase ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = some (q, g) := rfl

theorem execSim_ghost_base {α γ β : Type} (g0 : γ) (cont : α × γ → OracleComp HashSpec β) (y : OracleComp HashSpec (α × γ)) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ g, ExecSim R E ((Prod.fst <$> y) >>= fun a => cont (a, g))) → ExecSim R E (y >>= cont) := by
  have hinv : ∀ {β' : Type} {R' : Execution → β' → Nat → Nat → Prop} {E' : OracleComp HashSpec Execution}
      {q : Query} {g : BitVec 256 → OracleComp HashSpec β'},
      ExecSim R' E' ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) →
      ∃ f, E' = ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) ∧
        ∀ a, ExecSim (fun e b blks calls => R' e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
    intro β' R' E' q g h
    generalize hp : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = p at h
    cases h with
    | pure _ => have := congrArg headQBase hp; rw [headQBase_query] at this; exact absurd this (by intro h; cases h)
    | @query_bind _ q' f g' h' =>
      have e := congrArg headQBase hp
      rw [headQBase_query, headQBase_query, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e; exact ⟨f, rfl, h'⟩
  have hinj : ∀ {β' : Type} {q : Query} {f g : BitVec 256 → OracleComp HashSpec β'},
      ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) =
      ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) → f = g := by
    intro β' q f g h
    have e := congrArg headQBase h
    rw [headQBase_query, headQBase_query, Option.some.injEq, Prod.mk.injEq] at e; exact e.2
  induction y using OracleComp.inductionOn with
  | pure x => intro R E h; simpa using h x.2
  | query_bind q k ih =>
    intro R E h
    have h' : ∀ g, ExecSim R E ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun v => (Prod.fst <$> k v) >>= fun a => cont (a, g)) := fun g => by
      have := h g; rwa [map_bind, bind_assoc] at this
    obtain ⟨f, hE, _⟩ := hinv (h' g0)
    subst hE
    rw [bind_assoc]
    refine ExecSim.query_bind fun a => ih a _ _ fun g => ?_
    obtain ⟨f', hE, h2⟩ := hinv (h' g)
    have : f = f' := hinj hE
    subst this
    exact h2 a

inductive SafeSimRun0 (image : Image) : MachineState → {α : Type} → OracleComp HashSpec α →
    Nat → (MachineState → α → ExecCost → Prop) → Prop where
  | of_steps_val {s t : MachineState} {k cyc : Nat} {α : Type}
      (val : α) (h : SafeSteps image s k cyc t) :
      SafeSimRun0 image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩)
  | of_hash {s : MachineState} {q : Query}
      (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
      (hv : hashArgumentsValid s = true) (hsafe : SafeHash s) (hq : hashInput s = q) :
      SafeSimRun0 image s (hQuery q) 1
        (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩)
  | bind_var {s : MachineState} {α β : Type}
      {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
      {m₁ M : Nat} {m₂ : MachineState → α → ExecCost → Nat}
      {P₁ : MachineState → α → ExecCost → Prop}
      {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
      (h₁ : SafeSimRun0 image s ideal₁ m₁ P₁) (hm : m₁ ≤ M)
      (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M)
      (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
        SafeSimRun0 image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
      SafeSimRun0 image s (ideal₁ >>= ideal₂) M
        (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
          P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂)
  | ghost {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
      {P : MachineState → α → ExecCost → Prop}
      (h : SafeSimRun0 image s (Prod.fst <$> y) m (fun t a c => P t a c ∧ Out (Prod.fst <$> y) a)) :
      SafeSimRun0 image s y m (fun t x c => P t x.1 c ∧ Out y x)
  | conseq {s : MachineState} {α : Type}
      {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
      {P₁ P₂ : MachineState → α → ExecCost → Prop}
      (h : SafeSimRun0 image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
      (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
      SafeSimRun0 image s ideal m₂ P₂

theorem SafeSimRun0.toSimRun0 {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : SafeSimRun0 image s ideal m P) :
    SimRun0 image s ideal m P := by
  induction hrun with
  | @of_steps_val s t k cyc α val h =>
    exact SimRun0.of_steps_val val h.toSteps
  | @of_hash s q hf ht0 hv _ hq =>
    exact SimRun0.of_hash hf ht0 hv hq
  | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm hbound _ ih₁ ih₂ =>
    intro fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply ih₁ fuel (hm.trans hfuel) (fun a => ideal₂ a >>= cont) R
    intro t a c₁ hp₁ hst₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    intro u b c₂ hp₂ hst₂
    have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp [ExecCost.add]; omega)
    rw [Nat.sub_sub]
    refine hc.conseq ?_
    intro e g tailBlks tailCalls hr
    simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr
  | @ghost s α γ g0 y m P _ ih =>
    intro fuel hfuel β cont R hcont
    classical
    have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
      rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
    obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
      ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
        dsimp only; split_ifs with h1 h2
        · exact h1
        · exact h2.choose_spec
        · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
    rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
    exact execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
      ih fuel hfuel (fun a => cont (a, f a g)) R fun t a c hp hs => hcont t (a, f a g) c ⟨hp.1, hf1 a g hp.2⟩ hs
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm himp ih =>
    exact ih.conseq hm himp

theorem SafeSimRun0.bind {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SafeSimRun0 image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SafeSimRun0 image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SafeSimRun0 image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  SafeSimRun0.bind_var (m₂ := fun _ _ _ => m₂) h₁ (Nat.le_add_right m₁ m₂)
    (fun _ _ _ _ hst => Nat.add_le_add_right hst m₂) h₂

theorem SafeSimRun0.of_steps {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : SafeSteps image s k cyc t) :
    SafeSimRun0 image s (pure ()) k (fun t' _ c => t' = t ∧ c = ⟨k, cyc, 0, 0⟩) :=
  (SafeSimRun0.of_steps_val () h).conseq le_rfl (fun _ _ _ ⟨h1, _, h3⟩ _ => ⟨h1, h3⟩)

theorem SafeSimRun0.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps image s k cyc t) (hr : SafeSimRun0 image t ideal m P) :
    SafeSimRun0 image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') := by
  have hb := SafeSimRun0.bind (P₂ := fun _ _ _ u a c' => P u a c') (SafeSimRun0.of_steps hs)
    (fun t' _ _ hp _ => hp.1.symm ▸ hr)
  rw [pure_bind] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, _, c₁, c₂, ⟨_, hc₁⟩, _, hp₂, hst₂, hc⟩ _ =>
    ⟨c₂, hp₂, hst₂, hc₁ ▸ hc⟩)

theorem SafeSimRun0.then_steps_var {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun0 image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SafeSimRun0 image s ideal (m + M) Q := by
  have hb := SafeSimRun0.bind (P₂ := fun _ a c₁ u a' c₂ => a' = a ∧ Q u a (c₁.add c₂)) hr
    (fun t a c₁ hp hst => by
      obtain ⟨k, cyc, u, hk, hsteps, hq⟩ := hs t a c₁ hp hst
      exact (SafeSimRun0.of_steps_val a hsteps).conseq hk
        (fun u' a' c₂ ⟨hu', ha', hc₂⟩ _ => ⟨ha', hu' ▸ hc₂ ▸ hq⟩))
  rw [bind_pure] at hb
  exact hb.conseq le_rfl (fun u a c ⟨_, a', c₁, c₂, _, _, ⟨ha', hq⟩, _, hc⟩ _ =>
    hc ▸ ha' ▸ hq)

theorem SafeSimRun0.then_steps {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {f : MachineState → MachineState}
    (hr : SafeSimRun0 image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → SafeSteps image t k cyc (f t)) :
    SafeSimRun0 image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) :=
  hr.then_steps_var (M := k) (fun t a c hp hst => ⟨k, cyc, f t, le_rfl, hs t a c hp hst, ⟨t, c, hp, hst, rfl, rfl⟩⟩)

theorem SafeSimRun0.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun0 image s ideal m P) (f : α → β) :
    SafeSimRun0 image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  rw [map_eq_bind_pure_comp]
  have hb := SafeSimRun0.bind (P₂ := fun t a _ u b c₂ => u = t ∧ b = f a ∧ c₂ = ⟨0, 0, 0, 0⟩) hr
    (fun t a _ _ _ => SafeSimRun0.of_steps_val (f a) (SafeSteps.refl t))
  exact hb.conseq (by omega) (fun u b c ⟨t, a, c₁, c₂, hp, _, ⟨hu, hb', hc₂⟩, _, hc⟩ _ =>
    ⟨a, hu ▸ (by simpa [ExecCost.add, hc₂] using hc) ▸ hp, hb'⟩)

def SafeSimRun (image : Image) (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (maxSteps : Nat)
    (Post : MachineState → α → ExecCost → Prop) : Prop :=
  SafeSimRun0 image s ideal maxSteps (fun t a c => Post t a c ∧ Out ideal a)

theorem SafeSimRun.toSimRun {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : SafeSimRun image s ideal m P) : SimRun image s ideal m P :=
  h.toSimRun0

theorem SafeSimRun.conseq {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
    {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (h : SafeSimRun image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
    SafeSimRun image s ideal m₂ P₂ :=
  SafeSimRun0.conseq h hm fun t a c ⟨hp, ho⟩ hs => ⟨himp t a c hp hs, ho⟩

theorem SafeSimRun.inv {image : Image} {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (h : SafeSimRun image s ideal m P) (hQ : PathInv Q ideal) :
    SafeSimRun image s ideal m (fun t a c => P t a c ∧ Q a) :=
  SafeSimRun0.conseq h le_rfl fun _ _ _ hp _ => ⟨⟨hp.1, hp.2 Q hQ⟩, hp.2⟩

theorem SafeSimRun.of_steps_val {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (h : SafeSteps image s k cyc t) :
    SafeSimRun image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩) :=
  (SafeSimRun0.of_steps_val val h).conseq le_rfl fun _ _ _ hp _ => ⟨hp, hp.2.1 ▸ Out.pure val⟩

theorem SafeSimRun.of_hash {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hsafe : SafeHash s) (hq : hashInput s = q) :
    SafeSimRun image s (hQuery q) 1
      (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) :=
  (SafeSimRun0.of_hash hf ht0 hv hsafe hq).conseq le_rfl fun _ a _ hp _ => ⟨hp, fun _ hQ => hQ a⟩

theorem SafeSimRun.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps image s k cyc t) (hr : SafeSimRun image t ideal m P) :
    SafeSimRun image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') :=
  (SafeSimRun0.steps_then hs hr).conseq le_rfl fun _ _ _ ⟨c', ⟨hp, ho⟩, h1, h2⟩ _ => ⟨⟨c', hp, h1, h2⟩, ho⟩

theorem SafeSimRun.then_steps_var {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ SafeSteps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SafeSimRun image s ideal (m + M) Q :=
  SafeSimRun0.then_steps_var hr fun t a c ⟨hp, ho⟩ hst =>
    let ⟨k, cyc, u, hk, hs', hq⟩ := hs t a c hp hst
    ⟨k, cyc, u, hk, hs', hq, ho⟩

theorem SafeSimRun.then_steps {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : SafeSimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → SafeSteps image t k cyc (f t)) :
    SafeSimRun image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) :=
  (SafeSimRun0.then_steps hr fun t a c hp hst => hs t a c hp.1 hst).conseq le_rfl
    fun _ _ _ ⟨t, c', ⟨hp, ho⟩, h1, h2, h3⟩ _ => ⟨⟨t, c', hp, h1, h2, h3⟩, ho⟩

theorem SafeSimRun.bind {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SafeSimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SafeSimRun image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SafeSimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  (SafeSimRun0.bind h₁ fun t a c₁ hp hst => h₂ t a c₁ hp.1 hst).conseq le_rfl
    fun _ _ _ ⟨t, a, c₁, c₂, ⟨hp₁, ho₁⟩, hs₁, ⟨hp₂, ho₂⟩, hs₂, hc⟩ _ =>
      ⟨⟨t, a, c₁, c₂, hp₁, hs₁, hp₂, hs₂, hc⟩, ho₁.bind ho₂⟩

theorem SafeSimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SafeSimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SafeSimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SafeSimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem SafeSimRun.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : SafeSimRun image s ideal m P) (f : α → β) :
    SafeSimRun image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) :=
  (SafeSimRun0.map hr f).conseq le_rfl fun _ _ _ ⟨a, ⟨hp, ho⟩, hf⟩ _ =>
    ⟨⟨a, hp, hf⟩, by rw [map_eq_bind_pure_comp]; exact hf ▸ Out.bind ho (Out.pure (f a))⟩

theorem SafeSimRun.steps_run {image : Image} {s t : MachineState} {k cyc m M : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hs : SafeSteps image s k cyc t)
    (hr : SafeSimRun image t ideal m (fun u a c => P u a ((ExecCost.mk k cyc 0 0).add c)))
    (hM : k + m ≤ M) : SafeSimRun image s ideal M P :=
  (hr.steps_then hs).conseq hM fun _ _ _ ⟨_, hp, _, hc⟩ _ => hc ▸ hp

end ShrincsGolfCandidate.S2769.Machine.VmSafe
