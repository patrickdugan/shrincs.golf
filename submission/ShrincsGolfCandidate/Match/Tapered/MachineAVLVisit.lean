import ShrincsGolfCandidate.Match.Tapered.MachineAVLTrace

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
