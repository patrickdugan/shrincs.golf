import ShrincsGolfCandidate.Match.Tapered.MachineSigner
import ShrincsGolfCandidate.Match.Tapered.MachineHT

/-!
# Initialization of the signer

The successful top-tree call leaves a pointer graph, the top leaves and
their sparse chain checkpoints in memory. The signer visits that graph
for every leaf, saving the selected authentication path and offset. Its
highest sibling determines the carry used in the subsequent scan.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Init

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf REJ_CAP)
open Contest ShrincsGolfCandidate.Match.Tapered.Native.Scan

set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def residueCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x0205d693#32,
  0x02c6f6b3#32, 0x02069693#32, 0x02059593#32, 0x0205d593#32, 0x00b6e5b3#32,
  0x02c5f5b3#32, 0x02059593#32, 0x02055693#32, 0x00d5e5b3#32, 0x02c5f5b3#32,
  0x02059593#32, 0x02051513#32, 0x02055513#32, 0x00a5e533#32, 0x02c57533#32,
  0x00813083#32, 0x00013403#32, 0x01010113#32, 0x00008067#32]

shrincs_block residueRun := symRun {noAlias := true} residueCode 0x1bbc#64 24

theorem residue_at : CodeAt signImage 0x1bbc#64 residueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def residue (x y p : Word) : Word :=
  (Digits.part (Digits.part 0 y p).2 x p).2

private theorem mask (x : Word) :
    x <<< 32 >>> 32 = x &&& 0xffffffff := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,BitVec.toNat_and]
  change _ = x.toNat &&& (2^32-1)
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem residue_val (x y p : Word) (hp : 0 < p.toNat) (hle : p.toNat ≤ 2^32) :
    (residue x y p).toNat = (x.toNat + y.toNat * 2^64) % p.toNat := by
  obtain ⟨hb,he⟩ := Digits.part_spec 0 y p hp hle hp
  obtain ⟨hc,hf⟩ := Digits.part_spec _ x p hp hle hb
  rw [show (0 : Word).toNat = 0 from rfl,Nat.zero_mul,Nat.add_zero] at he
  rw [eq_comm]
  exact (Nat.div_mod_unique (a := x.toNat + y.toNat * 2^64) (c := (residue x y p).toNat)
    (d := (Digits.part (Digits.part 0 y p).2 x p).1.toNat +
        (Digits.part 0 y p).1.toNat * 2^64) hp).mpr
    ⟨by unfold residue; rw [Nat.mul_add,← Nat.add_assoc,hf,← Nat.mul_assoc,Nat.add_assoc,← Nat.add_mul,he],
      hc⟩ |>.2

theorem payload (x y : Word) :
    (residue ((x >>> 19) ||| (y <<< 45)) (y >>> 19) 154000).toNat =
      (x.toNat + y.toNat * 2^64) / 2^19 % HMSG_T := by
  have hv := x.isLt
  have hx : (x >>> 19).toNat < 2^45 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];omega
  rw [residue_val _ _ _ (by decide) (by decide),BitVec.toNat_or,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show y.toNat * 2^45 % 2^64 = (y.toNat % 2^19) <<< 45 by
      rw [Nat.shiftLeft_eq];omega,nat_lor_eq_add_of_shift hx,
    BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  apply congrArg (· % HMSG_T)
  omega

def scratch (s u : MachineState) : Prop :=
  MemEqOutside [(16769456,16769472)] s u

def clobber : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

theorem residue_steps (s : MachineState) (hp : s.pc = 0x1bbc)
    (hs : s.getReg .x2 = 16769472) (hr : s.getReg .x1 = 0x114c) :
    ∃ u, Steps signImage s 24 36 u ∧ u.pc = 0x114c ∧
      u.getReg .x10 = residue (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) ∧
      RegsPreserved clobber s u ∧ scratch s u := by
  have ho : residueRun.res.obligs s := by
    simp only [Result.obligs,residueRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have h := symRun_sound residueRun residue_at s hp ho
  refine ⟨_,h,?_,?_,?_,?_⟩
  · simp only [Result.toState,SymState.toState_pc,residueRun.res,E.eval,BinOp.eval,hr]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,residueRun.res,RegFile.get,E.eval,
      BinOp.eval,residue,Digits.part,Digits.join,show (0:Word) <<< 32 = 0#64 from rfl,BitVec.zero_or,
      show (32#64).toNat % 64 = 32 from rfl,mask]
  · intro a ha
    by_cases hx : a = .x2
    · subst a
      simp only [Result.toState,SymState.toState_getReg,residueRun.res,RegFile.get,E.eval,
        BinOp.eval,hs]
    by_cases hy : a = .x8
    · subst a
      rfl
    exact SymState.regsPreserved (st := residueRun.res.st) (clob := [.x1,.x2,.x8,.x10,.x11,.x13]) rfl s _ a
      (by simp [clobber] at ha ⊢;tauto)
  · intro p hv
    have hw : p.toNat < 16769456 ∨ 16769472 ≤ p.toNat := hv (16769456,16769472) (by simp)
    simp only [Result.toState,SymState.toState_getMem,residueRun.res,memEval,
      Addr.eval,E.eval,hs]
    split_ifs <;> first | rfl | (exfalso;subst p;revert hw;decide)

def headCode : List (BitVec 32) := [
  0x0e058863#32]

shrincs_block headRun := symRun {noAlias := true} headCode 0x1ac4#64 1

theorem head_at : CodeAt signImage 0x1ac4#64 headCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pushCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x00459693#32,
  0x00c68633#32, 0xff060613#32, 0x00aff7b7#32, 0xd9878793#32, 0x00478813#32,
  0x003236b7#32, 0xd9068693#32, 0x00058713#32]

shrincs_block pushRun := symRun {noAlias := true} pushCode 0x1ac8#64 13

theorem push_at : CodeAt signImage 0x1ac8#64 pushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def pickCode : List (BitVec 32) := [
  0x00e557b3#32, 0x0017f793#32, 0x00078663#32]

shrincs_block pickRun := symRun {noAlias := true} pickCode 0x1b04#64 3

theorem pick_at : CodeAt signImage 0x1b04#64 pickCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rightCode : List (BitVec 32) := [
  0x00088793#32, 0x00c0006f#32]

shrincs_block rightRun := symRun {noAlias := true} rightCode 0x1b10#64 2

theorem right_at : CodeAt signImage 0x1b10#64 rightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def leftCode : List (BitVec 32) := [
  0x00080793#32, 0x00088813#32]

shrincs_block leftRun := symRun {noAlias := true} leftCode 0x1b18#64 2

theorem left_at : CodeAt signImage 0x1b18#64 leftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def saveCode : List (BitVec 32) := [
  0x02081813#32, 0x01d85893#32, 0x01b85813#32, 0x41180833#32, 0x01068833#32,
  0x00883883#32, 0x00083803#32, 0x01163423#32, 0x01063023#32, 0x02079793#32,
  0xfff70713#32, 0x0207d793#32, 0x02070263#32]

shrincs_block saveRun := symRun {noAlias := true} saveCode 0x1b20#64 13

theorem save_at : CodeAt signImage 0x1b20#64 saveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def downCode : List (BitVec 32) := [
  0x00379813#32, 0x00579793#32, 0x410787b3#32, 0x00f68833#32, 0x01080793#32,
  0x01480813#32, 0xff060613#32, 0xf8dff06f#32]

shrincs_block downRun := symRun {noAlias := true} downCode 0x1b54#64 8

theorem down_at : CodeAt signImage 0x1b54#64 downCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def popCode : List (BitVec 32) := [
  0x00100613#32, 0x00b615b3#32, 0x00155513#32, 0x00a58533#32, 0x00451593#32,
  0x00751513#32, 0x40b50533#32, 0x0026a5b7#32, 0x17858593#32, 0x00a58533#32,
  0x02853503#32, 0x40a78533#32, 0x00813083#32, 0x00013403#32, 0x01010113#32,
  0x00008067#32]

shrincs_block popRun := symRun {noAlias := true} popCode 0x1b74#64 16

theorem pop_at : CodeAt signImage 0x1b74#64 popCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-! ### Walking the selected path through the search records -/

def iw (i : ℕ) := BitVec.ofNat 64 i
def height (i : ℕ) := if i < 312 then 8 else 7
def leafIx (i : ℕ) := if i < 312 then i else i-156
def buf (i : ℕ) := iw (65536 + 144*i)
def slot (i j : ℕ) := iw (65536 + 144*i + 16*j)
def off (i : ℕ) := iw (124864 + 8*i)
def want (i : ℕ) := iw (16769744 + 8*i)

def nodeAt (s : MachineState) (a : Word) (x : Node) :=
  (s.getMem a).toNat + (s.getMem (a+8#64)).toNat * 2^64 = x.toNat

def src (a : Word) : Prop := 339536 ≤ a.toNat ∧ a.toNat < 11529648

def safeRecords (s u : MachineState) : Prop := ∀ a, src a → u.getMem a = s.getMem a

def record (a : Word) := 3288464#64 + ((a <<< 32 >>> 27) - (a <<< 32 >>> 29))
def unsigned (a : Word) := a <<< 32 >>> 32
def links (a : Word) := 3288464#64 + ((unsigned a <<< 5) - (unsigned a <<< 3)) + 16#64
def checkpoint (i : ℕ) :=
  let x := (1#64 <<< ((iw (height i)).toNat % 64)) + (iw (leafIx i) >>> 1)
  2531704#64 + ((x <<< 7) - (x <<< 4)) + 40#64
def goesLeft (i d : ℕ) :=
  ((iw (leafIx i) >>> ((iw d).toNat % 64)) &&& 1#64) = 0#64

instance (i d : ℕ) : Decidable (goesLeft i d) := by unfold goesLeft;infer_instance

structure Trail where
  atDepth : ℕ → Word
  chosen : ℕ → Word
  other : ℕ → Word
  path : ℕ → Node
  offset : ℕ

def Trail.holds (z : Trail) (i : ℕ) (t : Top) : Prop :=
  ∀ p, HT.leaf p 3 = i →
    topPath p 3 t.pair = ((List.range (height i)).map z.path,z.offset)

/-- The pair at depth d+1 selects the record of the next pair and
the sibling saved at path index d. Only the reached records matter. -/
structure Readable (s : MachineState) (i : ℕ) (z : Trail) : Prop where
  root : z.atDepth (height i) = 11529624
  link : ∀ d, d < height i → 0 < d → z.atDepth d = links (z.chosen d)
  pairs : ∀ d, d < height i →
    let a := z.atDepth (d+1)
    let b := record (z.other d)
    accessValid a 4 = true ∧ accessValid (a+4#64) 4 = true ∧
    src (alignToDword a) ∧ src (alignToDword (a+4#64)) ∧
    accessValid b 8 = true ∧ accessValid (b+8#64) 8 = true ∧
    src b ∧ src (b+8#64) ∧
    ((s.getWord32 a).signExtend 64, (s.getWord32 (a+4#64)).signExtend 64) =
      (if goesLeft i (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d)) ∧
    nodeAt s b (z.path d)
  last : accessValid (checkpoint i) 8 = true ∧ src (checkpoint i) ∧
    (unsigned (z.chosen 0) - s.getMem (checkpoint i)).toNat = z.offset

theorem Readable.keep {s u : MachineState} {i : ℕ} {z : Trail}
    (h : Readable s i z) (hm : safeRecords s u) : Readable u i z := by
  refine ⟨h.root,h.link,?_,?_⟩
  · intro d hd
    obtain ⟨av,bv,aa,bb,nv,mv,nn,mm,eq,e⟩ := h.pairs d hd
    refine ⟨av,bv,aa,bb,nv,mv,nn,mm,?_,?_⟩
    · unfold MachineState.getWord32
      rw [hm _ aa,hm _ bb];exact eq
    · rw [nodeAt,hm _ nn,hm _ mm];exact e
  · refine ⟨h.last.1,h.last.2.1,?_⟩
    rw [hm _ h.last.2.1];exact h.last.2.2

theorem height_bd (i : ℕ) : 0 < height i ∧ height i ≤ 8 := by
  unfold height;split <;> decide

theorem slot_nat {i d : ℕ} (hi : i < 412) (hd : d < height i) :
    (slot i d).toNat = 65536 + 144*i + 16*d ∧
    (slot i d + 8#64).toNat = 65536 + 144*i + 16*d + 8 := by
  have := height_bd i
  rw [slot,iw,BitVec.toNat_add,BitVec.toNat_ofNat,show (8#64).toNat = 8 by rfl]
  omega

theorem slot_valid {i d : ℕ} (hi : i < 412) (hd : d < height i) :
    accessValid (slot i d) 8 = true ∧ accessValid (slot i d + 8#64) 8 = true := by
  have := height_bd i
  obtain ⟨ha,hb⟩ := slot_nat hi hd
  constructor <;> apply accessValid_of_nat <;> try unfold MEMORY_BYTES
  all_goals omega

theorem prev_slot (i d : ℕ) : slot i (d+1) + (-16#64) = slot i d := by
  rw [slot,slot,iw,iw,Nat.mul_succ,← Nat.add_assoc,← bv_ofNat_add]
  rw [add_assoc,show BitVec.ofNat 64 16 + -16#64 = 0 by rfl,add_zero]

def choiceRegs : List Reg := [.x15,.x16,.x17]

theorem lw {s : MachineState} {r a : Reg} {w : Word}
    (hf : fetch signImage s = some (.base (.LW r a 0)))
    (hr : s.getReg a = w) (hv : accessValid w 4 = true) :
    Steps signImage s 1 1 ((s.setReg r ((s.getWord32 w).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LW r a 0)) =
      some ((s.setReg r ((s.getWord32 w).signExtend 64)).setPC (s.pc + 4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hr,
      show signExtend12 0 = (0 : Word) by rfl,add_zero,hv]
    rfl
  exact Steps.step hf hs (Steps.refl _)

theorem load_at : CodeAt signImage 0x1afc#64 [0x00082883#32,0x0007a803#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem load_pair {s : MachineState} {i d : ℕ} {z : Trail}
    (hd : d < height i) (h : Readable s i z)
    (hp : s.pc = 0x1afc)
    (h15 : s.getReg .x15 = z.atDepth (d+1))
    (h16 : s.getReg .x16 = z.atDepth (d+1) + 4#64) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = 0x1b04 ∧
      (u.getReg .x16,u.getReg .x17) =
      (if goesLeft i (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d)) ∧
      RegsPreserved choiceRegs s u ∧ u.mem = s.mem := by
  obtain ⟨av,bv,_,_,_,_,_,_,he,_⟩ := h.pairs d hd
  have hf : fetch signImage s = some (.base (.LW .x17 .x16 0)) :=
    CodeAt.fetch_at load_at 0 0x00082883#32 rfl s hp
  have hv := lw hf h16 bv
  let v := (s.setReg .x17 ((s.getWord32 (z.atDepth (d+1)+4#64)).signExtend 64)).setPC (s.pc+4#64)
  have pv : v.pc = 0x1b00 := by change s.pc + 4#64 = _;rw [hp];rfl
  have hg : fetch signImage v = some (.base (.LW .x16 .x15 0)) :=
    CodeAt.fetch_at load_at 1 0x0007a803#32 rfl v pv
  have hw := lw hg (show v.getReg .x15 = _ from h15) av
  let w := (v.setReg .x16 ((v.getWord32 (z.atDepth (d+1))).signExtend 64)).setPC (v.pc+4#64)
  have pw : w.pc = 0x1b04 := by change v.pc + 4#64 = _;rw [pv];rfl
  refine ⟨w,hv.trans hw,pw,he,?_,rfl⟩
  intro a ha
  have e : a ≠ .x16 ∧ a ≠ .x17 := by simp [choiceRegs] at ha;tauto
  simp only [w,v,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ _ _ _ e.1.symm,
    MachineState.getReg_setReg_ne _ _ _ _ e.2.symm]


theorem order_pair {x : MachineState} {i d : ℕ} {z : Trail}
    (px : x.pc = if goesLeft i (d+1) then 0x1b18 else 0x1b10)
    (eq : (x.getReg .x16,x.getReg .x17) =
      (if goesLeft i (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d))) :
    ∃ u, Steps signImage x 2 2 u ∧ u.pc = 0x1b20 ∧
      u.getReg .x15 = z.chosen d ∧ u.getReg .x16 = z.other d ∧
      RegsPreserved choiceRegs x u ∧ u.mem = x.mem := by
  split at px
  · rename_i hl
    rw [if_pos hl,Prod.mk.injEq] at eq
    have hu := symRun_sound leftRun left_at x px (by trivial)
    exact ⟨_,hu,rfl,eq.1,eq.2,SymState.regsPreserved rfl x _,rfl⟩
  · rename_i hl
    rw [if_neg hl,Prod.mk.injEq] at eq
    have hu := symRun_sound rightRun right_at x px (by trivial)
    exact ⟨_,hu,rfl,eq.2,eq.1,SymState.regsPreserved rfl x _,rfl⟩

theorem pick_pair {s : MachineState} {i d : ℕ} {z : Trail}
    (hd : d < height i) (h : Readable s i z)
    (hp : s.pc = 0x1afc) (h10 : s.getReg .x10 = iw (leafIx i))
    (h14 : s.getReg .x14 = iw (d+1))
    (h15 : s.getReg .x15 = z.atDepth (d+1))
    (h16 : s.getReg .x16 = z.atDepth (d+1) + 4#64) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x1b20 ∧
      u.getReg .x15 = z.chosen d ∧ u.getReg .x16 = z.other d ∧
      RegsPreserved choiceRegs s u ∧ u.mem = s.mem := by
  obtain ⟨w,hw,pw,he,rw',mw⟩ := load_pair hd h hp h15 h16
  have hx := symRun_sound pickRun pick_at w pw (by trivial)
  let x := pickRun.res.toState w
  have px : x.pc = if goesLeft i (d+1) then 0x1b18 else 0x1b10 := by
    have e10 := (rw' _ (by decide)).trans h10
    have e14 := (rw' _ (by decide)).trans h14
    simp only [x,Result.toState,SymState.toState_pc,pickRun.res,E.eval,BinOp.eval,CmpOp.eval,
      beq_iff_eq,e10,e14,goesLeft]
    split <;> rfl
  have eq : (x.getReg .x16,x.getReg .x17) =
      (if goesLeft i (d+1) then (z.chosen d,z.other d) else (z.other d,z.chosen d)) := he
  have rx : RegsPreserved choiceRegs w x := SymState.regsPreserved rfl w _
  have reg : RegsPreserved choiceRegs s x := rw'.trans rx (fun _ e => e) (fun _ e => e)
  obtain ⟨u,hu,pu,a,b,ru,mu⟩ := order_pair px eq
  exact ⟨u,(hw.trans hx).trans hu,pu,a,b,
    reg.trans ru (fun _ e => e) (fun _ e => e),mu.trans mw⟩

def store2 (s : MachineState) (a b p : Word) :=
  if p = a then s.getMem b else if p = a+8#64 then s.getMem (b+8#64) else s.getMem p

def walkRegs : List Reg := [.x12,.x14,.x15,.x16,.x17]

theorem save_pair {s : MachineState} {i d : ℕ} {z : Trail}
    (hi : i < 412) (hd : d < height i) (h : Readable s i z)
    (hp : s.pc = 0x1b20) (h12 : s.getReg .x12 = slot i d)
    (h13 : s.getReg .x13 = 3288464#64) (h14 : s.getReg .x14 = iw (d+1))
    (h15 : s.getReg .x15 = z.chosen d) (h16 : s.getReg .x16 = z.other d) :
    ∃ u, Steps signImage s 13 13 u ∧ u.pc = (if d = 0 then 0x1b74 else 0x1b54) ∧
      u.getReg .x15 = unsigned (z.chosen d) ∧ u.getReg .x14 = iw d ∧
      u.getReg .x12 = slot i d ∧ RegsPreserved walkRegs s u ∧
      ∀ p, u.getMem p = store2 s (slot i d) (record (z.other d)) p := by
  obtain ⟨_,_,_,_,av,bv,_⟩ := h.pairs d hd
  obtain ⟨cv,dv⟩ := slot_valid hi hd
  have ho : saveRun.res.obligs s := by
    simp only [Result.obligs,saveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h12,h13,h16,BitVec.add_zero]
    exact ⟨cv,dv,av,bv⟩
  have he : iw (d+1) + 0xffffffffffffffff#64 = iw d := by
    unfold iw
    rw [← bv_ofNat_add,add_assoc,show BitVec.ofNat 64 1 + 0xffffffffffffffff#64 = 0 by rfl,add_zero]
  have hz : iw d = 0#64 ↔ d = 0 := by
    have := height_bd i
    rw [BitVec.toNat_eq,iw,BitVec.toNat_ofNat,show (0#64).toNat = 0 from rfl];omega
  have hu := symRun_sound saveRun save_at s hp ho
  refine ⟨_,hu,?_,?_,?_,h12,SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.toState,SymState.toState_pc,saveRun.res,E.eval,BinOp.eval,CmpOp.eval,
      h14,he,beq_iff_eq,hz]
    split <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,saveRun.res,RegFile.get,E.eval,
      BinOp.eval,h15]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,saveRun.res,RegFile.get,E.eval,
      BinOp.eval,h14,he]
  · intro p
    simp only [Result.toState,SymState.toState_getMem,saveRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,h12,h13,h16,BitVec.add_zero]
    rfl

theorem step_down {s : MachineState} {i d : ℕ} {z : Trail}
    (hd : d+1 < height i) (h : Readable s i z)
    (hp : s.pc = 0x1b54) (h12 : s.getReg .x12 = slot i (d+1))
    (h13 : s.getReg .x13 = 3288464#64) (h15 : s.getReg .x15 = unsigned (z.chosen (d+1))) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x1afc ∧ u.getReg .x12 = slot i d ∧
      u.getReg .x15 = z.atDepth (d+1) ∧ u.getReg .x16 = z.atDepth (d+1) + 4#64 ∧
      u.getReg .x14 = s.getReg .x14 ∧ RegsPreserved walkRegs s u ∧ u.mem = s.mem := by
  have hu := symRun_sound downRun down_at s hp (by trivial)
  refine ⟨_,hu,rfl,?_,?_,?_,rfl,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [Result.toState,SymState.toState_getReg,downRun.res,RegFile.get,E.eval,
      BinOp.eval,h12]
    exact prev_slot _ _
  · rw [h.link _ hd (by omega)]
    simp only [Result.toState,SymState.toState_getReg,downRun.res,RegFile.get,E.eval,
      BinOp.eval,h15,h13]
    rfl
  · rw [h.link _ hd (by omega),links,add_assoc _ 16#64 4#64]
    simp only [Result.toState,SymState.toState_getReg,downRun.res,RegFile.get,E.eval,
      BinOp.eval,h15,h13]
    rfl

def slots (s u : MachineState) (i n : ℕ) : Prop :=
  ∀ p : Word, p.toNat < 65536 + 144*i ∨ 65536 + 144*i + 16*n ≤ p.toNat →
    u.getMem p = s.getMem p

theorem slots.safe {s u : MachineState} {i n : ℕ} (h : slots s u i n)
    (hi : i < 412) (hn : n ≤ 8) : safeRecords s u := by
  intro p hp;exact h p (by have := hp.1;omega)

theorem walk {i : ℕ} {z : Trail} (hi : i < 412) (d : ℕ) (hd : d < height i)
    {s : MachineState} (h : Readable s i z)
    (hp : s.pc = 0x1afc) (h10 : s.getReg .x10 = iw (leafIx i))
    (h12 : s.getReg .x12 = slot i d) (h13 : s.getReg .x13 = 3288464#64)
    (h14 : s.getReg .x14 = iw (d+1)) (h15 : s.getReg .x15 = z.atDepth (d+1))
    (h16 : s.getReg .x16 = z.atDepth (d+1) + 4#64) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 28*d + 20 ∧ u.pc = 0x1b74 ∧
      u.getReg .x15 = unsigned (z.chosen 0) ∧ RegsPreserved walkRegs s u ∧
      slots s u i (d+1) ∧ ∀ j, j ≤ d → nodeAt u (slot i j) (z.path j) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    obtain ⟨v,hv,pv,c,o,rv,mv⟩ := pick_pair hd h hp h10 h14 h15 h16
    have hh := h.keep (u := v) (fun p _ => congrFun mv p)
    obtain ⟨w,hw,pw,cw,ew,aw,rw',mw⟩ := save_pair hi hd hh pv
      ((rv _ (by decide)).trans h12) ((rv _ (by decide)).trans h13)
      ((rv _ (by decide)).trans h14) c o
    have reg : RegsPreserved walkRegs s w :=
      rv.trans rw' (by simp [choiceRegs,walkRegs]) (fun _ x => x)
    obtain ⟨ha,hb⟩ := slot_nat hi hd
    have changed : slots s w i (d+1) := by
      intro p ph
      have na : p ≠ slot i d := by rw [ne_eq,BitVec.toNat_eq,ha];omega
      have nb : p ≠ slot i d + 8#64 := by rw [ne_eq,BitVec.toNat_eq,hb];omega
      rw [mw,store2,if_neg na,if_neg nb];exact congrFun mv p
    have fresh : nodeAt w (slot i d) (z.path d) := by
      have ne : slot i d + 8#64 ≠ slot i d := by rw [ne_eq,BitVec.toNat_eq,ha,hb];omega
      rw [nodeAt,mw,mw,store2,if_pos rfl,store2,if_neg ne,if_pos rfl]
      exact (hh.pairs d hd).2.2.2.2.2.2.2.2.2
    cases d with
    | zero =>
      refine ⟨_,_,hv.trans hw,by decide,pw,cw,reg,changed,?_⟩
      intro j hj
      rw [show j = 0 by omega]
      exact fresh
    | succ d =>
      have h' := h.keep (changed.safe hi (by have := height_bd i;omega))
      have a13 := (reg _ (by decide)).trans h13
      obtain ⟨x,hx,px,ax,lx,bx,ex,rx,mx⟩ := step_down hd h' pw aw a13 cw
      have total : RegsPreserved walkRegs s x :=
        reg.trans rx (fun _ e => e) (fun _ e => e)
      have h'' := h'.keep (u := x) (fun p _ => congrFun mx p)
      obtain ⟨u,k,hu,hk,pu,cu,ru,mu,done⟩ := ih d (by omega) (by omega) h'' px
        ((total _ (by decide)).trans h10) ax ((total _ (by decide)).trans h13)
        (ex.trans ew) lx bx
      refine ⟨_,_,((hv.trans hw).trans hx).trans hu,by omega,pu,cu,
        total.trans ru (fun _ e => e) (fun _ e => e),?_,?_⟩
      · intro p ph
        exact (mu p (by omega)).trans ((congrFun mx p).trans (changed p ph))
      · intro j hj
        by_cases le : j ≤ d
        · exact done j le
        rw [show j = d+1 by omega,nodeAt,mu _ (by omega),mu _ (by omega),
          show x.getMem = w.getMem from mx]
        exact fresh

def temp : List Reg := .x2 :: .x8 :: clobber

theorem next_pc {s : MachineState} {i : ℕ} (hp : s.pc = 0x1ac4)
    (h11 : s.getReg .x11 = iw (height i)) :
    ∃ v, Steps signImage s 1 1 v ∧ v.pc = 0x1ac8 ∧ RegsPreserved [] s v ∧ v.mem = s.mem := by
  have hv := symRun_sound headRun head_at s hp (by trivial)
  let v := headRun.res.toState s
  have pv : v.pc = 0x1ac8 := by
    simp only [v,Result.toState,SymState.toState_pc,headRun.res,E.eval,CmpOp.eval,
      h11,beq_iff_eq,height]
    split <;> rfl
  exact ⟨v,hv,pv,SymState.regsPreserved rfl s _,rfl⟩

theorem buf_end {i d : ℕ} (hd : height i = d+1) :
    (iw (height i) <<< ((4#64).toNat % 64)) + buf i + 0xfffffffffffffff0#64 =
      slot i d := by
    have eq : iw (height i) <<< ((4#64).toNat % 64) = iw (16*(height i)) := by
      unfold height;split <;> rfl
    rw [eq,add_comm (iw _),buf,iw,iw,bv_ofNat_add,hd]
    exact prev_slot _ _

theorem push_mem (v : MachineState) (hs : v.getReg .x2 = 16769472)
    (hf : v.getReg .x8 = 16773152) (hr : v.getReg .x1 = 0x1184) (p : Word) :
    (pushRun.res.toState v).getMem p =
      if p = 16769456 then 16773152 else if p = 16769464 then 0x1184 else v.getMem p := by
  simp only [Result.toState,SymState.toState_getMem,pushRun.res,memEval,Addr.eval,E.eval,
    hs,hf,hr]
  rfl

theorem push_path {s : MachineState} {i d : ℕ} (hd : height i = d+1)
    (hp : s.pc = 0x1ac4) (hs : s.getReg .x2 = 16769472)
    (hf : s.getReg .x8 = 16773152) (hr : s.getReg .x1 = 0x1184)
    (h11 : s.getReg .x11 = iw (height i)) (h12 : s.getReg .x12 = buf i) :
    ∃ u, Steps signImage s 14 14 u ∧ u.pc = 0x1afc ∧ u.getReg .x2 = 16769456 ∧
      u.getReg .x12 = slot i d ∧ u.getReg .x13 = 3288464#64 ∧
      u.getReg .x14 = iw (d+1) ∧ u.getReg .x15 = 11529624 ∧
      u.getReg .x16 = 11529624 + 4#64 ∧ u.getMem 16769456 = 16773152 ∧
      u.getMem 16769464 = 0x1184 ∧ RegsPreserved (.x2::.x8::.x13::walkRegs) s u ∧
      scratch s u := by
  obtain ⟨v,hv,pv,rv,mv⟩ := next_pc hp h11
  have hs' : v.getReg .x2 = _ := (rv _ (by decide)).trans hs
  have hf' : v.getReg .x8 = _ := (rv _ (by decide)).trans hf
  have hr' : v.getReg .x1 = _ := (rv _ (by decide)).trans hr
  have ho : pushRun.res.obligs v := by
    simp only [Result.obligs,pushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs']
    decide
  have hu := symRun_sound pushRun push_at v pv ho
  have mm := push_mem v hs' hf' hr'
  refine ⟨_,hv.trans hu,rfl,?_,?_,rfl,((rv _ (by decide)).trans h11).trans (congrArg iw hd),rfl,rfl,?_,?_,?_,?_⟩
  · simp only [Result.toState,SymState.toState_getReg,pushRun.res,RegFile.get,E.eval,
      BinOp.eval,hs']
    rfl
  · have e11 : v.getReg .x11 = _ := (rv _ (by decide)).trans h11
    have e12 : v.getReg .x12 = _ := (rv _ (by decide)).trans h12
    simp only [Result.toState,SymState.toState_getReg,pushRun.res,RegFile.get,E.eval,
      BinOp.eval,e11,e12]
    exact buf_end hd
  · rw [mm];rfl
  · rw [mm];rfl
  · exact rv.trans (SymState.regsPreserved (clob := .x2::.x8::.x13::walkRegs) rfl v _)
      (by simp) (fun _ e => e)
  · intro p ph
    have hw : p.toNat < 16769456 ∨ 16769472 ≤ p.toNat := ph (16769456,16769472) (by simp)
    rw [mm,if_neg (by intro e;rw [e] at hw;revert hw;decide),
      if_neg (by intro e;rw [e] at hw;revert hw;decide)]
    exact congrFun mv p

theorem checkpoint_eq (i : ℕ) :
    checkpoint i =
      let x := (1#64 <<< ((iw (height i)).toNat % 64)) + (iw (leafIx i) >>> 1)
      ((x <<< 7) - (x <<< 4)) + 2531744#64 := by
  dsimp only [checkpoint]
  rw [add_comm 2531704#64,add_assoc]
  rfl

theorem pop_path {s : MachineState} {i : ℕ} {z : Trail} (h : Readable s i z)
    (hp : s.pc = 0x1b74) (hs : s.getReg .x2 = 16769456)
    (h10 : s.getReg .x10 = iw (leafIx i)) (h11 : s.getReg .x11 = iw (height i))
    (h15 : s.getReg .x15 = unsigned (z.chosen 0))
    (hf : s.getMem 16769456 = 16773152) (hr : s.getMem 16769464 = 0x1184) :
    ∃ u, Steps signImage s 16 16 u ∧ u.pc = 0x1184 ∧
      u.getReg .x2 = 16769472 ∧ u.getReg .x8 = 16773152 ∧
      (u.getReg .x10).toNat = z.offset ∧ RegsPreserved temp s u ∧ u.mem = s.mem := by
  have ho : popRun.res.obligs s := by
    simp only [Result.obligs,popRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,hs,h10,h11]
    refine ⟨by decide,by decide,?_⟩
    have he := h.last.1
    rw [checkpoint_eq] at he
    exact he
  have hu := symRun_sound popRun pop_at s hp ho
  refine ⟨_,hu,?_,?_,?_,?_,SymState.regsPreserved rfl s _,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,popRun.res,E.eval,BinOp.eval,hs]
    change s.getMem 16769464 &&& _ = _
    rw [hr];rfl
  · simp only [Result.toState,SymState.toState_getReg,popRun.res,RegFile.get,E.eval,
      BinOp.eval,hs]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,popRun.res,RegFile.get,E.eval,hs]
    exact hf
  · simp only [Result.toState,SymState.toState_getReg,popRun.res,RegFile.get,E.eval,
      BinOp.eval,h10,h11,h15]
    have he := h.last.2.2
    rw [checkpoint_eq] at he
    exact he

def pathWrites (i : ℕ) (s u : MachineState) : Prop :=
  MemEqOutside [(16769456,16769472),(65536+144*i,65536+144*(i+1))] s u

theorem extract {s : MachineState} {i : ℕ} {z : Trail}
    (hi : i < 412) (h : Readable s i z)
    (hp : s.pc = 0x1ac4) (hs : s.getReg .x2 = 16769472)
    (hf : s.getReg .x8 = 16773152) (hr : s.getReg .x1 = 0x1184)
    (h10 : s.getReg .x10 = iw (leafIx i))
    (h11 : s.getReg .x11 = iw (height i)) (h12 : s.getReg .x12 = buf i) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 246 ∧ u.pc = 0x1184 ∧
      (u.getReg .x10).toNat = z.offset ∧ RegsPreserved clobber s u ∧
      pathWrites i s u ∧ ∀ j, j < height i → nodeAt u (slot i j) (z.path j) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (height_bd i).1.ne'
  obtain ⟨v,hv,pv,sv,a,b,c,e,f,g,l,rv,mv⟩ := push_path hd hp hs hf hr h11 h12
  have h' := h.keep (u := v) (by
    intro p hh
    exact mv p (by have := hh.2;simp;omega))
  have hv10 := (rv _ (by decide)).trans h10
  have hv11 := (rv _ (by decide)).trans h11
  have root := hd ▸ h.root
  obtain ⟨w,k,hw,hk,pw,cw,rw',mw,done⟩ := walk hi d (by omega) h' pv hv10 a b c
    (e.trans root.symm) (by rw [root];exact f)
  have hn := (height_bd i).2
  have h'' := h'.keep (mw.safe hi (by omega))
  obtain ⟨u,hu,pu,su,fu,ou,ru,mu⟩ := pop_path h'' pw ((rw' _ (by decide)).trans sv)
    ((rw' _ (by decide)).trans hv10) ((rw' _ (by decide)).trans hv11) cw
    ((mw _ (by change (16769456:Word).toNat < _ ∨ _ ≤ 16769456;omega)).trans g)
    ((mw _ (by change (16769464:Word).toNat < _ ∨ _ ≤ 16769464;omega)).trans l)
  have reg : RegsPreserved temp s w := rv.trans rw'
    (by simp [temp,walkRegs,clobber]) (by simp [temp,walkRegs,clobber])
  refine ⟨_,_,(hv.trans hw).trans hu,by omega,pu,ou,?_,?_,?_⟩
  · intro a ha
    by_cases h2 : a = .x2
    · subst a;exact su.trans hs.symm
    by_cases h8 : a = .x8
    · subst a;exact fu.trans hf.symm
    exact (reg.trans ru (fun _ x => x) (fun _ x => x)) a (by simp [temp,h2,h8,ha])
  · intro p ph
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ph
    exact (congrFun mu p).trans ((mw p (by omega)).trans (mv p (by simp [ph.1])))
  · intro j hj
    rw [nodeAt,show u.getMem = w.getMem from mu]
    exact done j (by omega)

def branchCode : List (BitVec 32) := [
  0x66050c63#32]

shrincs_block branchRun := symRun {noAlias := true} branchCode 0x10e0#64 1

theorem branch_at : CodeAt signImage 0x10e0#64 branchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def prefixCallCode : List (BitVec 32) := [
  0x80040993#32, 0x9e898993#32, 0x00000097#32, 0x73c080e7#32]

shrincs_block prefixCallRun := symRun {noAlias := true} prefixCallCode 0x10e4#64 4

theorem prefixCall_at : CodeAt signImage 0x10e4#64 prefixCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def startCode : List (BitVec 32) := [
  0x00000a13#32, 0x80040a93#32, 0xab0a8a93#32, 0x0001eb37#32, 0x7c0b0b13#32,
  0x000104b7#32, 0x00048493#32, 0x13700b93#32, 0x00026537#32, 0x9905091b#32,
  0x19c00c13#32, 0x0440006f#32]

shrincs_block startRun := symRun {noAlias := true} startCode 0x10f4#64 12

theorem start_at : CodeAt signImage 0x10f4#64 startCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def reduceCode : List (BitVec 32) := [
  0x00a48533#32, 0x00853583#32, 0x00053503#32, 0x02d59613#32, 0x01355513#32,
  0x00c56533#32, 0x0135d593#32, 0x00090613#32, 0x00001097#32, 0xa78080e7#32]

shrincs_block reduceRun := symRun {noAlias := true} reduceCode 0x1124#64 10

theorem reduce_at : CodeAt signImage 0x1124#64 reduceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def advanceCode : List (BitVec 32) := [
  0x00aab023#32, 0x001a0a13#32, 0x008a8a93#32, 0x008b0b13#32, 0x09048493#32,
  0x038a0c63#32]

shrincs_block advanceRun := symRun {noAlias := true} advanceCode 0x114c#64 6

theorem advance_at : CodeAt signImage 0x114c#64 advanceCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def selectCode : List (BitVec 32) := [
  0x138a3593#32, 0xfff58513#32, 0xf6457513#32, 0x01450533#32, 0x00758593#32,
  0x00048613#32, 0x00001097#32, 0x948080e7#32]

shrincs_block selectRun := symRun {noAlias := true} selectCode 0x1164#64 8

theorem select_at : CodeAt signImage 0x1164#64 selectCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def storeOffsetCode : List (BitVec 32) := [
  0x00ab3023#32, 0x06000513#32, 0xf94bece3#32]

shrincs_block storeOffsetRun := symRun {noAlias := true} storeOffsetCode 0x1184#64 3

theorem storeOffset_at : CodeAt signImage 0x1184#64 storeOffsetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def deeperCode : List (BitVec 32) := [
  0x07000513#32, 0xf91ff06f#32]

shrincs_block deeperRun := symRun {noAlias := true} deeperCode 0x1190#64 2

theorem deeper_at : CodeAt signImage 0x1190#64 deeperCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure Posn (i : ℕ) (s : MachineState) : Prop where
  sp : s.getReg .x2 = 16769472
  fp : s.getReg .x8 = 16773152
  base : s.getReg .x19 = 16769544
  ix : s.getReg .x20 = iw i
  dest : s.getReg .x21 = want i
  dest2 : s.getReg .x22 = off i
  path : s.getReg .x9 = buf i
  mod : s.getReg .x18 = 154000
  threshold : s.getReg .x23 = 311
  stop : s.getReg .x24 = 412

theorem Posn.keep {i : ℕ} {s u : MachineState} (h : Posn i s) (r : RegsPreserved clobber s u) :
    Posn i u :=
  ⟨(r _ (by decide)).trans h.sp,(r _ (by decide)).trans h.fp,(r _ (by decide)).trans h.base,
    (r _ (by decide)).trans h.ix,(r _ (by decide)).trans h.dest,(r _ (by decide)).trans h.dest2,
    (r _ (by decide)).trans h.path,(r _ (by decide)).trans h.mod,
    (r _ (by decide)).trans h.threshold,(r _ (by decide)).trans h.stop⟩

theorem to_prefix {s : MachineState} (hp : s.pc = 0x10e0) (ha : s.getReg .x10 ≠ 0)
    (hf : s.getReg .x8 = 16773152) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = 0x1828 ∧ u.getReg .x1 = 0x10f4 ∧
      u.getReg .x2 = s.getReg .x2 ∧ u.getReg .x8 = 16773152 ∧
      u.getReg .x19 = 16769544 ∧ u.mem = s.mem := by
  have hv := symRun_sound branchRun branch_at s hp (by trivial)
  let v := branchRun.res.toState s
  have pv : v.pc = 0x10e4 := by
    simp only [v,Result.toState,SymState.toState_pc,branchRun.res,E.eval,CmpOp.eval,
      beq_iff_eq,show 0#64 = (0:Word) from rfl,ha,↓reduceIte]
    rfl
  have hu := symRun_sound prefixCallRun prefixCall_at v pv (by trivial)
  refine ⟨_,hv.trans hu,rfl,rfl,rfl,hf,?_,rfl⟩
  have hv8 : v.getReg .x8 = _ := hf
  simp only [Result.toState,SymState.toState_getReg,prefixCallRun.res,RegFile.get,E.eval,
    BinOp.eval,hv8]
  rfl

theorem to_rows {s : MachineState} (hp : s.pc = 0x10f4)
    (hs : s.getReg .x2 = 16769472) (hf : s.getReg .x8 = 16773152)
    (hb : s.getReg .x19 = 16769544) :
    ∃ u, Steps signImage s 12 12 u ∧ u.pc = 0x1164 ∧ Posn 0 u ∧ u.mem = s.mem := by
  have hu := symRun_sound startRun start_at s hp (by trivial)
  refine ⟨_,hu,rfl,⟨hs,hf,hb,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  simp only [Result.toState,SymState.toState_getReg,startRun.res,RegFile.get,E.eval,
    BinOp.eval,hf]
  rfl

theorem select_path {i : ℕ} {s : MachineState} (hi : i < 412)
    (h : Posn i s) (hp : s.pc = 0x1164) :
    ∃ u, Steps signImage s 8 8 u ∧ u.pc = 0x1ac4 ∧ u.getReg .x1 = 0x1184 ∧
      u.getReg .x10 = iw (leafIx i) ∧ u.getReg .x11 = iw (height i) ∧
      u.getReg .x12 = buf i ∧ Posn i u ∧ u.mem = s.mem := by
  have hu := symRun_sound selectRun select_at s hp (by trivial)
  refine ⟨_,hu,rfl,rfl,?_,?_,h.path,h.keep (SymState.regsPreserved rfl s _),rfl⟩
  all_goals
    simp only [Result.toState,SymState.toState_getReg,selectRun.res,RegFile.get,E.eval,
      BinOp.eval,h.ix,BitVec.ult_iff_toNat_lt,show (iw i).toNat = i by
        rw [iw,BitVec.toNat_ofNat];omega,show (312#64).toNat = 312 by rfl]
  · rw [leafIx]
    split
    · change 0#64 + iw i = _
      rw [BitVec.zero_add]
    · change 0xffffffffffffff64#64 + iw i = iw (i-156)
      rw [BitVec.toNat_eq,BitVec.toNat_add,iw,iw,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
  · rw [height]
    split <;> rfl

theorem off_nat {i : ℕ} (hi : i < 412) : (off i).toNat = 124864 + 8*i := by
  rw [off,iw,BitVec.toNat_ofNat];omega

theorem want_nat {i : ℕ} (hi : i < 412) : (want i).toNat = 16769744 + 8*i := by
  rw [want,iw,BitVec.toNat_ofNat];omega

theorem save_offset {s : MachineState} {i : ℕ} (hi : i < 412)
    (h : Posn i s) (hp : s.pc = 0x1184) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 5 ∧ u.pc = 0x1124 ∧
      u.getReg .x10 = iw (16*(height i-1)) ∧ Posn i u ∧
      ∀ p, u.getMem p = if p = off i then s.getReg .x10 else s.getMem p := by
  have ho : storeOffsetRun.res.obligs s := by
    simp only [Result.obligs,storeOffsetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.dest2,BitVec.add_zero]
    apply accessValid_of_nat <;> rw [off_nat hi] <;> simp [MEMORY_BYTES] ;omega
  have hv := symRun_sound storeOffsetRun storeOffset_at s hp ho
  let v := storeOffsetRun.res.toState s
  have cv : Posn i v := h.keep (SymState.regsPreserved rfl s _)
  have pv : v.pc = if i < 312 then 0x1190 else 0x1124 := by
    simp only [v,Result.toState,SymState.toState_pc,storeOffsetRun.res,E.eval,CmpOp.eval,
      h.threshold,h.ix,BitVec.ult_iff_toNat_lt,show (iw i).toNat = i by
        rw [iw,BitVec.toNat_ofNat];omega,show (311:Word).toNat = 311 by rfl]
    split <;> split <;> first | rfl | omega
  have mv : ∀ p, v.getMem p = if p = off i then s.getReg .x10 else s.getMem p := by
    intro p
    simp only [v,Result.toState,SymState.toState_getMem,storeOffsetRun.res,memEval,
      Addr.eval,E.eval,h.dest2,BitVec.add_zero]
  split at pv
  · rename_i hl
    have hu := symRun_sound deeperRun deeper_at v pv (by trivial)
    exact ⟨_,_,hv.trans hu,by decide,rfl,by rw [height,if_pos hl];rfl,
      cv.keep (SymState.regsPreserved rfl v _),mv⟩
  · rename_i hl
    exact ⟨_,_,hv,by decide,pv,by rw [height,if_neg hl];rfl,cv,mv⟩

theorem reduce_slot {s : MachineState} {i d : ℕ} (hi : i < 412)
    (hd : d < height i) (h : Posn i s) (hp : s.pc = 0x1124)
    (ha : s.getReg .x10 = iw (16*d)) :
    ∃ u, Steps signImage s 10 10 u ∧ u.pc = 0x1bbc ∧ u.getReg .x1 = 0x114c ∧
      u.getReg .x10 = ((s.getMem (slot i d) >>> 19) ||| (s.getMem (slot i d+8#64) <<< 45)) ∧
      u.getReg .x11 = s.getMem (slot i d+8#64) >>> 19 ∧
      u.getReg .x12 = 154000 ∧ Posn i u ∧ u.mem = s.mem := by
  have he : buf i + iw (16*d) = slot i d := by rw [buf,iw,iw,bv_ofNat_add];rfl
  have ho : reduceRun.res.obligs s := by
    simp only [Result.obligs,reduceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,h.path,ha,he,BitVec.add_zero]
    exact slot_valid hi hd
  have hu := symRun_sound reduceRun reduce_at s hp ho
  refine ⟨_,hu,rfl,rfl,?_,?_,h.mod,h.keep (SymState.regsPreserved rfl s _),rfl⟩
  all_goals
    simp only [Result.toState,SymState.toState_getReg,reduceRun.res,RegFile.get,E.eval,
      BinOp.eval,h.path,ha,he]
    rfl

theorem put_target {s : MachineState} {i : ℕ} (hi : i < 412)
    (h : Posn i s) (hp : s.pc = 0x114c) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = (if i+1 = 412 then 0x1198 else 0x1164) ∧
      Posn (i+1) u ∧ ∀ p, u.getMem p = if p = want i then s.getReg .x10 else s.getMem p := by
  have ho : advanceRun.res.obligs s := by
    simp only [Result.obligs,advanceRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.dest,BitVec.add_zero]
    apply accessValid_of_nat <;> rw [want_nat hi] <;> simp [MEMORY_BYTES] ;omega
  have hu := symRun_sound advanceRun advance_at s hp ho
  refine ⟨_,hu,?_,⟨h.sp,h.fp,h.base,?_,?_,?_,?_,h.mod,h.threshold,h.stop⟩,?_⟩
  · have he : iw i + 1#64 = (412 : Word) ↔ i + 1 = 412 := by
      rw [BitVec.toNat_eq,BitVec.toNat_add,iw,BitVec.toNat_ofNat,show
        (1#64).toNat = 1 by rfl,show (412:Word).toNat = 412 by rfl]
      omega
    simp only [Result.toState,SymState.toState_pc,advanceRun.res,E.eval,BinOp.eval,
      CmpOp.eval,beq_iff_eq,h.ix,h.stop,he]
    split <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,advanceRun.res,RegFile.get,E.eval,
      BinOp.eval,h.ix,iw,← bv_ofNat_add]
  · simp only [Result.toState,SymState.toState_getReg,advanceRun.res,RegFile.get,E.eval,
      BinOp.eval,h.dest,want,iw,Nat.mul_succ,← Nat.add_assoc,← bv_ofNat_add]
  · simp only [Result.toState,SymState.toState_getReg,advanceRun.res,RegFile.get,E.eval,
      BinOp.eval,h.dest2,off,iw,Nat.mul_succ,← Nat.add_assoc,← bv_ofNat_add]
  · simp only [Result.toState,SymState.toState_getReg,advanceRun.res,RegFile.get,E.eval,
      BinOp.eval,h.path,buf,iw,Nat.mul_succ,← Nat.add_assoc,← bv_ofNat_add]
  · intro p
    simp only [Result.toState,SymState.toState_getMem,advanceRun.res,memEval,
      Addr.eval,E.eval,h.dest,BitVec.add_zero]

/-! ### The 412 saved authentication paths and target residues -/

structure Saved (s : MachineState) (i : ℕ) (z : Trail) : Prop where
  path : ∀ j, j < height i → nodeAt s (slot i j) (z.path j)
  offset : (s.getMem (off i)).toNat = z.offset

def storedTarget (s : MachineState) (i : ℕ) (z : Trail) : Prop :=
  (s.getMem (want i)).toNat = (topStrip (z.path (height i-1))).2.val

def changedRow (i : ℕ) (s u : MachineState) : Prop :=
  ∀ p : Word, (p.toNat < 65536 + 144*i ∨ 65536 + 144*(i+1) ≤ p.toNat) →
    p.toNat ≠ 124864 + 8*i → p.toNat ≠ 16769744 + 8*i →
    (p.toNat < 16769456 ∨ 16769472 ≤ p.toNat) → u.getMem p = s.getMem p

theorem storedTarget.correct {t : Top} {p : Pos} {s : MachineState} {i : ℕ} {z : Trail}
    (h : storedTarget s i z) (e : z.holds i t) (hp : HT.leaf p 3 = i) :
    (required s (HT.leaf p 3)).toNat = (topTarget t p).val := by
  have hi : i < 412 := hp ▸ (Nat.mod_lt _ (by decide : 0 < N 3) : HT.leaf p 3 < 412)
  have hw : neededAddr (BitVec.ofNat 64 i) = want i := by
    rw [BitVec.toNat_eq,want_nat hi,neededAddr,BitVec.toNat_add,BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    change (16769744 + i % 2^64 * 2^3 % 2^64) % 2^64 = _
    omega
  have last : ((List.range (height i)).map z.path).getLastD 0 = z.path (height i-1) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (height_bd i).1.ne'
    simp [hd,List.range_succ]
  rw [required,hp,hw,topTarget,e p hp]
  dsimp only
  rw [last]
  exact h

theorem save_path {s : MachineState} {i : ℕ} {z : Trail} (hi : i < 412)
    (r : Readable s i z) (h : Posn i s) (hp : s.pc = 0x1164) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 259 ∧ u.pc = 0x1124 ∧ Posn i u ∧
      u.getReg .x10 = iw (16*(height i-1)) ∧ Saved u i z ∧ changedRow i s u ∧
      u.getMem (want i) = s.getMem (want i) := by
  obtain ⟨v,hv,pv,rv,x,y,b,cv,mv⟩ := select_path hi h hp
  have rh := r.keep (u := v) (fun p _ => congrFun mv p)
  obtain ⟨w,k,hw,hk,pw,o,rw',mw,path⟩ := extract hi rh pv cv.sp cv.fp rv x y b
  obtain ⟨u,l,hu,hl,pu,a,cu,mu⟩ := save_offset hi (cv.keep rw') pw
  have bo := off_nat hi
  have bn := want_nat hi
  have hc (p : Word) (hpa : p.toNat < 65536 + 144*i ∨ 65536 + 144*(i+1) ≤ p.toNat)
      (hpo : p.toNat ≠ 124864 + 8*i) (hps : p.toNat < 16769456 ∨ 16769472 ≤ p.toNat) :
      u.getMem p = s.getMem p := by
    rw [mu,if_neg (by rw [BitVec.toNat_eq,bo];exact hpo)]
    exact (mw p (by simp [hpa,hps])).trans (congrFun mv p)
  refine ⟨_,_,(hv.trans hw).trans hu,by omega,pu,cu,a,⟨?_,?_⟩,fun p ha hb _ => hc p ha hb,
    hc _ (by omega) (by omega) (by omega)⟩
  · intro j hj
    obtain ⟨ea,eb⟩ := slot_nat hi hj
    have := height_bd i
    rw [nodeAt,mu,mu,if_neg (by rw [BitVec.toNat_eq,ea,bo];omega),
      if_neg (by rw [BitVec.toNat_eq,eb,bo];omega)]
    exact path j hj
  · rw [mu,if_pos rfl,o]

theorem one_row {s : MachineState} {i : ℕ} {z : Trail} (hi : i < 412)
    (r : Readable s i z) (h : Posn i s) (hp : s.pc = 0x1164) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ 311 ∧ c ≤ 311 ∧
      u.pc = (if i+1 = 412 then 0x1198 else 0x1164) ∧ Posn (i+1) u ∧
      Saved u i z ∧ storedTarget u i z ∧ changedRow i s u := by
  obtain ⟨v,k,hv,hk,pv,cv,a,sav,old,_⟩ := save_path hi r h hp
  have hd : height i-1 < height i := by have := height_bd i;omega
  obtain ⟨w,hw,pw,lr,x,y,d,cw,mw⟩ := reduce_slot hi hd cv pv a
  obtain ⟨u,hu,pu,rem,ru,mu⟩ := residue_steps w pw cw.sp lr
  obtain ⟨q,hq,pq,cq,mq⟩ := put_target hi (cw.keep ru) pu
  have bn := want_nat hi
  have hc (p : Word) (ha : p.toNat ≠ 16769744 + 8*i)
      (hb : p.toNat < 16769456 ∨ 16769472 ≤ p.toNat) : q.getMem p = v.getMem p := by
    rw [mq,if_neg (by rw [BitVec.toNat_eq,bn];exact ha)]
    exact (mu p (by simp [hb])).trans (congrFun mw p)
  refine ⟨_,_,_,((hv.trans hw).trans hu).trans hq,by omega,by omega,pq,cq,⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    obtain ⟨ea,eb⟩ := slot_nat hi hj
    have := height_bd i
    rw [nodeAt,hc _ (by omega) (by omega),hc _ (by omega) (by omega)]
    exact sav.path j hj
  · have := off_nat hi
    rw [hc _ (by omega) (by omega)]
    exact sav.offset
  · have hx := sav.path _ hd
    unfold nodeAt at hx
    rw [storedTarget,mq,if_pos rfl,rem,x,y,d,payload,hx]
    rfl
  · intro p ha hb hn hs
    exact (hc p hn hs).trans (old p ha hb hn hs)

def rowsChanged (s u : MachineState) : Prop :=
  MemEqOutside [(65536,128160),(16769456,16769472),(16769744,16773040)] s u

theorem changedRow.rows {i : ℕ} {s u : MachineState} (h : changedRow i s u)
    (hi : i < 412) : rowsChanged s u := by
  intro p ph
  simp at ph
  exact h p (by omega) (by omega) (by omega) (by omega)

theorem changedRow.before {i j : ℕ} {s u : MachineState} {z : Trail} (h : changedRow i s u)
    (hi : i < 412) (hj : j < i) (hs : Saved s j z) (ht : storedTarget s j z) :
    Saved u j z ∧ storedTarget u j z := by
  have hj' := hj.trans hi
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k hk
    obtain ⟨ha,hb⟩ := slot_nat hj' hk
    have := height_bd j
    rw [nodeAt,h _ (by omega) (by omega) (by omega) (by omega),
      h _ (by omega) (by omega) (by omega) (by omega)]
    exact hs.path k hk
  · have := off_nat hj'
    rw [h _ (by omega) (by omega) (by omega) (by omega)];exact hs.offset
  · have := want_nat hj'
    rw [storedTarget,h _ (by omega) (by omega) (by omega) (by omega)];exact ht

theorem rowsChanged.safe {s u : MachineState} (h : rowsChanged s u) : safeRecords s u := by
  intro a ha;exact h a (by unfold src at ha;simp;omega)

def Trails (s : MachineState) (t : Top) : Prop :=
  ∀ i, i < 412 → ∃ z : Trail, z.holds i t ∧ Readable s i z

theorem Trails.keep {s u : MachineState} {t : Top} (h : Trails s t) (hm : safeRecords s u) :
    Trails u t := by
  intro i hi
  obtain ⟨z,hz,hr⟩ := h i hi
  exact ⟨z,hz,hr.keep hm⟩

def Complete (s : MachineState) (t : Top) (n : ℕ) : Prop :=
  ∀ i, i < n → ∃ z : Trail, z.holds i t ∧ Saved s i z ∧ storedTarget s i z

theorem run_rows {s : MachineState} {t : Top} (r : Trails s t)
    (hp : s.pc = 0x1164) (h : Posn 0 s) (n : ℕ) (hn : n ≤ 412) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ n*311 ∧ c ≤ n*311 ∧
      u.pc = (if n = 412 then 0x1198 else 0x1164) ∧ Posn n u ∧
      Complete u t n ∧ rowsChanged s u := by
  induction n with
  | zero =>
    exact ⟨s,_,_,Steps.refl s,le_rfl,le_rfl,hp,h,fun _ e => (Nat.not_lt_zero _ e).elim,
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,k,c,hv,hk,hc,pv,cv,done,mv⟩ := ih (by omega)
    obtain ⟨z,eq,hr⟩ := r.keep mv.safe i hn
    obtain ⟨u,l,d,hu,hl,hd,pu,cu,sv,tg,mu⟩ :=
      one_row hn hr cv (pv.trans (if_neg (by omega)))
    refine ⟨u,_,_,hv.trans hu,by omega,by omega,pu,cu,?_,MemEqOutside.trans mv (mu.rows hn)⟩
    intro j hj
    by_cases he : j = i
    · subst j;exact ⟨z,eq,sv,tg⟩
    obtain ⟨z',eq',sv',tg'⟩ := done j (by omega)
    exact ⟨z',eq',mu.before hn (by omega) sv' tg'⟩

def Empty (s : MachineState) : Prop :=
  (∀ i, i < 412 → excluded3 s i = false) ∧
  (∀ i, i < 210944 → excluded2 s i = false)

theorem Empty.keep {s u : MachineState} (h : Empty s)
    (hm : ∀ p : Word, 128176 ≤ p.toNat → p.toNat < 339536 → u.getMem p = s.getMem p) :
    Empty u := by
  constructor
  · intro i hi
    rw [← h.1 i hi,excluded3,excluded3,MachineState.getByte,MachineState.getByte,hm]
    all_goals rw [alignToDword_toNat,show (addr3 (BitVec.ofNat 64 i)).toNat = _ from tag3_nat hi];omega
  · intro i hi
    rw [← h.2 i hi,excluded2,excluded2,MachineState.getByte,MachineState.getByte,hm]
    all_goals rw [alignToDword_toNat,show (addr2 (BitVec.ofNat 64 i)).toNat = _ from tag2_nat hi];omega

theorem Complete.ready {s : MachineState} {t : Top}
    (done : Complete s t 412) (e : Empty s) : ReadyTables s t [] [] := by
  refine ⟨?_,e.1,fun i j hi hj => e.2 _ (by omega)⟩
  intro p
  have hi : HT.leaf p 3 < 412 := Nat.mod_lt _ (by decide : 0 < N 3)
  obtain ⟨z,hz,_,tg⟩ := done _ hi
  exact tg.correct hz rfl

/-! ### Persistent signer data

The signing attempt reads the saved paths at 0x5f48, the leaf copy at
0x5780 and seven three-limb checkpoints per chain at 0x6038 and 0x6238.
The gaps between them include mutable route, digest and search scratch. -/

def retain (p : Word) : Prop :=
  (65536 ≤ p.toNat ∧ p.toNat < 128160) ∨
  (339536 ≤ p.toNat ∧ p.toNat < 339552) ∨ (355424 ≤ p.toNat ∧ p.toNat < 362016) ∨
  (364560 ≤ p.toNat ∧ p.toNat < 1887312) ∨ (11529648 ≤ p.toNat ∧ p.toNat < 12022128) ∨
  16773168 ≤ p.toNat

def retained (s u : MachineState) := ∀ p : Word, retain p → u.getMem p = s.getMem p

def leafCopy (i : ℕ) := iw (355424+16*i)
def cpAddr (i c j : ℕ) := iw (364560 + 3696*i + 168*c + 24*j)
def child (t : Top) (i : ℕ) := t.leaves.getD i default

structure Precomputed (seed : Seed) (t : Top) (s : MachineState) : Prop where
  high : ∀ p : Word, 16773168 ≤ p.toNat → s.getMem p = Routing.Caller.signer.loaded.getMem p
  lowSeed : s.getMem 339536 = seed.extractLsb' 0 64
  highSeed : s.getMem 339544 = seed.extractLsb' 64 64
  size : t.leaves.length = 412
  leaves : ∀ i, i < 412 → nodeAt s (leafCopy i) (child t i).node
  chains : ∀ i, i < 412 → (child t i).chains.length = 22
  sparse : ∀ i, i < 412 → ∀ c, c < 22 →
    let ch := (child t i).chains.getD c default
    ch.checkpoints.length = 7 ∧ ch.last = ch.checkpoints.getD 6 0 ∧
      ∀ j, j < 7 → (FtsVerify.loadNode s (cpAddr i c j)).Holds (ch.checkpoints.getD j 0)

theorem Precomputed.keep {seed : Seed} {t : Top} {s u : MachineState}
    (h : Precomputed seed t s)
    (m : ∀ p : Word, retain p → ((339536 ≤ p.toNat ∧ p.toNat < 1887312) ∨ 16773168 ≤ p.toNat) →
      u.getMem p = s.getMem p) :
    Precomputed seed t u := by
  refine ⟨fun p hp => (m p (by unfold retain;omega) (by omega)).trans (h.high p hp),
    (m _ (by unfold retain;decide) (by decide)).trans h.lowSeed,(m _ (by unfold retain;decide) (by decide)).trans h.highSeed,
    h.size,?_,h.chains,?_⟩
  · intro i hi
    have a : (leafCopy i).toNat = 355424 + 16*i := by
      rw [leafCopy,iw,BitVec.toNat_ofNat];omega
    have b : (leafCopy i+8#64).toNat = 355424 + 16*i + 8 := by
      rw [BitVec.toNat_add,a,show (8#64).toNat = 8 from rfl];omega
    rw [nodeAt,m _ (by unfold retain;omega) (by omega),m _ (by unfold retain;omega) (by omega)]
    exact h.leaves i hi
  · intro i hi c hc
    obtain ⟨sz,eq,stored⟩ := h.sparse i hi c hc
    refine ⟨sz,eq,?_⟩
    intro j hj
    have a : (cpAddr i c j).toNat = 364560 + 3696*i + 168*c + 24*j := by
      rw [cpAddr,iw,BitVec.toNat_ofNat];omega
    have b : (cpAddr i c j+8#64).toNat = (cpAddr i c j).toNat + 8 := by
      rw [BitVec.toNat_add,show (8#64).toNat = 8 from rfl];omega
    have d : (cpAddr i c j+16#64).toNat = (cpAddr i c j).toNat + 16 := by
      rw [BitVec.toNat_add,show (16#64).toNat = 16 from rfl];omega
    rw [FtsVerify.loadNode,m _ (by unfold retain;omega) (by omega),
      m _ (by unfold retain;omega) (by omega),m _ (by unfold retain;omega) (by omega)]
    exact stored j hj

def tableBase (l : ℕ) := if l = 0 then 11529648 else if l = 2 then 11857968 else 11693808
def loc (l n j : ℕ) := iw (tableBase l + 16*((V l+1)*n + j))

def cellHolds (s : MachineState) (p : Word) (x : ℕ) : Prop :=
  s.getMem p = CarryWord.lo64 x ∧ s.getMem (p+8#64) = CarryWord.hi64 x

def Book (s : MachineState) (l : ℕ) : Prop :=
  ∀ n, n < L l → ∀ j, j ≤ V l →
    cellHolds s (loc l n j) (CarryWord.pref l n (j+1))

def Books (s : MachineState) : Prop := ∀ l, l < 4 → Book s l

theorem loc_bounds {l n j : ℕ} (hl : l < 4) (hn : n < L l) (hj : j ≤ V l) :
    11529648 ≤ (loc l n j).toNat ∧ (loc l n j).toNat + 16 ≤ 12022128 := by
  rw [loc,iw,BitVec.toNat_ofNat]
  interval_cases l <;> norm_num [tableBase,L,V] at * <;> omega

theorem Books.keep {s u : MachineState} (h : Books s)
    (m : ∀ p : Word, 11529648 ≤ p.toNat → p.toNat < 12022128 → u.getMem p = s.getMem p) :
    Books u := by
  intro l hl n hn j hj
  have a := loc_bounds hl hn hj
  have b : (loc l n j+8#64).toNat = (loc l n j).toNat + 8 := by
    rw [BitVec.toNat_add,show (8#64).toNat = 8 from rfl];omega
  rw [cellHolds,m _ (by omega) (by omega),m _ (by omega) (by omega)]
  exact h l hl n hn j hj

structure Data (seed : Seed) (t : Top) (s : MachineState) : Prop where
  pre : Precomputed seed t s
  books : Books s
  paths : ∀ i, i < 412 → ∃ z : Trail, z.holds i t ∧ Saved s i z

theorem Data.keep {seed : Seed} {t : Top} {s u : MachineState}
    (h : Data seed t s) (m : retained s u) : Data seed t u := by
  refine ⟨h.pre.keep (fun p hp _ => m p hp),h.books.keep (fun p lo hi => m p
    (by unfold retain;omega)),?_⟩
  intro i hi
  obtain ⟨z,hz,sv⟩ := h.paths i hi
  refine ⟨z,hz,?_,?_⟩
  · intro j hj
    obtain ⟨ha,hb⟩ := slot_nat hi hj
    have := height_bd i
    rw [nodeAt,m _ (by left;omega),m _ (by left;omega)]
    exact sv.path j hj
  · have := off_nat hi
    rw [m _ (by left;omega)]
    exact sv.offset

def region (seed : Seed) (t : Top) : Region where
  holds := Data seed t
  stable h m := h.keep (by intro p hp;exact m p (by unfold retain at hp;simp;omega))
  radices h := by
    intro j hj
    exact (h.pre.high _ (by interval_cases j <;> decide)).trans (Routing.loaded_radices j hj)
  tables h := (Routing.loaded_tables .signer).preserve h.pre.high

structure TopData (sk : SecretKey) (m : Message) (t : Top) (s : MachineState) : Prop where
  fp : s.getReg .x8 = 16773152
  pre : Precomputed (skSeedOf sk) t s
  key : (s.getMem 0).toNat + (s.getMem 8).toNat * 2^64 = (skPrfOf sk).toNat
  input : message s m
  empty : Empty s
  trails : Trails s t

theorem loaded_c : Routing.Caller.signer.loaded.getMem 16773192 = 0x60a3aa450eaaf4b8 :=
  by decide +kernel
theorem loaded_b : Routing.Caller.signer.loaded.getMem 16773224 = 0x8204ddafd9ffffff :=
  by decide +kernel
theorem loaded_recip : Routing.Caller.signer.loaded.getMem 16773200 = 595056260442243601 :=
  by decide +kernel

theorem path_keep {s u : MachineState} {x : Answer} {d : Digest}
    (h : Digits.RouteEntry s u x d) : retained s u := by
  intro p hp
  unfold retain at hp
  refine h.frame p ⟨?_,?_,?_,?_⟩ (by unfold Digits.protectedAddr;omega)
  · intro e;rw [e] at hp;revert hp;decide
  · intro e;rw [e] at hp;revert hp;decide
  · intro e;rw [e] at hp;revert hp;decide
  · intro j hj e;rw [e] at hp;revert hp;interval_cases j <;> decide

theorem route_keep {s u : MachineState} {d : Digest}
    (h : Routing.Routed .signer s u d) : retained s u := by
  intro p hp
  unfold retain at hp
  rw [h.mem _ (by change p.toNat < 12710200 + 8*0 ∨ 12710200 + 8*199 ≤ p.toNat;omega),
    Routing.Caller.saved,if_neg (by intro e;rw [e] at hp;revert hp;decide),
    if_neg (by intro e;rw [e] at hp;revert hp;decide)]

theorem at_attempt {seed : Seed} {t : Top} {m : Answer} {r : Salt} {i : Trial} {left : ℕ}
    {a : Tops} {b : Pairs} {d : Digest} {s : MachineState}
    (h : AttemptEntry (region seed t) t m r i left a b d s) : Data seed t s := by
  obtain ⟨v,w,z,x,ready,_,_,h₁,h₂,_,mem⟩ := h.data
  refine Data.keep (s := v) ready.mem ?_
  intro p hp
  exact (congrFun mem p).trans ((route_keep h₂ p hp).trans (path_keep h₁ p hp))

def prefixChanged (s u : MachineState) : Prop :=
  MemEqOutside [(16769440,16769472),(11529648,12022128)] s u

def PrefixSpec (P : ℕ) : Prop :=
  ∀ s : MachineState, s.pc = 0x1828 → s.getReg .x1 = 0x10f4 →
    s.getReg .x2 = 16769472 → s.getReg .x8 = 16773152 → s.getReg .x19 = 16769544 →
    ∃ u k, Steps signImage s k k u ∧ k ≤ P ∧ u.pc = 0x10f4 ∧ u.getReg .x2 = 16769472 ∧
      u.getReg .x8 = 16773152 ∧ u.getReg .x19 = 16769544 ∧ Books u ∧ prefixChanged s u

theorem row_entry {sk : SecretKey} {m : Message} {t : Top} {s : MachineState}
    {P : ℕ} (producer : PrefixSpec P) (h : TopResult (TopData sk m) s (some t)) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ P+17 ∧ u.pc = 0x1164 ∧ Posn 0 u ∧
      Books u ∧ prefixChanged s u ∧ Trails u t := by
  obtain ⟨hp,frame,ok,top⟩ := h
  obtain ⟨v,hv,pv,lv,sv,fv,bv,mv⟩ := to_prefix hp ok top.fp
  obtain ⟨w,k,hw,hk,pw,sw,fw,bw,books,mw⟩ := producer v pv lv (sv.trans frame.1) fv bv
  obtain ⟨u,hu,pu,cu,mu⟩ := to_rows pw sw fw bw
  have m' : prefixChanged s u := fun p ph =>
    (congrFun mu p).trans ((mw p ph).trans (congrFun mv p))
  refine ⟨_,_,(hv.trans hw).trans hu,by omega,pu,cu,
    books.keep (fun p _ _ => congrFun mu p),m',top.trails.keep ?_⟩
  intro p ph
  exact m' p (by unfold src at ph;simp;omega)

/-- Once the prefix producer returns, there are at most 128149 additional
cycles including both caller blocks surrounding it. -/
theorem init_of_prefix {sk : SecretKey} {m : Message} {P : ℕ} (producer : PrefixSpec P) :
    InitSpec (TopData sk m) (region (skSeedOf sk)) sk m (P+128149) := by
  intro t s h
  obtain ⟨v,k,hv,hk,pv,cv,books,mv,tr⟩ := row_entry producer h
  obtain ⟨u,l,d,hu,hl,hd,pu,cu,done,mu⟩ := run_rows tr pv cv 412 le_rfl
  obtain ⟨_,frame,_,top⟩ := h
  have high : Precomputed (skSeedOf sk) t u := by
    apply top.pre.keep
    intro p ph pa
    unfold retain at ph
    exact (mu p (by simp;omega)).trans (mv p (by simp;omega))
  have data : Data (skSeedOf sk) t u := by
    refine ⟨high,books.keep ?_,?_⟩
    · intro p hp ha;exact mu p (by simp;omega)
    · intro i hi
      obtain ⟨z,hz,sv,_⟩ := done i hi
      exact ⟨z,hz,sv⟩
  have empty : Empty u := top.empty.keep (by
    intro p ha hb
    exact (mu p (by simp;omega)).trans (mv p (by simp;omega)))
  have small (p : Word) (hp : p.toNat < 65536) : u.getMem p = s.getMem p :=
    (mu p (by simp;omega)).trans (mv p (by simp;omega))
  refine ⟨_,_,_,hv.trans hu,by omega,by omega,pu,cu.fp,cu.base,⟨cu.sp,?_⟩,?_,
    done.ready empty,?_,?_,(high.high _ (by decide)).trans loaded_c,
    (high.high _ (by decide)).trans loaded_b,(high.high _ (by decide)).trans loaded_recip⟩
  · exact (mu _ (by decide)).trans ((mv _ (by decide)).trans frame.2)
  · intro w hw
    exact data.keep (by intro p ph;exact hw p (by unfold retain at ph;simp;omega))
  · rw [small 0 (by decide),small 8 (by decide)];exact top.key
  · rw [message,small 48 (by decide),small 56 (by decide),small 64 (by decide),
      small 72 (by decide)]
    exact top.input

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Init
