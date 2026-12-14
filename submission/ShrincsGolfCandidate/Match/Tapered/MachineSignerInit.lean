import ShrincsGolfCandidate.Match.Tapered.MachineSigner
import ShrincsGolfCandidate.Match.Tapered.MachineLeaf
import ShrincsGolfCandidate.Match.Tapered.UnsentBud60Gen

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

/-! ### Prefix calculation by sliding sums of 128-bit integers -/

namespace Prefix
open CarryWord

theorem plus128 (x y : ℕ) :
    lo64 x + lo64 y = lo64 (x+y) ∧
    hi64 x + hi64 y + borrow (lo64 x + lo64 y) (lo64 x) = hi64 (x+y) := by
  constructor
  · rw [BitVec.toNat_eq,BitVec.toNat_add,lo_nat,lo_nat,lo_nat];omega
  · unfold borrow
    split
    · rename_i h
      rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_add,lo_nat,lo_nat] at h
      rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_add,hi_nat,hi_nat,hi_nat,
        show (1:Word).toNat = 1 from rfl]
      omega
    · rename_i h
      rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_add,lo_nat,lo_nat] at h
      rw [add_zero,BitVec.toNat_eq,BitVec.toNat_add,hi_nat,hi_nat,hi_nat]
      omega

theorem minus128 {x y r : ℕ} (he : y+r=x) (hr : r < 2^128) :
    lo64 x - lo64 y = lo64 r ∧ hi64 x - (hi64 y + borrow (lo64 x) (lo64 y)) = hi64 r := by
  rw [← sub_sub]
  exact diff128 he hr

theorem sliding {l n j : ℕ} (hl : l < 3) (hn : n+1 < L l) (hj : j ≤ V l) :
    let r := pref l (n+1) (j+1)
    let x := pref l n (j+1) + pref l (n+1) j
    (j < w l → x = r) ∧ (w l ≤ j → pref l n (j-w l+1) + r = x) := by
  have h : l < 4 := by omega
  have hw : 0 < w l := by interval_cases l <;> decide
  have hm := pref_mono (l := l) (i := j-(w l-1)) (j := j+1) n (by omega) (by omega)
  dsimp only
  rw [pref_step (n+1) hj,window h (by omega) hj]
  constructor
  · intro e
    rw [show j-(w l-1) = 0 by omega,pref_zero];omega
  · intro e
    rw [show j-w l+1 = j-(w l-1) by omega];omega

theorem size {l : ℕ} (hl : l < 3) :
    1 < L l ∧ L l ≤ 22 ∧ V l ≤ 512 ∧ w l ≤ 66 ∧
    16*((V l+1)*L l) ≤ 164160 ∧ tableBase l % 8 = 0 ∧ tableBase l + 164160 ≤ 12022128 := by
  interval_cases l <;> decide

theorem loc_nat {l n j : ℕ} (hl : l < 3) (hn : n < L l) (hj : j ≤ V l+1) :
    (loc l n j).toNat = tableBase l + 16*((V l+1)*n + j) := by
  rw [loc,iw,BitVec.toNat_ofNat]
  have h := size hl
  have he : (V l+1)*(n+1) ≤ (V l+1)*L l := Nat.mul_le_mul_left _ hn
  rw [Nat.mul_succ] at he
  omega

theorem loc_inside {l n j : ℕ} (hl : l < 3) (hn : n < L l) (hj : j ≤ V l) :
    tableBase l ≤ (loc l n j).toNat ∧ (loc l n j).toNat + 16 ≤ tableBase l + 164160 ∧
    (loc l n j+8#64).toNat = (loc l n j).toNat + 8 ∧
    accessValid (loc l n j) 8 = true ∧ accessValid (loc l n j+8#64) 8 = true := by
  have a := loc_nat hl hn (Nat.le_succ_of_le hj)
  have e := size hl
  have he : (V l+1)*(n+1) ≤ (V l+1)*L l := Nat.mul_le_mul_left _ hn
  rw [Nat.mul_succ] at he
  have hb : (loc l n j+8#64).toNat = (loc l n j).toNat + 8 := by
    rw [BitVec.toNat_add,show (8#64).toNat = 8 by rfl];omega
  refine ⟨by omega,by omega,hb,?_,?_⟩
  all_goals apply accessValid_of_nat <;> try unfold MEMORY_BYTES
  all_goals omega

theorem loc_before {l n j r t : ℕ} (hl : l < 3) (hn : n < L l)
    (hj : j ≤ V l) (ht : t ≤ V l) (h : r < n ∨ r = n ∧ t < j) :
    (loc l r t).toNat + 16 ≤ (loc l n j).toNat := by
  rw [loc_nat hl (by omega) (by omega),loc_nat hl hn (by omega)]
  rcases h with h|⟨rfl,h⟩
  · have he : (V l+1)*(r+1) ≤ (V l+1)*n := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at he
    omega
  · omega

theorem loc_step (l n j : ℕ) : loc l n j + 16#64 = loc l n (j+1) := by
  rw [loc,loc,iw,iw,bv_ofNat_add,← Nat.add_assoc,Nat.mul_succ,
    ← Nat.add_assoc]

theorem loc_row (l n j : ℕ) : loc l n j + iw (16*(V l+1)) = loc l (n+1) j := by
  rw [loc,loc,iw,iw,iw,bv_ofNat_add]
  congr 1;ring

def backPtr (l n j : ℕ) := loc l n j - iw (16*w l)

theorem back_current (l n j : ℕ) : backPtr l n j + iw (16*w l) = loc l n j := by
  rw [backPtr,sub_add_cancel]

theorem back_prev {l j : ℕ} (n : ℕ) (hj : w l ≤ j) :
    backPtr l n j = loc l n (j-w l) := by
  rw [backPtr,sub_eq_iff_eq_add,loc,loc,iw,iw,iw,bv_ofNat_add,
    Nat.add_assoc (tableBase l),← Nat.mul_add,Nat.add_assoc,Nat.sub_add_cancel hj]

theorem back_step (l n j : ℕ) : backPtr l n j + 16#64 = backPtr l n (j+1) := by
  rw [backPtr,backPtr,← loc_step];abel

theorem back_row (l n j : ℕ) :
    backPtr l n j + iw (16*(V l+1)) = backPtr l (n+1) j := by
  rw [backPtr,backPtr,← loc_row];abel

theorem loc_end {l j : ℕ} (hl : l < 3) (hj : j ≤ V l) :
    loc l 0 (j+1) = loc l 1 0 ↔ j = V l := by
  have := size hl
  rw [BitVec.toNat_eq,loc_nat hl (by omega) (by omega),loc_nat hl (by omega) (by omega),
    Nat.mul_zero,Nat.mul_one];omega

theorem inc (n : ℕ) : iw n + 1#64 = iw (n+1) := by rw [iw,iw,bv_ofNat_add]

theorem small_lt {j a : ℕ} (hj : j < 2^64) (ha : a < 2^64) :
    (iw j).ult (iw a) = true ↔ j < a := by
  rw [BitVec.ult_iff_toNat_lt,iw,iw,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem small_eq {j a : ℕ} (hj : j < 2^64) (ha : a < 2^64) :
    iw j = iw a ↔ j = a := by
  rw [BitVec.toNat_eq,iw,iw,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

structure Kept (s u : MachineState) : Prop where
  sp : u.getReg .x2 = s.getReg .x2
  base : u.getReg .x19 = s.getReg .x19

structure Plain (s u : MachineState) : Prop extends Kept s u where
  mem : u.mem = s.mem

structure Put (s u : MachineState) (p : Word) (x : ℕ) : Prop extends Kept s u where
  data : cellHolds u p x
  mem : ∀ q, q ≠ p → q ≠ p+8#64 → u.getMem q = s.getMem q

theorem put_two {s u : MachineState} {p : Word} {x : ℕ}
    (h : Kept s u) (m : ∀ q, u.getMem q = if q = p then lo64 x else
        if q = p+8#64 then hi64 x else s.getMem q) : Put s u p x := by
  have ne : p+8#64 ≠ p := by rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,
    show (8#64).toNat = 8 by rfl];omega
  exact ⟨h,⟨by rw [m,if_pos rfl],by rw [m,if_neg ne,if_pos rfl]⟩,
    fun q a b => by rw [m,if_neg a,if_neg b]⟩

theorem put_rev {s u : MachineState} {p : Word} {x : ℕ}
    (h : Kept s u) (m : ∀ q, u.getMem q = if q = p+8#64 then hi64 x else
        if q = p then lo64 x else s.getMem q) : Put s u p x := by
  have ne : p ≠ p+8#64 := by rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,
    show (8#64).toNat = 8 by rfl];omega
  exact ⟨h,⟨by rw [m,if_neg ne,if_pos rfl],by rw [m,if_pos rfl]⟩,
    fun q a b => by rw [m,if_neg b,if_neg a]⟩

structure Band (l : ℕ) (s u : MachineState) : Prop extends Kept s u where
  mem : ∀ p : Word, p.toNat < tableBase l ∨ tableBase l + 164160 ≤ p.toNat →
    u.getMem p = s.getMem p

theorem Band.trans {l : ℕ} {s v u : MachineState} (a : Band l s v) (b : Band l v u) :
    Band l s u :=
  ⟨⟨b.sp.trans a.sp,b.base.trans a.base⟩,fun p ph => (b.mem p ph).trans (a.mem p ph)⟩

theorem Plain.band {s u : MachineState} (a : Plain s u) {l : ℕ} : Band l s u :=
  ⟨a.toKept,fun p _ => congrFun a.mem p⟩

theorem Put.band {s u : MachineState} {l n j x : ℕ} (a : Put s u (loc l n j) x)
    (hl : l < 3) (hn : n < L l) (hj : j ≤ V l) : Band l s u := by
  refine ⟨a.toKept,?_⟩
  intro p ph
  have e := loc_inside hl hn hj
  apply a.mem <;> rw [ne_eq,BitVec.toNat_eq] <;> omega

def Partial (l n j : ℕ) (s : MachineState) : Prop :=
  ∀ r t, t ≤ V l → r < n ∨ r = n ∧ t < j →
    cellHolds s (loc l r t) (pref l r (t+1))

theorem Partial.keep {s u : MachineState} {l n j : ℕ} (h : Partial l n j s)
    (m : Plain s u) : Partial l n j u := by
  intro r t ht hr
  rw [cellHolds,show u.getMem = s.getMem from m.mem]
  exact h _ _ ht hr

theorem Partial.advance {s u : MachineState} {l n j : ℕ} (h : Partial l n j s)
    (hl : l < 3) (hn : n < L l) (hj : j ≤ V l)
    (m : Put s u (loc l n j) (pref l n (j+1))) : Partial l n (j+1) u := by
  intro r t ht hr
  by_cases eq : r = n ∧ t = j
  · obtain ⟨rfl,rfl⟩ := eq;exact m.data
  have b : r < n ∨ r = n ∧ t < j := by omega
  have a := loc_before hl hn hj ht b
  have e := loc_inside hl hn hj
  have f := loc_inside hl (n := r) (by omega) ht
  have q (p : Word) (hp : p.toNat < (loc l n j).toNat) : u.getMem p = s.getMem p := by
    apply m.mem <;> rw [ne_eq,BitVec.toNat_eq] <;> omega
  rw [cellHolds,q _ (by omega),q _ (by omega)]
  exact h r t ht b

theorem Partial.next {s : MachineState} {l n : ℕ} (h : Partial l n (V l+1) s) :
    Partial l (n+1) 0 s :=
  fun _ _ ht hr => h _ _ ht (by omega)

/-- Register allocation changes between the three tables. The seven
phase contracts use the same entry numbers and accumulator meaning. -/
structure Plan where
  seed : ℕ → MachineState → Prop
  seeded : MachineState → Prop
  row : ℕ → MachineState → Prop
  col : ℕ → ℕ → ℕ → MachineState → Prop
  sub : ℕ → ℕ → ℕ → MachineState → Prop
  store : ℕ → ℕ → ℕ → MachineState → Prop
  closing : ℕ → MachineState → Prop
  done : MachineState → Prop

def SeedStep (l : ℕ) (p : Plan) : Prop := ∀ j, j ≤ V l → ∀ s, p.seed j s →
  ∃ u, Steps signImage s 4 4 u ∧ Put s u (loc l 0 j) 1 ∧
    if j = V l then p.seeded u else p.seed (j+1) u

def FirstRow (p : Plan) : Prop := ∀ s, p.seeded s →
  ∃ u k, Steps signImage s k k u ∧ k ≤ 15 ∧ Plain s u ∧ p.row 0 u

def BeginRow (l : ℕ) (p : Plan) : Prop := ∀ n, n+1 < L l → ∀ s, p.row n s →
  ∃ u k, Steps signImage s k k u ∧ k ≤ 6 ∧ Plain s u ∧ p.col n 0 0 u

def AddStep (l : ℕ) (p : Plan) : Prop := ∀ n j a x, n+1 < L l → j ≤ V l →
  ∀ s, p.col n j a s → cellHolds s (loc l n j) x →
  ∃ u, Steps signImage s 7 7 u ∧ Plain s u ∧
    if j < w l then p.store n j (x+a) u else p.sub n j (x+a) u

def SubStep (l : ℕ) (p : Plan) : Prop := ∀ n j a y r, n+1 < L l → j ≤ V l →
  w l ≤ j → y + r = a → r < 2^128 →
  ∀ s, p.sub n j a s → cellHolds s (loc l n (j-w l)) y →
  ∃ u, Steps signImage s 7 7 u ∧ Plain s u ∧ p.store n j r u

def StoreStep (l : ℕ) (p : Plan) : Prop := ∀ n j a, n+1 < L l → j ≤ V l →
  ∀ s, p.store n j a s →
  ∃ u, Steps signImage s 6 6 u ∧ Put s u (loc l (n+1) j) a ∧
    if j = V l then p.closing n u else p.col n (j+1) a u

def EndRow (l : ℕ) (p : Plan) : Prop := ∀ n, n+1 < L l → ∀ s, p.closing n s →
  ∃ u k, Steps signImage s k k u ∧ k ≤ 4 ∧ Plain s u ∧
    if n+2 = L l then p.done u else p.row (n+1) u

structure Laws (l : ℕ) (p : Plan) : Prop where
  seed : SeedStep l p
  first : FirstRow p
  beginRow : BeginRow l p
  add : AddStep l p
  sub : SubStep l p
  store : StoreStep l p
  finish : EndRow l p

theorem repeat_steps {l N B : ℕ} {ready : ℕ → MachineState → Prop}
    {done : MachineState → Prop} (hn : 0 < N)
    (step : ∀ i, i < N → ∀ s, ready i s →
      ∃ u k, Steps signImage s k k u ∧ k ≤ B ∧ Band l s u ∧
        if i+1 = N then done u else ready (i+1) u)
    {s : MachineState} (h : ready 0 s) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ N*B ∧ Band l s u ∧ done u := by
  suffices aux : ∀ j ≤ N, ∃ u k, Steps signImage s k k u ∧ k ≤ j*B ∧ Band l s u ∧
      if j = N then done u else ready j u by
    simpa using aux N le_rfl
  intro j hj
  induction j with
  | zero =>
    refine ⟨_,_,Steps.refl s,by simp,⟨⟨rfl,rfl⟩,fun _ _ => rfl⟩,?_⟩
    rw [if_neg hn.ne];exact h
  | succ j ih =>
    obtain ⟨v,k,hv,hk,mv,cv⟩ := ih (by omega)
    rw [if_neg (by omega)] at cv
    obtain ⟨u,d,hu,hd,mu,cu⟩ := step j hj v cv
    exact ⟨_,_,hv.trans hu,by rw [Nat.succ_mul];omega,mv.trans mu,cu⟩

section
variable {l : ℕ} {p : Plan} (hl : l < 3) (a : Laws l p)
include hl a

theorem seed_row {s : MachineState} (h : p.seed 0 s) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ (V l+1)*4 + 15 ∧ Band l s u ∧
      Partial l 1 0 u ∧ p.row 0 u := by
  have e := size hl
  have h' : p.seed 0 s ∧ Partial l 0 0 s := ⟨h,fun _ _ _ he => by omega⟩
  obtain ⟨v,k,hv,hk,mv,dv,cv⟩ := repeat_steps (l := l) (N := V l+1) (B := 4)
    (ready := fun j v => p.seed j v ∧ Partial l 0 j v)
    (done := fun v => Partial l 1 0 v ∧ p.seeded v)
    (by omega) (by
      rintro j hj v ⟨hc,prev⟩
      have hj' : j ≤ V l := by omega
      obtain ⟨w,hw,mw,cw⟩ := a.seed j hj' v hc
      refine ⟨_,_,hw,le_rfl,mw.band hl (by omega) hj',?_⟩
      have incr := prev.advance hl (by omega) hj' (by rw [row_of_zero (by omega) hj'];exact mw)
      split
      · rename_i eq
        have eq' : j = V l := by omega
        subst j
        exact ⟨incr.next,by simpa using cw⟩
      · exact ⟨by rw [if_neg (by omega)] at cw;exact cw,incr⟩) h'
  obtain ⟨u,d,hu,hd,mu,cu⟩ := a.first v cv
  exact ⟨_,_,hv.trans hu,by omega,mv.trans mu.band,dv.keep mu,cu⟩

theorem compute {s : MachineState} {n j : ℕ} (hn : n+1 < L l) (hj : j ≤ V l)
    (h : p.col n j (pref l (n+1) j) s) (prev : Partial l (n+1) j s) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 14 ∧ Band l s u ∧ Partial l (n+1) j u ∧
      p.store n j (pref l (n+1) (j+1)) u := by
  obtain ⟨v,hv,mv,cv⟩ := a.add n j _ _ hn hj s h (prev n j hj (Or.inl (by omega)))
  obtain ⟨first,second⟩ := sliding hl hn hj
  have dv := prev.keep mv
  split at cv
  · rename_i ht
    rw [first ht] at cv
    exact ⟨_,_,hv,by decide,mv.band,dv,cv⟩
  · rename_i ht
    have le := Nat.le_of_not_lt ht
    obtain ⟨u,hu,mu,cu⟩ := a.sub n j _ _ _ hn hj le (second le)
      (fits (by omega) hn hj) v cv (dv n _ (by omega) (Or.inl (by omega)))
    exact ⟨_,_,hv.trans hu,le_rfl,mv.band.trans mu.band,dv.keep mu,cu⟩

theorem next_row {s : MachineState} {n : ℕ} (hn : n+1 < L l) (h : p.row n s)
    (prev : Partial l (n+1) 0 s) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ (V l+1)*20 + 10 ∧ Band l s u ∧
      Partial l (n+2) 0 u ∧ if n+2 = L l then p.done u else p.row (n+1) u := by
  obtain ⟨v,k,hv,hk,mv,cv⟩ := a.beginRow n hn s h
  obtain ⟨w,d,hw,hd,mw,dw,cw⟩ := repeat_steps (l := l) (N := V l+1) (B := 20)
    (ready := fun j z => p.col n j (pref l (n+1) j) z ∧ Partial l (n+1) j z)
    (done := fun z => Partial l (n+2) 0 z ∧ p.closing n z)
    (by omega) (by
      rintro j hj t ⟨hc,old⟩
      have hj' : j ≤ V l := by omega
      obtain ⟨x,b,hx,hb,mx,dx,cx⟩ := compute hl a hn hj' hc old
      obtain ⟨y,hy,my,cy⟩ := a.store n j _ hn hj' x cx
      refine ⟨_,_,hx.trans hy,by omega,mx.trans (my.band hl hn hj'),?_⟩
      have incr := dx.advance hl hn hj' my
      split
      · rename_i eq
        have eq' : j = V l := by omega
        subst j
        exact ⟨incr.next,by simpa using cy⟩
      · exact ⟨by rw [if_neg (by omega)] at cy;exact cy,incr⟩)
    ⟨by rw [pref_zero];exact cv,prev.keep mv⟩
  obtain ⟨u,b,hu,hb,mu,cu⟩ := a.finish n hn w cw
  exact ⟨_,_,(hv.trans hw).trans hu,by omega,(mv.band.trans mw).trans mu.band,dw.keep mu,cu⟩

def tableCost (l : ℕ) := (V l+1)*4+15 + (L l-1)*((V l+1)*20+10)

theorem build {s : MachineState} (h : p.seed 0 s) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ tableCost l ∧ Band l s u ∧ Book u l ∧ p.done u := by
  have e := size hl
  obtain ⟨v,k,hv,hk,mv,dv,cv⟩ := seed_row hl a h
  obtain ⟨u,b,hu,hb,mu,du,cu⟩ := repeat_steps (l := l) (N := L l-1) (B := (V l+1)*20+10)
    (ready := fun n z => p.row n z ∧ Partial l (n+1) 0 z)
    (done := fun z => Book z l ∧ p.done z)
    (by omega) (by
      rintro n hn t ⟨hc,old⟩
      obtain ⟨x,b,hx,hb,mx,dx,cx⟩ := next_row hl a (by omega) hc old
      refine ⟨_,_,hx,hb,mx,?_⟩
      split
      · exact ⟨fun n hn j hj => dx n j hj (Or.inl (by omega)),
          by rw [if_pos (by omega)] at cx;exact cx⟩
      · exact ⟨by rw [if_neg (by omega)] at cx;exact cx,dx⟩)
    ⟨cv,dv⟩
  exact ⟨_,_,hv.trans hu,by unfold tableCost;omega,mv.trans mu,du,cu⟩

end

namespace Tab0

def seedCode : List (BitVec 32) := [
  0x00053423#32, 0x00b53023#32, 0x01050513#32, 0xfec51ae3#32]

shrincs_block seedRun := symRun {noAlias := true} seedCode 0x1854#64 4

theorem seed_at : CodeAt signImage 0x1854#64 seedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def firstCode : List (BitVec 32) := [
  0x00aff537#32, 0xdb050513#32, 0x00100593#32, 0x04200613#32, 0x000026b7#32,
  0x0106869b#32, 0x20100713#32, 0x01400793#32, 0x0100006f#32]

shrincs_block firstRun := symRun {noAlias := true} firstCode 0x1864#64 9

theorem first_at : CodeAt signImage 0x1864#64 firstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def closeCode : List (BitVec 32) := [
  0x00158593#32, 0x00d50533#32, 0x06f58463#32]

shrincs_block closeRun := symRun {noAlias := true} closeCode 0x1888#64 3

theorem close_at : CodeAt signImage 0x1888#64 closeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def beginRowCode : List (BitVec 32) := [
  0x00000813#32, 0x00000893#32, 0x00000313#32, 0x00050293#32, 0x01c0006f#32]

shrincs_block beginRowRun := symRun {noAlias := true} beginRowCode 0x1894#64 5

theorem beginRow_at : CodeAt signImage 0x1894#64 beginRowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def storeCode : List (BitVec 32) := [
  0x00d283b3#32, 0x0063b423#32, 0x0113b023#32, 0x00180813#32, 0x01028293#32,
  0xfce806e3#32]

shrincs_block storeRun := symRun {noAlias := true} storeCode 0x18a8#64 6

theorem store_at : CodeAt signImage 0x18a8#64 storeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def plusCode : List (BitVec 32) := [
  0x0082b383#32, 0x0002be03#32, 0x00638333#32, 0x011e08b3#32, 0x01c8b3b3#32,
  0x00730333#32, 0xfcc868e3#32]

shrincs_block plusRun := symRun {noAlias := true} plusCode 0x18c0#64 7

theorem plus_at : CodeAt signImage 0x18c0#64 plusCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def minusCode : List (BitVec 32) := [
  0xbe02b383#32, 0xbe82be03#32, 0x0078beb3#32, 0x01de0e33#32, 0x41c30333#32,
  0x407888b3#32, 0xfb5ff06f#32]

shrincs_block minusRun := symRun {noAlias := true} minusCode 0x18dc#64 7

theorem minus_at : CodeAt signImage 0x18dc#64 minusCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


def params (n : ℕ) (s : MachineState) : Prop :=
    s.getReg .x10 = loc 0 n 0 ∧
    s.getReg .x11 = iw (n+1) ∧
    s.getReg .x12 = iw (w 0) ∧
    s.getReg .x13 = iw (16*(V 0+1)) ∧
    s.getReg .x14 = iw (V 0+1) ∧
    s.getReg .x15 = iw (L 0)

def cell (n j a : ℕ) (s : MachineState) : Prop :=
  params n s ∧
    s.getReg .x16 = iw j ∧
    s.getReg .x5 = loc 0 n j ∧
    s.getReg .x17 = lo64 a ∧
    s.getReg .x6 = hi64 a

def plan : Plan where
  seed j s := s.pc = 0x1854 ∧ s.getReg .x10 = loc 0 0 j ∧
    s.getReg .x11 = 1 ∧ s.getReg .x12 = loc 0 1 0
  seeded s := s.pc = 0x1864
  row n s := s.pc = 0x1894 ∧ params n s
  col n j a s := s.pc = 0x18c0 ∧ cell n j a s
  sub n j a s := s.pc = 0x18dc ∧ cell n j a s
  store n j a s := s.pc = 0x18a8 ∧ cell n j a s
  closing n s := s.pc = 0x1888 ∧ params n s
  done s := s.pc = 0x18f8

theorem seed_law : SeedStep 0 plan := by
  rintro j hj s ⟨hp,ptr,one,stop⟩
  have hj' : j ≤ 512 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 0) (n := 0) (by decide) (by decide) hj
  have ho : seedRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,seedRun.res,
      Addr.eval,E.eval,ptr,BitVec.add_zero]
    exact ⟨av,bv⟩
  have hu := symRun_sound seedRun seed_at s hp ho
  let u := seedRun.res.toState s
  have pc : u.pc = if j = V 0 then 0x1864 else 0x1854 := by
    simp only [u,Result.toState,SymState.toState_pc,seedRun.res,
      E.eval,BinOp.eval,CmpOp.eval,ptr,stop,loc_step,bne_iff_ne,ne_eq,loc_end (by decide) hj]
    split_ifs <;> rfl
  refine ⟨_,hu,put_two ⟨rfl,rfl⟩ ?_,?_⟩
  · intro q
    simp only [Result.toState,SymState.toState_getMem,seedRun.res,
      memEval,Addr.eval,E.eval,ptr,one,BitVec.add_zero]
    rfl
  · split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
    · exact pc
    · refine ⟨pc,?_,one,stop⟩
      simp only [Result.toState,SymState.toState_getReg,seedRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,loc_step]

theorem first_law : FirstRow plan := by
  intro s hp
  have hu := symRun_sound firstRun first_at s hp (by trivial)
  refine ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem begin_law : BeginRow 0 plan := by
  rintro n _ s ⟨hp,⟨pr,nr,width,stride,cols,rows⟩⟩
  have hu := symRun_sound beginRowRun beginRow_at s hp (by trivial)
  exact ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,rfl,⟨pr,nr,width,stride,cols,rows⟩,rfl,pr,rfl,rfl⟩

theorem add_law : AddStep 0 plan := by
  rintro n j a x hn hj s ⟨hp,⟨⟨pr,nr,width,stride,cols,rows⟩,ix,ptr,lo,hi⟩⟩ ⟨xlo,xhi⟩
  have hj' : j ≤ 512 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 0) (n := n) (by decide) (by omega) hj
  obtain ⟨al,ah⟩ := plus128 x a
  have ho : plusRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,plusRun.res,
      Addr.eval,E.eval,ptr,BitVec.add_zero]
    exact ⟨av,bv⟩
  have hu := symRun_sound plusRun plus_at s hp ho
  let u := plusRun.res.toState s
  have cell' : cell n j (x+a) u := by
    refine ⟨⟨pr,nr,width,stride,cols,rows⟩,ix,ptr,?_,?_⟩
    · simp only [u,Result.toState,SymState.toState_getReg,plusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,lo,xlo]
      exact al
    · simp only [u,Result.toState,SymState.toState_getReg,plusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,lo,hi,xlo,xhi]
      exact ah
  have pc : u.pc = if j < w 0 then 0x18a8 else 0x18dc := by
    simp only [u,Result.toState,SymState.toState_pc,plusRun.res,
      E.eval,CmpOp.eval,ix,width,small_lt (by omega : j < 2^64) (by decide : w 0 < 2^64)]
    split <;> rfl
  refine ⟨_,hu,⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
  split <;> rename_i he <;> simp only [he,↓reduceIte] at pc <;> exact ⟨pc,cell'⟩

theorem sub_law : SubStep 0 plan := by
  rintro n j a y r hn hj hw eq hr s ⟨hp,⟨⟨pr,nr,width,stride,cols,rows⟩,ix,ptr,lo,hi⟩⟩ ⟨xlo,xhi⟩
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 0) (n := n) (j := j-w 0)
    (by decide) (by omega) (by omega)
  obtain ⟨al,ah⟩ := minus128 eq hr
  have ha : loc 0 n j + 0xfffffffffffffbe0#64 = loc 0 n (j-w 0) := by
    rw [← back_prev n hw,backPtr,sub_eq_add_neg];rfl
  have hb : loc 0 n j + 0xfffffffffffffbe8#64 = loc 0 n (j-w 0) + 8#64 := by
    rw [← ha,add_assoc];rfl
  have ho : minusRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,minusRun.res,
      Addr.eval,E.eval,ptr,ha,hb]
    exact ⟨bv,av⟩
  have hu := symRun_sound minusRun minus_at s hp ho
  let u := minusRun.res.toState s
  have cell' : cell n j r u := by
    refine ⟨⟨pr,nr,width,stride,cols,rows⟩,ix,ptr,?_,?_⟩
    · simp only [u,Result.toState,SymState.toState_getReg,minusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,ha,lo,xlo]
      exact al
    · simp only [u,Result.toState,SymState.toState_getReg,minusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,ha,hb,lo,hi,xlo,xhi]
      exact ah
  exact ⟨_,hu,⟨⟨rfl,rfl⟩,rfl⟩,rfl,cell'⟩

theorem store_law : StoreStep 0 plan := by
  rintro n j a hn hj s ⟨hp,⟨⟨pr,nr,width,stride,cols,rows⟩,ix,ptr,lo,hi⟩⟩
  have hj' : j ≤ 512 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 0) (by decide) hn hj
  have ha : loc 0 n j + iw (16*(V 0+1)) = loc 0 (n+1) j := loc_row _ _ _
  have ho : storeRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,storeRun.res,
      Addr.eval,E.eval,BinOp.eval,ptr,stride,ha,BitVec.add_zero]
    exact ⟨av,bv⟩
  have hu := symRun_sound storeRun store_at s hp ho
  let u := storeRun.res.toState s
  have pc : u.pc = if j = V 0 then 0x1888 else 0x18c0 := by
    simp only [u,Result.toState,SymState.toState_pc,storeRun.res,
      E.eval,BinOp.eval,CmpOp.eval,ix,cols,inc,beq_iff_eq,small_eq (by omega : j+1 < 2^64) (by decide : V 0+1 < 2^64),Nat.add_right_cancel_iff]
    split <;> rfl
  refine ⟨_,hu,put_two ⟨rfl,rfl⟩ ?_,?_⟩
  · intro q
    simp only [Result.toState,SymState.toState_getMem,storeRun.res,
      memEval,Addr.eval,E.eval,BinOp.eval,ptr,stride,ha,BitVec.add_zero,lo,hi]
  · split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
    · exact ⟨pc,⟨pr,nr,width,stride,cols,rows⟩⟩
    · refine ⟨pc,⟨pr,nr,width,stride,cols,rows⟩,?_,?_,lo,hi⟩
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,ix,inc]
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,loc_step]

theorem end_law : EndRow 0 plan := by
  rintro n hn s ⟨hp,⟨pr,nr,width,stride,cols,rows⟩⟩
  have hn' : n+1 < 20 := hn
  have hu := symRun_sound closeRun close_at s hp (by trivial)
  let u := closeRun.res.toState s
  have pc : u.pc = if n+2 = L 0 then 0x18f8 else 0x1894 := by
    simp only [u,Result.toState,SymState.toState_pc,closeRun.res,
      E.eval,BinOp.eval,CmpOp.eval,nr,rows,inc,beq_iff_eq,small_eq (by omega : n+2 < 2^64) (by decide : L 0 < 2^64)]
    split <;> rfl
  refine ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
  split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
  · exact pc
  · refine ⟨pc,?_,?_,width,stride,cols,rows⟩
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,pr,stride,loc_row]
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,nr,inc]

theorem laws : Laws 0 plan :=
  ⟨seed_law,first_law,begin_law,add_law,sub_law,store_law,end_law⟩

end Tab0

namespace Tab1

def seedCode : List (BitVec 32) := [
  0x0005b423#32, 0x00c5b023#32, 0x01058593#32, 0xfed59ae3#32]

shrincs_block seedRun := symRun {noAlias := true} seedCode 0x191c#64 4

theorem seed_at : CodeAt signImage 0x191c#64 seedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def firstCode : List (BitVec 32) := [
  0x000285b7#32, 0xe905859b#32, 0x00b505b3#32, 0x0002a637#32, 0xa206061b#32,
  0x00c50633#32, 0x00100693#32, 0x02b00713#32, 0x18e00793#32, 0x00002837#32,
  0x8e08081b#32, 0x01600893#32, 0x0140006f#32]

shrincs_block firstRun := symRun {noAlias := true} firstCode 0x192c#64 13

theorem first_at : CodeAt signImage 0x192c#64 firstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def closeCode : List (BitVec 32) := [
  0x00168693#32, 0x010585b3#32, 0x01060633#32, 0x07168663#32]

shrincs_block closeRun := symRun {noAlias := true} closeCode 0x1960#64 4

theorem close_at : CodeAt signImage 0x1960#64 closeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def beginRowCode : List (BitVec 32) := [
  0x00000293#32, 0x00000313#32, 0x00000e93#32, 0x00060393#32, 0x00058e13#32,
  0x01c0006f#32]

shrincs_block beginRowRun := symRun {noAlias := true} beginRowCode 0x1970#64 6

theorem beginRow_at : CodeAt signImage 0x1970#64 beginRowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def storeCode : List (BitVec 32) := [
  0x0063b023#32, 0x01d3b423#32, 0x00128293#32, 0x010e0e13#32, 0x01038393#32,
  0xfcf282e3#32]

shrincs_block storeRun := symRun {noAlias := true} storeCode 0x1988#64 6

theorem store_at : CodeAt signImage 0x1988#64 storeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def plusCode : List (BitVec 32) := [
  0x2b8e3f03#32, 0x2b0e3f83#32, 0x01df0eb3#32, 0x006f8333#32, 0x01f33f33#32,
  0x01ee8eb3#32, 0xfce2e8e3#32]

shrincs_block plusRun := symRun {noAlias := true} plusCode 0x19a0#64 7

theorem plus_at : CodeAt signImage 0x19a0#64 plusCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def minusCode : List (BitVec 32) := [
  0x000e3f03#32, 0x008e3f83#32, 0x01e334b3#32, 0x009f8fb3#32, 0x41fe8eb3#32,
  0x41e30333#32, 0xfb5ff06f#32]

shrincs_block minusRun := symRun {noAlias := true} minusCode 0x19bc#64 7

theorem minus_at : CodeAt signImage 0x19bc#64 minusCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


def params (n : ℕ) (s : MachineState) : Prop :=
    s.getReg .x10 = 11529648 ∧
    s.getReg .x11 = backPtr 1 n 0 ∧
    s.getReg .x12 = loc 1 (n+1) 0 ∧
    s.getReg .x13 = iw (n+1) ∧
    s.getReg .x14 = iw (w 1) ∧
    s.getReg .x15 = iw (V 1+1) ∧
    s.getReg .x16 = iw (16*(V 1+1)) ∧
    s.getReg .x17 = iw (L 1)

def cell (n j a : ℕ) (s : MachineState) : Prop :=
  params n s ∧
    s.getReg .x5 = iw j ∧
    s.getReg .x28 = backPtr 1 n j ∧
    s.getReg .x7 = loc 1 (n+1) j ∧
    s.getReg .x6 = lo64 a ∧
    s.getReg .x29 = hi64 a

def plan : Plan where
  seed j s := s.pc = 0x191c ∧ s.getReg .x11 = loc 1 0 j ∧
    s.getReg .x12 = 1 ∧ s.getReg .x13 = loc 1 1 0 ∧ s.getReg .x10 = 11529648
  seeded s := s.pc = 0x192c ∧ s.getReg .x10 = 11529648
  row n s := s.pc = 0x1970 ∧ params n s
  col n j a s := s.pc = 0x19a0 ∧ cell n j a s
  sub n j a s := s.pc = 0x19bc ∧ cell n j a s
  store n j a s := s.pc = 0x1988 ∧ cell n j a s
  closing n s := s.pc = 0x1960 ∧ params n s
  done s := s.pc = 0x19d8 ∧ s.getReg .x10 = 11529648

theorem seed_law : SeedStep 1 plan := by
  rintro j hj s ⟨hp,ptr,one,stop,anchor⟩
  have hj' : j ≤ 397 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 1) (n := 0) (by decide) (by decide) hj
  have ho : seedRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,seedRun.res,
      Addr.eval,E.eval,ptr,BitVec.add_zero]
    exact ⟨av,bv⟩
  have hu := symRun_sound seedRun seed_at s hp ho
  let u := seedRun.res.toState s
  have pc : u.pc = if j = V 1 then 0x192c else 0x191c := by
    simp only [u,Result.toState,SymState.toState_pc,seedRun.res,
      E.eval,BinOp.eval,CmpOp.eval,ptr,stop,loc_step,bne_iff_ne,ne_eq,loc_end (by decide) hj]
    split_ifs <;> rfl
  refine ⟨_,hu,put_two ⟨rfl,rfl⟩ ?_,?_⟩
  · intro q
    simp only [Result.toState,SymState.toState_getMem,seedRun.res,
      memEval,Addr.eval,E.eval,ptr,one,BitVec.add_zero]
    rfl
  · split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
    · exact ⟨pc,anchor⟩
    · refine ⟨pc,?_,one,stop,anchor⟩
      simp only [Result.toState,SymState.toState_getReg,seedRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,loc_step]

theorem first_law : FirstRow plan := by
  rintro s ⟨hp,anchor⟩
  have hu := symRun_sound firstRun first_at s hp (by trivial)
  refine ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,rfl,anchor,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    simp only [Result.toState,SymState.toState_getReg,firstRun.res,
      RegFile.get,E.eval,BinOp.eval,anchor]
    rfl

theorem begin_law : BeginRow 1 plan := by
  rintro n _ s ⟨hp,⟨anchor,pr,nx,nr,width,cols,stride,rows⟩⟩
  have hu := symRun_sound beginRowRun beginRow_at s hp (by trivial)
  exact ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,rfl,⟨anchor,pr,nx,nr,width,cols,stride,rows⟩,rfl,pr,nx,rfl,rfl⟩

theorem add_law : AddStep 1 plan := by
  rintro n j a x hn hj s ⟨hp,⟨⟨anchor,pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,lo,hi⟩⟩ ⟨xlo,xhi⟩
  have hj' : j ≤ 397 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 1) (n := n) (by decide) (by omega) hj
  obtain ⟨al,ah⟩ := plus128 x a
  have ha : backPtr 1 n j + 688#64 = loc 1 n j := back_current _ _ _
  have hb : backPtr 1 n j + 696#64 = loc 1 n j + 8#64 := by
    rw [← ha,add_assoc];rfl
  have ho : plusRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,plusRun.res,
      Addr.eval,E.eval,ptr,ha,hb]
    exact ⟨av,bv⟩
  have hu := symRun_sound plusRun plus_at s hp ho
  let u := plusRun.res.toState s
  have cell' : cell n j (x+a) u := by
    refine ⟨⟨anchor,pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,?_,?_⟩
    · simp only [u,Result.toState,SymState.toState_getReg,plusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,ha,lo,xlo]
      exact al
    · simp only [u,Result.toState,SymState.toState_getReg,plusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,ha,hb,lo,hi,xlo,xhi]
      exact ah
  have pc : u.pc = if j < w 1 then 0x1988 else 0x19bc := by
    simp only [u,Result.toState,SymState.toState_pc,plusRun.res,
      E.eval,CmpOp.eval,ix,width,small_lt (by omega : j < 2^64) (by decide : w 1 < 2^64)]
    split <;> rfl
  refine ⟨_,hu,⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
  split <;> rename_i he <;> simp only [he,↓reduceIte] at pc <;> exact ⟨pc,cell'⟩

theorem sub_law : SubStep 1 plan := by
  rintro n j a y r hn hj hw eq hr s ⟨hp,⟨⟨anchor,pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,lo,hi⟩⟩ ⟨xlo,xhi⟩
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 1) (n := n) (j := j-w 1)
    (by decide) (by omega) (by omega)
  obtain ⟨al,ah⟩ := minus128 eq hr
  have ho : minusRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,minusRun.res,
      Addr.eval,E.eval,ptr,BitVec.add_zero,back_prev n hw]
    exact ⟨bv,av⟩
  have hu := symRun_sound minusRun minus_at s hp ho
  let u := minusRun.res.toState s
  have cell' : cell n j r u := by
    refine ⟨⟨anchor,pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,?_,?_⟩
    · simp only [u,Result.toState,SymState.toState_getReg,minusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,back_prev n hw,lo,xlo]
      exact al
    · simp only [u,Result.toState,SymState.toState_getReg,minusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,back_prev n hw,lo,hi,xlo,xhi]
      exact ah
  exact ⟨_,hu,⟨⟨rfl,rfl⟩,rfl⟩,rfl,cell'⟩

theorem store_law : StoreStep 1 plan := by
  rintro n j a hn hj s ⟨hp,⟨⟨anchor,pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,lo,hi⟩⟩
  have hj' : j ≤ 397 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 1) (by decide) hn hj
  have ho : storeRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,storeRun.res,
      Addr.eval,E.eval,dst,BitVec.add_zero]
    exact ⟨bv,av⟩
  have hu := symRun_sound storeRun store_at s hp ho
  let u := storeRun.res.toState s
  have pc : u.pc = if j = V 1 then 0x1960 else 0x19a0 := by
    simp only [u,Result.toState,SymState.toState_pc,storeRun.res,
      E.eval,BinOp.eval,CmpOp.eval,ix,cols,inc,beq_iff_eq,small_eq (by omega : j+1 < 2^64) (by decide : V 1+1 < 2^64),Nat.add_right_cancel_iff]
    split <;> rfl
  refine ⟨_,hu,put_rev ⟨rfl,rfl⟩ ?_,?_⟩
  · intro q
    simp only [Result.toState,SymState.toState_getMem,storeRun.res,
      memEval,Addr.eval,E.eval,dst,BitVec.add_zero,lo,hi]
  · split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
    · exact ⟨pc,⟨anchor,pr,nx,nr,width,cols,stride,rows⟩⟩
    · refine ⟨pc,⟨anchor,pr,nx,nr,width,cols,stride,rows⟩,?_,?_,?_,lo,hi⟩
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,ix,inc]
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,back_step]
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,dst,loc_step]

theorem end_law : EndRow 1 plan := by
  rintro n hn s ⟨hp,⟨anchor,pr,nx,nr,width,cols,stride,rows⟩⟩
  have hn' : n+1 < 22 := hn
  have hu := symRun_sound closeRun close_at s hp (by trivial)
  let u := closeRun.res.toState s
  have pc : u.pc = if n+2 = L 1 then 0x19d8 else 0x1970 := by
    simp only [u,Result.toState,SymState.toState_pc,closeRun.res,
      E.eval,BinOp.eval,CmpOp.eval,nr,rows,inc,beq_iff_eq,small_eq (by omega : n+2 < 2^64) (by decide : L 1 < 2^64)]
    split <;> rfl
  refine ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
  split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
  · exact ⟨pc,anchor⟩
  · refine ⟨pc,anchor,?_,?_,?_,width,cols,stride,rows⟩
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,pr,stride,back_row]
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,nx,stride,loc_row]
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,nr,inc]

theorem laws : Laws 1 plan :=
  ⟨seed_law,first_law,begin_law,add_law,sub_law,store_law,end_law⟩

end Tab1

namespace Tab2

def seedCode : List (BitVec 32) := [
  0x0005b423#32, 0x00c5b023#32, 0x01058593#32, 0xfed59ae3#32]

shrincs_block seedRun := symRun {noAlias := true} seedCode 0x19f4#64 4

theorem seed_at : CodeAt signImage 0x19f4#64 seedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def firstCode : List (BitVec 32) := [
  0x000505b7#32, 0xf205859b#32, 0x00b505b3#32, 0x00052637#32, 0xe206061b#32,
  0x00c50533#32, 0x00100613#32, 0x03600693#32, 0x1ba00713#32, 0x000027b7#32,
  0xba07879b#32, 0x01500813#32, 0x0140006f#32]

shrincs_block firstRun := symRun {noAlias := true} firstCode 0x1a04#64 13

theorem first_at : CodeAt signImage 0x1a04#64 firstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def closeCode : List (BitVec 32) := [
  0x00160613#32, 0x00f585b3#32, 0x00f50533#32, 0x07060663#32]

shrincs_block closeRun := symRun {noAlias := true} closeCode 0x1a38#64 4

theorem close_at : CodeAt signImage 0x1a38#64 closeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def beginRowCode : List (BitVec 32) := [
  0x00000893#32, 0x00000293#32, 0x00000e13#32, 0x00050313#32, 0x00058393#32,
  0x01c0006f#32]

shrincs_block beginRowRun := symRun {noAlias := true} beginRowCode 0x1a48#64 6

theorem beginRow_at : CodeAt signImage 0x1a48#64 beginRowCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def storeCode : List (BitVec 32) := [
  0x00533023#32, 0x01c33423#32, 0x00188893#32, 0x01038393#32, 0x01030313#32,
  0xfce882e3#32]

shrincs_block storeRun := symRun {noAlias := true} storeCode 0x1a60#64 6

theorem store_at : CodeAt signImage 0x1a60#64 storeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def plusCode : List (BitVec 32) := [
  0x3683be83#32, 0x3603bf03#32, 0x01ce8e33#32, 0x005f02b3#32, 0x01e2beb3#32,
  0x01de0e33#32, 0xfcd8e8e3#32]

shrincs_block plusRun := symRun {noAlias := true} plusCode 0x1a78#64 7

theorem plus_at : CodeAt signImage 0x1a78#64 plusCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def minusCode : List (BitVec 32) := [
  0x0003be83#32, 0x0083bf03#32, 0x01d2bfb3#32, 0x01ff0f33#32, 0x41ee0e33#32,
  0x41d282b3#32, 0xfb5ff06f#32]

shrincs_block minusRun := symRun {noAlias := true} minusCode 0x1a94#64 7

theorem minus_at : CodeAt signImage 0x1a94#64 minusCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


def params (n : ℕ) (s : MachineState) : Prop :=
    s.getReg .x11 = backPtr 2 n 0 ∧
    s.getReg .x10 = loc 2 (n+1) 0 ∧
    s.getReg .x12 = iw (n+1) ∧
    s.getReg .x13 = iw (w 2) ∧
    s.getReg .x14 = iw (V 2+1) ∧
    s.getReg .x15 = iw (16*(V 2+1)) ∧
    s.getReg .x16 = iw (L 2)

def cell (n j a : ℕ) (s : MachineState) : Prop :=
  params n s ∧
    s.getReg .x17 = iw j ∧
    s.getReg .x7 = backPtr 2 n j ∧
    s.getReg .x6 = loc 2 (n+1) j ∧
    s.getReg .x5 = lo64 a ∧
    s.getReg .x28 = hi64 a

def plan : Plan where
  seed j s := s.pc = 0x19f4 ∧ s.getReg .x11 = loc 2 0 j ∧
    s.getReg .x12 = 1 ∧ s.getReg .x13 = loc 2 1 0 ∧ s.getReg .x10 = 11529648
  seeded s := s.pc = 0x1a04 ∧ s.getReg .x10 = 11529648
  row n s := s.pc = 0x1a48 ∧ params n s
  col n j a s := s.pc = 0x1a78 ∧ cell n j a s
  sub n j a s := s.pc = 0x1a94 ∧ cell n j a s
  store n j a s := s.pc = 0x1a60 ∧ cell n j a s
  closing n s := s.pc = 0x1a38 ∧ params n s
  done s := s.pc = 0x1ab0

theorem seed_law : SeedStep 2 plan := by
  rintro j hj s ⟨hp,ptr,one,stop,anchor⟩
  have hj' : j ≤ 441 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 2) (n := 0) (by decide) (by decide) hj
  have ho : seedRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,seedRun.res,
      Addr.eval,E.eval,ptr,BitVec.add_zero]
    exact ⟨av,bv⟩
  have hu := symRun_sound seedRun seed_at s hp ho
  let u := seedRun.res.toState s
  have pc : u.pc = if j = V 2 then 0x1a04 else 0x19f4 := by
    simp only [u,Result.toState,SymState.toState_pc,seedRun.res,
      E.eval,BinOp.eval,CmpOp.eval,ptr,stop,loc_step,bne_iff_ne,ne_eq,loc_end (by decide) hj]
    split_ifs <;> rfl
  refine ⟨_,hu,put_two ⟨rfl,rfl⟩ ?_,?_⟩
  · intro q
    simp only [Result.toState,SymState.toState_getMem,seedRun.res,
      memEval,Addr.eval,E.eval,ptr,one,BitVec.add_zero]
    rfl
  · split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
    · exact ⟨pc,anchor⟩
    · refine ⟨pc,?_,one,stop,anchor⟩
      simp only [Result.toState,SymState.toState_getReg,seedRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,loc_step]

theorem first_law : FirstRow plan := by
  rintro s ⟨hp,anchor⟩
  have hu := symRun_sound firstRun first_at s hp (by trivial)
  refine ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    simp only [Result.toState,SymState.toState_getReg,firstRun.res,
      RegFile.get,E.eval,BinOp.eval,anchor]
    rfl

theorem begin_law : BeginRow 2 plan := by
  rintro n _ s ⟨hp,⟨pr,nx,nr,width,cols,stride,rows⟩⟩
  have hu := symRun_sound beginRowRun beginRow_at s hp (by trivial)
  exact ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,rfl,⟨pr,nx,nr,width,cols,stride,rows⟩,rfl,pr,nx,rfl,rfl⟩

theorem add_law : AddStep 2 plan := by
  rintro n j a x hn hj s ⟨hp,⟨⟨pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,lo,hi⟩⟩ ⟨xlo,xhi⟩
  have hj' : j ≤ 441 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 2) (n := n) (by decide) (by omega) hj
  obtain ⟨al,ah⟩ := plus128 x a
  have ha : backPtr 2 n j + 864#64 = loc 2 n j := back_current _ _ _
  have hb : backPtr 2 n j + 872#64 = loc 2 n j + 8#64 := by
    rw [← ha,add_assoc];rfl
  have ho : plusRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,plusRun.res,
      Addr.eval,E.eval,ptr,ha,hb]
    exact ⟨av,bv⟩
  have hu := symRun_sound plusRun plus_at s hp ho
  let u := plusRun.res.toState s
  have cell' : cell n j (x+a) u := by
    refine ⟨⟨pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,?_,?_⟩
    · simp only [u,Result.toState,SymState.toState_getReg,plusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,ha,lo,xlo]
      exact al
    · simp only [u,Result.toState,SymState.toState_getReg,plusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,ha,hb,lo,hi,xlo,xhi]
      exact ah
  have pc : u.pc = if j < w 2 then 0x1a60 else 0x1a94 := by
    simp only [u,Result.toState,SymState.toState_pc,plusRun.res,
      E.eval,CmpOp.eval,ix,width,small_lt (by omega : j < 2^64) (by decide : w 2 < 2^64)]
    split <;> rfl
  refine ⟨_,hu,⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
  split <;> rename_i he <;> simp only [he,↓reduceIte] at pc <;> exact ⟨pc,cell'⟩

theorem sub_law : SubStep 2 plan := by
  rintro n j a y r hn hj hw eq hr s ⟨hp,⟨⟨pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,lo,hi⟩⟩ ⟨xlo,xhi⟩
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 2) (n := n) (j := j-w 2)
    (by decide) (by omega) (by omega)
  obtain ⟨al,ah⟩ := minus128 eq hr
  have ho : minusRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,minusRun.res,
      Addr.eval,E.eval,ptr,BitVec.add_zero,back_prev n hw]
    exact ⟨bv,av⟩
  have hu := symRun_sound minusRun minus_at s hp ho
  let u := minusRun.res.toState s
  have cell' : cell n j r u := by
    refine ⟨⟨pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,?_,?_⟩
    · simp only [u,Result.toState,SymState.toState_getReg,minusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,back_prev n hw,lo,xlo]
      exact al
    · simp only [u,Result.toState,SymState.toState_getReg,minusRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,back_prev n hw,lo,hi,xlo,xhi]
      exact ah
  exact ⟨_,hu,⟨⟨rfl,rfl⟩,rfl⟩,rfl,cell'⟩

theorem store_law : StoreStep 2 plan := by
  rintro n j a hn hj s ⟨hp,⟨⟨pr,nx,nr,width,cols,stride,rows⟩,ix,ptr,dst,lo,hi⟩⟩
  have hj' : j ≤ 441 := hj
  obtain ⟨_,_,_,av,bv⟩ := loc_inside (l := 2) (by decide) hn hj
  have ho : storeRun.res.obligs s := by
    simp only [Result.obligs,Oblig.all,Oblig.holds,storeRun.res,
      Addr.eval,E.eval,dst,BitVec.add_zero]
    exact ⟨bv,av⟩
  have hu := symRun_sound storeRun store_at s hp ho
  let u := storeRun.res.toState s
  have pc : u.pc = if j = V 2 then 0x1a38 else 0x1a78 := by
    simp only [u,Result.toState,SymState.toState_pc,storeRun.res,
      E.eval,BinOp.eval,CmpOp.eval,ix,cols,inc,beq_iff_eq,small_eq (by omega : j+1 < 2^64) (by decide : V 2+1 < 2^64),Nat.add_right_cancel_iff]
    split <;> rfl
  refine ⟨_,hu,put_rev ⟨rfl,rfl⟩ ?_,?_⟩
  · intro q
    simp only [Result.toState,SymState.toState_getMem,storeRun.res,
      memEval,Addr.eval,E.eval,dst,BitVec.add_zero,lo,hi]
  · split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
    · exact ⟨pc,⟨pr,nx,nr,width,cols,stride,rows⟩⟩
    · refine ⟨pc,⟨pr,nx,nr,width,cols,stride,rows⟩,?_,?_,?_,lo,hi⟩
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,ix,inc]
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,ptr,back_step]
      · simp only [Result.toState,SymState.toState_getReg,storeRun.res,
      RegFile.get,E.eval,BinOp.eval,dst,loc_step]

theorem end_law : EndRow 2 plan := by
  rintro n hn s ⟨hp,⟨pr,nx,nr,width,cols,stride,rows⟩⟩
  have hn' : n+1 < 21 := hn
  have hu := symRun_sound closeRun close_at s hp (by trivial)
  let u := closeRun.res.toState s
  have pc : u.pc = if n+2 = L 2 then 0x1ab0 else 0x1a48 := by
    simp only [u,Result.toState,SymState.toState_pc,closeRun.res,
      E.eval,BinOp.eval,CmpOp.eval,nr,rows,inc,beq_iff_eq,small_eq (by omega : n+2 < 2^64) (by decide : L 2 < 2^64)]
    split <;> rfl
  refine ⟨_,_,hu,by decide,⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
  split <;> rename_i he <;> simp only [he,↓reduceIte] at pc
  · exact pc
  · refine ⟨pc,?_,?_,?_,width,cols,stride,rows⟩
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,pr,stride,back_row]
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,nx,stride,loc_row]
    · simp only [Result.toState,SymState.toState_getReg,closeRun.res,
      RegFile.get,E.eval,BinOp.eval,nr,inc]

theorem laws : Laws 2 plan :=
  ⟨seed_law,first_law,begin_law,add_law,sub_law,store_law,end_law⟩

end Tab2

def enterCode : List (BitVec 32) := [
  0xfe010113#32, 0x00113c23#32, 0x00813823#32, 0x00913423#32, 0x02010413#32,
  0x00aff537#32, 0xdb050513#32, 0x00100593#32, 0x00002637#32, 0x0106061b#32,
  0x00c50633#32]

shrincs_block enterRun := symRun {noAlias := true} enterCode 0x1828#64 11

theorem enter_at : CodeAt signImage 0x1828#64 enterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def secondCode : List (BitVec 32) := [
  0x00aff537#32, 0xdb050513#32, 0x000285b7#32, 0x1405859b#32, 0x00b505b3#32,
  0x00100613#32, 0x0002a6b7#32, 0xa206869b#32, 0x00d506b3#32]

shrincs_block secondRun := symRun {noAlias := true} secondCode 0x18f8#64 9

theorem second_at : CodeAt signImage 0x18f8#64 secondCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def thirdCode : List (BitVec 32) := [
  0x000505b7#32, 0x2805859b#32, 0x00b505b3#32, 0x00100613#32, 0x000526b7#32,
  0xe206869b#32, 0x00d506b3#32]

shrincs_block thirdRun := symRun {noAlias := true} thirdCode 0x19d8#64 7

theorem third_at : CodeAt signImage 0x19d8#64 thirdCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def finishCode : List (BitVec 32) := [
  0x01813083#32, 0x01013403#32, 0x00813483#32, 0x02010113#32, 0x00008067#32]

shrincs_block finishRun := symRun {noAlias := true} finishCode 0x1ab0#64 5

theorem finish_at : CodeAt signImage 0x1ab0#64 finishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


structure Spill (s : MachineState) : Prop where
  sp : s.getReg .x2 = 16769440
  base : s.getReg .x19 = 16769544
  link : s.getMem 16769464 = 0x10f4
  fp : s.getMem 16769456 = 16773152

theorem Spill.keep {s u : MachineState} {l : ℕ} (h : Spill s)
    (hl : l < 3) (m : Band l s u) : Spill u := by
  have := (size hl).2.2.2.2.2.2
  exact ⟨m.sp.trans h.sp,m.base.trans h.base,
    (m.mem _ (Or.inr (by change _ ≤ 16769464;omega))).trans h.link,
    (m.mem _ (Or.inr (by change _ ≤ 16769456;omega))).trans h.fp⟩

theorem Band.out {s u : MachineState} {l : ℕ}
    (m : Band l s u) (hl : l < 3) : prefixChanged s u := by
  have := (size hl).2.2.2.2.2.2
  have low : 11529648 ≤ tableBase l := by interval_cases l <;> decide
  intro p hp
  exact m.mem p (by simp at hp;omega)

theorem Band.previous {s u : MachineState} {l k : ℕ}
    (m : Band l s u) (hl : l < 3) (hk : k < l) (h : Book s k) : Book u k := by
  have sep : tableBase k + 164160 ≤ tableBase l := by
    interval_cases l <;> interval_cases k <;> decide
  intro n hn j hj
  have e := loc_inside (by omega : k < 3) hn hj
  rw [cellHolds,m.mem _ (Or.inl (by omega)),m.mem _ (Or.inl (by omega))]
  exact h n hn j hj

def pushed (s : MachineState) (p : Word) :=
  if p = 16769448 then s.getReg .x9 else if p = 16769456 then s.getReg .x8
  else if p = 16769464 then s.getReg .x1 else s.getMem p

theorem entry {s : MachineState} (hp : s.pc = 0x1828) (hr : s.getReg .x1 = 0x10f4)
    (hs : s.getReg .x2 = 16769472) (hf : s.getReg .x8 = 16773152)
    (hb : s.getReg .x19 = 16769544) :
    ∃ u, Steps signImage s 11 11 u ∧ Tab0.plan.seed 0 u ∧ Spill u ∧ prefixChanged s u := by
  have ho : enterRun.res.obligs s := by
    simp only [Result.obligs,enterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have hu := symRun_sound enterRun enter_at s hp ho
  have m (p : Word) : (enterRun.res.toState s).getMem p = pushed s p := by
    simp only [Result.toState,SymState.toState_getMem,enterRun.res,memEval,Addr.eval,E.eval,hs]
    rfl
  refine ⟨_,hu,⟨rfl,rfl,rfl,rfl⟩,⟨?_,hb,?_,?_⟩,?_⟩
  · simp only [Result.toState,SymState.toState_getReg,enterRun.res,RegFile.get,E.eval,
      BinOp.eval,hs]
    rfl
  · rw [m,pushed,if_neg (by decide),if_neg (by decide),if_pos rfl];exact hr
  · rw [m,pushed,if_neg (by decide),if_pos rfl];exact hf
  · intro p ph
    have hw : p.toNat < 16769440 ∨ 16769472 ≤ p.toNat := ph (16769440,16769472) (by simp)
    rw [m,pushed]
    split_ifs <;> first | rfl | (exfalso;subst p;revert hw;decide)

theorem next_table {s : MachineState} (h : Tab0.plan.done s) :
    ∃ u, Steps signImage s 9 9 u ∧ Tab1.plan.seed 0 u ∧ Plain s u := by
  have hu := symRun_sound secondRun second_at s h (by trivial)
  exact ⟨_,hu,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem last_table {s : MachineState} (h : Tab1.plan.done s) :
    ∃ u, Steps signImage s 7 7 u ∧ Tab2.plan.seed 0 u ∧ Plain s u := by
  obtain ⟨hp,anchor⟩ := h
  have hu := symRun_sound thirdRun third_at s hp (by trivial)
  refine ⟨_,hu,⟨rfl,?_,rfl,?_,anchor⟩,⟨rfl,rfl⟩,rfl⟩
  all_goals
    simp only [Result.toState,SymState.toState_getReg,thirdRun.res,RegFile.get,E.eval,
      BinOp.eval,anchor]
    rfl

theorem leave {s : MachineState} (hp : Tab2.plan.done s) (h : Spill s) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = 0x10f4 ∧ u.getReg .x2 = 16769472 ∧
      u.getReg .x8 = 16773152 ∧ u.getReg .x19 = 16769544 ∧ u.mem = s.mem := by
  have ho : finishRun.res.obligs s := by
    simp only [Result.obligs,finishRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp]
    decide
  have hu := symRun_sound finishRun finish_at s hp ho
  refine ⟨_,hu,?_,?_,?_,h.base,rfl⟩
  · simp only [Result.toState,SymState.toState_pc,finishRun.res,E.eval,BinOp.eval,h.sp]
    change s.getMem 16769464 &&& _ = _
    rw [h.link];rfl
  · simp only [Result.toState,SymState.toState_getReg,finishRun.res,RegFile.get,E.eval,
      BinOp.eval,h.sp]
    rfl
  · simp only [Result.toState,SymState.toState_getReg,finishRun.res,RegFile.get,E.eval,h.sp]
    exact h.fp

theorem producer : PrefixSpec 544989 := by
  intro s hp hr hs hf hb
  obtain ⟨v,hv,cv,sv,mv⟩ := entry hp hr hs hf hb
  obtain ⟨x,k,hx,hk,mx,bx,cx⟩ := build (by decide) Tab0.laws cv
  obtain ⟨y,hy,cy,my⟩ := next_table cx
  obtain ⟨z,d,hz,hd,mz,bz,cz⟩ := build (by decide) Tab1.laws cy
  obtain ⟨t,ht,ct,mt⟩ := last_table cz
  obtain ⟨r,f,hr,hf,mr,br,cr⟩ := build (by decide) Tab2.laws ct
  have m1 := my.band.trans mz
  have m2 := mt.band.trans mr
  have sx := sv.keep (by decide) mx
  have sz := sx.keep (by decide) m1
  have sr := sz.keep (by decide) m2
  obtain ⟨u,hu,pu,su,fu,bu,mu⟩ := leave cr sr
  have b1 := m1.previous (by decide) (by decide) bx
  have b2 := m2.previous (by decide) (by decide) b1
  have b3 := m2.previous (by decide) (by decide) bz
  have books : Books r := by
    intro l hl
    interval_cases l
    · exact b2
    · exact b3
    · exact br
    · exact b3
  refine ⟨_,_,(((((hv.trans hx).trans hy).trans hz).trans ht).trans hr).trans hu,
    ?_,pu,su,fu,bu,books.keep (fun p _ _ => congrFun mu p),?_⟩
  · change k ≤ 197197 at hk
    change d ≤ 168977 at hd
    change f ≤ 178783 at hf
    omega
  · intro p ph
    exact (congrFun mu p).trans (((m2.out (by decide)) p ph).trans
      (((m1.out (by decide)) p ph).trans (((mx.out (by decide)) p ph).trans (mv p ph))))

end Prefix

theorem initialization (sk : SecretKey) (m : Message) :
    InitSpec (TopData sk m) (region (skSeedOf sk)) sk m 673138 :=
  init_of_prefix Prefix.producer

theorem signer {sk : SecretKey} {m : Message} {T A : ℕ}
    (top : TopSpec (TopData sk m) sk m T)
    (att : ∀ t, AttemptSpec (region (skSeedOf sk) t) (skSeedOf sk) t m A)
    (bound : T + 673138 + 190 + scanLimit A + 42 < CYCLE_LIMIT) :
    Body .sign (sk,m) := sign_body top (initialization sk m) att bound

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Init

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.CycleBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795 (skSeedOf REJ_CAP)
open Contest ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def used (T A : ℕ) := T + 673138 + 190 + scanLimit A + 42
def fixed := 673138 + 190 + 258 * 2^CAP_POW + 3014 * (REJ_CAP+1) + 1 + 42
def available := CYCLE_LIMIT - 1 - fixed
def allowance (T : ℕ) := (available - T) / (REJ_CAP+1)

theorem numbers :
    REJ_CAP+1 = 26 ∧ 2^CAP_POW = 67108864 ∧ CYCLE_LIMIT = 68719476736 ∧
    fixed = 17314838647 ∧ available = 51404638088 := by decide

theorem used_exact (T A : ℕ) :
    used T A = fixed + T + (REJ_CAP+1)*A := by
  rw [used,scanLimit_exact,numbers.1,numbers.2.2.2.1]
  omega

theorem fits_iff (T A : ℕ) :
    used T A < CYCLE_LIMIT ↔ T + 26*A ≤ 51404638088 := by
  rw [used_exact,numbers.1,numbers.2.2.2.1,numbers.2.2.1]
  omega

/-- The first conjunct is necessary. Natural subtraction truncates to zero
when T alone has exceeded the available budget. -/
theorem allowance_iff (T A : ℕ) :
    used T A < CYCLE_LIMIT ↔ T ≤ available ∧ A ≤ allowance T := by
  rw [fits_iff,allowance,numbers.2.2.2.2,numbers.1]
  omega

theorem allowance_sharp {T : ℕ} (hT : T ≤ available) :
    used T (allowance T) < CYCLE_LIMIT ∧
    CYCLE_LIMIT ≤ used T (allowance T + 1) ∧
    1 ≤ CYCLE_LIMIT - used T (allowance T) ∧
    CYCLE_LIMIT - used T (allowance T) ≤ REJ_CAP+1 := by
  have f := (allowance_iff _ _).mpr ⟨hT,le_rfl⟩
  have g : ¬used T (allowance T + 1) < CYCLE_LIMIT := by rw [allowance_iff];omega
  rw [used_exact,numbers.1] at f g
  rw [used_exact,used_exact,numbers.1]
  omega

theorem absolute_max :
    allowance 0 = 1977101464 ∧ used 0 1977101464 + 25 = CYCLE_LIMIT ∧
      CYCLE_LIMIT + 1 = used 0 1977101465 := by decide

theorem body {sk : SecretKey} {m : Message} {T A : ℕ}
    (top : TopSpec (Init.TopData sk m) sk m T)
    (att : ∀ t, AttemptSpec (Init.region (skSeedOf sk) t) (skSeedOf sk) t m A)
    (hT : T ≤ available) (hA : A ≤ allowance T) :
    Body .sign (sk,m) :=
  Init.signer top att ((allowance_iff T A).mpr ⟨hT,hA⟩)


/-! Last-trial control flow on the concrete machine. -/
section
variable {R : Region} {t : Top} {m : Message} {r : Salt} {left l : ℕ}
    {a : Tops} {b : Pairs} {s : MachineState} {d : Digest}

theorem last_miss (h : Ready R t m r (2^26-1) left a b s) (hp : s.pc = 0x12d0) :
    ∃ u, Steps signImage s 4 4 u ∧ Done u none := by
  obtain ⟨v,hv,pv,cv⟩ := advance h hp (by decide)
  obtain ⟨u,hu,cu⟩ := fail_steps v pv cv.frame
  exact ⟨u,hv.trans hu,cu⟩

theorem last_fail (h : Failed R t m r (2^26-1) left a b d s l) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ (if left = 0 then 7 else 34) ∧ Done u none := by
  cases left with
  | zero =>
    obtain ⟨u,hu,cu⟩ := exhausted h
    exact ⟨u,_,hu,le_rfl,cu⟩
  | succ j =>
    obtain ⟨v,k,hv,hk,pv,cv⟩ := restart h (by decide)
    obtain ⟨u,hu,cu⟩ := fail_steps v pv cv.frame
    exact ⟨u,_,hv.trans hu,Nat.add_le_add_right hk 1,cu⟩

theorem last_success {x : Sig}
    (h : AttemptResult R t m r (current 1) left a b d s (.inr x)) :
    ∃ u, Steps signImage s 4 4 u ∧ Done u (some x) :=
  accept_steps s h.1 h.2.1 h.2.2.1 x h.2.2.2

end

theorem last_index : (current 1).val = 67108863 := by rfl

theorem retry_drop (A f j : ℕ) :
    limit A (f+1) (j+1) = 258 + (A+3014) + limit A f j := by
  unfold limit
  rw [Nat.mul_succ (A + 3014) (j+1)]
  omega

theorem no_retries (A f : ℕ) : limit A f 0 = 258*f + (A+3014) + 1 := by
  simp [limit]

theorem last_covered (A : ℕ) :
    255 + 4 ≤ limit A 1 0 ∧
    255 + 2981 + A + 4 ≤ limit A 1 0 ∧
    255 + 2981 + A + 7 ≤ limit A 1 0 ∧
    255 + 2981 + A + 34 ≤ limit A 1 0 := by
  rw [no_retries];omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.CycleBudget

/-!
Compression counts for fixed answer functions give a scale for the
machine budget. They do not imply a machine simulation with arbitrary
answers to repeated queries.
-/
namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.CycleBudget
open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure
  compBlocks_hQuery evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2769 (fullU)
open Contest
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def layer (l : ℕ) := treeBase l + HB l + mT l + 1
def attemptBlocks := FTS_BUILD + CR 0 + layer 0 + layer 1 + layer 2 + 154

theorem block_numbers : layer 0 = 1700007 ∧ layer 1 = 2027471 ∧ layer 2 = 2038484 ∧
    attemptBlocks = 7164177 ∧ 130 * attemptBlocks = 931343010 := by decide

private theorem skip_cost (h : Hash) (inp : ℕ → Query) (one : ∀ i, (inp i).blocks = 1) (target : ℕ) :
    ∀ fuel start k, compBlocks h
       (searchSkipM inp (hit 0 target) (HT.validDigits 0) fuel start k) ≤ fuel
  | 0, _, _ => by rw [searchSkipM,compBlocks_pure]
  | fuel+1, start, k => by
    rw [searchSkipM.eq_def]
    dsimp only
    rw [compBlocks_bind,compBlocks_hQuery,evalWithAnswerFn_hQuery,one,Nat.add_comm 1]
    apply Nat.add_le_add_right
    have next := skip_cost h inp one target fuel (start+1)
    cases hh : hit 0 target (h (inp start)) with
    | none => exact next k
    | some word =>
      dsimp only
      split
      · rw [compBlocks_pure]; exact Nat.zero_le _
      · cases k with
        | zero => rw [compBlocks_pure]; exact Nat.zero_le _
        | succ k => exact next k

theorem counter_cost (h : Hash) (p : Pos) (sib : Node) (roots : Node × Node) :
    compBlocks h (counterM p sib roots) ≤ CR 0 := skip_cost h (fun i => asQuery (HT.wordBlock p 0 i roots)) (fun _ => rfl) _ _ _ _

private theorem cache_step {h : Hash} {seed : Seed} {p : Pos} {l : ℕ} {s : Contest.Saved}
    {ds : List ℕ} {above : Node} {x : Option (OpenLayer × List ℕ)}
    (he : evalWithAnswerFn h (cachedTreeM seed p l s ds above) = x)
    (hl : l < 3) (hd : DigitsLt l ds) :
    compBlocks h (cachedTreeM seed p l s ds above) + savedBill p l ≤ layer l ∧
    ∀ o ys, x = some (o,ys) → DigitsLt (l+1) ys := by
  refine ⟨Offers.cached_hard h seed p hl s ds hd above,?_⟩
  intro o ys e
  apply valid_digits_lt
  rw [← he, cachedTreeM, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at e
  generalize eq : evalWithAnswerFn h (fullU ..) = out at e
  cases out with
  | none => cases e
  | some q =>
    obtain ⟨-,zs,hy,hok⟩ := SearchProof.up_good h _ p l _ q eq
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ask, evalWithAnswerFn_hQuery, hy,
      Option.getD_some, Option.some.injEq, Prod.mk.injEq] at e
    exact e.2 ▸ hok

private theorem save_le_layer (p : Pos) {l : ℕ} (hl : l < 3) :
    savedBill p l ≤ layer l := by
  refine (saved_bound p l).trans ?_
  interval_cases l <;> decide

attribute [local irreducible] attemptM saveM ftsSignM cachedTreeM siblingM openTopM counterM encode

theorem attempt_blocks_le (h : Hash) (seed : Seed) (t : Top) (n : Nonce) (d : Digest) :
    compBlocks h (attemptM seed t n d) ≤ attemptBlocks := by
  have h0 := save_le_layer d.1 (l := 0) (by decide)
  have h1 := save_le_layer d.1 (l := 1) (by decide)
  have h2 := save_le_layer d.1 (l := 2) (by decide)
  rw [attemptM, compBlocks_bind, saved_cost, compBlocks_bind, sign_compressions,
    compBlocks_bind,attemptBlocks,FTS_BUILD]
  have hctr := counter_cost h d.1 (evalWithAnswerFn h (saveM seed d.1 0)).leaf.node
    (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots
  generalize hx : evalWithAnswerFn h (counterM ..) = x
  rcases x with _|⟨ctr,ds⟩
  · rw [compBlocks_pure];omega
  have hd := valid_digits_lt (counter_spec h _ _ _ hx).2.1
  dsimp only
  rw [compBlocks_bind, saved_cost, compBlocks_bind]
  generalize ha : evalWithAnswerFn h (cachedTreeM ..) = a
  obtain ⟨ca,va⟩ := cache_step ha (by decide) hd
  rcases a with _|⟨a,u⟩
  · rw [compBlocks_pure];omega
  dsimp only
  rw [compBlocks_bind, saved_cost, compBlocks_bind]
  generalize hb : evalWithAnswerFn h (cachedTreeM ..) = b
  obtain ⟨cb,vb⟩ := cache_step hb (by decide) (va a u rfl)
  rcases b with _|⟨b,v⟩
  · rw [compBlocks_pure];omega
  dsimp only
  rw [compBlocks_bind,sibling_top_cost,compBlocks_bind]
  generalize hc : evalWithAnswerFn h (cachedTreeM ..) = c
  obtain ⟨cc,-⟩ := cache_step hc (by decide) (vb b v rfl)
  rcases c with _|⟨c,z⟩
  · rw [compBlocks_pure];omega
  dsimp only
  rw [compBlocks_bind,compBlocks_pure]
  have ho := openTop_cost h t d.1 z
  omega

theorem remaining_iff (T ordinary : ℕ) :
    used T (ordinary + ORACLE_QUERY_RISCV_CYCLES * attemptBlocks) < CYCLE_LIMIT ↔
      T + 26 * ordinary ≤ 27189719828 := by
  rw [fits_iff,ORACLE_QUERY_RISCV_CYCLES,block_numbers.2.2.2.2];omega

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795 (skSeedOf REJ_CAP)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan

/-- One way of supplying the cost part of the remaining machine proof.
The ideal fixed-function theorem above gives a candidate block budget.
The machine must still establish it along arbitrary oracle paths. -/
theorem attempt_of_cost {R : Region} {seed : Seed} {t : Top} {m : Message}
    {ordinary blocks steps : ℕ} (hs : steps ≤ ordinary + ORACLE_QUERY_RISCV_CYCLES * blocks)
    (machine : ∀ (r : Salt) (i : Trial) (left : ℕ) (a : Tops) (b : Pairs)
        (d : Digest) (s : MachineState),
      left ≤ REJ_CAP → AttemptEntry R t m r i left a b d s →
      SimRun signImage s (attemptM seed t (trialNonce r i) d) steps
        (fun u y fee => AttemptResult R t m r i left a b d u y ∧
          fee.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * fee.blocks + ordinary ∧
          fee.blocks ≤ blocks)) :
    AttemptSpec R seed t m (ordinary + ORACLE_QUERY_RISCV_CYCLES * blocks) := by
  intro r i left a b d s hp he
  refine (machine r i left a b d s hp he).conseq hs ?_
  rintro u y fee ⟨hy,hc,hb⟩ -
  refine ⟨hy,hc.trans ?_⟩
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _

theorem body_of_attempt_cap {sk : SecretKey} {m : Message} {T ordinary : ℕ}
    (top : TopSpec (Init.TopData sk m) sk m T)
    (att : ∀ t, AttemptSpec (Init.region (skSeedOf sk) t) (skSeedOf sk) t m
      (ordinary + ORACLE_QUERY_RISCV_CYCLES * attemptBlocks))
    (h : T + 26 * ordinary ≤ 27189719828) :
    Body .sign (sk,m) :=
  Init.signer top att ((remaining_iff T ordinary).mpr h)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.CycleBudget

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot.Field
open S2769 (P_F polyAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace LeafHorner

/-- The signer's coefficient array is shared by its four layers. -/
def coeffPtr (i : ℕ) : Word := Routing.cell 362056 (3*i)

theorem coeff_addr {i : ℕ} (hi : i < 25) : (coeffPtr i).toNat = 362056+24*i := by
  simp only [coeffPtr,Routing.cell,BitVec.toNat_add,BitVec.toNat_ofNat,show (362056 : Word).toNat = 362056 by rfl]
  omega

theorem coeff_mid {i : ℕ} (hi : i < 25) : (coeffPtr i+8#64).toNat = 362064+24*i := by
  rw [BitVec.toNat_add,coeff_addr hi,show (8#64).toNat = 8 by rfl]
  omega

theorem coeff_high {i : ℕ} (hi : i < 25) : (coeffPtr i+16#64).toNat = 362072+24*i := by
  rw [BitVec.toNat_add,coeff_addr hi,show (16#64).toNat = 16 by rfl]
  omega

structure CoeffAt (s : MachineState) (co : List ℕ) : Prop where
  length : 1 ≤ co.length ∧ co.length ≤ 25
  bounded : ∀ i, i < co.length → co.getD i 0 < P_F
  data : ∀ i, i < co.length → VerifyInput.ValueAt s (coeffPtr i) (co.getD i 0)

theorem CoeffAt.keep {s u : MachineState} {co : List ℕ} (h : CoeffAt s co) (hm : u.mem = s.mem) :
    CoeffAt u co :=
  ⟨h.length,h.bounded,fun i hi => by
    have data := h.data i hi
    exact ⟨(congrFun hm _).trans data.low,(congrFun hm _).trans data.mid,
      (congrArg BitVec.toNat (congrFun hm _)).trans data.high⟩⟩

/-- 8 instructions, 14 ordinary cycles. -/
def polyLoadCode : List (BitVec 32) := [
  0xff063803#32, 0xff863883#32, 0x00063283#32, 0x02b7b333#32, 0x02b787b3#32,
  0x01078833#32, 0x00f837b3#32, 0x00f307b3#32]

shrincs_block polyLoadRun := symRun {noAlias := true} polyLoadCode 0x337c#64 8

theorem polyLoad_at : CodeAt signImage 0x337c#64 polyLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 16 ordinary cycles. -/
def polyMidCode : List (BitVec 32) := [
  0x01877333#32, 0x02b333b3#32, 0x02b30333#32, 0x0188fe33#32, 0x01c30e33#32,
  0x006e3333#32, 0x00638333#32, 0x00fe03b3#32, 0x01c3b7b3#32, 0x00f307b3#32]

shrincs_block polyMidRun := symRun {noAlias := true} polyMidCode 0x339c#64 10

theorem polyMid_at : CodeAt signImage 0x339c#64 polyMidCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 16 ordinary cycles. -/
def polyHighCode : List (BitVec 32) := [
  0x03975713#32, 0x00769693#32, 0x00e6e6b3#32, 0x02b686b3#32, 0x0398d713#32,
  0x00729293#32, 0x00e2e733#32, 0x00d706b3#32, 0x0393d713#32, 0x00779793#32,
  0x00f76733#32, 0x00e687b3#32, 0x0183f733#32]

shrincs_block polyHighRun := symRun {noAlias := true} polyHighCode 0x33c4#64 13

theorem polyHigh_at : CodeAt signImage 0x33c4#64 polyHighCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 10 ordinary cycles. -/
def polyRoughCode : List (BitVec 32) := [
  0x03b7d6b3#32, 0x00369893#32, 0x40d886b3#32, 0x00d806b3#32, 0x0106b833#32,
  0x01070733#32, 0xf1871ee3#32]

shrincs_block polyRoughRun := symRun {noAlias := true} polyRoughCode 0x33f8#64 7

theorem polyRough_at : CodeAt signImage 0x33f8#64 polyRoughCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def polyLargeCode : List (BitVec 32) := [
  0xff96b813#32, 0x00184813#32, 0xf15ff06f#32]

shrincs_block polyLargeRun := symRun {noAlias := true} polyLargeCode 0x3414#64 3

theorem polyLarge_at : CodeAt signImage 0x3414#64 polyLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def polySmallCode : List (BitVec 32) := [
  0x03975813#32]

shrincs_block polySmallRun := symRun {noAlias := true} polySmallCode 0x332c#64 1

theorem polySmall_at : CodeAt signImage 0x332c#64 polySmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 11 ordinary cycles. -/
def polyAdjustCode : List (BitVec 32) := [
  0xfff50513#32, 0x03b7f7b3#32, 0xf7a78893#32, 0x0018b893#32, 0x0108f833#32,
  0x41000833#32, 0x00f868b3#32, 0x00787793#32]

shrincs_block polyAdjustRun := symRun {noAlias := true} polyAdjustCode 0x3330#64 8

theorem polyAdjust_at : CodeAt signImage 0x3330#64 polyAdjustCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def polyFinishCode : List (BitVec 32) := [
  0x00f687b3#32, 0x00d7b6b3#32, 0x00d706b3#32, 0x0396d713#32, 0x00e888b3#32,
  0x0186f6b3#32, 0x03989713#32, 0x00d76733#32, 0x0078d693#32, 0xfe860613#32,
  0x0a050a63#32]

shrincs_block polyFinishRun := symRun {noAlias := true} polyFinishCode 0x3350#64 11

theorem polyFinish_at : CodeAt signImage 0x3350#64 polyFinishCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def polySetCode : List (BitVec 32) := [
  0x00000793#32, 0x00000713#32, 0x00000693#32, 0xd2043583#32, 0x00bb85b3#32,
  0x00351613#32, 0x00551813#32, 0x40c80633#32, 0x00058837#32, 0x64880813#32,
  0x00c80633#32, 0xff860613#32, 0x0540006f#32]

shrincs_block polySetRun := symRun {noAlias := true} polySetCode 0x32f8#64 13

theorem polySet_at : CodeAt signImage 0x32f8#64 polySetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def changingRegs : List Reg := [.x5,.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x28]
structure Preserves (s u : MachineState) : Prop where
  regs : RegsPreserved changingRegs s u
  mem : u.mem = s.mem

theorem Preserves.trans {s u v : MachineState} (h : Preserves s u) (k : Preserves u v) :
    Preserves s v := ⟨fun r hr => (k.regs r hr).trans (h.regs r hr),k.mem.trans h.mem⟩

structure Acc (s : MachineState) (x : ℕ) : Prop where
  lo : s.getReg .x15 = lo64 x
  mid : s.getReg .x14 = hi64 x
  hi : s.getReg .x13 = highBit x

structure Loaded (s : MachineState) (x d : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x339c
  lo : s.getReg .x16 = macLo (lo64 x) w (lo64 d)
  carry : s.getReg .x15 = macHi (lo64 x) w (lo64 d)
  mx : s.getReg .x14 = hi64 x
  hx : s.getReg .x13 = highBit x
  md : s.getReg .x17 = hi64 d
  hd : s.getReg .x5 = highBit d

theorem load_digit {s : MachineState} {i d x : ℕ} {w : Word}
    (hi : i < 25) (hp : s.pc = 0x337c) (hs : s.getReg .x12 = coeffPtr i + 16#64)
    (hw : s.getReg .x11 = w) (ha : Acc s x) (hd : VerifyInput.ValueAt s (coeffPtr i) d) :
    ∃ u, Steps signImage s 8 14 u ∧ Preserves s u ∧ Loaded u x d w := by
  have h0 : s.getReg .x12 + 18446744073709551600#64 = coeffPtr i := by
    rw [hs,add_assoc];exact add_zero _
  have h1 : s.getReg .x12 + 18446744073709551608#64 = coeffPtr i+8#64 := by
    rw [hs,add_assoc];rfl
  have v0 : accessValid (coeffPtr i) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_addr hi] <;> (try unfold MEMORY_BYTES) <;> omega
  have v1 : accessValid (coeffPtr i+8#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_mid hi] <;> (try unfold MEMORY_BYTES) <;> omega
  have v2 : accessValid (s.getReg .x12) 8 = true := by
    rw [hs];apply accessValid_of_nat <;> rw [coeff_high hi] <;> (try unfold MEMORY_BYTES) <;> omega
  have ho : polyLoadRun.res.obligs s := by
    simp only [Result.obligs,polyLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0:Word) by rfl,add_zero,h0,h1,v0,v1,v2]
    trivial
  refine ⟨_,symRun_sound polyLoadRun polyLoad_at s hp ho,⟨?_,rfl⟩,rfl,?_,?_,ha.mid,ha.hi,?_,?_⟩
  · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,polyLoadRun.res,RegFile.get,E.eval,
      BinOp.eval,ha.lo,hw,h0,hd.low];rfl
  · simp only [Result.toState,SymState.toState_getReg,polyLoadRun.res,RegFile.get,E.eval,
      BinOp.eval,ha.lo,hw,h0,hd.low];rfl
  · change s.getMem (s.getReg .x12 + 18446744073709551608#64) = _
    rw [h1,hd.mid]
  · simp only [Result.toState,SymState.toState_getReg,polyLoadRun.res,RegFile.get,E.eval,hs]
    rw [highBit,← hd.high,BitVec.ofNat_toNat,BitVec.setWidth_eq]

structure Crossed (s : MachineState) (x d : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x33c4
  lo : s.getReg .x16 = macLo (lo64 x) w (lo64 d)
  mid : s.getReg .x7 = cross x d w
  carry : s.getReg .x15 = highCross x d w
  mx : s.getReg .x14 = hi64 x
  hx : s.getReg .x13 = highBit x
  md : s.getReg .x17 = hi64 d
  hd : s.getReg .x5 = highBit d

theorem mul_mid {s : MachineState} {x d : ℕ} {w : Word} (hw : s.getReg .x11 = w)
    (hm : s.getReg .x24 = mask57) (h : Loaded s x d w) :
    ∃ u, Steps signImage s 10 16 u ∧ Preserves s u ∧ Crossed u x d w := by
  refine ⟨_,symRun_sound polyMidRun polyMid_at s h.pc (by trivial),⟨?_,rfl⟩,
    rfl,h.lo,?_,?_,h.mx,h.hx,h.md,h.hd⟩
  · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,polyMidRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mx,h.md,hm,hw,h.carry];rfl
  · simp only [Result.toState,SymState.toState_getReg,polyMidRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mx,h.md,hm,hw,h.carry];rfl

structure Product (s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = 0x33f8
  lo : s.getReg .x16 = lo64 (n%2^121)
  mid : s.getReg .x14 = hi64 (n%2^121)
  hi : (s.getReg .x15).toNat = n/2^121

theorem mul_high {s : MachineState} {x d : ℕ} {w : Word}
    (hx : x < P_F) (hd : d < P_F) (hw : w.toNat ≤ 264) (hr : s.getReg .x11 = w)
    (hm : s.getReg .x24 = mask57) (h : Crossed s x d w) :
    ∃ u, Steps signImage s 13 16 u ∧ Preserves s u ∧ Product u (d+w.toNat*x) := by
  obtain ⟨a,b,c⟩ := mac_value hx hd hw
  refine ⟨_,symRun_sound polyHighRun polyHigh_at s h.pc (by trivial),⟨?_,rfl⟩,
    rfl,h.lo.trans a,?_,?_⟩
  · intro r hn;cases r <;> simp [changingRegs] at hn <;> rfl
  · simp only [Result.toState,SymState.toState_getReg,polyHighRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mid,hm];exact b
  · simp only [Result.toState,SymState.toState_getReg,polyHighRun.res,RegFile.get,E.eval,
      BinOp.eval,h.mx,h.md,h.hx,h.hd,hr,h.carry,h.mid]
    rw [← c]
    rw [show (57#64).toNat % 64 = 57 from rfl,BitVec.or_comm (cross x d w >>> 57)]
    rfl


def branch (n : ℕ) : Word := if hi64 (rough n) = mask57 then 0x3414 else 0x332c

structure Uncorrected (s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = branch n
  lo : s.getReg .x13 = lo64 (rough n)
  mid : s.getReg .x14 = hi64 (rough n)
  hi : (s.getReg .x15).toNat = n/2^121

theorem estimate {s : MachineState} {n : ℕ} (h : Product s n) (hn : n < P_F*2^32)
    (hm : s.getReg .x24 = mask57) (hd : s.getReg .x27 = 135#64) :
    ∃ u, Steps signImage s 7 10 u ∧ Preserves s u ∧ Uncorrected u n := by
  let u := polyRoughRun.res.toState s
  obtain ⟨hl,hb⟩ := rough_words hn (quotient h.hi).1
  have hx : u.getReg .x13 = lo64 (rough n) := by
    simp only [u,Result.toState,SymState.toState_getReg,polyRoughRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,hd]
    exact hl
  have hy : u.getReg .x14 = hi64 (rough n) := by
    simp only [u,Result.toState,SymState.toState_getReg,polyRoughRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,h.mid,hd]
    exact hb
  refine ⟨u,symRun_sound polyRoughRun polyRough_at s h.pc (by trivial),
    ⟨?_,rfl⟩,?_,hx,hy,h.hi⟩
  · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
  · have ep : u.pc = if u.getReg .x14 ≠ s.getReg .x24 then 0x332c else 0x3414 := by
      simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
        polyRoughRun.res,RegFile.get,E.eval,CmpOp.eval,bne_iff_ne]
      rfl
    rw [ep,hy,hm,ite_not];rfl

structure Tested (s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = 0x3330
  lo : s.getReg .x13 = lo64 (rough n)
  mid : s.getReg .x14 = hi64 (rough n)
  hi : (s.getReg .x15).toNat = n/2^121
  test : s.getReg .x16 = KeyRoot.Field.flag (rough n)

theorem test {s : MachineState} {n : ℕ} (h : Uncorrected s n) (hn : n < P_F*2^32) :
    ∃ u k, k ≤ 3 ∧ Steps signImage s k k u ∧ Preserves s u ∧ Tested u n := by
  have hx : rough n < 2^122 := by have := (rough_size hn).2.1;omega
  by_cases hh : hi64 (rough n) = mask57
  · have hu := symRun_sound polyLargeRun polyLarge_at s (h.pc.trans (if_pos hh)) (by trivial)
    refine ⟨_,3,by decide,hu,⟨?_,rfl⟩,rfl,h.lo,h.mid,h.hi,?_⟩
    · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,polyLargeRun.res,RegFile.get,
        E.eval,BinOp.eval,h.lo]
      exact large_flag hx hh
  · have hu := symRun_sound polySmallRun polySmall_at s (h.pc.trans (if_neg hh)) (by trivial)
    refine ⟨_,1,by decide,hu,⟨?_,rfl⟩,rfl,h.lo,h.mid,h.hi,?_⟩
    · intro r hr;cases r <;> simp [changingRegs] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,polySmallRun.res,RegFile.get,
        E.eval,BinOp.eval,h.mid]
      exact small_flag hx hh

def updated := Reg.x10 :: Reg.x12 :: changingRegs
def exitPC (i : ℕ) : Word := if i=0 then 0x342c else 0x337c
def cursor (i : ℕ) := coeffPtr i + 18446744073709551608#64
theorem cursor_step (i : ℕ) : cursor (i+1) = coeffPtr i + 16#64 := by
  rw [cursor,coeffPtr,coeffPtr,Routing.cell,Routing.cell,Nat.mul_succ,Nat.mul_add,← bv_ofNat_add,
    ← add_assoc,add_assoc (362056 + BitVec.ofNat 64 (8 * (3*i)))];rfl

theorem cursor_decr (i : ℕ) : cursor (i+1) + 18446744073709551592#64 = cursor i := by
  rw [cursor_step,add_assoc];rfl

theorem decr (i : ℕ) : BitVec.ofNat 64 (i+1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by
  rw [← bv_ofNat_add,add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = (0:Word) by decide,add_zero]

structure EndStep (s u : MachineState) (n i : ℕ) : Prop where
  pc : u.pc = exitPC i
  count : u.getReg .x10 = BitVec.ofNat 64 i
  point : u.getReg .x12 = cursor i
  regs : RegsPreserved updated s u
  mem : u.mem = s.mem
  acc : Acc u (n%P_F)


structure Adjusted (v : MachineState) (n i : ℕ) (r : Word) : Prop where
  pc : v.pc = 0x3350
  count : v.getReg .x10 = BitVec.ofNat 64 i
  point : v.getReg .x12 = cursor (i+1)
  mask : v.getReg .x24 = mask57
  lo : v.getReg .x13 = lo64 (rough n)
  mid : v.getReg .x14 = hi64 (rough n)
  rem : r.toNat = shiftR n
  top : v.getReg .x17 = (0#64 - bumpFlag r (KeyRoot.Field.flag (rough n))) ||| r
  low : v.getReg .x15 = (0#64 - bumpFlag r (KeyRoot.Field.flag (rough n))) &&& 7#64

theorem adjust {s : MachineState} {n i : ℕ} (h : Tested s n)
    (hm : s.getReg .x24 = mask57) (hd : s.getReg .x27 = 135#64)
    (hc : s.getReg .x10 = BitVec.ofNat 64 (i+1)) (hp : s.getReg .x12 = cursor (i+1)) :
    ∃ v r, Steps signImage s 8 11 v ∧ RegsPreserved updated s v ∧ v.mem = s.mem ∧
      Adjusted v n i r := by
  let v := polyAdjustRun.res.toState s
  have hv := symRun_sound polyAdjustRun polyAdjust_at s h.pc (by trivial)
  have gv : RegsPreserved updated s v := by
    intro r hr;cases r <;> simp [updated,changingRegs] at hr <;> rfl
  have cnt : v.getReg .x10 = BitVec.ofNat 64 i := by
    change s.getReg .x10 + 18446744073709551615#64 = _
    rw [hc,decr]
  let r := rv64_remu (s.getReg .x15) 135#64
  let b := bumpFlag r (KeyRoot.Field.flag (rough n))
  have hr : r.toNat = shiftR n := (quotient h.hi).2
  have ve : v.getReg .x17 = (0#64 - b) ||| r := by
    simp only [v,b,r,Result.toState,SymState.toState_getReg,polyAdjustRun.res,RegFile.get,
      E.eval,BinOp.eval,hd,h.test];rfl
  have vf : v.getReg .x15 = (0#64 - b) &&& 7#64 := by
    simp only [v,b,r,Result.toState,SymState.toState_getReg,polyAdjustRun.res,RegFile.get,
      E.eval,BinOp.eval,hd,h.test];rfl
  exact ⟨v,r,hv,gv,rfl,rfl,cnt,hp,hm,h.lo,h.mid,hr,ve,vf⟩

theorem pack {v : MachineState} {n i : ℕ} {r : Word} (h : Adjusted v n i r)
    (hn : n < P_F*2^32) (hi : i < 25) :
    ∃ u, Steps signImage v 11 11 u ∧ EndStep v u n i := by
  let u := polyFinishRun.res.toState v
  have hu := symRun_sound polyFinishRun polyFinish_at v h.pc (by trivial)
  have gu : RegsPreserved updated v u := by
    intro r hr;cases r <;> simp [updated,changingRegs] at hr <;> rfl
  let b := bumpFlag r (KeyRoot.Field.flag (rough n))
  have hq : (BitVec.ofNat 64 (shiftQ n)).toNat = shiftQ n := by
    have := (rough_size hn).1
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have spec := correct hn h.rem hq
  dsimp only at spec
  have ve : v.getReg .x17 = (0#64 - b) ||| r := h.top
  have vf : v.getReg .x15 = (0#64 - b) &&& 7#64 := h.low
  have vl := h.lo
  have vb := h.mid
  have vm := h.mask
  have y : u.getReg .x15 = lo64 (rough n) + ((0#64 - b) &&& 7#64) := by
    simp only [u,Result.toState,SymState.toState_getReg,polyFinishRun.res,RegFile.get,
      E.eval,BinOp.eval,vl,vf]
  let z := hi64 (rough n) + borrow (u.getReg .x15) (lo64 (rough n))
  have t : u.getReg .x17 = upperWord r b z := by
    simp only [z,u,Result.toState,SymState.toState_getReg,polyFinishRun.res,RegFile.get,
      E.eval,BinOp.eval,ve,vl,vb,borrow,upperWord];rfl
  have a : u.getReg .x14 = attach z (u.getReg .x17) := by
    simp only [z,u,Result.toState,SymState.toState_getReg,polyFinishRun.res,RegFile.get,
      E.eval,BinOp.eval,vl,vb,vm,borrow,attach];rfl
  refine ⟨u,hu,?_,h.count,?_,gu,rfl,
    y.trans spec.1,?_,?_⟩
  · have he : BitVec.ofNat 64 i = 0#64 ↔ i=0 := by
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
    simp only [u,Result.toState,SymState.toState_pc,polyFinishRun.res,E.eval,
      CmpOp.eval,beq_iff_eq,h.count,he,exitPC];rfl
  · change v.getReg .x12 + 18446744073709551592#64 = _
    rw [h.point,cursor_decr]
  · rw [a,t];unfold z;rw [y];exact spec.2.1
  · change u.getReg .x17 >>> 7 = _
    rw [t];unfold z;rw [y];exact spec.2.2.1

theorem finish {s : MachineState} {n i : ℕ} (h : Tested s n) (hn : n < P_F*2^32)
    (hi : i < 25) (hm : s.getReg .x24 = mask57) (hd : s.getReg .x27 = 135#64)
    (hc : s.getReg .x10 = BitVec.ofNat 64 (i+1)) (hp : s.getReg .x12 = cursor (i+1)) :
    ∃ u, Steps signImage s 19 22 u ∧ EndStep s u n i := by
  obtain ⟨v,r,hv,gv,mv,cv⟩ := adjust h hm hd hc hp
  obtain ⟨u,hu,cu⟩ := pack cv hn hi
  exact ⟨u,hv.trans hu,cu.pc,cu.count,cu.point,gv.trans cu.regs (fun _ e => e) (fun _ e => e),
    cu.mem.trans mv,cu.acc⟩

theorem step {s : MachineState} {x d i : ℕ} {w : Word}
    (hx : x < P_F) (hd : d < P_F) (hw : w.toNat ≤ 264) (hi : i < 25)
    (pc : s.pc = 0x337c) (hc : s.getReg .x10 = BitVec.ofNat 64 (i+1))
    (hp : s.getReg .x12 = cursor (i+1)) (hr : s.getReg .x11 = w)
    (hm : s.getReg .x24 = mask57) (hz : s.getReg .x27 = 135#64)
    (ha : Acc s x) (hv : VerifyInput.ValueAt s (coeffPtr i) d) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ 60 ∧ c ≤ 81 ∧ EndStep s u (d+w.toNat*x) i := by
  obtain ⟨a,sa,ma,ca⟩ := load_digit hi pc (hp.trans (cursor_step _)) hr ha hv
  obtain ⟨b,sb,mb,cb⟩ := mul_mid ((ma.regs _ (by decide)).trans hr)
    ((ma.regs _ (by decide)).trans hm) ca
  have mab := ma.trans mb
  obtain ⟨e,se,me,ce⟩ := mul_high hx hd hw ((mab.regs _ (by decide)).trans hr)
    ((mab.regs _ (by decide)).trans hm) cb
  have m := mab.trans me
  have bound := product_bound hx hd hw
  obtain ⟨f,sf,mf,cf⟩ := estimate ce bound ((m.regs _ (by decide)).trans hm)
    ((m.regs _ (by decide)).trans hz)
  obtain ⟨v,l,hl,sv,mv,cv⟩ := test cf bound
  have p := (m.trans mf).trans mv
  obtain ⟨u,su,cu⟩ := finish cv bound hi ((p.regs _ (by decide)).trans hm)
    ((p.regs _ (by decide)).trans hz) ((p.regs _ (by decide)).trans hc) ((p.regs _ (by decide)).trans hp)
  refine ⟨u,_,_,((((sa.trans sb).trans se).trans sf).trans sv).trans su,by omega,by omega,
    cu.pc,cu.count,cu.point,?_,cu.mem.trans p.mem,cu.acc⟩
  exact p.regs.trans cu.regs (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))
    (fun _ q => q)


theorem poly_lt (x : ℕ) (co : List ℕ) : polyAt x co < P_F := by
  cases co with
  | nil => exact show 0 < P_F by decide
  | cons d co => rw [polyAt];exact Nat.mod_lt _ (by decide)

theorem drop_one (x : ℕ) (co : List ℕ) (i : ℕ) (hi : i < co.length) :
    polyAt x (co.drop i) = (co.getD i 0 + x * polyAt x (co.drop (i+1)))%P_F := by
  rw [List.drop_eq_getElem_cons hi,polyAt,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,Option.getD_some]

structure State (s : MachineState) (co : List ℕ) (i : ℕ) (w : Word) : Prop where
  pc : s.pc = exitPC i
  data : CoeffAt s co
  count : s.getReg .x10 = BitVec.ofNat 64 i
  point : s.getReg .x12 = cursor i
  arg : s.getReg .x11 = w
  mask : s.getReg .x24 = mask57
  div : s.getReg .x27 = 135#64
  acc : Acc s (polyAt w.toNat (co.drop i))

theorem loop {co : List ℕ} {w : Word} (hw : w.toNat ≤ 264)
    (i : ℕ) (hi : i ≤ co.length) {s : MachineState} (h : State s co i w) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ 60*i ∧ c ≤ 81*i ∧
      State u co 0 w ∧ RegsPreserved updated s u ∧ u.mem = s.mem := by
  induction i generalizing s with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,h,fun _ _ => rfl,rfl⟩
  | succ i ih =>
    have hp := h.pc.trans (if_neg i.succ_ne_zero)
    obtain ⟨v,k,c,hv,hk,hc,cv⟩ := step (poly_lt _ _) (h.data.bounded i hi) hw
      (hi.trans h.data.length.2) hp h.count h.point h.arg h.mask h.div h.acc (h.data.data i hi)
    have g := cv.regs
    have hs : State v co i w :=
      ⟨cv.pc,h.data.keep cv.mem,cv.count,cv.point,(g _ (by decide)).trans h.arg,
        (g _ (by decide)).trans h.mask,(g _ (by decide)).trans h.div,
        by rw [drop_one _ _ _ hi];exact cv.acc⟩
    obtain ⟨u,l,d,hu,hl,hd,cu,gu,mu⟩ := ih (by omega) hs
    exact ⟨_,_,_,hv.trans hu,by omega,by omega,cu,
      g.trans gu (fun _ a => a) (fun _ a => a),mu.trans cv.mem⟩


end LeafHorner
end ShrincsGolfCandidate.Match.Tapered.Native.Signer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace TopLeaves

def leafSlot (i : ℕ) : Word := BitVec.ofNat 64 (339552+16*i)
def copySlot (i : ℕ) : Word := BitVec.ofNat 64 (355424+16*i)

theorem leaf_nat {i : ℕ} (hi : i ≤ 412) :
    (leafSlot i).toNat = 339552+16*i := by
  rw [leafSlot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem copy_nat {i : ℕ} (hi : i ≤ 412) :
    (copySlot i).toNat = 355424+16*i := by
  rw [copySlot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

def leafWords (s : MachineState) (i : ℕ) : Triple :=
  ⟨s.getMem (leafSlot i),s.getMem (leafSlot i+8#64),0⟩

def copyWords (s : MachineState) (i : ℕ) : Triple :=
  ⟨s.getMem (copySlot i),s.getMem (copySlot i+8#64),0⟩

def initialStack : Word := frameSP .sign
def leafStack : Word := initialStack - 16#64


/-- 13 instructions, 13 ordinary cycles. -/
def topEnterCode : List (BitVec 32) := [
  0xff010113#32, 0x00113423#32, 0x00813023#32, 0x01010413#32, 0x01000513#32,
  0x00853583#32, 0x00053503#32, 0x00053637#32, 0xe4b63c23#32, 0xe4a63823#32,
  0x00300513#32, 0x00001097#32, 0xc08080e7#32]

shrincs_block topEnterRun := symRun {noAlias := true} topEnterCode 0x17a4#64 13

theorem topEnter_at : CodeAt signImage 0x17a4#64 topEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def copyPrepCode : List (BitVec 32) := [
  0x00057537#32, 0xc6050513#32, 0x000535b7#32, 0xe6058593#32, 0x00002637#32,
  0x9c06061b#32, 0x00c50633#32]

shrincs_block copyPrepRun := symRun {noAlias := true} copyPrepCode 0x17d8#64 7

theorem copyPrep_at : CodeAt signImage 0x17d8#64 copyPrepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def copyStepCode : List (BitVec 32) := [
  0x0085b683#32, 0x0005b703#32, 0x00d53423#32, 0x00e53023#32, 0x01050513#32,
  0x01058593#32, 0xfec514e3#32]

shrincs_block copyStepRun := symRun {noAlias := true} copyStepCode 0x17f4#64 7

theorem copyStep_at : CodeAt signImage 0x17f4#64 copyStepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def topTailCode : List (BitVec 32) := [
  0x00300513#32, 0x00813083#32, 0x00013403#32, 0x01010113#32, 0x00001317#32,
  0xdf030067#32]

shrincs_block topTailRun := symRun {noAlias := true} topTailCode 0x1810#64 6

theorem topTail_at : CodeAt signImage 0x1810#64 topTailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Prepared (s u : MachineState) : Prop where
  pc : u.pc = 0x23d8
  sp : u.getReg .x2 = leafStack
  layer : u.getReg .x10 = 3
  ret : u.getReg .x1 = 0x17d8
  seedLo : u.getMem 339536 = s.getMem 16
  seedHi : u.getMem 339544 = s.getMem 24
  savedLink : u.getMem (leafStack+8#64) = s.getReg .x1
  savedFP : u.getMem leafStack = s.getReg .x8
  memory : ∀ q : Word, q ≠ leafStack → q ≠ leafStack+8#64 → q ≠ 339536 → q ≠ 339544 →
    u.getMem q = s.getMem q

theorem enter {s : MachineState} (hp : s.pc = 0x17a4) (hsp : s.getReg .x2 = initialStack) :
    ∃ u, Steps signImage s 13 13 u ∧ Prepared s u := by
  let u := topEnterRun.res.toState s
  have ob : topEnterRun.res.obligs s := by
    simp only [Result.obligs,topEnterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp,initialStack]
    decide
  have step : Steps signImage s 13 13 u := symRun_sound topEnterRun topEnter_at s hp ob
  have mem (q : Word) : u.getMem q =
      if q = 339536 then s.getMem 16 else if q = 339544 then s.getMem 24 else
      if q = leafStack then s.getReg .x8 else if q = leafStack+8#64 then s.getReg .x1 else s.getMem q := by
    simp only [u,Result.toState,topEnterRun.res,SymState.toState_getMem,memEval,Addr.eval,E.eval,hsp]
    rfl
  refine ⟨u,step,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [u,Result.toState,SymState.toState_pc,topEnterRun.res,E.eval]
    rfl
  · simp only [u,Result.toState,topEnterRun.res,SymState.toState_getReg,RegFile.get,E.eval,BinOp.eval,hsp]
    rfl
  · simp only [u,Result.toState,topEnterRun.res,SymState.toState_getReg,RegFile.get,E.eval]
    rfl
  · simp only [u,Result.toState,topEnterRun.res,SymState.toState_getReg,RegFile.get,E.eval]
    rfl
  · rw [mem,if_pos rfl]
  · rw [mem,if_neg (by decide : (339544:Word) ≠ 339536),if_pos rfl]
  · rw [mem,if_neg (by decide : leafStack+8#64 ≠ 339536),
      if_neg (by decide : leafStack+8#64 ≠ 339544),if_neg (by decide : leafStack+8#64 ≠ leafStack),if_pos rfl]
  · rw [mem,if_neg (by decide : leafStack ≠ 339536),if_neg (by decide : leafStack ≠ 339544),if_pos rfl]
  · intro q h0 h1 h2 h3
    rw [mem,if_neg h2,if_neg h3,if_neg h0,if_neg h1]


structure Copier (s : MachineState) (i : ℕ) : Prop where
  pc : s.pc = if i = 412 then 0x1810 else 0x17f4
  src : s.getReg .x11 = leafSlot i
  dst : s.getReg .x10 = copySlot i
  stop : s.getReg .x12 = copySlot 412

theorem copy_start {s : MachineState} (hp : s.pc = 0x17d8) :
    ∃ u, Steps signImage s 7 7 u ∧ Copier u 0 ∧
      RegsPreserved [.x10,.x11,.x12] s u ∧ u.mem = s.mem := by
  refine ⟨_,symRun_sound copyPrepRun copyPrep_at s hp (by trivial),⟨rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  intro r hr
  cases r <;> simp at hr <;> rfl

theorem leaf_next (i : ℕ) : leafSlot i+16#64 = leafSlot (i+1) := by
  simp only [leafSlot,← bv_ofNat_add,Nat.mul_succ,add_assoc]

theorem copy_next (i : ℕ) : copySlot i+16#64 = copySlot (i+1) := by
  simp only [copySlot,← bv_ofNat_add,Nat.mul_succ,add_assoc]

theorem copy_one {s : MachineState} {i : ℕ} (h : Copier s i) (hi : i < 412) :
    ∃ u, Steps signImage s 7 7 u ∧ Copier u (i+1) ∧
      RegsPreserved [.x10,.x11,.x13,.x14] s u ∧
      ∀ q : Word, u.getMem q =
        if q = copySlot i then s.getMem (leafSlot i)
        else if q = copySlot i+8#64 then s.getMem (leafSlot i+8#64) else s.getMem q := by
  let u := copyStepRun.res.toState s
  have hs := leaf_nat hi.le
  have hd := copy_nat hi.le
  have ob : copyStepRun.res.obligs s := by
    simp only [Result.obligs,copyStepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.src,h.dst,show (0#64) = (0:Word) by rfl,add_zero]
    have hs' : (leafSlot i+8#64).toNat = 339560+16*i := by rw [BitVec.toNat_add,hs,show (8#64).toNat = 8 by rfl];omega
    have hd' : (copySlot i+8#64).toNat = 355432+16*i := by rw [BitVec.toNat_add,hd,show (8#64).toNat = 8 by rfl];omega
    repeat' apply And.intro
    all_goals apply accessValid_of_nat
    all_goals simp only [hs,hd,hs',hd',MEMORY_BYTES]; omega
  have eq : copySlot (i+1) = copySlot 412 ↔ i+1 = 412 := by
    rw [BitVec.toNat_eq,copy_nat hi,copy_nat (by decide : 412 ≤ 412)]
    omega
  refine ⟨u,symRun_sound copyStepRun copyStep_at s (h.pc.trans (if_neg (by omega))) ob,
    ⟨?_,?_,?_,h.stop⟩,?_,?_⟩
  · simp only [u,Result.toState,SymState.toState_pc,copyStepRun.res,E.eval,CmpOp.eval,BinOp.eval,h.dst,h.stop,
      copy_next,bne_iff_ne,ne_eq,eq,ite_not]
    rfl
  · simp only [u,Result.toState,SymState.toState_getReg,copyStepRun.res,RegFile.get,E.eval,
      BinOp.eval,h.src,leaf_next]
  · simp only [u,Result.toState,SymState.toState_getReg,copyStepRun.res,RegFile.get,E.eval,
      BinOp.eval,h.dst,copy_next]
  · intro r hr
    cases r <;> simp at hr <;> rfl
  · intro q
    simp only [u,Result.toState,SymState.toState_getMem,copyStepRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.src,h.dst,
      show (0#64) = (0:Word) by rfl,add_zero]


def outsideCopy (q : Word) := q.toNat < 355424 ∨ 362016 ≤ q.toNat

theorem copy_mid {i : ℕ} (hi : i ≤ 412) : (copySlot i+8#64).toNat = 355432+16*i := by
  rw [BitVec.toNat_add,copy_nat hi,show (8#64).toNat = 8 by rfl]
  omega

theorem leaf_mid {i : ℕ} (hi : i ≤ 412) : (leafSlot i+8#64).toNat = 339560+16*i := by
  rw [BitVec.toNat_add,leaf_nat hi,show (8#64).toNat = 8 by rfl]
  omega

structure Copies (s u : MachineState) (i : ℕ) : Prop where
  control : Copier u i
  leaves : ∀ j, j < i → copyWords u j = leafWords s j
  memory : ∀ q, outsideCopy q → u.getMem q = s.getMem q
  regs : RegsPreserved [.x10,.x11,.x12,.x13,.x14] s u

theorem copy_run {s u : MachineState} {i n : ℕ} (hi : i+n = 412)
    (old : Copies s u i) :
    ∃ v, Steps signImage u (7*n) (7*n) v ∧ Copies s v 412 := by
  induction n generalizing u i with
  | zero =>
    have he : i = 412 := by omega
    subst i
    exact ⟨u,.refl _,old⟩
  | succ n ih =>
    have hb : i < 412 := by omega
    obtain ⟨t,ht,at',regs,write⟩ := copy_one old.control hb
    have oldWord (q : Word) (h1 : q ≠ copySlot i) (h2 : q ≠ copySlot i+8#64) :
        t.getMem q = u.getMem q := by rw [write,if_neg h1,if_neg h2]
    have still (q : Word) (hq : outsideCopy q) : t.getMem q = s.getMem q := by
      have dst := copy_nat hb.le
      have dst' := copy_mid hb.le
      have ne : q ≠ copySlot i := by rw [ne_eq,BitVec.toNat_eq,dst];unfold outsideCopy at hq;omega
      have ne' : q ≠ copySlot i+8#64 := by rw [ne_eq,BitVec.toNat_eq,dst'];unfold outsideCopy at hq;omega
      exact (oldWord q ne ne').trans (old.memory q hq)
    have new : Copies s t (i+1) := by
      refine ⟨at',?_,still,old.regs.trans regs (fun _ q => q) (by simp)⟩
      intro j hj
      by_cases h : j = i
      · subst j
        have skip : copySlot i+8#64 ≠ copySlot i := by
          rw [ne_eq,BitVec.toNat_eq,copy_mid hb.le,copy_nat hb.le]
          omega
        have low := leaf_nat hb.le
        have high := leaf_mid hb.le
        simp only [copyWords,leafWords,write (copySlot i),write (copySlot i+8#64),
          if_true,if_neg skip,old.memory (leafSlot i) (Or.inl (by omega)),
          old.memory (leafSlot i+8#64) (Or.inl (by omega))]
      · have h' : j < i := by omega
        have a := copy_nat (i:=j) (by omega)
        have b := copy_mid (i:=j) (by omega)
        have c := copy_nat hb.le
        have d := copy_mid hb.le
        rw [← old.leaves j h']
        simp only [copyWords,oldWord (copySlot j) (by rw [ne_eq,BitVec.toNat_eq,a,c];omega)
            (by rw [ne_eq,BitVec.toNat_eq,a,d];omega),
          oldWord (copySlot j+8#64) (by rw [ne_eq,BitVec.toNat_eq,b,c];omega)
            (by rw [ne_eq,BitVec.toNat_eq,b,d];omega)]
    obtain ⟨v,hv,result⟩ := ih (i:=i+1) (by omega) new
    exact ⟨v,(ht.trans hv).of_eq (by omega) (by omega),result⟩

theorem copy_all {s : MachineState} (h : s.pc = 0x17d8) :
    ∃ u, Steps signImage s 2891 2891 u ∧ Copies s u 412 := by
  obtain ⟨v,hv,state,regs,mem⟩ := copy_start h
  have initial : Copies s v 0 :=
    ⟨state,fun j hj => False.elim (by omega),fun q _ => congrFun mem q,
      fun r hr => regs r (by intro h;exact hr (by simp_all))⟩
  obtain ⟨u,hu,post⟩ := copy_run (n:=412) rfl initial
  exact ⟨u,hv.trans hu,post⟩

structure AtSearch (s u : MachineState) : Prop where
  pc : u.pc = 0x2610
  sp : u.getReg .x2 = initialStack
  ret : u.getReg .x1 = s.getMem (leafStack+8#64)
  fp : u.getReg .x8 = s.getMem leafStack
  layer : u.getReg .x10 = 3
  copy : ∀ j, j < 412 → copyWords u j = leafWords s j
  memory : ∀ q, outsideCopy q → u.getMem q = s.getMem q

theorem copy_to_search {s : MachineState} (hp : s.pc = 0x17d8) (hsp : s.getReg .x2 = leafStack) :
    ∃ u, Steps signImage s 2897 2897 u ∧ AtSearch s u := by
  obtain ⟨v,hv,post⟩ := copy_all hp
  have vsp : v.getReg .x2 = leafStack := (post.regs _ (by decide)).trans hsp
  let u := topTailRun.res.toState v
  have ob : topTailRun.res.obligs v := by
    simp only [Result.obligs,topTailRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vsp,leafStack,initialStack]
    decide
  have hu := symRun_sound topTailRun topTail_at v (post.control.pc.trans rfl) ob
  refine ⟨u,hv.trans hu,rfl,?_,?_,?_,rfl,post.leaves,post.memory⟩
  · simp only [u,Result.toState,SymState.toState_getReg,topTailRun.res,RegFile.get,E.eval,BinOp.eval,vsp]
    rfl
  · have e : outsideCopy (leafStack+8#64) := by unfold outsideCopy;decide
    simp only [u,Result.toState,SymState.toState_getReg,topTailRun.res,RegFile.get,E.eval,vsp]
    exact post.memory _ e
  · have e : outsideCopy leafStack := by unfold outsideCopy;decide
    simp only [u,Result.toState,SymState.toState_getReg,topTailRun.res,RegFile.get,E.eval,vsp]
    exact post.memory _ e

end TopLeaves
end ShrincsGolfCandidate.Match.Tapered.Native.Signer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.BuildFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def fp : Word := 16769312
def sp : Word := 16768528

def saved : List Reg := [.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

def saveOffset : Reg → ℕ
  | .x1 => 8
  | .x8 => 16
  | .x9 => 24
  | .x18 => 32
  | .x19 => 40
  | .x20 => 48
  | .x21 => 56
  | .x22 => 64
  | .x23 => 72
  | .x24 => 80
  | .x25 => 88
  | .x26 => 96
  | .x27 => 104
  | _ => 0

def Saved (s u : MachineState) : Prop :=
  ∀ r ∈ saved, u.getMem (back fp (saveOffset r)) = s.getReg r

/-- 15 instructions, 15 ordinary cycles. -/
def buildPushCode : List (BitVec 32) := [
  0xcf010113#32, 0x30113423#32, 0x30813023#32, 0x2e913c23#32, 0x2f213823#32,
  0x2f313423#32, 0x2f413023#32, 0x2d513c23#32, 0x2d613823#32, 0x2d713423#32,
  0x2d813023#32, 0x2b913c23#32, 0x2ba13823#32, 0x2bb13423#32, 0x31010413#32]

shrincs_block buildPushRun := symRun {noAlias := true} buildPushCode 0x3010#64 15

theorem buildPush_at : CodeAt signImage 0x3010#64 buildPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 15 instructions, 15 ordinary cycles. -/
def buildTailCode : List (BitVec 32) := [
  0x30813083#32, 0x30013403#32, 0x2f813483#32, 0x2f013903#32, 0x2e813983#32,
  0x2e013a03#32, 0x2d813a83#32, 0x2d013b03#32, 0x2c813b83#32, 0x2c013c03#32,
  0x2b813c83#32, 0x2b013d03#32, 0x2a813d83#32, 0x31010113#32, 0x00008067#32]

shrincs_block buildTailRun := symRun {noAlias := true} buildTailCode 0x3658#64 15

theorem buildTail_at : CodeAt signImage 0x3658#64 buildTailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Pushed (s u : MachineState) : Prop where
  pc : u.pc = 0x304c
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = sp
  saved : Saved s u
  regs : RegsPreserved [.x2,.x8] s u
  outside : ∀ q : Word, q.toNat < 16769208 ∨ 16769312 ≤ q.toNat → u.getMem q = s.getMem q

def pushedState (s : MachineState) := buildPushRun.res.toState s

theorem pushed_stack {s : MachineState} (hsp : s.getReg .x2 = fp) :
    (pushedState s).getReg .x2 = sp := by
  simp only [pushedState,Result.toState,SymState.toState_getReg,buildPushRun.res,RegFile.get,E.eval,BinOp.eval,hsp]
  rfl

theorem pushed_frame {s : MachineState} (hsp : s.getReg .x2 = fp) :
    (pushedState s).getReg .x8 = fp := by
  simp only [pushedState,Result.toState,SymState.toState_getReg,buildPushRun.res,RegFile.get,E.eval,hsp]

theorem pushed_memory {s : MachineState} (hsp : s.getReg .x2 = fp) (q : Word) :
    (pushedState s).getMem q =
      if q = 16769208 then s.getReg .x27 else if q = 16769216 then s.getReg .x26
      else if q = 16769224 then s.getReg .x25 else if q = 16769232 then s.getReg .x24
      else if q = 16769240 then s.getReg .x23 else if q = 16769248 then s.getReg .x22
      else if q = 16769256 then s.getReg .x21 else if q = 16769264 then s.getReg .x20
      else if q = 16769272 then s.getReg .x19 else if q = 16769280 then s.getReg .x18
      else if q = 16769288 then s.getReg .x9 else if q = 16769296 then s.getReg .x8
      else if q = 16769304 then s.getReg .x1 else s.getMem q := by
  simp only [pushedState,Result.toState,SymState.toState_getMem,buildPushRun.res,memEval,Addr.eval,E.eval,hsp]
  rfl

theorem pushed_saved {s : MachineState} (hsp : s.getReg .x2 = fp) : Saved s (pushedState s) := by
  intro r hr
  rw [pushed_memory hsp]
  cases r <;> simp [saved] at hr <;> dsimp [saveOffset] <;>
    (repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)]; rfl)

theorem pushed_regs (s : MachineState) : RegsPreserved [.x2,.x8] s (pushedState s) := by
  intro r hr
  cases r <;> simp at hr <;> rfl

theorem pushed_outside {s : MachineState} (hsp : s.getReg .x2 = fp) :
    ∀ q : Word, q.toNat < 16769208 ∨ 16769312 ≤ q.toNat → (pushedState s).getMem q = s.getMem q := by
  intro q hq
  rw [pushed_memory hsp]
  repeat' rw [if_neg (by intro eq;subst q;exact absurd hq (by decide))]

theorem push {s : MachineState} (hpc : s.pc = 0x3010) (hsp : s.getReg .x2 = fp) :
    ∃ u, Steps signImage s 15 15 u ∧ Pushed s u := by
  have ob : buildPushRun.res.obligs s := by
    simp only [Result.obligs,buildPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp,fp]
    decide
  exact ⟨pushedState s,symRun_sound buildPushRun buildPush_at s hpc ob,rfl,pushed_frame hsp,pushed_stack hsp,
    pushed_saved hsp,pushed_regs s,pushed_outside hsp⟩

structure Returned (s u : MachineState) (x : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = fp
  regs : ∀ r ∈ saved, u.getReg r = s.getReg r
  node : (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds x

theorem pop {s u : MachineState} {x : Node} (hpc : u.pc = 0x3658)
    (hsp : u.getReg .x2 = sp) (h : Saved s u)
    (node : (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds x) :
    ∃ v, Steps signImage u 15 15 v ∧ Returned s v x ∧ v.mem = u.mem := by
  let v := buildTailRun.res.toState u
  have ob : buildTailRun.res.obligs u := by
    simp only [Result.obligs,buildTailRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp,sp]
    decide
  have step : Steps signImage u 15 15 v := symRun_sound buildTailRun buildTail_at u hpc ob
  have regs : ∀ r ∈ saved, v.getReg r = s.getReg r := by
    intro r hr
    have hs := h r hr
    cases r <;> simp [saved] at hr <;>
      simp only [v,Result.toState,SymState.toState_getReg,buildTailRun.res,RegFile.get,E.eval,BinOp.eval,hsp] <;>
      exact hs
  refine ⟨v,step,⟨?_,?_,regs,node⟩,rfl⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [regs _ (by decide)]
  · simp only [v,Result.toState,SymState.toState_getReg,buildTailRun.res,RegFile.get,E.eval,BinOp.eval,hsp]
    rfl

theorem Saved.move {s u v : MachineState} (h : Saved s u)
    (hm : ∀ q : Word, 16769208 ≤ q.toNat → q.toNat < 16769312 → v.getMem q = u.getMem q) :
    Saved s v := by
  intro r hr
  have bound : 16769208 ≤ (back fp (saveOffset r)).toNat ∧
      (back fp (saveOffset r)).toNat < 16769312 := by
    cases r <;> first | decide | contradiction
  exact (hm _ bound.1 bound.2).trans (h _ hr)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.BuildFrame

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def sp : Word := 16768528
def src : Word := 16769176
def dst : Word := 16769112
def endsBase : Word := 16768584

def Live (a : Word) : Prop :=
  (a.toNat < 16768256 ∨ 16768528 ≤ a.toNat) ∧ untouched a src ∧ untouched a dst

structure Args (s : MachineState) (p : Pos) (j i last : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x3694
  stack : s.getReg .x2 = sp
  layer : s.getReg .x11 = 3
  leaf : (s.getReg .x12).toNat = HT.leaf p 3
  index : (s.getReg .x13).toNat = j
  start : (s.getReg .x14).toNat = i
  stop : (s.getReg .x15).toNat = last
  tables : Meta .signer s p 3
  ends : s.getReg .x16 = endsBase
  srcReg : s.getReg .x17 = src
  dstReg : s.getReg .x10 = dst
  input : NodeAt s src x

theorem Args.incoming {s : MachineState} {p : Pos} {j i last : ℕ} {x : Node}
    (h : Args s p j i last x) : Incoming .signer s p 3 j i last x := by
  refine ⟨h.pc,?_,?_,?_,h.layer,h.leaf,h.index,h.start,h.stop,h.tables,?_,?_,?_,?_,?_⟩
  · rw [h.stack];first | decide | (unfold Room;decide)
  · rw [h.stack];decide
  · rw [h.stack];decide
  · rw [h.srcReg];unfold accessible;decide
  · rw [h.dstReg];unfold accessible;decide
  · rw [h.srcReg];exact h.input
  · rw [h.stack,h.srcReg];unfold Far Distant;decide
  · rw [h.stack,h.dstReg];unfold Far Distant;decide

def Ends (s : MachineState) (es : List Node) : Prop :=
  ∀ j, j < es.length → NodeAt s (endAddr endsBase j) (es.getD j 0)

theorem endSlot {j : ℕ} (hj : j < 22) :
    (endAddr endsBase j).toNat = 16768584+24*j := by
  rw [endAddr,BitVec.toNat_add]
  have h : 24*j < 2^64 := by omega
  simp only [show endsBase.toNat = 16768584 by rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  omega

theorem endMid {j : ℕ} (hj : j < 22) :
    (endAddr endsBase j + 8#64).toNat = 16768592+24*j := by
  rw [BitVec.toNat_add,endSlot hj,show (8#64).toNat = 8 by rfl]
  omega

theorem endHigh {j : ℕ} (hj : j < 22) :
    (endAddr endsBase j + 16#64).toNat = 16768600+24*j := by
  rw [BitVec.toNat_add,endSlot hj,show (16#64).toNat = 16 by rfl]
  omega

theorem accessible_end {j : ℕ} (hj : j < 22) : accessible (endAddr endsBase j) := by
  refine ⟨?_,?_,?_⟩ <;> apply accessValid_of_nat <;>
    simp only [endSlot hj,endMid hj,endHigh hj,MEMORY_BYTES] <;> omega

theorem Args.endpoints {s : MachineState} {p : Pos} {j i last : ℕ} {x : Node} {es : List Node}
    (h : Args s p j i last x) (e : Ends s es) (hl : es.length = 19) : Endpoints s 3 es := by
  constructor
  · exact hl
  · intro d hd
    change d < 19 at hd
    simp only [h.ends,h.stack,h.srcReg]
    have hp : d < 22 := by omega
    have hs := endSlot hp
    have hm := endMid hp
    have hh := endHigh hp
    have far : Far sp (endAddr endsBase d) := by
      unfold Far Distant
      refine ⟨Or.inr ?_,Or.inr ?_,Or.inr ?_⟩ <;> rw [show sp.toNat = 16768528 by rfl] <;> omega
    have ne (q : Word) (hq : q.toNat < 16769176) : untouched q src := by
      refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst q <;> exact absurd hq (by decide)
    exact ⟨accessible_end hp,far,ne _ (by omega),ne _ (by omega),ne _ (by omega),e _ (by omega)⟩

structure Done (s u : MachineState) (y : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : ∀ r ∈ preserved, u.getReg r = s.getReg r
  out : NodeAt u dst y
  memory : ∀ a : Word, Live a → u.getMem a = s.getMem a

theorem Args.finished {s u : MachineState} {p : Pos} {j i last : ℕ} {x y : Node}
    (h : Args s p j i last x) (k : FinishedChain s u y) : Done s u y := by
  refine ⟨k.pc,k.regs,?_,?_⟩
  · simpa only [h.dstReg] using k.out
  · intro a ha
    apply k.mem
    · rw [h.stack];exact ha.1
    · rw [h.srcReg];exact ha.2.1
    · rw [h.dstReg];exact ha.2.2

/-- The signer walk at the actual top-leaf stack, with its output slot and frame. -/
theorem walk {s : MachineState} {p : Pos} {j i n : ℕ} {x : Node} {es : List Node}
    (h : Args s p j i (i+n) x) (hj : j < 22) (hn : i+n ≤ 42) (e : Ends s es)
    (he : j ≥ 19 → es.length = 19) :
    Within signImage s (HT.walkM ask p 3 j es n i x) (71+226*n) (Done s) := by
  by_cases hz : j < 19
  · exact (Chains.ordinary h.incoming (by decide) hz (by omega) rfl es).conseq
      (by omega) (fun u y c k _ => ⟨h.finished k.1,by have := k.2.2.2;omega⟩)
  · exact (Chains.folded h.incoming (by decide) (by change 19 ≤ j;omega) hj (by change i+n ≤ 42;omega) rfl
      (h.endpoints e (he (by omega)))).conseq
      (by omega) (fun u y c k _ => ⟨h.finished k.1,by have := k.2.2.2;omega⟩)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def fp : Word := 16769312
def checkpointAddr (i c j : ℕ) : Word := BitVec.ofNat 64 (364560+3696*i+168*c+24*j)

/-- 3 instructions, 3 ordinary cycles. -/
def branchSparseCode : List (BitVec 32) := [
  0x003a1b13#32, 0x00300513#32, 0xcaa908e3#32]

shrincs_block branchSparseRun := symRun {noAlias := true} branchSparseCode 0x342c#64 3

theorem branchSparse_at : CodeAt signImage 0x342c#64 branchSparseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 20 instructions, 23 ordinary cycles. -/
def prepFirstWalkCode : List (BitVec 32) := [
  0x0a800513#32, 0x02aa0ab3#32, 0xd1043503#32, 0x01550ab3#32, 0x00fab023#32,
  0x00eab423#32, 0x00dab823#32, 0xf6f43c23#32, 0xf8e43023#32, 0xf8d43423#32,
  0xf3840513#32, 0x00300593#32, 0x00800793#32, 0xd2840813#32, 0xf7840893#32,
  0x00048613#32, 0x000a0693#32, 0x00000713#32, 0x00000097#32, 0x568080e7#32]

shrincs_block prepFirstWalkRun := symRun {noAlias := true} prepFirstWalkCode 0x30e4#64 20

theorem prepFirstWalk_at : CodeAt signImage 0x30e4#64 prepFirstWalkCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem checkpoint_range {i c j : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) :
    (checkpointAddr i c j).toNat = 364560+3696*i+168*c+24*j := by
  simp only [checkpointAddr,BitVec.toNat_ofNat]
  omega

theorem checkpoint_mid {i c j : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) :
    (checkpointAddr i c j+8#64).toNat = 364568+3696*i+168*c+24*j := by
  rw [BitVec.toNat_add,checkpoint_range hi hc hj,show (8#64).toNat = 8 by rfl]
  omega

theorem checkpoint_high {i c j : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) :
    (checkpointAddr i c j+16#64).toNat = 364576+3696*i+168*c+24*j := by
  rw [BitVec.toNat_add,checkpoint_range hi hc hj,show (16#64).toNat = 16 by rfl]
  omega

theorem checkpoint_accessible {i c j : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) :
    accessible (checkpointAddr i c j) := by
  refine ⟨?_,?_,?_⟩ <;> apply accessValid_of_nat <;>
    simp only [MEMORY_BYTES,checkpoint_range hi hc hj,checkpoint_mid hi hc hj,checkpoint_high hi hc hj] <;> omega

theorem row_checkpoint (i c : ℕ) :
    BitVec.ofNat 64 (364560+3696*i) + BitVec.ofNat 64 c * 168#64 = checkpointAddr i c 0 := by
  simp only [checkpointAddr,BitVec.ofNat_mul_ofNat,← bv_ofNat_add,Nat.mul_comm c,Nat.mul_zero,add_zero]

structure SparseStart (s : MachineState) (p : Pos) (c : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x342c
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = sp
  layer : s.getReg .x18 = 3
  index : s.getReg .x20 = BitVec.ofNat 64 c
  leaf : s.getReg .x9 = BitVec.ofNat 64 (HT.leaf p 3)
  tables : Meta .signer s p 3
  group : s.getMem 16768560 = BitVec.ofNat 64 (364560+3696*HT.leaf p 3)
  arg : (⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩ : Triple).Holds x

def branch (s : MachineState) := branchSparseRun.res.toState s

theorem branch_pc {s : MachineState} (h : s.getReg .x18 = 3) : (branch s).pc = 0x30e4 := by
  simp only [branch,Result.toState,SymState.toState_pc,branchSparseRun.res,E.eval,CmpOp.eval,h]
  rfl

theorem branch_run {s : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : SparseStart s p c x) :
    Steps signImage s 3 3 (branch s) :=
  symRun_sound branchSparseRun branchSparse_at s h.pc (by trivial)

def first (s : MachineState) := prepFirstWalkRun.res.toState s

theorem first_obligs {s : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : SparseStart s p c x)
    (hc : c < 22) (hi : HT.leaf p 3 < 412) : prepFirstWalkRun.res.obligs (branch s) := by
  have hf : (branch s).getReg .x8 = fp := h.frame
  have hg : (branch s).getMem ((16769312:Word)+18446744073709550864#64) =
      BitVec.ofNat 64 (364560+3696*HT.leaf p 3) := h.group
  have hx : (branch s).getReg .x20 = BitVec.ofNat 64 c := h.index
  simp only [Result.obligs,prepFirstWalkRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
    hf,hx,fp,hg,row_checkpoint,show (0#64) = (0:Word) by rfl,add_zero]
  have a := checkpoint_accessible hi hc (by decide : 0 < 7)
  exact ⟨by decide,by decide,by decide,a.2.2,a.2.1,a.1,by decide⟩

def spill (s : MachineState) (ptr : Word) (x : Triple) (q : Word) : Word :=
  if q = src+16#64 then x.high else if q = src+8#64 then x.middle else if q = src then x.low
  else if q = ptr+16#64 then x.high else if q = ptr+8#64 then x.middle else if q = ptr then x.low
  else s.getMem q

theorem first_spill {s : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : SparseStart s p c x) (q : Word) :
    (first (branch s)).getMem q = spill s (checkpointAddr (HT.leaf p 3) c 0)
      ⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩ q := by
  have hf : (branch s).getReg .x8 = fp := h.frame
  have hg : (branch s).getMem ((16769312:Word)+18446744073709550864#64) =
      BitVec.ofNat 64 (364560+3696*HT.leaf p 3) := h.group
  have hx : (branch s).getReg .x20 = BitVec.ofNat 64 c := h.index
  have h15 : (branch s).getReg .x15 = s.getReg .x15 := rfl
  have h14 : (branch s).getReg .x14 = s.getReg .x14 := rfl
  have h13 : (branch s).getReg .x13 = s.getReg .x13 := rfl
  have hm : (branch s).mem = s.mem := rfl
  simp only [first,Result.toState,SymState.toState_getMem,prepFirstWalkRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    hf,hx,fp,hg,row_checkpoint,spill,h15,h14,h13,show (0#64) = (0:Word) by rfl,add_zero]
  simp only [MachineState.getMem,hm]
  rfl

theorem spill_frame {s : MachineState} {ptr q : Word} {x : Triple}
    (a : untouched q src) (b : untouched q ptr) : spill s ptr x q = s.getMem q := by
  simp only [spill,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,if_false]

theorem spill_src {s : MachineState} {ptr : Word} {x : Triple} :
    spill s ptr x src = x.low ∧
      spill s ptr x (src+8#64) = x.middle ∧ spill s ptr x (src+16#64) = x.high := by
  simp only [spill,
    if_neg (by decide : src ≠ src+16#64), if_neg (by decide : src ≠ src+8#64),
    if_neg (by decide : src+8#64 ≠ src+16#64),if_true,true_and,eq_self]

def FirstWrites : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x21,.x22]

theorem first_regs (s : MachineState) : RegsPreserved FirstWrites s (first (branch s)) := by
  have a : RegsPreserved [.x10,.x22] s (branch s) := SymState.regsPreserved rfl _ _
  have b : RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x21]
      (branch s) (first (branch s)) := SymState.regsPreserved rfl _ _
  exact a.trans b (by decide) (by decide)

theorem checkpoint_nat_bounds {i c j : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) :
    ∀ q : Word, q.toNat < 364560 ∨ 1887312 ≤ q.toNat → untouched q (checkpointAddr i c j) := by
  intro q hq
  have lo := checkpoint_range hi hc hj
  have mid := checkpoint_mid hi hc hj
  have high := checkpoint_high hi hc hj
  refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at hq <;> omega

theorem first_safe {s : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : SparseStart s p c x)
    (hi : HT.leaf p 3 < 412) (hc : c < 22) (q : Word)
    (a : untouched q src) (b : q.toNat < 364560 ∨ 1887312 ≤ q.toNat) :
    (first (branch s)).getMem q = s.getMem q := by
  rw [first_spill h]
  exact spill_frame a (checkpoint_nat_bounds hi hc (by decide) q b)

theorem first_call {s : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : SparseStart s p c x)
    (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    Steps signImage s 23 26 (first (branch s)) := by
  have hh := symRun_sound prepFirstWalkRun prepFirstWalk_at (branch s) (branch_pc h.layer)
    (first_obligs h hc hi)
  exact (branch_run h).trans hh

theorem first_args {s : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : SparseStart s p c x)
    (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    Args (first (branch s)) p c 0 8 x := by
  let u := first (branch s)
  have le : (s.getReg .x9).toNat = HT.leaf p 3 := by
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ix : (s.getReg .x20).toNat = c := by
    rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hp : (branch s).getReg .x8 = fp := h.frame
  have md : Meta .signer u p 3 := by
    have same (q : Word) (a : untouched q src) (b : q.toNat < 364560 ∨ 1887312 ≤ q.toNat) :
        u.getMem q = s.getMem q := first_safe h hi hc q a b
    constructor <;> rw [same _ (by unfold untouched;decide) (by decide)]
    · exact h.tables.len
    · exact h.tables.width
    · exact h.tables.tree
  refine ⟨rfl,(first_regs s _ (by decide)).trans h.stack,rfl,le,ix,rfl,rfl,md,?_,?_,?_,?_⟩
  · simp only [first,Result.toState,SymState.toState_getReg,prepFirstWalkRun.res,RegFile.get,E.eval,BinOp.eval,hp]
    rfl
  · simp only [first,Result.toState,SymState.toState_getReg,prepFirstWalkRun.res,RegFile.get,E.eval,BinOp.eval,hp]
    rfl
  · simp only [first,Result.toState,SymState.toState_getReg,prepFirstWalkRun.res,RegFile.get,E.eval,BinOp.eval,hp]
    rfl
  · have m := spill_src (s:=s) (ptr:=checkpointAddr (HT.leaf p 3) c 0)
        (x:=⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩)
    unfold NodeAt
    rw [first_spill h,first_spill h,first_spill h,m.1,m.2.1,m.2.2]
    exact h.arg

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def fp : Word := 16769312
def sp : Word := 16768528
def src : Word := 16769176
def dst : Word := 16769112
def ep0 : Word := 16769040
def ep1 : Word := 16769064
def ep2 : Word := 16769088



/-- 20 instructions, 20 ordinary cycles. -/
def loadLeafCode : List (BitVec 32) := [
  0xcf843583#32, 0x00359513#32, 0x00559593#32, 0x40a585b3#32, 0xd2840513#32,
  0x00b50533#32, 0xff853583#32, 0xff053603#32, 0xfe853683#32, 0xfe053703#32,
  0xfd853783#32, 0xfd053803#32, 0xfc853883#32, 0x000592b7#32, 0xff028293#32,
  0xd0043303#32, 0x006282b3#32, 0x0002b283#32, 0xfc053303#32, 0xfb853503#32]

shrincs_block loadLeafRun := symRun {noAlias := true} loadLeafCode 0x3520#64 20

theorem loadLeaf_at : CodeAt signImage 0x3520#64 loadLeafCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 41 instructions, 41 ordinary cycles. -/
def emitLeafCode : List (BitVec 32) := [
  0x00891913#32, 0x00a29293#32, 0x02f49493#32, 0x009963b3#32, 0x0053e2b3#32,
  0x00628293#32, 0xf2543c23#32, 0x02851293#32, 0xf4543023#32, 0x01855513#32,
  0x02831293#32, 0x00a2e533#32, 0xf4a43423#32, 0x01835513#32, 0x02889893#32,
  0x00a8e533#32, 0x02981893#32, 0x00a8e533#32, 0xf4a43823#32, 0x01785513#32,
  0x02979813#32, 0x00a86533#32, 0xf4a43c23#32, 0x0177d793#32, 0x02971713#32,
  0x00f76733#32, 0x02a69513#32, 0x00e56533#32, 0xf6a43023#32, 0x0166d693#32,
  0x02a61513#32, 0x00d56533#32, 0xf6a43423#32, 0x01665613#32, 0x02a59593#32,
  0x00c5e5b3#32, 0xf6b43823#32, 0xf3840513#32, 0x04000593#32, 0xf7840613#32,
  0x00000293#32]

shrincs_block emitLeafRun := symRun {noAlias := true} emitLeafCode 0x3570#64 41

theorem emitLeaf_at : CodeAt signImage 0x3570#64 emitLeafCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 16 instructions, 25 ordinary cycles. -/
def reduceLeafCode : List (BitVec 32) := [
  0xf7843503#32, 0xf8843583#32, 0xf8043603#32, 0xf9043683#32, 0x08700713#32,
  0x02e5f5b3#32, 0x00859593#32, 0x03865793#32, 0x00f5e5b3#32, 0x02e6f6b3#32,
  0x00d585b3#32, 0x02e5f5b3#32, 0x00861613#32, 0x00865613#32, 0x03859593#32,
  0x00c5e5b3#32]

shrincs_block reduceLeafRun := symRun {noAlias := true} reduceLeafCode 0x3618#64 16

theorem reduceLeaf_at : CodeAt signImage 0x3618#64 reduceLeafCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
def head (s : MachineState) : Word :=
  ((s.getReg .x18 <<< 8) ||| (s.getReg .x9 <<< 47) ||| (s.getMem 364552 <<< 10)) + 6#64

def packet (s : MachineState) := foldWords (head s) 0 (loadNode s ep0) (loadNode s ep1) (loadNode s ep2)

structure Ready (s : MachineState) (p : Pos) (ends : List Node) : Prop where
  pc : s.pc = 0x3520
  stack : s.getReg .x2 = sp
  frame : s.getReg .x8 = fp
  length : s.getMem (back fp 776) = 22
  layerOff : s.getMem (back fp 768) = 24
  layer : s.getReg .x18 = 3
  leaf : (s.getReg .x9).toNat = HT.leaf p 3
  tree : (s.getMem 364552).toNat = HT.tree p 3
  first : (loadNode s ep0).Holds (ends.getD 0 0)
  second : (loadNode s ep1).Holds (ends.getD 1 0)
  third : (loadNode s ep2).Holds (ends.getD 2 0)

theorem packet_value {s : MachineState} {p : Pos} {ends : List Node} (h : Ready s p ends) :
    S2795.Wire.packWords 8 (packet s) = HT.leafBlock p 3 ends := by
  unfold packet HT.leafBlock
  apply fold_block h.first h.second h.third (by decide)
  have headEq : head s = PathChains.leafHead (s.getReg .x18) (s.getReg .x9) (s.getMem 364552) := by
    simp only [head,PathChains.leafHead,BitVec.or_comm (s.getReg .x18 <<< 8)]
  rw [headEq,PathChains.leaf_head (p:=p) (l:=3) (by decide) (by rw [h.layer];rfl) h.leaf h.tree]
  simp

theorem length_at {s : MachineState} {p : Pos} {ends : List Node} (h : Ready s p ends) :
    s.getMem ((16769312:Word) + 18446744073709550840#64) = 22 := h.length

theorem offset_at {s : MachineState} {p : Pos} {ends : List Node} (h : Ready s p ends) :
    s.getMem ((16769312:Word) + 18446744073709550848#64) = 24 := h.layerOff

def loaded (s : MachineState) := loadLeafRun.res.toState s

def sending (s : MachineState) := emitLeafRun.res.toState (loaded s)

theorem leaf_load {s : MachineState} {p : Pos} {ends : List Node} (h : Ready s p ends) :
    Steps signImage s 20 20 (loaded s) := by
  apply symRun_sound loadLeafRun loadLeaf_at s h.pc
  simp only [Result.obligs,loadLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
    h.frame,fp,length_at h,offset_at h]
  decide

structure Loaded (s u : MachineState) : Prop where
  pc : u.pc = 0x3570
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = s.getReg .x2
  leaf : u.getReg .x9 = s.getReg .x9
  layer : u.getReg .x18 = s.getReg .x18
  tree : u.getReg .x5 = s.getMem 364552
  n0 : u.getReg .x10 = s.getMem ep0
  n1 : u.getReg .x6 = s.getMem (ep0+8#64)
  n2 : u.getReg .x17 = s.getMem (ep0+16#64)
  n3 : u.getReg .x16 = s.getMem ep1
  n4 : u.getReg .x15 = s.getMem (ep1+8#64)
  n5 : u.getReg .x14 = s.getMem (ep1+16#64)
  n6 : u.getReg .x13 = s.getMem ep2
  n7 : u.getReg .x12 = s.getMem (ep2+8#64)
  n8 : u.getReg .x11 = s.getMem (ep2+16#64)
  memory : u.mem = s.mem

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem leaf_loaded {s : MachineState} {p : Pos} {ends : List Node} (h : Ready s p ends) : Loaded s (loaded s) := by
  refine ⟨rfl,h.frame,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals
    simp only [loaded,Result.toState,SymState.toState_getReg,loadLeafRun.res,RegFile.get,E.eval,
      BinOp.eval,h.frame,fp,length_at h,offset_at h]
    rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def stagePC (j : ℕ) : Word := if j = 0 then 0x342c else BitVec.ofNat 64 (0x30e8+76*j)

def stageStop (j : ℕ) := min (8*(j+1)) 42

theorem checkpoint_offset (i c j k : ℕ) :
    checkpointAddr i c j + BitVec.ofNat 64 (24*k) = checkpointAddr i c (j+k) := by
  simp only [checkpointAddr,← bv_ofNat_add,Nat.mul_add,add_assoc]

structure Later (s : MachineState) (p : Pos) (c j : ℕ) (x : Node) : Prop where
  pc : s.pc = stagePC j
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = sp
  index : s.getReg .x20 = BitVec.ofNat 64 c
  cp : s.getReg .x21 = checkpointAddr (HT.leaf p 3) c 0
  leaf : s.getReg .x9 = BitVec.ofNat 64 (HT.leaf p 3)
  tables : Meta .signer s p 3
  input : NodeAt s dst x

def LaterWrites : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure LaterCalled (s u : MachineState) (p : Pos) (c j : ℕ) (x : Node) : Prop where
  args : Args u p c (8*j) (stageStop j) x
  regs : RegsPreserved LaterWrites s u
  returnPC : u.getReg .x1 = stagePC (j+1)
  mem : ∀ q : Word, u.getMem q = spill s (checkpointAddr (HT.leaf p 3) c j) (loadNode s dst) q

theorem LaterCalled.meta {s u : MachineState} {p : Pos} {c j : ℕ} {x : Node}
    (h : LaterCalled s u p c j x) : Meta .signer u p 3 := h.args.tables

theorem later_source {s u : MachineState} {i c j : ℕ} {x : Node}
    (hx : NodeAt s dst x)
    (hm : ∀ q : Word, u.getMem q = spill s (checkpointAddr i c j) (loadNode s dst) q) :
    NodeAt u src x := by
  have eq := spill_src (s:=s) (ptr:=checkpointAddr i c j) (x:=loadNode s dst)
  unfold NodeAt
  rw [hm,hm,hm,eq.1,eq.2.1,eq.2.2]
  exact hx

theorem later_meta {s u : MachineState} {p : Pos} {c j : ℕ} (ht : Meta .signer s p 3)
    (hi : HT.leaf p 3 < 412) (hc : c < 22) (hj : j < 7)
    (hm : ∀ q : Word, u.getMem q = spill s (checkpointAddr (HT.leaf p 3) c j) (loadNode s dst) q) :
    Meta .signer u p 3 := by
  have same (q : Word) (a : untouched q src) (b : q.toNat < 364560 ∨ 1887312 ≤ q.toNat) :
      u.getMem q = s.getMem q := (hm q).trans (spill_frame a (checkpoint_nat_bounds hi hc hj q b))
  constructor <;> rw [same _ (by unfold untouched;decide) (by decide)]
  · exact ht.len
  · exact ht.width
  · exact ht.tree

/-- 19 instructions, 19 ordinary cycles. -/
def st1Code : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x00aabc23#32, 0x02bab023#32,
  0x02cab423#32, 0xf6a43c23#32, 0xf8b43023#32, 0xf8c43423#32, 0xf3840513#32,
  0x00300593#32, 0x00800713#32, 0x01000793#32, 0xd2840813#32, 0xf7840893#32,
  0x00048613#32, 0x000a0693#32, 0x00000097#32, 0x51c080e7#32]

shrincs_block st1Run := symRun {noAlias := true} st1Code 0x3134#64 19

theorem st1_at : CodeAt signImage 0x3134#64 st1Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 19 ordinary cycles. -/
def st2Code : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x02aab823#32, 0x02babc23#32,
  0x04cab023#32, 0xf6a43c23#32, 0xf8b43023#32, 0xf8c43423#32, 0xf3840513#32,
  0x00300593#32, 0x01000713#32, 0x01800793#32, 0xd2840813#32, 0xf7840893#32,
  0x00048613#32, 0x000a0693#32, 0x00000097#32, 0x4d0080e7#32]

shrincs_block st2Run := symRun {noAlias := true} st2Code 0x3180#64 19

theorem st2_at : CodeAt signImage 0x3180#64 st2Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 19 ordinary cycles. -/
def st3Code : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x04aab423#32, 0x04bab823#32,
  0x04cabc23#32, 0xf6a43c23#32, 0xf8b43023#32, 0xf8c43423#32, 0xf3840513#32,
  0x00300593#32, 0x01800713#32, 0x02000793#32, 0xd2840813#32, 0xf7840893#32,
  0x00048613#32, 0x000a0693#32, 0x00000097#32, 0x484080e7#32]

shrincs_block st3Run := symRun {noAlias := true} st3Code 0x31cc#64 19

theorem st3_at : CodeAt signImage 0x31cc#64 st3Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 19 ordinary cycles. -/
def st4Code : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x06aab023#32, 0x06bab423#32,
  0x06cab823#32, 0xf6a43c23#32, 0xf8b43023#32, 0xf8c43423#32, 0xf3840513#32,
  0x00300593#32, 0x02000713#32, 0x02800793#32, 0xd2840813#32, 0xf7840893#32,
  0x00048613#32, 0x000a0693#32, 0x00000097#32, 0x438080e7#32]

shrincs_block st4Run := symRun {noAlias := true} st4Code 0x3218#64 19

theorem st4_at : CodeAt signImage 0x3218#64 st4Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 19 ordinary cycles. -/
def st5Code : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x06aabc23#32, 0x08bab023#32,
  0x08cab423#32, 0xf6a43c23#32, 0xf8b43023#32, 0xf8c43423#32, 0xf3840513#32,
  0x00300593#32, 0x02800713#32, 0x02a00793#32, 0xd2840813#32, 0xf7840893#32,
  0x00048613#32, 0x000a0693#32, 0x00000097#32, 0x3ec080e7#32]

shrincs_block st5Run := symRun {noAlias := true} st5Code 0x3264#64 19

theorem st5_at : CodeAt signImage 0x3264#64 st5Code :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem stage1_run {s : MachineState} {p : Pos} {c : ℕ} {x : Node}
    (h : Later s p c 1 x) (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    ∃ u, Steps signImage s 19 19 u ∧ LaterCalled s u p c 1 x := by
  let u := st1Run.res.toState s
  have cpAddr : s.getReg .x21 + 24#64 = checkpointAddr (HT.leaf p 3) c 1 := by
    rw [h.cp]
    exact checkpoint_offset _ _ 0 1
  have cpMid : s.getReg .x21 + 32#64 = checkpointAddr (HT.leaf p 3) c 1+8#64 := by
    rw [← cpAddr,add_assoc];rfl
  have cpHigh : s.getReg .x21 + 40#64 = checkpointAddr (HT.leaf p 3) c 1+16#64 := by
    rw [← cpAddr,add_assoc];rfl
  have ob : st1Run.res.obligs s := by
    simp only [Result.obligs,st1Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh]
    have ac := checkpoint_accessible hi hc (by decide : 1 < 7)
    exact ⟨by decide,by decide,by decide,ac.2.2,ac.2.1,ac.1,by decide,by decide,by decide⟩
  have hm (q : Word) : u.getMem q =
      spill s (checkpointAddr (HT.leaf p 3) c 1) (loadNode s dst) q := by
    simp only [u,Result.toState,SymState.toState_getMem,st1Run.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh,spill,loadNode,src,dst]
    rfl
  have le : (s.getReg .x9).toNat = HT.leaf p 3 := by
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ix : (s.getReg .x20).toNat = c := by
    rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have creg : RegsPreserved LaterWrites s u := SymState.regsPreserved rfl _ _
  refine ⟨u,symRun_sound st1Run st1_at s h.pc ob,
    ⟨⟨rfl,h.stack,rfl,le,ix,rfl,rfl,later_meta h.tables hi hc (by decide) hm,?_,?_,?_,
      later_source h.input hm⟩,creg,rfl,hm⟩⟩
  all_goals
    simp only [u,Result.toState,SymState.toState_getReg,st1Run.res,RegFile.get,E.eval,BinOp.eval,h.frame]
    rfl

theorem stage2_run {s : MachineState} {p : Pos} {c : ℕ} {x : Node}
    (h : Later s p c 2 x) (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    ∃ u, Steps signImage s 19 19 u ∧ LaterCalled s u p c 2 x := by
  let u := st2Run.res.toState s
  have cpAddr : s.getReg .x21 + 48#64 = checkpointAddr (HT.leaf p 3) c 2 := by
    rw [h.cp]
    exact checkpoint_offset _ _ 0 2
  have cpMid : s.getReg .x21 + 56#64 = checkpointAddr (HT.leaf p 3) c 2+8#64 := by
    rw [← cpAddr,add_assoc];rfl
  have cpHigh : s.getReg .x21 + 64#64 = checkpointAddr (HT.leaf p 3) c 2+16#64 := by
    rw [← cpAddr,add_assoc];rfl
  have ob : st2Run.res.obligs s := by
    simp only [Result.obligs,st2Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh]
    have ac := checkpoint_accessible hi hc (by decide : 2 < 7)
    exact ⟨by decide,by decide,by decide,ac.2.2,ac.2.1,ac.1,by decide,by decide,by decide⟩
  have hm (q : Word) : u.getMem q =
      spill s (checkpointAddr (HT.leaf p 3) c 2) (loadNode s dst) q := by
    simp only [u,Result.toState,SymState.toState_getMem,st2Run.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh,spill,loadNode,src,dst]
    rfl
  have le : (s.getReg .x9).toNat = HT.leaf p 3 := by
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ix : (s.getReg .x20).toNat = c := by
    rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have creg : RegsPreserved LaterWrites s u := SymState.regsPreserved rfl _ _
  refine ⟨u,symRun_sound st2Run st2_at s h.pc ob,
    ⟨⟨rfl,h.stack,rfl,le,ix,rfl,rfl,later_meta h.tables hi hc (by decide) hm,?_,?_,?_,
      later_source h.input hm⟩,creg,rfl,hm⟩⟩
  all_goals
    simp only [u,Result.toState,SymState.toState_getReg,st2Run.res,RegFile.get,E.eval,BinOp.eval,h.frame]
    rfl

theorem stage3_run {s : MachineState} {p : Pos} {c : ℕ} {x : Node}
    (h : Later s p c 3 x) (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    ∃ u, Steps signImage s 19 19 u ∧ LaterCalled s u p c 3 x := by
  let u := st3Run.res.toState s
  have cpAddr : s.getReg .x21 + 72#64 = checkpointAddr (HT.leaf p 3) c 3 := by
    rw [h.cp]
    exact checkpoint_offset _ _ 0 3
  have cpMid : s.getReg .x21 + 80#64 = checkpointAddr (HT.leaf p 3) c 3+8#64 := by
    rw [← cpAddr,add_assoc];rfl
  have cpHigh : s.getReg .x21 + 88#64 = checkpointAddr (HT.leaf p 3) c 3+16#64 := by
    rw [← cpAddr,add_assoc];rfl
  have ob : st3Run.res.obligs s := by
    simp only [Result.obligs,st3Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh]
    have ac := checkpoint_accessible hi hc (by decide : 3 < 7)
    exact ⟨by decide,by decide,by decide,ac.2.2,ac.2.1,ac.1,by decide,by decide,by decide⟩
  have hm (q : Word) : u.getMem q =
      spill s (checkpointAddr (HT.leaf p 3) c 3) (loadNode s dst) q := by
    simp only [u,Result.toState,SymState.toState_getMem,st3Run.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh,spill,loadNode,src,dst]
    rfl
  have le : (s.getReg .x9).toNat = HT.leaf p 3 := by
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ix : (s.getReg .x20).toNat = c := by
    rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have creg : RegsPreserved LaterWrites s u := SymState.regsPreserved rfl _ _
  refine ⟨u,symRun_sound st3Run st3_at s h.pc ob,
    ⟨⟨rfl,h.stack,rfl,le,ix,rfl,rfl,later_meta h.tables hi hc (by decide) hm,?_,?_,?_,
      later_source h.input hm⟩,creg,rfl,hm⟩⟩
  all_goals
    simp only [u,Result.toState,SymState.toState_getReg,st3Run.res,RegFile.get,E.eval,BinOp.eval,h.frame]
    rfl

theorem stage4_run {s : MachineState} {p : Pos} {c : ℕ} {x : Node}
    (h : Later s p c 4 x) (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    ∃ u, Steps signImage s 19 19 u ∧ LaterCalled s u p c 4 x := by
  let u := st4Run.res.toState s
  have cpAddr : s.getReg .x21 + 96#64 = checkpointAddr (HT.leaf p 3) c 4 := by
    rw [h.cp]
    exact checkpoint_offset _ _ 0 4
  have cpMid : s.getReg .x21 + 104#64 = checkpointAddr (HT.leaf p 3) c 4+8#64 := by
    rw [← cpAddr,add_assoc];rfl
  have cpHigh : s.getReg .x21 + 112#64 = checkpointAddr (HT.leaf p 3) c 4+16#64 := by
    rw [← cpAddr,add_assoc];rfl
  have ob : st4Run.res.obligs s := by
    simp only [Result.obligs,st4Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh]
    have ac := checkpoint_accessible hi hc (by decide : 4 < 7)
    exact ⟨by decide,by decide,by decide,ac.2.2,ac.2.1,ac.1,by decide,by decide,by decide⟩
  have hm (q : Word) : u.getMem q =
      spill s (checkpointAddr (HT.leaf p 3) c 4) (loadNode s dst) q := by
    simp only [u,Result.toState,SymState.toState_getMem,st4Run.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh,spill,loadNode,src,dst]
    rfl
  have le : (s.getReg .x9).toNat = HT.leaf p 3 := by
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ix : (s.getReg .x20).toNat = c := by
    rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have creg : RegsPreserved LaterWrites s u := SymState.regsPreserved rfl _ _
  refine ⟨u,symRun_sound st4Run st4_at s h.pc ob,
    ⟨⟨rfl,h.stack,rfl,le,ix,rfl,rfl,later_meta h.tables hi hc (by decide) hm,?_,?_,?_,
      later_source h.input hm⟩,creg,rfl,hm⟩⟩
  all_goals
    simp only [u,Result.toState,SymState.toState_getReg,st4Run.res,RegFile.get,E.eval,BinOp.eval,h.frame]
    rfl

theorem stage5_run {s : MachineState} {p : Pos} {c : ℕ} {x : Node}
    (h : Later s p c 5 x) (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    ∃ u, Steps signImage s 19 19 u ∧ LaterCalled s u p c 5 x := by
  let u := st5Run.res.toState s
  have cpAddr : s.getReg .x21 + 120#64 = checkpointAddr (HT.leaf p 3) c 5 := by
    rw [h.cp]
    exact checkpoint_offset _ _ 0 5
  have cpMid : s.getReg .x21 + 128#64 = checkpointAddr (HT.leaf p 3) c 5+8#64 := by
    rw [← cpAddr,add_assoc];rfl
  have cpHigh : s.getReg .x21 + 136#64 = checkpointAddr (HT.leaf p 3) c 5+16#64 := by
    rw [← cpAddr,add_assoc];rfl
  have ob : st5Run.res.obligs s := by
    simp only [Result.obligs,st5Run.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh]
    have ac := checkpoint_accessible hi hc (by decide : 5 < 7)
    exact ⟨by decide,by decide,by decide,ac.2.2,ac.2.1,ac.1,by decide,by decide,by decide⟩
  have hm (q : Word) : u.getMem q =
      spill s (checkpointAddr (HT.leaf p 3) c 5) (loadNode s dst) q := by
    simp only [u,Result.toState,SymState.toState_getMem,st5Run.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.frame,fp,cpAddr,cpMid,cpHigh,spill,loadNode,src,dst]
    rfl
  have le : (s.getReg .x9).toNat = HT.leaf p 3 := by
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ix : (s.getReg .x20).toNat = c := by
    rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have creg : RegsPreserved LaterWrites s u := SymState.regsPreserved rfl _ _
  refine ⟨u,symRun_sound st5Run st5_at s h.pc ob,
    ⟨⟨rfl,h.stack,rfl,le,ix,rfl,rfl,later_meta h.tables hi hc (by decide) hm,?_,?_,?_,
      later_source h.input hm⟩,creg,rfl,hm⟩⟩
  all_goals
    simp only [u,Result.toState,SymState.toState_getReg,st5Run.res,RegFile.get,E.eval,BinOp.eval,h.frame]
    rfl

theorem later_run {s : MachineState} {p : Pos} {c j : ℕ} {x : Node}
    (h : Later s p c j x) (hi : HT.leaf p 3 < 412) (hc : c < 22) (hj : 1 ≤ j ∧ j ≤ 5) :
    ∃ u, Steps signImage s 19 19 u ∧ LaterCalled s u p c j x := by
  obtain ⟨hj₁,hj₂⟩ := hj
  interval_cases j
  · exact stage1_run h hi hc
  · exact stage2_run h hi hc
  · exact stage3_run h hi hc
  · exact stage4_run h hi hc
  · exact stage5_run h hi hc

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 14 instructions, 14 ordinary cycles. -/
def endSparseCode : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x08aab823#32, 0x08babc23#32,
  0x0acab023#32, 0x005a1a13#32, 0x416a06b3#32, 0xd2840713#32, 0x00d706b3#32,
  0x00a6b023#32, 0x00b6b423#32, 0x00c6b823#32, 0x239b8e63#32]

shrincs_block endSparseRun := symRun {noAlias := true} endSparseCode 0x32b0#64 14

theorem endSparse_at : CodeAt signImage 0x32b0#64 endSparseCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def EndWrites : List Reg := [.x10,.x11,.x12,.x13,.x14,.x20]

structure EndReady (s : MachineState) (p : Pos) (c : ℕ) (x : Node) : Prop extends Later s p c 6 x where
  stride : s.getReg .x22 = BitVec.ofNat 64 (8*c)
  count : s.getReg .x23 = BitVec.ofNat 64 (c+1)
  size : s.getReg .x25 = 22

def endSpill (s : MachineState) (ep cp q : Word) : Word :=
  if q = ep+16#64 then (loadNode s dst).high
  else if q = ep+8#64 then (loadNode s dst).middle else if q = ep then (loadNode s dst).low
  else if q = cp+16#64 then (loadNode s dst).high
  else if q = cp+8#64 then (loadNode s dst).middle else if q = cp then (loadNode s dst).low
  else s.getMem q

structure ChainWritten (s u : MachineState) (p : Pos) (c : ℕ) (x : Node) : Prop where
  pc : u.pc = if c+1 = 22 then 0x3520 else 0x32e8
  regs : RegsPreserved EndWrites s u
  memory : ∀ q, u.getMem q = endSpill s (endAddr endsBase c) (checkpointAddr (HT.leaf p 3) c 6) q
  endpoint : NodeAt u (endAddr endsBase c) x
  checkpoint : NodeAt u (checkpointAddr (HT.leaf p 3) c 6) x

theorem shift24 (c : ℕ) (_hc : c < 22) :
    (BitVec.ofNat 64 c <<< 5) - BitVec.ofNat 64 (8*c) = BitVec.ofNat 64 (24*c) := by
  simp only [BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  norm_num only [Nat.reducePow]
  omega

theorem end_spill_nodes {s u : MachineState} {i c : ℕ} {x : Node} (hx : NodeAt s dst x)
    (hi : i < 412) (hc : c < 22)
    (hm : ∀ q, u.getMem q = endSpill s (endAddr endsBase c) (checkpointAddr i c 6) q) :
    NodeAt u (endAddr endsBase c) x ∧ NodeAt u (checkpointAddr i c 6) x := by
  let ep := endAddr endsBase c
  let cp := checkpointAddr i c 6
  have hEp0 : ep.toNat = 16768584+24*c := endSlot hc
  have hEp1 : (ep+8#64).toNat = 16768592+24*c := endMid hc
  have hEp2 : (ep+16#64).toNat = 16768600+24*c := endHigh hc
  have hCp0 : cp.toNat = 364560+3696*i+168*c+24*6 := checkpoint_range hi hc (by decide)
  have hCp1 : (cp+8#64).toNat = 364568+3696*i+168*c+24*6 := checkpoint_mid hi hc (by decide)
  have hCp2 : (cp+16#64).toNat = 364576+3696*i+168*c+24*6 := checkpoint_high hi hc (by decide)
  have readL (q : Word) (h : q = ep ∨ q = cp) : u.getMem q = (loadNode s dst).low := by
    rw [hm q];change endSpill s ep cp q = _
    rcases h with rfl|rfl
    all_goals
      unfold endSpill
      repeat' first | rw [if_pos rfl] | rw [if_neg (by rw [BitVec.toNat_eq];omega)]
  have readM (q : Word) (h : q = ep+8#64 ∨ q = cp+8#64) : u.getMem q = (loadNode s dst).middle := by
    rw [hm q];change endSpill s ep cp q = _
    rcases h with rfl|rfl
    all_goals
      unfold endSpill
      repeat' first | rw [if_pos rfl] | rw [if_neg (by rw [BitVec.toNat_eq];omega)]
  have readH (q : Word) (h : q = ep+16#64 ∨ q = cp+16#64) : u.getMem q = (loadNode s dst).high := by
    rw [hm q];change endSpill s ep cp q = _
    rcases h with rfl|rfl
    all_goals
      unfold endSpill
      repeat' first | rw [if_pos rfl] | rw [if_neg (by rw [BitVec.toNat_eq];omega)]
  constructor
  · change NodeAt u ep x
    rw [NodeAt,readL _ (Or.inl rfl),readM _ (Or.inl rfl),readH _ (Or.inl rfl)]
    exact hx
  · change NodeAt u cp x
    rw [NodeAt,readL _ (Or.inr rfl),readM _ (Or.inr rfl),readH _ (Or.inr rfl)]
    exact hx

theorem write_end {s : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : EndReady s p c x)
    (hi : HT.leaf p 3 < 412) (hc : c < 22) :
    ∃ u, Steps signImage s 14 14 u ∧ ChainWritten s u p c x := by
  let u := endSparseRun.res.toState s
  have ptr : (s.getReg .x8 + 18446744073709550888#64) +
      ((s.getReg .x20 <<< 5) - s.getReg .x22) = endAddr endsBase c := by
    rw [h.frame,h.index,h.stride,shift24 c hc]
    rfl
  have ep0 : (fp + 18446744073709550888#64) +
      ((s.getReg .x20 <<< ((5#64).toNat % 64)) - s.getReg .x22) = endAddr endsBase c := by simpa only [h.frame,show (5#64).toNat % 64 = 5 by rfl] using ptr
  have cp0 : s.getReg .x21+144#64 = checkpointAddr (HT.leaf p 3) c 6 := by
    rw [h.cp]
    exact checkpoint_offset _ _ 0 6
  have cp1 : s.getReg .x21+152#64 = checkpointAddr (HT.leaf p 3) c 6+8#64 := by
    rw [← cp0,add_assoc];rfl
  have cp2 : s.getReg .x21+160#64 = checkpointAddr (HT.leaf p 3) c 6+16#64 := by
    rw [← cp0,add_assoc];rfl
  have ob : endSparseRun.res.obligs s := by
    simp only [Result.obligs,endSparseRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      ep0,cp0,cp1,cp2,h.frame,show (0#64) = (0:Word) by rfl,add_zero]
    have e := accessible_end hc
    have b := checkpoint_accessible hi hc (by decide : 6 < 7)
    exact ⟨e.2.2,e.2.1,e.1,b.2.2,b.2.1,b.1,by decide,by decide,by decide⟩
  have hm (q : Word) : u.getMem q =
      endSpill s (endAddr endsBase c) (checkpointAddr (HT.leaf p 3) c 6) q := by
    simp only [u,Result.toState,SymState.toState_getMem,endSparseRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      ep0,cp0,cp1,cp2,h.frame,endSpill,loadNode,show (0#64) = (0:Word) by rfl,add_zero]
    rfl
  have eq : s.getReg .x23 = s.getReg .x25 ↔ c+1 = 22 := by
    rw [h.count,h.size,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have pc : u.pc = if c+1 = 22 then 0x3520 else 0x32e8 := by
    simp only [u,Result.toState,SymState.toState_pc,endSparseRun.res,E.eval,CmpOp.eval,beq_iff_eq,eq]
    rfl
  have out := end_spill_nodes h.input hi hc hm
  exact ⟨u,symRun_sound endSparseRun endSparse_at s h.pc ob,pc,SymState.regsPreserved rfl _ _,hm,out.1,out.2⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem leaf_emit {s u : MachineState} (h : Loaded s u) :
    Steps signImage u 41 41 (emitLeafRun.res.toState u) := by
  apply symRun_sound emitLeafRun emitLeaf_at u h.pc
  simp only [Result.obligs,emitLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame,fp]
  decide

theorem emit_store {s u : MachineState} (h : Loaded s u) (q : Word) :
    (emitLeafRun.res.toState u).getMem q = storeBlock s dst (packet s) q := by
  simp only [Result.toState,SymState.toState_getMem,emitLeafRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    h.frame,h.leaf,h.layer,h.tree,h.n0,h.n1,h.n2,h.n3,h.n4,h.n5,h.n6,h.n7,h.n8,
    storeBlock,packet,foldWords,head,dst,ep0,ep1,ep2,loadNode,mix40,mix41,mix42,
    show (0:Word) = 0#64 from rfl,BitVec.or_zero]
  simp only [MachineState.getMem,h.memory,BitVec.or_comm]
  rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure Replied (s u : MachineState) (ans : Answer) : Prop where
  pc : u.pc = 0x3618
  stack : u.getReg .x2 = sp
  frame : u.getReg .x8 = fp
  a0 : u.getMem 16769176 = ans.extractLsb' 0 64
  a1 : u.getMem 16769184 = b ans
  a2 : u.getMem 16769192 = c ans
  a3 : u.getMem 16769200 = d ans
  memory : ∀ q : Word, q.toNat < 16769112 ∨ 16769208 ≤ q.toNat → u.getMem q = s.getMem q

theorem hash_leaf {s : MachineState} {p : Pos} {ends : List Node} (h : Ready s p ends) :
    Within signImage s (ask (HT.leafBlock p 3 ends)) 191 (Replied s) := by
  have load := leaf_loaded h
  have step : Steps signImage s 61 61 (sending s) := (leaf_load h).trans (leaf_emit load)
  have h₁ : (sending s).getReg .x10 = dst := by
    simp only [sending,Result.toState,SymState.toState_getReg,emitLeafRun.res,RegFile.get,E.eval,BinOp.eval,load.frame]
    rfl
  have h₂ : (sending s).getReg .x11 = 64 := rfl
  have h₃ : (sending s).getReg .x12 = src := by
    simp only [sending,Result.toState,SymState.toState_getReg,emitLeafRun.res,RegFile.get,E.eval,BinOp.eval,load.frame]
    rfl
  have h₅ : (sending s).getReg .x5 = 0 := rfl
  have hv : hashArgumentsValid (sending s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 h₁ h₂ h₃ (by decide) <;> decide
  have hstore : ∀ q : Word, (sending s).getMem q = storeBlock s dst (packet s) q := emit_store load
  have hx : hashInput (sending s) = asQuery (HT.leafBlock p 3 ends) := by
    rw [read_block hstore _ _ h₁ h₂,packet_value h] <;> decide
  have he : fetch signImage (sending s) = some (.base .ECALL) := by
    unfold fetch;rw [show (sending s).pc = 0x3614 from rfl];rfl
  refine (SimRun.steps_then step (SimRun.of_hash he h₅ hv hx)).conseq (by decide) ?_
  rintro v ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sending s) ans
  rw [h₃] at hw
  have hr := writeHash_getReg (sending s) ans
  refine ⟨⟨(writeHash_pc _ _).trans rfl,(hr _).trans h.stack,(hr _).trans h.frame,
    hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_⟩,le_rfl⟩
  intro q hq
  rw [writeHash_getMem_ne,hstore,storeBlock]
  · repeat' rw [if_neg (by intro eq;subst q;exact absurd hq (by decide))]
  all_goals rw [h₃];intro eq;subst q;exact absurd hq (by decide)

theorem reduce_leaf {s u : MachineState} {ans : Answer} (h : Replied s u ans) :
    ∃ v, Steps signImage u 16 25 v ∧ v.pc = 0x3658 ∧ v.getReg .x2 = sp ∧
      (⟨v.getReg .x10,v.getReg .x11,0⟩ : Triple).Holds (reduce merkleRadix ans) ∧ v.mem = u.mem := by
  let v := reduceLeafRun.res.toState u
  have ho : reduceLeafRun.res.obligs u := by
    simp only [Result.obligs,reduceLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    decide
  have hv := symRun_sound reduceLeafRun reduceLeaf_at u h.pc ho
  have hm : v.getReg .x11 = (merkleHigh ans <<< 56) ||| (b ans &&& 0x00ffffffffffffff) := by
    simp only [v,Result.toState,SymState.toState_getReg,reduceLeafRun.res,RegFile.get,E.eval,
      BinOp.eval,h.frame,fp,show (16769312:Word)+18446744073709551488#64 = 16769184 by rfl,
      show (16769312:Word)+18446744073709551496#64 = 16769192 by rfl,
      show (16769312:Word)+18446744073709551504#64 = 16769200 by rfl,
      h.a1,h.a2,h.a3,show (8#64).toNat % 64 = 8 from rfl,show (56#64).toNat % 64 = 56 from rfl,
      show 135#64 = (135:Word) from rfl,merge_prefix,mask_mid]
    rfl
  have hl : v.getReg .x10 = ans.extractLsb' 0 64 := by
    simp only [v,Result.toState,SymState.toState_getReg,reduceLeafRun.res,RegFile.get,E.eval,h.frame]
    exact h.a0
  refine ⟨v,hv,rfl,h.stack,⟨?_,show (0:Word).toNat < 2 by decide⟩,rfl⟩
  change registers (v.getReg .x10) (v.getReg .x11) 0 = _
  rw [hl,hm,BitVec.or_comm];exact merkle ans

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Compress the three final chains, reduce the oracle answer and return the
packed two-word leaf through the actual signer frame. -/
theorem finish {orig s : MachineState} {p : Pos} {ends : List Node}
    (h : Ready s p ends) (save : BuildFrame.Saved orig s) :
    Within signImage s (reduce merkleRadix <$> ask (HT.leafBlock p 3 ends)) 231
      (fun u x => BuildFrame.Returned orig u x ∧
        ∀ q : Word, q.toNat < 16769112 ∨ 16769208 ≤ q.toNat → u.getMem q = s.getMem q) := by
  have run := (hash_leaf h).map (reduce merkleRadix)
    (Q:=fun u x => ∃ ans, x = reduce merkleRadix ans ∧ Replied s u ans)
    (fun _ ans post => ⟨ans,rfl,post⟩)
  refine run.suffix_steps (e:=40) ?_
  rintro v x ⟨ans,rfl,hv⟩
  obtain ⟨w,hw,hpc,hsp,hx,hm⟩ := reduce_leaf hv
  have hold : BuildFrame.Saved orig w := by
    apply save.move
    intro q hq _
    exact (congrFun hm q).trans (hv.memory q (Or.inr hq))
  obtain ⟨u,hu,hret,hmem⟩ := BuildFrame.pop hpc hsp hold hx
  exact ⟨u,31,40,hw.trans hu,by decide,by decide,hret,
    fun q hq => (congrFun hmem q).trans ((congrFun hm q).trans (hv.memory q hq))⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafFinish

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open TopLeaves (leafSlot leafWords leaf_nat leaf_mid leaf_next)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 5 instructions, 5 ordinary cycles. -/
def topCallCode : List (BitVec 32) := [
  0x00000613#32, 0x00048513#32, 0x00090593#32, 0x00001097#32, 0xa84080e7#32]

shrincs_block topCallRun := symRun {noAlias := true} topCallCode 0x2580#64 5

theorem topCall_at : CodeAt signImage 0x2580#64 topCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def topSaveCode : List (BitVec 32) := [
  0x00abb023#32, 0x00bbb423#32, 0x010b8b93#32, 0x00190913#32, 0xf1bb82e3#32]

shrincs_block topSaveRun := symRun {noAlias := true} topSaveCode 0x2594#64 5

theorem topSave_at : CodeAt signImage 0x2594#64 topSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Call (s : MachineState) (i : ℕ) : Prop where
  pc : s.pc = 0x2580
  depth : s.getReg .x9 = 3
  index : s.getReg .x18 = BitVec.ofNat 64 i
  stack : s.getReg .x2 = BuildFrame.fp

structure Invoked (s u : MachineState) (i : ℕ) : Prop where
  pc : u.pc = 0x3010
  layer : u.getReg .x10 = 3
  leaf : u.getReg .x11 = BitVec.ofNat 64 i
  dig : u.getReg .x12 = 0
  ra : u.getReg .x1 = 0x2594
  stack : u.getReg .x2 = BuildFrame.fp
  regs : RegsPreserved [.x1,.x10,.x11,.x12] s u
  mem : u.mem = s.mem

theorem invoke {s : MachineState} {i : ℕ} (h : Call s i) :
    ∃ u, Steps signImage s 5 5 u ∧ Invoked s u i :=
  ⟨_,symRun_sound topCallRun topCall_at s h.pc (by trivial),
    ⟨rfl,h.depth,h.index,rfl,rfl,h.stack,SymState.regsPreserved rfl _ _,rfl⟩⟩

structure Saving (s : MachineState) (i limit : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x2594
  index : s.getReg .x18 = BitVec.ofNat 64 i
  dst : s.getReg .x23 = leafSlot i
  stop : s.getReg .x27 = leafSlot limit
  value : (⟨s.getReg .x10,s.getReg .x11,0⟩ : Triple).Holds x

structure Published (s u : MachineState) (i limit : ℕ) (x : Node) : Prop where
  pc : u.pc = if i+1 = limit then 0x24a8 else 0x25a8
  index : u.getReg .x18 = BitVec.ofNat 64 (i+1)
  dst : u.getReg .x23 = leafSlot (i+1)
  regs : RegsPreserved [.x18,.x23] s u
  value : (TopLeaves.leafWords u i).Holds x
  memory : ∀ q : Word, q ≠ leafSlot i → q ≠ leafSlot i+8#64 → u.getMem q = s.getMem q

theorem publish {s : MachineState} {i limit : ℕ} {x : Node} (h : Saving s i limit x)
    (hi : i < limit) (hl : limit ≤ 412) :
    ∃ u, Steps signImage s 5 5 u ∧ Published s u i limit x := by
  let u := topSaveRun.res.toState s
  have ob : topSaveRun.res.obligs s := by
    simp only [Result.obligs,topSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.dst,
      show (0#64) = (0:Word) by rfl,add_zero]
    refine ⟨?_,?_⟩ <;> apply accessValid_of_nat <;>
      simp only [leaf_nat (hi.le.trans hl),leaf_mid (hi.le.trans hl),MEMORY_BYTES] <;> omega
  have hw (q : Word) : u.getMem q = if q = leafSlot i+8#64 then s.getReg .x11
      else if q = leafSlot i then s.getReg .x10 else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,topSaveRun.res,memEval,Addr.eval,E.eval,
      h.dst,show (0#64) = (0:Word) by rfl,add_zero]
  have eq : leafSlot (i+1) = leafSlot limit ↔ i+1 = limit := by
    rw [BitVec.toNat_eq,leaf_nat (by omega),leaf_nat hl]
    omega
  refine ⟨u,symRun_sound topSaveRun topSave_at s h.pc ob,⟨?_,?_,?_,SymState.regsPreserved rfl _ _,?_,?_⟩⟩
  · simp only [u,Result.toState,SymState.toState_pc,topSaveRun.res,E.eval,BinOp.eval,
      CmpOp.eval,h.dst,h.stop,leaf_next,beq_iff_eq,eq]
    rfl
  · simp only [u,Result.toState,SymState.toState_getReg,topSaveRun.res,RegFile.get,E.eval,BinOp.eval,
      h.index,← bv_ofNat_add]
  · simp only [u,Result.toState,SymState.toState_getReg,topSaveRun.res,RegFile.get,E.eval,BinOp.eval,h.dst,leaf_next]
  · have ne : leafSlot i ≠ leafSlot i+8#64 := by
      rw [ne_eq,BitVec.toNat_eq,leaf_nat (hi.le.trans hl),leaf_mid (hi.le.trans hl)];omega
    simp only [TopLeaves.leafWords,hw,ne,if_false,if_true,h.value]
  · intro q ha hb
    simp only [hw,ha,hb,if_false]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafCall

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafGroup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves nGrps)
open TopLeaves (leafSlot leafWords)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 4 instructions, 7 ordinary cycles. -/
def groupSelectCode : List (BitVec 32) := [
  0xf8043503#32, 0x02a9b5b3#32, 0x0035d593#32, 0x069d6e63#32]

shrincs_block groupSelectRun := symRun {noAlias := true} groupSelectCode 0x24cc#64 4

theorem groupSelect_at : CodeAt signImage 0x24cc#64 groupSelectCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def groupCallCode : List (BitVec 32) := [
  0x00048513#32, 0x00000097#32, 0x7b4080e7#32]

shrincs_block groupCallRun := symRun {noAlias := true} groupCallCode 0x2554#64 3

theorem groupCall_at : CodeAt signImage 0x2554#64 groupCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def groupMoreCode : List (BitVec 32) := [
  0xfc9d6ce3#32]

shrincs_block groupMoreRun := symRun {noAlias := true} groupMoreCode 0x25a8#64 1

theorem groupMore_at : CodeAt signImage 0x25a8#64 groupMoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def magic : Word := 0xaaaaaaaaaaaaaaab

theorem magic_div {g : ℕ} (hg : g < 35) :
    rv64_mulhu (BitVec.ofNat 64 (12*g)) magic >>> 3 = BitVec.ofNat 64 g := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,show magic.toNat = 12297829382473034411 by decide,
    Nat.mod_eq_of_lt (by omega : 12*g < 2^64),Nat.mod_eq_of_lt (by omega : g < 2^64),
    Nat.div_div_eq_div_mul]
  omega

structure GroupStart (s : MachineState) (g : ℕ) : Prop where
  pc : s.pc = 0x24cc
  frame : s.getReg .x8 = TopLeaves.leafStack
  stack : s.getReg .x2 = BuildFrame.fp
  layer : s.getReg .x9 = 3
  start : s.getReg .x19 = BitVec.ofNat 64 (12*g)
  limit : s.getReg .x26 = 2
  inv : s.getMem 16769328 = magic

structure CoeffCall (s u : MachineState) (g : ℕ) : Prop where
  pc : u.pc = 0x2d0c
  depth : u.getReg .x10 = 3
  group : u.getReg .x11 = BitVec.ofNat 64 g
  ret : u.getReg .x1 = 0x2560
  stack : u.getReg .x2 = BuildFrame.fp
  regs : RegsPreserved [.x1,.x10,.x11] s u
  mem : u.mem = s.mem

theorem call_coeff {s : MachineState} {g : ℕ} (h : GroupStart s g) (hg : g < 35) :
    ∃ u, Steps signImage s 7 10 u ∧ CoeffCall s u g := by
  let v := groupSelectRun.res.toState s
  let u := groupCallRun.res.toState v
  have ho : groupSelectRun.res.obligs s := by
    simp only [Result.obligs,groupSelectRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    decide
  have step := symRun_sound groupSelectRun groupSelect_at s h.pc ho
  have next : v.pc = 0x2554 := by
    simp only [v,Result.toState,SymState.toState_pc,groupSelectRun.res,E.eval,CmpOp.eval,h.layer,h.limit]
    rfl
  have y := symRun_sound groupCallRun groupCall_at v next (by trivial)
  have a : RegsPreserved [.x10,.x11] s v := SymState.regsPreserved rfl _ _
  have b : RegsPreserved [.x1,.x10] v u := SymState.regsPreserved rfl _ _
  refine ⟨u,step.trans y,rfl,h.layer,?_,rfl,h.stack,a.trans b (by decide) (by decide),rfl⟩
  · have z : s.getMem (TopLeaves.leafStack + 18446744073709551488#64) = magic := h.inv
    change v.getReg .x11 = _
    simp only [v,Result.toState,SymState.toState_getReg,groupSelectRun.res,RegFile.get,E.eval,BinOp.eval,
      h.frame,h.start,z]
    exact magic_div hg

theorem next_leaf {s : MachineState} (hpc : s.pc = 0x25a8) (hl : s.getReg .x9 = 3)
    (hlim : s.getReg .x26 = 2) :
    ∃ u, Steps signImage s 1 1 u ∧ u.pc = 0x2580 ∧ u.mem = s.mem ∧
      ∀ r, u.getReg r = s.getReg r := by
  let u := groupMoreRun.res.toState s
  refine ⟨u,symRun_sound groupMoreRun groupMore_at s hpc (by trivial),?_,rfl,?_⟩
  · simp only [u,Result.toState,SymState.toState_pc,groupMoreRun.res,E.eval,CmpOp.eval,hl,hlim]
    rfl
  · exact fun r => SymState.regsPreserved (clob:=[]) rfl _ _ r (by simp)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafGroup

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.TopCallees
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open LeafHorner (CoeffAt)
open LeafWalk (checkpointAddr)
open KeyRoot (Within)
set_option autoImplicit false

def callerStack : Word := 16769312

structure CoeffInput (s : MachineState) (seed : Seed) (p : Pos) (g : ℕ) : Prop where
  pc : s.pc = 0x2d0c
  link : s.getReg .x1 = 0x2560
  stack : s.getReg .x2 = callerStack
  depth : s.getReg .x10 = 3
  group : s.getReg .x11 = BitVec.ofNat 64 g
  groupBound : g < 35
  leaves : s.getMem 16773520 = 412
  tree : (s.getMem 364552).toNat = HT.tree p 3
  low : s.getMem 339536 = seed.extractLsb' 0 64
  high : s.getMem 339544 = seed.extractLsb' 64 64

def CoeffFrame (s u : MachineState) : Prop :=
  ∀ q : Word, (q.toNat < 362048 ∨ 362656 ≤ q.toNat) →
    (q.toNat < 16768752 ∨ 16769312 ≤ q.toNat) → u.getMem q = s.getMem q

structure CoeffReturn (s u : MachineState) (co : List ℕ) : Prop where
  pc : u.pc = 0x2560
  stack : u.getReg .x2 = callerStack
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  count : u.getMem 362048 = BitVec.ofNat 64 co.length
  value : CoeffAt u co
  frame : CoeffFrame s u

def CoeffSpec : Prop :=
  ∀ {s : MachineState} {seed : Seed} {p : Pos} {g : ℕ}, CoeffInput s seed p g →
    Within signImage s (coeffsM seed p 3 g) 124000 (CoeffReturn s)

structure LeafInput (s : MachineState) (p : Pos) (co : List ℕ) : Prop where
  pc : s.pc = 0x3010
  link : s.getReg .x1 = 0x2594
  stack : s.getReg .x2 = callerStack
  depth : s.getReg .x10 = 3
  leaf : s.getReg .x11 = BitVec.ofNat 64 (HT.leaf p 3)
  tables : Meta .signer s p 3
  count : s.getMem 362048 = BitVec.ofNat 64 co.length
  coeff : CoeffAt s co

def LeafFrame (s u : MachineState) (i : ℕ) : Prop :=
  ∀ q : Word, (q.toNat < 16768256 ∨ 16769312 ≤ q.toNat) →
    (q.toNat < 364560+3696*i ∨ 364560+3696*(i+1) ≤ q.toNat) → u.getMem q = s.getMem q

structure LeafReturned (s u : MachineState) (p : Pos) (leaf : Leaf) : Prop where
  pc : u.pc = 0x2594
  stack : u.getReg .x2 = callerStack
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  node : (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds leaf.node
  frame : LeafFrame s u (HT.leaf p 3)
  checkpoints : ∀ c < 22, ∀ j < 7,
    NodeAt u (checkpointAddr (HT.leaf p 3) c j) ((leaf.chains.getD c default).checkpoints.getD j 0)

def LeafSpec : Prop :=
  ∀ {s : MachineState} {p : Pos} {co : List ℕ}, LeafInput s p co →
    Within signImage s (buildLeafM p 3 co []) 296215 (LeafReturned s · p)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.TopCallees
