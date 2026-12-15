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

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem Ends.transport {s u : MachineState} {es : List Node} (h : Ends s es) (hl : es.length ≤ 22)
    (m : ∀ q : Word, 16768584 ≤ q.toNat → q.toNat < 16769112 → u.getMem q = s.getMem q) : Ends u es := by
  intro i hi
  have hc : i < 22 := by omega
  have lo := endSlot hc
  have mid := endMid hc
  have high := endHigh hc
  unfold NodeAt
  rw [m _ (by omega) (by omega), m _ (by omega) (by omega), m _ (by omega) (by omega)]
  exact h i hi

theorem done_meta {s u : MachineState} {p : Pos} {x : Node} (h : Meta .signer s p 3)
    (d : Done s u x) : Meta .signer u p 3 := by
  constructor
  · exact (d.memory _ (by unfold Live untouched;decide)).trans h.len
  · exact (d.memory _ (by unfold Live untouched;decide)).trans h.width
  · rw [d.memory _ (by unfold Live untouched;decide)]
    exact h.tree

theorem stage_aligned (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 6) :
    stagePC j &&& ~~~1#64 = stagePC j := by
  obtain ⟨lo,hi⟩ := hj
  interval_cases j <;> decide

def piece (j : ℕ) := stageStop j - 8*j

theorem piece_bounds (j : ℕ) (hj : j ≤ 5) :
    piece j ≤ 8 ∧ 8*j+piece j = stageStop j ∧ stageStop j ≤ 42 := by
  unfold piece stageStop
  omega

theorem left_limbs {i c j : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) :
    ∀ k < 3, Live (checkpointAddr i c j + BitVec.ofNat 64 (8*k)) := by
  intro k hk
  have lo := checkpoint_range hi hc hj
  have mi := checkpoint_mid hi hc hj
  have hh := checkpoint_high hi hc hj
  have reach : (checkpointAddr i c j + BitVec.ofNat 64 (8*k)).toNat < 1887312 := by
    interval_cases k <;> first
      | (change (checkpointAddr i c j+0).toNat < _;rw [add_zero];omega)
      | (change (checkpointAddr i c j+8#64).toNat < _;omega)
      | (change (checkpointAddr i c j+16#64).toNat < _;omega)
  refine ⟨Or.inl (by omega),?_,?_⟩
  all_goals
    unfold untouched
    refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at reach <;> exact absurd reach (by decide)

theorem spill_checkpoint {s : MachineState} {i c j : ℕ} {x : Triple}
    (hi : i < 412) (hc : c < 22) (hj : j < 7) :
    spill s (checkpointAddr i c j) x (checkpointAddr i c j) = x.low ∧
      spill s (checkpointAddr i c j) x (checkpointAddr i c j+8#64) = x.middle ∧
      spill s (checkpointAddr i c j) x (checkpointAddr i c j+16#64) = x.high := by
  have lo := checkpoint_range hi hc hj
  have mi := checkpoint_mid hi hc hj
  have hh := checkpoint_high hi hc hj
  obtain ⟨_,a0,_⟩ := left_limbs hi hc hj 0 (by decide)
  obtain ⟨_,a1,_⟩ := left_limbs hi hc hj 1 (by decide)
  obtain ⟨_,a2,_⟩ := left_limbs hi hc hj 2 (by decide)
  rw [show (BitVec.ofNat 64 (8*0)) = (0:Word) by rfl,add_zero] at a0
  change untouched (checkpointAddr i c j+8#64) src at a1
  change untouched (checkpointAddr i c j+16#64) src at a2
  have ne0 : checkpointAddr i c j ≠ checkpointAddr i c j+8#64 := by
    rw [ne_eq,BitVec.toNat_eq];omega
  have ne1 : checkpointAddr i c j ≠ checkpointAddr i c j+16#64 := by
    rw [ne_eq,BitVec.toNat_eq];omega
  have ne2 : checkpointAddr i c j+8#64 ≠ checkpointAddr i c j+16#64 := by
    rw [ne_eq,BitVec.toNat_eq];omega
  simp only [spill,a0.1,a0.2.1,a0.2.2,a1.1,a1.2.1,a1.2.2,a2.1,a2.2.1,a2.2.2,
    ne0,ne1,ne2,if_false,if_true,true_and,eq_self]

theorem spill_ends {s u : MachineState} {i c j : ℕ} {es : List Node} {x : Triple}
    (h : Ends s es) (hl : es.length ≤ 22) (hi : i < 412) (hc : c < 22) (hj : j < 7)
    (hm : ∀ q, u.getMem q = spill s (checkpointAddr i c j) x q) : Ends u es := by
  apply h.transport hl
  intro q lo high
  rw [hm]
  apply spill_frame
  · unfold untouched
    refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at high <;> exact absurd high (by decide)
  · exact checkpoint_nat_bounds hi hc hj q (Or.inr (by omega))

structure StageReturned (s u : MachineState) (p : Pos) (c j : ℕ) (x y : Node) : Prop where
  next : Later u p c (j+1) y
  checkpoint : NodeAt u (checkpointAddr (HT.leaf p 3) c j) x
  memory : ∀ q : Word, Live q → untouched q (checkpointAddr (HT.leaf p 3) c j) →
    u.getMem q = s.getMem q
  carry : ∀ r ∈ [.x18,.x22,.x23,.x24,.x25,.x26,.x27], u.getReg r = s.getReg r

theorem carried_mem {s v u : MachineState} {i c j : ℕ} {t : Triple} {y : Node}
    (hm : ∀ q : Word, v.getMem q = spill s (checkpointAddr i c j) t q)
    (d : Done v u y) (q : Word) (live : Live q) (a : untouched q (checkpointAddr i c j)) :
    u.getMem q = s.getMem q :=
  (d.memory q live).trans ((hm q).trans (spill_frame live.2.1 a))

theorem walked_checkpoint {s v u : MachineState} {i c j : ℕ} {t : Triple} {x y : Node}
    (hi : i < 412) (hc : c < 22) (hj : j < 7) (hx : t.Holds x)
    (hm : ∀ q : Word, v.getMem q = spill s (checkpointAddr i c j) t q)
    (d : Done v u y) : NodeAt u (checkpointAddr i c j) x := by
  have h := spill_checkpoint (s:=s) (x:=t) hi hc hj
  have h0 : Live (checkpointAddr i c j) := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) by rfl,add_zero] using left_limbs hi hc hj 0 (by decide)
  have h1 : Live (checkpointAddr i c j + 8#64) := left_limbs hi hc hj 1 (by decide)
  have h2 : Live (checkpointAddr i c j + 16#64) := left_limbs hi hc hj 2 (by decide)
  unfold NodeAt
  rw [d.memory _ h0,d.memory _ h1,d.memory _ h2,hm _,hm _,hm _,h.1,h.2.1,h.2.2]
  exact hx

theorem run_later {s : MachineState} {p : Pos} {c j : ℕ} {x : Node} {es : List Node}
    (h : Later s p c j x) (hi : HT.leaf p 3 < 412) (hc : c < 22) (hj : 1 ≤ j ∧ j ≤ 5)
    (e : Ends s es) (hs : es.length ≤ 22) (he : c ≥ 19 → es.length = 19) :
    Within signImage s (HT.walkM ask p 3 c es (piece j) (8*j) x) (90+226*piece j) (StageReturned s · p c j x) := by
  obtain ⟨v,hv,cv⟩ := later_run h hi hc hj
  have b := piece_bounds j hj.2
  have a : Args v p c (8*j) (8*j+piece j) x := by rw [b.2.1];exact cv.args
  have en := spill_ends e hs hi hc (by omega : j < 7) cv.mem
  have sim := walk a hc (by omega) en he
  have pref := Within.prefix_steps hv sim (e:=19) le_rfl le_rfl
  refine pref.weaken (by omega) ?_
  intro u y d
  have unchanged (r : Reg) (hp : r ∈ preserved) (hr : r ∉ LaterWrites) :
      u.getReg r = s.getReg r := (d.regs r hp).trans (cv.regs r hr)
  have nxt : Later u p c (j+1) y :=
    ⟨by rw [d.pc,cv.returnPC,stage_aligned _ (by omega)],(unchanged _ (by decide) (by decide)).trans h.frame,
     (unchanged _ (by decide) (by decide)).trans h.stack,(unchanged _ (by decide) (by decide)).trans h.index,
     (unchanged _ (by decide) (by decide)).trans h.cp,(unchanged _ (by decide) (by decide)).trans h.leaf,
     done_meta a.tables d,d.out⟩
  refine ⟨nxt,walked_checkpoint hi hc (by omega) (show (loadNode s dst).Holds x from h.input) cv.mem d,fun q => carried_mem cv.mem d q,?_⟩
  intro r hr
  exact unchanged r (by cases r <;> simp_all [preserved]) (by cases r <;> simp_all [LaterWrites])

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

def tailM (p : Pos) (c : ℕ) (es : List Node) : ℕ → ℕ → Node → OracleComp HashSpec (List Node)
  | 0, _, _ => pure []
  | n+1, j, x => do
    let y ← HT.walkM ask p 3 c es (piece j) (8*j) x
    let ys ← tailM p c es n (j+1) y
    pure (y::ys)

def walkCarry : List Reg := [.x18,.x22,.x23,.x24,.x25,.x26,.x27]

def untouchedAll (q : Word) (i c j n : ℕ) := ∀ k, j ≤ k → k < j+n → untouched q (checkpointAddr i c k)

structure TailReturned (s u : MachineState) (p : Pos) (c j n : ℕ) (x : Node) (ys : List Node) : Prop where
  count : ys.length = n
  next : Later u p c (j+n) (ys.foldl (fun _ y => y) x)
  written : ∀ k, k < n → NodeAt u (checkpointAddr (HT.leaf p 3) c (j+k)) ((x::ys).getD k 0)
  memory : ∀ q : Word, Live q → untouchedAll q (HT.leaf p 3) c j n → u.getMem q = s.getMem q
  carry : ∀ r ∈ walkCarry, u.getReg r = s.getReg r

theorem checkpoint_limb {i c j d : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) (hd : d < 3) :
    (checkpointAddr i c j+BitVec.ofNat 64 (8*d)).toNat = 364560+3696*i+168*c+24*j+8*d := by
  rw [BitVec.toNat_add,checkpoint_range hi hc hj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*d < 2^64)]
  omega

theorem checkpoint_disjoint {i c j k d : ℕ} (hi : i < 412) (hc : c < 22)
    (hj : j < 7) (hk : k < 7) (hd : d < 3) (hn : j ≠ k) :
    untouched (checkpointAddr i c j+BitVec.ofNat 64 (8*d)) (checkpointAddr i c k) := by
  have e := checkpoint_limb hi hc hj hd
  have e0 := checkpoint_range hi hc hk
  have e1 := checkpoint_mid hi hc hk
  have e2 := checkpoint_high hi hc hk
  unfold untouched
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> have := congrArg BitVec.toNat eq <;> omega

theorem checkpoint_keep {s u : MachineState} {i c j t : ℕ} {x : Node}
    (h : NodeAt s (checkpointAddr i c j) x)
    (hi : i < 412) (hc : c < 22) (hj : j < 7) (ht : j+t < 7)
    (m : ∀ q : Word, Live q → untouchedAll q i c (j+1) t → u.getMem q = s.getMem q) :
    NodeAt u (checkpointAddr i c j) x := by
  have same (d : ℕ) (hd : d < 3) : u.getMem (checkpointAddr i c j+BitVec.ofNat 64 (8*d)) =
      s.getMem (checkpointAddr i c j+BitVec.ofNat 64 (8*d)) := by
    apply m _ (left_limbs hi hc hj d hd)
    intro k lk hk
    exact checkpoint_disjoint hi hc hj (by omega) hd (by omega)
  have r0 : u.getMem (checkpointAddr i c j) = s.getMem (checkpointAddr i c j) := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using same 0 (by decide)
  unfold NodeAt
  have r1 : u.getMem (checkpointAddr i c j+8#64) = s.getMem (checkpointAddr i c j+8#64) := same 1 (by decide)
  have r2 : u.getMem (checkpointAddr i c j+16#64) = s.getMem (checkpointAddr i c j+16#64) := same 2 (by decide)
  rw [r0,r1,r2]
  exact h

theorem stage_ends {s u : MachineState} {p : Pos} {c j : ℕ} {x y : Node} {es : List Node}
    (h : StageReturned s u p c j x y) (e : Ends s es) (hl : es.length ≤ 22)
    (hi : HT.leaf p 3 < 412) (hc : c < 22) (hj : j < 7) : Ends u es := by
  apply e.transport hl
  intro q lo hi'
  apply h.memory q
  · refine ⟨Or.inr (by omega),?_,?_⟩
    all_goals
      unfold untouched
      refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst q <;> first | exact absurd lo (by decide) | exact absurd hi' (by decide)
  · exact checkpoint_nat_bounds hi hc hj q (Or.inr (by omega))

theorem run_tail {s : MachineState} {p : Pos} {c j n : ℕ} {x : Node} {es : List Node}
    (h : Later s p c j x) (hi : HT.leaf p 3 < 412) (hc : c < 22) (hj : 1 ≤ j)
    (hn : j+n ≤ 6) (e : Ends s es) (hs : es.length ≤ 22) (he : c ≥ 19 → es.length = 19) :
    Within signImage s (tailM p c es n j x) (1898*n) (fun u ys => TailReturned s u p c j n x ys) := by
  induction n generalizing s j x with
  | zero =>
    simp only [tailM,Nat.mul_zero]
    exact Within.ret [] ⟨rfl,by simpa only [Nat.add_zero,List.foldl_nil] using h,
      fun _ hk => False.elim (Nat.not_lt_zero _ hk),fun _ _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    simp only [tailM]
    have z := (run_later h hi hc ⟨hj,by omega⟩ e hs he).weaken
      (e:=1898) (by have := (piece_bounds j (by omega)).1;omega) (fun _ _ d => d)
    rw [Nat.mul_succ,Nat.add_comm (1898*n)]
    refine z.bind ?_
    intro u y d
    have tail := ih d.next (by omega) (by omega) (stage_ends d e hs hi hc (by omega))
    have out := tail.bind (e:=0) (f:=fun ys => pure (y::ys))
      (Q:=fun v ys => TailReturned s v p c j (n+1) x ys) ?_
    · simpa only [Nat.add_zero] using out
    intro v ys r
    apply Within.ret
    refine ⟨by simp [r.count],?_,?_,?_,?_⟩
    · simpa only [List.foldl_cons,show j+1+n = j+(n+1) by omega] using r.next
    · intro k hk
      cases k with
      | zero =>
        simpa only [Nat.add_zero,List.getD_cons_zero] using
          checkpoint_keep d.checkpoint hi hc (by omega : j < 7) (by omega : j+n < 7) r.memory
      | succ k =>
        simpa only [List.getD_cons_succ,show j+(k+1) = j+1+k by omega] using r.written k (by omega)
    · intro q live all
      exact (r.memory q live (fun k lo hi => all k (by omega) (by omega))).trans
        (d.memory q live (all _ le_rfl (by omega)))
    · intro reg hr
      exact (r.carry reg hr).trans (d.carry reg hr)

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

theorem first_checkpoint_reg {s : MachineState} {p : Pos} {c : ℕ} {x : Node}
    (h : SparseStart s p c x) :
    (first (branch s)).getReg .x21 = checkpointAddr (HT.leaf p 3) c 0 := by
  have hf : (branch s).getReg .x8 = fp := h.frame
  have hg : (branch s).getMem ((16769312:Word)+18446744073709550864#64) =
      BitVec.ofNat 64 (364560+3696*HT.leaf p 3) := h.group
  have hx : (branch s).getReg .x20 = BitVec.ofNat 64 c := h.index
  simp only [first,Result.toState,SymState.toState_getReg,prepFirstWalkRun.res,RegFile.get,
    E.eval,BinOp.eval,hf,hx,fp,hg,row_checkpoint]

theorem first_stride {s : MachineState} {p : Pos} {c : ℕ} {x : Node}
    (h : SparseStart s p c x) (_hc : c < 22) :
    (first (branch s)).getReg .x22 = BitVec.ofNat 64 (8*c) := by
  change s.getReg .x20 <<< ((3#64).toNat % 64) = _
  rw [h.index,BitVec.toNat_eq]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  norm_num only [Nat.reducePow,Nat.reduceMod]
  omega

structure FirstReturned (s u : MachineState) (p : Pos) (c : ℕ) (x y : Node) : Prop where
  next : Later u p c 1 y
  checkpoint : NodeAt u (checkpointAddr (HT.leaf p 3) c 0) x
  memory : ∀ q : Word, Live q → untouched q (checkpointAddr (HT.leaf p 3) c 0) → u.getMem q = s.getMem q
  stride : u.getReg .x22 = BitVec.ofNat 64 (8*c)
  carry : ∀ r ∈ [.x18,.x23,.x24,.x25,.x26,.x27], u.getReg r = s.getReg r

theorem run_first {s : MachineState} {p : Pos} {c : ℕ} {x : Node} {es : List Node}
    (h : SparseStart s p c x) (hi : HT.leaf p 3 < 412) (hc : c < 22)
    (e : Ends s es) (hs : es.length ≤ 22) (he : c ≥ 19 → es.length = 19) :
    Within signImage s (HT.walkM ask p 3 c es 8 0 x) 1905 (fun u y => FirstReturned s u p c x y) := by
  let v := first (branch s)
  have aa : Args v p c 0 (0+8) x := first_args h hi hc
  have hm (q : Word) : v.getMem q = spill s (checkpointAddr (HT.leaf p 3) c 0)
      ⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩ q := first_spill h q
  have en := spill_ends e hs hi hc (by decide) hm
  have sim := walk aa hc (by decide) en he
  have pref := Within.prefix_steps (first_call h hi hc) sim (e:=26) (by decide) le_rfl
  refine pref.weaken (by decide) ?_
  intro u y d
  have unchanged (r : Reg) (hp : r ∈ preserved) (hr : r ∉ FirstWrites) :
      u.getReg r = s.getReg r := (d.regs r hp).trans (first_regs s r hr)
  have ret : v.getReg .x1 = 0x3134 := rfl
  have nxt : Later u p c 1 y :=
    ⟨by rw [d.pc,ret];rfl,(unchanged _ (by decide) (by decide)).trans h.frame,
      (unchanged _ (by decide) (by decide)).trans h.stack,(unchanged _ (by decide) (by decide)).trans h.index,
      (d.regs _ (by decide)).trans (first_checkpoint_reg h),
      (unchanged _ (by decide) (by decide)).trans h.leaf,done_meta aa.tables d,d.out⟩
  refine ⟨nxt,walked_checkpoint hi hc (by decide) h.arg hm d,
    fun q => carried_mem hm d q,(d.regs _ (by decide)).trans (first_stride h hc),?_⟩
  intro r hr
  exact unchanged r (by cases r <;> simp_all [preserved]) (by cases r <;> simp_all [FirstWrites])

theorem first_ends {s u : MachineState} {p : Pos} {c : ℕ} {x y : Node} {es : List Node}
    (h : FirstReturned s u p c x y) (e : Ends s es) (hl : es.length ≤ 22)
    (hi : HT.leaf p 3 < 412) (hc : c < 22) : Ends u es := by
  apply e.transport hl
  intro q lo hi'
  apply h.memory q
  · refine ⟨Or.inr (by omega),?_,?_⟩
    all_goals
      unfold untouched
      refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst q <;> first | exact absurd lo (by decide) | exact absurd hi' (by decide)
  · exact checkpoint_nat_bounds hi hc (by decide) q (Or.inr (by omega))

def sparseViaTail (p : Pos) (c : ℕ) (es : List Node) (x : Node) : OracleComp HashSpec Chain := do
  let a ← HT.walkM ask p 3 c es 8 0 x
  let ys ← tailM p c es 5 1 a
  pure ⟨ys.foldl (fun _ y => y) a,x,x::a::ys⟩

theorem sparse_via_tail (p : Pos) (c : ℕ) (es : List Node) (x : Node) :
    sparseViaTail p c es x = sparseM (HT.walkM ask p 3 c es) x := by
  simp only [sparseViaTail,tailM,sparseM,bind_assoc,pure_bind,List.foldl_cons,List.foldl_nil]
  rfl

theorem end_disjoint {i c j d : ℕ} (hi : i < 412) (hc : c < 22) (hj : j < 7) (hd : d < 3) :
    untouched (checkpointAddr i c j+BitVec.ofNat 64 (8*d)) (endAddr endsBase c) := by
  have cp := checkpoint_limb hi hc hj hd
  have a := endSlot hc
  have b := endMid hc
  have z := endHigh hc
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> have := congrArg BitVec.toNat eq <;> omega

theorem written_keep {s u : MachineState} {p : Pos} {c : ℕ} {x : Node} (h : ChainWritten s u p c x)
    (q : Word) (a : untouched q (endAddr endsBase c))
    (b : untouched q (checkpointAddr (HT.leaf p 3) c 6)) : u.getMem q = s.getMem q := by
  rw [h.memory]
  simp only [endSpill,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,if_false]

theorem prior_checkpoint {s u : MachineState} {p : Pos} {c j : ℕ} {x y : Node}
    (h : ChainWritten s u p c y) (hi : HT.leaf p 3 < 412) (hc : c < 22) (hj : j < 6)
    (hx : NodeAt s (checkpointAddr (HT.leaf p 3) c j) x) :
    NodeAt u (checkpointAddr (HT.leaf p 3) c j) x := by
  have same (d : ℕ) (hd : d < 3) : u.getMem (checkpointAddr (HT.leaf p 3) c j+BitVec.ofNat 64 (8*d)) =
      s.getMem (checkpointAddr (HT.leaf p 3) c j+BitVec.ofNat 64 (8*d)) :=
    written_keep h _ (end_disjoint hi hc (by omega) hd)
      (checkpoint_disjoint hi hc (by omega) (by decide) hd (by omega))
  have a : u.getMem (checkpointAddr (HT.leaf p 3) c j) = s.getMem (checkpointAddr (HT.leaf p 3) c j) := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using same 0 (by decide)
  unfold NodeAt
  rw [a,same 1 (by decide),same 2 (by decide)]
  exact hx

theorem tail_last (x a : Node) (ys : List Node) (hl : ys.length = 5) :
    (x::a::ys).getD 6 0 = ys.foldl (fun _ y => y) a := by
  obtain ⟨b,cc,d,e,y,rfl⟩ : ∃ b cc d e y, ys = [b,cc,d,e,y] := by
    rcases ys with _|⟨b,ys⟩ <;> simp at hl
    rcases ys with _|⟨cc,ys⟩ <;> simp at hl
    rcases ys with _|⟨d,ys⟩ <;> simp at hl
    rcases ys with _|⟨e,ys⟩ <;> simp at hl
    rcases ys with _|⟨y,ys⟩ <;> simp at hl
    exact ⟨b,cc,d,e,y,by rw [hl]⟩
  rfl

theorem write_all {s u : MachineState} {p : Pos} {c : ℕ} {x : Node} {a : Node} {ys : List Node}
    (h : ChainWritten s u p c (ys.foldl (fun _ y => y) a))
    (hi : HT.leaf p 3 < 412) (hc : c < 22) (hl : ys.length = 5)
    (h0 : NodeAt s (checkpointAddr (HT.leaf p 3) c 0) x)
    (prior : ∀ k < 5, NodeAt s (checkpointAddr (HT.leaf p 3) c (1+k)) ((a::ys).getD k 0)) :
    ∀ k < 7, NodeAt u (checkpointAddr (HT.leaf p 3) c k) ((x::a::ys).getD k 0) := by
  intro k hk
  by_cases last : k = 6
  · subst k
    have eq := tail_last x a ys hl
    rw [eq]
    exact h.checkpoint
  have less : k < 6 := by omega
  apply prior_checkpoint h hi hc less
  cases k with
  | zero => exact h0
  | succ k =>
    simpa only [List.getD_cons_succ,Nat.add_comm] using prior k (by omega)

structure SparseDone (s u : MachineState) (p : Pos) (c : ℕ) (a : Chain) : Prop where
  pc : u.pc = if c+1 = 22 then 0x3520 else 0x32e8
  len : a.checkpoints.length = 7
  last_eq : a.last = a.checkpoints.getD 6 0
  endpoint : NodeAt u (endAddr endsBase c) a.last
  checkpoints : ∀ j < 7, NodeAt u (checkpointAddr (HT.leaf p 3) c j) (a.checkpoints.getD j 0)
  memory : ∀ q, Live q → untouchedAll q (HT.leaf p 3) c 0 7 → untouched q (endAddr endsBase c) →
    u.getMem q = s.getMem q
  regs : ∀ r ∈ [.x2,.x8,.x9,.x18,.x23,.x24,.x25,.x26,.x27], u.getReg r = s.getReg r

theorem run_sparse {s : MachineState} {p : Pos} {c : ℕ} {x : Node} {es : List Node}
    (h : SparseStart s p c x) (hi : HT.leaf p 3 < 412) (hc : c < 22)
    (hcnt : s.getReg .x23 = BitVec.ofNat 64 (c+1)) (hsize : s.getReg .x25 = 22)
    (e : Ends s es) (hs : es.length ≤ 22) (he : c ≥ 19 → es.length = 19) :
    Within signImage s (sparseM (HT.walkM ask p 3 c es) x) 11409 (fun u y => SparseDone s u p c y) := by
  rw [← sparse_via_tail,sparseViaTail]
  have one := run_first h hi hc e hs he
  refine one.bind (e:=9504) ?_
  intro u a first
  have tail := run_tail (n:=5) first.next hi hc (by decide) (by decide) (first_ends first e hs hi hc) hs he
  have mapped := tail.map (fun ys => (⟨ys.foldl (fun _ y => y) a,x,x::a::ys⟩ : Chain))
    (Q:=fun v out => ∃ ys, out = ⟨ys.foldl (fun _ y => y) a,x,x::a::ys⟩ ∧ TailReturned u v p c 1 5 a ys)
    (fun _ ys z => ⟨ys,rfl,z⟩)
  rw [map_eq_bind_pure_comp] at mapped
  refine mapped.suffix_steps (e:=14) ?_
  rintro v _ ⟨ys,rfl,t⟩
  have er : EndReady v p c (ys.foldl (fun _ y => y) a) :=
    ⟨t.next,(t.carry _ (by decide)).trans first.stride,
      (t.carry _ (by decide)).trans ((first.carry _ (by decide)).trans hcnt),
      (t.carry _ (by decide)).trans ((first.carry _ (by decide)).trans hsize)⟩
  obtain ⟨w,hw,out⟩ := write_end er hi hc
  have head := checkpoint_keep (t:=5) first.checkpoint hi hc (by decide) (by decide) t.memory
  have all := write_all out hi hc t.count head t.written
  refine ⟨w,14,14,hw,le_rfl,le_rfl,out.pc,by simp [t.count],(tail_last x a ys t.count).symm,out.endpoint,all,?_,?_⟩
  · intro q live saved ep
    exact (written_keep out q ep (saved 6 (by decide) (by decide))).trans
      ((t.memory q live (fun k h1 h2 => saved k (by omega) (by omega))).trans
        (first.memory q live (saved 0 (by decide) (by decide))))
  · intro r hr
    rw [out.regs r (by cases r <;> simp_all [EndWrites])]
    cases r <;> simp at hr
    · exact t.next.stack.trans h.stack.symm
    · exact t.next.frame.trans h.frame.symm
    · exact t.next.leaf.trans h.leaf.symm
    all_goals exact (t.carry _ (by decide)).trans (first.carry _ (by decide))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafWalk

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafHorner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot.Field
open S2769 (P_F polyAt startOf)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 4 instructions, 4 ordinary cycles. -/
def polyEnterCode : List (BitVec 32) := [
  0x640d3503#32, 0x000b8a13#32, 0x001b8b93#32, 0x12050663#32]

shrincs_block polyEnterRun := symRun {noAlias := true} polyEnterCode 0x32e8#64 4

theorem polyEnter_at : CodeAt signImage 0x32e8#64 polyEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def evalWrites := Reg.x11 :: Reg.x20 :: Reg.x23 :: updated

structure EvalStart (s : MachineState) (fp : Word) (co : List ℕ) (i c : ℕ) : Prop where
  pc : s.pc = 0x32e8
  frame : s.getReg .x8 = fp
  room : 784 ≤ fp.toNat ∧ fp.toNat ≤ MEMORY_BYTES ∧ fp.toNat % 8 = 0
  tableReg : s.getReg .x26 = 360448
  tableLen : s.getMem 362048 = BitVec.ofNat 64 co.length
  term : s.getMem (back fp 736) = BitVec.ofNat 64 (22*(i%12))
  index : s.getReg .x23 = BitVec.ofNat 64 c
  mask : s.getReg .x24 = mask57
  modulus : s.getReg .x27 = 135
  coeff : CoeffAt s co

theorem fp_slot {fp : Word} (h : 784 ≤ fp.toNat ∧ fp.toNat ≤ MEMORY_BYTES ∧ fp.toNat % 8 = 0)
    {i : ℕ} (h₁ : 0 < i) (h₂ : i ≤ 784) : (back fp i).toNat = fp.toNat-i := by
  unfold MEMORY_BYTES at h
  simp only [back,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem fp_valid {fp : Word} (h : 784 ≤ fp.toNat ∧ fp.toNat ≤ MEMORY_BYTES ∧ fp.toNat % 8 = 0)
    (i : ℕ) (hi : i ≤ 784) (hb : 8 ≤ i) (ha : i % 8 = 0) :
    accessValid (back fp i) 8 = true := by
  apply accessValid_of_nat <;> rw [fp_slot h (by omega) hi] <;> omega

def dispatched (s : MachineState) := polyEnterRun.res.toState s

def initialized (s : MachineState) := polySetRun.res.toState (dispatched s)

theorem eval_regs (s : MachineState) : RegsPreserved evalWrites s (initialized s) := by
  have h₁ : RegsPreserved [.x10,.x20,.x23] s (dispatched s) :=
    SymState.regsPreserved rfl _ _
  have h₂ : RegsPreserved [.x11,.x12,.x13,.x14,.x15,.x16] (dispatched s) (initialized s) :=
    SymState.regsPreserved rfl _ _
  exact h₁.trans h₂ (by decide) (by decide)

theorem eval_mem (s : MachineState) : (initialized s).mem = s.mem := rfl

theorem dispatch_len {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) :
    (dispatched s).getReg .x10 = BitVec.ofNat 64 co.length := by
  simp only [dispatched,Result.toState,SymState.toState_getReg,polyEnterRun.res,RegFile.get,E.eval,h.tableReg]
  exact h.tableLen

theorem dispatch_pc {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) : (dispatched s).pc = 0x32f8 := by
  have hn : (dispatched s).getReg .x10 ≠ 0#64 := by
    rw [dispatch_len h,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := h.coeff.length.2;omega)]
    have := h.coeff.length.1
    change ¬ co.length = 0
    omega
  simp only [dispatched,Result.toState,SymState.toState_pc,polyEnterRun.res,E.eval,CmpOp.eval,BinOp.eval,
    h.tableReg,beq_iff_eq]
  change (if s.getMem 362048 = 0#64 then 0x3420 else 0x32f8) = _
  rw [h.tableLen,← dispatch_len h,if_neg hn]

theorem init_steps {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) : Steps signImage s 17 17 (initialized s) := by
  have ha : polyEnterRun.res.obligs s := by
    simp only [Result.obligs,polyEnterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.tableReg]
    decide
  have hfp : (dispatched s).getReg .x8 = fp := h.frame
  have hb : polySetRun.res.obligs (dispatched s) := by
    simp only [Result.obligs,polySetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hfp]
    exact fp_valid h.room 736 (by decide) (by decide) (by decide)
  have hv : Steps signImage s 4 4 (dispatched s) := symRun_sound polyEnterRun polyEnter_at s h.pc ha
  have hu : Steps signImage (dispatched s) 13 13 (initialized s) :=
    symRun_sound polySetRun polySet_at (dispatched s) (dispatch_pc h) hb
  exact hv.trans hu

theorem init_count {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) : (initialized s).getReg .x23 = BitVec.ofNat 64 (c+1) := by
  change s.getReg .x23+1#64 = _
  rw [h.index,← bv_ofNat_add]

theorem init_arg {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) :
    (initialized s).getReg .x11 = BitVec.ofNat 64 (22*(i%12)+c+1) := by
  change (dispatched s).getReg .x23+(dispatched s).getMem (back ((dispatched s).getReg .x8) 736) = _
  have hfp : (dispatched s).getReg .x8 = fp := h.frame
  have hval : (dispatched s).getMem (back fp 736) = BitVec.ofNat 64 (22*(i%12)) := h.term
  have h23 : (dispatched s).getReg .x23 = BitVec.ofNat 64 (c+1) := init_count h
  rw [hfp,hval,h23,add_comm]
  simp only [← bv_ofNat_add,Nat.add_assoc]

theorem init_cursor (n : ℕ) :
    ((BitVec.ofNat 64 n <<< (5:ℕ)) - (BitVec.ofNat 64 n <<< (3:ℕ))) + 362056#64 + 18446744073709551608#64 =
      cursor n := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,← BitVec.mul_sub,
    show BitVec.twoPow 64 5 - BitVec.twoPow 64 3 = 24#64 by decide]
  simp only [cursor,coeffPtr,Routing.cell,← Nat.mul_assoc,BitVec.ofNat_mul,Nat.reduceMul]
  rw [mul_comm (BitVec.ofNat 64 n),add_comm (24#64 * BitVec.ofNat 64 n)]
  rfl

theorem init_ptr {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) :
    (initialized s).getReg .x12 = cursor co.length := by
  simp only [initialized,Result.toState,SymState.toState_getReg,polySetRun.res,RegFile.get,E.eval,BinOp.eval,
    dispatch_len h,show (5#64).toNat % 64 = 5 by rfl,show (3#64).toNat % 64 = 3 by rfl]
  simpa only [add_assoc,show 362056#64+18446744073709551608#64 = 362048#64 by rfl] using init_cursor co.length

theorem init_state {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) :
    State (initialized s) co co.length (BitVec.ofNat 64 (22*(i%12)+c+1)) := by
  have pc : (initialized s).pc = exitPC co.length :=
    (show (initialized s).pc = 0x337c by rfl).trans (if_neg (by have := h.coeff.length.1;omega)).symm
  have acc : Acc (initialized s) (polyAt (BitVec.ofNat 64 (22*(i%12)+c+1)).toNat (co.drop co.length)) := by
    rw [List.drop_length,polyAt]
    exact ⟨rfl,rfl,rfl⟩
  have ct : (initialized s).getReg .x10 = BitVec.ofNat 64 co.length := by
    change (dispatched s).getReg .x10 = _
    exact dispatch_len h
  refine ⟨pc,h.coeff.keep (eval_mem s),ct,init_ptr h,init_arg h,h.mask,h.modulus,acc⟩

theorem init_eval {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) : ∃ u, Steps signImage s 17 17 u ∧
      State u co co.length (BitVec.ofNat 64 (22*(i%12)+c+1)) ∧
      u.getReg .x20 = BitVec.ofNat 64 c ∧ u.getReg .x23 = BitVec.ofNat 64 (c+1) ∧
      RegsPreserved evalWrites s u ∧ u.mem = s.mem :=
  ⟨initialized s,init_steps h,init_state h,h.index,init_count h,eval_regs s,eval_mem s⟩

theorem evaluate {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) (hc : c < 22) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 17+60*co.length ∧ k ≤ 17+81*co.length ∧
      u.pc = 0x342c ∧ Acc u (polyAt (22*(i%12)+c+1) co) ∧
      u.getReg .x20 = BitVec.ofNat 64 c ∧ u.getReg .x23 = BitVec.ofNat 64 (c+1) ∧
      RegsPreserved evalWrites s u ∧ u.mem = s.mem := by
  let x := 22*(i%12)+c+1
  have small : x ≤ 264 := by dsimp [x];have := Nat.mod_lt i (by decide : 0 < 12);omega
  have hx : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v,hv,hinit,hc₁,hc₂,hreg,hmem⟩ := init_eval h
  obtain ⟨u,n,k,hu,hn,hk,hout,uregs,umem⟩ :=
    loop (w:=BitVec.ofNat 64 x) (by rw [hx];exact small) co.length le_rfl hinit
  exact ⟨u,_,_,hv.trans hu,by omega,by omega,hout.pc,
    by simpa only [hx,List.drop_zero] using hout.acc,
    (uregs _ (by decide)).trans hc₁,(uregs _ (by decide)).trans hc₂,
    hreg.trans uregs (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))),umem.trans hmem⟩

theorem evaluates {s : MachineState} {fp : Word} {co : List ℕ} {i c : ℕ}
    (h : EvalStart s fp co i c) (hc : c < 22) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 1517 ∧ k ≤ 2042 ∧
      u.pc = 0x342c ∧ (⟨u.getReg .x15,u.getReg .x14,u.getReg .x13⟩ : Triple).Holds (startOf co i c) ∧
      u.getReg .x20 = BitVec.ofNat 64 c ∧ u.getReg .x23 = BitVec.ofNat 64 (c+1) ∧
      RegsPreserved evalWrites s u ∧ u.mem = s.mem := by
  obtain ⟨u,n,k,hu,hn,hk,hpc,acc,c1,c2,regs,mem⟩ := evaluate h hc
  have bound := h.coeff.length.2
  have eq : KeyRoot.Horner.Acc u (polyAt (22*(i%12)+c+1) co) := ⟨acc.lo,acc.mid,acc.hi⟩
  refine ⟨u,n,k,hu,by omega,by omega,hpc,?_,c1,c2,regs,mem⟩
  rw [startOf]
  exact KeyRoot.Horner.acc_holds eq (poly_lt _ _)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafHorner

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open BuildFrame LeafHorner
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 38 instructions, 47 ordinary cycles. -/
def initLeafCode : List (BitVec 32) := [
  0x00060993#32, 0x00058493#32, 0x00050913#32, 0x00000b93#32, 0xfff00513#32,
  0x00755c13#32, 0x00391613#32, 0x00fff537#32, 0x0b850513#32, 0x00c50533#32,
  0x00053683#32, 0x00c00513#32, 0x02a5f533#32, 0x01600593#32, 0x02b50533#32,
  0xd2a43023#32, 0x00fff537#32, 0x15850513#32, 0x00c50533#32, 0xd0a43c23#32,
  0x00fff537#32, 0x1b850513#32, 0xd0c43023#32, 0x00c50533#32, 0xd0a43423#32,
  0x0016bc93#32, 0xced43c23#32, 0x01968cb3#32, 0x00058d37#32, 0x00001537#32,
  0xe705051b#32, 0x02a48533#32, 0x000595b7#32, 0x01058593#32, 0x00a58533#32,
  0xd0a43823#32, 0x08700d93#32, 0x2080006f#32]

shrincs_block initLeafRun := symRun {noAlias := true} initLeafCode 0x304c#64 38

theorem initLeaf_at : CodeAt signImage 0x304c#64 initLeafCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def row (i : ℕ) : Word := BitVec.ofNat 64 (364560+3696*i)

structure Boot (s : MachineState) (p : Pos) (co : List ℕ) : Prop where
  pc : s.pc = 0x304c
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = sp
  depth : s.getReg .x10 = 3
  leaf : s.getReg .x11 = BitVec.ofNat 64 (HT.leaf p 3)
  tables : Meta .signer s p 3
  coeff : CoeffAt s co
  count : s.getMem 362048 = BitVec.ofNat 64 co.length

def configured (s : MachineState) := initLeafRun.res.toState s

theorem modulo_leaf (i : ℕ) (hi : i < 412) :
    rv64_remu (BitVec.ofNat 64 i) 12#64 * 22#64 = BitVec.ofNat 64 (22*(i%12)) := by
  simp only [BitVec.toNat_eq,BitVec.toNat_mul,rv64_remu_toNat _ _ (by decide : 12#64 ≠ 0),
    BitVec.toNat_ofNat]
  rw [show 12 % (2:ℕ)^64 = 12 by decide,show 22 % (2:ℕ)^64 = 22 by decide]
  rw [Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mul_comm (i%12)]

theorem checkpoint_row (i : ℕ) :
    364560#64 + BitVec.ofNat 64 i * 3696#64 = row i := by
  simp only [row,BitVec.ofNat_mul_ofNat,← bv_ofNat_add,Nat.mul_comm i]

def configMemory (s : MachineState) (i : ℕ) (q : Word) : Word :=
  if q = 16768560 then row i
  else if q = 16768536 then 22
  else if q = 16768552 then 16773584
  else if q = 16768544 then 24
  else if q = 16768568 then 16773488
  else if q = 16768576 then BitVec.ofNat 64 (22*(i%12))
  else s.getMem q

theorem config_memory {s : MachineState} {p : Pos} {co : List ℕ} (h : Boot s p co)
    (hi : HT.leaf p 3 < 412) (q : Word) :
    (configured s).getMem q = configMemory s (HT.leaf p 3) q := by
  have hlen : s.getMem 16773328 = 22 := h.tables.len
  simp only [configured,Result.toState,SymState.toState_getMem,initLeafRun.res,memEval,Addr.eval,E.eval,
    BinOp.eval,h.frame,h.depth,h.leaf,fp,configMemory,
    show (((3:Word) <<< ((3#64).toNat % 64)) + 16773304#64) = 16773328 by rfl,hlen,modulo_leaf _ hi]
  have hc : BitVec.ofNat 64 (HT.leaf p 3) * 3696#64 + 364560#64 = row (HT.leaf p 3) :=
    (add_comm _ _).trans (checkpoint_row _)
  rw [hc]
  rfl

theorem config_saved {s u : MachineState} {p : Pos} {co : List ℕ} (h : Boot s p co)
    (hi : HT.leaf p 3 < 412) (saved : BuildFrame.Saved u s) : BuildFrame.Saved u (configured s) := by
  apply saved.move
  intro q hq hq'
  rw [config_memory h hi,configMemory]
  repeat' rw [if_neg (by intro eq;subst q;exact absurd hq (by decide))]

theorem config_safe {s : MachineState} {p : Pos} {co : List ℕ} (h : Boot s p co)
    (hi : HT.leaf p 3 < 412) (q : Word)
    (hq : q.toNat < 16768536 ∨ 16768584 ≤ q.toNat) :
    (configured s).getMem q = s.getMem q := by
  rw [config_memory h hi,configMemory]
  repeat' rw [if_neg (by intro eq;subst q;exact absurd hq (by decide))]

theorem config_coeff {s : MachineState} {p : Pos} {co : List ℕ} (h : Boot s p co)
    (hi : HT.leaf p 3 < 412) : CoeffAt (configured s) co := by
  refine ⟨h.coeff.length,h.coeff.bounded,?_⟩
  intro i hidx
  have hn := hidx.trans_le h.coeff.length.2
  have d := h.coeff.data i hidx
  have e0 := config_safe h hi (coeffPtr i) (Or.inl (by rw [coeff_addr hn];omega))
  have e1 := config_safe h hi (coeffPtr i+8#64) (Or.inl (by rw [coeff_mid hn];omega))
  have e2 := config_safe h hi (coeffPtr i+16#64) (Or.inl (by rw [coeff_high hn];omega))
  exact ⟨e0.trans d.low,e1.trans d.mid,by rw [e2];exact d.high⟩

theorem config_eval {s : MachineState} {p : Pos} {co : List ℕ} (h : Boot s p co)
    (hi : HT.leaf p 3 < 412) : EvalStart (configured s) fp co (HT.leaf p 3) 0 := by
  refine ⟨rfl,h.frame,by decide,rfl,?_,?_,rfl,rfl,rfl,config_coeff h hi⟩
  · rw [config_safe h hi _ (by decide),h.count]
  · rw [show back fp 736 = 16768576 by rfl,config_memory h hi,configMemory]
    repeat' first | rw [if_neg (by decide)] | rw [if_pos (by decide)]

theorem config_run {s : MachineState} {p : Pos} {co : List ℕ} (h : Boot s p co) :
    Steps signImage s 38 47 (configured s) := by
  have ob : initLeafRun.res.obligs s := by
    simp only [Result.obligs,initLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.depth,h.frame,fp]
    decide
  exact symRun_sound initLeafRun initLeaf_at s h.pc ob

structure Entered (s u : MachineState) (p : Pos) (co : List ℕ) : Prop where
  eval : EvalStart u fp co (HT.leaf p 3) 0
  frame : BuildFrame.Saved s u
  stack : u.getReg .x2 = sp
  leaf : u.getReg .x9 = BitVec.ofNat 64 (HT.leaf p 3)
  layer : u.getReg .x18 = 3
  count : u.getReg .x25 = 22
  group : u.getMem 16768560 = row (HT.leaf p 3)
  len : u.getMem 16768536 = 22
  depthSlot : u.getMem 16768544 = 24
  tables : Meta .signer u p 3
  unaffected : ∀ q : Word, q.toNat < 16768536 ∨ 16769312 ≤ q.toNat → u.getMem q = s.getMem q

structure In (s : MachineState) (p : Pos) (co : List ℕ) : Prop where
  pc : s.pc = 0x3010
  sp : s.getReg .x2 = fp
  layer : s.getReg .x10 = 3
  leaf : s.getReg .x11 = BitVec.ofNat 64 (HT.leaf p 3)
  tables : Meta .signer s p 3
  coeff : CoeffAt s co
  count : s.getMem 362048 = BitVec.ofNat 64 co.length

theorem enter {s : MachineState} {p : Pos} {co : List ℕ} (h : In s p co)
    (hi : HT.leaf p 3 < 412) :
    ∃ u, Steps signImage s 53 62 u ∧ Entered s u p co := by
  obtain ⟨v,hv,cv⟩ := BuildFrame.push h.pc h.sp
  have mt : Meta .signer v p 3 := by
    constructor
    · exact (cv.outside _ (by decide)).trans h.tables.len
    · exact (cv.outside _ (by decide)).trans h.tables.width
    · rw [cv.outside _ (by decide)];exact h.tables.tree
  have ct : CoeffAt v co := by
    refine ⟨h.coeff.length,h.coeff.bounded,?_⟩
    intro j hj
    have hl := hj.trans_le h.coeff.length.2
    have d := h.coeff.data j hj
    have e0 := cv.outside (coeffPtr j) (Or.inl (by rw [coeff_addr hl];omega))
    have e1 := cv.outside (coeffPtr j+8#64) (Or.inl (by rw [coeff_mid hl];omega))
    have e2 := cv.outside (coeffPtr j+16#64) (Or.inl (by rw [coeff_high hl];omega))
    exact ⟨e0.trans d.low,e1.trans d.mid,by rw [e2];exact d.high⟩
  have bo : Boot v p co := ⟨cv.pc,cv.frame,cv.stack,(cv.regs _ (by decide)).trans h.layer,
    (cv.regs _ (by decide)).trans h.leaf,mt,ct,(cv.outside _ (by decide)).trans h.count⟩
  have same (q : Word) (hq : q.toNat < 16768536 ∨ 16769312 ≤ q.toNat) :
      (configured v).getMem q = s.getMem q :=
    (config_safe bo hi q (by omega)).trans (cv.outside q (by omega))
  have tm : Meta .signer (configured v) p 3 := by
    constructor
    · exact (same _ (by decide)).trans h.tables.len
    · exact (same _ (by decide)).trans h.tables.width
    · rw [same _ (by decide)];exact h.tables.tree
  refine ⟨configured v,hv.trans (config_run bo),config_eval bo hi,config_saved bo hi cv.saved,
    bo.stack,bo.leaf,bo.depth,?_,?_,?_,?_,tm,same⟩
  · have ln : v.getMem 16773328 = 22 := bo.tables.len
    simp only [configured,Result.toState,SymState.toState_getReg,initLeafRun.res,RegFile.get,E.eval,
      BinOp.eval,bo.depth,show (((3:Word) <<< ((3#64).toNat % 64)) + 16773304#64) = 16773328 by rfl,ln]
    rfl
  all_goals
    rw [config_memory bo hi,configMemory]
    repeat' first | rw [if_neg (by decide)] | rw [if_pos (by decide)]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafBuild

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (startOf)
open S2795.Scheme (seqM)
open KeyRoot (Within)
open LeafHorner LeafWalk
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def RowFrame (s u : MachineState) (i : ℕ) :=
  ∀ q : Word, (q.toNat < 16768256 ∨ 16769312 ≤ q.toNat) →
    (q.toNat < 364560+3696*i ∨ 364560+3696*(i+1) ≤ q.toNat) → u.getMem q = s.getMem q

structure RowData (s u : MachineState) (p : Pos) (co : List ℕ) (c : ℕ) (cs : List Chain) : Prop where
  fp : u.getReg .x8 = BuildFrame.fp
  sp : u.getReg .x2 = BuildFrame.sp
  leaf : u.getReg .x9 = BitVec.ofNat 64 (HT.leaf p 3)
  layer : u.getReg .x18 = 3
  mask : u.getReg .x24 = KeyRoot.Field.mask57
  size : u.getReg .x25 = 22
  coeffBase : u.getReg .x26 = 360448
  modulus : u.getReg .x27 = 135
  data : CoeffAt u co
  coeffLen : u.getMem 362048 = BitVec.ofNat 64 co.length
  term : u.getMem (back BuildFrame.fp 736) = BitVec.ofNat 64 (22*(HT.leaf p 3%12))
  group : u.getMem 16768560 = row (HT.leaf p 3)
  len : u.getMem 16768536 = 22
  depthSlot : u.getMem 16768544 = 24
  tables : Meta .signer u p 3
  saved : BuildFrame.Saved s u
  frame : RowFrame s u (HT.leaf p 3)
  number : cs.length = c
  ends : Ends u (cs.map Chain.last)
  checkpoints : ∀ j < c, ∀ k < 7, NodeAt u (checkpointAddr (HT.leaf p 3) j k) ((cs.getD j default).checkpoints.getD k 0)
  layout : ∀ j < c, let ch := cs.getD j default; ch.checkpoints.length = 7 ∧ ch.last = ch.checkpoints.getD 6 0

structure Row (s u : MachineState) (p : Pos) (co : List ℕ) (c : ℕ) (cs : List Chain) : Prop extends RowData s u p co c cs where
  pc : u.pc = if c = 22 then 0x3520 else 0x32e8
  count : u.getReg .x23 = BitVec.ofNat 64 c

theorem row_init {s u : MachineState} {p : Pos} {co : List ℕ} (h : Entered s u p co) :
    Row s u p co 0 [] :=
  ⟨⟨h.eval.frame,h.stack,h.leaf,h.layer,h.eval.mask,h.count,h.eval.tableReg,
    h.eval.modulus,h.eval.coeff,h.eval.tableLen,h.eval.term,h.group,h.len,h.depthSlot,h.tables,h.frame,
    fun q hq _ => h.unaffected q (by omega),rfl,fun _ hlt => (Nat.not_lt_zero _ hlt).elim,
    fun _ hlt => (Nat.not_lt_zero _ hlt).elim,fun _ hlt => (Nat.not_lt_zero _ hlt).elim⟩,h.eval.pc,h.eval.index⟩

theorem Row.eval {s u : MachineState} {p : Pos} {co : List ℕ} {c : ℕ} {cs : List Chain}
    (h : Row s u p co c cs) (hc : c < 22) : EvalStart u BuildFrame.fp co (HT.leaf p 3) c :=
  ⟨h.pc.trans (if_neg hc.ne),h.fp,by decide,h.coeffBase,h.coeffLen,h.term,h.count,h.mask,h.modulus,h.data⟩

theorem tables_eq {s u : MachineState} {p : Pos} (h : Meta .signer s p 3) (hm : u.mem = s.mem) :
    Meta .signer u p 3 := by
  constructor <;> rw [MachineState.getMem,hm]
  · exact h.len
  · exact h.width
  · exact h.tree

theorem top_leaf_bound (p : Pos) : HT.leaf p 3 < 412 :=
  Nat.mod_lt _ (by decide : 0 < 412)

theorem append_at {α : Type} (xs ys : List α) (n : ℕ) (d : α) :
    (xs++ys).getD (xs.length+n) d = ys.getD n d := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : xs.length ≤ xs.length+n),
    show xs.length+n-xs.length=n by omega,← List.getD_eq_getElem?_getD]

theorem append_prev {α : Type} (xs ys : List α) (n : ℕ) (d : α) (h : n < xs.length) :
    (xs++ys).getD n d = xs.getD n d := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left h,← List.getD_eq_getElem?_getD]

theorem snoc_last {α : Type} (xs : List α) (a d : α) :
    (xs++[a]).getD xs.length d = a := by
  simpa only [Nat.add_zero,List.getD_cons_zero] using append_at xs [a] 0 d

theorem ends_index {u : MachineState} {xs : List Node} {i : ℕ} (h : Ends u xs)
    (hi : i < xs.length) : NodeAt u (endAddr LeafWalk.endsBase i) (xs.getD i 0) := h i hi

theorem append_ends {s u : MachineState} {p : Pos} {c : ℕ} {a : Chain} {xs : List Node}
    (h : SparseDone s u p c a) (old : Ends s xs) (len : xs.length = c) (hc : c < 22) :
    Ends u (xs++[a.last]) := by
  intro j hj
  have jle : j ≤ c := by simp [len] at hj;omega
  by_cases jend : j = c
  · subst j
    rw [← len,snoc_last]
    simpa only [len] using h.endpoint
  have jlt : j < c := by omega
  have a0 := endSlot (by omega : j < 22)
  have a1 := endMid (by omega : j < 22)
  have a2 := endHigh (by omega : j < 22)
  have b0 := endSlot hc
  have b1 := endMid hc
  have b2 := endHigh hc
  have keep (q : Word) (lo : 16768584+24*j ≤ q.toNat) (hi : q.toNat ≤ 16768600+24*j) :
      u.getMem q = s.getMem q := by
    apply h.memory
    · refine ⟨Or.inr (by omega),?_,?_⟩
      all_goals
        refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at hi <;>
          simp only [show src.toNat = 16769176 by rfl,show (src+8#64).toNat = 16769184 by rfl,
            show (src+16#64).toNat = 16769192 by rfl,show dst.toNat = 16769112 by rfl,
            show (dst+8#64).toNat = 16769120 by rfl,show (dst+16#64).toNat = 16769128 by rfl] at hi <;> omega
    · intro k _ hk
      exact checkpoint_nat_bounds (by
        exact top_leaf_bound p) hc (by omega) q (Or.inr (by omega))
    · refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at hi <;> omega
  rw [NodeAt,keep _ (by omega) (by omega),keep _ (by omega) (by omega),keep _ (by omega) (by omega),
    append_prev xs [a.last] j 0 (by omega)]
  exact old j (by omega)

theorem end_excluded {c : ℕ} {q : Word} (hc : c < 22)
    (h : q.toNat < 16768584 ∨ 16769208 ≤ q.toNat) : untouched q (endAddr LeafWalk.endsBase c) := by
  have a := endSlot hc
  have b := endMid hc
  have z := endHigh hc
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at h <;> omega

theorem live_address {q : Word}
    (h : q.toNat < 16768256 ∨ 16769312 ≤ q.toNat) : Live q := by
  refine ⟨by omega,?_,?_⟩
  all_goals
    unfold untouched
    refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst q <;> exact absurd h (by decide)

theorem whole_row_excluded {i c : ℕ} {q : Word} (hi : i < 412) (hc : c < 22)
    (h : q.toNat < 364560+3696*i ∨ 364560+3696*(i+1) ≤ q.toNat) :
    untouchedAll q i c 0 7 := by
  intro k _ hk
  have a := checkpoint_range hi hc (by omega : k < 7)
  have b := checkpoint_mid hi hc (by omega : k < 7)
  have z := checkpoint_high hi hc (by omega : k < 7)
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at h <;> omega

theorem older_checkpoint {s u : MachineState} {p : Pos} {c j k : ℕ} {a : Chain} {x : Node}
    (h : SparseDone s u p c a) (hj : j < c) (hi : HT.leaf p 3 < 412) (hc : c < 22) (hk : k < 7)
    (old : NodeAt s (checkpointAddr (HT.leaf p 3) j k) x) :
    NodeAt u (checkpointAddr (HT.leaf p 3) j k) x := by
  let i := HT.leaf p 3
  have keep (d : ℕ) (hd : d < 3) :
      u.getMem (checkpointAddr i j k+BitVec.ofNat 64 (8*d)) =
      s.getMem (checkpointAddr i j k+BitVec.ofNat 64 (8*d)) := by
    have a : (checkpointAddr i j k+BitVec.ofNat 64 (8*d)).toNat =
        364560+3696*i+168*j+24*k+8*d := checkpoint_limb hi (hj.trans hc) hk hd
    apply h.memory
    · exact left_limbs hi (hj.trans hc) hk d hd
    · intro z _ hz
      have b := checkpoint_range hi hc (by omega : z < 7)
      have c' := checkpoint_mid hi hc (by omega : z < 7)
      have d' := checkpoint_high hi hc (by omega : z < 7)
      refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at a <;> omega
    · exact end_excluded (q:=checkpointAddr i j k+BitVec.ofNat 64 (8*d)) hc (Or.inl (by omega))
  have h0 : u.getMem (checkpointAddr i j k) = s.getMem (checkpointAddr i j k) := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using keep 0 (by decide)
  have h1 : u.getMem (checkpointAddr i j k+8#64) = s.getMem (checkpointAddr i j k+8#64) := keep 1 (by decide)
  have h2 : u.getMem (checkpointAddr i j k+16#64) = s.getMem (checkpointAddr i j k+16#64) := keep 2 (by decide)
  change NodeAt u (checkpointAddr i j k) x
  rw [NodeAt,h0,h1,h2]
  exact old

theorem sparse_row {s v u : MachineState} {p : Pos} {co : List ℕ} {c : ℕ} {cs : List Chain}
    {a : Chain} (h : RowData s v p co c cs) (hc : c < 22)
    (incremented : v.getReg .x23 = BitVec.ofNat 64 (c+1)) (ht : SparseDone v u p c a) :
    Row s u p co (c+1) (cs++[a]) := by
  have hi : HT.leaf p 3 < 412 := top_leaf_bound p
  have safe (q : Word) (live : Live q) (lower : q.toNat < 16768584 ∨ 16769208 ≤ q.toNat)
      (row : q.toNat < 364560 ∨ 1887312 ≤ q.toNat) : u.getMem q = v.getMem q :=
    ht.memory q live (fun k _ hk => checkpoint_nat_bounds hi hc (by omega) q row) (end_excluded hc lower)
  have st (q : Word) (lo : 16768528 ≤ q.toNat) (hi' : q.toNat < 16768584 ∨ 16769208 ≤ q.toNat) :
      Live q := by
    refine ⟨Or.inr lo,?_,?_⟩
    all_goals
      unfold untouched
      refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst q <;> exact absurd hi' (by decide)
  have frame : BuildFrame.Saved s u := h.saved.move fun q lo high =>
    safe q (st q (by omega) (by omega)) (by omega) (by omega)
  have ct : CoeffAt u co := by
    refine ⟨h.data.length,h.data.bounded,?_⟩
    intro d hd
    have hb := hd.trans_le h.data.length.2
    have e := h.data.data d hd
    have a := coeff_addr hb
    have b := coeff_mid hb
    have z := coeff_high hb
    have same (q : Word) (hi : q.toNat < 364560) : u.getMem q = v.getMem q :=
      safe q (live_address (Or.inl (by omega))) (Or.inl (by omega)) (Or.inl hi)
    exact ⟨(same _ (by omega)).trans e.low,(same _ (by omega)).trans e.mid,by rw [same _ (by omega)];exact e.high⟩
  have tables : Meta .signer u p 3 := by
    constructor
    · exact (safe _ (by unfold Live untouched;decide) (by decide) (by decide)).trans h.tables.len
    · exact (safe _ (by unfold Live untouched;decide) (by decide) (by decide)).trans h.tables.width
    · rw [safe _ (by unfold Live untouched;decide) (by decide) (by decide)]
      exact h.tables.tree
  have count : u.getReg .x23 = BitVec.ofNat 64 (c+1) := (ht.regs _ (by decide)).trans incremented
  refine ⟨⟨(ht.regs _ (by decide)).trans h.fp,(ht.regs _ (by decide)).trans h.sp,
    (ht.regs _ (by decide)).trans h.leaf,(ht.regs _ (by decide)).trans h.layer,
    (ht.regs _ (by decide)).trans h.mask,(ht.regs _ (by decide)).trans h.size,
    (ht.regs _ (by decide)).trans h.coeffBase,(ht.regs _ (by decide)).trans h.modulus,ct,
    (safe _ (by unfold Live untouched;decide) (by decide) (by decide)).trans h.coeffLen,
    (safe _ (by unfold Live untouched;decide) (by decide) (by decide)).trans h.term,
    (safe _ (by unfold Live untouched;decide) (by decide) (by decide)).trans h.group,
    (safe _ (by unfold Live untouched;decide) (by decide) (by decide)).trans h.len,
    (safe _ (by unfold Live untouched;decide) (by decide) (by decide)).trans h.depthSlot,
    tables,frame,?_,by simp [h.number],?_,?_,?_⟩,ht.pc,count⟩
  · intro q hq rows
    exact (ht.memory q (live_address hq) (whole_row_excluded hi hc rows) (end_excluded (q:=q) hc (by omega))).trans (h.frame q hq rows)
  · rw [List.map_append,List.map_singleton]
    exact append_ends ht h.ends (by simp [h.number]) hc
  · intro j hj k hk
    by_cases eq : j = c
    · subst j
      rw [show (cs++[a]).getD c default = a by rw [← h.number,snoc_last]]
      exact ht.checkpoints k hk
    have ha : j < c := by omega
    rw [append_prev cs [a] j default (by rw [h.number];exact ha)]
    exact older_checkpoint ht ha hi hc hk (h.checkpoints j ha k hk)
  · intro j hj
    by_cases eq : j = c
    · subst j
      rw [show (cs++[a]).getD c default = a by rw [← h.number,snoc_last]]
      exact ⟨ht.len,ht.last_eq⟩
    have ha : j < c := by omega
    rw [append_prev cs [a] j default (by rw [h.number];exact ha)]
    exact h.layout j ha

theorem data_after_eval {s v u : MachineState} {p : Pos} {co : List ℕ} {c : ℕ} {cs : List Chain}
    (h : RowData s v p co c cs) (r : RegsPreserved evalWrites v u) (m : u.mem = v.mem) (hc : c ≤ 22) :
    RowData s u p co c cs := by
  have eq (q : Word) : u.getMem q = v.getMem q := congrFun m q
  refine ⟨(r _ (by decide)).trans h.fp,(r _ (by decide)).trans h.sp,
    (r _ (by decide)).trans h.leaf,(r _ (by decide)).trans h.layer,(r _ (by decide)).trans h.mask,
    (r _ (by decide)).trans h.size,(r _ (by decide)).trans h.coeffBase,(r _ (by decide)).trans h.modulus,
    h.data.keep m,(eq _).trans h.coeffLen,(eq _).trans h.term,(eq _).trans h.group,
    (eq _).trans h.len,(eq _).trans h.depthSlot,tables_eq h.tables m,
    h.saved.move (fun q _ _ => eq q),
    fun q st cp => (eq q).trans (h.frame q st cp),h.number,?_,?_,h.layout⟩
  · exact h.ends.transport (by simpa [h.number] using hc) (fun q _ _ => eq q)
  · intro j hj k hk
    unfold NodeAt
    rw [eq,eq,eq]
    exact h.checkpoints j hj k hk

theorem row_step {s u : MachineState} {p : Pos} {co : List ℕ} {c : ℕ} {cs : List Chain} {es : List Node}
    (h : Row s u p co c cs) (hc : c < 22) (he : es.length ≤ 22)
    (matchEnds : es = [] ∧ c < 19 ∨
      (19 ≤ c ∧ es.length = 19 ∧ ∀ i < 19, es.getD i 0 = (cs.map Chain.last).getD i 0)) :
    Within signImage u (chainM p 3 co [] es c) 13451 (fun v a => Row s v p co (c+1) (cs++[a])) := by
  have hi : HT.leaf p 3 < 412 := top_leaf_bound p
  obtain ⟨v,n,k,hv,hn,hk,hpc,value,index,count,regs,mem⟩ := evaluates (h.eval hc) hc
  have base := data_after_eval h.toRowData regs mem hc.le
  have inWalk : SparseStart v p c (startOf co (HT.leaf p 3) c) :=
    ⟨hpc,base.fp,base.sp,base.layer,index,base.leaf,base.tables,base.group,value⟩
  have e : Ends v es := by
    rcases matchEnds with ⟨rfl,_⟩|⟨j,eln,e⟩
    · exact fun _ hlt => (Nat.not_lt_zero _ hlt).elim
    · intro d hd
      rw [e d (by omega)]
      exact base.ends d (by simp [base.number];omega)
  have elen (crit : c ≥ 19) : es.length = 19 := by
    rcases matchEnds with ⟨_,h⟩|⟨_,h,_⟩
    · omega
    · exact h
  have walk := run_sparse inWalk hi hc count base.size e he elen
  have a := Within.prefix_steps hv walk (e:=2042) (hn.trans (by decide)) hk
  simpa only [chainM,↓reduceIte] using a.weaken le_rfl (fun _ _ d => sparse_row base hc count d)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafBuild

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafBuild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

open S2795.Scheme (seqM)
open KeyRoot (Within)
open LeafWalk
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def RowPlan (c n : ℕ) (cs : List Chain) (es : List Node) :=
  (es = [] ∧ c+n ≤ 19) ∨
  (19 ≤ c ∧ es.length = 19 ∧ ∀ d < 19, es.getD d 0 = (cs.map Chain.last).getD d 0)

theorem RowPlan.advance {c n : ℕ} {cs : List Chain} {es : List Node}
    (h : RowPlan c (n+1) cs es) (hl : cs.length = c) (a : Chain) :
    RowPlan (c+1) n (cs++[a]) es := by
  rcases h with ⟨hn,hc⟩|⟨hc,hn,he⟩
  · exact Or.inl ⟨hn,by omega⟩
  · refine Or.inr ⟨by omega,hn,?_⟩
    intro d hd
    rw [List.map_append,append_prev _ _ _ _ (by simpa [hl] using (show d < c by omega))]
    exact he d hd

theorem rows {s u : MachineState} {p : Pos} {co : List ℕ} {c n : ℕ} {cs : List Chain} {es : List Node}
    (h : Row s u p co c cs) (hn : c+n ≤ 22) (hp : RowPlan c n cs es) :
    Within signImage u (seqM (chainM p 3 co [] es) n c) (13451*n)
      (fun v as => as.length = n ∧ Row s v p co (c+n) (cs++as)) := by
  induction n generalizing u c cs with
  | zero =>
    simp only [seqM,Nat.mul_zero,Nat.add_zero]
    exact Within.ret [] ⟨rfl,by simpa only [List.append_nil] using h⟩
  | succ n ih =>
    have he : es.length ≤ 22 := by
      rcases hp with ⟨rfl,_⟩|⟨_,hp,_⟩ <;> simp [*]
    have matchEnds : (es = [] ∧ c < 19) ∨
        (19 ≤ c ∧ es.length = 19 ∧ ∀ i < 19, es.getD i 0 = (cs.map Chain.last).getD i 0) := by
      rcases hp with ⟨l,b⟩|h
      · exact Or.inl ⟨l,by omega⟩
      · exact Or.inr h
    have one := row_step h (by omega) he matchEnds
    rw [seqM,Nat.mul_succ,Nat.add_comm (13451*n)]
    refine one.bind ?_
    intro v a av
    have next := ih av (by omega) (hp.advance h.number a)
    have out := next.bind (e:=0) (f:=fun ys => pure (a::ys))
      (Q:=fun w as => as.length = n+1 ∧ Row s w p co (c+(n+1)) (cs++as)) ?_
    · simpa only [Nat.add_zero] using out
    rintro w as ⟨alen,arow⟩
    apply Within.ret
    refine ⟨by simp [alen],?_⟩
    simpa only [List.append_assoc,List.singleton_append,show c+1+n=c+(n+1) by omega] using arow

structure LeavesReady (s u : MachineState) (p : Pos) (co : List ℕ) (chains : List Chain × List Chain) : Prop where
  firstLen : chains.1.length = 19
  lastLen : chains.2.length = 3
  row : Row s u p co 22 (chains.1++chains.2)
  leaf : LeafFinish.Ready u p (chains.2.map Chain.last)

theorem last_three {s u : MachineState} {p : Pos} {co : List ℕ} {xs ts : List Chain}
    (h : Row s u p co 22 (xs++ts)) (hl : xs.length = 19) (ht : ts.length = 3) :
    LeafFinish.Ready u p (ts.map Chain.last) := by
  have eq {j : ℕ} (hj : j < 3) : (loadNode u (endAddr LeafWalk.endsBase (19+j))).Holds ((ts.map Chain.last).getD j 0) := by
    have a := h.ends (19+j) (by simp;omega)
    have p : ((xs++ts).map Chain.last).getD (19+j) 0 = (ts.map Chain.last).getD j 0 := by
      rw [List.map_append,← show (xs.map Chain.last).length = 19 by simp [hl],append_at]
    rw [p] at a
    exact a
  refine ⟨h.pc,h.sp,h.fp,h.len,h.depthSlot,h.layer,?_,h.tables.tree,eq (by decide : 0 < 3),
    eq (by decide : 1 < 3),eq (by decide : 2 < 3)⟩
  rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := top_leaf_bound p;omega)]

def chainRuns (p : Pos) (co : List ℕ) : OracleComp HashSpec (List Chain × List Chain) := do
  let xs ← seqM (chainM p 3 co [] []) 19 0
  let ts ← seqM (chainM p 3 co [] (xs.map Chain.last)) 3 19
  pure (xs,ts)

theorem chains {s : MachineState} {p : Pos} {co : List ℕ} (h : In s p co) :
    Within signImage s (chainRuns p co) 295984 (LeavesReady s · p co) := by
  have hi : HT.leaf p 3 < 412 := top_leaf_bound p
  obtain ⟨u,hu,hrow⟩ := enter h hi
  have run : Within signImage u (chainRuns p co) (13451*19+13451*3) (fun v as => LeavesReady s v p co as) := by
    rw [chainRuns]
    have first := rows (n:=19) (row_init hrow) (by decide) (Or.inl ⟨rfl,by decide⟩)
    refine first.bind (e:=13451*3) ?_
    rintro v xs ⟨ln,hxs⟩
    have hleft : Row s v p co 19 xs := by simpa only [Nat.zero_add,List.nil_append] using hxs
    have second := rows (n:=3) (es:=xs.map Chain.last) hleft (by decide)
      (Or.inr ⟨by decide,by simp [ln],fun _ _ => rfl⟩)
    have result := second.bind (e:=0) (f:=fun ys => pure (xs,ys))
      (Q:=fun w as => LeavesReady s w p co as) (by
        rintro w ys ⟨yl,hys⟩
        have row : Row s w p co 22 (xs++ys) := by simpa only [List.nil_append] using hys
        exact Within.ret _ ⟨ln,yl,row,last_three row ln yl⟩)
    simpa only [Nat.add_zero] using result
  exact (Within.prefix_steps hu (e:=62) run (by decide) le_rfl).weaken (by decide) (fun _ _ z => z)

structure Completed (s u : MachineState) (p : Pos) (leaf : Leaf) : Prop where
  ret : BuildFrame.Returned s u leaf.node
  frame : RowFrame s u (HT.leaf p 3)
  checkpoint : ∀ c < 22, ∀ j < 7,
    NodeAt u (checkpointAddr (HT.leaf p 3) c j) ((leaf.chains.getD c default).checkpoints.getD j 0)
  count : leaf.chains.length = 22
  layout : ∀ c < 22, let ch := leaf.chains.getD c default; ch.checkpoints.length = 7 ∧ ch.last = ch.checkpoints.getD 6 0

theorem build_leaf {s : MachineState} {p : Pos} {co : List ℕ} (h : In s p co) :
    Within signImage s (buildLeafM p 3 co []) 296215 (Completed s · p) := by
  have hi : HT.leaf p 3 < 412 := top_leaf_bound p
  let tail (xs : List Chain × List Chain) : OracleComp HashSpec Leaf := do
    let a ← ask (HT.leafBlock p 3 (xs.2.map Chain.last))
    pure ⟨reduce merkleRadix a,xs.1++xs.2⟩
  have model : buildLeafM p 3 co [] = chainRuns p co >>= tail := by
    simp only [buildLeafM,chainRuns,tail,bind_assoc,pure_bind]
    rfl
  rw [model]
  refine (chains h).bind (e:=231) ?_
  rintro u ⟨xs,ts⟩ z
  have fin := LeafFinish.finish z.leaf z.row.saved
  have mapped := fin.bind (e:=0) (f:=fun x => pure (⟨x,xs++ts⟩ : Leaf)) (Q:=fun v a => Completed s v p a) ?_
  · have eq : (reduce merkleRadix <$> ask (HT.leafBlock p 3 (ts.map Chain.last))) >>=
        (fun x => pure (⟨x,xs++ts⟩ : Leaf)) = tail (xs,ts) := by
      rw [map_eq_bind_pure_comp,bind_assoc]
      simp only [tail,Function.comp_def,pure_bind]
    rwa [eq,Nat.add_zero] at mapped
  rintro v x ⟨ret,mem⟩
  apply Within.ret
  refine ⟨ret,?_,?_,z.row.number,z.row.layout⟩
  · intro q st cp
    exact (mem q (by omega)).trans (z.row.frame q st cp)
  · intro c hc j hj
    have e0 := checkpoint_range hi hc hj
    have e1 := checkpoint_mid hi hc hj
    have e2 := checkpoint_high hi hc hj
    rw [NodeAt,mem _ (by omega),mem _ (by omega),mem _ (by omega)]
    exact z.row.checkpoints c hc j hj

theorem leaf_spec_layout {s : MachineState} {p : Pos} {co : List ℕ} (h : TopCallees.LeafInput s p co) :
    Within signImage s (buildLeafM p 3 co []) 296215 (fun u leaf =>
      TopCallees.LeafReturned s u p leaf ∧ leaf.chains.length = 22 ∧
      ∀ c < 22, let ch := leaf.chains.getD c default; ch.checkpoints.length = 7 ∧ ch.last = ch.checkpoints.getD 6 0) := by
  have b : In s p co := ⟨h.pc,h.stack,h.depth,h.leaf,h.tables,h.coeff,h.count⟩
  refine (build_leaf b).weaken le_rfl ?_
  intro u a z
  have ret := z.ret
  refine ⟨⟨by rw [ret.pc,h.link];rfl,ret.stack,?_,ret.node,z.frame,z.checkpoint⟩,z.count,z.layout⟩
  intro r hr
  by_cases sp : r = .x2
  · subst r
    exact ret.stack.trans h.stack.symm
  · exact ret.regs r (by cases r <;> simp_all [FtsVerify.preserved,BuildFrame.saved])

theorem leaf_spec : TopCallees.LeafSpec := by
  intro s p co h
  exact (leaf_spec_layout h).weaken le_rfl (fun _ _ z => z.1)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LeafBuild

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (P_F)
open KeyRoot.Field
open VerifyInput (ValueAt limbAt chunk)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def seedBase : Word := 16768856

theorem seed_room : room seedBase 55 := by unfold room;decide

theorem seed_addr {i : ℕ} (hi : i < 55) : (cell seedBase i).toNat = 16768856+8*i := by
  rw [cell_nat seed_room (by omega : i ≤ 55)]
  rfl

def readTopCode : List (BitVec 32) := [
  0x00033e03#32, 0x020e5493#32, 0x019f5f93#32, 0x02739393#32, 0x01f3efb3#32,
  0x02ffd3b3#32, 0x020e9913#32, 0x020ede93#32, 0x027f1f13#32, 0x007f5f13#32,
  0x01df6eb3#32, 0x009964b3#32, 0x00339f13#32, 0x407f0f33#32, 0x01e48f33#32,
  0x009f34b3#32, 0x009e84b3#32, 0x01048663#32]

shrincs_block readTopRun := symRun {noAlias := true} readTopCode 0x2f08#64 18

theorem readTop_at : CodeAt signImage 0x2f08#64 readTopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def rightSmallCode : List (BitVec 32) := [
  0x0394de93#32, 0x00c0006f#32]

shrincs_block rightSmallRun := symRun {noAlias := true} rightSmallCode 0x2f50#64 2

theorem rightSmall_at : CodeAt signImage 0x2f50#64 rightSmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def rightLargeCode : List (BitVec 32) := [
  0xff9f3e93#32, 0x001ece93#32]

shrincs_block rightLargeRun := symRun {noAlias := true} rightLargeCode 0x2f58#64 2

theorem rightLarge_at : CodeAt signImage 0x2f58#64 rightLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 8 ordinary cycles. -/
def adjustFirstCode : List (BitVec 32) := [
  0x02ffffb3#32, 0xf7af8913#32, 0x00193913#32, 0x01d97eb3#32, 0x41d0093b#32]

shrincs_block adjustFirstRun := symRun {noAlias := true} adjustFirstCode 0x2f60#64 5

theorem adjustFirst_at : CodeAt signImage 0x2f60#64 adjustFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def packFirstCode : List (BitVec 32) := [
  0x01f96fb3#32, 0x00797913#32, 0x012f0933#32, 0x01e93f33#32, 0x01e484b3#32,
  0x0394df13#32, 0x01ef8f33#32, 0x0114ffb3#32, 0x039f1993#32, 0x01f9efb3#32]

shrincs_block packFirstRun := symRun {noAlias := true} packFirstCode 0x2f74#64 10

theorem packFirst_at : CodeAt signImage 0x2f74#64 packFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 19 instructions, 22 ordinary cycles. -/
def readBottomCode : List (BitVec 32) := [
  0x020e1e13#32, 0x020e5993#32, 0x007f5e13#32, 0x027e1e13#32, 0x019fdf13#32,
  0x01ee6f33#32, 0x02ff5e33#32, 0x02095f93#32, 0x02049493#32, 0x01f4efb3#32,
  0x02091913#32, 0x010ff4b3#32, 0x01396933#32, 0x003e1f93#32, 0x41c909b3#32,
  0x01f98fb3#32, 0x012fb933#32, 0x012484b3#32, 0xed0490e3#32]

shrincs_block readBottomRun := symRun {noAlias := true} readBottomCode 0x2f9c#64 19

theorem readBottom_at : CodeAt signImage 0x2f9c#64 readBottomCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def leftLargeCode : List (BitVec 32) := [
  0xff9fb913#32, 0x00194913#32, 0xeb9ff06f#32]

shrincs_block leftLargeRun := symRun {noAlias := true} leftLargeCode 0x2fe8#64 3

theorem leftLarge_at : CodeAt signImage 0x2fe8#64 leftLargeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def leftSmallCode : List (BitVec 32) := [
  0x0394d913#32]

shrincs_block leftSmallRun := symRun {noAlias := true} leftSmallCode 0x2ea4#64 1

theorem leftSmall_at : CodeAt signImage 0x2ea4#64 leftSmallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 10 ordinary cycles. -/
def adjustLastCode : List (BitVec 32) := [
  0x01d383b3#32, 0x02ff7eb3#32, 0xf7ae8f13#32, 0x001f3f13#32, 0x012f7f33#32,
  0x01ee0e33#32, 0x41e00f33#32]

shrincs_block adjustLastRun := symRun {noAlias := true} adjustLastCode 0x2ea8#64 7

theorem adjustLast_at : CodeAt signImage 0x2ea8#64 adjustLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def packLastCode : List (BitVec 32) := [
  0x01df6933#32, 0x007f7e93#32, 0x01df8eb3#32, 0x01febf33#32, 0x01e48f33#32,
  0x039f5f93#32, 0x01f90fb3#32, 0xfff68493#32, 0x009f7f33#32, 0x039f9493#32,
  0x01e4ef33#32]

shrincs_block packLastRun := symRun {noAlias := true} packLastCode 0x2ec4#64 11

theorem packLast_at : CodeAt signImage 0x2ec4#64 packLastCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def putQuotCode : List (BitVec 32) := [
  0x02039393#32, 0x007e63b3#32, 0x00733023#32, 0xff830313#32, 0x007fd393#32,
  0xf6e304e3#32]

shrincs_block putQuotRun := symRun {noAlias := true} putQuotCode 0x2ef0#64 6

theorem putQuot_at : CodeAt signImage 0x2ef0#64 putQuotCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)



structure Constants (s : MachineState) : Prop where
  radix : s.getReg .x15 = 135#64
  low : s.getReg .x16 = mask57
  mid : s.getReg .x17 = spanMask
  shift : s.getReg .x13 = 1#64 <<< 57

def changing : List Reg := [.x7,.x9,.x18,.x19,.x28,.x29,.x30,.x31]
structure Same (s u : MachineState) : Prop where
  regs : RegsPreserved changing s u
  mem : u.mem = s.mem

theorem Same.trans {s u v : MachineState} (h : Same s u) (k : Same u v) : Same s v :=
  ⟨fun r hr => (k.regs r hr).trans (h.regs r hr),k.mem.trans h.mem⟩

theorem Same.constants {s u : MachineState} (h : Same s u) (z : Constants s) : Constants u :=
  ⟨(h.regs _ (by decide)).trans z.radix,(h.regs _ (by decide)).trans z.low,
    (h.regs _ (by decide)).trans z.mid,(h.regs _ (by decide)).trans z.shift⟩

structure WordIn (s : MachineState) (x : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x2f08
  consts : Constants s
  valid : accessValid (s.getReg .x6) 8 = true
  word : s.getMem (s.getReg .x6) = w
  lo : s.getReg .x29 = lo64 x
  mid : s.getReg .x30 = hi64 x
  hi : s.getReg .x7 = highBit x

def firstNum (x : ℕ) (w : Word) := x*2^32 + (w >>> 32).toNat
def firstPC (n : ℕ) : Word := if hi64 (rough n) = mask57 then 0x2f58 else 0x2f50
structure RoughFirst (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = firstPC n
  word : s.getReg .x28 = w
  input : (s.getReg .x31).toNat = n / 2^121
  q : (s.getReg .x7).toNat = shiftQ n
  lo : s.getReg .x30 = lo64 (rough n)
  mid : s.getReg .x9 = hi64 (rough n)

theorem rough_first {s : MachineState} {x : ℕ} {w : Word} (hx : x < P_F) (h : WordIn s x w) :
    ∃ u, Steps signImage s 18 21 u ∧ Same s u ∧ RoughFirst u (firstNum x w) w := by
  have ho : readTopRun.res.obligs s := by
    simp only [Result.obligs,readTopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0:Word) by rfl,add_zero,h.valid]
  have hu := symRun_sound readTopRun readTop_at s h.pc ho
  let u := readTopRun.res.toState s
  have hv : Same s u := by
    refine ⟨?_,rfl⟩
    intro r hr
    cases r <;> simp [changing] at hr <;> rfl
  let n := firstNum x w
  have hd := upper_data w
  have hq : (u.getReg .x31).toNat = n / 2^121 := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,h.mid,h.hi]
    unfold n;rw [firstNum,shift32_high _ _ hd]
    exact highIn_eq hx
  have eq : u.getReg .x7 = rv64_divu (u.getReg .x31) 135#64 := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,h.consts.radix]
  have hn : (u.getReg .x7).toNat = shiftQ n := by rw [eq];exact (quotient hq).1
  let a := lowIn (s.getReg .x29) (w >>> 32)
  let b := midIn (s.getReg .x29) (s.getReg .x30)
  have ha : a = lo64 (n % 2^121) := by unfold a;rw [h.lo];exact lowIn_eq _ _ hd
  have hb : b = hi64 (n % 2^121) := by unfold b;rw [h.lo,h.mid];exact midIn_eq _ _ hd
  have hl : u.getReg .x30 = a + (((u.getReg .x7) <<< 3) - u.getReg .x7) := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,show 0#64 = (0:Word) by rfl,h.word]
    rfl
  have hm : u.getReg .x9 = b + borrow (u.getReg .x30) a := by
    simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,BinOp.eval,show 0#64 = (0:Word) by rfl,h.word,borrow]
    rfl
  have ht := rough_words (n:=n) (half_size hx hd) hn
  rw [hl,ha,hb] at hm
  rw [ha] at hl
  have em := hm.trans ht.2
  refine ⟨u,hu,hv,?_,?_,hq,hn,hl.trans ht.1,em⟩
  · have ep : u.pc = if u.getReg .x9 = s.getReg .x16 then 0x2f58 else 0x2f50 := by
      simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
        readTopRun.res,RegFile.get,E.eval,CmpOp.eval,beq_iff_eq]
      rfl
    rw [ep,em,h.consts.low];rfl
  · simp only [u,Result.toState,SymState.toState_getReg,readTopRun.res,RegFile.get,
      E.eval,show 0#64 = (0:Word) by rfl,h.word]

structure FlagFirst (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x2f60
  word : s.getReg .x28 = w
  input : (s.getReg .x31).toNat = n / 2^121
  q : (s.getReg .x7).toNat = shiftQ n
  lo : s.getReg .x30 = lo64 (rough n)
  mid : s.getReg .x9 = hi64 (rough n)
  test : s.getReg .x29 = KeyRoot.Field.flag (rough n)

theorem flag_first {s : MachineState} {n : ℕ} {w : Word} (hn : n < P_F*2^32)
    (h : RoughFirst s n w) :
    ∃ u, Steps signImage s 2 2 u ∧ Same s u ∧ FlagFirst u n w := by
  have hx : rough n < 2^122 := by have := (rough_size hn).2.1;omega
  by_cases hh : hi64 (rough n) = mask57
  · have hu := symRun_sound rightLargeRun rightLarge_at s (h.pc.trans (if_pos hh)) (by trivial)
    refine ⟨_,hu,⟨?_,rfl⟩,rfl,h.word,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,rightLargeRun.res,RegFile.get,
        E.eval,BinOp.eval,h.lo]
      exact large_flag hx hh
  · have hu := symRun_sound rightSmallRun rightSmall_at s (h.pc.trans (if_neg hh)) (by trivial)
    refine ⟨_,hu,⟨?_,rfl⟩,rfl,h.word,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,rightSmallRun.res,RegFile.get,
        E.eval,BinOp.eval,h.mid]
      exact small_flag hx hh

structure AdjustFirst (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x2f74
  word : s.getReg .x28 = w
  r : (s.getReg .x31).toNat = shiftR n
  q : (s.getReg .x7).toNat = shiftQ n
  lo : s.getReg .x30 = lo64 (rough n)
  mid : s.getReg .x9 = hi64 (rough n)
  bump : s.getReg .x29 = BitVec.ofNat 64 (fixup n)
  neg : s.getReg .x18 = 0#64 - BitVec.ofNat 64 (fixup n)

theorem adjust_first {s : MachineState} {n : ℕ} {w : Word}
    (z : Constants s) (h : FlagFirst s n w) :
    ∃ u, Steps signImage s 5 8 u ∧ Same s u ∧ AdjustFirst u n w := by
  let u := adjustFirstRun.res.toState s
  have he : u.getReg .x31 = rv64_remu (s.getReg .x31) 135#64 := by
    simp only [u,Result.toState,SymState.toState_getReg,adjustFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,z.radix]
  have hr := (congrArg BitVec.toNat he).trans (quotient h.input).2
  have hb : u.getReg .x29 = BitVec.ofNat 64 (fixup n) := by
    rw [← bump_eq hr]
    simp only [u,Result.toState,SymState.toState_getReg,adjustFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,h.test]
    rfl
  refine ⟨u,symRun_sound adjustFirstRun adjustFirst_at s h.pc (by trivial),⟨?_,rfl⟩,
    rfl,h.word,hr,h.q,h.lo,h.mid,hb,?_⟩
  · intro r hr';cases r <;> simp [changing] at hr' <;> rfl
  · have heq : u.getReg .x18 = BinOp.eval (.w .sub) 0#64 (u.getReg .x29) := rfl
    rw [heq,hb]
    rcases fix_cases n with h1|h1 <;> rw [h1] <;> decide


structure FirstDone (s : MachineState) (n : ℕ) (w : Word) : Prop where
  pc : s.pc = 0x2f9c
  word : s.getReg .x28 = w
  q : (s.getReg .x7 + s.getReg .x29).toNat = n/P_F
  lo : s.getReg .x18 = lo64 (n%P_F)
  midLow : s.getReg .x9 <<< 32 = hi64 (n%P_F) <<< 32
  midHigh : s.getReg .x31 >>> 25 = hi64 (n%P_F) >>> 25
  hi : s.getReg .x30 >>> 7 = highBit (n%P_F)

theorem pack_first {s : MachineState} {n : ℕ} {w : Word} (hn : n < P_F*2^32)
    (z : Constants s) (h : AdjustFirst s n w) :
    ∃ u, Steps signImage s 10 10 u ∧ Same s u ∧ FirstDone u n w := by
  let u := packFirstRun.res.toState s
  have hp := correct hn h.r h.q
  dsimp only at hp
  rw [bump_eq h.r] at hp
  have hl : u.getReg .x18 = lo64 (rough n) + ((0#64 - BitVec.ofNat 64 (fixup n)) &&& 7#64) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,h.neg]
  have hm : u.getReg .x9 = hi64 (rough n) + borrow (u.getReg .x18) (lo64 (rough n)) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,h.lo,h.mid,borrow]
  have ht : u.getReg .x30 = upperWord (s.getReg .x31) (BitVec.ofNat 64 (fixup n)) (u.getReg .x9) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,upperWord,h.neg]
    rfl
  have ha : u.getReg .x31 = ((u.getReg .x30) <<< 57) ||| (u.getReg .x9 &&& spanMask) := by
    simp only [u,Result.toState,SymState.toState_getReg,packFirstRun.res,RegFile.get,
      E.eval,BinOp.eval,z.mid]
    rfl
  have hmid : attach (u.getReg .x9) (u.getReg .x30) = hi64 (n%P_F) := by
    rw [ht,hm,hl];exact hp.2.1
  refine ⟨u,symRun_sound packFirstRun packFirst_at s h.pc (by trivial),⟨?_,rfl⟩,rfl,h.word,
    ?_,hl.trans hp.1,?_,?_,?_⟩
  · intro r hr;cases r <;> simp [changing] at hr <;> rfl
  · change (s.getReg .x7 + s.getReg .x29).toNat = _
    rw [h.bump];exact hp.2.2.2
  · rw [← hmid,attach_low]
  · rw [ha,attach_high,hmid]
  · rw [ht,hm,hl];exact hp.2.2.1

theorem first_half {s : MachineState} {x : ℕ} {w : Word} (hx : x < P_F) (h : WordIn s x w) :
    ∃ u, Steps signImage s 35 41 u ∧ Same s u ∧ FirstDone u (firstNum x w) w := by
  have hn : firstNum x w < P_F*2^32 := half_size hx (upper_data w)
  obtain ⟨a,ha,ma,ca⟩ := rough_first hx h
  obtain ⟨b,hb,mb,cb⟩ := flag_first hn ca
  obtain ⟨c,hc,mc,cc⟩ := adjust_first ((ma.trans mb).constants h.consts) cb
  have hm := (ma.trans mb).trans mc
  obtain ⟨u,hu,mu,cu⟩ := pack_first hn (hm.constants h.consts) cc
  exact ⟨_,((ha.trans hb).trans hc).trans hu,hm.trans mu,cu⟩






def secondPC (m : ℕ) : Word := if hi64 (rough m) = mask57 then 0x2fe8 else 0x2ea4
structure RoughSecond (s : MachineState) (n m : ℕ) : Prop where
  pc : s.pc = secondPC m
  prior : (s.getReg .x7 + s.getReg .x29).toNat = n/P_F
  input : (s.getReg .x30).toNat = m / 2^121
  q : (s.getReg .x28).toNat = shiftQ m
  lo : s.getReg .x31 = lo64 (rough m)
  mid : s.getReg .x9 = hi64 (rough m)

theorem rough_second {s : MachineState} {n : ℕ} {w : Word} (z : Constants s) (h : FirstDone s n w) :
    ∃ u, Steps signImage s 19 22 u ∧ Same s u ∧ RoughSecond u n (secondNum n w) := by
  have hu := symRun_sound readBottomRun readBottom_at s h.pc (by trivial)
  let u := readBottomRun.res.toState s
  have hv : Same s u := by
    refine ⟨?_,rfl⟩
    intro r hr;cases r <;> simp [changing] at hr <;> rfl
  let m := secondNum n w
  have hd := bottom_data w
  have hq : (u.getReg .x30).toNat = m / 2^121 := by
    change (((s.getReg .x30 >>> 7) <<< 39) ||| (s.getReg .x31 >>> 25)).toNat = _
    rw [h.hi,h.midHigh]
    unfold m;rw [secondNum,shift32_high _ _ hd]
    exact highIn_eq (Nat.mod_lt _ (by decide))
  have eq : u.getReg .x28 = rv64_divu (u.getReg .x30) 135#64 := by
    simp only [u,Result.toState,SymState.toState_getReg,readBottomRun.res,RegFile.get,
      E.eval,BinOp.eval,z.radix]
  have hn : (u.getReg .x28).toNat = shiftQ m := by rw [eq];exact (quotient hq).1
  let a := lowIn (s.getReg .x18) (bottomDigit w)
  let b := midInAlt (s.getReg .x18) (s.getReg .x9)
  have ha : a = lo64 (m % 2^121) := by unfold a;rw [h.lo];exact lowIn_eq _ _ hd
  have hb : b = hi64 (m % 2^121) := by
    unfold b midInAlt;rw [h.lo,h.midLow,← midInAlt,mid_alt];exact midIn_eq _ _ hd
  have hl : u.getReg .x31 = a + (((u.getReg .x28) <<< 3) - u.getReg .x28) := by
    rw [← order_seven]
    simp only [u,Result.toState,SymState.toState_getReg,readBottomRun.res,RegFile.get,
      E.eval,BinOp.eval,h.word]
    rfl
  have hm : u.getReg .x9 = b + borrow (u.getReg .x31) a := by
    simp only [u,Result.toState,SymState.toState_getReg,readBottomRun.res,RegFile.get,
      E.eval,BinOp.eval,h.word,z.low,borrow]
    rfl
  have ht := rough_words (n:=m) (second_size n w) hn
  rw [hl,ha,hb] at hm
  rw [ha] at hl
  have em := hm.trans ht.2
  refine ⟨u,hu,hv,?_,h.q,hq,hn,hl.trans ht.1,em⟩
  have ep : u.pc = if u.getReg .x9 ≠ s.getReg .x16 then 0x2ea4 else 0x2fe8 := by
    simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
      readBottomRun.res,RegFile.get,E.eval,CmpOp.eval,bne_iff_ne]
    rfl
  rw [ep,em,z.low,ite_not];rfl

structure FlagSecond (s : MachineState) (n m : ℕ) : Prop where
  pc : s.pc = 0x2ea8
  prior : (s.getReg .x7 + s.getReg .x29).toNat = n/P_F
  input : (s.getReg .x30).toNat = m / 2^121
  q : (s.getReg .x28).toNat = shiftQ m
  lo : s.getReg .x31 = lo64 (rough m)
  mid : s.getReg .x9 = hi64 (rough m)
  test : s.getReg .x18 = KeyRoot.Field.flag (rough m)

theorem flag_second {s : MachineState} {n m : ℕ} (hn : m < P_F*2^32)
    (h : RoughSecond s n m) :
    ∃ u k, k ≤ 3 ∧ Steps signImage s k k u ∧ Same s u ∧ FlagSecond u n m := by
  have hx : rough m < 2^122 := by have := (rough_size hn).2.1;omega
  by_cases hh : hi64 (rough m) = mask57
  · have hu := symRun_sound leftLargeRun leftLarge_at s (h.pc.trans (if_pos hh)) (by trivial)
    refine ⟨_,3,by decide,hu,⟨?_,rfl⟩,rfl,h.prior,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,leftLargeRun.res,RegFile.get,
        E.eval,BinOp.eval,h.lo]
      exact large_flag hx hh
  · have hu := symRun_sound leftSmallRun leftSmall_at s (h.pc.trans (if_neg hh)) (by trivial)
    refine ⟨_,1,by decide,hu,⟨?_,rfl⟩,rfl,h.prior,h.input,h.q,h.lo,h.mid,?_⟩
    · intro r hr;cases r <;> simp [changing] at hr <;> rfl
    · simp only [Result.toState,SymState.toState_getReg,leftSmallRun.res,RegFile.get,
        E.eval,BinOp.eval,h.mid]
      exact small_flag hx hh


structure SecondDone (s : MachineState) (n m : ℕ) : Prop where
  pc : s.pc = 0x2ef0
  upperQ : (s.getReg .x7).toNat = n/P_F
  lowerQ : (s.getReg .x28).toNat = m/P_F
  lo : s.getReg .x29 = lo64 (m%P_F)
  mid : s.getReg .x30 = hi64 (m%P_F)
  hi : s.getReg .x31 >>> 7 = highBit (m%P_F)

theorem pack_second {s : MachineState} {n m : ℕ} (hm : m < P_F*2^32)
    (z : Constants s) (h : FlagSecond s n m) :
    ∃ u, Steps signImage s 18 21 u ∧ Same s u ∧ SecondDone u n m := by
  let v := adjustLastRun.res.toState s
  let u := packLastRun.res.toState v
  have hv := symRun_sound adjustLastRun adjustLast_at s h.pc (by trivial)
  have hu := symRun_sound packLastRun packLast_at v rfl (by trivial)
  have hs : Same s v := by
    refine ⟨?_,rfl⟩
    intro r hr;cases r <;> simp [changing] at hr <;> rfl
  have he : v.getReg .x29 = rv64_remu (s.getReg .x30) 135#64 := by
    simp only [v,Result.toState,SymState.toState_getReg,adjustLastRun.res,RegFile.get,
      E.eval,BinOp.eval,z.radix]
  have hr := (congrArg BitVec.toNat he).trans (quotient h.input).2
  let b := bumpFlag (v.getReg .x29) (KeyRoot.Field.flag (rough m))
  have hq : v.getReg .x28 = s.getReg .x28 + b := by
    unfold b
    simp only [v,Result.toState,SymState.toState_getReg,adjustLastRun.res,RegFile.get,
      E.eval,BinOp.eval,h.test]
    rfl
  have hn : v.getReg .x30 = 0#64 - b := by
    unfold b
    simp only [v,Result.toState,SymState.toState_getReg,adjustLastRun.res,RegFile.get,
      E.eval,BinOp.eval,h.test]
    rfl
  have hp := correct hm hr h.q
  dsimp only at hp
  have hva : v.getReg .x31 = lo64 (rough m) := h.lo
  have hvb : v.getReg .x9 = hi64 (rough m) := h.mid
  have hl : u.getReg .x29 = lo64 (rough m) + ((0#64 - b) &&& 7#64) := by
    simp only [u,Result.toState,SymState.toState_getReg,packLastRun.res,RegFile.get,
      E.eval,BinOp.eval,hva,hn]
  let c := hi64 (rough m) + borrow (u.getReg .x29) (lo64 (rough m))
  have ht : u.getReg .x31 = upperWord (v.getReg .x29) b c := by
    simp only [c,u,Result.toState,SymState.toState_getReg,packLastRun.res,RegFile.get,
      E.eval,BinOp.eval,upperWord,hn,hva,hvb,borrow]
    rfl
  have ha : u.getReg .x30 = attach c (u.getReg .x31) := by
    have hd := (hs.constants z).shift
    simp only [c,u,Result.toState,SymState.toState_getReg,packLastRun.res,RegFile.get,
      E.eval,BinOp.eval,hva,hvb,hd,borrow,attach]
    rfl
  refine ⟨u,hv.trans hu,hs.trans ⟨?_,rfl⟩,rfl,h.prior,?_,hl.trans hp.1,?_,?_⟩
  · intro r hreg;cases r <;> simp [changing] at hreg <;> rfl
  · change (v.getReg .x28).toNat = _
    rw [hq];exact hp.2.2.2
  · rw [ha,ht];unfold c;rw [hl];exact hp.2.1
  · rw [ht];unfold c;rw [hl];exact hp.2.2.1



def touched := Reg.x6 :: changing
structure WordOut (s u : MachineState) (x : ℕ) (w : Word) : Prop where
  pc : u.pc = if u.getReg .x6 = s.getReg .x14 then 0x2e6c else 0x2f08
  cursor : u.getReg .x6 = s.getReg .x6 + 18446744073709551608#64
  regs : RegsPreserved touched s u
  lo : u.getReg .x29 = lo64 (fullNum x w % P_F)
  mid : u.getReg .x30 = hi64 (fullNum x w % P_F)
  hi : u.getReg .x7 = highBit (fullNum x w % P_F)
  mem : ∀ a, u.getMem a = if a = s.getReg .x6 then lo64 (fullNum x w / P_F) else s.getMem a

theorem run_word {s : MachineState} {x : ℕ} {w : Word} (hx : x < P_F) (h : WordIn s x w) :
    ∃ u k c, k ≤ 81 ∧ c ≤ 93 ∧ Steps signImage s k c u ∧ WordOut s u x w := by
  obtain ⟨a,ha,ma,ca⟩ := first_half hx h
  obtain ⟨b,hb,mb,cb⟩ := rough_second (ma.constants h.consts) ca
  have hn := second_size (firstNum x w) w
  obtain ⟨d,k,hk,hd,md,cd⟩ := flag_second hn cb
  have mm := (ma.trans mb).trans md
  obtain ⟨v,hv,mv,cv⟩ := pack_second hn (mm.constants h.consts) cd
  have m := mm.trans mv
  have h6 := m.regs .x6 (by decide)
  have h14 := m.regs .x14 (by decide)
  have ho : putQuotRun.res.obligs v := by
    simp only [Result.obligs,putQuotRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      show 0#64 = (0:Word) by rfl,add_zero,h6,h.valid]
  let u := putQuotRun.res.toState v
  have hu : Steps signImage v 6 6 u := symRun_sound putQuotRun putQuot_at v cv.pc ho
  obtain ⟨hq,hr⟩ := two_halves hx cv.upperQ cv.lowerQ
  have gr : RegsPreserved touched v u := by
    intro r hr';cases r <;> simp [touched,changing] at hr' <;> rfl
  refine ⟨u,_,_,?_,?_,(((ha.trans hb).trans hd).trans hv).trans hu,
    ?_,?_,m.regs.trans gr (fun _ p => List.mem_cons_of_mem _ p) (fun _ p => p),?_,?_,?_,?_⟩
  · omega
  · omega
  · simp only [u,Result.toState,SymState.toState_pc,SymState.toState_getReg,
      putQuotRun.res,RegFile.get,E.eval,CmpOp.eval,beq_iff_eq,h14]
    rfl
  · change v.getReg .x6 + _ = _
    rw [h6];rfl
  · rw [← hr];exact cv.lo
  · rw [← hr];exact cv.mid
  · rw [← hr];exact cv.hi
  · intro p
    have hm : v.getMem p = s.getMem p := by unfold MachineState.getMem;rw [m.mem]
    simp only [u,Result.toState,SymState.toState_getMem,putQuotRun.res,memEval,Addr.eval,
      E.eval,BinOp.eval,show 0#64 = (0:Word) by rfl,add_zero,h6,hm,← hq]
    rfl



def ptr (i : ℕ) := cell 16768848 i
theorem ptr_step (i : ℕ) : ptr (i+1) = cell seedBase i := by
  rw [ptr,cell,cell,seedBase,show (16768848:Word) = BitVec.ofNat 64 16768848 by rfl,
    show (16768856:Word) = BitVec.ofNat 64 16768856 by rfl,bv_ofNat_add,bv_ofNat_add,
    show 16768848 + 8*(i+1) = 16768856+8*i by omega]

theorem ptr_eq {i : ℕ} (hi : i ≤ 52) : ptr i = 16768848 ↔ i = 0 := by
  rw [ptr,BitVec.toNat_eq,cell_nat (show room 16768848 52 by unfold room;decide) hi,
    show (16768848:Word).toNat = 16768848 by rfl];omega

structure Divide (s : MachineState) (n i : ℕ) : Prop where
  pc : s.pc = if i = 0 then 0x2e6c else 0x2f08
  consts : Constants s
  base : s.getReg .x14 = 16768848
  cursor : s.getReg .x6 = ptr i
  lo : s.getReg .x29 = lo64 (chunk n i % P_F)
  mid : s.getReg .x30 = hi64 (chunk n i % P_F)
  hi : s.getReg .x7 = highBit (chunk n i % P_F)

def vec (s : MachineState) (n i : ℕ) :=
  ∀ j, j < i → s.getMem (cell seedBase j) = limbAt n j
def outside (i : ℕ) (a : Word) := a.toNat < 16768856 ∨ 16768856+8*i ≤ a.toNat
def keep (s u : MachineState) (i : ℕ) := ∀ a, outside i a → u.getMem a = s.getMem a

theorem descend {s : MachineState} {n i : ℕ} (hi : i < 52)
    (h : Divide s n (i+1)) (hw : s.getMem (cell seedBase i) = limbAt n i) :
    ∃ u k c, k ≤ 81 ∧ c ≤ 93 ∧ Steps signImage s k c u ∧ Divide u n i ∧
      RegsPreserved touched s u ∧ ∀ a, u.getMem a =
        if a = cell seedBase i then limbAt (n/P_F) i else s.getMem a := by
  have hp := h.cursor.trans (ptr_step i)
  have w : WordIn s (chunk n (i+1)%P_F) (limbAt n i) :=
    ⟨h.pc.trans (if_neg i.succ_ne_zero),h.consts,by rw [hp];exact cell_valid seed_room (by omega),
      by rw [hp,hw],h.lo,h.mid,h.hi⟩
  obtain ⟨u,k,c,hk,hc,hs,hu⟩ := run_word (Nat.mod_lt _ (by decide)) w
  obtain ⟨hq,hr⟩ := limb_step n i
  have h6 : u.getReg .x6 = ptr i := by rw [hu.cursor,h.cursor];exact cell_prev _ _
  have g := hu.regs
  refine ⟨u,k,c,hk,hc,hs,⟨?_,⟨(g _ (by decide)).trans h.consts.radix,
    (g _ (by decide)).trans h.consts.low,(g _ (by decide)).trans h.consts.mid,
    (g _ (by decide)).trans h.consts.shift⟩,(g _ (by decide)).trans h.base,h6,?_,?_,?_⟩,g,?_⟩
  · simp only [hu.pc,h6,h.base,ptr_eq (i:=i) (by omega)]
  · rw [hu.lo,hr]
  · rw [hu.mid,hr]
  · rw [hu.hi,hr]
  · intro a;rw [hu.mem,hp,hq]

theorem divide {n : ℕ} (i : ℕ) (hi : i ≤ 52) {s : MachineState}
    (h : Divide s n i) (hx : vec s n i) :
    ∃ u k c, k ≤ 81*i ∧ c ≤ 93*i ∧ Steps signImage s k c u ∧ Divide u n 0 ∧
      RegsPreserved touched s u ∧ vec u (n/P_F) i ∧ keep s u i := by
  induction i generalizing s with
  | zero =>
    exact ⟨s,0,0,le_rfl,le_rfl,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,k,c,hk,hc,hv,cv,gv,mv⟩ := descend hi h (hx i (by omega))
    have hm : vec v n i := by
      intro j hj
      rw [mv,if_neg (cell_ne seed_room (by omega) (by omega) (by omega)),hx _ (by omega)]
    obtain ⟨u,l,d,hl,hd,hu,cu,gu,xu,mu⟩ := ih (by omega) cv hm
    refine ⟨u,k+l,c+d,by omega,by omega,hv.trans hu,cu,
      gv.trans gu (fun _ p => p) (fun _ p => p),?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact xu _ lt
      · rw [mu _ (Or.inr (by rw [seed_addr (by omega)])),mv,if_pos rfl]
    · intro a ha
      unfold outside at ha
      rw [mu a (by unfold outside;omega),mv,if_neg]
      intro he
      rw [he,seed_addr (by omega)] at ha
      omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffDivision

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795 (joinAns)
open KeyRoot (width_le num_coefs num_calls)
open KeyRoot.Field (highBit)
open VerifyInput (ValueAt limbAt chunk)
open LeafHorner (coeffPtr coeff_addr coeff_mid coeff_high CoeffAt)
open CoeffDivision (seed_addr)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def Frame (s u : MachineState) :=
  ∀ a : Word, (a.toNat < 362056 ∨ 362656 ≤ a.toNat) →
    (a.toNat < 16768856 ∨ 16769272 ≤ a.toNat) → u.getMem a = s.getMem a

def digitPC (g j : ℕ) : Word := if j=grpCoefs 3 g then 0x2ff4 else 0x2e90

structure DigitRegs (s : MachineState) (g j : ℕ) : Prop where
  consts : CoeffDivision.Constants s
  base : s.getReg .x14 = 16768848
  endAt : s.getReg .x12 = CoeffDivision.ptr (KeyRoot.width g)
  target : s.getReg .x5 = 362056
  count : (s.getReg .x10).toNat = grpCoefs 3 g
  next : s.getReg .x11 = BitVec.ofNat 64 j

structure BufferState (s : MachineState) (g n j : ℕ) : Prop where
  regs : DigitRegs s g j
  prev : ∀ i, i < j → ValueAt s (coeffPtr i) (n/P_F^i%P_F)
  vec : CoeffDivision.vec s (n/P_F^j) (KeyRoot.width g)

structure DigitsAt (s : MachineState) (g n j : ℕ) : Prop extends BufferState s g n j where
  pc : s.pc = digitPC g j

/-- 9 instructions, 9 ordinary cycles. -/
def coeffOuterCode : List (BitVec 32) := [
  0x00359313#32, 0x00559e13#32, 0x406e0333#32, 0x00628333#32, 0x01d33023#32,
  0x01e33423#32, 0x00158593#32, 0x00733823#32, 0x16a58463#32]

shrincs_block coeffOuterRun := symRun {noAlias := true} coeffOuterCode 0x2e6c#64 9

theorem coeffOuter_at : CodeAt signImage 0x2e6c#64 coeffOuterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def coeffRoundCode : List (BitVec 32) := [
  0x00000e93#32, 0x00000f13#32, 0x00000393#32, 0x00060313#32, 0x0680006f#32]

shrincs_block coeffRoundRun := symRun {noAlias := true} coeffRoundCode 0x2e90#64 5

theorem coeffRound_at : CodeAt signImage 0x2e90#64 coeffRoundCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem coeff_target {i : ℕ} (_ : i < 25) :
    (362056:Word) + ((BitVec.ofNat 64 i <<< (5:ℕ)) - (BitVec.ofNat 64 i <<< (3:ℕ))) = coeffPtr i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,← BitVec.mul_sub,
    show BitVec.twoPow 64 5 - BitVec.twoPow 64 3 = 24#64 by decide]
  simp only [coeffPtr,Routing.cell,← Nat.mul_assoc,BitVec.ofNat_mul,Nat.reduceMul]
  rw [mul_comm (BitVec.ofNat 64 i)]

structure DigitReady (s : MachineState) (g n j : ℕ) : Prop where

  regs : DigitRegs s g j
  prev : ∀ i, i < j → ValueAt s (coeffPtr i) (n/P_F^i%P_F)
  vec : CoeffDivision.vec s (n/P_F^(j+1)) (KeyRoot.width g)
  pc : s.pc = 0x2e6c
  lo : s.getReg .x29 = lo64 (n/P_F^j%P_F)
  mid : s.getReg .x30 = hi64 (n/P_F^j%P_F)
  hi : s.getReg .x7 = highBit (n/P_F^j%P_F)

theorem extract_digit {s : MachineState} {g j n : ℕ}
    (hg : g < 35) (hj : j < grpCoefs 3 g) (hn : n < 2^(64*KeyRoot.width g))
    (h : DigitsAt s g n j) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ 4841 ∧ c ≤ 4841 ∧ DigitReady u g n j ∧
      RegsPreserved CoeffDivision.touched s u ∧ Frame s u := by
  let v := coeffRoundRun.res.toState s
  have hv : Steps signImage s 5 5 v :=
    symRun_sound coeffRoundRun coeffRound_at s (h.pc.trans (if_neg hj.ne)) (by trivial)
  have hw := width_le hg
  have he : chunk (n/P_F^j) (KeyRoot.width g) % P_F = 0 := by
    rw [chunk,Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt hn),Nat.zero_mod]
  have hr := h.regs
  have hz := hr.consts
  have start : CoeffDivision.Divide v (n/P_F^j) (KeyRoot.width g) :=
    ⟨by rw [if_neg hw.1.ne'];rfl,⟨hz.radix,hz.low,hz.mid,hz.shift⟩,hr.base,hr.endAt,
      by rw [he];rfl,by rw [he];rfl,by rw [he];rfl⟩
  obtain ⟨u,k,c,hk,hc,hu,cu,gu,xu,mu⟩ := CoeffDivision.divide _ hw.2 start h.vec
  have hh : ∀ a : Word, a.toNat < 362656 → u.getMem a = s.getMem a :=
    fun a ha => mu a (Or.inl (by omega))
  refine ⟨u,_,_,hv.trans hu,by omega,by omega,
    ⟨⟨cu.consts,cu.base,(gu _ (by decide)).trans hr.endAt,(gu _ (by decide)).trans hr.target,
      ?_,(gu _ (by decide)).trans hr.next⟩,?_,?_,cu.pc.trans (if_pos rfl),?_,?_,?_⟩,?_,?_⟩
  · rw [gu _ (by decide)];exact hr.count
  · intro i hi
    have hb := (hi.trans hj).trans_le (num_coefs hg).2
    have z := h.prev i hi
    exact ⟨(hh _ (by rw [coeff_addr hb];omega)).trans z.low,
      (hh _ (by rw [coeff_mid hb];omega)).trans z.mid,
      by rw [hh _ (by rw [coeff_high hb];omega),z.high]⟩
  · rw [pow_succ,← Nat.div_div_eq_div_mul];exact xu
  · simpa [chunk] using cu.lo
  · simpa [chunk] using cu.mid
  · simpa [chunk] using cu.hi
  · have cr : RegsPreserved [.x6,.x7,.x29,.x30] s v := SymState.regsPreserved rfl _ _
    exact cr.trans gu (by decide) (by decide)
  · intro q _ hq
    exact mu q (by unfold CoeffDivision.outside;have := hw.2;omega)


def storeDigit (s : MachineState) (j r : ℕ) (a : Word) :=
  if a = coeffPtr j + 16#64 then highBit r else
  if a = coeffPtr j + 8#64 then hi64 r else
  if a = coeffPtr j then lo64 r else s.getMem a

def emitted (s : MachineState) := coeffOuterRun.res.toState s

theorem digit_store {s : MachineState} {g j n : ℕ}
    (hj : j < 25) (h : DigitReady s g n j) (a : Word) :
    (emitted s).getMem a = storeDigit s j (n/P_F^j%P_F) a := by
  simp only [emitted,Result.toState,SymState.toState_getMem,coeffOuterRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.regs.target,h.regs.next,h.lo,h.mid,h.hi,storeDigit,
    show 0#64 = (0:Word) by rfl,add_zero]
  rw [← coeff_target hj];rfl

theorem keep_before {s u : MachineState} {j r : ℕ} (hj : j < 25)
    (hs : ∀ a, u.getMem a = storeDigit s j r a) (a : Word)
    (ha : a.toNat < 362056+24*j ∨ 362656 ≤ a.toNat) : u.getMem a = s.getMem a := by
  rw [hs,storeDigit,if_neg (by intro e;rw [e,coeff_high hj] at ha;omega),
    if_neg (by intro e;rw [e,coeff_mid hj] at ha;omega),
    if_neg (by intro e;rw [e,coeff_addr hj] at ha;omega)]

theorem stored_value {s u : MachineState} {j r : ℕ} (hj : j < 25)
    (hr : r < P_F) (hs : ∀ a, u.getMem a = storeDigit s j r a) :
    ValueAt u (coeffPtr j) r := by
  refine ⟨?_,?_,?_⟩
  · rw [hs,storeDigit,if_neg (by rw [BitVec.toNat_eq,coeff_addr hj,coeff_high hj];omega),
      if_neg (by rw [BitVec.toNat_eq,coeff_addr hj,coeff_mid hj];omega),if_pos rfl]
  · rw [hs,storeDigit,if_neg (by rw [BitVec.toNat_eq,coeff_mid hj,coeff_high hj];omega),if_pos rfl]
  · unfold P_F at hr
    rw [hs,storeDigit,if_pos rfl,highBit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem emit_digit {s : MachineState} {g j n : ℕ}
    (hg : g < 35) (hj : j < grpCoefs 3 g)
    (h : DigitReady s g n j) :
    Steps signImage s 9 9 (emitted s) ∧ DigitsAt (emitted s) g n (j+1) ∧
      RegsPreserved [.x6,.x11,.x28] s (emitted s) ∧ Frame s (emitted s) := by
  have hb := hj.trans_le (num_coefs hg).2
  have h0 : accessValid (coeffPtr j) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_addr hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have h1 : accessValid (coeffPtr j+8#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_mid hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have h2 : accessValid (coeffPtr j+16#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_high hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have ho : coeffOuterRun.res.obligs s := by
    simp only [Result.obligs,coeffOuterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.regs.target,h.regs.next,show 0#64 = (0:Word) by rfl,add_zero]
    rw [← coeff_target hb] at h0 h1 h2
    exact ⟨h2,h1,h0⟩
  have hs := digit_store hb h
  have keep := keep_before hb hs
  have he : s.getReg .x11 + 1#64 = BitVec.ofNat 64 (j+1) := by
    rw [h.regs.next];exact bv_ofNat_add _ _
  have hr := h.regs
  have hc := hr.consts
  refine ⟨symRun_sound coeffOuterRun coeffOuter_at s h.pc ho,
    ⟨⟨⟨⟨hc.radix,hc.low,hc.mid,hc.shift⟩,hr.base,hr.endAt,hr.target,hr.count,he⟩,?_,?_⟩,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · have ha := lt.trans hb
      have p := h.prev i lt
      exact ⟨(keep _ (by rw [coeff_addr ha];omega)).trans p.low,
        (keep _ (by rw [coeff_mid ha];omega)).trans p.mid,
        by rw [keep _ (by rw [coeff_high ha];omega),p.high]⟩
    · exact stored_value hb (Nat.mod_lt _ (by decide)) hs
  · intro i hi
    have := (width_le hg).2
    rw [keep _ (by rw [seed_addr (by omega)];omega),h.vec i hi]
  · have eq : BitVec.ofNat 64 (j+1) = s.getReg .x10 ↔ j+1 = grpCoefs 3 g := by
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),hr.count]
    simp only [emitted,Result.toState,SymState.toState_pc,coeffOuterRun.res,E.eval,
      BinOp.eval,CmpOp.eval,beq_iff_eq,he,eq,digitPC]
    rfl
  · intro q hq _
    exact keep q (by omega)

theorem all_digits {s : MachineState} {g n : ℕ}
    (hg : g < 35) (hn : n < 2^(64*KeyRoot.width g))
    (h : DigitsAt s g n 0) (j : ℕ) (hj : j ≤ grpCoefs 3 g) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ j*4850 ∧ c ≤ j*4850 ∧ DigitsAt u g n j ∧
      RegsPreserved ([.x6,.x11]++CoeffDivision.touched) s u ∧ Frame s u := by
  induction j with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,h,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨v,k,c,hv,hk,hc,cv,rv,mv⟩ := ih (by omega)
    obtain ⟨w,l,d,hw,hl,hd,cw,rw,mw⟩ := extract_digit hg hj hn cv
    obtain ⟨hu,cu,ru,mu⟩ := emit_digit hg hj cw
    refine ⟨_,_,_,(hv.trans hw).trans hu,by omega,by omega,cu,?_,?_⟩
    · intro r hr
      exact (ru r (by cases r <;> simp_all [CoeffDivision.touched,CoeffDivision.changing])).trans
        ((rw r (by cases r <;> simp_all [CoeffDivision.touched,CoeffDivision.changing])).trans (rv r hr))
    · intro q hq1 hq2
      exact (mu q hq1 hq2).trans ((mw q hq1 hq2).trans (mv q hq1 hq2))

theorem decoded {u : MachineState} {g n : ℕ} (hg : g < 35) (h : DigitsAt u g n (grpCoefs 3 g)) :
    CoeffAt u (coefsOf (grpCoefs 3 g) n) := by
  refine ⟨by rw [KeyRoot.digits_len];have := num_coefs hg;omega,?_,?_⟩
  · intro i hi
    rw [KeyRoot.digits_len] at hi
    rw [KeyRoot.digits_get _ _ _ hi]
    exact Nat.mod_lt _ (by decide)
  · intro i hi
    rw [KeyRoot.digits_len] at hi
    rw [KeyRoot.digits_get _ _ _ hi]
    exact h.prev i hi

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffDigits

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffSeed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs)
open S2795 (joinAns)
open S2795.Scheme (seqM)
open KeyRoot (Within seedTag seedQuery seedNode seedWords seed_packet seedCounter counter_bump counter_eq num_calls num_coefs joined_before joined_at)
open VerifyInput (limbAt)
open TopCallees
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def seedBase : Word := 16768856
def hashSrc : Word := 16768760
def hashDst : Word := 16768824
def sp : Word := 16768752

def seedPtr (j : ℕ) := cell seedBase (4*j+2)
def queryPC (g j : ℕ) : Word := if j=grpCalls 3 g then 0x2e28 else 0x2d98

theorem seed_room : room seedBase 55 := by unfold room;decide

theorem seed_addr {i : ℕ} (hi : i < 55) : (cell seedBase i).toNat = 16768856 + 8*i := cell_nat seed_room hi.le

structure Stable (s : MachineState) (seed : Seed) : Prop where
  tree : s.getMem 364552 = 0
  low : s.getMem 339536 = seed.extractLsb' 0 64
  high : s.getMem 339544 = seed.extractLsb' 64 64

structure Regs (s : MachineState) (g j : ℕ) : Prop where
  stack : s.getReg .x2 = sp
  fp : s.getReg .x8 = callerStack
  unit : s.getReg .x13 = 1#64 <<< 57
  size : s.getReg .x14 = BitVec.ofNat 64 (grpLeaves 3 g)
  next : s.getReg .x15 = seedCounter j
  treeAddr : s.getReg .x16 = 364552
  tag : s.getReg .x17 = (3#64 <<< 8) ||| (BitVec.ofNat 64 g <<< 47)
  limit : s.getReg .x6 = seedCounter (grpCalls 3 g)
  buf : s.getReg .x7 = seedPtr j
  seedAddr : s.getReg .x28 = 339968

def SeedBuf (s : MachineState) (ys : List Answer) := ∀ i < 4*ys.length,
  s.getMem (cell seedBase i) = limbAt (joinAns ys) i

structure State (s : MachineState) (seed : Seed) (g j : ℕ) (ys : List Answer) : Prop where
  pc : s.pc = queryPC g j
  env : Stable s seed
  regs : Regs s g j
  seedBuf : SeedBuf s ys

def QueryFrame (s u : MachineState) := ∀ a : Word,
  a.toNat < 16768760 ∨ 16768856 ≤ a.toNat → u.getMem a = s.getMem a

def BufferFrame (s u : MachineState) := ∀ a : Word,
  a.toNat < 16768856 ∨ 16769272 ≤ a.toNat → u.getMem a = s.getMem a

/-- 24 instructions, 24 ordinary cycles. -/
def seedBlockCode : List (BitVec 32) := [
  0x00083503#32, 0x00a51513#32, 0x00f8e5b3#32, 0x00a5e533#32, 0xe50e3583#32,
  0x00950513#32, 0xe58e3603#32, 0xdca43c23#32, 0x02859513#32, 0xdea43023#32,
  0x0185d593#32, 0x02861513#32, 0x00b56533#32, 0xdea43423#32, 0x01865613#32,
  0xdec43823#32, 0xde043c23#32, 0xe0043023#32, 0xe0043423#32, 0xe0043823#32,
  0xdd840513#32, 0x04000593#32, 0xe1840613#32, 0x00000293#32]

shrincs_block seedBlockRun := symRun {noAlias := true} seedBlockCode 0x2d98#64 24

theorem seedBlock_at : CodeAt signImage 0x2d98#64 seedBlockCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def saveAnswerCode : List (BitVec 32) := [
  0xe1843503#32, 0xe2043583#32, 0xe2843603#32, 0xe3043283#32, 0xfea3b823#32,
  0xfeb3bc23#32, 0x00c3b023#32, 0x0053b423#32, 0x00d787b3#32, 0x02038393#32,
  0xf6f31ae3#32]

shrincs_block saveAnswerRun := symRun {noAlias := true} saveAnswerCode 0x2dfc#64 11

theorem saveAnswer_at : CodeAt signImage 0x2dfc#64 saveAnswerCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def sent (s : MachineState) := seedBlockRun.res.toState s

theorem layer_header (x : Word) : ((768#64 ||| x <<< 47)+9#64) = (x<<<47)+777#64 := by
  have w : (x <<< 47).toNat = x.toNat % 2^17 * 2^47 := by
    simpa only [BitVec.zero_or,show (0#64).toNat = 0 by rfl,Nat.zero_add] using
      concatenate 0#64 x 47 17 rfl (by decide)
  rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_add,concatenate _ _ 47 17 rfl (by decide),w]
  apply congrArg (fun n : ℕ => n % 2^64)
  change 768 + x.toNat % 2^17 * 2^47 + 9 = x.toNat % 2^17 * 2^47 + 777
  omega

theorem seed_header (g j : ℕ) :
    ((((3#64 <<< 8) ||| (BitVec.ofNat 64 g <<< 47)) ||| seedCounter j)+9#64) = seedTag g j := by
  have shift :
      ((BitVec.ofNat 64 g <<< 47) ||| seedCounter j) =
        (BitVec.ofNat 64 g ||| (BitVec.ofNat 64 j <<< 10)) <<< 47 := by
    rw [BitVec.shiftLeft_or_distrib,← BitVec.shiftLeft_add]
    rfl
  rw [BitVec.or_assoc,shift,show (3#64 <<< 8) = 768#64 by rfl,layer_header]
  rw [seedTag,shift]

theorem seed_mem {s : MachineState} {seed : Seed} {g j : ℕ} {ys : List Answer}
    (h : State s seed g j ys) (a : Word) :
    (sent s).getMem a = storeBlock s hashSrc (seedWords seed g j) a := by
  simp only [sent,Result.toState,SymState.toState_getMem,seedBlockRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.regs.treeAddr,h.regs.next,h.regs.seedAddr,h.regs.fp,h.regs.tag,
    show ((339968:Word)+18446744073709551184#64) = 339536 by rfl,
    show ((339968:Word)+18446744073709551192#64) = 339544 by rfl,
    h.env.tree,h.env.low,h.env.high,show (0:Word) = 0#64 by rfl,BitVec.zero_shiftLeft,BitVec.or_zero,
    seed_header]
  simp only [storeBlock,seedWords,Levels.words,seedNode,zeroNode,mix40,mix41,
    show (0:Word) = 0#64 by rfl,BitVec.zero_shiftLeft,BitVec.or_zero,BitVec.zero_or,
    BitVec.zero_ushiftRight,BitVec.or_comm]
  rfl

def queryClobber : List Reg := [.x5,.x10,.x11,.x12]

structure Replied (s u : MachineState) (x : Answer) : Prop where
  pc : u.pc = 0x2dfc
  words : u.getMem hashDst = x.extractLsb' 0 64 ∧
    u.getMem (hashDst+8#64) = x.extractLsb' 64 64 ∧
    u.getMem (hashDst+16#64) = x.extractLsb' 128 64 ∧
    u.getMem (hashDst+24#64) = x.extractLsb' 192 64
  regs : RegsPreserved queryClobber s u
  memory : QueryFrame s u

theorem query {s : MachineState} {seed : Seed} {g j : ℕ} {ys : List Answer}
    (hg : g < 35) (hj : j < grpCalls 3 g) (h : State s seed g j ys) :
    Within signImage s (ask (seedQuery seed g j)) 154 (Replied s) := by
  have ho : seedBlockRun.res.obligs s := by
    simp only [Result.obligs,seedBlockRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.regs.treeAddr,h.regs.seedAddr,h.regs.fp]
    decide
  have step : Steps signImage s 24 24 (sent s) :=
    symRun_sound seedBlockRun seedBlock_at s (h.pc.trans (if_neg hj.ne)) ho
  have hr : RegsPreserved queryClobber s (sent s) := SymState.regsPreserved rfl _ _
  have a0 : (sent s).getReg .x10 = hashSrc := by
    simp only [sent,Result.toState,SymState.toState_getReg,seedBlockRun.res,RegFile.get,E.eval,BinOp.eval,h.regs.fp]
    rfl
  have a1 : (sent s).getReg .x11 = 64 := rfl
  have a2 : (sent s).getReg .x12 = hashDst := by
    simp only [sent,Result.toState,SymState.toState_getReg,seedBlockRun.res,RegFile.get,E.eval,BinOp.eval,h.regs.fp]
    rfl
  have a5 : (sent s).getReg .x5 = 0 := rfl
  have valid : hashArgumentsValid (sent s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 a0 a1 a2 (by decide) <;> decide
  have exactQuery : hashInput (sent s) = asQuery (seedQuery seed g j) := by
    rw [read_block (seed_mem h) _ _ a0 a1,seedWords,seed_packet seed hg hj] <;> decide
  have fetched : fetch signImage (sent s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (sent s).pc = 0x2df8 from rfl]
    rfl
  refine (SimRun.steps_then step (SimRun.of_hash fetched a5 valid exactQuery)).conseq (by decide) ?_
  rintro u ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sent s) ans
  rw [a2] at hw
  have after (r : Reg) := writeHash_getReg (sent s) ans r
  refine ⟨⟨(writeHash_pc _ _).trans rfl,hw,fun r rw => (after r).trans (hr r rw),?_⟩,le_rfl⟩
  intro a ha
  rw [writeHash_getMem_ne,seed_mem h,storeBlock]
  · repeat' rw [if_neg (by intro he;subst a;exact absurd ha (by decide))]
  all_goals rw [a2];intro he;subst a;exact absurd ha (by decide)

def seedStore (s : MachineState) (j : ℕ) (x : Answer) (a : Word) :=
  if a = cell seedBase (4*j+3) then x.extractLsb' 192 64 else
  if a = cell seedBase (4*j+2) then x.extractLsb' 128 64 else
  if a = cell seedBase (4*j+1) then x.extractLsb' 64 64 else
  if a = cell seedBase (4*j) then x.extractLsb' 0 64 else s.getMem a

theorem seed_bump (j : ℕ) : seedPtr j + 32#64 = seedPtr (j+1) := by
  rw [seedPtr,seedPtr,cell,cell,add_assoc,show 32#64 = BitVec.ofNat 64 32 from rfl,
    bv_ofNat_add,show 8*(4*j+2)+32 = 8*(4*(j+1)+2) by omega]

theorem seed_lo (j : ℕ) :
    seedPtr j + 18446744073709551600#64 = cell seedBase (4*j) := by
  rw [seedPtr,show (18446744073709551600#64) = 18446744073709551608#64+18446744073709551608#64 by decide,
    ← add_assoc,cell_prev,cell_prev]

def stored (s : MachineState) := saveAnswerRun.res.toState s

theorem seed_store {s : MachineState} {g j : ℕ} {x : Answer} (h : Regs s g j)
    (r : s.getMem hashDst = x.extractLsb' 0 64 ∧
      s.getMem (hashDst+8#64) = x.extractLsb' 64 64 ∧
      s.getMem (hashDst+16#64) = x.extractLsb' 128 64 ∧
      s.getMem (hashDst+24#64) = x.extractLsb' 192 64) (a : Word) :
    (stored s).getMem a = seedStore s j x a := by
  have h1 : seedPtr j + 18446744073709551608#64 = cell seedBase (4*j+1) := cell_prev _ _
  have h3 : seedPtr j + 8#64 = cell seedBase (4*j+3) := cell_next _ _
  have r0 : s.getMem (callerStack+18446744073709551128#64) = x.extractLsb' 0 64 := r.1
  have r1 : s.getMem (callerStack+18446744073709551136#64) = x.extractLsb' 64 64 := r.2.1
  have r2 : s.getMem (callerStack+18446744073709551144#64) = x.extractLsb' 128 64 := r.2.2.1
  have r3 : s.getMem (callerStack+18446744073709551152#64) = x.extractLsb' 192 64 := r.2.2.2
  simp only [stored,Result.toState,SymState.toState_getMem,saveAnswerRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.buf,h.fp,h1,h3,seed_lo,
    show 0#64 = (0:Word) by rfl,add_zero,r0,r1,r2,r3,seedStore]
  rfl

theorem seed_buf {s t : MachineState} {j : ℕ} {ys : List Answer} {x : Answer} (hj : j < 13)
    (hy : ys.length = j) (hb : SeedBuf s ys)
    (h : ∀ a, t.getMem a = seedStore s j x a) : SeedBuf t (ys++[x]) := by
  subst j
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  rw [h,seedStore]
  have ne {u v : ℕ} (hu : u < 55) (hv : v < 55) (he : u ≠ v) :
      cell seedBase u ≠ cell seedBase v := cell_ne seed_room hu.le hv.le he
  by_cases e : i < 4*ys.length
  · rw [joined_before x e,← hb i e]
    repeat' rw [if_neg (ne (by omega) (by omega) (by omega))]
  obtain ⟨k,hk,hki⟩ : ∃ k, k < 4 ∧ i = 4*ys.length+k :=
    ⟨i-4*ys.length,by omega,by omega⟩
  subst i
  rw [joined_at]
  interval_cases k <;> simp only [Nat.add_zero,↓reduceIte]
  all_goals
    repeat' rw [if_neg (ne (by omega) (by omega) (by omega))]

theorem stored_frame {s t : MachineState} {j : ℕ} {x : Answer} (hj : j < 13)
    (h : ∀ a, t.getMem a = seedStore s j x a) : BufferFrame s t := by
  intro a ha
  rw [h,seedStore]
  repeat' rw [if_neg (by intro he;rw [he,seed_addr (by omega)] at ha;omega)]

theorem Stable.move {s u : MachineState} {seed : Seed} (h : Stable s seed)
    (m : ∀ q : Word, q.toNat < 16768760 → u.getMem q = s.getMem q) : Stable u seed :=
  ⟨(m _ (by decide)).trans h.tree,(m _ (by decide)).trans h.low,(m _ (by decide)).trans h.high⟩

theorem Regs.queryKeep {s u : MachineState} {g j : ℕ} (h : Regs s g j)
    (r : RegsPreserved queryClobber s u) : Regs u g j :=
  ⟨(r _ (by decide)).trans h.stack,(r _ (by decide)).trans h.fp,(r _ (by decide)).trans h.unit,
    (r _ (by decide)).trans h.size,(r _ (by decide)).trans h.next,(r _ (by decide)).trans h.treeAddr,
    (r _ (by decide)).trans h.tag,(r _ (by decide)).trans h.limit,(r _ (by decide)).trans h.buf,(r _ (by decide)).trans h.seedAddr⟩

structure SeedSaved (s u : MachineState) (seed : Seed) (g j : ℕ) (ys : List Answer) : Prop where
  run : State u seed g (j+1) ys
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  frame : ∀ q : Word, q.toNat < 16768760 ∨ 16769272 ≤ q.toNat → u.getMem q = s.getMem q

theorem save_answer {s u : MachineState} {seed : Seed} {g j : ℕ} {ys : List Answer} {x : Answer}
    (hg : g < 35) (hj : j < grpCalls 3 g) (hy : ys.length = j)
    (st : State s seed g j ys) (h : Replied s u x) :
    Steps signImage u 11 11 (stored u) ∧ SeedSaved s (stored u) seed g j (ys++[x]) := by
  have rg := st.regs.queryKeep h.regs
  have env := st.env.move (fun q ql => h.memory q (Or.inl ql))
  have buf : SeedBuf u ys := by
    intro i hi
    have il : i < 55 := by have := num_calls hg;omega
    rw [h.memory _ (Or.inr (by rw [seed_addr il];omega))]
    exact st.seedBuf i hi
  have hn := (num_calls hg).2
  have hi := hj.trans_le hn
  have h0 := cell_valid seed_room (i:=4*j) (by omega)
  have h1 : accessValid (seedPtr j + 18446744073709551608#64) 8 = true := by
    rw [seedPtr,cell_prev];exact cell_valid seed_room (by omega)
  have h2 : accessValid (seedPtr j) 8 = true := cell_valid seed_room (by omega)
  have h3 : accessValid (seedPtr j+8#64) 8 = true := by
    rw [seedPtr,cell_next];exact cell_valid seed_room (by omega)
  have ho : saveAnswerRun.res.obligs u := by
    simp only [Result.obligs,saveAnswerRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,rg.buf,rg.fp,
      show 0#64 = (0:Word) by rfl,add_zero,seed_lo,h0,h1,h2,h3]
    decide
  have m := seed_store rg h.words
  have keep := stored_frame hi m
  have changed : RegsPreserved [.x7,.x10,.x11,.x12,.x15,.x5] u (stored u) :=
    SymState.regsPreserved rfl _ _
  refine ⟨symRun_sound saveAnswerRun saveAnswer_at u h.pc ho,⟨⟨?_,env.move (fun q ql => keep q (Or.inl (by omega))),
    ⟨rg.stack,rg.fp,rg.unit,rg.size,?_,rg.treeAddr,rg.tag,rg.limit,?_,rg.seedAddr⟩,seed_buf hi hy buf m⟩,?_,?_⟩⟩
  · simp only [stored,Result.toState,SymState.toState_pc,saveAnswerRun.res,E.eval,
      BinOp.eval,CmpOp.eval,rg.next,rg.unit,rg.limit,counter_bump,bne_iff_ne,ne_eq,counter_eq hn hi,queryPC]
    by_cases e : j+1 = grpCalls 3 g
    · rw [if_neg (not_not.mpr e.symm),if_pos e];rfl
    · rw [if_pos (Ne.symm e),if_neg e];rfl
  · change u.getReg .x15 + u.getReg .x13 = _
    rw [rg.next,rg.unit,counter_bump]
  · change u.getReg .x7 + 32#64 = _
    rw [rg.buf,seed_bump]
  · intro r hr
    exact (changed r (by cases r <;> simp_all [FtsVerify.preserved])).trans
      (h.regs r (by cases r <;> simp_all [FtsVerify.preserved,queryClobber]))
  · intro q ha
    exact (keep q (by omega)).trans (h.memory q (by omega))

def seedProgram (seed : Seed) (g : ℕ) := seqM (fun j => ask (seedQuery seed g j)) (grpCalls 3 g) 0

structure SeedRun (start u : MachineState) (seed : Seed) (g j : ℕ) (ys : List Answer) : Prop where
  state : State u seed g j ys
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = start.getReg r
  frame : ∀ q : Word, q.toNat < 16768760 ∨ 16769272 ≤ q.toNat → u.getMem q = start.getMem q

theorem run_seeds {s : MachineState} {seed : Seed} {g : ℕ}
    (hg : g < 35) (h : State s seed g 0 []) :
    Within signImage s (seedProgram seed g) 2145 (fun u ys =>
      ys.length = grpCalls 3 g ∧ SeedRun s u seed g (grpCalls 3 g) ys) := by
  have hf := Within.series (n:=grpCalls 3 g) (d:=165) (f:=fun j => ask (seedQuery seed g j)) (img:=signImage)
    (fun j ys u => SeedRun s u seed g j ys) (by
      intro j ys v hj hy hv
      refine (query hg hj hv.state).suffix_steps (e:=11) ?_
      intro w x hw
      obtain ⟨ht,ct⟩ := save_answer hg hj hy hv.state hw
      exact ⟨_,_,_,ht,le_rfl,le_rfl,ct.run,
        fun r h => (ct.regs r h).trans (hv.regs r h),
        fun q h => (ct.frame q h).trans (hv.frame q h)⟩) ⟨h,fun _ _ => rfl,fun _ _ => rfl⟩
  exact hf.weaken (by have := (num_calls hg).2;omega) (fun _ _ z => z)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffSeed

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffSeed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs)
open KeyRoot (seedCounter grp_cases num_coefs num_calls)
open TopCallees
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 12 instructions, 15 ordinary cycles. -/
def sizeLeftCode : List (BitVec 32) := [
  0x00351813#32, 0x00fff637#32, 0x17860613#32, 0x01060633#32, 0x00063703#32,
  0x00100693#32, 0xff400613#32, 0x02c58633#32, 0x00c70733#32, 0x00c00613#32,
  0x03969693#32, 0x00c76463#32]

shrincs_block sizeLeftRun := symRun {noAlias := true} sizeLeftCode 0x2d0c#64 12

theorem sizeLeft_at : CodeAt signImage 0x2d0c#64 sizeLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def sizeCapCode : List (BitVec 32) := [
  0x00c00713#32]

shrincs_block sizeCapRun := symRun {noAlias := true} sizeCapCode 0x2d3c#64 1

theorem sizeCap_at : CodeAt signImage 0x2d3c#64 sizeCapCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 22 instructions, 22 ordinary cycles. -/
def seedPushCode : List (BitVec 32) := [
  0xdd010113#32, 0x22113423#32, 0x22813023#32, 0x20913c23#32, 0x21213823#32,
  0x21313423#32, 0x23010413#32, 0x00000793#32, 0x00171613#32, 0x00160613#32,
  0x000588b7#32, 0x64c8b023#32, 0x00851513#32, 0x00059637#32, 0xff060613#32,
  0x01060833#32, 0x02f59593#32, 0x00b568b3#32, 0x03971313#32, 0x00d30333#32,
  0xe4840393#32, 0x00053e37#32]

shrincs_block seedPushRun := symRun {noAlias := true} seedPushCode 0x2d40#64 22

theorem seedPush_at : CodeAt signImage 0x2d40#64 seedPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def remaining (g : ℕ) : Word := BitVec.ofNat 64 (412-12*g)

theorem remain_word {g : ℕ} (h : g < 35) :
    (412:Word)+(BitVec.ofNat 64 g * 18446744073709551604#64) = remaining g := by
  rw [show 18446744073709551604#64 = -(12#64) by rfl,BitVec.mul_neg,BitVec.add_neg_eq_sub,BitVec.toNat_eq]
  have mul : (BitVec.ofNat 64 g * 12#64).toNat = 12*g := by
    rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : g < 2^64),
      show (12#64).toNat = 12 by rfl,Nat.mod_eq_of_lt (by omega : g*12 < 2^64),Nat.mul_comm]
  rw [BitVec.toNat_sub,mul,show (412:Word).toNat = 412 by rfl,remaining,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 412-12*g < 2^64)]
  omega

structure Sized (s u : MachineState) (g : ℕ) : Prop where
  pc : u.pc = 0x2d40
  frame : RegsPreserved [.x12,.x13,.x14,.x16] s u
  size : u.getReg .x14 = BitVec.ofNat 64 (grpLeaves 3 g)
  off : u.getReg .x16 = 24
  unit : u.getReg .x13 = 1#64 <<< 57
  memory : u.mem = s.mem

theorem size_group {s : MachineState} {seed : Seed} {p : Pos} {g : ℕ}
    (h : CoeffInput s seed p g) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 13 ∧ k ≤ 16 ∧ Sized s u g := by
  let v := sizeLeftRun.res.toState s
  have ob : sizeLeftRun.res.obligs s := by
    simp only [Result.obligs,sizeLeftRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.depth]
    decide
  have hv : Steps signImage s 12 15 v := symRun_sound sizeLeftRun sizeLeft_at s h.pc ob
  have hr : v.getReg .x14 = remaining g := by
    simp only [v,Result.toState,SymState.toState_getReg,sizeLeftRun.res,RegFile.get,E.eval,BinOp.eval,
      h.depth,h.group,show (((3:Word) <<< ((3#64).toNat % 64))+16773496#64) = (16773520:Word) by rfl,h.leaves]
    exact remain_word h.groupBound
  have pc : v.pc = if 412-12*g < 12 then 0x2d40 else 0x2d3c := by
    have li : (remaining g).toNat = 412-12*g := by
      rw [remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp only [v,Result.toState,SymState.toState_pc,sizeLeftRun.res,E.eval,CmpOp.eval,BinOp.eval,
      h.depth,h.group,show (((3:Word) <<< ((3#64).toNat % 64))+16773496#64) = (16773520:Word) by rfl,h.leaves,
      remain_word h.groupBound,BitVec.ult_iff_toNat_lt,li]
    rfl
  have rf : RegsPreserved [.x12,.x13,.x14,.x16] s v := SymState.regsPreserved rfl _ _
  by_cases large : 412-12*g < 12
  · refine ⟨v,12,15,hv,by decide,by decide,pc.trans (if_pos large),rf,?_,?_,rfl,rfl⟩
    · rw [hr,remaining,KeyRoot.group_size,min_eq_right large.le]
    · simp only [v,Result.toState,SymState.toState_getReg,sizeLeftRun.res,RegFile.get,E.eval,BinOp.eval,h.depth]
      rfl
  · let w := sizeCapRun.res.toState v
    have hw : Steps signImage v 1 1 w :=
      symRun_sound sizeCapRun sizeCap_at v (pc.trans (if_neg large)) (by trivial)
    have rfw : RegsPreserved [.x14] v w := SymState.regsPreserved rfl _ _
    refine ⟨w,13,16,hv.trans hw,le_rfl,le_rfl,rfl,rf.trans rfw (by decide) (by decide),?_,?_,rfl,rfl⟩
    · rw [KeyRoot.group_size,min_eq_left (by omega)]
      rfl
    · simp only [w,v,Result.toState,SymState.toState_getReg,sizeCapRun.res,sizeLeftRun.res,RegFile.get,E.eval,BinOp.eval,h.depth]
      rfl

def Saved (s u : MachineState) := u.getMem 16769304 = s.getReg .x1 ∧
  u.getMem 16769296 = s.getReg .x8 ∧ u.getMem 16769288 = s.getReg .x9 ∧
  u.getMem 16769280 = s.getReg .x18 ∧ u.getMem 16769272 = s.getReg .x19

theorem Saved.move {s u v : MachineState} (h : Saved s u)
    (m : ∀ q : Word, 16769272 ≤ q.toNat → q.toNat < 16769312 → v.getMem q = u.getMem q) : Saved s v :=
  ⟨(m _ (by decide) (by decide)).trans h.1,(m _ (by decide) (by decide)).trans h.2.1,
    (m _ (by decide) (by decide)).trans h.2.2.1,(m _ (by decide) (by decide)).trans h.2.2.2.1,
    (m _ (by decide) (by decide)).trans h.2.2.2.2⟩

def booted (s : MachineState) := seedPushRun.res.toState s

def pushMem (s : MachineState) (g : ℕ) (q : Word) :=
  if q = 362048 then BitVec.ofNat 64 (grpCoefs 3 g)
  else if q = 16769272 then s.getReg .x19 else if q = 16769280 then s.getReg .x18
  else if q = 16769288 then s.getReg .x9 else if q = 16769296 then s.getReg .x8
  else if q = 16769304 then s.getReg .x1 else s.getMem q

theorem push_memory {s u : MachineState} {g : ℕ} (hg : g < 35) (h : Sized s u g)
    (hsp : u.getReg .x2 = callerStack) (q : Word) : (booted u).getMem q = pushMem u g q := by
  have hc : (BitVec.ofNat 64 (grpLeaves 3 g) <<< (1:ℕ)) + 1#64 = BitVec.ofNat 64 (grpCoefs 3 g) := by
    unfold grpCoefs
    rcases grp_cases hg with z|z <;> rw [z] <;> decide
  simp only [booted,Result.toState,SymState.toState_getMem,seedPushRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    hsp,h.size,show (1#64).toNat % 64 = 1 by rfl,hc,pushMem]
  rfl

structure Booted (s u : MachineState) (seed : Seed) (g : ℕ) : Prop where
  run : State u seed g 0 []
  saved : Saved s u
  frame : CoeffFrame s u
  count : u.getMem 362048 = BitVec.ofNat 64 (grpCoefs 3 g)
  regs : ∀ r ∈ FtsVerify.preserved, r ∉ [.x2,.x8] → u.getReg r = s.getReg r

theorem enter {s : MachineState} {seed : Seed} {p : Pos} {g : ℕ}
    (h : CoeffInput s seed p g) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 35 ∧ k ≤ 38 ∧ Booted s u seed g := by
  obtain ⟨v,n,k,hv,hn,hk,cv⟩ := size_group h
  have hs : v.getReg .x2 = callerStack := (cv.frame _ (by decide)).trans h.stack
  have ho : seedPushRun.res.obligs v := by
    simp only [Result.obligs,seedPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    decide
  have hb : Steps signImage v 22 22 (booted v) := symRun_sound seedPushRun seedPush_at v cv.pc ho
  have hm := push_memory h.groupBound cv hs
  have safe (q : Word) (h0 : q ≠ 362048)
      (h1 : q.toNat < 16769272 ∨ 16769312 ≤ q.toNat) : (booted v).getMem q = s.getMem q := by
    rw [hm,pushMem,if_neg h0]
    repeat' rw [if_neg (by intro e;subst q;exact absurd h1 (by decide))]
    exact congrFun cv.memory q
  have st : Stable (booted v) seed := by
    have eq : s.getMem 364552 = 0 := by
      rw [BitVec.toNat_eq,h.tree,HT.tree_top]
      rfl
    exact ⟨(safe _ (by decide) (by decide)).trans eq,
      (safe _ (by decide) (by decide)).trans h.low,(safe _ (by decide) (by decide)).trans h.high⟩
  have preserve : RegsPreserved [.x2,.x8,.x5,.x6,.x7,.x10,.x11,.x12,.x15,.x16,.x17,.x28] v (booted v) :=
    SymState.regsPreserved rfl _ _
  have d0 : v.getReg .x10 = 3 := (cv.frame _ (by decide)).trans h.depth
  have g0 : v.getReg .x11 = BitVec.ofNat 64 g := (cv.frame _ (by decide)).trans h.group
  have rs : Regs (booted v) g 0 := by
    refine ⟨?_,?_,cv.unit,cv.size,rfl,?_,?_,?_,?_,rfl⟩
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,hs]
      rfl
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,hs]
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,cv.off]
      rfl
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,d0,g0]
      rfl
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,cv.size,cv.unit,seedCounter,grpCalls]
      rcases grp_cases h.groupBound with z|z <;> rw [z] <;> decide
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,hs]
      rfl
  refine ⟨booted v,_,_,hv.trans hb,by omega,by omega,
    ⟨⟨(show (booted v).pc = 0x2d98 by rfl).trans (if_neg (num_calls h.groupBound).1.ne).symm,
      st,rs,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩,?_,?_,?_,?_⟩⟩
  · unfold Saved
    rw [hm,hm,hm,hm,hm]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [pushMem] <;>
      repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
    all_goals exact cv.frame _ (by decide)
  · intro q dh sh
    apply safe q _ (by omega)
    intro eq;subst q;exact absurd dh (by decide)
  · rw [hm,pushMem,if_pos rfl]
  · intro r hr nr
    exact (preserve r (by cases r <;> simp_all [FtsVerify.preserved])).trans
      (cv.frame r (by cases r <;> simp_all [FtsVerify.preserved]))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffSeed

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffSeed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs coefsOf P_F)
open S2795 (joinAns)
open KeyRoot (Within grp_cases num_coefs num_calls joined_bound)
open TopCallees
open VerifyInput (ValueAt limbAt chunk)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 3 instructions, 3 ordinary cycles. -/
def coeffResetCode : List (BitVec 32) := [
  0x00058537#32, 0x64053503#32, 0x1c050263#32]

shrincs_block coeffResetRun := symRun {noAlias := true} coeffResetCode 0x2e28#64 3

theorem coeffReset_at : CodeAt signImage 0x2e28#64 coeffResetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 14 instructions, 14 ordinary cycles. -/
def coeffSetupCode : List (BitVec 32) := [
  0x00000593#32, 0x00571713#32, 0xe3840613#32, 0x00c70633#32, 0x01860613#32,
  0xe3040713#32, 0x08700793#32, 0xfff00893#32, 0x0078d813#32, 0x02089893#32,
  0x0078d893#32, 0x000582b7#32, 0x64828293#32, 0x0280006f#32]

shrincs_block coeffSetupRun := symRun {noAlias := true} coeffSetupCode 0x2e34#64 14

theorem coeffSetup_at : CodeAt signImage 0x2e34#64 coeffSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def coeffPopCode : List (BitVec 32) := [
  0x22813083#32, 0x22013403#32, 0x21813483#32, 0x21013903#32, 0x20813983#32,
  0x23010113#32, 0x00008067#32]

shrincs_block coeffPopRun := symRun {noAlias := true} coeffPopCode 0x2ff4#64 7

theorem coeffPop_at : CodeAt signImage 0x2ff4#64 coeffPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def SetupWrites : List Reg := [.x5,.x10,.x11,.x12,.x14,.x15,.x16,.x17]

theorem setup {u : MachineState} {seed : Seed} {g : ℕ} {ys : List Answer}
    (hg : g < 35) (hy : ys.length = grpCalls 3 g) (h : State u seed g (grpCalls 3 g) ys)
    (cnt : u.getMem 362048 = BitVec.ofNat 64 (grpCoefs 3 g)) :
    ∃ v, Steps signImage u 17 17 v ∧ CoeffDigits.DigitsAt v g (joinAns ys) 0 ∧
      RegsPreserved SetupWrites u v ∧ v.mem = u.mem := by
  let m := coeffResetRun.res.toState u
  let v := coeffSetupRun.res.toState m
  have pc : u.pc = 0x2e28 := h.pc.trans (if_pos rfl)
  have ob : coeffResetRun.res.obligs u := by
    simp only [Result.obligs,coeffResetRun.res,Oblig.all]
  have hm : Steps signImage u 3 3 m := symRun_sound coeffResetRun coeffReset_at u pc ob
  have count : m.getReg .x10 = BitVec.ofNat 64 (grpCoefs 3 g) := cnt
  have hn : u.getMem 362048 ≠ 0#64 := by
    rw [cnt,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (num_coefs hg).2;omega)]
    have := (num_coefs hg).1
    change ¬ grpCoefs 3 g = 0
    omega
  have pc' : m.pc = 0x2e34 := by
    simp only [m,Result.toState,SymState.toState_pc,coeffResetRun.res,E.eval,CmpOp.eval,beq_iff_eq]
    change (if u.getMem 362048 = 0#64 then 0x2ff4 else 0x2e34) = _
    rw [if_neg hn]
  have hv : Steps signImage m 14 14 v := symRun_sound coeffSetupRun coeffSetup_at m pc' (by trivial)
  have before : RegsPreserved [.x10] u m := SymState.regsPreserved rfl _ _
  have after : RegsPreserved [.x5,.x11,.x12,.x14,.x15,.x16,.x17] m v := SymState.regsPreserved rfl _ _
  have ep : v.getReg .x12 = CoeffDivision.ptr (KeyRoot.width g) := by
    have fr : m.getReg .x8 = callerStack := h.regs.fp
    have sz : m.getReg .x14 = BitVec.ofNat 64 (grpLeaves 3 g) := h.regs.size
    simp only [v,Result.toState,SymState.toState_getReg,coeffSetupRun.res,RegFile.get,E.eval,BinOp.eval,
      fr,sz,KeyRoot.width,grpCalls]
    rcases grp_cases hg with e|e <;> rw [e] <;> decide
  have cn : (v.getReg .x10).toNat = grpCoefs 3 g := by
    have e : v.getReg .x10 = BitVec.ofNat 64 (grpCoefs 3 g) := count
    rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (num_coefs hg).2;omega)]
  refine ⟨v,hm.trans hv,⟨⟨⟨⟨rfl,rfl,rfl,h.regs.unit⟩,?_,ep,rfl,cn,rfl⟩,
      fun _ hi => (Nat.not_lt_zero _ hi).elim,?_⟩,?_⟩,before.trans after (by decide) (by decide),rfl⟩
  · have hf : m.getReg .x8 = callerStack := h.regs.fp
    simp only [v,Result.toState,SymState.toState_getReg,coeffSetupRun.res,RegFile.get,E.eval,BinOp.eval,hf]
    rfl
  · rw [pow_zero,Nat.div_one,KeyRoot.width,← hy]
    exact h.seedBuf
  · rw [CoeffDigits.digitPC,if_neg (num_coefs hg).1.ne]
    rfl

def popState (s : MachineState) := coeffPopRun.res.toState s

theorem pop {orig u : MachineState} (h : u.pc = 0x2ff4) (stk : u.getReg .x2 = sp)
    (origsp : orig.getReg .x2 = callerStack) (l : orig.getReg .x1 = 0x2560) (save : Saved orig u)
    (regs : ∀ r ∈ FtsVerify.preserved, r ∉ [.x1,.x2,.x8,.x9,.x18,.x19] → u.getReg r = orig.getReg r)
    (co : List ℕ) (data : LeafHorner.CoeffAt u co) (cnt : u.getMem 362048 = BitVec.ofNat 64 co.length)
    (mem : CoeffFrame orig u) :
    Steps signImage u 7 7 (popState u) ∧ CoeffReturn orig (popState u) co := by
  have ho : coeffPopRun.res.obligs u := by
    simp only [Result.obligs,coeffPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk]
    decide
  have m : (popState u).mem = u.mem := rfl
  have stack : (popState u).getReg .x2 = callerStack := by
    simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,BinOp.eval,stk]
    rfl
  have ra : (popState u).getReg .x1 = orig.getReg .x1 := by
    simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,stk]
    exact save.1
  have pt : (popState u).pc = 0x2560 := by
    change (popState u).getReg .x1 &&& ~~~1#64 = _
    rw [ra,l]
    rfl
  refine ⟨symRun_sound coeffPopRun coeffPop_at u h ho,pt,stack,?_,by rw [MachineState.getMem,m];exact cnt,
    data.keep m,fun a ha hs => (congrFun m a).trans (mem a ha hs)⟩
  intro r hr
  have preserve : RegsPreserved [.x1,.x2,.x8,.x9,.x18,.x19] u (popState u) :=
    SymState.regsPreserved rfl _ _
  by_cases keep : r ∉ [.x1,.x2,.x8,.x9,.x18,.x19]
  · exact (preserve r keep).trans (regs r hr keep)
  cases r <;> simp at keep
  · exact ra
  · exact stack.trans origsp.symm
  · exact (show (popState u).getReg .x8 = u.getMem 16769296 by
        simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,stk];rfl).trans save.2.1
  · exact (show (popState u).getReg .x9 = u.getMem 16769288 by
        simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,stk];rfl).trans save.2.2.1
  · exact (show (popState u).getReg .x18 = u.getMem 16769280 by
        simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,stk];rfl).trans save.2.2.2.1
  · exact (show (popState u).getReg .x19 = u.getMem 16769272 by
        simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,stk];rfl).trans save.2.2.2.2

theorem after_seeds {orig s u : MachineState} {seed : Seed} {p : Pos} {g : ℕ} {ys : List Answer}
    (h : CoeffInput orig seed p g) (b : Booted orig s seed g)
    (hys : ys.length = grpCalls 3 g) (z : SeedRun s u seed g (grpCalls 3 g) ys) :
    ∃ v n k, Steps signImage u n k v ∧ n ≤ 121274 ∧ k ≤ 121274 ∧
      CoeffReturn orig v (coefsOf (grpCoefs 3 g) (joinAns ys)) := by
  have count : u.getMem 362048 = BitVec.ofNat 64 (grpCoefs 3 g) :=
    (z.frame _ (by decide)).trans b.count
  obtain ⟨v,hv,cv,rv,mv⟩ := setup h.groupBound hys z.state count
  have ns : joinAns ys < 2^(64*KeyRoot.width g) := by
    rw [KeyRoot.width,← hys]
    exact joined_bound ys
  obtain ⟨w,n,k,hw,hn,hk,cw,rr,mm⟩ := CoeffDigits.all_digits h.groupBound ns cv _ le_rfl
  have field := CoeffDigits.decoded h.groupBound cw
  have pc := cw.pc.trans (if_pos rfl)
  have ws : w.getReg .x2 = sp := (rr _ (by decide)).trans ((rv _ (by decide)).trans z.state.regs.stack)
  have saved := b.saved.move (v:=w) fun q lo high =>
    (mm q (by omega) (by omega)).trans ((congrFun mv q).trans (z.frame q (by omega)))
  have frame : CoeffFrame orig w := by
    intro a h1 h2
    exact (mm a (by omega) (by omega)).trans ((congrFun mv a).trans ((z.frame a (by omega)).trans (b.frame a h1 h2)))
  have regs (r : Reg) (hr : r ∈ FtsVerify.preserved) (rn : r ∉ [.x1,.x2,.x8,.x9,.x18,.x19]) :
      w.getReg r = orig.getReg r := by
    have touched : r ∉ [.x6,.x11]++CoeffDivision.touched := by
      cases r <;> simp_all [FtsVerify.preserved,CoeffDivision.touched,CoeffDivision.changing]
    have clear : r ∉ SetupWrites := by cases r <;> simp_all [FtsVerify.preserved,SetupWrites]
    exact (rr r touched).trans ((rv r clear).trans ((z.regs r hr).trans
      (b.regs r hr (by cases r <;> simp_all [FtsVerify.preserved]))))
  have endcount : w.getMem 362048 = BitVec.ofNat 64 (coefsOf (grpCoefs 3 g) (joinAns ys)).length := by
    rw [KeyRoot.digits_len,mm _ (by decide) (by decide)]
    exact (congrFun mv _).trans count
  have popped := pop pc ws h.stack h.link saved regs _ field endcount frame
  have := (num_coefs h.groupBound).2
  exact ⟨_,_,_,(hv.trans hw).trans popped.1,by omega,by omega,popped.2⟩

theorem coeff_spec : CoeffSpec := by
  intro s seed p g h
  obtain ⟨u,n,k,hu,hn,hk,b⟩ := enter h
  have seeds := run_seeds h.groupBound b.run
  have prep := Within.prefix_steps hu seeds (e:=38) (by omega) hk
  have done := prep.map (fun ys => coefsOf (grpCoefs 3 g) (joinAns ys))
    (Q:=fun v co => ∃ ys, ys.length = grpCalls 3 g ∧ SeedRun u v seed g (grpCalls 3 g) ys ∧
      co = coefsOf (grpCoefs 3 g) (joinAns ys)) (fun _ ys post => ⟨ys,post.1,post.2,rfl⟩)
  have suffix := done.suffix_steps (e:=121274) (Q:=CoeffReturn s) (by
    rintro v _ ⟨ys,len,cv,rfl⟩
    obtain ⟨w,n,c,hw,hn,hc,cw⟩ := after_seeds h b len cv
    exact ⟨w,n,c,hw,hn,hc,cw⟩)
  have run := suffix.weaken (e:=124000) (by decide) (fun _ _ h => h)
  have ideal : coeffsM seed p 3 g = (fun ys => coefsOf (grpCoefs 3 g) (joinAns ys)) <$> seedProgram seed g := by
    unfold coeffsM seedProgram
    rw [map_eq_bind_pure_comp]
    simp only [KeyRoot.seedQuery,HT.tree_top,Function.comp_def]
  rw [ideal]
  exact run

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.CoeffSeed

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs nGrps htN)
open LeafHorner (CoeffAt)
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure CoeffRoom (fp : Word) : Prop where
  low : 365120 ≤ fp.toNat
  high : fp.toNat ≤ 16773120
  aligned : fp.toNat % 8 = 0

def totalSlot (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16773496#64
def treeSlot (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 364528#64

structure CoeffInput (s : MachineState) (seed : Seed) (p : Pos) (l g : ℕ) (fp : Word) : Prop where
  pc : s.pc = 0x2d0c
  stack : s.getReg .x2 = fp
  room : CoeffRoom fp
  layer : s.getReg .x10 = BitVec.ofNat 64 l
  group : s.getReg .x11 = BitVec.ofNat 64 g
  layerBound : l < 4
  groupBound : g < nGrps l
  leaves : s.getMem (totalSlot l) = BitVec.ofNat 64 (N l)
  tree : (s.getMem (treeSlot l)).toNat = HT.tree p l
  low : s.getMem 339536 = seed.extractLsb' 0 64
  high : s.getMem 339544 = seed.extractLsb' 64 64

def CoeffFrame (s u : MachineState) (fp : Word) : Prop :=
  ∀ q : Word, (q.toNat < 362048 ∨ 362656 ≤ q.toNat) →
    (q.toNat < fp.toNat-560 ∨ fp.toNat ≤ q.toNat) → u.getMem q = s.getMem q

structure CoeffReturn (s u : MachineState) (fp : Word) (co : List ℕ) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = fp
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  count : u.getMem 362048 = BitVec.ofNat 64 co.length
  value : CoeffAt u co
  frame : CoeffFrame s u fp

def CoeffSpec : Prop :=
  ∀ {s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word}, CoeffInput s seed p l g fp →
    Within signImage s (coeffsM seed p l g) 124000 (fun u co => CoeffReturn s u fp co)

theorem leaf_count {l : ℕ} (hl : l < 4) : htN l = N l := by
  interval_cases l <;> decide

theorem leaf_limit {l : ℕ} (hl : l < 4) : N l ≤ 992 := by
  interval_cases l <;> decide

theorem group_math {l g : ℕ} (hl : l < 4) (hg : g < nGrps l) :
    12*g < N l ∧ g < 83 ∧ 0 < grpLeaves l g ∧ grpLeaves l g ≤ 12 ∧
      1 ≤ grpCalls l g ∧ grpCalls l g ≤ 13 ∧ 1 ≤ grpCoefs l g ∧ grpCoefs l g ≤ 25 := by
  have ha := leaf_limit hl
  unfold nGrps at hg
  unfold grpCoefs grpCalls grpLeaves
  rw [leaf_count hl] at *
  omega

theorem stack_slot {fp : Word} (h : CoeffRoom fp) {d : ℕ} (hd : d ≤ 560) :
    (back fp d).toNat = fp.toNat-d := by
  have a := h.low
  have b := h.high
  simp only [back,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem stack_access {fp : Word} (h : CoeffRoom fp) {d : ℕ} (hd : 8 ≤ d) (he : d ≤ 560) (ha : d%8=0) :
    accessValid (back fp d) 8 = true := by
  have a := h.low
  have b := h.high
  have c := h.aligned
  apply accessValid_of_nat <;> rw [stack_slot h he] <;> (try simp only [MEMORY_BYTES]) <;> omega

theorem addr_after {fp : Word} {d k : ℕ} (hd : d ≤ 560) (hk : k ≤ d) :
    back fp d + BitVec.ofNat 64 k = back fp (d-k) := by
  unfold back
  rw [add_assoc,bv_ofNat_add]
  rw [show 2^64-d+k = 2^64-(d-k) by omega]

theorem addr_before {fp : Word} {d k : ℕ} (hd : d+k ≤ 560) :
    back fp d + BitVec.ofNat 64 (2^64-k) = back fp (d+k) := by
  unfold back
  rw [add_assoc,bv_ofNat_add]
  rw [show 2^64 - d + (2^64 - k) = (2^64 - (d+k))+2^64 by omega,BitVec.ofNat_add]
  rw [show BitVec.ofNat 64 (2^64) = (0:Word) by decide,add_zero]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (P_F)
open VerifyInput (limbAt chunk)
open CoeffDivision (Constants touched WordIn run_word)
open KeyRoot.Field (highBit limb_step)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def bufferBase (fp : Word) := back fp 464

theorem buffer_room {fp : Word} (h : CoeffRoom fp) : room (bufferBase fp) 56 := by
  have a := h.low
  have b := h.high
  have c := h.aligned
  unfold room bufferBase
  rw [stack_slot h (by decide : 464 ≤ 560)]
  simp only [MEMORY_BYTES]
  omega

theorem buffer_at {fp : Word} (h : CoeffRoom fp) {i : ℕ} (hi : i ≤ 56) :
    (cell (bufferBase fp) i).toNat = fp.toNat-464+8*i := by
  rw [cell_nat (buffer_room h) hi]
  exact congrArg (fun n : ℕ => n+8*i) (stack_slot h (by decide))

def DivVec (s : MachineState) (base : Word) (n i : ℕ) : Prop :=
  ∀ j, j < i → s.getMem (cell base (j+1)) = limbAt n j

def DivFrame (s u : MachineState) (base : Word) (i : ℕ) : Prop :=
  ∀ q : Word, q.toNat < base.toNat+8 ∨ base.toNat+8*(i+1) ≤ q.toNat → u.getMem q = s.getMem q

structure Divide (s : MachineState) (base : Word) (n i : ℕ) : Prop where
  pc : s.pc = if i=0 then 0x2e6c else 0x2f08
  consts : Constants s
  baseReg : s.getReg .x14 = base
  cursor : s.getReg .x6 = cell base i
  lo : s.getReg .x29 = lo64 (chunk n i % P_F)
  mid : s.getReg .x30 = hi64 (chunk n i % P_F)
  hi : s.getReg .x7 = highBit (chunk n i % P_F)

theorem cell_base {base : Word} {i : ℕ} (h : room base 56) (hi : i ≤ 56) :
    cell base i = base ↔ i = 0 := by
  rw [BitVec.toNat_eq,cell_nat h hi]
  omega

theorem descend {s : MachineState} {base : Word} {n i : ℕ} (hbase : room base 56) (hi : i < 52)
    (h : Divide s base n (i+1)) (hw : s.getMem (cell base (i+1)) = limbAt n i) :
    ∃ u k c, k ≤ 81 ∧ c ≤ 93 ∧ Steps signImage s k c u ∧ Divide u base n i ∧
      RegsPreserved touched s u ∧ ∀ a, u.getMem a =
        if a = cell base (i+1) then limbAt (n/P_F) i else s.getMem a := by
  have w : WordIn s (chunk n (i+1)%P_F) (limbAt n i) :=
    ⟨h.pc.trans (if_neg i.succ_ne_zero),h.consts,by rw [h.cursor];exact cell_valid hbase (by omega),
      by rw [h.cursor,hw],h.lo,h.mid,h.hi⟩
  obtain ⟨u,k,c,hk,hc,hs,hu⟩ := run_word (Nat.mod_lt _ (by decide)) w
  obtain ⟨hq,hr⟩ := limb_step n i
  have h6 : u.getReg .x6 = cell base i := by rw [hu.cursor,h.cursor];exact cell_prev _ _
  have g := hu.regs
  refine ⟨u,k,c,hk,hc,hs,⟨?_,⟨(g _ (by decide)).trans h.consts.radix,
    (g _ (by decide)).trans h.consts.low,(g _ (by decide)).trans h.consts.mid,
    (g _ (by decide)).trans h.consts.shift⟩,(g _ (by decide)).trans h.baseReg,h6,?_,?_,?_⟩,g,?_⟩
  · simp only [hu.pc,h6,h.baseReg,cell_base hbase (by omega : i ≤ 56)]
  · rw [hu.lo,hr]
  · rw [hu.mid,hr]
  · rw [hu.hi,hr]
  · intro a
    rw [hu.mem,h.cursor,hq]

theorem divide {n : ℕ} {base : Word} (hbase : room base 56) (i : ℕ) (hi : i ≤ 52) {s : MachineState}
    (h : Divide s base n i) (hx : DivVec s base n i) :
    ∃ u k c, k ≤ 81*i ∧ c ≤ 93*i ∧ Steps signImage s k c u ∧ Divide u base n 0 ∧
      RegsPreserved touched s u ∧ DivVec u base (n/P_F) i ∧ DivFrame s u base i := by
  induction i generalizing s with
  | zero =>
    exact ⟨s,0,0,le_rfl,le_rfl,.refl _,h,fun _ _ => rfl,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨v,k,c,hk,hc,hv,cv,gv,mv⟩ := descend hbase hi h (hx i (by omega))
    have hm : DivVec v base n i := by
      intro j hj
      rw [mv,if_neg (cell_ne hbase (by omega) (by omega) (by omega)),hx _ (by omega)]
    obtain ⟨u,l,d,hl,hd,hu,cu,gu,xu,mu⟩ := ih (by omega) cv hm
    refine ⟨u,k+l,c+d,by omega,by omega,hv.trans hu,cu,
      gv.trans gu (fun _ p => p) (fun _ p => p),?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact xu _ lt
      · rw [mu _ (Or.inr (by rw [cell_nat hbase (by omega)])),mv,if_pos rfl]
    · intro a ha
      rw [mu a (by omega),mv,if_neg]
      intro he
      rw [he,cell_nat hbase (by omega)] at ha
      omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs nGrps)
open S2795 (joinAns)
open S2795.Scheme (seqM)
open KeyRoot (Within seedNode seedCounter counter_bump counter_eq joined_before joined_at)
open VerifyInput (limbAt)
open CoeffSeed (seedBlockRun seedBlock_at saveAnswerRun saveAnswer_at queryClobber)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def hashSrc (fp : Word) := back fp 552
def hashDst (fp : Word) := back fp 488
def seedSlot (fp : Word) (i : ℕ) := cell (bufferBase fp) (i+1)
def seedPtr (fp : Word) (j : ℕ) := seedSlot fp (4*j+2)
def seedPC (l g j : ℕ) : Word := if j=grpCalls l g then 0x2e28 else 0x2d98

def seedQuery (seed : Seed) (p : Pos) (l g j : ℕ) :=
  HT.block 9 l (HT.tree p l) g j 0 0 (seed.setWidth 129) 0 0

def seedTag (p : Pos) (l g j : ℕ) :=
  Chains.headWord (BitVec.ofNat 64 l) (BitVec.ofNat 64 g) (BitVec.ofNat 64 j)
    (BitVec.ofNat 64 (HT.tree p l)) + 4#64

def seedWords (seed : Seed) (p : Pos) (l g j : ℕ) :=
  Levels.words (seedTag p l g j) 0 (seedNode seed) zeroNode

theorem seed_packet {p : Pos} {l g j : ℕ} (seed : Seed) (hl : l < 4) (hg : g < nGrps l)
    (hj : j < grpCalls l g) : S2795.Wire.packWords 8 (seedWords seed p l g j) = seedQuery seed p l g j := by
  have bounds := group_math hl hg
  have hpos : g < N l := by omega
  have tree := Address.tree_lt p l
  have loc :=  atLeaf_spec p l g hl hpos
  have tagged := head_value (u:=atLeaf p l g) hl (by omega : j < 32)
    (a:=BitVec.ofNat 64 l) (b:=BitVec.ofNat 64 g) (c:=BitVec.ofNat 64 j)
    (d:=BitVec.ofNat 64 (HT.tree p l))
    (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
    (by rw [loc.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
    (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
    (by rw [loc.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  rw [Fast.headerWord,loc.1,loc.2] at tagged
  unfold seedWords seedQuery
  apply pair_block (KeyRoot.seed_value seed) empty_node (by decide)
  rw [seedTag,BitVec.toNat_add,tagged,
    show (4#64).toNat = 4 by rfl,show (0:Word).toNat = 0 by rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

structure SeedEnv (s : MachineState) (seed : Seed) (p : Pos) (l : ℕ) : Prop where
  tree : (s.getMem (treeSlot l)).toNat = HT.tree p l
  low : s.getMem 339536 = seed.extractLsb' 0 64
  high : s.getMem 339544 = seed.extractLsb' 64 64

theorem treeSlot_nat {l : ℕ} (hl : l < 4) : (treeSlot l).toNat = 364528+8*l := by
  unfold treeSlot
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*l < 2^64)]
  change (8*l+364528)%2^64 = _
  omega

structure SeedRegs (s : MachineState) (l g j : ℕ) (fp : Word) : Prop where
  stack : s.getReg .x2 = back fp 560
  frame : s.getReg .x8 = fp
  unit : s.getReg .x13 = 1#64 <<< 57
  size : s.getReg .x14 = BitVec.ofNat 64 (grpLeaves l g)
  next : s.getReg .x15 = seedCounter j
  tree : s.getReg .x16 = treeSlot l
  tag : s.getReg .x17 = ((BitVec.ofNat 64 l <<< 8) ||| (BitVec.ofNat 64 g <<< 47))
  limit : s.getReg .x6 = seedCounter (grpCalls l g)
  buf : s.getReg .x7 = seedPtr fp j
  seed : s.getReg .x28 = 339968

def SeedBuf (s : MachineState) (fp : Word) (ys : List Answer) : Prop :=
  DivVec s (bufferBase fp) (joinAns ys) (4*ys.length)

structure SeedState (s : MachineState) (seed : Seed) (p : Pos) (l g j : ℕ) (fp : Word) (ys : List Answer) : Prop where
  pc : s.pc = seedPC l g j
  env : SeedEnv s seed p l
  regs : SeedRegs s l g j fp
  buf : SeedBuf s fp ys

def Outside (fp q : Word) (lo hi : ℕ) := q.toNat < fp.toNat-lo ∨ fp.toNat-hi ≤ q.toNat

theorem stack_ne {fp q : Word} (h : CoeffRoom fp) {lo hi d : ℕ} (hl : lo ≤ 560)
    (hd : d ≤ lo) (he : hi < d) (hq : Outside fp q lo hi) : q ≠ back fp d := by
  intro eq
  unfold Outside at hq
  rw [eq,stack_slot h (by omega)] at hq
  have := h.low
  omega

theorem hash_slot (fp : Word) (off : ℕ) (ho : off ≤ 552) :
    hashSrc fp + BitVec.ofNat 64 off = back fp (552-off) := addr_after (by decide) ho

theorem answer_slot (fp : Word) (off : ℕ) (ho : off ≤ 488) :
    hashDst fp + BitVec.ofNat 64 off = back fp (488-off) := addr_after (by decide) ho

def sent (s : MachineState) := seedBlockRun.res.toState s

theorem seed_mem {s : MachineState} {seed : Seed} {p : Pos} {l g j : ℕ} {fp : Word} {ys : List Answer}
    (h : SeedState s seed p l g j fp ys) (a : Word) :
    (sent s).getMem a = storeBlock s (hashSrc fp) (seedWords seed p l g j) a := by
  have tr : s.getMem (treeSlot l) = BitVec.ofNat 64 (HT.tree p l) := by
    rw [BitVec.toNat_eq,h.env.tree,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := Address.tree_lt p l;omega)]
  simp only [sent,Result.toState,SymState.toState_getMem,seedBlockRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.regs.tree,h.regs.next,h.regs.seed,h.regs.frame,h.regs.tag,
    show (0#64) = (0:Word) by rfl,
    show ((339968:Word) + 18446744073709551184#64) = 339536 by rfl,
    show ((339968:Word) + 18446744073709551192#64) = 339544 by rfl,
    tr,h.env.low,h.env.high]
  simp only [storeBlock,hashSrc,back,add_assoc,seedWords,seedNode,Levels.words,zeroNode,mix40,mix41,
    seedTag,Chains.headWord,seedCounter,show (0:Word) = 0#64 by rfl,BitVec.zero_shiftLeft,
    BitVec.or_zero,BitVec.zero_or,BitVec.zero_ushiftRight,BitVec.or_comm]
  rfl

structure SeedReplied (s u : MachineState) (fp : Word) (x : Answer) : Prop where
  pc : u.pc = 0x2dfc
  words : u.getMem (hashDst fp) = x.extractLsb' 0 64 ∧
    u.getMem (hashDst fp+8#64) = x.extractLsb' 64 64 ∧
    u.getMem (hashDst fp+16#64) = x.extractLsb' 128 64 ∧
    u.getMem (hashDst fp+24#64) = x.extractLsb' 192 64
  regs : RegsPreserved queryClobber s u
  memory : ∀ q : Word, Outside fp q 552 456 → u.getMem q = s.getMem q

theorem query {s : MachineState} {seed : Seed} {p : Pos} {l g j : ℕ} {fp : Word} {ys : List Answer}
    (hl : l < 4) (hg : g < nGrps l) (hj : j < grpCalls l g) (hr : CoeffRoom fp)
    (h : SeedState s seed p l g j fp ys) :
    Within signImage s (ask (seedQuery seed p l g j)) 154 (fun u x => SeedReplied s u fp x) := by
  have ho : seedBlockRun.res.obligs s := by
    simp only [Result.obligs,seedBlockRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      h.regs.tree,h.regs.seed,h.regs.frame,show (0#64) = (0:Word) by rfl,add_zero]
    have tree : accessValid (treeSlot l) 8 = true := by interval_cases l <;> decide
    exact ⟨stack_access hr (d:=496) (by decide) (by decide) (by decide),
      stack_access hr (d:=504) (by decide) (by decide) (by decide),
      stack_access hr (d:=512) (by decide) (by decide) (by decide),
      stack_access hr (d:=520) (by decide) (by decide) (by decide),
      stack_access hr (d:=528) (by decide) (by decide) (by decide),
      stack_access hr (d:=536) (by decide) (by decide) (by decide),
      stack_access hr (d:=544) (by decide) (by decide) (by decide),
      stack_access hr (d:=552) (by decide) (by decide) (by decide),by decide,by decide,tree⟩
  have step : Steps signImage s 24 24 (sent s) :=
    symRun_sound seedBlockRun seedBlock_at s (h.pc.trans (if_neg hj.ne)) ho
  have rg : RegsPreserved queryClobber s (sent s) := SymState.regsPreserved rfl _ _
  have a0 : (sent s).getReg .x10 = hashSrc fp := by
    simp only [sent,Result.toState,SymState.toState_getReg,seedBlockRun.res,RegFile.get,E.eval,BinOp.eval,h.regs.frame]
    rfl
  have a1 : (sent s).getReg .x11 = 64 := rfl
  have a2 : (sent s).getReg .x12 = hashDst fp := by
    simp only [sent,Result.toState,SymState.toState_getReg,seedBlockRun.res,RegFile.get,E.eval,BinOp.eval,h.regs.frame]
    rfl
  have a5 : (sent s).getReg .x5 = 0 := rfl
  have src := stack_slot hr (by decide : 552 ≤ 560)
  have dst := stack_slot hr (by decide : 488 ≤ 560)
  have low := hr.low
  have high := hr.high
  have align := hr.aligned
  have aa : (hashSrc fp).toNat % 8 = 0 := by rw [hashSrc,src];omega
  have bb : (hashDst fp).toNat % 8 = 0 := by rw [hashDst,dst];omega
  have valid : hashArgumentsValid (sent s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 a0 a1 a2 (by decide) aa _ bb _
    · rw [hashSrc,src];simp only [MEMORY_BYTES];omega
    · rw [hashDst,dst];simp only [MEMORY_BYTES];omega
  have exactQuery : hashInput (sent s) = asQuery (seedQuery seed p l g j) := by
    rw [read_block (seed_mem h) aa (by rw [hashSrc,src];omega) a0 a1,seed_packet seed hl hg hj]
  have fetched : fetch signImage (sent s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (sent s).pc = 0x2df8 from rfl]
    rfl
  refine (SimRun.steps_then step (SimRun.of_hash fetched a5 valid exactQuery)).conseq (by decide) ?_
  rintro u ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sent s) ans
  rw [a2] at hw
  have after (r : Reg) := writeHash_getReg (sent s) ans r
  refine ⟨⟨(writeHash_pc _ _).trans rfl,hw,fun r rw => (after r).trans (rg r rw),?_⟩,le_rfl⟩
  intro a ha
  have hs (d : ℕ) (hd : d ≤ 56) : a ≠ hashSrc fp + BitVec.ofNat 64 d := by
    rw [hash_slot fp d (by omega)]
    exact stack_ne hr (by decide) (by omega) (by omega) ha
  have ha0 : a ≠ hashSrc fp := stack_ne hr (by decide) (by decide) (by decide) ha
  have he (d : ℕ) (hd : d ≤ 24) : a ≠ hashDst fp + BitVec.ofNat 64 d := by
    rw [answer_slot fp d (by omega)]
    exact stack_ne hr (by decide) (by omega) (by omega) ha
  have he0 : a ≠ hashDst fp := stack_ne hr (by decide) (by decide) (by decide) ha
  rw [writeHash_getMem_ne _ _ _ (by rw [a2];exact he0)
    (by rw [a2];exact he 8 (by decide)) (by rw [a2];exact he 16 (by decide))
    (by rw [a2];exact he 24 (by decide)),seed_mem h,storeBlock]
  rw [if_neg (hs 56 (by decide)),if_neg (hs 48 (by decide)),if_neg (hs 40 (by decide)),
    if_neg (hs 32 (by decide)),if_neg (hs 24 (by decide)),if_neg (hs 16 (by decide)),
    if_neg (hs 8 (by decide)),if_neg (hs 0 (by decide))]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs nGrps)
open S2795 (joinAns)
open S2795.Scheme (seqM)
open KeyRoot (Within seedCounter counter_bump counter_eq joined_before joined_at)
open VerifyInput (limbAt)
open CoeffSeed (saveAnswerRun saveAnswer_at queryClobber)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem seed_slot_nat {fp : Word} (h : CoeffRoom fp) {i : ℕ} (hi : i < 55) :
    (seedSlot fp i).toNat = fp.toNat-456+8*i := by
  rw [seedSlot,buffer_at h (by omega)]
  have := h.low
  omega

theorem seed_slot_valid {fp : Word} (h : CoeffRoom fp) {i : ℕ} (hi : i < 55) :
    accessValid (seedSlot fp i) 8 = true :=
  cell_valid (buffer_room h) (by omega)

theorem seed_lo (fp : Word) (j : ℕ) :
    seedPtr fp j + 18446744073709551600#64 = seedSlot fp (4*j) := by
  unfold seedPtr seedSlot
  rw [show (18446744073709551600#64) = 18446744073709551608#64+18446744073709551608#64 by decide,
    ← add_assoc,cell_prev,cell_prev]

theorem seed_bump (fp : Word) (j : ℕ) : seedPtr fp j+32#64 = seedPtr fp (j+1) := by
  unfold seedPtr seedSlot cell
  rw [add_assoc,show 32#64 = BitVec.ofNat 64 32 from rfl,bv_ofNat_add,
    show 8*(4*j+2+1)+32 = 8*(4*(j+1)+2+1) by omega]

def seedStore (s : MachineState) (fp : Word) (j : ℕ) (x : Answer) (a : Word) :=
  if a = seedSlot fp (4*j+3) then x.extractLsb' 192 64 else
  if a = seedSlot fp (4*j+2) then x.extractLsb' 128 64 else
  if a = seedSlot fp (4*j+1) then x.extractLsb' 64 64 else
  if a = seedSlot fp (4*j) then x.extractLsb' 0 64 else s.getMem a

def stored (s : MachineState) := saveAnswerRun.res.toState s

theorem seed_store {s : MachineState} {l g j : ℕ} {fp : Word} {x : Answer} (h : SeedRegs s l g j fp)
    (r : s.getMem (hashDst fp) = x.extractLsb' 0 64 ∧
      s.getMem (hashDst fp+8#64) = x.extractLsb' 64 64 ∧
      s.getMem (hashDst fp+16#64) = x.extractLsb' 128 64 ∧
      s.getMem (hashDst fp+24#64) = x.extractLsb' 192 64) (a : Word) :
    (stored s).getMem a = seedStore s fp j x a := by
  have h1 : seedPtr fp j + 18446744073709551608#64 = seedSlot fp (4*j+1) := cell_prev _ _
  have h3 : seedPtr fp j + 8#64 = seedSlot fp (4*j+3) := cell_next _ _
  have r0 : s.getMem (fp+18446744073709551128#64) = x.extractLsb' 0 64 := r.1
  have r1 : s.getMem (fp+18446744073709551136#64) = x.extractLsb' 64 64 := by
    have eq : hashDst fp+8#64 = fp+18446744073709551136#64 := answer_slot fp 8 (by decide)
    rw [← eq];exact r.2.1
  have r2 : s.getMem (fp+18446744073709551144#64) = x.extractLsb' 128 64 := by
    have eq : hashDst fp+16#64 = fp+18446744073709551144#64 := answer_slot fp 16 (by decide)
    rw [← eq];exact r.2.2.1
  have r3 : s.getMem (fp+18446744073709551152#64) = x.extractLsb' 192 64 := by
    have eq : hashDst fp+24#64 = fp+18446744073709551152#64 := answer_slot fp 24 (by decide)
    rw [← eq];exact r.2.2.2
  simp only [stored,Result.toState,SymState.toState_getMem,saveAnswerRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.buf,h.frame,h1,h3,seed_lo,
    show 0#64 = (0:Word) by rfl,add_zero,r0,r1,r2,r3,seedStore]
  rfl

theorem seed_buf {s t : MachineState} {fp : Word} {j : ℕ} {ys : List Answer} {x : Answer} (hfp : CoeffRoom fp)
    (hj : j < 13) (hy : ys.length = j) (hb : SeedBuf s fp ys)
    (h : ∀ q, t.getMem q = seedStore s fp j x q) : SeedBuf t fp (ys++[x]) := by
  subst j
  intro i hi
  change t.getMem (seedSlot fp i) = _
  rw [List.length_append,List.length_singleton] at hi
  rw [h,seedStore]
  have ne {u v : ℕ} (hu : u < 55) (hv : v < 55) (he : u ≠ v) :
      seedSlot fp u ≠ seedSlot fp v := cell_ne (buffer_room hfp) (by omega) (by omega) (by omega)
  by_cases e : i < 4*ys.length
  · rw [joined_before x e,← hb i e]
    repeat' rw [if_neg (ne (by omega) (by omega) (by omega))]
    rfl
  obtain ⟨k,hk,hki⟩ : ∃ k, k < 4 ∧ i = 4*ys.length+k :=
    ⟨i-4*ys.length,by omega,by omega⟩
  subst i
  rw [joined_at]
  interval_cases k <;> simp only [Nat.add_zero,↓reduceIte]
  all_goals
    repeat' rw [if_neg (ne (by omega) (by omega) (by omega))]

theorem stored_frame {s t : MachineState} {fp : Word} {j : ℕ} {x : Answer} (hfp : CoeffRoom fp)
    (hj : j < 13) (h : ∀ q, t.getMem q = seedStore s fp j x q) :
    ∀ q : Word, Outside fp q 456 40 → t.getMem q = s.getMem q := by
  intro a ha
  unfold Outside at ha
  have low := hfp.low
  rw [h,seedStore]
  repeat' rw [if_neg (by intro he;rw [he,seed_slot_nat hfp (by omega)] at ha;omega)]

theorem SeedEnv.move {s u : MachineState} {seed : Seed} {p : Pos} {l : ℕ} {fp : Word}
    (h : SeedEnv s seed p l) (hr : CoeffRoom fp) (hl : l < 4)
    (m : ∀ q : Word, q.toNat < fp.toNat-552 → u.getMem q = s.getMem q) : SeedEnv u seed p l := by
  have low := hr.low
  refine ⟨?_,?_,?_⟩
  · rw [m _ (by rw [treeSlot_nat hl];omega)]
    exact h.tree
  · rw [m _ (by change 339536 < _;omega)]
    exact h.low
  · rw [m _ (by change 339544 < _;omega)]
    exact h.high

theorem SeedRegs.queryKeep {s u : MachineState} {l g j : ℕ} {fp : Word} (h : SeedRegs s l g j fp)
    (r : RegsPreserved queryClobber s u) : SeedRegs u l g j fp :=
  ⟨(r _ (by decide)).trans h.stack,(r _ (by decide)).trans h.frame,(r _ (by decide)).trans h.unit,
    (r _ (by decide)).trans h.size,(r _ (by decide)).trans h.next,(r _ (by decide)).trans h.tree,
    (r _ (by decide)).trans h.tag,(r _ (by decide)).trans h.limit,(r _ (by decide)).trans h.buf,(r _ (by decide)).trans h.seed⟩

structure SeedRun (start u : MachineState) (seed : Seed) (p : Pos) (l g j : ℕ) (fp : Word) (ys : List Answer) : Prop where
  state : SeedState u seed p l g j fp ys
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = start.getReg r
  frame : ∀ q : Word, Outside fp q 552 40 → u.getMem q = start.getMem q

theorem save_answer {s u : MachineState} {seed : Seed} {p : Pos} {l g j : ℕ} {fp : Word}
    {ys : List Answer} {x : Answer} (hr : CoeffRoom fp) (hl : l < 4) (hg : g < nGrps l)
    (hj : j < grpCalls l g) (hy : ys.length = j)
    (st : SeedState s seed p l g j fp ys) (h : SeedReplied s u fp x) :
    Steps signImage u 11 11 (stored u) ∧ SeedRun s (stored u) seed p l g (j+1) fp (ys++[x]) := by
  have rg := st.regs.queryKeep h.regs
  have env := st.env.move hr hl (fun q ql => h.memory q (Or.inl ql))
  have hn : grpCalls l g ≤ 13 := (group_math hl hg).2.2.2.2.2.1
  have hi := hj.trans_le hn
  have buf : SeedBuf u fp ys := by
    intro i il
    change u.getMem (seedSlot fp i) = _
    rw [h.memory _ (Or.inr (by rw [seed_slot_nat hr (by omega)];omega))]
    exact st.buf i il
  have h0 := seed_slot_valid hr (i:=4*j) (by omega)
  have h1 : accessValid (seedPtr fp j + 18446744073709551608#64) 8 = true := by
    rw [seedPtr,seedSlot,cell_prev]
    exact cell_valid (buffer_room hr) (by omega)
  have h2 : accessValid (seedPtr fp j) 8 = true := seed_slot_valid hr (by omega)
  have h3 : accessValid (seedPtr fp j+8#64) 8 = true := by
    rw [seedPtr,seedSlot,cell_next]
    exact cell_valid (buffer_room hr) (by omega)
  have ho : saveAnswerRun.res.obligs u := by
    simp only [Result.obligs,saveAnswerRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,rg.buf,rg.frame,
      show 0#64 = (0:Word) by rfl,add_zero,seed_lo]
    exact ⟨h3,h2,h1,h0,stack_access hr (d:=464) (by decide) (by decide) (by decide),
      stack_access hr (d:=472) (by decide) (by decide) (by decide),
      stack_access hr (d:=480) (by decide) (by decide) (by decide),
      stack_access hr (d:=488) (by decide) (by decide) (by decide)⟩
  have m := seed_store rg h.words
  have keep := stored_frame hr hi m
  have changed : RegsPreserved [.x7,.x10,.x11,.x12,.x15,.x5] u (stored u) :=
    SymState.regsPreserved rfl _ _
  refine ⟨symRun_sound saveAnswerRun saveAnswer_at u h.pc ho,
    ⟨⟨?_,env.move hr hl (fun q ql => keep q (Or.inl (by omega))),
      ⟨rg.stack,rg.frame,rg.unit,rg.size,?_,rg.tree,rg.tag,rg.limit,?_,rg.seed⟩,seed_buf hr hi hy buf m⟩,?_,?_⟩⟩
  · simp only [stored,Result.toState,SymState.toState_pc,saveAnswerRun.res,E.eval,
      BinOp.eval,CmpOp.eval,rg.next,rg.unit,rg.limit,counter_bump,bne_iff_ne,ne_eq,counter_eq hn hi,seedPC]
    by_cases e : j+1 = grpCalls l g
    · rw [if_neg (not_not.mpr e.symm),if_pos e];rfl
    · rw [if_pos (Ne.symm e),if_neg e];rfl
  · change u.getReg .x15 + u.getReg .x13 = _
    rw [rg.next,rg.unit,counter_bump]
  · change u.getReg .x7 + 32#64 = _
    rw [rg.buf,seed_bump]
  · intro r rr
    exact (changed r (by cases r <;> simp_all [FtsVerify.preserved])).trans
      (h.regs r (by cases r <;> simp_all [FtsVerify.preserved,queryClobber]))
  · intro q hq
    unfold Outside at hq
    exact (keep q (by unfold Outside;omega)).trans (h.memory q (by unfold Outside;omega))

def seedProgram (seed : Seed) (p : Pos) (l g : ℕ) :=
  seqM (fun j => ask (seedQuery seed p l g j)) (grpCalls l g) 0

theorem run_seeds {s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word}
    (hl : l < 4) (hg : g < nGrps l) (hr : CoeffRoom fp) (h : SeedState s seed p l g 0 fp []) :
    Within signImage s (seedProgram seed p l g) 2145 (fun u ys =>
      ys.length = grpCalls l g ∧ SeedRun s u seed p l g (grpCalls l g) fp ys) := by
  have sim := Within.series (n:=grpCalls l g) (d:=165) (f:=fun j => ask (seedQuery seed p l g j)) (img:=signImage)
    (fun j ys u => SeedRun s u seed p l g j fp ys) (by
      intro j ys v hj hy hv
      refine (query hl hg hj hr hv.state).suffix_steps (e:=11) ?_
      intro w x hw
      obtain ⟨ht,ct⟩ := save_answer hr hl hg hj hy hv.state hw
      exact ⟨_,_,_,ht,le_rfl,le_rfl,ct.state,
        fun r h => (ct.regs r h).trans (hv.regs r h),
        fun q h => (ct.frame q h).trans (hv.frame q h)⟩) ⟨h,fun _ _ => rfl,fun _ _ => rfl⟩
  exact sim.weaken (by have := (group_math hl hg).2.2.2.2.2.1;omega) (fun _ _ z => z)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs nGrps coefsOf P_F)
open VerifyInput (ValueAt limbAt chunk)
open LeafHorner (coeffPtr coeff_addr coeff_mid coeff_high CoeffAt)
open KeyRoot.Field (highBit)
open CoeffDigits (coeffOuterRun coeffOuter_at coeffRoundRun coeffRound_at coeff_target
  emitted storeDigit keep_before stored_value)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def digitWidth (l g : ℕ) := 4*grpCalls l g

theorem width_le {l g : ℕ} (hl : l < 4) (hg : g < nGrps l) : 0 < digitWidth l g ∧ digitWidth l g ≤ 52 := by
  have := group_math hl hg
  unfold digitWidth
  omega

theorem num_coefs {l g : ℕ} (hl : l < 4) (hg : g < nGrps l) : 0 < grpCoefs l g ∧ grpCoefs l g ≤ 25 := by
  have := group_math hl hg
  omega

def DigitFrame (s u : MachineState) (fp : Word) :=
  ∀ a : Word, (a.toNat < 362056 ∨ 362656 ≤ a.toNat) →
    Outside fp a 456 40 → u.getMem a = s.getMem a

def digitPC (l g j : ℕ) : Word := if j=grpCoefs l g then 0x2ff4 else 0x2e90

structure DigitRegs (s : MachineState) (l g j : ℕ) (fp : Word) : Prop where
  consts : CoeffDivision.Constants s
  base : s.getReg .x14 = bufferBase fp
  endAt : s.getReg .x12 = cell (bufferBase fp) (digitWidth l g)
  target : s.getReg .x5 = 362056
  count : (s.getReg .x10).toNat = grpCoefs l g
  next : s.getReg .x11 = BitVec.ofNat 64 j

structure BufferState (s : MachineState) (l g n j : ℕ) (fp : Word) : Prop where
  regs : DigitRegs s l g j fp
  prev : ∀ i, i < j → ValueAt s (coeffPtr i) (n/P_F^i%P_F)
  vec : DivVec s (bufferBase fp) (n/P_F^j) (digitWidth l g)

structure DigitsAt (s : MachineState) (l g n j : ℕ) (fp : Word) : Prop extends BufferState s l g n j fp where
  pc : s.pc = digitPC l g j

structure DigitReady (s : MachineState) (l g n j : ℕ) (fp : Word) : Prop where

  regs : DigitRegs s l g j fp
  prev : ∀ i, i < j → ValueAt s (coeffPtr i) (n/P_F^i%P_F)
  vec : DivVec s (bufferBase fp) (n/P_F^(j+1)) (digitWidth l g)
  pc : s.pc = 0x2e6c
  lo : s.getReg .x29 = lo64 (n/P_F^j%P_F)
  mid : s.getReg .x30 = hi64 (n/P_F^j%P_F)
  hi : s.getReg .x7 = highBit (n/P_F^j%P_F)

theorem extract_digit {s : MachineState} {l g j n : ℕ} {fp : Word}
    (hl : l < 4) (hg : g < nGrps l) (hfp : CoeffRoom fp) (hj : j < grpCoefs l g) (hn : n < 2^(64*digitWidth l g))
    (h : DigitsAt s l g n j fp) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ 4841 ∧ c ≤ 4841 ∧ DigitReady u l g n j fp ∧
      RegsPreserved CoeffDivision.touched s u ∧ DigitFrame s u fp := by
  let v := coeffRoundRun.res.toState s
  have hv : Steps signImage s 5 5 v :=
    symRun_sound coeffRoundRun coeffRound_at s (h.pc.trans (if_neg hj.ne)) (by trivial)
  have hw := width_le hl hg
  have he : chunk (n/P_F^j) (digitWidth l g) % P_F = 0 := by
    rw [chunk,Nat.div_eq_of_lt ((Nat.div_le_self _ _).trans_lt hn),Nat.zero_mod]
  have hr := h.regs
  have hz := hr.consts
  have start : Divide v (bufferBase fp) (n/P_F^j) (digitWidth l g) :=
    ⟨by rw [if_neg hw.1.ne'];rfl,⟨hz.radix,hz.low,hz.mid,hz.shift⟩,hr.base,hr.endAt,
      by rw [he];rfl,by rw [he];rfl,by rw [he];rfl⟩
  obtain ⟨u,k,c,hk,hc,hu,cu,gu,xu,mu⟩ := divide (buffer_room hfp) _ hw.2 start h.vec
  have low := hfp.low
  have bn : (bufferBase fp).toNat = fp.toNat-464 := stack_slot hfp (by decide)
  have hh : ∀ a : Word, a.toNat < 362656 → u.getMem a = s.getMem a :=
    fun a ha => mu a (Or.inl (by omega))
  refine ⟨u,_,_,hv.trans hu,by omega,by omega,
    ⟨⟨cu.consts,cu.baseReg,(gu _ (by decide)).trans hr.endAt,(gu _ (by decide)).trans hr.target,
      ?_,(gu _ (by decide)).trans hr.next⟩,?_,?_,cu.pc.trans (if_pos rfl),?_,?_,?_⟩,?_,?_⟩
  · rw [gu _ (by decide)];exact hr.count
  · intro i hi
    have hb := (hi.trans hj).trans_le (num_coefs hl hg).2
    have z := h.prev i hi
    exact ⟨(hh _ (by rw [coeff_addr hb];omega)).trans z.low,
      (hh _ (by rw [coeff_mid hb];omega)).trans z.mid,
      by rw [hh _ (by rw [coeff_high hb];omega),z.high]⟩
  · rw [pow_succ,← Nat.div_div_eq_div_mul];exact xu
  · simpa [chunk] using cu.lo
  · simpa [chunk] using cu.mid
  · simpa [chunk] using cu.hi
  · have cr : RegsPreserved [.x6,.x7,.x29,.x30] s v := SymState.regsPreserved rfl _ _
    exact cr.trans gu (by decide) (by decide)
  · intro q _ hq
    unfold Outside at hq
    exact mu q (by have := hw.2;omega)


theorem store_digit {s : MachineState} {l g j n : ℕ} {fp : Word}
    (hj : j < 25) (h : DigitReady s l g n j fp) (a : Word) :
    (emitted s).getMem a = storeDigit s j (n/P_F^j%P_F) a := by
  simp only [emitted,Result.toState,SymState.toState_getMem,coeffOuterRun.res,memEval,
    Addr.eval,E.eval,BinOp.eval,h.regs.target,h.regs.next,h.lo,h.mid,h.hi,storeDigit,
    show 0#64 = (0:Word) by rfl,add_zero]
  rw [← coeff_target hj];rfl

theorem emit_digit {s : MachineState} {l g j n : ℕ} {fp : Word}
    (hl : l < 4) (hg : g < nGrps l) (hfp : CoeffRoom fp) (hj : j < grpCoefs l g)
    (h : DigitReady s l g n j fp) :
    Steps signImage s 9 9 (emitted s) ∧ DigitsAt (emitted s) l g n (j+1) fp ∧
      RegsPreserved [.x6,.x11,.x28] s (emitted s) ∧ DigitFrame s (emitted s) fp := by
  have hb := hj.trans_le (num_coefs hl hg).2
  have h0 : accessValid (coeffPtr j) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_addr hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have h1 : accessValid (coeffPtr j+8#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_mid hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have h2 : accessValid (coeffPtr j+16#64) 8 = true := by
    apply accessValid_of_nat <;> rw [coeff_high hb] <;> (try unfold MEMORY_BYTES) <;> omega
  have ho : coeffOuterRun.res.obligs s := by
    simp only [Result.obligs,coeffOuterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.regs.target,h.regs.next,show 0#64 = (0:Word) by rfl,add_zero]
    rw [← coeff_target hb] at h0 h1 h2
    exact ⟨h2,h1,h0⟩
  have hs := store_digit hb h
  have keep := keep_before hb hs
  have he : s.getReg .x11 + 1#64 = BitVec.ofNat 64 (j+1) := by
    rw [h.regs.next];exact bv_ofNat_add _ _
  have hr := h.regs
  have hc := hr.consts
  refine ⟨symRun_sound coeffOuterRun coeffOuter_at s h.pc ho,
    ⟨⟨⟨⟨hc.radix,hc.low,hc.mid,hc.shift⟩,hr.base,hr.endAt,hr.target,hr.count,he⟩,?_,?_⟩,?_⟩,SymState.regsPreserved rfl _ _,?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · have ha := lt.trans hb
      have p := h.prev i lt
      exact ⟨(keep _ (by rw [coeff_addr ha];omega)).trans p.low,
        (keep _ (by rw [coeff_mid ha];omega)).trans p.mid,
        by rw [keep _ (by rw [coeff_high ha];omega),p.high]⟩
    · exact stored_value hb (Nat.mod_lt _ (by decide)) hs
  · intro i hi
    have := (width_le hl hg).2
    have address := buffer_at hfp (by omega : i+1 ≤ 56)
    have low := hfp.low
    rw [keep _ (by omega),h.vec i hi]
  · have eq : BitVec.ofNat 64 (j+1) = s.getReg .x10 ↔ j+1 = grpCoefs l g := by
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),hr.count]
    simp only [emitted,Result.toState,SymState.toState_pc,coeffOuterRun.res,E.eval,
      BinOp.eval,CmpOp.eval,beq_iff_eq,he,eq,digitPC]
    rfl
  · intro q hq _
    exact keep q (by omega)

theorem all_digits {s : MachineState} {l g n : ℕ} {fp : Word}
    (hl : l < 4) (hg : g < nGrps l) (hfp : CoeffRoom fp) (hn : n < 2^(64*digitWidth l g))
    (h : DigitsAt s l g n 0 fp) (j : ℕ) (hj : j ≤ grpCoefs l g) :
    ∃ u k c, Steps signImage s k c u ∧ k ≤ j*4850 ∧ c ≤ j*4850 ∧ DigitsAt u l g n j fp ∧
      RegsPreserved ([.x6,.x11]++CoeffDivision.touched) s u ∧ DigitFrame s u fp := by
  induction j with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,h,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨v,k,c,hv,hk,hc,cv,rv,mv⟩ := ih (by omega)
    obtain ⟨w,m,d,hw,hm,hd,cw,rw,mw⟩ := extract_digit hl hg hfp hj hn cv
    obtain ⟨hu,cu,ru,mu⟩ := emit_digit hl hg hfp hj cw
    refine ⟨_,_,_,(hv.trans hw).trans hu,by omega,by omega,cu,?_,?_⟩
    · intro r hr
      exact (ru r (by cases r <;> simp_all [CoeffDivision.touched,CoeffDivision.changing])).trans
        ((rw r (by cases r <;> simp_all [CoeffDivision.touched,CoeffDivision.changing])).trans (rv r hr))
    · intro q hq1 hq2
      exact (mu q hq1 hq2).trans ((mw q hq1 hq2).trans (mv q hq1 hq2))

theorem decoded {u : MachineState} {l g n : ℕ} {fp : Word} (hl : l < 4) (hg : g < nGrps l) (h : DigitsAt u l g n (grpCoefs l g) fp) :
    CoeffAt u (coefsOf (grpCoefs l g) n) := by
  refine ⟨by rw [KeyRoot.digits_len];have := num_coefs hl hg;omega,?_,?_⟩
  · intro i hi
    rw [KeyRoot.digits_len] at hi
    rw [KeyRoot.digits_get _ _ _ hi]
    exact Nat.mod_lt _ (by decide)
  · intro i hi
    rw [KeyRoot.digits_len] at hi
    rw [KeyRoot.digits_get _ _ _ hi]
    exact h.prev i hi

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs nGrps)
open KeyRoot (seedCounter counter_bump)
open CoeffSeed (sizeLeftRun sizeLeft_at sizeCapRun sizeCap_at seedPushRun seedPush_at)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem layer_shift {l : ℕ} (hl : l < 4) : BitVec.ofNat 64 l <<< (3:ℕ) = BitVec.ofNat 64 (8*l) := by
  interval_cases l <;> decide

def remaining (l g : ℕ) : Word := BitVec.ofNat 64 (N l-12*g)

theorem remain_word {l g : ℕ} (hl : l < 4) (hg : g < nGrps l) :
    BitVec.ofNat 64 (N l)+(BitVec.ofNat 64 g * 18446744073709551604#64) = remaining l g := by
  have bound := group_math hl hg
  have leafn := leaf_limit hl
  rw [show 18446744073709551604#64 = -(12#64) by rfl,BitVec.mul_neg,BitVec.add_neg_eq_sub,BitVec.toNat_eq]
  have mul : (BitVec.ofNat 64 g * 12#64).toNat = 12*g := by
    rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : g < 2^64),
      show (12#64).toNat = 12 by rfl,Nat.mod_eq_of_lt (by omega : g*12 < 2^64),Nat.mul_comm]
  rw [BitVec.toNat_sub,mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : N l < 2^64),
    remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : N l-12*g < 2^64)]
  omega

structure Sized (s u : MachineState) (l g : ℕ) : Prop where
  pc : u.pc = 0x2d40
  regs : RegsPreserved [.x12,.x13,.x14,.x16] s u
  size : u.getReg .x14 = BitVec.ofNat 64 (grpLeaves l g)
  off : u.getReg .x16 = BitVec.ofNat 64 (8*l)
  unit : u.getReg .x13 = 1#64 <<< 57
  memory : u.mem = s.mem

def probed (s : MachineState) := sizeLeftRun.res.toState s

structure Probe (s u : MachineState) (l g : ℕ) : Prop where
  pc : u.pc = if N l-12*g < 12 then 0x2d40 else 0x2d3c
  remaining : u.getReg .x14 = Universal.remaining l g
  regs : RegsPreserved [.x12,.x13,.x14,.x16] s u
  off : u.getReg .x16 = BitVec.ofNat 64 (8*l)
  unit : u.getReg .x13 = 1#64 <<< 57
  memory : u.mem = s.mem

theorem size_probe {s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word}
    (h : CoeffInput s seed p l g fp) :
    Steps signImage s 12 15 (probed s) ∧ Probe s (probed s) l g := by
  let v := probed s
  have shift : BitVec.ofNat 64 l <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (8*l) :=
    layer_shift h.layerBound
  have total : (BitVec.ofNat 64 l <<< ((3#64).toNat % 64)) + 16773496#64 = totalSlot l := by rw [shift,totalSlot]
  have ob : sizeLeftRun.res.obligs s := by
    simp only [Result.obligs,sizeLeftRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.layer,total]
    have := h.layerBound
    interval_cases l <;> decide
  have hv : Steps signImage s 12 15 v := symRun_sound sizeLeftRun sizeLeft_at s h.pc ob
  have hr : v.getReg .x14 = remaining l g := by
    simp only [v,probed,Result.toState,SymState.toState_getReg,sizeLeftRun.res,RegFile.get,E.eval,BinOp.eval,
      h.layer,h.group,total,h.leaves]
    exact remain_word h.layerBound h.groupBound
  have pc : v.pc = if N l-12*g < 12 then 0x2d40 else 0x2d3c := by
    have li : (remaining l g).toNat = N l-12*g := by
      rw [remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := leaf_limit h.layerBound;omega)]
    simp only [v,probed,Result.toState,SymState.toState_pc,sizeLeftRun.res,E.eval,CmpOp.eval,BinOp.eval,
      h.layer,h.group,total,h.leaves,remain_word h.layerBound h.groupBound,BitVec.ult_iff_toNat_lt,li]
    rfl
  have rf : RegsPreserved [.x12,.x13,.x14,.x16] s v := SymState.regsPreserved rfl _ _
  have ofs : v.getReg .x16 = BitVec.ofNat 64 (8*l) := by
    simp only [v,probed,Result.toState,SymState.toState_getReg,sizeLeftRun.res,RegFile.get,E.eval,BinOp.eval,h.layer,shift]
  exact ⟨hv,pc,hr,rf,ofs,rfl,rfl⟩

theorem size_group {s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word}
    (h : CoeffInput s seed p l g fp) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 13 ∧ k ≤ 16 ∧ Sized s u l g := by
  obtain ⟨hv,hp⟩ := size_probe h
  by_cases large : N l-12*g < 12
  · refine ⟨probed s,12,15,hv,by decide,by decide,hp.pc.trans (if_pos large),
      hp.regs,?_,hp.off,hp.unit,hp.memory⟩
    rw [hp.remaining,remaining,grpLeaves,leaf_count h.layerBound,min_eq_right large.le]
  · let w := sizeCapRun.res.toState (probed s)
    have hw : Steps signImage (probed s) 1 1 w :=
      symRun_sound sizeCapRun sizeCap_at (probed s) (hp.pc.trans (if_neg large)) (by trivial)
    have rfw : RegsPreserved [.x14] (probed s) w := SymState.regsPreserved rfl _ _
    refine ⟨w,13,16,hv.trans hw,le_rfl,le_rfl,rfl,hp.regs.trans rfw (by decide) (by decide),?_,
      (rfw _ (by decide)).trans hp.off,(rfw _ (by decide)).trans hp.unit,hp.memory⟩
    rw [grpLeaves,leaf_count h.layerBound,min_eq_left (by omega)]
    rfl

def Saved (s u : MachineState) (fp : Word) : Prop :=
  u.getMem (back fp 8) = s.getReg .x1 ∧ u.getMem (back fp 16) = s.getReg .x8 ∧
    u.getMem (back fp 24) = s.getReg .x9 ∧ u.getMem (back fp 32) = s.getReg .x18 ∧
    u.getMem (back fp 40) = s.getReg .x19

theorem Saved.move {s u v : MachineState} {fp : Word} (h : Saved s u fp)
    (m : ∀ d : ℕ, 8 ≤ d → d ≤ 40 → v.getMem (back fp d) = u.getMem (back fp d)) : Saved s v fp :=
  ⟨(m 8 (by decide) (by decide)).trans h.1,(m 16 (by decide) (by decide)).trans h.2.1,
    (m 24 (by decide) (by decide)).trans h.2.2.1,(m 32 (by decide) (by decide)).trans h.2.2.2.1,
    (m 40 (by decide) (by decide)).trans h.2.2.2.2⟩

def booted (s : MachineState) := seedPushRun.res.toState s

def pushMem (s : MachineState) (fp : Word) (l g : ℕ) (q : Word) :=
  if q = 362048 then BitVec.ofNat 64 (grpCoefs l g)
  else if q = back fp 40 then s.getReg .x19 else if q = back fp 32 then s.getReg .x18
  else if q = back fp 24 then s.getReg .x9 else if q = back fp 16 then s.getReg .x8
  else if q = back fp 8 then s.getReg .x1 else s.getMem q

theorem count_word (l g : ℕ) :
    (BitVec.ofNat 64 (grpLeaves l g) <<< (1:ℕ))+1#64 = BitVec.ofNat 64 (grpCoefs l g) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 1 = 2#64 by rfl,mul_comm,
    show (2#64) = BitVec.ofNat 64 2 by rfl,show (1#64) = BitVec.ofNat 64 1 by rfl,
    BitVec.ofNat_mul_ofNat,bv_ofNat_add,grpCoefs]

theorem push_memory {s u : MachineState} {l g : ℕ} {fp : Word} (h : Sized s u l g)
    (hsp : u.getReg .x2 = fp) (q : Word) : (booted u).getMem q = pushMem u fp l g q := by
  simp only [booted,Result.toState,SymState.toState_getMem,seedPushRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    hsp,h.size,show (1#64).toNat % 64 = 1 by rfl,count_word,pushMem,back]
  rfl

theorem back_ne {fp : Word} (hr : CoeffRoom fp) {i j : ℕ} (hi : i ≤ 560) (hj : j ≤ 560) (hn : i ≠ j) :
    back fp i ≠ back fp j := by
  rw [ne_eq,BitVec.toNat_eq,stack_slot hr hi,stack_slot hr hj]
  have := hr.low
  omega

structure Booted (s u : MachineState) (seed : Seed) (p : Pos) (l g : ℕ) (fp : Word) : Prop where
  run : SeedState u seed p l g 0 fp []
  saved : Saved s u fp
  frame : CoeffFrame s u fp
  count : u.getMem 362048 = BitVec.ofNat 64 (grpCoefs l g)
  regs : ∀ r ∈ FtsVerify.preserved, r ∉ [.x2,.x8] → u.getReg r = s.getReg r

theorem enter {s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word}
    (h : CoeffInput s seed p l g fp) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 35 ∧ k ≤ 38 ∧ Booted s u seed p l g fp := by
  obtain ⟨v,n,k,hv,hn,hk,cv⟩ := size_group h
  have hs : v.getReg .x2 = fp := (cv.regs _ (by decide)).trans h.stack
  have ho : seedPushRun.res.obligs v := by
    simp only [Result.obligs,seedPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    exact ⟨stack_access h.room (d:=40) (by decide) (by decide) (by decide),
      stack_access h.room (d:=32) (by decide) (by decide) (by decide),
      stack_access h.room (d:=24) (by decide) (by decide) (by decide),
      stack_access h.room (d:=16) (by decide) (by decide) (by decide),
      stack_access h.room (d:=8) (by decide) (by decide) (by decide)⟩
  have hb : Steps signImage v 22 22 (booted v) := symRun_sound seedPushRun seedPush_at v cv.pc ho
  have hm := push_memory cv hs
  have safe (q : Word) (h0 : q ≠ 362048)
      (h1 : q.toNat < fp.toNat-40 ∨ fp.toNat ≤ q.toNat) : (booted v).getMem q = s.getMem q := by
    rw [hm,pushMem,if_neg h0]
    have hx (d : ℕ) (lo : 0 < d) (hi : d ≤ 40) : q ≠ back fp d := stack_ne h.room (by decide) hi lo h1
    rw [if_neg (hx 40 (by decide) (by decide)),if_neg (hx 32 (by decide) (by decide)),
      if_neg (hx 24 (by decide) (by decide)),if_neg (hx 16 (by decide) (by decide)),
      if_neg (hx 8 (by decide) (by decide))]
    exact congrFun cv.memory q
  have low := h.room.low
  have layerBound := h.layerBound
  have st : SeedEnv (booted v) seed p l := by
    have na := treeSlot_nat h.layerBound
    have non : treeSlot l ≠ 362048 := by
      rw [ne_eq,BitVec.toNat_eq,na]
      change ¬ 364528+8*l=362048
      omega
    refine ⟨?_,?_,?_⟩
    · rw [safe _ non (Or.inl (by omega))]
      exact h.tree
    · exact (safe _ (by decide) (Or.inl (by change 339536 < _;omega))).trans h.low
    · exact (safe _ (by decide) (Or.inl (by change 339544 < _;omega))).trans h.high
  have preserve : RegsPreserved [.x2,.x8,.x5,.x6,.x7,.x10,.x11,.x12,.x15,.x16,.x17,.x28] v (booted v) :=
    SymState.regsPreserved rfl _ _
  have d0 : v.getReg .x10 = BitVec.ofNat 64 l := (cv.regs _ (by decide)).trans h.layer
  have g0 : v.getReg .x11 = BitVec.ofNat 64 g := (cv.regs _ (by decide)).trans h.group
  have rs : SeedRegs (booted v) l g 0 fp := by
    refine ⟨?_,?_,cv.unit,cv.size,rfl,?_,?_,?_,?_,rfl⟩
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,hs]
      rfl
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,hs]
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,cv.off]
      rfl
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,d0,g0]
      rfl
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,cv.size,cv.unit]
      exact counter_bump (grpLeaves l g)
    · simp only [booted,Result.toState,SymState.toState_getReg,seedPushRun.res,RegFile.get,E.eval,BinOp.eval,hs,seedPtr,seedSlot,bufferBase,cell,back,add_assoc]
      rfl
  have nc : 0 < grpCalls l g := Nat.zero_lt_succ _
  refine ⟨booted v,_,_,hv.trans hb,by omega,by omega,
    ⟨⟨(show (booted v).pc = 0x2d98 by rfl).trans (if_neg nc.ne).symm,
      st,rs,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩,?_,?_,?_,?_⟩⟩
  · have eq (d : ℕ) (hd : d ≤ 40) : back fp d ≠ 362048 := by
      rw [ne_eq,BitVec.toNat_eq,stack_slot h.room (by omega)]
      change ¬ fp.toNat-d = 362048
      omega
    unfold Saved
    rw [hm,hm,hm,hm,hm]
    have ne (i j : ℕ) (hi : i ≤ 40) (hj : j ≤ 40) (hn : i ≠ j) :
        back fp i ≠ back fp j := back_ne h.room (by omega) (by omega) hn
    refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [pushMem,if_neg (eq _ (by decide))]
    all_goals
      repeat' first | rw [if_pos rfl] | rw [if_neg (ne _ _ (by decide) (by decide) (by decide))]
      exact cv.regs _ (by decide)
  · intro q dh sh
    apply safe q _ (by omega)
    intro eq
    subst q
    exact absurd dh (by decide)
  · rw [hm,pushMem,if_pos rfl]
  · intro r rr nr
    exact (preserve r (by cases r <;> simp_all [FtsVerify.preserved])).trans
      (cv.regs r (by cases r <;> simp_all [FtsVerify.preserved]))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs nGrps coefsOf P_F)
open S2795 (joinAns)
open KeyRoot (Within joined_bound)
open VerifyInput (ValueAt limbAt chunk)
open CoeffSeed (coeffResetRun coeffReset_at coeffSetupRun coeffSetup_at coeffPopRun coeffPop_at)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def SetupWrites : List Reg := [.x5,.x10,.x11,.x12,.x14,.x15,.x16,.x17]

theorem setup_cursor (fp : Word) (m : ℕ) :
    (BitVec.ofNat 64 m <<< (5:ℕ)) + back fp 456 + 24#64 = cell (bufferBase fp) (4*(m+1)) := by
  have sh : BitVec.ofNat 64 m <<< (5:ℕ) = BitVec.ofNat 64 (32*m) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 5 = BitVec.ofNat 64 32 by rfl,
      BitVec.ofNat_mul_ofNat,Nat.mul_comm]
  have inner : back fp 456 + 24#64 = back fp 432 := addr_after (by decide) (by decide)
  have inner' : back fp 464 + 32#64 = back fp 432 := addr_after (by decide) (by decide)
  rw [add_comm (BitVec.ofNat 64 m <<< (5:ℕ)),add_assoc,add_comm (BitVec.ofNat 64 m <<< (5:ℕ)),
    ← add_assoc,inner,sh]
  rw [cell,bufferBase,show 8*(4*(m+1)) = 32+32*m by omega,BitVec.ofNat_add,← add_assoc,← inner']

theorem setup {u : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word} {ys : List Answer}
    (hl : l < 4) (hg : g < nGrps l) (hy : ys.length = grpCalls l g)
    (h : SeedState u seed p l g (grpCalls l g) fp ys)
    (cnt : u.getMem 362048 = BitVec.ofNat 64 (grpCoefs l g)) :
    ∃ v, Steps signImage u 17 17 v ∧ DigitsAt v l g (joinAns ys) 0 fp ∧
      RegsPreserved SetupWrites u v ∧ v.mem = u.mem := by
  let m := coeffResetRun.res.toState u
  let v := coeffSetupRun.res.toState m
  have pc : u.pc = 0x2e28 := h.pc.trans (if_pos rfl)
  have ob : coeffResetRun.res.obligs u := by
    simp only [Result.obligs,coeffResetRun.res,Oblig.all]
  have hm : Steps signImage u 3 3 m := symRun_sound coeffResetRun coeffReset_at u pc ob
  have count : m.getReg .x10 = BitVec.ofNat 64 (grpCoefs l g) := cnt
  have hn : u.getMem 362048 ≠ 0#64 := by
    rw [cnt,ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (num_coefs hl hg).2;omega)]
    have := (num_coefs hl hg).1
    change ¬ grpCoefs l g = 0
    omega
  have next : m.pc = 0x2e34 := by
    simp only [m,Result.toState,SymState.toState_pc,coeffResetRun.res,E.eval,CmpOp.eval,beq_iff_eq]
    change (if u.getMem 362048 = 0#64 then 0x2ff4 else 0x2e34) = _
    rw [if_neg hn]
  have hv : Steps signImage m 14 14 v := symRun_sound coeffSetupRun coeffSetup_at m next (by trivial)
  have before : RegsPreserved [.x10] u m := SymState.regsPreserved rfl _ _
  have after : RegsPreserved [.x5,.x11,.x12,.x14,.x15,.x16,.x17] m v := SymState.regsPreserved rfl _ _
  have ep : v.getReg .x12 = cell (bufferBase fp) (digitWidth l g) := by
    have fr : m.getReg .x8 = fp := h.regs.frame
    have sz : m.getReg .x14 = BitVec.ofNat 64 (grpLeaves l g) := h.regs.size
    simp only [v,Result.toState,SymState.toState_getReg,coeffSetupRun.res,RegFile.get,E.eval,BinOp.eval,
      fr,sz,digitWidth,grpCalls]
    simpa only [back,add_assoc,show (5#64).toNat % 64 = 5 by rfl,
      show BitVec.ofNat 64 (2^64-456)+24#64 = 18446744073709551184#64 by rfl] using
      setup_cursor fp (grpLeaves l g)
  have cn : (v.getReg .x10).toNat = grpCoefs l g := by
    have e : v.getReg .x10 = BitVec.ofNat 64 (grpCoefs l g) := count
    rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (num_coefs hl hg).2;omega)]
  refine ⟨v,hm.trans hv,⟨⟨⟨⟨rfl,rfl,rfl,h.regs.unit⟩,?_,ep,rfl,cn,rfl⟩,
      fun _ hi => (Nat.not_lt_zero _ hi).elim,?_⟩,?_⟩,before.trans after (by decide) (by decide),rfl⟩
  · have fr : m.getReg .x8 = fp := h.regs.frame
    simp only [v,Result.toState,SymState.toState_getReg,coeffSetupRun.res,RegFile.get,E.eval,BinOp.eval,fr]
    rfl
  · rw [pow_zero,Nat.div_one,digitWidth,← hy]
    exact h.buf
  · rw [digitPC,if_neg (num_coefs hl hg).1.ne]
    rfl

def popState (s : MachineState) := coeffPopRun.res.toState s

theorem pop {orig u : MachineState} {fp : Word} (h : u.pc = 0x2ff4) (stk : u.getReg .x2 = back fp 560)
    (hr : CoeffRoom fp) (origsp : orig.getReg .x2 = fp) (save : Saved orig u fp)
    (regs : ∀ r ∈ FtsVerify.preserved, r ∉ [.x1,.x2,.x8,.x9,.x18,.x19] → u.getReg r = orig.getReg r)
    (co : List ℕ) (data : LeafHorner.CoeffAt u co) (cnt : u.getMem 362048 = BitVec.ofNat 64 co.length)
    (mem : CoeffFrame orig u fp) :
    Steps signImage u 7 7 (popState u) ∧ CoeffReturn orig (popState u) fp co := by
  have eq (d : ℕ) (hd : d ≤ 560) :
      back fp 560+BitVec.ofNat 64 d = back fp (560-d) := addr_after (by decide) hd
  have ho : coeffPopRun.res.obligs u := by
    simp only [Result.obligs,coeffPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk]
    repeat' apply And.intro
    all_goals rw [eq _ (by decide)];exact stack_access hr (by decide) (by decide) (by decide)
  have m : (popState u).mem = u.mem := rfl
  have stack : (popState u).getReg .x2 = fp := by
    simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,BinOp.eval,stk]
    rw [eq 560 (by decide)]
    simp only [back,Nat.sub_self,Nat.sub_zero,show BitVec.ofNat 64 (2^64) = (0:Word) by decide,add_zero]
  have ra : (popState u).getReg .x1 = orig.getReg .x1 := by
    simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,BinOp.eval,stk]
    rw [eq 552 (by decide)]
    exact save.1
  have pt : (popState u).pc = orig.getReg .x1 &&& ~~~1#64 := by
    change (popState u).getReg .x1 &&& ~~~1#64 = _
    rw [ra]
  refine ⟨symRun_sound coeffPopRun coeffPop_at u h ho,pt,stack,?_,by rw [MachineState.getMem,m];exact cnt,
    data.keep m,fun a ha hs => (congrFun m a).trans (mem a ha hs)⟩
  intro r rr
  have preserve : RegsPreserved [.x1,.x2,.x8,.x9,.x18,.x19] u (popState u) :=
    SymState.regsPreserved rfl _ _
  by_cases keep : r ∉ [.x1,.x2,.x8,.x9,.x18,.x19]
  · exact (preserve r keep).trans (regs r rr keep)
  cases r <;> simp at keep
  · exact ra
  · exact stack.trans origsp.symm
  · simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,BinOp.eval,stk]
    rw [eq 544 (by decide)]
    exact save.2.1
  · simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,BinOp.eval,stk]
    rw [eq 536 (by decide)]
    exact save.2.2.1
  · simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,BinOp.eval,stk]
    rw [eq 528 (by decide)]
    exact save.2.2.2.1
  · simp only [popState,Result.toState,SymState.toState_getReg,coeffPopRun.res,RegFile.get,E.eval,BinOp.eval,stk]
    rw [eq 520 (by decide)]
    exact save.2.2.2.2

theorem after_seeds {orig s u : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word} {ys : List Answer}
    (h : CoeffInput orig seed p l g fp) (b : Booted orig s seed p l g fp)
    (hys : ys.length = grpCalls l g) (z : SeedRun s u seed p l g (grpCalls l g) fp ys) :
    ∃ v n k, Steps signImage u n k v ∧ n ≤ 121274 ∧ k ≤ 121274 ∧
      CoeffReturn orig v fp (coefsOf (grpCoefs l g) (joinAns ys)) := by
  have low := h.room.low
  have low_count : ∀ lo ≤ 560, Outside fp 362048 lo 0 := by
    intro lo hlo
    left
    change 362048 < fp.toNat-lo
    omega
  have count : u.getMem 362048 = BitVec.ofNat 64 (grpCoefs l g) :=
    (z.frame _ (Or.inl ((low_count 552 (by decide)).resolve_right (by change ¬fp.toNat ≤ 362048;omega)))).trans b.count
  obtain ⟨v,hv,cv,rv,mv⟩ := setup h.layerBound h.groupBound hys z.state count
  have ns : joinAns ys < 2^(64*digitWidth l g) := by
    rw [digitWidth,← hys]
    exact joined_bound ys
  obtain ⟨w,n,k,hw,hn,hk,cw,rr,mm⟩ := all_digits h.layerBound h.groupBound h.room ns cv _ le_rfl
  have field := decoded h.layerBound h.groupBound cw
  have pc := cw.pc.trans (if_pos rfl)
  have ws : w.getReg .x2 = back fp 560 := (rr _ (by decide)).trans ((rv _ (by decide)).trans z.state.regs.stack)
  have saved := b.saved.move (v:=w) fun d dlo dhi => by
    have he := stack_slot h.room (by omega : d ≤ 560)
    have region : Outside fp (back fp d) 456 40 := Or.inr (by omega)
    exact (mm _ (Or.inr (by omega)) region).trans ((congrFun mv _).trans (z.frame _ (Or.inr (by omega))))
  have frame : CoeffFrame orig w fp := by
    intro a h1 h2
    exact (mm a (by omega) (by unfold Outside;omega)).trans ((congrFun mv a).trans
      ((z.frame a (by unfold Outside;omega)).trans (b.frame a h1 h2)))
  have regs (r : Reg) (rrr : r ∈ FtsVerify.preserved) (rn : r ∉ [.x1,.x2,.x8,.x9,.x18,.x19]) :
      w.getReg r = orig.getReg r := by
    have touched : r ∉ [.x6,.x11]++CoeffDivision.touched := by
      cases r <;> simp_all [FtsVerify.preserved,CoeffDivision.touched,CoeffDivision.changing]
    have clear : r ∉ SetupWrites := by cases r <;> simp_all [FtsVerify.preserved,SetupWrites]
    exact (rr r touched).trans ((rv r clear).trans ((z.regs r rrr).trans
      (b.regs r rrr (by cases r <;> simp_all [FtsVerify.preserved]))))
  have endcount : w.getMem 362048 = BitVec.ofNat 64 (coefsOf (grpCoefs l g) (joinAns ys)).length := by
    rw [KeyRoot.digits_len,mm _ (by decide) (Or.inl (by change 362048 < _;omega))]
    exact (congrFun mv _).trans count
  have popped := pop pc ws h.room h.stack saved regs _ field endcount frame
  have := (num_coefs h.layerBound h.groupBound).2
  exact ⟨_,_,_,(hv.trans hw).trans popped.1,by omega,by omega,popped.2⟩

theorem coeff_spec : CoeffSpec := by
  intro s seed p l g fp h
  obtain ⟨u,n,k,hu,hn,hk,b⟩ := enter h
  have seeds := run_seeds h.layerBound h.groupBound h.room b.run
  have prep := Within.prefix_steps hu seeds (e:=38) (by omega) hk
  have done := prep.map (fun ys => coefsOf (grpCoefs l g) (joinAns ys))
    (Q:=fun v co => ∃ ys, ys.length = grpCalls l g ∧ SeedRun u v seed p l g (grpCalls l g) fp ys ∧
      co = coefsOf (grpCoefs l g) (joinAns ys)) (fun _ ys post => ⟨ys,post.1,post.2,rfl⟩)
  have suffix := done.suffix_steps (e:=121274) (Q:=fun v co => CoeffReturn s v fp co) (by
    rintro v _ ⟨ys,len,cv,rfl⟩
    obtain ⟨w,n,c,hw,hn,hc,cw⟩ := after_seeds h b len cv
    exact ⟨w,n,c,hw,hn,hc,cw⟩)
  have run := suffix.weaken (e:=124000) (by decide) (fun _ _ h => h)
  have ideal : coeffsM seed p l g = (fun ys => coefsOf (grpCoefs l g) (joinAns ys)) <$> seedProgram seed p l g := by
    unfold coeffsM seedProgram
    rw [map_eq_bind_pure_comp]
    rfl
  rw [ideal]
  exact run

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (grpLeaves grpCalls grpCoefs nGrps coefsOf P_F)
open S2795 (joinAns)
open KeyRoot (Within joined_bound)
open VerifyInput (ValueAt limbAt chunk)
open CoeffSeed (coeffResetRun coeffReset_at coeffSetupRun coeffSetup_at coeffPopRun coeffPop_at)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem coeff_exact {s : MachineState} {seed : Seed} {p : Pos} {l g : ℕ} {fp : Word}
    (h : CoeffInput s seed p l g fp) :
    Within signImage s (coeffsM seed p l g) 124000
      (fun u co => CoeffReturn s u fp co ∧ co.length = grpCoefs l g) := by
  obtain ⟨u,n,k,hu,hn,hk,b⟩ := enter h
  have seeds := run_seeds h.layerBound h.groupBound h.room b.run
  have prep := Within.prefix_steps hu seeds (e:=38) (by omega) hk
  have done := prep.map (fun ys => coefsOf (grpCoefs l g) (joinAns ys))
    (Q:=fun v co => ∃ ys, ys.length = grpCalls l g ∧ SeedRun u v seed p l g (grpCalls l g) fp ys ∧
      co = coefsOf (grpCoefs l g) (joinAns ys)) (fun _ ys post => ⟨ys,post.1,post.2,rfl⟩)
  have suffix := done.suffix_steps (e:=121274) (Q:=fun v co => CoeffReturn s v fp co ∧ co.length = grpCoefs l g) (by
    rintro v _ ⟨ys,len,cv,rfl⟩
    obtain ⟨w,n,c,hw,hn,hc,cw⟩ := after_seeds h b len cv
    exact ⟨w,n,c,hw,hn,hc,cw,by rw [KeyRoot.digits_len]⟩)
  have run := suffix.weaken (e:=124000) (by decide) (fun _ _ h => h)
  have ideal : coeffsM seed p l g = (fun ys => coefsOf (grpCoefs l g) (joinAns ys)) <$> seedProgram seed p l g := by
    unfold coeffsM seedProgram
    rw [map_eq_bind_pure_comp]
    rfl
  rw [ideal]
  exact run


end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Universal

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerArithmetic
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs
open Contest
open S2769 (htN grpLeaves grpCalls grpCoefs nGrps startOf)
set_option maxRecDepth 24000
set_option maxHeartbeats 400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem layer_groups {l : ℕ} (hl : l < 3) : nGrps l = if l = 1 then 83 else 43 := by
  interval_cases l <;> decide

theorem layer_leaves {l : ℕ} (hl : l < 3) : N l = 12*(nGrps l-1)+8 := by
  interval_cases l <;> decide

theorem group_size {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    grpLeaves l g = if g+1 = nGrps l then 8 else 12 := by
  have he := layer_leaves hl
  rw [grpLeaves,Universal.leaf_count (by omega : l < 4)]
  split_ifs <;> omega

theorem group_counts {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    grpCalls l g = (if g+1 = nGrps l then 9 else 13) ∧
      grpCoefs l g = (if g+1 = nGrps l then 17 else 25) := by
  rw [grpCalls,grpCoefs,group_size hl hg]
  split_ifs <;> decide

theorem group_nonempty {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    8 ≤ grpLeaves l g ∧ grpLeaves l g ≤ 12 := by
  rw [group_size hl hg]
  split_ifs <;> decide

theorem group_interval {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    12*g+grpLeaves l g = min (12*(g+1)) (N l) := by
  have := layer_leaves hl
  rw [group_size hl hg]
  split_ifs <;> omega

theorem interval_membership {l g i : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    12*g ≤ i ∧ i < 12*g+grpLeaves l g ↔ i < N l ∧ i / 12 = g := by
  rw [group_interval hl hg]
  omega

theorem indexed_leaf {l i : ℕ} (hl : l < 3) (hi : i < N l) :
    i/12 < nGrps l ∧ i%12 < grpLeaves l (i/12) ∧ 12*(i/12)+i%12=i := by
  have g : i/12 < nGrps l := by
    interval_cases l
    · change i < 512 at hi
      change i/12 < 43
      omega
    · change i < 992 at hi
      change i/12 < 83
      omega
    · change i < 512 at hi
      change i/12 < 43
      omega
  have r := (interval_membership hl g).mpr ⟨hi,rfl⟩
  exact ⟨g,by omega,by omega⟩

theorem unique_coordinates {l g j g' j' : ℕ} (hl : l < 3)
    (hg : g < nGrps l) (hg' : g' < nGrps l)
    (hj : j < grpLeaves l g) (hj' : j' < grpLeaves l g')
    (same : 12*g+j = 12*g'+j') : g = g' ∧ j = j' := by
  have a := (group_nonempty hl hg).2
  have b := (group_nonempty hl hg').2
  omega

theorem group_complete {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) (h : g+1 = nGrps l) :
    12*g+grpLeaves l g = N l := by
  rw [group_size hl hg,if_pos h,layer_leaves hl]
  omega

theorem same_sibling_group (i : ℕ) : (i ^^^ 1)/12 = i/12 := by
  rw [S2795.Red.xor_one_eq]
  split_ifs <;> omega

theorem sibling_in_group {l i : ℕ} (hl : l < 3) (hi : i < N l) :
    i ^^^ 1 < N l ∧ (i ^^^ 1)/12 = i/12 ∧ (i ^^^ 1)%12 < grpLeaves l (i/12) := by
  have sib : i ^^^ 1 < N l := by
    interval_cases l
    · exact S2795.Red.xor_one_lt (n:=256) hi
    · exact S2795.Red.xor_one_lt (n:=496) hi
    · exact S2795.Red.xor_one_lt (n:=256) hi
  exact ⟨sib,same_sibling_group i,by rw [← same_sibling_group i];exact (indexed_leaf hl sib).2.1⟩

theorem reciprocal_division {i : ℕ} (hi : i < 992) :
    i*12297829382473034411/147573952589676412928 = i/12 := by
  have eq : i*12297829382473034411 =
    147573952589676412928*(i/12) + (12297829382473034411*(i%12)+4*(i/12)) := by omega
  have r : 12297829382473034411*(i%12)+4*(i/12) < 147573952589676412928 := by omega
  rw [eq,Nat.mul_add_div (by decide : 0 < 147573952589676412928),
    Nat.div_eq_of_lt r,add_zero]

theorem native_group_index {i : ℕ} (hi : i < 992) :
    rv64_mulhu (BitVec.ofNat 64 i) 0xaaaaaaaaaaaaaaab#64 >>> 3 = BitVec.ofNat 64 (i/12) := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,CarryWord.mulhu_toNat]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : i/12 < 2^64),
    Nat.mod_eq_of_lt (by decide : 12297829382473034411 < 2^64),Nat.div_div_eq_div_mul]
  exact reciprocal_division hi

theorem group_position {l g j : ℕ} (p : Pos) (hl : l < 3) (hg : g < nGrps l)
    (hj : j < grpLeaves l g) :
    HT.leaf (atLeaf p l (12*g+j)) l = 12*g+j ∧
      HT.tree (atLeaf p l (12*g+j)) l = HT.tree p l := by
  exact atLeaf_spec p l _ (by omega)
    ((interval_membership hl hg).mp ⟨by omega,by omega⟩).1

def storedCoeffAddress (l j : ℕ) : ℕ := 362656+600*l+24*j

theorem stored_coefficients_separate {l k i j : ℕ} (hl : l < 3) (hk : k < 3)
    (hi : i < 25) (hj : j < 25) (h : l < k) :
    362656 ≤ storedCoeffAddress l i ∧ storedCoeffAddress l i+24 ≤ storedCoeffAddress k j ∧
      storedCoeffAddress k j+24 ≤ 364456 := by
  unfold storedCoeffAddress
  omega

theorem prefix_leaves {l k : ℕ} (hl : l < 3) (hk : k ≤ nGrps l) :
    ((List.range k).map (grpLeaves l)).sum = min (12*k) (N l) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hg : k < nGrps l := by omega
    have before : 12*k < N l := by have := layer_leaves hl;omega
    rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
      ih (by omega),min_eq_left before.le,group_interval hl hg]

theorem total_leaves {l : ℕ} (hl : l < 3) :
    ((List.range (nGrps l)).map (grpLeaves l)).sum = N l := by
  rw [prefix_leaves hl le_rfl,min_eq_right]
  interval_cases l <;> decide

theorem total_prf_calls {l : ℕ} (hl : l < 3) :
    ((List.range (nGrps l)).map (grpCalls l)).sum = N l+nGrps l := by
  interval_cases l <;> decide +kernel

theorem total_coefficients {l : ℕ} (hl : l < 3) :
    ((List.range (nGrps l)).map (grpCoefs l)).sum = 2*N l+nGrps l := by
  interval_cases l <;> decide +kernel

theorem coefficient_storage {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    32*grpCalls l g ≤ 416 ∧ 362056+24*grpCoefs l g ≤ 362656 :=
  by rw [(group_counts hl hg).1,(group_counts hl hg).2];split_ifs <;> decide

def coefficientCost (l g : ℕ) := 38+165*grpCalls l g+17+4850*grpCoefs l g+7

theorem coefficient_cost {l g : ℕ} (hl : l < 3) (hg : g < nGrps l) :
    coefficientCost l g = (if g+1 = nGrps l then 83997 else 123457) ∧ coefficientCost l g ≤ 124000 := by
  rw [coefficientCost,(group_counts hl hg).1,(group_counts hl hg).2]
  split_ifs <;> decide

theorem all_coefficient_costs {l : ℕ} (hl : l < 3) :
    ((List.range (nGrps l)).map (coefficientCost l)).sum =
      123457*(nGrps l-1)+83997 := by
  interval_cases l <;> decide +kernel

theorem walk_lengths {l d : ℕ} (hl : l < 3) (hd : d < w l) :
    0 < w l ∧ w l-1 ≤ 128 ∧ w l-1-d ≤ w l-1 ∧
      (w l-1-d)+d = w l-1 ∧ d ≤ w l-1 := by
  interval_cases l <;> (simp only [w] at *;omega)

theorem chain_partition {l : ℕ} (hl : l < 3) :
    L l-3+3=L l ∧ L l ≤ 22 ∧ 16 < L l-3 := by
  interval_cases l <;> decide

/-- The oracle costs of the two pieces are additive even when either has
zero steps. Each nonempty step contributes one oracle call. -/
theorem split_charge {l d rate : ℕ} (hl : l < 3) (hd : d < w l) :
    rate*(w l-1-d)+rate*d = rate*(w l-1) := by
  rw [← Nat.mul_add,(walk_lengths hl hd).2.2.2.1]

def leafQueries (l : ℕ) := L l*(w l-1)+1

theorem leaf_query_count {l : ℕ} (hl : l < 3) :
    leafQueries l = ([1301,925,1114] : List ℕ).getD l 0 := by
  interval_cases l <;> decide

/-- Two native walk invocations per lower chain, using the ordinary bound
on the first L-3 chains and the folded bound on the last three. -/
def walkCost (l : ℕ) :=
  (L l-3)*(142+171*(w l-1))+3*(140+226*(w l-1))

theorem walk_cost {l : ℕ} (hl : l < 3) :
    walkCost l = ([235859,168052,202044] : List ℕ).getD l 0 := by
  interval_cases l <;> decide

theorem total_leaf_cost {l : ℕ} (hl : l < 3) :
    62+walkCost l+L l*(2042+100)+231 ≤ 400000 := by
  interval_cases l <;> decide

theorem no_keep_shape (p : Pos) (l : ℕ) (co : List ℕ) (es : List Node) (c : ℕ) (hl : l < 3) :
    chainM p l co [] es c = (do
      let y ← HT.walkM ask p l c es (w l-1) 0 (startOf co (HT.leaf p l) c)
      pure ⟨y,y,[]⟩) := by
  simp only [chainM,if_neg (by omega : l ≠ 3),List.getD_nil,Nat.sub_zero,HT.walkM,pure_bind]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerArithmetic

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerArithmetic
open ShrincsGolf OracleComp
open Contest
open S2769 (nGrps grpLeaves grpCalls grpCoefs)
set_option maxRecDepth 24000
set_option maxHeartbeats 400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem skipped_group_sum (f : ℕ → ℕ) {n g : ℕ} (h : g < n) :
    ((List.range n).map (fun i => if i=g then 0 else f i)).sum + f g =
      ((List.range n).map f).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.map_singleton,List.map_singleton,
      List.sum_append,List.sum_append,List.sum_singleton,List.sum_singleton]
    by_cases eq : n = g
    · subst g
      have same : (List.range n).map (fun i => if i=n then 0 else f i) = (List.range n).map f := by
        apply List.map_congr_left
        intro i hi
        rw [if_neg (Nat.ne_of_lt (List.mem_range.mp hi))]
      rw [if_pos rfl,same,add_zero]
    · have ih' := ih (by omega)
      rw [if_neg eq]
      omega

theorem cached_prf_count {l i : ℕ} (hl : l < 3) (hi : i < N l) :
    ((List.range (nGrps l)).map (fun j => if j=(i ^^^ 1)/12 then 0 else grpCalls l j)).sum =
      N l+nGrps l-grpCalls l (i/12) := by
  rw [same_sibling_group]
  have h := skipped_group_sum (grpCalls l) (indexed_leaf hl hi).1
  rw [total_prf_calls hl] at h
  omega

theorem cached_coefficient_count {l i : ℕ} (hl : l < 3) (hi : i < N l) :
    ((List.range (nGrps l)).map (fun j => if j=(i ^^^ 1)/12 then 0 else grpCoefs l j)).sum =
      2*N l+nGrps l-grpCoefs l (i/12) := by
  rw [same_sibling_group]
  have h := skipped_group_sum (grpCoefs l) (indexed_leaf hl hi).1
  rw [total_coefficients hl] at h
  omega

theorem cached_coefficient_work {l i : ℕ} (hl : l < 3) (hi : i < N l) :
    ((List.range (nGrps l)).map (fun j => if j=(i ^^^ 1)/12 then 0 else coefficientCost l j)).sum =
      123457*(nGrps l-1)+83997-coefficientCost l (i/12) := by
  rw [same_sibling_group]
  have h := skipped_group_sum (coefficientCost l) (indexed_leaf hl hi).1
  rw [all_coefficient_costs hl] at h
  omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerArithmetic

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open Universal (CoeffRoom)
open LeafHorner (CoeffAt)
open KeyRoot (Within)
open BuildFrame (buildPushRun buildPush_at buildTailRun buildTail_at saveOffset saved)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure Room (fp : Word) : Prop extends CoeffRoom fp where
  chainLow : 1049360 ≤ fp.toNat

theorem slot_nat {fp : Word} (r : Room fp) {d : ℕ} (hd : d ≤ 1056) :
    (back fp d).toNat = fp.toNat-d := by
  have a := r.chainLow
  have b := r.high
  simp only [back,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem slot_access {fp : Word} (r : Room fp) {d : ℕ} (h0 : 8 ≤ d) (hd : d ≤ 1056)
    (h8 : d%8=0) : accessValid (back fp d) 8 = true := by
  have a := r.chainLow
  have b := r.high
  have c := r.aligned
  apply accessValid_of_nat <;> rw [slot_nat r hd] <;> (try simp only [MEMORY_BYTES]) <;> omega

theorem slot_add {fp : Word} {d k : ℕ} (hd : d ≤ 1056) (hk : k ≤ d) :
    back fp d + BitVec.ofNat 64 k = back fp (d-k) := by
  unfold back
  rw [add_assoc,bv_ofNat_add,show 2^64-d+k = 2^64-(d-k) by omega]

theorem count_addr {l : ℕ} (hl : l < 4) :
    (BitVec.ofNat 64 (8*l)+lenBase .signer).toNat = 16773304+8*l := by
  interval_cases l <;> decide

theorem width_addr {l : ℕ} (hl : l < 4) :
    (BitVec.ofNat 64 (8*l)+widthBase .signer).toNat = 16773464+8*l := by
  interval_cases l <;> decide

theorem tree_addr {l : ℕ} (hl : l < 4) :
    (BitVec.ofNat 64 (8*l)+trBase .signer).toNat = 364528+8*l := by
  interval_cases l <;> decide

theorem cut_offset_addr {l : ℕ} (hl : l < 4) :
    (BitVec.ofNat 64 (8*l)+16773560#64).toNat = 16773560+8*l := by
  interval_cases l <;> decide

def layerOff : ℕ → ℕ
  | 0 => 57
  | 1 => 77
  | 2 => 99
  | _ => 120

def digitsAt (c : ℕ) : Word := BitVec.ofNat 64 (1887312+8*c)
def cutAt (l c : ℕ) : Word := BitVec.ofNat 64 (1887488+24*(layerOff l+c))

structure Digits (s : MachineState) (l : ℕ) (ds : List ℕ) : Prop where
  size : ds.length = L l
  bound : ∀ c < L l, ds.getD c 0 < w l
  data : ∀ c < L l, s.getMem (digitsAt c) = BitVec.ofNat 64 (ds.getD c 0)
  offset : s.getMem (BitVec.ofNat 64 (8*l)+16773560#64) = BitVec.ofNat 64 (layerOff l)

structure LeafInput (s : MachineState) (p : Pos) (l : ℕ) (fp : Word) (co ds : List ℕ) (keep : Bool) : Prop where
  pc : s.pc = 0x3010
  layerBound : l < 3
  room : Room fp
  stack : s.getReg .x2 = fp
  layer : s.getReg .x10 = BitVec.ofNat 64 l
  leaf : s.getReg .x11 = BitVec.ofNat 64 (HT.leaf p l)
  keepReg : s.getReg .x12 = if keep then 1 else 0
  tables : Meta .signer s p l
  coeff : CoeffAt s co
  coeffLen : s.getMem 362048 = BitVec.ofNat 64 co.length
  digits : keep = true → Digits s l ds
  digitFrame : keep = true → 1890368 ≤ fp.toNat-1056

def LeafFrame (s u : MachineState) (l : ℕ) (fp : Word) (keep : Bool) : Prop :=
  ∀ q : Word, (q.toNat < fp.toNat-1056 ∨ fp.toNat ≤ q.toNat) →
    (keep = false ∨ q.toNat < 1887488+24*layerOff l ∨ 1887488+24*(layerOff l+L l) ≤ q.toNat) →
      u.getMem q = s.getMem q

structure LeafReturn (s u : MachineState) (l : ℕ) (fp : Word) (keep : Bool) (leaf : Leaf) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = fp
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  node : (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds leaf.node
  frame : LeafFrame s u l fp keep
  chainCount : leaf.chains.length = L l
  cuts : keep = true → ∀ c < L l, NodeAt u (cutAt l c) (leaf.chains.getD c default).cut

/-- An empty endpoint list is used for the ordinary chains. Only the
final three chains require the folded walk. -/
def stepRate (es : List Node) : ℕ := if es.length = 0 then 171 else 226

def leafCost (l : ℕ) : ℕ :=
  62 + ((2253+171*(w l-1))*(L l-3) + ((2253+226*(w l-1))*3+231))

theorem leaf_limit {l : ℕ} (hl : l < 3) : leafCost l ≤ 400000 := by
  interval_cases l <;> decide

def LeafSpec : Prop :=
  ∀ {s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co ds : List ℕ} {keep : Bool},
    LeafInput s p l fp co ds keep →
    Within signImage s (buildLeafM p l co (if keep then ds else [])) (leafCost l)
      (fun u leaf => LeafReturn s u l fp keep leaf)

def Saved (s u : MachineState) (fp : Word) :=
  ∀ r ∈ BuildFrame.saved, u.getMem (back fp (saveOffset r)) = s.getReg r

theorem Saved.move {s u v : MachineState} {fp : Word} (h : Saved s u fp)
    (m : ∀ d : ℕ, 8 ≤ d → d ≤ 104 → v.getMem (back fp d) = u.getMem (back fp d)) : Saved s v fp := by
  intro r hr
  have bound : 8 ≤ saveOffset r ∧ saveOffset r ≤ 104 := by cases r <;> first | decide | contradiction
  exact (m _ bound.1 bound.2).trans (h r hr)

def pushed (s : MachineState) := buildPushRun.res.toState s

def pushMem (s : MachineState) (fp a : Word) : Word :=
  if a = back fp 104 then s.getReg .x27 else if a = back fp 96 then s.getReg .x26
  else if a = back fp 88 then s.getReg .x25 else if a = back fp 80 then s.getReg .x24
  else if a = back fp 72 then s.getReg .x23 else if a = back fp 64 then s.getReg .x22
  else if a = back fp 56 then s.getReg .x21 else if a = back fp 48 then s.getReg .x20
  else if a = back fp 40 then s.getReg .x19 else if a = back fp 32 then s.getReg .x18
  else if a = back fp 24 then s.getReg .x9 else if a = back fp 16 then s.getReg .x8
  else if a = back fp 8 then s.getReg .x1 else s.getMem a

theorem push_mem {s : MachineState} {fp : Word} (hsp : s.getReg .x2 = fp) (q : Word) :
    (pushed s).getMem q = pushMem s fp q := by
  simp only [pushed,Result.toState,SymState.toState_getMem,buildPushRun.res,memEval,Addr.eval,E.eval,
    hsp,pushMem,back]
  rfl

theorem push_saved {s : MachineState} {fp : Word} (r : Room fp) (hsp : s.getReg .x2 = fp) :
    Saved s (pushed s) fp := by
  have neq (i j : ℕ) (hi : i ≤ 104) (hj : j ≤ 104) (hne : i ≠ j) : back fp i ≠ back fp j := by
    rw [ne_eq,BitVec.toNat_eq,slot_nat r (by omega),slot_nat r (by omega)]
    have := r.chainLow
    omega
  intro reg hr
  rw [push_mem hsp,pushMem]
  cases reg <;> simp [BuildFrame.saved] at hr <;>
    dsimp only [saveOffset] <;>
    (repeat' first | rw [if_pos rfl] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))])

theorem pushed_steps {s : MachineState} {fp : Word} (r : Room fp) (hpc : s.pc = 0x3010) (hsp : s.getReg .x2 = fp) :
    Steps signImage s 15 15 (pushed s) := by
  have ob : buildPushRun.res.obligs s := by
    simp only [Result.obligs,buildPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp]
    exact ⟨slot_access r (d:=104) (by decide) (by decide) (by decide),
      slot_access r (d:=96) (by decide) (by decide) (by decide),
      slot_access r (d:=88) (by decide) (by decide) (by decide),
      slot_access r (d:=80) (by decide) (by decide) (by decide),
      slot_access r (d:=72) (by decide) (by decide) (by decide),
      slot_access r (d:=64) (by decide) (by decide) (by decide),
      slot_access r (d:=56) (by decide) (by decide) (by decide),
      slot_access r (d:=48) (by decide) (by decide) (by decide),
      slot_access r (d:=40) (by decide) (by decide) (by decide),
      slot_access r (d:=32) (by decide) (by decide) (by decide),
      slot_access r (d:=24) (by decide) (by decide) (by decide),
      slot_access r (d:=16) (by decide) (by decide) (by decide),
      slot_access r (d:=8) (by decide) (by decide) (by decide)⟩
  exact symRun_sound buildPushRun buildPush_at s hpc ob

structure Pushed (s u : MachineState) (fp : Word) : Prop where
  pc : u.pc = 0x304c
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = back fp 784
  saved : Saved s u fp
  regs : RegsPreserved [.x2,.x8] s u
  memory : ∀ q : Word, q.toNat < fp.toNat-104 ∨ fp.toNat ≤ q.toNat → u.getMem q = s.getMem q

theorem push {s : MachineState} {fp : Word} (r : Room fp) (hpc : s.pc = 0x3010) (hsp : s.getReg .x2 = fp) :
    ∃ u, Steps signImage s 15 15 u ∧ Pushed s u fp := by
  have stack : (pushed s).getReg .x2 = back fp 784 := by
    simp only [pushed,Result.toState,SymState.toState_getReg,buildPushRun.res,RegFile.get,E.eval,BinOp.eval,hsp]
    rfl
  have frame : (pushed s).getReg .x8 = fp := by
    simp only [pushed,Result.toState,SymState.toState_getReg,buildPushRun.res,RegFile.get,E.eval,hsp]
  refine ⟨pushed s,pushed_steps r hpc hsp,rfl,frame,stack,push_saved r hsp,SymState.regsPreserved rfl _ _,?_⟩
  intro q hq
  have away (d : ℕ) (h0 : 8 ≤ d) (hd : d ≤ 104) : q ≠ back fp d := by
    intro eq
    rw [eq,slot_nat r (by omega)] at hq
    have := r.chainLow
    omega
  rw [push_mem hsp,pushMem]
  repeat' rw [if_neg (away _ (by decide) (by decide))]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def walkSP (fp : Word) := back fp 784
def walkSrc (fp : Word) := back fp 136
def walkDst (fp : Word) := back fp 200
def endBase (fp : Word) := back fp 728

def Ends (s : MachineState) (fp : Word) (es : List Node) : Prop :=
  ∀ j, j < es.length → NodeAt s (endAddr (endBase fp) j) (es.getD j 0)

theorem end_slot {fp : Word} {j : ℕ} (hj : j < 22) :
    endAddr (endBase fp) j = back fp (728-24*j) := by
  unfold endAddr endBase
  exact slot_add (by decide) (by omega)

theorem end_limb {fp : Word} {j d : ℕ} (hj : j < 22) (hd : d < 3) :
    endAddr (endBase fp) j + BitVec.ofNat 64 (8*d) = back fp (728-24*j-8*d) := by
  rw [end_slot hj,slot_add (by omega) (by omega)]

theorem word_limb {fp : Word} {i d : ℕ} (hi : 24 ≤ i) (hb : i ≤ 1056) (hd : d < 3) :
    back fp i + BitVec.ofNat 64 (8*d) = back fp (i-8*d) := slot_add hb (by omega)

theorem safe_slot {fp : Word} (r : Room fp) {i : ℕ} (hi : 24 ≤ i) (hb : i ≤ 784) (h8 : i%8 = 0) :
    accessible (back fp i) ∧ Far (walkSP fp) (back fp i) := by
  have lo : (walkSP fp).toNat = fp.toNat-784 := slot_nat r (by decide)
  have h0 := slot_nat r (by omega : i ≤ 1056)
  have h1 : back fp i+8#64 = back fp (i-8) := word_limb (d:=1) hi (by omega) (by decide)
  have h2 : back fp i+16#64 = back fp (i-16) := word_limb (d:=2) hi (by omega) (by decide)
  have b := r.chainLow
  refine ⟨⟨slot_access r (by omega) (by omega) h8,?_,?_⟩,?_⟩
  · rw [h1]; exact slot_access r (by omega) (by omega) (by omega)
  · rw [h2]; exact slot_access r (by omega) (by omega) (by omega)
  · unfold Far Distant
    rw [h1,h2,lo,h0,slot_nat r (by omega : i-8 ≤ 1056),slot_nat r (by omega : i-16 ≤ 1056)]
    exact ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩

structure WalkArgs (s : MachineState) (p : Pos) (l j i last : ℕ) (fp : Word) (x : Node) : Prop where
  pc : s.pc = 0x3694
  stack : s.getReg .x2 = walkSP fp
  layer : s.getReg .x11 = BitVec.ofNat 64 l
  leaf : (s.getReg .x12).toNat = HT.leaf p l
  index : (s.getReg .x13).toNat = j
  start : (s.getReg .x14).toNat = i
  stop : (s.getReg .x15).toNat = last
  tables : Meta .signer s p l
  ends : s.getReg .x16 = endBase fp
  src : s.getReg .x17 = walkSrc fp
  dst : s.getReg .x10 = walkDst fp
  input : NodeAt s (walkSrc fp) x

theorem WalkArgs.incoming {s : MachineState} {p : Pos} {l j i last : ℕ} {fp : Word} {x : Node}
    (r : Room fp) (h : WalkArgs s p l j i last fp x) : Incoming .signer s p l j i last x := by
  have low := r.chainLow
  have high := r.high
  have aligned := r.aligned
  have data : (walkSP fp).toNat = fp.toNat-784 := slot_nat r (by decide)
  have src := safe_slot r (i:=136) (by decide) (by decide) (by decide)
  have dst := safe_slot r (i:=200) (by decide) (by decide) (by decide)
  refine ⟨h.pc,?_,?_,?_,h.layer,h.leaf,h.index,h.start,h.stop,h.tables,?_,?_,?_,?_,?_⟩
  · rw [h.stack]
    unfold Chains.Room
    rw [data]
    simp only [MEMORY_BYTES]
    omega
  · rw [h.stack,data]
    omega
  · rw [h.stack,data,show Caller.dataStart .signer = 16773168 by rfl]
    omega
  · rw [h.src];exact src.1
  · rw [h.dst];exact dst.1
  · rw [h.src];exact h.input
  · rw [h.stack,h.src];exact src.2
  · rw [h.stack,h.dst];exact dst.2

theorem end_untouched_src {fp : Word} (r : Room fp) {j d : ℕ} (hj : j < 22) (hd : d < 3) :
    untouched (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) (walkSrc fp) := by
  have lo := r.chainLow
  rw [end_limb hj hd]
  have src0 := slot_nat r (by decide : 136 ≤ 1056)
  have src1 : walkSrc fp+8#64 = back fp 128 := slot_add (by decide) (by decide)
  have src2 : walkSrc fp+16#64 = back fp 120 := slot_add (by decide) (by decide)
  unfold untouched
  change _ ≠ back fp 136 ∧ _ ≠ walkSrc fp+8#64 ∧ _ ≠ walkSrc fp+16#64
  rw [src1,src2]
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq,slot_nat r (by omega),slot_nat r (by decide)] <;> omega

theorem WalkArgs.endpoints {s : MachineState} {p : Pos} {l j i last : ℕ} {fp : Word} {x : Node} {es : List Node}
    (hl : l < 4) (r : Room fp) (h : WalkArgs s p l j i last fp x)
    (e : Ends s fp es) (he : es.length = L l-3) : Endpoints s l es := by
  refine ⟨he,?_⟩
  intro d hd
  have length : L l ≤ 22 := by interval_cases l <;> decide
  have hd' : d < 22 := by omega
  have a : accessible (endAddr (endBase fp) d) ∧ Far (walkSP fp) (endAddr (endBase fp) d) := by
    rw [end_slot hd']
    exact safe_slot r (by omega) (by omega) (by omega)
  simp only [h.ends,h.stack,h.src]
  refine ⟨a.1,a.2,?_,end_untouched_src r hd' (by decide : 1 < 3),
    end_untouched_src r hd' (by decide : 2 < 3),e d (by omega)⟩
  simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) by rfl,add_zero] using end_untouched_src r hd' (by decide : 0 < 3)

structure WalkDone (s u : MachineState) (fp : Word) (x : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  out : NodeAt u (walkDst fp) x
  frame : ∀ q : Word, Distant (walkSP fp) q → untouched q (walkSrc fp) → untouched q (walkDst fp) →
    u.getMem q = s.getMem q

theorem WalkArgs.finished {s u : MachineState} {p : Pos} {l j i last : ℕ} {fp : Word} {x y : Node}
    (h : WalkArgs s p l j i last fp x) (v : FinishedChain s u y) : WalkDone s u fp y := by
  refine ⟨v.pc,v.regs,?_,?_⟩
  · simpa only [h.dst] using v.out
  · intro q hq hsrc hdst
    exact v.mem q (by rw [h.stack];exact hq) (by rw [h.src];exact hsrc) (by rw [h.dst];exact hdst)

theorem walk {s : MachineState} {p : Pos} {l j i n : ℕ} {fp : Word} {x : Node} {es : List Node}
    (hl : l < 4) (hj : j < L l) (hn : i+n ≤ w l-1) (r : Room fp)
    (h : WalkArgs s p l j i (i+n) fp x) (e : Ends s fp es) (len : L l-3 ≤ j → es.length = L l-3) :
    Within signImage s (HT.walkM ask p l j es n i x) (71+stepRate es*n) (fun u y => WalkDone s u fp y) := by
  by_cases hc : j < L l-3
  · have le : 171*n ≤ stepRate es*n := Nat.mul_le_mul_right _ (by unfold stepRate;split <;> decide)
    have hb : w l-1 ≤ 128 := by interval_cases l <;> decide
    exact (Chains.ordinary (h.incoming r) hl hc (by omega) rfl es).conseq
      (by omega) (fun _ _ _ q _ => ⟨h.finished q.1,by have := q.2.2.2;omega⟩)
  · have nz : es.length ≠ 0 := by
      rw [len (by omega)]
      interval_cases l <;> decide
    rw [stepRate,if_neg nz]
    exact (Chains.folded (h.incoming r) hl (by omega) hj hn rfl (h.endpoints hl r e (len (by omega)))).conseq
      (by omega) (fun _ _ _ q _ => ⟨h.finished q.1,by have := q.2.2.2;omega⟩)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open BuildFrame (buildTailRun buildTail_at saveOffset)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def popped (s : MachineState) := buildTailRun.res.toState s

structure Returned (s u : MachineState) (fp : Word) (x : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = fp
  regs : ∀ r ∈ BuildFrame.saved, u.getReg r = s.getReg r
  node : (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds x

theorem pop_regs {s u : MachineState} {fp : Word} (hsp : u.getReg .x2 = back fp 784)
    (h : Saved s u fp) :
    ∀ r ∈ BuildFrame.saved, (popped u).getReg r = s.getReg r := by
  intro r hr
  have hs := h r hr
  cases r <;> simp [BuildFrame.saved] at hr <;>
    simp only [popped,Result.toState,SymState.toState_getReg,buildTailRun.res,RegFile.get,E.eval,
      BinOp.eval,hsp,back,add_assoc] <;> exact hs

theorem pop_stack {u : MachineState} {fp : Word} (hsp : u.getReg .x2 = back fp 784) :
    (popped u).getReg .x2 = fp := by
  have p : back fp 784 + 784#64 = back fp 0 := slot_add (by decide) (by decide)
  simp only [popped,Result.toState,SymState.toState_getReg,buildTailRun.res,RegFile.get,E.eval,
    BinOp.eval,hsp]
  change back fp 784+784#64 = fp
  rw [p]
  simp only [back,Nat.sub_zero,show BitVec.ofNat 64 (2^64) = (0:Word) by decide,add_zero]

theorem pop {s u : MachineState} {fp : Word} {x : Node} (r : Room fp) (hpc : u.pc = 0x3658)
    (hsp : u.getReg .x2 = back fp 784) (h : Saved s u fp)
    (node : (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds x) :
    ∃ v, Steps signImage u 15 15 v ∧ Returned s v fp x ∧ v.mem = u.mem := by
  have ho : buildTailRun.res.obligs u := by
    simp only [Result.obligs,buildTailRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hsp,back,add_assoc]
    exact ⟨slot_access r (d:=104) (by decide) (by decide) (by decide),
      slot_access r (d:=96) (by decide) (by decide) (by decide),
      slot_access r (d:=88) (by decide) (by decide) (by decide),
      slot_access r (d:=80) (by decide) (by decide) (by decide),
      slot_access r (d:=72) (by decide) (by decide) (by decide),
      slot_access r (d:=64) (by decide) (by decide) (by decide),
      slot_access r (d:=56) (by decide) (by decide) (by decide),
      slot_access r (d:=48) (by decide) (by decide) (by decide),
      slot_access r (d:=40) (by decide) (by decide) (by decide),
      slot_access r (d:=32) (by decide) (by decide) (by decide),
      slot_access r (d:=24) (by decide) (by decide) (by decide),
      slot_access r (d:=16) (by decide) (by decide) (by decide),
      slot_access r (d:=8) (by decide) (by decide) (by decide)⟩
  have hh : Steps signImage u 15 15 (popped u) := symRun_sound buildTailRun buildTail_at u hpc ho
  have rg := pop_regs hsp h
  refine ⟨popped u,hh,⟨?_,pop_stack hsp,rg,node⟩,rfl⟩
  change (popped u).getReg .x1 &&& ~~~1#64 = _
  rw [rg _ (by decide)]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open LeafFinish (loadLeafRun loadLeaf_at)
open Universal (treeSlot)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def endWord (fp : Word) (l i : ℕ) := back fp (728-24*(L l-3)-8*i)

def endTriple (s : MachineState) (fp : Word) (l j : ℕ) : Triple :=
  ⟨s.getMem (endWord fp l (3*j)),s.getMem (endWord fp l (3*j+1)),s.getMem (endWord fp l (3*j+2))⟩

def leafHeader (s : MachineState) (l : ℕ) : Word :=
  ((s.getReg .x18 <<< 8) ||| (s.getReg .x9 <<< 47) ||| (s.getMem (treeSlot l) <<< 10)) + 6#64

def packet (s : MachineState) (fp : Word) (l : ℕ) :=
  foldWords (leafHeader s l) 0 (endTriple s fp l 0) (endTriple s fp l 1) (endTriple s fp l 2)

theorem end_triple_layout {fp : Word} {l j : ℕ} (hl : l < 4) (hj : j < 3) :
    (endWord fp l (3*j),endWord fp l (3*j+1),endWord fp l (3*j+2)) =
      (endAddr (endBase fp) (L l-3+j),endAddr (endBase fp) (L l-3+j)+8#64,
        endAddr (endBase fp) (L l-3+j)+16#64) := by
  interval_cases l <;> interval_cases j <;> simp only [endWord,endAddr,endBase,back,L,add_assoc] <;> rfl

theorem end_triple_read {s : MachineState} {fp : Word} {l j : ℕ} {x : Node}
    (hl : l < 4) (hj : j < 3) (h : NodeAt s (endAddr (endBase fp) (L l-3+j)) x) :
    (endTriple s fp l j).Holds x := by
  have layout := end_triple_layout (fp:=fp) hl hj
  simp only [Prod.mk.injEq] at layout
  rw [endTriple,layout.1,layout.2.1,layout.2.2]
  exact h

structure LeafReady (s : MachineState) (p : Pos) (l : ℕ) (fp : Word) (ends : List Node) : Prop where
  pc : s.pc = 0x3520
  room : Room fp
  layerBound : l < 4
  stack : s.getReg .x2 = back fp 784
  frame : s.getReg .x8 = fp
  length : s.getMem (back fp 776) = BitVec.ofNat 64 (L l)
  layerOff : s.getMem (back fp 768) = BitVec.ofNat 64 (8*l)
  layer : s.getReg .x18 = BitVec.ofNat 64 l
  leaf : (s.getReg .x9).toNat = HT.leaf p l
  tree : (s.getMem (treeSlot l)).toNat = HT.tree p l
  first : (endTriple s fp l 0).Holds (ends.getD 0 0)
  second : (endTriple s fp l 1).Holds (ends.getD 1 0)
  third : (endTriple s fp l 2).Holds (ends.getD 2 0)

theorem packet_value {s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {ends : List Node}
    (h : LeafReady s p l fp ends) :
    S2795.Wire.packWords 8 (packet s fp l) = HT.leafBlock p l ends := by
  unfold packet HT.leafBlock
  apply fold_block h.first h.second h.third (by decide)
  have headEq : leafHeader s l = PathChains.leafHead (s.getReg .x18) (s.getReg .x9) (s.getMem (treeSlot l)) := by
    simp only [leafHeader,PathChains.leafHead,BitVec.or_comm (s.getReg .x18 <<< 8)]
  have layer : (s.getReg .x18).toNat = l := by
    rw [h.layer,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := h.layerBound;omega)]
  rw [headEq,PathChains.leaf_head h.layerBound layer h.leaf h.tree]
  simp

theorem load_ends_offset (fp : Word) (l i : ℕ) (hl : l < 4) (hi : i < 9) :
    fp + 18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< (5:ℕ)) -
        (BitVec.ofNat 64 (L l) <<< (3:ℕ))) + BitVec.ofNat 64 (2^64-(72-8*i)) = endWord fp l i := by
  interval_cases l <;> interval_cases i <;> simp only [endWord,back,L,add_assoc] <;> rfl

def loaded (s : MachineState) := loadLeafRun.res.toState s

structure LeafLoaded (s u : MachineState) (l : ℕ) (fp : Word) : Prop where
  pc : u.pc = 0x3570
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = s.getReg .x2
  leaf : u.getReg .x9 = s.getReg .x9
  layer : u.getReg .x18 = s.getReg .x18
  tree : u.getReg .x5 = s.getMem (treeSlot l)
  n0 : u.getReg .x10 = s.getMem (endWord fp l 0)
  n1 : u.getReg .x6 = s.getMem (endWord fp l 1)
  n2 : u.getReg .x17 = s.getMem (endWord fp l 2)
  n3 : u.getReg .x16 = s.getMem (endWord fp l 3)
  n4 : u.getReg .x15 = s.getMem (endWord fp l 4)
  n5 : u.getReg .x14 = s.getMem (endWord fp l 5)
  n6 : u.getReg .x13 = s.getMem (endWord fp l 6)
  n7 : u.getReg .x12 = s.getMem (endWord fp l 7)
  n8 : u.getReg .x11 = s.getMem (endWord fp l 8)
  memory : u.mem = s.mem

theorem endWord_access {fp : Word} {l i : ℕ} (r : Room fp) (hl : l < 4) (hi : i < 9) :
    accessValid (endWord fp l i) 8 = true := by
  have length : 20 ≤ L l ∧ L l ≤ 22 := by interval_cases l <;> decide
  unfold endWord
  exact slot_access r (by omega) (by omega) (by omega)

theorem leaf_load {s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {ends : List Node}
    (h : LeafReady s p l fp ends) :
    Steps signImage s 20 20 (loaded s) ∧ LeafLoaded s (loaded s) l fp := by
  have len : s.getMem (fp+18446744073709550840#64) = BitVec.ofNat 64 (L l) := h.length
  have off : s.getMem (fp+18446744073709550848#64) = BitVec.ofNat 64 (8*l) := h.layerOff
  have eq (i : ℕ) (hi : i < 9) :
      fp + 18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat%64)) -
        (BitVec.ofNat 64 (L l) <<< ((3#64).toNat%64))) + BitVec.ofNat 64 (2^64-(72-8*i)) = endWord fp l i :=
    load_ends_offset fp l i h.layerBound hi
  have target : BitVec.ofNat 64 (8*l)+364528#64 = treeSlot l := rfl
  have e0 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551544#64 = endWord fp l 0 := eq 0 (by decide)
  have e1 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551552#64 = endWord fp l 1 := eq 1 (by decide)
  have e2 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551560#64 = endWord fp l 2 := eq 2 (by decide)
  have e3 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551568#64 = endWord fp l 3 := eq 3 (by decide)
  have e4 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551576#64 = endWord fp l 4 := eq 4 (by decide)
  have e5 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551584#64 = endWord fp l 5 := eq 5 (by decide)
  have e6 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551592#64 = endWord fp l 6 := eq 6 (by decide)
  have e7 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551600#64 = endWord fp l 7 := eq 7 (by decide)
  have e8 : fp+18446744073709550888#64 + ((BitVec.ofNat 64 (L l) <<< ((5#64).toNat % 64)) -
      (BitVec.ofNat 64 (L l) <<< ((3#64).toNat % 64)))+18446744073709551608#64 = endWord fp l 8 := eq 8 (by decide)
  have tree : accessValid (treeSlot l) 8 = true := by
    have hl := h.layerBound
    interval_cases l <;> decide
  have ob : loadLeafRun.res.obligs s := by
    simp only [Result.obligs,loadLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.frame,len,off,target,e0,e1,e2,e3,e4,e5,e6,e7,e8]
    exact ⟨endWord_access h.room h.layerBound (i:=0) (by decide),
      endWord_access h.room h.layerBound (i:=1) (by decide),tree,
      slot_access h.room (d:=768) (by decide) (by decide) (by decide),
      endWord_access h.room h.layerBound (i:=2) (by decide),
      endWord_access h.room h.layerBound (i:=3) (by decide),
      endWord_access h.room h.layerBound (i:=4) (by decide),
      endWord_access h.room h.layerBound (i:=5) (by decide),
      endWord_access h.room h.layerBound (i:=6) (by decide),
      endWord_access h.room h.layerBound (i:=7) (by decide),
      endWord_access h.room h.layerBound (i:=8) (by decide),
      slot_access h.room (d:=776) (by decide) (by decide) (by decide)⟩
  refine ⟨symRun_sound loadLeafRun loadLeaf_at s h.pc ob,⟨rfl,h.frame,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩⟩
  all_goals
    simp only [loaded,Result.toState,SymState.toState_getReg,loadLeafRun.res,RegFile.get,E.eval,BinOp.eval,
      h.frame,len,off,target,e0,e1,e2,e3,e4,e5,e6,e7,e8]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open LeafFinish (emitLeafRun emitLeaf_at reduceLeafRun reduceLeaf_at)
open KeyRoot (Within)
open Universal (Outside treeSlot)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def emit (s : MachineState) := emitLeafRun.res.toState s
def sent (s : MachineState) := emit (loaded s)

theorem emit_steps {s u : MachineState} {l : ℕ} {fp : Word} (r : Room fp) (h : LeafLoaded s u l fp) :
    Steps signImage u 41 41 (emit u) := by
  apply symRun_sound emitLeafRun emitLeaf_at u h.pc
  simp only [Result.obligs,emitLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
  exact ⟨slot_access r (d:=144) (by decide) (by decide) (by decide),
    slot_access r (d:=152) (by decide) (by decide) (by decide),
    slot_access r (d:=160) (by decide) (by decide) (by decide),
    slot_access r (d:=168) (by decide) (by decide) (by decide),
    slot_access r (d:=176) (by decide) (by decide) (by decide),
    slot_access r (d:=184) (by decide) (by decide) (by decide),
    slot_access r (d:=192) (by decide) (by decide) (by decide),
    slot_access r (d:=200) (by decide) (by decide) (by decide)⟩

theorem emit_store {s u : MachineState} {l : ℕ} {fp : Word} (h : LeafLoaded s u l fp) (q : Word) :
    (emit u).getMem q = storeBlock s (walkDst fp) (packet s fp l) q := by
  simp only [emit,Result.toState,SymState.toState_getMem,emitLeafRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
    h.frame,h.leaf,h.layer,h.tree,h.n0,h.n1,h.n2,h.n3,h.n4,h.n5,h.n6,h.n7,h.n8,
    storeBlock,packet,foldWords,leafHeader,walkDst,back,add_assoc,endTriple,mix40,mix41,mix42,
    show (0:Word) = 0#64 from rfl,BitVec.or_zero]
  simp only [MachineState.getMem,h.memory,BitVec.or_comm]
  rfl

structure LeafReplied (s u : MachineState) (fp : Word) (ans : Answer) : Prop where
  pc : u.pc = 0x3618
  stack : u.getReg .x2 = walkSP fp
  frame : u.getReg .x8 = fp
  a0 : u.getMem (back fp 136) = ans.extractLsb' 0 64
  a1 : u.getMem (back fp 128) = b ans
  a2 : u.getMem (back fp 120) = c ans
  a3 : u.getMem (back fp 112) = d ans
  memory : ∀ q : Word, Outside fp q 200 104 → u.getMem q = s.getMem q

theorem untouched_stack {fp q : Word} (r : Room fp) {d : ℕ} (hd : d ≤ 200) (hl : 104 < d)
    (m : Outside fp q 200 104) : q ≠ back fp d := by
  intro eq
  unfold Outside at m
  rw [eq,slot_nat r (by omega)] at m
  have := r.chainLow
  omega

theorem hash_leaf {s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {ends : List Node}
    (h : LeafReady s p l fp ends) :
    Within signImage s (ask (HT.leafBlock p l ends)) 191 (fun u x => LeafReplied s u fp x) := by
  obtain ⟨ld,view⟩ := leaf_load h
  have step : Steps signImage s 61 61 (sent s) := ld.trans (emit_steps h.room view)
  have a0 : (sent s).getReg .x10 = walkDst fp := by
    simp only [sent,emit,Result.toState,SymState.toState_getReg,emitLeafRun.res,RegFile.get,E.eval,BinOp.eval,view.frame]
    rfl
  have a1 : (sent s).getReg .x11 = 64 := rfl
  have a2 : (sent s).getReg .x12 = walkSrc fp := by
    simp only [sent,emit,Result.toState,SymState.toState_getReg,emitLeafRun.res,RegFile.get,E.eval,BinOp.eval,view.frame]
    rfl
  have a5 : (sent s).getReg .x5 = 0 := rfl
  have safe (d : ℕ) (hi : d ≤ 200) :
      (back fp d).toNat = fp.toNat-d := slot_nat h.room (by omega)
  have low := h.room.chainLow
  have high := h.room.high
  have aln := h.room.aligned
  have src : (walkDst fp).toNat % 8 = 0 := by rw [walkDst,safe 200 (by decide)];omega
  have dst : (walkSrc fp).toNat % 8 = 0 := by rw [walkSrc,safe 136 (by decide)];omega
  have valid : hashArgumentsValid (sent s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 a0 a1 a2 (by decide) src _ dst _
    · rw [walkDst,safe 200 (by decide)];simp only [MEMORY_BYTES];omega
    · rw [walkSrc,safe 136 (by decide)];simp only [MEMORY_BYTES];omega
  have hstore : ∀ q : Word, (sent s).getMem q = storeBlock s (walkDst fp) (packet s fp l) q := emit_store view
  have hx : hashInput (sent s) = asQuery (HT.leafBlock p l ends) := by
    rw [read_block hstore src (by rw [walkDst,safe 200 (by decide)];omega) a0 a1,packet_value h]
  have he : fetch signImage (sent s) = some (.base .ECALL) := by
    unfold fetch
    rw [show (sent s).pc = 0x3614 from rfl]
    rfl
  refine (SimRun.steps_then step (SimRun.of_hash he a5 valid hx)).conseq (by decide) ?_
  rintro _ ans cost ⟨fee,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sent s) ans
  rw [a2,walkSrc,slot_add (d:=136) (k:=8) (by decide) (by decide),
    slot_add (d:=136) (k:=16) (by decide) (by decide),slot_add (d:=136) (k:=24) (by decide) (by decide)] at hw
  have rr := writeHash_getReg (sent s) ans
  refine ⟨⟨(writeHash_pc _ _).trans rfl,(rr _).trans h.stack,(rr _).trans h.frame,
    hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_⟩,le_rfl⟩
  intro q hq
  have eq0 : q ≠ walkSrc fp := untouched_stack h.room (by decide) (by decide) hq
  have eq1 (k : ℕ) (hi : k ≤ 24) : q ≠ walkSrc fp+BitVec.ofNat 64 k := by
    rw [walkSrc,slot_add (by decide) (by omega)]
    exact untouched_stack h.room (by omega) (by omega) hq
  have eq2 (k : ℕ) (hi : k ≤ 56) : q ≠ walkDst fp+BitVec.ofNat 64 k := by
    rw [walkDst,slot_add (by decide) (by omega)]
    exact untouched_stack h.room (by omega) (by omega) hq
  rw [writeHash_getMem_ne _ _ _ (by rw [a2];exact eq0)
    (by rw [a2];exact eq1 8 (by decide)) (by rw [a2];exact eq1 16 (by decide)) (by rw [a2];exact eq1 24 (by decide)),
    hstore,storeBlock,if_neg (eq2 56 (by decide)),if_neg (eq2 48 (by decide)),if_neg (eq2 40 (by decide)),
    if_neg (eq2 32 (by decide)),if_neg (eq2 24 (by decide)),if_neg (eq2 16 (by decide)),
    if_neg (eq2 8 (by decide)),if_neg (eq2 0 (by decide))]

theorem reduce_leaf {s u : MachineState} {fp : Word} {ans : Answer} (r : Room fp)
    (h : LeafReplied s u fp ans) :
    ∃ v, Steps signImage u 16 25 v ∧ v.pc = 0x3658 ∧ v.getReg .x2 = walkSP fp ∧
      (⟨v.getReg .x10,v.getReg .x11,0⟩ : Triple).Holds (reduce merkleRadix ans) ∧ v.mem = u.mem := by
  let v := reduceLeafRun.res.toState u
  have ho : reduceLeafRun.res.obligs u := by
    simp only [Result.obligs,reduceLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨slot_access r (d:=112) (by decide) (by decide) (by decide),
      slot_access r (d:=128) (by decide) (by decide) (by decide),
      slot_access r (d:=120) (by decide) (by decide) (by decide),
      slot_access r (d:=136) (by decide) (by decide) (by decide)⟩
  have hv := symRun_sound reduceLeafRun reduceLeaf_at u h.pc ho
  have e1 : u.getMem (fp+18446744073709551488#64) = b ans := h.a1
  have e2 : u.getMem (fp+18446744073709551496#64) = c ans := h.a2
  have e3 : u.getMem (fp+18446744073709551504#64) = d ans := h.a3
  have hm : v.getReg .x11 = (merkleHigh ans <<< 56) ||| (b ans &&& 0x00ffffffffffffff) := by
    simp only [v,Result.toState,SymState.toState_getReg,reduceLeafRun.res,RegFile.get,E.eval,
      BinOp.eval,h.frame,e1,e2,e3,show (8#64).toNat % 64 = 8 from rfl,show (56#64).toNat % 64 = 56 from rfl,
      show 135#64 = (135:Word) from rfl,merge_prefix,mask_mid]
    rfl
  have hl : v.getReg .x10 = ans.extractLsb' 0 64 := by
    simp only [v,Result.toState,SymState.toState_getReg,reduceLeafRun.res,RegFile.get,E.eval,h.frame]
    exact h.a0
  refine ⟨v,hv,rfl,h.stack,⟨?_,show (0:Word).toNat < 2 by decide⟩,rfl⟩
  change registers (v.getReg .x10) (v.getReg .x11) 0 = _
  rw [hl,hm,BitVec.or_comm]
  exact merkle ans

theorem finish {orig s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {ends : List Node}
    (h : LeafReady s p l fp ends) (save : Saved orig s fp) :
    Within signImage s (reduce merkleRadix <$> ask (HT.leafBlock p l ends)) 231
      (fun u x => Returned orig u fp x ∧ ∀ q : Word, Outside fp q 200 104 → u.getMem q = s.getMem q) := by
  have run := (hash_leaf h).map (reduce merkleRadix)
    (Q:=fun u x => ∃ ans, x = reduce merkleRadix ans ∧ LeafReplied s u fp ans)
    (fun _ ans post => ⟨ans,rfl,post⟩)
  refine run.suffix_steps (e:=40) ?_
  rintro v _ ⟨ans,rfl,hv⟩
  obtain ⟨w,hw,hpc,hsp,hx,hm⟩ := reduce_leaf h.room hv
  have hold : Saved orig w fp := by
    apply save.move
    intro d _ hi
    exact (congrFun hm (back fp d)).trans (hv.memory _ (Or.inr (by rw [slot_nat h.room (by omega)];omega)))
  obtain ⟨u,hu,hret,hmem⟩ := pop h.room hpc hsp hold hx
  exact ⟨u,31,40,hw.trans hu,by decide,by decide,hret,
    fun q hq => (congrFun hmem q).trans ((congrFun hm q).trans (hv.memory q hq))⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open LeafWalk (branchSparseRun branchSparse_at)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 1 instructions, 1 ordinary cycles. -/
def digBranchCode : List (BitVec 32) := [
  0x00098c63#32]

shrincs_block digBranchRun := symRun {noAlias := true} digBranchCode 0x3438#64 1

theorem digBranch_at : CodeAt signImage 0x3438#64 digBranchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def digLoadCode : List (BitVec 32) := [
  0x001cd537#32, 0xc5050513#32, 0x01650533#32, 0x00053503#32, 0x0080006f#32]

shrincs_block digLoadRun := symRun {noAlias := true} digLoadCode 0x343c#64 5

theorem digLoad_at : CodeAt signImage 0x343c#64 digLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def digZeroCode : List (BitVec 32) := [
  0x00000513#32]

shrincs_block digZeroRun := symRun {noAlias := true} digZeroCode 0x3450#64 1

theorem digZero_at : CodeAt signImage 0x3450#64 digZeroCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 17 instructions, 17 ordinary cycles. -/
def plainCallCode : List (BitVec 32) := [
  0xd1843583#32, 0x0005ba83#32, 0xfff54d13#32, 0x01aa8d33#32, 0xf6f43c23#32,
  0xf8e43023#32, 0xf8d43423#32, 0xf3840513#32, 0xd2840813#32, 0xf7840893#32,
  0x00090593#32, 0x00048613#32, 0x000a0693#32, 0x00000713#32, 0x000d0793#32,
  0x00000097#32, 0x204080e7#32]

shrincs_block plainCallRun := symRun {noAlias := true} plainCallCode 0x3454#64 17

theorem plainCall_at : CodeAt signImage 0x3454#64 plainCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def widthSource (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + widthBase .signer

structure ChainStart (s : MachineState) (p : Pos) (l c : ℕ) (fp : Word) (x : Node)
    (keep : Bool) (ds : List ℕ) : Prop where
  pc : s.pc = 0x342c
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = walkSP fp
  layer : s.getReg .x18 = BitVec.ofNat 64 l
  index : s.getReg .x20 = BitVec.ofNat 64 c
  leaf : s.getReg .x9 = BitVec.ofNat 64 (HT.leaf p l)
  keepReg : s.getReg .x19 = if keep then 1 else 0
  widthPtr : s.getMem (back fp 744) = widthSource l
  tables : Meta .signer s p l
  start : (⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩ : Triple).Holds x
  digits : keep = true → Digits s l ds

def digitSelect (keep : Bool) (ds : List ℕ) (c : ℕ) := if keep then ds.getD c 0 else 0

def BeforeWalkWrites : List Reg := [.x10,.x22]

structure Selected (s u : MachineState) (l c : ℕ) (keep : Bool) (ds : List ℕ) : Prop where
  pc : u.pc = 0x3454
  digit : u.getReg .x10 = BitVec.ofNat 64 (digitSelect keep ds c)
  indexOff : u.getReg .x22 = BitVec.ofNat 64 (8*c)
  regs : RegsPreserved BeforeWalkWrites s u
  memory : u.mem = s.mem

theorem digit_index (i : ℕ) :
    (BitVec.ofNat 64 i <<< (3:ℕ)) = BitVec.ofNat 64 (8*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 by rfl,
    BitVec.ofNat_mul_ofNat,Nat.mul_comm]

theorem choose_digit {s : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {x : Node}
    {keep : Bool} {ds : List ℕ} (hl : l < 3) (hc : c < L l) (h : ChainStart s p l c fp x keep ds) :
    ∃ u k, Steps signImage s k k u ∧ k ≤ 9 ∧ Selected s u l c keep ds := by
  let a := branchSparseRun.res.toState s
  let b := digBranchRun.res.toState a
  have ha : Steps signImage s 3 3 a := symRun_sound branchSparseRun branchSparse_at s h.pc (by trivial)
  have n3 : BitVec.ofNat 64 l ≠ 3#64 := by
    rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change ¬l=3
    omega
  have apc : a.pc = 0x3438 := by
    simp only [a,Result.toState,SymState.toState_pc,branchSparseRun.res,E.eval,CmpOp.eval,
      h.layer,beq_iff_eq,if_neg n3]
    rfl
  have hb : Steps signImage a 1 1 b := symRun_sound digBranchRun digBranch_at a apc (by trivial)
  have ak : a.getReg .x19 = if keep then 1 else 0 := h.keepReg
  have ai : b.getReg .x22 = BitVec.ofNat 64 (8*c) := by
    change s.getReg .x20 <<< ((3#64).toNat%64) = _
    rw [h.index]
    exact digit_index c
  have ar : RegsPreserved BeforeWalkWrites s a := SymState.regsPreserved rfl _ _
  have br : ∀ rr, b.getReg rr = a.getReg rr :=
    fun rr => SymState.regsPreserved (clob:=[]) rfl _ _ rr (by simp)
  cases keep with
  | false =>
    have bpc : b.pc = 0x3450 := by
      simp only [b,Result.toState,SymState.toState_pc,digBranchRun.res,E.eval,CmpOp.eval,ak]
      rfl
    let u := digZeroRun.res.toState b
    have hu : Steps signImage b 1 1 u := symRun_sound digZeroRun digZero_at b bpc (by trivial)
    have rr : RegsPreserved [.x10] b u := SymState.regsPreserved rfl _ _
    exact ⟨u,5,(ha.trans hb).trans hu,by decide,rfl,rfl,ai,
      fun r hr => (rr r (by cases r <;> simp_all [BeforeWalkWrites])).trans ((br r).trans (ar r hr)),rfl⟩
  | true =>
    have bpc : b.pc = 0x343c := by
      simp only [b,Result.toState,SymState.toState_pc,digBranchRun.res,E.eval,CmpOp.eval,ak]
      rfl
    let u := digLoadRun.res.toState b
    have loc : 1887312#64 + b.getReg .x22 = digitsAt c := by
      rw [ai,digitsAt,bv_ofNat_add]
    have loc' : b.getReg .x22 + 1887312#64 = digitsAt c := (add_comm _ _).trans loc
    have valid : accessValid (digitsAt c) 8 = true := by
      have le : L l ≤ 22 := by interval_cases l <;> decide
      have addr : (digitsAt c).toNat = 1887312+8*c := by unfold digitsAt;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      apply accessValid_of_nat <;> rw [addr] <;> (try simp only [MEMORY_BYTES]) <;> omega
    have ob : digLoadRun.res.obligs b := by
      simp only [Result.obligs,digLoadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,loc']
      exact valid
    have hu : Steps signImage b 5 5 u := symRun_sound digLoadRun digLoad_at b bpc ob
    have rr : RegsPreserved [.x10] b u := SymState.regsPreserved rfl _ _
    have value : u.getReg .x10 = BitVec.ofNat 64 (digitSelect true ds c) := by
      simp only [u,Result.toState,SymState.toState_getReg,digLoadRun.res,RegFile.get,E.eval,BinOp.eval,loc']
      exact (h.digits rfl).data c hc
    exact ⟨u,9,(ha.trans hb).trans hu,le_rfl,rfl,value,ai,
      fun r hr => (rr r (by cases r <;> simp_all [BeforeWalkWrites])).trans ((br r).trans (ar r hr)),rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def firstStop (l d : ℕ) := w l-1-d

theorem width_limit {l : ℕ} (hl : l < 4) : 0 < w l ∧ w l ≤ 66 := by interval_cases l <;> decide
theorem length_limit {l : ℕ} (hl : l < 4) : 20 ≤ L l ∧ L l ≤ 22 := by interval_cases l <;> decide

theorem stop_word {l d : ℕ} (hl : l < 4) (hd : d < w l) :
    BitVec.ofNat 64 (w l) + ~~~(BitVec.ofNat 64 d) = BitVec.ofNat 64 (firstStop l d) := by
  have b := width_limit hl
  rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_not,BitVec.toNat_ofNat,BitVec.toNat_ofNat,firstStop,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w l < 2^64),Nat.mod_eq_of_lt (by omega : d < 2^64),
    Nat.mod_eq_of_lt (by omega : w l-1-d < 2^64)]
  omega

def SourceMem (s : MachineState) (fp : Word) (x : Triple) (q : Word) :=
  if q = back fp 120 then x.high else if q = back fp 128 then x.middle else if q = back fp 136 then x.low else s.getMem q

theorem source_read {s u : MachineState} {fp : Word} {t : Triple} {x : Node} (h : t.Holds x)
    (r : Room fp) (m : ∀ q, u.getMem q = SourceMem s fp t q) : NodeAt u (walkSrc fp) x := by
  have q0 := slot_nat r (by decide : 136 ≤ 1056)
  have q1 := slot_nat r (by decide : 128 ≤ 1056)
  have q2 := slot_nat r (by decide : 120 ≤ 1056)
  have n0 : back fp 136 ≠ back fp 128 := by rw [ne_eq,BitVec.toNat_eq,q0,q1];have := r.chainLow;omega
  have n1 : back fp 136 ≠ back fp 120 := by rw [ne_eq,BitVec.toNat_eq,q0,q2];have := r.chainLow;omega
  have n2 : back fp 128 ≠ back fp 120 := by rw [ne_eq,BitVec.toNat_eq,q1,q2];have := r.chainLow;omega
  rw [NodeAt,walkSrc,slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide),
    m,m,m,SourceMem,SourceMem,SourceMem,if_neg n1,if_neg n0,if_pos rfl,if_neg n2,if_pos rfl,if_pos rfl]
  exact h

theorem source_outside {s u : MachineState} {fp : Word} {t : Triple} {q : Word}
    (m : ∀ q, u.getMem q = SourceMem s fp t q) (a : untouched q (walkSrc fp)) : u.getMem q = s.getMem q := by
  unfold untouched walkSrc at a
  rw [slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide)] at a
  rw [m,SourceMem,if_neg a.2.2,if_neg a.2.1,if_neg a.1]

theorem outside_src {fp q : Word} (r : Room fp)
    (hq : q.toNat < fp.toNat-136 ∨ fp.toNat-112 ≤ q.toNat) : untouched q (walkSrc fp) := by
  unfold untouched walkSrc
  rw [slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide)]
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq,slot_nat r (by decide)] at hq <;>
    have := r.chainLow <;> omega

theorem meta_after_src {s u : MachineState} {p : Pos} {l : ℕ} {fp : Word} {t : Triple} (r : Room fp)
    (hl : l < 4) (m : ∀ q, u.getMem q = SourceMem s fp t q) (h : Meta .signer s p l) :
    Meta .signer u p l := by
  have low := r.chainLow
  have high := r.high
  constructor
  · rw [source_outside m (outside_src r (Or.inr (by rw [count_addr hl];omega)))]
    exact h.len
  · rw [source_outside m (outside_src r (Or.inr (by rw [width_addr hl];omega)))]
    exact h.width
  · rw [source_outside m (outside_src r (Or.inl (by rw [tree_addr hl];omega)))]
    exact h.tree

def plain (s : MachineState) := plainCallRun.res.toState s

def PlainWrites : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x21,.x22,.x26]

structure FirstCalled (s u : MachineState) (p : Pos) (l c n : ℕ) (fp : Word) (x : Node) : Prop where
  args : WalkArgs u p l c 0 n fp x
  ret : u.getReg .x1 = 0x3498
  width : u.getReg .x21 = BitVec.ofNat 64 (w l)
  stop : u.getReg .x26 = BitVec.ofNat 64 n
  stride : u.getReg .x22 = BitVec.ofNat 64 (8*c)
  regs : RegsPreserved PlainWrites s u
  memory : ∀ q, u.getMem q = SourceMem s fp ⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩ q

theorem first_call {s : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {x : Node}
    {keep : Bool} {ds : List ℕ} (hl : l < 3) (hc : c < L l) (r : Room fp)
    (h : ChainStart s p l c fp x keep ds) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 26 ∧ FirstCalled s u p l c (firstStop l (digitSelect keep ds c)) fp x := by
  obtain ⟨v,n,hv,hn,cv⟩ := choose_digit hl hc h
  have hf := (cv.regs _ (by decide)).trans h.frame
  have wd : v.getMem (fp+18446744073709550872#64) = widthSource l :=
    (congrFun cv.memory _).trans h.widthPtr
  have wdval : v.getMem (widthSource l) = BitVec.ofNat 64 (w l) :=
    (congrFun cv.memory _).trans h.tables.width
  have ob : plainCallRun.res.obligs v := by
    simp only [Result.obligs,plainCallRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hf,wd,show (0#64) = (0:Word) by rfl,add_zero]
    exact ⟨slot_access r (d:=120) (by decide) (by decide) (by decide),
      slot_access r (d:=128) (by decide) (by decide) (by decide),
      slot_access r (d:=136) (by decide) (by decide) (by decide),
      by interval_cases l <;> decide,slot_access r (d:=744) (by decide) (by decide) (by decide)⟩
  have hu : Steps signImage v 17 17 (plain v) := symRun_sound plainCallRun plainCall_at v cv.pc ob
  have a15 := cv.regs .x15 (by decide)
  have a14 := cv.regs .x14 (by decide)
  have a13 := cv.regs .x13 (by decide)
  have mem (q : Word) : (plain v).getMem q = SourceMem s fp ⟨s.getReg .x15,s.getReg .x14,s.getReg .x13⟩ q := by
    simp only [plain,Result.toState,SymState.toState_getMem,plainCallRun.res,memEval,Addr.eval,E.eval,hf,
      a15,a14,a13,SourceMem,back]
    simp only [MachineState.getMem,cv.memory]
    rfl
  have hl' : l < 4 := by omega
  have dw : digitSelect keep ds c < w l := by
    cases keep with
    | false => exact (width_limit hl').1
    | true => exact (h.digits rfl).bound c hc
  have stop : (plain v).getReg .x26 = BitVec.ofNat 64 (firstStop l (digitSelect keep ds c)) := by
    simp only [plain,Result.toState,SymState.toState_getReg,plainCallRun.res,RegFile.get,E.eval,BinOp.eval,
      hf,wd,wdval,cv.digit]
    rw [show 18446744073709551615#64 = BitVec.allOnes 64 by rfl,BitVec.xor_allOnes]
    exact stop_word hl' dw
  have width : (plain v).getReg .x21 = BitVec.ofNat 64 (w l) := by
    simp only [plain,Result.toState,SymState.toState_getReg,plainCallRun.res,RegFile.get,E.eval,BinOp.eval,hf,wd,wdval]
  have idx : (v.getReg .x20).toNat = c := by
    rw [(cv.regs _ (by decide)).trans h.index,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := (length_limit hl').2;omega)]
  have leaf : (v.getReg .x9).toNat = HT.leaf p l := by
    rw [(cv.regs _ (by decide)).trans h.leaf,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := Address.leaf_lt p l;omega)]
  have pr : RegsPreserved [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x21,.x26] v (plain v) :=
    SymState.regsPreserved rfl _ _
  have a15' : ((plain v).getReg .x15).toNat = firstStop l (digitSelect keep ds c) := by
    change ((plain v).getReg .x26).toNat = _
    rw [stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (width_limit hl').2;unfold firstStop;omega)]
  refine ⟨plain v,_,hv.trans hu,by omega,
    ⟨⟨rfl,(cv.regs _ (by decide)).trans h.stack,(cv.regs _ (by decide)).trans h.layer,
      leaf,idx,rfl,a15',meta_after_src r hl' mem h.tables,?_,?_,?_,source_read h.start r mem⟩,
    rfl,width,stop,cv.indexOff,cv.regs.trans pr (by decide) (by decide),mem⟩⟩
  all_goals
    simp only [plain,Result.toState,SymState.toState_getReg,plainCallRun.res,RegFile.get,E.eval,BinOp.eval,hf]
    rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 4 instructions, 4 ordinary cycles. -/
def lowerNoKeepCode : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x06098a63#32]

shrincs_block lowerNoKeepRun := symRun {noAlias := true} lowerNoKeepCode 0x3498#64 4

theorem lowerNoKeep_at : CodeAt signImage 0x3498#64 lowerNoKeepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def lowerKeepCode : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32]

shrincs_block lowerKeepRun := symRun {noAlias := true} lowerKeepCode 0x350c#64 3

theorem lowerKeep_at : CodeAt signImage 0x350c#64 lowerKeepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def endJumpCode : List (BitVec 32) := [
  0x00058d37#32, 0xdadff06f#32]

shrincs_block endJumpRun := symRun {noAlias := true} endJumpCode 0x3518#64 2

theorem endJump_at : CodeAt signImage 0x3518#64 endJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 8 instructions, 8 ordinary cycles. -/
def lowerEndCode : List (BitVec 32) := [
  0x005a1a13#32, 0x416a06b3#32, 0xd2840713#32, 0x00d706b3#32, 0x00a6b023#32,
  0x00b6b423#32, 0x00c6b823#32, 0x239b8e63#32]

shrincs_block lowerEndRun := symRun {noAlias := true} lowerEndCode 0x32c8#64 8

theorem lowerEnd_at : CodeAt signImage 0x32c8#64 lowerEndCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def OutClobber : List Reg := [.x10,.x11,.x12]

def returnPC (keep : Bool) : Word := if keep then 0x350c else 0x3498

structure WalkOutput (s : MachineState) (l c : ℕ) (fp : Word) (keep : Bool) (x : Node) : Prop where
  pc : s.pc = returnPC keep
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = walkSP fp
  index : s.getReg .x20 = BitVec.ofNat 64 c
  indexOff : s.getReg .x22 = BitVec.ofNat 64 (8*c)
  count : s.getReg .x23 = BitVec.ofNat 64 (c+1)
  size : s.getReg .x25 = BitVec.ofNat 64 (L l)
  keepReg : s.getReg .x19 = if keep then 1 else 0
  result : NodeAt s (walkDst fp) x

def loadedTriple (s : MachineState) : Triple := ⟨s.getReg .x10,s.getReg .x11,s.getReg .x12⟩

structure OutLoaded (s u : MachineState) (l c : ℕ) (fp : Word) (x : Node) : Prop where
  pc : u.pc = 0x3518
  value : (loadedTriple u).Holds x
  frame : u.getReg .x8 = fp
  index : u.getReg .x20 = BitVec.ofNat 64 c
  indexOff : u.getReg .x22 = BitVec.ofNat 64 (8*c)
  count : u.getReg .x23 = BitVec.ofNat 64 (c+1)
  size : u.getReg .x25 = BitVec.ofNat 64 (L l)
  regs : RegsPreserved OutClobber s u
  mem : u.mem = s.mem

theorem output_load {s : MachineState} {l c : ℕ} {fp : Word} {keep : Bool} {x : Node}
    (r : Room fp) (h : WalkOutput s l c fp keep x) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 4 ∧ OutLoaded s u l c fp x := by
  have a0 := slot_access r (d:=200) (by decide) (by decide) (by decide)
  have a1 := slot_access r (d:=192) (by decide) (by decide) (by decide)
  have a2 := slot_access r (d:=184) (by decide) (by decide) (by decide)
  have value : (⟨s.getMem (back fp 200),s.getMem (back fp 192),s.getMem (back fp 184)⟩ : Triple).Holds x := by
    have z := h.result
    unfold NodeAt walkDst at z
    rw [slot_add (d:=200) (k:=8) (by decide) (by decide),
      slot_add (d:=200) (k:=16) (by decide) (by decide)] at z
    exact z
  cases keep with
  | false =>
    let u := lowerNoKeepRun.res.toState s
    have ob : lowerNoKeepRun.res.obligs s := by
      simp only [Result.obligs,lowerNoKeepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
      exact ⟨a2,a1,a0⟩
    have step : Steps signImage s 4 4 u := symRun_sound lowerNoKeepRun lowerNoKeep_at s h.pc ob
    have pc : u.pc = 0x3518 := by
      simp only [u,Result.toState,SymState.toState_pc,lowerNoKeepRun.res,E.eval,CmpOp.eval,
        h.keepReg]
      rfl
    have out : (loadedTriple u).Holds x := by
      simp only [loadedTriple,u,Result.toState,SymState.toState_getReg,lowerNoKeepRun.res,RegFile.get,
        E.eval,BinOp.eval,h.frame]
      exact value
    exact ⟨u,4,step,le_rfl,pc,out,h.frame,h.index,h.indexOff,h.count,h.size,SymState.regsPreserved rfl _ _,rfl⟩
  | true =>
    let u := lowerKeepRun.res.toState s
    have ob : lowerKeepRun.res.obligs s := by
      simp only [Result.obligs,lowerKeepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
      exact ⟨a2,a1,a0⟩
    have step : Steps signImage s 3 3 u := symRun_sound lowerKeepRun lowerKeep_at s h.pc ob
    have out : (loadedTriple u).Holds x := by
      simp only [loadedTriple,u,Result.toState,SymState.toState_getReg,lowerKeepRun.res,RegFile.get,
        E.eval,BinOp.eval,h.frame]
      exact value
    exact ⟨u,3,step,by decide,rfl,out,h.frame,h.index,h.indexOff,h.count,h.size,SymState.regsPreserved rfl _ _,rfl⟩

def setEnd (s : MachineState) (fp : Word) (c : ℕ) (t : Triple) (q : Word) : Word :=
  if q = endAddr (endBase fp) c+16#64 then t.high else
  if q = endAddr (endBase fp) c+8#64 then t.middle else
  if q = endAddr (endBase fp) c then t.low else s.getMem q

def EndWrites : List Reg := [.x10,.x11,.x12,.x13,.x14,.x20,.x26]

structure EndWritten (s u : MachineState) (l c : ℕ) (fp : Word) (x : Node) : Prop where
  pc : u.pc = if c+1 = L l then 0x3520 else 0x32e8
  tableReg : u.getReg .x26 = 360448
  value : NodeAt u (endAddr (endBase fp) c) x
  regs : RegsPreserved EndWrites s u
  memory : ∀ q, untouched q (endAddr (endBase fp) c) → u.getMem q = s.getMem q

theorem end_encoding (c : ℕ) :
    (BitVec.ofNat 64 c <<< (5:ℕ)) - BitVec.ofNat 64 (8*c) = BitVec.ofNat 64 (24*c) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 5 = BitVec.ofNat 64 32 by rfl,
    show 8*c = c*8 by omega,BitVec.ofNat_mul c 8,← BitVec.mul_sub,
    show BitVec.ofNat 64 32-BitVec.ofNat 64 8 = BitVec.ofNat 64 24 by rfl,
    ← BitVec.ofNat_mul,Nat.mul_comm]

theorem end_read_mid {s u : MachineState} {fp : Word} {c : ℕ} {x : Node} {t : Triple}
    (r : Room fp) (hc : c < 22) (h : t.Holds x) (mem : ∀ q, u.getMem q = setEnd s fp c t q) :
    NodeAt u (endAddr (endBase fp) c) x := by
  let a := endAddr (endBase fp) c
  have lo : a.toNat = fp.toNat-(728-24*c) := by dsimp only [a];rw [end_slot hc,slot_nat r (by omega)]
  have mid : (a+8#64).toNat = fp.toNat-(728-24*c-8) := by
    dsimp only [a]
    rw [end_limb hc (by decide : 1 < 3),slot_nat r (by omega)]
  have high : (a+16#64).toNat = fp.toNat-(728-24*c-16) := by
    dsimp only [a]
    rw [end_limb hc (by decide : 2 < 3),slot_nat r (by omega)]
  have n0 : a ≠ a+8#64 := by rw [ne_eq,BitVec.toNat_eq,lo,mid];have := r.chainLow;omega
  have n1 : a ≠ a+16#64 := by rw [ne_eq,BitVec.toNat_eq,lo,high];have := r.chainLow;omega
  have n2 : a+8#64 ≠ a+16#64 := by rw [ne_eq,BitVec.toNat_eq,mid,high];have := r.chainLow;omega
  change (⟨u.getMem a,u.getMem (a+8#64),u.getMem (a+16#64)⟩ : Triple).Holds x
  simp only [mem,setEnd,show endAddr (endBase fp) c = a from rfl, n0,n1,n2,if_false,if_true,eq_self]
  exact h


theorem write_end {s : MachineState} {l c : ℕ} {fp : Word} {keep : Bool} {x : Node}
    (hl : l < 3) (hc : c < L l) (r : Room fp) (h : WalkOutput s l c fp keep x) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 14 ∧ EndWritten s u l c fp x := by
  obtain ⟨v,n,hv,hn,cv⟩ := output_load r h
  let w := endJumpRun.res.toState v
  let u := lowerEndRun.res.toState w
  have hw : Steps signImage v 2 2 w := symRun_sound endJumpRun endJump_at v cv.pc (by trivial)
  have t0 : w.getReg .x8 = fp := cv.frame
  have t1 : w.getReg .x20 = BitVec.ofNat 64 c := cv.index
  have t2 : w.getReg .x22 = BitVec.ofNat 64 (8*c) := cv.indexOff
  have ea : (fp+18446744073709550888#64) +
      ((w.getReg .x20 <<< ((5#64).toNat % 64))-w.getReg .x22) = endAddr (endBase fp) c := by
    rw [t1,t2,show (5#64).toNat % 64 = 5 by rfl,end_encoding]
    rfl
  have small : c < 22 := hc.trans_le (length_limit (by omega : l < 4)).2
  have i0 := end_slot (fp:=fp) small
  have i1 : endAddr (endBase fp) c+8#64 = back fp (728-24*c-8) := end_limb small (by decide : 1 < 3)
  have i2 : endAddr (endBase fp) c+16#64 = back fp (728-24*c-16) := end_limb small (by decide : 2 < 3)
  have ho : lowerEndRun.res.obligs w := by
    simp only [Result.obligs,lowerEndRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,t0,ea,
      show (0#64) = (0:Word) by rfl,add_zero]
    rw [i2,i1,i0]
    exact ⟨slot_access r (by omega) (by omega) (by omega),
      slot_access r (by omega) (by omega) (by omega),slot_access r (by omega) (by omega) (by omega)⟩
  have hu : Steps signImage w 8 8 u := symRun_sound lowerEndRun lowerEnd_at w (by rfl) ho
  have memcpy : ∀ q, u.getMem q = setEnd v fp c (loadedTriple v) q := by
    intro q
    have eq : w.mem = v.mem := rfl
    have a0 : w.getReg .x10 = v.getReg .x10 := rfl
    have a1 : w.getReg .x11 = v.getReg .x11 := rfl
    have a2 : w.getReg .x12 = v.getReg .x12 := rfl
    dsimp only [u]
    rw [Result.toState,SymState.toState_getMem]
    simp only [lowerEndRun.res,memEval,Addr.eval,E.eval,BinOp.eval,t0,ea,
      show (0#64) = (0:Word) by rfl,add_zero,setEnd,loadedTriple,a0,a1,a2]
    simp only [MachineState.getMem,eq]
  have nsz : w.getReg .x23 = w.getReg .x25 ↔ c+1 = L l := by
    have t3 : w.getReg .x23 = BitVec.ofNat 64 (c+1) := cv.count
    have t4 : w.getReg .x25 = BitVec.ofNat 64 (L l) := cv.size
    rw [t3,t4,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c+1<2^64),Nat.mod_eq_of_lt (by have := (length_limit (by omega : l<4)).2;omega)]
  have rc : RegsPreserved [.x26] v w := SymState.regsPreserved rfl _ _
  have re : RegsPreserved [.x13,.x14,.x20] w u := SymState.regsPreserved rfl _ _
  refine ⟨u,_,(hv.trans hw).trans hu,by omega,?_,rfl,end_read_mid r small cv.value memcpy,
    cv.regs.trans (rc.trans (c := EndWrites) re (by decide) (by decide)) (by decide) (by decide),?_⟩
  · simp only [u,Result.toState,SymState.toState_pc,lowerEndRun.res,E.eval,CmpOp.eval,beq_iff_eq,nsz]
    rfl
  · intro q hq
    rw [memcpy,setEnd,if_neg hq.2.2,if_neg hq.2.1,if_neg hq.1]
    exact congrFun cv.mem q

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (startOf)
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def LocalSafe (q fp : Word) (c : ℕ) : Prop :=
  Distant (walkSP fp) q ∧ untouched q (walkSrc fp) ∧ untouched q (walkDst fp) ∧
    untouched q (endAddr (endBase fp) c)

def KeptRegs : List Reg := [.x2,.x8,.x9,.x18,.x19,.x23,.x24,.x25,.x27]

structure ChainStored (s u : MachineState) (l c : ℕ) (fp : Word) (a : Chain) : Prop where
  pc : u.pc = if c+1 = L l then 0x3520 else 0x32e8
  coeffBase : u.getReg .x26 = 360448
  endpoint : NodeAt u (endAddr (endBase fp) c) a.last
  regs : ∀ r ∈ KeptRegs, u.getReg r = s.getReg r
  frame : ∀ q : Word, LocalSafe q fp c → u.getMem q = s.getMem q

theorem source_preserves_ends {s u : MachineState} {l : ℕ} {fp : Word} {es : List Node} {t : Triple}
    (hl : l < 4) (r : Room fp) (hLen : es.length ≤ L l) (h : Ends s fp es)
    (mem : ∀ q, u.getMem q = SourceMem s fp t q) : Ends u fp es := by
  intro j hj
  have js : j < 22 := hj.trans_le (hLen.trans (length_limit hl).2)
  have h0 : untouched (endAddr (endBase fp) j) (walkSrc fp) := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using end_untouched_src r js (by decide : 0<3)
  have h1 : untouched (endAddr (endBase fp) j+8#64) (walkSrc fp) := end_untouched_src r js (by decide : 1<3)
  have h2 : untouched (endAddr (endBase fp) j+16#64) (walkSrc fp) := end_untouched_src r js (by decide : 2<3)
  rw [NodeAt,source_outside mem h0,source_outside mem h1,source_outside mem h2]
  exact h j hj

theorem first_no_keep {s : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {es : List Node} {x : Node}
    (h : ChainStart s p l c fp x false []) (hl : l < 3) (hc : c < L l) (r : Room fp)
    (count : s.getReg .x23 = BitVec.ofNat 64 (c+1)) (size : s.getReg .x25 = BitVec.ofNat 64 (L l))
    (ends : Ends s fp es) (hLen : es.length ≤ L l) (fold : L l-3 ≤ c → es.length = L l-3) :
    Within signImage s ((fun y => (⟨y,y,[]⟩ : Chain)) <$> HT.walkM ask p l c es (w l-1) 0 x)
      (111+stepRate es*(w l-1)) (fun u a => ChainStored s u l c fp a) := by
  obtain ⟨v,n,hv,hn,f⟩ := first_call hl hc r h
  have hl' : l < 4 := by omega
  have a : WalkArgs v p l c 0 (0+(w l-1)) fp x := by
    simpa only [firstStop,digitSelect,Bool.false_eq_true,if_false,Nat.sub_zero,Nat.zero_add] using f.args
  have en := source_preserves_ends hl' r hLen ends f.memory
  have one := walk hl' hc (by simp) r a en fold
  have withArgs := Within.prefix_steps hv one (e:=26) hn hn
  have withValue := withArgs.map (fun y => (⟨y,y,[]⟩ : Chain))
    (Q:=fun u a => ∃ y, a = ⟨y,y,[]⟩ ∧ WalkDone v u fp y)
    (fun _ y z => ⟨y,rfl,z⟩)
  have ender := withValue.suffix_steps (e:=14) (Q:=fun u a => ChainStored s u l c fp a) (by
    rintro w _ ⟨y,rfl,z⟩
    have rr (r : Reg) (hp : r ∈ FtsVerify.preserved) (hc : r ∉ PlainWrites) :
        w.getReg r = s.getReg r := (z.regs r hp).trans (f.regs r hc)
    have out : WalkOutput w l c fp false y :=
      ⟨by rw [z.pc,f.ret];rfl,(rr _ (by decide) (by decide)).trans h.frame,
        (rr _ (by decide) (by decide)).trans h.stack,(rr _ (by decide) (by decide)).trans h.index,
        (z.regs _ (by decide)).trans f.stride,(rr _ (by decide) (by decide)).trans count,
        (rr _ (by decide) (by decide)).trans size,(rr _ (by decide) (by decide)).trans h.keepReg,z.out⟩
    obtain ⟨u,k,hu,hk,cw⟩ := write_end hl hc r out
    refine ⟨u,k,k,hu,hk,hk,cw.pc,cw.tableReg,cw.value,?_,?_⟩
    · intro r hr
      exact (cw.regs r (by cases r <;> simp_all [EndWrites,KeptRegs])).trans
        (rr r (by cases r <;> simp_all [FtsVerify.preserved,KeptRegs]) (by cases r <;> simp_all [PlainWrites,KeptRegs]))
    · rintro q ⟨d,sp,dp,en⟩
      exact (cw.memory q en).trans ((z.frame q d sp dp).trans (source_outside f.memory sp)))
  exact ender.weaken (by omega) (fun _ _ z => z)

theorem chain_no_keep {s : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {co : List ℕ} {es : List Node}
    (h : ChainStart s p l c fp (startOf co (HT.leaf p l) c) false []) (hl : l < 3) (hc : c < L l) (r : Room fp)
    (count : s.getReg .x23 = BitVec.ofNat 64 (c+1)) (size : s.getReg .x25 = BitVec.ofNat 64 (L l))
    (ends : Ends s fp es) (hLen : es.length ≤ L l) (fold : L l-3 ≤ c → es.length = L l-3) :
    Within signImage s (chainM p l co [] es c)
      (111+stepRate es*(w l-1)) (fun u a => ChainStored s u l c fp a) := by
  rw [LowerArithmetic.no_keep_shape p l co es c hl,bind_pure_comp]
  exact first_no_keep h hl hc r count size ends hLen fold

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open LeafBuild (initLeafRun initLeaf_at)
open LeafHorner (EvalStart CoeffAt coeffPtr coeff_addr coeff_mid coeff_high)
open KeyRoot.Field (mask57)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def countSource (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + lenBase .signer
def cutOffsetSource (l : ℕ) : Word := BitVec.ofNat 64 (8*l) + 16773560#64
def termWord (i : ℕ) : Word := BitVec.ofNat 64 (22*(i%12))

structure ConfigIn (s : MachineState) (fp : Word) (l i : ℕ) (keep : Bool) : Prop where
  pc : s.pc = 0x304c
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = back fp 784
  layer : s.getReg .x10 = BitVec.ofNat 64 l
  leaf : s.getReg .x11 = BitVec.ofNat 64 i
  keepReg : s.getReg .x12 = if keep then 1 else 0
  count : s.getMem (countSource l) = BitVec.ofNat 64 (L l)

def configured (s : MachineState) := initLeafRun.res.toState s

def localMemory (s : MachineState) (fp : Word) (l i : ℕ) (q : Word) : Word :=
  if q = back fp 752 then (BitVec.ofNat 64 i *3696#64 +364560#64)
  else if q = back fp 776 then BitVec.ofNat 64 (L l)
  else if q = back fp 760 then cutOffsetSource l
  else if q = back fp 768 then BitVec.ofNat 64 (8*l)
  else if q = back fp 744 then widthSource l
  else if q = back fp 736 then termWord i
  else s.getMem q

theorem configMemory {s : MachineState} {fp : Word} {l i : ℕ} {keep : Bool} (h : ConfigIn s fp l i keep)
    (_hl : l < 3) (hi : i < 992) (q : Word) : (configured s).getMem q = localMemory s fp l i q := by
  have shift : BitVec.ofNat 64 l <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (8*l) := digit_index l
  have m : rv64_remu (BitVec.ofNat 64 i) 12#64 * 22#64 = termWord i := by
    simp only [termWord,BitVec.toNat_eq,BitVec.toNat_mul,rv64_remu_toNat _ _ (by decide : 12#64 ≠ 0),
      BitVec.toNat_ofNat]
    rw [show 12 % (2:ℕ)^64 = 12 by decide,show 22 % (2:ℕ)^64 = 22 by decide]
    rw [Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mul_comm (i%12)]
  have cnt : s.getMem (BitVec.ofNat 64 (8*l)+16773304#64) = BitVec.ofNat 64 (L l) := h.count
  simp only [configured,Result.toState,SymState.toState_getMem,initLeafRun.res,memEval,Addr.eval,E.eval,
    BinOp.eval,h.frame,h.layer,h.leaf,shift,cnt,m,localMemory,back,widthSource,widthBase,cutOffsetSource]
  rfl

theorem configSafe {s : MachineState} {fp : Word} {l i : ℕ} {keep : Bool} (h : ConfigIn s fp l i keep)
    (r : Room fp) (hl : l < 3) (hi : i < 992) (q : Word)
    (hq : q.toNat < fp.toNat-776 ∨ fp.toNat-728 ≤ q.toNat) :
    (configured s).getMem q = s.getMem q := by
  have ne (d : ℕ) (hd : d ≤ 776) (hh : 728 < d) : q ≠ back fp d := by
    intro eq
    rw [eq,slot_nat r (by omega)] at hq
    have := r.chainLow
    omega
  rw [configMemory h hl hi,localMemory]
  repeat' rw [if_neg (ne _ (by decide) (by decide))]

theorem configSteps {s : MachineState} {fp : Word} {l i : ℕ} {keep : Bool} (h : ConfigIn s fp l i keep)
    (r : Room fp) (hl : l < 3) : Steps signImage s 38 47 (configured s) := by
  have sh : BitVec.ofNat 64 l <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (8*l) := digit_index l
  have ob : initLeafRun.res.obligs s := by
    simp only [Result.obligs,initLeafRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.layer,h.frame,sh]
    exact ⟨slot_access r (d:=752) (by decide) (by decide) (by decide),
      slot_access r (d:=776) (by decide) (by decide) (by decide),
      slot_access r (d:=760) (by decide) (by decide) (by decide),
      slot_access r (d:=768) (by decide) (by decide) (by decide),
      slot_access r (d:=744) (by decide) (by decide) (by decide),
      slot_access r (d:=736) (by decide) (by decide) (by decide),by interval_cases l <;> decide⟩
  exact symRun_sound initLeafRun initLeaf_at s h.pc ob

structure Configured (s u : MachineState) (fp : Word) (l i : ℕ) (keep : Bool) : Prop where
  pc : u.pc = 0x32e8
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = back fp 784
  layer : u.getReg .x18 = BitVec.ofNat 64 l
  leaf : u.getReg .x9 = BitVec.ofNat 64 i
  kept : u.getReg .x19 = if keep then 1 else 0
  counter : u.getReg .x23 = 0
  mask : u.getReg .x24 = mask57
  length : u.getReg .x25 = BitVec.ofNat 64 (L l)
  coeffBase : u.getReg .x26 = 360448
  modulus : u.getReg .x27 = 135
  memory : ∀ q, u.getMem q = localMemory s fp l i q

theorem configure {s : MachineState} {fp : Word} {l i : ℕ} {keep : Bool} (h : ConfigIn s fp l i keep)
    (r : Room fp) (hl : l < 3) (hi : i < 992) :
    ∃ u, Steps signImage s 38 47 u ∧ Configured s u fp l i keep := by
  have shift : BitVec.ofNat 64 l <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (8*l) := digit_index l
  have len : (configured s).getReg .x25 = BitVec.ofNat 64 (L l) := by
    have cnt : s.getMem (BitVec.ofNat 64 (8*l)+16773304#64) = BitVec.ofNat 64 (L l) := h.count
    simp only [configured,Result.toState,SymState.toState_getReg,initLeafRun.res,RegFile.get,E.eval,BinOp.eval,
      h.layer,shift,cnt]
    interval_cases l <;> decide
  exact ⟨configured s,configSteps h r hl,rfl,h.frame,h.stack,h.layer,h.leaf,h.keepReg,
    rfl,rfl,len,rfl,rfl,configMemory h hl hi⟩

theorem leaf_bound {p : Pos} {l : ℕ} (hl : l < 3) : HT.leaf p l < 992 := by
  have a : HT.leaf p l < N l := Nat.mod_lt _ (by interval_cases l <;> decide)
  exact a.trans_le (Universal.leaf_limit (by omega))

structure InitLeaf (s u : MachineState) (p : Pos) (l : ℕ) (fp : Word) (co ds : List ℕ) (keep : Bool) : Prop where
  initial : EvalStart u fp co (HT.leaf p l) 0
  frame : Saved s u fp
  keepReg : u.getReg .x19 = if keep then 1 else 0
  stack : u.getReg .x2 = back fp 784
  leaf : u.getReg .x9 = BitVec.ofNat 64 (HT.leaf p l)
  layer : u.getReg .x18 = BitVec.ofNat 64 l
  length : u.getReg .x25 = BitVec.ofNat 64 (L l)
  lenMem : u.getMem (back fp 776) = BitVec.ofNat 64 (L l)
  offMem : u.getMem (back fp 768) = BitVec.ofNat 64 (8*l)
  widthPtr : u.getMem (back fp 744) = widthSource l
  cutPtr : u.getMem (back fp 760) = cutOffsetSource l
  tables : Meta .signer u p l
  digits : keep = true → Digits u l ds
  unaffected : ∀ q : Word, q.toNat < fp.toNat-776 ∨ fp.toNat ≤ q.toNat → u.getMem q = s.getMem q

theorem enter_leaf {s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co ds : List ℕ} {keep : Bool}
    (h : LeafInput s p l fp co ds keep) :
    ∃ u, Steps signImage s 53 62 u ∧ InitLeaf s u p l fp co ds keep := by
  obtain ⟨v,hv,cv⟩ := push h.room h.pc h.stack
  have hl := h.layerBound
  have low := h.room.chainLow
  have high := h.room.high
  have align := h.room.aligned
  have row_len : v.getMem (countSource l) = BitVec.ofNat 64 (L l) := by
    have upper : fp.toNat ≤ (countSource l).toNat := by rw [countSource,count_addr (by omega)];omega
    exact (cv.memory _ (Or.inr upper)).trans h.tables.len
  have ci : ConfigIn v fp l (HT.leaf p l) keep :=
    ⟨cv.pc,cv.frame,cv.stack,(cv.regs _ (by decide)).trans h.layer,(cv.regs _ (by decide)).trans h.leaf,
      (cv.regs _ (by decide)).trans h.keepReg,row_len⟩
  obtain ⟨u,hu,cu⟩ := configure ci h.room hl (leaf_bound hl)
  have same (q : Word) (hq : q.toNat < fp.toNat-776 ∨ fp.toNat ≤ q.toNat) :
      u.getMem q = s.getMem q := by
    rw [cu.memory]
    rw [← configMemory ci hl (leaf_bound hl)]
    exact (configSafe ci h.room hl (leaf_bound hl) q (by omega)).trans (cv.memory q (by omega))
  have saved : Saved s u fp := cv.saved.move (by
    intro d dlo dhi
    rw [cu.memory,← configMemory ci hl (leaf_bound hl)]
    apply configSafe ci h.room hl (leaf_bound hl)
    rw [slot_nat h.room (by omega)]
    exact Or.inr (by omega))
  have coeff : CoeffAt u co := by
    refine ⟨h.coeff.length,h.coeff.bounded,?_⟩
    intro i hi
    have e := hi.trans_le h.coeff.length.2
    have z := h.coeff.data i hi
    exact ⟨(same _ (Or.inl (by rw [coeff_addr e];omega))).trans z.low,
      (same _ (Or.inl (by rw [coeff_mid e];omega))).trans z.mid,
      by rw [same _ (Or.inl (by rw [coeff_high e];omega))];exact z.high⟩
  have tab : Meta .signer u p l := by
    constructor
    · rw [same _ (Or.inr (by rw [count_addr (by omega)];omega))]
      exact h.tables.len
    · rw [same _ (Or.inr (by rw [width_addr (by omega)];omega))]
      exact h.tables.width
    · rw [same _ (Or.inl (by rw [tree_addr (by omega)];omega))]
      exact h.tables.tree
  have e (d e : ℕ) (hd : d ≤ 776) (he : e ≤ 776) (n : d ≠ e) :
      back fp d ≠ back fp e := by
    rw [ne_eq,BitVec.toNat_eq,slot_nat h.room (by omega),slot_nat h.room (by omega)]
    omega
  have memLen : u.getMem (back fp 776) = BitVec.ofNat 64 (L l) := by
    rw [cu.memory,localMemory,if_neg (e 776 752 (by decide) (by decide) (by decide)),if_pos rfl]
  have memOff : u.getMem (back fp 768) = BitVec.ofNat 64 (8*l) := by
    rw [cu.memory,localMemory]
    repeat' first | rw [if_pos rfl] | rw [if_neg (e _ _ (by decide) (by decide) (by decide))]
  have memWidth : u.getMem (back fp 744) = widthSource l := by
    rw [cu.memory,localMemory]
    repeat' first | rw [if_pos rfl] | rw [if_neg (e _ _ (by decide) (by decide) (by decide))]
  have memCut : u.getMem (back fp 760) = cutOffsetSource l := by
    rw [cu.memory,localMemory]
    repeat' first | rw [if_pos rfl] | rw [if_neg (e _ _ (by decide) (by decide) (by decide))]
  have memTerm : u.getMem (back fp 736) = termWord (HT.leaf p l) := by
    rw [cu.memory,localMemory]
    repeat' first | rw [if_pos rfl] | rw [if_neg (e _ _ (by decide) (by decide) (by decide))]
  have outCoeffLen : u.getMem 362048 = BitVec.ofNat 64 co.length :=
    (same _ (Or.inl (by change 362048 < _;omega))).trans h.coeffLen
  have room : 784 ≤ fp.toNat ∧ fp.toNat ≤ MEMORY_BYTES ∧ fp.toNat % 8 = 0 := by unfold MEMORY_BYTES;omega
  refine ⟨u,hv.trans hu,⟨cu.pc,cu.frame,room,cu.coeffBase,outCoeffLen,memTerm,cu.counter,cu.mask,cu.modulus,coeff⟩,
    saved,cu.kept,cu.stack,cu.leaf,cu.layer,cu.length,memLen,memOff,memWidth,memCut,tab,?_,same⟩
  intro k
  have ds := h.digits k
  have dc := h.digitFrame k
  refine ⟨ds.size,ds.bound,?_,?_⟩
  · intro j hj
    have size : L l ≤ 22 := by interval_cases l <;> decide
    have addr : (digitsAt j).toNat = 1887312+8*j := by
      unfold digitsAt
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact (same _ (Or.inl (by omega))).trans (ds.data j hj)
  · rw [same _ (Or.inr (by rw [cut_offset_addr (by omega)];omega))]
    exact ds.offset

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (startOf)
open S2795.Scheme (seqM)
open KeyRoot (Within)
open LeafHorner (EvalStart CoeffAt coeff_addr coeff_mid coeff_high evalWrites evaluates)
open LeafBuild (append_at append_prev snoc_last)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem local_safe {fp q : Word} {c : ℕ} (r : Room fp) (hc : c < 22)
    (dst : q.toNat < fp.toNat-200 ∨ fp.toNat-112 ≤ q.toNat)
    (endp : q.toNat < fp.toNat-(728-24*c) ∨ fp.toNat-(728-24*c-16) < q.toNat)
    (stk : q.toNat < fp.toNat-1056 ∨ fp.toNat-784 ≤ q.toNat) :
    LocalSafe q fp c := by
  have low := r.chainLow
  have ea : (endAddr (endBase fp) c).toNat = fp.toNat-(728-24*c) := by
    rw [end_slot hc,slot_nat r (by omega)]
  have eb : (endAddr (endBase fp) c+8#64).toNat = fp.toNat-(728-24*c-8) := by
    rw [end_limb hc (by decide : 1<3),slot_nat r (by omega)]
  have ec : (endAddr (endBase fp) c+16#64).toNat = fp.toNat-(728-24*c-16) := by
    rw [end_limb hc (by decide : 2<3),slot_nat r (by omega)]
  refine ⟨?_,outside_src r (by omega),?_,?_⟩
  · unfold Distant walkSP
    rw [slot_nat r (by decide)]
    omega
  · unfold untouched walkDst
    rw [slot_add (d:=200) (k:=8) (by decide) (by decide),slot_add (d:=200) (k:=16) (by decide) (by decide)]
    refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq,slot_nat r (by decide)] <;> omega
  · unfold untouched
    refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq] <;> first | rw [ea];omega | rw [eb];omega | rw [ec];omega

theorem safe_stack_outside {fp q : Word} {c : ℕ} (r : Room fp) (hc : c < 22)
    (h : q.toNat < fp.toNat-1056 ∨ fp.toNat ≤ q.toNat) : LocalSafe q fp c := by
  have := r.chainLow
  exact local_safe r hc (by omega) (by omega) (by omega)

theorem safe_static {fp : Word} {c d : ℕ} (r : Room fp) (hc : c < 22)
    (h : 8 ≤ d ∧ d ≤ 104 ∨ 736 ≤ d ∧ d ≤ 784) : LocalSafe (back fp d) fp c := by
  have := r.chainLow
  have a := slot_nat r (by omega : d ≤ 1056)
  exact local_safe r hc (by omega) (by omega) (by omega)

theorem keep_old_end {s u : MachineState} {fp : Word} {l c j : ℕ} {a : Chain} {x : Node}
    (h : ChainStored s u l c fp a) (r : Room fp) (hc : c < 22) (hj : j < c)
    (old : NodeAt s (endAddr (endBase fp) j) x) : NodeAt u (endAddr (endBase fp) j) x := by
  have m (d : ℕ) (hd : d < 3) :
      u.getMem (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) =
      s.getMem (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) := by
    apply h.frame
    rw [end_limb (hj.trans hc) hd]
    have a := slot_nat r (by omega : 728-24*j-8*d ≤ 1056)
    have := r.chainLow
    exact local_safe r hc (by omega) (by omega) (by omega)
  have a : u.getMem (endAddr (endBase fp) j) = s.getMem (endAddr (endBase fp) j) := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl, add_zero] using m 0 (by decide)
  rw [NodeAt,a,m 1 (by decide),m 2 (by decide)]
  exact old

structure Row (s u : MachineState) (p : Pos) (l : ℕ) (fp : Word) (co : List ℕ) (c : ℕ) (cs : List Chain) : Prop where
  pc : u.pc = if c = L l then 0x3520 else 0x32e8
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = walkSP fp
  leaf : u.getReg .x9 = BitVec.ofNat 64 (HT.leaf p l)
  layer : u.getReg .x18 = BitVec.ofNat 64 l
  keepReg : u.getReg .x19 = 0
  count : u.getReg .x23 = BitVec.ofNat 64 c
  mask : u.getReg .x24 = KeyRoot.Field.mask57
  size : u.getReg .x25 = BitVec.ofNat 64 (L l)
  tableReg : u.getReg .x26 = 360448
  modulus : u.getReg .x27 = 135
  countMem : u.getMem 362048 = BitVec.ofNat 64 co.length
  coeff : CoeffAt u co
  term : u.getMem (back fp 736) = termWord (HT.leaf p l)
  lenMem : u.getMem (back fp 776) = BitVec.ofNat 64 (L l)
  offMem : u.getMem (back fp 768) = BitVec.ofNat 64 (8*l)
  widthPtr : u.getMem (back fp 744) = widthSource l
  tables : Meta .signer u p l
  saved : Saved s u fp
  number : cs.length = c
  ends : Ends u fp (cs.map Chain.last)
  memory : LeafFrame s u l fp false

theorem initial_row {s u : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co : List ℕ}
    (hl : l < 3) (h : InitLeaf s u p l fp co [] false) : Row s u p l fp co 0 [] := by
  have nonzero : 0 ≠ L l := by have := (length_limit (by omega : l < 4)).1;omega
  exact ⟨h.initial.pc.trans (if_neg nonzero).symm,h.initial.frame,h.stack,h.leaf,h.layer,h.keepReg,
    h.initial.index,h.initial.mask,h.length,h.initial.tableReg,h.initial.modulus,h.initial.tableLen,
    h.initial.coeff,h.initial.term,h.lenMem,h.offMem,h.widthPtr,h.tables,h.frame,rfl,
    fun _ z => (Nat.not_lt_zero _ z).elim,fun q hq _ => h.unaffected q (by omega)⟩

theorem row_eval {s u : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {co : List ℕ} {cs : List Chain}
    (r : Room fp) (hc : c < L l) (h : Row s u p l fp co c cs) : EvalStart u fp co (HT.leaf p l) c := by
  have low := r.chainLow
  have high := r.high
  have aligned := r.aligned
  exact ⟨h.pc.trans (if_neg hc.ne),h.frame,⟨by omega,by unfold MEMORY_BYTES;omega,aligned⟩,
    h.tableReg,h.countMem,h.term,h.count,h.mask,h.modulus,h.coeff⟩

theorem row_step {s u : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {co : List ℕ} {cs : List Chain}
    {es : List Node} (r : Room fp) (hl : l < 3) (hc : c < L l) (h : Row s u p l fp co c cs)
    (he : es.length ≤ c) (heq : ∀ j < es.length, es.getD j 0 = (cs.map Chain.last).getD j 0)
    (hfold : L l-3 ≤ c → es.length = L l-3) :
    Within signImage u (chainM p l co [] es c) (2153+stepRate es*(w l-1))
      (fun v a => Row s v p l fp co (c+1) (cs++[a])) := by
  have hl' : l < 4 := by omega
  have hc' := hc.trans_le (length_limit hl').2
  obtain ⟨v,n,k,hv,hn,hk,hpc,hval,hidx,hcount,hregs,hmem⟩ := evaluates (row_eval r hc h) hc'
  have mv (q : Word) : v.getMem q = u.getMem q := congrFun hmem q
  have tables : Meta .signer v p l := by
    constructor <;> rw [mv]
    · exact h.tables.len
    · exact h.tables.width
    · exact h.tables.tree
  have start : ChainStart v p l c fp (startOf co (HT.leaf p l) c) false [] :=
    ⟨hpc,(hregs _ (by decide)).trans h.frame,(hregs _ (by decide)).trans h.stack,
      (hregs _ (by decide)).trans h.layer,hidx,(hregs _ (by decide)).trans h.leaf,
      (hregs _ (by decide)).trans h.keepReg,(mv _).trans h.widthPtr,tables,hval,fun no => (Bool.noConfusion no)⟩
  have es_ends : Ends v fp es := by
    intro j hj
    rw [heq j hj,NodeAt,mv,mv,mv]
    exact h.ends j (by simp [h.number];omega)
  have sz := (hregs _ (by decide)).trans h.size
  have one := chain_no_keep start hl hc r hcount sz es_ends (by omega) hfold
  refine (Within.prefix_steps hv one (e:=2042) (hn.trans (by decide)) hk).weaken (by omega) ?_
  intro t a ht
  have reg (q : Reg) (hq : q ∈ KeptRegs) (htq : q ∉ evalWrites) :
      t.getReg q = u.getReg q := (ht.regs q hq).trans (hregs q htq)
  have keep (q : Word) (hq : LocalSafe q fp c) : t.getMem q = u.getMem q :=
    (ht.frame q hq).trans (mv q)
  have fixed (d : ℕ) (hd : 8 ≤ d ∧ d ≤ 104 ∨ 736 ≤ d ∧ d ≤ 784) :
      t.getMem (back fp d) = u.getMem (back fp d) := keep _ (safe_static r hc' hd)
  have ext (q : Word) (hq : q.toNat < fp.toNat-1056 ∨ fp.toNat ≤ q.toNat) :
      t.getMem q = u.getMem q := keep q (safe_stack_outside r hc' hq)
  have lo := r.chainLow
  have hi := r.high
  have table : Meta .signer t p l := by
    constructor
    · exact (ext _ (Or.inr (by rw [count_addr hl'];omega))).trans h.tables.len
    · exact (ext _ (Or.inr (by rw [width_addr hl'];omega))).trans h.tables.width
    · rw [ext _ (Or.inl (by rw [tree_addr hl'];omega))]
      exact h.tables.tree
  have coAt : CoeffAt t co := by
    refine ⟨h.coeff.length,h.coeff.bounded,?_⟩
    intro j hj
    have hsmall := hj.trans_le h.coeff.length.2
    have x := h.coeff.data j hj
    exact ⟨(ext _ (Or.inl (by rw [coeff_addr hsmall];omega))).trans x.low,
      (ext _ (Or.inl (by rw [coeff_mid hsmall];omega))).trans x.mid,
      by rw [ext _ (Or.inl (by rw [coeff_high hsmall];omega))];exact x.high⟩
  refine ⟨ht.pc,(reg _ (by decide) (by decide)).trans h.frame,(reg _ (by decide) (by decide)).trans h.stack,
    (reg _ (by decide) (by decide)).trans h.leaf,(reg _ (by decide) (by decide)).trans h.layer,
    (reg _ (by decide) (by decide)).trans h.keepReg,(ht.regs _ (by decide)).trans hcount,
    (reg _ (by decide) (by decide)).trans h.mask,(reg _ (by decide) (by decide)).trans h.size,ht.coeffBase,
    (reg _ (by decide) (by decide)).trans h.modulus,(ext _ (Or.inl (by change 362048 < _;omega))).trans h.countMem,coAt,
    (fixed _ (by decide)).trans h.term,(fixed _ (by decide)).trans h.lenMem,(fixed _ (by decide)).trans h.offMem,
    (fixed _ (by decide)).trans h.widthPtr,table,h.saved.move (fun d dl dh => fixed d (Or.inl ⟨dl,dh⟩)),
    by simp [h.number],?_,fun q hq er => (ext q hq).trans (h.memory q hq er)⟩
  intro j hj
  rw [List.map_append,List.map_singleton]
  have len : (cs.map Chain.last).length = c := by simp [h.number]
  by_cases eq : j=c
  · rw [eq,← len,snoc_last]
    simpa only [len] using ht.endpoint
  · have old : j < (cs.map Chain.last).length := by simp only [List.length_map,List.length_append,h.number,List.length_singleton] at hj;omega
    rw [append_prev _ _ _ _ old]
    exact keep_old_end ht r hc' (by omega) (by rw [NodeAt,mv,mv,mv];exact h.ends j old)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2795.Scheme (seqM)
open KeyRoot (Within)
open LeafBuild (append_at append_prev)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def rowCharge (l rate : ℕ) := 2153+rate*(w l-1)

def RowPlan (l c n : ℕ) (cs : List Chain) (es : List Node) :=
  (es = [] ∧ c+n ≤ L l-3) ∨
  (L l-3 ≤ c ∧ es.length = L l-3 ∧ ∀ j < es.length, es.getD j 0 = (cs.map Chain.last).getD j 0)

theorem RowPlan.advance {l c n : ℕ} {cs : List Chain} {es : List Node}
    (h : RowPlan l c (n+1) cs es) (hn : cs.length = c) (a : Chain) :
    RowPlan l (c+1) n (cs++[a]) es := by
  rcases h with ⟨rfl,b⟩|⟨ha,hb,he⟩
  · exact Or.inl ⟨rfl,by omega⟩
  · refine Or.inr ⟨by omega,hb,?_⟩
    intro j hj
    have lt : j < (cs.map Chain.last).length := by simp [hn];omega
    rw [List.map_append,append_prev _ _ _ _ lt]
    exact he j hj

theorem rows {s u : MachineState} {p : Pos} {l c n : ℕ} {fp : Word} {co : List ℕ} {cs : List Chain}
    {es : List Node} (r : Room fp) (hl : l < 3) (h : Row s u p l fp co c cs) (hn : c+n ≤ L l)
    (plan : RowPlan l c n cs es) :
    Within signImage u (seqM (chainM p l co [] es) n c) (rowCharge l (stepRate es)*n)
      (fun v as => as.length = n ∧ Row s v p l fp co (c+n) (cs++as)) := by
  induction n generalizing u c cs with
  | zero =>
    simp only [seqM,Nat.mul_zero,Nat.add_zero]
    exact Within.ret [] ⟨rfl,by simpa only [List.append_nil] using h⟩
  | succ n ih =>
    have fit : es.length ≤ c := by
      rcases plan with ⟨rfl,_⟩|⟨ha,hb,_⟩
      · exact Nat.zero_le _
      · omega
    have heq (j : ℕ) (hj : j < es.length) : es.getD j 0 = (cs.map Chain.last).getD j 0 := by
      rcases plan with ⟨rfl,_⟩|⟨_,_,he⟩
      · exact (Nat.not_lt_zero _ hj).elim
      · exact he _ hj
    have fold (hc : L l-3 ≤ c) : es.length = L l-3 := by
      rcases plan with ⟨_,a⟩|⟨_,a,_⟩ <;> omega
    have one := row_step r hl (by omega) h fit heq fold
    rw [seqM,Nat.mul_succ,Nat.add_comm (rowCharge l (stepRate es)*n)]
    refine one.bind ?_
    intro v a av
    have next := ih av (by omega) (plan.advance h.number a)
    have out := next.bind (e:=0) (f:=fun ys => pure (a::ys))
      (Q:=fun t as => as.length = n+1 ∧ Row s t p l fp co (c+(n+1)) (cs++as)) ?_
    · simpa only [Nat.add_zero] using out
    rintro t as ⟨len,arow⟩
    apply Within.ret
    refine ⟨by simp [len],?_⟩
    simpa only [List.append_assoc,List.singleton_append,show c+1+n = c+(n+1) by omega] using arow

theorem ready {s u : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co : List ℕ} {xs ts : List Chain}
    (r : Room fp) (hl : l < 3) (h : Row s u p l fp co (L l) (xs++ts)) (hx : xs.length = L l-3) (ht : ts.length = 3) :
    LeafReady u p l fp (ts.map Chain.last) := by
  have ha : l < 4 := by omega
  have ends (j : ℕ) (hj : j < 3) :
      (endTriple u fp l j).Holds ((ts.map Chain.last).getD j 0) := by
    have e := h.ends (L l-3+j) (by simp [hx,ht];omega)
    apply end_triple_read ha hj
    rw [List.map_append,← show (xs.map Chain.last).length = L l-3 by simp [hx],append_at] at e
    simpa only [List.length_map,hx] using e
  exact ⟨h.pc.trans (if_pos rfl),r,ha,h.stack,h.frame,h.lenMem,h.offMem,h.layer,
    by rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := leaf_bound (p:=p) hl;omega)],
    h.tables.tree,ends 0 (by decide),ends 1 (by decide),ends 2 (by decide)⟩

theorem build_no_keep {s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co : List ℕ}
    (h : LeafInput s p l fp co [] false) :
    Within signImage s (buildLeafM p l co []) (leafCost l)
      (fun u a => LeafReturn s u l fp false a) := by
  have hl := h.layerBound
  have ll := (length_limit (by omega : l < 4)).1
  obtain ⟨v,hv,iv⟩ := enter_leaf h
  have running : Within signImage v (buildLeafM p l co []) (rowCharge l 171*(L l-3)+(rowCharge l 226*3+231))
      (fun u a => LeafReturn s u l fp false a) := by
    rw [buildLeafM]
    have first := rows (n:=L l-3) (es:=[]) h.room hl (initial_row hl iv) (by omega) (Or.inl ⟨rfl,by omega⟩)
    refine first.bind (e:=rowCharge l 226*3+231) ?_
    rintro w xs ⟨xlen,hw⟩
    have rw' : Row s w p l fp co (L l-3) xs := by simpa only [Nat.zero_add,List.nil_append] using hw
    have second := rows (n:=3) (es:=xs.map Chain.last) h.room hl rw' (by omega)
      (Or.inr ⟨le_rfl,by simp [xlen],fun _ _ => rfl⟩)
    have rate : stepRate (xs.map Chain.last) = 226 := by
      unfold stepRate
      rw [List.length_map,xlen,if_neg (by omega)]
    rw [rate] at second
    refine second.bind (e:=231) ?_
    rintro u ts ⟨tlen,hu⟩
    have finrow : Row s u p l fp co (L l) (xs++ts) := by
      simpa only [show L l-3+3 = L l by omega] using hu
    have fin := finish (ready h.room hl finrow xlen tlen) finrow.saved
    have map := fin.bind (e:=0) (f:=fun x => pure (⟨x,xs++ts⟩ : Leaf))
      (Q:=fun v a => LeafReturn s v l fp false a) (by
        rintro t x ⟨ret,mem⟩
        refine Within.ret _ ⟨ret.pc,ret.stack,?_,ret.node,?_,finrow.number,fun no => (Bool.noConfusion no)⟩
        · intro rr hr
          by_cases sp : rr = .x2
          · subst rr
            exact ret.stack.trans h.stack.symm
          · exact ret.regs rr (by cases rr <;> simp_all [FtsVerify.preserved,BuildFrame.saved])
        · intro q hq ex
          exact (mem q (by unfold Universal.Outside;omega)).trans (finrow.memory q hq ex))
    rw [Nat.add_zero,map_eq_bind_pure_comp,bind_assoc] at map
    simpa only [Function.comp_def,pure_bind] using map
  refine (Within.prefix_steps hv running (e:=62) (by decide) le_rfl).weaken ?_ (fun _ _ z => z)
  interval_cases l <;> decide

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 4 instructions, 4 ordinary cycles. -/
def firstKeepCode : List (BitVec 32) := [
  0xf3843503#32, 0xf4043583#32, 0xf4843603#32, 0x06098a63#32]

shrincs_block firstKeepRun := symRun {noAlias := true} firstKeepCode 0x3498#64 4

theorem firstKeep_at : CodeAt signImage 0x3498#64 firstKeepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 25 instructions, 25 ordinary cycles. -/
def cutCallCode : List (BitVec 32) := [
  0xd0843683#32, 0x0006b683#32, 0x014686b3#32, 0x00369713#32, 0x00569693#32,
  0x40e686b3#32, 0x001cd737#32, 0xd0070713#32, 0x00d706b3#32, 0x00a6b023#32,
  0x00b6b423#32, 0x00c6b823#32, 0xfffa8793#32, 0xf6a43c23#32, 0xf8b43023#32,
  0xf8c43423#32, 0xf3840513#32, 0xd2840813#32, 0xf7840893#32, 0x00090593#32,
  0x00048613#32, 0x000a0693#32, 0x000d0713#32, 0x00000097#32, 0x190080e7#32]

shrincs_block cutCallRun := symRun {noAlias := true} cutCallCode 0x34a8#64 25

theorem cutCall_at : CodeAt signImage 0x34a8#64 cutCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem cut_limb_nat {l c d : ℕ} (hl : l < 3) (hc : c < L l) (hd : d < 3) :
    (cutAt l c+BitVec.ofNat 64 (8*d)).toNat = 1887488+24*(layerOff l+c)+8*d := by
  have e : (8*d) < 2^64 := by omega
  have a : 1887488+24*(layerOff l+c)+8*d < 1890368 := by interval_cases l <;> simp [L,layerOff] at * <;> omega
  simp only [cutAt,BitVec.toNat_ofNat,BitVec.toNat_add,show (1887488#64).toNat = 1887488 from rfl]
  omega

theorem cut_layout {l c : ℕ} (hl : l < 3) (hc : c < L l) :
    (cutAt l c).toNat = 1887488+24*(layerOff l+c) ∧
    (cutAt l c+8#64).toNat = 1887488+24*(layerOff l+c)+8 ∧
    (cutAt l c+16#64).toNat = 1887488+24*(layerOff l+c)+16 := by
  refine ⟨?_,cut_limb_nat hl hc (by decide : 1<3),cut_limb_nat hl hc (by decide : 2<3)⟩
  simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,Nat.mul_zero] using cut_limb_nat hl hc (by decide : 0<3)

theorem cut_outside {q : Word} {l c : ℕ} (hl : l < 3) (hc : c < L l)
    (hq : q.toNat < 1887488+24*(layerOff l+c) ∨ 1887488+24*(layerOff l+c+1) ≤ q.toNat) :
    untouched q (cutAt l c) := by
  obtain ⟨a,b,d⟩ := cut_layout hl hc
  unfold untouched
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq] <;> first | rw [a];omega | rw [b];omega | rw [d];omega

theorem cut_stack {fp q : Word} {l c : ℕ} (hl : l < 3) (hc : c < L l)
    (hf : 1890368 ≤ fp.toNat-1056) (hq : fp.toNat-1056 ≤ q.toNat) : untouched q (cutAt l c) := by
  apply cut_outside hl hc
  right
  have lim : 1887488+24*(layerOff l+c+1) ≤ 1890368 := by interval_cases l <;> simp [L,layerOff] at * <;> omega
  omega

theorem cut_global_safe {fp : Word} {l c d : ℕ} (r : Room fp) (hl : l < 3) (hc : c < L l) (hd : d < 3)
    (hf : 1890368 ≤ fp.toNat-1056) : LocalSafe (cutAt l c+BitVec.ofNat 64 (8*d)) fp c := by
  have n := cut_limb_nat hl hc hd
  have lim : 1887488+24*(layerOff l+c)+8*d < 1890368 := by interval_cases l <;> simp [L,layerOff] at * <;> omega
  exact safe_stack_outside r (hc.trans_le (length_limit (by omega : l < 4)).2) (Or.inl (by omega))

def CutMem (s : MachineState) (fp : Word) (l c : ℕ) (t : Triple) (q : Word) :=
  if q = back fp 120 then t.high else if q = back fp 128 then t.middle else if q = back fp 136 then t.low else
  if q = cutAt l c+16#64 then t.high else if q = cutAt l c+8#64 then t.middle else
  if q = cutAt l c then t.low else s.getMem q

theorem cut_memory_outside {s u : MachineState} {fp q : Word} {l c : ℕ} {t : Triple}
    (m : ∀ q, u.getMem q = CutMem s fp l c t q)
    (hs : untouched q (walkSrc fp)) (hc : untouched q (cutAt l c)) : u.getMem q = s.getMem q := by
  unfold untouched walkSrc at hs
  rw [slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide)] at hs
  rw [m,CutMem,if_neg hs.2.2,if_neg hs.2.1,if_neg hs.1,if_neg hc.2.2,if_neg hc.2.1,if_neg hc.1]

theorem cut_input {s u : MachineState} {fp : Word} {l c : ℕ} {t : Triple} {x : Node}
    (r : Room fp) (h : t.Holds x) (m : ∀ q, u.getMem q = CutMem s fp l c t q) : NodeAt u (walkSrc fp) x := by
  have n0 : back fp 136 ≠ back fp 128 := by rw [ne_eq,BitVec.toNat_eq,slot_nat r (by decide),slot_nat r (by decide)];have := r.chainLow;omega
  have n1 : back fp 136 ≠ back fp 120 := by rw [ne_eq,BitVec.toNat_eq,slot_nat r (by decide),slot_nat r (by decide)];have := r.chainLow;omega
  have n2 : back fp 128 ≠ back fp 120 := by rw [ne_eq,BitVec.toNat_eq,slot_nat r (by decide),slot_nat r (by decide)];have := r.chainLow;omega
  rw [NodeAt,walkSrc,slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide),
    m,m,m,CutMem,CutMem,CutMem,if_neg n1,if_neg n0,if_pos rfl,if_neg n2,if_pos rfl,if_pos rfl]
  exact h

structure SecondIn (s : MachineState) (p : Pos) (l c d : ℕ) (fp : Word) (x : Node) : Prop where
  pc : s.pc = 0x3498
  frame : s.getReg .x8 = fp
  stack : s.getReg .x2 = walkSP fp
  index : s.getReg .x20 = BitVec.ofNat 64 c
  kept : s.getReg .x19 = 1
  result : NodeAt s (walkDst fp) x
  layer : s.getReg .x18 = BitVec.ofNat 64 l
  leaf : s.getReg .x9 = BitVec.ofNat 64 (HT.leaf p l)
  width : s.getReg .x21 = BitVec.ofNat 64 (w l)
  stop : s.getReg .x26 = BitVec.ofNat 64 (firstStop l d)
  tables : Meta .signer s p l
  cutPtr : s.getMem (back fp 760) = cutOffsetSource l
  offset : s.getMem (cutOffsetSource l) = BitVec.ofNat 64 (layerOff l)

def secondLoaded (s : MachineState) := firstKeepRun.res.toState s
def secondState (s : MachineState) := cutCallRun.res.toState (secondLoaded s)

def SecondWrites : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure SecondCalled (s u : MachineState) (p : Pos) (l c d : ℕ) (fp : Word) (x : Node) : Prop where
  args : WalkArgs u p l c (firstStop l d) (w l-1) fp x
  ret : u.getReg .x1 = 0x350c
  regs : RegsPreserved SecondWrites s u
  cut : NodeAt u (cutAt l c) x
  memory : ∀ q, untouched q (walkSrc fp) → untouched q (cutAt l c) → u.getMem q = s.getMem q

theorem cut_address (l c : ℕ) :
    1887488#64 + (((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< (5:ℕ)) -
      ((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< (3:ℕ))) = cutAt l c := by
  rw [bv_ofNat_add,digit_index,end_encoding,cutAt,bv_ofNat_add]

theorem second_call {s : MachineState} {p : Pos} {l c d : ℕ} {fp : Word} {x : Node}
    (r : Room fp) (hl : l < 3) (hc : c < L l) (hf : 1890368 ≤ fp.toNat-1056)
    (h : SecondIn s p l c d fp x) :
    ∃ u, Steps signImage s 29 29 u ∧ SecondCalled s u p l c d fp x := by
  let t := secondLoaded s
  let u := secondState s
  have ob : firstKeepRun.res.obligs s := by
    simp only [Result.obligs,firstKeepRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame]
    exact ⟨slot_access r (d:=184) (by decide) (by decide) (by decide),
      slot_access r (d:=192) (by decide) (by decide) (by decide),
      slot_access r (d:=200) (by decide) (by decide) (by decide)⟩
  have ht : Steps signImage s 4 4 t := symRun_sound firstKeepRun firstKeep_at s h.pc ob
  have tpc : t.pc = 0x34a8 := by
    simp only [t,secondLoaded,Result.toState,SymState.toState_pc,firstKeepRun.res,E.eval,CmpOp.eval,h.kept]
    rfl
  have rm : t.mem = s.mem := rfl
  have rt : RegsPreserved OutClobber s t := SymState.regsPreserved rfl _ _
  have frame : t.getReg .x8 = fp := h.frame
  have index : t.getReg .x20 = BitVec.ofNat 64 c := h.index
  have ptr : t.getMem (fp+18446744073709550856#64) = cutOffsetSource l := (congrFun rm _).trans h.cutPtr
  have off : t.getMem (cutOffsetSource l) = BitVec.ofNat 64 (layerOff l) := (congrFun rm _).trans h.offset
  have ad : ((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< ((5#64).toNat%64) -
          ((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< ((3#64).toNat%64))) + 1887488#64 = cutAt l c := by rw [BitVec.add_comm];exact cut_address l c
  have plus8 : ((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< ((5#64).toNat%64) -
        ((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< ((3#64).toNat%64))) +
        1887496#64 = cutAt l c+8#64 := by rw [← ad,add_assoc];rfl
  have plus16 : ((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< ((5#64).toNat%64) -
        ((BitVec.ofNat 64 (layerOff l)+BitVec.ofNat 64 c) <<< ((3#64).toNat%64))) +
        1887504#64 = cutAt l c+16#64 := by rw [← ad,add_assoc];rfl
  have ca (d : ℕ) (hd : d < 3) : accessValid (cutAt l c+BitVec.ofNat 64 (8*d)) 8 = true := by
    apply accessValid_of_nat <;> rw [cut_limb_nat hl hc hd] <;> (try unfold MEMORY_BYTES) <;>
      have := (length_limit (by omega : l<4)).2 <;> interval_cases l <;> simp [layerOff] <;> omega
  have ca0 : accessValid (cutAt l c) 8 = true := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using ca 0 (by decide)
  have oc : cutCallRun.res.obligs t := by
    simp only [Result.obligs,cutCallRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,frame,ptr,off,index,
      show (0#64) = (0:Word) by rfl,add_zero,plus8,plus16,ad]
    exact ⟨slot_access r (d:=120) (by decide) (by decide) (by decide),
      slot_access r (d:=128) (by decide) (by decide) (by decide),slot_access r (d:=136) (by decide) (by decide) (by decide),
      ca 2 (by decide),ca 1 (by decide),ca0,by interval_cases l <;> decide,
      slot_access r (d:=760) (by decide) (by decide) (by decide)⟩
  have hu : Steps signImage t 25 25 u := symRun_sound cutCallRun cutCall_at t tpc oc
  have mem (q : Word) : u.getMem q = CutMem s fp l c (loadedTriple t) q := by
    change (cutCallRun.res.toState t).getMem q = _
    rw [Result.toState,SymState.toState_getMem]
    simp only [cutCallRun.res,memEval,Addr.eval,E.eval,BinOp.eval,frame,ptr,off,index,plus8,plus16,ad,
      show (0#64) = (0:Word) by rfl,add_zero,CutMem,back,loadedTriple]
    simp only [MachineState.getMem,rm]
    rfl
  have actual : (loadedTriple t).Holds x := by
    have v := h.result
    rw [NodeAt,walkDst,slot_add (d:=200) (k:=8) (by decide) (by decide),
      slot_add (d:=200) (k:=16) (by decide) (by decide)] at v
    change (⟨s.getMem (s.getReg .x8+18446744073709551416#64),s.getMem (s.getReg .x8+18446744073709551424#64),
      s.getMem (s.getReg .x8+18446744073709551432#64)⟩ : Triple).Holds x
    rw [h.frame]
    exact v
  have cut : NodeAt u (cutAt l c) x := by
    obtain ⟨a,b,e⟩ := cut_layout hl hc
    have ab : cutAt l c ≠ cutAt l c+8#64 := by rw [ne_eq,BitVec.toNat_eq,a,b];omega
    have ae : cutAt l c ≠ cutAt l c+16#64 := by rw [ne_eq,BitVec.toNat_eq,a,e];omega
    have be : cutAt l c+8#64 ≠ cutAt l c+16#64 := by rw [ne_eq,BitVec.toNat_eq,b,e];omega
    have ex (q : Word) (hq : q.toNat < 1890368) : untouched q (walkSrc fp) := outside_src r (Or.inl (by omega))
    have lim : 1887488+24*(layerOff l+c+1) ≤ 1890368 := by interval_cases l <;> simp [L,layerOff] at * <;> omega
    have mm (q : Word) (hq : q.toNat < 1890368) :
        u.getMem q = if q = cutAt l c+16#64 then (loadedTriple t).high else
        if q = cutAt l c+8#64 then (loadedTriple t).middle else if q = cutAt l c then (loadedTriple t).low else s.getMem q := by
      have e := ex q hq
      unfold untouched walkSrc at e
      rw [slot_add (d:=136) (k:=8) (by decide) (by decide),slot_add (d:=136) (k:=16) (by decide) (by decide)] at e
      rw [mem,CutMem,if_neg e.2.2,if_neg e.2.1,if_neg e.1]
    rw [NodeAt,mm _ (by omega),mm _ (by omega),mm _ (by omega),if_neg ae,if_neg ab,if_pos rfl,if_neg be,if_pos rfl,if_pos rfl]
    exact actual
  have safe (q : Word) (hlo : q.toNat < 1887488 ∨ fp.toNat ≤ q.toNat) : u.getMem q = s.getMem q := by
    apply cut_memory_outside mem (outside_src r (by omega))
    rcases hlo with low|high
    · exact cut_outside hl hc (Or.inl (by omega))
    · exact cut_stack hl hc hf (by omega)
  have tables : Meta .signer u p l := by
    constructor
    · rw [safe _ (Or.inr (by rw [count_addr (by omega)];have := r.high;omega))];exact h.tables.len
    · rw [safe _ (Or.inr (by rw [width_addr (by omega)];have := r.high;omega))];exact h.tables.width
    · rw [safe _ (Or.inl (by rw [tree_addr (by omega)];omega))];exact h.tables.tree
  have reg : RegsPreserved SecondWrites t u := SymState.regsPreserved rfl _ _
  have leanWidth : (t.getReg .x21+18446744073709551615#64).toNat = w l-1 := by
    rw [(rt _ (by decide)).trans h.width]
    interval_cases l <;> decide
  refine ⟨u,ht.trans hu,⟨⟨rfl,h.stack,h.layer,?_,?_,?_,leanWidth,tables,?_,?_,?_,cut_input r actual mem⟩,
    rfl,rt.trans reg (by decide) (by decide),cut,fun q hs hc => cut_memory_outside mem hs hc⟩⟩
  · change (s.getReg .x9).toNat = _
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := leaf_bound (p:=p) hl;omega)]
  · change (s.getReg .x20).toNat = _
    rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (length_limit (by omega : l<4)).2;omega)]
  · change (s.getReg .x26).toNat = _
    rw [h.stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold firstStop;have := (width_limit (by omega : l<4)).2;omega)]
  all_goals
    simp only [u,secondState,Result.toState,SymState.toState_getReg,cutCallRun.res,RegFile.get,E.eval,BinOp.eval,
      show secondLoaded s = t from rfl,frame,walkSrc,walkDst,endBase,back]
    rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (startOf)
open KeyRoot (Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure ChainKept (s u : MachineState) (l c : ℕ) (fp : Word) (a : Chain) : Prop where
  pc : u.pc = if c+1 = L l then 0x3520 else 0x32e8
  coeffBase : u.getReg .x26 = 360448
  endpoint : NodeAt u (endAddr (endBase fp) c) a.last
  cut : NodeAt u (cutAt l c) a.cut
  regs : ∀ rr ∈ KeptRegs, u.getReg rr = s.getReg rr
  frame : ∀ q : Word, LocalSafe q fp c → untouched q (cutAt l c) → u.getMem q = s.getMem q

theorem keeps_cut {s u v : MachineState} {l c : ℕ} {fp : Word} {x y : Node} (r : Room fp)
    (hl : l < 3) (hc : c < L l) (hf : 1890368 ≤ fp.toNat-1056)
    (h : WalkDone s u fp y) (h' : EndWritten u v l c fp y) (old : NodeAt s (cutAt l c) x) :
    NodeAt v (cutAt l c) x := by
  have eq (q : Word) (hq : LocalSafe q fp c) : v.getMem q = s.getMem q :=
    (h'.memory q hq.2.2.2).trans (h.frame q hq.1 hq.2.1 hq.2.2.1)
  have e0 : LocalSafe (cutAt l c) fp c := by
    simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using cut_global_safe r hl hc (by decide : 0<3) hf
  rw [NodeAt,eq _ e0,eq _ (cut_global_safe r hl hc (by decide : 1<3) hf),
    eq _ (cut_global_safe r hl hc (by decide : 2<3) hf)]
  exact old

theorem kept_reg_facts (q : Reg) (h : q ∈ KeptRegs) :
    q ∈ FtsVerify.preserved ∧ q ∉ PlainWrites ∧ q ∉ SecondWrites ∧ q ∉ EndWrites := by
  cases q <;> simp_all [KeptRegs,FtsVerify.preserved,PlainWrites,SecondWrites,EndWrites]

theorem chain_keep {s : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {co ds : List ℕ} {es : List Node}
    (h : ChainStart s p l c fp (startOf co (HT.leaf p l) c) true ds) (hl : l < 3) (hc : c < L l) (r : Room fp)
    (hf : 1890368 ≤ fp.toNat-1056) (ptr : s.getMem (back fp 760) = cutOffsetSource l)
    (count : s.getReg .x23 = BitVec.ofNat 64 (c+1)) (size : s.getReg .x25 = BitVec.ofNat 64 (L l))
    (ends : Ends s fp es) (hLen : es.length ≤ L l) (fold : L l-3 ≤ c → es.length = L l-3) :
    Within signImage s (chainM p l co ds es c)
      (211+stepRate es*(w l-1)) (fun u a => ChainKept s u l c fp a) := by
  obtain ⟨v,n,hv,hn,f⟩ := first_call hl hc r h
  let d := ds.getD c 0
  let first := firstStop l d
  have small : d < w l := (h.digits rfl).bound c hc
  have total : first+d = w l-1 := (LowerArithmetic.walk_lengths hl small).2.2.2.1
  have hl' : l < 4 := by omega
  have a : WalkArgs v p l c 0 (0+first) fp (startOf co (HT.leaf p l) c) := by
    simpa only [show digitSelect true ds c = d from rfl,Nat.zero_add,first] using f.args
  have one := walk hl' hc (by omega : 0+first ≤ w l-1) r a
    (source_preserves_ends hl' r hLen ends f.memory) fold
  have start := Within.prefix_steps hv one (e:=26) hn hn
  have full : Within signImage s (chainM p l co ds es c)
      (26+(71+stepRate es*first)+(29+(71+stepRate es*d)+14))
      (fun u a => ChainKept s u l c fp a) := by
    rw [chainM,if_neg (by omega : l ≠ 3)]
    refine start.bind (e:=29+(71+stepRate es*d)+14) ?_
    intro jstate y z
    have rr (q : Reg) (hp : q ∈ FtsVerify.preserved) (hq : q ∉ PlainWrites) :
        jstate.getReg q = s.getReg q := (z.regs q hp).trans (f.regs q hq)
    have pc : jstate.pc = 0x3498 := by rw [z.pc,f.ret];rfl
    have frame := (rr .x8 (by decide) (by decide)).trans h.frame
    have stack := (rr .x2 (by decide) (by decide)).trans h.stack
    have index := (rr .x20 (by decide) (by decide)).trans h.index
    have stride := (z.regs .x22 (by decide)).trans f.stride
    have cnt := (rr .x23 (by decide) (by decide)).trans count
    have sz := (rr .x25 (by decide) (by decide)).trans size
    have kept := (rr .x19 (by decide) (by decide)).trans h.keepReg
    have old (q : Word) (hs : Distant (walkSP fp) q) (hx : untouched q (walkSrc fp)) (hy : untouched q (walkDst fp)) :
        jstate.getMem q = s.getMem q := (z.frame q hs hx hy).trans (source_outside f.memory hx)
    have terms (q : Word) (hq : LocalSafe q fp c) : jstate.getMem q = s.getMem q :=
      old q hq.1 hq.2.1 hq.2.2.1
    have width : jstate.getReg .x21 = BitVec.ofNat 64 (w l) := (z.regs _ (by decide)).trans f.width
    have stop : jstate.getReg .x26 = BitVec.ofNat 64 first := (z.regs _ (by decide)).trans f.stop
    have low := r.chainLow
    have high := r.high
    have ext (q : Word) (hq : q.toNat < fp.toNat-1056 ∨ fp.toNat ≤ q.toNat) :
        jstate.getMem q = s.getMem q := terms q (safe_stack_outside r (hc.trans_le (length_limit hl').2) hq)
    have tab : Meta .signer jstate p l := by
      constructor
      · rw [ext _ (Or.inr (by rw [count_addr hl'];omega))];exact h.tables.len
      · rw [ext _ (Or.inr (by rw [width_addr hl'];omega))];exact h.tables.width
      · rw [ext _ (Or.inl (by rw [tree_addr hl'];omega))];exact h.tables.tree
    have cp : jstate.getMem (back fp 760) = cutOffsetSource l :=
      (terms _ (safe_static r (hc.trans_le (length_limit hl').2) (by decide))).trans ptr
    have off : jstate.getMem (cutOffsetSource l) = BitVec.ofNat 64 (layerOff l) :=
      (ext _ (Or.inr (by rw [cutOffsetSource,cut_offset_addr hl'];omega))).trans (h.digits rfl).offset
    have si : SecondIn jstate p l c d fp y :=
      ⟨pc,frame,stack,index,kept,z.out,(rr _ (by decide) (by decide)).trans h.layer,(rr _ (by decide) (by decide)).trans h.leaf,
        width,stop,tab,cp,off⟩
    obtain ⟨t,ht,b⟩ := second_call r hl hc hf si
    have e : Ends t fp es := by
      intro j hj
      have js := hj.trans_le (hLen.trans (length_limit hl').2)
      have mem (d : ℕ) (hd : d < 3) :
          t.getMem (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) =
          s.getMem (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) := by
        have e := end_limb (fp:=fp) js hd
        have a := end_untouched_src r js hd
        have m : (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)).toNat = fp.toNat-(728-24*j-8*d) := by
          rw [e,slot_nat r (by omega)]
        have reach : Distant (walkSP fp) (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) :=
          Or.inr (by rw [walkSP,slot_nat r (by decide)];omega)
        have dst : untouched (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) (walkDst fp) := by
          unfold untouched walkDst
          rw [slot_add (d:=200) (k:=8) (by decide) (by decide),slot_add (d:=200) (k:=16) (by decide) (by decide)]
          refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq,m,slot_nat r (by decide)] <;> omega
        exact (b.memory _ a (cut_stack hl hc hf (by omega))).trans (old _ reach a dst)
      have m0 : t.getMem (endAddr (endBase fp) j) = s.getMem (endAddr (endBase fp) j) := by
        simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using mem 0 (by decide)
      rw [NodeAt,m0,mem 1 (by decide),mem 2 (by decide)]
      exact ends j hj
    have bargs : WalkArgs t p l c first (first+d) fp y := by rw [total];exact b.args
    have last := Within.prefix_steps ht (walk hl' hc (by omega) r bargs e fold) (e:=29) le_rfl le_rfl
    have mapped := last.map (fun x => (⟨x,y,[]⟩ : Chain))
      (Q:=fun u a => ∃ x, a = ⟨x,y,[]⟩ ∧ WalkDone t u fp x) (fun _ x z => ⟨x,rfl,z⟩)
    have post := mapped.suffix_steps (e:=14) (Q:=fun u a => ChainKept s u l c fp a) (by
      rintro u a ⟨x,rfl,cu⟩
      have qr (q : Reg) (hp : q ∈ FtsVerify.preserved) (hq : q ∉ SecondWrites) :
          u.getReg q = jstate.getReg q := (cu.regs q hp).trans (b.regs q hq)
      have ready : WalkOutput u l c fp true x := ⟨by rw [cu.pc,b.ret];rfl,
        (qr _ (by decide) (by decide)).trans frame,(qr _ (by decide) (by decide)).trans stack,
        (qr _ (by decide) (by decide)).trans index,(qr _ (by decide) (by decide)).trans stride,
        (qr _ (by decide) (by decide)).trans cnt,(qr _ (by decide) (by decide)).trans sz,
        (qr _ (by decide) (by decide)).trans kept,cu.out⟩
      obtain ⟨v,k,hv,hk,cv⟩ := write_end hl hc r ready
      refine ⟨v,k,k,hv,hk,hk,cv.pc,cv.tableReg,cv.value,keeps_cut r hl hc hf cu cv b.cut,?_,?_⟩
      · intro q hq
        obtain ⟨g0,g1,g2,g3⟩ := kept_reg_facts q hq
        exact (cv.regs q g3).trans ((qr q g0 g2).trans (rr q g0 g1))
      · rintro q ⟨dis,src,dst,ep⟩ cut
        exact (cv.memory q ep).trans ((cu.frame q dis src dst).trans ((b.memory q src cut).trans (old q dis src dst))))
    simpa only [map_eq_bind_pure_comp,Function.comp_def,first,firstStop,d] using post
  have charge : stepRate es*first + stepRate es*d = stepRate es*(w l-1) := by rw [← Nat.mul_add,total]
  exact full.weaken (by omega) (fun _ _ z => z)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (startOf)
open S2795.Scheme (seqM)
open KeyRoot (Within)
open LeafHorner (EvalStart CoeffAt coeff_addr coeff_mid coeff_high evalWrites evaluates)
open LeafBuild (append_at append_prev snoc_last)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure KeptRow (s u : MachineState) (p : Pos) (l : ℕ) (fp : Word) (co ds : List ℕ) (c : ℕ) (cs : List Chain) : Prop where
  pc : u.pc = if c = L l then 0x3520 else 0x32e8
  frame : u.getReg .x8 = fp
  stack : u.getReg .x2 = walkSP fp
  leaf : u.getReg .x9 = BitVec.ofNat 64 (HT.leaf p l)
  layer : u.getReg .x18 = BitVec.ofNat 64 l
  keepReg : u.getReg .x19 = 1
  count : u.getReg .x23 = BitVec.ofNat 64 c
  mask : u.getReg .x24 = KeyRoot.Field.mask57
  size : u.getReg .x25 = BitVec.ofNat 64 (L l)
  tableReg : u.getReg .x26 = 360448
  modulus : u.getReg .x27 = 135
  countMem : u.getMem 362048 = BitVec.ofNat 64 co.length
  coeff : CoeffAt u co
  term : u.getMem (back fp 736) = termWord (HT.leaf p l)
  lenMem : u.getMem (back fp 776) = BitVec.ofNat 64 (L l)
  offMem : u.getMem (back fp 768) = BitVec.ofNat 64 (8*l)
  widthPtr : u.getMem (back fp 744) = widthSource l
  tables : Meta .signer u p l
  saved : Saved s u fp
  number : cs.length = c
  ends : Ends u fp (cs.map Chain.last)
  cutPtr : u.getMem (back fp 760) = cutOffsetSource l
  digits : Digits u l ds
  cuts : ∀ j < c, NodeAt u (cutAt l j) (cs.getD j default).cut
  memory : LeafFrame s u l fp true

theorem initial_kept {s u : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co ds : List ℕ}
    (hl : l < 3) (h : InitLeaf s u p l fp co ds true) : KeptRow s u p l fp co ds 0 [] := by
  have nonzero : 0 ≠ L l := by have := (length_limit (by omega : l < 4)).1;omega
  exact ⟨h.initial.pc.trans (if_neg nonzero).symm,h.initial.frame,h.stack,h.leaf,h.layer,h.keepReg,
    h.initial.index,h.initial.mask,h.length,h.initial.tableReg,h.initial.modulus,h.initial.tableLen,
    h.initial.coeff,h.initial.term,h.lenMem,h.offMem,h.widthPtr,h.tables,h.frame,rfl,
    fun _ z => (Nat.not_lt_zero _ z).elim,h.cutPtr,h.digits rfl,fun _ z => (Nat.not_lt_zero _ z).elim,fun q hq _ => h.unaffected q (by omega)⟩

theorem kept_eval {s u : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {co ds : List ℕ} {cs : List Chain}
    (r : Room fp) (hc : c < L l) (h : KeptRow s u p l fp co ds c cs) : EvalStart u fp co (HT.leaf p l) c := by
  have low := r.chainLow
  have high := r.high
  have aligned := r.aligned
  exact ⟨h.pc.trans (if_neg hc.ne),h.frame,⟨by omega,by unfold MEMORY_BYTES;omega,aligned⟩,
    h.tableReg,h.countMem,h.term,h.count,h.mask,h.modulus,h.coeff⟩

theorem kept_step {s u : MachineState} {p : Pos} {l c : ℕ} {fp : Word} {co ds : List ℕ} {cs : List Chain}
    {es : List Node} (r : Room fp) (hl : l < 3) (hf : 1890368 ≤ fp.toNat-1056) (hc : c < L l) (h : KeptRow s u p l fp co ds c cs)
    (he : es.length ≤ c) (heq : ∀ j < es.length, es.getD j 0 = (cs.map Chain.last).getD j 0)
    (hfold : L l-3 ≤ c → es.length = L l-3) :
    Within signImage u (chainM p l co ds es c) (2253+stepRate es*(w l-1))
      (fun v a => KeptRow s v p l fp co ds (c+1) (cs++[a])) := by
  have hl' : l < 4 := by omega
  have hc' := hc.trans_le (length_limit hl').2
  obtain ⟨v,n,k,hv,hn,hk,hpc,hval,hidx,hcount,hregs,hmem⟩ := evaluates (kept_eval r hc h) hc'
  have mv (q : Word) : v.getMem q = u.getMem q := congrFun hmem q
  have tables : Meta .signer v p l := by
    constructor <;> rw [mv]
    · exact h.tables.len
    · exact h.tables.width
    · exact h.tables.tree
  have start : ChainStart v p l c fp (startOf co (HT.leaf p l) c) true ds :=
    ⟨hpc,(hregs _ (by decide)).trans h.frame,(hregs _ (by decide)).trans h.stack,
      (hregs _ (by decide)).trans h.layer,hidx,(hregs _ (by decide)).trans h.leaf,
      (hregs _ (by decide)).trans h.keepReg,(mv _).trans h.widthPtr,tables,hval,fun _ => ⟨h.digits.size,h.digits.bound,fun j hj => (mv _).trans (h.digits.data j hj),
        (mv _).trans h.digits.offset⟩⟩
  have es_ends : Ends v fp es := by
    intro j hj
    rw [heq j hj,NodeAt,mv,mv,mv]
    exact h.ends j (by simp [h.number];omega)
  have sz := (hregs _ (by decide)).trans h.size
  have one := chain_keep start hl hc r hf ((mv _).trans h.cutPtr) hcount sz es_ends (by omega) hfold
  refine (Within.prefix_steps hv one (e:=2042) (hn.trans (by decide)) hk).weaken (by omega) ?_
  intro t a ht
  have reg (q : Reg) (hq : q ∈ KeptRegs) (htq : q ∉ evalWrites) :
      t.getReg q = u.getReg q := (ht.regs q hq).trans (hregs q htq)
  have keep (q : Word) (hq : LocalSafe q fp c) (hq' : untouched q (cutAt l c)) : t.getMem q = u.getMem q :=
    (ht.frame q hq hq').trans (mv q)
  have fixed (d : ℕ) (hd : 8 ≤ d ∧ d ≤ 104 ∨ 736 ≤ d ∧ d ≤ 784) :
      t.getMem (back fp d) = u.getMem (back fp d) := keep _ (safe_static r hc' hd)
        (cut_stack hl hc hf (by rw [slot_nat r (by omega)];omega))
  have ext (q : Word) (hq : q.toNat < fp.toNat-1056 ∨ fp.toNat ≤ q.toNat)
      (hcut : q.toNat < 1887488+24*layerOff l ∨ 1887488+24*(layerOff l+L l) ≤ q.toNat) :
      t.getMem q = u.getMem q := keep q (safe_stack_outside r hc' hq) (cut_outside hl hc (by omega))
  have cutmax : 1887488+24*(layerOff l+L l) ≤ 1890368 := by interval_cases l <;> decide
  have lo := r.chainLow
  have hi := r.high
  have table : Meta .signer t p l := by
    constructor
    · exact (ext _ (Or.inr (by rw [count_addr hl'];omega)) (Or.inr (by rw [count_addr hl'];omega))).trans h.tables.len
    · exact (ext _ (Or.inr (by rw [width_addr hl'];omega)) (Or.inr (by rw [width_addr hl'];omega))).trans h.tables.width
    · rw [ext _ (Or.inl (by rw [tree_addr hl'];omega)) (Or.inl (by rw [tree_addr hl'];omega))]
      exact h.tables.tree
  have coAt : CoeffAt t co := by
    refine ⟨h.coeff.length,h.coeff.bounded,?_⟩
    intro j hj
    have hsmall := hj.trans_le h.coeff.length.2
    have x := h.coeff.data j hj
    exact ⟨(ext _ (Or.inl (by rw [coeff_addr hsmall];omega)) (Or.inl (by rw [coeff_addr hsmall];omega))).trans x.low,
      (ext _ (Or.inl (by rw [coeff_mid hsmall];omega)) (Or.inl (by rw [coeff_mid hsmall];omega))).trans x.mid,
      by rw [ext _ (Or.inl (by rw [coeff_high hsmall];omega)) (Or.inl (by rw [coeff_high hsmall];omega))];exact x.high⟩
  refine ⟨ht.pc,(reg _ (by decide) (by decide)).trans h.frame,(reg _ (by decide) (by decide)).trans h.stack,
    (reg _ (by decide) (by decide)).trans h.leaf,(reg _ (by decide) (by decide)).trans h.layer,
    (reg _ (by decide) (by decide)).trans h.keepReg,(ht.regs _ (by decide)).trans hcount,
    (reg _ (by decide) (by decide)).trans h.mask,(reg _ (by decide) (by decide)).trans h.size,ht.coeffBase,
    (reg _ (by decide) (by decide)).trans h.modulus,(ext _ (Or.inl (by change 362048 < _;omega)) (Or.inl (by change 362048 < _;omega))).trans h.countMem,coAt,
    (fixed _ (by decide)).trans h.term,(fixed _ (by decide)).trans h.lenMem,(fixed _ (by decide)).trans h.offMem,
    (fixed _ (by decide)).trans h.widthPtr,table,h.saved.move (fun d dl dh => fixed d (Or.inl ⟨dl,dh⟩)),
    by simp [h.number],?_,(fixed _ (by decide)).trans h.cutPtr,?_,?_,?_⟩
  · intro j hj
    rw [List.map_append,List.map_singleton]
    have len : (cs.map Chain.last).length = c := by simp [h.number]
    by_cases eq : j=c
    · rw [eq,← len,snoc_last]
      simpa only [len] using ht.endpoint
    · have old : j < (cs.map Chain.last).length := by simp only [List.length_map,List.length_append,h.number,List.length_singleton] at hj;omega
      rw [append_prev _ _ _ _ old]
      have hjc : j < c := by simpa only [List.length_map,h.number] using old
      have stable (d : ℕ) (hd : d < 3) :
          t.getMem (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) =
            u.getMem (endAddr (endBase fp) j+BitVec.ofNat 64 (8*d)) := by
        rw [end_limb (hjc.trans hc') hd]
        have a := slot_nat r (by omega : 728-24*j-8*d ≤ 1056)
        exact keep _ (local_safe r hc' (by omega) (by omega) (by omega))
          (cut_stack hl hc hf (by omega))
      have e0 : t.getMem (endAddr (endBase fp) j) = u.getMem (endAddr (endBase fp) j) := by
        simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using stable 0 (by decide)
      rw [NodeAt,e0,stable 1 (by decide),stable 2 (by decide)]
      exact h.ends j old
  · refine ⟨h.digits.size,h.digits.bound,?_,?_⟩
    · intro j hj
      have len := (length_limit hl').2
      have na : (digitsAt j).toNat = 1887312+8*j := by
        rw [digitsAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact (ext _ (Or.inl (by omega)) (Or.inl (by omega))).trans (h.digits.data j hj)
    · have a : (cutOffsetSource l).toNat = 16773560+8*l := cut_offset_addr hl'
      exact (ext (cutOffsetSource l) (Or.inr (by rw [a];omega)) (Or.inr (by rw [a];omega))).trans h.digits.offset
  · intro j hj
    by_cases eq : j = c
    · subst j
      rw [← h.number,snoc_last]
      simpa only [h.number] using ht.cut
    · have less : j < c := by omega
      have prev (d : ℕ) (hd : d < 3) :
          t.getMem (cutAt l j+BitVec.ofNat 64 (8*d)) = u.getMem (cutAt l j+BitVec.ofNat 64 (8*d)) := by
        apply keep _ (safe_stack_outside r hc' (Or.inl ?_)) (cut_outside hl hc (Or.inl ?_))
        · rw [cut_limb_nat hl (less.trans hc) hd]
          omega
        · rw [cut_limb_nat hl (less.trans hc) hd]
          omega
      have eq0 : t.getMem (cutAt l j) = u.getMem (cutAt l j) := by
        simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero] using prev 0 (by decide)
      have lj : j < cs.length := h.number.symm ▸ less
      rw [NodeAt,eq0,prev 1 (by decide),prev 2 (by decide),append_prev _ _ _ _ lj]
      exact h.cuts j less
  · intro q hq he
    have hf' := he.resolve_left (by decide)
    exact (ext q hq hf').trans (h.memory q hq he)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2795.Scheme (seqM)
open KeyRoot (Within)
open LeafBuild (append_at append_prev)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def keptCharge (l rate : ℕ) := 2253+rate*(w l-1)

theorem kept_rows {s u : MachineState} {p : Pos} {l c n : ℕ} {fp : Word} {co ds : List ℕ} {cs : List Chain}
    {es : List Node} (r : Room fp) (hl : l < 3) (hf : 1890368 ≤ fp.toNat-1056) (h : KeptRow s u p l fp co ds c cs) (hn : c+n ≤ L l)
    (plan : RowPlan l c n cs es) :
    Within signImage u (seqM (chainM p l co ds es) n c) (keptCharge l (stepRate es)*n)
      (fun v as => as.length = n ∧ KeptRow s v p l fp co ds (c+n) (cs++as)) := by
  induction n generalizing u c cs with
  | zero =>
    simp only [seqM,Nat.mul_zero,Nat.add_zero]
    exact Within.ret [] ⟨rfl,by simpa only [List.append_nil] using h⟩
  | succ n ih =>
    have fit : es.length ≤ c := by
      rcases plan with ⟨rfl,_⟩|⟨ha,hb,_⟩
      · exact Nat.zero_le _
      · omega
    have heq (j : ℕ) (hj : j < es.length) : es.getD j 0 = (cs.map Chain.last).getD j 0 := by
      rcases plan with ⟨rfl,_⟩|⟨_,_,he⟩
      · exact (Nat.not_lt_zero _ hj).elim
      · exact he _ hj
    have fold (hc : L l-3 ≤ c) : es.length = L l-3 := by
      rcases plan with ⟨_,a⟩|⟨_,a,_⟩ <;> omega
    have one := kept_step r hl hf (by omega) h fit heq fold
    rw [seqM,Nat.mul_succ,Nat.add_comm (keptCharge l (stepRate es)*n)]
    refine one.bind ?_
    intro v a av
    have next := ih av (by omega) (plan.advance h.number a)
    have out := next.bind (e:=0) (f:=fun ys => pure (a::ys))
      (Q:=fun t as => as.length = n+1 ∧ KeptRow s t p l fp co ds (c+(n+1)) (cs++as)) ?_
    · simpa only [Nat.add_zero] using out
    rintro t as ⟨len,arow⟩
    apply Within.ret
    refine ⟨by simp [len],?_⟩
    simpa only [List.append_assoc,List.singleton_append,show c+1+n = c+(n+1) by omega] using arow

theorem kept_ready {s u : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co ds : List ℕ} {xs ts : List Chain}
    (r : Room fp) (hl : l < 3) (h : KeptRow s u p l fp co ds (L l) (xs++ts)) (hx : xs.length = L l-3) (ht : ts.length = 3) :
    LeafReady u p l fp (ts.map Chain.last) := by
  have ha : l < 4 := by omega
  have ends (j : ℕ) (hj : j < 3) :
      (endTriple u fp l j).Holds ((ts.map Chain.last).getD j 0) := by
    have e := h.ends (L l-3+j) (by simp [hx,ht];omega)
    apply end_triple_read ha hj
    rw [List.map_append,← show (xs.map Chain.last).length = L l-3 by simp [hx],append_at] at e
    simpa only [List.length_map,hx] using e
  exact ⟨h.pc.trans (if_pos rfl),r,ha,h.stack,h.frame,h.lenMem,h.offMem,h.layer,
    by rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := leaf_bound (p:=p) hl;omega)],
    h.tables.tree,ends 0 (by decide),ends 1 (by decide),ends 2 (by decide)⟩

theorem build_keep {s : MachineState} {p : Pos} {l : ℕ} {fp : Word} {co ds : List ℕ}
    (h : LeafInput s p l fp co ds true) :
    Within signImage s (buildLeafM p l co ds) (leafCost l)
      (fun u a => LeafReturn s u l fp true a) := by
  have hl := h.layerBound
  have ll := (length_limit (by omega : l < 4)).1
  obtain ⟨v,hv,iv⟩ := enter_leaf h
  have running : Within signImage v (buildLeafM p l co ds) (keptCharge l 171*(L l-3)+(keptCharge l 226*3+231))
      (fun u a => LeafReturn s u l fp true a) := by
    rw [buildLeafM]
    have first := kept_rows (n:=L l-3) (es:=[]) h.room hl (h.digitFrame rfl) (initial_kept hl iv) (by omega) (Or.inl ⟨rfl,by omega⟩)
    refine first.bind (e:=keptCharge l 226*3+231) ?_
    rintro w xs ⟨xlen,hw⟩
    have rw' : KeptRow s w p l fp co ds (L l-3) xs := by simpa only [Nat.zero_add,List.nil_append] using hw
    have second := kept_rows (n:=3) (es:=xs.map Chain.last) h.room hl (h.digitFrame rfl) rw' (by omega)
      (Or.inr ⟨le_rfl,by simp [xlen],fun _ _ => rfl⟩)
    have rate : stepRate (xs.map Chain.last) = 226 := by
      unfold stepRate
      rw [List.length_map,xlen,if_neg (by omega)]
    rw [rate] at second
    refine second.bind (e:=231) ?_
    rintro u ts ⟨tlen,hu⟩
    have finrow : KeptRow s u p l fp co ds (L l) (xs++ts) := by
      simpa only [show L l-3+3 = L l by omega] using hu
    have fin := finish (kept_ready h.room hl finrow xlen tlen) finrow.saved
    have map := fin.bind (e:=0) (f:=fun x => pure (⟨x,xs++ts⟩ : Leaf))
      (Q:=fun v a => LeafReturn s v l fp true a) (by
        rintro t x ⟨ret,mem⟩
        refine Within.ret _ ⟨ret.pc,ret.stack,?_,ret.node,?_,finrow.number,?_⟩
        · intro rr hr
          by_cases sp : rr = .x2
          · subst rr
            exact ret.stack.trans h.stack.symm
          · exact ret.regs rr (by cases rr <;> simp_all [FtsVerify.preserved,BuildFrame.saved])
        · intro q hq ex
          exact (mem q (by unfold Universal.Outside;omega)).trans (finrow.memory q hq ex)
        · intro _ c hc
          have n := cut_layout hl hc
          obtain ⟨a,b,d⟩ := n
          have room := h.digitFrame rfl
          have limit : 1887488+24*(layerOff l+L l) ≤ 1890368 := by interval_cases l <;> decide
          rw [NodeAt,mem _ (Or.inl (by omega)),
            mem _ (Or.inl (by omega)),mem _ (Or.inl (by omega))]
          exact finrow.cuts c hc)
    rw [Nat.add_zero,map_eq_bind_pure_comp,bind_assoc] at map
    simpa only [Function.comp_def,pure_bind] using map
  refine (Within.prefix_steps hv running (e:=62) (by decide) le_rfl).weaken ?_ (fun _ _ z => z)
  interval_cases l <;> decide

theorem leaf_spec : LeafSpec := by
  intro s p l fp co ds keep h
  cases keep with
  | true => exact build_keep h
  | false =>
    have a : LeafInput s p l fp co [] false :=
      ⟨h.pc,h.layerBound,h.room,h.stack,h.layer,h.leaf,h.keepReg,h.tables,h.coeff,h.coeffLen,
        fun no => Bool.noConfusion no,h.digitFrame⟩
    exact build_no_keep a

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerSave
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
open Universal
open LowerLeaf (slot_nat slot_add slot_access)
open S2769 (nGrps)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 15 instructions, 15 ordinary cycles. -/
def saveEnterCode : List (BitVec 32) := [
  0xfe010113#32, 0x00113c23#32, 0x00813823#32, 0x00913423#32, 0x01213023#32,
  0x02010413#32, 0x00050493#32, 0x00351513#32, 0x000585b7#32, 0x62058593#32,
  0x00a58533#32, 0x00053503#32, 0x00300593#32, 0x00154913#32, 0x02b49863#32]

shrincs_block saveEnterRun := symRun {noAlias := true} saveEnterCode 0x5740#64 15

theorem saveEnter_at : CodeAt signImage 0x5740#64 saveEnterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 12 ordinary cycles. -/
def lowerCoeffCallCode : List (BitVec 32) := [
  0xaaaab5b7#32, 0xaab5859b#32, 0x02059613#32, 0x00c585b3#32, 0x02b535b3#32,
  0x0035d593#32, 0x00048513#32, 0xffffd097#32, 0x548080e7#32]

shrincs_block lowerCoeffCallRun := symRun {noAlias := true} lowerCoeffCallCode 0x57a8#64 9

theorem lowerCoeffCall_at : CodeAt signImage 0x57a8#64 lowerCoeffCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def leafIndexSlot (l : ℕ) : Word := BitVec.ofNat 64 (362016+8*l)
def siblingSlot (l : ℕ) : Word := BitVec.ofNat 64 (364464+16*l)
def savedCoeffSlot (l j : ℕ) : Word := BitVec.ofNat 64 (LowerArithmetic.storedCoeffAddress l j)

structure Input (s : MachineState) (seed : Seed) (p : Pos) (l : ℕ) (fp : Word) : Prop where
  pc : s.pc = 0x5740
  layerBound : l < 3
  stack : s.getReg .x2 = fp
  room : LowerLeaf.Room (back fp 32)
  fpRoom : LowerLeaf.Room fp
  layer : s.getReg .x10 = BitVec.ofNat 64 l
  index : s.getMem (leafIndexSlot l) = BitVec.ofNat 64 (HT.leaf p l)
  tables : Meta .signer s p l
  leaves : s.getMem (totalSlot l) = BitVec.ofNat 64 (N l)
  low : s.getMem 339536 = seed.extractLsb' 0 64
  high : s.getMem 339544 = seed.extractLsb' 64 64

def saveAdjusted (fp : Word) := back fp 32
def SaveRegs : List Reg := [.x1,.x8,.x9,.x18]
def saveOff (r : Reg) : ℕ :=
  if r = .x1 then 8 else if r = .x8 then 16 else if r = .x9 then 24 else 32

def Saved (s u : MachineState) (fp : Word) :=
  ∀ r ∈ SaveRegs, u.getMem (back fp (saveOff r)) = s.getReg r

structure Called (s u : MachineState) (seed : Seed) (p : Pos) (l : ℕ) (fp : Word) : Prop where
  coeff : CoeffInput u seed p l (sibIndex p l/12) (saveAdjusted fp)
  frameReg : u.getReg .x8 = fp
  layerReg : u.getReg .x9 = BitVec.ofNat 64 l
  siblingReg : u.getReg .x18 = BitVec.ofNat 64 (sibIndex p l)
  ret : u.getReg .x1 = 0x57cc
  saved : Saved s u fp
  regs : ∀ r ∈ FtsVerify.preserved, r ∉ [.x1,.x2,.x8,.x9,.x18] → u.getReg r = s.getReg r
  memory : ∀ q : Word, q.toNat < fp.toNat-32 ∨ fp.toNat ≤ q.toNat → u.getMem q = s.getMem q

theorem sibling_index_bound {p : Pos} {l : ℕ} (hl : l < 3) :
    sibIndex p l < N l ∧ sibIndex p l/12 < nGrps l := by
  have b : HT.leaf p l < N l := Nat.mod_lt _ (by interval_cases l <;> decide)
  have a := (LowerArithmetic.sibling_in_group hl b).1
  exact ⟨a,(LowerArithmetic.indexed_leaf hl a).1⟩

theorem sibling_word (i : ℕ) :
    BitVec.ofNat 64 i ^^^ 1#64 = BitVec.ofNat 64 (i ^^^ 1) := by
  exact (BitVec.ofNat_xor (x:=i) (y:=1)).symm

def entered (s : MachineState) := saveEnterRun.res.toState s
def afterCoeffCall (s : MachineState) := lowerCoeffCallRun.res.toState (entered s)

theorem enter {s : MachineState} {seed : Seed} {p : Pos} {l : ℕ} {fp : Word}
    (h : Input s seed p l fp) :
    ∃ u, Steps signImage s 24 27 u ∧ Called s u seed p l fp := by
  let t := entered s
  let u := afterCoeffCall s
  have low := h.fpRoom.chainLow
  have high := h.fpRoom.high
  have hl := h.layerBound
  have add (i : ℕ) (hi : i < 4) : (BitVec.ofNat 64 i <<< ((3#64).toNat%64))+362016#64 = leafIndexSlot i := by
    interval_cases i <;> decide
  have a := add l (by omega)
  have ob : saveEnterRun.res.obligs s := by
    simp only [Result.obligs,saveEnterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.stack,h.layer,a]
    have le : (leafIndexSlot l).toNat = 362016+8*l := by interval_cases l <;> decide
    have off (d : ℕ) (hd : d ≤ 32) : leafIndexSlot l ≠ back fp d := by
      rw [ne_eq,BitVec.toNat_eq,le,slot_nat h.fpRoom (by omega)]
      omega
    exact ⟨off 8 (by decide),off 16 (by decide),off 24 (by decide),off 32 (by decide),
      by interval_cases l <;> decide,
      slot_access h.fpRoom (d:=32) (by decide) (by decide) (by decide),
      slot_access h.fpRoom (d:=24) (by decide) (by decide) (by decide),
      slot_access h.fpRoom (d:=16) (by decide) (by decide) (by decide),
      slot_access h.fpRoom (d:=8) (by decide) (by decide) (by decide)⟩
  have ht : Steps signImage s 15 15 t := symRun_sound saveEnterRun saveEnter_at s h.pc ob
  have pt : t.pc = 0x57a8 := by
    simp only [t,entered,Result.toState,SymState.toState_pc,saveEnterRun.res,E.eval,CmpOp.eval,h.layer]
    interval_cases l <;> decide
  have hu : Steps signImage t 9 12 u := symRun_sound lowerCoeffCallRun lowerCoeffCall_at t pt (by trivial)
  have el : t.getReg .x9 = BitVec.ofNat 64 l := h.layer
  have i : t.getReg .x10 = BitVec.ofNat 64 (HT.leaf p l) := by
    simp only [t,entered,Result.toState,SymState.toState_getReg,saveEnterRun.res,RegFile.get,E.eval,BinOp.eval,h.layer,a]
    exact h.index
  have isib : u.getReg .x18 = BitVec.ofNat 64 (sibIndex p l) := by
    change t.getReg .x18 = _
    simp only [t,entered,Result.toState,SymState.toState_getReg,saveEnterRun.res,RegFile.get,E.eval,BinOp.eval,h.layer,a,h.index]
    exact sibling_word _
  have g : u.getReg .x11 = BitVec.ofNat 64 (sibIndex p l/12) := by
    change rv64_mulhu (t.getReg .x10) 0xaaaaaaaaaaaaaaab#64 >>> 3 = _
    rw [i,LowerArithmetic.native_group_index (LowerLeaf.leaf_bound hl),sibIndex,LowerArithmetic.same_sibling_group]
  have mt (q : Word) : u.getMem q =
      if q = back fp 32 then s.getReg .x18 else if q = back fp 24 then s.getReg .x9 else
      if q = back fp 16 then s.getReg .x8 else if q = back fp 8 then s.getReg .x1 else s.getMem q := by
    have eq : u.mem = t.mem := rfl
    change u.mem q = _
    rw [eq]
    change t.getMem q = _
    dsimp only [t,entered]
    rw [Result.toState,SymState.toState_getMem]
    simp only [saveEnterRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,
      show (0#64) = (0:Word) by rfl,add_zero,slot_add (d:=32) (k:=8) (by decide) (by decide),
      slot_add (d:=32) (k:=16) (by decide) (by decide),slot_add (d:=32) (k:=24) (by decide) (by decide)]
    rfl
  have mem (q : Word) (hq : q.toNat < fp.toNat-32 ∨ fp.toNat ≤ q.toNat) : u.getMem q = s.getMem q := by
    have ne (d : ℕ) (hd : 8 ≤ d ∧ d ≤ 32) : q ≠ back fp d := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat h.fpRoom (by omega)]
      omega
    rw [mt,if_neg (ne _ (by decide)),if_neg (ne _ (by decide)),if_neg (ne _ (by decide)),if_neg (ne _ (by decide))]
  have sv : Saved s u fp := by
    intro rr hr
    have disj (d e : ℕ) (hd : d ≤ 32) (he : e ≤ 32) (hne : d ≠ e) : back fp d ≠ back fp e := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat h.fpRoom (by omega),slot_nat h.fpRoom (by omega)]
      omega
    rw [mt]
    cases rr <;> simp_all only [SaveRegs,saveOff,List.mem_cons,List.mem_nil_iff,false_or,reduceCtorEq,if_pos,if_false]
    all_goals repeat' first | rw [if_pos rfl] | rw [if_neg (disj _ _ (by decide) (by decide) (by decide))]
  have bounds := sibling_index_bound (p:=p) hl
  have up : fp.toNat ≤ (totalSlot l).toNat := by
    have a : (totalSlot l).toNat = 16773496+8*l := by interval_cases l <;> decide
    omega
  have frame : u.getReg .x8 = fp := by
    change t.getReg .x8 = _
    simp only [t,entered,Result.toState,SymState.toState_getReg,saveEnterRun.res,RegFile.get,E.eval,BinOp.eval,h.stack]
  have rt : RegsPreserved [.x2,.x8,.x9,.x10,.x11,.x18] s t := SymState.regsPreserved rfl _ _
  have ru : RegsPreserved [.x1,.x10,.x11,.x12] t u := SymState.regsPreserved rfl _ _
  refine ⟨u,ht.trans hu,⟨rfl,by change s.getReg .x2+18446744073709551584#64 = _;rw [h.stack];rfl,h.room.toCoeffRoom,
    el,g,by omega,bounds.2,(mem _ (Or.inr up)).trans h.leaves,?_,?_,?_⟩,frame,el,isib,rfl,sv,?_,mem⟩
  · rw [mem _ (Or.inl (by rw [show treeSlot l = BitVec.ofNat 64 (8*l)+trBase .signer from rfl,LowerLeaf.tree_addr (by omega)];omega))]
    exact h.tables.tree
  · exact (mem _ (Or.inl (by change 339536 < _;omega))).trans h.low
  · exact (mem _ (Or.inl (by change 339544 < _;omega))).trans h.high
  · intro rr hr hn
    exact (ru rr (by cases rr <;> simp_all [FtsVerify.preserved])).trans
      (rt rr (by cases rr <;> simp_all [FtsVerify.preserved]))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerSave

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerSave
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
open Universal
open LowerLeaf (slot_nat slot_add slot_access)
open S2769 (nGrps)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 3 instructions, 3 ordinary cycles. -/
def copyCountCode : List (BitVec 32) := [
  0x00058537#32, 0x64053503#32, 0x04050463#32]

shrincs_block copyCountRun := symRun {noAlias := true} copyCountCode 0x57cc#64 3

theorem copyCount_at : CodeAt signImage 0x57cc#64 copyCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 10 ordinary cycles. -/
def copyStartCode : List (BitVec 32) := [
  0x25800593#32, 0x02b485b3#32, 0x00059637#32, 0x8a060613#32, 0x00b605b3#32,
  0x00058637#32, 0x64860613#32]

shrincs_block copyStartRun := symRun {noAlias := true} copyStartCode 0x57d8#64 7

theorem copyStart_at : CodeAt signImage 0x57d8#64 copyStartCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def copyRecordCode : List (BitVec 32) := [
  0x01063683#32, 0x00863703#32, 0x00063783#32, 0x00d5b823#32, 0x00e5b423#32,
  0x00f5b023#32, 0xfff50513#32, 0x01860613#32, 0x01858593#32, 0xfc051ee3#32]

shrincs_block copyRecordRun := symRun {noAlias := true} copyRecordCode 0x57f4#64 10

theorem copyRecord_at : CodeAt signImage 0x57f4#64 copyRecordCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def siblingCallCode : List (BitVec 32) := [
  0x00048513#32, 0x00090593#32, 0x00000613#32, 0xffffd097#32, 0x7e8080e7#32]

shrincs_block siblingCallRun := symRun {noAlias := true} siblingCallCode 0x581c#64 5

theorem siblingCall_at : CodeAt signImage 0x581c#64 siblingCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def storedAt (s : MachineState) (l : ℕ) (co : List ℕ) (n : ℕ) :=
  ∀ j < n, VerifyInput.ValueAt s (savedCoeffSlot l j) (co.getD j 0)

def sourceWord (j : ℕ) : Word := LeafHorner.coeffPtr j
def frameLow (l : ℕ) := 362656+600*l

theorem stored_limb {l j d : ℕ} (hl : l < 3) (hj : j < 25) (hd : d < 3) :
    (savedCoeffSlot l j+BitVec.ofNat 64 (8*d)).toNat = frameLow l+24*j+8*d := by
  unfold savedCoeffSlot LowerArithmetic.storedCoeffAddress frameLow
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem stored_zero {l j : ℕ} (hl : l < 3) (hj : j < 25) :
    (savedCoeffSlot l j).toNat = frameLow l+24*j := by
  simpa only [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,Nat.mul_zero] using stored_limb hl hj (by decide : 0<3)

theorem source_increment (j : ℕ) : sourceWord j+24#64 = sourceWord (j+1) := by
  unfold sourceWord LeafHorner.coeffPtr Routing.cell
  rw [add_assoc]
  change (362056 : Word) + (BitVec.ofNat 64 (8*(3*j)) + BitVec.ofNat 64 24) = _
  rw [bv_ofNat_add,show 8*(3*j)+24 = 8*(3*(j+1)) by omega]

theorem stored_increment (l j : ℕ) : savedCoeffSlot l j+24#64 = savedCoeffSlot l (j+1) := by
  unfold savedCoeffSlot LowerArithmetic.storedCoeffAddress
  change BitVec.ofNat 64 (362656+600*l+24*j)+BitVec.ofNat 64 24 = _
  rw [bv_ofNat_add,show 362656+600*l+24*j+24 = 362656+600*l+24*(j+1) by omega]

structure CopyAt (s u : MachineState) (l : ℕ) (co : List ℕ) (j : ℕ) : Prop where
  pc : u.pc = if j = co.length then 0x581c else 0x57f4
  remain : u.getReg .x10 = BitVec.ofNat 64 (co.length-j)
  src : u.getReg .x12 = sourceWord j
  dst : u.getReg .x11 = savedCoeffSlot l j
  stored : storedAt u l co j
  frame : ∀ q : Word, q.toNat < frameLow l ∨ frameLow l+24*j ≤ q.toNat → u.getMem q = s.getMem q
  regs : RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15] s u

def copyBranch (s : MachineState) := copyCountRun.res.toState s
def copyBegin (s : MachineState) := copyStartRun.res.toState (copyBranch s)
def copyNext (s : MachineState) := copyRecordRun.res.toState s

theorem start_copy {s : MachineState} {l : ℕ} {co : List ℕ} (hl : l < 3)
    (hpc : s.pc = 0x57cc) (hr : s.getReg .x9 = BitVec.ofNat 64 l)
    (cnt : s.getMem 362048 = BitVec.ofNat 64 co.length)
    (len : 1 ≤ co.length ∧ co.length ≤ 25) :
    Steps signImage s 10 13 (copyBegin s) ∧ CopyAt s (copyBegin s) l co 0 := by
  have c : (BitVec.ofNat 64 co.length) ≠ 0#64 := by
    rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change co.length ≠ 0
    omega
  have ob : copyCountRun.res.obligs s := by
    simp only [Result.obligs,copyCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
  let t := copyBranch s
  have hs : Steps signImage s 3 3 t := symRun_sound copyCountRun copyCount_at s hpc ob
  have pc : t.pc = 0x57d8 := by
    simp only [t,copyBranch,Result.toState,SymState.toState_pc,copyCountRun.res,E.eval,CmpOp.eval,beq_iff_eq]
    rw [show (362048#64) = (362048:Word) from rfl,cnt,if_neg c]
    rfl
  have ht : Steps signImage t 7 10 (copyBegin s) := symRun_sound copyStartRun copyStart_at t pc (by trivial)
  have count : (copyBegin s).getReg .x10 = BitVec.ofNat 64 (co.length-0) := by
    change s.getMem 362048 = _
    simpa only [Nat.sub_zero] using cnt
  have dst : (copyBegin s).getReg .x11 = savedCoeffSlot l 0 := by
    have lr : t.getReg .x9 = BitVec.ofNat 64 l := hr
    simp only [copyBegin,show copyBranch s = t from rfl,Result.toState,SymState.toState_getReg,copyStartRun.res,RegFile.get,E.eval,BinOp.eval,lr]
    interval_cases l <;> decide
  have r0 : RegsPreserved [.x10,.x11] s t := SymState.regsPreserved rfl _ _
  have r1 : RegsPreserved [.x11,.x12] t (copyBegin s) := SymState.regsPreserved rfl _ _
  refine ⟨hs.trans ht,?_,count,rfl,dst,fun j hj => (Nat.not_lt_zero j hj).elim,fun _ _ => rfl,
    r0.trans r1 (by decide) (by decide)⟩
  rw [if_neg (by omega)]
  rfl

theorem copy_one {s u : MachineState} {l j : ℕ} {co : List ℕ} (hl : l < 3) (hj : j < co.length)
    (coAt : LeafHorner.CoeffAt s co) (h : CopyAt s u l co j) :
    Steps signImage u 10 10 (copyNext u) ∧ CopyAt s (copyNext u) l co (j+1) := by
  have small := hj.trans_le coAt.length.2
  have src0 : (sourceWord j).toNat = 362056+24*j := LeafHorner.coeff_addr small
  have src1 : (sourceWord j+8#64).toNat = 362056+24*j+8 := by rw [sourceWord,LeafHorner.coeff_mid small];omega
  have src2 : (sourceWord j+16#64).toNat = 362056+24*j+16 := by rw [sourceWord,LeafHorner.coeff_high small];omega
  have dst0 := stored_zero hl small
  have dst1 : (savedCoeffSlot l j+8#64).toNat = frameLow l+24*j+8 := stored_limb hl small (by decide : 1<3)
  have dst2 : (savedCoeffSlot l j+16#64).toNat = frameLow l+24*j+16 := stored_limb hl small (by decide : 2<3)
  have ob : copyRecordRun.res.obligs u := by
    simp only [Result.obligs,copyRecordRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.src,h.dst,
      show (0#64) = (0:Word) by rfl,add_zero]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply accessValid_of_nat <;>
      (first | rw [src0] | rw [src1] | rw [src2] | rw [dst0] | rw [dst1] | rw [dst2]) <;> (try simp only [frameLow,MEMORY_BYTES]) <;> omega
  have step := symRun_sound copyRecordRun copyRecord_at u (h.pc.trans (if_neg hj.ne)) ob
  have cap := coAt.length.2
  have sub : u.getReg .x10+18446744073709551615#64 = BitVec.ofNat 64 (co.length-(j+1)) := by
    rw [h.remain,show 18446744073709551615#64 = BitVec.ofNat 64 18446744073709551615 by rfl,bv_ofNat_add]
    have eq : co.length-j+18446744073709551615 = co.length-(j+1)+2^64 := by omega
    rw [eq,BitVec.ofNat_add,show BitVec.ofNat 64 (2^64) = (0:Word) from rfl,add_zero]
  have eq : u.getReg .x10+18446744073709551615#64 = 0#64 ↔ j+1 = co.length := by
    rw [sub,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change co.length-(j+1)=0 ↔ _
    omega
  have pc : (copyNext u).pc = if j+1 = co.length then 0x581c else 0x57f4 := by
    simp only [copyNext,Result.toState,SymState.toState_pc,copyRecordRun.res,E.eval,BinOp.eval,CmpOp.eval,
      bne_iff_ne,ne_eq,eq,ite_not]
    rfl
  have next (q : Word) : (copyNext u).getMem q =
      if q = savedCoeffSlot l j then s.getMem (sourceWord j) else
      if q = savedCoeffSlot l j+8#64 then s.getMem (sourceWord j+8#64) else
      if q = savedCoeffSlot l j+16#64 then s.getMem (sourceWord j+16#64) else u.getMem q := by
    dsimp only [copyNext]
    rw [Result.toState,SymState.toState_getMem]
    simp only [copyRecordRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.src,h.dst,
      show (0#64) = (0:Word) by rfl,add_zero,
      h.frame _ (Or.inl (by rw [src0];unfold frameLow;omega)),
      h.frame _ (Or.inl (by rw [src1];unfold frameLow;omega)),
      h.frame _ (Or.inl (by rw [src2];unfold frameLow;omega))]
  have unchanged (q : Word) (hq : q.toNat < frameLow l+24*j ∨ frameLow l+24*(j+1) ≤ q.toNat) :
      (copyNext u).getMem q = u.getMem q := by
    rw [next,if_neg (by rw [BitVec.toNat_eq,dst0];omega),
      if_neg (by rw [BitVec.toNat_eq,dst1];omega),if_neg (by rw [BitVec.toNat_eq,dst2];omega)]
  have reg : RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15] u (copyNext u) := SymState.regsPreserved rfl _ _
  refine ⟨step,pc,sub,?_,?_,?_,fun q hq => (unchanged q (by omega)).trans (h.frame q (by omega)),
    h.regs.trans reg (fun _ a => a) (fun _ a => a)⟩
  · change u.getReg .x12+24#64 = _
    rw [h.src,source_increment]
  · change u.getReg .x11+24#64 = _
    rw [h.dst,stored_increment]
  · intro k hk
    by_cases k_eq : k=j
    · subst k
      have ab : savedCoeffSlot l j+8#64 ≠ savedCoeffSlot l j := by rw [ne_eq,BitVec.toNat_eq,dst1,dst0];omega
      have ac : savedCoeffSlot l j+16#64 ≠ savedCoeffSlot l j := by rw [ne_eq,BitVec.toNat_eq,dst2,dst0];omega
      have bc : savedCoeffSlot l j+16#64 ≠ savedCoeffSlot l j+8#64 := by rw [ne_eq,BitVec.toNat_eq,dst2,dst1];omega
      have val := coAt.data j hj
      constructor
      · rw [next,if_pos rfl];exact val.low
      · rw [next,if_neg ab,if_pos rfl];exact val.mid
      · rw [next,if_neg ac,if_neg bc,if_pos rfl];exact val.high
    · have old := h.stored k (by omega)
      have ks : k < 25 := by omega
      constructor
      · rw [unchanged _ (Or.inl (by rw [stored_zero hl ks];omega))];exact old.low
      · rw [unchanged _ (Or.inl (by rw [stored_limb hl ks (by decide : 1<3)];omega))];exact old.mid
      · rw [unchanged _ (Or.inl (by rw [stored_limb hl ks (by decide : 2<3)];omega))];exact old.high

theorem finish_copy {s u : MachineState} {l j n : ℕ} {co : List ℕ} (hl : l < 3)
    (coAt : LeafHorner.CoeffAt s co) (h : CopyAt s u l co j) (total : j+n = co.length) :
    ∃ v, Steps signImage u (10*n) (10*n) v ∧ CopyAt s v l co co.length := by
  induction n generalizing j u with
  | zero =>
    simp only [Nat.add_zero] at total
    subst j
    exact ⟨u,Steps.refl u,h⟩
  | succ n ih =>
    have one := copy_one hl (by omega : j < co.length) coAt h
    obtain ⟨v,hv,z⟩ := ih one.2 (by omega)
    exact ⟨v,by simpa only [Nat.mul_succ,Nat.add_comm (10*n)] using one.1.trans hv,z⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerSave

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerSave
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
open Universal
open LowerLeaf (slot_nat slot_add slot_access)
open S2769 (nGrps)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 6 instructions, 6 ordinary cycles. -/
def siblingStoreCode : List (BitVec 32) := [
  0x00449493#32, 0x00059637#32, 0xfb060613#32, 0x00960633#32, 0x00b63423#32,
  0x00a63023#32]

shrincs_block siblingStoreRun := symRun {noAlias := true} siblingStoreCode 0x5830#64 6

theorem siblingStore_at : CodeAt signImage 0x5830#64 siblingStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def saveReturnCode : List (BitVec 32) := [
  0x01813083#32, 0x01013403#32, 0x00813483#32, 0x00013903#32, 0x02010113#32,
  0x00008067#32]

shrincs_block saveReturnRun := symRun {noAlias := true} saveReturnCode 0x5848#64 6

theorem saveReturn_at : CodeAt signImage 0x5848#64 saveReturnCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def SiblingAt (s : MachineState) (l : ℕ) (x : Node) : Prop :=
  (⟨s.getMem (siblingSlot l),s.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds x

def Frame (s u : MachineState) (l : ℕ) (fp : Word) : Prop :=
  ∀ q : Word, (q.toNat < fp.toNat-1088 ∨ fp.toNat ≤ q.toNat) →
    (q.toNat < 362048 ∨ 362656 ≤ q.toNat) →
    (q.toNat < frameLow l ∨ frameLow l+600 ≤ q.toNat) →
    (q.toNat < 364464+16*l ∨ 364464+16*(l+1) ≤ q.toNat) → u.getMem q = s.getMem q

structure Returned (s u : MachineState) (l : ℕ) (fp : Word) (out : Contest.Saved) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = fp
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  coeff : out.co.length = S2769.grpCoefs l ((s.getMem (leafIndexSlot l)).toNat/12)
  coeffBound : ∀ j < out.co.length, out.co.getD j 0 < S2769.P_F
  stored : storedAt u l out.co out.co.length
  sibling : SiblingAt u l out.leaf.node
  frame : Frame s u l fp

def storedSibling (s : MachineState) := siblingStoreRun.res.toState s
def returned (s : MachineState) := saveReturnRun.res.toState s

theorem store_sibling {s : MachineState} {l : ℕ} {x : Node}
    (hl : l < 3) (hpc : s.pc = 0x5830) (layer : s.getReg .x9 = BitVec.ofNat 64 l)
    (h : (⟨s.getReg .x10,s.getReg .x11,0⟩ : Triple).Holds x) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x5848 ∧ SiblingAt u l x ∧
      RegsPreserved [.x9,.x12] s u ∧
      ∀ q : Word, (q.toNat < 364464+16*l ∨ 364464+16*(l+1) ≤ q.toNat) → u.getMem q = s.getMem q := by
  have ad : (BitVec.ofNat 64 l <<< ((4#64).toNat % 64))+364464#64 = siblingSlot l := by interval_cases l <;> decide
  have ad' : (BitVec.ofNat 64 l <<< ((4#64).toNat % 64))+364472#64 = siblingSlot l+8#64 := by
    rw [← ad,add_assoc]
    rfl
  have ob : siblingStoreRun.res.obligs s := by
    simp only [Result.obligs,siblingStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,layer,ad,ad',
      show (0#64) = (0:Word) from rfl,add_zero]
    interval_cases l <;> decide
  have a0 : (siblingSlot l).toNat = 364464+16*l := by interval_cases l <;> decide
  have a1 : (siblingSlot l+8#64).toNat = 364464+16*l+8 := by interval_cases l <;> decide
  have mem (q : Word) : (storedSibling s).getMem q =
      if q = siblingSlot l then s.getReg .x10 else
      if q = siblingSlot l+8#64 then s.getReg .x11 else s.getMem q := by
    dsimp only [storedSibling]
    rw [Result.toState,SymState.toState_getMem]
    simp only [siblingStoreRun.res,memEval,Addr.eval,E.eval,BinOp.eval,layer,ad,ad',
      show (0#64) = (0:Word) from rfl,add_zero]
  refine ⟨storedSibling s,symRun_sound siblingStoreRun siblingStore_at s hpc ob,rfl,?_,
    SymState.regsPreserved rfl _ _,?_⟩
  · have ne : siblingSlot l+8#64 ≠ siblingSlot l := by rw [ne_eq,BitVec.toNat_eq,a0,a1];omega
    rw [SiblingAt,mem,mem,if_pos rfl,if_neg ne,if_pos rfl]
    exact h
  · intro q hq
    rw [mem,if_neg (by rw [BitVec.toNat_eq,a0];omega),if_neg (by rw [BitVec.toNat_eq,a1];omega)]

theorem pop {o s : MachineState} {fp : Word} (r : LowerLeaf.Room fp)
    (pc : s.pc = 0x5848) (sp : s.getReg .x2 = saveAdjusted fp) (osp : o.getReg .x2 = fp)
    (h : Saved o s fp)
    (regs : ∀ q ∈ FtsVerify.preserved, q ∉ [.x1,.x2,.x8,.x9,.x18] → s.getReg q = o.getReg q) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = o.getReg .x1 &&& ~~~1#64 ∧ u.getReg .x2 = fp ∧
      (∀ q ∈ FtsVerify.preserved, u.getReg q = o.getReg q) ∧ u.mem = s.mem := by
  have ob : saveReturnRun.res.obligs s := by
    simp only [Result.obligs,saveReturnRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,saveAdjusted,
      show (0#64) = (0:Word) from rfl,add_zero,
      slot_add (d:=32) (k:=8) (by decide) (by decide),slot_add (d:=32) (k:=16) (by decide) (by decide),
      slot_add (d:=32) (k:=24) (by decide) (by decide)]
    exact ⟨slot_access r (d:=32) (by decide) (by decide) (by decide),slot_access r (d:=24) (by decide) (by decide) (by decide),
      slot_access r (d:=16) (by decide) (by decide) (by decide),slot_access r (d:=8) (by decide) (by decide) (by decide)⟩
  have rs : (returned s).getReg .x2 = fp := by
    simp only [returned,Result.toState,SymState.toState_getReg,saveReturnRun.res,RegFile.get,E.eval,BinOp.eval,sp,saveAdjusted,back,add_assoc]
    rw [show BitVec.ofNat 64 (2^64-32)+32#64 = (0:Word) from rfl,add_zero]
  have rl : (returned s).pc = o.getReg .x1 &&& ~~~1#64 := by
    change (s.getMem (s.getReg .x2+24#64) &&& ~~~1#64) = _
    rw [sp,saveAdjusted,slot_add (d:=32) (k:=24) (by decide) (by decide)]
    exact congrArg (fun q : Word => q &&& ~~~1#64) (h .x1 (by decide))
  have rp : RegsPreserved [.x1,.x2,.x8,.x9,.x18] s (returned s) := SymState.regsPreserved rfl _ _
  refine ⟨returned s,symRun_sound saveReturnRun saveReturn_at s pc ob,rl,rs,?_,rfl⟩
  intro q hq
  by_cases e : q ∈ [.x1,.x2,.x8,.x9,.x18]
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl
    · change s.getMem (s.getReg .x2+24#64) = _
      rw [sp,saveAdjusted,slot_add (d:=32) (k:=24) (by decide) (by decide)]
      exact h .x1 (by decide)
    · exact rs.trans osp.symm
    · change s.getMem (s.getReg .x2+16#64) = _
      rw [sp,saveAdjusted,slot_add (d:=32) (k:=16) (by decide) (by decide)]
      exact h .x8 (by decide)
    · change s.getMem (s.getReg .x2+8#64) = _
      rw [sp,saveAdjusted,slot_add (d:=32) (k:=8) (by decide) (by decide)]
      exact h .x9 (by decide)
    · change s.getMem (s.getReg .x2) = _
      rw [sp,saveAdjusted]
      exact h .x18 (by decide)
  · exact (rp q e).trans (regs q hq e)

theorem save_spec {s : MachineState} {seed : Seed} {p : Pos} {l : ℕ} {fp : Word}
    (h : Input s seed p l fp) :
    Within signImage s (saveM seed p l) 524400 (fun u out => Returned s u l fp out) := by
  have hl := h.layerBound
  have hl' : l < 4 := by omega
  have fa : (saveAdjusted fp).toNat = fp.toNat-32 := slot_nat h.fpRoom (by decide)
  have lo := h.fpRoom.chainLow
  have hi := h.fpRoom.high
  let j := sibIndex p l
  have jpos := atLeaf_spec p l j hl' (sibling_index_bound (p:=p) hl).1
  obtain ⟨v,hv,b⟩ := enter h
  rw [saveM]
  have coef := Within.prefix_steps hv (Universal.coeff_exact b.coeff) (e:=27) (by decide) le_rfl
  have prog : Within signImage s
      (coeffsM seed p l (sibIndex p l / 12) >>= fun co => buildLeafM (atLeaf p l (sibIndex p l)) l co [] >>= fun x => pure (⟨co,x⟩ : Contest.Saved))
      (27+124000+(268+400000+12)) (fun u out => Returned s u l fp out) := by
    refine coef.bind (e:=268+400000+12) ?_
    rintro w co ⟨cw,cl⟩
    have layerw := (cw.regs .x9 (by decide)).trans b.layerReg
    have leafw := (cw.regs .x18 (by decide)).trans b.siblingReg
    have wpc : w.pc = 0x57cc := by rw [cw.pc,b.ret];rfl
    obtain ⟨ws,init⟩ := start_copy hl wpc layerw cw.count cw.value.length
    obtain ⟨u,hu,cu⟩ := finish_copy (n:=co.length) hl cw.value init (by simp)
    let a := siblingCallRun.res.toState u
    have apc : u.pc = 0x581c := cu.pc.trans (if_pos rfl)
    have ha : Steps signImage u 5 5 a := symRun_sound siblingCallRun siblingCall_at u apc (by trivial)
    have am : a.mem = u.mem := rfl
    have areg : RegsPreserved [.x1,.x10,.x11,.x12] u a := SymState.regsPreserved rfl _ _
    have ag (r : Reg) (hr : r ∈ FtsVerify.preserved) (he : r ≠ .x1) : a.getReg r = v.getReg r :=
      (areg r (by cases r <;> simp_all [FtsVerify.preserved])).trans
        ((cu.regs r (by cases r <;> simp_all [FtsVerify.preserved])).trans (cw.regs r hr))
    have len := cw.value.length.2
    have old (q : Word) (hq : q.toNat < frameLow l ∨ frameLow l+600 ≤ q.toNat) : a.getMem q = w.getMem q :=
      (congrFun am q).trans (cu.frame q (by omega))
    have coef_keep (q : Word) (hq : q.toNat < 362656) : a.getMem q = w.getMem q :=
      old q (Or.inl (by unfold frameLow;omega))
    have data : LeafHorner.CoeffAt a co := by
      refine ⟨cw.value.length,cw.value.bounded,?_⟩
      intro k hk
      have e := hk.trans_le len
      have val := cw.value.data k hk
      exact ⟨(coef_keep _ (by rw [LeafHorner.coeff_addr e];omega)).trans val.low,
        (coef_keep _ (by rw [LeafHorner.coeff_mid e];omega)).trans val.mid,
        by rw [coef_keep _ (by rw [LeafHorner.coeff_high e];omega)];exact val.high⟩
    have base (q : Word) (hc : q.toNat < 362048 ∨ 362656 ≤ q.toNat)
        (hs : q.toNat < fp.toNat-592 ∨ fp.toNat ≤ q.toNat)
        (hf : q.toNat < frameLow l ∨ frameLow l+600 ≤ q.toNat) :
        a.getMem q = s.getMem q :=
      (old q hf).trans ((cw.frame q hc (by rw [fa];omega)).trans (b.memory q (by omega)))
    have keep_saved (q : Word) (hq : fp.toNat-32 ≤ q.toNat) : a.getMem q = v.getMem q :=
      (old q (Or.inr (by unfold frameLow;omega))).trans (cw.frame q (Or.inr (by omega)) (Or.inr (by rw [fa];omega)))
    have ltable : Meta .signer a (atLeaf p l j) l := by
      constructor
      · rw [base _ (Or.inr (by rw [LowerLeaf.count_addr hl'];omega))
          (Or.inr (by rw [LowerLeaf.count_addr hl'];omega)) (Or.inr (by rw [LowerLeaf.count_addr hl'];unfold frameLow;omega))]
        exact h.tables.len
      · rw [base _ (Or.inr (by rw [LowerLeaf.width_addr hl'];omega))
          (Or.inr (by rw [LowerLeaf.width_addr hl'];omega)) (Or.inr (by rw [LowerLeaf.width_addr hl'];unfold frameLow;omega))]
        exact h.tables.width
      · rw [jpos.2,base _ (Or.inr (by rw [LowerLeaf.tree_addr hl'];omega))
          (Or.inl (by rw [LowerLeaf.tree_addr hl'];omega)) (Or.inr (by rw [LowerLeaf.tree_addr hl'];unfold frameLow;omega))]
        exact h.tables.tree
    have leafIn : LowerLeaf.LeafInput a (atLeaf p l j) l (saveAdjusted fp) co [] false :=
      ⟨rfl,hl,h.room,(ag .x2 (by decide) (by decide)).trans b.coeff.stack,
        (cu.regs _ (by decide)).trans layerw,by rw [jpos.1];exact (cu.regs _ (by decide)).trans leafw,
        rfl,ltable,data,(coef_keep _ (by decide)).trans cw.count,fun no => Bool.noConfusion no,
        fun no => Bool.noConfusion no⟩
    have hlen := cw.value.length.2
    have pre := Within.prefix_steps ((ws.trans hu).trans ha) ((LowerLeaf.build_no_keep leafIn).weaken (LowerLeaf.leaf_limit hl) (fun _ _ z => z))
      (e:=268) (by omega) (by omega)
    have mapped := pre.map (fun x => (⟨co,x⟩ : Contest.Saved))
      (Q:=fun t out => ∃ x, out = ⟨co,x⟩ ∧ LowerLeaf.LeafReturn a t l (saveAdjusted fp) false x)
      (fun _ x tx => ⟨x,rfl,tx⟩)
    simp only [map_eq_bind_pure_comp,Function.comp_def] at mapped
    refine mapped.suffix_steps (e:=12) ?_
    rintro t _ ⟨x,rfl,tx⟩
    have treg (q : Reg) (hq : q ∈ FtsVerify.preserved) (qe : q ≠ .x1) :
        t.getReg q = v.getReg q := (tx.regs q hq).trans (ag q hq qe)
    have alink : a.getReg .x1 = 0x5830 := rfl
    have tpc : t.pc = 0x5830 := by rw [tx.pc,alink];rfl
    obtain ⟨y,hy,yp,yval,yregs,ym⟩ := store_sibling hl tpc
      ((treg .x9 (by decide) (by decide)).trans b.layerReg) tx.node
    have outside (q : Word) (hq : q.toNat < fp.toNat-1088 ∨ fp.toNat-32 ≤ q.toNat) :
        t.getMem q = a.getMem q := tx.frame q (by rw [fa];omega) (Or.inl rfl)
    have stk (q : Word) (hq : fp.toNat-32 ≤ q.toNat) : y.getMem q = v.getMem q :=
      (ym q (Or.inr (by omega))).trans ((outside q (Or.inr hq)).trans (keep_saved q hq))
    have saved : Saved s y fp := by
      intro q hq
      have bound : saveOff q ≤ 32 := by cases q <;> decide
      exact (stk _ (by rw [slot_nat h.fpRoom (by omega)];omega)).trans (b.saved q hq)
    have regs : ∀ q ∈ FtsVerify.preserved, q ∉ [.x1,.x2,.x8,.x9,.x18] → y.getReg q = s.getReg q := by
      intro q hq ne
      exact (yregs q (by cases q <;> simp_all [FtsVerify.preserved])).trans
        ((treg q hq (by cases q <;> simp_all)).trans (b.regs q hq ne))
    obtain ⟨z,hz,zpc,zsp,zreg,zm⟩ := pop h.fpRoom yp ((yregs _ (by decide)).trans tx.stack) h.stack saved regs
    refine ⟨z,12,12,hy.trans hz,le_rfl,le_rfl,zpc,zsp,zreg,?_,cw.value.bounded,?_,?_,?_⟩
    · rw [h.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := LowerLeaf.leaf_bound (p:=p) hl;omega),
        ]
      simpa only [sibIndex,LowerArithmetic.same_sibling_group] using cl
    · intro k hk
      have lim := hk.trans_le len
      have kee (q : Word) (hq : frameLow l ≤ q.toNat ∧ q.toNat < frameLow l+600) :
          z.getMem q = u.getMem q :=
        (congrFun zm q).trans ((ym q (Or.inl (by unfold frameLow at hq;omega))).trans
          ((outside q (Or.inl (by unfold frameLow at hq;omega))).trans (congrFun am q)))
      have val := cu.stored k hk
      exact ⟨(kee _ (by rw [stored_zero hl lim];omega)).trans val.low,
        (kee _ (by rw [stored_limb hl lim (by decide : 1<3)];omega)).trans val.mid,
        by rw [kee _ (by rw [stored_limb hl lim (by decide : 2<3)];omega)];exact val.high⟩
    · have eq (q : Word) : z.getMem q = y.getMem q := congrFun zm q
      rw [SiblingAt,eq,eq]
      exact yval
    · intro q qs qc qf qx
      exact (congrFun zm q).trans ((ym q qx).trans ((outside q (by omega)).trans (base q qc (by omega) qf)))
  exact prog.weaken (by decide) (fun _ _ z => z)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerSave

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
open LowerSave (leafIndexSlot siblingSlot)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 1 instructions, 1 ordinary cycles. -/
def dispatchLowerCode : List (BitVec 32) := [
  0xfc9d6ce3#32]

shrincs_block dispatchLowerRun := symRun {noAlias := true} dispatchLowerCode 0x25a8#64 1

theorem dispatchLower_at : CodeAt signImage 0x25a8#64 dispatchLowerCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def testSiblingCode : List (BitVec 32) := [
  0x01594533#32, 0x01851863#32]

shrincs_block testSiblingRun := symRun {noAlias := true} testSiblingCode 0x25ac#64 2

theorem testSibling_at : CodeAt signImage 0x25ac#64 testSiblingCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def cachedSiblingCode : List (BitVec 32) := [
  0x008cb583#32, 0x000cb503#32, 0xfd9ff06f#32]

shrincs_block cachedSiblingRun := symRun {noAlias := true} cachedSiblingCode 0x25b4#64 3

theorem cachedSibling_at : CodeAt signImage 0x25b4#64 cachedSiblingCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def selectTargetCode : List (BitVec 32) := [
  0xf9043503#32, 0x00053503#32, 0x00a94533#32, 0x00153613#32, 0xfb5ff06f#32]

shrincs_block selectTargetRun := symRun {noAlias := true} selectTargetCode 0x25c0#64 5

theorem selectTarget_at : CodeAt signImage 0x25c0#64 selectTargetCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def callLowerCode : List (BitVec 32) := [
  0x00048513#32, 0x00090593#32, 0x00001097#32, 0xa84080e7#32]

shrincs_block callLowerRun := symRun {noAlias := true} callLowerCode 0x2584#64 4

theorem callLower_at : CodeAt signImage 0x2584#64 callLowerCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def rowSlot (i : ℕ) : Word := BitVec.ofNat 64 (339552+16*i)
def adjusted (fp : Word) := back fp 144

structure RowInput (s : MachineState) (p : Pos) (l i : ℕ) (fp : Word) : Prop where
  layerBound : l < 3
  indexBound : i < N l
  room : LowerLeaf.Room fp
  calleeRoom : LowerLeaf.Room (adjusted fp)
  stack : s.getReg .x2 = adjusted fp
  frame : s.getReg .x8 = fp
  layer : s.getReg .x9 = BitVec.ofNat 64 l
  index : s.getReg .x18 = BitVec.ofNat 64 i
  target : s.getReg .x21 = BitVec.ofNat 64 (HT.leaf p l)
  dst : s.getReg .x23 = rowSlot i
  testSibling : s.getReg .x24 = 1
  sibling : s.getReg .x25 = siblingSlot l
  testLayer : s.getReg .x26 = 2
  targetPtr : s.getMem (back fp 112) = leafIndexSlot l
  targetMem : s.getMem (leafIndexSlot l) = BitVec.ofNat 64 (HT.leaf p l)

def pickedKeep (p : Pos) (l i : ℕ) : Bool := decide (i = HT.leaf p l)

theorem lower_dispatch {s : MachineState} {p : Pos} {l i : ℕ} {fp : Word}
    (h : RowInput s p l i fp) (start : s.pc = 0x25a8) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = (if i = sibIndex p l then 0x25b4 else 0x25c0) ∧
      RegsPreserved [.x10] s u ∧ u.mem = s.mem := by
  let t := dispatchLowerRun.res.toState s
  let u := testSiblingRun.res.toState t
  have ht : Steps signImage s 1 1 t := symRun_sound dispatchLowerRun dispatchLower_at s start (by trivial)
  have hl := h.layerBound
  have pc : t.pc = 0x25ac := by
    simp only [t,Result.toState,SymState.toState_pc,dispatchLowerRun.res,E.eval,CmpOp.eval,h.layer,h.testLayer]
    interval_cases l <;> decide
  have hu : Steps signImage t 2 2 u := symRun_sound testSiblingRun testSibling_at t pc (by trivial)
  have hi := h.indexBound.trans_le (Universal.leaf_limit (by omega : l<4))
  have test : (BitVec.ofNat 64 i ^^^ BitVec.ofNat 64 (HT.leaf p l)) = 1#64 ↔ i = sibIndex p l := by
    rw [← BitVec.ofNat_xor,BitVec.toNat_eq,BitVec.toNat_ofNat]
    have hj := LowerLeaf.leaf_bound (p:=p) hl
    have mask : i ^^^ HT.leaf p l < 2^64 := Nat.xor_lt_two_pow (by omega) (by omega)
    rw [Nat.mod_eq_of_lt mask,show (1#64).toNat = 1 from rfl,sibIndex,Nat.xor_comm i]
    constructor
    · intro e
      rw [← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · intro e
      rw [e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have ix : t.getReg .x18 = BitVec.ofNat 64 i := h.index
  have tg : t.getReg .x21 = BitVec.ofNat 64 (HT.leaf p l) := h.target
  have st : t.getReg .x24 = 1#64 := h.testSibling
  refine ⟨u,ht.trans hu,?_,?_,rfl⟩
  · simp only [u,Result.toState,SymState.toState_pc,testSiblingRun.res,E.eval,BinOp.eval,CmpOp.eval,ix,tg,st,
      bne_iff_ne,ne_eq,test,ite_not]
    rfl
  · intro r hr
    have rg : RegsPreserved [.x10] t u := SymState.regsPreserved rfl _ _
    have keep : RegsPreserved [] s t := SymState.regsPreserved rfl _ _
    exact (rg r hr).trans (keep r (by simp))

theorem cached_sibling {s : MachineState} {l : ℕ} {x : Node} (hl : l < 3) (pc : s.pc = 0x25b4)
    (ptr : s.getReg .x25 = siblingSlot l)
    (val : (⟨s.getMem (siblingSlot l),s.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds x) :
    ∃ u, Steps signImage s 3 3 u ∧ u.pc = 0x2594 ∧
      (⟨u.getReg .x10,u.getReg .x11,0⟩ : Triple).Holds x ∧
      RegsPreserved [.x10,.x11] s u ∧ u.mem = s.mem := by
  have ob : cachedSiblingRun.res.obligs s := by
    simp only [Result.obligs,cachedSiblingRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,
      show (0#64) = (0:Word) from rfl,add_zero]
    interval_cases l <;> decide
  refine ⟨_,symRun_sound cachedSiblingRun cachedSibling_at s pc ob,rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [Result.toState,SymState.toState_getReg,cachedSiblingRun.res,RegFile.get,E.eval,BinOp.eval,ptr,
    show (0#64) = (0:Word) from rfl,add_zero]
  exact val

theorem leaf_call {s : MachineState} {p : Pos} {l i : ℕ} {co ds : List ℕ} {fp : Word}
    (h : RowInput s p l i fp) (pc : s.pc = 0x25c0)
    (data : LeafHorner.CoeffAt s co) (count : s.getMem 362048 = BitVec.ofNat 64 co.length)
    (tables : Meta .signer s p l)
    (digits : pickedKeep p l i = true → LowerLeaf.Digits s l ds)
    (digitFrame : pickedKeep p l i = true → 1890368 ≤ (adjusted fp).toNat-1056) :
    ∃ u, Steps signImage s 9 9 u ∧
      LowerLeaf.LeafInput u (atLeaf p l i) l (adjusted fp) co ds (pickedKeep p l i) ∧
      u.getReg .x1 = 0x2594 ∧ RegsPreserved [.x1,.x10,.x11,.x12] s u ∧ u.mem = s.mem := by
  let t := selectTargetRun.res.toState s
  let u := callLowerRun.res.toState t
  have hl := h.layerBound
  have ht : Steps signImage s 5 5 t := symRun_sound selectTargetRun selectTarget_at s pc (by
    have a : s.getMem (fp+18446744073709551504#64) = leafIndexSlot l := h.targetPtr
    simp only [Result.obligs,selectTargetRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.frame,
      show (0#64) = (0:Word) from rfl,add_zero,a]
    exact ⟨by interval_cases l <;> decide,slot_access h.room (d:=112) (by decide) (by decide) (by decide)⟩)
  have hu : Steps signImage t 4 4 u := symRun_sound callLowerRun callLower_at t (by rfl) (by trivial)
  have a : s.getMem (fp+18446744073709551504#64) = leafIndexSlot l := h.targetPtr
  have v : u.getReg .x12 = if pickedKeep p l i then 1 else 0 := by
    have hi := h.indexBound.trans_le (Universal.leaf_limit (by omega : l<4))
    have hj := LowerLeaf.leaf_bound (p:=p) hl
    have same : BitVec.ofNat 64 i = BitVec.ofNat 64 (HT.leaf p l) ↔ i = HT.leaf p l := by
      rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    simp only [u,t,Result.toState,SymState.toState_getReg,selectTargetRun.res,callLowerRun.res,RegFile.get,
      E.eval,BinOp.eval,h.frame,h.index,a,h.targetMem,pickedKeep]
    have cmp : (BitVec.ofNat 64 i ^^^ BitVec.ofNat 64 (HT.leaf p l)).ult 1#64 = true ↔ i = HT.leaf p l := by
      rw [BitVec.ult,decide_eq_true_eq,show (1#64).toNat = 1 from rfl,Nat.lt_one_iff,← show (0#64).toNat = 0 from rfl,
        ← BitVec.toNat_eq,BitVec.xor_eq_zero_iff,same]
    simp only [cmp,decide_eq_true_eq]
  have rm : u.mem = s.mem := rfl
  have mem (q : Word) : u.getMem q = s.getMem q := congrFun rm q
  have pos := atLeaf_spec p l i (by omega) h.indexBound
  have tab : Meta .signer u (atLeaf p l i) l := by
    constructor <;> rw [mem]
    · exact tables.len
    · exact tables.width
    · rw [pos.2];exact tables.tree
  have tregs : RegsPreserved [.x10,.x12] s t := SymState.regsPreserved rfl _ _
  have uregs : RegsPreserved [.x1,.x10,.x11] t u := SymState.regsPreserved rfl _ _
  refine ⟨u,ht.trans hu,⟨rfl,h.layerBound,h.calleeRoom,h.stack,h.layer,?_,v,tab,data.keep rm,
    (mem _).trans count,fun e => ?_,digitFrame⟩,rfl,tregs.trans uregs (by decide) (by decide),rm⟩
  · rw [pos.1];exact h.index
  · have z := digits e
    exact ⟨z.size,z.bound,fun c hc => (mem _).trans (z.data c hc),(mem _).trans z.offset⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 3 instructions, 3 ordinary cycles. -/
def lowerMinCode : List (BitVec 32) := [
  0x00c00513#32, 0x000b0913#32, 0x00ab6463#32]

shrincs_block lowerMinRun := symRun {noAlias := true} lowerMinCode 0x24bc#64 3

theorem lowerMin_at : CodeAt signImage 0x24bc#64 lowerMinCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def lowerMaxCode : List (BitVec 32) := [
  0x00c00913#32]

shrincs_block lowerMaxRun := symRun {noAlias := true} lowerMaxCode 0x24c8#64 1

theorem lowerMax_at : CodeAt signImage 0x24c8#64 lowerMaxCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 7 ordinary cycles. -/
def lowerQuotCode : List (BitVec 32) := [
  0xf8043503#32, 0x02a9b5b3#32, 0x0035d593#32, 0x069d6e63#32]

shrincs_block lowerQuotRun := symRun {noAlias := true} lowerQuotCode 0x24cc#64 4

theorem lowerQuot_at : CodeAt signImage 0x24cc#64 lowerQuotCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def lowerCacheCode : List (BitVec 32) := [
  0xf7843503#32, 0x06a59a63#32]

shrincs_block lowerCacheRun := symRun {noAlias := true} lowerCacheCode 0x24dc#64 2

theorem lowerCache_at : CodeAt signImage 0x24dc#64 lowerCacheCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def lowerCalleeCode : List (BitVec 32) := [
  0x00048513#32, 0x00000097#32, 0x7b4080e7#32]

shrincs_block lowerCalleeRun := symRun {noAlias := true} lowerCalleeCode 0x2554#64 3

theorem lowerCallee_at : CodeAt signImage 0x2554#64 lowerCalleeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure GroupInput (s : MachineState) (p : Pos) (l g : ℕ) (fp : Word) : Prop where
  pc : s.pc = 0x24bc
  layerBound : l < 3
  groupBound : g < nGrps l
  room : LowerLeaf.Room fp
  stack : s.getReg .x2 = adjusted fp
  frame : s.getReg .x8 = fp
  layer : s.getReg .x9 = BitVec.ofNat 64 l
  first : s.getReg .x19 = BitVec.ofNat 64 (12*g)
  layerTest : s.getReg .x26 = 2
  rest : s.getReg .x22 = BitVec.ofNat 64 (N l-12*g)
  total : s.getReg .x23 = BitVec.ofNat 64 (N l)
  magic : s.getMem (back fp 128) = 12297829382473034411#64
  targetGroup : s.getMem (back fp 136) = BitVec.ofNat 64 (sibIndex p l/12)

theorem grp_min {l g : ℕ} (hl : l < 3) : grpLeaves l g = min (N l-12*g) 12 := by
  simp only [grpLeaves,Universal.leaf_count (by omega : l < 4)]
  exact Nat.min_comm _ _

def groupMin (s : MachineState) := lowerMinRun.res.toState s
def groupMax (s : MachineState) := lowerMaxRun.res.toState s

theorem size_group {s : MachineState} {p : Pos} {l g : ℕ} {fp : Word}
    (h : GroupInput s p l g fp) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 4 ∧ u.pc = 0x24cc ∧
      u.getReg .x18 = BitVec.ofNat 64 (grpLeaves l g) ∧
      RegsPreserved [.x10,.x18] s u ∧ u.mem = s.mem := by
  have hlim := Universal.leaf_limit (by have := h.layerBound;omega : l<4)
  have cmp : BitVec.ofNat 64 (N l-12*g) < 12#64 ↔ N l-12*g < 12 := by
    rw [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let t := groupMin s
  have ht : Steps signImage s 3 3 t := symRun_sound lowerMinRun lowerMin_at s h.pc (by trivial)
  have pc : t.pc = if N l-12*g < 12 then 0x24cc else 0x24c8 := by
    simp only [t,groupMin,Result.toState,SymState.toState_pc,lowerMinRun.res,E.eval,CmpOp.eval,h.rest,
      BitVec.ult,BitVec.toNat_ofNat,show (12#64).toNat = 12 from rfl,decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega : N l-12*g < 2^64)]
    rfl
  have reg : RegsPreserved [.x10,.x18] s t := SymState.regsPreserved rfl _ _
  by_cases e : N l-12*g < 12
  · refine ⟨t,3,ht,by decide,pc.trans (if_pos e),?_,reg,rfl⟩
    change s.getReg .x22 = _
    rw [h.rest,grp_min h.layerBound,min_eq_left e.le]
  · let u := groupMax t
    have hu : Steps signImage t 1 1 u := symRun_sound lowerMaxRun lowerMax_at t (pc.trans (if_neg e)) (by trivial)
    have r' : RegsPreserved [.x18] t u := SymState.regsPreserved rfl _ _
    refine ⟨u,4,ht.trans hu,le_rfl,rfl,?_,reg.trans r' (by decide) (by decide),rfl⟩
    rw [grp_min h.layerBound,min_eq_right (by omega)]
    rfl

theorem dispatch_group {s : MachineState} {p : Pos} {l g : ℕ} {fp : Word}
    (h : GroupInput s p l g fp) :
    ∃ u n, Steps signImage s n (n+3) u ∧ n ≤ 10 ∧
      u.pc = (if g = sibIndex p l/12 then 0x24e4 else 0x2554) ∧
      u.getReg .x18 = BitVec.ofNat 64 (grpLeaves l g) ∧
      u.getReg .x11 = BitVec.ofNat 64 g ∧
      RegsPreserved [.x10,.x11,.x18] s u ∧ u.mem = s.mem := by
  obtain ⟨t,n,ht,hn,tpc,sz,rt,tm⟩ := size_group h
  let v := lowerQuotRun.res.toState t
  let u := lowerCacheRun.res.toState v
  have fp' := (rt .x8 (by decide)).trans h.frame
  have first := (rt .x19 (by decide)).trans h.first
  have ml : t.getMem (fp+18446744073709551488#64) = 12297829382473034411#64 :=
    (congrFun tm _).trans h.magic
  have lyr := (rt .x9 (by decide)).trans h.layer
  have test := (rt .x26 (by decide)).trans h.layerTest
  have ob : lowerQuotRun.res.obligs t := by
    simp only [Result.obligs,lowerQuotRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,fp']
    exact slot_access h.room (d:=128) (by decide) (by decide) (by decide)
  have hv : Steps signImage t 4 7 v := symRun_sound lowerQuotRun lowerQuot_at t tpc ob
  have hl := h.layerBound
  have vpc : v.pc = 0x24dc := by
    simp only [v,Result.toState,SymState.toState_pc,lowerQuotRun.res,E.eval,CmpOp.eval,lyr,test]
    interval_cases l <;> decide
  have vr : RegsPreserved [.x10,.x11] t v := SymState.regsPreserved rfl _ _
  have vm : v.mem = t.mem := rfl
  have vf := (vr .x8 (by decide)).trans fp'
  have hp : 12*g < 992 := (Universal.group_math (by omega : l<4) h.groupBound).1.trans_le (Universal.leaf_limit (by omega))
  have va : v.getReg .x11 = BitVec.ofNat 64 g := by
    simp only [v,Result.toState,SymState.toState_getReg,lowerQuotRun.res,RegFile.get,E.eval,BinOp.eval,first,fp',ml,
      show (3#64).toNat%64 = 3 from rfl,LowerArithmetic.native_group_index hp,show 12*g/12=g by omega]
  have cu : lowerCacheRun.res.obligs v := by
    simp only [Result.obligs,lowerCacheRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vf]
    exact slot_access h.room (d:=136) (by decide) (by decide) (by decide)
  have hu : Steps signImage v 2 2 u := symRun_sound lowerCacheRun lowerCache_at v vpc cu
  have ra : v.getMem (fp+18446744073709551480#64) = BitVec.ofNat 64 (sibIndex p l/12) :=
    (congrFun (vm.trans tm) _).trans h.targetGroup
  have ub : RegsPreserved [.x10] v u := SymState.regsPreserved rfl _ _
  have out : RegsPreserved [.x10,.x11,.x18] s u :=
    (rt.trans (vr.trans (c := [.x10,.x11]) ub (by decide) (by decide)) (by decide) (by decide))
  refine ⟨u,n+6,by convert (ht.trans hv).trans hu using 1 <;> omega,by omega,?_,
    (ub _ (by decide)).trans ((vr _ (by decide)).trans sz),(ub _ (by decide)).trans va,out,vm.trans tm⟩
  have gs := (Universal.group_math (by omega : l < 4) h.groupBound).2.1
  have eq : BitVec.ofNat 64 g = BitVec.ofNat 64 (sibIndex p l/12) ↔ g = sibIndex p l/12 := by
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := (LowerSave.sibling_index_bound (p:=p) hl).1;have := Universal.leaf_limit (by omega : l<4);omega)]
  simp only [u,Result.toState,SymState.toState_pc,lowerCacheRun.res,E.eval,BinOp.eval,CmpOp.eval,vf,ra,va,bne_iff_ne,
    ne_eq,eq,ite_not]
  rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs)
open KeyRoot (Within)
open S2795.Scheme (seqM)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def residueRow (p : Pos) (l g j : ℕ) (co ds : List ℕ) (saved : Contest.Saved) :=
  let i := 12*g+j
  if i = sibIndex p l then pure saved.leaf else
    buildLeafM (atLeaf p l i) l co (if i = HT.leaf p l then ds else [])

def residueCoefficients (seed : Seed) (p : Pos) (l g : ℕ) (saved : Contest.Saved) :=
  if sibIndex p l/12 = g then pure saved.co else coeffsM seed p l g

def residueGroup (seed : Seed) (p : Pos) (l g : ℕ) (ds : List ℕ) (saved : Contest.Saved) := do
  let co ← residueCoefficients seed p l g saved
  seqM (fun j => residueRow p l g j co ds saved) (grpLeaves l g) 0

theorem remaining_shape (seed : Seed) (p : Pos) (l : ℕ) (ds : List ℕ) (saved : Contest.Saved) :
    remainingM seed p l ds saved = List.flatten <$> seqM
      (fun g => residueGroup seed p l g ds saved) (nGrps l) 0 := by
  unfold remainingM residueGroup residueCoefficients residueRow
  rw [map_eq_bind_pure_comp]
  simp only [Function.comp_def,eq_comm (a := sibIndex p l)]

theorem seqRows {s : MachineState} {p : Pos} {l g j n : ℕ}
    {co ds : List ℕ} {saved : Contest.Saved} {d : ℕ}
    {R : ℕ → List Leaf → MachineState → Prop} {xs : List Leaf}
    (h : R j xs s) (count : j+n ≤ grpLeaves l g)
    (step : ∀ u k ys, k < grpLeaves l g → R k ys u →
      Within signImage u (residueRow p l g k co ds saved) d (fun v x => R (k+1) (ys++[x]) v)) :
    Within signImage s (seqM (fun k => residueRow p l g k co ds saved) n j) (d*n)
      (fun u ys => ys.length = n ∧ R (j+n) (xs++ys) u) := by
  induction n generalizing s j xs with
  | zero =>
    simp only [seqM,Nat.mul_zero,Nat.add_zero]
    exact Within.ret [] ⟨rfl,by simpa only [List.append_nil] using h⟩
  | succ n ih =>
    rw [seqM,Nat.mul_succ,Nat.add_comm (d*n)]
    refine (step _ _ _ (by omega) h).bind (e:=d*n) ?_
    intro t x ht
    have w := ih ht (by omega)
    have ret := w.bind (e:=0) (f:=fun ys => pure (x::ys))
      (Q:=fun v ys => ys.length = n+1 ∧ R (j+(n+1)) (xs++ys) v) (by
        rintro v ys ⟨len,hr⟩
        exact Within.ret _ ⟨by simp [len],by simpa only [List.append_assoc,List.singleton_append,show j+1+n=j+(n+1) by omega] using hr⟩)
    simpa only [Nat.add_zero] using ret

theorem seqGroups {s : MachineState} {seed : Seed} {p : Pos} {l g n : ℕ} {ds : List ℕ} {saved : Contest.Saved}
    {cost : ℕ → ℕ} {R : ℕ → List Leaf → MachineState → Prop} {xs : List Leaf}
    (h : R g xs s) (count : g+n ≤ nGrps l)
    (step : ∀ u k ys, k < nGrps l → R k ys u →
      Within signImage u (residueGroup seed p l k ds saved)
        (cost k) (fun v out => out.length = grpLeaves l k ∧ R (k+1) (ys++out) v)) :
    Within signImage s (seqM (fun k => residueGroup seed p l k ds saved) n g)
      (((List.range' g n).map cost).sum) (fun u out =>
        out.flatten.length = ((List.range' g n).map (grpLeaves l)).sum ∧ R (g+n) (xs++out.flatten) u) := by
  induction n generalizing s g xs with
  | zero =>
    simp only [seqM,List.range'_zero,List.map_nil,List.sum_nil,Nat.add_zero]
    exact Within.ret [] ⟨rfl,by simpa only [List.flatten_nil,List.append_nil] using h⟩
  | succ n ih =>
    rw [seqM,List.range'_succ,List.map_cons,List.sum_cons]
    refine (step _ _ _ (by omega) h).bind ?_
    rintro t x ⟨len,ht⟩
    have w := ih ht (by omega)
    have ret := w.bind (e:=0) (f:=fun ys => pure (x::ys))
      (Q:=fun v zs => zs.flatten.length = grpLeaves l g+((List.range' (g+1) n).map (grpLeaves l)).sum ∧
        R (g+(n+1)) (xs++zs.flatten) v) (by
        rintro v ys ⟨size,hr⟩
        exact Within.ret _ ⟨by simp only [List.flatten_cons,List.length_append,len,size],
          by simpa only [List.flatten_cons,List.append_assoc,show g+1+n=g+(n+1) by omega] using hr⟩)
    simpa only [Nat.add_zero,List.map_cons,List.sum_cons] using ret

theorem run_remaining {s : MachineState} {seed : Seed} {p : Pos} {l : ℕ} {ds : List ℕ}
    {saved : Contest.Saved} {cost : ℕ → ℕ} {R : ℕ → List Leaf → MachineState → Prop}
    (hl : l < 3) (h : R 0 [] s)
    (step : ∀ u k ys, k < nGrps l → R k ys u →
      Within signImage u (residueGroup seed p l k ds saved)
        (cost k) (fun v out => out.length = grpLeaves l k ∧ R (k+1) (ys++out) v)) :
    Within signImage s (remainingM seed p l ds saved)
      (((List.range' 0 (nGrps l)).map cost).sum) (fun u out => out.length = N l ∧ R (nGrps l) out u) := by
  rw [remaining_shape]
  apply (seqGroups h (by omega : 0+nGrps l ≤ nGrps l) step).map
  intro u out ho
  have len : (List.range' 0 (nGrps l)).map (grpLeaves l) = (List.range (nGrps l)).map (grpLeaves l) := by
    rw [List.range_eq_range']
  rw [len,LowerArithmetic.total_leaves hl] at ho
  simpa only [Nat.zero_add,List.nil_append] using ho

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open S2769 (nGrps grpLeaves grpCoefs)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 5 instructions, 5 ordinary cycles. -/
def leafStoreCode : List (BitVec 32) := [
  0x00abb023#32, 0x00bbb423#32, 0x010b8b93#32, 0x00190913#32, 0xf1bb82e3#32]

shrincs_block leafStoreRun := symRun {noAlias := true} leafStoreCode 0x2594#64 5

theorem leafStore_at : CodeAt signImage 0x2594#64 leafStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 5 instructions, 5 ordinary cycles. -/
def groupNextCode : List (BitVec 32) := [
  0x00c98993#32, 0xff4b0b13#32, 0x0c0a0a13#32, 0xf8843b83#32, 0x1179fe63#32]

shrincs_block groupNextRun := symRun {noAlias := true} groupNextCode 0x24a8#64 5

theorem groupNext_at : CodeAt signImage 0x24a8#64 groupNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def lowerRowsGateCode : List (BitVec 32) := [
  0xf53b84e3#32]

shrincs_block lowerRowsGateRun := symRun {noAlias := true} lowerRowsGateCode 0x2560#64 1

theorem lowerRowsGate_at : CodeAt signImage 0x2560#64 lowerRowsGateCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 7 instructions, 7 ordinary cycles. -/
def lowerRowsCode : List (BitVec 32) := [
  0x00193513#32, 0x00a90533#32, 0x00451513#32, 0x00aa0db3#32, 0x00098913#32,
  0x000a0b93#32, 0x02c0006f#32]

shrincs_block lowerRowsRun := symRun {noAlias := true} lowerRowsCode 0x2564#64 7

theorem lowerRows_at : CodeAt signImage 0x2564#64 lowerRowsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def RowValue (s : MachineState) (i : ℕ) (x : Node) : Prop :=
  (⟨s.getMem (rowSlot i),s.getMem (rowSlot i+8#64),0⟩ : Triple).Holds x

theorem row_nat {i : ℕ} (hi : i ≤ 992) : (rowSlot i).toNat = 339552+16*i := by
  rw [rowSlot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem row_mid {i : ℕ} (hi : i ≤ 992) : (rowSlot i+8#64).toNat = 339552+16*i+8 := by
  rw [BitVec.toNat_add,row_nat hi,show (8#64).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]

theorem row_next (i : ℕ) : rowSlot i+16#64 = rowSlot (i+1) := by
  change BitVec.ofNat 64 (339552+16*i)+BitVec.ofNat 64 16 = _
  rw [bv_ofNat_add,show 339552+16*i+16 = 339552+16*(i+1) by omega]
  rfl

def storedRow (s : MachineState) := leafStoreRun.res.toState s

theorem store_row {s : MachineState} {l i j : ℕ} {x : Node} (hl : l < 3) (hi : i < j) (hj : j ≤ N l)
    (pc : s.pc = 0x2594) (dst : s.getReg .x23 = rowSlot i)
    (stop : s.getReg .x27 = rowSlot j) (index : s.getReg .x18 = BitVec.ofNat 64 i)
    (value : (⟨s.getReg .x10,s.getReg .x11,0⟩ : Triple).Holds x) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if i+1 = j then 0x24a8 else 0x25a8) ∧
      u.getReg .x18 = BitVec.ofNat 64 (i+1) ∧ u.getReg .x23 = rowSlot (i+1) ∧
      RowValue u i x ∧ RegsPreserved [.x18,.x23] s u ∧
      ∀ q : Word, q.toNat < 339552+16*i ∨ 339552+16*(i+1) ≤ q.toNat → u.getMem q = s.getMem q := by
  have hj' := hj.trans (Universal.leaf_limit (by omega : l<4))
  have hi' : i ≤ 992 := by omega
  have ob : leafStoreRun.res.obligs s := by
    simp only [Result.obligs,leafStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst,
      show (0#64) = (0:Word) from rfl,add_zero]
    constructor <;> apply accessValid_of_nat <;> (first | rw [row_nat hi'] | rw [row_mid hi']) <;>
      (try unfold MEMORY_BYTES) <;> omega
  have hu : Steps signImage s 5 5 (storedRow s) := symRun_sound leafStoreRun leafStore_at s pc ob
  have next : (storedRow s).getReg .x23 = rowSlot (i+1) := by
    change s.getReg .x23+16#64 = _
    rw [dst,row_next]
  have eq : s.getReg .x23+16#64 = s.getReg .x27 ↔ i+1 = j := by
    rw [dst,stop,row_next,BitVec.toNat_eq,row_nat (by omega),row_nat hj']
    omega
  have ix : (storedRow s).getReg .x18 = BitVec.ofNat 64 (i+1) := by
    change s.getReg .x18+BitVec.ofNat 64 1 = _
    rw [index,bv_ofNat_add]
  have mem (q : Word) : (storedRow s).getMem q =
      if q = rowSlot i+8#64 then s.getReg .x11 else if q = rowSlot i then s.getReg .x10 else s.getMem q := by
    simp only [storedRow,Result.toState,SymState.toState_getMem,leafStoreRun.res,memEval,Addr.eval,E.eval,dst,
      show (0#64) = (0:Word) from rfl,add_zero]
  refine ⟨storedRow s,hu,?_,ix,next,?_,SymState.regsPreserved rfl _ _,?_⟩
  · simp only [storedRow,Result.toState,SymState.toState_pc,leafStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,eq]
    rfl
  · have ne : rowSlot i ≠ rowSlot i+8#64 := by rw [ne_eq,BitVec.toNat_eq,row_nat hi',row_mid hi'];omega
    rw [RowValue,mem,mem,if_neg ne,if_pos rfl,if_pos rfl]
    exact value
  · intro q hq
    rw [mem,if_neg (by rw [BitVec.toNat_eq,row_mid hi'];omega),if_neg (by rw [BitVec.toNat_eq,row_nat hi'];omega)]

theorem init_rows {s : MachineState} {l g : ℕ} (hl : l < 3) (hg : g < nGrps l)
    (pc : s.pc = 0x2564) (size : s.getReg .x18 = BitVec.ofNat 64 (grpLeaves l g))
    (first : s.getReg .x19 = BitVec.ofNat 64 (12*g)) (base : s.getReg .x20 = rowSlot (12*g)) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x25a8 ∧ u.getReg .x18 = BitVec.ofNat 64 (12*g) ∧
      u.getReg .x23 = rowSlot (12*g) ∧ u.getReg .x27 = rowSlot (12*g+grpLeaves l g) ∧
      RegsPreserved [.x10,.x18,.x23,.x27] s u ∧ u.mem = s.mem := by
  let u := lowerRowsRun.res.toState s
  have sz := LowerArithmetic.group_nonempty hl hg
  have nzero : BitVec.ofNat 64 (grpLeaves l g) ≠ 0#64 := by
    rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change grpLeaves l g ≠ 0
    omega
  have out : u.getReg .x27 = rowSlot (12*g+grpLeaves l g) := by
    simp only [u,Result.toState,SymState.toState_getReg,lowerRowsRun.res,RegFile.get,E.eval,BinOp.eval,size,base]
    have eq : (BitVec.ofNat 64 (grpLeaves l g)).ult 1#64 = false := by
      apply Bool.eq_false_iff.mpr
      rw [BitVec.ult,ne_eq,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      change ¬grpLeaves l g < 1
      omega
    rw [eq,if_neg Bool.false_ne_true,add_zero,show (4#64).toNat%64 = 4 by rfl,
      BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 (339552+16*(12*g)) + BitVec.ofNat 64 (grpLeaves l g)*BitVec.ofNat 64 16 = _
    rw [← BitVec.ofNat_mul,bv_ofNat_add,rowSlot]
    congr 1
    omega
  exact ⟨u,symRun_sound lowerRowsRun lowerRows_at s pc (by trivial),rfl,first,base,out,
    SymState.regsPreserved rfl _ _,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open KeyRoot (Within)
open LowerSave (siblingSlot)
open LowerLeaf (slot_nat)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def rowProgram (p : Pos) (l i : ℕ) (co ds : List ℕ) (saved : Contest.Saved) :=
  if i = sibIndex p l then pure saved.leaf else
    buildLeafM (atLeaf p l i) l co (if pickedKeep p l i then ds else [])

def LoopRegs : List Reg := [.x2,.x8,.x9,.x19,.x20,.x21,.x22,.x24,.x25,.x26,.x27]

structure RowEffect (s u : MachineState) (p : Pos) (l i j : ℕ) (fp : Word) (x : Leaf) : Prop where
  pc : u.pc = if i+1 = j then 0x24a8 else 0x25a8
  index : u.getReg .x18 = BitVec.ofNat 64 (i+1)
  dst : u.getReg .x23 = rowSlot (i+1)
  value : RowValue u i x.node
  regs : ∀ q ∈ LoopRegs, u.getReg q = s.getReg q
  memory : ∀ q : Word, (q.toNat < 339552+16*i ∨ 339552+16*(i+1) ≤ q.toNat) →
    (q.toNat < fp.toNat-1200 ∨ fp.toNat-144 ≤ q.toNat) →
    (pickedKeep p l i = false ∨ q.toNat < 1887488+24*LowerLeaf.layerOff l ∨
      1887488+24*(LowerLeaf.layerOff l+L l) ≤ q.toNat) → u.getMem q = s.getMem q
  cuts : pickedKeep p l i = true → ∀ c < L l, NodeAt u (LowerLeaf.cutAt l c) (x.chains.getD c default).cut

theorem sibling_ne_target (p : Pos) (l : ℕ) : sibIndex p l ≠ HT.leaf p l := by
  rw [sibIndex,S2795.Red.xor_one_eq]
  split_ifs <;> omega

def rowCycles (l : ℕ) := 12 + LowerLeaf.leafCost l + 5

theorem execute_row {s : MachineState} {p : Pos} {l i j : ℕ} {fp : Word} {co ds : List ℕ} {saved : Contest.Saved}
    (h : RowInput s p l i fp) (pc : s.pc = 0x25a8) (hij : i < j) (hj : j ≤ N l)
    (dest : s.getReg .x27 = rowSlot j)
    (sib : (⟨s.getMem (siblingSlot l),s.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds saved.leaf.node)
    (data : LeafHorner.CoeffAt s co) (count : s.getMem 362048 = BitVec.ofNat 64 co.length)
    (tables : Meta .signer s p l)
    (digits : LowerLeaf.Digits s l ds)
    (room : 1890368 ≤ (adjusted fp).toNat-1056) :
    Within signImage s (rowProgram p l i co ds saved) (rowCycles l)
      (fun u x => RowEffect s u p l i j fp x) := by
  obtain ⟨v,hv,hpc,vr,vm⟩ := lower_dispatch h pc
  have adj : (adjusted fp).toNat = fp.toNat-144 := slot_nat h.room (by decide)
  have vread (q : Word) : v.getMem q = s.getMem q := congrFun vm q
  have vinput : RowInput v p l i fp :=
    ⟨h.layerBound,h.indexBound,h.room,h.calleeRoom,(vr _ (by decide)).trans h.stack,
      (vr _ (by decide)).trans h.frame,(vr _ (by decide)).trans h.layer,(vr _ (by decide)).trans h.index,
      (vr _ (by decide)).trans h.target,(vr _ (by decide)).trans h.dst,(vr _ (by decide)).trans h.testSibling,
      (vr _ (by decide)).trans h.sibling,(vr _ (by decide)).trans h.testLayer,
      (vread _).trans h.targetPtr,(vread _).trans h.targetMem⟩
  by_cases isSibling : i = sibIndex p l
  · rw [rowProgram,if_pos isSibling]
    have vsib : (⟨v.getMem (siblingSlot l),v.getMem (siblingSlot l+8#64),0⟩ : Triple).Holds saved.leaf.node := by
      simpa only [vread] using sib
    obtain ⟨w,hw,wpc,wx,wr,wm⟩ := cached_sibling h.layerBound (hpc.trans (if_pos isSibling)) vinput.sibling vsib
    have e (r : Reg) (he : r ∉ [.x10,.x11]) : w.getReg r = s.getReg r :=
      (wr r he).trans (vr r (fun hm => he (by simp_all)))
    obtain ⟨u,hu,upc,ui,ud,ux,ur,um⟩ := store_row h.layerBound hij hj wpc
      ((wr _ (by decide)).trans vinput.dst) ((e _ (by decide)).trans dest) ((wr _ (by decide)).trans vinput.index) wx
    have rs : ∀ r ∈ LoopRegs, u.getReg r = s.getReg r := fun r hr =>
      (ur r (by cases r <;> simp_all [LoopRegs])).trans (e r (by cases r <;> simp_all [LoopRegs]))
    have m : ∀ q : Word, q.toNat < 339552+16*i ∨ 339552+16*(i+1) ≤ q.toNat → u.getMem q = s.getMem q := by
      intro q hq
      exact (um q hq).trans (congrFun (wm.trans vm) q)
    have noKeep : pickedKeep p l i = false := by
      unfold pickedKeep
      rw [isSibling,decide_eq_false_iff_not]
      exact sibling_ne_target p l
    have run : Within signImage u (pure saved.leaf) 0 (fun u x => RowEffect s u p l i j fp x) :=
      Within.ret _ ⟨upc,ui,ud,ux,rs,fun q hq _ _ => m q hq,by rw [noKeep];intro no;cases no⟩
    exact (Within.prefix_steps ((hv.trans hw).trans hu) run (e:=11) le_rfl le_rfl).weaken (by unfold rowCycles;omega) (fun _ _ z => z)
  · rw [rowProgram,if_neg isSibling]
    have vtab : Meta .signer v p l := by
      constructor <;> rw [vread]
      · exact tables.len
      · exact tables.width
      · exact tables.tree
    have vd : LowerLeaf.Digits v l ds :=
      ⟨digits.size,digits.bound,fun c hc => (vread _).trans (digits.data c hc),(vread _).trans digits.offset⟩
    obtain ⟨w,hw,inLeaf,link,wr,wm⟩ := leaf_call vinput (hpc.trans (if_neg isSibling))
      (data.keep vm) ((vread _).trans count) vtab (fun _ => vd) (fun _ => room)
    have call := Within.prefix_steps (hv.trans hw) (LowerLeaf.leaf_spec inLeaf) (e:=12) le_rfl le_rfl
    refine call.suffix_steps (e:=5) ?_
    intro t x tx
    have tpc : t.pc = 0x2594 := by rw [tx.pc,link];rfl
    have rgs (r : Reg) (a : r ∈ FtsVerify.preserved) (b : r ∉ [.x1,.x10,.x11,.x12]) :
        t.getReg r = s.getReg r := (tx.regs r a).trans ((wr r b).trans (vr r (fun h => b (by simp_all))))
    obtain ⟨u,hu,upc,ui,ud,ux,ur,um⟩ := store_row h.layerBound hij hj tpc
      ((rgs _ (by decide) (by decide)).trans h.dst) ((rgs _ (by decide) (by decide)).trans dest)
      ((rgs _ (by decide) (by decide)).trans h.index) tx.node
    refine ⟨u,5,5,hu,le_rfl,le_rfl,upc,ui,ud,ux,?_,?_,?_⟩
    · intro r hr
      exact (ur r (by cases r <;> simp_all [LoopRegs])).trans
        (rgs r (by cases r <;> simp_all [LoopRegs,FtsVerify.preserved]) (by cases r <;> simp_all [LoopRegs]))
    · intro q hrow hs ex
      exact (um q hrow).trans ((tx.frame q (by rw [adj];omega) ex).trans (congrFun (wm.trans vm) q))
    · intro k c hc
      have ⟨a,b,d⟩ := LowerLeaf.cut_layout h.layerBound hc
      have lim := h.indexBound.trans_le (Universal.leaf_limit (by have := h.layerBound;omega : l<4))
      rw [NodeAt,um _ (Or.inr (by omega)),um _ (Or.inr (by omega)),um _ (Or.inr (by omega))]
      exact tx.cuts k c hc

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify
open LowerSave (savedCoeffSlot storedAt stored_limb stored_zero sourceWord stored_increment source_increment frameLow)
open S2769 (grpLeaves grpCoefs nGrps P_F)
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 3 instructions, 3 ordinary cycles. -/
def cacheSizeTestCode : List (BitVec 32) := [
  0x413b85b3#32, 0x00c00513#32, 0x00a5e463#32]

shrincs_block cacheSizeTestRun := symRun {noAlias := true} cacheSizeTestCode 0x24e4#64 3

theorem cacheSizeTest_at : CodeAt signImage 0x24e4#64 cacheSizeTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cacheSizeMaxCode : List (BitVec 32) := [
  0x00c00593#32]

shrincs_block cacheSizeMaxRun := symRun {noAlias := true} cacheSizeMaxCode 0x24f0#64 1

theorem cacheSizeMax_at : CodeAt signImage 0x24f0#64 cacheSizeMaxCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 13 instructions, 13 ordinary cycles. -/
def cacheInitCode : List (BitVec 32) := [
  0x00491513#32, 0x00691613#32, 0x40a60633#32, 0x000586b7#32, 0x64868693#32,
  0x00c68533#32, 0x01850513#32, 0x00159593#32, 0x00158593#32, 0x00058637#32,
  0x64b63023#32, 0xf7043583#32, 0x00068613#32]

shrincs_block cacheInitRun := symRun {noAlias := true} cacheInitCode 0x24f4#64 13

theorem cacheInit_at : CodeAt signImage 0x24f4#64 cacheInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 9 instructions, 9 ordinary cycles. -/
def cacheCopyCode : List (BitVec 32) := [
  0x0105b683#32, 0x0085b703#32, 0x0005b783#32, 0x00d63823#32, 0x00e63423#32,
  0x00f63023#32, 0x01860613#32, 0x01858593#32, 0xfea610e3#32]

shrincs_block cacheCopyRun := symRun {noAlias := true} cacheCopyCode 0x2528#64 9

theorem cacheCopy_at : CodeAt signImage 0x2528#64 cacheCopyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cacheGateCode : List (BitVec 32) := [
  0xf53b8ee3#32]

shrincs_block cacheGateRun := symRun {noAlias := true} cacheGateCode 0x254c#64 1

theorem cacheGate_at : CodeAt signImage 0x254c#64 cacheGateCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instructions, 1 ordinary cycles. -/
def cacheJumpCode : List (BitVec 32) := [
  0x0140006f#32]

shrincs_block cacheJumpRun := symRun {noAlias := true} cacheJumpCode 0x2550#64 1

theorem cacheJump_at : CodeAt signImage 0x2550#64 cacheJumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

theorem coeff_word_nat {j : ℕ} (hj : j ≤ 25) :
    (sourceWord j).toNat = 362056+24*j := by
  unfold sourceWord LeafHorner.coeffPtr Routing.cell
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (362056:Word).toNat = 362056 from rfl]
  omega

structure CacheAt (s u : MachineState) (l : ℕ) (co : List ℕ) (j : ℕ) : Prop where
  pc : u.pc = if j = co.length then 0x254c else 0x2528
  stop : u.getReg .x10 = sourceWord co.length
  src : u.getReg .x11 = savedCoeffSlot l j
  dest : u.getReg .x12 = sourceWord j
  count : u.getMem 362048 = BitVec.ofNat 64 co.length
  copied : ∀ i < j, VerifyInput.ValueAt u (sourceWord i) (co.getD i 0)
  frame : ∀ q : Word, q.toNat < 362056 ∨ 362056+24*j ≤ q.toNat → u.getMem q = s.getMem q
  regs : RegsPreserved [.x11,.x12,.x13,.x14,.x15] s u

def restock (s : MachineState) := cacheCopyRun.res.toState s

theorem cache_record {s u : MachineState} {l j : ℕ} {co : List ℕ}
    (hl : l < 3) (hj : j < co.length) (cap : co.length ≤ 25) (stored : storedAt s l co co.length)
    (h : CacheAt s u l co j) :
    Steps signImage u 9 9 (restock u) ∧ CacheAt s (restock u) l co (j+1) := by
  have small := hj.trans_le cap
  have src0 := stored_zero hl small
  have src1 : (savedCoeffSlot l j+8#64).toNat = frameLow l+24*j+8 := stored_limb hl small (by decide : 1<3)
  have src2 : (savedCoeffSlot l j+16#64).toNat = frameLow l+24*j+16 := stored_limb hl small (by decide : 2<3)
  have dst0 := coeff_word_nat small.le
  have dst1 : (sourceWord j+8#64).toNat = 362056+24*j+8 := by rw [sourceWord,LeafHorner.coeff_mid small];omega
  have dst2 : (sourceWord j+16#64).toNat = 362056+24*j+16 := by rw [sourceWord,LeafHorner.coeff_high small];omega
  have ob : cacheCopyRun.res.obligs u := by
    simp only [Result.obligs,cacheCopyRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.src,h.dest,
      show (0#64) = (0:Word) by rfl,add_zero]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply accessValid_of_nat <;>
      (first | rw [src0] | rw [src1] | rw [src2] | rw [dst0] | rw [dst1] | rw [dst2]) <;>
      (try simp only [frameLow,MEMORY_BYTES]) <;> omega
  have step := symRun_sound cacheCopyRun cacheCopy_at u (h.pc.trans (if_neg hj.ne)) ob
  have test : u.getReg .x12+24#64 = u.getReg .x10 ↔ j+1 = co.length := by
    rw [h.dest,h.stop,source_increment,BitVec.toNat_eq,coeff_word_nat (by omega),coeff_word_nat cap]
    omega
  have addr (q : Word) : (restock u).getMem q =
      if q = sourceWord j then s.getMem (savedCoeffSlot l j) else
      if q = sourceWord j+8#64 then s.getMem (savedCoeffSlot l j+8#64) else
      if q = sourceWord j+16#64 then s.getMem (savedCoeffSlot l j+16#64) else u.getMem q := by
    dsimp only [restock]
    rw [Result.toState,SymState.toState_getMem]
    simp only [cacheCopyRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.src,h.dest,
      show (0#64) = (0:Word) by rfl,add_zero,
      h.frame _ (Or.inr (by rw [src0];unfold frameLow;omega)),
      h.frame _ (Or.inr (by rw [src1];unfold frameLow;omega)),
      h.frame _ (Or.inr (by rw [src2];unfold frameLow;omega))]
  have same (q : Word) (hq : q.toNat < 362056+24*j ∨ 362056+24*(j+1) ≤ q.toNat) :
      (restock u).getMem q = u.getMem q := by
    rw [addr,if_neg (by rw [BitVec.toNat_eq,dst0];omega),
      if_neg (by rw [BitVec.toNat_eq,dst1];omega),if_neg (by rw [BitVec.toNat_eq,dst2];omega)]
  have reg : RegsPreserved [.x11,.x12,.x13,.x14,.x15] u (restock u) := SymState.regsPreserved rfl _ _
  refine ⟨step,?_,h.stop,?_,?_,(same _ (Or.inl (by change 362048 < _;omega))).trans h.count,?_,
    fun q hq => (same q (by omega)).trans (h.frame q (by omega)),h.regs.trans reg (fun _ a => a) (fun _ a => a)⟩
  · simp only [restock,Result.toState,SymState.toState_pc,cacheCopyRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,
      ne_eq,test,ite_not]
    rfl
  · change u.getReg .x11+24#64 = _
    rw [h.src,stored_increment]
  · change u.getReg .x12+24#64 = _
    rw [h.dest,source_increment]
  · intro i hi
    by_cases e : i=j
    · subst i
      have ab : sourceWord j+8#64 ≠ sourceWord j := by rw [ne_eq,BitVec.toNat_eq,dst1,dst0];omega
      have ac : sourceWord j+16#64 ≠ sourceWord j := by rw [ne_eq,BitVec.toNat_eq,dst2,dst0];omega
      have bc : sourceWord j+16#64 ≠ sourceWord j+8#64 := by rw [ne_eq,BitVec.toNat_eq,dst2,dst1];omega
      have val := stored j hj
      exact ⟨by rw [addr,if_pos rfl];exact val.low,by rw [addr,if_neg ab,if_pos rfl];exact val.mid,
        by rw [addr,if_neg ac,if_neg bc,if_pos rfl];exact val.high⟩
    · have hs : i < 25 := by omega
      have val := h.copied i (by omega)
      exact ⟨(same _ (Or.inl (by rw [coeff_word_nat hs.le];omega))).trans val.low,
        (same _ (Or.inl (by rw [sourceWord,LeafHorner.coeff_mid hs];omega))).trans val.mid,
        by rw [same _ (Or.inl (by rw [sourceWord,LeafHorner.coeff_high hs];omega))];exact val.high⟩

theorem cache_records {s u : MachineState} {l j n : ℕ} {co : List ℕ}
    (hl : l < 3) (cap : co.length ≤ 25) (store : storedAt s l co co.length) (h : CacheAt s u l co j)
    (nq : j+n = co.length) :
    ∃ v, Steps signImage u (9*n) (9*n) v ∧ CacheAt s v l co co.length := by
  induction n generalizing j u with
  | zero =>
    simp only [Nat.add_zero] at nq
    subst j
    exact ⟨u,Steps.refl u,h⟩
  | succ n ih =>
    have one := cache_record hl (by omega) cap store h
    obtain ⟨v,hv,cv⟩ := ih one.2 (by omega)
    exact ⟨v,by simpa only [Nat.mul_succ,Nat.add_comm (9*n)] using one.1.trans hv,cv⟩

structure CacheInput (s : MachineState) (l g : ℕ) (fp : Word) : Prop where
  pc : s.pc = 0x24e4
  layerBound : l < 3
  groupBound : g < nGrps l
  room : LowerLeaf.Room fp
  frame : s.getReg .x8 = fp
  first : s.getReg .x19 = BitVec.ofNat 64 (12*g)
  total : s.getReg .x23 = BitVec.ofNat 64 (N l)
  groupSize : s.getReg .x18 = BitVec.ofNat 64 (grpLeaves l g)
  savedPtr : s.getMem (back fp 144) = savedCoeffSlot l 0

theorem cache_size {s : MachineState} {l g : ℕ} {fp : Word} (h : CacheInput s l g fp) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 4 ∧ u.pc = 0x24f4 ∧
      u.getReg .x11 = BitVec.ofNat 64 (grpLeaves l g) ∧
      RegsPreserved [.x10,.x11] s u ∧ u.mem = s.mem := by
  have hl := h.layerBound
  have a := (Universal.group_math (by omega : l<4) h.groupBound).1
  have b := Universal.leaf_limit (by omega : l<4)
  have sub : BitVec.ofNat 64 (N l)-BitVec.ofNat 64 (12*g) = BitVec.ofNat 64 (N l-12*g) :=
    bv_ofNat_sub a.le (by omega)
  have test : BitVec.ofNat 64 (N l-12*g) < 12#64 ↔ N l-12*g < 12 := by
    rw [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let t := cacheSizeTestRun.res.toState s
  have step : Steps signImage s 3 3 t := symRun_sound cacheSizeTestRun cacheSizeTest_at s h.pc (by trivial)
  have pc : t.pc = (if N l-12*g < 12 then 0x24f4 else 0x24f0) := by
    simp only [t,Result.toState,SymState.toState_pc,cacheSizeTestRun.res,E.eval,CmpOp.eval,BinOp.eval,
      h.total,h.first,sub,BitVec.ult,BitVec.toNat_ofNat,show (12#64).toNat = 12 from rfl,decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega : N l-12*g < 2^64)]
    rfl
  have rg : RegsPreserved [.x10,.x11] s t := SymState.regsPreserved rfl _ _
  have m : grpLeaves l g = min 12 (N l-12*g) := by rw [grpLeaves,Universal.leaf_count (by omega)]
  by_cases e : N l-12*g < 12
  · refine ⟨t,3,step,by decide,pc.trans (if_pos e),?_,rg,rfl⟩
    change s.getReg .x23-s.getReg .x19 = _
    rw [h.total,h.first,sub,m,min_eq_right e.le]
  · let u := cacheSizeMaxRun.res.toState t
    have hu : Steps signImage t 1 1 u := symRun_sound cacheSizeMaxRun cacheSizeMax_at t (pc.trans (if_neg e)) (by trivial)
    have ru : RegsPreserved [.x11] t u := SymState.regsPreserved rfl _ _
    refine ⟨u,4,step.trans hu,le_rfl,rfl,?_,rg.trans ru (by decide) (by decide),rfl⟩
    rw [m,min_eq_left (by omega)]
    rfl

def initCache (s : MachineState) := cacheInitRun.res.toState s

theorem cache_prepare {s : MachineState} {l g : ℕ} {fp : Word} {co : List ℕ}
    (h : CacheInput s l g fp) (len : co.length = grpCoefs l g) :
    ∃ u n, Steps signImage s n n u ∧ n ≤ 17 ∧ CacheAt u u l co 0 ∧
      (∀ q : Word, q ≠ 362048 → u.getMem q = s.getMem q) ∧
      RegsPreserved [.x10,.x11,.x12,.x13] s u := by
  obtain ⟨t,n,ht,nn,pc,ct,rr,tm⟩ := cache_size h
  let u := initCache t
  have z : t.getReg .x8 = fp := (rr _ (by decide)).trans h.frame
  have p : t.getMem (fp+18446744073709551472#64) = savedCoeffSlot l 0 := (congrFun tm _).trans h.savedPtr
  have len' := len.trans (by rfl : grpCoefs l g = 2*grpLeaves l g+1)
  have sz := (rr .x18 (by decide)).trans h.groupSize
  have neq : fp+18446744073709551472#64 ≠ 362048#64 := by
    change back fp 144 ≠ 362048#64
    rw [ne_eq,BitVec.toNat_eq,LowerLeaf.slot_nat h.room (by decide)]
    have := h.room.chainLow
    change ¬fp.toNat-144 = 362048
    omega
  have ob : cacheInitRun.res.obligs t := by
    simp only [Result.obligs,cacheInitRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,z]
    repeat' apply And.intro
    all_goals first | exact neq | exact LowerLeaf.slot_access h.room (d:=144) (by decide) (by decide) (by decide) | decide
  have hu : Steps signImage t 13 13 u := symRun_sound cacheInitRun cacheInit_at t pc ob
  have er : RegsPreserved [.x10,.x11,.x12,.x13] t u := SymState.regsPreserved rfl _ _
  have mem (q : Word) : u.getMem q =
      if q = 362048 then BitVec.ofNat 64 co.length else s.getMem q := by
    have a : (t.getReg .x11 <<< ((1#64).toNat%64))+1#64 = BitVec.ofNat 64 co.length := by
      rw [ct,len',show (1#64).toNat%64 = 1 from rfl,BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 (grpLeaves l g) * BitVec.ofNat 64 2+BitVec.ofNat 64 1 = _
      rw [← BitVec.ofNat_mul,bv_ofNat_add,Nat.mul_comm]
    have eq : t.getMem q = s.getMem q := congrFun tm q
    dsimp only [u,initCache]
    rw [Result.toState,SymState.toState_getMem]
    simp only [cacheInitRun.res,memEval,Addr.eval,E.eval,BinOp.eval,a,
      show (362048#64) = (362048:Word) from rfl,eq]
  have stop : u.getReg .x10 = sourceWord co.length := by
    simp only [u,initCache,Result.toState,SymState.toState_getReg,cacheInitRun.res,RegFile.get,E.eval,BinOp.eval,sz,len']
    have hbound := (LowerArithmetic.group_nonempty h.layerBound h.groupBound).2
    generalize grpLeaves l g = k at hbound
    have : k ≤ 12 := hbound
    interval_cases k <;> decide
  refine ⟨u,_,ht.trans hu,by omega,⟨?_,stop,?_,rfl,?_,fun i hi => (Nat.not_lt_zero i hi).elim,
    fun _ _ => rfl,fun _ _ => rfl⟩,?_,rr.trans er (by decide) (by decide)⟩
  · have len0 := (LowerArithmetic.group_nonempty h.layerBound h.groupBound).1
    rw [len']
    rw [if_neg (by omega)]
    rfl
  · change t.getMem (t.getReg .x8+18446744073709551472#64) = _
    rw [z,p]
  · rw [mem,if_pos rfl]
  · intro q hq
    rw [mem,if_neg hq]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.LowerMake
