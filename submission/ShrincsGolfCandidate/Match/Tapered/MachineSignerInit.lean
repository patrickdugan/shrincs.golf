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
