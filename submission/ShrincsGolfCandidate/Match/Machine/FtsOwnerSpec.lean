import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.UnsentBudCost

/-! 
# Statement of `bgs_build_owner`

`bgs_sign` (`FtsSign*.lean`) needs `OwnerSpec 12000 ownB`, with the bounds of 2,790 (the exact numbers are one less, `owC` of `UnsentBudCost`). New against 2,790: every owner writes its two top nodes, 64 bytes, round 0 too.
 -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- Tops of a round, 64 bytes per owner. -/
def TopsAt (s : MachineState) (a : Nat) (tops : List (Node × Node)) : Prop :=
  ∀ i < tops.length, NodeAt s (BitVec.ofNat 64 (a + 64 * i)) (tops.getD i 0).1 ∧ NodeAt s (BitVec.ofNat 64 (a + 64 * i + 32)) (tops.getD i 0).2
/-- Slots that the opened owner of round `r` writes. -/
def edgeRange (r : Nat) : List (Nat × Nat) :=
  [(slotA (1 + ftsEdgeOff r), slotA (1 + ftsEdgeOff r + roundL r)), if r = 14 then (slotA 0, slotA 1) else (0, 0)]

/-- Compressions of an owner of round `r`, at most. -/
def ownB (r : Nat) : Nat := if r = 0 then 255 else if r = 1 then 191 else if r < 14 then 111 else 155

/-- `bgs_build_owner`: owner `ow` of round `r`, in `F` steps and at most `B r` compressions; with `act` it also saves what the target opens. -/
def OwnerSpec (F : Nat) (B : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (_ : s.pc = SG_PC_bgs_build_owner) (_ : s.getReg .x3 = 0x1000#64) (_ : s.getReg .x4 = 0x1000000#64) (seed : BitVec 128) (gd : GoodDigest) (r ow src dst : Nat)
    (tops : List (Node × Node)) (act : Bool) (_ : r < 15) (_ : ow < nOwners gd.pos.U r) (_ : RodataAt s) (_ : DigestInMem s gd)
    (_ : SkSeedInMem s seed) (_ : FDigs s r (gd.ch.digits r)) (_ : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000)
    (_ : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops) (_ : StackOK s 144) (_ : (s.getReg .x2).toNat ≤ RODATA_LO)
    (_ : s.getReg .x10 = BitVec.ofNat 64 r) (_ : s.getReg .x11 = BitVec.ofNat 64 ow) (_ : s.getReg .x12 = BitVec.ofNat 64 src)
    (_ : s.getReg .x13 = if act then BitVec.ofNat 64 (gd.ch.leaf r) else -1) (_ : s.getReg .x14 = BitVec.ofNat 64 (dst + 64 * ow)),
    SimRun signImage s (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) ow) F (fun t o c =>
      Ret s t callerClob ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + 64 * ow, dst + 64 * (ow + 1)), stk s 144] ++
        if act then edgeRange r else []) ∧
      NodeAt t (BitVec.ofNat 64 (dst + 64 * ow)) o.1.1 ∧ NodeAt t (BitVec.ofNat 64 (dst + 64 * ow + 32)) o.1.2 ∧
      (act → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
        ∀ d < roundL r, NodeAt t (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d))) (o.2.2.getD d 0)) ∧
      Cost c 12000 (B r))

end ShrincsGolfCandidate.S2769.Machine
