import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-! # `MsSpec3` with the registers that the search may change as a parameter (`MsSpecC.lean`)

`MsSpecC callerClob` is `MsSpec3`. The tree routine reloads `s0 … s9` from its own frame right after the search, so nobody
reads the `s3 … s9` that the search leaves: the `ms_search` of keygen, which only the tree routine calls, saves six registers
instead of thirteen and meets `MsSpecC msKG`, which is all that the tree routine asks of it (`TreeT.tree_run`). -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- What the search of keygen may change: the caller-saved registers and `s3 … s9`. -/
abbrev msKG : List Reg := allClob

/-- `MsSpec3`, where the search may change the registers `cl`. -/
def MsSpecC (cl : List Reg) (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → MsCase c t H k w → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP c t H) (msCyc k + t.hard) (fun u r cst =>
      Ret s u cl [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCyc k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

def MsSpecCSafe (cl : List Reg) (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → MsCase c t H k w → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SafeSimRun image s (searchP c t H) (msCyc k + t.hard) (fun u r cst =>
      Ret s u cl [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCyc k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

theorem MsSpecCSafe.toMsSpecC {cl : List Reg} {image : Image} {pc : Word} (h : MsSpecCSafe cl image pc) : MsSpecC cl image pc :=
  fun s c t H k w tab heap hpc hgp hm hk3 htab htb htb2 htb3 htp hhp hhp2 hc hst ha0 ha1 ha2 =>
    (h s c t H k w tab heap hpc hgp hm hk3 htab htb htb2 htb3 htp hhp hhp2 hc hst ha0 ha1 ha2).toSimRun

theorem MsSpecC.spec3 {image : Image} {pc : Word} (h : MsSpecC callerClob image pc) : MsSpec3 image pc := h
theorem MsSpec3.specC {image : Image} {pc : Word} (h : MsSpec3 image pc) : MsSpecC callerClob image pc := h

/-- Keygen `KG_ms_search` spec: `tab = sp`, `heap = s6`, `w = 0`, and scratch/table memory already zeroed. -/
def MsSpecKG (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k : Nat) (tab heap : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → MsCase c t H k 0 → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → s.getReg .x2 = tab → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x22 = heap →
    (∀ a, MS_STATE ≤ a → a < MS_STATE_END → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) →
    (∀ a, MS_TAB ≤ a → a < MS_TAB_END → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) →
    SimRun image s (searchP c t H) (msCyc k + t.hard) (fun u r cst =>
      Ret s u msKG [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCyc k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

def MsSpecKGSafe (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k : Nat) (tab heap : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → MsCase c t H k 0 → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → s.getReg .x2 = tab → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x22 = heap →
    (∀ a, MS_STATE ≤ a → a < MS_STATE_END → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) →
    (∀ a, MS_TAB ≤ a → a < MS_TAB_END → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) →
    SafeSimRun image s (searchP c t H) (msCyc k + t.hard) (fun u r cst =>
      Ret s u msKG [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCyc k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

theorem MsSpecKGSafe.toMsSpecKG {image : Image} {pc : Word} (h : MsSpecKGSafe image pc) : MsSpecKG image pc :=
  fun s c t H k tab heap hpc hgp hm hk3 htab htb hsp htb3 htp hhp hhp2 hc hst hs6 hz1 hz2 =>
    (h s c t H k tab heap hpc hgp hm hk3 htab htb hsp htb3 htp hhp hhp2 hc hst hs6 hz1 hz2).toSimRun

end ShrincsGolfCandidate.S2769.Machine
