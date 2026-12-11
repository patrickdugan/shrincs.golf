import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.SearchUP

/-!
# Statements of the routines that the sign program calls

`SignTop` takes these as hypotheses, so that the routines can be proved apart. Each one becomes one theorem:

* `MsSpec3 image pc` (`ms_search`): prover of the tree search, for both images;
* `HtTreeSpec3 image pc` (`ht_tree`): prover of keygen and the tree routines, from `MsSpec3`;
* `BgsSpec` (`bgs_sign`): from `MsUFSpec` (2,760: the few-time top offers);
* `MsUSpec` (`ms_search` with `match_u.s`): the joint search of trees 0 to 2, in the sign image;
* `HtTreeUSpec` (`ht_tree` for trees 0 to 2): from `MsUSpec`;
* `HtSignSpec` (`ht_sign`): from `HtTreeUSpec`;
* `PackSpec` (`pack_sig`): the signature writer. No hash calls.

**Stack.** The search uses the memory up to `MS_TAB_END`, so the old `StackOK` (stack above `0x200000`) is too weak: `StackMS`.

**Heap.** Node 1 is the root, node `i` has the children `2 i` and `2 i + 1`, and lies at `heap + 32 i`. A nonce node has its nonce at offset 24.

**2,760.** The few-time top offers its top pairs to the message hash of leaf `lf0` of layer 0 too (`ftsOfferU`, at most `mTop 4` offers), and no layer has a
counter search: `hs_pre0` makes the sibling leaf of layer 0 and the block `UB` of the offers, then enters `bgs_sign`; round 0 of `ht_sign` only asks the
accepted pair once more (`againS0`). A failed few-time top fails leaf `lf0` (code 0).

**Cycles.** The own cycles of a search (`msCyc`, `Next60Num.msCyc`) are added to those of its caller: `ht_sign` has 430,000,000 without its three searches,
with 100 per offered pair (`PC`; counted: 68 on the longest path, measured 56 on average with the reads of the root), `bgs_sign` 90,000,000 without its one,
plus 100 per offer. `sg_sum` checks the sum for 26 attempts.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Stack and tables -/

/-- `n` free bytes of stack above the memory of the search. -/
def StackMS (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ 0xe10000 + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
theorem StackMS.ok {s : MachineState} {n : Nat} (h : StackMS s n) : StackOK s n := ⟨h.1, by have := h.2.1; omega, h.2.2⟩

/-- Search table `k` at `a`: layers 0 to 3, then the few-time top with `2 ^ k` owners (`k` = 4, 5, 6). -/
def MsTabAt (s : MachineState) (a : Word) (k : Nat) : Prop := ∀ i < 80, s.getMem (a + BitVec.ofNat 64 (8 * i)) = msWords.getD (80 * k + i) 0
/-- All seven tables, where the sign image has them. -/
def MsTabs (s : MachineState) : Prop := ∀ k < 7, MsTabAt s (BitVec.ofNat 64 (RO_MS + 640 * k)) k

/-! ### A chosen tree in memory -/

/-- The chosen tree `x` has the shape `t`, its nonces are in range, and all values are Merkle nodes. -/
def Fit : Tr → VT → Prop
  | .tip r, .low v n => InMerkle v ∧ n < r
  | .join _ _ a b, .up v x y => InMerkle v ∧ Fit a x ∧ Fit b y
  | _, _ => False
/-- The same for the two children of the root. -/
def FitPair : Tr → VT × VT → Prop
  | .join _ _ a b, p => Fit a p.1 ∧ Fit b p.2
  | _, _ => False

def VTAt (s : MachineState) (heap : Word) : VT → Nat → Prop
  | .low v n, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ s.getMem (heap + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 n
  | .up v x y, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ VTAt s heap x (2 * i) ∧ VTAt s heap y (2 * i + 1)
structure PairAt (s : MachineState) (heap : Word) (t : Tr) (p : VT × VT) : Prop where
  fit : FitPair t p
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3

/-- The leaves of a tree of layer `l`. -/
structure LeavesAt (s : MachineState) (heap : Word) (l : Nat) (nds : List Node) : Prop where
  len : nds.length = htN l
  lt : ∀ x ∈ nds, InMerkle x
  mem : ∀ lf < htN l, NodeAt s (heap + BitVec.ofNat 64 (32 * (2 ^ (htHeight l - shallow l lf) + leafIdx l lf))) (nds.getD lf 0)
/-- The top tree: leaves and chosen nodes. -/
structure TopTreeAt (s : MachineState) (t3 : Scheme.Top) : Prop where
  leaves : LeavesAt s ADDR_L3_HEAP 3 t3.nds
  pair : PairAt s ADDR_L3_HEAP (htShape 3) t3.pair

/-! ### The search -/

/-- First nonce node of tree `k`. -/
def tip0 (k : Nat) : Nat := if k < 4 then 2 ^ (htHeight k - 2) + htDeep k / 4 else 2 ^ k
theorem tip0_tab : ∀ k < 7, msWords.getD (80 * k) 0 = BitVec.ofNat 64 (tip0 k) := by decide
/-- Own cycles of one search without its offers: `Next60Num.msCyc`. -/
def msCyc : Nat → Nat | 0 => 79000000 | 1 => 94000000 | 2 => 80000000 | 3 => 67000000 | _ => 53000000
/-- Own cycles per offered pair, trees 0 to 2 and the few-time top. The program needs 68 on its longest path (`u_offer` and the skip of an old pair), 56 on average
with the reads of the root (emulator, 6 keys); the rest pays for reads, rows of the second phase and refused words. With these budgets `sg_sum` has room for 131 (`sg_room`). -/
def PC : Nat := 100

/-- The trees that are searched: hash context, shape, height, number of the table, second word of the hash blocks. -/
inductive MsCase : Ctx → Tr → Nat → Nat → Nat → Prop
  | ht (l tree : Nat) (nds : List Node) (hl : l < 4) (ht : tree < 2 ^ 64) : MsCase (htCtx l tree nds) (htShape l) (htHeight l) l tree
  | fts (pos : Nat) (tops : List (Node × Node)) (u : Nat) (h4 : 4 ≤ u) (h6 : u ≤ 6) (hp : pos < 2 ^ 40) : MsCase (ftsCtx pos tops) (ftsShape u) u u pos

/-- The two inputs of the nonce node `i` of the heap, for a tree of height `H`. -/
def msLv (c : Ctx) (H i : Nat) : Node × Node := c.lv (H - Nat.log2 i) (i - 2 ^ Nat.log2 i)

/-- `ms_search` for the table without offers, the top tree (table 3): a0 = table, a1 = heap, a2 = second word of the hash blocks. On the other tables the
program starts the joint search: see `MsUSpec` and `MsUFSpec` (2,760: the few-time top offers too). -/
def MsSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → MsCase c t H k w → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    (∀ i, tip0 k ≤ i → i < 2 * tip0 k → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2) →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP c t H) (msCyc k + t.hard) (fun u r cst =>
      Ret s u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCyc k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

/-! ### The joint search of trees 0 to 2 -/

/-- Block of the message call, and the state of the offers. -/
abbrev ADDR_UB : Nat := 0x4900
def ubA (i : Nat) : Word := BitVec.ofNat 64 (ADDR_UB + i)
/-- What `ht_sign` writes before the search in tree `l`: leaf `lf` of tree `tr` of layer `l + 1`, its carry `cr`, its metadata row `m`; offers and refused words left. -/
structure UBAt (s : MachineState) (l tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop l)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64
/-- `ht_sign` takes `mTop l` from word 7 of the metadata row of layer `l + 1`; `hs_pre0` takes `mTop 4` from word 7 of row 0. -/
theorem offers_tab : (∀ l < 3, roWords.getD (16 * (l + 1) + 7) 0 = BitVec.ofNat 64 (mTop l)) ∧ roWords.getD 7 0 = BitVec.ofNat 64 (mTop 4) := by decide
/-- Row 0 of a search table has the flag of the joint search at offset 24: all but the top tree offer their pairs. -/
theorem flag_tab : ∀ k < 7, msWords.getD (80 * k + 3) 0 = if k = 3 then 0#64 else 1#64 := by decide

/-- Metadata row and counting table of the layer above tree `l`. -/
structure UpAt (s : MachineState) (l : Nat) (m : Word) : Prop where
  row : MetaAt s m (l + 1)
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA (l + 1)) (htW (l + 1)) (htV (l + 1))

/-- What a joint search writes besides heap, tables and stack: hash buffer, digits, `UB`. -/
def uMem : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8)]

/-- `ms_search` for tree `l`, 0 to 2. It leaves the digits of the accepted word. 144 bytes of stack, and 48 for `unrank_wots`. -/
def MsUSpec : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word), s.pc = SG_PC_ms_search → s.getReg .x3 = 0x1000#64 → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 l ≤ MS_STATE →
    (∀ i, tip0 l ≤ i → i < 2 * tip0 l → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2) →
    StackMS s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun signImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) (fun u r cst =>
      Ret s u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc l + PC * mTop l) (mTop l + (htShape l).hard) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-! ### The joint search of the few-time top (2,760) -/

/-- What `hs_pre0` writes before the search of the few-time top: leaf `lf` of tree `tr` of layer 0, its carry `cr`, metadata row 0 at `m`; `mTop 4` offers. -/
structure UBFAt (s : MachineState) (tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64

/-- Metadata row and counting table of layer 0. -/
structure Up0At (s : MachineState) (m : Word) : Prop where
  row : MetaAt s m 0
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA 0) (htW 0) (htV 0)

/-- `ms_search` for the few-time top with `2 ^ u` owners and offers to the message hash of leaf `lf` of layer 0 (table flag 1, block `UBFAt`). -/
def MsUFSpec : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (m tab heap : Word), s.pc = SG_PC_ms_search → s.getReg .x3 = 0x1000#64 → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 u ≤ MS_STATE →
    (∀ i, tip0 u ≤ i → i < 2 * tip0 u → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2) →
    StackMS s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun signImage s (fullUP (upCtx (ftsCtx pos tops) u 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) u)
      (msCyc 4 + PC * mTop 4 + (mTop 4 + (ftsShape u).hard)) (fun t r cst =>
      Ret s t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc 4 + PC * mTop 4) (mTop 4 + (ftsShape u).hard) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (ftsShape u) p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

/-! ### One tree -/

/-- Own cycles of the leaves of a tree, and all its blocks. -/
def trCyc (l : Nat) : Nat := nGrps l * 226173 + 1000
def trBl (l : Nat) : Nat := nGrps l * (4 * (htL l * (htW l - 1) + 2) + 5) + (htShape l).hard

/-- A leaf number or -1. The same as `optReg` (`S2795/Machine/TreeAll.lean`). -/
def optR (o : Option Nat) : Word := match o with | none => -1 | some x => BitVec.ofNat 64 x

/-- `ht_tree`: a0 = layer, a1 = tree, a2 = heap, a3 = known leaf (node at `ADDR_AUTH0`, coefficients at `ADDR_COEF_B`) or -1, a4 = leaf to open or -1,
a5 = metadata row, a6 = table of the search. For the top tree; for trees 0 to 2 see `HtTreeUSpec`. -/
def HtTreeSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (opn : Option Nat) (ds : List Nat) (heap m tab : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → l = 3 → tree < 2 ^ 64 →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES → SkSeedInMem s seed →
    (∀ p, pre = some p → p.lf < htN l ∧ InMerkle p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s ADDR_COEF_B p.coefs) →
    (∀ lf, opn = some lf → lf < htN l ∧ (∀ p, pre = some p → p.lf ≠ lf) ∧ WDigs s ds (htL l)) →
    (∀ c, ds.getD c 0 < htW l) → StackMS s 272 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = heap → s.getReg .x13 = optR (pre.map Pre.lf) →
    s.getReg .x14 = optR opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun image s (htTreeS searchP seed l tree pre ds) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
        if opn = none then (0, 0) else (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (heap.toNat + 64, heap.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧ LeavesAt t heap l r.nds ∧
      (∀ lf, opn = some lf → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD lf []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p)

/-- `HtTreeSpec3` for the keygen routine: it restores `ra` only, so `sp` and the registers `x8, x9, x18 … x25` are not kept. -/
def HtTreeSpecK (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (opn : Option Nat) (ds : List Nat) (heap m tab : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → l = 3 → tree < 2 ^ 64 →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES → SkSeedInMem s seed →
    (∀ p, pre = some p → p.lf < htN l ∧ InMerkle p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s ADDR_COEF_B p.coefs) →
    (∀ lf, opn = some lf → lf < htN l ∧ (∀ p, pre = some p → p.lf ≠ lf) ∧ WDigs s ds (htL l)) →
    (∀ c, ds.getD c 0 < htW l) → StackMS s 272 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = heap → s.getReg .x13 = optR (pre.map Pre.lf) →
    s.getReg .x14 = optR opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun image s (htTreeS searchP seed l tree pre ds) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t (callerClob ++ [Reg.x2, Reg.x8, Reg.x9, Reg.x18, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27]) [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
        if opn = none then (0, 0) else (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (heap.toNat + 64, heap.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧ LeavesAt t heap l r.nds ∧
      (∀ lf, opn = some lf → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD lf []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p)

/-- `ht_tree` for trees 0 to 2, with the registers of `HtTreeSpec3`: the sibling leaf `pre` is known, leaf `opn` is opened for the digits `ds`. 112 bytes of stack above `MsUSpec`. -/
def HtTreeUSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (pre : Pre) (opn : Nat) (ds : List Nat) (m mu tab : Word), s.pc = SG_PC_ht_tree → s.getReg .x3 = 0x1000#64 → l < 3 → tree < 2 ^ 64 →
    tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES → SkSeedInMem s seed →
    pre.lf < htN l → InMerkle pre.nd → NodeAt s ADDR_AUTH0 pre.nd → CoefAt s ADDR_COEF_B pre.coefs →
    opn < htN l → pre.lf ≠ opn → WDigs s ds (htL l) → (∀ c, ds.getD c 0 < htW l) → StackMS s 304 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP → s.getReg .x13 = BitVec.ofNat 64 pre.lf →
    s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun signImage s (htTreeU fullUP seed l tree (some pre) ds tr lf cr) (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk s 304]) ∧
      Cost c (trCyc l + msCyc l + PC * mTop l) (trBl l + mTop l) ∧ LeavesAt t ADDR_HT_HEAP l r.nds ∧
      (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-! ### `bgs_sign` -/

/-- Nonce of tree `t` (layers 0 to 3, then the few-time top): small digit `4 + t`, at `0x1a20 + 8 t`. -/
def NonceAt (s : MachineState) (t n : Nat) : Prop := s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 n

structure FtsInMem (s : MachineState) (gd : GoodDigest) (f : FtsOut) : Prop where
  guard : NodeAt s (BitVec.ofNat 64 (slotA 0)) f.guard
  edges : ∀ i < 46, NodeAt s (BitVec.ofNat 64 (slotA (1 + i))) (f.edges.getD i 0)
  path : ∀ k < gd.pos.uLog, NodeAt s (BitVec.ofNat 64 (mnodeA k)) (f.path.getD k 0)
  nonce : NonceAt s 4 f.nonce

/-- Blocks of `bgs_sign`: chains of the few-time layer (at most 896,540, `FtsSign.sums`), the lists of the top with 64 owners (70,828) and the offers. -/
def BG_BL : Nat := 1600000
theorem bg_bl : 896540 + 74680 + mTop 4 ≤ BG_BL := by decide

/-- `bgs_sign`, with the block `UB` of layer 0 in place. The result code is in a6; the word of the accepted pair is at `0x1260`. -/
def BgsSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word), s.pc = SG_PC_bgs_sign → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m → Up0At s m → StackMS s 272 → (s.getReg .x2).toNat ≤ RO_R0 →
    SimRun signImage s (ftsOfferU fullUP seed gd sib) (90000000 + msCyc 4 + PC * mTop 4 + BG_BL) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (90000000 + msCyc 4 + PC * mTop 4) BG_BL ∧
      match r with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2)

/-! ### `hs_pre0` -/

/-- Own cycles and blocks of `hs_pre0` without `bgs_sign`: coefficients and the sibling leaf of layer 0. -/
def PRE_CYC : Nat := 300000
def PRE_BL : Nat := htL 0 * (htW 0 - 1) + 7

/-- `hs_pre0`, called by the main program instead of `bgs_sign`: the sibling leaf of layer 0 (to `ADDR_AUTH0`, its coefficients to `0x4700`), the block `UB`,
then `bgs_sign`. -/
def Pre0Spec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest), s.pc = SG_PC_hs_pre0 → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackMS s 384 → (s.getReg .x2).toNat ≤ RO_R0 →
    SimRun signImage s (do let s0 ← sibM seed t3 gd.pos 0; let f ← ftsOfferU fullUP seed gd s0.nd; pure (s0, f))
      (PRE_CYC + 90000000 + msCyc 4 + PC * mTop 4 + (PRE_BL + BG_BL)) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog),
        (0x4000, 0x40a0), (0x4500, 0x4540), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), stk s 384] ∧
      Cost c (PRE_CYC + 90000000 + msCyc 4 + PC * mTop 4) (PRE_BL + BG_BL) ∧
      r.1.lf = gd.pos.leafAt 0 ^^^ 1 ∧ InMerkle r.1.nd ∧ NodeAt t ADDR_AUTH0 r.1.nd ∧ CoefAt t 0x4700#64 r.1.coefs ∧
      match r.2 with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2)

/-! ### `ht_sign` -/

/-- What layer `l` leaves in memory. The sibling leaf is sent as `rem`; layer 3 also writes its top node, to slot 36. -/
structure LayerInMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1
  chains : ∀ c < htL l, NodeAt s (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (o.chains.getD c 0)
  path : ∀ j < pathLen l (p.leafAt l) - 1, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.path.getD (j + 1) 0)

/-- Own cycles of `ht_sign` without and with its three searches, and its blocks. -/
def HS_OWN : Nat := 430000000
def HS_CYC : Nat := HS_OWN + msCyc 0 + msCyc 1 + msCyc 2
def HS_BL : Nat := 5630000

/-- Round 0 of `ht_sign`: the message call of the accepted pair of the few-time top, once more, with counter 0. The answer is not used. -/
def againS0 (p : HTPos) (msg : Node × Node) : OracleComp HashSpec Unit := do
  let _ ← ShrincsGolfCandidate.S2795.Scheme.hQuery (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 msg.1 msg.2)
  pure ()

/-- The four layers above the few-time top `msg`, whose search has accepted `msg` with the word `d0`; `s0`: the sibling leaf of layer 0. Codes: `l + 1` search in tree `l`. -/
def signLayers60S (U : WordFn) (seed : BitVec 128) (t3 : Scheme.Top) (p : HTPos) (s0 : Pre) (d0 : List Nat) (msg : Node × Node) : OracleComp HashSpec (Nat ⊕ List LayerOut) := do
  againS0 p msg
  signRestS U seed t3 p 3 0 0 s0 d0

/-- `ht_sign` after `hs_pre0` and a successful `bgs_sign`: sibling leaf of layer 0 at `ADDR_AUTH0` with its coefficients at `0x4700`, word `d0` at `0x1260`.
The pair `msg` is a pair of nodes of a tree (`InMerkle`): round 0 hashes it without the high bits. -/
def HtSignSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (s0 : Pre) (d0 : List Nat) (msg : Node × Node), s.pc = SG_PC_ht_sign → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → RodataAt s → MsTabs s →
    DigestInMem s gd → SkSeedInMem s seed → TopTreeAt s t3 → (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackMS s 528 → (s.getReg .x2).toNat ≤ RO_R0 →
    s0.lf = gd.pos.leafAt 0 ^^^ 1 → InMerkle s0.nd → NodeAt s ADDR_AUTH0 s0.nd → CoefAt s 0x4700#64 s0.coefs → WDigs s d0 (htL 0) → (∀ c, d0.getD c 0 < htW 0) →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 → InMerkle msg.1 → InMerkle msg.2 →
    SimRun signImage s (signLayers60S (againU fullUP) seed t3 gd.pos s0 d0 msg) (HS_CYC + HS_BL) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20, 0x1a40),
        (slotA 47, slotA 133), (mnodeA gd.pos.uLog, mnodeA 37), (0x4000, 0x40a0), (0x4100, 0x4428), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), stk s 528] ∧
      Cost c HS_CYC HS_BL ∧
      match r with
      | .inl k => k < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 k
      | .inr os => t.getReg .x10 = -1 ∧ os.length = 4 ∧ ∀ l < 4, LayerInMem t gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩))

/-! ### `pack_sig` -/

/-- What `pack_sig` reads: salt, counters, carried parts, chains, nonces, and the 36 sent nodes `nds`. -/
structure PackMem (s : MachineState) (p : ParsedSig) (nds : List Node) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 33).setWidth 64
  ctr : ∀ l < 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (if h : l < 4 then p.ctr ⟨l, h⟩ else 0)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, NonceAt s t (p.non t)
  nodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)

/-- `pack_sig`. `nds` are the 36 sent path nodes. -/
def PackSpec : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest), s.pc = SG_PC_pack_sig → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → Encodable p → (∀ x ∈ nds, InMerkle x) →
    (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) → p.stream = streamOf gd.pos nds → RodataAt s → PackMem s p nds → DigestInMem s gd →
    StackMS s 80 → (s.getReg .x2).toNat ≤ RO_R0 →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p

/-! ### The cycle sum -/

/-- Need of `ht_sign` besides its searches: the repeated call of round 0 (`htMaxCtr 0 = 1`), offers, sibling leaves and glue, leaves of three trees; and its blocks. -/
theorem hs_need : 62 * htMaxCtr 0 + PC * (mTop 0 + mTop 1 + mTop 2) + 4 * 300000 + (trCyc 0 + trCyc 1 + trCyc 2) + 46 ≤ HS_OWN ∧
    htMaxCtr 0 + (mTop 0 + mTop 1 + mTop 2) + (trBl 0 + trBl 1 + trBl 2) + 2 * (htL 0 * (htW 0 - 1) + 7) + (htL 1 * (htW 1 - 1) + 7) + 5 + 926 ≤ HS_BL := by decide +kernel
/-- One attempt with its hash calls: `hs_pre0` with `bgs_sign` and its offers, `ht_sign`. -/
def SG_TRY : Nat := 130 * (PRE_BL + BG_BL) + (PRE_CYC + 90000000 + msCyc 4 + PC * mTop 4) + 130 * HS_BL + HS_CYC + 2000
/-- Top tree, two counting tables, `pack_sig`, the rest of the main program. -/
def SG_ONCE : Nat := 130 * trBl 3 + trCyc 3 + msCyc 3 + 46200 + 80000 + 5000
theorem sg_sum : 2 ^ 26 * 260 + 26 * SG_TRY + SG_ONCE < CYCLE_LIMIT := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine
