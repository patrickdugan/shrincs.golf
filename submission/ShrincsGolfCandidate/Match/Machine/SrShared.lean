import ShrincsGolfCandidate.Match.Machine.SrBase
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.SearchP

/-!
# Tree search `ms_search`: shared predicates of all parts, and the simulation with a budget

* `SrAt image b`: the routines of the search, `ms_search` at `b`. The distances are the same in sign and keygen.
* `Tab`: numbers of one call (table, frame, heap). `TabOK`: what the proofs need of them, apart from any state. `Env`: registers and memory that no part changes.
* `LazyAt T s t i rd st`: subtree `t` at heap node `i` with memory `st`; the parent has read (linked) the first `rd` entries of `i`. In the lazy phase `rd` is always
  the number of entries. Phase 2 adds entries that are not linked yet.
* `DoneAt T s i es nF us`: one node after the second phase.
* Every write of a part is in `Scr` (hash buffer, frame words) or in `Own T j` for a node `j`. `TabOK.sep`: no address belongs to two nodes.
* `Amt`: `SafeSimRun` with a budget; what one part leaves over is for the next one.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-! ### The table area -/

/-- First and last address of the bucket tables. These are numerals, so `omega` sees them. -/
scoped notation "srTabLo" => (0x5b8000 : Nat)
scoped notation "srTabHi" => (0xdd3000 : Nat)
example : MS_TAB = srTabLo ∧ MS_TAB_END = srTabHi := ⟨rfl, rfl⟩

/-! ### Code -/

/-- Words 39 to 320 of `ms_search`: all of the shared body, after the entry/clearing loops and before the exit. `b` is where word 0 would be. -/
structure SearchAt (image : Image) (b : Word) : Prop where
  body : CodeAt image (ad b 39) ((CODE_ms_search.drop 39).take 282)

theorem bodySlice (L : List (BitVec 32)) (k n : Nat) (h : k + n ≤ 282) : (((L.drop 39).take 282).drop k).take n = (L.drop (39 + k)).take n := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem SearchAt.sub {image : Image} {b : Word} (h : SearchAt image b) (i n : Nat) (hr : 39 ≤ i ∧ i + n ≤ 321) :
    CodeAt image (b + BitVec.ofNat 64 (4 * i)) ((CODE_ms_search.drop i).take n) := by
  have h1 := CodeAt.sub h.body (i - 39) n (by rw [show ((CODE_ms_search.drop 39).take 282).length = 282 from by decide +kernel]; omega)
  rw [bodySlice _ _ _ (by omega), show 39 + (i - 39) = i from by omega] at h1
  rwa [show ad b 39 + BitVec.ofNat 64 (4 * (i - 39)) = b + BitVec.ofNat 64 (4 * i) from by
    unfold ad; rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega] at h1

theorem SearchAt.of_full {image : Image} {b : Word} (h : CodeAt image b CODE_ms_search) : SearchAt image b := ⟨CodeAt.sub h 39 282 (by decide)⟩

/-- `go`: the four detours of `ms_search`, 11 words before `b`. -/
structure SrAt (image : Image) (b : Word) : Prop where
  go : CodeAt image (b - 44#64) CODE_ms_go
  search : SearchAt image b
  base : CodeAt image (ad b 342) CODE_ms_base
  kids : CodeAt image (ad b 347) CODE_ms_kids
  hjoin : CodeAt image (ad b 359) CODE_ms_hjoin
  htip : CodeAt image (ad b 374) CODE_ms_htip
  append : CodeAt image (ad b 395) CODE_ms_append
  link : CodeAt image (ad b 408) CODE_ms_link
  mark : CodeAt image (ad b 433) CODE_ms_mark
  twins : CodeAt image (ad b 458) CODE_ms_twins
  pair : CodeAt image (ad b 530) CODE_ms_pair
  next : CodeAt image (ad b 540) CODE_ms_next_pair
  read : CodeAt image (ad b 556) CODE_ms_read
  merge : CodeAt image (ad b 584) CODE_hash_merge_m
  hout : CodeAt image (ad b 602) CODE_hout_nodem ∨ CodeAt image (ad b 602) CODE_KG_hout_nodem

private def hnmKGBlk : List (BitVec 32) := CODE_KG_hout_nodem.take 10
shrincs_block hnmKGSym := symRun {} hnmKGBlk 0x1000#64 20
private theorem hnmKGIndep : allPcIndep hnmKGBlk = true := rfl
private theorem hnmKGPres : regFilePreserved S2795.Machine.LeafHashSpecs.houtNodeC1Clob hnmKGSym.res.st.regs = true := rfl
private theorem hnmKGMemNil : hnmKGSym.res.st.mem = [] := rfl

theorem houtNodeM_KG_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_KG_hout_nodem) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      SafeSteps image s 11 14 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved S2795.Machine.LeafHashSpecs.houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hnmKGBlk := by
    simpa [hnmKGBlk] using CodeAt.sub hcode 0 10 (by decide)
  have hobl : hnmKGSym.res.obligsSafe s := by
    simp only [Result.obligsSafe, hnmKGSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]; decide
  have hst := symRun_safe_reloc hnmKGSym hnmKGIndep hsub s hpc hobl
  set u := hnmKGSym.res.st.toState s (hnmKGSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu, SymState.toState_pc, hnmKGSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := SafeSteps.of_ret hcode 10 rfl u hupc
  have hregs : RegsPreserved S2795.Machine.LeafHashSpecs.houtNodeC1Clob s u := SymState.regsPreserved hnmKGPres s _
  obtain ⟨hp0, hp1, hp2⟩ := merkleNodeOf_parts ans
  refine ⟨_, SafeSteps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hnmKGSym.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT, hm0, hp0]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnmKGSym.res, RegFile.get,
      E.eval, BinOp.eval, hgp]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 8) >>> 8) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) 135#64) <<< 56)) = _
    rw [hm8, hm16]; exact hp1.symm
  · simp [hu, hnmKGSym.res, RegFile.get, E.eval, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnmKGMemNil s _ a

theorem houtNodeM_any_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodem ∨ CodeAt image base CODE_KG_hout_nodem) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState, ∃ k c : Nat, k ≤ 13 ∧ c ≤ 16 ∧
      SafeSteps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      RegsPreserved S2795.Machine.LeafHashSpecs.houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  rcases hcode with hc | hc
  · obtain ⟨t, hst, rest⟩ := houtNodeM_spec_safe hc s hpc hgp ans hm0 hm8 hm16
    exact ⟨t, 13, 16, le_rfl, le_rfl, hst, rest⟩
  · obtain ⟨t, hst, rest⟩ := houtNodeM_KG_spec hc s hpc hgp ans hm0 hm8 hm16
    exact ⟨t, 11, 14, by decide, by decide, hst, rest⟩

/-! ### The numbers of one call -/

/-- `w d k`: word `k` of row `d`. By heap node: first entry `eb`, lazy buckets `lb`, usable buckets `ub`, match bits with the sibling `bt`, limit `cap`, hash inputs
`inp` of a nonce node. `F`: stack pointer inside `ms_search`; `tb`: table; `hp`: heap; `x2`: second hash word. -/
structure Tab where
  tip0 : Nat
  R : Nat
  few : Bool
  w : Nat → Nat → Word
  eb : Nat → Nat
  lb : Nat → Nat
  ub : Nat → Nat
  bt : Nat → Nat
  cap : Nat → Nat
  F : Nat
  tb : Nat
  hp : Nat
  x2 : Word
  inp : Nat → Node × Node

namespace Tab
variable (T : Tab)
/-- Heap nodes of the tree without the root. -/
def Nd (i : Nat) : Prop := 2 ≤ i ∧ i < 2 * T.tip0
/-- Places for entries. -/
def room (i : Nat) : Nat := if i < T.tip0 then 2 * T.cap i else T.R
/-- Row address. -/
def row (i : Nat) : Nat := T.tb + 64 * i.log2
/-- State of a node. -/
def sa (i : Nat) : Nat := 0x110000 + 32 * i
/-- Header and second word of the calls of a node. -/
def hdJ (i : Nat) : Word := (BitVec.ofNat 64 i <<< 16) + T.w i.log2 6
def hdT (i n : Nat) : Word := T.w i.log2 6 + (BitVec.ofNat 64 n <<< 33) + (if T.few then 0#64 else BitVec.ofNat 64 i <<< 16)
def w1T (i : Nat) : Word := if T.few then T.x2 ||| ((BitVec.ofNat 64 i - BitVec.ofNat 64 T.tip0) <<< 48) else T.x2
end Tab

/-- Memory of node `j`: state, entries, both kinds of buckets. -/
def Own (T : Tab) (j a : Nat) : Prop :=
  (Tab.sa j ≤ a ∧ a < Tab.sa j + 32) ∨
  (T.Nd j ∧ ((T.eb j ≤ a ∧ a < T.eb j + 24 * T.room j) ∨ (T.lb j ≤ a ∧ a < T.lb j + 8 * 2 ^ T.bt j) ∨ (T.ub j ≤ a ∧ a < T.ub j + 8 * 2 ^ T.bt j)))

/-- Hash buffer, and the frame words 112 to 143 that the routines use. -/
def Scr (T : Tab) (a : Nat) : Prop := (0x1000 ≤ a ∧ a < 0x1060) ∨ (T.F + 112 ≤ a ∧ a < T.F + 144)

structure TabOK (T : Tab) : Prop where
  tip0 : 2 ≤ T.tip0 ∧ T.tip0 ≤ 512
  R : 1 ≤ T.R ∧ T.R < 2 ^ 7
  F : T.F % 8 = 0 ∧ 0xe10000 ≤ T.F ∧ T.F + 144 ≤ MEMORY_BYTES
  tb : T.tb % 8 = 0 ∧ T.tb + 640 ≤ MEMORY_BYTES ∧ (T.tb + 640 ≤ 0xe00000 ∨ 0xe10000 ≤ T.tb)
  hp : T.hp % 8 = 0 ∧ T.hp + 128 * T.tip0 ≤ 0x110000
  eb : ∀ i, T.Nd i → T.w i.log2 1 * BitVec.ofNat 64 i + T.w i.log2 0 = BitVec.ofNat 64 (T.eb i) ∧ T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ srTabLo
  cap : ∀ i, T.Nd i → T.w i.log2 2 = BitVec.ofNat 64 (T.cap i) ∧ 1 ≤ T.room i ∧ T.room i < 2 ^ 16
  bt : ∀ i, T.Nd i → T.bt i ≤ 20 ∧ T.bt (i ^^^ 1) = T.bt i ∧ if i < T.tip0 then T.w i.log2 3 = BitVec.ofNat 64 (2 ^ T.bt i - 1) else T.bt i = if T.few then 3 else 0
  sh : ∀ i, T.Nd i → (T.w i.log2 5).toNat < 64
  lb : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 4 = BitVec.ofNat 64 (T.lb i) ∧ T.lb i % 8 = 0 ∧ srTabLo ≤ T.lb i ∧ T.lb i + 8 * 2 ^ T.bt i ≤ srTabHi
  ub : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 7 = BitVec.ofNat 64 (T.ub i) ∧ T.ub i % 8 = 0 ∧ srTabLo ≤ T.ub i ∧ T.ub i + 8 * 2 ^ T.bt i ≤ srTabHi
  /-- No address belongs to two nodes. The two bucket tables of a node are apart below depth 1 (nodes 2 and 3 use one table for both). -/
  sep : ∀ i j a, 1 ≤ i → i < 2 * T.tip0 → 1 ≤ j → j < 2 * T.tip0 → Own T i a → Own T j a → i = j
  lu : ∀ i, T.Nd i → 4 ≤ i → T.lb i + 8 * 2 ^ T.bt i ≤ T.ub i ∨ T.ub i + 8 * 2 ^ T.bt i ≤ T.lb i
  /-- The table is not in the memory of the search. -/
  tbo : ∀ a, T.tb ≤ a → a < T.tb + 640 → ¬ Scr T a ∧ (a < 0x110000 ∨ srTabHi ≤ a)
  hpo : 0x1060 ≤ T.hp

/-- What stays the same in every part: registers, the table, the inputs of the nonce nodes. -/
structure Env (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  gp : s.getReg .x3 = 0x1000#64
  s2 : s.getReg .x18 = T.x2
  s3 : s.getReg .x19 = BitVec.ofNat 64 T.hp
  s4 : s.getReg .x20 = BitVec.ofNat 64 T.tip0
  s5 : s.getReg .x21 = BitVec.ofNat 64 T.R
  s6 : s.getReg .x22 = BitVec.ofNat 64 0x110000
  s7 : s.getReg .x23 = if T.few then 7#64 else 0#64
  tab : ∀ d < 10, ∀ k < 8, s.getMem (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) = T.w d k
  inp : ∀ i, T.tip0 ≤ i → i < 2 * T.tip0 → NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i)) (T.inp i).1 ∧ NodeAt s (BitVec.ofNat 64 (T.hp + 64 * i + 32)) (T.inp i).2

/-- The program is at node `i`: s0 and s1. -/
def AtN (T : Tab) (s : MachineState) (i : Nat) : Prop := s.getReg .x8 = BitVec.ofNat 64 i ∧ s.getReg .x9 = BitVec.ofNat 64 (T.row i)
/-- Also s8 and s9. -/
def AtS (T : Tab) (s : MachineState) (i n : Nat) : Prop := AtN T s i ∧ s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) ∧ s.getReg .x25 = BitVec.ofNat 64 n

/-- The query `q` has header `hd` and second word `w1`. -/
def IsAsk (q : Node → Node → Query) (hd w1 : Word) : Prop :=
  ∃ kind layer w i1 i2 st, hd = packHdr0 0 kind layer i1 i2 st 0 ∧ w1 = BitVec.ofNat 64 w ∧ ∀ a b, q a b = wireCircuit 1 le_rfl kind layer w i1 i2 st [a, b]

/-- Tree `t` sits at heap node `i`, with height `k` and index `x` in the hash calls. -/
def Fits (T : Tab) (c : Ctx) : Tr → Nat → Nat → Nat → Prop
  | .tip r, i, k, x => T.tip0 ≤ i ∧ i < 2 * T.tip0 ∧ r = T.R ∧ c.lv k x = T.inp i ∧ ∀ n < T.R, IsAsk (c.ask k x n) (T.hdT i n) (T.w1T i)
  | .join b n l r, i, k, x => 1 ≤ i ∧ i < T.tip0 ∧ (i ≠ 1 → n = T.cap i ∧ IsAsk (c.ask k x 0) (T.hdJ i) T.x2) ∧ T.bt (2 * i) = b ∧ l.cap = r.cap ∧
      Fits T c l (2 * i) (k - 1) (2 * x) ∧ Fits T c r (2 * i + 1) (k - 1) (2 * x + 1)

/-! ### Entries, chains, buckets -/

/-- A value below `2 ^ 128` at `a`. -/
def Val (s : MachineState) (a : Nat) (v : Node) : Prop := s.getMem (BitVec.ofNat 64 a) = nodeLo0 v ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 v ∧ nodeHiBit v = 0
/-- Last word of entry `j`. -/
def lw (s : MachineState) (eb j : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))).toNat
/-- Its 16-bit field at bit `f`: 32 is `nx`, 48 is `us`. -/
def fld (f : Nat) (s : MachineState) (eb j : Nat) : Nat := lw s eb j / 2 ^ f % 2 ^ 16
def EntAt (s : MachineState) (eb j : Nat) (e : PEnt) : Prop := Val s (eb + 24 * j) e.v ∧ lw s eb j % 2 ^ 32 = e.li + 2 ^ 16 * e.ri ∧ e.li < 2 ^ 16 ∧ e.ri < 2 ^ 16
def EntsAt (s : MachineState) (eb : Nat) (es : List PEnt) : Prop := ∀ j < es.length, EntAt s eb j (es.getD j default)

/-- First index + 1, or 0. -/
def hd1 : List Nat → Nat
  | [] => 0
  | j :: _ => j + 1
def Chain (f : Nat) (s : MachineState) (eb : Nat) : List Nat → Prop
  | [] => True
  | j :: l => fld f s eb j = hd1 l ∧ Chain f s eb l
def Bkt (f : Nat) (s : MachineState) (a eb : Nat) (l : List Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 (hd1 l + 2 ^ 32 * hd1 l.reverse) ∧ Chain f s eb l
/-- The entries of `L` with bucket number `x`. -/
def inB (b : Nat) (es : List PEnt) (L : List Nat) (x : Nat) : List Nat := L.filter fun j => (es.getD j default).v.toNat % 2 ^ b == x
def Bkts (f : Nat) (s : MachineState) (a eb b : Nat) (es : List PEnt) (L : List Nat) : Prop := ∀ x < 2 ^ b, Bkt f s (a + 8 * x) eb (inB b es L x)

/-- Some other entry has the value of entry `j`. -/
def Twin (es : List PEnt) (j : Nat) : Prop := 1 < (es.map PEnt.v).count (es.getD j default).v

/-! ### The memory of a node -/

/-- Node `i` in and after the lazy phase; `rd` entries are linked. `us` is 0, or 1 at a twin (`ms_twins` in `m1_row`). -/
structure NodeL (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  us : ∀ j < es.length, fld 48 s (T.eb i) j = 0 ∨ fld 48 s (T.eb i) j = 1 ∧ Twin es j
  bk : Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

/-- The pairs `q` wait at node `i` after `st` half-steps: last read entry, then the partners in the list of the sibling. -/
def WaitAt (T : Tab) (s : MachineState) (i st : Nat) (q : List (Nat × Nat)) : Prop :=
  ∃ e ps, q = ps.map (fun j => if st % 2 = 1 then (e, j) else (j, e)) ∧ s.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 e ∧
    s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 ps) ∧ Chain 32 s (T.eb (2 * i + st % 2)) ps

/-- `rd` is for the parent of `i`. The root has no entries of its own: `NodeL` only below it. -/
def LazyAt (T : Tab) (s : MachineState) : Tr → Nat → Nat → PSt → Prop
  | .tip r, i, rd, .tip es => NodeL T s i rd es ∧ es.length ≤ r ∧ ∀ e ∈ es, e.li = 0 ∧ e.ri = 0
  | .join _ _ tl tr, i, rd, .join es l r st q => (i ≠ 1 → NodeL T s i rd es) ∧
      s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st ∧ WaitAt T s i st q ∧
      (∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length) ∧ (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧
      LazyAt T s tl (2 * i) (min ((st + 1) / 2) l.es.length) l ∧ LazyAt T s tr (2 * i + 1) (min (st / 2) r.es.length) r
  | _, _, _, _ => False

/-- Lazy phase only: every entry has been read, and no list is above its limit. -/
def Even : Tr → PSt → Prop
  | .tip r, .tip es => es.length ≤ r
  | .join _ n tl tr, .join es l r st _ => es.length ≤ n ∧ l.es.length = (st + 1) / 2 ∧ r.es.length = st / 2 ∧ Even tl l ∧ Even tr r
  | _, _ => False

/-- Node `i` after the second phase: entries, length `nF` of the complete list, and the usable entries `us` in the usable buckets. -/
structure DoneAt (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  full : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF
  room : es.length ≤ T.room i
  le : nF ≤ es.length
  ents : EntsAt s (T.eb i) es
  lt : ∀ j ∈ us, j < es.length
  bk : Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us

/-! ### What a part may change -/

/-- `j` is in the subtree of `i`. -/
def Sub (i j : Nat) : Prop := ∃ k, j / 2 ^ k = i
/-- Only scratch memory and the memory of nodes in `S` changed. -/
def Chg (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a → (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ Own T j a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-! ### Simulation with a budget -/

/-- At most `K` steps; the postcondition gets the own cycles `k` that were used (also a bound for the steps), and the blocks. -/
def Amt (image : Image) (s : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat) (Q : MachineState → α → Nat → Nat → Prop) : Prop :=
  SafeSimRun image s i K fun t a c => ∃ k ≤ K, c.steps ≤ k ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + k ∧ Q t a k c.blocks

variable {image : Image} {α β : Type} {s t : MachineState}

theorem Amt.mono {i : OracleComp HashSpec α} {K K' : Nat} {Q Q' : MachineState → α → Nat → Nat → Prop} (h : Amt image s i K Q) (hK : K ≤ K')
    (hQ : ∀ t a k n, k ≤ K → Q t a k n → Q' t a k n) : Amt image s i K' Q' :=
  SafeSimRun.conseq h hK fun t a _ ⟨k, h0, h1, h2, h3⟩ _ => ⟨k, h0.trans hK, h1, h2, hQ t a k _ h0 h3⟩

theorem Amt.pure {a : α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} (h : Q s a 0 0) : Amt image s (pure a) K Q :=
  (SafeSimRun.of_steps_val a (SafeSteps.refl s)).conseq (Nat.zero_le K) fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨0, Nat.zero_le _, le_rfl, by simp, h⟩

theorem Amt.steps {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} (hs : SafeSteps image s n cyc t) (h1 : n ≤ k1)
    (h2 : cyc ≤ k1) (h : Amt image t i K fun u a k m => Q u a (k1 + k) m) : Amt image s i (k1 + K) Q :=
  (SafeSimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨k, h3, h4, h5, hq⟩, _, hc⟩ _ => by
    subst hc; exact ⟨k1 + k, by omega, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega, by simpa [ExecCost.add] using hq⟩

/-- The second part may use all that the first part left of `M`. -/
theorem Amt.bind {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K M : Nat} {P : MachineState → α → Nat → Nat → Prop}
    {Q : MachineState → β → Nat → Nat → Prop} (h : Amt image s i K P) (hK : K ≤ M)
    (h' : ∀ t a k m, k ≤ K → P t a k m → Amt image t (j a) (M - k) fun u b k' m' => Q u b (k + k') (m + m')) : Amt image s (i >>= j) M Q := by
  have hb := SafeSimRun0.bind_var (m₂ := fun _ _ c₁ => M - c₁.steps)
    (P₂ := fun _ a c₁ u b c₂ =>
      (∃ k k', k ≤ K ∧ c₁.steps ≤ k ∧ c₁.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c₁.blocks + k ∧
        k' ≤ M - k ∧ c₂.steps ≤ k' ∧ c₂.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c₂.blocks + k' ∧
        Q u b (k + k') (c₁.blocks + c₂.blocks)) ∧ Out (j a) b)
    h hK (fun _ _ c₁ ⟨⟨k, k0, k1, _, _⟩, _⟩ _ => by omega)
      (fun t a c₁ ⟨⟨k, k0, k1, k2, hp⟩, _⟩ _ =>
       (h' t a k c₁.blocks k0 hp).conseq (by omega)
         (fun u b c₂ ⟨k', l0, l1, l2, hq⟩ _ => ⟨k, k', k0, k1, k2, l0, l1, l2, hq⟩))
  refine hb.conseq le_rfl ?_
  rintro u b c ⟨t, a, c₁, c₂, ⟨_, o₁⟩, _, ⟨⟨k, k', k0, k1, k2, l0, l1, l2, hq⟩, o₂⟩, _, rfl⟩ _
  exact ⟨⟨k + k', by omega, by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, Nat.mul_add]; omega, by simpa [ExecCost.add] using hq⟩, o₁.bind o₂⟩

/-- Back to the form of the other routines. -/
theorem Amt.run {i : OracleComp HashSpec α} {K B : Nat} {Q : MachineState → α → Nat → Nat → Prop} (h : Amt image s i K Q) (hB : ∀ t a k m, Q t a k m → m ≤ B) :
    SafeSimRun image s i K fun t a c => (∃ k m, k ≤ K ∧ Q t a k m) ∧ S2795.Machine.Specs.Cost c K B :=
  SafeSimRun.conseq h le_rfl fun t a c ⟨k, h0, _, h2, h3⟩ _ => ⟨⟨k, _, h0, h3⟩, by omega, hB _ _ _ _ h3⟩

/-! ### Subword unsigned loads from 8-byte aligned dwords (`lwu` / `lhu`) -/

theorem ok_to_av4 {a : Word} (h : safeAccessValid a 8 = true) : safeAccessValid a 4 = true := by
  have hav := safeAccessValid_accessValid h
  have hsw := safeAccessValid_safeWord h
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at hav
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact safeAccessValid_of_nat a 4 (by omega) (by omega) hsw

theorem ok_to_av2_add {a : Word} (h : safeAccessValid a 8 = true) {d : Nat} (hd : d = 2 ∨ d = 4 ∨ d = 6) :
    safeAccessValid (a + BitVec.ofNat 64 d) 2 = true := by
  have hav := safeAccessValid_accessValid h
  have hsw := safeAccessValid_safeWord h
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at hav
  unfold SafeWord VM_LO VM_HI at hsw
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha : (a + BitVec.ofNat 64 d).toNat = a.toNat + d := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  exact safeAccessValid_of_nat _ 2 (by rw [ha]; omega) (by rw [ha]; omega)
    (by unfold SafeWord VM_LO VM_HI; rw [ha]; rcases hsw with hsw | hsw; exact Or.inl (by omega); exact Or.inr (by omega))

private theorem and7_toNat (x : Word) : (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 3 - 1) = x.toNat % 2 ^ 3
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem lwu_aligned_eq (s : MachineState) {a : Word} (hal : a.toNat % 8 = 0) :
    (s.getWord32 a).zeroExtend 64 = (s.getMem a <<< 32) >>> 32 := by
  have halign : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
  unfold MachineState.getWord32 byteOffset
  rw [halign, and7_toNat, show a.toNat % 8 / 4 = 0 by omega]
  unfold extractWord32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := (s.getMem a).isLt
  omega

theorem lhu_aligned_add2 (s : MachineState) {a : Word} (hal : a.toNat % 8 = 0) (hlt : a.toNat + 8 ≤ 2 ^ 64) :
    (s.getHalfword (a + 2#64)).zeroExtend 64 = (s.getMem a <<< 32) >>> 48 := by
  have hat : (a + 2#64).toNat = a.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
  have halign : alignToDword (a + 2#64) = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hat]; omega
  unfold MachineState.getHalfword byteOffset
  rw [halign, and7_toNat, hat, show (a.toNat + 2) % 8 / 2 = 1 by omega]
  unfold extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := (s.getMem a).isLt
  omega

theorem lhu_aligned_add4 (s : MachineState) {a : Word} (hal : a.toNat % 8 = 0) (hlt : a.toNat + 8 ≤ 2 ^ 64) :
    (s.getHalfword (a + 4#64)).zeroExtend 64 = (s.getMem a <<< 16) >>> 48 := by
  have hat : (a + 4#64).toNat = a.toNat + 4 := by rw [BitVec.toNat_add]; simp; omega
  have halign : alignToDword (a + 4#64) = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hat]; omega
  unfold MachineState.getHalfword byteOffset
  rw [halign, and7_toNat, hat, show (a.toNat + 4) % 8 / 2 = 2 by omega]
  unfold extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := (s.getMem a).isLt
  omega

theorem lhu_aligned_add6 (s : MachineState) {a : Word} (hal : a.toNat % 8 = 0) (hlt : a.toNat + 8 ≤ 2 ^ 64) :
    (s.getHalfword (a + 6#64)).zeroExtend 64 = s.getMem a >>> 48 := by
  have hat : (a + 6#64).toNat = a.toNat + 6 := by rw [BitVec.toNat_add]; simp; omega
  have halign : alignToDword (a + 6#64) = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hat]; omega
  unfold MachineState.getHalfword byteOffset
  rw [halign, and7_toNat, hat, show (a.toNat + 6) % 8 / 2 = 3 by omega]
  unfold extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hx := (s.getMem a).isLt
  omega

theorem ok_to_av2 {a : Word} (h : safeAccessValid a 8 = true) : safeAccessValid a 2 = true := by
  have hav := safeAccessValid_accessValid h
  have hsw := safeAccessValid_safeWord h
  have h1 : a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ MEMORY_BYTES := by
    unfold accessValid rangeValid at hav; simp [Bool.and_eq_true] at hav; omega
  exact safeAccessValid_of_nat a 2 (by omega) (by omega) hsw

theorem ok_align8 {a : Word} (h : safeAccessValid a 8 = true) : a.toNat % 8 = 0 := by
  have hav := safeAccessValid_accessValid h
  simp only [accessValid, Bool.and_eq_true, decide_eq_true_eq] at hav; exact hav.2

theorem ok_sub16_align8 {a : Word} (h : safeAccessValid (a + 16#64) 8 = true) : a.toNat % 8 = 0 := by
  have h1 := ok_align8 h
  rw [BitVec.toNat_add] at h1
  have h16 : (16#64 : Word).toNat = 16 := rfl
  omega

theorem ok_add22_av2 {a : Word} (h : safeAccessValid (a + 16#64) 8 = true) : safeAccessValid (a + 22#64) 2 = true := by
  rw [show a + 22#64 = (a + 16#64) + 6#64 by rw [BitVec.add_assoc]; rfl]
  exact ok_to_av2_add h (Or.inr (Or.inr rfl))

theorem unop_hu0_eq (w : Word) : (UnOp.ld .hu 0).eval w = (w <<< 48) >>> 48 := by
  unfold UnOp.eval LoadKind.fromWord extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := w.isLt; omega

theorem unop_hu2_eq (w : Word) : (UnOp.ld .hu 2).eval w = (w <<< 32) >>> 48 := by
  unfold UnOp.eval LoadKind.fromWord extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := w.isLt; omega

theorem unop_hu4_eq (w : Word) : (UnOp.ld .hu 4).eval w = (w <<< 16) >>> 48 := by
  unfold UnOp.eval LoadKind.fromWord extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := w.isLt; omega

theorem unop_hu6_eq (w : Word) : (UnOp.ld .hu 6).eval w = w >>> 48 := by
  unfold UnOp.eval LoadKind.fromWord extractHalfword
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hx := w.isLt; omega

theorem unop_wu0_eq (w : Word) : (UnOp.ld .wu 0).eval w = (w <<< 32) >>> 32 := by
  unfold UnOp.eval LoadKind.fromWord extractWord32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := w.isLt; omega

end ShrincsGolfCandidate.S2769.Machine.Sr
