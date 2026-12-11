import ShrincsGolfCandidate.Match.Machine.SrBatchNode

/-!
# Tree search: what the second phase needs from `ms_link` and `ms_read`

`LinkSpec` and `ReadSpec` (SrCall) do not cover two states of the second phase:
* a left node links its usable entries with mask 0 (`m2_mask`), so `LinkSpecB` has the number of bits `β` as a parameter. `LinkSpec` is the case `β = T.bt i`;
* `ms_read` works on children that are done: their `us` fields are the chains of usable entries, not 0 or a twin mark as `NodeL` says. `ReadSpecB` has `NodeK`, which is `NodeL`
  without `us`, and keeps the `us` fields.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs

theorem NodeL.k {T : Tab} {s : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeL T s i rd es) : NodeK T s i rd es := ⟨h.cnt, h.room, h.le, h.ents, h.nx, h.bk⟩
theorem NodeD.k {T : Tab} {s : MachineState} {i rd nF : Nat} {es : List PEnt} {us : List Nat} (h : NodeD T s i rd es nF us) (hi : 4 ≤ i) : NodeK T s i rd es :=
  ⟨h.cnt, h.room, h.rdl.trans h.le, h.ents, h.nx hi, h.bk hi⟩

variable (image : Image) (b : Word) (T : Tab)

/-- **`ms_link`** with `β` bits. -/
def LinkSpecB : Prop := ∀ (s : MachineState) (i j f B β : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 408 → Env T s → T.Nd i → AtN T s i → β ≤ T.bt i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.w i.log2 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.w i.log2 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) β es L →
  ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ β)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)]

/-- **`ms_read`** for children in any phase. -/
def ReadSpecB : Prop := ∀ (s : MachineState) (i c d st j rd n : Nat) (es es' : List PEnt), s.pc = ad b 556 → Env T s → 1 ≤ i → i < T.tip0 → c = 2 * i + st % 2 → d = 2 * i + (st + 1) % 2 →
  AtN T s c → s.getReg .x10 = BitVec.ofNat 64 j → s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
  NodeK T s c j es → j < es.length → NodeK T s d rd es' →
  ∃ t, Run image s t 68 ∧ AtS T t i n ∧ NodeK T t c (j + 1) es ∧ SameF 48 s t (T.eb c) es.length ∧ NodeK T t d rd es' ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n ∧
    t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
    WaitAt T t i (st + 1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
    Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
      [(T.F + 112, T.F + 120), (T.F + 136, T.F + 144), (T.eb c, T.eb c + 24 * es.length), (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa i + 8, Tab.sa i + 32)]

end ShrincsGolfCandidate.S2769.Machine.Sr
