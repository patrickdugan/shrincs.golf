import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.WotsDpUnrank

/-! # Lane W: counting tables and word decoding (sign and verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `build_dp0_only` with 11 rows, for the table of layer `l` (even layers: w = 54, odd layers: w = 43). -/
theorem buildDp_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ 23100 ∧ cyc ≤ 23100 ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, dp, _⟩ := WDp.build_run hc s hpc l hl hz ha0 ha1 ha2 ha3 23100 (by interval_cases l <;> decide)
  ⟨t, k, cyc, hk, hcyc, st, rt, dp⟩

/-- The same with the bound of one layer: the odd layers (w = 43, sum 400) take at most 19,300 steps, the even ones 23,100. -/
theorem buildDp_specD {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (D : Nat) (hD : WDp.rowsCost (htW l) (htV l) 11 0 + 50 ≤ D)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, dp, _⟩ := WDp.build_run hc s hpc l hl hz ha0 ha1 ha2 ha3 D hD
  ⟨t, k, cyc, hk, hcyc, st, rt, dp⟩

/-- `build_dp0_only` never writes `a1`: the row count is still in it on return. -/
theorem buildDp_spec11 {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ 23100 ∧ cyc ≤ 23100 ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 :=
  WDp.build_run hc s hpc l hl hz ha0 ha1 ha2 ha3 23100 (by interval_cases l <;> decide)

/-- A table for larger sums serves smaller ones: layers 0 and 2 (sum 444) share one table. -/
theorem dpInMem_mono {s : MachineState} {b w V V' : Nat} (h : DpInMem s b w V) (hV : V' ≤ V) : DpInMem s b w V' :=
  fun k hk x hx => h k hk x (hx.trans hV)

/-- `unrank_wots` (with `unrank_half` and `divmod_128_64`): the word of number `rk`. -/
theorem unrankWots_spec {image : Image} {b : Word} (hW : WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ 12050 ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) :=
  WDp.unrank_run hW s hpc hgp l rk m hl hrk hm hm8 hmlo hmhi hdp hsp ha0 ha1 ha2

end ShrincsGolfCandidate.S2769.Machine
