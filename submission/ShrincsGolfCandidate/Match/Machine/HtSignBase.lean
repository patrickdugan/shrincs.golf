import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.HtSignNum

/-! # Code blocks of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Blocks of `ht_sign` at their place in the sign program -/

/-- Instruction index in R3 `CODE_ht_sign`. -/
def hsIdx (i : Nat) : Nat :=
  if i < 59 then i
  else if i < 86 then i - 12
  else if i < 125 then i - 26
  else i - 36

/-- Address of instruction `i` of `ht_sign`. -/
abbrev hsP (i : Nat) : Word := SG_PC_ht_sign + BitVec.ofNat 64 (4 * hsIdx i)
abbrev hsC (i n : Nat) : List (BitVec 32) := (CODE_ht_sign.drop (hsIdx i)).take n

theorem hs_steps (i n : Nat) {r : Result} (h : symRun {} (hsC i n) (hsP i) 60 = some r) (hin : hsIdx i + n ≤ CODE_ht_sign.length) (s : MachineState)
    (hpc : s.pc = hsP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_sign (hsIdx i) n hin) s hpc ho

end ShrincsGolfCandidate.S2769.Machine.HtS
