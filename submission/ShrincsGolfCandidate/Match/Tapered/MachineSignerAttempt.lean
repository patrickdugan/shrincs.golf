import ShrincsGolfCandidate.Match.Tapered.MachineSignerRing
import ShrincsGolfCandidate.Match.Tapered.MachineSignerJoin

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The three compiled copies of the offer test.  The second starts
644 bytes after the first. The third shares its arithmetic but uses
different registers for the surrounding batch loop. -/
inductive Site where | lead | drain | late
  deriving DecidableEq

def Site.pc (j : Site) (lead late : ℕ) : Word :=
  match j with
  | .lead => addr lead
  | .drain => addr (lead + 0x284)
  | .late => addr late

def Site.fp (j : Site) : Word := if j = .late then 16768864 else 16769088
def Site.sp (j : Site) : Word := if j = .late then 16768640 else 16768864

def modified : List Reg := [.x1,.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure Test (s t : MachineState) (cost : ℕ) : Prop where
  run : ∃ n m, Steps signImage s n m t ∧ n ≤ cost ∧ m ≤ cost
  regs : RegsPreserved modified s t
  mem : t.mem = s.mem

variable {j : Site} {s t u v : MachineState} {d e k l : ℕ} {x : Answer}

theorem Test.trans (a : Test s t d) (b : Test t u e) : Test s u (d+e) := by
  obtain ⟨_,_,p,h,g⟩ := a.run
  obtain ⟨_,_,q,h',g'⟩ := b.run
  exact ⟨⟨_,_,p.trans q,Nat.add_le_add h h',Nat.add_le_add g g'⟩,
    a.regs.trans b.regs (fun _ => id) (fun _ => id),b.mem.trans a.mem⟩

theorem Test.bound (a : Test s t d) (h : d ≤ k) : Test s t k := by
  obtain ⟨_,_,p,h',g⟩ := a.run
  exact ⟨⟨_,_,p,h'.trans h,g.trans h⟩,a.regs,a.mem⟩


def triTopACode : List (BitVec 32) := [
  0xf7843503#32, 0xf8843583#32, 0x00569613#32, 0x40e60633#32,
  0x00c98633#32, 0x01063803#32, 0xf8043783#32, 0x0165f8b3#32,
  0x01089c63#32]
shrincs_block triTopARun := symRun {noAlias := true} triTopACode 0x2820#64 9
theorem triTopA_at : CodeAt signImage 0x2820#64 triTopACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triTopBCode : List (BitVec 32) := [
  0xf7843503#32, 0xf8843583#32, 0x00569613#32, 0x40e60633#32,
  0x00c98633#32, 0x01063803#32, 0xf8043783#32, 0x0165f8b3#32,
  0x01089c63#32]
shrincs_block triTopBRun := symRun {noAlias := true} triTopBCode 0x2aa4#64 9
theorem triTopB_at : CodeAt signImage 0x2aa4#64 triTopBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triTopCCode : List (BitVec 32) := [
  0xf7843503#32, 0xf8843583#32, 0x00569613#32, 0x40e60633#32,
  0x00fff7b7#32, 0x30078793#32, 0x00c78633#32, 0x01063803#32,
  0xf8043783#32, 0x03059593#32, 0x0305d893#32, 0x01089c63#32]
shrincs_block triTopCRun := symRun {noAlias := true} triTopCCode 0x45dc#64 12
theorem triTopC_at : CodeAt signImage 0x45dc#64 triTopCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triTop (j : Site) : Result :=
  match j with
  | .lead => triTopARun.res
  | .drain => triTopBRun.res
  | .late => triTopCRun.res

theorem triTop_test (pc : s.pc = j.pc 0x2820 0x45dc)
    (ob : (triTop j).obligs s)
    : Test s ((triTop j).toState s) 12 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound triTopARun triTopA_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triTopBRun triTopB_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triTopCRun triTopC_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def triMidACode : List (BitVec 32) := [
  0x00863803#32, 0x01078c63#32]
shrincs_block triMidARun := symRun {noAlias := true} triMidACode 0x2844#64 2
theorem triMidA_at : CodeAt signImage 0x2844#64 triMidACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triMidBCode : List (BitVec 32) := [
  0x00863803#32, 0x01078c63#32]
shrincs_block triMidBRun := symRun {noAlias := true} triMidBCode 0x2ac8#64 2
theorem triMidB_at : CodeAt signImage 0x2ac8#64 triMidBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triMidCCode : List (BitVec 32) := [
  0x00863803#32, 0x01078c63#32]
shrincs_block triMidCRun := symRun {noAlias := true} triMidCCode 0x460c#64 2
theorem triMidC_at : CodeAt signImage 0x460c#64 triMidCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triMid (j : Site) : Result :=
  match j with
  | .lead => triMidARun.res
  | .drain => triMidBRun.res
  | .late => triMidCRun.res

theorem triMid_test (pc : s.pc = j.pc 0x2844 0x460c)
    (ob : (triMid j).obligs s)
    : Test s ((triMid j).toState s) 2 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound triMidARun triMidA_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triMidBRun triMidB_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triMidCRun triMidC_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def triLtACode : List (BitVec 32) := [
  0x0107b633#32, 0x0a060e63#32]
shrincs_block triLtARun := symRun {noAlias := true} triLtACode 0x284c#64 2
theorem triLtA_at : CodeAt signImage 0x284c#64 triLtACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triLtBCode : List (BitVec 32) := [
  0x0107b633#32, 0x0a060e63#32]
shrincs_block triLtBRun := symRun {noAlias := true} triLtBCode 0x2ad0#64 2
theorem triLtB_at : CodeAt signImage 0x2ad0#64 triLtBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triLtCCode : List (BitVec 32) := [
  0x0107b633#32, 0x0a060c63#32]
shrincs_block triLtCRun := symRun {noAlias := true} triLtCCode 0x4614#64 2
theorem triLtC_at : CodeAt signImage 0x4614#64 triLtCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triLt (j : Site) : Result :=
  match j with
  | .lead => triLtARun.res
  | .drain => triLtBRun.res
  | .late => triLtCRun.res

theorem triLt_test (pc : s.pc = j.pc 0x284c 0x4614)
    : Test s ((triLt j).toState s) 2 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound triLtARun triLtA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triLtBRun triLtB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triLtCRun triLtC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def triOkACode : List (BitVec 32) := [
  0x0180006f#32]
shrincs_block triOkARun := symRun {noAlias := true} triOkACode 0x2854#64 1
theorem triOkA_at : CodeAt signImage 0x2854#64 triOkACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triOkBCode : List (BitVec 32) := [
  0x0180006f#32]
shrincs_block triOkBRun := symRun {noAlias := true} triOkBCode 0x2ad8#64 1
theorem triOkB_at : CodeAt signImage 0x2ad8#64 triOkBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triOkCCode : List (BitVec 32) := [
  0x0180006f#32]
shrincs_block triOkCRun := symRun {noAlias := true} triOkCCode 0x461c#64 1
theorem triOkC_at : CodeAt signImage 0x461c#64 triOkCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triOk (j : Site) : Result :=
  match j with
  | .lead => triOkARun.res
  | .drain => triOkBRun.res
  | .late => triOkCRun.res

theorem triOk_test (pc : s.pc = j.pc 0x2854 0x461c)
    : Test s ((triOk j).toState s) 1 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound triOkARun triOkA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triOkBRun triOkB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triOkCRun triOkC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def triHiACode : List (BitVec 32) := [
  0x0108ea63#32]
shrincs_block triHiARun := symRun {noAlias := true} triHiACode 0x2858#64 1
theorem triHiA_at : CodeAt signImage 0x2858#64 triHiACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triHiBCode : List (BitVec 32) := [
  0x0108ea63#32]
shrincs_block triHiBRun := symRun {noAlias := true} triHiBCode 0x2adc#64 1
theorem triHiB_at : CodeAt signImage 0x2adc#64 triHiBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triHiCCode : List (BitVec 32) := [
  0x0108ea63#32]
shrincs_block triHiCRun := symRun {noAlias := true} triHiCCode 0x4620#64 1
theorem triHiC_at : CodeAt signImage 0x4620#64 triHiCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triHi (j : Site) : Result :=
  match j with
  | .lead => triHiARun.res
  | .drain => triHiBRun.res
  | .late => triHiCRun.res

theorem triHi_test (pc : s.pc = j.pc 0x2858 0x4620)
    : Test s ((triHi j).toState s) 1 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound triHiARun triHiA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triHiBRun triHiB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triHiCRun triHiC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def triNoACode : List (BitVec 32) := [
  0x0b00006f#32]
shrincs_block triNoARun := symRun {noAlias := true} triNoACode 0x285c#64 1
theorem triNoA_at : CodeAt signImage 0x285c#64 triNoACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triNoBCode : List (BitVec 32) := [
  0x0b00006f#32]
shrincs_block triNoBRun := symRun {noAlias := true} triNoBCode 0x2ae0#64 1
theorem triNoB_at : CodeAt signImage 0x2ae0#64 triNoBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triNoCCode : List (BitVec 32) := [
  0x0ac0006f#32]
shrincs_block triNoCRun := symRun {noAlias := true} triNoCCode 0x4624#64 1
theorem triNoC_at : CodeAt signImage 0x4624#64 triNoCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triNo (j : Site) : Result :=
  match j with
  | .lead => triNoARun.res
  | .drain => triNoBRun.res
  | .late => triNoCRun.res

theorem triNo_test (pc : s.pc = j.pc 0x285c 0x4624)
    : Test s ((triNo j).toState s) 1 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound triNoARun triNoA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triNoBRun triNoB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triNoCRun triNoC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def triLoACode : List (BitVec 32) := [
  0x00063603#32, 0x00c53633#32, 0x0a060263#32]
shrincs_block triLoARun := symRun {noAlias := true} triLoACode 0x2860#64 3
theorem triLoA_at : CodeAt signImage 0x2860#64 triLoACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triLoBCode : List (BitVec 32) := [
  0x00063603#32, 0x00c53633#32, 0x0a060263#32]
shrincs_block triLoBRun := symRun {noAlias := true} triLoBCode 0x2ae4#64 3
theorem triLoB_at : CodeAt signImage 0x2ae4#64 triLoBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triLoCCode : List (BitVec 32) := [
  0x00063603#32, 0x00c53633#32, 0x0a060063#32]
shrincs_block triLoCRun := symRun {noAlias := true} triLoCCode 0x4628#64 3
theorem triLoC_at : CodeAt signImage 0x4628#64 triLoCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def triLo (j : Site) : Result :=
  match j with
  | .lead => triLoARun.res
  | .drain => triLoBRun.res
  | .late => triLoCRun.res

theorem triLo_test (pc : s.pc = j.pc 0x2860 0x4628)
    (ob : (triLo j).obligs s)
    : Test s ((triLo j).toState s) 3 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound triLoARun triLoA_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triLoBRun triLoB_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound triLoCRun triLoC_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def estSubACode : List (BitVec 32) := [
  0x0107d613#32, 0x03059593#32, 0x00c5e833#32, 0x00fff5b7#32,
  0x0f858593#32, 0x00e585b3#32, 0x0005b883#32, 0x00469593#32,
  0x00fff637#32, 0x36060613#32, 0x00b605b3#32, 0x0085b603#32,
  0x0005b583#32, 0x0308b833#32, 0x01085813#32, 0x02c808b3#32,
  0x02b832b3#32, 0x011288b3#32, 0x02b802b3#32, 0x411787b3#32,
  0x005538b3#32, 0x411787b3#32, 0x40550533#32, 0x00c78663#32]
shrincs_block estSubARun := symRun {noAlias := true} estSubACode 0x286c#64 24
theorem estSubA_at : CodeAt signImage 0x286c#64 estSubACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def estSubBCode : List (BitVec 32) := [
  0x0107d613#32, 0x03059593#32, 0x00c5e833#32, 0x00fff5b7#32,
  0x0f858593#32, 0x00e585b3#32, 0x0005b883#32, 0x00469593#32,
  0x00fff637#32, 0x36060613#32, 0x00b605b3#32, 0x0085b603#32,
  0x0005b583#32, 0x0308b833#32, 0x01085813#32, 0x02c808b3#32,
  0x02b832b3#32, 0x011288b3#32, 0x02b802b3#32, 0x411787b3#32,
  0x005538b3#32, 0x411787b3#32, 0x40550533#32, 0x00c78663#32]
shrincs_block estSubBRun := symRun {noAlias := true} estSubBCode 0x2af0#64 24
theorem estSubB_at : CodeAt signImage 0x2af0#64 estSubBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def estSubCCode : List (BitVec 32) := [
  0x0107d613#32, 0x00c5e833#32, 0x00fff5b7#32, 0x0f858593#32,
  0x00e585b3#32, 0x0005b883#32, 0x00469593#32, 0x00fff637#32,
  0x36060613#32, 0x00b605b3#32, 0x0085b603#32, 0x0005b583#32,
  0x0308b833#32, 0x01085813#32, 0x02c808b3#32, 0x02b832b3#32,
  0x011288b3#32, 0x02b802b3#32, 0x411787b3#32, 0x005538b3#32,
  0x411787b3#32, 0x40550533#32, 0x00c78663#32]
shrincs_block estSubCRun := symRun {noAlias := true} estSubCCode 0x4634#64 23
theorem estSubC_at : CodeAt signImage 0x4634#64 estSubCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def estSub (j : Site) : Result :=
  match j with
  | .lead => estSubARun.res
  | .drain => estSubBRun.res
  | .late => estSubCRun.res

theorem estSub_test (pc : s.pc = j.pc 0x286c 0x4634)
    (ob : (estSub j).obligs s)
    : Test s ((estSub j).toState s) 42 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound estSubARun estSubA_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound estSubBRun estSubB_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound estSubCRun estSubC_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def cmpHiACode : List (BitVec 32) := [
  0x00c7b8b3#32, 0x0080006f#32]
shrincs_block cmpHiARun := symRun {noAlias := true} cmpHiACode 0x28cc#64 2
theorem cmpHiA_at : CodeAt signImage 0x28cc#64 cmpHiACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def cmpHiBCode : List (BitVec 32) := [
  0x00c7b8b3#32, 0x0080006f#32]
shrincs_block cmpHiBRun := symRun {noAlias := true} cmpHiBCode 0x2b50#64 2
theorem cmpHiB_at : CodeAt signImage 0x2b50#64 cmpHiBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def cmpHiCCode : List (BitVec 32) := [
  0x00c7b8b3#32, 0x0080006f#32]
shrincs_block cmpHiCRun := symRun {noAlias := true} cmpHiCCode 0x4690#64 2
theorem cmpHiC_at : CodeAt signImage 0x4690#64 cmpHiCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def cmpHi (j : Site) : Result :=
  match j with
  | .lead => cmpHiARun.res
  | .drain => cmpHiBRun.res
  | .late => cmpHiCRun.res

theorem cmpHi_test (pc : s.pc = j.pc 0x28cc 0x4690)
    : Test s ((cmpHi j).toState s) 2 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound cmpHiARun cmpHiA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound cmpHiBRun cmpHiB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound cmpHiCRun cmpHiC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def cmpLoACode : List (BitVec 32) := [
  0x00b538b3#32]
shrincs_block cmpLoARun := symRun {noAlias := true} cmpLoACode 0x28d4#64 1
theorem cmpLoA_at : CodeAt signImage 0x28d4#64 cmpLoACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def cmpLoBCode : List (BitVec 32) := [
  0x00b538b3#32]
shrincs_block cmpLoBRun := symRun {noAlias := true} cmpLoBCode 0x2b58#64 1
theorem cmpLoB_at : CodeAt signImage 0x2b58#64 cmpLoBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def cmpLoCCode : List (BitVec 32) := [
  0x00b538b3#32]
shrincs_block cmpLoCRun := symRun {noAlias := true} cmpLoCCode 0x4698#64 1
theorem cmpLoC_at : CodeAt signImage 0x4698#64 cmpLoCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def cmpLo (j : Site) : Result :=
  match j with
  | .lead => cmpLoARun.res
  | .drain => cmpLoBRun.res
  | .late => cmpLoCRun.res

theorem cmpLo_test (pc : s.pc = j.pc 0x28d4 0x4698)
    : Test s ((cmpLo j).toState s) 1 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound cmpLoARun cmpLoA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound cmpLoBRun cmpLoB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound cmpLoCRun cmpLoC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def carryCheckACode : List (BitVec 32) := [
  0x00fff2b7#32, 0x11828293#32, 0x00e28733#32, 0x00073703#32,
  0x00aff2b7#32, 0xda02b283#32, 0x0018c893#32, 0x01088833#32,
  0x02e87733#32, 0x00571863#32]
shrincs_block carryCheckARun := symRun {noAlias := true} carryCheckACode 0x28d8#64 10
theorem carryCheckA_at : CodeAt signImage 0x28d8#64 carryCheckACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def carryCheckBCode : List (BitVec 32) := [
  0x00fff2b7#32, 0x11828293#32, 0x00e28733#32, 0x00073703#32,
  0x00aff2b7#32, 0xda02b283#32, 0x0018c893#32, 0x01088833#32,
  0x02e87733#32, 0x00571863#32]
shrincs_block carryCheckBRun := symRun {noAlias := true} carryCheckBCode 0x2b5c#64 10
theorem carryCheckB_at : CodeAt signImage 0x2b5c#64 carryCheckBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def carryCheckCCode : List (BitVec 32) := [
  0x00fff2b7#32, 0x11828293#32, 0x00e28733#32, 0x00073703#32,
  0x00aff2b7#32, 0xda02b283#32, 0x0018c893#32, 0x01088833#32,
  0x02e87733#32, 0x00571863#32]
shrincs_block carryCheckCRun := symRun {noAlias := true} carryCheckCCode 0x469c#64 10
theorem carryCheckC_at : CodeAt signImage 0x469c#64 carryCheckCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def carryCheck (j : Site) : Result :=
  match j with
  | .lead => carryCheckARun.res
  | .drain => carryCheckBRun.res
  | .late => carryCheckCRun.res

theorem carryCheck_test (pc : s.pc = j.pc 0x28d8 0x469c)
    (ob : (carryCheck j).obligs s)
    : Test s ((carryCheck j).toState s) 30 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound carryCheckARun carryCheckA_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound carryCheckBRun carryCheckB_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound carryCheckCRun carryCheckC_at s pc ob,by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def againACode : List (BitVec 32) := [
  0x00c78e63#32]
shrincs_block againARun := symRun {noAlias := true} againACode 0x2900#64 1
theorem againA_at : CodeAt signImage 0x2900#64 againACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againBCode : List (BitVec 32) := [
  0x00c78e63#32]
shrincs_block againBRun := symRun {noAlias := true} againBCode 0x2b84#64 1
theorem againB_at : CodeAt signImage 0x2b84#64 againBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againCCode : List (BitVec 32) := [
  0x00c78c63#32]
shrincs_block againCRun := symRun {noAlias := true} againCCode 0x46c4#64 1
theorem againC_at : CodeAt signImage 0x46c4#64 againCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def again (j : Site) : Result :=
  match j with
  | .lead => againARun.res
  | .drain => againBRun.res
  | .late => againCRun.res

theorem again_test (pc : s.pc = j.pc 0x2900 0x46c4)
    : Test s ((again j).toState s) 1 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound againARun againA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound againBRun againB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound againCRun againC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def againHiACode : List (BitVec 32) := [
  0x00c7b733#32, 0x0180006f#32]
shrincs_block againHiARun := symRun {noAlias := true} againHiACode 0x2904#64 2
theorem againHiA_at : CodeAt signImage 0x2904#64 againHiACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againHiBCode : List (BitVec 32) := [
  0x00c7b733#32, 0x0180006f#32]
shrincs_block againHiBRun := symRun {noAlias := true} againHiBCode 0x2b88#64 2
theorem againHiB_at : CodeAt signImage 0x2b88#64 againHiBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againHiCCode : List (BitVec 32) := [
  0x00c7b733#32, 0x0140006f#32]
shrincs_block againHiCRun := symRun {noAlias := true} againHiCCode 0x46c8#64 2
theorem againHiC_at : CodeAt signImage 0x46c8#64 againHiCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againHi (j : Site) : Result :=
  match j with
  | .lead => againHiARun.res
  | .drain => againHiBRun.res
  | .late => againHiCRun.res

theorem againHi_test (pc : s.pc = j.pc 0x2904 0x46c8)
    : Test s ((againHi j).toState s) 2 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound againHiARun againHiA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound againHiBRun againHiB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound againHiCRun againHiC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def againLoACode : List (BitVec 32) := [
  0x00b53733#32]
shrincs_block againLoARun := symRun {noAlias := true} againLoACode 0x291c#64 1
theorem againLoA_at : CodeAt signImage 0x291c#64 againLoACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againLoBCode : List (BitVec 32) := [
  0x00b53733#32]
shrincs_block againLoBRun := symRun {noAlias := true} againLoBCode 0x2ba0#64 1
theorem againLoB_at : CodeAt signImage 0x2ba0#64 againLoBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againLoCCode : List (BitVec 32) := [
  0x00b53733#32]
shrincs_block againLoCRun := symRun {noAlias := true} againLoCCode 0x46dc#64 1
theorem againLoC_at : CodeAt signImage 0x46dc#64 againLoCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def againLo (j : Site) : Result :=
  match j with
  | .lead => againLoARun.res
  | .drain => againLoBRun.res
  | .late => againLoCRun.res

theorem againLo_test (pc : s.pc = j.pc 0x291c 0x46dc)
    : Test s ((againLo j).toState s) 1 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound againLoARun againLoA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound againLoBRun againLoB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound againLoCRun againLoC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def resultRankACode : List (BitVec 32) := [
  0x00174713#32, 0x40e00733#32, 0x00c77633#32, 0x00b775b3#32,
  0x00b53733#32, 0x40c78633#32, 0x40e60633#32, 0x40b505b3#32,
  0x00068513#32]
shrincs_block resultRankARun := symRun {noAlias := true} resultRankACode 0x2920#64 9
theorem resultRankA_at : CodeAt signImage 0x2920#64 resultRankACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def resultRankBCode : List (BitVec 32) := [
  0x00174713#32, 0x40e00733#32, 0x00c77633#32, 0x00b775b3#32,
  0x00b53733#32, 0x40c78633#32, 0x40e60633#32, 0x40b505b3#32,
  0x00068513#32]
shrincs_block resultRankBRun := symRun {noAlias := true} resultRankBCode 0x2ba4#64 9
theorem resultRankB_at : CodeAt signImage 0x2ba4#64 resultRankBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def resultRankCCode : List (BitVec 32) := [
  0x00174713#32, 0x40e00733#32, 0x00c77633#32, 0x00b775b3#32,
  0x00b53733#32, 0x40c78633#32, 0x40e60633#32, 0x40b505b3#32,
  0x00068513#32]
shrincs_block resultRankCRun := symRun {noAlias := true} resultRankCCode 0x46e0#64 9
theorem resultRankC_at : CodeAt signImage 0x46e0#64 resultRankCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def resultRank (j : Site) : Result :=
  match j with
  | .lead => resultRankARun.res
  | .drain => resultRankBRun.res
  | .late => resultRankCRun.res

theorem resultRank_test (pc : s.pc = j.pc 0x2920 0x46e0)
    : Test s ((resultRank j).toState s) 9 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound resultRankARun resultRankA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound resultRankBRun resultRankB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound resultRankCRun resultRankC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

def jumpRankACode : List (BitVec 32) := [
  0x00003097#32, 0xbc4080e7#32]
shrincs_block jumpRankARun := symRun {noAlias := true} jumpRankACode 0x2944#64 2
theorem jumpRankA_at : CodeAt signImage 0x2944#64 jumpRankACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def jumpRankBCode : List (BitVec 32) := [
  0x00003097#32, 0x940080e7#32]
shrincs_block jumpRankBRun := symRun {noAlias := true} jumpRankBCode 0x2bc8#64 2
theorem jumpRankB_at : CodeAt signImage 0x2bc8#64 jumpRankBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def jumpRankCCode : List (BitVec 32) := [
  0x00001097#32, 0xe04080e7#32]
shrincs_block jumpRankCRun := symRun {noAlias := true} jumpRankCCode 0x4704#64 2
theorem jumpRankC_at : CodeAt signImage 0x4704#64 jumpRankCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def jumpRank (j : Site) : Result :=
  match j with
  | .lead => jumpRankARun.res
  | .drain => jumpRankBRun.res
  | .late => jumpRankCRun.res

theorem jumpRank_test (pc : s.pc = j.pc 0x2944 0x4704)
    : Test s ((jumpRank j).toState s) 2 := by
  cases j
  · exact ⟨⟨_,_,symRun_sound jumpRankARun jumpRankA_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound jumpRankBRun jumpRankB_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩
  · exact ⟨⟨_,_,symRun_sound jumpRankCRun jumpRankC_at s pc (by trivial),by decide,by decide⟩,
      SymState.regsPreserved rfl s _,rfl⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {j : Site} {s t u v : MachineState} {l : ℕ} {x : Answer}

def limitPtr (l : ℕ) := 16773888#64 + ((addr l <<< 5) - (addr l <<< 3))
def resultBase (j : Site) := j.fp + 18446744073709551480#64

theorem table_hi (h : TablesOK s) (hl : l < 4) :
    s.getMem (limitPtr l + 16#64) = upper l := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem table_mid (h : TablesOK s) (hl : l < 4) :
    s.getMem (limitPtr l + 8#64) = medium l := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem table_low (h : TablesOK s) (hl : l < 4) :
    s.getMem (limitPtr l) = lower l := by
  rw [h _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem masked (x : Answer) : c x &&& 65535#64 = highWord x := by
  rw [highWord,BitVec.toNat_eq,BitVec.toNat_and,show (65535#64).toNat = 2^16-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,bv_shl_shr_toNat _ _ (by decide)]

def third (j : Site) (x : Answer) : Word := if j = .late then c x <<< 48 else c x

structure InCheck (s : MachineState) (j : Site) (l : ℕ) (x : Answer) : Prop where
  pc : s.pc = j.pc 0x2820 0x45dc
  fp : s.getReg .x8 = j.fp
  bound : j ≠ .late → s.getReg .x19 = 16773888#64
  mask : j ≠ .late → s.getReg .x22 = 65535#64
  arg : s.getReg .x13 = addr l
  scale : s.getReg .x14 = addr l <<< 3
  lo : s.getMem (j.fp + 18446744073709551480#64) = lowWord x
  mid : s.getMem (j.fp + 18446744073709551488#64) = b x
  hi : s.getMem (j.fp + 18446744073709551496#64) = c x

structure ReadTest (s : MachineState) (j : Site) (l : ℕ) (x : Answer) : Prop where
  low : s.getReg .x10 = lowWord x
  mid : s.getReg .x15 = b x
  top : s.getReg .x11 = third j x
  arg : s.getReg .x13 = addr l
  scale : s.getReg .x14 = addr l <<< 3

def decision (j : Site) (ok : Prop) [Decidable ok] := if ok then j.pc 0x286c 0x4634 else j.pc 0x290c 0x46d0

theorem loaded_upper (h : InCheck s j l x) (hl : l < 4) (tb : TablesOK s) :
    ∃ u, Test s u 12 ∧ ReadTest u j l x ∧
      u.pc = (if highWord x = upper l then j.pc 0x2844 0x460c else j.pc 0x2858 0x4620) ∧
      u.getReg .x12 = limitPtr l ∧ u.getReg .x17 = highWord x ∧ u.getReg .x16 = upper l := by
  have ho : (triTop j).obligs s := by
    cases j
    all_goals simp only [triTop,Result.obligs,triTopARun.res,triTopBRun.res,triTopCRun.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.fp,h.arg,h.scale]
    · rw [h.bound (by decide)];interval_cases l <;> decide
    · rw [h.bound (by decide)];interval_cases l <;> decide
    · interval_cases l <;> decide
  let u := (triTop j).toState s
  have ptr : u.getReg .x12 = limitPtr l := by
    cases j
    all_goals simp only [u,triTop,Result.toState_getReg,triTopARun.res,triTopBRun.res,
      triTopCRun.res,RegFile.get,E.eval,BinOp.eval,h.arg,h.scale]
    all_goals try rw [h.bound (by decide)]
    case late => rw [BitVec.add_comm];rfl
    all_goals rfl
  have upperEq : u.getReg .x16 = upper l := by
    have e : u.getReg .x16 = s.getMem (u.getReg .x12 + 16#64) := by
      cases j <;> simp only [u,triTop,Result.toState_getReg,triTopARun.res,triTopBRun.res,
        triTopCRun.res,RegFile.get,E.eval,BinOp.eval,BitVec.add_assoc];rfl
    rw [e,ptr,table_hi tb hl]
  have topEq : u.getReg .x17 = highWord x := by
    cases j
    all_goals simp only [u,triTop,Result.toState_getReg,triTopARun.res,triTopBRun.res,
      triTopCRun.res,RegFile.get,E.eval,BinOp.eval,h.fp,h.hi]
    case late => rfl
    all_goals rw [h.mask (by decide),masked]
  refine ⟨u,triTop_test h.pc ho,⟨?_,?_,?_,?_,?_⟩,?_,ptr,topEq,upperEq⟩
  · have e : u.getReg .x10 = s.getMem (s.getReg .x8 + 18446744073709551480#64) := by cases j <;> rfl
    rw [e,h.fp,h.lo]
  · have e : u.getReg .x15 = s.getMem (s.getReg .x8 + 18446744073709551488#64) := by cases j <;> rfl
    rw [e,h.fp,h.mid]
  · cases j <;> simp only [u,triTop,Result.toState_getReg,triTopARun.res,triTopBRun.res,
      triTopCRun.res,RegFile.get,E.eval,BinOp.eval,h.fp,h.hi] <;> rfl
  · exact (show u.getReg .x13 = s.getReg .x13 by cases j <;> rfl).trans h.arg
  · exact (show u.getReg .x14 = s.getReg .x14 by cases j <;> rfl).trans h.scale
  · have e : u.pc = if u.getReg .x17 != u.getReg .x16 then j.pc 0x2858 0x4620 else
        j.pc 0x2844 0x460c := by cases j <;> rfl
    simp only [e,topEq,upperEq,bne_iff_ne,ne_eq,ite_not]

theorem loaded_middle (h : ReadTest s j l x) (hl : l < 4) (tb : TablesOK s)
    (pc : s.pc = j.pc 0x2844 0x460c) (ptr : s.getReg .x12 = limitPtr l) :
    ∃ u, Test s u 2 ∧ ReadTest u j l x ∧
      u.pc = (if b x = medium l then j.pc 0x2860 0x4628 else j.pc 0x284c 0x4614) ∧
      u.getReg .x12 = limitPtr l ∧ u.getReg .x16 = medium l := by
  have ho : (triMid j).obligs s := by
    cases j <;> simp only [triMid,Result.obligs,triMidARun.res,triMidBRun.res,triMidCRun.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr] <;> interval_cases l <;> decide
  let u := (triMid j).toState s
  have midEq : u.getReg .x16 = medium l := by
    have e : u.getReg .x16 = s.getMem (s.getReg .x12 + 8#64) := by cases j <;> rfl
    rw [e,ptr,table_mid tb hl]
  refine ⟨u,triMid_test pc ho,by cases j <;> exact ⟨h.low,h.mid,h.top,h.arg,h.scale⟩,?_,by cases j <;> exact ptr,midEq⟩
  have e : u.pc = if s.getReg .x15 == u.getReg .x16 then j.pc 0x2860 0x4628 else
      j.pc 0x284c 0x4614 := by cases j <;> rfl
  simp only [e,h.mid,midEq,beq_iff_eq]

theorem loaded_low (h : ReadTest s j l x) (hl : l < 4) (tb : TablesOK s)
    (pc : s.pc = j.pc 0x2860 0x4628) (ptr : s.getReg .x12 = limitPtr l) :
    ∃ u, Test s u 3 ∧ ReadTest u j l x ∧ u.pc = decision j ((lowWord x).toNat < (lower l).toNat) := by
  have ho : (triLo j).obligs s := by
    cases j <;> simp only [triLo,Result.obligs,triLoARun.res,triLoBRun.res,triLoCRun.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr] <;> interval_cases l <;> decide
  let u := (triLo j).toState s
  refine ⟨u,triLo_test pc ho,?_,?_⟩
  · cases j <;> exact ⟨h.low,h.mid,h.top,h.arg,h.scale⟩
  have e : u.pc = if borrow (s.getReg .x10) (s.getMem (s.getReg .x12)) == 0#64
      then j.pc 0x290c 0x46d0 else j.pc 0x286c 0x4634 := by cases j <;> rfl
  simp only [e,h.low,ptr,table_low tb hl,borrow,
    BitVec.ult_iff_toNat_lt,decision]
  split <;> rfl

theorem upper_cmp (h : ReadTest s j l x) (pc : s.pc = j.pc 0x2858 0x4620)
    (eq : s.getReg .x17 = highWord x) (hi : s.getReg .x16 = upper l) :
    ∃ u, Test s u 2 ∧ ReadTest u j l x ∧ u.pc = decision j ((highWord x).toNat < (upper l).toNat) := by
  let t := (triHi j).toState s
  have a := triHi_test pc
  have e : t.pc = if (s.getReg .x17).ult (s.getReg .x16) then j.pc 0x286c 0x4634
      else j.pc 0x285c 0x4624 := by cases j <;> rfl
  simp only [eq,hi,BitVec.ult_iff_toNat_lt] at e
  unfold decision
  split at e
  · rename_i yes
    exact ⟨t,a.bound (by decide),by cases j <;> exact ⟨h.low,h.mid,h.top,h.arg,h.scale⟩,
      e.trans (if_pos yes).symm⟩
  · rename_i no
    refine ⟨_,a.trans (triNo_test e),?_,?_⟩
    · cases j <;> exact ⟨h.low,h.mid,h.top,h.arg,h.scale⟩
    · rw [if_neg no];cases j <;> rfl

theorem middle_cmp (h : ReadTest s j l x) (pc : s.pc = j.pc 0x284c 0x4614)
    (hi : s.getReg .x16 = medium l) :
    ∃ u, Test s u 3 ∧ ReadTest u j l x ∧ u.pc = decision j ((b x).toNat < (medium l).toNat) := by
  let t := (triLt j).toState s
  have a := triLt_test pc
  have e : t.pc = if borrow (s.getReg .x15) (s.getReg .x16) == 0#64 then j.pc 0x290c 0x46d0
      else j.pc 0x2854 0x461c := by cases j <;> rfl
  simp only [h.mid,hi,borrow,BitVec.ult_iff_toNat_lt] at e
  unfold decision
  split
  · rename_i yes
    rw [if_pos yes] at e
    simp only [show ((1 : Word) == 0#64) = false from rfl,Bool.false_eq_true,if_false] at e
    refine ⟨_,a.trans (triOk_test e),?_,?_⟩
    · cases j <;> exact ⟨h.low,h.mid,h.top,h.arg,h.scale⟩
    · cases j <;> rfl
  · rename_i no
    rw [if_neg no] at e
    simp only [show ((0 : Word) == 0#64) = true from rfl,if_true] at e
    exact ⟨_,a.bound (by decide),by cases j <;> exact ⟨h.low,h.mid,h.top,h.arg,h.scale⟩,e⟩

theorem Test.tables {d : ℕ} (h : Test s t d) (tb : TablesOK s) : TablesOK t :=
  fun q high => (congrFun h.mem _).trans (tb q high)

theorem decision_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decision j P = decision j Q := by
  unfold decision;split_ifs <;> first | rfl | tauto

/-- Exact acceptance criterion for the 144-bit sample. -/
theorem checked (h : InCheck s j l x) (hl : l < 4) (tb : TablesOK s) :
    ∃ u, Test s u 17 ∧ ReadTest u j l x ∧ u.pc = decision j (input x < Levels.limit l) := by
  obtain ⟨a,r,c,p,q,f,g⟩ := loaded_upper h hl tb
  have ok := Rank.offer_ok l hl x
  split at p
  · rename_i yes
    obtain ⟨u,t,d,w,ptr,m⟩ := loaded_middle c hl (r.tables tb) p q
    rw [if_pos yes] at ok
    split at w
    · rename_i equal
      obtain ⟨v,k,e,z⟩ := loaded_low d hl (t.tables (r.tables tb)) w ptr
      rw [if_pos equal] at ok
      exact ⟨v,(r.trans t).trans k,e,z.trans (decision_iff ok.symm)⟩
    · rename_i ne
      obtain ⟨v,k,e,z⟩ := middle_cmp d w m
      rw [if_neg ne] at ok
      exact ⟨v,(r.trans t).trans k,e,z.trans (decision_iff ok.symm)⟩
  · rename_i no
    obtain ⟨v,k,e,z⟩ := upper_cmp c p f g
    rw [if_neg no] at ok
    exact ⟨v,(r.trans k).bound (by decide),e,z.trans (decision_iff ok.symm)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 440000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {j : Site} {s t u v : MachineState} {l target : ℕ} {x : Answer}

def nxAddress (l : ℕ) := (addr l <<< 4) + 16773984#64
def invAddress (l : ℕ) := (addr l <<< 3) + 16773368#64
def ctAddress (l : ℕ) := (addr l <<< 3) + 16773400#64

theorem nx_lo (tb : TablesOK s) (hl : l < 4) :
    s.getMem (nxAddress l) = lo64 (NX l) := by
  rw [tb _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem nx_hi (tb : TablesOK s) (hl : l < 4) :
    s.getMem (nxAddress l + 8#64) = hi64 (NX l) := by
  rw [tb _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem inv_table (tb : TablesOK s) (hl : l < 4) :
    s.getMem (invAddress l) = addr (inverse l) := by
  rw [tb _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

theorem ct_table (tb : TablesOK s) (hl : l < 4) :
    s.getMem (ctAddress l) = addr (CT l) := by
  rw [tb _ (by interval_cases l <;> decide)]
  interval_cases l <;> decide +kernel

structure Remainder (s : MachineState) (l : ℕ) (x : Answer) : Prop where
  layer : s.getReg .x13 = addr l
  low : s.getReg .x10 = lo64 (residual l x)
  high : s.getReg .x15 = hi64 (residual l x)
  lo : s.getReg .x11 = lo64 (NX l)
  hi : s.getReg .x12 = hi64 (NX l)

structure Estimate (s : MachineState) (l : ℕ) (x : Answer) : Prop extends Remainder s l x where
  q : s.getReg .x16 = wordQ l x
  scale : s.getReg .x14 = addr l <<< 3

theorem estimate (h : ReadTest s j l x) (hl : l < 4) (tb : TablesOK s)
    (pc : s.pc = j.pc 0x286c 0x4634) :
    ∃ t, Test s t 42 ∧ Estimate t l x ∧ t.pc =
      (if hi64 (residual l x) = hi64 (NX l) then j.pc 0x28d4 0x4698 else j.pc 0x28cc 0x4690) := by
  have ob : (estSub j).obligs s := by
    cases j <;> simp only [estSub,Result.obligs,estSubARun.res,estSubBRun.res,estSubCRun.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.arg,h.scale] <;> interval_cases l <;> decide
  let t := (estSub j).toState s
  have lo : t.getReg .x11 = lo64 (NX l) := by
    have e : t.getReg .x11 = s.getMem ((s.getReg .x13 <<< 4) + 16773984#64) := by
      cases j <;> rfl
    rw [e,h.arg];exact nx_lo tb hl
  have hi : t.getReg .x12 = hi64 (NX l) := by
    have e : t.getReg .x12 = s.getMem ((s.getReg .x13 <<< 4) + 16773992#64) := by
      cases j <;> rfl
    rw [e,h.arg];simpa only [nxAddress,BitVec.add_assoc,show 16773984#64 + 8#64 = 16773992#64 from rfl] using nx_hi tb hl
  have q : t.getReg .x16 = wordQ l x := by
    let sh := if j = .late then s.getReg .x11 else s.getReg .x11 <<< 48
    have e : t.getReg .x16 = rv64_mulhu (s.getMem (s.getReg .x14 + 16773368#64))
        (sh ||| (s.getReg .x15 >>> 16)) >>> 16 := by cases j <;> rfl
    have shEq : sh = c x <<< 48 := by unfold sh;rw [h.top];cases j <;> rfl
    rw [e,h.scale,shEq,h.mid,← invAddress,inv_table tb hl]
    rfl
  obtain ⟨e,f⟩ := first_subtraction l hl x
  have a : t.getReg .x10 = lo64 (residual l x) := by
    have eq : t.getReg .x10 = s.getReg .x10 - t.getReg .x16 * t.getReg .x11 := by cases j <;> rfl
    rw [eq,h.low,q,lo];exact e
  have b' : t.getReg .x15 = hi64 (residual l x) := by
    have eq : t.getReg .x15 = s.getReg .x15 -
        (rv64_mulhu (t.getReg .x16) (t.getReg .x11) + t.getReg .x16 * t.getReg .x12) -
        borrow (s.getReg .x10) (t.getReg .x16 * t.getReg .x11) := by cases j <;> rfl
    rw [eq,h.mid,h.low,q,lo,hi];exact f
  refine ⟨t,estSub_test pc ob,⟨⟨?_,a,b',lo,hi⟩,q,?_⟩,?_⟩
  · cases j <;> exact h.arg
  · cases j <;> exact h.scale
  · have eq : t.pc = if t.getReg .x15 == t.getReg .x12 then j.pc 0x28d4 0x4698
        else j.pc 0x28cc 0x4690 := by cases j <;> rfl
    simp only [eq,b',hi,beq_iff_eq]

theorem compare (h : Estimate s l x) (hl : l < 4) (pc : s.pc =
    (if hi64 (residual l x) = hi64 (NX l) then j.pc 0x28d4 0x4698 else j.pc 0x28cc 0x4690)) :
    ∃ t, Test s t 2 ∧ Estimate t l x ∧ t.pc = j.pc 0x28d8 0x469c ∧
      t.getReg .x17 = takeWord (residual l x) (NX l) := by
  have hr := (residual_spec l hl x).2.2
  have hn : NX l < 2^128 := by have := (nx_bounds l hl).2.1;omega
  split at pc
  · rename_i eq
    refine ⟨_,(cmpLo_test pc).bound (by decide),?_,?_,?_⟩
    · cases j <;> exact ⟨⟨h.layer,h.low,h.high,h.lo,h.hi⟩,h.q,h.scale⟩
    · cases j <;> rfl
    · rw [← compare_low hr hn eq,← h.low,← h.lo]
      cases j <;> rfl
  · rename_i ne
    refine ⟨_,cmpHi_test pc,?_,?_,?_⟩
    · cases j <;> exact ⟨⟨h.layer,h.low,h.high,h.lo,h.hi⟩,h.q,h.scale⟩
    · cases j <;> rfl
    · rw [← compare_high hr hn ne,← h.high,← h.hi]
      cases j <;> rfl

theorem carry (h : Estimate s l x) (hl : l < 4) (tb : TablesOK s)
    (tr : s.getMem 11529632 = addr target) (small : target < 2^64)
    (pc : s.pc = j.pc 0x28d8 0x469c) (test : s.getReg .x17 = takeWord (residual l x) (NX l)) :
    ∃ t, Test s t 30 ∧ Remainder t l x ∧ t.pc =
      (if input x / NX l % CT l = target then j.pc 0x2900 0x46c4 else j.pc 0x290c 0x46d0) := by
  have ob : (carryCheck j).obligs s := by
    cases j <;> simp only [carryCheck,Result.obligs,carryCheckARun.res,carryCheckBRun.res,
      carryCheckCRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.scale] <;>
      interval_cases l <;> decide
  let t := (carryCheck j).toState s
  have eq : t.getReg .x14 =
      rv64_remu ((s.getReg .x17 ^^^ 1#64) + s.getReg .x16)
        (s.getMem (s.getReg .x14 + 16773400#64)) := by cases j <;> rfl
  rw [test,h.q,h.scale,← ctAddress,ct_table tb hl,
    addr,Rank.offer_carry l hl x] at eq
  refine ⟨t,carryCheck_test pc ob,?_,?_⟩
  · cases j <;> exact ⟨h.layer,h.low,h.high,h.lo,h.hi⟩
  have e : t.pc = if t.getReg .x14 != s.getMem 11529632 then j.pc 0x290c 0x46d0
      else j.pc 0x2900 0x46c4 := by cases j <;> rfl
  have bounds := (nx_bounds l hl).2.2.2
  have sm := (Nat.mod_lt (input x / NX l) bounds.1).trans bounds.2
  simp only [e,eq,tr,bne_iff_ne,ne_eq,ite_not,addr,
    BitVec.toNat_eq (x:=BitVec.ofNat 64 (input x / NX l % CT l)),bv_ofNat_toNat_of_lt sm,
    bv_ofNat_toNat_of_lt small]

theorem recompare (h : Remainder s l x) (hl : l < 4) (pc : s.pc = j.pc 0x2900 0x46c4) :
    ∃ t, Test s t 3 ∧ Remainder t l x ∧ t.pc = j.pc 0x2920 0x46e0 ∧
      t.getReg .x14 = takeWord (residual l x) (NX l) := by
  have hr := (residual_spec l hl x).2.2
  have hn : NX l < 2^128 := by have := (nx_bounds l hl).2.1;omega
  let u := (again j).toState s
  have pc' : u.pc = if s.getReg .x15 == s.getReg .x12 then j.pc 0x291c 0x46dc
      else j.pc 0x2904 0x46c8 := by cases j <;> rfl
  simp only [h.high,h.hi,beq_iff_eq] at pc'
  split at pc'
  · rename_i eq
    refine ⟨_,((again_test pc).trans (againLo_test pc')).bound (by decide),?_,?_,?_⟩
    · cases j <;> exact ⟨h.layer,h.low,h.high,h.lo,h.hi⟩
    · cases j <;> rfl
    · rw [← compare_low hr hn eq,← h.low,← h.lo]
      cases j <;> rfl
  · rename_i ne
    refine ⟨_,(again_test pc).trans (againHi_test pc'),?_,?_,?_⟩
    · cases j <;> exact ⟨h.layer,h.low,h.high,h.lo,h.hi⟩
    · cases j <;> rfl
    · rw [← compare_high hr hn ne,← h.high,← h.hi]
      cases j <;> rfl

structure Call (s : MachineState) (j : Site) (l r : ℕ) : Prop where
  pc : s.pc = 0x5508
  link : s.getReg .x1 = j.pc 0x294c 0x470c
  layer : s.getReg .x10 = addr l
  low : s.getReg .x11 = lo64 r
  high : s.getReg .x12 = hi64 r

theorem rank_result (h : Remainder s l x) (hl : l < 4) (pc : s.pc = j.pc 0x2920 0x46e0)
    (test : s.getReg .x14 = takeWord (residual l x) (NX l)) :
    ∃ t, Test s t 11 ∧ Call t j l (input x % NX l) := by
  let u := (resultRank j).toState s
  have pc' : u.pc = j.pc 0x2944 0x4704 := by cases j <;> rfl
  let mask := -(s.getReg .x14 ^^^ 1#64)
  have eq : mask = 0#64 - (s.getReg .x14 ^^^ 1#64) := by
    rw [show 0#64 = (0:Word) from rfl,zero_sub]
  have lo : u.getReg .x11 = s.getReg .x10 - (mask &&& s.getReg .x11) := by
    rw [eq];cases j <;> rfl
  have hi : u.getReg .x12 = s.getReg .x15 - (mask &&& s.getReg .x12) -
      borrow (s.getReg .x10) (mask &&& s.getReg .x11) := by
    rw [eq];cases j <;> rfl
  obtain ⟨a,b⟩ := Rank.offer_rank l hl x
  unfold mask at lo hi
  rw [h.low,test,h.lo,a] at lo
  rw [h.high,h.low,test,h.hi,h.lo,b] at hi
  refine ⟨_,(resultRank_test pc).trans (jumpRank_test pc'),?_⟩
  cases j <;> exact ⟨rfl,rfl,h.layer,lo,hi⟩

/-- Positive carry and rank gate before the shared unranking routine. -/
theorem checkRank (h : InCheck s j l x) (hl : l < 4) (tb : TablesOK s)
    (tr : s.getMem 11529632 = addr target) (small : target < 2^64) :
    ∃ u, Test s u 105 ∧
      if input x < KH * CT l * NX l ∧ input x / NX l % CT l = target then
        Call u j l (input x % NX l) else u.pc = j.pc 0x290c 0x46d0 := by
  obtain ⟨a,ra,ha,pa⟩ := checked h hl tb
  unfold decision Levels.limit at pa
  split at pa
  · rename_i yes
    obtain ⟨b,rb,hb,pb⟩ := estimate ha hl (ra.tables tb) pa
    obtain ⟨c,rc,hc,pc,test⟩ := compare hb hl pb
    have run := (ra.trans rb).trans rc
    have tc : c.getMem 11529632 = addr target := (congrFun run.mem _).trans tr
    obtain ⟨d,rd,hd,pd⟩ := carry hc hl (run.tables tb) tc small pc test
    split at pd
    · rename_i good
      obtain ⟨e,re,he,pe,test'⟩ := recompare hd hl pd
      obtain ⟨f,rf,last⟩ := rank_result he hl pe test'
      exact ⟨f,((run.trans rd).trans re).trans rf,by rw [if_pos ⟨yes,good⟩];exact last⟩
    · rename_i bad
      exact ⟨d,(run.trans rd).bound (by decide),by rw [if_neg (fun g => bad g.2)];exact pd⟩
  · rename_i no
    exact ⟨a,ra.bound (by decide),by rw [if_neg (fun g => no g.1)];exact pa⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {j : Site} {s t u v : MachineState} {l target : ℕ} {x : Answer}

def Site.base (j : Site) : Word := if j = .late then 16768576 else 16768800

theorem rank_params (tb : TablesOK s) (hl : l < 4) : Rank.RankParams s l := by
  have h := Rank.params_loaded hl
  exact ⟨(tb _ (by interval_cases l <;> decide)).trans h.len,
    (tb _ (by interval_cases l <;> decide)).trans h.width,
    (tb _ (by interval_cases l <;> decide)).trans h.sum⟩

def Fixed (s u : MachineState) :=
  ∀ r, r ∈ FtsVerify.preserved → r ≠ .x1 → u.getReg r = s.getReg r

theorem Fixed.trans (h : Fixed s u) (k : Fixed u v) : Fixed s v :=
  fun r p n => (k r p n).trans (h r p n)

theorem Fixed.ofRegs (h : RegsPreserved modified s t) : Fixed s t := by
  intro r p n
  apply h
  revert p n
  cases r <;> decide

def NotDigits (q : Word) := q.toNat < 1887312 ∨ 1887488 ≤ q.toNat

structure Digits (s : MachineState) (l : ℕ) (ds : List ℕ) : Prop where
  read : ∀ k < L l, (s.getMem (Rank.digs k)).toNat = ds.getD k 0 ∧ ds.getD k 0 < w l

structure RankPost (s u : MachineState) (j : Site) (l : ℕ) (ds : List ℕ) : Prop where
  pc : u.pc = j.pc 0x294c 0x470c
  ok : u.getReg .x10 = Rank.resultWord (HT.validDigits l ds)
  regs : Fixed s u
  read : Digits u l ds
  mem : ∀ q, Rank.outsideStack j.base q → NotDigits q → u.getMem q = s.getMem q

theorem unrank {r : ℕ} (h : Call s j l r) (hl : l < 4) (tb : TablesOK s)
    (sp : s.getReg .x2 = j.sp) (hr : r < NX l) (book : Init.Books s) :
    ∃ u n k, Steps signImage s n k u ∧ n ≤ 2770 ∧ k ≤ 2776 ∧ RankPost s u j l (wordDigits l r) := by
  have enter : Rank.Start s l r := ⟨h.pc,h.layer,h.low,h.high⟩
  have base : Rank.FrameBase j.base := by cases j <;> unfold Rank.FrameBase <;> decide
  have rsp : s.getReg .x2 = j.base+64#64 := sp.trans (by cases j <;> rfl)
  obtain ⟨u,n,k,a,b,c,done⟩ := Rank.unrank_run enter hl (rank_params tb hl) rsp base hr book
  refine ⟨u,n,k,a,b,c,?_,done.ok,fun r p _ => done.regs r p,⟨done.read⟩,done.mem⟩
  rw [done.pc,h.link]
  cases j <;> rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


def loadPairACode : List (BitVec 32) := [
  0xd50c3483#32, 0xd8abbc23#32, 0x57948e63#32]
shrincs_block loadPairARun := symRun {noAlias := true} loadPairACode 0x273c#64 3
theorem loadPairA_at : CodeAt signImage 0x273c#64 loadPairACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def loadPairBCode : List (BitVec 32) := [
  0x02059593#32, 0xd50c3a83#32, 0x02061613#32, 0x02065613#32,
  0x00c5e6b3#32, 0xd8dbbc23#32, 0x2b9a8863#32]
shrincs_block loadPairBRun := symRun {noAlias := true} loadPairBCode 0x29b8#64 7
theorem loadPairB_at : CodeAt signImage 0x29b8#64 loadPairBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def loadPairCCode : List (BitVec 32) := [
  0x001ce537#32, 0xd5053683#32, 0x02061513#32, 0x01256533#32,
  0x00aff5b7#32, 0xd8a5bc23#32, 0x00300513#32, 0x52a68863#32]
shrincs_block loadPairCRun := symRun {noAlias := true} loadPairCCode 0x44dc#64 8
theorem loadPairC_at : CodeAt signImage 0x44dc#64 loadPairCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def loadPair (j : Site) : Result :=
  match j with
  | .lead => loadPairARun.res
  | .drain => loadPairBRun.res
  | .late => loadPairCRun.res

def testLeftACode : List (BitVec 32) := [
  0x178a3583#32, 0x56058a63#32]
shrincs_block testLeftARun := symRun {noAlias := true} testLeftACode 0x2748#64 2
theorem testLeftA_at : CodeAt signImage 0x2748#64 testLeftACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testLeftBCode : List (BitVec 32) := [
  0x2a050663#32]
shrincs_block testLeftBRun := symRun {noAlias := true} testLeftBCode 0x29d4#64 1
theorem testLeftB_at : CodeAt signImage 0x29d4#64 testLeftBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testLeftCCode : List (BitVec 32) := [
  0x002865b7#32, 0x1785b503#32, 0xfff00993#32, 0x26050863#32]
shrincs_block testLeftCRun := symRun {noAlias := true} testLeftCCode 0x44fc#64 4
theorem testLeftC_at : CodeAt signImage 0x44fc#64 testLeftCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testLeft (j : Site) : Result :=
  match j with
  | .lead => testLeftARun.res
  | .drain => testLeftBRun.res
  | .late => testLeftCRun.res

def takeOneACode : List (BitVec 32) := [
  0xfff58593#32, 0x16ba3c23#32, 0x00148693#32, 0x02055593#32,
  0x01557533#32, 0x00351613#32, 0x00551513#32, 0x40c50533#32,
  0x00ad0533#32]
shrincs_block takeOneARun := symRun {noAlias := true} takeOneACode 0x2750#64 9
theorem takeOneA_at : CodeAt signImage 0x2750#64 takeOneACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def takeOneBCode : List (BitVec 32) := [
  0x0205d593#32, 0xfff50513#32, 0x16aa3c23#32, 0x001a8693#32,
  0x00361513#32, 0x00561613#32, 0x40a60633#32, 0x00cd0633#32]
shrincs_block takeOneBRun := symRun {noAlias := true} takeOneBCode 0x29d8#64 8
theorem takeOneB_at : CodeAt signImage 0x29d8#64 takeOneBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def takeOneCCode : List (BitVec 32) := [
  0xfff50513#32, 0x16a5bc23#32, 0x00168693#32]
shrincs_block takeOneCRun := symRun {noAlias := true} takeOneCCode 0x450c#64 3
theorem takeOneC_at : CodeAt signImage 0x450c#64 takeOneCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def takeOne (j : Site) : Result :=
  match j with
  | .lead => takeOneARun.res
  | .drain => takeOneBRun.res
  | .late => takeOneCRun.res

def readNodesACode : List (BitVec 32) := [
  0x00053603#32, 0x00853503#32, 0x00359713#32, 0x00559593#32,
  0x40e585b3#32, 0x00bd05b3#32, 0x0005b783#32, 0x00369713#32,
  0x00e30833#32, 0x00e388b3#32, 0x0008b883#32, 0x00083803#32,
  0x0085b583#32]
shrincs_block readNodesARun := symRun {noAlias := true} readNodesACode 0x2774#64 13
theorem readNodesA_at : CodeAt signImage 0x2774#64 readNodesACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def readNodesBCode : List (BitVec 32) := [
  0x00063503#32, 0x00863603#32, 0x00359713#32, 0x00559593#32,
  0x40e585b3#32, 0x00bd05b3#32, 0x0005b783#32, 0x00369713#32,
  0x00e30833#32, 0x00e388b3#32, 0x0008b883#32, 0x00083803#32,
  0x0085b583#32]
shrincs_block readNodesBRun := symRun {noAlias := true} readNodesBCode 0x29f8#64 13
theorem readNodesB_at : CodeAt signImage 0x29f8#64 readNodesBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def readNodesCCode : List (BitVec 32) := [
  0x000cb503#32, 0x008cb583#32, 0x00361713#32, 0x00561613#32,
  0x40e60633#32, 0x00323737#32, 0xd9070713#32, 0x00c70633#32,
  0x00063783#32, 0x00369713#32, 0x00058837#32, 0x62080813#32,
  0x00e80833#32, 0x000598b7#32, 0xff088893#32, 0x00e888b3#32,
  0x0008b883#32, 0x00083803#32, 0x00863603#32]
shrincs_block readNodesCRun := symRun {noAlias := true} readNodesCCode 0x4518#64 19
theorem readNodesC_at : CodeAt signImage 0x4518#64 readNodesCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def readNodes (j : Site) : Result :=
  match j with
  | .lead => readNodesARun.res
  | .drain => readNodesBRun.res
  | .late => readNodesCRun.res

def askNodesACode : List (BitVec 32) := [
  0x00869293#32, 0x00a89893#32, 0x02f81813#32, 0x0102e833#32,
  0x01186833#32, 0x00880813#32, 0xf3043c23#32, 0x02861813#32,
  0xf5043023#32, 0x01865613#32, 0x02851813#32, 0x00c86633#32,
  0xf4c43423#32, 0x01855513#32, 0x02979613#32, 0x00a66533#32,
  0xf4a43823#32, 0x0177d793#32, 0x02959513#32, 0x00f56533#32,
  0xf4a43c23#32, 0x0175d593#32, 0xf6b43023#32, 0xf6043423#32,
  0xf6043823#32, 0xf3840513#32, 0x04000593#32, 0xf7840613#32,
  0x00000293#32]
shrincs_block askNodesARun := symRun {noAlias := true} askNodesACode 0x27a8#64 29
theorem askNodesA_at : CodeAt signImage 0x27a8#64 askNodesACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def askNodesBCode : List (BitVec 32) := [
  0x00869293#32, 0x00a89893#32, 0x02f81813#32, 0x0102e833#32,
  0x01186833#32, 0x00880813#32, 0xf3043c23#32, 0x02851813#32,
  0xf5043023#32, 0x01855513#32, 0x02861813#32, 0x00a86533#32,
  0xf4a43423#32, 0x01865613#32, 0x02979513#32, 0x00c56533#32,
  0xf4a43823#32, 0x0177d793#32, 0x02959513#32, 0x00f56533#32,
  0xf4a43c23#32, 0x0175d593#32, 0xf6b43023#32, 0xf6043423#32,
  0xf6043823#32, 0xf3840513#32, 0x04000593#32, 0xf7840613#32,
  0x00000293#32]
shrincs_block askNodesBRun := symRun {noAlias := true} askNodesBCode 0x2a2c#64 29
theorem askNodesB_at : CodeAt signImage 0x2a2c#64 askNodesBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def askNodesCCode : List (BitVec 32) := [
  0x00869293#32, 0x00a89893#32, 0x02f81813#32, 0x0102e833#32,
  0x01186833#32, 0x00880813#32, 0xf3043c23#32, 0x02851813#32,
  0xf5043023#32, 0x01855513#32, 0x02859813#32, 0x00a86533#32,
  0xf4a43423#32, 0x0185d593#32, 0x02979513#32, 0x00b56533#32,
  0xf4a43823#32, 0x0177d793#32, 0x02961513#32, 0x00f56533#32,
  0xf4a43c23#32, 0x01765613#32, 0xf6c43023#32, 0xf6043423#32,
  0xf6043823#32, 0xf3840513#32, 0x04000593#32, 0xf7840613#32,
  0x00000293#32]
shrincs_block askNodesCRun := symRun {noAlias := true} askNodesCCode 0x4564#64 29
theorem askNodesC_at : CodeAt signImage 0x4564#64 askNodesCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def askNodes (j : Site) : Result :=
  match j with
  | .lead => askNodesARun.res
  | .drain => askNodesBRun.res
  | .late => askNodesCRun.res

def nodeHashACode : List (BitVec 32) := [
  0x00000073#32]
theorem nodeHashA_at : CodeAt signImage 0x281c#64 nodeHashACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem nodeHashA_fetch (s : MachineState) (h : s.pc = 0x281c) :
    fetch signImage s = some (.base (.ECALL)) := by
  rw [CodeAt.fetch_at nodeHashA_at 0 0x00000073#32 rfl s h];rfl

def nodeHashBCode : List (BitVec 32) := [
  0x00000073#32]
theorem nodeHashB_at : CodeAt signImage 0x2aa0#64 nodeHashBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem nodeHashB_fetch (s : MachineState) (h : s.pc = 0x2aa0) :
    fetch signImage s = some (.base (.ECALL)) := by
  rw [CodeAt.fetch_at nodeHashB_at 0 0x00000073#32 rfl s h];rfl

def nodeHashCCode : List (BitVec 32) := [
  0x00000073#32]
theorem nodeHashC_at : CodeAt signImage 0x45d8#64 nodeHashCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
theorem nodeHashC_fetch (s : MachineState) (h : s.pc = 0x45d8) :
    fetch signImage s = some (.base (.ECALL)) := by
  rw [CodeAt.fetch_at nodeHashC_at 0 0x00000073#32 rfl s h];rfl

def testWinACode : List (BitVec 32) := [
  0x38051063#32]
shrincs_block testWinARun := symRun {noAlias := true} testWinACode 0x294c#64 1
theorem testWinA_at : CodeAt signImage 0x294c#64 testWinACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testWinBCode : List (BitVec 32) := [
  0x0e051e63#32]
shrincs_block testWinBRun := symRun {noAlias := true} testWinBCode 0x2bd0#64 1
theorem testWinB_at : CodeAt signImage 0x2bd0#64 testWinBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testWinCCode : List (BitVec 32) := [
  0x30051e63#32]
shrincs_block testWinCRun := symRun {noAlias := true} testWinCCode 0x470c#64 1
theorem testWinC_at : CodeAt signImage 0x470c#64 testWinCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testWin (j : Site) : Result :=
  match j with
  | .lead => testWinARun.res
  | .drain => testWinBRun.res
  | .late => testWinCRun.res

def useSkipACode : List (BitVec 32) := [
  0x0026a637#32, 0x17063503#32, 0xfff50593#32, 0x16b63823#32,
  0x00a035b3#32, 0xfff58593#32, 0x00058337#32, 0x62030313#32,
  0x000593b7#32, 0xff038393#32, 0x00286e37#32, 0x180e0e13#32,
  0x178a3503#32, 0x00059463#32]
shrincs_block useSkipARun := symRun {noAlias := true} useSkipACode 0x2950#64 14
theorem useSkipA_at : CodeAt signImage 0x2950#64 useSkipACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def useSkipBCode : List (BitVec 32) := [
  0x0026a637#32, 0x17063503#32, 0xfff50593#32, 0x16b63823#32,
  0x00a035b3#32, 0xfff58593#32, 0x00058337#32, 0x62030313#32,
  0x000593b7#32, 0xff038393#32, 0x00286e37#32, 0x180e0e13#32,
  0x178a3503#32, 0x00059463#32]
shrincs_block useSkipBRun := symRun {noAlias := true} useSkipBCode 0x2bd4#64 14
theorem useSkipB_at : CodeAt signImage 0x2bd4#64 useSkipBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def useSkipCCode : List (BitVec 32) := [
  0x0026a637#32, 0x17063503#32, 0xfff50593#32, 0x16b63823#32,
  0x00a03533#32, 0xfff50513#32, 0x00051863#32]
shrincs_block useSkipCRun := symRun {noAlias := true} useSkipCCode 0x4710#64 7
theorem useSkipC_at : CodeAt signImage 0x4710#64 useSkipCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def useSkip (j : Site) : Result :=
  match j with
  | .lead => useSkipARun.res
  | .drain => useSkipBRun.res
  | .late => useSkipCRun.res

def wrongCarryACode : List (BitVec 32) := [
  0x00000593#32, 0x178a3503#32, 0x06000a63#32]
shrincs_block wrongCarryARun := symRun {noAlias := true} wrongCarryACode 0x290c#64 3
theorem wrongCarryA_at : CodeAt signImage 0x290c#64 wrongCarryACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def wrongCarryBCode : List (BitVec 32) := [
  0x00000593#32, 0x178a3503#32, 0x06000a63#32]
shrincs_block wrongCarryBRun := symRun {noAlias := true} wrongCarryBCode 0x2b90#64 3
theorem wrongCarryB_at : CodeAt signImage 0x2b90#64 wrongCarryBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def wrongCarryCCode : List (BitVec 32) := [
  0x00000513#32, 0x04000c63#32]
shrincs_block wrongCarryCRun := symRun {noAlias := true} wrongCarryCCode 0x46d0#64 2
theorem wrongCarryC_at : CodeAt signImage 0x46d0#64 wrongCarryCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def wrongCarry (j : Site) : Result :=
  match j with
  | .lead => wrongCarryARun.res
  | .drain => wrongCarryBRun.res
  | .late => wrongCarryCRun.res

def testCountACode : List (BitVec 32) := [
  0x32050c63#32]
shrincs_block testCountARun := symRun {noAlias := true} testCountACode 0x2988#64 1
theorem testCountA_at : CodeAt signImage 0x2988#64 testCountACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testCountBCode : List (BitVec 32) := [
  0x06050a63#32]
shrincs_block testCountBRun := symRun {noAlias := true} testCountBCode 0x2c0c#64 1
theorem testCountB_at : CodeAt signImage 0x2c0c#64 testCountBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testCountCCode : List (BitVec 32) := [
  0x002865b7#32, 0x1785b583#32, 0x04058263#32]
shrincs_block testCountCRun := symRun {noAlias := true} testCountCCode 0x472c#64 3
theorem testCountC_at : CodeAt signImage 0x472c#64 testCountCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testCount (j : Site) : Result :=
  match j with
  | .lead => testCountARun.res
  | .drain => testCountBRun.res
  | .late => testCountCRun.res

def testStopACode : List (BitVec 32) := [
  0x2e059663#32]
shrincs_block testStopARun := symRun {noAlias := true} testStopACode 0x298c#64 1
theorem testStopA_at : CodeAt signImage 0x298c#64 testStopACode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testStopBCode : List (BitVec 32) := [
  0x06059463#32]
shrincs_block testStopBRun := symRun {noAlias := true} testStopBCode 0x2c10#64 1
theorem testStopB_at : CodeAt signImage 0x2c10#64 testStopBCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testStopCCode : List (BitVec 32) := [
  0x2e051c63#32]
shrincs_block testStopCRun := symRun {noAlias := true} testStopCCode 0x4738#64 1
theorem testStopC_at : CodeAt signImage 0x4738#64 testStopCCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def testStop (j : Site) : Result :=
  match j with
  | .lead => testStopARun.res
  | .drain => testStopBRun.res
  | .late => testStopCRun.res

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 430000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {j : Site} {s t u v : MachineState} {l : ℕ} {p : Pos} {pair : Node × Node}

def Site.choose {α : Type} (j : Site) (a b c : α) : α :=
  match j with
  | .lead => a
  | .drain => b
  | .late => c

def leftNode (j : Site) (s : MachineState) : Triple :=
  ⟨s.getReg (j.choose .x12 .x10 .x10),s.getReg (j.choose .x10 .x12 .x11),0⟩

def rightNode (j : Site) (s : MachineState) : Triple :=
  ⟨s.getReg .x15,s.getReg (j.choose .x11 .x11 .x12),0⟩

def header (s : MachineState) : Word :=
  ((s.getReg .x13 <<< 8) ||| (s.getReg .x16 <<< 47) ||| (s.getReg .x17 <<< 10)) + 8#64

def packet (j : Site) (s : MachineState) :=
  Levels.words (header s) 0 (leftNode j s) (rightNode j s)

def packetBase (j : Site) := j.fp + 18446744073709551416#64

structure Payload (s : MachineState) (j : Site) (p : Pos) (l : ℕ) (pair : Node × Node) : Prop where
  pc : s.pc = j.pc 0x27a8 0x4564
  fp : s.getReg .x8 = j.fp
  bound : j ≠ .late → s.getReg .x19 = 16773888#64
  mask : j ≠ .late → s.getReg .x22 = 65535#64
  arg : s.getReg .x13 = addr l
  scale : s.getReg .x14 = addr l <<< 3
  leaf : (s.getReg .x16).toNat = HT.leaf p l
  tree : (s.getReg .x17).toNat = HT.tree p l
  lhs : (leftNode j s).Holds pair.1
  rhs : (rightNode j s).Holds pair.2

theorem payload_value (h : Payload s j p l pair) (hl : l < 4) :
    S2795.Wire.packWords 8 (packet j s) = HT.wordBlock p l 0 pair := by
  have tag : (s.getReg .x13 <<< 8).toNat = 256*l := by
    rw [h.arg];interval_cases l <;> decide
  have extra : wordExtra (addr (8*l)) 0 = 0 := by
    unfold wordExtra
    rw [show (0:Word) <<< 5 = 0#64 from rfl,BitVec.and_zero];rfl
  have add : (s.getReg .x13 <<< 8) ||| (s.getReg .x17 <<< 10) =
      (s.getReg .x13 <<< 8) + (s.getReg .x17 <<< 10) := by
    rw [BitVec.toNat_eq,concatenate _ _ 10 54 rfl (by omega),BitVec.toNat_add,
      BitVec.toNat_shiftLeft (x:=s.getReg .x17),Nat.shiftLeft_eq,tag,h.tree]
    have := Address.tree_lt p l
    omega
  have hh : header s = wordHead (s.getReg .x13 <<< 8) (s.getReg .x17) (s.getReg .x16) := by
    rw [header,wordHead,← add,BitVec.or_comm (s.getReg .x13 <<< 8),BitVec.or_assoc]
  have off : (addr (8*l)).toNat = 8*l := by rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have packed := word_block (pair:=pair) hl tag h.tree h.leaf off
    (show (0:Word).toNat = 0 from rfl) (by decide) h.lhs h.rhs
  rw [extra,← hh] at packed
  exact packed

def sent (j : Site) (s : MachineState) := (askNodes j).toState s

theorem send_mem (fp : s.getReg .x8 = j.fp) (a : Word) :
    (sent j s).getMem a = storeBlock s (packetBase j) (packet j s) a := by
  cases j
  all_goals simp only [sent,Result.toState_getMem,askNodes,askNodesARun.res,askNodesBRun.res,
    askNodesCRun.res,memEval,Addr.eval,E.eval,BinOp.eval,fp,storeBlock,packet,Levels.words,
    header,leftNode,rightNode,Site.choose,mix40,mix41,
    show 0#64 <<< 41 = 0#64 from rfl,show 0#64 <<< 40 = 0#64 from rfl,
    show (0 : Word) = 0#64 from rfl,BitVec.zero_or,BitVec.or_zero];rfl

theorem sending (h : Payload s j p l pair) :
    Steps signImage s 29 29 (sent j s) ∧ RegsPreserved modified s (sent j s) ∧
    (sent j s).getReg .x10 = packetBase j ∧ (sent j s).getReg .x11 = 64 ∧
    (sent j s).getReg .x12 = resultBase j ∧ (sent j s).getReg .x5 = 0 ∧
    fetch signImage (sent j s) = some (.base .ECALL) := by
  have ho : (askNodes j).obligs s := by
    cases j <;> simp only [Result.obligs,askNodes,askNodesARun.res,askNodesBRun.res,
      askNodesCRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.fp] <;> decide
  have p1 : (sent j s).getReg .x10 = s.getReg .x8 + 18446744073709551416#64 := by cases j <;> rfl
  have p2 : (sent j s).getReg .x12 = s.getReg .x8 + 18446744073709551480#64 := by cases j <;> rfl
  rw [h.fp] at p1 p2
  cases j
  · exact ⟨symRun_sound askNodesARun askNodesA_at _ h.pc ho,SymState.regsPreserved rfl _ _,
      p1,rfl,p2,rfl,nodeHashA_fetch _ rfl⟩
  · exact ⟨symRun_sound askNodesBRun askNodesB_at _ h.pc ho,SymState.regsPreserved rfl _ _,
      p1,rfl,p2,rfl,nodeHashB_fetch _ rfl⟩
  · exact ⟨symRun_sound askNodesCRun askNodesC_at _ h.pc ho,SymState.regsPreserved rfl _ _,
      p1,rfl,p2,rfl,nodeHashC_fetch _ rfl⟩

def OutsideInput (j : Site) (q : Word) :=
  q.toNat < (packetBase j).toNat ∨ (resultBase j).toNat+32 ≤ q.toNat

structure Answered (s : MachineState) (j : Site) (l : ℕ) (u : MachineState) (x : Answer)
    : Prop extends InCheck u j l x where
  regs : RegsPreserved modified s u
  keep : ∀ q, OutsideInput j q → u.getMem q = s.getMem q

theorem send_hash (h : Payload s j p l pair) (hl : l < 4) :
    Within signImage s (ask (HT.wordBlock p l 0 pair)) 159 (Answered s j l) := by
  obtain ⟨run,regs,p₁,p₂,p₃,p₅,fetch⟩ := sending h
  have valid : hashArgumentsValid (sent j s) = true := by
    apply hashArgumentsValid_of _ _ _ 1 p₁ p₂ p₃ (by decide)
    all_goals cases j <;> decide
  have hash : hashInput (sent j s) = asQuery (HT.wordBlock p l 0 pair) := by
    rw [read_block (send_mem h.fp) _ _ p₁ p₂,payload_value h hl]
    all_goals cases j <;> decide
  refine (SimRun.steps_then run (SimRun.of_hash fetch p₅ valid hash)).conseq (by decide) ?_
  rintro u x fee ⟨cost,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw := writeHash_getMem_words (sent j s) x
  rw [p₃] at hw
  have saved (r : Reg) (ok : r ∉ modified) :=
    (writeHash_getReg (sent j s) x r).trans (regs r ok)
  refine ⟨⟨⟨(writeHash_pc _ _).trans ?_,(saved _ (by decide)).trans h.fp,
    fun ne => (saved _ (by decide)).trans (h.bound ne),
    fun ne => (saved _ (by decide)).trans (h.mask ne),?_,?_,hw.1,?_,?_⟩,saved,?_⟩,le_rfl⟩
  · cases j <;> rfl
  · rw [writeHash_getReg];cases j <;> exact h.arg
  · rw [writeHash_getReg];cases j <;> exact h.scale
  · cases j <;> exact hw.2.1
  · cases j <;> exact hw.2.2.1
  · intro q away
    rw [writeHash_getMem_ne,send_mem h.fp,storeBlock]
    · repeat' rw [if_neg (by intro e;subst q;cases j <;> exact absurd away (by unfold OutsideInput;decide))]
    all_goals rw [p₃];intro e;subst q;cases j <;> exact absurd away (by unfold OutsideInput;decide)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open AVL AVL.Unwind
variable {j : Site} {s t u v : MachineState} {l a d : ℕ} {p : Pos} {pair : Node × Node}

structure Common (s : MachineState) (j : Site) : Prop where
  fp : s.getReg .x8 = j.fp
  bound : j ≠ .late → s.getReg .x19 = 16773888#64
  mask : j ≠ .late → s.getReg .x22 = 65535#64
  leaf : j ≠ .late → s.getReg .x6 = 362016#64
  tree : j ≠ .late → s.getReg .x7 = 364528#64
  vals : j ≠ .late → s.getReg .x26 = 3288464#64

structure AtRead (s : MachineState) (j : Site) (l a d : ℕ) : Prop extends Common s j where
  pc : s.pc = j.pc 0x2774 0x4518
  arg : s.getReg .x13 = addr l
  lhs : s.getReg (j.choose .x10 .x12 .x25) = addr (valueAt a)
  rhs : s.getReg (j.choose .x11 .x11 .x12) = addr d

structure Nodes (s : MachineState) (p : Pos) (l a d : ℕ) (pair : Node × Node) : Prop where
  left : SignerInsert.Value s a pair.1
  right : SignerInsert.Value s d pair.2
  leaf : (s.getMem (addr (362016+8*l))).toNat = HT.leaf p l
  tree : (s.getMem (addr (364528+8*l))).toNat = HT.tree p l

theorem childAt (a : ℕ) :
    ((addr a <<< 5) - (addr a <<< 3)) + 3288464#64 = addr (valueAt a) := by
  rw [BitVec.add_comm];exact SignerInsert.childAddr a

theorem shifts (hl : l < 4) :
    (addr l <<< 3) + 362016#64 = addr (362016+8*l) ∧
    (addr l <<< 3) + 364528#64 = addr (364528+8*l) ∧
    362016#64 + (addr l <<< 3) = addr (362016+8*l) ∧
    364528#64 + (addr l <<< 3) = addr (364528+8*l) := by
  interval_cases l <;> decide

theorem AtRead.obligations (h : AtRead s j l a d) (hl : l < 4) (ha : a < 160000) (hd : d < 160000) :
    (readNodes j).obligs s := by
  have hp := h.lhs
  have hq := h.rhs
  have sm := shifts hl
  have vl : accessValid (addr (362016+8*l)) 8 = true := by interval_cases l <;> decide
  have vt : accessValid (addr (364528+8*l)) 8 = true := by interval_cases l <;> decide
  have xa : addr (valueAt a)+8#64 = addr (valueAt a+8) := Walk.plus _ 8
  have ya : addr (valueAt d)+8#64 = addr (valueAt d+8) := Walk.plus _ 8
  have yb : ((addr d <<< 5) - (addr d <<< 3)) + 3288472#64 = addr (valueAt d+8) := by
    rw [← ya,← childAt,BitVec.add_assoc];rfl
  cases j
  all_goals simp only [Site.choose] at hp hq
  all_goals simp only [readNodes,Result.obligs,readNodesARun.res,readNodesBRun.res,readNodesCRun.res,
    Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.arg,hp,hq,show (3#64).toNat % 64 = 3 from rfl,
    show (5#64).toNat % 64 = 5 from rfl]
  all_goals try rw [h.leaf (by decide),h.tree (by decide),h.vals (by decide)]
  all_goals simp only [BitVec.add_zero,sm.1,sm.2.1,sm.2.2.1,sm.2.2.2,SignerInsert.childAddr,
    childAt,xa,ya,yb,(valueValid ha).1.valid,(valueValid ha).2.1.valid,(valueValid hd).1.valid,
    (valueValid hd).2.1.valid,vl,vt,and_self]

theorem AtRead.payload (h : AtRead s j l a d) (hl : l < 4) (ha : a < 160000) (hd : d < 160000)
    (data : Nodes s p l a d pair) :
    ∃ u, Test s u 19 ∧ Payload u j p l pair := by
  let u := (readNodes j).toState s
  have ob := h.obligations hl ha hd
  have r : Test s u 19 := by
    cases j
    · exact ⟨⟨_,_,symRun_sound readNodesARun readNodesA_at s h.pc ob,by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound readNodesBRun readNodesB_at s h.pc ob,by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound readNodesCRun readNodesC_at s h.pc ob,by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
  refine ⟨u,r,by cases j <;> rfl,(r.regs _ (by decide)).trans h.fp,
    fun z => (r.regs _ (by decide)).trans (h.bound z),
    fun z => (r.regs _ (by decide)).trans (h.mask z),by cases j <;> exact h.arg,?_,?_,?_,?_,?_⟩
  · rw [← h.arg];cases j <;> rfl
  · rw [← data.leaf]
    cases j
    all_goals simp only [u,readNodes,Result.toState_getReg,readNodesARun.res,readNodesBRun.res,
      readNodesCRun.res,RegFile.get,E.eval,BinOp.eval,h.arg,show (3#64).toNat % 64 = 3 from rfl]
    all_goals first | rw [h.leaf (by decide),(shifts hl).2.2.1] | rw [(shifts hl).1]
  · rw [← data.tree]
    cases j
    all_goals simp only [u,readNodes,Result.toState_getReg,readNodesARun.res,readNodesBRun.res,
      readNodesCRun.res,RegFile.get,E.eval,BinOp.eval,h.arg,show (3#64).toNat % 64 = 3 from rfl]
    all_goals first | rw [h.tree (by decide),(shifts hl).2.2.2] | rw [(shifts hl).2.1]
  · have lhs : leftNode j u = SignerInsert.nodeAt s (valueAt a) := by
      have eq : leftNode j u =
          ⟨s.getMem (s.getReg (j.choose .x10 .x12 .x25)),
            s.getMem (s.getReg (j.choose .x10 .x12 .x25) + 8#64),0⟩ := by cases j <;> rfl
      rw [eq,h.lhs,show addr (valueAt a)+8#64 = addr (valueAt a+8) from Walk.plus _ 8];rfl
    rw [lhs];exact data.left
  · have q := h.rhs
    have rhs : rightNode j u = SignerInsert.nodeAt s (valueAt d) := by
      have ya : addr (valueAt d)+8#64 = addr (valueAt d+8) := Walk.plus _ 8
      have yb : ((addr d <<< 5) - (addr d <<< 3)) + 3288472#64 = addr (valueAt d+8) := by
        rw [← ya,← childAt,BitVec.add_assoc];rfl
      cases j
      all_goals simp only [Site.choose] at q
      all_goals simp only [rightNode,Site.choose,u,readNodes,Result.toState_getReg,readNodesARun.res,
        readNodesBRun.res,readNodesCRun.res,RegFile.get,E.eval,BinOp.eval,q,
        show (3#64).toNat % 64 = 3 from rfl,show (5#64).toNat % 64 = 5 from rfl]
      all_goals first | rw [h.vals (by decide),SignerInsert.childAddr,ya];rfl | rw [childAt,yb];rfl
    rw [rhs];exact data.right

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {j : Site} {s t u v : MachineState} {l n k target : ℕ} {x : Answer}

def Site.zero (j : Site) : Word :=
  match j with
  | .lead => 0x2cc0 | .drain => 0x2c80 | .late => 0x4778

def Site.stop (j : Site) : Word := if j = .late then 0x4a30 else 0x2c78
def Site.success (j : Site) : Word := if j = .late then 0x4a28 else 0x2ccc
def Site.nextPC (j : Site) : Word := j.pc 0x2990 0x473c
def Site.flag (j : Site) : Reg := if j = .late then .x10 else .x11
def Site.count (j : Site) : Reg := if j = .late then .x11 else .x10

def failPC (j : Site) (n : ℕ) (stop : Bool) :=
  if stop then j.stop else if n = 0 then j.zero else j.nextPC

structure Roots (s : MachineState) (j : Site) : Prop where
  leaf : j ≠ .late → s.getReg .x6 = 362016#64
  tree : j ≠ .late → s.getReg .x7 = 364528#64
  link : j ≠ .late → s.getReg .x28 = 2646400#64

structure RetBudget (s : MachineState) (j : Site) (n : ℕ) : Prop where
  counter : j ≠ .late → s.getReg .x20 = 2646016#64
  left : s.getMem 2646392 = addr n
  small : n < 2^64

structure Routed (s : MachineState) (j : Site) (n : ℕ) (stop : Bool) : Prop extends Roots s j where
  pc : s.pc = if stop then j.pc 0x298c 0x4738 else j.pc 0x2988 0x472c
  status : s.getReg j.flag = if stop then (-1 : Word) else 0
  count : j ≠ .late → s.getReg .x10 = addr n

theorem testWin_case {ok : Bool} (pc : s.pc = j.pc 0x294c 0x470c)
    (flag : s.getReg .x10 = Rank.resultWord ok) :
    ∃ t, Test s t 1 ∧ t.pc = if ok then j.success else j.pc 0x2950 0x4710 := by
  let t := (testWin j).toState s
  have eq : t.pc = if s.getReg .x10 != 0#64 then j.success else j.pc 0x2950 0x4710 := by
    cases j <;> rfl
  refine ⟨t,?_,?_⟩
  · cases j
    · exact ⟨⟨_,_,symRun_sound testWinARun testWinA_at s pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound testWinBRun testWinB_at s pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound testWinCRun testWinC_at s pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
  · rw [eq,flag];cases ok <;> rfl

theorem wrong (h : RetBudget s j n) (r : Roots s j) (pc : s.pc = j.pc 0x290c 0x46d0) :
    ∃ t, Test s t 3 ∧ Routed t j n false := by
  have ob : (wrongCarry j).obligs s := by
    cases j
    all_goals simp only [Result.obligs,wrongCarry,wrongCarryARun.res,wrongCarryBRun.res,
      wrongCarryCRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    all_goals rw [h.counter (by decide)];decide
  let t := (wrongCarry j).toState s
  have test : Test s t 3 := by
    cases j
    · exact ⟨⟨_,_,symRun_sound wrongCarryARun wrongCarryA_at s pc ob,by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound wrongCarryBRun wrongCarryB_at s pc ob,by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound wrongCarryCRun wrongCarryC_at s pc ob,by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
  refine ⟨t,test,⟨fun k => (test.regs _ (by decide)).trans (r.leaf k),
    fun k => (test.regs _ (by decide)).trans (r.tree k),
    fun k => (test.regs _ (by decide)).trans (r.link k)⟩,?_,?_,?_⟩
  · cases j <;> rfl
  · cases j <;> rfl
  · intro early
    have eq : t.getReg .x10 = s.getMem (s.getReg .x20 + 376#64) := by
      cases j <;> first | contradiction | rfl
    rw [eq,h.counter early];exact h.left

theorem budget_zero (n : ℕ) (h : n < 2^64) : addr n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq,addr,bv_ofNat_toNat_of_lt h];rfl

theorem stopBranch {stop : Bool} (pc : s.pc = j.pc 0x298c 0x4738)
    (flag : s.getReg j.flag = if stop then (-1:Word) else 0) :
    ∃ t, Test s t 1 ∧ t.pc = (if stop then j.stop else j.nextPC) ∧
      t.getReg = s.getReg := by
  let t := (testStop j).toState s
  have eq : t.pc = if s.getReg j.flag != 0#64 then j.stop else j.nextPC := by cases j <;> rfl
  refine ⟨t,?_,?_,?_⟩
  · cases j
    · exact ⟨⟨_,_,symRun_sound testStopARun testStopA_at s pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound testStopBRun testStopB_at s pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound testStopCRun testStopC_at s pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
  · rw [eq,flag];cases stop <;> rfl
  · funext r
    cases j <;> cases r <;> rfl
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {j : Site} {s t u v : MachineState} {l n k target : ℕ} {x : Answer}

theorem countBranch (h : RetBudget s j n) (r : Routed s j n false) :
    ∃ t, Test s t 3 ∧ t.pc = (if n = 0 then j.zero else j.pc 0x298c 0x4738) ∧
      t.getReg j.flag = 0 ∧ (j ≠ .late → t.getReg .x10 = addr n) := by
  let t := (testCount j).toState s
  have run : Test s t 3 := by
    cases j
    · exact ⟨⟨_,_,symRun_sound testCountARun testCountA_at s r.pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound testCountBRun testCountB_at s r.pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
    · exact ⟨⟨_,_,symRun_sound testCountCRun testCountC_at s r.pc (by trivial),by decide,by decide⟩,
        SymState.regsPreserved rfl _ _,rfl⟩
  have val : t.getReg j.count = addr n := by
    cases j
    · exact r.count (by decide)
    · exact r.count (by decide)
    · exact h.left
  have eq : t.pc = if t.getReg j.count == 0#64 then j.zero else j.pc 0x298c 0x4738 := by
    cases j <;> rfl
  refine ⟨t,run,?_,?_,?_⟩
  · simp only [eq,val,beq_iff_eq,budget_zero n h.small]
  · cases j <;> exact r.status
  · intro ne;cases j <;> first | contradiction | exact val

theorem Roots.test {cost : ℕ} (h : Roots s j) (run : Test s t cost) : Roots t j :=
  ⟨fun ne => (run.regs _ (by decide)).trans (h.leaf ne),
    fun ne => (run.regs _ (by decide)).trans (h.tree ne),
    fun ne => (run.regs _ (by decide)).trans (h.link ne)⟩

theorem Routed.finish {stop : Bool} (r : Routed s j n stop) (h : RetBudget s j n) :
    ∃ t, Test s t 4 ∧ t.pc = failPC j n stop ∧ Roots t j ∧
      (j ≠ .late → t.getReg .x10 = addr n) := by
  cases stop
  · obtain ⟨u,a,p,b,c⟩ := countBranch h r
    by_cases zero : n = 0
    · exact ⟨_,a.bound (by decide),by simpa only [failPC,Bool.false_eq_true,if_false,zero,if_true] using p,
        r.toRoots.test a,c⟩
    · rw [if_neg zero] at p
      obtain ⟨t,d,e,f⟩ := stopBranch (stop:=false) p b
      exact ⟨_,a.trans d,by simpa only [failPC,Bool.false_eq_true,if_false,zero] using e,
        r.toRoots.test (a.trans d),fun ne => (congrFun f _).trans (c ne)⟩
  · obtain ⟨t,d,e,f⟩ := stopBranch (stop:=true) (show s.pc = j.pc 0x298c 0x4738 from r.pc) r.status
    exact ⟨_,d.bound (by decide),e,r.toRoots.test d,fun ne => (congrFun f _).trans (r.count ne)⟩

def skipFlag (k : ℕ) : Word := (if (0#64).ult (addr k) then 1 else 0) + 18446744073709551615#64

theorem skipFlag_eq (small : k < 2^64) :
    skipFlag k = (if k == 0 then (-1:Word) else 0) := by
  unfold skipFlag
  simp only [BitVec.ult_iff_toNat_lt,show (0#64).toNat = 0 from rfl,addr,bv_ofNat_toNat_of_lt small,
    beq_iff_eq]
  by_cases z : k = 0
  · subst k;rfl
  · rw [if_neg z,if_pos (Nat.pos_of_ne_zero z)];rfl

theorem skipDecrement (small : k < 2^64) (pos : k ≠ 0) :
    addr k + 18446744073709551615#64 = addr (k-1) := by
  rw [BitVec.toNat_eq,BitVec.toNat_add,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

structure Skipped (s t : MachineState) (j : Site) (n k : ℕ) : Prop where
  run : ∃ i, Steps signImage s i i t ∧ i ≤ 14
  regs : Fixed s t
  next : Routed t j n (k == 0)
  left : k ≠ 0 → t.getMem 2531696 = addr (k-1)
  keep : ∀ q, q ≠ 2531696 → t.getMem q = s.getMem q

def skipTemps : List Reg := [.x6,.x7,.x10,.x11,.x12,.x28]

theorem denied (h : RetBudget s j n) (pc : s.pc = j.pc 0x2950 0x4710)
    (skip : s.getMem 2531696 = addr k) (small : k < 2^64) :
    Skipped s ((useSkip j).toState s) j n k := by
  let t := (useSkip j).toState s
  have ob : (useSkip j).obligs s := by
    cases j
    all_goals simp only [Result.obligs,useSkip,useSkipARun.res,useSkipBRun.res,
      useSkipCRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    all_goals try rw [h.counter (by decide)]
    all_goals decide
  have reg : RegsPreserved skipTemps s t := by cases j <;> exact SymState.regsPreserved rfl _ _
  have mem (q : Word) : t.getMem q =
      if q = 2531696 then addr k + 18446744073709551615#64 else s.getMem q := by
    rw [← skip];cases j <;> rfl
  have flag : t.getReg j.flag = skipFlag k := by
    unfold skipFlag;rw [← skip];cases j <;> rfl
  have jump : t.pc = if t.getReg j.flag != 0#64 then j.pc 0x298c 0x4738 else j.pc 0x2988 0x472c :=
    by
      cases j <;> simp only [t,useSkip,Result.toState_getReg,Result.toState_pc,useSkipARun.res,
        useSkipBRun.res,useSkipCRun.res,Site.flag,Site.pc,RegFile.get,E.eval,BinOp.eval,CmpOp.eval] <;> rfl
  rw [skipFlag_eq small] at flag
  refine ⟨?_,?_,⟨⟨?_,?_,?_⟩,?_,flag,?_⟩,?_,fun q off => (mem q).trans (if_neg off)⟩
  · cases j
    · exact ⟨14,symRun_sound useSkipARun useSkipA_at s pc ob,by decide⟩
    · exact ⟨14,symRun_sound useSkipBRun useSkipB_at s pc ob,by decide⟩
    · exact ⟨7,symRun_sound useSkipCRun useSkipC_at s pc ob,by decide⟩
  · intro r p z;apply reg;revert p z;cases r <;> decide
  · intro early
    cases j
    case late => exact (early rfl).elim
    all_goals simp only [useSkip,Result.toState_getReg,useSkipARun.res,useSkipBRun.res,RegFile.get,E.eval]
  · intro early
    cases j
    case late => exact (early rfl).elim
    all_goals simp only [useSkip,Result.toState_getReg,useSkipARun.res,useSkipBRun.res,RegFile.get,E.eval]
  · intro early
    cases j
    case late => exact (early rfl).elim
    all_goals simp only [useSkip,Result.toState_getReg,useSkipARun.res,useSkipBRun.res,RegFile.get,E.eval]
  · change t.pc = _
    rw [jump,flag]
    cases (k == 0) <;> rfl
  · intro early
    have eq : t.getReg .x10 = s.getMem (s.getReg .x20 + 376#64) := by
      cases j
      case late => exact (early rfl).elim
      all_goals simp only [t,useSkip,Result.toState_getReg,useSkipARun.res,useSkipBRun.res,
        RegFile.get,E.eval,BinOp.eval]
    rw [eq,h.counter early];exact h.left
  · intro ne
    change t.getMem 2531696 = _
    rw [mem,if_pos rfl,skipDecrement small ne]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {j : Site} {s t u v : MachineState} {l n k target : ℕ} {x : Answer}

def actualCost (l target : ℕ) (x : Answer) :=
  112 + if (Contest.hit l target x).isSome then 2788 else 0

def JPC (j : Site) (l n k target : ℕ) (x : Answer) :=
  if judge l target x then j.success else failPC j n ((judge l target).stop k x)

structure Decided (s : MachineState) (j : Site) (l n k target : ℕ) (x : Answer)
    (u : MachineState) : Prop where
  pc : u.pc = JPC j l n k target x
  regs : Fixed s u
  keep : ∀ q, Rank.outsideStack j.base q → NotDigits q → q ≠ 2531696 → u.getMem q = s.getMem q
  success : ∀ ds, Contest.hit l target x = some ds → Digits u l ds
  retry : (judge l target).ok x = false → (judge l target).stop k x = false →
    u.getMem 2531696 = addr ((judge l target).left k x) ∧ Roots u j ∧
    (j ≠ .late → u.getReg .x10 = addr n)

structure Counts (s : MachineState) (j : Site) (n k : ℕ) : Prop extends RetBudget s j n where
  skip : s.getMem 2531696 = addr k
  ok : k < 2^64

theorem Counts.transmit (h : Counts s j n k) (regs : Fixed s t)
    (mem : ∀ q, Rank.outsideStack j.base q → NotDigits q → t.getMem q = s.getMem q) :
    Counts t j n k :=
  ⟨⟨fun ne => (regs _ (by decide) (by decide : Reg.x20 ≠ .x1)).trans (h.counter ne),
    (mem _ (by cases j <;> unfold Rank.outsideStack <;> decide) (by unfold NotDigits;decide)).trans h.left,
    h.small⟩,(mem _ (by cases j <;> unfold Rank.outsideStack <;> decide)
      (by unfold NotDigits;decide)).trans h.skip,h.ok⟩

theorem Test.counts {cost : ℕ} (r : Test s t cost) (h : Counts s j n k) : Counts t j n k :=
  h.transmit (.ofRegs r.regs) (fun _ _ _ => congrFun r.mem _)

theorem Digits.keep {ds : List ℕ} (h : Digits s l ds)
    (m : ∀ q, q.toNat < 2531696 → t.getMem q = s.getMem q) (hl : l < 4) : Digits t l ds := by
  constructor;intro i hi
  have b : i < 22 := by interval_cases l <;> norm_num [L] at hi <;> omega
  have small : (Rank.digs i).toNat < 2531696 := by
    unfold Rank.digs cell
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show Rank.digsBase.toNat = 1887312 by rfl];omega
  rw [m _ small];exact h.read _ hi

theorem missed (h : Counts s j n k) (roots : Roots s j) (pc : s.pc = j.pc 0x290c 0x46d0)
    (miss : Contest.hit l target x = none) :
    ∃ t i c, Steps signImage s i c t ∧ i ≤ 7 ∧ c ≤ 7 ∧ Decided s j l n k target x t := by
  obtain ⟨v,a,route⟩ := wrong h.toRetBudget roots pc
  obtain ⟨t,b,z,r,g⟩ := route.finish (a.counts h).toRetBudget
  have u := a.trans b
  obtain ⟨_,_,run,hi,hc⟩ := u.run
  refine ⟨_,_,_,run,hi,hc,?_,.ofRegs u.regs,fun _ _ _ _ => congrFun u.mem _,?_,?_⟩
  · simpa only [JPC,judge,miss,Option.any_none,Bool.false_eq_true,if_false,S2769.Judge.stop,
      Bool.false_and] using z
  · intro ds eq;rw [miss] at eq;contradiction
  · intro _ _
    exact ⟨by simpa [judge,S2769.Judge.left,miss] using (u.counts h).skip,r,g⟩

theorem afterRank {ds : List ℕ} (hl : l < 4) (h : Counts s j n k)
    (hitEq : Contest.hit l target x = some ds) (rank : RankPost s u j l ds) :
    ∃ t i c, Steps signImage u i c t ∧ i ≤ 19 ∧ c ≤ 19 ∧ Decided s j l n k target x t := by
  have hu := h.transmit rank.regs rank.mem
  obtain ⟨v,a,p⟩ := testWin_case rank.pc rank.ok
  have fixed := rank.regs.trans (.ofRegs a.regs)
  have mem : ∀ q, Rank.outsideStack j.base q → NotDigits q → v.getMem q = s.getMem q :=
    fun q e d => (congrFun a.mem _).trans (rank.mem q e d)
  have data : Digits v l ds := rank.read.keep (fun _ _ => congrFun a.mem _) hl
  split at p
  · rename_i good
    obtain ⟨_,_,run,hi,hc⟩ := (a.bound (show 1 ≤ 19 by decide)).run
    refine ⟨_,_,_,run,hi,hc,?_,fixed,fun q e d _ => mem q e d,?_,?_⟩
    · simpa [JPC,judge,hitEq,good] using p
    · intro ds' eq;rw [hitEq] at eq;cases eq;exact data
    · simp [judge,hitEq,good]
  · rename_i bad
    have hv := a.counts hu
    have skip := denied hv.toRetBudget p hv.skip hv.ok
    have rem : RetBudget ((useSkip j).toState v) j n :=
      ⟨fun ne => (skip.regs _ (by decide) (by decide : Reg.x20 ≠ .x1)).trans (hv.counter ne),
        (skip.keep _ (by decide)).trans hv.left,hv.small⟩
    obtain ⟨t,b,z,r,g⟩ := skip.next.finish rem
    obtain ⟨_,_,sa,ka,ca⟩ := a.run
    obtain ⟨_,sb,kb⟩ := skip.run
    obtain ⟨_,_,sc,kc,cc⟩ := b.run
    have m (q : Word) (ne : q ≠ 2531696) : t.getMem q = v.getMem q :=
      (congrFun b.mem _).trans (skip.keep q ne)
    refine ⟨_,_,_,(sa.trans sb).trans sc,by omega,by omega,?_,
      (fixed.trans skip.regs).trans (.ofRegs b.regs),fun q e d ne => (m q ne).trans (mem q e d),?_,?_⟩
    · simpa [JPC,judge,S2769.Judge.stop,hitEq,bad] using z
    · intro ds' eq;rw [hitEq] at eq;cases eq
      exact data.keep (fun q h => m q (by intro e;subst q;exact absurd h (by decide))) hl
    · intro _ stop
      have nz : k ≠ 0 := by simpa [judge,S2769.Judge.stop,hitEq,bad] using stop
      refine ⟨?_,r,g⟩
      simpa [judge,S2769.Judge.left,hitEq,bad] using
        (show t.getMem 2531696 = addr (k-1) from (congrFun b.mem _).trans (skip.left nz))

theorem decideOffer (start : InCheck s j l x) (hl : l < 4) (tb : TablesOK s)
    (book : Init.Books s) (sp : s.getReg .x2 = j.sp) (h : Counts s j n k) (roots : Roots s j)
    (tr : s.getMem 11529632 = addr target) (small : target < 2^64) :
    ∃ t i c, Steps signImage s i c t ∧ i ≤ actualCost l target x ∧ c ≤ actualCost l target x ∧
      Decided s j l n k target x t := by
  obtain ⟨u,r,e⟩ := checkRank start hl tb tr small
  obtain ⟨_,_,run,hi,hc⟩ := r.run
  suffices ∃ t i c, Steps signImage u i c t ∧ i+105 ≤ actualCost l target x ∧
      c+105 ≤ actualCost l target x ∧ Decided u j l n k target x t by
    obtain ⟨t,i,c,st,k',c',done⟩ := this
    refine ⟨_,_,_,run.trans st,by omega,by omega,done.pc,
      (Fixed.ofRegs r.regs).trans done.regs,?_,done.success,done.retry⟩
    exact fun q a b ne => (done.keep q a b ne).trans (congrFun r.mem _)
  split at e
  · rename_i yes
    have book' : Init.Books u := book.keep (fun _ _ _ => congrFun r.mem _)
    have sp' : u.getReg .x2 = j.sp := (r.regs _ (by decide)).trans sp
    obtain ⟨v,_,_,a,ka,ca,rank⟩ := unrank e hl (r.tables tb) sp'
      (Nat.mod_lt _ (nx_bounds l hl).1) book'
    have hitEq : Contest.hit l target x = some (wordDigits l (input x % NX l)) := by
      unfold Contest.hit;exact if_pos yes
    obtain ⟨t,_,_,b,kb,cb,done⟩ := afterRank hl (r.counts h) hitEq rank
    rw [actualCost,hitEq]
    refine ⟨_,_,_,a.trans b,?_,?_,done⟩ <;> simp only [Option.isSome_some,if_true] <;> omega
  · rename_i no
    have miss : Contest.hit l target x = none := by unfold Contest.hit;exact if_neg no
    obtain ⟨t,_,_,a,ka,ca,done⟩ := missed (r.counts h) (roots.test r) e miss
    rw [actualCost,miss]
    exact ⟨_,_,_,a,by change _ ≤ 112;omega,by change _ ≤ 112;omega,done⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open AVL AVL.Unwind
variable {j : Site} {s t u v : MachineState} {l n k a d : ℕ}

def packed (a d : ℕ) := (addr d <<< 32) ||| addr a

theorem packed_nat (ha : a < 160000) (hd : d < 160000) : (packed a d).toNat = a + d*2^32 := by
  rw [packed,BitVec.or_comm,concatenate _ _ 32 32 rfl,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  · omega
  · rw [addr,BitVec.toNat_ofNat];omega

theorem packed_eq {q : Word} (ha : a < 160000) (hd : d < 160000)
    (lo : q.toNat % 2^32 = a) (hi : q.toNat / 2^32 = d) : q = packed a d := by
  rw [BitVec.toNat_eq,packed_nat ha hd];omega

theorem packed_lo (ha : a < 160000) (hd : d < 160000) :
    packed a d &&& 0xffffffff#64 = addr a := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,packed_nat ha hd,
    show (0xffffffff#64).toNat = 2^32-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    addr,BitVec.toNat_ofNat];omega

theorem packed_hi (ha : a < 160000) (hd : d < 160000) :
    packed a d >>> 32 = addr d := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,packed_nat ha hd,
    addr,BitVec.toNat_ofNat];omega

theorem addr32 (ha : a < 160000) : (addr a <<< 32) >>> 32 = addr a := by
  rw [BitVec.toNat_eq,bv_shl_shr_toNat _ _ (by decide),addr,BitVec.toNat_ofNat];omega

theorem incr (l : ℕ) : addr l + 1#64 = addr (l+1) := Walk.plus _ 1

def Site.active (j : Site) : Reg := j.choose .x9 .x21 .x19

def Site.changed (j : Site) (l : ℕ) := if j = .late then (-1:Word) else addr l

def Site.start (j : Site) : Word := j.choose 0x273c 0x29b8 0x44dc

def Site.postLoad (j : Site) : Word := j.choose 0x2748 0x29d4 0x44fc

def Site.preTake (j : Site) : Word := j.choose 0x2750 0x29d8 0x450c

structure Start (s : MachineState) (j : Site) (l n a d : ℕ) : Prop extends Common s j where
  pc : s.pc = j.start
  counter : j ≠ .late → s.getReg .x20 = 2646016#64
  gbest : j ≠ .late → s.getReg .x23 = 11530240#64
  level : j ≠ .late → s.getReg .x24 = 1892352#64
  three : j ≠ .late → s.getReg .x25 = 3#64
  front : j = .lead → s.getReg .x10 = packed a d ∧ s.getReg .x21 = 0xffffffff#64
  drain : j = .drain → s.getReg .x12 = addr a ∧ s.getReg .x11 = addr d ∧ s.getReg .x10 = addr (n+1)
  batch : j = .late → s.getReg .x18 = addr a ∧ s.getReg .x12 = addr d ∧
    s.getReg .x25 = addr (valueAt a)
  layer : s.getMem 1891664 = addr l
  count : s.getMem 2646392 = addr (n+1)

def beginTemps (j : Site) := j.active :: modified

structure Begun (s t : MachineState) (j : Site) (l n a d : ℕ) : Prop where
  run : ∃ k, Steps signImage s k k t ∧ k ≤ 21
  regs : RegsPreserved (beginTemps j) s t
  changed : t.getReg j.active = j.changed l
  read : AtRead t j (l+1) a d
  count : t.getMem 2646392 = addr n
  best : t.getMem 11529624 = packed a d
  keep : ∀ q, q ≠ 2646392 → q ≠ 11529624 → t.getMem q = s.getMem q

def begin (j : Site) (s : MachineState) :=
  (takeOne j).toState ((testLeft j).toState ((loadPair j).toState s))

theorem Start.head (h : Start s j l n a d) (hl : l < 3) (ha : a < 160000) :
    let t := (loadPair j).toState s
    (∃ k, Steps signImage s k k t ∧ k ≤ 8) ∧
      t.pc = j.postLoad ∧ RegsPreserved (beginTemps j) s t ∧
      (∀ q, t.getMem q = if q = 11529624 then packed a d else s.getMem q) ∧
      t.getReg (j.choose .x9 .x21 .x13) = addr l := by
  let t := (loadPair j).toState s
  have ob : (loadPair j).obligs s := by
    cases j
    all_goals simp only [loadPair,Result.obligs,loadPairARun.res,loadPairBRun.res,loadPairCRun.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval]
    all_goals try rw [h.level (by decide),h.gbest (by decide)]
    all_goals decide
  have lev : t.getReg (j.choose .x9 .x21 .x13) = addr l := by
    have eq : t.getReg (j.choose .x9 .x21 .x13) =
        s.getMem (if j = .late then 1891664 else s.getReg .x24 + 18446744073709550928#64) := by
      cases j <;> rfl
    rw [eq]
    split
    · exact h.layer
    · rename_i ne;rw [h.level ne];exact h.layer
  have three : t.getReg (j.choose .x25 .x25 .x10) = 3#64 := by
    cases j
    · exact h.three (by decide)
    · exact h.three (by decide)
    · rfl
  have ne : addr l ≠ 3#64 := by interval_cases l <;> decide
  refine ⟨?_,?_,?_,?_,lev⟩
  · cases j
    · exact ⟨_,symRun_sound loadPairARun loadPairA_at s h.pc ob,by decide⟩
    · exact ⟨_,symRun_sound loadPairBRun loadPairB_at s h.pc ob,by decide⟩
    · exact ⟨_,symRun_sound loadPairCRun loadPairC_at s h.pc ob,by decide⟩
  · have eq : t.pc = if t.getReg (j.choose .x9 .x21 .x13) == t.getReg (j.choose .x25 .x25 .x10)
        then j.choose 0x2cc0 0x2c80 0x4a28 else j.postLoad := by cases j <;> rfl
    change t.pc = _
    simp only [eq,lev,three,beq_iff_eq,if_neg ne]
  · cases j <;> exact SymState.regsPreserved rfl _ _
  · intro q
    cases j
    all_goals simp only [loadPair,Result.toState_getMem,loadPairARun.res,loadPairBRun.res,loadPairCRun.res,
      memEval,Addr.eval,E.eval,BinOp.eval,show (32#64).toNat % 64 = 32 from rfl]
    · rw [h.gbest (by decide),(h.front rfl).1];rfl
    · rw [h.gbest (by decide),(h.drain rfl).1,(h.drain rfl).2.1,addr32 ha];rfl
    · rw [(h.batch rfl).1,(h.batch rfl).2.1];rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open AVL AVL.Unwind
variable {j : Site} {s t u v : MachineState} {l n k a d : ℕ}

structure Ready (s : MachineState) (j : Site) (l n a d : ℕ) : Prop extends Common s j where
  pc : s.pc = j.preTake
  layer : s.getReg (j.choose .x9 .x21 .x13) = addr l
  changed : s.getReg j.active = j.changed l
  count : s.getReg (j.choose .x11 .x10 .x10) = addr (n+1)
  counter : s.getReg (j.choose .x20 .x20 .x11) = 2646016#64
  front : j = .lead → s.getReg .x10 = packed a d ∧ s.getReg .x21 = 0xffffffff#64
  drain : j = .drain → s.getReg .x12 = addr a ∧ s.getReg .x11 = addr d <<< 32
  batch : j = .late → s.getReg .x12 = addr d ∧ s.getReg .x25 = addr (valueAt a)

theorem beginBound (k : Site) (ne : k ≠ .late) : Reg.x19 ∉ beginTemps k := by
  cases k
  · decide
  · decide
  · exact (ne rfl).elim

structure Spend (s : MachineState) (j : Site) (l n a d : ℕ) : Prop where
  pc : s.pc = j.postLoad
  layer : s.getReg (j.choose .x9 .x21 .x13) = addr l
  cnt : j ≠ .late → s.getReg .x20 = 2646016#64
  mem : s.getMem 2646392 = addr (n+1)
  front : j = .lead → s.getReg .x10 = packed a d ∧ s.getReg .x21 = 0xffffffff#64
  drain : j = .drain → s.getReg .x12 = addr a ∧ s.getReg .x11 = addr d <<< 32 ∧ s.getReg .x10 = addr (n+1)
  batch : j = .late → s.getReg .x12 = addr d ∧ s.getReg .x25 = addr (valueAt a)

theorem Start.spend (h : Start s j l n a d) (hl : l < 3) (ha : a < 160000) :
    Spend ((loadPair j).toState s) j l n a d := by
  let t := (loadPair j).toState s
  obtain ⟨⟨k,run,cost⟩,pc,r,m,layer⟩ := h.head hl ha
  have cnt : j ≠ .late → t.getReg .x20 = 2646016#64 :=
    fun ne => (r _ (by cases j <;> decide)).trans (h.counter ne)
  have mem : t.getMem 2646392 = addr (n+1) := (m _).trans ((if_neg (by decide)).trans h.count)
  refine ⟨pc,layer,cnt,mem,?_,?_,?_⟩
  · rintro rfl;exact h.front rfl
  · rintro rfl
    have e : t.getReg .x12 = (s.getReg .x12 <<< 32) >>> 32 := rfl
    rw [(h.drain rfl).1,addr32 ha] at e
    exact ⟨e,congrArg (fun x : Word => x <<< 32) (h.drain rfl).2.1,(h.drain rfl).2.2⟩
  · rintro rfl;exact (h.batch rfl).2

theorem Spend.prepared (h : Spend t j l n a d) (common : Common t j) (small : n+1 < 2^64) :
    let v := (testLeft j).toState t
    (∃ k, Steps signImage t k k v ∧ k ≤ 4) ∧ Ready v j l n a d ∧
      RegsPreserved (beginTemps j) t v ∧ v.mem = t.mem := by
  let v := (testLeft j).toState t
  have pc := h.pc
  have cnt := h.cnt
  have mem := h.mem
  have layer := h.layer
  have ob : (testLeft j).obligs t := by
    cases j
    all_goals simp only [testLeft,Result.obligs,testLeftARun.res,testLeftBRun.res,testLeftCRun.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval]
    all_goals try rw [cnt (by decide)]
    all_goals decide
  have st : ∃ i, Steps signImage t i i v ∧ i ≤ 4 := by
    cases j
    · exact ⟨_,symRun_sound testLeftARun testLeftA_at t pc ob,by decide⟩
    · exact ⟨_,symRun_sound testLeftBRun testLeftB_at t pc ob,by decide⟩
    · exact ⟨_,symRun_sound testLeftCRun testLeftC_at t pc ob,by decide⟩
  have kept : RegsPreserved (beginTemps j) t v :=
    by cases j <;> exact SymState.regsPreserved rfl _ _
  have total : v.getReg (j.choose .x11 .x10 .x10) = addr (n+1) := by
    cases j
    · change t.getMem (t.getReg .x20 + 376#64) = _
      rw [cnt (by decide)];exact mem
    · exact (h.drain rfl).2.2
    · exact mem
  have ne : addr (n+1) ≠ 0#64 := by rw [ne_eq,budget_zero _ small];omega
  have branch : v.pc = if v.getReg (j.choose .x11 .x10 .x10) == 0#64 then j.zero else j.preTake :=
    by cases j <;> rfl
  have pv : v.pc = j.preTake := by simp only [branch,total,beq_iff_eq,if_neg ne]
  obtain ⟨i,step,bound⟩ := st
  refine ⟨⟨_,step,bound⟩,
    ⟨⟨(kept _ (by cases j <;> decide)).trans common.fp,?_,?_,?_,?_,?_⟩,
      pv,?_,?_,total,?_,?_,?_,?_⟩,kept,?_⟩
  · intro early
    exact (kept _ (beginBound j early)).trans (common.bound early)
  · exact fun early => (kept _ (by cases j <;> decide)).trans (common.mask early)
  · exact fun early => (kept _ (by cases j <;> decide)).trans (common.leaf early)
  · exact fun early => (kept _ (by cases j <;> decide)).trans (common.tree early)
  · exact fun early => (kept _ (by cases j <;> decide)).trans (common.vals early)
  · cases j <;> exact layer
  · cases j
    · exact layer
    · exact layer
    · rfl
  · cases j
    · exact cnt (by decide)
    · exact cnt (by decide)
    · rfl
  · rintro rfl;exact h.front rfl
  · rintro rfl;exact ⟨(h.drain rfl).1,(h.drain rfl).2.1⟩
  · rintro rfl;exact h.batch rfl
  · cases j <;> rfl

theorem Start.prepared (h : Start s j l n a d) (hl : l < 3) (ha : a < 160000)
    (small : n+1 < 2^64) :
    let v := (testLeft j).toState ((loadPair j).toState s)
    (∃ k, Steps signImage s k k v ∧ k ≤ 12) ∧ Ready v j l n a d ∧
      RegsPreserved (beginTemps j) s v ∧
      (∀ q, v.getMem q = if q = 11529624 then packed a d else s.getMem q) := by
  let t := (loadPair j).toState s
  let v := (testLeft j).toState t
  obtain ⟨⟨k,run,cost⟩,pc,r,m,layer⟩ := h.head hl ha
  have common : Common t j := ⟨(r _ (by cases j <;> decide)).trans h.fp,
    fun ne => (r _ (beginBound j ne)).trans (h.bound ne),
    fun ne => (r _ (by cases j <;> decide)).trans (h.mask ne),
    fun ne => (r _ (by cases j <;> decide)).trans (h.leaf ne),
    fun ne => (r _ (by cases j <;> decide)).trans (h.tree ne),
    fun ne => (r _ (by cases j <;> decide)).trans (h.vals ne)⟩
  obtain ⟨⟨_,step,hi⟩,ready,keep,mem⟩ := (h.spend hl ha).prepared common small
  exact ⟨⟨_,run.trans step,by omega⟩,ready,r.trans keep (fun _ => id) (fun _ => id),
    fun q => (congrFun mem _).trans (m q)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open AVL AVL.Unwind
variable {j : Site} {s t u v : MachineState} {l n k a d : ℕ}

theorem Ready.advance (h : Ready s j l n a d) (ha : a < 160000) (hd : d < 160000)
    (small : n+1 < 2^64) :
    let t := (takeOne j).toState s
    (∃ k, Steps signImage s k k t ∧ k ≤ 9) ∧
      RegsPreserved modified s t ∧ AtRead t j (l+1) a d ∧
      (∀ q, t.getMem q = if q = 2646392 then addr n else s.getMem q) := by
  let t := (takeOne j).toState s
  have ob : (takeOne j).obligs s := by
    have p := h.counter
    cases j <;> simp only [Site.choose] at p
    all_goals simp only [takeOne,Result.obligs,takeOneARun.res,takeOneBRun.res,takeOneCRun.res,
      Oblig.all,Oblig.holds,Addr.eval,E.eval,p];decide
  have g : RegsPreserved modified s t := by cases j <;> exact SymState.regsPreserved rfl _ _
  refine ⟨?_,g,⟨⟨(g _ (by decide)).trans h.fp,fun e => (g _ (by decide)).trans (h.bound e),
    fun e => (g _ (by decide)).trans (h.mask e),fun e => (g _ (by decide)).trans (h.leaf e),
    fun e => (g _ (by decide)).trans (h.tree e),fun e => (g _ (by decide)).trans (h.vals e)⟩,
    ?_,?_,?_,?_⟩,?_⟩
  · cases j
    · exact ⟨_,symRun_sound takeOneARun takeOneA_at _ h.pc ob,by decide⟩
    · exact ⟨_,symRun_sound takeOneBRun takeOneB_at _ h.pc ob,by decide⟩
    · exact ⟨_,symRun_sound takeOneCRun takeOneC_at _ h.pc ob,by decide⟩
  · cases j <;> rfl
  · have eq : t.getReg .x13 = s.getReg (j.choose .x9 .x21 .x13) + 1#64 := by cases j <;> rfl
    exact eq.trans ((congrArg (· + 1#64) h.layer).trans (incr l))
  · cases j
    · change s.getReg .x26 + (((s.getReg .x10 &&& s.getReg .x21) <<< 5) -
        ((s.getReg .x10 &&& s.getReg .x21) <<< 3)) = _
      rw [h.vals (by decide),(h.front rfl).1,(h.front rfl).2,packed_lo ha hd]
      exact SignerInsert.childAddr a
    · change s.getReg .x26 + ((s.getReg .x12 <<< 5) - (s.getReg .x12 <<< 3)) = _
      rw [h.vals (by decide),(h.drain rfl).1]
      exact SignerInsert.childAddr a
    · exact (h.batch rfl).2
  · cases j
    · change s.getReg .x10 >>> 32 = _
      rw [(h.front rfl).1,packed_hi ha hd]
    · change s.getReg .x11 >>> 32 = _
      rw [(h.drain rfl).2,addr32 hd]
    · exact (h.batch rfl).1
  · intro q
    have val := h.count
    have off := h.counter
    have eq : addr (n+1) + 18446744073709551615#64 = addr n := skipDecrement small (by omega)
    cases j
    all_goals simp only [Site.choose] at val off
    all_goals simp only [takeOne,Result.toState_getMem,takeOneARun.res,takeOneBRun.res,
      takeOneCRun.res,memEval,Addr.eval,E.eval,BinOp.eval,val,off,eq];rfl

theorem Start.begin_steps (h : Start s j l n a d) (hl : l < 3) (ha : a < 160000) (hd : d < 160000)
    (small : n+1 < 2^64) : Begun s (begin j s) j l n a d := by
  obtain ⟨⟨_,sa,ka⟩,p,r,m⟩ := h.prepared hl ha small
  obtain ⟨⟨_,sb,kb⟩,g,rd,mod⟩ := p.advance ha hd small
  refine ⟨⟨_,sa.trans sb,by omega⟩,r.trans g (fun _ => id) (fun _ m => List.mem_cons_of_mem _ m),
    (g _ (by cases j <;> decide)).trans p.changed,rd,?_,?_,?_⟩
  · exact (mod _).trans (if_pos rfl)
  · exact (mod _).trans ((if_neg (by decide)).trans ((m _).trans (if_pos rfl)))
  · intro q ne away;exact (mod q).trans ((if_neg ne).trans ((m _).trans (if_neg away)))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord
open KeyRoot (Within)
open AVL.Memory (addr)
open AVL.TreeInit (TablesOK)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open AVL AVL.Unwind
variable {j : Site} {s t u v : MachineState} {l n k a d target : ℕ}
  {x : Answer} {p : Pos} {pair : Node × Node}

def Clean (j : Site) (q : Word) := OutsideInput j q ∧ Rank.outsideStack j.base q ∧
  NotDigits q ∧ q ≠ 2531696 ∧ q ≠ 2646392 ∧ q ≠ 11529624

structure Args (s : MachineState) (j : Site) (p : Pos) (l n k target a d : ℕ)
    (pair : Node × Node) : Prop extends Start s j l n a d where
  sp : s.getReg .x2 = j.sp
  linked : j ≠ .late → s.getReg .x28 = 2646400#64
  hi : l < 3
  idA : a < 160000
  idD : d < 160000
  room : n+1 < 2^64
  skip : s.getMem 2531696 = addr k
  sk : k < 2^64
  targetAt : s.getMem 11529632 = addr target
  bounded : target < 2^64
  data : Nodes s p (l+1) a d pair
  books : Init.Books s
  tb : TablesOK s

structure Outcome (s : MachineState) (j : Site) (l n k target a d : ℕ)
    (u : MachineState) (x : Answer) : Prop where
  pc : u.pc = JPC j (l+1) n k target x
  regs : ∀ r, r ∈ FtsVerify.preserved → r ≠ .x1 → r ≠ j.active → u.getReg r = s.getReg r
  changed : u.getReg j.active = j.changed l
  keep : ∀ q, Clean j q → u.getMem q = s.getMem q
  count : u.getMem 2646392 = addr n
  best : u.getMem 11529624 = packed a d
  success : ∀ ds, Contest.hit (l+1) target x = some ds → Digits u (l+1) ds
  retry : (judge (l+1) target).ok x = false → (judge (l+1) target).stop k x = false →
    u.getMem 2531696 = addr ((judge (l+1) target).left k x) ∧ Roots u j ∧
    (j ≠ .late → u.getReg .x10 = addr n)

theorem earlyCell (j : Site) {q : Word} (h : q.toNat < 12859520) : OutsideInput j q := by
  have small : 12859520 ≤ (packetBase j).toNat := by cases j <;> decide
  exact .inl (h.trans_le small)

theorem lateCell (j : Site) {q : Word} (h : 16773168 ≤ q.toNat) : OutsideInput j q := by
  have low : (resultBase j).toNat+32 ≤ 16773168 := by cases j <;> decide
  exact .inr (low.trans h)

theorem Begun.nodes (bg : Begun s t j l n a d) (h : Args s j p l n k target a d pair) :
    Nodes t p (l+1) a d pair := by
  have below (q : Word) (low : q.toNat < 2646392) : t.getMem q = s.getMem q := by
    exact bg.keep _ (by intro e;subst q;exact absurd low (by decide))
      (by intro e;subst q;exact absurd low (by decide))
  have v (i : ℕ) (hi : i < 160000) {x : Node} (old : SignerInsert.Value s i x) :
      SignerInsert.Value t i x := by
    apply old.move hi
    intro q ptr lo up;apply bg.keep
    all_goals rw [ne_eq,BitVec.toNat_eq,ptr.nat]
    · change q ≠ 2646392;omega
    · change q ≠ 11529624;omega
  have hl := h.hi
  exact ⟨v a h.idA h.data.left,v d h.idD h.data.right,
    by rw [below _ (by rw [addr,BitVec.toNat_ofNat];omega),h.data.leaf],
    by rw [below _ (by rw [addr,BitVec.toNat_ofNat];omega),h.data.tree]⟩

structure Hashed (s : MachineState) (j : Site) (l n k target a d : ℕ)
    (u : MachineState) (x : Answer) : Prop where
  check : InCheck u j (l+1) x
  regs : RegsPreserved (beginTemps j) s u
  changed : u.getReg j.active = j.changed l
  keep : ∀ q, OutsideInput j q → q ≠ 2646392 → q ≠ 11529624 → u.getMem q = s.getMem q
  count : u.getMem 2646392 = addr n
  best : u.getMem 11529624 = packed a d

theorem Args.hash (h : Args s j p l n k target a d pair) :
    Within signImage s (ask (HT.wordBlock p (l+1) 0 pair)) 199 (Hashed s j l n k target a d) := by
  have hl : l+1 < 4 := Nat.succ_lt_succ h.hi
  have bg := h.toStart.begin_steps h.hi h.idA h.idD h.room
  obtain ⟨a1,r,payload⟩ := bg.read.payload hl h.idA h.idD (bg.nodes h)
  obtain ⟨_,sa,ka⟩ := bg.run
  obtain ⟨_,_,sb,kb,cb⟩ := r.run
  refine Within.prefix_steps sa (Within.prefix_steps sb
    ((send_hash payload hl).weaken le_rfl ?_) kb cb) ka ka
  intro y ans out
  have regs := r.regs.trans out.regs (c:=modified) (fun _ => id) (fun _ => id)
  have m (q : Word) (away : OutsideInput j q) := (out.keep q away).trans (congrFun r.mem _)
  exact ⟨out.toInCheck,bg.regs.trans regs (fun _ => id) (fun _ m => List.mem_cons_of_mem _ m),
    (regs _ (by cases j <;> decide)).trans bg.changed,
    fun q e x y => (m _ e).trans (bg.keep q x y),
    (m _ (earlyCell _ (by decide))).trans bg.count,(m _ (earlyCell _ (by decide))).trans bg.best⟩

theorem Hashed.decide (h : Hashed s j l n k target a d u x)
    (cfg : Args s j p l n k target a d pair) :
    ∃ v i c, Steps signImage u i c v ∧ i ≤ actualCost (l+1) target x ∧
      c ≤ actualCost (l+1) target x ∧ Outcome s j l n k target a d v x := by
  have high : TablesOK u := by
    intro q hq
    apply Eq.trans _ (cfg.tb q hq)
    apply h.keep q (lateCell j hq)
    all_goals intro e;subst q;exact absurd hq (by decide)
  have books : Init.Books u := by
    apply cfg.books.keep
    intro q lo hi
    apply h.keep q (earlyCell j (by omega))
    all_goals intro e;subst q;exact absurd lo (by decide)
  have rsp : u.getReg .x2 = j.sp := (h.regs _ (by cases j <;> decide)).trans cfg.sp
  have cnt : Counts u j n k :=
    ⟨⟨fun ne => (h.regs _ (by cases j <;> decide)).trans (cfg.counter ne),h.count,
      Nat.lt_of_succ_lt cfg.room⟩,(h.keep _ (earlyCell _ (by decide)) (by decide) (by decide)).trans cfg.skip,cfg.sk⟩
  have roots : Roots u j := ⟨fun ne => (h.regs _ (by cases j <;> decide)).trans (cfg.leaf ne),
    fun ne => (h.regs _ (by cases j <;> decide)).trans (cfg.tree ne),
    fun ne => (h.regs _ (by cases j <;> decide)).trans (cfg.linked ne)⟩
  have tr : u.getMem 11529632 = addr target :=
    (h.keep _ (earlyCell _ (by decide)) (by decide) (by decide)).trans cfg.targetAt
  obtain ⟨v,i,c,r,a,b,z⟩ := decideOffer h.check (Nat.succ_lt_succ cfg.hi) high books rsp cnt roots tr cfg.bounded
  refine ⟨v,i,c,r,a,b,z.pc,?_,?_,?_,?_,?_,z.success,z.retry⟩
  · intro r p ne diff
    refine (z.regs r p ne).trans (h.regs r ?_)
    simp only [beginTemps,List.mem_cons,not_or]
    exact ⟨diff,by revert p ne;cases r <;> decide⟩
  · exact (z.regs _ (by cases j <;> decide) (by cases j <;> decide)).trans h.changed
  · rintro q ⟨a,b,c,d,e,f⟩
    exact (z.keep q b c d).trans (h.keep q a e f)
  · exact (z.keep _ (by cases j <;> unfold Rank.outsideStack <;> decide)
      (by unfold NotDigits;decide) (by decide)).trans h.count
  · exact (z.keep _ (by cases j <;> unfold Rank.outsideStack <;> decide)
      (by unfold NotDigits;decide) (by decide)).trans h.best

/-- One lower-layer offer. A miss takes at most 311 cycles, including
the hash. Only a hit can use the additional 2788 cycles. -/
theorem Args.offer {α : Type} {f : Answer → OracleComp HashSpec α}
    {post : MachineState → α → Prop} {cost : ℕ} (h : Args s j p l n k target a d pair)
    (next : ∀ v x, Outcome s j l n k target a d v x → ∃ r,
      actualCost (l+1) target x + r ≤ cost ∧ Within signImage v (f x) r post) :
    Within signImage s (ask (HT.wordBlock p (l+1) 0 pair) >>= f) (199+cost) post := by
  refine h.hash.bind ?_
  intro u x stage
  obtain ⟨v,_,_,run,steps,cycles,out⟩ := stage.decide h
  obtain ⟨r,le,more⟩ := next v x out
  exact (Within.prefix_steps run more steps cycles).weaken le (fun _ _ => id)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Offer



namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}

def fixed (q : Word) :=
  q.toNat < 339552 ∨ (355424 ≤ q.toNat ∧ q.toNat < 362048) ∨ (364528 ≤ q.toNat ∧ q.toNat < 1887312) ∨
  (11529648 ≤ q.toNat ∧ q.toNat < 12022128) ∨
  (12710128 ≤ q.toNat ∧ q.toNat < 12710200) ∨ 16769472 ≤ q.toNat

def Stable (s u : MachineState) := ∀ q : Word, fixed q → u.getMem q = s.getMem q

theorem Stable.trans (h : Stable s u) (k : Stable u v) : Stable s v :=
  fun q hq => (k q hq).trans (h q hq)

theorem Stable.data (h : Stable s u) (hs : Init.Data seed t s) : Init.Data seed t u :=
  hs.keep fun q hq => h q (by unfold Init.retain at hq;unfold fixed;omega)

theorem Stable.path (h : Stable s u) (hs : Digits.PathData s p) : Digits.PathData u p := by
  constructor
  · rw [h _ (by unfold fixed;decide),hs.pos]
  all_goals intro j hj;rw [h _ (by unfold fixed;interval_cases j <;> decide)]
  exact hs.leaves j hj
  exact hs.trees j hj
  exact hs.depths j hj
  exact hs.indices j hj

theorem Stable.counter {y : Option (ℕ × List ℕ)} (h : Counter.Finished s u y) : Stable s u := by
  intro q hq
  unfold fixed at hq
  apply h.1
  refine ⟨⟨⟨by omega,by omega,by omega⟩,?_,?_⟩,by omega,?_,?_⟩
  all_goals intro e;subst q;exact absurd hq (by decide)

theorem Stable.tables (h : Stable s u) (hs : ReadyTables s t a b) : ReadyTables u t a b := by
  have byte (q : Word) (hq : q.toNat < 339552) : u.getByte q = s.getByte q := by
    unfold MachineState.getByte
    rw [h _ (.inl (by rw [alignToDword_toNat];omega))]
  refine ⟨?_,?_,?_⟩
  · intro pos
    rw [← hs.target pos,required,required,h]
    have hi : HT.leaf pos 3 < 412 := Nat.mod_lt _ (by decide : 0 < N 3)
    have hj : (neededAddr (BitVec.ofNat 64 (HT.leaf pos 3))).toNat = 16769744 + HT.leaf pos 3 * 8 := by
      rw [neededAddr,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      change (16769744 + HT.leaf pos 3 % 2^64 * 2^3 % 2^64) % 2^64 = _
      omega
    unfold fixed;rw [hj];omega
  · intro j hj
    rw [← hs.marked3 j hj,excluded3,excluded3,byte _ (by change (tag3 j).toNat < _;rw [tag3_nat hj];omega)]
  · intro j k hj hk
    rw [← hs.marked2 j k hj hk,excluded2,excluded2,byte]
    change (tag2 (512*j+k)).toNat < _
    rw [tag2_nat (by omega)];omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}

def callerKept (q : Word) :=
  q.toNat < 339552 ∨ (355424 ≤ q.toNat ∧ q.toNat < 362016) ∨ (364560 ≤ q.toNat ∧ q.toNat < 1887312) ∨
  (11529648 ≤ q.toNat ∧ q.toNat < 12022128) ∨
  (16769480 ≤ q.toNat ∧ q.toNat < 16769512) ∨ 16769552 ≤ q.toNat
def CallerMem (s u : MachineState) := ∀ q : Word, callerKept q → u.getMem q = s.getMem q

theorem Stable.caller (h : Stable s u) : CallerMem s u :=
  fun q hq => h q (by unfold callerKept at hq;unfold fixed;omega)

theorem routed_stable (h : Routed .signer w z d) (m : s.mem = z.mem) : Stable w s := by
  intro q hq
  unfold fixed at hq
  have out : outside q Caller.signer.base 0 199 := by
    change q.toNat < 12710200 ∨ 12711792 ≤ q.toNat
    omega
  rw [show s.getMem q = z.getMem q from congrFun m q,h.mem q out,Caller.saved]
  rw [if_neg (by intro e;subst q;exact absurd hq (by decide)),
    if_neg (by intro e;subst q;exact absurd hq (by decide))]

theorem before_route (h : Digits.RouteEntry v w x d) : CallerMem v w := by
  intro q hq
  unfold callerKept at hq
  apply h.frame
  · refine ⟨?_,?_,?_,?_⟩
    · intro e;subst q;exact absurd hq (by decide)
    · intro e;subst q;exact absurd hq (by decide)
    · intro e;subst q;exact absurd hq (by decide)
    · intro j hj e;subst q;interval_cases j <;> exact absurd hq (by decide)
  · unfold Digits.protectedAddr;omega

theorem caller_tables (h : CallerMem s u) (hs : ReadyTables s t a b) : ReadyTables u t a b := by
  have byte (q : Word) (hq : q.toNat < 339552) : u.getByte q = s.getByte q := by
    unfold MachineState.getByte
    rw [h _ (by unfold callerKept;rw [alignToDword_toNat];omega)]
  refine ⟨?_,?_,?_⟩
  · intro pos
    rw [← hs.target pos,required,required,h]
    have hi : HT.leaf pos 3 < 412 := Nat.mod_lt _ (by decide : 0 < N 3)
    have hj : (neededAddr (BitVec.ofNat 64 (HT.leaf pos 3))).toNat = 16769744 + HT.leaf pos 3 * 8 := by
      rw [neededAddr,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
      change (16769744 + HT.leaf pos 3 % 2^64 * 2^3 % 2^64) % 2^64 = _
      omega
    unfold callerKept;rw [hj];omega
  · intro j hj
    rw [← hs.marked3 j hj,excluded3,excluded3,byte _ (by change (tag3 j).toNat < _;rw [tag3_nat hj];omega)]
  · intro j k hj hk
    rw [← hs.marked2 j k hj hk,excluded2,excluded2,byte]
    change (tag2 (512*j+k)).toNat < _
    rw [tag2_nat (by omega)];omega


theorem chosen_answer {t : Top} {bad3 : List ℕ} {bad2 : List (ℕ × ℕ)} {x : Answer}
    {q : Digest} (h : Scan.chooseDigest t bad3 bad2 x = some q) :
    ∃ k, decodeHMsg x = some (k,q) := by
  unfold Scan.chooseDigest decodeHMsgTarget at h
  cases hd : decodeHMsg x with
  | none => simp [hd] at h
  | some w =>
    rcases w with ⟨k,p⟩
    refine ⟨k,?_⟩
    rw [hd] at h
    by_cases he : k = topTarget t p.1
    · simp only [Option.bind_eq_bind,Option.bind,he,↓reduceIte] at h
      split at h
      · contradiction
      · cases h; rfl
    · simp [he] at h


theorem flags (hd : chooseDigest t a b x = some d) :
    addr3 (top x) = tag3 (index3 d) ∧ addr2 (bucket x) = tag2 (id2 d) := by
  obtain ⟨c,hc⟩ := chosen_answer hd
  obtain ⟨_,_,_,h₃,h₂⟩ := fields hc
  constructor
  · apply congrArg addr3
    rw [BitVec.toNat_eq,bv_ofNat_toNat_of_lt ((index3_lt d).trans (by decide))]
    exact h₃
  · apply congrArg addr2
    rw [BitVec.toNat_eq,bv_ofNat_toNat_of_lt ((id2_lt d).trans (by decide))]
    exact h₂

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}

theorem caller_core (h : Core (Init.region seed t) t m r i.val a b s)
    (hr : RegsPreserved (.x0 :: .x3 :: .x4 :: changed) s u) (hm : CallerMem s u) :
    Core (Init.region seed t) t m r i.val a b u := by
  have data : Init.Data seed t u := Init.Data.keep (s:=s) h.mem (by
    intro q hq
    exact hm q (by unfold Init.retain at hq;unfold callerKept;omega))
  have backup : Backup u :=
    ⟨(hm _ (by unfold callerKept;decide)).trans h.backup.c,
      (hm _ (by unfold callerKept;decide)).trans h.backup.b,
      (hm _ (by unfold callerKept;decide)).trans h.backup.recip,
      (hm _ (by unfold callerKept;decide)).trans h.backup.target⟩
  refine ⟨data,⟨(hr _ (by decide)).trans h.frame.1,
    (hm _ (by unfold callerKept;decide)).trans h.frame.2⟩,backup,caller_tables hm h.tables,?_,
    (hr _ (by decide)).trans h.sp,?_,?_,(hr _ (by decide)).trans h.base,
    (hr _ (by decide)).trans h.boundD,(hr _ (by decide)).trans h.modulus,
    (hr _ (by decide)).trans h.mask,(hr _ (by decide)).trans h.target,
    (hr _ (by decide)).trans h.global,(hr _ (by decide)).trans h.zero⟩
  · rw [message,hm 48 (by unfold callerKept;decide),hm 56 (by unfold callerKept;decide),
      hm 64 (by unfold callerKept;decide),hm 72 (by unfold callerKept;decide)]
    exact h.input
  · rw [hr .x9 (by decide),h.trial]
  · rw [hr .x21 (by decide),hr .x22 (by decide)]
    exact h.salt

structure State (s : MachineState) (seed : Seed) (t : Top) (m : Answer) (r : Salt)
    (i : Trial) (left : ℕ) (a : Tops) (b : Pairs) (d : Digest) : Prop where
  core : Core (Init.region seed t) t m r i.val a b s
  nonce : (s.getMem 128160).toNat + (s.getMem 128168).toNat * 2^64 = nonceNum (trialNonce r i)
  path : Digits.PathData s d.1
  route : RingBuild.RouteMemory s d.route
  budget : (s.getMem 16769512).toNat = left
  topTag : s.getReg .x27 = tag3 (index3 d)
  pairTag : s.getMem 16769472 = tag2 (id2 d)

theorem state (h : AttemptEntry (Init.region seed t) t m r i left a b d s) :
    State s seed t m r i left a b d := by
  obtain ⟨v,w,z,x,hv,nonce,hx,hw,hz,gs,ms⟩ := h.data
  have fr := routed_stable hz ms
  have before := before_route hw
  have mem : CallerMem v s := fun q hq => (fr.caller q hq).trans (before q hq)
  have g : RegsPreserved changed v s :=
    (hw.kept.trans hz.regs (by simp [Digits.callClobbers,changed])
      (by simp [routeTemps,changed]) : RegsPreserved changed v z).trans gs (fun _ => id) (by simp [changed])
  have cr := caller_core (i:=i) hv.core (g.mono (by simp [changed])) mem
  have p := fr.path hw.path
  have nt : ∀ q, s.getMem q = z.getMem q := congrFun ms
  have fg := flags hx
  refine ⟨cr,?_,p,⟨p.pos,?_,?_,?_,?_,((Init.region seed t).tables cr.mem).ring⟩,?_,?_,?_⟩
  · rw [mem 128160 (by unfold callerKept;decide),mem 128168 (by unfold callerKept;decide),nonce]
  · rw [nt];exact hz.bits.1
  · rw [nt];exact hz.rows.indices 49 le_rfl
  · intro j hj;rw [nt];exact hz.rows.siblings j hj
  · intro j hj;rw [nt];exact hz.depths j hj
  · rw [fr _ (by unfold fixed;decide),hw.retries,hv.budget]
  · rw [gs _ (by decide),hz.regs _ (by decide),hw.flag3,fg.1]
  · rw [fr _ (by unfold fixed;decide),hw.flag2,fg.2]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 22 instructions, 22 ordinary cycles. -/
def enterAttemptCode : List (BitVec 32) := [
  0xe8010113#32, 0x16113c23#32, 0x16813823#32, 0x16913423#32, 0x17213023#32,
  0x15313c23#32, 0x15413823#32, 0x15513423#32, 0x15613023#32, 0x13713c23#32,
  0x13813823#32, 0x13913423#32, 0x13a13023#32, 0x11b13c23#32, 0x18010413#32,
  0x00fff537#32, 0x03853483#32, 0x00fff537#32, 0x07053903#32, 0x00000513#32,
  0x00004097#32, 0x8bc080e7#32]

shrincs_block enterAttemptRun := symRun {noAlias := true} enterAttemptCode 0x1e34#64 22

theorem enterAttempt_at : CodeAt signImage 0x1e34#64 enterAttemptCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def noCounterCode : List (BitVec 32) := [
  0x00000493#32, 0x2800006f#32]

shrincs_block noCounterRun := symRun {noAlias := true} noCounterCode 0x2114#64 2

theorem noCounter_at : CodeAt signImage 0x2114#64 noCounterCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 16 instructions, 16 ordinary cycles. -/
def leaveAttemptCode : List (BitVec 32) := [
  0x00048513#32, 0x17813083#32, 0x17013403#32, 0x16813483#32, 0x16013903#32,
  0x15813983#32, 0x15013a03#32, 0x14813a83#32, 0x14013b03#32, 0x13813b83#32,
  0x13013c03#32, 0x12813c83#32, 0x12013d03#32, 0x11813d83#32, 0x18010113#32,
  0x00008067#32]

shrincs_block leaveAttemptRun := symRun {noAlias := true} leaveAttemptCode 0x2398#64 16

theorem leaveAttempt_at : CodeAt signImage 0x2398#64 leaveAttemptCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}

def start (s : MachineState) := enterAttemptRun.res.toState s

def slots (s u : MachineState) := ∀ q : Word, 16769368 ≤ q.toNat → q.toNat < 16769472 →
  u.getMem q = s.getMem q

theorem slots.trans (h : slots s u) (g : slots u v) : slots s v :=
  fun q l r => (g q l r).trans (h q l r)

structure Pushed (s u : MachineState) : Prop where
  r1 : u.getMem 16769464 = s.getReg .x1
  r8 : u.getMem 16769456 = s.getReg .x8
  r9 : u.getMem 16769448 = s.getReg .x9
  r18 : u.getMem 16769440 = s.getReg .x18
  r19 : u.getMem 16769432 = s.getReg .x19
  r20 : u.getMem 16769424 = s.getReg .x20
  r21 : u.getMem 16769416 = s.getReg .x21
  r22 : u.getMem 16769408 = s.getReg .x22
  r23 : u.getMem 16769400 = s.getReg .x23
  r24 : u.getMem 16769392 = s.getReg .x24
  r25 : u.getMem 16769384 = s.getReg .x25
  r26 : u.getMem 16769376 = s.getReg .x26
  r27 : u.getMem 16769368 = s.getReg .x27

theorem Pushed.keep (h : Pushed s u) (m : slots u v) : Pushed s v := by
  cases h
  constructor
  all_goals rw [m _ (by decide) (by decide)];assumption

theorem enter (h : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (c : State s seed t m r i left a b d) :
    Steps signImage s 22 22 (start s) ∧ Stable s (start s) ∧ Pushed s (start s) := by
  have sp : s.getReg .x2 = 16769472#64 := c.core.frame.1
  have ho : enterAttemptRun.res.obligs s := by
    simp only [Result.obligs,enterAttemptRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
    decide
  refine ⟨symRun_sound enterAttemptRun enterAttempt_at s h.pc ho,?_,?_⟩
  · intro q hq
    rw [start,Result.toState,SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [enterAttemptRun.res,List.forall_mem_cons,Addr.eval,E.eval,sp]
    repeat' apply And.intro
    all_goals first | (intro eq;subst q;exact absurd hq (by unfold fixed;decide)) | simp
  · have writes (q : Word) : (start s).getMem q =
      if q = 16769368#64 then s.getReg .x27 else
      if q = 16769376#64 then s.getReg .x26 else
      if q = 16769384#64 then s.getReg .x25 else
      if q = 16769392#64 then s.getReg .x24 else
      if q = 16769400#64 then s.getReg .x23 else
      if q = 16769408#64 then s.getReg .x22 else
      if q = 16769416#64 then s.getReg .x21 else
      if q = 16769424#64 then s.getReg .x20 else
      if q = 16769432#64 then s.getReg .x19 else
      if q = 16769440#64 then s.getReg .x18 else
      if q = 16769448#64 then s.getReg .x9 else
      if q = 16769456#64 then s.getReg .x8 else
      if q = 16769464#64 then s.getReg .x1 else
      s.getMem q := by
      simp only [start,Result.toState,SymState.toState_getMem,enterAttemptRun.res,memEval,
        Addr.eval,E.eval,sp,BitVec.reduceAdd]
    constructor
    all_goals rw [writes];rfl

theorem start_regs (sp : s.getReg .x2 = frameSP .sign) (high : Counter.ConstantData s) :
    (start s).getReg .x2 = 16769088 ∧ (start s).getReg .x8 = 16769472 ∧
    (start s).getReg .x9 = CarryWord.hi64 Counter.negative ∧
    (start s).getReg .x18 = CarryWord.lo64 Counter.negative ∧ (start s).getReg .x1 = 0x1e8c := by
  repeat' apply And.intro
  all_goals simp only [start,Result.toState,SymState.toState_getReg,enterAttemptRun.res,
    RegFile.get,E.eval,BinOp.eval,sp]
  · rfl
  · rfl
  · exact Counter.negHigh_data high
  · exact Counter.negLow_data high
  · rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}

def done (u : MachineState) := leaveAttemptRun.res.toState u

structure Exit (s u : MachineState) (l : ℕ) : Prop where
  pc : u.pc = 0x2398
  stack : u.getReg .x2 = 16769088
  code : u.getReg .x9 = BitVec.ofNat 64 l
  saved : Pushed s u
  stable : Stable s u

theorem finish {l : ℕ} (h : Exit s u l) (sp : s.getReg .x2 = frameSP .sign) (link : s.getReg .x1 = 0x1720) :
    Steps signImage u 16 16 (done u) ∧ (done u).pc = 0x1720 ∧
    (done u).getReg .x10 = BitVec.ofNat 64 l ∧
    RegsPreserved (.x0 :: .x3 :: .x4 :: changed) s (done u) ∧
    (done u).getReg .x27 = s.getReg .x27 ∧ Stable s (done u) := by
  have ho : leaveAttemptRun.res.obligs u := by
    simp only [Result.obligs,leaveAttemptRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.stack]
    decide
  refine ⟨symRun_sound leaveAttemptRun leaveAttempt_at u h.pc ho,?_,h.code,?_,?_,h.stable⟩
  · simp only [done,Result.toState,SymState.toState_pc,leaveAttemptRun.res,E.eval,BinOp.eval,h.stack]
    change u.getMem 16769464 &&& ~~~1#64 = _
    rw [h.saved.r1,link];rfl
  · intro rr hr
    cases rr <;> try exact (hr (by decide)).elim
    all_goals simp only [done,Result.toState,SymState.toState_getReg,leaveAttemptRun.res,
      RegFile.get,E.eval,BinOp.eval,h.stack]
    · exact sp.symm
    · exact h.saved.r8
    · exact h.saved.r9
    · exact h.saved.r18
    · exact h.saved.r19
    · exact h.saved.r20
    · exact h.saved.r21
    · exact h.saved.r22
    · exact h.saved.r23
    · exact h.saved.r24
    · exact h.saved.r25
    · exact h.saved.r26
  · simp only [done,Result.toState,SymState.toState_getReg,leaveAttemptRun.res,
      RegFile.get,E.eval,h.stack]
    exact h.saved.r27

theorem failure {l : ℕ} (entry : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (h : Exit s u l) (hl : l < 4) :
    Steps signImage u 16 16 (done u) ∧
    Failed (Init.region seed t) t m r i.val left a b d (done u) l := by
  have c := state entry
  obtain ⟨run,pc,level,regs,top,fr⟩ := finish h c.core.frame.1 entry.link
  refine ⟨run,pc,caller_core (i:=i) c.core regs fr.caller,?_,hl,?_,top.trans c.topTag,?_⟩
  · rw [level,bv_ofNat_toNat_of_lt (hl.trans (by decide))]
  · rw [fr _ (by unfold fixed;decide),c.budget]
  · rw [fr _ (by unfold fixed;decide),c.pairTag]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}

variable {l : ℕ}
def sp : Word := 16769088

theorem room : RingBuild.Room sp :=
  ⟨⟨⟨by decide,by decide,by decide⟩,by decide⟩,by decide⟩

theorem leaves (c : Counter.ConstantData s) (hl : l < 4) :
    s.getMem (Universal.totalSlot l) = BitVec.ofNat 64 (N l) := by
  rw [c _ (by interval_cases l <;> decide)]
  apply image_word .signer (41+l) _ _ (by interval_cases l <;> decide)
    (by change _ ≤ signData.length;rw [signData_length];omega)
  interval_cases l <;> decide +kernel

theorem chain_meta (c : Counter.ConstantData s) (path : Digits.PathData s p) (hl : l < 4) :
    Meta .signer s p l := by
  have hp := Counter.params c hl
  refine ⟨hp.len,hp.width,?_⟩
  have tr := path.trees l hl
  interval_cases l <;> exact tr

theorem save_input (data : Init.Data seed t s) (path : Digits.PathData s p)
    (pc : s.pc = 0x5740) (hl : l < 3) (hs : s.getReg .x2 = sp)
    (arg : s.getReg .x10 = BitVec.ofNat 64 l) : LowerSave.Input s seed p l sp := by
  have hl' : l < 4 := by omega
  refine ⟨pc,hl,hs,⟨⟨by decide,by decide,by decide⟩,by decide⟩,room.toRoom,arg,?_,
    chain_meta data.pre.high path hl',leaves data.pre.high hl',data.pre.lowSeed,data.pre.highSeed⟩
  change s.getMem (Digits.leafAddr l) = _
  rw [← path.leaves l hl',BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem lower_stable {out : Contest.Saved} (h : LowerSave.Returned s u l sp out) (hl : l < 3) :
    Stable s u ∧ slots s u := by
  constructor
  · intro q hq
    unfold fixed at hq
    apply h.frame
    · change q.toNat < 16768000 ∨ 16769088 ≤ q.toNat;omega
    · omega
    · unfold LowerSave.frameLow;omega
    · omega
  · intro q hq hu
    apply h.frame
    · change q.toNat < 16768000 ∨ 16769088 ≤ q.toNat;omega
    · omega
    · unfold LowerSave.frameLow;omega
    · omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}

open RingBuild (RouteMemory routeBase route_word)

theorem enter_route (hs : s.getReg .x2 = frameSP .sign)
    (q : Word) (_low : 12710200 ≤ q.toNat) (high : q.toNat < 12711792) :
    (start s).getMem q = s.getMem q := by
  have sp' : s.getReg .x2 = 16769472#64 := hs
  rw [start,Result.toState,SymState.toState_getMem]
  apply memEval_eq_of_ne
  simp only [enterAttemptRun.res,List.forall_mem_cons,Addr.eval,E.eval,sp']
  repeat' apply And.intro
  all_goals first | (intro eq;subst q;exact absurd high (by decide)) | simp

theorem route_saved {out : Contest.Saved}
    (h : State s seed t m r i left a b d) (st : Stable s u)
    (sv : LowerSave.Returned (start s) u 0 sp out) : RouteMemory u d.route := by
  have hm (j : ℕ) (hj : j < 199) : u.getMem (cell routeBase j) = s.getMem (cell routeBase j) := by
    have addr := route_word hj
    apply Eq.trans _ (enter_route h.core.frame.1 _ (by omega) (by omega))
    exact sv.frame _ (.inl (by change _ < 16768000;omega)) (.inr (by omega))
      (.inr (by unfold LowerSave.frameLow;omega)) (.inr (by omega))
  have ds := st.data (show Init.Data seed t s from h.core.mem)
  refine ⟨(st.path h.path).pos,?_,?_,?_,?_,((Init.region seed t).tables (s:=u) ds).ring⟩
  · have e : u.getMem routeBase = s.getMem routeBase := by
      simpa only [cell,Nat.mul_zero,show BitVec.ofNat 64 0 = (0:Word) by rfl,add_zero] using hm 0 (by decide)
    rw [e,h.route.direction]
  · rw [hm 99 (by decide),h.route.index]
  · intro j hj;rw [hm _ (by omega),h.route.sibling j hj]
  · intro j hj;rw [hm _ (by omega),h.route.depth j hj]

structure FirstSave (s u : MachineState) (seed : Seed) (d : Digest) (out : Contest.Saved) : Prop where
  result : LowerSave.Returned (start s) u 0 sp out
  stable : Stable s u
  stack : Pushed s u
  ring : RingBuild.AttemptRingIn u d.route seed sp
  high : u.getReg .x9 = CarryWord.hi64 Counter.negative
  low : u.getReg .x18 = CarryWord.lo64 Counter.negative

theorem first_save (h : AttemptEntry (Init.region seed t) t m r i left a b d s) :
    Within signImage s (saveM seed d.1 0) 524422 (fun u out => FirstSave s u seed d out) := by
  have c := state h
  have ds : Init.Data seed t s := c.core.mem
  obtain ⟨hs,st,pushed⟩ := enter h c
  obtain ⟨stack,fp,high,low,link⟩ := start_regs c.core.frame.1 ds.pre.high
  have input := save_input (st.data ds) (st.path c.path) rfl (by decide : 0<3) stack rfl
  refine (Within.prefix_steps hs (LowerSave.save_spec input) (e:=22) le_rfl le_rfl).weaken le_rfl ?_
  intro u out sv
  obtain ⟨su,sl⟩ := lower_stable sv (by decide)
  have stable := st.trans su
  have data := (stable.data ds).pre
  refine ⟨sv,stable,pushed.keep sl,⟨?_,sv.stack,(sv.regs _ (by decide)).trans fp,room,
    route_saved c stable sv,?_⟩,(sv.regs _ (by decide)).trans high,(sv.regs _ (by decide)).trans low⟩
  · rw [sv.pc,link];rfl
  · rw [data.lowSeed,data.highSeed];exact KeyRoot.seed_value seed

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false



variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

def ringDst : Word := sp+232#64
structure RingFields (s : MachineState) (f : Signed) : Prop where
  other : NodeAt s (digitAt 0) f.other
  privateCut : NodeAt s (digitAt 1) f.proof.privateCut
  edge : ∀ l < 49, NodeAt s (digitAt (l+2)) (f.proof.edge l)

theorem RingFields.keep (h : RingFields s f)
    (hm : ∀ q : Word, 1887488 ≤ q.toNat → q.toNat < 1888712 → u.getMem q = s.getMem q) :
    RingFields u f := by
  have hold (i : ℕ) (hi : i < 51) (n : Node) (hn : NodeAt s (digitAt i) n) :
      NodeAt u (digitAt i) n := by
    have m (b : ℕ) (hb : b < 3) : u.getMem (digitAt i+BitVec.ofNat 64 (8*b)) =
        s.getMem (digitAt i+BitVec.ofNat 64 (8*b)) := by
      have := RingBuild.digit_nat hi hb
      apply hm <;> omega
    have m0 : u.getMem (digitAt i) = s.getMem (digitAt i) := by
      simpa only [Nat.mul_zero,show BitVec.ofNat 64 0 = (0:Word) by rfl,add_zero] using m 0 (by decide)
    have m1 : u.getMem (digitAt i+8#64) = s.getMem (digitAt i+8#64) := m 1 (by decide)
    have m2 : u.getMem (digitAt i+16#64) = s.getMem (digitAt i+16#64) := m 2 (by decide)
    rw [NodeAt,m0,m1,m2]
    exact hn
  exact ⟨hold _ (by decide) _ h.other,hold _ (by decide) _ h.privateCut,
    fun l hl => hold _ (by omega) _ (h.edge l hl)⟩

theorem ring_mem (h : RingBuild.Returned (attemptRingState u) v sp ringDst f) (q : Word)
    (hn : q.toNat < 1887488 ∨ 1888712 ≤ q.toNat)
    (hr : q.toNat < 12712416 ∨ 12853424 ≤ q.toNat)
    (hu : q.toNat < 16768592 ∨ 16769368 ≤ q.toNat) :
    v.getMem q = u.getMem q := by
  apply h.mem q _ hn hr
  · change q.toNat < 16769320 ∨ 16769368 ≤ q.toNat;omega
  · change q.toNat < 16768592 ∨ 16769088 ≤ q.toNat;omega

theorem ring_stable (h : RingBuild.Returned (attemptRingState u) v sp ringDst f) :
    Stable u v ∧ slots u v := by
  constructor
  · intro q hq
    unfold fixed at hq
    apply ring_mem h <;> omega
  · intro q hl hh
    apply ring_mem h <;> omega

structure AfterRing (s v : MachineState) (o : Contest.Saved) (p : Pos) (f : Signed) : Prop where
  setup : Counter.Entry v p o.leaf.node f.roots
  stable : Stable s v
  stack : Pushed s v
  fields : RingFields v f
  memory : ∃ u, LowerSave.Returned (start s) u 0 sp o ∧
    ∀ q : Word, 362656 ≤ q.toNat → q.toNat < 364480 → v.getMem q = u.getMem q

theorem after_ring (c : State s seed t m r i left a b d) (h : FirstSave s u seed d o)
    (pc : v.pc = 0x1e98) (post : RingBuild.Returned (attemptRingState u) v sp ringDst f) :
    AfterRing s v o d.1 f := by
  obtain ⟨st,sl⟩ := ring_stable post
  have fr := h.stable.trans st
  have data := fr.data (show Init.Data seed t s from c.core.mem)
  have path := fr.path c.path
  have hold (q : Word) (hl : 362656 ≤ q.toNat) (hh : q.toNat < 364480) :
      v.getMem q = u.getMem q := by apply ring_mem post <;> omega
  refine ⟨⟨pc,post.stack,?_,?_,?_,path.trees 0 (by decide),path.leaves 0 (by decide),?_,
    post.fst,post.snd,data.pre.high,data.books⟩,fr,h.stack.keep sl,
    ⟨post.other,post.privateCut,post.edge⟩,⟨u,h.result,hold⟩⟩
  · exact (post.regs _ (by decide)).trans h.ring.frame
  · exact (post.regs _ (by decide)).trans h.high
  · exact (post.regs _ (by decide)).trans h.low
  · rw [hold _ (by decide) (by decide),hold _ (by decide) (by decide)]
    exact h.result.sibling

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

theorem untouched {y : Option (ℕ × List ℕ)} (h : Counter.Finished v w y) (q : Word)
    (hq : (362656 ≤ q.toNat ∧ q.toNat < 364480) ∨ (1887488 ≤ q.toNat ∧ q.toNat < 1888712) ∨
      (16769368 ≤ q.toNat ∧ q.toNat < 16769472)) :
    w.getMem q = v.getMem q := by
  apply h.1
  refine ⟨⟨⟨by omega,by omega,by omega⟩,?_,?_⟩,by omega,?_,?_⟩
  all_goals intro e;subst q;exact absurd hq (by decide)

theorem no_hit (entry : AttemptEntry (Init.region seed t) t m r i left a b d s)
    (h : AfterRing s v o d.1 f) (hw : Counter.Finished v w none) :
    Within signImage w (pure (Sum.inl 0 : ℕ ⊕ Sig)) 18
      (AttemptResult (Init.region seed t) t m r i left a b d) := by
  have hs := symRun_sound noCounterRun noCounter_at w hw.2.2.2 (by trivial)
  have ex : Exit s (noCounterRun.res.toState w) 0 :=
    ⟨rfl,hw.2.1,rfl,h.stack.keep (fun q hl hh => untouched hw q (.inr (.inr ⟨hl,hh⟩))),
      fun q hq => (h.stable.trans (Stable.counter hw)) q hq⟩
  obtain ⟨leave,post⟩ := failure entry ex (by decide)
  exact Within.prefix_steps (hs.trans leave) (Within.ret (P:=AttemptResult (Init.region seed t) t m r i left a b d) (.inl 0) post) (e:=18) le_rfl le_rfl

structure FirstHit (s w : MachineState) (p : Pos) (o : Contest.Saved) (f : Signed) (j : ℕ)
    (ds : List ℕ) : Prop where
  pc : w.pc = 0x211c
  stack : w.getReg .x2 = sp
  frame : w.getReg .x8 = 16769472
  bound : j < CR 0
  count : w.getMem 12711792 = BitVec.ofNat 64 j
  digits : LowerLeaf.Digits w 0 ds
  stable : Stable s w
  saved : Pushed s w
  fields : RingFields w f
  memory : ∃ u, LowerSave.Returned (start s) u 0 sp o ∧
    ∀ q : Word, 362656 ≤ q.toNat → q.toNat < 364480 → w.getMem q = u.getMem q

theorem first_hit (h : AfterRing s v o p f) (hw : Counter.Finished v w (some (j,ds))) :
    FirstHit s w p o f j ds := by
  obtain ⟨pc,hb,hc,hd⟩ := hw.2.2.2
  obtain ⟨u,hu,mem⟩ := h.memory
  exact ⟨pc,hw.2.1,hw.2.2.1,hb,hc,hd,h.stable.trans (.counter hw),
    h.stack.keep (fun q hl hh => untouched hw q (.inr (.inr ⟨hl,hh⟩))),
    h.fields.keep (fun q hl hh => untouched hw q (.inr (.inl ⟨hl,hh⟩))),
    u,hu,fun q hl hh => (untouched hw q (.inl ⟨hl,hh⟩)).trans (mem q hl hh)⟩

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf REJ_CAP)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind)
open ShrincsGolfCandidate.S2769 (fullU)
open OracleComp.EvalDist

/-- Native code computes the remainder even if an independently supplied
answer differs from the one that won the search. The two programs agree
at every fixed answer function, including the charge for the second read. -/
def traceTree (seed : Seed) (p : Pos) (l : Nat) (s : Contest.Saved) (ds : List Nat) (above : Node) :
    OracleComp HashSpec (Option (OpenLayer × List Nat)) := do
  let leaves ← remainingM seed p l ds s
  let ctx := context p l (leaves.map Leaf.node)
  let t := above.toNat % CT (l+1)
  let pair ← fullU (up ctx p l) (judge (l+1) t) (treeShape l) (ht l)
  match pair with
  | none => pure none
  | some q =>
    let ans ← ask (HT.wordBlock p (l+1) 0 (nodes q))
    let i := HT.leaf p l
    let path := topPath p l q
    let o := OpenLayer.mk (leaves.getD (i ^^^ 1) default).node path.1 path.2
      ((leaves.getD i default).chains.map Chain.cut)
    pure (some (o,HT.unrank (w (l+1)) (L (l+1)) (V (l+1)) (ans.toNat % 2^144 % NX (l+1))))

structure Serializer where
  write : Nonce → ℕ → Pos → Signed → OpenLayer → OpenLayer → OpenLayer → OpenLayer → Sig
  agrees : ∀ n ctr p f a b c o, f.Encodable → FitsLayers p (fourLayers a b c o) →
    write n ctr p f a b c o =
      encode ((n.1,n.2,low (2^24) ctr),packFts f,packHT p a b c o)

variable (codec : Serializer)
def traceAttempt (seed : Seed) (t : Top) (n : Nonce) (d : Digest) :
    OracleComp HashSpec (Nat ⊕ Sig) := do
  let p := d.1
  let s0 ← saveM seed p 0
  let f ← ftsSignM ask d.route seed
  match ← counterM p s0.leaf.node f.roots with
  | none => pure (.inl 0)
  | some (ctr,ds) =>
    let s1 ← saveM seed p 1
    match ← traceTree seed p 0 s0 ds s1.leaf.node with
    | none => pure (.inl 1)
    | some (a,u) =>
      let s2 ← saveM seed p 2
      match ← traceTree seed p 1 s1 u s2.leaf.node with
      | none => pure (.inl 2)
      | some (b,v) =>
        let s3 ← siblingM seed t p 3
        match ← traceTree seed p 2 s2 v s3 with
        | none => pure (.inl 3)
        | some (c,z) =>
          let o ← openTopM t p z
          pure (.inr (codec.write n ctr p f a b c o))



def Same {α : Type} (h : Hash) (x y : OracleComp HashSpec α) : Prop :=
  evalWithAnswerFn h x = evalWithAnswerFn h y ∧ compBlocks h x = compBlocks h y ∧ calls h x = calls h y

theorem Same.refl {α : Type} (h : Hash) (x : OracleComp HashSpec α) : Same h x x := ⟨rfl,rfl,rfl⟩

theorem Same.bind {α β : Type} {h : Hash} {x y : OracleComp HashSpec α}
    {p q : α → OracleComp HashSpec β} (hp : Same h x y)
    (hn : Same h (p (evalWithAnswerFn h x)) (q (evalWithAnswerFn h x))) :
    Same h (x >>= p) (y >>= q) := by
  simp only [Same,evalWithAnswerFn_bind,compBlocks_bind,calls_bind,← hp.1,← hp.2.1,← hp.2.2,
    hn.1,hn.2.1,hn.2.2,and_self]

theorem same_tree (h : Hash) (seed : Seed) (p : Pos) (l : ℕ) (o : Contest.Saved)
    (ds : List ℕ) (above : Node) :
    Same h (traceTree seed p l o ds above) (cachedTreeM seed p l o ds above) := by
  unfold traceTree cachedTreeM
  refine Same.bind (.refl h _) ?_
  dsimp only
  refine Same.bind (.refl h _) ?_
  generalize eq : evalWithAnswerFn h (fullU ..) = pair
  cases pair with
  | none => exact .refl _ _
  | some q =>
    obtain ⟨_,ds',hh,_⟩ := SearchProof.up_good h _ _ _ _ _ eq
    refine Same.bind (.refl h _) ?_
    rw [show evalWithAnswerFn h (ask (HT.wordBlock p (l+1) 0 (nodes q))) =
      h (asQuery (HT.wordBlock p (l+1) 0 (nodes q))) from evalWithAnswerFn_hQuery _ _]
    unfold Contest.hit at hh ⊢
    dsimp only at hh ⊢
    split at hh
    · rename_i cond
      rw [if_pos cond]
      exact .refl _ _
    · cases hh


open Wots HT
attribute [local irreducible] attemptM cachedTreeM saveM signTreeM ftsSignM openTopM counterM siblingM encode

theorem same_attempt (h : Hash) (seed : Seed) (t : Top) (n : Nonce) (d : Digest)
    (htop : TopOK h seed t) :
    Same h (traceAttempt codec seed t n d) (attemptM seed t n d) := by
  unfold traceAttempt attemptM
  dsimp only
  refine Same.bind (.refl h _) ?_
  refine Same.bind (.refl h _) ?_
  refine Same.bind (.refl h _) ?_
  rw [saved_node h seed d.1 0 t (by decide)]
  generalize hx : evalWithAnswerFn h (counterM ..) = x
  rcases x with _|⟨ctr,ds⟩
  · exact .refl _ _
  obtain ⟨_,hvalid,hword⟩ := counter_spec h _ _ _ hx
  rw [sibling_ok h seed d.1 htop (by decide)] at hword
  have hw : WordOK h seed d.1 0 ctr (evalWithAnswerFn h (ftsSignM ask d.route seed)).roots ds :=
    ⟨hvalid,hword⟩
  refine Same.bind (.refl h _) ?_
  refine Same.bind (same_tree h _ _ _ _ _ _) ?_
  rw [(same_tree h _ _ _ _ _ _).1,cached_eval,saved_node h seed d.1 1 t (by decide)]
  generalize ha : evalWithAnswerFn h (signTreeM ..) = a
  rcases a with _|⟨a,u⟩
  · exact .refl _ _
  obtain ⟨qa,wa,hb0⟩ := sign_step h seed d.1 htop (by decide) ctr hw ha
  refine Same.bind (.refl h _) ?_
  refine Same.bind (same_tree h _ _ _ _ _ _) ?_
  rw [(same_tree h _ _ _ _ _ _).1,cached_eval,saved_node h seed d.1 2 t (by decide)]
  generalize hb : evalWithAnswerFn h (signTreeM ..) = b
  rcases b with _|⟨b,v⟩
  · exact .refl _ _
  obtain ⟨qb,wb,hc0⟩ := sign_step h seed d.1 htop (by decide) ctr hb0 hb
  refine Same.bind (.refl h _) ?_
  refine Same.bind (same_tree h _ _ _ _ _ _) ?_
  rw [(same_tree h _ _ _ _ _ _).1,cached_eval]
  generalize hc : evalWithAnswerFn h (signTreeM ..) = c
  rcases c with _|⟨c,z⟩
  · exact .refl _ _
  obtain ⟨qc,wc,hd0⟩ := sign_step h seed d.1 htop (by decide) ctr hc0 hc
  have wd := open_step h seed d.1 htop ctr hd0
  have fit := (levels_verify h seed wa wb wc wd).1
  refine Same.bind (.refl h _) ?_
  rw [codec.agrees n ctr d.1 (evalWithAnswerFn h (ftsSignM ask d.route seed)) a b c _
    ((run h).sign_encodable d.route seed) fit]
  exact .refl _ _
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf REJ_CAP)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind)
open ShrincsGolfCandidate.S2769 (fullU)
open OracleComp.EvalDist

variable (codec : Serializer)

def traceLoop (seed : Seed) (m : Answer) (t : Top) (r : Salt) :
    ℕ → ℕ → Tops → Pairs → OracleComp HashSpec (Option Sig)
  | 0, _, _, _ => pure none
  | f+1, left, a, b => do
    let n := trialNonce r (current (f+1))
    match chooseDigest t a b (← ask (msgBlock n m)) with
    | none => traceLoop seed m t r f left a b
    | some d =>
      match ← traceAttempt codec seed t n d with
      | .inr sig => pure (some sig)
      | .inl l =>
        if stopRetry left a.length b.length l then pure none
        else traceLoop seed m t r f (left-1) (new3 l d a) (new2 l d b)

def traceFollow (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) (d : Digest) : ℕ ⊕ Sig → OracleComp HashSpec (Option Sig)
  | .inr y => pure (some y)
  | .inl l =>
    if stopRetry left a.length b.length l then pure none else
      traceLoop codec seed m t r f (left-1) (new3 l d a) (new2 l d b)

def traceDispatch (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) (x : Answer) : OracleComp HashSpec (Option Sig) :=
  match chooseDigest t a b x with
  | none => traceLoop codec seed m t r f left a b
  | some d => traceAttempt codec seed t (trialNonce r (current (f+1))) d >>= traceFollow codec seed t m r f left a b d

theorem traceDispatch_eq (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) :
    traceLoop codec seed m t r (f+1) left a b =
      ask (msgBlock (trialNonce r (current (f+1))) m) >>= traceDispatch codec seed t m r f left a b := by
  rw [traceLoop]
  apply congrArg (Bind.bind (ask (msgBlock (trialNonce r (current (f+1))) m)))
  funext x
  unfold traceDispatch
  cases chooseDigest t a b x with
  | none => rfl
  | some d =>
    apply congrArg (Bind.bind (traceAttempt codec seed t (trialNonce r (current (f+1))) d))
    funext y
    cases y <;> rfl


theorem same_loop (h : Hash) (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) (htop : TopOK h seed t) :
    Same h (traceLoop codec seed m t r f left a b) (signLoopM seed m t r f left a b) := by
  induction f generalizing left a b with
  | zero => rw [traceLoop,signLoopM];exact .refl _ _
  | succ f ih =>
    rw [traceDispatch_eq,dispatch_eq]
    refine Same.bind (.refl _ _) ?_
    unfold traceDispatch dispatch
    cases chooseDigest .. with
    | none => exact ih _ _ _
    | some d =>
      refine Same.bind (same_attempt codec h _ _ _ _ htop) ?_
      cases evalWithAnswerFn h (traceAttempt codec ..) with
      | inr sig => exact .refl _ _
      | inl l =>
        rw [traceFollow,follow]
        split
        · exact .refl _ _
        · exact ih _ _ _

def traceTop (sk : SecretKey) (m : Message) : Option Top → OracleComp HashSpec (Option Sig)
  | none => pure none
  | some t => do
    let x ← ask (saltBlock (skPrfOf sk) m)
    traceLoop codec (skSeedOf sk) m t (low (2^SALT_BITS) x.toNat) (2^CAP_POW) REJ_CAP [] []

theorem same_sign (h : Hash) (sk : SecretKey) (m : Message) :
    Same h (makeTopM (skSeedOf sk) >>= traceTop codec sk m) (signIdeal sk m) := by
  rw [sign_program]
  refine Same.bind (.refl _ _) ?_
  cases ht : evalWithAnswerFn h (makeTopM ..) with
  | none => exact .refl _ _
  | some t =>
    rw [traceTop,afterTop]
    exact Same.bind (.refl _ _) (same_loop codec h _ _ _ _ _ _ _ _ (top_ok h _ ht))
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf REJ_CAP)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind)
open ShrincsGolfCandidate.S2769 (fullU)
open OracleComp.EvalDist
/-- An attempt can stop at any of four depths. Charge both the steps and
cycles of the branch actually taken against its budget. -/
def Priced {α : Type} (s : MachineState) (p : OracleComp HashSpec α)
    (cap used : ℕ) (price : α → ℕ) (P : MachineState → α → Prop) :=
  SimRun signImage s p cap (fun u x fee =>
    P u x ∧ used + fee.steps ≤ price x ∧ used + fee.cycles ≤ price x)

section
variable {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
  {q : α → OracleComp HashSpec β} {cap used d e : ℕ}
  {P : MachineState → α → Prop} {Q : MachineState → β → Prop}

theorem Priced.prepend {price : β → ℕ}
    (h : Within signImage s p d P)
    (k : ∀ u x, P u x → Priced u (q x) e (used+d) price Q) :
    Priced s (p >>= q) (d+e) used price Q := by
  refine (SimRun.bind (P₂ := fun _ _ _ v y fee =>
    Q v y ∧ used+d+fee.steps ≤ price y ∧ used+d+fee.cycles ≤ price y)
    h (fun u x _ a _ => k u x a.1)).conseq le_rfl ?_
  rintro v y _ ⟨_,_,_,_,⟨_,hc⟩,hs,⟨ok,a,b⟩,_,rfl⟩ _
  exact ⟨ok,by simp only [ExecCost.add];omega,by simp only [ExecCost.add];omega⟩

theorem Priced.finish {price : α → ℕ} (x : α)
    (h : Within signImage s (pure x) d P) (hc : d ≤ cap) (hb : used+d ≤ price x) :
    Priced s (pure x) cap used price P := by
  apply SimRun0.conseq h hc
  rintro v y c ⟨⟨ok,cy⟩,out⟩ hs
  have eq : y = x := out (fun z => z = x) (by exact rfl)
  subst y
  exact ⟨⟨ok,by omega,by omega⟩,out⟩

theorem Priced.bind {price : α → ℕ} (h : Priced s p cap 0 price P)
    (bound : cap ≤ e)
    (k : ∀ u x, P u x → price x ≤ e ∧ Within signImage u (q x) (e-price x) Q) :
    Within signImage s (p >>= q) e Q := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h fuel (by omega) (fun a => q a >>= cont) R
  rintro t a c₁ ⟨⟨post,hs,hc⟩,oa⟩ _
  obtain ⟨pay,tail⟩ := k t a post
  apply tail (fuel - c₁.steps) (by omega) cont
    (fun r b nb nc =>
      R (r.charge c₁.cycles c₁.blocks) b (c₁.blocks + nb) (c₁.calls + nc))
  rintro u b c₂ ⟨⟨done,cy⟩,ob⟩ st
  have goal := hcont u b (c₁.add c₂) ⟨⟨done,by simp only [ExecCost.add];omega⟩,oa.bind ob⟩
    (by simp only [ExecCost.add];omega)
  rw [Nat.sub_sub]
  refine goal.conseq ?_
  intro r g nb nc hr
  simpa [ExecCost.add,charge_charge,Nat.add_assoc] using hr

end

def credit (left : ℕ) (a : Tops) (b : Pairs) := 2*left - (b.length + 2*a.length)

theorem credit_stop {left l : ℕ} {a : Tops} {b : Pairs} :
    stopRetry left a.length b.length l ↔ credit left a b < retryCharge l := by
  unfold stopRetry credit retryCharge
  split_ifs <;> omega

theorem credit_next {left l : ℕ} {a : Tops} {b : Pairs} (d : Digest)
    (_h : retryCharge l ≤ credit left a b) :
    credit (left-1) (new3 l d a) (new2 l d b) = credit left a b - retryCharge l := by
  unfold credit retryCharge at *
  unfold new3 new2
  split_ifs at * <;> (try simp only [List.length_cons]) <;> omega

def price : ℕ ⊕ Sig → ℕ
  | .inl l => 930000000 * retryCharge l
  | .inr _ => 3720000000

def rest (f c : ℕ) := 258*f + 930003023*c + 3720000042
def plan (f c : ℕ) := 2981 + rest f c

theorem budget_fits :
    577196786 + 673138 + 190 + plan (2^26) 50 + 42 < CYCLE_LIMIT := by decide +kernel

theorem paid (f c : ℕ) (y : ℕ ⊕ Sig) : price y + 42 ≤ rest f c := by
  cases y <;> simp only [price,rest]
  · unfold retryCharge;split_ifs <;> omega
  · omega

theorem remaining {f c l : ℕ} (h : retryCharge l ≤ c) :
    38 + plan f (c-retryCharge l) ≤ rest f c - price (.inl l) := by
  rw [price]
  unfold plan rest retryCharge at *
  split_ifs at * <;> omega

variable (codec : Serializer)

def Costed (R : Region) (seed : Seed) (t : Top) (m : Answer) : Prop :=
  ∀ (r : Salt) (i : Trial) (left : ℕ) (a : Tops) (b : Pairs) (d : Digest) (s : MachineState),
    left ≤ 50 → AttemptEntry R t m r i left a b d s →
    Priced s (traceAttempt codec seed t (trialNonce r i) d) 3720000000 0 price
      (AttemptResult R t m r i left a b d)

def ChargedFuel (R : Region) (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f : ℕ) : Prop :=
  ∀ (left : ℕ) (a : Tops) (b : Pairs) (s : MachineState), left ≤ REJ_CAP →
    Ready R t m r (2^26-f) (credit left a b) a b s →
    s.pc = (if f = 0 then 0x1758 else 0x12dc) →
    SimRun signImage s (traceLoop codec seed m t r f left a b) (plan f (credit left a b))
      (fun u out cost => Done u out ∧ cost.cycles ≤ plan f (credit left a b))

section
variable {R : Region} {seed : Seed} {t : Top} {m : Answer} {r : Salt}
  {f left : ℕ} {a : Tops} {b : Pairs} {s v : MachineState} {d : Digest}

theorem trace_after (ih : ChargedFuel codec R seed t m r f) (hf : f+1 ≤ 2^26)
    (hi : (current (f+1)).val = 2^26-(f+1)) (hl : left ≤ REJ_CAP)
    (y : ℕ ⊕ Sig) (h : AttemptResult R t m r (current (f+1)) (credit left a b) a b d s y) :
    SimRun signImage s (traceFollow codec seed t m r f left a b d y) ((rest f (credit left a b)-price y))
      (fun u out cost => Done u out ∧ cost.cycles ≤ (rest f (credit left a b)-price y)) := by
  have hp := paid f (credit left a b) y
  cases y with
  | inr sig =>
    obtain ⟨u,su,hu⟩ := accept_steps s h.1 h.2.1 h.2.2.1 sig h.2.2.2
    rw [traceFollow]
    refine (SimRun.of_steps_val _ su).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hu,by change 4 ≤ _;omega⟩
  | inl l =>
    rw [traceFollow]
    by_cases stop : stopRetry left a.length b.length l
    · obtain ⟨u,su,hu⟩ := exhausted h (credit_stop.mp stop)
      rw [if_pos stop]
      refine (SimRun.of_steps_val _ su).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact ⟨hu,by change 11 ≤ _;omega⟩
    · rw [if_neg stop]
      have more := le_of_not_gt (mt credit_stop.mpr stop)
      obtain ⟨u,k,su,hk,pu,hu⟩ := restart h (by omega) more
      have hj : (current (f+1)).val + 1 = 2^26-f := by omega
      rw [hj,← credit_next d more] at hu
      have pc : u.pc = (if f = 0 then 0x1758 else 0x12dc) := by
        rw [pu]; split_ifs <;> first | rfl | omega
      have aux := ih (left-1) _ _ u (by omega) hu pc
      have pay := remaining (f:=f) more
      rw [← credit_next d more] at pay
      refine (SimRun.steps_then su aux).conseq (by omega) ?_
      rintro _ _ _ ⟨fee,⟨hd,hc⟩,_,rfl⟩ _
      exact ⟨hd,by simp only [ExecCost.add];omega⟩

theorem trace_tail (spec : Costed codec R seed t m) (ih : ChargedFuel codec R seed t m r f)
    (hf : f+1 ≤ 2^26) (hi : (current (f+1)).val = 2^26-(f+1)) (hl : left ≤ REJ_CAP)
    (h : Ready R t m r (2^26-(f+1)) (credit left a b) a b s)
    (x : Answer) (fee : ExecCost) (he : Decision s v t a b x fee) :
    SimRun signImage v (traceDispatch codec seed t m r f left a b x) (3 + plan f (credit left a b))
      (fun u out cost => Done u out ∧ cost.cycles ≤ 3 + plan f (credit left a b)) := by
  unfold traceDispatch
  cases hd : chooseDigest t a b x with
  | none =>
    have hn : ¬ eligible t a b x := by rw [choose_spec,hd];simp
    have pv : v.pc = 0x12d0 := he.destination.elim (fun e => (hn e.2).elim) And.left
    have hv := h.keep he.regs he.mem (j := 2^26-(f+1)) (by rw [he.counter,h.loop.trial])
    obtain ⟨u,su,pu,hu⟩ := Signer.advance hv pv (by omega)
    rw [show 2^26-(f+1)+1 = 2^26-f by omega] at hu
    have pc : u.pc = (if f = 0 then 0x1758 else 0x12dc) := by
      rw [pu];split_ifs <;> first | rfl | omega
    refine (SimRun.steps_then su (ih left a b u hl hu pc)).conseq le_rfl ?_
    rintro _ _ _ ⟨fee,⟨ho,hc⟩,_,rfl⟩ _
    exact ⟨ho,Nat.add_le_add_left hc 3⟩
  | some d =>
    obtain ⟨u,k,c,su,hk,hc,hu⟩ := route_hit h he hd hi
    have hcap : credit left a b ≤ 50 := by unfold credit;unfold REJ_CAP at hl;omega
    have call := spec r (current (f+1)) _ a b d u hcap hu
    have full : Within signImage u
        (traceAttempt codec seed t (trialNonce r (current (f+1))) d >>=
          traceFollow codec seed t m r f left a b d) (rest f (credit left a b)) Done :=
      Priced.bind call (by unfold rest;omega) fun _ y h =>
        ⟨by have := paid f (credit left a b) y;omega,trace_after codec ih hf hi hl y h⟩
    refine (SimRun.steps_then su full).conseq (by unfold plan;omega) ?_
    rintro _ _ _ ⟨_,⟨ho,hz⟩,_,rfl⟩ _
    exact ⟨ho,by simp only [ExecCost.add];unfold plan;omega⟩

/-- All oracle answers, including arbitrary sequences of ineligible digests
and failed layers. Each consumed trial pays at most 258 cycles. A routed
attempt pays at most 2,981 cycles of setup and 38 of retry control flow. -/
theorem trace_loop (spec : Costed codec R seed t m) (r : Salt) (f : ℕ)
    (hf : f ≤ 2^26) : ChargedFuel codec R seed t m r f := by
  induction f with
  | zero =>
    intro left a b s _ h hp
    obtain ⟨u,su,hu⟩ := fail_steps s hp h.frame
    rw [traceLoop]
    refine (SimRun.of_steps_val _ su).conseq (by unfold plan rest;omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hu,by change 1 ≤ _;unfold plan rest;omega⟩
  | succ f ih =>
    intro left a b s hl h hp
    have hi : (current (f+1)).val = 2^26-(f+1) := by
      change (2^26-(f+1)) % 2^26 = _
      exact Nat.mod_eq_of_lt (by omega)
    have scanOne := trial s r m (current (f+1)) t a b h.tables (hi.symm ▸ h.loop) hp
    rw [traceDispatch_eq]
    refine (scanOne.bind (m₂ := 3 + plan f (credit left a b))
      (P₂ := fun _ _ _ u out cost => Done u out ∧ cost.cycles ≤ 3 + plan f (credit left a b))
      (fun _ x fee he _ => trace_tail codec spec (ih (by omega)) hf hi hl h x fee he)).conseq
      (by unfold plan rest;omega) ?_
    rintro _ _ _ ⟨_,_,_,_,he,_,⟨ho,hc⟩,_,rfl⟩ _
    have := he.cycles
    exact ⟨ho,by simp only [ExecCost.add];unfold plan rest at *;omega⟩


end


theorem run_trace_top {Q : Top → MachineState → Prop} {R : Top → Region}
    {sk : SecretKey} {m : Message} {P : ℕ} (init : InitSpec Q R sk m P)
    (att : ∀ t, Costed codec (R t) (skSeedOf sk) t m)
    (s : MachineState) (a : Option Top) (h : TopResult Q s a) :
    SimRun signImage s (traceTop codec sk m a) (P + 190 + plan (2^26) 50)
      (fun u out c => Done u out ∧ c.cycles ≤ P + 190 + plan (2^26) 50) := by
  cases a with
  | none =>
    obtain ⟨v,sv,pv,hv,fv⟩ := early_fail .sign (by decide) s h.1 h.2.2 h.2.1
    have he : Done v none := by
      refine ⟨pv,fv,?_⟩
      rw [sign_return,hv]; rfl
    rw [traceTop]
    refine (SimRun.of_steps_val _ (show Steps signImage s 2 2 v from sv)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨he,by change 2 ≤ _;omega⟩
  | some t =>
    obtain ⟨v,k,c,sv,hk,hc,hv⟩ := init t s h
    have hs := SaltSetup.run hv
    have full := hs.bind
      (ideal₂ := fun x => traceLoop codec (skSeedOf sk) m t (low (2^SALT_BITS) x.toNat)
        (2^CAP_POW) REJ_CAP [] [])
      (m₂ := plan (2^26) 50)
      (P₂ := fun _ _ _ u out fee => Done u out ∧ fee.cycles ≤ plan (2^26) 50)
      (fun u x _ hh _ => trace_loop codec (att t) (low (2^SALT_BITS) x.toNat) (2^26)
        le_rfl REJ_CAP [] [] u le_rfl hh.2.1 hh.1)
    rw [traceTop]
    refine (SimRun.steps_then sv full).conseq (by omega) ?_
    rintro _ _ _ ⟨_,⟨_,_,_,_,⟨_,_,hsalt,_⟩,_,⟨ho,hz⟩,_,rfl⟩,_,rfl⟩ _
    exact ⟨ho,by simp only [ExecCost.add];omega⟩

/-- The cycle envelope includes one top-tree construction, one initialization,
the salt query, 2^26 trial opportunities and at most 26 signing attempts.
The final 42 cycles cover the outer setup, restore and entry/exit stubs. -/
theorem trace_body {Q : Top → MachineState → Prop} {R : Top → Region}
    {sk : SecretKey} {m : Message} {T P : ℕ}
    (top : TopSpec Q sk m T) (init : InitSpec Q R sk m P)
    (att : ∀ t, Costed codec (R t) (skSeedOf sk) t m)
    (bound : T + P + 190 + plan (2^26) 50 + 42 < CYCLE_LIMIT) :
    Body .sign (sk,m) := by
  have full := SimRun.bind (ideal₂ := traceTop codec sk m) (m₂ := P + 190 + plan (2^26) 50)
    (P₂ := fun _ _ _ u out fee => Done u out ∧ fee.cycles ≤ P + 190 + plan (2^26) 50)
    top (fun s a _ h _ => run_trace_top codec init att s a h.1)
  refine ⟨makeTopM (skSeedOf sk) >>= traceTop codec sk m,?_,?_⟩
  case refine_2 =>
    intro h
    obtain ⟨ho,hb,hc⟩ := same_sign codec h sk m
    exact ⟨ho,hb,hc.ge⟩
  apply inner_to_body .sign (sk,m) _ (T + (P + 190 + plan (2^26) 50))
  · change 18 + (_ + 16) ≤ CYCLE_LIMIT - 9
    omega
  refine full.conseq le_rfl ?_
  rintro u y _ ⟨_,_,_,_,⟨_,hc⟩,_,⟨⟨pu,fu,hu⟩,hz⟩,_,rfl⟩ _
  refine ⟨pu,fu,hu,?_⟩
  simp only [ExecCost.add,setupCost,restoreCost,exitSteps,reduceCtorEq,↓reduceIte]
  omega


end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

variable (codec : Serializer)

def lowerM (seed : Seed) (t : Top) (p : Pos) (n : Nonce) (s0 : Contest.Saved) (f : Signed)
    (ctr : ℕ) (ds : List ℕ) : OracleComp HashSpec (ℕ ⊕ Sig) := do
    let s1 ← saveM seed p 1
    match ← traceTree seed p 0 s0 ds s1.leaf.node with
    | none => pure (.inl 1)
    | some (a,u) =>
      let s2 ← saveM seed p 2
      match ← traceTree seed p 1 s1 u s2.leaf.node with
      | none => pure (.inl 2)
      | some (b,v) =>
        let s3 ← siblingM seed t p 3
        match ← traceTree seed p 2 s2 v s3 with
        | none => pure (.inl 3)
        | some (c,z) =>
          let o ← openTopM t p z
          pure (.inr (codec.write n ctr p f a b c o))

def ChargedLower (seed : Seed) (t : Top) (m : Answer) :=
  ∀ {s w : MachineState} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs} {d : Digest}
    {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ},
    left ≤ 50 → AttemptEntry (Init.region seed t) t m r i left a b d s →
    FirstHit s w d.1 o f j ds →
    Priced w (lowerM codec seed t d.1 (trialNonce r i) o f j ds) 3432132701 287867299 price
      (AttemptResult (Init.region seed t) t m r i left a b d)

theorem charge_attempt (lower : ChargedLower codec seed t m) :
    Costed codec (Init.region seed t) seed t m := by
  intro r i left a b d s cap entry
  let P := AttemptResult (Init.region seed t) t m r i left a b d
  let k (o : Contest.Saved) (f : Signed) : Option (ℕ × List ℕ) → OracleComp HashSpec (ℕ ⊕ Sig) :=
    fun y => match y with
    | none => pure (.inl 0)
    | some (ctr,ds) => lowerM codec seed t d.1 (trialNonce r i) o f ctr ds
  change Priced s (saveM seed d.1 0 >>= fun o =>
    ftsSignM ask d.route seed >>= fun f => counterM d.1 o.leaf.node f.roots >>= k o f)
    3720000000 0 price P
  have c := state entry
  have eq : 3720000000 = 524422+(3+RingBuild.buildRingCycles+(149267221+3432132701)) := by
    rw [RingBuild.build_ring_cycles]
  rw [eq]
  refine Priced.prepend (first_save entry) ?_
  intro u o ho
  refine Priced.prepend (RingBuild.attempt_ring ho.ring) ?_
  rintro v f ⟨pc,ret⟩
  have hr := after_ring c ho pc ret
  refine Priced.prepend (Counter.run_counter hr.setup) ?_
  intro w y hw
  cases y with
  | none =>
    change Priced w (pure (.inl 0 : ℕ ⊕ Sig)) 3432132701 _ price P
    refine Priced.finish (Sum.inl 0 : ℕ ⊕ Sig) (no_hit entry hr hw) (by decide) ?_
    rw [RingBuild.build_ring_cycles]
    decide
  | some y =>
    obtain ⟨j,ds⟩ := y
    rw [RingBuild.build_ring_cycles]
    exact lower cap entry (first_hit hr hw)

theorem body_of_lower {sk : SecretKey} {msg : Message}
    (lower : ∀ t, ChargedLower codec (ShrincsGolfCandidate.S2795.skSeedOf sk) t msg) :
    Body .sign (sk,msg) := by
  exact trace_body codec (AVL.TreeInit.Batch.native_batch_top sk msg)
    (Init.initialization sk msg) (fun t => charge_attempt codec (lower t)) budget_fits
end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

structure Loaded (s : MachineState) (p : Pos) (l : ℕ) (o : Contest.Saved) : Prop where
  stored : LowerSave.storedAt s l o.co o.co.length
  sibling : SiblingAt s l o.leaf.node
  coeffLen : o.co.length = S2769.grpCoefs l (sibIndex p l/12)
  bound : ∀ k < o.co.length, o.co.getD k 0 < S2769.P_F

theorem load_saved (h : LowerSave.Returned s u l sp o) (hl : l < 3)
    (path : Digits.PathData s p) : Loaded u p l o := by
  refine ⟨h.stored,h.sibling,?_,h.coeffBound⟩
  rw [h.coeff,show (s.getMem (leafIndexSlot l)).toNat = HT.leaf p l from path.leaves l (by omega),
    sibIndex,LowerArithmetic.same_sibling_group]

def hasSaved (l : ℕ) (q : Word) :=
  (frameLow l ≤ q.toNat ∧ q.toNat < frameLow l+600) ∨
    (364464+16*l ≤ q.toNat ∧ q.toNat < 364480+16*l)

theorem Loaded.keep (h : Loaded s p l o) (hl : l < 3)
    (hm : ∀ q, hasSaved l q → u.getMem q = s.getMem q) : Loaded u p l o := by
  refine ⟨?_,?_,h.coeffLen,h.bound⟩
  · intro j hj
    have lim := (Universal.group_math (by omega : l < 4)
      (LowerSave.sibling_index_bound (p:=p) hl).2).2.2.2.2.2.2.2
    have bound : j < 25 := by rw [← h.coeffLen] at lim;omega
    have lo := LowerSave.stored_zero hl bound
    have mi : (savedCoeffSlot l j+8#64).toNat = frameLow l+24*j+8 :=
      LowerSave.stored_limb hl bound (by decide : 1<3)
    have hi : (savedCoeffSlot l j+16#64).toNat = frameLow l+24*j+16 :=
      LowerSave.stored_limb hl bound (by decide : 2<3)
    have old := h.stored j hj
    exact ⟨(hm _ (.inl (by omega))).trans old.low,(hm _ (.inl (by omega))).trans old.mid,
      by rw [hm _ (.inl (by omega))];exact old.high⟩
  · unfold SiblingAt
    rw [hm _ (by unfold hasSaved;interval_cases l <;> decide),
        hm _ (by unfold hasSaved;interval_cases l <;> decide)]
    exact h.sibling

theorem FirstHit.load (h : FirstHit s w d.1 o f j ds)
    (entry : AttemptEntry (Init.region seed t) t m r i left a b d s) :
    Loaded w d.1 0 o := by
  obtain ⟨u,h0,m⟩ := h.memory
  have c := state entry
  refine (load_saved h0 (by decide) ((enter entry c).2.1.path c.path)).keep (by decide) ?_
  intro q hq
  unfold hasSaved frameLow at hq
  apply m <;> omega

theorem make_input (h : Loaded s p l o) (hl : l < 3) (data : Init.Data seed t s)
    (path : Digits.PathData s p) (dg : LowerLeaf.Digits s l ds)
    (pc : s.pc = 0x23d8) (hs : s.getReg .x2 = sp) (arg : s.getReg .x10 = BitVec.ofNat 64 l) :
    LowerMake.Input s seed p l sp ds o := by
  have hl' : l < 4 := by omega
  have n := leaves data.pre.high hl'
  refine ⟨⟨pc,hs,room.toRoom,⟨⟨by decide,by decide,by decide⟩,by decide⟩,hl,arg,?_,n⟩,
    by decide,dg,h.stored,h.sibling,h.coeffLen,h.bound,chain_meta data.pre.high path hl',
    data.pre.lowSeed,data.pre.highSeed,?_,n⟩
  · change s.getMem (Digits.leafAddr l) = _
    rw [← path.leaves l hl',BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · have tr := path.trees l hl'
    interval_cases l <;> exact tr

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 11 instructions, 11 ordinary cycles. -/
def topSiblingCode : List (BitVec 32) := [
  0x00491913#32, 0x00057537#32, 0xc6050513#32, 0x01250533#32, 0x00853583#32,
  0x00053503#32, 0x00059637#32, 0xfb060613#32, 0x02b63c23#32, 0x02a63823#32,
  0x0a40006f#32]

shrincs_block topSiblingRun := symRun {noAlias := true} topSiblingCode 0x577c#64 11

theorem topSibling_at : CodeAt signImage 0x577c#64 topSiblingCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

open LowerSave (entered saveEnterRun saveEnter_at SaveRegs)
def readTop (s : MachineState) := topSiblingRun.res.toState (entered s)
def leafPtr (p : Pos) := Init.leafCopy (sibIndex p 3)

theorem sib_bound (p : Pos) : sibIndex p 3 < 412 :=
  ShrincsGolfCandidate.S2795.Red.xor_one_lt (n:=206) (Nat.mod_lt _ (by decide : 0 < N 3))

theorem ptr_add (p : Pos) :
    BitVec.ofNat 64 (sibIndex p 3) <<< 4 + 355424#64 = leafPtr p := by
  have := sib_bound p
  rw [BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,leafPtr,Init.leafCopy,Init.iw,BitVec.toNat_ofNat]
  rw [BitVec.toNat_ofNat]
  omega

theorem ptr_nat (p : Pos) : (leafPtr p).toNat = 355424 + 16*sibIndex p 3 ∧
    (leafPtr p+8#64).toNat = 355432 + 16*sibIndex p 3 := by
  have := sib_bound p
  simp only [leafPtr,Init.leafCopy,Init.iw,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (8#64).toNat = 8 by rfl]
  constructor <;> omega

structure PinnedTop (s u : MachineState) (p : Pos) : Prop where
  atPC : u.pc = 0x577c
  stack : u.getReg .x2 = LowerSave.saveAdjusted sp
  arg : u.getReg .x18 = BitVec.ofNat 64 (sibIndex p 3)
  mem : ∀ q : Word, q.toNat < 16769056 ∨ 16769088 ≤ q.toNat → u.getMem q = s.getMem q
  saved : LowerSave.Saved s u sp
  regs : RegsPreserved [.x1,.x2,.x8,.x9,.x10,.x11,.x18] s u

theorem start_top (hp : s.pc = 0x5740) (hs : s.getReg .x2 = sp)
    (h10 : s.getReg .x10 = 3) (path : Digits.PathData s p) :
    Steps signImage s 15 15 (entered s) ∧ PinnedTop s (entered s) p := by
  have ob : saveEnterRun.res.obligs s := by
    simp only [Result.obligs,saveEnterRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hs,h10]
    decide
  have leaf : s.getMem (leafIndexSlot 3) = BitVec.ofNat 64 (HT.leaf p 3) := by
    rw [← path.leaves 3 (by decide),BitVec.ofNat_toNat,BitVec.setWidth_eq];rfl
  have mt (q : Word) : (entered s).getMem q =
      if q = 16769056 then s.getReg .x18 else if q = 16769064 then s.getReg .x9 else
      if q = 16769072 then s.getReg .x8 else if q = 16769080 then s.getReg .x1 else s.getMem q := by
    rw [entered,Result.toState,SymState.toState_getMem]
    simp only [saveEnterRun.res,memEval,Addr.eval,E.eval,hs];rfl
  refine ⟨symRun_sound saveEnterRun saveEnter_at s hp ob,?_,?_,?_,?_,?_,SymState.regsPreserved rfl s _⟩
  · simp only [entered,Result.toState,SymState.toState_pc,saveEnterRun.res,E.eval,CmpOp.eval,h10]
    rfl
  · change s.getReg .x2+_ = _;rw [hs];rfl
  · simp only [entered,Result.toState,SymState.toState_getReg,saveEnterRun.res,RegFile.get,E.eval,BinOp.eval,h10]
    change s.getMem (leafIndexSlot 3) ^^^ 1#64 = _
    rw [leaf];exact LowerSave.sibling_word _
  · intro q hq
    rw [mt]
    split_ifs with h h h h <;> first | rfl | subst q; exact absurd hq (by decide)
  · intro rr hr
    simp only [SaveRegs,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> rw [mt] <;> rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

open LowerSave (entered saveEnterRun saveEnter_at SaveRegs)
def topStore (s : MachineState) := topSiblingRun.res.toState s

def copied (q : Word) := q.toNat < 364512 ∨ 364528 ≤ q.toNat

theorem copy_top (h : PinnedTop s u p) (z : Init.Precomputed seed t s) :
    Steps signImage u 11 11 (topStore u) ∧ (topStore u).pc = 0x5848 ∧
    (topStore u).getReg .x2 = LowerSave.saveAdjusted sp ∧
    RegsPreserved [.x10,.x11,.x12,.x18] u (topStore u) ∧
    SiblingAt (topStore u) 3 (Init.child t (sibIndex p 3)).node ∧
    ∀ q, copied q → (topStore u).getMem q = u.getMem q := by
  have a : (u.getReg .x18 <<< ((4#64).toNat % 64)) + 355424#64 = leafPtr p := by
    rw [h.arg];exact ptr_add p
  have a' : (u.getReg .x18 <<< ((4#64).toNat % 64)) + 355432#64 = leafPtr p+8#64 := by
    rw [←a,add_assoc];rfl
  obtain ⟨lo,hi⟩ := ptr_nat p
  have lim := sib_bound p
  have acc : accessValid (leafPtr p) 8 = true ∧ accessValid (leafPtr p+8#64) 8 = true := by
    constructor <;> apply accessValid_of_nat <;> simp only [lo,hi,MEMORY_BYTES] <;> omega
  have ob : topSiblingRun.res.obligs u := by
    simp only [Result.obligs,topSiblingRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,a,a']
    repeat' first | constructor | exact acc.1 | exact acc.2
  have mem (q : Word) : (topStore u).getMem q =
      if q = 364512 then u.getMem (leafPtr p) else if q = 364520 then u.getMem (leafPtr p+8#64)
      else u.getMem q := by
    rw [topStore,Result.toState,SymState.toState_getMem]
    simp only [topSiblingRun.res,memEval,Addr.eval,E.eval,BinOp.eval,a,a']
    rfl
  refine ⟨symRun_sound topSiblingRun topSibling_at u h.atPC ob,rfl,h.stack,
    SymState.regsPreserved rfl u _,?_,?_⟩
  · have v : (topStore u).getMem (siblingSlot 3) = s.getMem (leafPtr p) := by
      rw [mem,if_pos (by decide)];exact h.mem _ (.inl (by omega))
    have w : (topStore u).getMem (siblingSlot 3+8#64) = s.getMem (leafPtr p+8#64) := by
      rw [mem,if_neg (by decide),if_pos (by decide)];exact h.mem _ (.inl (by omega))
    unfold SiblingAt
    rw [v,w]
    refine ⟨?_,by change (0:Word).toNat < 2;decide⟩
    change BitVec.ofNat 129 ((s.getMem (leafPtr p)).toNat+
      ((s.getMem (leafPtr p+8#64)).toNat+0*2^64)*2^64) = _
    rw [zero_mul,add_zero,leafPtr,show _ = _ from z.leaves _ lim,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · intro q hq
    rw [mem]
    split_ifs with e e <;> first | rfl | subst q; exact absurd hq (by unfold copied;decide)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open ShrincsGolfCandidate.Match.Tapered.Native.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {s u v w z : MachineState} {seed : Seed} {t : Top} {d : Digest} {p : Pos}
variable {x m : Answer} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs}
variable {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ}
open RingBuild (attemptRingState digitAt)

open LowerSave (siblingSlot leafIndexSlot savedCoeffSlot frameLow SiblingAt)
open LowerLeaf (Digits digitsAt cutAt layerOff)
variable {l k : ℕ} {n : Node}

open LowerSave (entered saveEnterRun saveEnter_at SaveRegs)

structure TopCopied (s u : MachineState) (n : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  stack : u.getReg .x2 = sp
  regs : ∀ q ∈ FtsVerify.preserved, u.getReg q = s.getReg q
  sibling : SiblingAt u 3 n
  mem : ∀ q : Word, copied q → (q.toNat < 16769056 ∨ 16769088 ≤ q.toNat) →
    u.getMem q = s.getMem q

theorem kept_top (rr : Reg) (h0 : rr ∈ FtsVerify.preserved)
    (h1 : rr ∉ [.x1,.x2,.x8,.x9,.x18]) :
    rr ∉ [.x10,.x11,.x12,.x18] ∧ rr ∉ [.x1,.x2,.x8,.x9,.x10,.x11,.x18] := by
  cases rr <;> first | decide | exact absurd h0 (by decide) | exact (h1 (by decide)).elim

theorem saved_top (rr : Reg) (hr : rr ∈ SaveRegs) : copied (back sp (LowerSave.saveOff rr)) := by
  simp only [SaveRegs,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> unfold copied LowerSave.saveOff <;> decide

theorem top_pop (hs : s.getReg .x2 = sp) (k : PinnedTop s u p)
    (pc : v.pc = 0x5848) (stack : v.getReg .x2 = LowerSave.saveAdjusted sp)
    (regs : RegsPreserved [.x10,.x11,.x12,.x18] u v)
    (sib : SiblingAt v 3 n) (mem : ∀ q, copied q → v.getMem q = u.getMem q) :
    ∃ w, Steps signImage v 6 6 w ∧ TopCopied s w n := by
  have saved : LowerSave.Saved s v sp := fun r hr => (mem _ (saved_top r hr)).trans (k.saved r hr)
  have kept : ∀ rr ∈ FtsVerify.preserved, rr ∉ [.x1,.x2,.x8,.x9,.x18] →
      v.getReg rr = s.getReg rr := by
    intro rr h0 h1
    obtain ⟨r0,r1⟩ := kept_top rr h0 h1
    exact (regs _ r0).trans (k.regs _ r1)
  obtain ⟨w,sw,pw,hw,rw,mw⟩ := LowerSave.pop room.toRoom pc stack hs saved kept
  refine ⟨w,sw,pw,hw,rw,?_,?_⟩
  · unfold SiblingAt MachineState.getMem
    rw [mw];exact sib
  · intro q hc hq
    exact (congrFun mw q).trans ((mem q hc).trans (k.mem q hq))

theorem top_program (seed : Seed) (t : Top) (p : Pos) :
    siblingM seed t p 3 = pure (Init.child t (sibIndex p 3)).node := by
  simp only [siblingM];rfl

theorem top_save (hp : s.pc = 0x5740) (hs : s.getReg .x2 = sp)
    (h10 : s.getReg .x10 = 3) (path : Digits.PathData s p) (data : Init.Data seed t s) :
    Within signImage s (siblingM seed t p 3) 32 (fun u n => TopCopied s u n) := by
  obtain ⟨h,k⟩ := start_top hp hs h10 path
  obtain ⟨copy,pc,stack,regs,sib,mem⟩ := copy_top k data.pre
  obtain ⟨w,sw,post⟩ := top_pop hs k pc stack regs sib mem
  rw [top_program]
  exact Within.prefix_steps ((h.trans copy).trans sw)
    (Within.ret (P:=fun u n => TopCopied s u n) _ post) (e:=32) le_rfl le_rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt

namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def stack (fp : Word) := back fp 576
def source (fp : Word) := back fp 576
def target (fp : Word) := back fp 552
def endsBase (fp : Word) := back fp 528

def pathSlot (j : ℕ) : Word := BitVec.ofNat 64 (12712240+16*j)
def saltSlot : Word := 12712408
def leafIndex : Word := LowerSave.leafIndexSlot 3
def siblingSlot : Word := LowerSave.siblingSlot 3
def cutSlot (j : ℕ) : Word := LowerLeaf.cutAt 3 j

def selected (t : Top) (p : Pos) : List Chain := (t.leaves.getD (HT.leaf p 3) default).chains
def endpointList (t : Top) (p : Pos) : List Node := ((selected t p).take 19).map Chain.last
def topCut (t : Top) (p : Pos) (ds : List ℕ) (j : ℕ) : OracleComp HashSpec Node :=
  let st := 42-ds.getD j 0
  let x := ((selected t p).getD j default).checkpoints.getD (st/8) 0
  HT.walkM ask p 3 j (endpointList t p) (st%8) (8*(st/8)) x

def openResult (t : Top) (p : Pos) (cuts : List Node) : OpenLayer :=
  ⟨(t.leaves.getD (HT.leaf p 3 ^^^ 1) default).node,(topPath p 3 t.pair).1,(topPath p 3 t.pair).2,cuts⟩

theorem open_program (t : Top) (p : Pos) (ds : List ℕ) :
    openTopM t p ds = (openResult t p <$> S2795.Scheme.seqM (topCut t p ds) 22 0) := by
  simp only [openTopM,openResult,topCut,endpointList,selected,map_eq_bind_pure_comp,Function.comp_def,
    show L 3=22 from rfl,show w 3-1=42 from rfl,show L 3-3=19 from rfl]
  rfl

theorem leaf_lt (p : Pos) : HT.leaf p 3 < 412 := by exact LeafBuild.top_leaf_bound p

theorem endpoints_len {s : MachineState} {seed : Seed} {t : Top} (p : Pos) (h : Init.Precomputed seed t s) :
    (endpointList t p).length = 19 := by
  have size : (selected t p).length = 22 := h.chains _ (leaf_lt p)
  rw [endpointList,List.length_map,List.length_take,size]
  decide

theorem endpoint_get {s : MachineState} {seed : Seed} {t : Top} (p : Pos) (h : Init.Precomputed seed t s)
    {j : ℕ} (hj : j < 19) : (endpointList t p).getD j 0 = ((selected t p).getD j default).last := by
  have size : (selected t p).length = 22 := h.chains _ (leaf_lt p)
  rw [endpointList,List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map,List.getElem?_take,hj,if_true,List.getElem?_eq_getElem (by omega : j < (selected t p).length),
    Option.map_some,Option.getD_some]
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_eq_getElem (by omega : j < (selected t p).length),Option.getD_some]

structure Room (fp : Word) : Prop extends LowerLeaf.Room fp where
  heapLow : 12853920 ≤ fp.toNat

structure Input (s : MachineState) (fp : Word) (seed : Seed) (t : Top) (p : Pos) (ds : List ℕ) : Prop where
  pc : s.pc = 0x5f48
  sp : s.getReg .x2 = fp
  room : Room fp
  prec : Init.Precomputed seed t s
  path : ∀ i, i < 412 → ∃ z : Init.Trail, z.holds i t ∧ Init.Saved s i z
  sibling : Init.nodeAt s siblingSlot (t.leaves.getD (HT.leaf p 3 ^^^ 1) default).node
  tables : Chains.Meta .signer s p 3
  index : s.getMem leafIndex = BitVec.ofNat 64 (HT.leaf p 3)
  digits : LowerLeaf.Digits s 3 ds

def keepCallee (s u : MachineState) : Prop := ∀ r ∈ ([.x24,.x25,.x26,.x27] : List Reg), u.getReg r = s.getReg r

def Stable (fp q : Word) : Prop :=
  q.toNat < fp.toNat-848 ∨ fp.toNat ≤ q.toNat

def Public (fp q : Word) : Prop :=
  Stable fp q ∧ (q.toNat < 12712240 ∨ 12712368 ≤ q.toNat) ∧ q ≠ saltSlot ∧
    (q.toNat < 1890368 ∨ 1890896 ≤ q.toNat)

structure Returned (s u : MachineState) (fp : Word) (o : OpenLayer) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  sp : u.getReg .x2 = fp
  preserved : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  sibling : Init.nodeAt u siblingSlot o.sibling
  path : ∀ j < o.path.length, Init.nodeAt u (pathSlot j) (o.path.getD j 0)
  salt : (u.getMem saltSlot).toNat = o.salt
  cuts : ∀ j < 22, NodeAt u (cutSlot j) (o.cuts.getD j 0)
  frame : ∀ q : Word, Public fp q → u.getMem q = s.getMem q

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1350000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def Ends (s : MachineState) (fp : Word) (es : List Node) : Prop :=
  ∀ j < 19, NodeAt s (endAddr (endsBase fp) j) (es.getD j 0)

theorem slot_safety {fp : Word} (room : Room fp) {d : ℕ}
    (hd : 24 ≤ d) (hu : d ≤ 576) (ha : d%8=0) : accessible (back fp d) ∧ Far (stack fp) (back fp d) := by
  have a0 := slot_nat room.toRoom (d:=d) (by omega)
  have a1 : back fp d+8#64 = back fp (d-8) := slot_add (k:=8) (by omega) (by omega)
  have a2 : back fp d+16#64 = back fp (d-16) := slot_add (k:=16) (by omega) (by omega)
  have a8 := slot_nat room.toRoom (d:=d-8) (by omega)
  have a16 := slot_nat room.toRoom (d:=d-16) (by omega)
  have sp : (stack fp).toNat = fp.toNat-576 := slot_nat room.toRoom (d:=576) (by decide)
  refine ⟨⟨slot_access room.toRoom (by omega) (by omega) ha,?_,?_⟩,?_⟩
  · rw [a1]
    exact slot_access room.toRoom (by omega) (by omega) (by omega)
  · rw [a2]
    exact slot_access room.toRoom (by omega) (by omega) (by omega)
  · unfold Far Distant
    rw [a1,a2,a0,a8,a16,sp]
    exact ⟨.inr (by omega),.inr (by omega),.inr (by omega)⟩

theorem end_limb {fp : Word} {j d : ℕ} (hj : j < 19) (hd : d < 3) :
    endAddr (endsBase fp) j+BitVec.ofNat 64 (8*d) = back fp (528-24*j-8*d) := by
  unfold endAddr endsBase
  rw [slot_add (d:=528) (k:=24*j) (by decide) (by omega),slot_add (by omega) (by omega)]

def WalkQuiet (fp q : Word) : Prop :=
  q.toNat < fp.toNat-848 ∨ fp.toNat-528 ≤ q.toNat

theorem walked_away {fp q : Word} {d : ℕ} (room : Room fp) (hq : WalkQuiet fp q)
    (lo : 552 ≤ d) (hi : d ≤ 576) : untouched q (back fp d) := by
  unfold WalkQuiet at hq
  have low := room.heapLow
  unfold untouched
  rw [slot_add (k:=8) (by omega) (by omega),slot_add (k:=16) (by omega) (by omega)]
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq,slot_nat room.toRoom (by omega)] <;> omega

structure WalkInput (s : MachineState) (fp : Word) (p : Pos) (j i stop : ℕ) (x : Node) : Prop where
  pc : s.pc = 0x3694
  sp : s.getReg .x2 = stack fp
  layer : s.getReg .x11 = 3#64
  leaf : (s.getReg .x12).toNat = HT.leaf p 3
  index : (s.getReg .x13).toNat = j
  start : (s.getReg .x14).toNat = i
  stop : (s.getReg .x15).toNat = stop
  tables : Chains.Meta .signer s p 3
  ends : s.getReg .x16 = endsBase fp
  src : s.getReg .x17 = source fp
  dst : s.getReg .x10 = target fp
  value : NodeAt s (source fp) x

structure Walked (s u : MachineState) (fp : Word) (x : Node) : Prop where
  pc : u.pc = s.getReg .x1 &&& ~~~1#64
  regs : ∀ r ∈ FtsVerify.preserved, u.getReg r = s.getReg r
  value : NodeAt u (target fp) x
  frame : ∀ q, WalkQuiet fp q → u.getMem q = s.getMem q

theorem walk {s : MachineState} {fp : Word} {p : Pos} {j i n : ℕ} {x : Node} {es : List Node}
    (room : Room fp) (hj : j < 22) (hn : i+n ≤ 42)
    (h : WalkInput s fp p j i (i+n) x) (ends : Ends s fp es) (hlen : es.length = 19) :
    Within signImage s (HT.walkM ask p 3 j es n i x) (71+226*n) (fun u y => Walked s u fp y) := by
  have low := room.chainLow
  have high := room.high
  have aligned := room.aligned
  have sp : (stack fp).toNat = fp.toNat-576 := slot_nat room.toRoom (d:=576) (by decide)
  have src := slot_safety room (d:=576) (by decide) (by decide) (by decide)
  have dst := slot_safety room (d:=552) (by decide) (by decide) (by decide)
  have args : Chains.Incoming .signer s p 3 j i (i+n) x :=
    ⟨h.pc,by rw [h.sp];unfold Chains.Room;rw [sp];unfold MEMORY_BYTES;omega,
      by rw [h.sp,sp];omega,by rw [h.sp,sp,show Caller.dataStart .signer=16773168 from rfl];omega,
      h.layer,h.leaf,h.index,h.start,h.stop,h.tables,by rw [h.src];exact src.1,by rw [h.dst];exact dst.1,
      by rw [h.src];exact h.value,by rw [h.sp,h.src];exact src.2,by rw [h.sp,h.dst];exact dst.2⟩
  have result {u : MachineState} {y : Node} (r : FinishedChain s u y) : Walked s u fp y := by
    refine ⟨r.pc,r.regs,by simpa only [h.dst] using r.out,?_⟩
    intro q qh
    apply r.mem q
    · rw [h.sp]
      unfold Distant
      rw [sp]
      unfold WalkQuiet at qh
      omega
    · rw [h.src]
      exact walked_away room qh (by decide) (by decide)
    · rw [h.dst]
      exact walked_away room qh (by decide) (by decide)
  by_cases ordinary : j < 19
  · exact (Chains.ordinary args (by decide) ordinary (by omega) rfl es).conseq
      (by omega) (fun _ _ c w _ => ⟨result w.1,by have := w.2.2.2;omega⟩)
  · have ep : Chains.Endpoints s 3 es := by
      refine ⟨hlen,?_⟩
      intro d hd
      change d < 19 at hd
      have eq : endAddr (endsBase fp) d = back fp (528-24*d) := slot_add (d:=528) (k:=24*d) (by decide) (by omega)
      have valid := slot_safety room (d:=528-24*d) (by omega) (by omega) (by omega)
      have away (k : ℕ) (hk : k<3) : untouched (endAddr (endsBase fp) d+BitVec.ofNat 64 (8*k)) (source fp) := by
        rw [end_limb hd hk]
        unfold source untouched
        rw [slot_add (d:=576) (k:=8) (by decide) (by decide),slot_add (d:=576) (k:=16) (by decide) (by decide)]
        refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq,slot_nat room.toRoom (by omega),slot_nat room.toRoom (by decide)] <;> omega
      simp only [h.ends,h.sp,h.src]
      refine ⟨by rw [eq];exact valid.1,by rw [eq];exact valid.2,?_,away 1 (by decide),away 2 (by decide),ends d hd⟩
      simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using away 0 (by decide)
    exact (Chains.folded args (by decide) (by change 19 ≤ j;omega) hj hn rfl ep).conseq
      (by omega) (fun _ _ c w _ => ⟨result w.1,by have := w.2.2.2;omega⟩)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1350000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 11 instructions, 11 ordinary cycles. -/
def openPushCode : List (BitVec 32) := [
  0xdc010113#32, 0x22113c23#32, 0x22813823#32, 0x22913423#32, 0x23213023#32,
  0x21313c23#32, 0x21413823#32, 0x21513423#32, 0x21613023#32, 0x1f713c23#32,
  0x24010413#32]

shrincs_block openPushRun := symRun {noAlias := true} openPushCode 0x5f48#64 11

theorem openPush_at : CodeAt signImage 0x5f48#64 openPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def openPopCode : List (BitVec 32) := [
  0x23813083#32, 0x23013403#32, 0x22813483#32, 0x22013903#32, 0x21813983#32,
  0x21013a03#32, 0x20813a83#32, 0x20013b03#32, 0x1f813b83#32, 0x24010113#32,
  0x00008067#32]

shrincs_block openPopRun := symRun {noAlias := true} openPopCode 0x62b8#64 11

theorem openPop_at : CodeAt signImage 0x62b8#64 openPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def savedRegs : List Reg := [.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23]

def savedAt : Reg → ℕ
  | .x1 => 8
  | .x8 => 16
  | .x9 => 24
  | .x18 => 32
  | .x19 => 40
  | .x20 => 48
  | .x21 => 56
  | .x22 => 64
  | .x23 => 72
  | _ => 0

def Saved (s u : MachineState) (fp : Word) : Prop :=
  ∀ r ∈ savedRegs, u.getMem (back fp (savedAt r)) = s.getReg r

structure Pushed (s u : MachineState) (fp : Word) : Prop where
  pc : u.pc = 0x5f74
  frame : u.getReg .x8 = fp
  sp : u.getReg .x2 = stack fp
  saved : Saved s u fp
  keep : keepCallee s u
  mem : ∀ q, q.toNat < fp.toNat-72 ∨ fp.toNat ≤ q.toNat → u.getMem q = s.getMem q

theorem push {s : MachineState} {fp : Word} (room : Room fp)
    (pc : s.pc = 0x5f48) (sp : s.getReg .x2 = fp) :
    ∃ u, Steps signImage s 11 11 u ∧ Pushed s u fp := by
  let u := openPushRun.res.toState s
  have ob : openPushRun.res.obligs s := by
    simp only [Result.obligs,openPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
    exact ⟨slot_access room.toRoom (d:=72) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=64) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=56) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=48) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=40) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=32) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=24) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=16) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=8) (by decide) (by decide) (by decide)⟩
  have mem (q : Word) : u.getMem q =
      if q=back fp 72 then s.getReg .x23 else
      if q=back fp 64 then s.getReg .x22 else
      if q=back fp 56 then s.getReg .x21 else
      if q=back fp 48 then s.getReg .x20 else
      if q=back fp 40 then s.getReg .x19 else
      if q=back fp 32 then s.getReg .x18 else
      if q=back fp 24 then s.getReg .x9 else
      if q=back fp 16 then s.getReg .x8 else
      if q=back fp 8 then s.getReg .x1 else
      s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,openPushRun.res,memEval,Addr.eval,E.eval,sp]
    rfl
  have far := room.chainLow
  have reg : u.getReg .x8 = fp := by
    simp only [u,Result.toState,SymState.toState_getReg,openPushRun.res,RegFile.get,E.eval,BinOp.eval,sp]
  have distinct (i j : ℕ) (hi : i ≤ 72) (hj : j ≤ 72) (hij : i ≠ j) : back fp i ≠ back fp j := by
    rw [ne_eq,BitVec.toNat_eq,slot_nat room.toRoom (by omega),slot_nat room.toRoom (by omega)]
    omega
  refine ⟨u,symRun_sound openPushRun openPush_at s pc ob,rfl,reg,?_,?_,?_,?_⟩
  · change s.getReg .x2+18446744073709551040#64 = _
    rw [sp]
    exact (show fp+18446744073709551040#64 = stack fp from rfl)
  · intro r hr
    cases r <;> simp only [savedRegs,List.mem_cons,List.mem_nil_iff] at hr
    all_goals try contradiction
    all_goals simp only [savedAt,mem]
    all_goals repeat' first | rw [if_pos rfl] | rw [if_neg (distinct _ _ (by decide) (by decide) (by decide))]
    all_goals simp only [if_true]
  · intro q hq
    cases q <;> first | contradiction | rfl
  · intro q hq
    have ne (d : ℕ) (lo : 8 ≤ d) (hi : d ≤ 72) : q ≠ back fp d := by
      rw [ne_eq,BitVec.toNat_eq,slot_nat room.toRoom (by omega)]
      omega
    rw [mem]
    repeat' rw [if_neg (ne _ (by decide) (by decide))]

theorem pop {s u : MachineState} {fp : Word} (room : Room fp)
    (pc : u.pc = 0x62b8) (sp : u.getReg .x2 = stack fp) (old : s.getReg .x2 = fp) (h : Saved s u fp)
    (keep : ∀ r ∈ ([.x24,.x25,.x26,.x27] : List Reg), u.getReg r = s.getReg r) :
    ∃ v, Steps signImage u 11 11 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧
      v.getReg .x2 = fp ∧ (∀ rr ∈ FtsVerify.preserved, v.getReg rr = s.getReg rr) ∧ v.mem = u.mem := by
  let v := openPopRun.res.toState u
  have st : u.getReg .x2 = back fp 576 := sp
  have a8 : back fp 576+568#64 = back fp 8 := slot_add (d:=576) (k:=568) (by decide) (by decide)
  have a16 : back fp 576+560#64 = back fp 16 := slot_add (d:=576) (k:=560) (by decide) (by decide)
  have a24 : back fp 576+552#64 = back fp 24 := slot_add (d:=576) (k:=552) (by decide) (by decide)
  have a32 : back fp 576+544#64 = back fp 32 := slot_add (d:=576) (k:=544) (by decide) (by decide)
  have a40 : back fp 576+536#64 = back fp 40 := slot_add (d:=576) (k:=536) (by decide) (by decide)
  have a48 : back fp 576+528#64 = back fp 48 := slot_add (d:=576) (k:=528) (by decide) (by decide)
  have a56 : back fp 576+520#64 = back fp 56 := slot_add (d:=576) (k:=520) (by decide) (by decide)
  have a64 : back fp 576+512#64 = back fp 64 := slot_add (d:=576) (k:=512) (by decide) (by decide)
  have a72 : back fp 576+504#64 = back fp 72 := slot_add (d:=576) (k:=504) (by decide) (by decide)
  have ob : openPopRun.res.obligs u := by
    simp only [Result.obligs,openPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,a8,a16,a24,a32,a40,a48,a56,a64,a72]
    exact ⟨slot_access room.toRoom (d:=72) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=64) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=56) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=48) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=40) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=32) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=24) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=16) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=8) (by decide) (by decide) (by decide)⟩
  have link : u.getMem (back fp 8) = s.getReg .x1 := h .x1 (by decide)
  have stackRestored : v.getReg .x2 = fp := by
    change u.getReg .x2+576#64 = _
    rw [st,back,add_assoc]
    exact add_zero _
  refine ⟨v,symRun_sound openPopRun openPop_at u pc ob,?_,stackRestored,?_,rfl⟩
  · change u.getMem (u.getReg .x2+568#64) &&& ~~~1#64 = _
    rw [st,a8,link]
  · intro rr hr
    cases rr <;> simp only [FtsVerify.preserved,List.mem_cons,List.mem_nil_iff] at hr
    all_goals try contradiction
    all_goals try exact stackRestored.trans old.symm
    all_goals try rfl
    all_goals simp only [v,Result.toState,SymState.toState_getReg,openPopRun.res,RegFile.get,E.eval,BinOp.eval,st,
        a8,a16,a24,a32,a40,a48,a56,a64,a72]
    · exact h .x1 (by decide)
    · exact h .x8 (by decide)
    · exact h .x9 (by decide)
    · exact h .x18 (by decide)
    · exact h .x19 (by decide)
    · exact h .x20 (by decide)
    · exact h .x21 (by decide)
    · exact h .x22 (by decide)
    · exact h .x23 (by decide)
    · exact keep .x24 (by decide)
    · exact keep .x25 (by decide)
    · exact keep .x26 (by decide)
    · exact keep .x27 (by decide)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1350000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 21 instructions, 21 ordinary cycles. -/
def openCutCallCode : List (BitVec 32) := [
  0x000ab503#32, 0x40ab07b3#32, 0xff87f713#32, 0x00279513#32, 0xfe057513#32,
  0x40e985b3#32, 0x00a58533#32, 0x01053583#32, 0x00853603#32, 0x00053503#32,
  0xdcb43823#32, 0xdcc43423#32, 0xdca43023#32, 0xdd840513#32, 0x00300593#32,
  0xdf040813#32, 0xdc040893#32, 0x00048613#32, 0x00090693#32, 0xffffd097#32,
  0x410080e7#32]

shrincs_block openCutCallRun := symRun {noAlias := true} openCutCallCode 0x6238#64 21

theorem openCutCall_at : CodeAt signImage 0x6238#64 openCutCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 11 ordinary cycles. -/
def openCutStoreCode : List (BitVec 32) := [
  0xde843503#32, 0xde043583#32, 0xdd843603#32, 0x00aa3823#32, 0x00ba3423#32,
  0x00ca3023#32, 0x00190913#32, 0x018a0a13#32, 0x008a8a93#32, 0x0a898993#32,
  0xf97912e3#32]

shrincs_block openCutStoreRun := symRun {noAlias := true} openCutStoreCode 0x628c#64 11

theorem openCutStore_at : CodeAt signImage 0x628c#64 openCutStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure Cursor (s : MachineState) (fp : Word) (p : Pos) (j : ℕ) : Prop where
  frame : s.getReg .x8 = fp
  sp : s.getReg .x2 = stack fp
  leaf : s.getReg .x9 = BitVec.ofNat 64 (HT.leaf p 3)
  chain : s.getReg .x18 = BitVec.ofNat 64 j
  cp : s.getReg .x19 = Init.cpAddr (HT.leaf p 3) j 0
  cut : s.getReg .x20 = cutSlot j
  digit : s.getReg .x21 = LowerLeaf.digitsAt j
  len : s.getReg .x22 = 42
  stop : s.getReg .x23 = 22

theorem checkpoint_nat {i c k d : ℕ} (hi : i < 412) (hc : c < 22) (hk : k < 7) (hd : d < 3) :
    (Init.cpAddr i c k+BitVec.ofNat 64 (8*d)).toNat = 364560+3696*i+168*c+24*k+8*d := by
  unfold Init.cpAddr Init.iw
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem checkpoint_access {i c k d : ℕ} (hi : i < 412) (hc : c < 22) (hk : k < 7) (hd : d < 3) :
    accessValid (Init.cpAddr i c k+BitVec.ofNat 64 (8*d)) 8 = true := by
  apply accessValid_of_nat <;> rw [checkpoint_nat hi hc hk hd] <;> (try unfold MEMORY_BYTES) <;> omega

theorem checkpoint_address (i c k : ℕ) :
    Init.cpAddr i c 0 + BitVec.ofNat 64 (24*k) = Init.cpAddr i c k := by
  simp only [Init.cpAddr,Init.iw,Nat.mul_zero,Nat.add_zero,BitVec.ofNat_add]

theorem digit_slot_nat {c : ℕ} (hc : c ≤ 22) : (LowerLeaf.digitsAt c).toNat = 1887312+8*c := by
  rw [LowerLeaf.digitsAt,BitVec.toNat_ofNat]
  omega

theorem digit_slot_next (c : ℕ) : LowerLeaf.digitsAt c+8#64 = LowerLeaf.digitsAt (c+1) := by
  unfold LowerLeaf.digitsAt
  change BitVec.ofNat 64 (1887312+8*c)+BitVec.ofNat 64 8 = _
  rw [bv_ofNat_add,show 1887312+8*c+8=1887312+8*(c+1) by omega]

theorem cut_slot_next (c : ℕ) : cutSlot c+24#64 = cutSlot (c+1) := by
  unfold cutSlot LowerLeaf.cutAt
  rw [show LowerLeaf.layerOff 3 = 120 from rfl]
  change BitVec.ofNat 64 (1887488+24*(120+c))+BitVec.ofNat 64 24 = _
  rw [bv_ofNat_add,show 1887488+24*(120+c)+24=1887488+24*(120+(c+1)) by omega]

theorem cut_address {c d : ℕ} (hc : c < 22) (hd : d < 3) :
    (cutSlot c+BitVec.ofNat 64 (8*d)).toNat = 1890368+24*c+8*d := by
  unfold cutSlot LowerLeaf.cutAt
  rw [show LowerLeaf.layerOff 3 = 120 from rfl]
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem cut_access {c d : ℕ} (hc : c < 22) (hd : d < 3) :
    accessValid (cutSlot c+BitVec.ofNat 64 (8*d)) 8 = true := by
  apply accessValid_of_nat <;> rw [cut_address hc hd] <;> (try unfold MEMORY_BYTES) <;> omega

theorem step_word {n : ℕ} (hn : n ≤ 42) :
    ((BitVec.ofNat 64 n) &&& 18446744073709551608#64) = BitVec.ofNat 64 (8*(n/8)) := by
  interval_cases n <;> rfl

theorem checkpoint_offset {n : ℕ} (hn : n ≤ 42) :
    ((BitVec.ofNat 64 n <<< ((2#64).toNat%64)) &&& 18446744073709551584#64) -
      (BitVec.ofNat 64 n &&& 18446744073709551608#64) = BitVec.ofNat 64 (24*(n/8)) := by
  interval_cases n <;> rfl

def CutCallWrites : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure CutCalled (s u : MachineState) (fp : Word) (p : Pos) (j n : ℕ) (x : Node) : Prop where
  call : WalkInput u fp p j (8*(n/8)) n x
  ret : u.getReg .x1 = 0x628c
  regs : RegsPreserved CutCallWrites s u
  mem : ∀ q, untouched q (source fp) → u.getMem q = s.getMem q

theorem cut_call {s : MachineState} {fp : Word} {p : Pos} {j d : ℕ} {x : Node}
    (room : Room fp) (hj : j < 22) (hd : d < 43) (pc : s.pc = 0x6238) (h : Cursor s fp p j)
    (table : Chains.Meta .signer s p 3) (digit : s.getMem (LowerLeaf.digitsAt j) = BitVec.ofNat 64 d)
    (cp : NodeAt s (Init.cpAddr (HT.leaf p 3) j ((42-d)/8)) x) :
    ∃ u, Steps signImage s 21 21 u ∧ CutCalled s u fp p j (42-d) x := by
  let u := openCutCallRun.res.toState s
  let stop := 42-d
  let sourceCp := Init.cpAddr (HT.leaf p 3) j (stop/8)
  have iBound := leaf_lt p
  have kBound : stop/8 < 7 := by omega
  have st : (42:Word)-BitVec.ofNat 64 d = BitVec.ofNat 64 stop :=
    bv_ofNat_sub (a:=42) (b:=d) (by omega) (by decide)
  have cap : (Init.cpAddr (HT.leaf p 3) j 0 - (BitVec.ofNat 64 stop &&& 18446744073709551608#64)) +
      ((BitVec.ofNat 64 stop <<< ((2#64).toNat%64)) &&& 18446744073709551584#64) = sourceCp := by
    rw [sub_eq_add_neg,add_assoc,add_comm (-_),← sub_eq_add_neg,checkpoint_offset (by omega),checkpoint_address]
  have ca0 : accessValid sourceCp 8 = true := by
    simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using checkpoint_access iBound hj kBound (d:=0) (by decide)
  have digitValid : accessValid (LowerLeaf.digitsAt j) 8 = true := by
    apply accessValid_of_nat <;> rw [digit_slot_nat (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega
  have ob : openCutCallRun.res.obligs s := by
    simp only [Result.obligs,openCutCallRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.frame,h.digit,h.len,h.cp,
      digit,st,cap,show 0#64 = (0:Word) from rfl,add_zero]
    exact ⟨slot_access room.toRoom (d:=576) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=568) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=560) (by decide) (by decide) (by decide),ca0,
      checkpoint_access iBound hj kBound (by decide : 1<3),checkpoint_access iBound hj kBound (by decide : 2<3),digitValid⟩
  have hu : Steps signImage s 21 21 u := symRun_sound openCutCallRun openCutCall_at s pc ob
  have mem (q : Word) : u.getMem q =
      if q=source fp then s.getMem sourceCp else
      if q=back fp 568 then s.getMem (sourceCp+8#64) else
      if q=back fp 560 then s.getMem (sourceCp+16#64) else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,openCutCallRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.digit,h.len,h.cp,
      digit,st,cap,show 0#64 = (0:Word) from rfl,add_zero]
    rfl
  have ne (d e : ℕ) (da : d≤576) (ea : e≤576) (de : d≠e) : back fp d ≠ back fp e := by
    rw [ne_eq,BitVec.toNat_eq,slot_nat room.toRoom (by omega),slot_nat room.toRoom (by omega)]
    have := room.heapLow
    omega
  have m (q : Word) (hq : untouched q (source fp)) : u.getMem q = s.getMem q := by
    unfold untouched source at hq
    rw [slot_add (d:=576) (k:=8) (by decide) (by decide),slot_add (d:=576) (k:=16) (by decide) (by decide)] at hq
    rw [mem,source,if_neg hq.1,if_neg hq.2.1,if_neg hq.2.2]
  have tabView : Chains.Meta .signer u p 3 := by
    have high := room.high
    have low := room.heapLow
    have ml : u.getMem (BitVec.ofNat 64 (8*3)+Chains.lenBase .signer) =
        s.getMem (BitVec.ofNat 64 (8*3)+Chains.lenBase .signer) := by
      apply m
      exact walked_away (d:=576) room (.inr (by change fp.toNat-528 ≤ 16773328;omega)) (by decide) (by decide)
    have mw : u.getMem (BitVec.ofNat 64 (8*3)+Chains.widthBase .signer) =
        s.getMem (BitVec.ofNat 64 (8*3)+Chains.widthBase .signer) := by
      apply m
      exact walked_away (d:=576) room (.inr (by change fp.toNat-528 ≤ 16773488;omega)) (by decide) (by decide)
    have mt : u.getMem (BitVec.ofNat 64 (8*3)+Chains.trBase .signer) =
        s.getMem (BitVec.ofNat 64 (8*3)+Chains.trBase .signer) := by
      apply m
      exact walked_away (d:=576) room (.inl (by change 364552 < fp.toNat-848;omega)) (by decide) (by decide)
    exact ⟨ml.trans table.len,mw.trans table.width,(congrArg BitVec.toNat mt).trans table.tree⟩
  refine ⟨u,hu,⟨rfl,h.sp,rfl,?_,?_,?_,?_,tabView,?_,?_,?_,?_⟩,rfl,SymState.regsPreserved rfl _ _,m⟩
  · change (s.getReg .x9).toNat = _
    rw [h.leaf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change (s.getReg .x18).toNat = _
    rw [h.chain,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · simp only [u,Result.toState,SymState.toState_getReg,openCutCallRun.res,RegFile.get,E.eval,BinOp.eval,h.digit,h.len,digit,st,step_word (n:=stop) (by omega)]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · simp only [u,Result.toState,SymState.toState_getReg,openCutCallRun.res,RegFile.get,E.eval,BinOp.eval,h.digit,h.len,digit,st]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · change s.getReg .x8+18446744073709551088#64 = _
    rw [h.frame]
    rfl
  · change s.getReg .x8+18446744073709551040#64 = _
    rw [h.frame]
    rfl
  · change s.getReg .x8+18446744073709551064#64 = _
    rw [h.frame]
    rfl
  · rw [NodeAt,source,slot_add (d:=576) (k:=8) (by decide) (by decide),slot_add (d:=576) (k:=16) (by decide) (by decide),
      mem,mem,mem]
    simp only [source,if_true,if_false,if_pos rfl,ne 568 576 (by decide) (by decide) (by decide),
      ne 560 576 (by decide) (by decide) (by decide),ne 560 568 (by decide) (by decide) (by decide)]
    exact cp

def CutSaveWrites : List Reg := [.x10,.x11,.x12,.x18,.x19,.x20,.x21]

structure CutStored (s u : MachineState) (fp : Word) (p : Pos) (j : ℕ) (x : Node) : Prop where
  pc : u.pc = if j+1=22 then 0x62b8 else 0x6238
  cursor : Cursor u fp p (j+1)
  data : NodeAt u (cutSlot j) x
  regs : RegsPreserved CutSaveWrites s u
  mem : ∀ q, untouched q (cutSlot j) → u.getMem q = s.getMem q

theorem cut_slot_limbs {j : ℕ} (hj : j < 22) :
    (cutSlot j).toNat = 1890368+24*j ∧ (cutSlot j+8#64).toNat = 1890368+24*j+8 ∧
      (cutSlot j+16#64).toNat = 1890368+24*j+16 := by
  refine ⟨?_,cut_address hj (by decide : 1<3),cut_address hj (by decide : 2<3)⟩
  simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,Nat.mul_zero,add_zero] using cut_address hj (d:=0) (by decide)

theorem cut_store {s : MachineState} {fp : Word} {p : Pos} {j : ℕ} {x : Node}
    (room : Room fp) (hj : j < 22) (pc : s.pc = 0x628c) (h : Cursor s fp p j)
    (node : NodeAt s (target fp) x) :
    ∃ u, Steps signImage s 11 11 u ∧ CutStored s u fp p j x := by
  let u := openCutStoreRun.res.toState s
  have e0 : accessValid (cutSlot j) 8 = true := by
    simpa only [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] using cut_access hj (d:=0) (by decide)
  have ob : openCutStoreRun.res.obligs s := by
    simp only [Result.obligs,openCutStoreRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.frame,h.cut,
      show 0#64 = (0:Word) from rfl,add_zero]
    exact ⟨e0,cut_access hj (by decide : 1<3),cut_access hj (by decide : 2<3),
      slot_access room.toRoom (d:=552) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=544) (by decide) (by decide) (by decide),
      slot_access room.toRoom (d:=536) (by decide) (by decide) (by decide)⟩
  have hu : Steps signImage s 11 11 u := symRun_sound openCutStoreRun openCutStore_at s pc ob
  have mem (q : Word) : u.getMem q =
      if q=cutSlot j then s.getMem (target fp) else
      if q=cutSlot j+8#64 then s.getMem (target fp+8#64) else
      if q=cutSlot j+16#64 then s.getMem (target fp+16#64) else s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,openCutStoreRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,h.cut,
      show 0#64=(0:Word) from rfl,add_zero, target,slot_add (d:=552) (k:=8) (by decide) (by decide),
      slot_add (d:=552) (k:=16) (by decide) (by decide)]
    rfl
  obtain ⟨a,b,c⟩ := cut_slot_limbs hj
  have ab : cutSlot j+8#64 ≠ cutSlot j := by rw [ne_eq,BitVec.toNat_eq,a,b];omega
  have ac : cutSlot j+16#64 ≠ cutSlot j := by rw [ne_eq,BitVec.toNat_eq,a,c];omega
  have bc : cutSlot j+16#64 ≠ cutSlot j+8#64 := by rw [ne_eq,BitVec.toNat_eq,b,c];omega
  have val : NodeAt u (cutSlot j) x := by
    rw [NodeAt,mem,mem,mem,if_pos rfl,if_neg ab,if_pos rfl,if_neg ac,if_neg bc,if_pos rfl]
    exact node
  have inc : s.getReg .x18+1#64 = BitVec.ofNat 64 (j+1) := by
    rw [h.chain,show 1#64=BitVec.ofNat 64 1 from rfl,bv_ofNat_add]
  have eq : (s.getReg .x18+1#64 = s.getReg .x23) ↔ j+1=22 := by
    rw [inc,h.stop,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  refine ⟨u,hu,?_,⟨h.frame,h.sp,h.leaf,inc,?_,?_,?_,h.len,h.stop⟩,val,
    SymState.regsPreserved rfl _ _,?_⟩
  · simp only [u,Result.toState,SymState.toState_pc,openCutStoreRun.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,eq,ite_not]
    split <;> rfl
  · change s.getReg .x19+168#64 = _
    rw [h.cp,Init.cpAddr,Init.cpAddr,Init.iw,Init.iw,show 168#64=BitVec.ofNat 64 168 from rfl,bv_ofNat_add]
    congr 1 <;> omega
  · change s.getReg .x20+24#64 = _
    rw [h.cut,cut_slot_next]
  · change s.getReg .x21+8#64 = _
    rw [h.digit,digit_slot_next]
  · intro q hq
    rw [mem,if_neg hq.1,if_neg hq.2.1,if_neg hq.2.2]

structure CutProduced (s u : MachineState) (fp : Word) (p : Pos) (j : ℕ) (x : Node) : Prop where
  pc : u.pc = if j+1=22 then 0x62b8 else 0x6238
  cursor : Cursor u fp p (j+1)
  data : NodeAt u (cutSlot j) x
  regs : keepCallee s u
  mem : ∀ q, WalkQuiet fp q → untouched q (cutSlot j) → u.getMem q = s.getMem q

theorem cut_run {s : MachineState} {fp : Word} {seed : Seed} {t : Top} {p : Pos} {ds : List ℕ} {j : ℕ}
    (room : Room fp) (hj : j < 22) (pc : s.pc = 0x6238) (cur : Cursor s fp p j)
    (prec : Init.Precomputed seed t s) (digits : LowerLeaf.Digits s 3 ds) (tabView : Chains.Meta .signer s p 3)
    (e : Ends s fp (endpointList t p)) :
    Within signImage s (topCut t p ds j) 1685 (fun u x => CutProduced s u fp p j x) := by
  let st := 42-ds.getD j 0
  let start := 8*(st/8)
  let n := st%8
  let es := endpointList t p
  have de : ds.getD j 0 < 43 := digits.bound j hj
  have k : st/8 < 7 := by omega
  have hx : NodeAt s (Init.cpAddr (HT.leaf p 3) j (st/8)) (((selected t p).getD j default).checkpoints.getD (st/8) 0) :=
    (prec.sparse _ (leaf_lt p) j hj).2.2 _ k
  obtain ⟨c,hc,args⟩ := cut_call room hj de pc cur tabView (digits.data j hj) hx
  have hs : start+n=st := by omega
  have ha : WalkInput c fp p j start (start+n) (((selected t p).getD j default).checkpoints.getD (st/8) 0) := by
    rw [hs]
    exact args.call
  have ev : Ends c fp es := by
    intro k hk
    have move (d : ℕ) (hd : d < 3) :
        c.getMem (endAddr (endsBase fp) k+BitVec.ofNat 64 (8*d)) =
          s.getMem (endAddr (endsBase fp) k+BitVec.ofNat 64 (8*d)) := by
      rw [end_limb hk hd]
      apply args.mem
      exact walked_away (d:=576) room (.inr (by rw [slot_nat room.toRoom (by omega)];omega)) (by decide) (by decide)
    rw [NodeAt]
    have q := move 0 (by decide)
    rw [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] at q
    rw [q,move 1 (by decide),move 2 (by decide)]
    exact e k hk
  have run := walk room hj (by omega : start+n≤42) ha ev (endpoints_len p prec)
  unfold topCut
  refine (Within.prefix_steps hc (run.suffix_steps (e:=11) ?_) (e:=21) le_rfl le_rfl).weaken (by omega) (fun _ _ z => z)
  intro u cut h
  have back : Cursor u fp p j := by
    have same (r : Reg) (hr : r ∈ FtsVerify.preserved) (hr' : r ∉ CutCallWrites) :
        u.getReg r = s.getReg r := (h.regs r hr).trans (args.regs r hr')
    exact ⟨(same _ (by decide) (by decide)).trans cur.frame,(same _ (by decide) (by decide)).trans cur.sp,
      (same _ (by decide) (by decide)).trans cur.leaf,(same _ (by decide) (by decide)).trans cur.chain,
      (same _ (by decide) (by decide)).trans cur.cp,(same _ (by decide) (by decide)).trans cur.cut,
      (same _ (by decide) (by decide)).trans cur.digit,(same _ (by decide) (by decide)).trans cur.len,
      (same _ (by decide) (by decide)).trans cur.stop⟩
  obtain ⟨v,hv,r⟩ := cut_store room hj (h.pc.trans (congrArg (fun x => x &&& ~~~1#64) args.ret)) back h.value
  refine ⟨v,11,11,hv,le_rfl,le_rfl,r.pc,r.cursor,r.data,?_,?_⟩
  · intro q hq
    have w : q∈FtsVerify.preserved ∧ q∉CutCallWrites ∧ q∉CutSaveWrites := by
      cases q <;> first | contradiction | decide
    exact (r.regs q w.2.2).trans ((h.regs q w.1).trans (args.regs q w.2.1))
  · intro q hq hcut
    exact (r.mem q hcut).trans ((h.frame q hq).trans (args.mem q (walked_away room hq (by decide) (by decide))))

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1350000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 14 instructions, 17 ordinary cycles. -/
def trailHeadCode : List (BitVec 32) := [
  0x00058537#32, 0x63853483#32, 0x00000913#32, 0x00349513#32, 0x0001e5b7#32,
  0x7c058593#32, 0x00a58533#32, 0x00053503#32, 0x00c205b7#32, 0x09000613#32,
  0x02c48633#32, 0x000106b7#32, 0x00068693#32, 0x00c68633#32]

shrincs_block trailHeadRun := symRun {noAlias := true} trailHeadCode 0x5f74#64 14

theorem trailHead_at : CodeAt signImage 0x5f74#64 trailHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 42 instructions, 45 ordinary cycles. -/
def copyTrailCode : List (BitVec 32) := [
  0x00863683#32, 0x9ca5bc23#32, 0x00063503#32, 0x00c1f5b7#32, 0x78058593#32,
  0x1ad5bc23#32, 0x01863683#32, 0x01063703#32, 0x1aa5b823#32, 0x02863503#32,
  0x1cd5b423#32, 0x1ce5b023#32, 0x02063683#32, 0x1ca5bc23#32, 0x03863503#32,
  0x03063703#32, 0x1cd5b823#32, 0x04863683#32, 0x1ea5b423#32, 0x1ee5b023#32,
  0x04063503#32, 0x1ed5bc23#32, 0x05863683#32, 0x05063703#32, 0x1ea5b823#32,
  0x06863503#32, 0x20d5b423#32, 0x20e5b023#32, 0x06063683#32, 0x20a5bc23#32,
  0x07063503#32, 0x07863603#32, 0x00001737#32, 0xe707071b#32, 0x02e489b3#32,
  0x00059737#32, 0x01070713#32, 0x013709b3#32, 0x0a09b703#32, 0x20d5b823#32,
  0x22c5b423#32, 0x22a5b023#32]

shrincs_block copyTrailRun := symRun {noAlias := true} copyTrailCode 0x5fac#64 42

theorem copyTrail_at : CodeAt signImage 0x5fac#64 copyTrailCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

structure TrailHead (s u : MachineState) (fp : Word) (p : Pos) : Prop where
  pc : u.pc = 0x5fac
  frame : u.getReg .x8 = fp
  sp : u.getReg .x2 = stack fp
  leaf : u.getReg .x9 = BitVec.ofNat 64 (HT.leaf p 3)
  shift : u.getReg .x18 = 0
  salt : u.getReg .x10 = s.getMem (Init.off (HT.leaf p 3))
  saltBase : u.getReg .x11 = 0xc20000
  path : u.getReg .x12 = Init.buf (HT.leaf p 3)
  keep : keepCallee s u
  mem : u.mem = s.mem

theorem trail_head {s : MachineState} {fp : Word} {p : Pos} (pc : s.pc = 0x5f74)
    (frame : s.getReg .x8 = fp) (sp : s.getReg .x2 = stack fp)
    (leaf : s.getMem leafIndex = BitVec.ofNat 64 (HT.leaf p 3)) :
    ∃ u, Steps signImage s 14 17 u ∧ TrailHead s u fp p := by
  let u := trailHeadRun.res.toState s
  let i := HT.leaf p 3
  have hi : i < 412 := leaf_lt p
  have value : s.getMem 362040#64 = BitVec.ofNat 64 i := leaf
  have address : (BitVec.ofNat 64 i <<< ((3#64).toNat%64))+124864#64 = Init.off i := by
    rw [show (3#64).toNat%64=3 from rfl,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i*BitVec.ofNat 64 8+BitVec.ofNat 64 124864 = _
    rw [← BitVec.ofNat_mul,bv_ofNat_add,Nat.mul_comm i,Nat.add_comm (8*i)]
    rfl
  have ofNat (k : ℕ) (hk : k < 128) : (Init.buf i+BitVec.ofNat 64 k).toNat = 65536+144*i+k := by
    unfold Init.buf Init.iw
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  have valid : accessValid (Init.off i) 8 = true := by
    have q := Init.off_nat hi
    apply accessValid_of_nat <;> rw [q] <;> (try unfold MEMORY_BYTES) <;> omega
  have ob : trailHeadRun.res.obligs s := by
    simp only [Result.obligs,trailHeadRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,value,address]
    first | exact valid | exact ⟨valid,by decide⟩
  refine ⟨u,symRun_sound trailHeadRun trailHead_at s pc ob,rfl,frame,sp,value,rfl,?_,rfl,?_,?_,rfl⟩
  · simp only [u,Result.toState,SymState.toState_getReg,trailHeadRun.res,RegFile.get,E.eval,BinOp.eval,value,address]
    rfl
  · have buf : 65536#64+BitVec.ofNat 64 i*144#64 = Init.buf i := by
      unfold Init.buf Init.iw
      change BitVec.ofNat 64 65536+BitVec.ofNat 64 i*BitVec.ofNat 64 144 = _
      rw [← BitVec.ofNat_mul,bv_ofNat_add,Nat.mul_comm i]
    have buf' : BitVec.ofNat 64 i*144#64+65536#64 = Init.buf i := by rw [add_comm,buf]
    simp only [u,Result.toState,SymState.toState_getReg,trailHeadRun.res,RegFile.get,E.eval,BinOp.eval,value]
    exact buf'
  · intro q hq
    have r : RegsPreserved [.x9,.x10,.x11,.x12,.x13,.x18] s u := SymState.regsPreserved rfl _ _
    have disjoint : ∀ x ∈ ([.x24,.x25,.x26,.x27] : List Reg), x ∉ ([.x9,.x10,.x11,.x12,.x13,.x18] : List Reg) := by decide
    exact r q (disjoint q hq)

def trailSource (i k : ℕ) : Word := Init.buf i+BitVec.ofNat 64 k

theorem trail_source_nat {i k : ℕ} (hi : i < 412) (hk : k < 144) :
    (trailSource i k).toNat = 65536+144*i+k := by
  unfold trailSource Init.buf Init.iw
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem trail_source_access {i k : ℕ} (hi : i < 412) (hk : k < 144) (ha : k%8=0) :
    accessValid (trailSource i k) 8 = true := by
  apply accessValid_of_nat <;> rw [trail_source_nat hi hk] <;> (try unfold MEMORY_BYTES) <;> omega

structure TrailCopied (s u : MachineState) (fp : Word) (p : Pos) (cuts : List Node) (off : ℕ) : Prop where
  pc : u.pc = 0x6054
  frame : u.getReg .x8 = fp
  sp : u.getReg .x2 = stack fp
  leaf : u.getReg .x9 = BitVec.ofNat 64 (HT.leaf p 3)
  start : u.getReg .x18 = 0
  chain : u.getReg .x19 = Init.cpAddr (HT.leaf p 3) 0 0
  firstEnd : u.getReg .x14 = s.getMem (Init.cpAddr (HT.leaf p 3) 0 6+16#64)
  salt : (u.getMem saltSlot).toNat = off
  path : ∀ j < cuts.length, Init.nodeAt u (pathSlot j) (cuts.getD j 0)
  keep : keepCallee s u
  mem : ∀ q : Word, (q.toNat < 12712240 ∨ 12712368 ≤ q.toNat) → q ≠ saltSlot →
    u.getMem q = s.getMem q

theorem trail_slot_addr (i j : ℕ) : trailSource i (16*j) = Init.slot i j := by
  unfold trailSource Init.buf Init.slot Init.iw
  rw [bv_ofNat_add]

theorem trail_slot_next (i j : ℕ) : trailSource i (16*j+8) = Init.slot i j+8#64 := by
  unfold trailSource Init.buf Init.slot Init.iw
  rw [bv_ofNat_add,show 8#64 = BitVec.ofNat 64 8 from rfl,bv_ofNat_add,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]

theorem trail_copy {s₀ s : MachineState} {fp : Word} {p : Pos} {z : Init.Trail}
    (h : TrailHead s₀ s fp p) (path : Init.Saved s₀ (HT.leaf p 3) z) :
    ∃ u, Steps signImage s 42 45 u ∧
      TrailCopied s u fp p ((List.range (Init.height (HT.leaf p 3))).map z.path) z.offset := by
  let u := copyTrailRun.res.toState s
  let i := HT.leaf p 3
  have hi : i < 412 := leaf_lt p
  have kslot : 364560#64+BitVec.ofNat 64 i*3696#64 = Init.cpAddr i 0 0 := by
    unfold Init.cpAddr Init.iw
    change BitVec.ofNat 64 364560+BitVec.ofNat 64 i*BitVec.ofNat 64 3696 = _
    simp only [← BitVec.ofNat_mul,bv_ofNat_add,Nat.mul_comm i,Nat.mul_zero,Nat.add_zero]
  have kslot' : BitVec.ofNat 64 i*3696#64+364560#64 = Init.cpAddr i 0 0 := by rw [add_comm,kslot]
  have first : Init.cpAddr i 0 0+160#64 = Init.cpAddr i 0 6+16#64 := by
    unfold Init.cpAddr Init.iw
    change BitVec.ofNat 64 (364560+3696*i+168*0+24*0)+BitVec.ofNat 64 160 =
      BitVec.ofNat 64 (364560+3696*i+168*0+24*6)+BitVec.ofNat 64 16
    rw [bv_ofNat_add,bv_ofNat_add] <;> congr 1 <;> omega
  have firstAddr : BitVec.ofNat 64 i*3696#64+364720#64 = Init.cpAddr i 0 0+160#64 := by
    rw [show 364720#64=364560#64+160#64 from rfl,← add_assoc,kslot']
  have firstExpr := firstAddr.trans first
  have firstNum : (Init.cpAddr i 0 0+160#64).toNat = 364720+3696*i := by
    unfold Init.cpAddr Init.iw
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (160#64).toNat=160 from rfl]
    omega
  have firstVal : accessValid (Init.cpAddr i 0 0+160#64) 8 = true := by
    apply accessValid_of_nat <;> rw [firstNum] <;> (try unfold MEMORY_BYTES) <;> omega
  have firstNeg (a : Word) (ha : 12712240 ≤ a.toNat) :
      Init.cpAddr i 0 0+160#64 ≠ a := by
    rw [ne_eq,BitVec.toNat_eq,firstNum]
    omega
  have firstAt : BitVec.ofNat 64 (HT.leaf p 3)*3696#64+364720#64 = Init.cpAddr i 0 0+160#64 := firstAddr
  have sal : (12713984:Word)+18446744073709550040#64=12712408#64 := rfl
  have pn0 : (Init.buf (HT.leaf p 3)).toNat = 65536+144*i := by
    simpa only [trailSource,show BitVec.ofNat 64 0=(0:Word) from rfl,add_zero,Nat.add_zero] using trail_source_nat hi (k:=0) (by decide)
  have pn8 : (Init.buf (HT.leaf p 3)+8#64).toNat = 65536+144*i+8 := trail_source_nat hi (k:=8) (by decide)
  have pn16 : (Init.buf (HT.leaf p 3)+16#64).toNat = 65536+144*i+16 := trail_source_nat hi (k:=16) (by decide)
  have pn24 : (Init.buf (HT.leaf p 3)+24#64).toNat = 65536+144*i+24 := trail_source_nat hi (k:=24) (by decide)
  have pn32 : (Init.buf (HT.leaf p 3)+32#64).toNat = 65536+144*i+32 := trail_source_nat hi (k:=32) (by decide)
  have pn40 : (Init.buf (HT.leaf p 3)+40#64).toNat = 65536+144*i+40 := trail_source_nat hi (k:=40) (by decide)
  have pn48 : (Init.buf (HT.leaf p 3)+48#64).toNat = 65536+144*i+48 := trail_source_nat hi (k:=48) (by decide)
  have pn56 : (Init.buf (HT.leaf p 3)+56#64).toNat = 65536+144*i+56 := trail_source_nat hi (k:=56) (by decide)
  have pn64 : (Init.buf (HT.leaf p 3)+64#64).toNat = 65536+144*i+64 := trail_source_nat hi (k:=64) (by decide)
  have pn72 : (Init.buf (HT.leaf p 3)+72#64).toNat = 65536+144*i+72 := trail_source_nat hi (k:=72) (by decide)
  have pn80 : (Init.buf (HT.leaf p 3)+80#64).toNat = 65536+144*i+80 := trail_source_nat hi (k:=80) (by decide)
  have pn88 : (Init.buf (HT.leaf p 3)+88#64).toNat = 65536+144*i+88 := trail_source_nat hi (k:=88) (by decide)
  have pn96 : (Init.buf (HT.leaf p 3)+96#64).toNat = 65536+144*i+96 := trail_source_nat hi (k:=96) (by decide)
  have pn104 : (Init.buf (HT.leaf p 3)+104#64).toNat = 65536+144*i+104 := trail_source_nat hi (k:=104) (by decide)
  have pn112 : (Init.buf (HT.leaf p 3)+112#64).toNat = 65536+144*i+112 := trail_source_nat hi (k:=112) (by decide)
  have pn120 : (Init.buf (HT.leaf p 3)+120#64).toNat = 65536+144*i+120 := trail_source_nat hi (k:=120) (by decide)
  have ob : copyTrailRun.res.obligs s := by
    simp only [Result.obligs,copyTrailRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h.path,h.leaf,h.saltBase,firstAt,sal,show 0#64 = (0:Word) from rfl,add_zero]
    repeat' apply And.intro
    all_goals first
    | exact firstVal
    | apply firstNeg <;> decide
    | solve
      | rw [ne_eq,BitVec.toNat_eq]
        simp only [firstNum,pn0,pn8,pn16,pn24,pn32,pn40,pn48,pn56,pn64,pn72,pn80,pn88,pn96,pn104,pn112,pn120,
        show (12712408#64).toNat=12712408 from rfl,
        show (12712240#64).toNat=12712240 from rfl,
        show (12712248#64).toNat=12712248 from rfl,
        show (12712256#64).toNat=12712256 from rfl,
        show (12712264#64).toNat=12712264 from rfl,
        show (12712272#64).toNat=12712272 from rfl,
        show (12712280#64).toNat=12712280 from rfl,
        show (12712288#64).toNat=12712288 from rfl,
        show (12712296#64).toNat=12712296 from rfl,
        show (12712304#64).toNat=12712304 from rfl,
        show (12712312#64).toNat=12712312 from rfl,
        show (12712320#64).toNat=12712320 from rfl,
        show (12712328#64).toNat=12712328 from rfl,
        show (12712336#64).toNat=12712336 from rfl,
        show (12712344#64).toNat=12712344 from rfl,
        show (12712352#64).toNat=12712352 from rfl,
        show (12712360#64).toNat=12712360 from rfl]
        omega
    | apply accessValid_of_nat <;> simp only [pn0,pn8,pn16,pn24,pn32,pn40,pn48,pn56,pn64,pn72,pn80,pn88,pn96,pn104,pn112,pn120,
        show (12712408#64).toNat=12712408 from rfl,
        show (12712240#64).toNat=12712240 from rfl,
        show (12712248#64).toNat=12712248 from rfl,
        show (12712256#64).toNat=12712256 from rfl,
        show (12712264#64).toNat=12712264 from rfl,
        show (12712272#64).toNat=12712272 from rfl,
        show (12712280#64).toNat=12712280 from rfl,
        show (12712288#64).toNat=12712288 from rfl,
        show (12712296#64).toNat=12712296 from rfl,
        show (12712304#64).toNat=12712304 from rfl,
        show (12712312#64).toNat=12712312 from rfl,
        show (12712320#64).toNat=12712320 from rfl,
        show (12712328#64).toNat=12712328 from rfl,
        show (12712336#64).toNat=12712336 from rfl,
        show (12712344#64).toNat=12712344 from rfl,
        show (12712352#64).toNat=12712352 from rfl,
        show (12712360#64).toNat=12712360 from rfl] <;> (try unfold MEMORY_BYTES) <;> omega
  have step : Steps signImage s 42 45 u := symRun_sound copyTrailRun copyTrail_at s h.pc ob
  have mem (q : Word) : u.getMem q =
      if q=12712352#64 then s.getMem (trailSource i 112) else
      if q=12712360#64 then s.getMem (trailSource i 120) else
      if q=12712336#64 then s.getMem (trailSource i 96) else
      if q=12712344#64 then s.getMem (trailSource i 104) else
      if q=12712320#64 then s.getMem (trailSource i 80) else
      if q=12712328#64 then s.getMem (trailSource i 88) else
      if q=12712304#64 then s.getMem (trailSource i 64) else
      if q=12712312#64 then s.getMem (trailSource i 72) else
      if q=12712288#64 then s.getMem (trailSource i 48) else
      if q=12712296#64 then s.getMem (trailSource i 56) else
      if q=12712272#64 then s.getMem (trailSource i 32) else
      if q=12712280#64 then s.getMem (trailSource i 40) else
      if q=12712256#64 then s.getMem (trailSource i 16) else
      if q=12712264#64 then s.getMem (trailSource i 24) else
      if q=12712240#64 then s.getMem (trailSource i 0) else
      if q=12712248#64 then s.getMem (trailSource i 8) else
      if q=12712408#64 then s.getReg .x10 else
      s.getMem q := by
    simp only [u,Result.toState,SymState.toState_getMem,copyTrailRun.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.path,h.saltBase,h.leaf,trailSource,sal,show 0#64 = (0:Word) from rfl,add_zero]
    rfl
  have offsets : ∀ j < 8,
      u.getMem (pathSlot j) = s.getMem (trailSource i (16*j)) ∧
      u.getMem (pathSlot j+8#64) = s.getMem (trailSource i (16*j+8)) := by
    intro j hj
    interval_cases j
    all_goals rw [mem,mem]
    all_goals try simp only [show saltSlot = 12712408#64 from rfl]
    · change _ ∧ _
      have m0 : pathSlot 0 = 12712240#64 := rfl
      have m1 : 12712240#64+8#64 = 12712248#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712240#64 ≠ 12712408#64 by decide,
        show 12712240#64 ≠ 12712248#64 by decide,
        show 12712240#64 ≠ 12712264#64 by decide,
        show 12712240#64 ≠ 12712256#64 by decide,
        show 12712240#64 ≠ 12712280#64 by decide,
        show 12712240#64 ≠ 12712272#64 by decide,
        show 12712240#64 ≠ 12712296#64 by decide,
        show 12712240#64 ≠ 12712288#64 by decide,
        show 12712240#64 ≠ 12712312#64 by decide,
        show 12712240#64 ≠ 12712304#64 by decide,
        show 12712240#64 ≠ 12712328#64 by decide,
        show 12712240#64 ≠ 12712320#64 by decide,
        show 12712240#64 ≠ 12712344#64 by decide,
        show 12712240#64 ≠ 12712336#64 by decide,
        show 12712240#64 ≠ 12712360#64 by decide,
        show 12712240#64 ≠ 12712352#64 by decide,
        show 12712248#64 ≠ 12712408#64 by decide,
        show 12712248#64 ≠ 12712240#64 by decide,
        show 12712248#64 ≠ 12712264#64 by decide,
        show 12712248#64 ≠ 12712256#64 by decide,
        show 12712248#64 ≠ 12712280#64 by decide,
        show 12712248#64 ≠ 12712272#64 by decide,
        show 12712248#64 ≠ 12712296#64 by decide,
        show 12712248#64 ≠ 12712288#64 by decide,
        show 12712248#64 ≠ 12712312#64 by decide,
        show 12712248#64 ≠ 12712304#64 by decide,
        show 12712248#64 ≠ 12712328#64 by decide,
        show 12712248#64 ≠ 12712320#64 by decide,
        show 12712248#64 ≠ 12712344#64 by decide,
        show 12712248#64 ≠ 12712336#64 by decide,
        show 12712248#64 ≠ 12712360#64 by decide,
        show 12712248#64 ≠ 12712352#64 by decide]
    · change _ ∧ _
      have m0 : pathSlot 1 = 12712256#64 := rfl
      have m1 : 12712256#64+8#64 = 12712264#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712256#64 ≠ 12712408#64 by decide,
        show 12712256#64 ≠ 12712248#64 by decide,
        show 12712256#64 ≠ 12712240#64 by decide,
        show 12712256#64 ≠ 12712264#64 by decide,
        show 12712256#64 ≠ 12712280#64 by decide,
        show 12712256#64 ≠ 12712272#64 by decide,
        show 12712256#64 ≠ 12712296#64 by decide,
        show 12712256#64 ≠ 12712288#64 by decide,
        show 12712256#64 ≠ 12712312#64 by decide,
        show 12712256#64 ≠ 12712304#64 by decide,
        show 12712256#64 ≠ 12712328#64 by decide,
        show 12712256#64 ≠ 12712320#64 by decide,
        show 12712256#64 ≠ 12712344#64 by decide,
        show 12712256#64 ≠ 12712336#64 by decide,
        show 12712256#64 ≠ 12712360#64 by decide,
        show 12712256#64 ≠ 12712352#64 by decide,
        show 12712264#64 ≠ 12712408#64 by decide,
        show 12712264#64 ≠ 12712248#64 by decide,
        show 12712264#64 ≠ 12712240#64 by decide,
        show 12712264#64 ≠ 12712256#64 by decide,
        show 12712264#64 ≠ 12712280#64 by decide,
        show 12712264#64 ≠ 12712272#64 by decide,
        show 12712264#64 ≠ 12712296#64 by decide,
        show 12712264#64 ≠ 12712288#64 by decide,
        show 12712264#64 ≠ 12712312#64 by decide,
        show 12712264#64 ≠ 12712304#64 by decide,
        show 12712264#64 ≠ 12712328#64 by decide,
        show 12712264#64 ≠ 12712320#64 by decide,
        show 12712264#64 ≠ 12712344#64 by decide,
        show 12712264#64 ≠ 12712336#64 by decide,
        show 12712264#64 ≠ 12712360#64 by decide,
        show 12712264#64 ≠ 12712352#64 by decide]
    · change _ ∧ _
      have m0 : pathSlot 2 = 12712272#64 := rfl
      have m1 : 12712272#64+8#64 = 12712280#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712272#64 ≠ 12712408#64 by decide,
        show 12712272#64 ≠ 12712248#64 by decide,
        show 12712272#64 ≠ 12712240#64 by decide,
        show 12712272#64 ≠ 12712264#64 by decide,
        show 12712272#64 ≠ 12712256#64 by decide,
        show 12712272#64 ≠ 12712280#64 by decide,
        show 12712272#64 ≠ 12712296#64 by decide,
        show 12712272#64 ≠ 12712288#64 by decide,
        show 12712272#64 ≠ 12712312#64 by decide,
        show 12712272#64 ≠ 12712304#64 by decide,
        show 12712272#64 ≠ 12712328#64 by decide,
        show 12712272#64 ≠ 12712320#64 by decide,
        show 12712272#64 ≠ 12712344#64 by decide,
        show 12712272#64 ≠ 12712336#64 by decide,
        show 12712272#64 ≠ 12712360#64 by decide,
        show 12712272#64 ≠ 12712352#64 by decide,
        show 12712280#64 ≠ 12712408#64 by decide,
        show 12712280#64 ≠ 12712248#64 by decide,
        show 12712280#64 ≠ 12712240#64 by decide,
        show 12712280#64 ≠ 12712264#64 by decide,
        show 12712280#64 ≠ 12712256#64 by decide,
        show 12712280#64 ≠ 12712272#64 by decide,
        show 12712280#64 ≠ 12712296#64 by decide,
        show 12712280#64 ≠ 12712288#64 by decide,
        show 12712280#64 ≠ 12712312#64 by decide,
        show 12712280#64 ≠ 12712304#64 by decide,
        show 12712280#64 ≠ 12712328#64 by decide,
        show 12712280#64 ≠ 12712320#64 by decide,
        show 12712280#64 ≠ 12712344#64 by decide,
        show 12712280#64 ≠ 12712336#64 by decide,
        show 12712280#64 ≠ 12712360#64 by decide,
        show 12712280#64 ≠ 12712352#64 by decide]
    · change _ ∧ _
      have m0 : pathSlot 3 = 12712288#64 := rfl
      have m1 : 12712288#64+8#64 = 12712296#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712288#64 ≠ 12712408#64 by decide,
        show 12712288#64 ≠ 12712248#64 by decide,
        show 12712288#64 ≠ 12712240#64 by decide,
        show 12712288#64 ≠ 12712264#64 by decide,
        show 12712288#64 ≠ 12712256#64 by decide,
        show 12712288#64 ≠ 12712280#64 by decide,
        show 12712288#64 ≠ 12712272#64 by decide,
        show 12712288#64 ≠ 12712296#64 by decide,
        show 12712288#64 ≠ 12712312#64 by decide,
        show 12712288#64 ≠ 12712304#64 by decide,
        show 12712288#64 ≠ 12712328#64 by decide,
        show 12712288#64 ≠ 12712320#64 by decide,
        show 12712288#64 ≠ 12712344#64 by decide,
        show 12712288#64 ≠ 12712336#64 by decide,
        show 12712288#64 ≠ 12712360#64 by decide,
        show 12712288#64 ≠ 12712352#64 by decide,
        show 12712296#64 ≠ 12712408#64 by decide,
        show 12712296#64 ≠ 12712248#64 by decide,
        show 12712296#64 ≠ 12712240#64 by decide,
        show 12712296#64 ≠ 12712264#64 by decide,
        show 12712296#64 ≠ 12712256#64 by decide,
        show 12712296#64 ≠ 12712280#64 by decide,
        show 12712296#64 ≠ 12712272#64 by decide,
        show 12712296#64 ≠ 12712288#64 by decide,
        show 12712296#64 ≠ 12712312#64 by decide,
        show 12712296#64 ≠ 12712304#64 by decide,
        show 12712296#64 ≠ 12712328#64 by decide,
        show 12712296#64 ≠ 12712320#64 by decide,
        show 12712296#64 ≠ 12712344#64 by decide,
        show 12712296#64 ≠ 12712336#64 by decide,
        show 12712296#64 ≠ 12712360#64 by decide,
        show 12712296#64 ≠ 12712352#64 by decide]
    · change _ ∧ _
      have m0 : pathSlot 4 = 12712304#64 := rfl
      have m1 : 12712304#64+8#64 = 12712312#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712304#64 ≠ 12712408#64 by decide,
        show 12712304#64 ≠ 12712248#64 by decide,
        show 12712304#64 ≠ 12712240#64 by decide,
        show 12712304#64 ≠ 12712264#64 by decide,
        show 12712304#64 ≠ 12712256#64 by decide,
        show 12712304#64 ≠ 12712280#64 by decide,
        show 12712304#64 ≠ 12712272#64 by decide,
        show 12712304#64 ≠ 12712296#64 by decide,
        show 12712304#64 ≠ 12712288#64 by decide,
        show 12712304#64 ≠ 12712312#64 by decide,
        show 12712304#64 ≠ 12712328#64 by decide,
        show 12712304#64 ≠ 12712320#64 by decide,
        show 12712304#64 ≠ 12712344#64 by decide,
        show 12712304#64 ≠ 12712336#64 by decide,
        show 12712304#64 ≠ 12712360#64 by decide,
        show 12712304#64 ≠ 12712352#64 by decide,
        show 12712312#64 ≠ 12712408#64 by decide,
        show 12712312#64 ≠ 12712248#64 by decide,
        show 12712312#64 ≠ 12712240#64 by decide,
        show 12712312#64 ≠ 12712264#64 by decide,
        show 12712312#64 ≠ 12712256#64 by decide,
        show 12712312#64 ≠ 12712280#64 by decide,
        show 12712312#64 ≠ 12712272#64 by decide,
        show 12712312#64 ≠ 12712296#64 by decide,
        show 12712312#64 ≠ 12712288#64 by decide,
        show 12712312#64 ≠ 12712304#64 by decide,
        show 12712312#64 ≠ 12712328#64 by decide,
        show 12712312#64 ≠ 12712320#64 by decide,
        show 12712312#64 ≠ 12712344#64 by decide,
        show 12712312#64 ≠ 12712336#64 by decide,
        show 12712312#64 ≠ 12712360#64 by decide,
        show 12712312#64 ≠ 12712352#64 by decide]
    · change _ ∧ _
      have m0 : pathSlot 5 = 12712320#64 := rfl
      have m1 : 12712320#64+8#64 = 12712328#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712320#64 ≠ 12712408#64 by decide,
        show 12712320#64 ≠ 12712248#64 by decide,
        show 12712320#64 ≠ 12712240#64 by decide,
        show 12712320#64 ≠ 12712264#64 by decide,
        show 12712320#64 ≠ 12712256#64 by decide,
        show 12712320#64 ≠ 12712280#64 by decide,
        show 12712320#64 ≠ 12712272#64 by decide,
        show 12712320#64 ≠ 12712296#64 by decide,
        show 12712320#64 ≠ 12712288#64 by decide,
        show 12712320#64 ≠ 12712312#64 by decide,
        show 12712320#64 ≠ 12712304#64 by decide,
        show 12712320#64 ≠ 12712328#64 by decide,
        show 12712320#64 ≠ 12712344#64 by decide,
        show 12712320#64 ≠ 12712336#64 by decide,
        show 12712320#64 ≠ 12712360#64 by decide,
        show 12712320#64 ≠ 12712352#64 by decide,
        show 12712328#64 ≠ 12712408#64 by decide,
        show 12712328#64 ≠ 12712248#64 by decide,
        show 12712328#64 ≠ 12712240#64 by decide,
        show 12712328#64 ≠ 12712264#64 by decide,
        show 12712328#64 ≠ 12712256#64 by decide,
        show 12712328#64 ≠ 12712280#64 by decide,
        show 12712328#64 ≠ 12712272#64 by decide,
        show 12712328#64 ≠ 12712296#64 by decide,
        show 12712328#64 ≠ 12712288#64 by decide,
        show 12712328#64 ≠ 12712312#64 by decide,
        show 12712328#64 ≠ 12712304#64 by decide,
        show 12712328#64 ≠ 12712320#64 by decide,
        show 12712328#64 ≠ 12712344#64 by decide,
        show 12712328#64 ≠ 12712336#64 by decide,
        show 12712328#64 ≠ 12712360#64 by decide,
        show 12712328#64 ≠ 12712352#64 by decide]
    · change _ ∧ _
      have m0 : pathSlot 6 = 12712336#64 := rfl
      have m1 : 12712336#64+8#64 = 12712344#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712336#64 ≠ 12712408#64 by decide,
        show 12712336#64 ≠ 12712248#64 by decide,
        show 12712336#64 ≠ 12712240#64 by decide,
        show 12712336#64 ≠ 12712264#64 by decide,
        show 12712336#64 ≠ 12712256#64 by decide,
        show 12712336#64 ≠ 12712280#64 by decide,
        show 12712336#64 ≠ 12712272#64 by decide,
        show 12712336#64 ≠ 12712296#64 by decide,
        show 12712336#64 ≠ 12712288#64 by decide,
        show 12712336#64 ≠ 12712312#64 by decide,
        show 12712336#64 ≠ 12712304#64 by decide,
        show 12712336#64 ≠ 12712328#64 by decide,
        show 12712336#64 ≠ 12712320#64 by decide,
        show 12712336#64 ≠ 12712344#64 by decide,
        show 12712336#64 ≠ 12712360#64 by decide,
        show 12712336#64 ≠ 12712352#64 by decide,
        show 12712344#64 ≠ 12712408#64 by decide,
        show 12712344#64 ≠ 12712248#64 by decide,
        show 12712344#64 ≠ 12712240#64 by decide,
        show 12712344#64 ≠ 12712264#64 by decide,
        show 12712344#64 ≠ 12712256#64 by decide,
        show 12712344#64 ≠ 12712280#64 by decide,
        show 12712344#64 ≠ 12712272#64 by decide,
        show 12712344#64 ≠ 12712296#64 by decide,
        show 12712344#64 ≠ 12712288#64 by decide,
        show 12712344#64 ≠ 12712312#64 by decide,
        show 12712344#64 ≠ 12712304#64 by decide,
        show 12712344#64 ≠ 12712328#64 by decide,
        show 12712344#64 ≠ 12712320#64 by decide,
        show 12712344#64 ≠ 12712336#64 by decide,
        show 12712344#64 ≠ 12712360#64 by decide,
        show 12712344#64 ≠ 12712352#64 by decide]
    · change _ ∧ _
      have m0 : pathSlot 7 = 12712352#64 := rfl
      have m1 : 12712352#64+8#64 = 12712360#64 := rfl
      simp only [m0,m1,true_and,if_true,if_false,if_pos rfl,
        show 12712352#64 ≠ 12712408#64 by decide,
        show 12712352#64 ≠ 12712248#64 by decide,
        show 12712352#64 ≠ 12712240#64 by decide,
        show 12712352#64 ≠ 12712264#64 by decide,
        show 12712352#64 ≠ 12712256#64 by decide,
        show 12712352#64 ≠ 12712280#64 by decide,
        show 12712352#64 ≠ 12712272#64 by decide,
        show 12712352#64 ≠ 12712296#64 by decide,
        show 12712352#64 ≠ 12712288#64 by decide,
        show 12712352#64 ≠ 12712312#64 by decide,
        show 12712352#64 ≠ 12712304#64 by decide,
        show 12712352#64 ≠ 12712328#64 by decide,
        show 12712352#64 ≠ 12712320#64 by decide,
        show 12712352#64 ≠ 12712344#64 by decide,
        show 12712352#64 ≠ 12712336#64 by decide,
        show 12712352#64 ≠ 12712360#64 by decide,
        show 12712360#64 ≠ 12712408#64 by decide,
        show 12712360#64 ≠ 12712248#64 by decide,
        show 12712360#64 ≠ 12712240#64 by decide,
        show 12712360#64 ≠ 12712264#64 by decide,
        show 12712360#64 ≠ 12712256#64 by decide,
        show 12712360#64 ≠ 12712280#64 by decide,
        show 12712360#64 ≠ 12712272#64 by decide,
        show 12712360#64 ≠ 12712296#64 by decide,
        show 12712360#64 ≠ 12712288#64 by decide,
        show 12712360#64 ≠ 12712312#64 by decide,
        show 12712360#64 ≠ 12712304#64 by decide,
        show 12712360#64 ≠ 12712328#64 by decide,
        show 12712360#64 ≠ 12712320#64 by decide,
        show 12712360#64 ≠ 12712344#64 by decide,
        show 12712360#64 ≠ 12712336#64 by decide,
        show 12712360#64 ≠ 12712352#64 by decide]
  refine ⟨u,step,rfl,h.frame,h.sp,h.leaf,h.shift,?_,?_,?_,?_,?_,?_⟩
  · simp only [u,Result.toState,SymState.toState_getReg,copyTrailRun.res,RegFile.get,E.eval,BinOp.eval,h.leaf]
    exact kslot'
  · simp only [u,Result.toState,SymState.toState_getReg,copyTrailRun.res,RegFile.get,E.eval,BinOp.eval,h.leaf]
    exact congrArg s.getMem firstExpr
  · rw [show saltSlot = 12712408#64 from rfl,mem,h.salt]
    simp only [if_true,if_false,if_pos rfl,
      show 12712408#64 ≠ 12712240#64 by decide,
      show 12712408#64 ≠ 12712248#64 by decide,
      show 12712408#64 ≠ 12712256#64 by decide,
      show 12712408#64 ≠ 12712264#64 by decide,
      show 12712408#64 ≠ 12712272#64 by decide,
      show 12712408#64 ≠ 12712280#64 by decide,
      show 12712408#64 ≠ 12712288#64 by decide,
      show 12712408#64 ≠ 12712296#64 by decide,
      show 12712408#64 ≠ 12712304#64 by decide,
      show 12712408#64 ≠ 12712312#64 by decide,
      show 12712408#64 ≠ 12712320#64 by decide,
      show 12712408#64 ≠ 12712328#64 by decide,
      show 12712408#64 ≠ 12712336#64 by decide,
      show 12712408#64 ≠ 12712344#64 by decide,
      show 12712408#64 ≠ 12712352#64 by decide,
      show 12712408#64 ≠ 12712360#64 by decide]
    exact path.offset
  · intro j hj
    have hl : j < Init.height i := by simpa only [List.length_map,List.length_range] using hj
    have h8 := (Init.height_bd i).2
    obtain ⟨a,b⟩ := offsets j (by omega)
    rw [Init.nodeAt,a,b,trail_slot_addr,trail_slot_next]
    have access : ((List.range (Init.height i)).map z.path).getD j 0 = z.path j := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hl]
      rfl
    rw [access]
    have m0 : s.getMem (Init.slot i j) = s₀.getMem (Init.slot i j) := congrFun h.mem _
    have m1 : s.getMem (Init.slot i j+8#64) = s₀.getMem (Init.slot i j+8#64) := congrFun h.mem _
    rw [m0,m1]
    exact path.path j hl
  · intro q hq
    have r : RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x19] s u := SymState.regsPreserved rfl _ _
    have disjoint : ∀ x ∈ ([.x24,.x25,.x26,.x27] : List Reg), x ∉ ([.x10,.x11,.x12,.x13,.x14,.x19] : List Reg) := by decide
    exact r q (disjoint q hq)
  · intro q outside neSalt
    have eq (j : ℕ) (hj : 12712240 ≤ j ∧ j < 12712368) : q ≠ BitVec.ofNat 64 j := by
      rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have saltNe : q ≠ 12712408#64 := neSalt
    rw [mem]
    repeat' first | rw [if_neg saltNe] | rw [if_neg (eq _ (by decide))]

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 4400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


/-- 115 instructions, 115 ordinary cycles. -/
def cacheEndsCode : List (BitVec 32) := [
  0xe0e43023#32, 0x0989b503#32, 0x0909b583#32, 0x1389b603#32, 0x1409b683#32,
  0xdea43c23#32, 0xdeb43823#32, 0xe0c43423#32, 0xe0d43823#32, 0x1489b503#32,
  0x1e09b583#32, 0x1e89b603#32, 0x1f09b683#32, 0xe0a43c23#32, 0xe2b43023#32,
  0xe2c43423#32, 0xe2d43823#32, 0x2989b503#32, 0x2909b583#32, 0x2889b603#32,
  0x3309b683#32, 0xe4a43423#32, 0xe4b43023#32, 0xe2c43c23#32, 0xe4d43823#32,
  0x3389b503#32, 0x3409b583#32, 0x3d89b603#32, 0x3e09b683#32, 0xe4a43c23#32,
  0xe6b43023#32, 0xe6c43423#32, 0xe6d43823#32, 0x3e89b503#32, 0x4909b583#32,
  0x4889b603#32, 0x4809b683#32, 0xe6a43c23#32, 0xe8b43823#32, 0xe8c43423#32,
  0xe8d43023#32, 0x5389b503#32, 0x5309b583#32, 0x5289b603#32, 0x5e09b683#32,
  0xeaa43423#32, 0xeab43023#32, 0xe8c43c23#32, 0xecd43023#32, 0x5d89b503#32,
  0x5d09b583#32, 0x6889b603#32, 0x6809b683#32, 0xeaa43c23#32, 0xeab43823#32,
  0xecc43c23#32, 0xecd43823#32, 0x6789b503#32, 0x7309b583#32, 0x7289b603#32,
  0x7209b683#32, 0xeca43423#32, 0xeeb43823#32, 0xeec43423#32, 0xeed43023#32,
  0x7d89b503#32, 0x7d09b583#32, 0x7c89b603#32, 0x7e098693#32, 0x0a06b703#32,
  0xf0a43423#32, 0xf0b43023#32, 0xeec43c23#32, 0xf2e43023#32, 0x0986b503#32,
  0x0906b583#32, 0x7ff98613#32, 0x12963683#32, 0x12163703#32, 0xf0a43c23#32,
  0xf0b43823#32, 0xf2d43c23#32, 0xf2e43823#32, 0x11963503#32, 0x1d163583#32,
  0x1c963683#32, 0x1c163703#32, 0xf2a43423#32, 0xf4b43823#32, 0xf4d43423#32,
  0xf4e43023#32, 0x27963503#32, 0x27163583#32, 0x26963683#32, 0x32163703#32,
  0xf6a43423#32, 0xf6b43023#32, 0xf4d43c23#32, 0xf8e43023#32, 0x31963503#32,
  0x31163583#32, 0x3c963683#32, 0x3c163703#32, 0xf6a43c23#32, 0xf6b43823#32,
  0xf8d43c23#32, 0xf8e43823#32, 0x3b963503#32, 0x47163583#32, 0x46963683#32,
  0x46163603#32, 0xf8a43423#32, 0xfab43823#32, 0xfad43423#32, 0xfac43023#32]

shrincs_block cacheEndsRun := symRun {noAlias := true} cacheEndsCode 0x6054#64 115

theorem cacheEnds_at : CodeAt signImage 0x6054#64 cacheEndsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 6 instructions, 6 ordinary cycles. -/
def openLoopCode : List (BitVec 32) := [
  0x001cea37#32, 0x840a0a13#32, 0x001cdab7#32, 0xc50a8a93#32, 0x02a00b13#32,
  0x01600b93#32]

shrincs_block openLoopRun := symRun {noAlias := true} openLoopCode 0x6220#64 6

theorem openLoop_at : CodeAt signImage 0x6220#64 openLoopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
def endpointMoves : List (ℕ × ℕ) := [
  (96,3168), (88,3176), (80,3184), (120,3000), (112,3008), (104,3016),
  (144,2832), (136,2840), (128,2848), (168,2664), (160,2672), (152,2680),
  (192,2496), (184,2504), (176,2512), (216,2328), (208,2336), (200,2344),
  (240,2160), (232,2168), (224,2176), (264,1992), (256,2000), (248,2008),
  (288,1824), (280,1832), (272,1840), (312,1656), (304,1664), (296,1672),
  (336,1488), (328,1496), (320,1504), (360,1320), (352,1328), (344,1336),
  (384,1152), (376,1160), (368,1168), (392,1000), (400,992), (408,984),
  (416,832), (424,824), (432,816), (456,648), (448,656), (440,664),
  (464,496), (472,488), (480,480), (488,328), (496,320), (504,312),
  (528,144), (520,152), (512,160)]

theorem endpoints_unique : (endpointMoves.map Prod.fst).Nodup := by decide +kernel
theorem endpoints_bounded : ∀ x ∈ endpointMoves, 80 ≤ x.1 ∧ x.1 ≤ 528 := by decide +kernel

theorem endpoint_move {j d : ℕ} (hj : j < 19) (hd : d < 3) :
    (528-24*j-8*d,168*j+144+8*d) ∈ endpointMoves := by
  have h : ∀ (a : Fin 19) (b : Fin 3), (528-24*a.val-8*b.val,168*a.val+144+8*b.val) ∈ endpointMoves := by decide +kernel
  exact h ⟨j,hj⟩ ⟨d,hd⟩

def movedEnds (s : MachineState) (fp base q : Word) (l : List (ℕ × ℕ)) : Word :=
  l.foldr (fun a saved => if q=back fp a.1 then s.getMem (base+BitVec.ofNat 64 a.2) else saved) (s.getMem q)

theorem moved_ends_other (s : MachineState) (fp base q : Word) (l : List (ℕ × ℕ))
    (h : ∀ a ∈ l, q ≠ back fp a.1) : movedEnds s fp base q l = s.getMem q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold movedEnds at *
    rw [List.foldr_cons,if_neg (h _ (List.mem_cons_self))]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem moved_ends_value (s : MachineState) (fp base : Word) (l : List (ℕ × ℕ)) (d o : ℕ)
    (room : Room fp) (h : (d,o) ∈ l) (nodup : (l.map Prod.fst).Nodup) (bound : ∀ a ∈ l, a.1 ≤ 528) :
    movedEnds s fp base (back fp d) l = s.getMem (base+BitVec.ofNat 64 o) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.mem_cons] at h
    rw [List.map_cons,List.nodup_cons] at nodup
    unfold movedEnds
    rw [List.foldr_cons]
    rcases h with rfl|ha
    · rw [if_pos rfl]
    · have hn : d ≠ a.1 := by
        intro eq
        exact nodup.1 (eq ▸ List.mem_map_of_mem ha)
      have e : back fp d ≠ back fp a.1 := by
        have h1 := bound (d,o) (List.mem_cons_of_mem _ ha)
        have h2 := bound a List.mem_cons_self
        have low := room.chainLow
        rw [ne_eq,BitVec.toNat_eq,slot_nat room.toRoom (by omega),slot_nat room.toRoom (by omega)]
        omega
      rw [if_neg e]
      exact ih ha nodup.2 (fun a ha => bound a (List.mem_cons_of_mem _ ha))

theorem end_source {i j d : ℕ} :
    Init.cpAddr i 0 0+BitVec.ofNat 64 (168*j+144+8*d) = Init.cpAddr i j 6+BitVec.ofNat 64 (8*d) := by
  unfold Init.cpAddr Init.iw
  rw [bv_ofNat_add,bv_ofNat_add]
  congr 1
  omega

structure CachedEnds (s u : MachineState) (fp : Word) (p : Pos) (es : List Node) : Prop where
  pc : u.pc = 0x6238
  cursor : Cursor u fp p 0
  ends : Ends u fp es
  keep : keepCallee s u
  mem : ∀ q, q.toNat < fp.toNat-528 ∨ fp.toNat-80 < q.toNat → u.getMem q = s.getMem q

theorem cached_ends {s₀ s : MachineState} {fp : Word} {seed : Seed} {p : Pos} {t : Top} {path : List Node} {offset : ℕ}
    (room : Room fp) (h : TrailCopied s₀ s fp p path offset)
    (prec : Init.Precomputed seed t s) :
    ∃ u, Steps signImage s 121 121 u ∧ CachedEnds s u fp p (endpointList t p) := by
  let a := cacheEndsRun.res.toState s
  let u := openLoopRun.res.toState a
  let base := Init.cpAddr (HT.leaf p 3) 0 0
  have hb : s.getReg .x19 = base := h.chain
  have hi := leaf_lt p
  have cpNat (n : ℕ) (hn : n < 3696) : (base+BitVec.ofNat 64 n).toNat = 364560+3696*(HT.leaf p 3)+n := by
    unfold base Init.cpAddr Init.iw
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  have baseNat : base.toNat = 364560+3696*(HT.leaf p 3) := by
    simpa only [show BitVec.ofNat 64 0=(0:Word) from rfl,add_zero,Nat.add_zero] using cpNat 0 (by decide)
  have load (a : Word) (ha : a.toNat < 3696) (h8 : a.toNat%8=0) :
      accessValid (base+a) 8 = true := by
    apply accessValid_of_nat <;> rw [BitVec.toNat_add,baseNat,Nat.mod_eq_of_lt (by omega : 364560+3696*(HT.leaf p 3)+a.toNat < 2^64)] <;>
      (try unfold MEMORY_BYTES) <;> omega
  have low := room.heapLow
  have high := room.high
  have aligned := room.aligned
  have slot (b : Word) (hb : 2^64-528 ≤ b.toNat) (hi : b.toNat ≤ 2^64-80) (h8 : b.toNat%8=0) :
      accessValid (fp+b) 8 = true := by
    apply accessValid_of_nat <;> rw [BitVec.toNat_add] <;> (try unfold MEMORY_BYTES) <;> omega
  have noAlias (a b : Word) (ha : a.toNat < 3696) (hb : 2^64-528 ≤ b.toNat) (hi : b.toNat ≤ 2^64-80) :
      base+a ≠ fp+b := by
    rw [ne_eq,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_add,baseNat,
      Nat.mod_eq_of_lt (by omega : 364560+3696*(HT.leaf p 3)+a.toNat < 2^64)]
    omega
  have first : s.getReg .x14 = s.getMem (base+160#64) := by
    have q : (base+160#64).toNat = 364720+3696*(HT.leaf p 3) := by have := cpNat 160 (by decide);omega
    have keep := h.mem (base+160#64) (.inl (by omega))
      (by rw [ne_eq,BitVec.toNat_eq,q];change 364720+3696*HT.leaf p 3 ≠ 12712408;omega)
    rw [keep,h.firstEnd]
    congr 1
    exact (end_source (i:=HT.leaf p 3) (j:=0) (d:=2)).symm
  have ob : cacheEndsRun.res.obligs s := by
    simp only [Result.obligs,cacheEndsRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.frame,hb,add_assoc,
      show 2016#64+160#64=2176#64 from rfl,
      show 2016#64+152#64=2168#64 from rfl,
      show 2016#64+144#64=2160#64 from rfl,
      show 2047#64+297#64=2344#64 from rfl,
      show 2047#64+289#64=2336#64 from rfl,
      show 2047#64+281#64=2328#64 from rfl,
      show 2047#64+465#64=2512#64 from rfl,
      show 2047#64+457#64=2504#64 from rfl,
      show 2047#64+449#64=2496#64 from rfl,
      show 2047#64+633#64=2680#64 from rfl,
      show 2047#64+625#64=2672#64 from rfl,
      show 2047#64+617#64=2664#64 from rfl,
      show 2047#64+801#64=2848#64 from rfl,
      show 2047#64+793#64=2840#64 from rfl,
      show 2047#64+785#64=2832#64 from rfl,
      show 2047#64+969#64=3016#64 from rfl,
      show 2047#64+961#64=3008#64 from rfl,
      show 2047#64+953#64=3000#64 from rfl,
      show 2047#64+1137#64=3184#64 from rfl,
      show 2047#64+1129#64=3176#64 from rfl,
      show 2047#64+1121#64=3168#64 from rfl]
    have bd80 : 2^64-528 ≤ (18446744073709551536#64).toNat ∧ (18446744073709551536#64).toNat ≤ 2^64-80 ∧ (18446744073709551536#64).toNat%8=0 := by decide
    have wr80 := slot 18446744073709551536#64 bd80.1 bd80.2.1 bd80.2.2
    have bd88 : 2^64-528 ≤ (18446744073709551528#64).toNat ∧ (18446744073709551528#64).toNat ≤ 2^64-80 ∧ (18446744073709551528#64).toNat%8=0 := by decide
    have wr88 := slot 18446744073709551528#64 bd88.1 bd88.2.1 bd88.2.2
    have bd96 : 2^64-528 ≤ (18446744073709551520#64).toNat ∧ (18446744073709551520#64).toNat ≤ 2^64-80 ∧ (18446744073709551520#64).toNat%8=0 := by decide
    have wr96 := slot 18446744073709551520#64 bd96.1 bd96.2.1 bd96.2.2
    have bd104 : 2^64-528 ≤ (18446744073709551512#64).toNat ∧ (18446744073709551512#64).toNat ≤ 2^64-80 ∧ (18446744073709551512#64).toNat%8=0 := by decide
    have wr104 := slot 18446744073709551512#64 bd104.1 bd104.2.1 bd104.2.2
    have bd112 : 2^64-528 ≤ (18446744073709551504#64).toNat ∧ (18446744073709551504#64).toNat ≤ 2^64-80 ∧ (18446744073709551504#64).toNat%8=0 := by decide
    have wr112 := slot 18446744073709551504#64 bd112.1 bd112.2.1 bd112.2.2
    have bd120 : 2^64-528 ≤ (18446744073709551496#64).toNat ∧ (18446744073709551496#64).toNat ≤ 2^64-80 ∧ (18446744073709551496#64).toNat%8=0 := by decide
    have wr120 := slot 18446744073709551496#64 bd120.1 bd120.2.1 bd120.2.2
    have bd128 : 2^64-528 ≤ (18446744073709551488#64).toNat ∧ (18446744073709551488#64).toNat ≤ 2^64-80 ∧ (18446744073709551488#64).toNat%8=0 := by decide
    have wr128 := slot 18446744073709551488#64 bd128.1 bd128.2.1 bd128.2.2
    have bd136 : 2^64-528 ≤ (18446744073709551480#64).toNat ∧ (18446744073709551480#64).toNat ≤ 2^64-80 ∧ (18446744073709551480#64).toNat%8=0 := by decide
    have wr136 := slot 18446744073709551480#64 bd136.1 bd136.2.1 bd136.2.2
    have bd144 : 2^64-528 ≤ (18446744073709551472#64).toNat ∧ (18446744073709551472#64).toNat ≤ 2^64-80 ∧ (18446744073709551472#64).toNat%8=0 := by decide
    have wr144 := slot 18446744073709551472#64 bd144.1 bd144.2.1 bd144.2.2
    have bd152 : 2^64-528 ≤ (18446744073709551464#64).toNat ∧ (18446744073709551464#64).toNat ≤ 2^64-80 ∧ (18446744073709551464#64).toNat%8=0 := by decide
    have wr152 := slot 18446744073709551464#64 bd152.1 bd152.2.1 bd152.2.2
    have bd160 : 2^64-528 ≤ (18446744073709551456#64).toNat ∧ (18446744073709551456#64).toNat ≤ 2^64-80 ∧ (18446744073709551456#64).toNat%8=0 := by decide
    have wr160 := slot 18446744073709551456#64 bd160.1 bd160.2.1 bd160.2.2
    have bd168 : 2^64-528 ≤ (18446744073709551448#64).toNat ∧ (18446744073709551448#64).toNat ≤ 2^64-80 ∧ (18446744073709551448#64).toNat%8=0 := by decide
    have wr168 := slot 18446744073709551448#64 bd168.1 bd168.2.1 bd168.2.2
    have bd176 : 2^64-528 ≤ (18446744073709551440#64).toNat ∧ (18446744073709551440#64).toNat ≤ 2^64-80 ∧ (18446744073709551440#64).toNat%8=0 := by decide
    have wr176 := slot 18446744073709551440#64 bd176.1 bd176.2.1 bd176.2.2
    have bd184 : 2^64-528 ≤ (18446744073709551432#64).toNat ∧ (18446744073709551432#64).toNat ≤ 2^64-80 ∧ (18446744073709551432#64).toNat%8=0 := by decide
    have wr184 := slot 18446744073709551432#64 bd184.1 bd184.2.1 bd184.2.2
    have bd192 : 2^64-528 ≤ (18446744073709551424#64).toNat ∧ (18446744073709551424#64).toNat ≤ 2^64-80 ∧ (18446744073709551424#64).toNat%8=0 := by decide
    have wr192 := slot 18446744073709551424#64 bd192.1 bd192.2.1 bd192.2.2
    have bd200 : 2^64-528 ≤ (18446744073709551416#64).toNat ∧ (18446744073709551416#64).toNat ≤ 2^64-80 ∧ (18446744073709551416#64).toNat%8=0 := by decide
    have wr200 := slot 18446744073709551416#64 bd200.1 bd200.2.1 bd200.2.2
    have bd208 : 2^64-528 ≤ (18446744073709551408#64).toNat ∧ (18446744073709551408#64).toNat ≤ 2^64-80 ∧ (18446744073709551408#64).toNat%8=0 := by decide
    have wr208 := slot 18446744073709551408#64 bd208.1 bd208.2.1 bd208.2.2
    have bd216 : 2^64-528 ≤ (18446744073709551400#64).toNat ∧ (18446744073709551400#64).toNat ≤ 2^64-80 ∧ (18446744073709551400#64).toNat%8=0 := by decide
    have wr216 := slot 18446744073709551400#64 bd216.1 bd216.2.1 bd216.2.2
    have bd224 : 2^64-528 ≤ (18446744073709551392#64).toNat ∧ (18446744073709551392#64).toNat ≤ 2^64-80 ∧ (18446744073709551392#64).toNat%8=0 := by decide
    have wr224 := slot 18446744073709551392#64 bd224.1 bd224.2.1 bd224.2.2
    have bd232 : 2^64-528 ≤ (18446744073709551384#64).toNat ∧ (18446744073709551384#64).toNat ≤ 2^64-80 ∧ (18446744073709551384#64).toNat%8=0 := by decide
    have wr232 := slot 18446744073709551384#64 bd232.1 bd232.2.1 bd232.2.2
    have bd240 : 2^64-528 ≤ (18446744073709551376#64).toNat ∧ (18446744073709551376#64).toNat ≤ 2^64-80 ∧ (18446744073709551376#64).toNat%8=0 := by decide
    have wr240 := slot 18446744073709551376#64 bd240.1 bd240.2.1 bd240.2.2
    have bd248 : 2^64-528 ≤ (18446744073709551368#64).toNat ∧ (18446744073709551368#64).toNat ≤ 2^64-80 ∧ (18446744073709551368#64).toNat%8=0 := by decide
    have wr248 := slot 18446744073709551368#64 bd248.1 bd248.2.1 bd248.2.2
    have bd256 : 2^64-528 ≤ (18446744073709551360#64).toNat ∧ (18446744073709551360#64).toNat ≤ 2^64-80 ∧ (18446744073709551360#64).toNat%8=0 := by decide
    have wr256 := slot 18446744073709551360#64 bd256.1 bd256.2.1 bd256.2.2
    have bd264 : 2^64-528 ≤ (18446744073709551352#64).toNat ∧ (18446744073709551352#64).toNat ≤ 2^64-80 ∧ (18446744073709551352#64).toNat%8=0 := by decide
    have wr264 := slot 18446744073709551352#64 bd264.1 bd264.2.1 bd264.2.2
    have bd272 : 2^64-528 ≤ (18446744073709551344#64).toNat ∧ (18446744073709551344#64).toNat ≤ 2^64-80 ∧ (18446744073709551344#64).toNat%8=0 := by decide
    have wr272 := slot 18446744073709551344#64 bd272.1 bd272.2.1 bd272.2.2
    have bd280 : 2^64-528 ≤ (18446744073709551336#64).toNat ∧ (18446744073709551336#64).toNat ≤ 2^64-80 ∧ (18446744073709551336#64).toNat%8=0 := by decide
    have wr280 := slot 18446744073709551336#64 bd280.1 bd280.2.1 bd280.2.2
    have bd288 : 2^64-528 ≤ (18446744073709551328#64).toNat ∧ (18446744073709551328#64).toNat ≤ 2^64-80 ∧ (18446744073709551328#64).toNat%8=0 := by decide
    have wr288 := slot 18446744073709551328#64 bd288.1 bd288.2.1 bd288.2.2
    have bd296 : 2^64-528 ≤ (18446744073709551320#64).toNat ∧ (18446744073709551320#64).toNat ≤ 2^64-80 ∧ (18446744073709551320#64).toNat%8=0 := by decide
    have wr296 := slot 18446744073709551320#64 bd296.1 bd296.2.1 bd296.2.2
    have bd304 : 2^64-528 ≤ (18446744073709551312#64).toNat ∧ (18446744073709551312#64).toNat ≤ 2^64-80 ∧ (18446744073709551312#64).toNat%8=0 := by decide
    have wr304 := slot 18446744073709551312#64 bd304.1 bd304.2.1 bd304.2.2
    have bd312 : 2^64-528 ≤ (18446744073709551304#64).toNat ∧ (18446744073709551304#64).toNat ≤ 2^64-80 ∧ (18446744073709551304#64).toNat%8=0 := by decide
    have wr312 := slot 18446744073709551304#64 bd312.1 bd312.2.1 bd312.2.2
    have bd320 : 2^64-528 ≤ (18446744073709551296#64).toNat ∧ (18446744073709551296#64).toNat ≤ 2^64-80 ∧ (18446744073709551296#64).toNat%8=0 := by decide
    have wr320 := slot 18446744073709551296#64 bd320.1 bd320.2.1 bd320.2.2
    have bd328 : 2^64-528 ≤ (18446744073709551288#64).toNat ∧ (18446744073709551288#64).toNat ≤ 2^64-80 ∧ (18446744073709551288#64).toNat%8=0 := by decide
    have wr328 := slot 18446744073709551288#64 bd328.1 bd328.2.1 bd328.2.2
    have bd336 : 2^64-528 ≤ (18446744073709551280#64).toNat ∧ (18446744073709551280#64).toNat ≤ 2^64-80 ∧ (18446744073709551280#64).toNat%8=0 := by decide
    have wr336 := slot 18446744073709551280#64 bd336.1 bd336.2.1 bd336.2.2
    have bd344 : 2^64-528 ≤ (18446744073709551272#64).toNat ∧ (18446744073709551272#64).toNat ≤ 2^64-80 ∧ (18446744073709551272#64).toNat%8=0 := by decide
    have wr344 := slot 18446744073709551272#64 bd344.1 bd344.2.1 bd344.2.2
    have bd352 : 2^64-528 ≤ (18446744073709551264#64).toNat ∧ (18446744073709551264#64).toNat ≤ 2^64-80 ∧ (18446744073709551264#64).toNat%8=0 := by decide
    have wr352 := slot 18446744073709551264#64 bd352.1 bd352.2.1 bd352.2.2
    have bd360 : 2^64-528 ≤ (18446744073709551256#64).toNat ∧ (18446744073709551256#64).toNat ≤ 2^64-80 ∧ (18446744073709551256#64).toNat%8=0 := by decide
    have wr360 := slot 18446744073709551256#64 bd360.1 bd360.2.1 bd360.2.2
    have bd368 : 2^64-528 ≤ (18446744073709551248#64).toNat ∧ (18446744073709551248#64).toNat ≤ 2^64-80 ∧ (18446744073709551248#64).toNat%8=0 := by decide
    have wr368 := slot 18446744073709551248#64 bd368.1 bd368.2.1 bd368.2.2
    have bd376 : 2^64-528 ≤ (18446744073709551240#64).toNat ∧ (18446744073709551240#64).toNat ≤ 2^64-80 ∧ (18446744073709551240#64).toNat%8=0 := by decide
    have wr376 := slot 18446744073709551240#64 bd376.1 bd376.2.1 bd376.2.2
    have bd384 : 2^64-528 ≤ (18446744073709551232#64).toNat ∧ (18446744073709551232#64).toNat ≤ 2^64-80 ∧ (18446744073709551232#64).toNat%8=0 := by decide
    have wr384 := slot 18446744073709551232#64 bd384.1 bd384.2.1 bd384.2.2
    have bd392 : 2^64-528 ≤ (18446744073709551224#64).toNat ∧ (18446744073709551224#64).toNat ≤ 2^64-80 ∧ (18446744073709551224#64).toNat%8=0 := by decide
    have wr392 := slot 18446744073709551224#64 bd392.1 bd392.2.1 bd392.2.2
    have bd400 : 2^64-528 ≤ (18446744073709551216#64).toNat ∧ (18446744073709551216#64).toNat ≤ 2^64-80 ∧ (18446744073709551216#64).toNat%8=0 := by decide
    have wr400 := slot 18446744073709551216#64 bd400.1 bd400.2.1 bd400.2.2
    have bd408 : 2^64-528 ≤ (18446744073709551208#64).toNat ∧ (18446744073709551208#64).toNat ≤ 2^64-80 ∧ (18446744073709551208#64).toNat%8=0 := by decide
    have wr408 := slot 18446744073709551208#64 bd408.1 bd408.2.1 bd408.2.2
    have bd416 : 2^64-528 ≤ (18446744073709551200#64).toNat ∧ (18446744073709551200#64).toNat ≤ 2^64-80 ∧ (18446744073709551200#64).toNat%8=0 := by decide
    have wr416 := slot 18446744073709551200#64 bd416.1 bd416.2.1 bd416.2.2
    have bd424 : 2^64-528 ≤ (18446744073709551192#64).toNat ∧ (18446744073709551192#64).toNat ≤ 2^64-80 ∧ (18446744073709551192#64).toNat%8=0 := by decide
    have wr424 := slot 18446744073709551192#64 bd424.1 bd424.2.1 bd424.2.2
    have bd432 : 2^64-528 ≤ (18446744073709551184#64).toNat ∧ (18446744073709551184#64).toNat ≤ 2^64-80 ∧ (18446744073709551184#64).toNat%8=0 := by decide
    have wr432 := slot 18446744073709551184#64 bd432.1 bd432.2.1 bd432.2.2
    have bd440 : 2^64-528 ≤ (18446744073709551176#64).toNat ∧ (18446744073709551176#64).toNat ≤ 2^64-80 ∧ (18446744073709551176#64).toNat%8=0 := by decide
    have wr440 := slot 18446744073709551176#64 bd440.1 bd440.2.1 bd440.2.2
    have bd448 : 2^64-528 ≤ (18446744073709551168#64).toNat ∧ (18446744073709551168#64).toNat ≤ 2^64-80 ∧ (18446744073709551168#64).toNat%8=0 := by decide
    have wr448 := slot 18446744073709551168#64 bd448.1 bd448.2.1 bd448.2.2
    have bd456 : 2^64-528 ≤ (18446744073709551160#64).toNat ∧ (18446744073709551160#64).toNat ≤ 2^64-80 ∧ (18446744073709551160#64).toNat%8=0 := by decide
    have wr456 := slot 18446744073709551160#64 bd456.1 bd456.2.1 bd456.2.2
    have bd464 : 2^64-528 ≤ (18446744073709551152#64).toNat ∧ (18446744073709551152#64).toNat ≤ 2^64-80 ∧ (18446744073709551152#64).toNat%8=0 := by decide
    have wr464 := slot 18446744073709551152#64 bd464.1 bd464.2.1 bd464.2.2
    have bd472 : 2^64-528 ≤ (18446744073709551144#64).toNat ∧ (18446744073709551144#64).toNat ≤ 2^64-80 ∧ (18446744073709551144#64).toNat%8=0 := by decide
    have wr472 := slot 18446744073709551144#64 bd472.1 bd472.2.1 bd472.2.2
    have bd480 : 2^64-528 ≤ (18446744073709551136#64).toNat ∧ (18446744073709551136#64).toNat ≤ 2^64-80 ∧ (18446744073709551136#64).toNat%8=0 := by decide
    have wr480 := slot 18446744073709551136#64 bd480.1 bd480.2.1 bd480.2.2
    have bd488 : 2^64-528 ≤ (18446744073709551128#64).toNat ∧ (18446744073709551128#64).toNat ≤ 2^64-80 ∧ (18446744073709551128#64).toNat%8=0 := by decide
    have wr488 := slot 18446744073709551128#64 bd488.1 bd488.2.1 bd488.2.2
    have bd496 : 2^64-528 ≤ (18446744073709551120#64).toNat ∧ (18446744073709551120#64).toNat ≤ 2^64-80 ∧ (18446744073709551120#64).toNat%8=0 := by decide
    have wr496 := slot 18446744073709551120#64 bd496.1 bd496.2.1 bd496.2.2
    have bd504 : 2^64-528 ≤ (18446744073709551112#64).toNat ∧ (18446744073709551112#64).toNat ≤ 2^64-80 ∧ (18446744073709551112#64).toNat%8=0 := by decide
    have wr504 := slot 18446744073709551112#64 bd504.1 bd504.2.1 bd504.2.2
    have bd512 : 2^64-528 ≤ (18446744073709551104#64).toNat ∧ (18446744073709551104#64).toNat ≤ 2^64-80 ∧ (18446744073709551104#64).toNat%8=0 := by decide
    have wr512 := slot 18446744073709551104#64 bd512.1 bd512.2.1 bd512.2.2
    have bd520 : 2^64-528 ≤ (18446744073709551096#64).toNat ∧ (18446744073709551096#64).toNat ≤ 2^64-80 ∧ (18446744073709551096#64).toNat%8=0 := by decide
    have wr520 := slot 18446744073709551096#64 bd520.1 bd520.2.1 bd520.2.2
    have bd528 : 2^64-528 ≤ (18446744073709551088#64).toNat ∧ (18446744073709551088#64).toNat ≤ 2^64-80 ∧ (18446744073709551088#64).toNat%8=0 := by decide
    have wr528 := slot 18446744073709551088#64 bd528.1 bd528.2.1 bd528.2.2
    have sep144 (b : Word) := noAlias 144#64 b (by decide)
    have rd144 := load 144#64 (by decide) (by decide)
    have sep152 (b : Word) := noAlias 152#64 b (by decide)
    have rd152 := load 152#64 (by decide) (by decide)
    have sep312 (b : Word) := noAlias 312#64 b (by decide)
    have rd312 := load 312#64 (by decide) (by decide)
    have sep320 (b : Word) := noAlias 320#64 b (by decide)
    have rd320 := load 320#64 (by decide) (by decide)
    have sep328 (b : Word) := noAlias 328#64 b (by decide)
    have rd328 := load 328#64 (by decide) (by decide)
    have sep480 (b : Word) := noAlias 480#64 b (by decide)
    have rd480 := load 480#64 (by decide) (by decide)
    have sep488 (b : Word) := noAlias 488#64 b (by decide)
    have rd488 := load 488#64 (by decide) (by decide)
    have sep496 (b : Word) := noAlias 496#64 b (by decide)
    have rd496 := load 496#64 (by decide) (by decide)
    have sep648 (b : Word) := noAlias 648#64 b (by decide)
    have rd648 := load 648#64 (by decide) (by decide)
    have sep656 (b : Word) := noAlias 656#64 b (by decide)
    have rd656 := load 656#64 (by decide) (by decide)
    have sep664 (b : Word) := noAlias 664#64 b (by decide)
    have rd664 := load 664#64 (by decide) (by decide)
    have sep816 (b : Word) := noAlias 816#64 b (by decide)
    have rd816 := load 816#64 (by decide) (by decide)
    have sep824 (b : Word) := noAlias 824#64 b (by decide)
    have rd824 := load 824#64 (by decide) (by decide)
    have sep832 (b : Word) := noAlias 832#64 b (by decide)
    have rd832 := load 832#64 (by decide) (by decide)
    have sep984 (b : Word) := noAlias 984#64 b (by decide)
    have rd984 := load 984#64 (by decide) (by decide)
    have sep992 (b : Word) := noAlias 992#64 b (by decide)
    have rd992 := load 992#64 (by decide) (by decide)
    have sep1000 (b : Word) := noAlias 1000#64 b (by decide)
    have rd1000 := load 1000#64 (by decide) (by decide)
    have sep1152 (b : Word) := noAlias 1152#64 b (by decide)
    have rd1152 := load 1152#64 (by decide) (by decide)
    have sep1160 (b : Word) := noAlias 1160#64 b (by decide)
    have rd1160 := load 1160#64 (by decide) (by decide)
    have sep1168 (b : Word) := noAlias 1168#64 b (by decide)
    have rd1168 := load 1168#64 (by decide) (by decide)
    have sep1320 (b : Word) := noAlias 1320#64 b (by decide)
    have rd1320 := load 1320#64 (by decide) (by decide)
    have sep1328 (b : Word) := noAlias 1328#64 b (by decide)
    have rd1328 := load 1328#64 (by decide) (by decide)
    have sep1336 (b : Word) := noAlias 1336#64 b (by decide)
    have rd1336 := load 1336#64 (by decide) (by decide)
    have sep1488 (b : Word) := noAlias 1488#64 b (by decide)
    have rd1488 := load 1488#64 (by decide) (by decide)
    have sep1496 (b : Word) := noAlias 1496#64 b (by decide)
    have rd1496 := load 1496#64 (by decide) (by decide)
    have sep1504 (b : Word) := noAlias 1504#64 b (by decide)
    have rd1504 := load 1504#64 (by decide) (by decide)
    have sep1656 (b : Word) := noAlias 1656#64 b (by decide)
    have rd1656 := load 1656#64 (by decide) (by decide)
    have sep1664 (b : Word) := noAlias 1664#64 b (by decide)
    have rd1664 := load 1664#64 (by decide) (by decide)
    have sep1672 (b : Word) := noAlias 1672#64 b (by decide)
    have rd1672 := load 1672#64 (by decide) (by decide)
    have sep1824 (b : Word) := noAlias 1824#64 b (by decide)
    have rd1824 := load 1824#64 (by decide) (by decide)
    have sep1832 (b : Word) := noAlias 1832#64 b (by decide)
    have rd1832 := load 1832#64 (by decide) (by decide)
    have sep1840 (b : Word) := noAlias 1840#64 b (by decide)
    have rd1840 := load 1840#64 (by decide) (by decide)
    have sep1992 (b : Word) := noAlias 1992#64 b (by decide)
    have rd1992 := load 1992#64 (by decide) (by decide)
    have sep2000 (b : Word) := noAlias 2000#64 b (by decide)
    have rd2000 := load 2000#64 (by decide) (by decide)
    have sep2008 (b : Word) := noAlias 2008#64 b (by decide)
    have rd2008 := load 2008#64 (by decide) (by decide)
    have sep2160 (b : Word) := noAlias 2160#64 b (by decide)
    have rd2160 := load 2160#64 (by decide) (by decide)
    have sep2168 (b : Word) := noAlias 2168#64 b (by decide)
    have rd2168 := load 2168#64 (by decide) (by decide)
    have sep2176 (b : Word) := noAlias 2176#64 b (by decide)
    have rd2176 := load 2176#64 (by decide) (by decide)
    have sep2328 (b : Word) := noAlias 2328#64 b (by decide)
    have rd2328 := load 2328#64 (by decide) (by decide)
    have sep2336 (b : Word) := noAlias 2336#64 b (by decide)
    have rd2336 := load 2336#64 (by decide) (by decide)
    have sep2344 (b : Word) := noAlias 2344#64 b (by decide)
    have rd2344 := load 2344#64 (by decide) (by decide)
    have sep2496 (b : Word) := noAlias 2496#64 b (by decide)
    have rd2496 := load 2496#64 (by decide) (by decide)
    have sep2504 (b : Word) := noAlias 2504#64 b (by decide)
    have rd2504 := load 2504#64 (by decide) (by decide)
    have sep2512 (b : Word) := noAlias 2512#64 b (by decide)
    have rd2512 := load 2512#64 (by decide) (by decide)
    have sep2664 (b : Word) := noAlias 2664#64 b (by decide)
    have rd2664 := load 2664#64 (by decide) (by decide)
    have sep2672 (b : Word) := noAlias 2672#64 b (by decide)
    have rd2672 := load 2672#64 (by decide) (by decide)
    have sep2680 (b : Word) := noAlias 2680#64 b (by decide)
    have rd2680 := load 2680#64 (by decide) (by decide)
    have sep2832 (b : Word) := noAlias 2832#64 b (by decide)
    have rd2832 := load 2832#64 (by decide) (by decide)
    have sep2840 (b : Word) := noAlias 2840#64 b (by decide)
    have rd2840 := load 2840#64 (by decide) (by decide)
    have sep2848 (b : Word) := noAlias 2848#64 b (by decide)
    have rd2848 := load 2848#64 (by decide) (by decide)
    have sep3000 (b : Word) := noAlias 3000#64 b (by decide)
    have rd3000 := load 3000#64 (by decide) (by decide)
    have sep3008 (b : Word) := noAlias 3008#64 b (by decide)
    have rd3008 := load 3008#64 (by decide) (by decide)
    have sep3016 (b : Word) := noAlias 3016#64 b (by decide)
    have rd3016 := load 3016#64 (by decide) (by decide)
    have sep3168 (b : Word) := noAlias 3168#64 b (by decide)
    have rd3168 := load 3168#64 (by decide) (by decide)
    have sep3176 (b : Word) := noAlias 3176#64 b (by decide)
    have rd3176 := load 3176#64 (by decide) (by decide)
    have sep3184 (b : Word) := noAlias 3184#64 b (by decide)
    have rd3184 := load 3184#64 (by decide) (by decide)
    exact ⟨wr96, wr88, wr80, wr120, sep3168 _ bd512.1 bd512.2.1,
      sep3168 _ bd520.1 bd520.2.1, sep3168 _ bd528.1 bd528.2.1, sep3168 _ bd504.1 bd504.2.1, sep3168 _ bd496.1 bd496.2.1, sep3168 _ bd488.1 bd488.2.1,
      sep3168 _ bd480.1 bd480.2.1, sep3168 _ bd472.1 bd472.2.1, sep3168 _ bd464.1 bd464.2.1, sep3168 _ bd440.1 bd440.2.1, sep3168 _ bd448.1 bd448.2.1,
      sep3168 _ bd456.1 bd456.2.1, sep3168 _ bd432.1 bd432.2.1, sep3168 _ bd424.1 bd424.2.1, sep3168 _ bd416.1 bd416.2.1, sep3168 _ bd408.1 bd408.2.1,
      sep3168 _ bd400.1 bd400.2.1, sep3168 _ bd392.1 bd392.2.1, sep3168 _ bd368.1 bd368.2.1, sep3168 _ bd376.1 bd376.2.1, sep3168 _ bd384.1 bd384.2.1,
      sep3168 _ bd344.1 bd344.2.1, sep3168 _ bd352.1 bd352.2.1, sep3168 _ bd360.1 bd360.2.1, sep3168 _ bd320.1 bd320.2.1, sep3168 _ bd328.1 bd328.2.1,
      sep3168 _ bd336.1 bd336.2.1, sep3168 _ bd296.1 bd296.2.1, sep3168 _ bd304.1 bd304.2.1, sep3168 _ bd312.1 bd312.2.1, sep3168 _ bd272.1 bd272.2.1,
      sep3168 _ bd280.1 bd280.2.1, sep3168 _ bd288.1 bd288.2.1, sep3168 _ bd248.1 bd248.2.1, sep3168 _ bd256.1 bd256.2.1, sep3168 _ bd264.1 bd264.2.1,
      sep3168 _ bd224.1 bd224.2.1, sep3168 _ bd232.1 bd232.2.1, sep3168 _ bd240.1 bd240.2.1, sep3168 _ bd200.1 bd200.2.1, sep3168 _ bd208.1 bd208.2.1,
      sep3168 _ bd216.1 bd216.2.1, sep3168 _ bd176.1 bd176.2.1, sep3168 _ bd184.1 bd184.2.1, sep3168 _ bd192.1 bd192.2.1, sep3168 _ bd152.1 bd152.2.1,
      sep3168 _ bd160.1 bd160.2.1, sep3168 _ bd168.1 bd168.2.1, sep3168 _ bd128.1 bd128.2.1, sep3168 _ bd136.1 bd136.2.1, sep3168 _ bd144.1 bd144.2.1,
      sep3168 _ bd104.1 bd104.2.1, sep3168 _ bd112.1 bd112.2.1, rd3168, sep3176 _ bd512.1 bd512.2.1, sep3176 _ bd520.1 bd520.2.1,
      sep3176 _ bd528.1 bd528.2.1, sep3176 _ bd504.1 bd504.2.1, sep3176 _ bd496.1 bd496.2.1, sep3176 _ bd488.1 bd488.2.1, sep3176 _ bd480.1 bd480.2.1,
      sep3176 _ bd472.1 bd472.2.1, sep3176 _ bd464.1 bd464.2.1, sep3176 _ bd440.1 bd440.2.1, sep3176 _ bd448.1 bd448.2.1, sep3176 _ bd456.1 bd456.2.1,
      sep3176 _ bd432.1 bd432.2.1, sep3176 _ bd424.1 bd424.2.1, sep3176 _ bd416.1 bd416.2.1, sep3176 _ bd408.1 bd408.2.1, sep3176 _ bd400.1 bd400.2.1,
      sep3176 _ bd392.1 bd392.2.1, sep3176 _ bd368.1 bd368.2.1, sep3176 _ bd376.1 bd376.2.1, sep3176 _ bd384.1 bd384.2.1, sep3176 _ bd344.1 bd344.2.1,
      sep3176 _ bd352.1 bd352.2.1, sep3176 _ bd360.1 bd360.2.1, sep3176 _ bd320.1 bd320.2.1, sep3176 _ bd328.1 bd328.2.1, sep3176 _ bd336.1 bd336.2.1,
      sep3176 _ bd296.1 bd296.2.1, sep3176 _ bd304.1 bd304.2.1, sep3176 _ bd312.1 bd312.2.1, sep3176 _ bd272.1 bd272.2.1, sep3176 _ bd280.1 bd280.2.1,
      sep3176 _ bd288.1 bd288.2.1, sep3176 _ bd248.1 bd248.2.1, sep3176 _ bd256.1 bd256.2.1, sep3176 _ bd264.1 bd264.2.1, sep3176 _ bd224.1 bd224.2.1,
      sep3176 _ bd232.1 bd232.2.1, sep3176 _ bd240.1 bd240.2.1, sep3176 _ bd200.1 bd200.2.1, sep3176 _ bd208.1 bd208.2.1, sep3176 _ bd216.1 bd216.2.1,
      sep3176 _ bd176.1 bd176.2.1, sep3176 _ bd184.1 bd184.2.1, sep3176 _ bd192.1 bd192.2.1, sep3176 _ bd152.1 bd152.2.1, sep3176 _ bd160.1 bd160.2.1,
      sep3176 _ bd168.1 bd168.2.1, sep3176 _ bd128.1 bd128.2.1, sep3176 _ bd136.1 bd136.2.1, sep3176 _ bd144.1 bd144.2.1, sep3176 _ bd104.1 bd104.2.1,
      sep3176 _ bd112.1 bd112.2.1, rd3176, sep3184 _ bd512.1 bd512.2.1, sep3184 _ bd520.1 bd520.2.1, sep3184 _ bd528.1 bd528.2.1,
      sep3184 _ bd504.1 bd504.2.1, sep3184 _ bd496.1 bd496.2.1, sep3184 _ bd488.1 bd488.2.1, sep3184 _ bd480.1 bd480.2.1, sep3184 _ bd472.1 bd472.2.1,
      sep3184 _ bd464.1 bd464.2.1, sep3184 _ bd440.1 bd440.2.1, sep3184 _ bd448.1 bd448.2.1, sep3184 _ bd456.1 bd456.2.1, sep3184 _ bd432.1 bd432.2.1,
      sep3184 _ bd424.1 bd424.2.1, sep3184 _ bd416.1 bd416.2.1, sep3184 _ bd408.1 bd408.2.1, sep3184 _ bd400.1 bd400.2.1, sep3184 _ bd392.1 bd392.2.1,
      sep3184 _ bd368.1 bd368.2.1, sep3184 _ bd376.1 bd376.2.1, sep3184 _ bd384.1 bd384.2.1, sep3184 _ bd344.1 bd344.2.1, sep3184 _ bd352.1 bd352.2.1,
      sep3184 _ bd360.1 bd360.2.1, sep3184 _ bd320.1 bd320.2.1, sep3184 _ bd328.1 bd328.2.1, sep3184 _ bd336.1 bd336.2.1, sep3184 _ bd296.1 bd296.2.1,
      sep3184 _ bd304.1 bd304.2.1, sep3184 _ bd312.1 bd312.2.1, sep3184 _ bd272.1 bd272.2.1, sep3184 _ bd280.1 bd280.2.1, sep3184 _ bd288.1 bd288.2.1,
      sep3184 _ bd248.1 bd248.2.1, sep3184 _ bd256.1 bd256.2.1, sep3184 _ bd264.1 bd264.2.1, sep3184 _ bd224.1 bd224.2.1, sep3184 _ bd232.1 bd232.2.1,
      sep3184 _ bd240.1 bd240.2.1, sep3184 _ bd200.1 bd200.2.1, sep3184 _ bd208.1 bd208.2.1, sep3184 _ bd216.1 bd216.2.1, sep3184 _ bd176.1 bd176.2.1,
      sep3184 _ bd184.1 bd184.2.1, sep3184 _ bd192.1 bd192.2.1, sep3184 _ bd152.1 bd152.2.1, sep3184 _ bd160.1 bd160.2.1, sep3184 _ bd168.1 bd168.2.1,
      sep3184 _ bd128.1 bd128.2.1, sep3184 _ bd136.1 bd136.2.1, sep3184 _ bd144.1 bd144.2.1, sep3184 _ bd104.1 bd104.2.1, sep3184 _ bd112.1 bd112.2.1,
      rd3184, sep3000 _ bd512.1 bd512.2.1, sep3000 _ bd520.1 bd520.2.1, sep3000 _ bd528.1 bd528.2.1, sep3000 _ bd504.1 bd504.2.1,
      sep3000 _ bd496.1 bd496.2.1, sep3000 _ bd488.1 bd488.2.1, sep3000 _ bd480.1 bd480.2.1, sep3000 _ bd472.1 bd472.2.1, sep3000 _ bd464.1 bd464.2.1,
      sep3000 _ bd440.1 bd440.2.1, sep3000 _ bd448.1 bd448.2.1, sep3000 _ bd456.1 bd456.2.1, sep3000 _ bd432.1 bd432.2.1, sep3000 _ bd424.1 bd424.2.1,
      sep3000 _ bd416.1 bd416.2.1, sep3000 _ bd408.1 bd408.2.1, sep3000 _ bd400.1 bd400.2.1, sep3000 _ bd392.1 bd392.2.1, sep3000 _ bd368.1 bd368.2.1,
      sep3000 _ bd376.1 bd376.2.1, sep3000 _ bd384.1 bd384.2.1, sep3000 _ bd344.1 bd344.2.1, sep3000 _ bd352.1 bd352.2.1, sep3000 _ bd360.1 bd360.2.1,
      sep3000 _ bd320.1 bd320.2.1, sep3000 _ bd328.1 bd328.2.1, sep3000 _ bd336.1 bd336.2.1, sep3000 _ bd296.1 bd296.2.1, sep3000 _ bd304.1 bd304.2.1,
      sep3000 _ bd312.1 bd312.2.1, sep3000 _ bd272.1 bd272.2.1, sep3000 _ bd280.1 bd280.2.1, sep3000 _ bd288.1 bd288.2.1, sep3000 _ bd248.1 bd248.2.1,
      sep3000 _ bd256.1 bd256.2.1, sep3000 _ bd264.1 bd264.2.1, sep3000 _ bd224.1 bd224.2.1, sep3000 _ bd232.1 bd232.2.1, sep3000 _ bd240.1 bd240.2.1,
      sep3000 _ bd200.1 bd200.2.1, sep3000 _ bd208.1 bd208.2.1, sep3000 _ bd216.1 bd216.2.1, sep3000 _ bd176.1 bd176.2.1, sep3000 _ bd184.1 bd184.2.1,
      sep3000 _ bd192.1 bd192.2.1, sep3000 _ bd152.1 bd152.2.1, sep3000 _ bd160.1 bd160.2.1, sep3000 _ bd168.1 bd168.2.1, sep3000 _ bd128.1 bd128.2.1,
      sep3000 _ bd136.1 bd136.2.1, sep3000 _ bd144.1 bd144.2.1, sep3000 _ bd104.1 bd104.2.1, sep3000 _ bd112.1 bd112.2.1, rd3000,
      wr112, wr104, wr144, wr136, sep3008 _ bd512.1 bd512.2.1,
      sep3008 _ bd520.1 bd520.2.1, sep3008 _ bd528.1 bd528.2.1, sep3008 _ bd504.1 bd504.2.1, sep3008 _ bd496.1 bd496.2.1, sep3008 _ bd488.1 bd488.2.1,
      sep3008 _ bd480.1 bd480.2.1, sep3008 _ bd472.1 bd472.2.1, sep3008 _ bd464.1 bd464.2.1, sep3008 _ bd440.1 bd440.2.1, sep3008 _ bd448.1 bd448.2.1,
      sep3008 _ bd456.1 bd456.2.1, sep3008 _ bd432.1 bd432.2.1, sep3008 _ bd424.1 bd424.2.1, sep3008 _ bd416.1 bd416.2.1, sep3008 _ bd408.1 bd408.2.1,
      sep3008 _ bd400.1 bd400.2.1, sep3008 _ bd392.1 bd392.2.1, sep3008 _ bd368.1 bd368.2.1, sep3008 _ bd376.1 bd376.2.1, sep3008 _ bd384.1 bd384.2.1,
      sep3008 _ bd344.1 bd344.2.1, sep3008 _ bd352.1 bd352.2.1, sep3008 _ bd360.1 bd360.2.1, sep3008 _ bd320.1 bd320.2.1, sep3008 _ bd328.1 bd328.2.1,
      sep3008 _ bd336.1 bd336.2.1, sep3008 _ bd296.1 bd296.2.1, sep3008 _ bd304.1 bd304.2.1, sep3008 _ bd312.1 bd312.2.1, sep3008 _ bd272.1 bd272.2.1,
      sep3008 _ bd280.1 bd280.2.1, sep3008 _ bd288.1 bd288.2.1, sep3008 _ bd248.1 bd248.2.1, sep3008 _ bd256.1 bd256.2.1, sep3008 _ bd264.1 bd264.2.1,
      sep3008 _ bd224.1 bd224.2.1, sep3008 _ bd232.1 bd232.2.1, sep3008 _ bd240.1 bd240.2.1, sep3008 _ bd200.1 bd200.2.1, sep3008 _ bd208.1 bd208.2.1,
      sep3008 _ bd216.1 bd216.2.1, sep3008 _ bd176.1 bd176.2.1, sep3008 _ bd184.1 bd184.2.1, sep3008 _ bd192.1 bd192.2.1, sep3008 _ bd152.1 bd152.2.1,
      sep3008 _ bd160.1 bd160.2.1, sep3008 _ bd168.1 bd168.2.1, sep3008 _ bd128.1 bd128.2.1, rd3008, sep3016 _ bd512.1 bd512.2.1,
      sep3016 _ bd520.1 bd520.2.1, sep3016 _ bd528.1 bd528.2.1, sep3016 _ bd504.1 bd504.2.1, sep3016 _ bd496.1 bd496.2.1, sep3016 _ bd488.1 bd488.2.1,
      sep3016 _ bd480.1 bd480.2.1, sep3016 _ bd472.1 bd472.2.1, sep3016 _ bd464.1 bd464.2.1, sep3016 _ bd440.1 bd440.2.1, sep3016 _ bd448.1 bd448.2.1,
      sep3016 _ bd456.1 bd456.2.1, sep3016 _ bd432.1 bd432.2.1, sep3016 _ bd424.1 bd424.2.1, sep3016 _ bd416.1 bd416.2.1, sep3016 _ bd408.1 bd408.2.1,
      sep3016 _ bd400.1 bd400.2.1, sep3016 _ bd392.1 bd392.2.1, sep3016 _ bd368.1 bd368.2.1, sep3016 _ bd376.1 bd376.2.1, sep3016 _ bd384.1 bd384.2.1,
      sep3016 _ bd344.1 bd344.2.1, sep3016 _ bd352.1 bd352.2.1, sep3016 _ bd360.1 bd360.2.1, sep3016 _ bd320.1 bd320.2.1, sep3016 _ bd328.1 bd328.2.1,
      sep3016 _ bd336.1 bd336.2.1, sep3016 _ bd296.1 bd296.2.1, sep3016 _ bd304.1 bd304.2.1, sep3016 _ bd312.1 bd312.2.1, sep3016 _ bd272.1 bd272.2.1,
      sep3016 _ bd280.1 bd280.2.1, sep3016 _ bd288.1 bd288.2.1, sep3016 _ bd248.1 bd248.2.1, sep3016 _ bd256.1 bd256.2.1, sep3016 _ bd264.1 bd264.2.1,
      sep3016 _ bd224.1 bd224.2.1, sep3016 _ bd232.1 bd232.2.1, sep3016 _ bd240.1 bd240.2.1, sep3016 _ bd200.1 bd200.2.1, sep3016 _ bd208.1 bd208.2.1,
      sep3016 _ bd216.1 bd216.2.1, sep3016 _ bd176.1 bd176.2.1, sep3016 _ bd184.1 bd184.2.1, sep3016 _ bd192.1 bd192.2.1, sep3016 _ bd152.1 bd152.2.1,
      sep3016 _ bd160.1 bd160.2.1, sep3016 _ bd168.1 bd168.2.1, sep3016 _ bd128.1 bd128.2.1, rd3016, sep2832 _ bd512.1 bd512.2.1,
      sep2832 _ bd520.1 bd520.2.1, sep2832 _ bd528.1 bd528.2.1, sep2832 _ bd504.1 bd504.2.1, sep2832 _ bd496.1 bd496.2.1, sep2832 _ bd488.1 bd488.2.1,
      sep2832 _ bd480.1 bd480.2.1, sep2832 _ bd472.1 bd472.2.1, sep2832 _ bd464.1 bd464.2.1, sep2832 _ bd440.1 bd440.2.1, sep2832 _ bd448.1 bd448.2.1,
      sep2832 _ bd456.1 bd456.2.1, sep2832 _ bd432.1 bd432.2.1, sep2832 _ bd424.1 bd424.2.1, sep2832 _ bd416.1 bd416.2.1, sep2832 _ bd408.1 bd408.2.1,
      sep2832 _ bd400.1 bd400.2.1, sep2832 _ bd392.1 bd392.2.1, sep2832 _ bd368.1 bd368.2.1, sep2832 _ bd376.1 bd376.2.1, sep2832 _ bd384.1 bd384.2.1,
      sep2832 _ bd344.1 bd344.2.1, sep2832 _ bd352.1 bd352.2.1, sep2832 _ bd360.1 bd360.2.1, sep2832 _ bd320.1 bd320.2.1, sep2832 _ bd328.1 bd328.2.1,
      sep2832 _ bd336.1 bd336.2.1, sep2832 _ bd296.1 bd296.2.1, sep2832 _ bd304.1 bd304.2.1, sep2832 _ bd312.1 bd312.2.1, sep2832 _ bd272.1 bd272.2.1,
      sep2832 _ bd280.1 bd280.2.1, sep2832 _ bd288.1 bd288.2.1, sep2832 _ bd248.1 bd248.2.1, sep2832 _ bd256.1 bd256.2.1, sep2832 _ bd264.1 bd264.2.1,
      sep2832 _ bd224.1 bd224.2.1, sep2832 _ bd232.1 bd232.2.1, sep2832 _ bd240.1 bd240.2.1, sep2832 _ bd200.1 bd200.2.1, sep2832 _ bd208.1 bd208.2.1,
      sep2832 _ bd216.1 bd216.2.1, sep2832 _ bd176.1 bd176.2.1, sep2832 _ bd184.1 bd184.2.1, sep2832 _ bd192.1 bd192.2.1, sep2832 _ bd152.1 bd152.2.1,
      sep2832 _ bd160.1 bd160.2.1, sep2832 _ bd168.1 bd168.2.1, sep2832 _ bd128.1 bd128.2.1, rd2832, sep2840 _ bd512.1 bd512.2.1,
      sep2840 _ bd520.1 bd520.2.1, sep2840 _ bd528.1 bd528.2.1, sep2840 _ bd504.1 bd504.2.1, sep2840 _ bd496.1 bd496.2.1, sep2840 _ bd488.1 bd488.2.1,
      sep2840 _ bd480.1 bd480.2.1, sep2840 _ bd472.1 bd472.2.1, sep2840 _ bd464.1 bd464.2.1, sep2840 _ bd440.1 bd440.2.1, sep2840 _ bd448.1 bd448.2.1,
      sep2840 _ bd456.1 bd456.2.1, sep2840 _ bd432.1 bd432.2.1, sep2840 _ bd424.1 bd424.2.1, sep2840 _ bd416.1 bd416.2.1, sep2840 _ bd408.1 bd408.2.1,
      sep2840 _ bd400.1 bd400.2.1, sep2840 _ bd392.1 bd392.2.1, sep2840 _ bd368.1 bd368.2.1, sep2840 _ bd376.1 bd376.2.1, sep2840 _ bd384.1 bd384.2.1,
      sep2840 _ bd344.1 bd344.2.1, sep2840 _ bd352.1 bd352.2.1, sep2840 _ bd360.1 bd360.2.1, sep2840 _ bd320.1 bd320.2.1, sep2840 _ bd328.1 bd328.2.1,
      sep2840 _ bd336.1 bd336.2.1, sep2840 _ bd296.1 bd296.2.1, sep2840 _ bd304.1 bd304.2.1, sep2840 _ bd312.1 bd312.2.1, sep2840 _ bd272.1 bd272.2.1,
      sep2840 _ bd280.1 bd280.2.1, sep2840 _ bd288.1 bd288.2.1, sep2840 _ bd248.1 bd248.2.1, sep2840 _ bd256.1 bd256.2.1, sep2840 _ bd264.1 bd264.2.1,
      sep2840 _ bd224.1 bd224.2.1, sep2840 _ bd232.1 bd232.2.1, sep2840 _ bd240.1 bd240.2.1, sep2840 _ bd200.1 bd200.2.1, sep2840 _ bd208.1 bd208.2.1,
      sep2840 _ bd216.1 bd216.2.1, sep2840 _ bd176.1 bd176.2.1, sep2840 _ bd184.1 bd184.2.1, sep2840 _ bd192.1 bd192.2.1, sep2840 _ bd152.1 bd152.2.1,
      sep2840 _ bd160.1 bd160.2.1, sep2840 _ bd168.1 bd168.2.1, sep2840 _ bd128.1 bd128.2.1, rd2840, wr128,
      wr168, wr160, wr152, sep2848 _ bd512.1 bd512.2.1, sep2848 _ bd520.1 bd520.2.1,
      sep2848 _ bd528.1 bd528.2.1, sep2848 _ bd504.1 bd504.2.1, sep2848 _ bd496.1 bd496.2.1, sep2848 _ bd488.1 bd488.2.1, sep2848 _ bd480.1 bd480.2.1,
      sep2848 _ bd472.1 bd472.2.1, sep2848 _ bd464.1 bd464.2.1, sep2848 _ bd440.1 bd440.2.1, sep2848 _ bd448.1 bd448.2.1, sep2848 _ bd456.1 bd456.2.1,
      sep2848 _ bd432.1 bd432.2.1, sep2848 _ bd424.1 bd424.2.1, sep2848 _ bd416.1 bd416.2.1, sep2848 _ bd408.1 bd408.2.1, sep2848 _ bd400.1 bd400.2.1,
      sep2848 _ bd392.1 bd392.2.1, sep2848 _ bd368.1 bd368.2.1, sep2848 _ bd376.1 bd376.2.1, sep2848 _ bd384.1 bd384.2.1, sep2848 _ bd344.1 bd344.2.1,
      sep2848 _ bd352.1 bd352.2.1, sep2848 _ bd360.1 bd360.2.1, sep2848 _ bd320.1 bd320.2.1, sep2848 _ bd328.1 bd328.2.1, sep2848 _ bd336.1 bd336.2.1,
      sep2848 _ bd296.1 bd296.2.1, sep2848 _ bd304.1 bd304.2.1, sep2848 _ bd312.1 bd312.2.1, sep2848 _ bd272.1 bd272.2.1, sep2848 _ bd280.1 bd280.2.1,
      sep2848 _ bd288.1 bd288.2.1, sep2848 _ bd248.1 bd248.2.1, sep2848 _ bd256.1 bd256.2.1, sep2848 _ bd264.1 bd264.2.1, sep2848 _ bd224.1 bd224.2.1,
      sep2848 _ bd232.1 bd232.2.1, sep2848 _ bd240.1 bd240.2.1, sep2848 _ bd200.1 bd200.2.1, sep2848 _ bd208.1 bd208.2.1, sep2848 _ bd216.1 bd216.2.1,
      sep2848 _ bd176.1 bd176.2.1, sep2848 _ bd184.1 bd184.2.1, sep2848 _ bd192.1 bd192.2.1, rd2848, sep2664 _ bd512.1 bd512.2.1,
      sep2664 _ bd520.1 bd520.2.1, sep2664 _ bd528.1 bd528.2.1, sep2664 _ bd504.1 bd504.2.1, sep2664 _ bd496.1 bd496.2.1, sep2664 _ bd488.1 bd488.2.1,
      sep2664 _ bd480.1 bd480.2.1, sep2664 _ bd472.1 bd472.2.1, sep2664 _ bd464.1 bd464.2.1, sep2664 _ bd440.1 bd440.2.1, sep2664 _ bd448.1 bd448.2.1,
      sep2664 _ bd456.1 bd456.2.1, sep2664 _ bd432.1 bd432.2.1, sep2664 _ bd424.1 bd424.2.1, sep2664 _ bd416.1 bd416.2.1, sep2664 _ bd408.1 bd408.2.1,
      sep2664 _ bd400.1 bd400.2.1, sep2664 _ bd392.1 bd392.2.1, sep2664 _ bd368.1 bd368.2.1, sep2664 _ bd376.1 bd376.2.1, sep2664 _ bd384.1 bd384.2.1,
      sep2664 _ bd344.1 bd344.2.1, sep2664 _ bd352.1 bd352.2.1, sep2664 _ bd360.1 bd360.2.1, sep2664 _ bd320.1 bd320.2.1, sep2664 _ bd328.1 bd328.2.1,
      sep2664 _ bd336.1 bd336.2.1, sep2664 _ bd296.1 bd296.2.1, sep2664 _ bd304.1 bd304.2.1, sep2664 _ bd312.1 bd312.2.1, sep2664 _ bd272.1 bd272.2.1,
      sep2664 _ bd280.1 bd280.2.1, sep2664 _ bd288.1 bd288.2.1, sep2664 _ bd248.1 bd248.2.1, sep2664 _ bd256.1 bd256.2.1, sep2664 _ bd264.1 bd264.2.1,
      sep2664 _ bd224.1 bd224.2.1, sep2664 _ bd232.1 bd232.2.1, sep2664 _ bd240.1 bd240.2.1, sep2664 _ bd200.1 bd200.2.1, sep2664 _ bd208.1 bd208.2.1,
      sep2664 _ bd216.1 bd216.2.1, sep2664 _ bd176.1 bd176.2.1, sep2664 _ bd184.1 bd184.2.1, sep2664 _ bd192.1 bd192.2.1, rd2664,
      sep2672 _ bd512.1 bd512.2.1, sep2672 _ bd520.1 bd520.2.1, sep2672 _ bd528.1 bd528.2.1, sep2672 _ bd504.1 bd504.2.1, sep2672 _ bd496.1 bd496.2.1,
      sep2672 _ bd488.1 bd488.2.1, sep2672 _ bd480.1 bd480.2.1, sep2672 _ bd472.1 bd472.2.1, sep2672 _ bd464.1 bd464.2.1, sep2672 _ bd440.1 bd440.2.1,
      sep2672 _ bd448.1 bd448.2.1, sep2672 _ bd456.1 bd456.2.1, sep2672 _ bd432.1 bd432.2.1, sep2672 _ bd424.1 bd424.2.1, sep2672 _ bd416.1 bd416.2.1,
      sep2672 _ bd408.1 bd408.2.1, sep2672 _ bd400.1 bd400.2.1, sep2672 _ bd392.1 bd392.2.1, sep2672 _ bd368.1 bd368.2.1, sep2672 _ bd376.1 bd376.2.1,
      sep2672 _ bd384.1 bd384.2.1, sep2672 _ bd344.1 bd344.2.1, sep2672 _ bd352.1 bd352.2.1, sep2672 _ bd360.1 bd360.2.1, sep2672 _ bd320.1 bd320.2.1,
      sep2672 _ bd328.1 bd328.2.1, sep2672 _ bd336.1 bd336.2.1, sep2672 _ bd296.1 bd296.2.1, sep2672 _ bd304.1 bd304.2.1, sep2672 _ bd312.1 bd312.2.1,
      sep2672 _ bd272.1 bd272.2.1, sep2672 _ bd280.1 bd280.2.1, sep2672 _ bd288.1 bd288.2.1, sep2672 _ bd248.1 bd248.2.1, sep2672 _ bd256.1 bd256.2.1,
      sep2672 _ bd264.1 bd264.2.1, sep2672 _ bd224.1 bd224.2.1, sep2672 _ bd232.1 bd232.2.1, sep2672 _ bd240.1 bd240.2.1, sep2672 _ bd200.1 bd200.2.1,
      sep2672 _ bd208.1 bd208.2.1, sep2672 _ bd216.1 bd216.2.1, sep2672 _ bd176.1 bd176.2.1, sep2672 _ bd184.1 bd184.2.1, sep2672 _ bd192.1 bd192.2.1,
      rd2672, sep2680 _ bd512.1 bd512.2.1, sep2680 _ bd520.1 bd520.2.1, sep2680 _ bd528.1 bd528.2.1, sep2680 _ bd504.1 bd504.2.1,
      sep2680 _ bd496.1 bd496.2.1, sep2680 _ bd488.1 bd488.2.1, sep2680 _ bd480.1 bd480.2.1, sep2680 _ bd472.1 bd472.2.1, sep2680 _ bd464.1 bd464.2.1,
      sep2680 _ bd440.1 bd440.2.1, sep2680 _ bd448.1 bd448.2.1, sep2680 _ bd456.1 bd456.2.1, sep2680 _ bd432.1 bd432.2.1, sep2680 _ bd424.1 bd424.2.1,
      sep2680 _ bd416.1 bd416.2.1, sep2680 _ bd408.1 bd408.2.1, sep2680 _ bd400.1 bd400.2.1, sep2680 _ bd392.1 bd392.2.1, sep2680 _ bd368.1 bd368.2.1,
      sep2680 _ bd376.1 bd376.2.1, sep2680 _ bd384.1 bd384.2.1, sep2680 _ bd344.1 bd344.2.1, sep2680 _ bd352.1 bd352.2.1, sep2680 _ bd360.1 bd360.2.1,
      sep2680 _ bd320.1 bd320.2.1, sep2680 _ bd328.1 bd328.2.1, sep2680 _ bd336.1 bd336.2.1, sep2680 _ bd296.1 bd296.2.1, sep2680 _ bd304.1 bd304.2.1,
      sep2680 _ bd312.1 bd312.2.1, sep2680 _ bd272.1 bd272.2.1, sep2680 _ bd280.1 bd280.2.1, sep2680 _ bd288.1 bd288.2.1, sep2680 _ bd248.1 bd248.2.1,
      sep2680 _ bd256.1 bd256.2.1, sep2680 _ bd264.1 bd264.2.1, sep2680 _ bd224.1 bd224.2.1, sep2680 _ bd232.1 bd232.2.1, sep2680 _ bd240.1 bd240.2.1,
      sep2680 _ bd200.1 bd200.2.1, sep2680 _ bd208.1 bd208.2.1, sep2680 _ bd216.1 bd216.2.1, sep2680 _ bd176.1 bd176.2.1, sep2680 _ bd184.1 bd184.2.1,
      sep2680 _ bd192.1 bd192.2.1, rd2680, wr192, wr184, wr176,
      wr216, sep2496 _ bd512.1 bd512.2.1, sep2496 _ bd520.1 bd520.2.1, sep2496 _ bd528.1 bd528.2.1, sep2496 _ bd504.1 bd504.2.1,
      sep2496 _ bd496.1 bd496.2.1, sep2496 _ bd488.1 bd488.2.1, sep2496 _ bd480.1 bd480.2.1, sep2496 _ bd472.1 bd472.2.1, sep2496 _ bd464.1 bd464.2.1,
      sep2496 _ bd440.1 bd440.2.1, sep2496 _ bd448.1 bd448.2.1, sep2496 _ bd456.1 bd456.2.1, sep2496 _ bd432.1 bd432.2.1, sep2496 _ bd424.1 bd424.2.1,
      sep2496 _ bd416.1 bd416.2.1, sep2496 _ bd408.1 bd408.2.1, sep2496 _ bd400.1 bd400.2.1, sep2496 _ bd392.1 bd392.2.1, sep2496 _ bd368.1 bd368.2.1,
      sep2496 _ bd376.1 bd376.2.1, sep2496 _ bd384.1 bd384.2.1, sep2496 _ bd344.1 bd344.2.1, sep2496 _ bd352.1 bd352.2.1, sep2496 _ bd360.1 bd360.2.1,
      sep2496 _ bd320.1 bd320.2.1, sep2496 _ bd328.1 bd328.2.1, sep2496 _ bd336.1 bd336.2.1, sep2496 _ bd296.1 bd296.2.1, sep2496 _ bd304.1 bd304.2.1,
      sep2496 _ bd312.1 bd312.2.1, sep2496 _ bd272.1 bd272.2.1, sep2496 _ bd280.1 bd280.2.1, sep2496 _ bd288.1 bd288.2.1, sep2496 _ bd248.1 bd248.2.1,
      sep2496 _ bd256.1 bd256.2.1, sep2496 _ bd264.1 bd264.2.1, sep2496 _ bd224.1 bd224.2.1, sep2496 _ bd232.1 bd232.2.1, sep2496 _ bd240.1 bd240.2.1,
      sep2496 _ bd200.1 bd200.2.1, sep2496 _ bd208.1 bd208.2.1, rd2496, sep2504 _ bd512.1 bd512.2.1, sep2504 _ bd520.1 bd520.2.1,
      sep2504 _ bd528.1 bd528.2.1, sep2504 _ bd504.1 bd504.2.1, sep2504 _ bd496.1 bd496.2.1, sep2504 _ bd488.1 bd488.2.1, sep2504 _ bd480.1 bd480.2.1,
      sep2504 _ bd472.1 bd472.2.1, sep2504 _ bd464.1 bd464.2.1, sep2504 _ bd440.1 bd440.2.1, sep2504 _ bd448.1 bd448.2.1, sep2504 _ bd456.1 bd456.2.1,
      sep2504 _ bd432.1 bd432.2.1, sep2504 _ bd424.1 bd424.2.1, sep2504 _ bd416.1 bd416.2.1, sep2504 _ bd408.1 bd408.2.1, sep2504 _ bd400.1 bd400.2.1,
      sep2504 _ bd392.1 bd392.2.1, sep2504 _ bd368.1 bd368.2.1, sep2504 _ bd376.1 bd376.2.1, sep2504 _ bd384.1 bd384.2.1, sep2504 _ bd344.1 bd344.2.1,
      sep2504 _ bd352.1 bd352.2.1, sep2504 _ bd360.1 bd360.2.1, sep2504 _ bd320.1 bd320.2.1, sep2504 _ bd328.1 bd328.2.1, sep2504 _ bd336.1 bd336.2.1,
      sep2504 _ bd296.1 bd296.2.1, sep2504 _ bd304.1 bd304.2.1, sep2504 _ bd312.1 bd312.2.1, sep2504 _ bd272.1 bd272.2.1, sep2504 _ bd280.1 bd280.2.1,
      sep2504 _ bd288.1 bd288.2.1, sep2504 _ bd248.1 bd248.2.1, sep2504 _ bd256.1 bd256.2.1, sep2504 _ bd264.1 bd264.2.1, sep2504 _ bd224.1 bd224.2.1,
      sep2504 _ bd232.1 bd232.2.1, sep2504 _ bd240.1 bd240.2.1, sep2504 _ bd200.1 bd200.2.1, sep2504 _ bd208.1 bd208.2.1, rd2504,
      sep2512 _ bd512.1 bd512.2.1, sep2512 _ bd520.1 bd520.2.1, sep2512 _ bd528.1 bd528.2.1, sep2512 _ bd504.1 bd504.2.1, sep2512 _ bd496.1 bd496.2.1,
      sep2512 _ bd488.1 bd488.2.1, sep2512 _ bd480.1 bd480.2.1, sep2512 _ bd472.1 bd472.2.1, sep2512 _ bd464.1 bd464.2.1, sep2512 _ bd440.1 bd440.2.1,
      sep2512 _ bd448.1 bd448.2.1, sep2512 _ bd456.1 bd456.2.1, sep2512 _ bd432.1 bd432.2.1, sep2512 _ bd424.1 bd424.2.1, sep2512 _ bd416.1 bd416.2.1,
      sep2512 _ bd408.1 bd408.2.1, sep2512 _ bd400.1 bd400.2.1, sep2512 _ bd392.1 bd392.2.1, sep2512 _ bd368.1 bd368.2.1, sep2512 _ bd376.1 bd376.2.1,
      sep2512 _ bd384.1 bd384.2.1, sep2512 _ bd344.1 bd344.2.1, sep2512 _ bd352.1 bd352.2.1, sep2512 _ bd360.1 bd360.2.1, sep2512 _ bd320.1 bd320.2.1,
      sep2512 _ bd328.1 bd328.2.1, sep2512 _ bd336.1 bd336.2.1, sep2512 _ bd296.1 bd296.2.1, sep2512 _ bd304.1 bd304.2.1, sep2512 _ bd312.1 bd312.2.1,
      sep2512 _ bd272.1 bd272.2.1, sep2512 _ bd280.1 bd280.2.1, sep2512 _ bd288.1 bd288.2.1, sep2512 _ bd248.1 bd248.2.1, sep2512 _ bd256.1 bd256.2.1,
      sep2512 _ bd264.1 bd264.2.1, sep2512 _ bd224.1 bd224.2.1, sep2512 _ bd232.1 bd232.2.1, sep2512 _ bd240.1 bd240.2.1, sep2512 _ bd200.1 bd200.2.1,
      sep2512 _ bd208.1 bd208.2.1, rd2512, sep2328 _ bd512.1 bd512.2.1, sep2328 _ bd520.1 bd520.2.1, sep2328 _ bd528.1 bd528.2.1,
      sep2328 _ bd504.1 bd504.2.1, sep2328 _ bd496.1 bd496.2.1, sep2328 _ bd488.1 bd488.2.1, sep2328 _ bd480.1 bd480.2.1, sep2328 _ bd472.1 bd472.2.1,
      sep2328 _ bd464.1 bd464.2.1, sep2328 _ bd440.1 bd440.2.1, sep2328 _ bd448.1 bd448.2.1, sep2328 _ bd456.1 bd456.2.1, sep2328 _ bd432.1 bd432.2.1,
      sep2328 _ bd424.1 bd424.2.1, sep2328 _ bd416.1 bd416.2.1, sep2328 _ bd408.1 bd408.2.1, sep2328 _ bd400.1 bd400.2.1, sep2328 _ bd392.1 bd392.2.1,
      sep2328 _ bd368.1 bd368.2.1, sep2328 _ bd376.1 bd376.2.1, sep2328 _ bd384.1 bd384.2.1, sep2328 _ bd344.1 bd344.2.1, sep2328 _ bd352.1 bd352.2.1,
      sep2328 _ bd360.1 bd360.2.1, sep2328 _ bd320.1 bd320.2.1, sep2328 _ bd328.1 bd328.2.1, sep2328 _ bd336.1 bd336.2.1, sep2328 _ bd296.1 bd296.2.1,
      sep2328 _ bd304.1 bd304.2.1, sep2328 _ bd312.1 bd312.2.1, sep2328 _ bd272.1 bd272.2.1, sep2328 _ bd280.1 bd280.2.1, sep2328 _ bd288.1 bd288.2.1,
      sep2328 _ bd248.1 bd248.2.1, sep2328 _ bd256.1 bd256.2.1, sep2328 _ bd264.1 bd264.2.1, sep2328 _ bd224.1 bd224.2.1, sep2328 _ bd232.1 bd232.2.1,
      sep2328 _ bd240.1 bd240.2.1, sep2328 _ bd200.1 bd200.2.1, sep2328 _ bd208.1 bd208.2.1, rd2328, wr208,
      wr200, wr240, wr232, sep2336 _ bd512.1 bd512.2.1, sep2336 _ bd520.1 bd520.2.1,
      sep2336 _ bd528.1 bd528.2.1, sep2336 _ bd504.1 bd504.2.1, sep2336 _ bd496.1 bd496.2.1, sep2336 _ bd488.1 bd488.2.1, sep2336 _ bd480.1 bd480.2.1,
      sep2336 _ bd472.1 bd472.2.1, sep2336 _ bd464.1 bd464.2.1, sep2336 _ bd440.1 bd440.2.1, sep2336 _ bd448.1 bd448.2.1, sep2336 _ bd456.1 bd456.2.1,
      sep2336 _ bd432.1 bd432.2.1, sep2336 _ bd424.1 bd424.2.1, sep2336 _ bd416.1 bd416.2.1, sep2336 _ bd408.1 bd408.2.1, sep2336 _ bd400.1 bd400.2.1,
      sep2336 _ bd392.1 bd392.2.1, sep2336 _ bd368.1 bd368.2.1, sep2336 _ bd376.1 bd376.2.1, sep2336 _ bd384.1 bd384.2.1, sep2336 _ bd344.1 bd344.2.1,
      sep2336 _ bd352.1 bd352.2.1, sep2336 _ bd360.1 bd360.2.1, sep2336 _ bd320.1 bd320.2.1, sep2336 _ bd328.1 bd328.2.1, sep2336 _ bd336.1 bd336.2.1,
      sep2336 _ bd296.1 bd296.2.1, sep2336 _ bd304.1 bd304.2.1, sep2336 _ bd312.1 bd312.2.1, sep2336 _ bd272.1 bd272.2.1, sep2336 _ bd280.1 bd280.2.1,
      sep2336 _ bd288.1 bd288.2.1, sep2336 _ bd248.1 bd248.2.1, sep2336 _ bd256.1 bd256.2.1, sep2336 _ bd264.1 bd264.2.1, sep2336 _ bd224.1 bd224.2.1,
      rd2336, sep2344 _ bd512.1 bd512.2.1, sep2344 _ bd520.1 bd520.2.1, sep2344 _ bd528.1 bd528.2.1, sep2344 _ bd504.1 bd504.2.1,
      sep2344 _ bd496.1 bd496.2.1, sep2344 _ bd488.1 bd488.2.1, sep2344 _ bd480.1 bd480.2.1, sep2344 _ bd472.1 bd472.2.1, sep2344 _ bd464.1 bd464.2.1,
      sep2344 _ bd440.1 bd440.2.1, sep2344 _ bd448.1 bd448.2.1, sep2344 _ bd456.1 bd456.2.1, sep2344 _ bd432.1 bd432.2.1, sep2344 _ bd424.1 bd424.2.1,
      sep2344 _ bd416.1 bd416.2.1, sep2344 _ bd408.1 bd408.2.1, sep2344 _ bd400.1 bd400.2.1, sep2344 _ bd392.1 bd392.2.1, sep2344 _ bd368.1 bd368.2.1,
      sep2344 _ bd376.1 bd376.2.1, sep2344 _ bd384.1 bd384.2.1, sep2344 _ bd344.1 bd344.2.1, sep2344 _ bd352.1 bd352.2.1, sep2344 _ bd360.1 bd360.2.1,
      sep2344 _ bd320.1 bd320.2.1, sep2344 _ bd328.1 bd328.2.1, sep2344 _ bd336.1 bd336.2.1, sep2344 _ bd296.1 bd296.2.1, sep2344 _ bd304.1 bd304.2.1,
      sep2344 _ bd312.1 bd312.2.1, sep2344 _ bd272.1 bd272.2.1, sep2344 _ bd280.1 bd280.2.1, sep2344 _ bd288.1 bd288.2.1, sep2344 _ bd248.1 bd248.2.1,
      sep2344 _ bd256.1 bd256.2.1, sep2344 _ bd264.1 bd264.2.1, sep2344 _ bd224.1 bd224.2.1, rd2344, sep2160 _ bd512.1 bd512.2.1,
      sep2160 _ bd520.1 bd520.2.1, sep2160 _ bd528.1 bd528.2.1, sep2160 _ bd504.1 bd504.2.1, sep2160 _ bd496.1 bd496.2.1, sep2160 _ bd488.1 bd488.2.1,
      sep2160 _ bd480.1 bd480.2.1, sep2160 _ bd472.1 bd472.2.1, sep2160 _ bd464.1 bd464.2.1, sep2160 _ bd440.1 bd440.2.1, sep2160 _ bd448.1 bd448.2.1,
      sep2160 _ bd456.1 bd456.2.1, sep2160 _ bd432.1 bd432.2.1, sep2160 _ bd424.1 bd424.2.1, sep2160 _ bd416.1 bd416.2.1, sep2160 _ bd408.1 bd408.2.1,
      sep2160 _ bd400.1 bd400.2.1, sep2160 _ bd392.1 bd392.2.1, sep2160 _ bd368.1 bd368.2.1, sep2160 _ bd376.1 bd376.2.1, sep2160 _ bd384.1 bd384.2.1,
      sep2160 _ bd344.1 bd344.2.1, sep2160 _ bd352.1 bd352.2.1, sep2160 _ bd360.1 bd360.2.1, sep2160 _ bd320.1 bd320.2.1, sep2160 _ bd328.1 bd328.2.1,
      sep2160 _ bd336.1 bd336.2.1, sep2160 _ bd296.1 bd296.2.1, sep2160 _ bd304.1 bd304.2.1, sep2160 _ bd312.1 bd312.2.1, sep2160 _ bd272.1 bd272.2.1,
      sep2160 _ bd280.1 bd280.2.1, sep2160 _ bd288.1 bd288.2.1, sep2160 _ bd248.1 bd248.2.1, sep2160 _ bd256.1 bd256.2.1, sep2160 _ bd264.1 bd264.2.1,
      sep2160 _ bd224.1 bd224.2.1, rd2160, sep2168 _ bd512.1 bd512.2.1, sep2168 _ bd520.1 bd520.2.1, sep2168 _ bd528.1 bd528.2.1,
      sep2168 _ bd504.1 bd504.2.1, sep2168 _ bd496.1 bd496.2.1, sep2168 _ bd488.1 bd488.2.1, sep2168 _ bd480.1 bd480.2.1, sep2168 _ bd472.1 bd472.2.1,
      sep2168 _ bd464.1 bd464.2.1, sep2168 _ bd440.1 bd440.2.1, sep2168 _ bd448.1 bd448.2.1, sep2168 _ bd456.1 bd456.2.1, sep2168 _ bd432.1 bd432.2.1,
      sep2168 _ bd424.1 bd424.2.1, sep2168 _ bd416.1 bd416.2.1, sep2168 _ bd408.1 bd408.2.1, sep2168 _ bd400.1 bd400.2.1, sep2168 _ bd392.1 bd392.2.1,
      sep2168 _ bd368.1 bd368.2.1, sep2168 _ bd376.1 bd376.2.1, sep2168 _ bd384.1 bd384.2.1, sep2168 _ bd344.1 bd344.2.1, sep2168 _ bd352.1 bd352.2.1,
      sep2168 _ bd360.1 bd360.2.1, sep2168 _ bd320.1 bd320.2.1, sep2168 _ bd328.1 bd328.2.1, sep2168 _ bd336.1 bd336.2.1, sep2168 _ bd296.1 bd296.2.1,
      sep2168 _ bd304.1 bd304.2.1, sep2168 _ bd312.1 bd312.2.1, sep2168 _ bd272.1 bd272.2.1, sep2168 _ bd280.1 bd280.2.1, sep2168 _ bd288.1 bd288.2.1,
      sep2168 _ bd248.1 bd248.2.1, sep2168 _ bd256.1 bd256.2.1, sep2168 _ bd264.1 bd264.2.1, sep2168 _ bd224.1 bd224.2.1, rd2168,
      wr224, wr264, wr256, wr248, sep2176 _ bd512.1 bd512.2.1,
      sep2176 _ bd520.1 bd520.2.1, sep2176 _ bd528.1 bd528.2.1, sep2176 _ bd504.1 bd504.2.1, sep2176 _ bd496.1 bd496.2.1, sep2176 _ bd488.1 bd488.2.1,
      sep2176 _ bd480.1 bd480.2.1, sep2176 _ bd472.1 bd472.2.1, sep2176 _ bd464.1 bd464.2.1, sep2176 _ bd440.1 bd440.2.1, sep2176 _ bd448.1 bd448.2.1,
      sep2176 _ bd456.1 bd456.2.1, sep2176 _ bd432.1 bd432.2.1, sep2176 _ bd424.1 bd424.2.1, sep2176 _ bd416.1 bd416.2.1, sep2176 _ bd408.1 bd408.2.1,
      sep2176 _ bd400.1 bd400.2.1, sep2176 _ bd392.1 bd392.2.1, sep2176 _ bd368.1 bd368.2.1, sep2176 _ bd376.1 bd376.2.1, sep2176 _ bd384.1 bd384.2.1,
      sep2176 _ bd344.1 bd344.2.1, sep2176 _ bd352.1 bd352.2.1, sep2176 _ bd360.1 bd360.2.1, sep2176 _ bd320.1 bd320.2.1, sep2176 _ bd328.1 bd328.2.1,
      sep2176 _ bd336.1 bd336.2.1, sep2176 _ bd296.1 bd296.2.1, sep2176 _ bd304.1 bd304.2.1, sep2176 _ bd312.1 bd312.2.1, sep2176 _ bd272.1 bd272.2.1,
      sep2176 _ bd280.1 bd280.2.1, sep2176 _ bd288.1 bd288.2.1, rd2176, sep1992 _ bd512.1 bd512.2.1, sep1992 _ bd520.1 bd520.2.1,
      sep1992 _ bd528.1 bd528.2.1, sep1992 _ bd504.1 bd504.2.1, sep1992 _ bd496.1 bd496.2.1, sep1992 _ bd488.1 bd488.2.1, sep1992 _ bd480.1 bd480.2.1,
      sep1992 _ bd472.1 bd472.2.1, sep1992 _ bd464.1 bd464.2.1, sep1992 _ bd440.1 bd440.2.1, sep1992 _ bd448.1 bd448.2.1, sep1992 _ bd456.1 bd456.2.1,
      sep1992 _ bd432.1 bd432.2.1, sep1992 _ bd424.1 bd424.2.1, sep1992 _ bd416.1 bd416.2.1, sep1992 _ bd408.1 bd408.2.1, sep1992 _ bd400.1 bd400.2.1,
      sep1992 _ bd392.1 bd392.2.1, sep1992 _ bd368.1 bd368.2.1, sep1992 _ bd376.1 bd376.2.1, sep1992 _ bd384.1 bd384.2.1, sep1992 _ bd344.1 bd344.2.1,
      sep1992 _ bd352.1 bd352.2.1, sep1992 _ bd360.1 bd360.2.1, sep1992 _ bd320.1 bd320.2.1, sep1992 _ bd328.1 bd328.2.1, sep1992 _ bd336.1 bd336.2.1,
      sep1992 _ bd296.1 bd296.2.1, sep1992 _ bd304.1 bd304.2.1, sep1992 _ bd312.1 bd312.2.1, sep1992 _ bd272.1 bd272.2.1, sep1992 _ bd280.1 bd280.2.1,
      sep1992 _ bd288.1 bd288.2.1, rd1992, sep2000 _ bd512.1 bd512.2.1, sep2000 _ bd520.1 bd520.2.1, sep2000 _ bd528.1 bd528.2.1,
      sep2000 _ bd504.1 bd504.2.1, sep2000 _ bd496.1 bd496.2.1, sep2000 _ bd488.1 bd488.2.1, sep2000 _ bd480.1 bd480.2.1, sep2000 _ bd472.1 bd472.2.1,
      sep2000 _ bd464.1 bd464.2.1, sep2000 _ bd440.1 bd440.2.1, sep2000 _ bd448.1 bd448.2.1, sep2000 _ bd456.1 bd456.2.1, sep2000 _ bd432.1 bd432.2.1,
      sep2000 _ bd424.1 bd424.2.1, sep2000 _ bd416.1 bd416.2.1, sep2000 _ bd408.1 bd408.2.1, sep2000 _ bd400.1 bd400.2.1, sep2000 _ bd392.1 bd392.2.1,
      sep2000 _ bd368.1 bd368.2.1, sep2000 _ bd376.1 bd376.2.1, sep2000 _ bd384.1 bd384.2.1, sep2000 _ bd344.1 bd344.2.1, sep2000 _ bd352.1 bd352.2.1,
      sep2000 _ bd360.1 bd360.2.1, sep2000 _ bd320.1 bd320.2.1, sep2000 _ bd328.1 bd328.2.1, sep2000 _ bd336.1 bd336.2.1, sep2000 _ bd296.1 bd296.2.1,
      sep2000 _ bd304.1 bd304.2.1, sep2000 _ bd312.1 bd312.2.1, sep2000 _ bd272.1 bd272.2.1, sep2000 _ bd280.1 bd280.2.1, sep2000 _ bd288.1 bd288.2.1,
      rd2000, sep2008 _ bd512.1 bd512.2.1, sep2008 _ bd520.1 bd520.2.1, sep2008 _ bd528.1 bd528.2.1, sep2008 _ bd504.1 bd504.2.1,
      sep2008 _ bd496.1 bd496.2.1, sep2008 _ bd488.1 bd488.2.1, sep2008 _ bd480.1 bd480.2.1, sep2008 _ bd472.1 bd472.2.1, sep2008 _ bd464.1 bd464.2.1,
      sep2008 _ bd440.1 bd440.2.1, sep2008 _ bd448.1 bd448.2.1, sep2008 _ bd456.1 bd456.2.1, sep2008 _ bd432.1 bd432.2.1, sep2008 _ bd424.1 bd424.2.1,
      sep2008 _ bd416.1 bd416.2.1, sep2008 _ bd408.1 bd408.2.1, sep2008 _ bd400.1 bd400.2.1, sep2008 _ bd392.1 bd392.2.1, sep2008 _ bd368.1 bd368.2.1,
      sep2008 _ bd376.1 bd376.2.1, sep2008 _ bd384.1 bd384.2.1, sep2008 _ bd344.1 bd344.2.1, sep2008 _ bd352.1 bd352.2.1, sep2008 _ bd360.1 bd360.2.1,
      sep2008 _ bd320.1 bd320.2.1, sep2008 _ bd328.1 bd328.2.1, sep2008 _ bd336.1 bd336.2.1, sep2008 _ bd296.1 bd296.2.1, sep2008 _ bd304.1 bd304.2.1,
      sep2008 _ bd312.1 bd312.2.1, sep2008 _ bd272.1 bd272.2.1, sep2008 _ bd280.1 bd280.2.1, sep2008 _ bd288.1 bd288.2.1, rd2008,
      wr288, wr280, wr272, wr312, sep1824 _ bd512.1 bd512.2.1,
      sep1824 _ bd520.1 bd520.2.1, sep1824 _ bd528.1 bd528.2.1, sep1824 _ bd504.1 bd504.2.1, sep1824 _ bd496.1 bd496.2.1, sep1824 _ bd488.1 bd488.2.1,
      sep1824 _ bd480.1 bd480.2.1, sep1824 _ bd472.1 bd472.2.1, sep1824 _ bd464.1 bd464.2.1, sep1824 _ bd440.1 bd440.2.1, sep1824 _ bd448.1 bd448.2.1,
      sep1824 _ bd456.1 bd456.2.1, sep1824 _ bd432.1 bd432.2.1, sep1824 _ bd424.1 bd424.2.1, sep1824 _ bd416.1 bd416.2.1, sep1824 _ bd408.1 bd408.2.1,
      sep1824 _ bd400.1 bd400.2.1, sep1824 _ bd392.1 bd392.2.1, sep1824 _ bd368.1 bd368.2.1, sep1824 _ bd376.1 bd376.2.1, sep1824 _ bd384.1 bd384.2.1,
      sep1824 _ bd344.1 bd344.2.1, sep1824 _ bd352.1 bd352.2.1, sep1824 _ bd360.1 bd360.2.1, sep1824 _ bd320.1 bd320.2.1, sep1824 _ bd328.1 bd328.2.1,
      sep1824 _ bd336.1 bd336.2.1, sep1824 _ bd296.1 bd296.2.1, sep1824 _ bd304.1 bd304.2.1, rd1824, sep1832 _ bd512.1 bd512.2.1,
      sep1832 _ bd520.1 bd520.2.1, sep1832 _ bd528.1 bd528.2.1, sep1832 _ bd504.1 bd504.2.1, sep1832 _ bd496.1 bd496.2.1, sep1832 _ bd488.1 bd488.2.1,
      sep1832 _ bd480.1 bd480.2.1, sep1832 _ bd472.1 bd472.2.1, sep1832 _ bd464.1 bd464.2.1, sep1832 _ bd440.1 bd440.2.1, sep1832 _ bd448.1 bd448.2.1,
      sep1832 _ bd456.1 bd456.2.1, sep1832 _ bd432.1 bd432.2.1, sep1832 _ bd424.1 bd424.2.1, sep1832 _ bd416.1 bd416.2.1, sep1832 _ bd408.1 bd408.2.1,
      sep1832 _ bd400.1 bd400.2.1, sep1832 _ bd392.1 bd392.2.1, sep1832 _ bd368.1 bd368.2.1, sep1832 _ bd376.1 bd376.2.1, sep1832 _ bd384.1 bd384.2.1,
      sep1832 _ bd344.1 bd344.2.1, sep1832 _ bd352.1 bd352.2.1, sep1832 _ bd360.1 bd360.2.1, sep1832 _ bd320.1 bd320.2.1, sep1832 _ bd328.1 bd328.2.1,
      sep1832 _ bd336.1 bd336.2.1, sep1832 _ bd296.1 bd296.2.1, sep1832 _ bd304.1 bd304.2.1, rd1832, sep1840 _ bd512.1 bd512.2.1,
      sep1840 _ bd520.1 bd520.2.1, sep1840 _ bd528.1 bd528.2.1, sep1840 _ bd504.1 bd504.2.1, sep1840 _ bd496.1 bd496.2.1, sep1840 _ bd488.1 bd488.2.1,
      sep1840 _ bd480.1 bd480.2.1, sep1840 _ bd472.1 bd472.2.1, sep1840 _ bd464.1 bd464.2.1, sep1840 _ bd440.1 bd440.2.1, sep1840 _ bd448.1 bd448.2.1,
      sep1840 _ bd456.1 bd456.2.1, sep1840 _ bd432.1 bd432.2.1, sep1840 _ bd424.1 bd424.2.1, sep1840 _ bd416.1 bd416.2.1, sep1840 _ bd408.1 bd408.2.1,
      sep1840 _ bd400.1 bd400.2.1, sep1840 _ bd392.1 bd392.2.1, sep1840 _ bd368.1 bd368.2.1, sep1840 _ bd376.1 bd376.2.1, sep1840 _ bd384.1 bd384.2.1,
      sep1840 _ bd344.1 bd344.2.1, sep1840 _ bd352.1 bd352.2.1, sep1840 _ bd360.1 bd360.2.1, sep1840 _ bd320.1 bd320.2.1, sep1840 _ bd328.1 bd328.2.1,
      sep1840 _ bd336.1 bd336.2.1, sep1840 _ bd296.1 bd296.2.1, sep1840 _ bd304.1 bd304.2.1, rd1840, sep1656 _ bd512.1 bd512.2.1,
      sep1656 _ bd520.1 bd520.2.1, sep1656 _ bd528.1 bd528.2.1, sep1656 _ bd504.1 bd504.2.1, sep1656 _ bd496.1 bd496.2.1, sep1656 _ bd488.1 bd488.2.1,
      sep1656 _ bd480.1 bd480.2.1, sep1656 _ bd472.1 bd472.2.1, sep1656 _ bd464.1 bd464.2.1, sep1656 _ bd440.1 bd440.2.1, sep1656 _ bd448.1 bd448.2.1,
      sep1656 _ bd456.1 bd456.2.1, sep1656 _ bd432.1 bd432.2.1, sep1656 _ bd424.1 bd424.2.1, sep1656 _ bd416.1 bd416.2.1, sep1656 _ bd408.1 bd408.2.1,
      sep1656 _ bd400.1 bd400.2.1, sep1656 _ bd392.1 bd392.2.1, sep1656 _ bd368.1 bd368.2.1, sep1656 _ bd376.1 bd376.2.1, sep1656 _ bd384.1 bd384.2.1,
      sep1656 _ bd344.1 bd344.2.1, sep1656 _ bd352.1 bd352.2.1, sep1656 _ bd360.1 bd360.2.1, sep1656 _ bd320.1 bd320.2.1, sep1656 _ bd328.1 bd328.2.1,
      sep1656 _ bd336.1 bd336.2.1, sep1656 _ bd296.1 bd296.2.1, sep1656 _ bd304.1 bd304.2.1, rd1656, wr304,
      wr296, wr336, wr328, sep1664 _ bd512.1 bd512.2.1, sep1664 _ bd520.1 bd520.2.1,
      sep1664 _ bd528.1 bd528.2.1, sep1664 _ bd504.1 bd504.2.1, sep1664 _ bd496.1 bd496.2.1, sep1664 _ bd488.1 bd488.2.1, sep1664 _ bd480.1 bd480.2.1,
      sep1664 _ bd472.1 bd472.2.1, sep1664 _ bd464.1 bd464.2.1, sep1664 _ bd440.1 bd440.2.1, sep1664 _ bd448.1 bd448.2.1, sep1664 _ bd456.1 bd456.2.1,
      sep1664 _ bd432.1 bd432.2.1, sep1664 _ bd424.1 bd424.2.1, sep1664 _ bd416.1 bd416.2.1, sep1664 _ bd408.1 bd408.2.1, sep1664 _ bd400.1 bd400.2.1,
      sep1664 _ bd392.1 bd392.2.1, sep1664 _ bd368.1 bd368.2.1, sep1664 _ bd376.1 bd376.2.1, sep1664 _ bd384.1 bd384.2.1, sep1664 _ bd344.1 bd344.2.1,
      sep1664 _ bd352.1 bd352.2.1, sep1664 _ bd360.1 bd360.2.1, sep1664 _ bd320.1 bd320.2.1, rd1664, sep1672 _ bd512.1 bd512.2.1,
      sep1672 _ bd520.1 bd520.2.1, sep1672 _ bd528.1 bd528.2.1, sep1672 _ bd504.1 bd504.2.1, sep1672 _ bd496.1 bd496.2.1, sep1672 _ bd488.1 bd488.2.1,
      sep1672 _ bd480.1 bd480.2.1, sep1672 _ bd472.1 bd472.2.1, sep1672 _ bd464.1 bd464.2.1, sep1672 _ bd440.1 bd440.2.1, sep1672 _ bd448.1 bd448.2.1,
      sep1672 _ bd456.1 bd456.2.1, sep1672 _ bd432.1 bd432.2.1, sep1672 _ bd424.1 bd424.2.1, sep1672 _ bd416.1 bd416.2.1, sep1672 _ bd408.1 bd408.2.1,
      sep1672 _ bd400.1 bd400.2.1, sep1672 _ bd392.1 bd392.2.1, sep1672 _ bd368.1 bd368.2.1, sep1672 _ bd376.1 bd376.2.1, sep1672 _ bd384.1 bd384.2.1,
      sep1672 _ bd344.1 bd344.2.1, sep1672 _ bd352.1 bd352.2.1, sep1672 _ bd360.1 bd360.2.1, sep1672 _ bd320.1 bd320.2.1, rd1672,
      sep1488 _ bd512.1 bd512.2.1, sep1488 _ bd520.1 bd520.2.1, sep1488 _ bd528.1 bd528.2.1, sep1488 _ bd504.1 bd504.2.1, sep1488 _ bd496.1 bd496.2.1,
      sep1488 _ bd488.1 bd488.2.1, sep1488 _ bd480.1 bd480.2.1, sep1488 _ bd472.1 bd472.2.1, sep1488 _ bd464.1 bd464.2.1, sep1488 _ bd440.1 bd440.2.1,
      sep1488 _ bd448.1 bd448.2.1, sep1488 _ bd456.1 bd456.2.1, sep1488 _ bd432.1 bd432.2.1, sep1488 _ bd424.1 bd424.2.1, sep1488 _ bd416.1 bd416.2.1,
      sep1488 _ bd408.1 bd408.2.1, sep1488 _ bd400.1 bd400.2.1, sep1488 _ bd392.1 bd392.2.1, sep1488 _ bd368.1 bd368.2.1, sep1488 _ bd376.1 bd376.2.1,
      sep1488 _ bd384.1 bd384.2.1, sep1488 _ bd344.1 bd344.2.1, sep1488 _ bd352.1 bd352.2.1, sep1488 _ bd360.1 bd360.2.1, sep1488 _ bd320.1 bd320.2.1,
      rd1488, sep1496 _ bd512.1 bd512.2.1, sep1496 _ bd520.1 bd520.2.1, sep1496 _ bd528.1 bd528.2.1, sep1496 _ bd504.1 bd504.2.1,
      sep1496 _ bd496.1 bd496.2.1, sep1496 _ bd488.1 bd488.2.1, sep1496 _ bd480.1 bd480.2.1, sep1496 _ bd472.1 bd472.2.1, sep1496 _ bd464.1 bd464.2.1,
      sep1496 _ bd440.1 bd440.2.1, sep1496 _ bd448.1 bd448.2.1, sep1496 _ bd456.1 bd456.2.1, sep1496 _ bd432.1 bd432.2.1, sep1496 _ bd424.1 bd424.2.1,
      sep1496 _ bd416.1 bd416.2.1, sep1496 _ bd408.1 bd408.2.1, sep1496 _ bd400.1 bd400.2.1, sep1496 _ bd392.1 bd392.2.1, sep1496 _ bd368.1 bd368.2.1,
      sep1496 _ bd376.1 bd376.2.1, sep1496 _ bd384.1 bd384.2.1, sep1496 _ bd344.1 bd344.2.1, sep1496 _ bd352.1 bd352.2.1, sep1496 _ bd360.1 bd360.2.1,
      sep1496 _ bd320.1 bd320.2.1, rd1496, wr320, wr360, wr352,
      wr344, sep1504 _ bd512.1 bd512.2.1, sep1504 _ bd520.1 bd520.2.1, sep1504 _ bd528.1 bd528.2.1, sep1504 _ bd504.1 bd504.2.1,
      sep1504 _ bd496.1 bd496.2.1, sep1504 _ bd488.1 bd488.2.1, sep1504 _ bd480.1 bd480.2.1, sep1504 _ bd472.1 bd472.2.1, sep1504 _ bd464.1 bd464.2.1,
      sep1504 _ bd440.1 bd440.2.1, sep1504 _ bd448.1 bd448.2.1, sep1504 _ bd456.1 bd456.2.1, sep1504 _ bd432.1 bd432.2.1, sep1504 _ bd424.1 bd424.2.1,
      sep1504 _ bd416.1 bd416.2.1, sep1504 _ bd408.1 bd408.2.1, sep1504 _ bd400.1 bd400.2.1, sep1504 _ bd392.1 bd392.2.1, sep1504 _ bd368.1 bd368.2.1,
      sep1504 _ bd376.1 bd376.2.1, sep1504 _ bd384.1 bd384.2.1, rd1504, sep1320 _ bd512.1 bd512.2.1, sep1320 _ bd520.1 bd520.2.1,
      sep1320 _ bd528.1 bd528.2.1, sep1320 _ bd504.1 bd504.2.1, sep1320 _ bd496.1 bd496.2.1, sep1320 _ bd488.1 bd488.2.1, sep1320 _ bd480.1 bd480.2.1,
      sep1320 _ bd472.1 bd472.2.1, sep1320 _ bd464.1 bd464.2.1, sep1320 _ bd440.1 bd440.2.1, sep1320 _ bd448.1 bd448.2.1, sep1320 _ bd456.1 bd456.2.1,
      sep1320 _ bd432.1 bd432.2.1, sep1320 _ bd424.1 bd424.2.1, sep1320 _ bd416.1 bd416.2.1, sep1320 _ bd408.1 bd408.2.1, sep1320 _ bd400.1 bd400.2.1,
      sep1320 _ bd392.1 bd392.2.1, sep1320 _ bd368.1 bd368.2.1, sep1320 _ bd376.1 bd376.2.1, sep1320 _ bd384.1 bd384.2.1, rd1320,
      sep1328 _ bd512.1 bd512.2.1, sep1328 _ bd520.1 bd520.2.1, sep1328 _ bd528.1 bd528.2.1, sep1328 _ bd504.1 bd504.2.1, sep1328 _ bd496.1 bd496.2.1,
      sep1328 _ bd488.1 bd488.2.1, sep1328 _ bd480.1 bd480.2.1, sep1328 _ bd472.1 bd472.2.1, sep1328 _ bd464.1 bd464.2.1, sep1328 _ bd440.1 bd440.2.1,
      sep1328 _ bd448.1 bd448.2.1, sep1328 _ bd456.1 bd456.2.1, sep1328 _ bd432.1 bd432.2.1, sep1328 _ bd424.1 bd424.2.1, sep1328 _ bd416.1 bd416.2.1,
      sep1328 _ bd408.1 bd408.2.1, sep1328 _ bd400.1 bd400.2.1, sep1328 _ bd392.1 bd392.2.1, sep1328 _ bd368.1 bd368.2.1, sep1328 _ bd376.1 bd376.2.1,
      sep1328 _ bd384.1 bd384.2.1, rd1328, sep1336 _ bd512.1 bd512.2.1, sep1336 _ bd520.1 bd520.2.1, sep1336 _ bd528.1 bd528.2.1,
      sep1336 _ bd504.1 bd504.2.1, sep1336 _ bd496.1 bd496.2.1, sep1336 _ bd488.1 bd488.2.1, sep1336 _ bd480.1 bd480.2.1, sep1336 _ bd472.1 bd472.2.1,
      sep1336 _ bd464.1 bd464.2.1, sep1336 _ bd440.1 bd440.2.1, sep1336 _ bd448.1 bd448.2.1, sep1336 _ bd456.1 bd456.2.1, sep1336 _ bd432.1 bd432.2.1,
      sep1336 _ bd424.1 bd424.2.1, sep1336 _ bd416.1 bd416.2.1, sep1336 _ bd408.1 bd408.2.1, sep1336 _ bd400.1 bd400.2.1, sep1336 _ bd392.1 bd392.2.1,
      sep1336 _ bd368.1 bd368.2.1, sep1336 _ bd376.1 bd376.2.1, sep1336 _ bd384.1 bd384.2.1, rd1336, wr384,
      wr376, wr368, wr392, sep1152 _ bd512.1 bd512.2.1, sep1152 _ bd520.1 bd520.2.1,
      sep1152 _ bd528.1 bd528.2.1, sep1152 _ bd504.1 bd504.2.1, sep1152 _ bd496.1 bd496.2.1, sep1152 _ bd488.1 bd488.2.1, sep1152 _ bd480.1 bd480.2.1,
      sep1152 _ bd472.1 bd472.2.1, sep1152 _ bd464.1 bd464.2.1, sep1152 _ bd440.1 bd440.2.1, sep1152 _ bd448.1 bd448.2.1, sep1152 _ bd456.1 bd456.2.1,
      sep1152 _ bd432.1 bd432.2.1, sep1152 _ bd424.1 bd424.2.1, sep1152 _ bd416.1 bd416.2.1, sep1152 _ bd408.1 bd408.2.1, sep1152 _ bd400.1 bd400.2.1,
      rd1152, sep1160 _ bd512.1 bd512.2.1, sep1160 _ bd520.1 bd520.2.1, sep1160 _ bd528.1 bd528.2.1, sep1160 _ bd504.1 bd504.2.1,
      sep1160 _ bd496.1 bd496.2.1, sep1160 _ bd488.1 bd488.2.1, sep1160 _ bd480.1 bd480.2.1, sep1160 _ bd472.1 bd472.2.1, sep1160 _ bd464.1 bd464.2.1,
      sep1160 _ bd440.1 bd440.2.1, sep1160 _ bd448.1 bd448.2.1, sep1160 _ bd456.1 bd456.2.1, sep1160 _ bd432.1 bd432.2.1, sep1160 _ bd424.1 bd424.2.1,
      sep1160 _ bd416.1 bd416.2.1, sep1160 _ bd408.1 bd408.2.1, sep1160 _ bd400.1 bd400.2.1, rd1160, sep1168 _ bd512.1 bd512.2.1,
      sep1168 _ bd520.1 bd520.2.1, sep1168 _ bd528.1 bd528.2.1, sep1168 _ bd504.1 bd504.2.1, sep1168 _ bd496.1 bd496.2.1, sep1168 _ bd488.1 bd488.2.1,
      sep1168 _ bd480.1 bd480.2.1, sep1168 _ bd472.1 bd472.2.1, sep1168 _ bd464.1 bd464.2.1, sep1168 _ bd440.1 bd440.2.1, sep1168 _ bd448.1 bd448.2.1,
      sep1168 _ bd456.1 bd456.2.1, sep1168 _ bd432.1 bd432.2.1, sep1168 _ bd424.1 bd424.2.1, sep1168 _ bd416.1 bd416.2.1, sep1168 _ bd408.1 bd408.2.1,
      sep1168 _ bd400.1 bd400.2.1, rd1168, sep1000 _ bd512.1 bd512.2.1, sep1000 _ bd520.1 bd520.2.1, sep1000 _ bd528.1 bd528.2.1,
      sep1000 _ bd504.1 bd504.2.1, sep1000 _ bd496.1 bd496.2.1, sep1000 _ bd488.1 bd488.2.1, sep1000 _ bd480.1 bd480.2.1, sep1000 _ bd472.1 bd472.2.1,
      sep1000 _ bd464.1 bd464.2.1, sep1000 _ bd440.1 bd440.2.1, sep1000 _ bd448.1 bd448.2.1, sep1000 _ bd456.1 bd456.2.1, sep1000 _ bd432.1 bd432.2.1,
      sep1000 _ bd424.1 bd424.2.1, sep1000 _ bd416.1 bd416.2.1, sep1000 _ bd408.1 bd408.2.1, sep1000 _ bd400.1 bd400.2.1, rd1000,
      wr400, wr408, wr416, wr424, sep992 _ bd512.1 bd512.2.1,
      sep992 _ bd520.1 bd520.2.1, sep992 _ bd528.1 bd528.2.1, sep992 _ bd504.1 bd504.2.1, sep992 _ bd496.1 bd496.2.1, sep992 _ bd488.1 bd488.2.1,
      sep992 _ bd480.1 bd480.2.1, sep992 _ bd472.1 bd472.2.1, sep992 _ bd464.1 bd464.2.1, sep992 _ bd440.1 bd440.2.1, sep992 _ bd448.1 bd448.2.1,
      sep992 _ bd456.1 bd456.2.1, sep992 _ bd432.1 bd432.2.1, rd992, sep984 _ bd512.1 bd512.2.1, sep984 _ bd520.1 bd520.2.1,
      sep984 _ bd528.1 bd528.2.1, sep984 _ bd504.1 bd504.2.1, sep984 _ bd496.1 bd496.2.1, sep984 _ bd488.1 bd488.2.1, sep984 _ bd480.1 bd480.2.1,
      sep984 _ bd472.1 bd472.2.1, sep984 _ bd464.1 bd464.2.1, sep984 _ bd440.1 bd440.2.1, sep984 _ bd448.1 bd448.2.1, sep984 _ bd456.1 bd456.2.1,
      sep984 _ bd432.1 bd432.2.1, rd984, sep832 _ bd512.1 bd512.2.1, sep832 _ bd520.1 bd520.2.1, sep832 _ bd528.1 bd528.2.1,
      sep832 _ bd504.1 bd504.2.1, sep832 _ bd496.1 bd496.2.1, sep832 _ bd488.1 bd488.2.1, sep832 _ bd480.1 bd480.2.1, sep832 _ bd472.1 bd472.2.1,
      sep832 _ bd464.1 bd464.2.1, sep832 _ bd440.1 bd440.2.1, sep832 _ bd448.1 bd448.2.1, sep832 _ bd456.1 bd456.2.1, sep832 _ bd432.1 bd432.2.1,
      rd832, sep824 _ bd512.1 bd512.2.1, sep824 _ bd520.1 bd520.2.1, sep824 _ bd528.1 bd528.2.1, sep824 _ bd504.1 bd504.2.1,
      sep824 _ bd496.1 bd496.2.1, sep824 _ bd488.1 bd488.2.1, sep824 _ bd480.1 bd480.2.1, sep824 _ bd472.1 bd472.2.1, sep824 _ bd464.1 bd464.2.1,
      sep824 _ bd440.1 bd440.2.1, sep824 _ bd448.1 bd448.2.1, sep824 _ bd456.1 bd456.2.1, sep824 _ bd432.1 bd432.2.1, rd824,
      wr432, wr456, wr448, wr440, sep816 _ bd512.1 bd512.2.1,
      sep816 _ bd520.1 bd520.2.1, sep816 _ bd528.1 bd528.2.1, sep816 _ bd504.1 bd504.2.1, sep816 _ bd496.1 bd496.2.1, sep816 _ bd488.1 bd488.2.1,
      sep816 _ bd480.1 bd480.2.1, sep816 _ bd472.1 bd472.2.1, sep816 _ bd464.1 bd464.2.1, rd816, sep648 _ bd512.1 bd512.2.1,
      sep648 _ bd520.1 bd520.2.1, sep648 _ bd528.1 bd528.2.1, sep648 _ bd504.1 bd504.2.1, sep648 _ bd496.1 bd496.2.1, sep648 _ bd488.1 bd488.2.1,
      sep648 _ bd480.1 bd480.2.1, sep648 _ bd472.1 bd472.2.1, sep648 _ bd464.1 bd464.2.1, rd648, sep656 _ bd512.1 bd512.2.1,
      sep656 _ bd520.1 bd520.2.1, sep656 _ bd528.1 bd528.2.1, sep656 _ bd504.1 bd504.2.1, sep656 _ bd496.1 bd496.2.1, sep656 _ bd488.1 bd488.2.1,
      sep656 _ bd480.1 bd480.2.1, sep656 _ bd472.1 bd472.2.1, sep656 _ bd464.1 bd464.2.1, rd656, sep664 _ bd512.1 bd512.2.1,
      sep664 _ bd520.1 bd520.2.1, sep664 _ bd528.1 bd528.2.1, sep664 _ bd504.1 bd504.2.1, sep664 _ bd496.1 bd496.2.1, sep664 _ bd488.1 bd488.2.1,
      sep664 _ bd480.1 bd480.2.1, sep664 _ bd472.1 bd472.2.1, sep664 _ bd464.1 bd464.2.1, rd664, wr464,
      wr472, wr480, wr488, sep496 _ bd512.1 bd512.2.1, sep496 _ bd520.1 bd520.2.1,
      sep496 _ bd528.1 bd528.2.1, sep496 _ bd504.1 bd504.2.1, sep496 _ bd496.1 bd496.2.1, rd496, sep488 _ bd512.1 bd512.2.1,
      sep488 _ bd520.1 bd520.2.1, sep488 _ bd528.1 bd528.2.1, sep488 _ bd504.1 bd504.2.1, sep488 _ bd496.1 bd496.2.1, rd488,
      sep480 _ bd512.1 bd512.2.1, sep480 _ bd520.1 bd520.2.1, sep480 _ bd528.1 bd528.2.1, sep480 _ bd504.1 bd504.2.1, sep480 _ bd496.1 bd496.2.1,
      rd480, sep328 _ bd512.1 bd512.2.1, sep328 _ bd520.1 bd520.2.1, sep328 _ bd528.1 bd528.2.1, sep328 _ bd504.1 bd504.2.1,
      sep328 _ bd496.1 bd496.2.1, rd328, wr496, wr504, wr528,
      wr520, sep320 _ bd512.1 bd512.2.1, rd320, sep312 _ bd512.1 bd512.2.1, rd312,
      sep144 _ bd512.1 bd512.2.1, rd144, sep152 _ bd512.1 bd512.2.1, rd152, wr512⟩
  have ha : Steps signImage s 115 115 a := symRun_sound cacheEndsRun cacheEnds_at s h.pc ob
  have hu : Steps signImage a 6 6 u := symRun_sound openLoopRun openLoop_at a rfl (by trivial)
  have mem (q : Word) : u.getMem q = movedEnds s fp base q endpointMoves := by
    change a.getMem q = _
    simp only [a,Result.toState,SymState.toState_getMem,cacheEndsRun.res,memEval,Addr.eval,E.eval,BinOp.eval,h.frame,hb,first,
      endpointMoves,movedEnds,List.foldr_cons,List.foldr_nil,add_assoc,
      show 2016#64+160#64=2176#64 from rfl,
      show 2016#64+152#64=2168#64 from rfl,
      show 2016#64+144#64=2160#64 from rfl,
      show 2047#64+297#64=2344#64 from rfl,
      show 2047#64+289#64=2336#64 from rfl,
      show 2047#64+281#64=2328#64 from rfl,
      show 2047#64+465#64=2512#64 from rfl,
      show 2047#64+457#64=2504#64 from rfl,
      show 2047#64+449#64=2496#64 from rfl,
      show 2047#64+633#64=2680#64 from rfl,
      show 2047#64+625#64=2672#64 from rfl,
      show 2047#64+617#64=2664#64 from rfl,
      show 2047#64+801#64=2848#64 from rfl,
      show 2047#64+793#64=2840#64 from rfl,
      show 2047#64+785#64=2832#64 from rfl,
      show 2047#64+969#64=3016#64 from rfl,
      show 2047#64+961#64=3008#64 from rfl,
      show 2047#64+953#64=3000#64 from rfl,
      show 2047#64+1137#64=3184#64 from rfl,
      show 2047#64+1129#64=3176#64 from rfl,
      show 2047#64+1121#64=3168#64 from rfl]
    rfl
  refine ⟨u,ha.trans hu,rfl,⟨h.frame,h.sp,h.leaf,h.start,h.chain,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro j hj
    have q (d : ℕ) (hd : d<3) :
        u.getMem (endAddr (endsBase fp) j+BitVec.ofNat 64 (8*d)) =
        s.getMem (Init.cpAddr (HT.leaf p 3) j 6+BitVec.ofNat 64 (8*d)) := by
      rw [end_limb hj hd,mem,moved_ends_value s fp base endpointMoves _ _ room (endpoint_move hj hd)
        endpoints_unique (fun a ha => (endpoints_bounded a ha).2),end_source]
    have q0 := q 0 (by decide)
    rw [show BitVec.ofNat 64 (8*0) = (0:Word) from rfl,add_zero,add_zero] at q0
    rw [NodeAt,q0,q 1 (by decide),q 2 (by decide),endpoint_get p prec hj]
    obtain ⟨_,eq,v⟩ := prec.sparse (HT.leaf p 3) hi j (by omega)
    have endValue := v 6 (by decide)
    rw [← eq] at endValue
    exact endValue
  · intro q hq
    have t : RegsPreserved [.x0,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x20,.x21,.x22,.x23] s a :=
      SymState.regsPreserved rfl _ _
    have z : RegsPreserved [.x20,.x21,.x22,.x23] a u := SymState.regsPreserved rfl _ _
    have n : q∉([.x0,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x20,.x21,.x22,.x23] : List Reg) ∧
        q∉([.x20,.x21,.x22,.x23] : List Reg) := by cases q <;> first | contradiction | decide
    exact (z q n.2).trans (t q n.1)
  · intro q hq
    rw [mem]
    apply moved_ends_other
    intro k hk
    obtain ⟨a,b⟩ := endpoints_bounded k hk
    rw [ne_eq,BitVec.toNat_eq,slot_nat room.toRoom (by omega)]
    omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1150000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

def cutRange (j : ℕ) (q : Word) : Prop := q.toNat < 1890368 ∨ 1890368+24*j ≤ q.toNat

def OpenKeep (fp : Word) (j : ℕ) (s u : MachineState) : Prop :=
  ∀ q, WalkQuiet fp q → cutRange j q → u.getMem q = s.getMem q

theorem moveNode {s u : MachineState} {p : Word} {x : Node}
    (he : ∀ q, q=p ∨ q=p+8#64 ∨ q=p+16#64 → u.getMem q = s.getMem q) (h : NodeAt s p x) :
    NodeAt u p x := by
  rw [NodeAt,he _ (.inl rfl),he _ (.inr (.inl rfl)),he _ (.inr (.inr rfl))]
  exact h

theorem outside_cut {q : Word} {j : ℕ} (hj : j < 22)
    (h : q.toNat < 1890368+24*j ∨ 1890368+24*(j+1) ≤ q.toNat) :
    untouched q (cutSlot j) := by
  obtain ⟨p0,p1,p2⟩ := cut_slot_limbs hj
  refine ⟨?_,?_,?_⟩ <;> rw [ne_eq,BitVec.toNat_eq] <;> omega

structure CutState (s u : MachineState) (fp : Word) (p : Pos) (j : ℕ) (cuts : List Node) : Prop where
  pc : u.pc = if j=22 then 0x62b8 else 0x6238
  cursor : Cursor u fp p j
  seen : ∀ k < j, NodeAt u (cutSlot k) (cuts.getD k 0)
  regs : keepCallee s u
  mem : OpenKeep fp j s u

theorem cut_initial {s : MachineState} {fp : Word} {p : Pos} (pc : s.pc = 0x6238) (h : Cursor s fp p 0) :
    CutState s s fp p 0 [] := ⟨pc,h,fun _ impossible => (Nat.not_lt_zero _ impossible).elim,fun _ _ => rfl,
      fun _ _ _ => rfl⟩

theorem cut_state_step {s u v : MachineState} {fp : Word} {p : Pos} {j : ℕ} {xs : List Node} {x : Node}
    (room : Room fp) (hj : j < 22) (len : xs.length = j) (h : CutState s u fp p j xs)
    (ran : CutProduced u v fp p j x) : CutState s v fp p (j+1) (xs++[x]) := by
  have low := room.heapLow
  refine ⟨ran.pc,ran.cursor,?_,fun rr hr => (ran.regs rr hr).trans (h.regs rr hr),?_⟩
  · intro k hk
    by_cases e : k=j
    · subst k
      have add : (xs++[x]).getD xs.length 0 = x := by simpa only [Nat.add_zero,show [x].getD 0 0 = x from rfl] using LeafBuild.append_at xs [x] 0 0
      rw [len] at add
      simpa only [add] using ran.data
    · have before : k < j := by omega
      have known : (xs++[x]).getD k 0 = xs.getD k 0 := by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : k < xs.length)]
      rw [known]
      apply moveNode _ (h.seen k before)
      intro q hq
      obtain ⟨a,b,c⟩ := cut_slot_limbs (by omega : k<22)
      have n : q.toNat < 1890368+24*j := by rcases hq with e|e|e <;> rw [e] <;> omega
      exact ran.mem q (.inl (by omega)) (outside_cut hj (.inl n))
  · intro q hq hr
    unfold cutRange at hr
    have outside : q.toNat < 1890368+24*j ∨ 1890368+24*(j+1) ≤ q.toNat := by omega
    exact (ran.mem q hq (outside_cut hj outside)).trans (h.mem q hq (by unfold cutRange;omega))

theorem kept_prec {s u : MachineState} {seed : Seed} {t : Top} {fp : Word} {j : ℕ} (room : Room fp)
    (hj : j ≤ 22) (prec : Init.Precomputed seed t s) (h : OpenKeep fp j s u) : Init.Precomputed seed t u := by
  have low := room.heapLow
  have high := room.high
  refine prec.keep (fun q _ range => h q (by unfold WalkQuiet;omega) (by unfold cutRange;omega))

theorem kept_digits {s u : MachineState} {ds : List ℕ} {fp : Word} {j : ℕ} (room : Room fp)
    (bound : j ≤ 22) (old : LowerLeaf.Digits s 3 ds) (h : OpenKeep fp j s u) : LowerLeaf.Digits u 3 ds := by
  have low := room.heapLow
  have high := room.high
  refine ⟨old.size,old.bound,?_,?_⟩
  · intro k hk
    have small : k < 22 := hk
    have e := digit_slot_nat small.le
    exact (h (LowerLeaf.digitsAt k) (.inl (by omega)) (.inl (by omega))).trans (old.data k hk)
  · have loc : (BitVec.ofNat 64 (8*3)+16773560#64).toNat = 16773584 := rfl
    exact (h (BitVec.ofNat 64 (8*3)+16773560#64) (.inr (by omega)) (.inr (by omega))).trans old.offset

theorem kept_meta {s u : MachineState} {p : Pos} {fp : Word} {j : ℕ} (room : Room fp)
    (hj : j ≤ 22) (old : Chains.Meta .signer s p 3) (h : OpenKeep fp j s u) : Chains.Meta .signer u p 3 := by
  have low := room.heapLow
  have high := room.high
  have len : u.getMem (BitVec.ofNat 64 (8*3)+Chains.lenBase .signer) = s.getMem (BitVec.ofNat 64 (8*3)+Chains.lenBase .signer) :=
    h _ (.inr (by change fp.toNat-528 ≤ 16773328;omega)) (.inr (by change 1890368+24*j ≤ 16773328;omega))
  have width : u.getMem (BitVec.ofNat 64 (8*3)+Chains.widthBase .signer) = s.getMem (BitVec.ofNat 64 (8*3)+Chains.widthBase .signer) :=
    h _ (.inr (by change fp.toNat-528 ≤ 16773488;omega)) (.inr (by change 1890368+24*j ≤ 16773488;omega))
  have tree : u.getMem (BitVec.ofNat 64 (8*3)+Chains.trBase .signer) = s.getMem (BitVec.ofNat 64 (8*3)+Chains.trBase .signer) :=
    h _ (.inl (by change 364552 < fp.toNat-848;omega)) (.inl (by decide))
  exact ⟨len.trans old.len,width.trans old.width,(congrArg BitVec.toNat tree).trans old.tree⟩

theorem kept_ends {s u : MachineState} {fp : Word} {j : ℕ} {es : List Node} (room : Room fp)
    (hj : j ≤ 22) (old : Ends s fp es) (h : OpenKeep fp j s u) : Ends u fp es := by
  intro k hk
  have low := room.heapLow
  have keep (d : ℕ) (hd : d < 3) :
      u.getMem (endAddr (endsBase fp) k+BitVec.ofNat 64 (8*d)) =
        s.getMem (endAddr (endsBase fp) k+BitVec.ofNat 64 (8*d)) := by
    rw [end_limb hk hd]
    have addr := slot_nat room.toRoom (d:=528-24*k-8*d) (by omega)
    exact h _ (.inr (by omega)) (.inr (by omega))
  have zero := keep 0 (by decide)
  rw [show BitVec.ofNat 64 (8*0)=(0:Word) from rfl,add_zero] at zero
  rw [NodeAt,zero,keep 1 (by decide),keep 2 (by decide)]
  exact old k hk

theorem cut_table {s : MachineState} {fp : Word} {seed : Seed} {t : Top} {p : Pos} {ds : List ℕ}
    (room : Room fp) (pc : s.pc = 0x6238) (c : Cursor s fp p 0) (prec : Init.Precomputed seed t s)
    (digits : LowerLeaf.Digits s 3 ds) (tabView : Chains.Meta .signer s p 3) (es : Ends s fp (endpointList t p)) :
    Within signImage s (S2795.Scheme.seqM (topCut t p ds) 22 0) (22*1685)
      (fun u xs => xs.length = 22 ∧ CutState s u fp p 22 xs) := by
  refine Within.series (d:=1685) (fun j xs u => CutState s u fp p j xs) ?_ (cut_initial pc c)
  intro j xs u hj len h
  exact (cut_run room hj (h.pc.trans (if_neg (by omega))) h.cursor
    (kept_prec room (by omega) prec h.mem) (kept_digits room (by omega) digits h.mem) (kept_meta room (by omega) tabView h.mem)
    (kept_ends room (by omega) es h.mem)).weaken le_rfl (fun _ _ step => cut_state_step room hj len h step)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

structure Prepared (s u : MachineState) (fp : Word) (seed : Seed) (t : Top) (p : Pos) (ds : List ℕ) : Prop where
  pc : u.pc = 0x6238
  cursor : Cursor u fp p 0
  endpoints : Ends u fp (endpointList t p)
  saved : Saved s u fp
  callee : keepCallee s u
  prec : Init.Precomputed seed t u
  digits : LowerLeaf.Digits u 3 ds
  table : Chains.Meta .signer u p 3
  sibling : Init.nodeAt u siblingSlot (t.leaves.getD (HT.leaf p 3 ^^^ 1) default).node
  path : ∀ j < (topPath p 3 t.pair).1.length, Init.nodeAt u (pathSlot j) ((topPath p 3 t.pair).1.getD j 0)
  salt : (u.getMem saltSlot).toNat = (topPath p 3 t.pair).2
  mem : ∀ q, Stable fp q → (q.toNat < 12712240 ∨ 12712368 ≤ q.toNat) →
    q ≠ saltSlot → u.getMem q = s.getMem q

theorem prepare {s : MachineState} {fp : Word} {seed : Seed} {t : Top} {p : Pos} {ds : List ℕ}
    (h : Input s fp seed t p ds) :
    ∃ u, Steps signImage s 188 194 u ∧ Prepared s u fp seed t p ds := by
  let i := HT.leaf p 3
  have hi : i<412 := leaf_lt p
  have high := h.room.high
  have far := h.room.heapLow
  obtain ⟨u,hu,a⟩ := push h.room h.pc h.sp
  have idx : u.getMem leafIndex = BitVec.ofNat 64 i := (a.mem _ (.inl (by change 362040 < _;omega))).trans h.index
  obtain ⟨v,hv,b⟩ := trail_head a.pc a.frame a.sp idx
  obtain ⟨z,zsem,zmem⟩ := h.path i hi
  have savedPath : Init.Saved u i z := by
    refine ⟨?_,?_⟩
    · intro j hj
      obtain ⟨lo,mid⟩ := Init.slot_nat hi hj
      have cap := (Init.height_bd i).2
      rw [Init.nodeAt,a.mem _ (.inl (by omega)),a.mem _ (.inl (by omega))]
      exact zmem.path j hj
    · have off := Init.off_nat hi
      rw [a.mem _ (.inl (by omega))]
      exact zmem.offset
  obtain ⟨w,hw,c⟩ := trail_copy b savedPath
  have keepTrail (q : Word) (hg : q.toNat < fp.toNat-72 ∨ fp.toNat ≤ q.toNat)
      (hpath : q.toNat < 12712240 ∨ 12712368 ≤ q.toNat) (hsalt : q ≠ saltSlot) : w.getMem q = s.getMem q :=
    (c.mem q hpath hsalt).trans ((congrFun b.mem q).trans (a.mem q hg))
  have trailPrec : Init.Precomputed seed t w := by
    apply h.prec.keep
    intro q _ e
    exact keepTrail q (by omega) (by omega) (by rw [ne_eq,BitVec.toNat_eq];change q.toNat ≠ 12712408;omega)
  obtain ⟨y,hy,d⟩ := cached_ends h.room c trailPrec
  have keep (q : Word) (hg : Stable fp q) (hpath : q.toNat < 12712240 ∨ 12712368 ≤ q.toNat)
      (hsalt : q ≠ saltSlot) : y.getMem q = s.getMem q :=
    (d.mem q (by unfold Stable at hg;omega)).trans (keepTrail q (by unfold Stable at hg;omega) hpath hsalt)
  have callee : keepCallee s y := fun q hq => (d.keep q hq).trans ((c.keep q hq).trans ((b.keep q hq).trans (a.keep q hq)))
  refine ⟨y,((hu.trans hv).trans hw).trans hy,d.pc,d.cursor,d.ends,?_,callee,?_,?_,?_,?_,?_,?_,keep⟩
  · intro r hr
    have bound : 8 ≤ savedAt r ∧ savedAt r ≤ 72 := by cases r <;> first | contradiction | decide
    have n := slot_nat h.room.toRoom (d:=savedAt r) (by omega)
    have m : y.getMem (back fp (savedAt r)) = u.getMem (back fp (savedAt r)) :=
      (d.mem _ (.inr (by omega))).trans ((c.mem _ (.inr (by omega))
        (by rw [ne_eq,BitVec.toNat_eq,n];change _ ≠ 12712408;omega)).trans (congrFun b.mem _))
    exact m.trans (a.saved r hr)
  · apply trailPrec.keep
    intro q _ e
    exact d.mem q (by omega)
  · refine ⟨h.digits.size,h.digits.bound,?_,?_⟩
    · intro j hj
      have jm : j<22 := hj
      have ds := digit_slot_nat jm.le
      exact (keep _ (.inl (by omega)) (.inl (by omega))
        (by rw [ne_eq,BitVec.toNat_eq,ds];change _ ≠ 12712408;omega)).trans (h.digits.data j hj)
    · have loc : (BitVec.ofNat 64 (8*3)+16773560#64).toNat = 16773584 := rfl
      exact (keep _ (.inr (by omega)) (.inr (by omega)) (by rw [ne_eq,BitVec.toNat_eq,loc];decide)).trans h.digits.offset
  · have l : y.getMem (BitVec.ofNat 64 (8*3)+Chains.lenBase .signer) = s.getMem (BitVec.ofNat 64 (8*3)+Chains.lenBase .signer) :=
      keep _ (.inr (by change fp.toNat ≤ 16773328;omega)) (.inr (by decide)) (by decide)
    have w' : y.getMem (BitVec.ofNat 64 (8*3)+Chains.widthBase .signer) = s.getMem (BitVec.ofNat 64 (8*3)+Chains.widthBase .signer) :=
      keep _ (.inr (by change fp.toNat ≤ 16773488;omega)) (.inr (by decide)) (by decide)
    have tr : y.getMem (BitVec.ofNat 64 (8*3)+Chains.trBase .signer) = s.getMem (BitVec.ofNat 64 (8*3)+Chains.trBase .signer) :=
      keep _ (.inl (by change 364552 < _;omega)) (.inl (by decide)) (by decide)
    exact ⟨l.trans h.tables.len,w'.trans h.tables.width,(congrArg BitVec.toNat tr).trans h.tables.tree⟩
  · rw [Init.nodeAt,keep _ (.inl (by change 364512 < _;omega)) (.inl (by decide)) (by decide),
      keep _ (.inl (by change 364520 < _;omega)) (.inl (by decide)) (by decide)]
    exact h.sibling
  · intro j hj
    rw [zsem p rfl] at hj ⊢
    have cap : j < 8 := by
      simp only [List.length_map,List.length_range] at hj
      have := (Init.height_bd i).2
      omega
    have p0 : (pathSlot j).toNat = 12712240+16*j := by rw [pathSlot,BitVec.toNat_ofNat];omega
    have p1 : (pathSlot j+8#64).toNat = 12712240+16*j+8 := by rw [BitVec.toNat_add,p0,show (8#64).toNat=8 from rfl];omega
    rw [Init.nodeAt,d.mem _ (.inl (by omega)),d.mem _ (.inl (by omega))]
    exact c.path j hj
  · rw [zsem p rfl,d.mem _ (.inl (by change 12712408 < _;omega))]
    exact c.salt

def openTopCycles : ℕ := 194+22*1685+11

theorem open_top_cycles : openTopCycles = 37275 := by decide

theorem open_top {s : MachineState} {fp : Word} {seed : Seed} {t : Top} {p : Pos} {ds : List ℕ}
    (h : Input s fp seed t p ds) :
    Within signImage s (openTopM t p ds) openTopCycles (fun u out => Returned s u fp out) := by
  obtain ⟨v,hv,pre⟩ := prepare h
  have far := h.room.heapLow
  have high := h.room.high
  rw [open_program]
  refine (Within.prefix_steps hv ((cut_table h.room pre.pc pre.cursor pre.prec pre.digits pre.table pre.endpoints).suffix_steps
    (e:=11) (Q:=fun u xs => Returned s u fp (openResult t p xs)) ?_) (e:=194) (by decide) le_rfl).map
    (openResult t p) (fun _ _ x => x)
  intro u xs hx
  have done := hx.2
  have saved : Saved s u fp := by
    intro q hq
    have b : savedAt q ≤ 72 := by cases q <;> decide
    have n := slot_nat h.room.toRoom (d:=savedAt q) (by omega)
    exact (done.mem _ (.inr (by omega)) (.inr (by omega))).trans (pre.saved q hq)
  have callee : keepCallee s u := fun q hq => (done.regs q hq).trans (pre.callee q hq)
  obtain ⟨w,hw,ret,sp,regs,mem⟩ := pop h.room (done.pc.trans (if_pos rfl)) done.cursor.sp h.sp saved callee
  have move (q : Word) (hq : WalkQuiet fp q) (hr : cutRange 22 q) : w.getMem q = v.getMem q :=
    (congrFun mem q).trans (done.mem q hq hr)
  refine ⟨w,11,11,hw,le_rfl,le_rfl,ret,sp,regs,?_,?_,?_,?_,?_⟩
  · rw [Init.nodeAt,move _ (.inl (by change 364512 < _;omega)) (.inl (by decide)),
      move _ (.inl (by change 364520 < _;omega)) (.inl (by decide))]
    exact pre.sibling
  · intro j hj
    have n : (topPath p 3 t.pair).1.length ≤ 8 := by
      obtain ⟨z,e,_⟩ := h.path _ (leaf_lt p)
      rw [e p rfl,List.length_map,List.length_range]
      exact (Init.height_bd _).2
    have jm : j < 8 := by change j<(topPath p 3 t.pair).1.length at hj;omega
    have p0 : (pathSlot j).toNat = 12712240+16*j := by rw [pathSlot,BitVec.toNat_ofNat];omega
    have p1 : (pathSlot j+8#64).toNat = 12712240+16*j+8 := by rw [BitVec.toNat_add,p0,show (8#64).toNat=8 from rfl];omega
    rw [Init.nodeAt,move _ (.inl (by omega)) (.inr (by omega)),move _ (.inl (by omega)) (.inr (by omega))]
    exact pre.path j hj
  · rw [move _ (.inl (by change 12712408 < _;omega)) (.inr (by decide))]
    exact pre.salt
  · intro j hj
    exact moveNode (fun q _ => congrFun mem q) (done.seen j hj)
  · intro q hq
    obtain ⟨frame,paths,salt,cuts⟩ := hq
    have farQ : WalkQuiet fp q := by unfold Stable at frame;unfold WalkQuiet;omega
    exact (move q farQ cuts).trans (pre.mem q frame paths salt)

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop


namespace ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains
open KeyRoot (Within)
open LowerLeaf (slot_nat slot_add slot_access)
set_option maxRecDepth 24000
set_option maxHeartbeats 1350000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- 2 instructions, 2 ordinary cycles. -/
def attemptOpenCallCode : List (BitVec 32) := [
  0x00004097#32, 0xbc4080e7#32]

shrincs_block attemptOpenCallRun := symRun {noAlias := true} attemptOpenCallCode 0x2384#64 2

theorem attemptOpenCall_at : CodeAt signImage 0x2384#64 attemptOpenCallCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

def attemptOpenState (s : MachineState) := attemptOpenCallRun.res.toState s

theorem attempt_enter {s : MachineState} (pc : s.pc = 0x2384) :
    Steps signImage s 2 2 (attemptOpenState s) ∧ (attemptOpenState s).pc = 0x5f48 ∧
      (attemptOpenState s).getReg .x1 = 0x238c ∧ (attemptOpenState s).mem = s.mem :=
  ⟨symRun_sound attemptOpenCallRun attemptOpenCall_at s pc (by trivial),rfl,rfl,rfl⟩

theorem attempt_open {s : MachineState} {fp : Word} {seed : Seed} {t : Top} {p : Pos} {ds : List ℕ}
    (pc : s.pc = 0x2384) (h : Input (attemptOpenState s) fp seed t p ds) :
    Within signImage s (openTopM t p ds) (2+openTopCycles)
      (fun u x => u.pc = 0x238c ∧ Returned (attemptOpenState s) u fp x) := by
  obtain ⟨hcall,_,link,_⟩ := attempt_enter pc
  refine Within.prefix_steps hcall ((open_top h).weaken le_rfl ?_) (e:=2) le_rfl le_rfl
  intro u x p
  refine ⟨?_,p⟩
  rw [p.pc,link]
  rfl

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.OpenTop
