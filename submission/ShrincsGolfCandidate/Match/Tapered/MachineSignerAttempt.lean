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
          let hd : Header := (n.1,n.2,low (2^24) ctr)
          pure (.inr (encode (hd,packFts f,packHT p a b c o)))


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


theorem same_attempt (h : Hash) (seed : Seed) (t : Top) (n : Nonce) (d : Digest) :
    Same h (traceAttempt seed t n d) (attemptM seed t n d) := by
  unfold traceAttempt attemptM
  dsimp only
  refine Same.bind (.refl h _) ?_
  refine Same.bind (.refl h _) ?_
  refine Same.bind (.refl h _) ?_
  cases evalWithAnswerFn h (counterM ..) with
  | none => exact .refl _ _
  | some y =>
    obtain ⟨ctr,ds⟩ := y
    refine Same.bind (.refl h _) ?_
    refine Same.bind (same_tree h _ _ _ _ _ _) ?_
    cases evalWithAnswerFn h (traceTree ..) with
    | none => exact .refl _ _
    | some z =>
      obtain ⟨a,u⟩ := z
      refine Same.bind (.refl h _) ?_
      refine Same.bind (same_tree h _ _ _ _ _ _) ?_
      cases evalWithAnswerFn h (traceTree ..) with
      | none => exact .refl _ _
      | some w =>
        obtain ⟨b,v⟩ := w
        refine Same.bind (.refl h _) ?_
        refine Same.bind (same_tree h _ _ _ _ _ _) (.refl _ _)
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

def traceLoop (seed : Seed) (m : Answer) (t : Top) (r : Salt) :
    ℕ → ℕ → Tops → Pairs → OracleComp HashSpec (Option Sig)
  | 0, _, _, _ => pure none
  | f+1, left, a, b => do
    let n := trialNonce r (current (f+1))
    match chooseDigest t a b (← ask (msgBlock n m)) with
    | none => traceLoop seed m t r f left a b
    | some d =>
      match ← traceAttempt seed t n d with
      | .inr sig => pure (some sig)
      | .inl l =>
        if left = 0 then pure none
        else traceLoop seed m t r f (left-1) (new3 l d a) (new2 l d b)

def TraceSpec (R : Region) (seed : Seed) (t : Top) (m : Answer) (A : ℕ) : Prop :=
  ∀ (r : Salt) (i : Trial) (left : ℕ) (a : Tops) (b : Pairs) (d : Digest) (s : MachineState),
    left ≤ REJ_CAP → AttemptEntry R t m r i left a b d s →
    SimRun signImage s (traceAttempt seed t (trialNonce r i) d) A
      (fun u y fee => AttemptResult R t m r i left a b d u y ∧ fee.cycles ≤ A)
def traceFollow (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) (d : Digest) : ℕ ⊕ Sig → OracleComp HashSpec (Option Sig)
  | .inr y => pure (some y)
  | .inl l =>
    if left = 0 then pure none else
      traceLoop seed m t r f (left-1) (new3 l d a) (new2 l d b)

def traceDispatch (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) (x : Answer) : OracleComp HashSpec (Option Sig) :=
  match chooseDigest t a b x with
  | none => traceLoop seed m t r f left a b
  | some d => traceAttempt seed t (trialNonce r (current (f+1))) d >>= traceFollow seed t m r f left a b d

theorem traceDispatch_eq (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) :
    traceLoop seed m t r (f+1) left a b =
      ask (msgBlock (trialNonce r (current (f+1))) m) >>= traceDispatch seed t m r f left a b := by
  rw [traceLoop]
  apply congrArg (Bind.bind (ask (msgBlock (trialNonce r (current (f+1))) m)))
  funext x
  unfold traceDispatch
  cases chooseDigest t a b x with
  | none => rfl
  | some d =>
    apply congrArg (Bind.bind (traceAttempt seed t (trialNonce r (current (f+1))) d))
    funext y
    cases y <;> rfl

theorem same_loop (h : Hash) (seed : Seed) (t : Top) (m : Answer) (r : Salt) (f left : ℕ)
    (a : Tops) (b : Pairs) :
    Same h (traceLoop seed m t r f left a b) (signLoopM seed m t r f left a b) := by
  induction f generalizing left a b with
  | zero => rw [traceLoop,signLoopM];exact .refl _ _
  | succ f ih =>
    rw [traceDispatch_eq,dispatch_eq]
    refine Same.bind (.refl _ _) ?_
    unfold traceDispatch dispatch
    cases chooseDigest .. with
    | none => exact ih _ _ _
    | some d =>
      refine Same.bind (same_attempt h _ _ _ _) ?_
      cases evalWithAnswerFn h (traceAttempt ..) with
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
    traceLoop (skSeedOf sk) m t (low (2^SALT_BITS) x.toNat) (2^CAP_POW) REJ_CAP [] []

theorem same_sign (h : Hash) (sk : SecretKey) (m : Message) :
    Same h (makeTopM (skSeedOf sk) >>= traceTop sk m) (signIdeal sk m) := by
  rw [sign_program]
  refine Same.bind (.refl _ _) ?_
  cases evalWithAnswerFn h (makeTopM ..) with
  | none => exact .refl _ _
  | some t =>
    rw [traceTop,afterTop]
    exact Same.bind (.refl _ _) (same_loop h _ _ _ _ _ _ _ _)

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
def TraceFuel (R : Region) (seed : Seed) (t : Top) (m : Answer) (r : Salt) (A f : ℕ) : Prop :=
  ∀ (left : ℕ) (a : Tops) (b : Pairs) (s : MachineState), left ≤ REJ_CAP →
    Ready R t m r (2^26-f) left a b s →
    s.pc = (if f = 0 then 0x1758 else 0x12dc) →
    SimRun signImage s (traceLoop seed m t r f left a b) (limit A f left)
      (fun u out cost => Done u out ∧ cost.cycles ≤ limit A f left)

section
variable {R : Region} {seed : Seed} {t : Top} {m : Answer} {r : Salt}
  {A f left : ℕ} {a : Tops} {b : Pairs} {s v : MachineState} {d : Digest}

theorem trace_after (ih : TraceFuel R seed t m r A f) (hf : f+1 ≤ 2^26)
    (hi : (current (f+1)).val = 2^26-(f+1)) (hl : left ≤ REJ_CAP)
    (y : ℕ ⊕ Sig) (h : AttemptResult R t m r (current (f+1)) left a b d s y) :
    SimRun signImage s (traceFollow seed t m r f left a b d y) (tailLimit A f left)
      (fun u out cost => Done u out ∧ cost.cycles ≤ tailLimit A f left) := by
  cases y with
  | inr sig =>
    obtain ⟨u,su,hu⟩ := accept_steps s h.1 h.2.1 h.2.2.1 sig h.2.2.2
    rw [traceFollow]
    refine (SimRun.of_steps_val _ su).conseq (by unfold tailLimit;omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hu,by change 4 ≤ _;unfold tailLimit;omega⟩
  | inl l =>
    rw [traceFollow]
    cases left with
    | zero =>
      obtain ⟨u,su,hu⟩ := exhausted h
      rw [if_pos rfl]
      refine (SimRun.of_steps_val _ su).conseq (by unfold tailLimit;omega) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact ⟨hu,by change 7 ≤ _;unfold tailLimit;omega⟩
    | succ left =>
      rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
      obtain ⟨u,k,su,hk,pu,hu⟩ := restart h (by omega)
      have hj : (current (f+1)).val + 1 = 2^26-f := by omega
      rw [hj] at hu
      have pc : u.pc = (if f = 0 then 0x1758 else 0x12dc) := by
        rw [pu]; split_ifs <;> first | rfl | omega
      have aux := ih left _ _ u (by omega) hu pc
      refine (SimRun.steps_then su aux).conseq (by unfold limit tailLimit;omega) ?_
      rintro _ _ _ ⟨fee,⟨hd,hc⟩,_,rfl⟩ _
      exact ⟨hd,by simp only [ExecCost.add];unfold tailLimit;unfold limit at hc;omega⟩

theorem trace_tail (spec : TraceSpec R seed t m A) (ih : TraceFuel R seed t m r A f)
    (hf : f+1 ≤ 2^26) (hi : (current (f+1)).val = 2^26-(f+1)) (hl : left ≤ REJ_CAP)
    (h : Ready R t m r (2^26-(f+1)) left a b s)
    (x : Answer) (fee : ExecCost) (he : Decision s v t a b x fee) :
    SimRun signImage v (traceDispatch seed t m r f left a b x) (3 + limit A f left)
      (fun u out cost => Done u out ∧ cost.cycles ≤ 3 + limit A f left) := by
  unfold traceDispatch
  cases hd : chooseDigest t a b x with
  | none =>
    have hn : ¬ eligible t a b x := by rw [choose_spec,hd];simp
    have pv : v.pc = 0x12d0 := he.destination.elim (fun e => (hn e.2).elim) And.left
    have hv := h.keep he.regs he.mem (j := 2^26-(f+1)) (by rw [he.counter,h.loop.trial])
    obtain ⟨u,su,pu,hu⟩ := advance hv pv (by omega)
    rw [show 2^26-(f+1)+1 = 2^26-f by omega] at hu
    have pc : u.pc = (if f = 0 then 0x1758 else 0x12dc) := by
      rw [pu];split_ifs <;> first | rfl | omega
    refine (SimRun.steps_then su (ih left a b u hl hu pc)).conseq le_rfl ?_
    rintro _ _ _ ⟨fee,⟨ho,hc⟩,_,rfl⟩ _
    exact ⟨ho,Nat.add_le_add_left hc 3⟩
  | some d =>
    obtain ⟨u,k,c,su,hk,hc,hu⟩ := route_hit h he hd hi
    have call := spec r (current (f+1)) left a b d u hl hu
    have full := call.bind (ideal₂ := traceFollow seed t m r f left a b d)
      (m₂ := tailLimit A f left)
      (P₂ := fun _ _ _ w out cost => Done w out ∧ cost.cycles ≤ tailLimit A f left)
      (fun w y _ h _ => trace_after ih hf hi hl y h.1)
    have hbound : 2981 + (A + tailLimit A f left) = limit A f left := by
      unfold tailLimit limit
      rw [Nat.mul_succ (A + 3014) left]
      omega
    refine (SimRun.steps_then su full).conseq (by omega) ?_
    rintro _ _ _ ⟨_,⟨_,_,_,_,⟨_,ha⟩,_,⟨ho,hz⟩,_,rfl⟩,_,rfl⟩ _
    exact ⟨ho,by simp only [ExecCost.add];omega⟩

/-- All oracle answers, including arbitrary sequences of ineligible digests
and failed layers. Each consumed trial pays at most 258 cycles. A routed
attempt pays at most 2,981 cycles of setup and 33 of retry control flow. -/
theorem trace_loop (spec : TraceSpec R seed t m A) (r : Salt) (f : ℕ)
    (hf : f ≤ 2^26) : TraceFuel R seed t m r A f := by
  induction f with
  | zero =>
    intro left a b s _ h hp
    obtain ⟨u,su,hu⟩ := fail_steps s hp h.frame
    rw [traceLoop]
    refine (SimRun.of_steps_val _ su).conseq (by unfold limit;omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨hu,by change 1 ≤ _;unfold limit;omega⟩
  | succ f ih =>
    intro left a b s hl h hp
    have hi : (current (f+1)).val = 2^26-(f+1) := by
      change (2^26-(f+1)) % 2^26 = _
      exact Nat.mod_eq_of_lt (by omega)
    have scanOne := trial s r m (current (f+1)) t a b h.tables (hi.symm ▸ h.loop) hp
    rw [traceDispatch_eq]
    refine (scanOne.bind (m₂ := 3 + limit A f left)
      (P₂ := fun _ _ _ u out cost => Done u out ∧ cost.cycles ≤ 3 + limit A f left)
      (fun _ x fee he _ => trace_tail spec (ih (by omega)) hf hi hl h x fee he)).conseq
      (by unfold limit;omega) ?_
    rintro _ _ _ ⟨_,_,_,_,he,_,⟨ho,hc⟩,_,rfl⟩ _
    have := he.cycles
    exact ⟨ho,by simp only [ExecCost.add];unfold limit at *;omega⟩

end
theorem run_trace_top {Q : Top → MachineState → Prop} {R : Top → Region}
    {sk : SecretKey} {m : Message} {P A : ℕ} (init : InitSpec Q R sk m P)
    (att : ∀ t, TraceSpec (R t) (skSeedOf sk) t m A)
    (s : MachineState) (a : Option Top) (h : TopResult Q s a) :
    SimRun signImage s (traceTop sk m a) (P + 190 + scanLimit A)
      (fun u out c => Done u out ∧ c.cycles ≤ P + 190 + scanLimit A) := by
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
      (ideal₂ := fun x => traceLoop (skSeedOf sk) m t (low (2^SALT_BITS) x.toNat)
        (2^CAP_POW) REJ_CAP [] [])
      (m₂ := scanLimit A)
      (P₂ := fun _ _ _ u out fee => Done u out ∧ fee.cycles ≤ scanLimit A)
      (fun u x _ hh _ => trace_loop (att t) (low (2^SALT_BITS) x.toNat) (2^26)
        le_rfl REJ_CAP [] [] u le_rfl hh.2.1 hh.1)
    rw [traceTop]
    refine (SimRun.steps_then sv full).conseq (by omega) ?_
    rintro _ _ _ ⟨_,⟨_,_,_,_,⟨_,_,hsalt,_⟩,_,⟨ho,hz⟩,_,rfl⟩,_,rfl⟩ _
    exact ⟨ho,by simp only [ExecCost.add];omega⟩

/-- The cycle envelope includes one top-tree construction, one initialization,
the salt query, 2^26 trial opportunities and at most 26 signing attempts.
The final 42 cycles cover the outer setup, restore and entry/exit stubs. -/
theorem trace_body {Q : Top → MachineState → Prop} {R : Top → Region}
    {sk : SecretKey} {m : Message} {T P A : ℕ}
    (top : TopSpec Q sk m T) (init : InitSpec Q R sk m P)
    (att : ∀ t, TraceSpec (R t) (skSeedOf sk) t m A)
    (bound : T + P + 190 + scanLimit A + 42 < CYCLE_LIMIT) :
    Body .sign (sk,m) := by
  have full := SimRun.bind (ideal₂ := traceTop sk m) (m₂ := P + 190 + scanLimit A)
    (P₂ := fun _ _ _ u out fee => Done u out ∧ fee.cycles ≤ P + 190 + scanLimit A)
    top (fun s a _ h _ => run_trace_top init att s a h.1)
  refine ⟨makeTopM (skSeedOf sk) >>= traceTop sk m,?_,?_⟩
  case refine_2 =>
    intro h
    obtain ⟨ho,hb,hc⟩ := same_sign h sk m
    exact ⟨ho,hb,hc.ge⟩
  apply inner_to_body .sign (sk,m) _ (T + (P + 190 + scanLimit A))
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
          let hd : Header := (n.1,n.2,low (2^24) ctr)
          pure (.inr (encode (hd,packFts f,packHT p a b c o)))

def LowerSpec (seed : Seed) (t : Top) (m : Answer) (A : ℕ) :=
  ∀ {s w : MachineState} {r : Salt} {i : Trial} {left : ℕ} {a : Tops} {b : Pairs} {d : Digest}
    {o : Contest.Saved} {f : Signed} {j : ℕ} {ds : List ℕ},
    left ≤ ShrincsGolfCandidate.S2795.REJ_CAP → AttemptEntry (Init.region seed t) t m r i left a b d s →
    FirstHit s w d.1 o f j ds →
    Within signImage w (lowerM seed t d.1 (trialNonce r i) o f j ds) A
      (AttemptResult (Init.region seed t) t m r i left a b d)

theorem attempt_of_lower {A : ℕ} (hl : 18 ≤ A) (lower : LowerSpec seed t m A) :
    TraceSpec (Init.region seed t) seed t m (287867299+A) := by
  intro r i left a b d s cap entry
  let P := AttemptResult (Init.region seed t) t m r i left a b d
  let k (o : Contest.Saved) (f : Signed) : Option (ℕ × List ℕ) → OracleComp HashSpec (ℕ ⊕ Sig) :=
    fun y => match y with
    | none => pure (.inl 0)
    | some (ctr,ds) => lowerM seed t d.1 (trialNonce r i) o f ctr ds
  change Within signImage s (saveM seed d.1 0 >>= fun o =>
    ftsSignM ask d.route seed >>= fun f => counterM d.1 o.leaf.node f.roots >>= k o f)
    (287867299+A) P
  have c := state entry
  have eq : 287867299+A = 524422+(3+RingBuild.buildRingCycles+(149267221+A)) := by
    rw [RingBuild.build_ring_cycles];omega
  rw [eq]
  refine Within.bind (first_save entry) ?_
  intro u o ho
  refine Within.bind (RingBuild.attempt_ring ho.ring) ?_
  rintro v f ⟨pc,ret⟩
  have hr := after_ring c ho pc ret
  refine Within.bind (Counter.run_counter hr.setup) ?_
  intro w y hw
  cases y with
  | none => exact (no_hit entry hr hw).weaken hl (fun _ _ z => z)
  | some y =>
    obtain ⟨j,ds⟩ := y
    exact lower cap entry (first_hit hr hw)


theorem body_of_lower {sk : SecretKey} {msg : Message} {A : ℕ} (lo : 18 ≤ A)
    (hi : A ≤ 1667034289)
    (lower : ∀ t, LowerSpec (ShrincsGolfCandidate.S2795.skSeedOf sk) t msg A) :
    Body .sign (sk,msg) := by
  refine trace_body (AVL.TreeInit.Batch.native_batch_top sk msg)
    (Init.initialization sk msg) (fun t => attempt_of_lower lo (lower t)) ?_
  apply (CycleBudget.fits_iff _ _).mpr
  omega

end ShrincsGolfCandidate.Match.Tapered.Native.Signer.Attempt
