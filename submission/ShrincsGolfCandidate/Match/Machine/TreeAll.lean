import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.TreeAllRun

/-! # Lane T2: `ht_tree` (keygen and sign) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- `ht_tree` for the top tree: all its leaves and matched nodes. -/
theorem htTree_specC {image : Image} {E : TreeEnt} (hT : TreeAt image E) (hP : TreePro image E) (hX : TreeEpi image E) {cl : List Reg} (hcl : ∀ r ∈ cl, r ∈ TreeT.treeAll) (hx2c : Reg.x2 ∉ cl) (hMs : MsSpecC cl image E.ms_search) :
    HtTreeSpec3 image E.tree_in := by
  intro s seed l tree pre opn ds heap m tab hpc hgp hl3 htr hheap hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hpre hopn hds hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hpre : ∀ p, pre = some p → p.lf < htN l ∧ InMerkle p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s ADDR_COEF_B p.coefs := fun p hp =>
    let ⟨a, b, c, d⟩ := hpre p hp
    ⟨a, b, c, d.pos, d.len, fun x hx => lt_of_lt_of_le (d.lt x hx) (by norm_num [P_F, S2795.P_F]), d.mem, d.last⟩
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hHe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ optR none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show (optR none).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TreeCtx s F l tree heap.toNat m.toNat (optR (pre.map Pre.lf)) (optR opn) seed pre opn ds := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, ?_, ?_, hseed, hpre, hopn, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rcases hheap with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · cases pre with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨p, h, _⟩; cases h⟩
      | some p =>
        have hp := (hpre p rfl).1
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases pre with
      | none =>
        refine ⟨fun h => ?_, by rintro ⟨p, h, _⟩; cases h⟩
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (optR (Option.map Pre.lf none) >>> 2).toNat = 4611686018427387903 from rfl] at this
        omega
      | some p =>
        have hp := (hpre p rfl).1
        have e : optR (Option.map Pre.lf (some p)) >>> 2 = BitVec.ofNat 64 (p.lf / 4) := TreeT.shr_ofNat p.lf 2 (by omega)
        rw [e]
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases opn with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨⟩⟩
      | some lf =>
        have hp := (hopn lf rfl).1
        refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
        by_contra hne
        exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.tree_run hT hP hX hcl hx2c hMs C (by omega) htr hpc hgp hx2 htab ht8 (by omega) hthi ha0 ha1 (ha2.trans hHe.symm) ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  rw [hHe] at h2
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 272 = F - 160 by omega]
  exact h1

/-- With a search that gives back every saved register (`MsSpec3`: sign). -/
theorem htTree_spec {image : Image} {E : TreeEnt} (hT : TreeAt image E) (hP : TreePro image E) (hX : TreeEpi image E) (hMs : MsSpec3 image E.ms_search) :
    HtTreeSpec3 image E.tree_in :=
  htTree_specC hT hP hX (cl := callerClob) (by decide) (by decide) (MsSpec3.specC hMs)

/-- The keygen `ht_tree`, which saves and restores `ra` only. -/
theorem htTree_specCK {image : Image} {E : TreeEnt} (hT : TreeAt image E) (hP : TreeProK image E) (hX : TreeEpiK image E) {cl : List Reg} (hcl : ∀ r ∈ cl, r ∈ callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) (hx2c : Reg.x2 ∉ cl) (hMs : MsSpecC cl image E.ms_search) :
    HtTreeSpecK image E.tree_in := by
  intro s seed l tree pre opn ds heap m tab hpc hgp hl3 htr hheap hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hpre hopn hds hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hpre : ∀ p, pre = some p → p.lf < htN l ∧ InMerkle p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s ADDR_COEF_B p.coefs := fun p hp =>
    let ⟨a, b, c, d⟩ := hpre p hp
    ⟨a, b, c, d.pos, d.len, fun x hx => lt_of_lt_of_le (d.lt x hx) (by norm_num [P_F, S2795.P_F]), d.mem, d.last⟩
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hHe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ optR none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show (optR none).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TreeCtx s F l tree heap.toNat m.toNat (optR (pre.map Pre.lf)) (optR opn) seed pre opn ds := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, ?_, ?_, hseed, hpre, hopn, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rcases hheap with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · cases pre with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨p, h, _⟩; cases h⟩
      | some p =>
        have hp := (hpre p rfl).1
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases pre with
      | none =>
        refine ⟨fun h => ?_, by rintro ⟨p, h, _⟩; cases h⟩
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (optR (Option.map Pre.lf none) >>> 2).toNat = 4611686018427387903 from rfl] at this
        omega
      | some p =>
        have hp := (hpre p rfl).1
        have e : optR (Option.map Pre.lf (some p)) >>> 2 = BitVec.ofNat 64 (p.lf / 4) := TreeT.shr_ofNat p.lf 2 (by omega)
        rw [e]
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases opn with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨⟩⟩
      | some lf =>
        have hp := (hopn lf rfl).1
        refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
        by_contra hne
        exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.tree_runK hT hP hX hcl hx2c hMs C (by omega) htr hpc hgp hx2 htab ht8 (by omega) hthi ha0 ha1 (ha2.trans hHe.symm) ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  rw [hHe] at h2
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 272 = F - 160 by omega]
  exact h1


end ShrincsGolfCandidate.S2769.Machine
