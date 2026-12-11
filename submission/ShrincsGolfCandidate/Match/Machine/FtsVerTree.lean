import ShrincsGolfCandidate.Match.Machine.FtsVerRound

/-! # `bgs_verify`: the tree over the round-0 owners, entry and return -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {gd : GoodDigest} {p : ParsedSig}

shrincs_block e1 := symRun {} (cut 122 6) 0x1a3c#64 40
shrincs_block e2 := symRun {} (cut 128 7) 0x1a54#64 40
shrincs_block e4b := symRun {} (cut 135 1) 0x1a70#64 10
shrincs_block e5 := symRun {} (cut 136 7) 0x1a74#64 40
shrincs_block e6 := symRun {} (cut 143 1) 0x1a90#64 40
shrincs_block e7a := symRun {} (cut 144 1) 0x1a94#64 40
shrincs_block e7b := symRun {} (cut 145 2) 0x1a98#64 40
shrincs_block b1 := symRun {} (cut 0 1) 0x1854#64 40
shrincs_block b2 := symRun {} (cut 1 2) 0x1858#64 40

/-- In the loop `bv_mk_loop` with `h` levels: node `cur` of height `k`. -/
structure Tr (e : Env gd p) (h k idx : Nat) (cur : Node) (s : MachineState) : Prop where
  fr : Fr e s
  x21 : s.getReg .x21 = BitVec.ofNat 64 h
  x22 : s.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * k)
  x25 : s.getReg .x25 = BitVec.ofNat 64 k
  x23 : s.getReg .x23 = BitVec.ofNat 64 idx
  nd : NodeRegs s .x18 .x19 .x20 cur

theorem Tr.step {e : Env gd p} {h k idx : Nat} {cur : Node} {s t : MachineState} (H : Tr e h k idx cur s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x21, .x22, .x25, .x23, .x18, .x19, .x20], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Tr e h k idx cur t where
  fr := H.fr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x21 := (hr _ (hc _ (by simp))).trans H.x21
  x22 := (hr _ (hc _ (by simp))).trans H.x22
  x25 := (hr _ (hc _ (by simp))).trans H.x25
  x23 := (hr _ (hc _ (by simp))).trans H.x23
  nd := nodeKeep hr H.nd (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))

/-- A path node. -/
theorem sibW {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36) (cur : Node) :
    (∀ k ≤ 24, k % 8 = 0 → accessValid (BitVec.ofNat 64 (32 * j + (0x30a0 + k))) 8 = true) ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30a0)) ||| (s.getMem (BitVec.ofNat 64 (32 * j + 0x30b8)) &&& nodeLo0 cur) = nodeLo0 (sibAt gd.pos p j cur) ∧
      s.getMem (BitVec.ofNat 64 (32 * j + 0x30a8)) = nodeLo1 (sibAt gd.pos p j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  have g := e.sl.join (fun j => (e.hd j).trans (by decide)) hj cur
  rw [show mnodeA j + 24 = 32 * j + 0x30b8 by unfold mnodeA; omega, show mnodeA j + 8 = 32 * j + 0x30a8 by unfold mnodeA; omega,
    show mnodeA j = 32 * j + 0x30a0 by unfold mnodeA; omega] at g
  refine ⟨fun k hk h8 => valid8 (by omega) (by unfold MEMORY_BYTES; omega), ?_, ?_, g.2.2⟩
  · rw [h.get _ (by omega), h.get _ (by omega)]; exact g.1
  · rw [h.get _ (by omega)]; exact g.2.1

theorem shl5 {j : Nat} (hj : j < 36) (k : Nat) : BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + k) := by
  rw [bv_shl_ofNat_eq _ 5 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem shl5' {j : Nat} (hj : j < 36) (k : Nat) : 0x30a0#64 + BitVec.ofNat 64 j <<< 5 + BitVec.ofNat 64 k = BitVec.ofNat 64 (32 * j + (0x30a0 + k)) := by
  rw [BitVec.add_comm 0x30a0#64, show (0x30a0#64 : Word) = BitVec.ofNat 64 0x30a0 from rfl, shl5 hj, bv_ofNat_add, Nat.add_assoc]

/-- The path node as `bv_mk_loop` and the tail compute it. -/
theorem sibX {e : Env gd p} {s : MachineState} (h : Fr e s) {j : Nat} (hj : j < 36) (cur : Node) :
    (accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5) 8 = true ∧ accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 8#64) 8 = true ∧
      accessValid (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 24#64) 8 = true) ∧
    s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5) ||| (s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 24#64) &&& nodeLo0 cur) = nodeLo0 (sibAt gd.pos p j cur) ∧
      s.getMem (0x30a0#64 + BitVec.ofNat 64 j <<< 5 + 8#64) = nodeLo1 (sibAt gd.pos p j cur) ∧ 0#64 = BitVec.ofNat 64 (nodeHiBit (sibAt gd.pos p j cur)) := by
  obtain ⟨va, m1, m2, m3⟩ := sibW h hj cur
  have q0 := shl5' hj 0
  have q1 := shl5' hj 8
  have q2 := shl5' hj 24
  rw [BitVec.add_zero] at q0
  rw [q1, q2, q0]
  exact ⟨⟨va 0 (by omega) (by omega), va 8 (by omega) (by omega), va 24 (by omega) (by omega)⟩, m1, m2, m3⟩

/-- Both children in order, at `bv_mk_merge` (via `vf_sib_ord`). -/
theorem treeA {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x1a54#64) (hk : k < 36)
    (hi : idx < 4096) :
    ∃ t n, n ≤ 27 ∧ Steps verifyImage s n n t ∧ Fr e t ∧ t.getReg .x21 = BitVec.ofNat 64 h ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * (k + 1)) ∧ t.getReg .x25 = BitVec.ofNat 64 k ∧
      t.getReg .x23 = BitVec.ofNat 64 idx ∧ NodeRegs t .x18 .x19 .x20 cur ∧
      t.pc = 0x1a70#64 ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p k cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p k cur)).2 ∧ nodeHiBit (sibAt gd.pos p k cur) = 0 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨⟨va, vb, vc⟩, m1, m2, m3⟩ := sibX H.fr hk cur
  have heq5 : 0x30a0#64 + BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (0x30a0 + 32 * k) := by
    have q0 := shl5' hk 0; rw [BitVec.add_zero, Nat.add_zero] at q0; rw [q0]; congr 1; omega
  rw [heq5] at va vb vc m1 m2
  have st1 := blk 128 7 e2 rfl (by decide) s hpc (by simp [Result.obligs, e2.res, Oblig.all])
  set u := e2.res.toState s with hu
  have ur : RegsPreserved [.x5, .x12, .x13, .x14, .x22, .x28, .x29] s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have ufr : Fr e u := H.fr.step ur (memAll um) (by decide)
  have u21 : u.getReg .x21 = BitVec.ofNat 64 h := (ur _ (by decide)).trans H.x21
  have u22 : u.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * (k + 1)) := by
    simp only [hu, Result.toState_getReg, e2.res, RegFile.get, E.eval, BinOp.eval, H.x22]
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have u25 : u.getReg .x25 = BitVec.ofNat 64 k := (ur _ (by decide)).trans H.x25
  have u23 : u.getReg .x23 = BitVec.ofNat 64 idx := (ur _ (by decide)).trans H.x23
  have und : NodeRegs u .x18 .x19 .x20 cur := nodeKeep ur H.nd (by decide)
  have upc : u.pc = VF_PC_vf_sib_ord + 16#64 := rfl
  have u29 : u.getReg .x29 = 0x1a70#64 := rfl
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (0x30a0 + 32 * k) := H.x22
  have u28 : u.getReg .x28 = BitVec.ofNat 64 idx := H.x23
  have ua : NodeRegs u .x12 .x13 .x14 cur := ⟨H.nd.1, H.nd.2.1, H.nd.2.2⟩
  have hhi0 : nodeHiBit (sibAt gd.pos p k cur) = 0 := by
    have hlt : nodeHiBit (sibAt gd.pos p k cur) < 2 := nodeHiBit_lt2 _
    have := congrArg BitVec.toNat m3.symm
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    exact this
  clear_value u
  obtain ⟨t, n, hn, st2, tpc, o1, o2, tr, tm⟩ := vf_sib_ord_spec u upc idx (by omega) (BitVec.ofNat 64 (0x30a0 + 32 * k)) cur (sibAt gd.pos p k cur)
    u5 u28 ua va vb vc (by rw [um, um]; exact m1) (by rw [um]; exact m2) hhi0
  exact ⟨t, 7 + n, by omega, st1.trans st2, ufr.step tr (memAll tm) (by decide), (tr _ (by decide)).trans u21,
    (tr _ (by decide)).trans u22, (tr _ (by decide)).trans u25, (tr _ (by decide)).trans u23, nodeKeep tr und (by decide),
    by rw [tpc, u29]; rfl, o1, o2, hhi0, fun a => (tm a).trans (um a)⟩

/-- One hashed level. -/
theorem treeB {e : Env gd p} {h k idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h k idx cur s) (hpc : s.pc = 0x1a54#64) (hk : k < h) (hh : h < 36 - 4)
    (hi : idx < 4096) :
    Sim s (do let ans ← hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)
              pure (merkleNodeOf ans)) (27 + (1 + (8 + (20 + (1 + (16 + (7 + 0))))))) (1 + 0)
      (fun t nd => Tr e h (k + 1) (idx / 2) nd t ∧ t.pc = 0x1a54#64 ∧ nodeHiBit nd = 0) := by
  obtain ⟨t, n, hn, st0, tfr, t21, t22, t25, t23, tnd, tpc, hl, hr, -, -⟩ := treeA H hpc (by omega) hi
  refine Sim.steps st0 27 hn hn ?_
  have stB := blk 135 1 e4b rfl (by decide) t tpc (by simp [Result.obligs, e4b.res, Oblig.all])
  refine Sim.steps stB 1 le_rfl le_rfl ?_
  have tBpc : (e4b.res.toState t).pc = 0x1a74#64 := by
    simp only [Result.toState_pc, e4b.res, E.eval, CmpOp.eval, t25, t21]
    have hne : BitVec.ofNat 64 k ≠ BitVec.ofNat 64 h := fun e => by
      replace e := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at e; omega
    simp [hne]
  have rB : RegsPreserved [] t (e4b.res.toState t) := resRegs rfl t
  have tfr := tfr.step rB (memAll (resMem rfl t)) (by decide)
  have t21 := (rB _ (by decide)).trans t21
  have t22 := (rB _ (by decide)).trans t22
  have t25 := (rB _ (by decide)).trans t25
  have t23 := (rB _ (by decide)).trans t23
  have tnd := nodeKeep rB tnd (by decide)
  have hl := nodeKeep rB hl (by decide)
  have hr := nodeKeep rB hr (by decide)
  generalize e4b.res.toState t = t at *
  have st1 := blk 136 7 e5 rfl (by decide) t tBpc (by simp [Result.obligs, e5.res, Oblig.all])
  refine Sim.steps st1 8 (by decide) (by decide) ?_
  set u := e5.res.toState t with hu
  have ur : RegsPreserved [.x1, .x5, .x10, .x11, .x23] t u := resRegs rfl t
  have u1 : u.getReg .x1 = 0x1a90#64 := by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]
  have hsr : BitVec.ofNat 64 idx >>> 1 = BitVec.ofNat 64 (idx / 2) := shr1 idx (by omega)
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, t23, BitVec.reduceToNat, Nat.reduceMod, hsr]
  have u10 : u.getReg .x10 = packHdr0 0 KIND_BGS_MERKLE 0 (idx / 2) k 0 0 := by
    simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval, BinOp.eval, t23, t25, BitVec.reduceToNat, Nat.reduceMod, hsr]
    exact hdrMerkle _ _ (by omega) (by omega)
  have hw1 : bgsWord1 gd.pos.nat 0 0 = gd.pos.nat := by
    unfold bgsWord1; rw [Nat.mod_eq_of_lt (lt_trans (posNat_lt gd.pos) (by decide))]; simp
  have u11 : u.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 0) := by
    rw [hw1]; exact (show u.getReg .x11 = t.getReg .x8 by simp only [hu, Result.toState_getReg, e5.res, RegFile.get, E.eval]).trans tfr.x8
  have ufr : Fr e u := tfr.step ur (memAll (resMem rfl t)) (by decide)
  have u21 := (ur _ (by decide)).trans t21
  have u22 := (ur _ (by decide)).trans t22
  have u25 := (ur _ (by decide)).trans t25
  have ul := nodeKeep ur hl (by decide)
  have ur' := nodeKeep ur hr (by decide)
  have upc : u.pc = VF_PC_hash_merge_m := rfl
  clear_value u
  have hmc : Sim u (hQuery (wireBgsMerkle gd.pos.nat k (idx / 2) (order idx cur (sibAt gd.pos p k cur)).1 (order idx cur (sibAt gd.pos p k cur)).2)) 20 1
      (fun t ans => t.pc = u.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob u t ∧ MemEqOutside hashBufRange u t) := by
    refine (hashMergeN_z56 u upc ((ufr.gp .x3 (by decide)).trans e.hgp) KIND_BGS_MERKLE 0 _ (idx / 2) k 0 _ _ u10 u11 ul.1 ul.2.1 ul.2.2 ur'.1 ur'.2.1 ur'.2.2).conseq (by decide) ?_
    rintro t a c ⟨h1, h2, h3, h4, _, _, h6, h7, rfl⟩ _
    exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩
  refine Sim.bind hmc ?_
  rintro v ans ⟨vpc, vm, vr, vme⟩
  rw [u1] at vpc
  have vfr := ufr.step vr (hash_callRg vme) (by decide)
  have st2 := blk 143 1 e6 rfl (by decide) v (vpc.trans rfl) (by simp [Result.obligs, e6.res, Oblig.all])
  refine Sim.steps st2 1 (by decide) (by decide) ?_
  set w := e6.res.toState v with hw
  have wr : RegsPreserved [.x1] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have w1 : w.getReg .x1 = 0x1a94#64 := by simp only [hw, Result.toState_getReg, e6.res, RegFile.get, E.eval]
  have wpc : w.pc = VF_PC_hout_nodem := rfl
  have wfr := vfr.step wr (memAll wm) (by decide)
  simp only [← wm] at vm
  clear_value w
  obtain ⟨x, st3, xpc, x1, x2, x3, xr, xm⟩ := houtNodeM_spec codeAt_VF_hout_nodem w wpc ((wfr.gp .x3 (by decide)).trans e.hgp) ans vm.1 vm.2.1 vm.2.2
  rw [w1] at xpc
  have xfr := wfr.step xr (memAll xm) (by decide)
  refine Sim.steps st3 16 (by decide) (by decide) ?_
  have st4a := blk 144 1 e7a rfl (by decide) x (xpc.trans rfl) (by simp [Result.obligs, e7a.res, Oblig.all])
  set x' := e7a.res.toState x with hx'
  have rx' : RegsPreserved [.x29] x x' := resRegs rfl x
  have mx' : ∀ a, x'.getMem a = x.getMem a := resMem rfl x
  have x'29 : x'.getReg .x29 = 0x1a98#64 := rfl
  have x'pc : x'.pc = VF_PC_vf_mv18 := rfl
  have x'n : NodeRegs x' .x10 .x11 .x12 (merkleNodeOf ans) := nodeKeep rx' ⟨x1, x2, x3⟩ (by decide)
  have x'fr := xfr.step rx' (memAll mx') (by decide)
  clear_value x'
  obtain ⟨y, st4b, ypc, yn, ry, my⟩ := vf_mv18_spec x' x'pc (merkleNodeOf ans) x'n
  have st4c := blk 145 2 e7b rfl (by decide) y (by rw [ypc, x'29]; rfl) (by simp [Result.obligs, e7b.res, Oblig.all])
  refine Sim.steps ((st4a.trans st4b).trans st4c) 7 (by decide) (by decide) (Sim.pure ?_)
  have rz : RegsPreserved [.x25] y (e7b.res.toState y) := resRegs rfl y
  have h25 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
  have kp : ∀ r ∈ ([Reg.x21, .x22, .x23, .x25] : List Reg), y.getReg r = u.getReg r := fun r hr => by
    have h1 : r ∉ ([Reg.x18, .x19, .x20] : List Reg) := by revert hr; cases r <;> decide
    have h2 : r ∉ ([Reg.x29] : List Reg) := by revert hr; cases r <;> decide
    have h3 : r ∉ houtNodeC1Clob := by revert hr; cases r <;> decide
    have h4 : r ∉ ([Reg.x1] : List Reg) := by revert hr; cases r <;> decide
    have h5 : r ∉ hashMergeMClob := by revert hr; cases r <;> decide
    rw [ry r h1, rx' r h2, xr r h3, wr r h4, vr r h5]
  refine ⟨⟨(x'fr.step ry (memAll my) (by decide)).step rz (memAll (resMem rfl y)) (by decide),
    (rz _ (by decide)).trans ((kp .x21 (by decide)).trans u21),
    (rz _ (by decide)).trans ((kp .x22 (by decide)).trans u22), ?_,
    (rz _ (by decide)).trans ((kp .x23 (by decide)).trans u23),
    nodeKeep rz yn (by decide)⟩, rfl, merkle_hiBit_zero (inMerkle_merkleNodeOf ans)⟩
  simp only [Result.toState_getReg, e7b.res, RegFile.get, E.eval, BinOp.eval, (kp .x25 (by decide)).trans u25, h25]

theorem climb_succ (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) (n k idx : Nat) (cur : Node) :
    climbM ask sib (n + 1) k idx cur = (do let ans ← hQuery (ask k (idx / 2) (order idx cur (sib k cur)).1 (order idx cur (sib k cur)).2); pure (merkleNodeOf ans)) >>=
      climbM ask sib n (k + 1) (idx / 2) := by
  simp only [climbM, bind_assoc, pure_bind]

/-- The loop: `n + 1` levels left. -/
theorem tree {e : Env gd p} {h : Nat} (hh : h < 36 - 4) : ∀ (n k idx : Nat) (cur : Node) (s : MachineState), k + (n + 1) = h → idx < 4096 →
    Tr e h k idx cur s → s.pc = 0x1a54#64 →
    Sim s (climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (n + 1) k idx cur) (80 * (n + 1)) (n + 1) (fun t nd =>
      Tr e h h (idx / 2 ^ (n + 1)) nd t ∧ t.pc = 0x1a54#64 ∧ nodeHiBit nd = 0)
  | 0, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]; simp only [climbM]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 0) (B' := 0) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc, thi⟩
    refine Sim.pure ⟨?_, tpc, thi⟩
    have : k + 1 = h := by omega
    rw [pow_one, ← this]; rw [← this] at hT; exact hT
  | n + 1, k, idx, cur, s, hk, hi, H, hpc => by
    rw [climb_succ]
    refine Sim.mono (Sim.bind (treeB H hpc (by omega) hh hi) (K' := 80 * (n + 1)) (B' := n + 1) ?_) (by omega) (by omega) (fun _ _ h => h)
    rintro t nd ⟨hT, tpc, -⟩
    refine (tree hh n (k + 1) (idx / 2) nd t (by omega) (by omega) hT tpc).mono le_rfl le_rfl ?_
    intro u a hu
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hu

/-- The pair below the root: falls directly into `ht_verify` with `(L, R)` in `x12..x17`, `x22 = 0x30a0 + 32*(h+1)` and `sp = e.sp`. -/
theorem tail {e : Env gd p} {h idx : Nat} {cur : Node} {s : MachineState} (H : Tr e h h idx cur s) (hpc : s.pc = 0x1a54#64) (hh : h < 36)
    (hi : idx < 4096) (hhi : nodeHiBit cur = 0) :
    ∃ t n c, n ≤ 35 ∧ c ≤ 35 ∧ Steps verifyImage s n c t ∧ t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = e.sp ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x12 .x13 .x14 (order idx cur (sibAt gd.pos p h cur)).1 ∧
      NodeRegs t .x15 .x16 .x17 (order idx cur (sibAt gd.pos p h cur)).2 ∧ t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * (h + 1)) ∧
      nodeHiBit (order idx cur (sibAt gd.pos p h cur)).1 = 0 ∧ nodeHiBit (order idx cur (sibAt gd.pos p h cur)).2 = 0 := by
  obtain ⟨u, n0, hn0, st0, ufr, u21, u22, u25, _, _, upc, hl, hr, hshi, -⟩ := treeA H hpc hh hi
  have stB := blk 135 1 e4b rfl (by decide) u upc (by simp [Result.obligs, e4b.res, Oblig.all])
  have rB : RegsPreserved [] u (e4b.res.toState u) := resRegs rfl u
  have vBpc : (e4b.res.toState u).pc = VF_PC_ht_verify := by
    simp only [Result.toState_pc, e4b.res, E.eval, CmpOp.eval, u25, u21]; simp
  have vfr := ufr.step rB (memAll (resMem rfl u)) (by decide)
  have hord : nodeHiBit (order idx cur (sibAt gd.pos p h cur)).1 = 0 ∧ nodeHiBit (order idx cur (sibAt gd.pos p h cur)).2 = 0 := by
    unfold order; split_ifs <;> (first | exact ⟨hhi, hshi⟩ | exact ⟨hshi, hhi⟩)
  exact ⟨e4b.res.toState u, n0 + 1, n0 + 1, by omega, by omega, st0.trans stB, vBpc, vfr.x2, vfr.gp, vfr.mem,
    nodeKeep rB hl (by decide), nodeKeep rB hr (by decide), (rB _ (by decide)).trans u22, hord.1, hord.2⟩

/-- Entry: load the position, start with round 14. The slot 0 of the frame keeps what it held. -/
theorem entry {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getMem e.sp = e.ra) : ∃ t, Steps verifyImage s 3 3 t ∧ Rh e 14 0 t := by
  have hlo := e.lo
  have hhi := e.hi
  have st1 := blk 0 1 b1 rfl (by decide) s hpc (by simp [Result.obligs, b1.res, Oblig.all])
  set u := b1.res.toState s with hu
  have ur : RegsPreserved [.x2] s u := resRegs rfl s
  have u2 : u.getReg .x2 = e.sp := by simp only [hu, Result.toState_getReg, b1.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have uo : ∀ b, b ≠ e.sp → u.getMem b = s.getMem b := fun b _ => by rw [hu]; exact resMem rfl s b
  have ura : u.getMem e.sp = e.ra := by rw [hu]; exact (resMem rfl s e.sp).trans hra
  have upc : u.pc = 0x1858#64 := rfl
  clear_value u
  have um : MemEqOutside e.rg e.s0 u := fun b hb => by
    rw [hs]
    refine uo b ?_
    rintro rfl
    have := hb (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at this; omega
  have upos : u.getMem 4320#64 = BitVec.ofNat 64 gd.pos.nat := by
    rw [uo _ (fun h => by have := congrArg BitVec.toNat h; rw [← this] at hlo; revert hlo; decide), ← hs]; exact e.dg.pos
  have u3 : u.getReg .x3 = 0x1000#64 := (ur .x3 (by decide)).trans (hs ▸ e.hgp)
  have st2 := blk 1 2 b2 rfl (by decide) u upc (by simp [Result.obligs, b2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3]; decide)
  have vr : RegsPreserved [.x8, .x9] u (b2.res.toState u) := resRegs rfl u
  have vm : ∀ a, (b2.res.toState u).getMem a = u.getMem a := resMem rfl u
  refine ⟨_, Steps.of_eq (st1.trans st2) rfl rfl, ⟨(vr _ (by decide)).trans u2, ?_, um.trans (memAll vm), (vm _).trans ura, ?_⟩, rfl, ?_,
    fun h => absurd rfl h, fun h => absurd rfl h⟩
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval, BinOp.eval, u3]; exact upos
  · rw [hs]; exact ur.trans vr (by decide) (by decide)
  · simp only [Result.toState_getReg, b2.res, RegFile.get, E.eval]

/-- From the top of round 0 to the tree loop. -/
theorem mid {e : Env gd p} {s : MachineState} {cur : Node} (h0 : Lv e 0 s) (hpc : s.pc = 0x1a34#64) (hn : NodeRegs s .x18 .x19 .x20 cur) :
    ∃ t, Steps verifyImage s 8 8 t ∧ Tr e (gd.pos.uLog - 1) 0 (gd.owner 0) cur t ∧ t.pc = 0x1a54#64 := by
  have st0 := blk 120 2 d10 rfl (by decide) s hpc (by simp [Result.obligs, d10.res, Oblig.all])
  have r0 : RegsPreserved [.x9] s (d10.res.toState s) := resRegs rfl s
  have h := h0.toFr.step r0 (memAll (resMem rfl s)) (by decide)
  have hpc' : (d10.res.toState s).pc = 0x1a3c#64 := by
    simp only [Result.toState_pc, d10.res, E.eval, BinOp.eval, CmpOp.eval, h0.x9]; decide
  replace hn := nodeKeep r0 hn (by decide)
  generalize d10.res.toState s = s' at *
  have h1 : s'.getMem 4368#64 = BitVec.ofNat 64 (gd.owner 0) := (h.get 4368 (by omega)).trans e.dg.own0
  have h2 : s'.getMem 4376#64 = BitVec.ofNat 64 gd.pos.uLog := (h.get 4376 (by omega)).trans e.dg.uLog
  have s3 : s'.getReg .x3 = 0x1000#64 := (h.gp .x3 (by decide)).trans e.hgp
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have st := blk 122 6 e1 rfl (by decide) s' hpc' (by simp [Result.obligs, e1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, s3]; decide)
  have tr : RegsPreserved [.x5, .x21, .x22, .x23, .x25] s' (e1.res.toState s') := resRegs rfl s'
  refine ⟨_, Steps.of_eq (st0.trans st) rfl rfl, ⟨h.step tr (memAll (resMem rfl s')) (by decide), ?_, ?_, ?_, ?_, nodeKeep tr hn (by decide)⟩, rfl⟩
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, s3]
    change s'.getMem 4376#64 + 18446744073709551615#64 = _
    rw [h2, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval]
  · simp only [Result.toState_getReg, e1.res, RegFile.get, E.eval, BinOp.eval, s3]; exact h1

/-- The whole routine. -/
theorem whole {e : Env gd p} {s : MachineState} (hs : e.s0 = s) (hpc : s.pc = VF_PC_bgs_verify) (hsp : s.getReg .x2 + 18446744073709551472#64 = e.sp)
    (hra : s.getMem e.sp = e.ra) :
    Sim s (ftsVerifyM gd p) 28400 600 (fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = e.sp ∧
      RegsPreserved (.x2 :: allClob) e.s0 t ∧ MemEqOutside e.rg e.s0 t ∧ NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0) := by
  have hu6 : 4 ≤ gd.pos.uLog ∧ gd.pos.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have how := owner_lt gd 0
  obtain ⟨n, hn⟩ : ∃ n, gd.pos.uLog - 1 = n + 1 := ⟨gd.pos.uLog - 2, by omega⟩
  have hK : sumK (14 + 1) ≤ 27710 ∧ sumB (14 + 1) ≤ 580 := by decide
  obtain ⟨t, st, ht⟩ := entry (e := e) hs hpc hsp hra
  have hE : ftsVerifyM gd p = (ftsVerifyRoundsM gd p ROUNDS 0 >>= fun t =>
      (do let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) (p.non 4) t.1 t.2); pure (merkleNodeOf ans)) >>= fun r =>
      climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) (gd.pos.uLog - 1) 0 (gd.owner 0) r >>= fun nd =>
      pure (order (gd.owner 0 / 2 ^ (gd.pos.uLog - 1)) nd (sibAt gd.pos p (gd.pos.uLog - 1) nd))) := by
    simp only [ftsVerifyM, bind_assoc, pure_bind]
  rw [hE]
  refine Sim.mono (K := 9 + (sumK (14 + 1) + ((10 + (4 + (1 + (20 + (20 + (7 + 0)))))) + (10 + (80 * (n + 1) + (35 + 0)))))) (B := sumB (14 + 1) + (1 + 0 + (n + 1 + 0))) ?_
    (by omega) (by omega) (fun _ _ h => h)
  refine Sim.steps st 9 (by decide) (by decide) (Sim.bind (rounds 14 0 t (by decide) ht) ?_)
  rintro u q hR
  refine Sim.bind (rootN hR) ?_
  rintro u' r ⟨hF, un, upc⟩
  obtain ⟨v, st2, hT, vpc⟩ := mid hF upc un
  refine Sim.steps st2 10 (by decide) (by decide) ?_
  rw [hn] at hT ⊢
  refine Sim.bind (tree (by omega) n 0 (gd.owner 0) r v (by omega) (by omega) hT vpc) ?_
  rintro w nd ⟨hW, wpc, whi⟩
  obtain ⟨x, n', c, h1, h2, st3, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := tail hW wpc (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) whi
  have huEq : n + 1 + 1 = gd.pos.uLog := by omega
  rw [huEq] at h9
  exact Sim.steps st3 35 h1 h2 (Sim.pure ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
