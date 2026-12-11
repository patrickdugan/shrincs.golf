import ShrincsGolfCandidate.Match.Machine.SrBatchLoop
import ShrincsGolfCandidate.Match.Machine.SrCall

/-! # Tree search, second phase: `ms_mark`, and from `m2_full` to `m2_go` (the known pairs of a node) -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- Clearing the same places makes `MS_MARK` 0 again. -/
theorem unmark_loop (F : List PEnt) (x y : Nat) : (withL F x).foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri 0) (mark F x) y = 0 := by
  have key : ∀ (l : List Nat) (m : Nat → Nat), l.foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri 0) m y = if ∃ j ∈ l, (F.getD j default).ri = y then 0 else m y := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons j l ih =>
      intro m
      rw [List.foldl_cons, ih]
      by_cases h1 : ∃ i ∈ l, (F.getD i default).ri = y
      · obtain ⟨i, hi, e⟩ := h1
        rw [if_pos ⟨i, hi, e⟩, if_pos ⟨i, List.mem_cons_of_mem _ hi, e⟩]
      · rw [if_neg h1]
        by_cases h2 : (F.getD j default).ri = y
        · rw [if_pos ⟨j, List.mem_cons_self, h2⟩, ← h2, Function.update_self]
        · rw [if_neg (by rintro ⟨i, hi, e⟩; rcases List.mem_cons.1 hi with rfl | hi; exacts [h2 e, h1 ⟨i, hi, e⟩]), Function.update_of_ne (Ne.symm h2)]
  rw [key]
  split_ifs with h
  · rfl
  · exact mark_zero fun j hj e => h ⟨j, hj, e⟩

shrincs_block mk0 := symRun {} (bm 0 1) 0x1000#64 1
shrincs_block mk1 := symRun {} (bm 2 8) 0x1000#64 8

/-- `ms_mark` for a list `l` of entries. -/
theorem mark_core (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i x ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 433)
    (hx : x < 4096) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) {on : Bool} (r14 : s.getReg .x14 = if on then 1#64 else 0#64) (hny : ny ≤ 4096) (hF : F.length ≤ 9216)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) {l : List Nat} (hl : ∀ j ∈ l, j < F.length)
    (hk : Lk s (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat l) {f : Nat → Nat} (hf : Wds s aMK ny f) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * l.length + 20 ∧ SafeSteps image s n k t ∧
      Wds t aMK ny (l.foldl (fun m j => Function.update m (F.getD j default).ri (if on then j + 1 else 0)) f) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q2 : aMK = 0x120000 := rfl
  have q3 : aHN = 0x17e000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  -- save ra
  have r0 := symRun_safe_reloc mk0 rfl (CodeAt.sub hc.mark 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsSafe, mk0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; rw [e.sp]; exact (ad8 T.F 120).symm ▸ ok (by omega) (by omega))
  have p0 : mk0.res.pc.eval s + (ad b 433 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 433) 1 := by dsimp only [mk0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (mk0.res.st.toState s (ad (ad b 433) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (mk0.res.st.toState s (ad (ad b 433) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (mk0.res.st.toState s (ad (ad b 433) 1)).pc = ad (ad b 433) 1 := rfl
  generalize mk0.res.st.toState s (ad (ad b 433) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  -- ms_base
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callS (i := 1) hc.mark rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad b 342 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := base_core hc h hi (e1' 0 (by omega)) (e1' 1 (by omega)) ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven hc.mark] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  -- head of the list
  have a5 : s2.getReg .x27 <<< 3 + 0x117ff8#64 = BitVec.ofNat 64 (aHL + 8 * x) := by
    rw [k2 _ (by decide), r27, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x117ff8#64 : Word) = BitVec.ofNat 64 0x117ff8 from rfl, ad8]; congr 1; omega
  have r3 := symRun_safe_reloc mk1 rfl (CodeAt.sub hc.mark 2 8 (by decide)) s2 q2
    (by
      simp only [Result.obligsSafe, mk1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, evL _ 3 (by decide)]; rw [a5, k2 .x2 (by decide), e.sp]
      exact ⟨ok (by omega) (by omega) (Or.inl (by unfold aHL; omega)), (ad8 T.F 120).symm ▸ ok (by omega) (by omega)⟩)
  have p3 : mk1.res.pc.eval s2 + (ad b 433 + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = ad (ad b 433) 10 := by dsimp only [mk1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p3] at r3
  have g3 : RegsPreserved [.x1, .x5, .x6, .x14, .x30, .x31] s2 (mk1.res.st.toState s2 (ad (ad b 433) 10)) := SymState.regsPreserved rfl s2 _
  have m3 : ∀ a, (mk1.res.st.toState s2 (ad (ad b 433) 10)).getMem a = s2.getMem a := fun a => rfl
  have x1 : (mk1.res.st.toState s2 (ad (ad b 433) 10)).getReg .x1 = s.getReg .x1 := Eq.trans rfl l2
  have x5 : (mk1.res.st.toState s2 (ad (ad b 433) 10)).getReg .x5 = s2.getMem (BitVec.ofNat 64 (aHL + 8 * x)) := by rw [← a5]; rfl
  have x14 : (mk1.res.st.toState s2 (ad (ad b 433) 10)).getReg .x14 = 0#64 - s2.getReg .x14 := rfl
  have x30 : (mk1.res.st.toState s2 (ad (ad b 433) 10)).getReg .x30 = 24#64 := rfl
  have x31 : (mk1.res.st.toState s2 (ad (ad b 433) 10)).getReg .x31 = BitVec.ofNat 64 aMK := rfl
  have q3 : (mk1.res.st.toState s2 (ad (ad b 433) 10)).pc = ad (ad b 433) 10 := rfl
  generalize mk1.res.st.toState s2 (ad (ad b 433) 10) = s3 at *
  have o3 : MemEqOutside [(T.F + 120, T.F + 128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  have hE : ∀ y < T.F, s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 =>
    o3 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)
  -- the loop and the return
  obtain ⟨s4, r4, p4, g4, w4, o4⟩ := markS hc.mark (F := F) (eb := T.eb i) (ny := ny) e8 e0 (by omega) hny hF hri (on := on) l (s := s3) (h := (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat) (f := f) hl q3
    (by rw [x5, ← m3, hE _ (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]) (BitVec.isLt _) (by rw [g3 _ (by decide), x13])
    (by rw [x14, k2 _ (by decide), r14]; cases on <;> rfl) x30 x31 (fun j hj => by unfold lw; rw [hE _ (by omega)]; exact hL j hj)
    (hk.congr fun j hj => hE _ (by have := hl j hj; omega)) (fun j hj => by rw [hE _ (by omega)]; exact hf j hj)
  refine ⟨_, _, _, ?_, ?_, (((r0.trans r1).trans r2).trans r3).trans (r4.trans (SafeSteps.of_ret hc.mark 24 rfl s4 p4)), fun j hj => ?_, ?_, fun r hr => ?_, fun a ha => ?_⟩
  · simp only [mk0.res, mk1.res]; omega
  · simp only [mk0.res, mk1.res]; omega
  · rw [MachineState.getMem_setPC]; exact w4 j hj
  · rw [← x1, ← g4 .x1 (by decide)]; rfl
  · rw [MachineState.getReg_setPC]
    simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g4 r (by simp [hr])]
    by_cases c : r = .x1
    · rw [c, x1]
    · rw [g3 r (by simp [hr, c]), k2 r (by simp [hr, c])]
  · have a1 := ha (T.F + 120, T.F + 128) (by simp)
    have a2 := ha (aMK, aMK + 8 * ny) (by simp)
    rw [MachineState.getMem_setPC, o4 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a2), o3 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a1)]

/-- **`ms_mark` with a4 = 1**: `MS_MARK` gets the known pairs of the left entry `x`. -/
theorem mark_on (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i x nx ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 433)
    (hx : x < nx) (hnx : nx ≤ 4096) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) (r14 : s.getReg .x14 = 1#64) (hny : ny ≤ 4096) (hF : F.length ≤ 9216)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) (hn : (F.map ixs).Nodup) (hI : HlI s F nx 0) (hf : Wds s aMK ny fun _ => 0) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * (withL F x).length + 20 ∧ SafeSteps image s n k t ∧ Wds t aMK ny (mark F x) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  obtain ⟨t, n, k, h1, h2, h3, h4, h5⟩ := mark_core hc h e hi hA hpc (by omega) r27 (on := true) r14 hny hF hR hri hL (l := withL F x) (fun j hj => (mem_withL.1 hj).1) (wl_zero F x ▸ hI x hx) hf
  exact ⟨t, n, k, h1, h2, h3, fun y hy => (h4 y hy).trans (congrArg _ (mark_loop hn x y)), h5⟩
/-- **`ms_mark` with a4 = 0** clears it again. -/
theorem mark_off (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i x nx ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 433)
    (hx : x < nx) (hnx : nx ≤ 4096) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) (r14 : s.getReg .x14 = 0#64) (hny : ny ≤ 4096) (hF : F.length ≤ 9216)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) (hI : HlI s F nx 0) (hf : Wds s aMK ny (mark F x)) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * (withL F x).length + 20 ∧ SafeSteps image s n k t ∧ Wds t aMK ny (fun _ => 0) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  obtain ⟨t, n, k, h1, h2, h3, h4, h5⟩ := mark_core hc h e hi hA hpc (by omega) r27 (on := false) r14 hny hF hR hri hL (l := withL F x) (fun j hj => (mem_withL.1 hj).1) (wl_zero F x ▸ hI x hx) hf
  exact ⟨t, n, k, h1, h2, h3, fun y hy => (h4 y hy).trans (congrArg _ (unmark_loop F x y)), h5⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
