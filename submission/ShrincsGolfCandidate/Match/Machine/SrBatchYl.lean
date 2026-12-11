import ShrincsGolfCandidate.Match.Machine.SrBatchY
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrLazyHash

/-! # Tree search, second phase: the loop `m2_y` is `useP` over the partners of one left entry -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

section
variable {i rd : Nat} {s0 s t : MachineState} {es : List PEnt} {out : List Nat}

/-- A step without a write. -/
theorem UV.nop (hT : TabOK T) (hi : T.Nd i) (h : UV T i rd s0 s es out) (ho : out.length ≤ 8704) (hr : ∀ r ∈ Reg.x25 :: .x26 :: KR, t.getReg r = s.getReg r) (hm : ∀ a, t.getMem a = s.getMem a) :
    UV T i rd s0 t es out := h.scr hT hi ho hr fun a _ => hm a

/-- A step that writes one word of the frame. -/
theorem frOut (hT : TabOK T) {z : Nat} {w : Word} (h1 : 112 ≤ z) (h2 : z + 8 ≤ 144) (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (T.F + z) then w else s.getMem a) :
    MemEqOutside [(T.F + 112, T.F + 144)] s t := out1 hm (by have := hT.F; omega) (by omega) (by omega)
theorem frSR (h : MemEqOutside [(T.F + 112, T.F + 144)] s t) : MemEqOutside (SR T) s t := outSub h fun r hr => by
  rw [List.mem_singleton.mp hr]; exact ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩

/-- After `ms_append`. -/
theorem UV.app (hT : TabOK T) (hi : T.Nd i) (h : UV T i rd s0 s es out) (ho : out.length ≤ 8704) {e : PEnt} (hl : es.length < T.room i) (h1 : AtS T t i (es.length + 1)) (h2 : NodeL T t i rd (es ++ [e]))
    (hr : ∀ r ∈ Reg.x26 :: KR, t.getReg r = s.getReg r) (hm : MemEqOutside [(T.eb i + 24 * es.length, T.eb i + 24 * es.length + 24), (Tab.sa i, Tab.sa i + 8)] s t) :
    UV T i rd s0 t (es ++ [e]) out := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q2 : aES = 0x128000 := rfl
  have e0 := hT.eb i hi
  have t0 := hT.tip0.2
  have i2 := hi.2
  have hu : MemEqOutside (UR T i) s t := outSub hm fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(Tab.sa i, Tab.sa i + 8), by simp, le_rfl, le_rfl⟩
  refine ⟨h.chg.trans hu, h.env.ur hT hi (fun r h => hr r (List.mem_cons_of_mem _ h)) hu, by rw [List.length_append]; exact h1, h2, (hr _ (by decide)).trans h.s10, fun j hj => ?_, fun r h' => (hr r (by revert r; decide)).trans (h.reg r h')⟩
  exact (outB hm (by omega) (by simp only [List.forall_mem_cons, Tab.sa]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (h.arr j hj)
end

/-- **`m2_y`.** The partners `ys` of the left entry `x0`, as far as the limit allows. -/
theorem yS (hc : SrAt image b) (hT : TabOK T) {i rd k x x0 : Nat} {s0 : MachineState} {F : List PEnt} {l r : PSt} (G : KS T i s0 F l.es r.es) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hx : x0 < l.es.length) : ∀ (ys : List Nat) {s : MachineState} {es : List PEnt} {out : List Nat} {done : List (Nat × Nat)}, (∀ y ∈ ys, y < r.es.length) → s.pc = ad b 214 →
    UV T i rd s0 s es out → s.getReg .x27 = BitVec.ofNat 64 (x0 + 1) → s.getMem (BitVec.ofNat 64 (T.F + 112)) = BitVec.ofNat 64 (hd1 ys) → Chain 48 s0 (T.eb (2 * i + 1)) ys →
    Wds s aMK 4096 (mark F x0) → out.length ≤ T.cap i → UseI F done es out → (done ++ ys.map fun y => (x0, y)).Nodup →
    AmtP image s (useP c k x l r F ((ys.map fun y => (x0, y)).take (T.cap i - out.length)) es out) (cEnt * min ys.length (T.cap i - out.length) + 4) fun t y m =>
      t.pc = ad b 242 ∧ UV T i rd s0 t y.1 y.2 ∧ t.getReg .x27 = BitVec.ofNat 64 (x0 + 1) ∧ Wds t aMK 4096 (mark F x0) ∧
      UseI F (done ++ (ys.map fun y => (x0, y)).take (T.cap i - out.length)) y.1 y.2 ∧ y.1.length = es.length + m := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x120000 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hi := G.nd
  have e0 := hT.eb i hi
  have ex := hT.eb _ G.ndx
  have ey := hT.eb _ G.ndy
  have cp := G.cp
  have x4 := G.x4
  have y4 := G.y4
  have rx := G.rx
  have ry := G.ry
  have i2 := hi.1
  have mkL : ∀ y, mark F x0 y < 2 ^ 16 := fun y => by
    have := G.cap
    unfold mark; split
    · rename_i j hj; have := (List.findIdx?_eq_some_iff_getElem.1 hj).1; omega
    · omega
  have ffr : ∀ {s : MachineState}, Env T s → ∀ z, s.getReg .x2 + BitVec.ofNat 64 z = BitVec.ofNat 64 (T.F + z) := fun h z => by rw [h.sp, ad8]
  have mkF : ∀ {u v : MachineState} {f : Nat → Nat}, MemEqOutside [(T.F + 112, T.F + 144)] u v → Wds u aMK 4096 f → Wds v aMK 4096 f := fun h hf => hf.out h (by omega) (by omega)
  intro ys
  induction ys with
  | nil =>
    intro s es out done _ hpc hU r27 h112 _ hW hn hI _
    have a112 := ffr hU.env 112
    obtain ⟨s1, r1, -, m1⟩ := u232 hc.search s hpc (by rw [a112]; exact ok (by omega) (by omega))
    rw [a112, h112, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at r1
    rw [List.map_nil, List.take_nil, useP, List.append_nil]
    have ho : out.length ≤ 8704 := by omega
    exact (AmtP.run r1.r (AmtP.pure (K := 0) ⟨r1.pc, hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1, (r1.keep _).trans r27,
      fun k hk => (m1 _).trans (hW k hk), hI, rfl⟩)).mono (by omega) fun _ _ _ h => h
  | cons y ys ih =>
    intro s es out done hys hpc hU r27 h112 hC hW hn hI hnd
    have hy : y < r.es.length := hys y List.mem_cons_self
    have ho : out.length ≤ 8704 := by omega
    have a112 := ffr hU.env 112
    obtain ⟨s1, r1, g7, m1⟩ := u232 hc.search s hpc (by rw [a112]; exact ok (by omega) (by omega))
    rw [a112, h112, if_neg (fun e => by have := (wz (by simp only [hd1]; omega)).1 e; simp only [hd1] at this; omega)] at r1
    rw [a112, h112] at g7
    have U1 := hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1
    have e16 : s1.getReg .x9 + 16#64 = BitVec.ofNat 64 (T.row i + 8 * 2) := by rw [U1.at_.1.2]; exact ad8 _ 16
    obtain ⟨s2, r2, -, m2⟩ := u234 hc.search s1 r1.pc (by rw [e16]; exact rowOk hT hi (by omega))
    rw [e16, rowW hT U1.env hi (by omega), (hT.cap i hi).1, U1.s10] at r2
    have U2 := U1.nop hT hi ho (fun r hr => r2.regs r (by revert r; decide)) m2
    by_cases full : out.length = T.cap i
    · rw [if_pos (by rw [full])] at r2
      rw [show T.cap i - out.length = 0 by omega, List.take_zero, useP, List.append_nil]
      exact (AmtP.run (r1.r.seq r2.r) (AmtP.pure (K := 0) ⟨r2.pc, U2, ((r2.keep _).trans (r1.keep _)).trans r27, fun k hk => ((m2 _).trans (m1 _)).trans (hW k hk), hI, rfl⟩)).mono (by omega)
        fun _ _ _ h => h
    rw [if_neg (fun e => full ((weq (by omega) (by omega)).1 e))] at r2
    obtain ⟨d, hd⟩ : ∃ d, T.cap i - out.length = d + 1 := ⟨T.cap i - out.length - 1, by omega⟩
    have hd' : T.cap i - (out.length + 1) = d := by omega
    -- the mark, and the pair in the frame
    have b7 : s2.getReg .x7 + 18446744073709551615#64 = BitVec.ofNat 64 y := by rw [r2.keep .x7, g7]; exact sub8 _ (by decide)
    have b27 : s2.getReg .x27 + 18446744073709551615#64 = BitVec.ofNat 64 x0 := by rw [r2.keep .x27, r1.keep .x27, r27]; exact sub8 _ (by decide)
    have bm' : BitVec.ofNat 64 y <<< 3 + 1179648#64 = BitVec.ofNat 64 (aMK + 8 * y) := by
      rw [bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (1179648#64 : Word) = BitVec.ofNat 64 1179648 from rfl, ad8]; congr 1; omega
    have a128 := ffr U2.env 128
    obtain ⟨s3, r3, g5, -, g10, g11, m3⟩ := u236 hc.search s2 r2.pc (by rw [b7, bm', a128]; exact ne' (by omega) (by omega) (by omega)) (by rw [b7, bm']; exact ok (by omega) (by omega) (by simp only [aMK, VM_LO]; omega))
      (by rw [a128]; exact ok (by omega) (by omega))
    rw [b7, bm', m2, m1, hW y (by omega)] at g5
    rw [b27] at g10
    rw [b7] at g11
    rw [b7, b27, a128, bv_or_shift_eq_add (by omega) (by omega) (by omega)] at m3
    have o3 := frOut hT (by omega) (by omega) m3
    have U3 := U2.scr hT hi ho (fun r hr => r3.regs r (by revert r; decide)) (frSR o3)
    -- ms_kids
    obtain ⟨s4, r4, p4, ra4, k4, m4⟩ := callB hc 227 347 _ _ rfl rfl (by decide) s3 r3.pc
    have U4 := U3.nop hT hi ho (fun r hr => k4 r (by revert r; decide)) m4
    obtain ⟨s5, r5, f10, f11, p5, k5, m5⟩ := kids_spec hc hT s4 i x0 y p4 U4.env (by omega) G.jn U4.at_.1 ((k4 _ (by decide)).trans g10) ((k4 _ (by decide)).trans g11)
    rw [ra4, hc.search.even] at p5
    have U5 := U4.nop hT hi ho (fun r hr => k5 r (by revert r; decide)) m5
    -- the next partner
    have a112' := ffr U5.env 112
    have a16 : s5.getReg .x11 + 16#64 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y + 16) := by rw [f11]; exact ad8 _ 16
    obtain ⟨s6, r6, g6, m6⟩ := u246 hc.search s5 p5 (by rw [a112']; exact ok (by omega) (by omega)) (by rw [a16]; exact ok (by omega) (by omega))
    have own : ∀ z < 24, Own T (2 * i + 1) (T.eb (2 * i + 1) + 24 * y + z) := fun z hz => Or.inr ⟨G.ndy, Or.inl ⟨by omega, by omega⟩⟩
    rw [a16, a112', U5.kid hT hi G.ndy (by omega) (own 16 (by omega)), us_word, hC.1] at m6
    have x5 : s5.getReg .x5 = BitVec.ofNat 64 (mark F x0 y) := by rw [k5 _ (by decide), k4 _ (by decide), g5]
    rw [x5] at r6 g6
    have o6 := frOut hT (by omega) (by omega) m6
    have U6 := U5.scr hT hi ho (fun r hr => r6.regs r (by revert r; decide)) (frSR o6)
    have W6 : Wds s6 aMK 4096 (mark F x0) := mkF o6 fun k hk => by rw [m5, m4]; exact mkF o3 (fun k hk => by rw [m2, m1]; exact hW k hk) k hk
    have v27 : s6.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [r6.keep _, k5 _ (by decide), k4 _ (by decide), r3.keep _, r2.keep _, r1.keep _, r27]
    have v112 : s6.getMem (BitVec.ofNat 64 (T.F + 112)) = BitVec.ofNat 64 (hd1 ys) := by rw [m6, if_pos rfl]
    have v128 : s6.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (x0 + y * 2 ^ 16) := by rw [m6, if_neg (ne' (by omega) (by omega) (by omega)), m5, m4, m3, if_pos rfl]
    have R6 : Run image s s6 39 := ((((((r1.r.seq r2.r).seq r3.r).seq (Run.of r4 le_rfl le_rfl)).seq r5).seq r6.r)).up (by omega)
    have nd' : ((done ++ [(x0, y)]) ++ ys.map fun y => (x0, y)).Nodup := by rw [List.append_assoc]; exact hnd
    have mn : min (y :: ys).length (T.cap i - out.length) = min ys.length d + 1 := by rw [List.length_cons, hd]; omega
    rw [mn, hd, List.map_cons, List.take_succ_cons, useP_cons]
    by_cases hm : mark F x0 y = 0
    · -- a new entry
      rw [hm, if_pos rfl] at r6
      rw [if_pos hm]
      have sz := hI.size
      have ln := hI.len
      have fc := G.cap
      have rm : es.length < T.room i := by unfold Tab.room; rw [if_pos G.jn]; omega
      have rm' := (hT.cap i hi).2.2
      obtain ⟨s7, r7, p7, ra7, k7, m7⟩ := callB hc 232 359 _ _ rfl rfl (by decide) s6 r6.pc
      have U7 := U6.nop hT hi ho (fun r hr => k7 r (by revert r; decide)) m7
      have vx := valKid G.x hx (s := s7) fun z hz => U7.kid hT hi G.ndx (by omega) (Or.inr ⟨G.ndx, Or.inl ⟨by omega, by omega⟩⟩)
      have vy := valKid G.y hy (s := s7) fun z hz => U7.kid hT hi G.ndy (by omega) (own z hz)
      have H := Z.hjoin_spec hc hT s7 p7 U7.env hi (log2_lt hT hi) U7.at_.1 hq (by rw [k7 _ (by decide), r6.keep _, f10]) (by rw [k7 _ (by decide), r6.keep _, f11]) (by omega) (by omega) vx vy
      refine (AmtP.run (R6.seq (Run.of r7 le_rfl le_rfl)) (K := 50 + (28 + (cEnt * min ys.length d + 4))) ?_).mono (by unfold cEnt; omega) fun _ _ _ h => h
      unfold askP
      rw [bind_assoc]
      refine AmtP.bind (P := fun t a m => m = 1 ∧ t.pc = s7.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ RegsPreserved Z.hCl s7 t ∧
        MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s7 t) (Amt.mono H le_rfl fun _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩) ?_
      rintro s8 a m ⟨rfl, p8, h10, h11, k8, o8⟩
      rw [ra7, hc.search.even] at p8
      rw [pure_bind]
      have far8 : ∀ a < MEMORY_BYTES, 0x1060 ≤ a → (a < T.F + 120 ∨ T.F + 128 ≤ a) → s8.getMem (BitVec.ofNat 64 a) = s7.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 =>
        outB o8 ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
      have U8 := U7.scr hT hi ho (fun r hr => k8 r (by revert r; decide)) (outSub o8 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩
        · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩)
      have a128' := ffr U8.env 128
      obtain ⟨s9, r9, g12, m9⟩ := u252 hc.search s8 p8 (by rw [a128']; exact ok (by omega) (by omega))
      rw [a128', far8 _ (by omega) (by omega) (by omega), m7, v128] at g12
      have U9 := U8.nop hT hi ho (fun r hr => r9.regs r (by revert r; decide)) m9
      obtain ⟨sA, rA, pA, raA, kA, mA⟩ := callB hc 234 395 _ _ rfl rfl (by decide) s9 r9.pc
      have UA := U9.nop hT hi ho (fun r hr => kA r (by revert r; decide)) mA
      obtain ⟨sB, rB, atB, -, nB, pB, kB, oB⟩ := append_spec hc hT sA i rd es ⟨merkleNodeOf a, x0, y⟩ pA UA.env hi UA.at_ UA.node rm
        (by rw [kA _ (by decide), r9.keep _, h10]) (by rw [kA _ (by decide), r9.keep _, h11]) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
        (by rw [kA _ (by decide), g12]; congr 1; ring) (by dsimp only; omega) (by dsimp only; omega)
      rw [raA, hc.search.even] at pB
      have UB := UA.app hT hi ho rm atB nB (fun r hr => kB r (by revert r; decide)) oB
      obtain ⟨sC, rC, g6C, mC⟩ := u254 hc.search sB pB
      have UC := UB.nop hT hi ho (fun r hr => rC.regs r (by revert r; decide)) mC
      rw [atB.2.2] at g6C
      obtain ⟨sD, rD, pD, UD, d27, d112, dW⟩ := putES hc hT (j := es.length) hi UC (by omega) rC.pc (g6C.trans (sub8 _ (by decide)))
      have farB : ∀ a < MEMORY_BYTES, (0x118000 ≤ a ∧ a < 0x190000 ∨ T.F ≤ a) → sB.getMem (BitVec.ofNat 64 a) = sA.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
        outB oB ha (by have := hT.tip0.2; have := hi.2; simp only [List.forall_mem_cons, Tab.sa]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
      have I' := hI.ask hm (fun h => (List.nodup_append'.1 hnd).2.2 h (by simp)) (e := ⟨merkleNodeOf a, x0, y⟩) rfl
      have IH := ih (s := sD) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pD UD
        (by rw [d27, rC.keep _, kB _ (by decide), kA _ (by decide), r9.keep _, k8 _ (by decide), k7 _ (by decide), v27])
        (by rw [d112, mC, farB _ (by omega) (by omega), mA, m9, far8 _ (by omega) (by omega) (by omega), m7, v112]) hC.2
        (dW _ fun k hk => by rw [mC, farB _ (by omega) (by omega), mA, m9, far8 _ (by omega) (by omega) (by omega), m7]; exact W6 k hk)
        (by rw [List.length_append, List.length_singleton]; omega) I' nd'
      rw [List.length_append, List.length_singleton, hd'] at IH
      refine (AmtP.run ((((r9.r.seq (Run.of rA le_rfl le_rfl)).seq rB).seq rC.r).seq rD) IH).mono (by omega) ?_
      rintro t' z m ⟨w1, w2, w3, w4, w5, w6⟩
      refine ⟨w1, w2, w3, w4, by rw [List.append_assoc] at w5; exact w5, ?_⟩
      rw [w6, List.length_append, List.length_singleton]; omega
    · -- a known entry
      rw [if_neg (fun e => hm ((wz (by have := mkL y; omega)).1 e))] at r6
      rw [if_neg hm]
      have mk1 : BitVec.ofNat 64 (mark F x0 y) + 18446744073709551615#64 = BitVec.ofNat 64 (mark F x0 y - 1) := by
        conv_lhs => rw [show mark F x0 y = mark F x0 y - 1 + 1 by omega]
        exact sub8 _ (by decide)
      obtain ⟨sD, rD, pD, UD, d27, d112, dW⟩ := putES hc hT (j := mark F x0 y - 1) hi U6 (by omega) r6.pc (g6.trans mk1)
      have IH := ih (s := sD) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pD UD (d27.trans v27) (d112.trans v112) hC.2 (dW _ W6)
        (by rw [List.length_append, List.length_singleton]; omega) (hI.known hm) nd'
      rw [List.length_append, List.length_singleton, hd'] at IH
      refine (AmtP.run (R6.seq rD) IH).mono (by unfold cEnt; omega) ?_
      rintro t' z m ⟨w1, w2, w3, w4, w5, w6⟩
      exact ⟨w1, w2, w3, w4, by rw [List.append_assoc] at w5; exact w5, w6⟩

end ShrincsGolfCandidate.S2769.Machine.Sr
