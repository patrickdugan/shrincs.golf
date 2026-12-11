import ShrincsGolfCandidate.Match.Machine.SrBatchYl
import ShrincsGolfCandidate.Match.Machine.SrLink

/-! # Tree search, second phase: `m2_full` to `m2_lists` is `useP` over `pairsP`

For `JoinStmt`: **`UseStmt`**, proved at the end of this file by `use_stmt : SrAt image b → UseStmt image b`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-- Ranges that `m2_full` to `m2_lists` writes at node `i`. -/
abbrev XR (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (Tab.sa i, Tab.sa i + 16), (0x118000, 0x190000), (T.eb i, T.eb i + 24 * T.room i)]

/-- **`m2_full` (168) to `m2_lists` (271)**: `F` is the complete list of node `i`, `ul` and `ur` are the usable entries of the children. The children do not change. -/
def UseStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (F : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    TabOK T → Lim T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 164 → AtS T s i F.length → MarkZ s →
    NodeL T s i rd F → MoreI (T.cap i) nl nr F st q → nl ≤ l.es.length → nr ≤ r.es.length → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 l.es.length →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    UseB T s (2 * i) l.es ul → (∀ j ∈ ul, j < l.es.length) → ul.Nodup → UseB T s (2 * i + 1) r.es ur → (∀ j ∈ ur, j < r.es.length) → ur.Nodup →
    Amt image s (useP c k x l r F ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)) F [])
      (3 * l.es.length + 118 * ul.length + 48 * F.length + cEnt * T.cap i + 41) fun t y _ m =>
      t.pc = ad b 251 ∧ Env T t ∧ RegsPreserved allClob s t ∧ MemEqOutside (XR T i) s t ∧ AtS T t i y.1.length ∧ MarkZ t ∧ NodeL T t i rd y.1 ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length ∧ t.getReg .x26 = BitVec.ofNat 64 y.2.length ∧ Arr t aES y.2 ∧ y.2.Nodup ∧ (∀ j ∈ y.2, j < y.1.length) ∧
      y.1.length = F.length + m ∧ y.1.length ≤ 2 * T.cap i ∧ y.2.length ≤ T.cap i

/-! ### Pure part -/

/-- Known pairs with a left index in `xs`. -/
def wlS (F : List PEnt) (xs : List Nat) : Nat := (xs.map fun x => (withL F x).length).sum

theorem wlS_le {F : List PEnt} {xs : List Nat} (h : xs.Nodup) : wlS F xs ≤ F.length := by
  have e : wlS F xs = (xs.flatMap (withL F)).length := by rw [List.length_flatMap]; rfl
  have nd : (xs.flatMap (withL F)).Nodup := List.nodup_flatMap.2 ⟨fun x _ => List.nodup_range.filter _, h.imp fun {x y} hne => by
    intro j h1 h2; exact hne ((mem_withL.1 h1).2.symm.trans (mem_withL.1 h2).2)⟩
  have := (nd.subperm (l₂ := List.range F.length) fun j hj => by
    obtain ⟨x, _, hj⟩ := List.mem_flatMap.1 hj; exact List.mem_range.2 (mem_withL.1 hj).1).length_le
  rw [List.length_range] at this; omega

theorem EntsAt.pre {s : MachineState} {eb : Nat} {F es : List PEnt} (h : EntsAt s eb es) (hp : F <+: es) : EntsAt s eb F := fun j hj => by
  obtain ⟨t, rfl⟩ := hp
  have := h j (by rw [List.length_append]; omega)
  rwa [List.getD_append _ _ _ _ hj] at this

/-! ### Rows and buckets of the children -/

theorem or_one (i : Nat) (hi : 2 * i + 1 < 2 ^ 64) : BitVec.ofNat 64 (2 * i) ||| 1#64 = BitVec.ofNat 64 (2 * i + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hi]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by omega) i).symm

/-- Word `w` of the row of the children, as the code at node `i` reads it. -/
theorem kidW (hT : TabOK T) {i e w : Nat} {s : MachineState} (hE : Env T s) (h1 : 1 ≤ i) (h2 : i < T.tip0) (he : e < 2) (hw : w < 8) (h9 : s.getReg .x9 = BitVec.ofNat 64 (T.row i)) :
    Ok (s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * w)) ∧ s.getMem (s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * w)) = T.w (2 * i + e).log2 w := by
  have nd := kidNd h1 h2 e he
  have ea : s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * w) = BitVec.ofNat 64 (T.row (2 * i + e) + 8 * w) := by rw [h9, ad8, row_kid h1 he]; congr 1; ring
  rw [ea]; exact ⟨rowOk hT nd hw, rowW hT hE nd hw⟩

/-- Address of the usable buckets of child `e`. -/
theorem ubA (hT : TabOK T) {j : Nat} (hj : T.Nd j) : BitVec.ofNat 64 j <<< ((T.w j.log2 5).toNat % 64) + T.w j.log2 7 = BitVec.ofNat 64 (T.ub j) := by
  rw [Nat.mod_eq_of_lt (hT.sh j hj)]; exact (hT.ub j hj).1

theorem btKid (hT : TabOK T) {i : Nat} (h : T.Nd (2 * i)) : T.bt (2 * i + 1) = T.bt (2 * i) := by
  have := (hT.bt _ h).2.1
  rwa [show (2 * i) ^^^ 1 = 2 * i + 1 from Nat.xor_one_of_even (by simp)] at this

/-! ### `m2_x` -/

/-- `MS_HL` and `MS_HN` are as in `s0`. -/
theorem UV.hl (hT : TabOK T) {i rd nx : Nat} (hi : T.Nd i) {s0 s : MachineState} {F es : List PEnt} {out : List Nat} (h : UV T i rd s0 s es out) (hF : F.length ≤ 8704) (hx : nx ≤ 4096) (hH : HlI s0 F nx 0) :
    HlI s F nx 0 := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q0 : aHL = 0x118000 := rfl
  have q1 : aMK = 0x120000 := rfl
  have q2 : aES = 0x128000 := rfl
  have q3 : aHN = 0x17e000 := rfl
  have e0 := hT.eb i hi
  have F0 := hT.F
  have t0 := hT.tip0.2
  have i2 := hi.2
  have far : ∀ a < 0x190000, (0x118000 ≤ a ∧ a < 0x120000 ∨ 0x17e000 ≤ a) → s.getMem (BitVec.ofNat 64 a) = s0.getMem (BitVec.ofNat 64 a) := fun a ha h1 =>
    outB h.chg (by omega) (by simp only [List.forall_mem_cons, Tab.sa]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  intro x hx'
  rw [far _ (by omega) (by omega)]
  exact (hH x hx').congr fun j hj => far _ (by have := (mem_wl hj).2; omega) (by omega)

theorem mkSR {s t : MachineState} (h : MemEqOutside [(T.F + 120, T.F + 128), (aMK, aMK + 8 * 4096)] s t) : MemEqOutside (SR T) s t := outSub h fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(aMK, aMK + 8 * 4096), by simp, le_rfl, le_rfl⟩

theorem leafK {s t : MachineState} (h : RegsPreserved leafClob s t) : ∀ r ∈ Reg.x25 :: .x26 :: KR, t.getReg r = s.getReg r := fun r hr => h r (by revert r; decide)

/-- **`m2_x`.** The usable left entries `xs` with their partners among `ur`. -/
theorem xS (hc : SrAt image b) (hT : TabOK T) {i rd k x : Nat} {s0 : MachineState} {F : List PEnt} {l r : PSt} {ur : List Nat} (G : KS T i s0 F l.es r.es) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hH : HlI s0 F l.es.length 0) (hR : Bkts 48 s0 (T.ub (2 * i + 1)) (T.eb (2 * i + 1)) (T.bt (2 * i + 1)) r.es ur) (hur : ∀ y ∈ ur, y < r.es.length) :
    ∀ (xs : List Nat) {s : MachineState} {es : List PEnt} {out : List Nat} {done : List (Nat × Nat)}, (∀ x ∈ xs, x < l.es.length) → s.pc = ad b 201 → UV T i rd s0 s es out →
    s.getReg .x27 = BitVec.ofNat 64 (hd1 xs) → Chain 48 s0 (T.eb (2 * i)) xs → Wds s aMK 4096 (fun _ => 0) → out.length ≤ T.cap i → UseI F done es out →
    (done ++ pairsP (T.bt (2 * i)) l r xs ur).Nodup →
    AmtP image s (useP c k x l r F ((pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length)) es out)
      (118 * xs.length + 36 * wlS F xs + cEnt * (T.cap i - out.length) + 1) fun t y m =>
      t.pc = ad b 251 ∧ UV T i rd s0 t y.1 y.2 ∧ Wds t aMK 4096 (fun _ => 0) ∧
      UseI F (done ++ (pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length)) y.1 y.2 ∧ y.1.length = es.length + m := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x120000 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hi := G.nd
  have i1 : 1 ≤ i := by have := hi.1; omega
  have t0 := hT.tip0.2
  have jn := G.jn
  have cp := G.cp
  have fc := G.cap
  have ex := hT.eb _ G.ndx
  have uy := hT.ub _ G.ndy
  have b20 := hT.bt _ G.ndx
  have beq := btKid hT G.ndx
  have x4 := G.x4
  have y4 := G.y4
  have rx := G.rx
  have rmF : F.length ≤ T.room i := by unfold Tab.room; rw [if_pos jn]; omega
  intro xs
  induction xs with
  | nil =>
    intro s es out done _ hpc hU r27 _ hW hn hI _
    obtain ⟨s1, r1, m1⟩ := u209 hc.search s hpc
    rw [r27, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at r1
    rw [show pairsP (T.bt (2 * i)) l r [] ur = [] from rfl, List.take_nil, useP, List.append_nil]
    have ho : out.length ≤ 8704 := by omega
    exact (AmtP.run r1.r (AmtP.pure (K := 0) ⟨r1.pc, hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1, fun k hk => (m1 _).trans (hW k hk), hI, rfl⟩)).mono (by omega)
      fun _ _ _ h => h
  | cons x0 xs ih =>
    intro s es out done hxs hpc hU r27 hC hW hn hI hnd
    have hx : x0 < l.es.length := hxs x0 List.mem_cons_self
    have ho : out.length ≤ 8704 := by omega
    obtain ⟨s1, r1, m1⟩ := u209 hc.search s hpc
    rw [r27, if_neg (fun e => by have := (wz (by simp only [hd1]; omega)).1 e; simp only [hd1] at this; omega)] at r1
    have U1 := hU.nop hT hi ho (fun r hr => r1.regs r (by revert r; decide)) m1
    obtain ⟨s2, r2, g14, m2⟩ := u210 hc.search s1 r1.pc
    have U2 := U1.nop hT hi ho (fun r hr => r2.regs r (by revert r; decide)) m2
    -- ms_mark
    obtain ⟨s3, r3, p3, ra3, k3, m3⟩ := callB hc 203 433 _ _ rfl rfl (by decide) s2 r2.pc
    have U3 := U2.nop hT hi ho (fun r hr => k3 r (by revert r; decide)) m3
    have v3 : s3.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [k3 _ (by decide), r2.keep _, r1.keep _, r27]; rfl
    obtain ⟨s4, n4, c4, l4, l4', R4, W4, p4, k4, o4⟩ := mark_on hc hT (F := F) U3.env hi U3.at_.1 p3 hx x4 v3 (by rw [k3 _ (by decide), g14]) (ny := 4096) le_rfl (by omega) rmF
      (fun e he => (G.ri e he).trans_le y4) (U3.node.ents.pre hI.pre).lws G.nodup (U3.hl hT hi (by omega) x4 hH) (fun k hk => by rw [m3, m2, m1]; exact hW k hk)
    rw [ra3, hc.search.even] at p4
    have U4 := U3.scr hT hi ho (leafK k4) (mkSR o4)
    have v4 : s4.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := (k4 _ (by decide)).trans v3
    -- ms_kids
    obtain ⟨s5, r5, g10, g11, m5⟩ := u212 hc.search s4 p4
    rw [v4, show BitVec.ofNat 64 (x0 + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x0 from sub8 _ (by decide)] at g10
    have U5 := U4.nop hT hi ho (fun r hr => r5.regs r (by revert r; decide)) m5
    obtain ⟨s6, r6, p6, ra6, k6, m6⟩ := callB hc 206 347 _ _ rfl rfl (by decide) s5 r5.pc
    have U6 := U5.nop hT hi ho (fun r hr => k6 r (by revert r; decide)) m6
    obtain ⟨s7, r7, f10, -, p7, k7, m7⟩ := kids_spec hc hT s6 i x0 0 p6 U6.env i1 jn U6.at_.1 ((k6 _ (by decide)).trans g10) ((k6 _ (by decide)).trans g11)
    rw [ra6, hc.search.even] at p7
    have U7 := U6.nop hT hi ho (fun r hr => k7 r (by revert r; decide)) m7
    -- the mask
    obtain ⟨s9, R9, p9, g5, g31, k9, m9⟩ : ∃ t, Run image s7 t 4 ∧ t.pc = ad b 211 ∧ t.getReg .x5 = BitVec.ofNat 64 (2 * i) ∧ t.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt (2 * i) - 1) ∧
        RegsPreserved [.x5, .x31] s7 t ∧ ∀ a, t.getMem a = s7.getMem a := by
      obtain ⟨s8, r8, h5, h31, m8⟩ := u215 hc.search s7 p7
      rw [U7.at_.1.1, shl1] at h5 r8
      rw [U7.env.s4, tn (by omega), tn (by omega)] at r8
      by_cases ht : 2 * i < T.tip0
      · rw [if_pos ht] at r8
        obtain ⟨a1, a2⟩ := kidW hT (U7.nop hT hi ho (fun r hr => r8.regs r (by revert r; decide)) m8).env i1 jn (e := 0) (w := 3) (by omega) (by omega) ((r8.keep _).trans U7.at_.1.2)
        obtain ⟨s9, r9, h31', m9⟩ := u218 hc.search s8 r8.pc a1
        have e31 := b20.2.2
        rw [if_pos ht] at e31
        exact ⟨s9, r8.r.seq r9.r, r9.pc, (r9.keep _).trans h5, h31'.trans (a2.trans e31), r8.regs.trans r9.regs (fun _ h => h) (by decide), fun a => (m9 a).trans (m8 a)⟩
      · rw [if_neg ht] at r8
        have e31 := b20.2.2
        rw [if_neg ht] at e31
        exact ⟨s8, r8.r.up (by omega), r8.pc, h5, by rw [h31, U7.env.s7, e31]; cases T.few <;> rfl, r8.regs, m8⟩
    have U9 := U7.nop hT hi ho (fun r hr => k9 r (by revert r; decide)) m9
    -- the bucket of the partners
    set v := (l.es.getD x0 default).v with hv
    set ys := inB (T.bt (2 * i + 1)) r.es ur (v.toNat % 2 ^ T.bt (2 * i + 1)) with hys
    have z9 : s9.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x0) := (k9 _ (by decide)).trans f10
    have v9 : s9.getMem (s9.getReg .x10) = nodeLo0 v := by
      rw [z9]; exact (valKid G.x hx (s := s9) fun z hz => U9.kid hT hi G.ndx (by omega) (Or.inr ⟨G.ndx, Or.inl ⟨by omega, by omega⟩⟩)).1
    obtain ⟨a5, w5⟩ := kidW hT U9.env i1 jn (e := 1) (w := 5) (by omega) (by omega) U9.at_.1.2
    obtain ⟨a7, w7⟩ := kidW hT U9.env i1 jn (e := 1) (w := 7) (by omega) (by omega) U9.at_.1.2
    have mlt : v.toNat % 2 ^ T.bt (2 * i + 1) < 2 ^ T.bt (2 * i + 1) := Nat.mod_lt _ (by positivity)
    have bA : (s9.getReg .x5 ||| 1#64) <<< ((s9.getMem (s9.getReg .x9 + 104#64)).toNat % 64) + s9.getMem (s9.getReg .x9 + 120#64) + (s9.getMem (s9.getReg .x10) &&& s9.getReg .x31) <<< 3 =
        BitVec.ofNat 64 (T.ub (2 * i + 1) + 8 * (v.toNat % 2 ^ T.bt (2 * i + 1))) := by
      rw [g5, or_one i (by omega), show s9.getMem (s9.getReg .x9 + 104#64) = _ from w5, show s9.getMem (s9.getReg .x9 + 120#64) = _ from w7, ubA hT G.ndy, v9, g31, bucket_no _ b20.1, ad8, beq]
    obtain ⟨sA, rA, gA, -, -, mA⟩ := u219 hc.search s9 p9 (by rw [bA]; exact ok (by omega) (by omega)) a7 a5 (by rw [z9]; exact ok (by omega) (by omega))
    have B0 := hR _ mlt
    rw [← hys] at B0
    have ysL : ∀ y ∈ ys, y < r.es.length := fun y hy => hur y (List.mem_filter.1 hy).1
    have h1 := hd1_lt ysL
    have h2 : hd1 ys.reverse ≤ r.es.length := hd1_lt fun y hy => ysL y (List.mem_reverse.1 hy)
    rw [bA, U9.kid hT hi G.ndy (by omega) (Or.inr ⟨G.ndy, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩), B0.1] at gA
    have UA := U9.nop hT hi ho (fun r hr => rA.regs r (by revert r; decide)) mA
    have aF : sA.getReg .x2 + 112#64 = BitVec.ofNat 64 (T.F + 112) := by rw [UA.env.sp]; exact ad8 _ 112
    obtain ⟨sB, rB, -, mB⟩ := u229 hc.search sA rA.pc (by rw [aF]; exact ok (by omega) (by omega))
    rw [aF, gA, lowHalf (by omega) (by omega)] at mB
    have oB := frOut hT (by omega) (by omega) mB
    have UB := UA.scr hT hi ho (fun r hr => rB.regs r (by revert r; decide)) (frSR oB)
    have vB : sB.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [rB.keep _, rA.keep _, k9 _ (by decide), k7 _ (by decide), k6 _ (by decide), r5.keep _, v4]
    have WB : Wds sB aMK 4096 (mark F x0) := Wds.out (s := sA) (fun k hk => by rw [mA, m9, m7, m6, m5]; exact W4 k hk) oB (by omega) (by omega)
    have pe : pairsP (T.bt (2 * i)) l r (x0 :: xs) ur = (ys.map fun y => (x0, y)) ++ pairsP (T.bt (2 * i)) l r xs ur := by
      rw [pairsP_cons]; congr 2
      rw [hys, beq]; unfold parts inB agree
      exact List.filter_congr fun y _ => Bool.beq_comm
    rw [pe] at hnd ⊢
    have Y := yS hc hT (rd := rd) (c := c) (k := k) (x := x) G hq hx ys (s := sB) (es := es) (out := out) (done := done) ysL rB.pc UB vB (by rw [mB, if_pos rfl]) B0.2 WB hn hI
      (hnd.sublist (by rw [← List.append_assoc]; exact List.sublist_append_left _ _))
    rw [take_pairs, useP_append, List.map_take]
    set A := (ys.map fun y => (x0, y)).take (T.cap i - out.length) with hA
    have Al : A.length = min (T.cap i - out.length) ys.length := by rw [hA, List.length_take, List.length_map]
    have Rb : Run image s sB (18 * (withL F x0).length + 64) := ((((((((((r1.r.seq r2.r).seq (Run.of r3 le_rfl le_rfl)).seq (Run.of R4 l4 l4')).seq r5.r).seq (Run.of r6 le_rfl le_rfl)).seq r7).seq R9).seq rA.r).seq
      rB.r)).up (by omega)
    have ws : wlS F (x0 :: xs) = (withL F x0).length + wlS F xs := by simp [wlS]
    have key := AmtP.run Rb (AmtP.bind Y (K2 := 18 * (withL F x0).length + 50 + (118 * xs.length + 36 * wlS F xs + cEnt * (T.cap i - (out.length + A.length)) + 1))
      (Q := fun t y m => t.pc = ad b 251 ∧ UV T i rd s0 t y.1 y.2 ∧ Wds t aMK 4096 (fun _ => 0) ∧
        UseI F (done ++ (A ++ (pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length - ys.length))) y.1 y.2 ∧ y.1.length = es.length + m)
      (j := fun x' => useP c k x l r F ((pairsP (T.bt (2 * i)) l r xs ur).take (T.cap i - out.length - ys.length)) x'.1 x'.2) ?_)
    · refine key.mono ?_ fun _ _ _ h => h
      rw [ws, List.length_cons]
      unfold cEnt
      omega
    rintro sC ⟨es', out'⟩ m ⟨pC, UC, vC, WC, IC, LC⟩
    dsimp only at UC IC LC ⊢
    have ol : out'.length = out.length + A.length := by rw [IC.len, List.length_append, hI.len]
    have ho' : out'.length ≤ 8704 := by omega
    -- clear the marks
    obtain ⟨sD, rD, gD, mD⟩ := u261 hc.search sC pC
    have UD := UC.nop hT hi ho' (fun r hr => rD.regs r (by revert r; decide)) mD
    obtain ⟨sE, rE, pE, raE, kE, mE⟩ := callB hc 243 433 _ _ rfl rfl (by decide) sD rD.pc
    have UE := UD.nop hT hi ho' (fun r hr => kE r (by revert r; decide)) mE
    have vE : sE.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := by rw [kE _ (by decide), rD.keep _, vC]
    obtain ⟨sG, nG, cG, lG, lG', RG, WG, pG, kG, oG⟩ := mark_off hc hT (F := F) UE.env hi UE.at_.1 pE hx x4 vE (by rw [kE _ (by decide), gD]) (ny := 4096) le_rfl (by omega) rmF
      (fun e he => (G.ri e he).trans_le y4) (UE.node.ents.pre IC.pre).lws (UE.hl hT hi (by omega) x4 hH) (fun k hk => by rw [mE, mD]; exact WC k hk)
    rw [raE, hc.search.even] at pG
    have UG := UE.scr hT hi ho' (leafK kG) (mkSR oG)
    have vG : sG.getReg .x27 = BitVec.ofNat 64 (x0 + 1) := (kG _ (by decide)).trans vE
    have e16 : sG.getReg .x9 + 16#64 = BitVec.ofNat 64 (T.row i + 8 * 2) := by rw [UG.at_.1.2]; exact ad8 _ 16
    obtain ⟨sH, rH, -, mH⟩ := u263 hc.search sG pG (by rw [e16]; exact rowOk hT hi (by omega))
    rw [e16, rowW hT UG.env hi (by omega), (hT.cap i hi).1, UG.s10] at rH
    have UH := UG.nop hT hi ho' (fun r hr => rH.regs r (by revert r; decide)) mH
    have RH : Run image sC sH (18 * (withL F x0).length + 24) := (((rD.r.seq (Run.of rE le_rfl le_rfl)).seq (Run.of RG lG lG')).seq rH.r).up (by omega)
    by_cases full : out'.length = T.cap i
    · rw [if_pos (by rw [full])] at rH
      have z0 : T.cap i - out.length - ys.length = 0 := by omega
      rw [z0, List.take_zero, List.append_nil, useP]
      exact (AmtP.run RH (AmtP.pure (K := 0) ⟨rH.pc, UH, fun k hk => (mH _).trans (WG k hk), IC, by omega⟩)).mono (by omega) fun _ _ _ h => h
    rw [if_neg (fun e => full ((weq (by omega) (by omega)).1 e))] at rH
    have Ay : A = ys.map fun y => (x0, y) := by rw [hA]; exact List.take_of_length_le (by rw [List.length_map]; omega)
    have Al' : A.length = ys.length := by rw [Ay, List.length_map]
    -- the next left entry
    obtain ⟨sI, rI, i10, i11, mI⟩ := u265 hc.search sH rH.pc
    rw [rH.keep .x27, vG, show BitVec.ofNat 64 (x0 + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x0 from sub8 _ (by decide)] at i10
    have UI := UH.nop hT hi ho' (fun r hr => rI.regs r (by revert r; decide)) mI
    obtain ⟨sJ, rJ, pJ, raJ, kJ, mJ⟩ := callB hc 248 347 _ _ rfl rfl (by decide) sI rI.pc
    have UJ := UI.nop hT hi ho' (fun r hr => kJ r (by revert r; decide)) mJ
    obtain ⟨sK, rK, k10, -, pK, kK, mK⟩ := kids_spec hc hT sJ i x0 0 pJ UJ.env i1 jn UJ.at_.1 ((kJ _ (by decide)).trans i10) ((kJ _ (by decide)).trans i11)
    rw [raJ, hc.search.even] at pK
    have UK := UJ.nop hT hi ho' (fun r hr => kK r (by revert r; decide)) mK
    have a16 : sK.getReg .x10 + 16#64 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x0 + 16) := by rw [k10]; exact ad8 _ 16
    obtain ⟨sL, rL, vL, mL⟩ := u268 hc.search sK pK (by rw [a16]; exact ok (by omega) (by omega))
    rw [a16, UK.kid hT hi G.ndx (by omega) (Or.inr ⟨G.ndx, Or.inl ⟨by omega, by omega⟩⟩), us_word, hC.1] at vL
    have UL := UK.nop hT hi ho' (fun r hr => rL.regs r (by revert r; decide)) mL
    have IH := ih (s := sL) (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) rL.pc UL vL hC.2 (fun k hk => by rw [mL, mK, mJ, mI, mH]; exact WG k hk) (by omega) IC
      (by rw [Ay, List.append_assoc]; exact hnd)
    rw [ol, ← Nat.sub_sub, Al'] at IH
    rw [Al', ← Nat.sub_sub]
    refine (AmtP.run ((((RH.seq rI.r).seq (Run.of rJ le_rfl le_rfl)).seq rK).seq rL.r) IH).mono (by omega) ?_
    rintro t' z m' ⟨w1, w2, w3, w4, w5⟩
    exact ⟨w1, w2, w3, by rw [List.append_assoc] at w4; exact w4, by omega⟩

/-- **`m2_go` to `m2_lists`.** -/
theorem useS (hc : SrAt image b) (hT : TabOK T) {i rd k x : Nat} {s : MachineState} {F : List PEnt} {l r : PSt} {ul ur : List Nat} (G : KS T i s F l.es r.es) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hpc : s.pc = ad b 194) (hE : Env T s) (hA : AtS T s i F.length) (hN : NodeL T s i rd F) (hH : HlI s F l.es.length 0) (hZ : Wds s aMK 4096 fun _ => 0)
    (hL : Bkt 48 s (T.ub (2 * i)) (T.eb (2 * i)) ul) (hul : ∀ y ∈ ul, y < l.es.length) (nul : ul.Nodup)
    (hR : Bkts 48 s (T.ub (2 * i + 1)) (T.eb (2 * i + 1)) (T.bt (2 * i + 1)) r.es ur) (hur : ∀ y ∈ ur, y < r.es.length) (nur : ur.Nodup) :
    AmtP image s (useP c k x l r F ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)) F []) (118 * ul.length + 36 * F.length + cEnt * T.cap i + 10) fun t y m =>
      t.pc = ad b 251 ∧ UV T i rd s t y.1 y.2 ∧ Wds t aMK 4096 (fun _ => 0) ∧ UseI F ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)) y.1 y.2 ∧ y.1.length = F.length + m := by
  have i1 : 1 ≤ i := by have := G.nd.1; omega
  have x4 := G.x4
  have ux := hT.ub _ G.ndx
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨a5, w5⟩ := kidW hT hE i1 G.jn (e := 0) (w := 5) (by omega) (by omega) hA.1.2
  obtain ⟨a7, w7⟩ := kidW hT hE i1 G.jn (e := 0) (w := 7) (by omega) (by omega) hA.1.2
  have bA : s.getReg .x8 <<< 1 <<< ((s.getMem (s.getReg .x9 + 104#64)).toNat % 64) + s.getMem (s.getReg .x9 + 120#64) = BitVec.ofNat 64 (T.ub (2 * i)) := by
    rw [hA.1.1, shl1, show s.getMem (s.getReg .x9 + 104#64) = _ from w5, show s.getMem (s.getReg .x9 + 120#64) = _ from w7]; exact ubA hT G.ndx
  obtain ⟨t, r1, -, -, h26, h27, m1⟩ := u200 hc.search s hpc (by rw [bA]; exact ok (by omega) (by omega)) a7 a5
  have h1 := hd1_lt hul
  have h2 : hd1 ul.reverse ≤ l.es.length := hd1_lt fun y hy => hul y (List.mem_reverse.1 hy)
  rw [bA, hL.1, lowHalf (by omega) (by omega)] at h27
  have U : UV T i rd s t F [] := by
    have hu : MemEqOutside (UR T i) s t := fun a _ => m1 a
    exact ⟨hu, hE.ur hT G.nd (fun r hr => r1.regs r (by revert r; decide)) hu, ⟨⟨(r1.keep _).trans hA.1.1, (r1.keep _).trans hA.1.2⟩, (r1.keep _).trans hA.2.1, (r1.keep _).trans hA.2.2⟩,
      hN.frameB G.nd fun a _ => m1 _, h26, Arr.nil _ _, fun r h => r1.regs r (by revert r; decide)⟩
  have X := xS hc hT (rd := rd) (c := c) (k := k) (x := x) G hq hH hR hur ul (s := t) (es := F) (out := []) (done := []) hul r1.pc U h27 hL.2 (fun k hk => (m1 _).trans (hZ k hk)) (Nat.zero_le _)
    (UseI.init G.nodup) (by rw [List.nil_append]; exact nodup_pairsP nul nur)
  rw [List.length_nil, Nat.sub_zero, List.nil_append] at X
  exact (AmtP.run r1.r X).mono (by have := wlS_le (F := F) nul; omega) fun _ _ _ h => h

/-- **`m2_full` to `m2_lists`.** -/
theorem use_stmt (hc : SrAt image b) : UseStmt image b := by
  intro T c i k x rd l r nl nr ul ur F st q s hT hL hE hi jn hq hpc hA hZ hN hI hl hr cx ex ey rx ry uL ltL ndL uR ltR ndR
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q0 : aHL = 0x118000 := rfl
  have q1 : aMK = 0x120000 := rfl
  have q2 : aES = 0x128000 := rfl
  have q3 : aHN = 0x17e000 := rfl
  have i2 := hi.1
  have t0 := hT.tip0.2
  have F0 := hT.F
  have e0 := hT.eb i hi
  have lb0 := hT.lb i hi
  have ndx := kidNd (T := T) (by omega : 1 ≤ i) jn 0 (by omega)
  have ndy := kidNd (T := T) (by omega : 1 ≤ i) jn 1 (by omega)
  rw [Nat.add_zero] at ndx
  have kx := hL.kid _ ndx (by omega)
  have ky := hL.kid _ ndy (by omega)
  have cp := hL.cap i hi jn
  have fc := hI.len
  have rmF : F.length ≤ T.room i := by unfold Tab.room; rw [if_pos jn]; omega
  have hli : ∀ e ∈ F, e.li < l.es.length ∧ e.ri < r.es.length := fun e he => by
    have := hI.rng (ixs e) (List.mem_append_left _ (List.mem_map_of_mem he))
    unfold ixs at this; dsimp only at this; omega
  -- `m2_full`
  obtain ⟨u, n, κ, h1, h2, R, pu, hH, w8, ku, ou⟩ := full_spec hc hT hE hi jn hA hpc cx (by omega) (by omega) rmF (fun e he => (hli e he).1) hN.ents.lws
  have far : ∀ a < MEMORY_BYTES, (a < 0x118000 ∨ 0x190000 ≤ a) → (a < Tab.sa i + 8 ∨ Tab.sa i + 16 ≤ a) → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha g1 g2 =>
    outB ou ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have kid : ∀ j, T.Nd j → i ≠ j → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj hij a ha => by
    have rg := Own.rangeB hT hj.2 ha
    have no : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun h => hij (hT.sep i j a (by omega) hi.2 (by have := hj.1; omega) hj.2 (Or.inl h) ha)
    refine far a (by omega) ?_ (by omega)
    have j2 := hj.2
    rcases ha with ha | ⟨_, ha | ha | ha⟩
    · unfold Tab.sa at ha; omega
    · have := hT.eb j hj; omega
    · have := hT.lb j hj; omega
    · have := hT.ub j hj; omega
  have EB : ∀ j, T.Nd j → i ≠ j → ∀ m ≤ T.room j, Eqr s u (T.eb j) (T.eb j + 24 * m) := fun j hj hij m hm a g1 g2 => kid j hj hij a (Or.inr ⟨hj, Or.inl ⟨g1, by omega⟩⟩)
  have UB : ∀ j, T.Nd j → i ≠ j → Eqr s u (T.ub j) (T.ub j + 8 * 2 ^ T.bt j) := fun j hj hij a g1 g2 => kid j hj hij a (Or.inr ⟨hj, Or.inr (Or.inr ⟨g1, g2⟩)⟩)
  have sai : Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have sal : 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  have Eu : Env T u := hE.frameB hT (fun r hr => ku r (by revert r; decide)) fun a ha _ g => far a ha (by omega) (by unfold Tab.sa; omega)
  have Au : AtS T u i F.length := ⟨⟨(ku _ (by decide)).trans hA.1.1, (ku _ (by decide)).trans hA.1.2⟩, (ku _ (by decide)).trans hA.2.1, (ku _ (by decide)).trans hA.2.2⟩
  have Nu : NodeL T u i rd F := hN.congr (far _ (by omega) (by omega) (by omega)) (fun a g1 g2 => far a (by omega) (by omega) (by omega)) (fun a g1 g2 => far a (by omega) (by omega) (by omega))
  have Zu : Wds u aMK 4096 fun _ => 0 := fun j hj => (outB ou (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (hZ j hj)
  have nF : (F.map ixs).Nodup := (List.nodup_append'.1 hI.nodup).1
  have G : KS T i u F l.es r.es := ⟨hi, jn, ex.congr (EB _ ndx (by omega) _ rx), ey.congr (EB _ ndy (by omega) _ ry), rx, ry, by omega, by omega, fc, cp, nF, fun e he => (hli e he).1, fun e he => (hli e he).2⟩
  unfold UseB at uL uR
  rw [if_pos (by omega)] at uL
  rw [if_neg (by omega)] at uR
  have p1 : 0 < 2 ^ T.bt (2 * i) := by positivity
  have BL : Bkt 48 u (T.ub (2 * i)) (T.eb (2 * i)) ul := ⟨(UB _ ndx (by omega) _ le_rfl (by omega)).trans uL.1, uL.2.congr fun k hk => fld_congr (EB _ ndx (by omega) _ rx) (ltL k hk)⟩
  have BR := uR.congr (EB _ ndy (by omega) _ ry) (UB _ ndy (by omega)) ltR
  have X := useS hc hT (rd := rd) (c := c) (k := k) (x := x) G hq pu Eu Au Nu hH Zu BL ltL ndL BR ltR ndR
  refine Amt.mono (AmtP.run (Run.of R h1 h2) X) (by omega) ?_
  rintro t ⟨es', out⟩ _ m - ⟨pt, U, Zt, I, L⟩
  dsimp only at U I L ⊢
  have dl : ((pairsP (T.bt (2 * i)) l r ul ur).take (T.cap i)).length ≤ T.cap i := by rw [List.length_take]; omega
  have ol := I.len
  refine ⟨pt, U.env, fun r hr => ?_, (outSub ou fun r hr => ?_).trans (outSub U.chg fun r hr => ?_), U.at_, Zt, U.node, ?_, U.s10, U.arr, I.nodup ((nodup_pairsP ndL ndR).sublist (List.take_sublist _ _)),
    fun j hj => I.lt hj, L, by have := I.size; omega, by omega⟩
  · by_cases g : r ∈ [Reg.x3, .x4]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at g
      rcases g with rfl | rfl <;> exact (U.reg _ (by decide)).trans (ku _ (by decide))
    · cases r <;> first | rfl | exact absurd (by decide) hr | exact absurd (by decide) g | exact U.env.sp.trans hE.sp.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(Tab.sa i, Tab.sa i + 16), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩
    · exact ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩
    · exact ⟨(Tab.sa i, Tab.sa i + 16), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0x118000, 0x190000), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, le_rfl, le_rfl⟩
  · exact (outB U.chg (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans w8

end ShrincsGolfCandidate.S2769.Machine.Sr
