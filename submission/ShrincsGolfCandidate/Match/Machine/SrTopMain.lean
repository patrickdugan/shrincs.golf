import ShrincsGolfCandidate.Match.Machine.SrTopPick
import ShrincsGolfCandidate.Match.Machine.SrLink

/-! # Tree search, part 6 (`SrTopMain.lean`): `m2_root`, the second phase from the root, the return, and the top theorem -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### `m2_root` -/

theorem sllE {a w : Word} (h : w.toNat < 64) : BinOp.sll.eval a w = a <<< w.toNat := by
  simp only [BinOp.eval, Nat.mod_eq_of_lt h]

theorem hd1_lt {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : hd1 L < 2 ^ 16 := by
  cases L with
  | nil => decide
  | cons x L => have := h x (List.mem_cons_self ..); simp only [hd1]; omega

/-- First index of a bucket. -/
theorem lo32 {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : (BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse) <<< 32) >>> 32 = BitVec.ofNat 64 (hd1 L) := by
  have h1 := hd1_lt h hn
  have h2 := hd1_lt (L := L.reverse) (fun x hx => h x (List.mem_reverse.1 hx)) hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem hd1_zero {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : BitVec.ofNat 64 (hd1 L) = 0#64 ↔ L = [] := by
  have h1 := hd1_lt h hn
  cases L with
  | nil => simp [hd1]
  | cons x L =>
    simp only [hd1] at h1 ⊢
    refine ⟨fun e => ?_, fun e => by cases e⟩
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat] at this
    have h0 : (0#64 : Word).toNat = 0 := rfl
    omega

theorem fld48 (w : Word) : w >>> 48 = BitVec.ofNat 64 (w.toNat / 2 ^ 48 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

abbrev rtCl : List Reg := [.x1, .x5, .x6, .x10, .x11, .x27, .x28, .x29, .x30, .x31]
abbrev rtW (T : Tab) : List (Nat × Nat) := [(T.hp + 88, T.hp + 96), (T.hp + 120, T.hp + 128)]

/-- The row of nodes 2 and 3, read from the root. -/
theorem row1 {s : MachineState} (E : Env T s) (A : AtN T s 1) {j : Nat} (hj : j < 8) : s.getReg .x9 + BitVec.ofNat 64 (64 + 8 * j) = BitVec.ofNat 64 (T.tb + 64 * 1 + 8 * j) ∧
    s.getMem (BitVec.ofNat 64 (T.tb + 64 * 1 + 8 * j)) = T.w 1 j :=
  ⟨by rw [A.2, show T.row 1 = T.tb from rfl, ad8]; congr 1; omega, E.tab 1 (by decide) j hj⟩

theorem rootL (hc : SrAt image b) (hT : TabOK T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {l r : PSt} {R : List Nat} : ∀ (L : List Nat) {s : MachineState}, s.pc = ad b 296 → Env T s → AtN T s 1 → s.getReg .x27 = BitVec.ofNat 64 (hd1 L) →
    EntsAt s (T.eb 2) l.es → l.es.length ≤ T.room 2 → (∀ x ∈ L, x < l.es.length) → Chain 48 s (T.eb 2) L → Bkts 48 s (T.ub 3) (T.eb 3) (T.bt 3) r.es R → (∀ y ∈ R, y < T.room 3) →
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 48 * L.length + 2 ∧ SafeSteps image s n' k' u ∧ RegsPreserved rtCl s u ∧ MemEqOutside (rtW T) s u ∧
      match (pairsP (T.bt 3) l r L R).head? with
      | none => u.pc = ad b 321 ∧ u.getReg .x10 = 0#64
      | some p => u.pc = ad b 82 ∧ gm u (T.hp + 88) = BitVec.ofNat 64 p.1 ∧ gm u (T.hp + 120) = BitVec.ofNat 64 p.2 := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  have r2 := (hT.cap 2 nd2).2.2
  have r3 := (hT.cap 3 nd3).2.2
  obtain ⟨e8, e0, e1⟩ := (hT.eb 2 nd2).2
  obtain ⟨uu, u8, u0, u1⟩ := hT.ub 3 nd3
  have b3 := hT.bt 3 nd3
  rw [if_pos (by omega)] at b3
  obtain ⟨hp8, hp1⟩ := hT.hp
  have htb := hT.tb
  have hF := hT.F
  have sh := hT.sh 3 nd3
  have lg : Nat.log2 3 = 1 := by decide
  rw [lg] at uu b3 sh
  intro L
  induction L with
  | nil =>
    intro s hpc E A h27 _ _ _ _ _ _
    obtain ⟨t, h1, e10, m1⟩ := tQ1 hc.search s hpc
    rw [if_pos (show s.getReg .x27 = 0#64 from h27)] at h1
    exact ⟨t, 2, 2, le_rfl, by omega, h1.run, h1.regs.mono (by simp), fun a _ => m1 a, h1.pc, e10⟩
  | cons x L ih =>
    intro s hpc E A h27 en hl hx ch bk hR
    have xl := hx x (List.mem_cons_self ..)
    obtain ⟨s1, h1, -, m1⟩ := tQ1 hc.search s hpc
    rw [if_neg (by rw [h27, hd1_zero hx (by omega)]; exact List.cons_ne_nil _ _)] at h1
    obtain ⟨s2, h2, a10, a11, m2⟩ := tQ2 hc.search s1 h1.pc
    rw [h1.keep .x27, h27] at a10
    have a10 := a10.trans (dec1 x)
    obtain ⟨s3, q3, p3, ra3, g3, m3⟩ := SearchAt.callS (i := 300) hc.search rfl rfl s2 h2.pc
    have p3' : s3.pc = ad b 347 := by rw [p3]; unfold ad; rw [BitVec.add_assoc]; rfl
    have k3 : ∀ q ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s3.getReg q = s.getReg q := fun q hq => by rw [g3 q (by revert q; decide), h2.regs q (by revert q; decide), h1.regs q (by revert q; decide)]
    have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
    have E3 : Env T s3 := Env.out (rs := []) E hT (fun q hq => k3 q (by revert q; decide)) (fun a _ => M3 a) (by simp) (by simp)
    have A3 : AtN T s3 1 := ⟨(k3 _ (by simp)).trans A.1, (k3 _ (by simp)).trans A.2⟩
    obtain ⟨s4, ⟨n4, k4, nk4, kk4, q4⟩, b10, -, p4, g4, m4⟩ := kids_spec hc hT s3 1 x 0 p3' E3 le_rfl (by omega) A3 ((g3 _ (by decide)).trans a10) ((g3 _ (by decide)).trans a11)
    rw [ra3, hc.search.even] at p4
    have k4' : ∀ q ∈ [Reg.x2, .x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s4.getReg q = s.getReg q := fun q hq => by rw [g4 q (by revert q; decide), k3 q hq]
    have M4 : ∀ a, s4.getMem a = s.getMem a := fun a => (m4 a).trans (M3 a)
    have E4 : Env T s4 := Env.out (rs := []) E hT (fun q hq => k4' q (by revert q; decide)) (fun a _ => M4 a) (by simp) (by simp)
    have A4 : AtN T s4 1 := ⟨(k4' _ (by simp)).trans A.1, (k4' _ (by simp)).trans A.2⟩
    obtain ⟨⟨v0, -, -⟩, -⟩ := en x xl
    obtain ⟨o3, w3⟩ := row1 E4 A4 (j := 3) (by decide)
    obtain ⟨o5, w5⟩ := row1 E4 A4 (j := 5) (by decide)
    obtain ⟨o7, w7⟩ := row1 E4 A4 (j := 7) (by decide)
    change s4.getReg .x9 + 88#64 = _ at o3
    change s4.getReg .x9 + 104#64 = _ at o5
    change s4.getReg .x9 + 120#64 = _ at o7
    have b10 : s4.getReg .x10 = BitVec.ofNat 64 (T.eb 2 + 24 * x) := b10
    set z := (l.es.getD x default).v.toNat % 2 ^ T.bt 3 with hz
    have z1 : z < 2 ^ T.bt 3 := Nat.mod_lt _ (by positivity)
    have ad : BinOp.sll.eval 3#64 (s4.getMem (s4.getReg .x9 + 104#64)) + s4.getMem (s4.getReg .x9 + 120#64) + (s4.getMem (s4.getReg .x10) &&& s4.getMem (s4.getReg .x9 + 88#64)) <<< 3 = BitVec.ofNat 64 (T.ub 3 + 8 * z) := by
      rw [o5, w5, o7, w7, o3, w3, b10, M4, show s.getMem (BitVec.ofNat 64 (T.eb 2 + 24 * x)) = _ from v0, sllE sh, b3.2.2, bucket_no _ b3.1]
      rw [show (3#64 : Word) = BitVec.ofNat 64 3 from rfl, uu, ad8]
    obtain ⟨s5, h5, c5, c11, m5⟩ := tQ3 hc.search s4 p4 (by rw [b10]; exact ok (by omega) (by omega)) (by rw [o3]; exact ok (by omega) (by omega)) (by rw [o5]; exact ok (by omega) (by omega))
      (by rw [o7]; exact ok (by omega) (by omega)) (by rw [ad]; exact ok (by omega) (by omega))
    have inR : ∀ y ∈ inB (T.bt 3) r.es R z, y < T.room 3 := fun y hy => hR y (List.mem_of_mem_filter hy)
    have bw := lo32 inR r3
    rw [← (bk z z1).1, ← M4, ← ad] at bw
    rw [bw] at c5 c11
    have r19 : s5.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [h5.keep .x19, k4' _ (by simp), E.s3]
    obtain ⟨s6, h6, m6⟩ := tQ4 hc.search s5 h5.pc (by rw [r19, ad8]; exact ok (by omega) (by omega)) (by rw [r19, ad8]; exact ok (by omega) (by omega))
    rw [r19, ad8, ad8, h5.keep .x27, k4' _ (by simp), h27] at m6
    have d10 : s6.getReg .x10 = BitVec.ofNat 64 (T.eb 2 + 24 * x) := by rw [h6.keep .x10, h5.keep .x10, b10]
    obtain ⟨s7, h7, c27, m7⟩ := tQ5 hc.search s6 h6.pc (by rw [d10, ad8]; exact ok (by omega) (by omega))
    have o7' : MemEqOutside (rtW T) s s7 := out_of (ws := [T.hp + 88, T.hp + 120]) (fun a ha => by
        rw [m7, m6, if_neg (ha _ (by simp)), if_neg (ha _ (by simp)), m5, M4])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
    have keep : ∀ a, a ≤ MEMORY_BYTES → 0x110000 ≤ a → gm s7 a = gm s a := fun a h1 h2 => out_at o7' h1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    have g7 : RegsPreserved rtCl s s7 := ((((((h1.trans h2 rtCl).regs.trans g3 (c := rtCl) (by decide) (by decide)).trans g4 (c := rtCl) (by decide) (by decide)).trans h5.regs (c := rtCl) (by decide) (by decide)).trans h6.regs (c := rtCl)
      (by decide) (by decide)).trans h7.regs (c := rtCl) (by decide) (by decide))
    have c27 : s7.getReg .x27 = BitVec.ofNat 64 (hd1 L) := by
      rw [c27, d10, ad8, ← m7, show s7.getMem (BitVec.ofNat 64 (T.eb 2 + 24 * x + 16)) = _ from keep (T.eb 2 + 24 * x + 16) (by omega) (by omega), fld48]
      exact congrArg _ ch.1
    have run := (h1.run.trans (h2.run.trans (q3.trans (q4.trans (h5.run.trans (h6.run.trans h7.run))))))
    have hd : pairsP (T.bt 3) l r (x :: L) R = (inB (T.bt 3) r.es R z).map (fun y => (x, y)) ++ pairsP (T.bt 3) l r L R := by
      unfold pairsP inB
      rw [List.flatMap_cons]
      congr 2
      refine List.filter_congr fun y _ => ?_
      rw [hz]
      unfold agree PSt.at'
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    have c75 : s6.getReg .x5 = BitVec.ofNat 64 (hd1 (inB (T.bt 3) r.es R z)) := by rw [h6.keep .x5, c5]
    cases hi : inB (T.bt 3) r.es R z with
    | nil =>
      rw [if_pos (by rw [c75, hi]; rfl)] at h7
      rw [hi, List.map_nil, List.nil_append] at hd
      obtain ⟨u, n', k', a1, a2, a3, a4, a5, a6⟩ := ih h7.pc (Env.out E hT (fun q hq => g7 q (by revert q; decide)) o7'
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)) ⟨(g7 _ (by decide)).trans A.1, (g7 _ (by decide)).trans A.2⟩ c27
        (EntsAt.same en fun j hj w hw => keep _ (by omega) (by omega)) hl (fun j hj => hx j (List.mem_cons_of_mem _ hj))
        (chain_of (fun k hk => by
          have := hx k (List.mem_cons_of_mem _ hk)
          unfold fld lw
          rw [show s7.getMem (BitVec.ofNat 64 (T.eb 2 + 24 * k + 16)) = _ from keep (T.eb 2 + 24 * k + 16) (by omega) (by omega)]) ch.2)
        (fun w hw => ⟨(keep (T.ub 3 + 8 * w) (by omega) (by omega)).trans (bk w hw).1, chain_of (fun k hk => by
          have := hR k (List.mem_of_mem_filter hk)
          have := (hT.eb 3 nd3).2
          unfold fld lw
          rw [show s7.getMem (BitVec.ofNat 64 (T.eb 3 + 24 * k + 16)) = _ from keep (T.eb 3 + 24 * k + 16) (by omega) (by omega)]) (bk w hw).2⟩) hR
      rw [hd]
      exact ⟨u, _, _, by omega, by rw [List.length_cons]; omega, run.trans a3, g7.trans a4 (by simp) (by simp), o7'.trans a5, a6⟩
    | cons y ys =>
      rw [if_neg (by rw [c75, hd1_zero inR r3, hi]; exact List.cons_ne_nil _ _)] at h7
      obtain ⟨u, h8, m8⟩ := tQ6 hc.search s7 h7.pc
      rw [hd, hi]
      refine ⟨u, _, _, by omega, by rw [List.length_cons]; omega, run.trans h8.run, g7.trans h8.regs (by simp) (by simp), fun a ha => (m8 a).trans (o7' a ha), h8.pc, ?_, ?_⟩
      · change u.getMem _ = _
        rw [m8, m7, m6, if_pos rfl]; exact dec1 x
      · change u.getMem _ = _
        rw [m8, m7, m6, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl, c11, hi]; exact dec1 y

/-! ### Frames between the parts -/

theorem sub_ne {j : Nat} (h2 : Sub 2 j) (h3 : Sub 3 j) : False := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨d, hd⟩ := h3
  have e1 := Nat.div_add_mod j (2 ^ a)
  have e2 := Nat.div_add_mod j (2 ^ d)
  have l1 := Nat.mod_lt j (Nat.two_pow_pos a)
  have l2 := Nat.mod_lt j (Nat.two_pow_pos d)
  rw [ha] at e1
  rw [hd] at e2
  rcases lt_trichotomy a d with h | rfl | h
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt h); rw [Nat.succ_eq_add_one, pow_succ] at this; omega
  · omega
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt h); rw [Nat.succ_eq_add_one, pow_succ] at this; omega

/-- The lazy lists of one child stay when the second phase works in the other one. -/
theorem lazy_keep (hT : TabOK T) {t : Tr} {st : PSt} {i k x rd : Nat} {s u : MachineState} {S : Nat → Prop} (f : Fits T c t i k x) (i2 : 2 ≤ i) (la : LazyAt T s t i rd st) (h : ChgW T S s u) (hS : ∀ j, Sub i j → ¬ S j) :
    LazyAt T u t i rd st := LazyAt.mark (ge2 i2) la fun j es hj => by
  obtain ⟨j1, j2, j3⟩ := AtE.nd f la hj
  have nd : T.Nd j := ⟨by omega, j2⟩
  obtain ⟨rd', N⟩ := LazyAt.node (by omega) la hj (by omega)
  exact ⟨fun z hz => keep_own hT h (by omega) j2 (hS j j3) (.inl ⟨by omega, by omega⟩), fun _ => keep_node hT h nd (hS j j3) N.room⟩

theorem ent_keep (hT : TabOK T) {t : Tr} {st : PSt} {i k x : Nat} {s u : MachineState} {S : Nat → Prop} (f : Fits T c t i k x) (i2 : 2 ≤ i) (w : Wf t st) (en : EntT T s i st) (h : ChgW T S s u) (hS : ∀ j, Sub i j → ¬ S j) :
    EntT T u i st := EntT.same en (fun j es hj _ y hy z hz => by
  obtain ⟨j1, j2, j3⟩ := AtE.nd' f w hj
  have nd : T.Nd j := ⟨by omega, j2⟩
  have := (EntT.node i2 en hj).2
  exact keep_own hT h (by omega) j2 (hS j j3) (.inr ⟨nd, .inl ⟨by omega, by omega⟩⟩)) i2

/-- Lists of the lazy phase. -/
theorem small_of : ∀ {t : Tr} {st : PSt} {i k x j : Nat} {es : List PEnt}, Fits T c t i k x → 2 ≤ i → Even t st → AtE st i j es → es.length ≤ cc T j
  | .tip _, .tip _, _, _, _, _, _, f, _, e, h => by
    obtain ⟨rfl, rfl⟩ := h
    have e : List.length _ ≤ _ := e
    rw [cc, if_neg (by have := f.1; omega), ← f.2.2.1]; exact e
  | .join .., .join .., i, _, _, _, _, f, i2, e, h => by
    obtain ⟨f1, f2, f3, -, -, fl, fr⟩ := f
    rcases h with ⟨rfl, rfl⟩ | h | h
    · rw [cc, if_pos f2, ← (f3 (by omega)).1]; exact e.1
    · exact small_of fl (by omega) e.2.2.2.1 h
    · exact small_of fr (by omega) e.2.2.2.2 h
  | .tip _, .join .., _, _, _, _, _, _, _, e, _ => e.elim
  | .join .., .tip _, _, _, _, _, _, _, _, e, _ => e.elim

/-! ### At most `cap` usable entries -/

theorem path_triv {α : Type} (oa : OracleComp HashSpec α) : PathInv (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact trivial
  | query_bind q k ih => exact fun v => ih v

theorem use_len (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat), PathInv (fun y : List PEnt × List Nat => y.2.length ≤ out.length + ps.length) (useP c k i l r F ps es out)
  | [], _, _ => le_rfl
  | p :: ps, es, out => by
    unfold useP
    split
    · exact PathInv.mono (use_len c k i l r F ps _ _) fun _ h => by simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
    · exact PathInv.bind path_ask fun e _ => PathInv.mono (use_len c k i l r F ps _ _) fun _ h => by simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega

theorem batch_len (c : Ctx) : ∀ (t : Tr) (k i : Nat) (st : PSt), Wf t st → PathInv (fun y : PSt × Nat × List Nat => y.2.2.length ≤ t.cap) (batchP c t k i st)
  | .tip r, k, i, .tip es, w => by
    rw [batchP]
    refine PathInv.bind (tips_wf c k i _ es w.2) fun es' h => ?_
    have h1 := h.1
    have h2 := w.1
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range, Tr.cap]; omega
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [batchP]
    refine PathInv.bind (batch_wf c tl _ _ l w.2.2.1) fun ⟨l', nl, ul⟩ _ => PathInv.bind (batch_wf c tr _ _ r w.2.2.2) fun ⟨r', nr, ur⟩ _ => ?_
    refine PathInv.bind (path_triv _) fun F _ => PathInv.bind (use_len c k i _ _ F _ _ _) fun o ho => ?_
    refine (List.length_filter_le _ _).trans (ho.trans ?_)
    rw [List.length_nil, Nat.zero_add, List.length_take, Tr.cap]; omega
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

/-! ### The second phase from the root -/

theorem Amt.inv {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : Amt image s i K Q) (hP : PathInv P i) :
    Amt image s i K fun t a k m => Q t a k m ∧ P a :=
  (SafeSimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, p⟩ _ => ⟨k, h0, h1, h2, h3, p⟩

/-- All that the search writes after its entry. -/
abbrev WrH (T : Tab) : List (Nat × Nat) := Wr T ++ [(T.hp + 64, T.hp + 64 * T.tip0)]

/-- The end of a search: at `ms_ret` with the answer. -/
structure Fin (T : Tab) (b : Word) (s u : MachineState) (y : Option (VT × VT)) : Prop where
  pc : u.pc = ad b 321
  sp : u.getReg .x2 = s.getReg .x2
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (WrH T) s u
  res : match y with
    | none => u.getReg .x10 = 0#64
    | some p => u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3

theorem hp_sep (hT : TabOK T) (hb : T.F + 144 ≤ T.tb) {x y : Nat} (hx : 64 ≤ x) (hy : y ≤ 64 * T.tip0) : (∀ r ∈ [(T.hp + x, T.hp + y)], T.tb + 640 ≤ r.1 ∨ r.2 ≤ T.tb) ∧
    ∀ r ∈ [(T.hp + x, T.hp + y)], T.hp + 128 * T.tip0 ≤ r.1 ∨ r.2 ≤ T.hp + 64 * T.tip0 := by
  have := hT.F
  have := hT.hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  omega

/-- What the second phase starts from. -/
structure Rdy (T : Tab) (tl tr : Tr) (l r : PSt) (s : MachineState) : Prop where
  ll : LazyAt T s tl 2 l.es.length l
  lr : LazyAt T s tr 3 r.es.length r
  el : Even tl l
  er : Even tr r
  pl : Pd tl l
  pr : Pd tr r
  wl : Wf tl l
  wr : Wf tr r
  mz : MarkZ s

/-- Own cycles besides the two subtrees. -/
def moveC (T : Tab) (tl : Tr) : Nat := 48 * tl.cap + 35 + 74 * T.tip0

/-- The state at 290: nodes 2 and 3 are complete. `chg`: the state words of node 1 are unchanged. -/
structure Two (T : Tab) (b : Word) (tl tr : Tr) (l r : PSt) (ul ur : List Nat) (s u : MachineState) : Prop where
  pc : u.pc = ad b 290
  env : Env T u
  at1 : AtN T u 1
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (Wr T) s u
  chg : ChgW T (fun j => Sub 2 j ∨ Sub 3 j) s u
  wl : Wf tl l
  wr : Wf tr r
  ulL : ∀ j ∈ ul, j < l.es.length
  urL : ∀ j ∈ ur, j < r.es.length
  ulC : ul.length ≤ tl.cap
  entL : EntT T u 2 l
  entR : EntT T u 3 r
  hdU : gm u (T.ub 2) = BitVec.ofNat 64 (hd1 ul + 2 ^ 32 * hd1 ul.reverse)
  chU : Chain 48 u (T.eb 2) ul
  bkU : Bkts 48 u (T.ub 3) (T.eb 3) (T.bt 3) r.es ur

/-- **The second phase of nodes 2 and 3** (117 to 312). For any flag. -/
theorem batch2 (hc : SrAt image b) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTop image b cL W) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {l r : PSt} {s : MachineState} (E : Env T s) (R : Rdy T tl tr l r s) (w1 : cL * tot l ≤ W T tl 2) (w2 : cL * tot r ≤ W T tr 3) (r9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (hpc : s.pc = ad b 113) :
    Amt image s (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure (l', ul, r', ur)) ((W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + 16) fun u y κ m =>
        Two T b tl tr y.1 y.2.2.1 y.2.1 y.2.2.2 s u ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot l + tot r) ≤ W T tl 2 + W T tr 3 + 16 := by
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨-, -, -, fb, -, fl, fr⟩ := f
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  have hp := hT.hp
  -- 117 to 118 at node 2
  obtain ⟨s1, h1, a8, m1⟩ := tS hc.search s hpc
  have a9 := (h1.keep .x9).trans r9
  obtain ⟨s2, h2, m2⟩ := tD hc.search s1 h1.pc
  have c2 : (s1.getReg .x8).toNat < (s1.getReg .x20).toNat := by
    rw [a8, h1.keep .x20, E.s4, tn (by omega), tn (by omega)]; omega
  rw [if_pos c2] at h2
  obtain ⟨s3, h3, d8, d9, m3⟩ := tD2 hc.search s2 h2.pc
  have g3 : RegsPreserved [.x8, .x9] s s3 := ((h1.trans h2 [.x8, .x9]).trans h3 [.x8, .x9]).regs
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have E3 : Env T s3 := Env.out (rs := []) E hT (fun q hq => g3 q (by revert q; decide)) (fun a _ => M3 a) (by simp) (by simp)
  have A3 : AtN T s3 2 := ⟨by rw [d8, h2.keep .x8, a8]; rfl, by rw [d9, h2.keep .x9, a9]; exact ad8 _ _⟩
  have C0 : ∀ S, ChgW T S s s3 := fun S a _ _ _ _ => M3 _
  have run1 := h1.run.trans (h2.run.trans h3.run)
  refine (Amt.steps (k1 := 5) (K := (W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + 11) run1 (by omega) (by omega) ?_).mono (by omega) (fun _ _ _ _ _ h => h)
  -- node 2
  refine Amt.bind (Amt.inv (Amt.inv (hB T c tl 2 (k - 1) 0 l s3 hT hL E3 nd2 fl h3.pc A3 (fun i hi => (M3 _).trans (R.mz i hi)) (lazy_keep hT fl le_rfl R.ll (C0 fun _ => False) fun _ _ h => h) R.el R.pl)
    (batch_wf c tl _ _ l R.wl)) (batch_len c tl _ _ l R.wl)) (by omega) ?_
  rintro u1 ⟨l', nl, ul⟩ κ1 n1 hκ1 ⟨⟨⟨E4, g4, o4, c4, p4, A4, mk4, en4, us4, b1, b2⟩, wl', -, ulL⟩, ulC⟩
  dsimp only at en4 us4 wl' ulL ulC
  -- to node 3
  obtain ⟨s5, h5, f8, m5⟩ := tM hc.search u1 p4
  rw [A4.1, if_pos (by decide)] at h5
  have E5 : Env T s5 := Env.out (rs := []) E4 hT (fun q hq => h5.regs q (by revert q; decide)) (fun a _ => m5 a) (by simp) (by simp)
  have A5 : AtN T s5 3 := ⟨by rw [f8, A4.1]; rfl, by rw [h5.keep .x9, A4.2]; rfl⟩
  have C5 : ChgW T (Sub 2) s s5 := fun a h1 h2 h3 h4 => (m5 _).trans ((c4 a h1 h2 h3 h4).trans (M3 _))
  have C5' : ∀ S, ChgW T S u1 s5 := fun S a _ _ _ _ => m5 _
  refine (Amt.steps (k1 := 3) (K := (W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + 8 - κ1) h5.run (by omega) (by omega) ?_).mono (by omega) (fun _ _ _ _ _ h => h)
  refine Amt.bind (Amt.inv (hB T c tr 3 (k - 1) 1 r s5 hT hL E5 nd3 fr h5.pc A5 (fun i hi => (m5 _).trans (mk4 i hi)) (lazy_keep hT fr (by decide) R.lr C5 fun j h3 h2 => sub_ne h2 h3) R.er R.pr)
    (batch_wf c tr _ _ r R.wr)) (by omega) ?_
  rintro u2 ⟨r', nr, ur⟩ κ2 n2 hκ2 ⟨⟨E6, g6, o6, c6, p6, A6, mk6, en6, us6, b3, b4⟩, wr', -, urL⟩
  dsimp only at en6 us6 wr' urL
  -- back to the root
  obtain ⟨s7, h7, i8, m7⟩ := tM hc.search u2 p6
  rw [A6.1, if_neg (by decide)] at h7
  obtain ⟨s8, h8, j8, j9, m8⟩ := tM2 hc.search s7 h7.pc
  rw [i8, A6.1, if_pos (by decide)] at h8
  have A8 : AtN T s8 1 := ⟨by rw [j8, i8, A6.1]; decide, by
    rw [j9, h7.keep .x9, A6.2, show T.row 3 = T.tb + 64 from rfl, show T.row 1 = T.tb from rfl, ← ad8, BitVec.add_assoc, show (BitVec.ofNat 64 64 + 18446744073709551552#64 : Word) = 0#64 by decide, BitVec.add_zero]⟩
  have M8 : ∀ a, s8.getMem a = u2.getMem a := fun a => (m8 a).trans (m7 a)
  have g8 : RegsPreserved [.x5, .x8, .x9] u2 s8 := (h7.trans h8 [.x5, .x8, .x9]).regs
  have E8 : Env T s8 := Env.out (rs := []) E6 hT (fun q hq => g8 q (by revert q; decide)) (fun a _ => M8 a) (by simp) (by simp)
  -- node 2 is still there
  have C8 : ChgW T (Sub 3) u1 s8 := fun a h1 h2 h3 h4 => (M8 _).trans ((c6 a h1 h2 h3 h4).trans (m5 _))
  have en8 : EntT T s8 2 l' := ent_keep hT fl le_rfl wl' en4 C8 fun j h2 h3 => sub_ne h2 h3
  have er8 : EntT T s8 3 r' := ent_keep hT fr (by decide) wr' en6 (S := fun _ => False) (fun a _ _ _ _ => M8 _) fun _ _ h => h
  obtain ⟨n2a, n2b⟩ := EntT.node le_rfl en8 (AtE.root l' 2)
  obtain ⟨n3a, n3b⟩ := EntT.node (by decide) er8 (AtE.root r' 3)
  have own2 : ∀ a, Own T 2 a → gm s8 a = gm u1 a := fun a ha => keep_own hT C8 (by decide) nd2.2 (fun h => sub_ne ⟨0, rfl⟩ h) ha
  have us4 : Bkt 48 u1 (T.ub 2) (T.eb 2) ul := us4
  have us6 : Bkts 48 u2 (T.ub 3) (T.eb 3) (T.bt 3) r'.es ur := us6
  obtain ⟨uu, u8, u0, u9⟩ := hT.ub 2 nd2
  have r2 := (hT.cap 2 nd2).2.2
  have r3 := (hT.cap 3 nd3).2.2
  have pw := Nat.two_pow_pos (T.bt 2)
  have wb : gm s8 (T.ub 2) = BitVec.ofNat 64 (hd1 ul + 2 ^ 32 * hd1 ul.reverse) := (own2 _ (.inr ⟨nd2, .inr (.inr ⟨le_rfl, by omega⟩)⟩)).trans us4.1
  have ch8 : Chain 48 s8 (T.eb 2) ul := chain_of (fun j hj => by
    have := ulL j hj
    have q : gm s8 (T.eb 2 + 24 * j + 16) = _ := own2 _ (.inr ⟨nd2, .inl ⟨by omega, by omega⟩⟩)
    rw [fldG, fldG, q]) us4.2
  have bk8 : Bkts 48 s8 (T.ub 3) (T.eb 3) (T.bt 3) r'.es ur := fun w hw => ⟨(M8 _).trans (us6 w hw).1, chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (M8 _)) (us6 w hw).2⟩
  have Gt : RegsPreserved allClob s s8 := (((g3.trans g4 (c := allClob) (by decide) (by simp)).trans h5.regs (c := allClob) (by simp) (by decide)).trans g6 (c := allClob) (by simp) (by simp)).trans g8 (c := allClob) (by simp) (by decide)
  refine (Amt.steps (k1 := 8) (K := 0) (h7.run.trans h8.run) (by omega) (by omega) (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨⟨h8.pc, E8, A8, Gt, fun a ha => by rw [M8, o6 a ha, m5, o4 a ha, M3], fun a h1 h2 h3 h4 => ?_, wl', wr', ulL, urL, ulC, en8, er8, wb, ch8, bk8⟩, by omega, by rw [mul_add]; omega⟩
  exact (C8 a h1 h2 h3 fun j a1 a2 a3 => h4 j a1 a2 (.inr a3)).trans (c4 a h1 h2 h3 (fun j a1 a2 a3 => h4 j a1 a2 (.inl a3)) |>.trans (M3 _))

/-- The second phase to the end (116 to 346), when the search has no offers. -/
theorem phase2 (hc : SrAt image b) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTop image b cL W) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {l r : PSt} {s : MachineState} (E : Env T s) (R : Rdy T tl tr l r s) (w1 : cL * tot l ≤ W T tl 2) (w2 : cL * tot r ≤ W T tr 3) (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (fl0 : T.w 0 3 = 0#64) (hpc : s.pc = ad b 112) :
    Amt image s (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1, r'.pick p.2))) ((W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + moveC T tl) fun u y κ m =>
        Fin T b s u y ∧ m + tot l + tot r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot l + tot r) ≤ W T tl 2 + W T tr 3 + moveC T tl := by
  have hF := hT.F
  obtain ⟨hp8, hp1⟩ := hT.hp
  have htb := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have f0 := f
  obtain ⟨-, -, -, fb, -, fl, fr⟩ := f
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  have tb' : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb := tb
  obtain ⟨s1, h1, a9, m1⟩ := nS hc s hpc (by rw [E.sp, ad8]; exact ok (by omega) (by omega)) (by rw [E.sp, ad8, tb', ad8]; exact ok (by omega) (by omega)) (by rw [E.sp, ad8, tb', ad8, flagM E, fl0])
  rw [E.sp, ad8, tb'] at a9
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have C0 : ∀ S, ChgW T S s s1 := fun S a _ _ _ _ => m1 _
  have R1 : Rdy T tl tr l r s1 := ⟨lazy_keep hT fl le_rfl R.ll (C0 fun _ => False) fun _ _ h => h, lazy_keep hT fr (by decide) R.lr (C0 fun _ => False) fun _ _ h => h, R.el, R.er, R.pl, R.pr, R.wl, R.wr,
    fun i hi => (m1 _).trans (R.mz i hi)⟩
  have split : (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1, r'.pick p.2)) : OracleComp HashSpec (Option (VT × VT))) = (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 l
      let (r', _, ur) ← batchP c tr (k - 1) 1 r
      pure (l', ul, r', ur)) >>= fun y => pure ((pairsP β y.1 y.2.2.1 y.2.1 y.2.2.2).head?.map fun p => (y.1.pick p.1, y.2.2.1.pick p.2)) := by simp only [bind_assoc, pure_bind]
  rw [split]
  refine (Amt.steps (k1 := 5) (K := (W T tl 2 - cL * tot l) + (W T tr 3 - cL * tot r) + (moveC T tl - 5)) h1.run le_rfl le_rfl ?_).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
  refine Amt.bind (batch2 hc hB hT hL h4 f0 E1 R1 w1 w2 a9 h1.pc) (by unfold moveC; omega) ?_
  rintro s8 ⟨l', ul, r', ur⟩ κ1 n1 hκ1 ⟨w8, b1, b2⟩
  dsimp only at w8 ⊢
  have E8 := w8.env
  have A8 := w8.at1
  have r9 : s8.getReg .x9 = BitVec.ofNat 64 T.tb := A8.2
  obtain ⟨wl', wr', ulL, urL, ulC, en8, er8, ch8, bk8⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨w8.wl, w8.wr, w8.ulL, w8.urL, w8.ulC, w8.entL, w8.entR, w8.chU, w8.bkU⟩
  obtain ⟨n2a, n2b⟩ := EntT.node le_rfl en8 (AtE.root l' 2)
  obtain ⟨n3a, n3b⟩ := EntT.node (by decide) er8 (AtE.root r' 3)
  obtain ⟨uu, u8, u0, u9⟩ := hT.ub 2 nd2
  have r2 := (hT.cap 2 nd2).2.2
  have r3 := (hT.cap 3 nd3).2.2
  have pw := Nat.two_pow_pos (T.bt 2)
  obtain ⟨o5, w5⟩ := row1 E8 A8 (j := 5) (by decide)
  obtain ⟨o7, w7⟩ := row1 E8 A8 (j := 7) (by decide)
  change s8.getReg .x9 + 104#64 = _ at o5
  change s8.getReg .x9 + 120#64 = _ at o7
  have sh := hT.sh 2 nd2
  rw [show Nat.log2 2 = 1 by decide] at uu sh
  have adr : BinOp.sll.eval (s8.getReg .x8 <<< 1) (s8.getMem (s8.getReg .x9 + 104#64)) + s8.getMem (s8.getReg .x9 + 120#64) = BitVec.ofNat 64 (T.ub 2) := by
    rw [o5, w5, o7, w7, A8.1, sllE sh, ← uu]; rfl
  obtain ⟨s9, h9, k27, m9⟩ := nR hc s8 w8.pc (by rw [r9, ad8]; exact ok (by omega) (by omega)) (by rw [r9, ad8, flagM E8, fl0]) (by rw [o5]; exact ok (by omega) (by omega)) (by rw [o7]; exact ok (by omega) (by omega)) (by rw [adr]; exact ok (by omega) (by omega))
  rw [adr, show s8.getMem (BitVec.ofNat 64 (T.ub 2)) = _ from w8.hdU, lo32 (fun x hx => (ulL x hx).trans_le n2b) r2] at k27
  have E9 : Env T s9 := Env.out (rs := []) E8 hT (fun q hq => h9.regs q (by revert q; decide)) (fun a _ => m9 a) (by simp) (by simp)
  have C9 : ∀ S, ChgW T S s8 s9 := fun S a _ _ _ _ => m9 _
  have P9 : ∀ p ∈ pairsP β l' r' ul ur, PSrc T c tl tr (k - 1) l' r' p.1 p.2 s9 := fun p hp =>
    ⟨fl, fr, wl', wr', ulL _ (pairs_mem hp).1, urL _ (pairs_mem hp).2, ent_keep hT fl le_rfl wl' en8 (C9 fun _ => False) fun _ _ h => h, ent_keep hT fr (by decide) wr' er8 (C9 fun _ => False) fun _ _ h => h⟩
  obtain ⟨t, n', k', q1, q2, q3, q4, q5, q6⟩ := rootL hc hT h4 hb (l := l') (r := r') (R := ur) ul h9.pc E9 ⟨(h9.keep .x8).trans A8.1, (h9.keep .x9).trans A8.2⟩ k27 (EntsAt.same n2a fun _ _ _ _ => m9 _) n2b ulL
    (chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (m9 _)) ch8)
    (fun w hw => ⟨(m9 _).trans (bk8 w hw).1, chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (m9 _)) (bk8 w hw).2⟩) (fun y hy => (urL y hy).trans_le n3b)
  have β3 : T.bt 3 = β := by rw [← fb]; exact (hT.bt 2 nd2).2.1
  rw [β3] at q6
  have run2 := h9.run.trans q3
  -- frame up to here
  have Gt : RegsPreserved allClob s t := (((h1.regs.trans w8.regs (c := allClob) (by decide) (by simp)).trans h9.regs (c := allClob) (by simp) (by decide)).trans q4 (by simp) (by decide))
  have Ot : MemEqOutside (WrH T) s t := fun a ha => by
    have hw : ∀ r ∈ Wr T, a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => ha r (List.mem_append_left _ hr)
    have hh := ha (T.hp + 64, T.hp + 64 * T.tip0) (by simp)
    dsimp only at hh
    rw [q5 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega), m9, w8.mem a hw, m1]
  have tbt : gm t (T.F + 104) = BitVec.ofNat 64 T.tb := (out_at Ot (by omega) (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, or_imp, forall_and]; omega)).trans tb
  have Et : Env T t := by
    refine Env.out E9 hT (fun q hq => q4 q (by revert q; decide)) q5 ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;> omega
  have sp1 : ∀ {x y : MachineState}, Env T x → Env T y → y.getReg .x2 = x.getReg .x2 := fun h1 h2 => h2.sp.trans h1.sp.symm
  cases hd : (pairsP β l' r' ul ur).head? with
  | none =>
    rw [hd] at q6
    refine (Amt.steps (k1 := 12 + k') (K := 0) run2 (by omega) (by omega) (Amt.pure ?_)).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
    exact ⟨⟨q6.1, sp1 E Et, Gt, Ot, q6.2⟩, by omega, by unfold moveC; rw [mul_add]; omega⟩
  | some p =>
    rw [hd] at q6
    obtain ⟨v, n'', k'', v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := pickS hc hT hb (PSrc.out hT (P9 p (List.mem_of_head? hd)) q5 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)) Et tbt
      q6.2.1 q6.2.2 fl0 q6.1
    refine (Amt.steps (k1 := 12 + k' + k'') (K := 0) (run2.trans v3) (by omega) (by omega) (Amt.pure ?_)).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
    exact ⟨⟨v4, v5.trans (sp1 E Et), Gt.trans v7 (by simp) (by simp), Ot.trans fun a ha => v8 a fun r hr => ha r (List.mem_append_right _ hr), v6, v9, v10⟩, by omega, by unfold moveC; rw [mul_add]; omega⟩

/-! ### The return -/

theorem clob_split : ∀ r ∈ Reg.x2 :: allClob, r ∈ callerClob ∨ r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] := by decide

theorem retS (hc : SrAt image b) {q : Nat} (hLv : Leave image b q) (hT : TabOK T) {s u : MachineState} (hs : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)) (S : Sav T s u) (hu : u.getReg .x2 = BitVec.ofNat 64 T.F) (g : RegsPreserved (.x2 :: allClob) s u) (hpc : u.pc = ad b 321) :
    ∃ v, SafeSteps image u q q v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ v.getReg .x10 = u.getReg .x10 ∧ ∀ a, v.getMem a = u.getMem a := by
  have hF := hT.F
  have o : ∀ d, d % 8 = 0 → d ≤ 96 → Ok (u.getReg .x2 + BitVec.ofNat 64 d) := fun d h1 h2 => by rw [hu, ad8]; exact ok (by omega) (by omega)
  have sv : ∀ d r, (d, r) ∈ [(0, Reg.x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25), (88, .x26), (96, .x27)] →
      u.getMem (u.getReg .x2 + BitVec.ofNat 64 d) = s.getReg r := fun d r h => by rw [hu, ad8]; exact S.2 (d, r) h
  obtain ⟨v, run, pv, kp, e8, e9, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e2, m⟩ := hLv u hpc (by rw [hu]; exact ok (by omega) (by omega)) (o 8 rfl (by decide)) (o 16 rfl (by decide)) (o 24 rfl (by decide)) (o 32 rfl (by decide))
    (o 40 rfl (by decide)) (o 48 rfl (by decide)) (o 56 rfl (by decide)) (o 64 rfl (by decide)) (o 72 rfl (by decide)) (o 80 rfl (by decide)) (o 88 rfl (by decide)) (o 96 rfl (by decide))
  have s0 := sv 0 .x1 (by simp)
  rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at s0
  refine ⟨v, run, pv.trans (congrArg (· &&& ~~~1#64) s0), fun r hr => ?_, kp .x10 (by decide), m⟩
  by_cases hk : r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e2, hu, hs]; exact ad8 _ _
    · exact absurd (by decide) hr
    · exact e8.trans (sv 8 _ (by simp))
    · exact e9.trans (sv 16 _ (by simp))
    · exact e18.trans (sv 24 _ (by simp))
    · exact e19.trans (sv 32 _ (by simp))
    · exact e20.trans (sv 40 _ (by simp))
    · exact e21.trans (sv 48 _ (by simp))
    · exact e22.trans (sv 56 _ (by simp))
    · exact e23.trans (sv 64 _ (by simp))
    · exact e24.trans (sv 72 _ (by simp))
    · exact e25.trans (sv 80 _ (by simp))
    · exact e26.trans (sv 88 _ (by simp))
    · exact e27.trans (sv 96 _ (by simp))
  · have h5 : r ≠ .x5 := fun h => hr (by rw [h]; decide)
    rw [kp r fun h => (List.mem_cons.1 h).elim h5 hk]
    exact g r fun h => (clob_split r h).elim hr hk

/-! ### The frame, as the top theorem takes it -/

/-- The entry of the routine up to `m1_look`: `P0` is the caller precondition (`Pre` for sign, `PreKG` for keygen). -/
def FrameIn (fk : MachineState → MachineState) (P0 : Tab → MachineState → Prop) (image : Image) (b en : Word) : Prop :=
  ∀ (T : Tab) (s : MachineState), TabOK T → s.pc = en → P0 T s →
    ∃ t k, k ≤ 3224095 ∧ Stp image b k 48 (.x2 :: allClob) s t ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧ Sav T (fk s) t ∧
      Zr t 0x110000 0x128000 ∧ Zr t srTabLo srTabHi ∧ MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t

/-- The exit of the routine: `retS`, with the registers `cl` that the caller does not get back. -/
def FrameOut (fk : MachineState → MachineState) (cl : List Reg) (image : Image) (b : Word) (q : Nat) : Prop :=
  ∀ (T : Tab) (s u : MachineState), TabOK T → s.getReg .x2 = BitVec.ofNat 64 (T.F + 144) → Sav T (fk s) u → u.getReg .x2 = BitVec.ofNat 64 T.F → RegsPreserved (.x2 :: allClob) s u → u.pc = ad b 321 →
    ∃ v, SafeSteps image u q q v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved cl s v ∧ v.getReg .x10 = u.getReg .x10 ∧ ∀ a, v.getMem a = u.getMem a

theorem frameOut_of (hc : SrAt image b) {q : Nat} (hLv : Leave image b q) : FrameOut id callerClob image b q := fun _ _ _ hT hs S hu g hpc => retS hc hLv hT hs S hu g hpc

/-! ### The top theorem -/

/-- Own cycles of one search. -/
def topC (T : Tab) (c0 : Nat) (W : Tab → Tr → Nat → Nat) : Tr → Nat
  | .tip _ => 0
  | .join β n tl tr => 3224093 + c0 + (W T tl 2 + W T tr 3) + twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 + frC (.join β n tl tr)

theorem fillS (hc : SrAt image b) {cL : Nat} {W : Tab → Tr → Nat → Nat} (hB : BatchTop image b cL W) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) (hb : T.F + 144 ≤ T.tb) {β n k : Nat} {tl tr : Tr} (f : Fits T c (.join β n tl tr) 1 k 0)
    {h : HalfP} {s : MachineState} (E : Env T s) (la : LazyAt T s (.join β n tl tr) 1 0 (.join [] h.l h.r h.s h.q)) (R : Rdy T tl tr h.l h.r s) (w1 : cL * tot h.l ≤ W T tl 2) (w2 : cL * tot h.r ≤ W T tr 3)
    (t1 : tot h.l ≤ tl.hardAt) (t2 : tot h.r ≤ tr.hardAt) (e1 : h.l.es.length = (h.s + 1) / 2) (e2 : h.r.es.length = h.s / 2) (tb : gm s (T.F + 104) = BitVec.ofNat 64 T.tb) (fl0 : T.w 0 3 = 0#64)
    (hpc : match h.q with | [] => s.pc = ad b 112 | p :: _ => s.pc = ad b 67 ∧ s.getReg .x9 = BitVec.ofNat 64 T.tb ∧ s.getReg .x10 = BitVec.ofNat 64 p.1 ∧ s.getReg .x11 = BitVec.ofNat 64 p.2) :
    Amt image s (match h.q, h.l.twins || h.r.twins with
      | p :: _, false => pure (some (h.l.pick p.1, h.r.pick p.2))
      | _, _ => do
          let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
          let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
          pure ((pairsP β l r ul ur).head?.map fun p => (l.pick p.1, r.pick p.2)))
      (8 + twC T (2 * T.tip0 - 2) 2 + ((W T tl 2 - cL * tot h.l) + (W T tr 3 - cL * tot h.r) + moveC T tl)) fun u y κ m =>
        Fin T b s u y ∧ m + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt ∧ κ + cL * (tot h.l + tot h.r) ≤ 8 + twC T (2 * T.tip0 - 2) 2 + (W T tl 2 + W T tr 3 + moveC T tl) := by
  obtain ⟨l, r, st, q⟩ := h
  dsimp only at la R w1 w2 t1 t2 e1 e2 hpc ⊢
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hp8, hp1⟩ := hT.hp
  have htb := hT.tb
  cases q with
  | nil => exact (phase2 hc hB hT hL h4 hb f E R w1 w2 tb fl0 hpc).mono (by omega) fun _ _ _ _ _ h => ⟨h.1, h.2.1, by have := h.2.2; omega⟩
  | cons p q =>
    obtain ⟨hpc, r9, r10, r11⟩ := hpc
    obtain ⟨s1, h1, a8, a27, m1⟩ := nF hc s hpc (by rw [r9, ad8]; exact ok (by omega) (by omega)) (by rw [r9, ad8, flagM E, fl0]) (by rw [E.s3, ad8]; exact ok (by omega) (by omega)) (by rw [E.s3, ad8]; exact ok (by omega) (by omega))
    rw [E.s3, ad8, ad8, r10, r11] at m1
    have o1 : MemEqOutside (rtW T) s s1 := out_of (ws := [T.hp + 88, T.hp + 120]) (fun a ha => by rw [m1, if_neg (ha _ (by simp)), if_neg (ha _ (by simp))])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]; omega)
    have keep : ∀ a, a ≤ MEMORY_BYTES → 0x110000 ≤ a → gm s1 a = gm s a := fun a h1 h2 => out_at o1 h1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    have E1 : Env T s1 := by
      refine Env.out E hT (fun q hq => h1.regs q (by revert q; decide)) o1 ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;> omega
    have same : ∀ {t : Tr} {st : PSt} {i rd : Nat}, Ge t i → LazyAt T s t i rd st → (∀ j es, AtE st i j es → 1 ≤ j ∧ j < 2 * T.tip0) → LazyAt T s1 t i rd st := fun {t st i rd} i1 la hn => LazyAt.mark i1 la fun j es hj => by
      obtain ⟨j1, j2⟩ := hn j es hj
      refine ⟨fun z hz => keep _ (by unfold Tab.sa; omega) (by unfold Tab.sa; omega), fun hj1 => ?_⟩
      have nd : T.Nd j := ⟨by omega, j2⟩
      obtain ⟨rd', N⟩ := LazyAt.node (by cases t <;> unfold Ge at i1 <;> omega) la hj hj1
      have e1 := (hT.eb j nd).2
      have e2 := (hT.lb j nd).2
      have e3 := N.room
      exact ⟨fun y hy => ⟨keep _ (by omega) (by omega), keep _ (by omega) (by omega)⟩, fun y hy => .inl (keep _ (by omega) (by omega)), fun y hy => keep _ (by omega) (by omega)⟩
    have la1 := same (by unfold Ge; omega) la fun j es hj => by obtain ⟨a, b, -⟩ := AtE.nd f la hj; exact ⟨a, b⟩
    have fl := f.2.2.2.2.2.1
    have fr := f.2.2.2.2.2.2
    have sm : Small T (.join [] l r st (p :: q)) := fun j es hj j1 => by
      rcases hj with ⟨rfl, -⟩ | h | h
      · exact absurd rfl j1
      · exact small_of fl (by decide) R.el h
      · exact small_of fr (by decide) R.er h
    obtain ⟨u, n', k', b1, b2, b3, E2, la2, g2, ⟨o2, km⟩, res⟩ := twS hc hT hL f sm (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl E1 la1 ⟨a8, (h1.keep .x9).trans r9, a27⟩ h1.pc
    rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega] at b2
    have g : RegsPreserved allClob s u := h1.regs.trans g2 (by decide) (by decide)
    have o : MemEqOutside (WrH T) s u := fun a ha => by
      have hh := ha (T.hp + 64, T.hp + 64 * T.tip0) (by simp)
      dsimp only at hh
      rw [o2 a fun r hr => ha r (List.mem_append_left _ hr), o1 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)]
    have tb2 : gm u (T.F + 104) = BitVec.ofNat 64 T.tb := (out_at o (by omega) (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, or_imp, forall_and]; omega)).trans tb
    have hl' : ∀ a, T.hp ≤ a → a + 8 ≤ 0x110000 → gm u a = gm s1 a := fun a x1 x2 => out_at o2 (by omega) (by
      have := hT.hpo
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st (p :: q)) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
      rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
      constructor
      · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
        exacts [absurd rfl j1, x1 j es h, x2 j es h]
      · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
        · have := (AtE.nd fl R.ll h).1; omega
        · have := (AtE.nd fr R.lr h).1; omega
    rcases res with ⟨pu, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
    · -- no twins
      rw [tw.2 fun j es hj j1 => by obtain ⟨x1, x2, -⟩ := AtE.nd f la hj; exact nd j (by omega) x2 es hj]
      obtain ⟨-, -, -, -, l5, l6, l7⟩ := la2
      obtain ⟨p1, p2⟩ := l5 p (List.mem_cons_self ..)
      obtain ⟨v, n'', k'', v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := pickS hc hT hb (tl := tl) (tr := tr) (c := c) (k := k - 1) (l := l) (r := r) (x1 := p.1) (x2 := p.2) ⟨fl, fr, R.wl, R.wr, p1, p2, LazyAt.ent l6, LazyAt.ent l7⟩ E2 tb2
        (by rw [hl' _ (by omega) (by omega)]; change s1.getMem _ = _; rw [m1, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl])
        (by rw [hl' _ (by omega) (by omega)]; change s1.getMem _ = _; rw [m1, if_pos rfl]) fl0 pu
      refine (Amt.steps (k1 := 8 + k' + k'') (K := 0) ((h1.run.trans b3).trans v3) (by omega) le_rfl (Amt.pure ?_)).mono (by unfold moveC; omega) (fun _ _ _ _ _ h => h)
      exact ⟨⟨v4, v5.trans (E2.sp.trans E.sp.symm), g.trans v7 (by simp) (by simp), o.trans fun a ha => v8 a fun r hr => ha r (List.mem_append_right _ hr), v6, v9, v10⟩, by omega, by unfold moveC; rw [mul_add]; omega⟩
    · -- a twin
      rw [show (l.twins || r.twins) = true from by
        by_contra h
        exact nd (tw.1 (by simpa using h) j es hj j1)]
      obtain ⟨-, -, -, -, -, l6, l7⟩ := la2
      obtain ⟨-, -, -, -, -, z6, z7⟩ := la
      have R2 : Rdy T tl tr l r u := ⟨by rw [← e1, min_self] at l6; exact l6, by rw [← e2, min_self] at l7; exact l7, R.el, R.er, R.pl, R.pr, R.wl, R.wr, fun i hi => by
        refine (km _ (by simp only [aMK]; omega) (by simp only [aMK]; omega)).trans ((keep _ ?_ ?_).trans (R.mz i hi)) <;> simp only [aMK] <;> omega⟩
      refine (Amt.steps (k1 := 8 + k') (h1.run.trans b3) (by omega) le_rfl ((phase2 hc hB hT hL h4 hb f E2 R2 w1 w2 tb2 fl0 pu).mono le_rfl fun v y κ m _ h => ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
      obtain ⟨F, x1, x2⟩ := h
      exact ⟨⟨F.pc, F.sp.trans (E2.sp.trans E.sp.symm), g.trans F.regs (by simp) (by simp), o.trans F.mem, F.res⟩, x1, by omega⟩

theorem tot_hard : ∀ {t : Tr} {st : PSt}, Even t st → tot st ≤ t.hardAt
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
    have h1 := tot_hard h.2.2.2.1
    have h2 := tot_hard h.2.2.2.2
    have h3 := h.1
    simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., e => e.elim
  | .join .., .tip _, e => e.elim

/-- **`ms_search` is `searchP`**, for any table without the flag of the joint search. -/
theorem top_spec (hc : SrAt image b) {en : Word} {q : Nat} {fk : MachineState → MachineState} {P0 : Tab → MachineState → Prop} {cl : List Reg} (hEn : FrameIn fk P0 image b en) (hLv : FrameOut fk cl image b q) (hq : q ≤ 17) {cL c0 : Nat} {W : Tab → Tr → Nat → Nat} (hZ : LazyTop image b cL c0) (hB : BatchTop image b cL W) (hT : TabOK T) (hL : Lim T) (h4 : 4 ≤ T.tip0) {β n k : Nat} {tl tr : Tr}
    (f : Fits T c (.join β n tl tr) 1 k 0) (w1 : cL * tl.hardAt ≤ W T tl 2) (w2 : cL * tr.hardAt ≤ W T tr 3) {s : MachineState} (P : P0 T s) (hsp : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)) (hhi : T.F + 144 ≤ T.tb) (fl0 : T.w 0 3 = 0#64) (hpc : s.pc = en) :
    Amt image s (searchP c (.join β n tl tr) k) (topC T c0 W (.join β n tl tr) + 4) fun u y _ m =>
      (u.pc = s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved cl s u ∧ MemEqOutside (WrH T ++ [(T.F, T.F + 144)]) s u ∧ m ≤ tl.hardAt + tr.hardAt ∧
      match y with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3 := by
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hp8, hp1⟩ := hT.hp
  have hpo := hT.hpo
  obtain ⟨s1, kIn, hkIn, h1, E1, a8, a9, a24, S1, z1, z2, o1⟩ := hEn T s hT hpc P
  have la1 : LazyAt T s1 (.join β n tl tr) 1 0 (PSt.init (.join β n tl tr)) := lazy_init hT z1 z2 f le_rfl
  have tc : topC T c0 W (.join β n tl tr) + 4 = 3224095 + (c0 + (W T tl 2 + W T tr 3) + twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 + (48 * tl.cap + 72) + 2) := by simp only [topC, frC]; omega
  rw [tc]
  refine Amt.steps (k1 := 3224095) h1.run (by omega) (by omega) ?_
  rw [searchP, ← bind_pure (bind _ _), bind_assoc]
  have wf := fill_wf (b := β) (next_wf c tl (k - 1) 0) (next_wf c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩ ⟨PSt.init tl, PSt.init tr, 0, []⟩ ⟨wf_init tl, wf_init tr, le_rfl, le_rfl, by simp⟩
  refine Amt.bind (Amt.inv (Amt.inv (hZ T c β n tl tr k s1 hT E1 f h1.pc a8 a9 a24 la1) wf) (top_pd c β n (tl.cap + tr.cap) tl tr (k - 1) 0 1)) (by rw [mul_add]; omega) ?_
  rintro u ⟨ok, h⟩ κ m hκ ⟨⟨⟨E2, g2, o2, c2, la2, e1, e2, ev1, ev2, hm, hκ', hp⟩, hw⟩, hpd⟩
  dsimp only at la2 e1 e2 ev1 ev2 hm hp hw hpd ⊢
  have t1 := tot_hard ev1
  have t2 := tot_hard ev2
  have k1 : cL * tot h.l ≤ W T tl 2 := (Nat.mul_le_mul_left _ t1).trans w1
  have k2 : cL * tot h.r ≤ W T tr 3 := (Nat.mul_le_mul_left _ t2).trans w2
  have mz : MarkZ u := fun i hi => by
    have q : gm u (aMK + 8 * i) = gm s1 (aMK + 8 * i) := c2 _ (by simp only [aMK]; omega) (by unfold Scr; simp only [aMK]; omega) fun j j1 j2 _ ho => by
      have := own_rng hT j1 j2 ho; simp only [aMK] at this
      rcases ho with ho | ⟨nd, ho⟩
      · unfold Tab.sa at ho; omega
      · have e1 := (hT.eb j nd).2; have e2 := (hT.lb j nd).2; have e3 := (hT.ub j nd).2; omega
    exact q.trans (z1 _ (by simp only [aMK]; omega) (by simp only [aMK]; omega) (by simp only [aMK]; omega))
  have S2 : Sav T (fk s) u := S1.out hT o2 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  have l6 := la2.2.2.2.2.2.1
  have l7 := la2.2.2.2.2.2.2
  rw [← e1, min_self] at l6
  rw [← e2, min_self] at l7
  have F := fillS hc hB hT hL h4 hhi f (h := h) E2 la2 ⟨l6, l7, ev1, ev2, hpd.2.1, hpd.2.2, hw.l, hw.r, mz⟩ k1 k2 t1 t2 e1 e2 S2.1 fl0 hp
  refine Amt.bind F (by rw [hm, mul_add] at hκ'; unfold moveC; omega) ?_
  rintro v y κ3 m3 hκ3 ⟨fin, x1, x2⟩
  have S3 : Sav T (fk s) v := S2.out hT fin.mem (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, or_imp, forall_and]; omega)
  have G : RegsPreserved (.x2 :: allClob) s v := (h1.regs.trans g2 (c := .x2 :: allClob) (by simp) (fun r hr => List.mem_cons_of_mem _ hr)).trans fin.regs (by simp) (fun r hr => List.mem_cons_of_mem _ hr)
  obtain ⟨w, r1, r2, r3, r4, r5⟩ := hLv T s v hT hsp S3 (fin.sp.trans E2.sp) G fin.pc
  refine (Amt.steps (k1 := 17) (K := 0) r1 hq hq (Amt.pure ?_)).mono (by rw [hm, mul_add] at hκ'; rw [mul_add] at x2; unfold moveC at x2; omega) (fun _ _ _ _ _ h => h)
  refine ⟨r2, r3, fun a ha => ?_, by omega, ?_⟩
  · have q1 := fun r hr => ha r (List.mem_append_left _ hr)
    have q2 := ha (T.F, T.F + 144) (by simp)
    have q3 := q1 (0x110000, srTabHi) (by simp)
    dsimp only at q2 q3
    rw [r5, fin.mem a q1, o2 a fun r hr => q1 r (List.mem_append_left _ hr), o1 a (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)]
  · have vt : ∀ {x : VT} {i : Nat}, VTAt v (BitVec.ofNat 64 T.hp) x i → VTAt w (BitVec.ofNat 64 T.hp) x i := fun {x} => by
      induction x with
      | low a n => intro i h; simpa only [VTAt, NodeAt, r5] using h
      | up a x y hx hy => intro i h; exact ⟨by simpa only [NodeAt, r5] using h.1, hx h.2.1, hy h.2.2⟩
    have res := fin.res
    cases y with
    | none => exact r4.trans res
    | some p => exact ⟨r4.trans res.1, vt res.2.1, vt res.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
