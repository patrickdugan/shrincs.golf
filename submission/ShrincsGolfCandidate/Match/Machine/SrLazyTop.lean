import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrTop

/-! # Tree search, part 4: the lazy phase from the root (`LazyTop`), with 206 own cycles per entry and 126 once -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l6 := symRun {} ((CODE_ms_search.drop 57).take 2) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem have_tot : ∀ st : PSt, have' st = tot st
  | .tip _ => rfl
  | .join _ l r _ _ => by simp only [have', tot, have_tot l, have_tot r]
theorem have_init : ∀ t : Tr, have' (PSt.init t) = 0
  | .tip _ => rfl
  | .join _ _ l r => by simp [PSt.init, have', have_init l, have_init r]
theorem init_es (t : Tr) : (PSt.init t).es = [] := by cases t <;> rfl
theorem even_init : ∀ t : Tr, Even t (PSt.init t)
  | .tip _ => Nat.zero_le _
  | .join _ _ l r => ⟨Nat.zero_le _, by rw [init_es]; rfl, by rw [init_es]; rfl, even_init l, even_init r⟩
theorem most_hard : ∀ t : Tr, most t ≤ t.hardAt
  | .tip _ => le_rfl
  | .join _ n l r => by have := most_hard l; have := most_hard r; simp only [most, Tr.hardAt]; omega
theorem log2_kid {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega
theorem fz_le (hT : TabOK T) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → 1 ≤ i → fz t + 14 * i.log2 ≤ 132
  | .tip _, i, _, _, hF, hi => by
      have h0 := hT.tip0.2
      have h1 := hF.2.1
      have : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
      simp only [fz]; omega
  | .join _ _ l r, i, _, _, hF, hi => by
      have h1 := fz_le hT hF.2.2.2.2.2.1 (by omega)
      have h2 := fz_le hT hF.2.2.2.2.2.2 (by omega)
      rw [show 2 * i = 2 * i + 0 from rfl, log2_kid hi (by omega)] at h1
      rw [log2_kid hi (by omega)] at h2
      simp only [fz]; omega

/-- `m1_pair` at the root: the pair in a0, a1, then `m1_found`. -/
theorem found_blk (hb : SrAt image b) (hT : TabOK T) (hPs : PairSpec image b T) {s : MachineState} (hpc : s.pc = ad b 56) (hE : Env T s) {n st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtS T s 1 n) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k, m ≤ 13 ∧ k ≤ 13 ∧ SafeSteps image s m k t ∧ t.pc = ad b 67 ∧ Env T t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have hs0 := hb.search.body
  obtain ⟨t1, a1, p1, r1, K1, M1⟩ := call_step_safe (callAt (i := 39) hs0 17 530 _ _ rfl rfl (by decide) (by decide)) s (by rw [hpc])
  have k1 : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => K1 r (by simpa using hr)
  obtain ⟨t2, R2, x10, x11, p2, K2, M2⟩ := hPs t1 1 st p q p1 le_rfl (by omega) ((k1 _ (by decide)).trans hA.2.1) ((M1 _).trans hw) (by
    obtain ⟨e, ps, w0, w1, w2, w3⟩ := hq
    exact ⟨e, ps, w0, (M1 _).trans w1, (M1 _).trans w2, Chain.frameZ (n := ps.sum + 1) (fun j _ => M1 _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w3⟩)
  obtain ⟨m, k, hm, hk, a2⟩ := R2
  have x8 : t2.getReg .x8 = 1#64 := (K2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1)
  have a3 := symRun_safe_reloc l6 rfl (hb.search.sub 57 2 (by decide)) t2 (by rw [p2, r1]; exact adad b 56 1) trivial
  have r := SymState.regsPreserved (st := l6.res.st) (clob := [.x6]) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have M3 := SymState.memEq_of_nil (st := l6.res.st) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))) :=
    (K1.trans K2 (by decide) (by decide)).trans r (fun _ h => h) (by decide)
  have M : ∀ a, (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).getMem a = s.getMem a := fun a => (M3 a).trans ((M2 a).trans (M1 a))
  refine ⟨_, 1 + m + 2, 1 + k + 2, by omega, by omega, (a1.trans a2).trans a3, ?_, ?_, ?_, (r _ (by decide)).trans x10, (r _ (by decide)).trans x11, K.mono (by decide), M⟩
  · rw [SymState.toState_pc]
    simp only [l6.res, E.eval, x8]
    exact bv_reloc_off b _ 0x1028#64 _ rfl
  · exact env_same hT (A := fun _ => False) (Same.of_eq M) (fun _ h => h.elim) hE (fun r hr => K r ((by decide : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ [Reg.x1, .x5, .x6, .x10, .x11]) r hr))
  · exact (K _ (by decide)).trans hA.1.2

theorem chg_of {s u : MachineState} (h : Same T (SubO T 1) s u) : Chg T (Sub 1) s u := fun a ha h1 h2 => h a ha h1 fun ⟨j, h3, h4, h5⟩ => h2 j h3.geZ h4 h3 h5

/-- **Part 4.** -/
theorem lazy_top (hb : SrAt image b) (hPut : ∀ T, TabOK T → PutS image b T) (hPair : ∀ T c, TabOK T → PairS image b T c) (hPs : ∀ T, TabOK T → PairSpec image b T) :
    LazyTop image b 212 126 := by
  intro T c β n tl tr k s hT hE hF hpc h8 h9 h24 hZ
  have fl := hF.2.2.2.2.2.1
  have fr := hF.2.2.2.2.2.2
  have zl := fz_le hT fl (by omega)
  have zr := fz_le hT fr (by omega)
  rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
  rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
  have ml := most_hard tl
  have mr := most_hard tr
  have hA : AtS T s 1 (s.getReg .x25).toNat := ⟨⟨h8, h9⟩, h24, by simp⟩
  have G := fill_ok hb hT (hPut T hT) hF (next_spec hb hT (hPut T hT) (hPair T c hT) tl _ _ _ fl (by omega)) (next_spec hb hT (hPut T hT) (hPair T c hT) tr _ _ _ fr (by omega)) (rd := 0) (es := [])
    (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩ (by omega) s hpc hE ⟨_, hA, fun h => absurd rfl h⟩
    ⟨hZ, by simp [init_es], by simp [init_es], even_init tl, even_init tr⟩
  simp only [have_init] at G
  rw [← bind_pure (fillP _ _ _ _ _)]
  refine Amt.bind G (by dsimp only [cJ]; omega) ?_
  rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
  dsimp only at H u1 u2
  rw [have_init, have_init, have_tot, have_tot] at u1
  have e1 := Even.mostZ H.el
  have e2 := Even.mostZ H.er
  rw [have_tot] at e1 e2
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, if_false] at u2
    refine Amt.pure ⟨I.env, I.keep.1, I.keep.2, chg_of I.same, H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by dsimp only [cJ] at u2; omega, ?_⟩
    dsimp only; rw [u2.2.2]; exact u2.2.1
  | true =>
    simp only [if_true] at u2
    obtain ⟨u2, u3, u4, n', u5, _⟩ := u2
    obtain ⟨hl, hr, hs, hq⟩ := h
    cases hq with
    | nil => exact absurd rfl u4
    | cons p q =>
    dsimp only at H u1 e1 e2
    obtain ⟨t, m1, k1, b1, b2, a, p1, E1, x9, x10, x11, K1, M1⟩ := found_blk hb hT (hPs T hT) u3 I.env u5 H.lazy.2.1 H.lazy.2.2.1
    refine (Amt.steps (k1 := 13) (K := 0) a b1 b2 (Amt.pure ?_)).mono (by dsimp only [cJ] at u2; omega) (fun _ _ _ _ _ h => h)
    have Kt := I.keep.trans (Keep.of_eq K1 M1)
    exact ⟨E1, Kt.1, Kt.2, chg_of (I.same.trans (Same.of_eq M1)), LazyAt.frameZ hT hF le_rfl (fun _ _ _ _ _ => M1 _) H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by dsimp only [cJ] at u2; omega, p1, x9, x10, x11⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Z
