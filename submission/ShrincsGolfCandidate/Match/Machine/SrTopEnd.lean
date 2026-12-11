import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrFrameSG
import ShrincsGolfCandidate.Match.Machine.SrFrameKG
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-!
# Tree search, part 6 (`SrTopEnd.lean`): `MsSpec3` (no offers: the top tree) for both images

`fits_tab`: the real trees sit in the heap as the tables say, and their hash calls have the headers of the program.

**`Pos40`.** The second word of a few-time call is `bgsWord1 pos 0 _`, which has `pos % 2 ^ 40`; the program uses its argument as it is. So `MsCase.fts`
has `pos < 2 ^ 40` (real positions are below `2 ^ 37`), and `Pos40` is one line: `pos40` in `SrAll`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Machine.Sr.Wk ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### The trees and the tables -/

/-- Every node of the tree is at its place (`d`: depth, `h`: heap number), with the numbers of SkelParams; `q`: tree number there. -/
def Chk (q T0 R : Nat) : Tr → Nat → Nat → Bool
  | .tip r, _, h => Nat.ble T0 h && Nat.blt h (2 * T0) && Nat.beq r R
  | .join b n l r, d, h => Nat.blt h T0 && (Nat.beq h 1 || Nat.beq n (mCap q d)) && Nat.beq (bif Nat.blt (2 * h) T0 then mBit q (d + 1) else mBitTip q) b && Nat.beq l.cap r.cap && Chk q T0 R l (d + 1) (2 * h) && Chk q T0 R r (d + 1) (2 * h + 1)

/-- The tables have the numbers of SkelParams. -/
theorem rows_par : ∀ k < 7, mNonce (min k 4) = tN k 0 1 ∧ ∀ d < 10, 1 ≤ d → 2 ^ d < tip0 k → mCap (min k 4) d = tN k d 2 ∧ mBit (min k 4) d = tB k d := by decide +kernel
theorem chk0 : Chk 0 (tip0 0) (mNonce 0) (htShape 0) 0 1 = true := by decide +kernel
theorem chk1 : Chk 1 (tip0 1) (mNonce 1) (htShape 1) 0 1 = true := by decide +kernel
theorem chk2 : Chk 2 (tip0 2) (mNonce 2) (htShape 2) 0 1 = true := by decide +kernel
theorem chk3 : Chk 3 (tip0 3) (mNonce 3) (htShape 3) 0 1 = true := by decide +kernel
theorem chk4 : Chk 4 (tip0 4) (mNonce 4) (ftsShape 4) 0 1 = true := by decide +kernel
theorem chk5 : Chk 4 (tip0 5) (mNonce 4) (ftsShape 5) 0 1 = true := by decide +kernel
theorem chk6 : Chk 4 (tip0 6) (mNonce 4) (ftsShape 6) 0 1 = true := by decide +kernel
theorem chk_tab (k : Nat) (hk : k < 7) : Chk (min k 4) (tip0 k) (mNonce (min k 4)) (tabTr k) 0 1 = true := by
  interval_cases k
  exacts [chk0, chk1, chk2, chk3, chk4, chk5, chk6]

theorem lg {d i : Nat} (h : i < 2 ^ d) : (2 ^ d + i).log2 = d := (Nat.log2_eq_iff (by have := Nat.two_pow_pos d; omega)).2 ⟨by omega, by rw [pow_succ]; omega⟩

theorem fits_of {T : Tab} {c : Ctx} {k H : Nat} (hk : k < 7) (h0 : T.tip0 = tip0 k) (hR : T.R = tN k 0 1) (hcp : ∀ i, T.cap i = tN k i.log2 2) (hbt : ∀ i, T.bt i = if i < tip0 k then tB k i.log2 else mBitTip (min k 4)) (hin : T.inp = msLv c H)
    (aJ : ∀ d i, d ≠ 0 → i < 2 ^ d → 2 ^ d + i < tip0 k → IsAsk (c.ask (H - d) i 0) (T.hdJ (2 ^ d + i)) T.x2)
    (aT : ∀ d i n, i < 2 ^ d → tip0 k ≤ 2 ^ d + i → 2 ^ d + i < 2 * tip0 k → n < T.R → IsAsk (c.ask (H - d) i n) (T.hdT (2 ^ d + i) n) (T.w1T (2 ^ d + i))) :
    ∀ (t : Tr) (d i : Nat), i < 2 ^ d → Chk (min k 4) (tip0 k) (mNonce (min k 4)) t d (2 ^ d + i) = true → Fits T c t (2 ^ d + i) (H - d) i
  | .tip r, d, i, hi, h => by
    simp only [Chk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h0 ▸ h1, h0 ▸ h2, h3.trans ((rows_par k hk).1.trans hR.symm), ?_, fun n hn => aT d i n hi h1 h2 hn⟩
    rw [hin, msLv, lg hi, Nat.add_sub_cancel_left]
  | .join b n l r, d, i, hi, h => by
    simp only [Chk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, hl⟩, hr⟩ := h
    have t512 := (heads_ok k hk).2.1
    have two : 2 ^ (d + 1) + 2 * i = 2 * (2 ^ d + i) := by rw [pow_succ]; ring
    have two' : 2 ^ (d + 1) + (2 * i + 1) = 2 * (2 ^ d + i) + 1 := by rw [pow_succ]; ring
    have l1 : 2 * i < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have l2 : 2 * i + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have d9 : ∀ e, 2 ^ e < tip0 k → e < 10 := fun e he => (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
    have fl := fits_of hk h0 hR hcp hbt hin aJ aT l (d + 1) (2 * i) l1 (by rw [two]; exact hl)
    have fr := fits_of hk h0 hR hcp hbt hin aJ aT r (d + 1) (2 * i + 1) l2 (by rw [two']; exact hr)
    rw [two, ← Nat.sub_sub] at fl
    rw [two', ← Nat.sub_sub] at fr
    refine ⟨by have := Nat.two_pow_pos d; omega, h0 ▸ h2, fun h => ?_, ?_, h5, fl, fr⟩
    · have dz : d ≠ 0 := by rintro rfl; simp at hi h; omega
      refine ⟨?_, aJ d i dz hi h2⟩
      rw [hcp, lg hi, ← (((rows_par k hk).2 d (d9 d (by omega)) (by omega) (by omega)).1)]
      exact h3.resolve_left h
    · rw [hbt, ← h4]
      by_cases g : 2 * (2 ^ d + i) < tip0 k
      · have g' : 2 ^ (d + 1) < tip0 k := by omega
        rw [if_pos g, (Nat.blt_eq ..).mpr g, cond_true, ← two, lg l1, ((rows_par k hk).2 (d + 1) (d9 _ g') (by omega) g').2]
      · rw [if_neg g, Bool.eq_false_iff.2 fun e => g ((Nat.blt_eq ..).mp e), cond_false]

/-! ### Headers -/

theorem hdr_ht : ∀ k < 4, tN k 0 2 = 0 ∧ ∀ d < 10, 2 ^ d < 2 * tip0 k → 2 ≤ 2 ^ d → (tN k d 6 + 2 ^ d * 2 ^ 16) % 2 ^ 64 = 2 * 2 ^ 8 + k * 2 ^ 12 + (htHeight k - d - 1) * 2 ^ 28 ∧ htHeight k - d - 1 < 32 := by decide +kernel
theorem hdr_fts : ∀ k < 7, 4 ≤ k → tN k 0 2 = 7 ∧ tN k k 6 = 5 * 2 ^ 8 ∧ tip0 k = 2 ^ k ∧ ∀ d < k, 2 ≤ 2 ^ d → (tN k d 6 + 2 ^ d * 2 ^ 16) % 2 ^ 64 = 6 * 2 ^ 8 + (k - d - 1) * 2 ^ 28 := by decide +kernel
theorem tip_bt_eq : ∀ k < 7, (if tN k 0 2 == 7 then 3 else 0) = mBitTip (min k 4) := by decide +kernel

theorem dep {k d i : Nat} (hk : k < 7) (h : 2 ^ d + i < 2 * tip0 k) : d < 10 ∧ 2 ^ d ≤ 512 := by
  have := (heads_ok k hk).2.1
  have h1 : d < 10 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  exact ⟨h1, (Nat.pow_le_pow_right (by decide) (by omega : d ≤ 9) : 2 ^ d ≤ 2 ^ 9)⟩

theorem shlN (i k : Nat) : (BitVec.ofNat 64 i <<< k : Word) = BitVec.ofNat 64 (2 ^ k * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]

theorem pack_eq {kind l i h2 n : Nat} (hk : kind < 16) (hl : l < 16) (hi : i < 4096) (hh : h2 < 32) (hn : n < 128) :
    packHdr0 0 kind l i h2 n 0 = BitVec.ofNat 64 (kind * 2 ^ 8 + l * 2 ^ 12 + h2 * 2 ^ 28 + (n * 2 ^ 33 + i * 2 ^ 16)) := by
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hn, Nat.zero_mod, Nat.zero_mod]
  congr 1; ring

theorem hdr_eq {A P i n kind l h2 : Nat} (hA : (A + P * 2 ^ 16) % 2 ^ 64 = kind * 2 ^ 8 + l * 2 ^ 12 + h2 * 2 ^ 28) (hk : kind < 16) (hl : l < 16) (hh : h2 < 32) (hP : P ≤ 512) (hi : i < P) (hn : n < 128) :
    (BitVec.ofNat 64 A + BitVec.ofNat 64 n <<< 33 + BitVec.ofNat 64 (P + i) <<< 16 : Word) = packHdr0 0 kind l i h2 n 0 := by
  rw [pack_eq hk hl (by omega) hh hn, ← hA, shlN, shlN, ad8, ad8, show A + 2 ^ 33 * n + 2 ^ 16 * (P + i) = (A + P * 2 ^ 16) + (n * 2 ^ 33 + i * 2 ^ 16) by ring]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]

/-- The bound of `MsCase.fts`. -/
def Pos40 : Prop := ∀ {c : Ctx} {t : Tr} {H k w : Nat}, MsCase c t H k w → 4 ≤ k → w < 2 ^ 40

theorem fits_tab {c : Ctx} {t : Tr} {H k w : Nat} (h : MsCase c t H k w) (h40 : 4 ≤ k → w < 2 ^ 40) (F tb hp : Nat) : Fits (msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)) c t 1 H 0 := by
  obtain ⟨hk, ht⟩ := case_tab h
  have ck := chk_tab k hk
  rw [← ht] at ck
  have nR := (heads_ok k hk).2.2.2.2.1
  have hw : ∀ d j, (msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)).w d j = BitVec.ofNat 64 (tN k d j) := fun d j => wordN k d j
  have r2 : ∀ d, d ≠ 0 → 2 ≤ 2 ^ d := fun d hd => by obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd; rw [Nat.succ_eq_add_one, pow_succ]; have := Nat.two_pow_pos e; omega
  refine fits_of (T := msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)) (H := H) (k := k) hk rfl rfl (fun _ => rfl) (fun i => by unfold msT; simp only [tip_bt_eq k hk]) rfl ?_ ?_ t 0 0 (by decide) ck
  · intro d i d0 hi hd
    obtain ⟨d10, d512⟩ := dep (d := d) (i := i) hk (by omega)
    change IsAsk _ (BitVec.ofNat 64 (2 ^ d + i) <<< 16 + (msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)).w (2 ^ d + i).log2 6) (BitVec.ofNat 64 w)
    rw [lg hi, hw]
    have nz : BitVec.ofNat 64 0 <<< 33 = (0#64 : Word) := by decide
    cases h with
    | ht l tree nds hl htr =>
      obtain ⟨e1, e2⟩ := (hdr_ht k hl).2 d d10 (by omega) (r2 d d0)
      have q := hdr_eq (n := 0) e1 (by decide) (by omega) e2 d512 hi (by decide)
      rw [nz, BitVec.add_zero, BitVec.add_comm] at q
      exact ⟨_, _, _, _, _, _, q, rfl, fun _ _ => rfl⟩
    | fts pos tops u u4 u6 hpos =>
      obtain ⟨-, -, e0, e1⟩ := hdr_fts H hk u4
      have dk : d < H := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
      have e1 := e1 d dk (r2 d d0)
      have q := hdr_eq (n := 0) (kind := 6) (l := 0) (h2 := H - d - 1) (by rw [e1]; omega) (by decide) (by decide) (by omega) d512 hi (by decide)
      rw [nz, BitVec.add_zero, BitVec.add_comm] at q
      have p40 := h40 u4
      refine ⟨KIND_BGS_MERKLE, 0, bgsWord1 w 0 0, i, H - d - 1, 0, q, by unfold bgsWord1; congr 1; omega, fun a b => ?_⟩
      change (if H - d = 0 then _ else _) = _
      rw [if_neg (by omega)]; rfl
  · intro d i n hi h1 h2 hn
    obtain ⟨d10, d512⟩ := dep hk h2
    have hn : n < tN k 0 1 := hn
    have d0 : d ≠ 0 := by rintro rfl; have := (heads_ok k hk).1; simp at hi h1; omega
    change IsAsk _ ((msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)).w (2 ^ d + i).log2 6 + BitVec.ofNat 64 n <<< 33 + (if (tN k 0 2 == 7) = true then 0#64 else BitVec.ofNat 64 (2 ^ d + i) <<< 16))
      (if (tN k 0 2 == 7) = true then BitVec.ofNat 64 w ||| ((BitVec.ofNat 64 (2 ^ d + i) - BitVec.ofNat 64 (tip0 k)) <<< 48) else BitVec.ofNat 64 w)
    rw [lg hi, hw]
    cases h with
    | ht l tree nds hl htr =>
      obtain ⟨e1, e2⟩ := (hdr_ht k hl).2 d d10 (by omega) (r2 d d0)
      rw [(hdr_ht k hl).1, if_neg (by decide), if_neg (by decide)]
      exact ⟨_, _, _, _, _, _, hdr_eq (n := n) e1 (by decide) (by omega) e2 d512 hi (by omega), rfl, fun _ _ => rfl⟩
    | fts pos tops u u4 u6 hpos =>
      obtain ⟨f1, f2, e0, -⟩ := hdr_fts H hk u4
      have dk : d = H := by
        have a1 : d < H + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [pow_succ]; omega)
        have a2 : H < d + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [pow_succ 2 d]; omega)
        omega
      subst dk
      have p40 := h40 u4
      rw [f1, if_pos (by decide), if_pos (by decide), f2, e0]
      refine ⟨KIND_BGS_NODE, 0, bgsWord1 w 0 i, 0, 0, n, ?_, ?_, fun a b => ?_⟩
      · rw [pack_eq (by decide) (by decide) (by decide) (by decide) (by omega), shlN, BitVec.add_zero, ad8]
        congr 1; ring
      · have s1 : (BitVec.ofNat 64 (2 ^ d + i) - BitVec.ofNat 64 (2 ^ d) : Word) = BitVec.ofNat 64 i := by rw [← ad8, BitVec.add_comm, BitVec.add_sub_cancel]
        rw [s1]
        apply BitVec.eq_of_toNat_eq
        have e : (BitVec.ofNat 64 i <<< 48 : Word).toNat = 2 ^ 48 * i := by rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
        rw [BitVec.toNat_or, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : w < 2 ^ 48), BitVec.toNat_ofNat]
        unfold bgsWord1; omega
      · change (if d - d = 0 then _ else _) = _
        rw [if_pos (by omega)]; rfl

/-! ### Cycles -/

theorem hard_le {T : Tab} : ∀ (t : Tr) (i : Nat), 212 * t.hardAt ≤ wW T t i
  | .tip r, i => by simp only [Tr.hardAt, wW, cEnt, wTip, tailC]; omega
  | .join _ n l r, i => by
    have h1 := hard_le (T := T) l (2 * i)
    have h2 := hard_le (T := T) r (2 * i + 1)
    simp only [Tr.hardAt, wW, cEnt, cHlf, wJoin, tailC]; omega

/-! ### `MsSpec3` -/

theorem ms_core {image : Image} {b en : Word} {q : Nat} {fk : MachineState → MachineState} {cl : List Reg} (hc : SrAt image b) (hEn : FrameIn fk Pre image b en) (hLv : FrameOut fk cl image b q) (hq : q ≤ 17)
    (hB : BatchTop image b 212 (wT 212)) (h40 : Pos40) : MsSpecCSafe cl image en := by
  intro s c t H k w tab heap hpc hgp hcase k3 htab t8 sp1 t1 h32 h5 h6 hin hst a0 a1 a2
  obtain ⟨st8, st0, st1⟩ := hst
  obtain ⟨hk, -⟩ := case_tab hcase
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  set sp := (s.getReg .x2).toNat with hsp
  have f := fits_tab hcase (h40 hcase) (sp - 144) tab.toNat heap.toNat
  have sm := sum_ok hcase (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)
  have hT : TabOK (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) := msT_ok hk (by omega) (by omega) (by omega) t8 (by omega) t1 (by omega) (by omega) h6
  have hL : Lim (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) := msT_lim hk
  have et : BitVec.ofNat 64 tab.toNat = tab := by simp
  have eh : BitVec.ofNat 64 heap.toNat = heap := by simp
  have htab' : MsTabAt s (BitVec.ofNat 64 tab.toNat) k := by rw [et]; exact htab
  have P : Pre (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) s := {
    sp := by
      change s.getReg .x2 = BitVec.ofNat 64 (sp - 144 + 144)
      rw [Nat.sub_add_cancel (by omega), hsp]; simp
    gp := hgp
    a0 := a0.trans et.symm
    a1 := a1.trans eh.symm
    a2 := a2
    tab := msT_w htab'
    inp := fun i h1 h2 => by
      have := hin i h1 h2
      rw [← eh, ad8, ad8] at this
      exact this
    w0 := msT_head hk
    hi := by change sp - 144 + 144 ≤ tab.toNat; omega }
  have h4 : 4 ≤ tip0 k := (by decide : ∀ k < 7, 4 ≤ tip0 k) k hk
  cases t with
  | tip r => have := f.1; change tip0 k ≤ 1 at this; omega
  | join β n tl tr =>
    have e := wAll_eq hT 212 f
    have w1 : ∀ (t : Tr) i, 212 * t.hardAt ≤ wT 212 (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) t i := fun t i => (hard_le t i).trans (Nat.le_add_right _ _)
    have top := SafeSimRun.inv ((top_spec hc hEn hLv hq (lazyTop hc) hB hT hL h4 f (w1 tl 2) (w1 tr 3) P P.sp P.hi ((flag_tab k hk).trans (if_pos k3)) hpc).run (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.1) (fit_search c (.join β n tl tr) H)
    have le : topC (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) 126 (wT 212) (.join β n tl tr) + 4 ≤ msCyc k := by have := left_ge k; rw [topC, e]; omega
    refine top.conseq (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ => ⟨⟨h1, h2, out_sub h3 ?_⟩, ⟨by omega, c2⟩, ?_⟩
    · have e1 : sp - 144 + 144 = sp := by omega
      change ∀ x ∈ [(0x1000, 0x1060), (0x110000, srTabHi), (sp - 144 + 112, sp - 144 + 144)] ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 k)] ++ [(sp - 144, sp - 144 + 144)], _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, exists_eq_or_imp, exists_eq_left, stk]
      omega
    · cases y with
      | none => exact h5
      | some p =>
        have h5 : u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.1 2 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.2 3 := h5
        rw [eh] at h5; exact ⟨h5.1, hf p rfl, h5.2.1, h5.2.2⟩

theorem ms_core_kg (hc : SrAt keygenImage KG_B_ms_search) (hB : BatchTop keygenImage KG_B_ms_search 212 (wT 212)) (h40 : Pos40) : MsSpecKGSafe keygenImage KG_PC_ms_search := by
  intro s c t H k tab heap hpc hgp hcase k3 htab t8 hspTab t1 h32 h5 h6 hin hst hs6 hz1 hz2
  obtain ⟨st8, st0, st1⟩ := hst
  obtain ⟨hk, -⟩ := case_tab hcase
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  set sp := (s.getReg .x2).toNat with hsp
  have hspEq : sp = tab.toNat := by rw [hsp, hspTab]
  have f := fits_tab hcase (h40 hcase) (sp - 144) tab.toNat heap.toNat
  have sm := sum_ok hcase (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)
  have hT : TabOK (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) := msT_ok hk (by omega) (by omega) (by omega) t8 (by omega) t1 (by omega) (by omega) h6
  have hL : Lim (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) := msT_lim hk
  have et : BitVec.ofNat 64 tab.toNat = tab := by simp
  have eh : BitVec.ofNat 64 heap.toNat = heap := by simp
  have htab' : MsTabAt s (BitVec.ofNat 64 tab.toNat) k := by rw [et]; exact htab
  have P : PreKG (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) s := {
    sp := by change s.getReg .x2 = BitVec.ofNat 64 (sp - 144 + 144); rw [Nat.sub_add_cancel (by omega), hsp]; simp
    tbEq := by change tab.toNat = sp - 144 + 144; omega
    gp := hgp
    s6 := hs6.trans eh.symm
    x2_0 := rfl
    tab := msT_w htab'
    inp := fun i h1 h2 => by have := hin i h1 h2; rw [← eh, ad8, ad8] at this; exact this
    w0 := msT_head hk
    z1 := hz1
    z2 := hz2 }
  have h4 : 4 ≤ tip0 k := (by decide : ∀ k < 7, 4 ≤ tip0 k) k hk
  cases t with
  | tip r => have := f.1; change tip0 k ≤ 1 at this; omega
  | join β n tl tr =>
    have e := wAll_eq hT 212 f
    have w1 : ∀ (t : Tr) i, 212 * t.hardAt ≤ wT 212 (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) t i := fun t i => (hard_le t i).trans (Nat.le_add_right _ _)
    have top := SafeSimRun.inv ((top_spec hc frameIn_kg frameOut_kg (by decide) (lazyTop hc) hB hT hL h4 f (w1 tl 2) (w1 tr 3) P P.sp (by change sp - 144 + 144 ≤ tab.toNat; omega) ((flag_tab k hk).trans (if_pos k3)) hpc).run (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.1) (fit_search c (.join β n tl tr) H)
    have le : topC (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) 126 (wT 212) (.join β n tl tr) + 4 ≤ msCyc k := by have := left_ge k; rw [topC, e]; omega
    refine top.conseq (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ => ⟨⟨h1, h2, out_sub h3 ?_⟩, ⟨by omega, c2⟩, ?_⟩
    · have e1 : sp - 144 + 144 = sp := by omega
      change ∀ x ∈ [(0x1000, 0x1060), (0x110000, srTabHi), (sp - 144 + 112, sp - 144 + 144)] ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 k)] ++ [(sp - 144, sp - 144 + 144)], _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, exists_eq_or_imp, exists_eq_left, stk]
      omega
    · cases y with
      | none => exact h5
      | some p =>
        have h5 : u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.1 2 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.2 3 := h5
        rw [eh] at h5; exact ⟨h5.1, hf p rfl, h5.2.1, h5.2.2⟩

theorem srAt_sign : SrAt signImage SG_B_ms_search :=
  ⟨codeAt_SG_ms_go, searchAt_sg, codeAt_SG_ms_base, codeAt_SG_ms_kids, codeAt_SG_ms_hjoin, codeAt_SG_ms_htip, codeAt_SG_ms_append, codeAt_SG_ms_link, codeAt_SG_ms_mark, codeAt_SG_ms_twins, codeAt_SG_ms_pair, codeAt_SG_ms_next_pair,
    codeAt_SG_ms_read, codeAt_SG_hash_merge_m, Or.inl codeAt_SG_hout_nodem⟩
theorem srAt_keygen : SrAt keygenImage KG_B_ms_search :=
  ⟨codeAt_KG_ms_go, searchAt_kg, codeAt_KG_ms_base, codeAt_KG_ms_kids, codeAt_KG_ms_hjoin, codeAt_KG_ms_htip, codeAt_KG_ms_append, codeAt_KG_ms_link, codeAt_KG_ms_mark, codeAt_KG_ms_twins, codeAt_KG_ms_pair, codeAt_KG_ms_next_pair,
    codeAt_KG_ms_read, codeAt_KG_hash_merge_m, Or.inr codeAt_KG_hout_nodem⟩

/-- **Both images**, from the bound for few-time positions. -/
theorem ms_sign (h40 : Pos40) : MsSpec3 signImage SG_PC_ms_search :=
  MsSpecC.spec3 (MsSpecCSafe.toMsSpecC (ms_core (fk := id) (cl := callerClob) srAt_sign frameIn_sg (frameOut_of srAt_sign leave_sg) (by decide) (batch_all srAt_sign (by decide)) h40))
/-- Keygen: the short frame of `SrFrameKG`, skipping zeroing loops on already-zero memory. -/
theorem ms_keygen_safe (h40 : Pos40) : MsSpecKGSafe keygenImage KG_PC_ms_search :=
  ms_core_kg srAt_keygen (batch_all srAt_keygen (by decide)) h40

theorem ms_keygen (h40 : Pos40) : MsSpecKG keygenImage KG_PC_ms_search := (ms_keygen_safe h40).toMsSpecKG

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE
