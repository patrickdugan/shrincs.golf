import ShrincsGolfCandidate.Match.Machine.WotsDpWord
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import Mathlib.Data.List.GetD

/-! # Lane W: `unrank_wots` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000

/-- The split that the program finds, and its block. -/
theorem split_math {l rk : Nat} (hl : l < 4) (hrk : rk < N_HTX l) :
    let x := find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk
    let R := cntW (htW l) (htRight l) (htV l - x.1)
    rk < 2 ^ 128 ∧ rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (htRight l) (htV l) (0 + j) ∧ x.1 ≤ htV l ∧ x.2 ≤ rk ∧ 0 < R ∧
      x.2 / R < cntW (htW l) 11 x.1 ∧ x.2 % R < R ∧
      unrankWots l rk = unrankHalf (htW l) 11 x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R) := by
  intro x R
  have hL : htLeft l = 11 := by interval_cases l <;> rfl
  have hN : N_HTX l < 2 ^ 128 := by interval_cases l <;> decide
  have hs : rk < ∑ j ∈ Finset.range (htV l + 1), sc (htW l) (htRight l) (htV l) (0 + j) := by
    rw [N_HTX_eq hl, hL] at hrk
    simpa only [Nat.zero_add, sc] using hrk
  obtain ⟨-, h2, h3, h4⟩ := find_spec _ _ _ _ hs
  change x.1 < _ at h2
  change x.2 < cntW (htW l) 11 x.1 * R at h3
  change rk = _ + x.2 at h4
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h3; simp at h3
  refine ⟨by omega, hs, by omega, by omega, hR, (Nat.div_lt_iff_lt_mul hR).2 h3, Nat.mod_lt _ hR, ?_⟩
  have hx : splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 rk = x := by
    rw [splitFind_eq, hL]; exact find_succ _ _ _ _ hs
  simp only [unrankWots, hx]
  rw [hL]

theorem addr_eq (b u v w c : Word) (h : u + v + w = c) : b + u + v + w = b + c := by
  rw [← h, BitVec.add_assoc b u v, BitVec.add_assoc b (u + v) w]

theorem unrank_run {image : Image} {b : Word} (hW : WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (hgp : s.getReg .x3 = 0x1000#64) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ 12050 ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  have F : htW l ≤ 54 ∧ htV l ≤ 444 ∧ 10 ≤ htRight l ∧ htRight l ≤ 11 ∧ htL l = 11 + htRight l ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ 0x10000 ≤ dpA l := by
    interval_cases l <;> decide
  obtain ⟨fw, fV, fg, fg', fL, f8, fb, flo⟩ := F
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hl hrk
  have hRlt := cnt_right_lt hl (htV l - (find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk).1)
  obtain ⟨t1, s1, p1, b8, b9, b18, b31, b10, b11, r1, m1⟩ := uwQ_run hc s hpc hl hm hm8 hmhi ha0
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := split_run hc fw fg' (Nat.le_succ_of_le fV) f8 fb (htV l + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact hdp k hk x hx) ms mr (by omega) (b10.trans ha1) (b11.trans ha2) b8 b9
  generalize find (sc (htW l) (htRight l) (htV l)) (htV l + 1) 0 rk = x at *
  generalize hRd : cntW (htW l) (htRight l) (htV l - x.1) = R at *
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 28 (w := 0xc21ff0ef#32) rfl rfl t2 p2
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := S2769.Machine.divmod128_64_spec hW.divmod_128_64 t4
    (p4.trans ((addr_eq _ _ _ _ 0#64 (by decide)).trans (BitVec.add_zero b))) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans c11) ((r4 _ (by decide)).trans c12) ((r4 _ (by decide)).trans c15)
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (cnt_lt64 fw (by omega) _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j15, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
    ((r5 .x3 (by decide)).trans ((r4 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))))
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 33 (w := 0x014000ef#32) rfl rfl t6 p6
  have M7 : ∀ a, t7.getMem a = s.getMem a := fun a => by rw [m7, m6, m5, m4, m2, m1]
  obtain ⟨t8, s8, p8, o13, r8, m8, dg8⟩ := half_run hh fw fV f8 fb flo 11 x.1 (x.2 / R) 0x1260 t7 (p7.trans (addr_eq _ _ _ _ _ (by decide))) (by omega) (by omega)
    mx (fun k hk y hy => by rw [M7]; exact hdp k hk y hy) mq (by omega) (by omega) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans c8))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
  rw [n1, bv_ret_align hc] at p8
  obtain ⟨t9, s9, p9, u10, u11, u14, u1, r9, m9⟩ := uwH_run hc t8 p8
  have k17 : t8.getReg .x17 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l - x.1)) := by
    rw [r8 .x17 (by decide), r7 .x17 (by decide), r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), c9]
  have k30 : t8.getReg .x30 = BitVec.ofNat 64 (htRight l) := by
    rw [r8 .x30 (by decide), r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide), r2 .x30 (by decide), b18]
  have k15 : t8.getReg .x15 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x15 (by decide), r7 .x15 (by decide), j15, i12]
  have k31 : t8.getReg .x31 = s.getReg .x1 := by
    rw [r8 .x31 (by decide), r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide), r2 .x31 (by decide), b31]
  have p9' : t9.pc = b + WOTS_unrank_half := p9.trans (by rw [BitVec.add_assoc]; exact congrArg (b + ·) (by decide))
  have M9 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t9.getMem a = s.getMem a := fun a ha => by
    rw [m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  obtain ⟨t11, s11, p11, -, r11, m11, dg11⟩ := half_run hh fw fV f8 fb flo (htRight l) (htV l - x.1) (x.2 % R) (0x1260 + 8 * 11) t9
    p9' (by omega) fg' (by omega)
    (fun k hk y hy => by rw [M9 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact hdp k hk y hy) (by rw [hRd]; exact mm) (by omega) (by omega)
    (u10.trans k15) (u11.trans k17) ((r9 _ (by decide)).trans o13) (u14.trans k30)
  rw [u1, k31] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * htL l ≤ a.toNat → t11.getMem a = s.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M9 a (by omega)]
  have R11 : RegsPreserved callerClob s t11 :=
    (((((((r1.trans r2 (c := callerClob) (by decide) (by decide)).trans r4 (c := callerClob) (fun _ h => h) (by decide)).trans r5
      (c := callerClob) (fun _ h => h) (by decide)).trans r6 (c := callerClob) (fun _ h => h) (by decide)).trans r7
      (c := callerClob) (fun _ h => h) (by decide)).trans r8 (c := callerClob) (fun _ h => h) (by decide)).trans r9
      (c := callerClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  refine ⟨t11, _, _, ?_, ?_, (((((((s1.trans s2).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s11,
    ⟨p11, R11, fun a ha => M11 a (ha _ List.mem_cons_self)⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · have hlen : (unrankHalf (htW l) 11 x.1 (x.2 / R)).length = 11 := (Scheme.Counts.unrankHalf_spec _ _ _ _ mq).1
    rw [mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega

end ShrincsGolfCandidate.S2769.Machine.WDp
