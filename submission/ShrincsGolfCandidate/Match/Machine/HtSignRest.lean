import ShrincsGolfCandidate.Match.Machine.HtSignStep

/-! # `HtSignSpec` from the parts of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem sbind {image : Image} {s : MachineState} {α β : Type} {f : OracleComp HashSpec α} {g : α → OracleComp HashSpec β} {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop} (h₁ : SimRun image s f m₁ P) (h₂ : ∀ t a c₁, P t a c₁ → SimRun image t (g a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) (hm : m₁ + m₂ ≤ m) :
    SimRun image s (f >>= g) m Q := (SimRun.bind_flat h₁ fun t a c h _ => h₂ t a c h).conseq hm fun _ _ _ h _ => h

/-! ### Ranges -/

/-- First path slot of the layers from `l` on. -/
def lay4 (p : HTPos) (l : Nat) : Nat := if l < 4 then laySlot p l else 37

/-- What is written while layer `l` waits and after that: nothing of the finished layers. -/
def wL (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070 + 8 * l, 0x1090), (0x10a0 + 16 * l, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20 + 8 * l, 0x1a40),
    (slotA (1 + htChainOff l), slotA 133), (mnodeA (lay4 p l), mnodeA 37),
    (0x4000, 0x40a0), (0x4100, 0x4428), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), (F - 304, F), (F + 152, F + 224)]

theorem lay_nums (p : HTPos) {l : Nat} (hl : l < 4) : lay4 p l = laySlot p l ∧ lay4 p (l + 1) = pEnd p l ∧ laySlot p l ≤ pEnd p l ∧ pEnd p l ≤ 37 := by
  obtain ⟨_, _, _, _, h5, _, _, h8, h9, _⟩ := pos_nums p hl
  refine ⟨if_pos hl, ?_, Nat.le_add_right _ _, h5⟩
  rw [lay4]
  split_ifs with h
  · exact h8 (by omega)
  · exact (h9 (by omega)).symm

/-- Numbers for the range proofs of layer `l`. -/
theorem rgn (p : HTPos) {l : Nat} (hl : l < 4) : mnodeA (lay4 p l) = mnodeA (laySlot p l) ∧ mnodeA (lay4 p (l + 1)) = mnodeA (pEnd p l) ∧ mnodeA (pEnd p l) ≤ 0x3540 ∧
    0x30a0 ≤ mnodeA (laySlot p l) ∧ mnodeA (laySlot p l) ≤ mnodeA (pEnd p l) ∧ slotA 133 = 0x30a0 ∧ mnodeA 37 = 0x3540 ∧ MS_STATE = 0x110000 ∧ MS_TAB_END = 0xdd3000 ∧ ADDR_UB = 0x4900 := by
  obtain ⟨l1, l2, l3, l4⟩ := lay_nums p hl
  refine ⟨by rw [l1], by rw [l2], ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> unfold mnodeA <;> omega

theorem wL_free (p : HTPos) {l F : Nat} (hl : l < 4) (hF : Fr F) : ∀ rng ∈ wL p l F, Free rng := by
  obtain ⟨g1, g2, g3⟩ := off_nums hl
  obtain ⟨n1, n2, n3⟩ := hF.num
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p hl
  rw [wL]; rng; unfold Free; simp only; omega

/-- `rs` lies in `wL p l F`. -/
def In (p : HTPos) (l F : Nat) (rs : List (Nat × Nat)) : Prop := ∀ a : Word, (∀ rng ∈ wL p l F, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ rs, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat

section
variable {p : HTPos} {l F : Nat}

theorem in_next (hl : l < 4) : In p l F (wL p (l + 1) F) := by
  intro a ha
  obtain ⟨o1, o2, o3⟩ := off_nums hl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p hl
  unfold wL at ha ⊢; rngat ha; omega
theorem in_sib0 (hl : l < 4) : In p l F (sibR l F) := by
  intro a ha; unfold wL at ha; unfold sibR; rngat ha; omega
theorem in_sib (hl : l < 3) : In p l F (sibR (l + 1) F) := by
  intro a ha; unfold wL at ha; unfold sibR; rngat ha; omega
theorem in_sib0r : In p 0 F (sib0R F) := by
  intro a ha; unfold wL at ha; unfold sib0R; rngat ha; omega
theorem in_ag0 : In p 0 F ag0R := by
  intro a ha; unfold wL at ha; unfold ag0R; rngat ha; omega
theorem in_tree (hl : l < 3) : In p l F (treeR p l F) := by
  intro a ha
  obtain ⟨o1, o2, o3⟩ := off_nums (show l < 4 by omega)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p (show l < 4 by omega)
  unfold wL at ha; unfold treeR uMem; simp only [List.cons_append, List.nil_append]; rngat ha; omega
theorem in_keep (hl : l ≤ 4) : In p l F (keepR F) := by
  intro a ha; unfold wL at ha; unfold keepR; rngat ha; omega
theorem in_top : In p 3 F (topR p F) := by
  intro a ha
  obtain ⟨q1, _⟩ := rgn p (show 3 < 4 by decide)
  unfold wL at ha; unfold topR; rngat ha; omega

/-! ### Frames -/

theorem ctr_addr : ADDR_CTRS + BitVec.ofNat 64 (8 * l) = BitVec.ofNat 64 (0x1070 + 8 * l) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]
theorem non_addr : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + l)) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by
  rw [show ADDR_SMALL_DIGS = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add]; congr 1; omega

theorem w2_frame {rs : List (Nat × Nat)} {s t : MachineState} {x : Nat} (hl : l < 4) (hm : MemEqOutside rs s t) (h : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) x)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 0x10a0 + 16 * l ∨ 0x10a0 + 16 * l + 16 ≤ rng.1) : W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) x := by
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  unfold W2At at h ⊢
  rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at h ⊢
  exact ⟨(fr hm (by omega) fun r h => by have := hr r h; omega).trans h.1, (fr hm (by omega) fun r h => by have := hr r h; omega).trans h.2⟩

/-- Coefficients at a fixed place. -/
theorem coef_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s (BitVec.ofNat 64 a) cs) (ha : a < 2 ^ 32)
    (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 296 ≤ rng.1) : CoefAt t (BitVec.ofNat 64 a) cs := by
  have := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun r hrm => ?_).trans h.last⟩
  · rw [← BitVec.ofNat_add]; exact node_frame hm (by rw [BitVec.ofNat_add]; exact h.mem i hi) (by omega) fun r hrm => by have := hr r hrm; omega
  · have := hr r hrm
    rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, ofN (by omega)]; omega

theorem lim_frame {s t : MachineState} {o : LayerOut} (hF : Fr F) (hl : l < 4) (h : LayerInMem s p l o) (hm : MemEqOutside (wL p (l + 1) F) s t) : LayerInMem t p l o := by
  obtain ⟨hlo, hhi, _⟩ := hF.num
  obtain ⟨o1, o2, o3⟩ := off_nums hl
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn p hl
  unfold wL at hm
  refine ⟨?_, ?_, w2_frame hl hm h.rem (by rng; omega), fun c hc => ?_, fun j hj => ?_⟩
  · rw [← h.ctr, ctr_addr]; exact fr hm (by omega) (by rng; omega)
  · have := h.nonce
    rw [NonceAt, non_addr] at this ⊢
    exact (fr hm (by omega) (by rng; omega)).trans this
  · have e : slotA (1 + htChainOff l + c) = slotA (1 + htChainOff l) + 32 * c := by unfold slotA; ring
    exact node_frame hm (h.chains c hc) (by omega) (by rng; omega)
  · have hj' : j < nP p l := hj
    have e : mnodeA (laySlot p l + j) + 32 ≤ mnodeA (pEnd p l) ∧ mnodeA (laySlot p l) ≤ mnodeA (laySlot p l + j) := by unfold mnodeA pEnd; omega
    exact node_frame hm (h.path j hj) (by omega) (by rng; omega)

/-- A waiting layer, while the sibling leaf of the next one is computed. -/
theorem Wait.sib {s t : MachineState} {ctr : Nat} {pre : Pre} {ds : List Nat} (hF : Fr F) (hl : l < 3) (h : Wait s p F l ctr pre ds) (hm : MemEqOutside (sibR (l + 1) F) s t) :
    Wait t p F l ctr pre ds := by
  obtain ⟨hlo, hhi, _⟩ := hF.num
  have hL : htL l ≤ 22 := by interval_cases l <;> decide
  unfold sibR at hm
  have k : ∀ n : Nat, 192 ≤ n → n < 224 → t.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n _ _ => fr hm (by omega) (by rng; omega)
  refine ⟨⟨?_, wdigs_frame hm h.got.wd hL (by rng; omega), h.got.lt⟩, h.lf, h.mer, node_frame (a := 0x1360) hm h.nd (by decide) (by rng; omega),
    fun h3 => coef_frame (a := 0x4300) hm (h.co h3) (by decide) (by rng; omega), w2_frame (by omega) hm h.rem (by rng; omega), h.pt.frame hm (by omega) (by rng; omega),
    (k _ (by decide) (by decide)).trans h.tree, (k _ (by decide) (by decide)).trans h.leaf, (k _ (by decide) (by decide)).trans h.node, (k _ (by decide) (by decide)).trans h.row⟩
  rw [← h.got.ctr, ctr_addr]; exact fr hm (by omega) (by rng; omega)

theorem Sib.frame {rs : List (Nat × Nat)} {s t : MachineState} {up : Pre} (hF : Fr F) (hl : l < 4) (h : Sib s p F l up) (hm : MemEqOutside rs s t) (hr : LR t F l l (topH l) p)
    (h1 : ∀ rng ∈ rs, rng.2 ≤ F + 168 ∨ F + 192 ≤ rng.1) (h2 : ∀ rng ∈ rs, rng.2 ≤ 0x4700 ∨ 0x4828 ≤ rng.1)
    (h3 : ∀ rng ∈ rs, rng.2 ≤ 0x10a0 + 16 * l ∨ 0x10a0 + 16 * l + 16 ≤ rng.1) : Sib t p F l up := by
  obtain ⟨hlo, hhi, _⟩ := hF.num
  exact ⟨hr, h.lf, h.mer, node_frame hm h.nd (by omega) fun r hr => by have := h1 r hr; omega, fun h' => coef_frame (a := 0x4700) hm (h.co h') (by decide) h2, w2_frame hl hm h.rem h3⟩

/-! ### The layers from a waiting one on -/

/-- Steps, own cycles and blocks while `n` trees are left. -/
def cyR : Nat → Nat | 0 => 90000 | n + 1 => (trCyc (2 - n) + msCyc (2 - n) + PC * mTop (2 - n)) + 90600 + cyR n
def blR : Nat → Nat | 0 => 931 | n + 1 => sibBl (3 - n) + (trBl (2 - n) + mTop (2 - n) + 1) + blR n

/-- The limits of `HtSignSpec`: entry, sibling leaf (read), repeated call and `hs_keep` of round 0, the rest, exit. -/
theorem limits : 30 + 800 + 30 + 300 + cyR 3 + 17 ≤ HS_CYC ∧ 1 + blR 3 ≤ HS_BL := by decide +kernel

abbrev oD : LayerOut := ⟨0, 0, [], [], (0, 0)⟩

def AllPost (s : MachineState) (p : HTPos) (l F n : Nat) (t : MachineState) (r : Nat ⊕ List LayerOut) (c : ExecCost) : Prop :=
  t.pc = hsP 174 ∧ RegsPreserved allClob s t ∧ MemEqOutside (wL p l F) s t ∧ Cost c (cyR n) (blR n) ∧
  match r with
  | .inl k => k < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 k
  | .inr os => t.getReg .x10 = -1 ∧ os.length = n + 1 ∧ ∀ j < n + 1, LayerInMem t p (l + j) (os.getD j oD)
end

theorem rest_run (hS : SibSpec) (hT : TreeRSpec) (hK : KeepSpec) (hO : TopSpec) {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F : Nat} (hF : Fr F) :
    ∀ (n l ctr : Nat) (pre : Pre) (ds : List Nat) (s : MachineState), l + n = 3 → (l = 3 → ctr = 0) → s.pc = (if l < 3 then hsP 15 else hsP 163) → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → Env s seed t3 gd →
      LR s F l (l + 1) (topH l) gd.pos → Wait s gd.pos F l ctr pre ds → (l = 3 → pre.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0) →
      (l = 3 → s.getReg .x6 = BitVec.ofNat 64 0x4420) →
      SimRun signImage s (signRestS (againU fullUP) seed t3 gd.pos n l ctr pre ds) (cyR n + blR n) (AllPost s gd.pos l F n) := by
  intro n
  induction n with
  | zero =>
    intro l ctr pre ds s hn hc hpc hgp _ henv hr hw ht h6
    obtain rfl : l = 3 := by omega
    obtain rfl := hc rfl
    rw [signRestS]
    refine sbind (m₂ := 0) (hO s seed t3 gd F pre ds hF hpc hgp (h6 rfl) henv hr hw (ht rfl)) ?_ (by decide)
    rintro t o c ⟨p1, v10, lm, r1, m1, k1⟩
    refine sdone (Steps.refl _) ⟨p1, r1, m1.mono in_top, cost_mono (cost_add k1 (cost_st 0 0)) le_rfl le_rfl, v10, rfl, fun j hj => ?_⟩ le_rfl
    obtain rfl : j = 0 := by omega
    exact lm
  | succ n ih =>
    intro l ctr pre ds s hn _ hpc hgp htp henv hr hw _ _
    have hl : l < 3 := by omega
    have e2 : 2 - n = l := by omega
    have e3 : 3 - n = l + 1 := by omega
    obtain ⟨hlo, hhi, hh⟩ := hF.num
    obtain ⟨o1, o2, o3⟩ := off_nums (show l < 4 by omega)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos (show l < 4 by omega)
    rw [if_pos hl] at hpc
    rw [signRestS, cyR, blR, e2, e3]
    unfold AllPost
    rw [cyR, blR, e2, e3]
    generalize hA : trCyc l + msCyc l + PC * mTop l = A
    generalize hB : trBl l + mTop l + 1 = B
    refine sbind (m₂ := A + 600 + B + (cyR n + blR n)) (hS s seed t3 gd F (l + 1) hF (by omega) (by omega) hpc hgp htp hr.x2 hr.x20 henv) ?_ (by omega)
    rintro t1 up c1 ⟨p1, sb1, v8, tp1, r1, m1, k1⟩
    rw [if_neg (by omega)] at p1
    have M1 := m1.mono (in_sib (p := gd.pos) hl)
    have E1 := henv.frame M1 (wL_free gd.pos (by omega) hF)
    have hT1 := hT t1 seed t3 gd F l ctr pre up ds hF hl p1 ((r1 .x3 (by decide)).trans hgp) E1 (hw.sib hF hl m1) sb1 v8
    rw [hA, hB] at hT1
    refine sbind (m₂ := 300 + (cyR n + blR n)) hT1 ?_ (by omega)
    rintro t2 res c2 ⟨r2, m2, k2, hres⟩
    have M2 := m2.mono (in_tree (p := gd.pos) hl)
    cases res with
    | inl k =>
      obtain ⟨rfl, p2, v10⟩ := hres
      exact sdone (Steps.refl _) ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), M1.trans M2, cost_mono (cost_add k1 (cost_add k2 (cost_st 0 0))) (by omega) (by omega), by omega, v10⟩ (by omega)
    | inr x =>
      obtain ⟨o, d⟩ := x
      obtain ⟨p2, lr2, got2, lm2, pt2⟩ := hres
      have E2 := E1.frame M2 (wL_free gd.pos (by omega) hF)
      have sb2 : Sib t2 gd.pos F (l + 1) up := by
        unfold treeR uMem at m2; simp only [List.cons_append, List.nil_append] at m2
        exact sb1.frame hF (by omega) m2 lr2 (by rng; omega) (by rng; omega) (by rng; omega)
      obtain ⟨t4, k, hk, s3, p3, lr3, w3, r3, m3, x3⟩ := hK t2 gd.pos F (l + 1) 0 up d hF (by omega) p2 ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) sb2 got2 pt2
      have M3 := m3.mono (in_keep (p := gd.pos) (l := l + 1) (by omega))
      have hi := ih (l + 1) 0 up d t4 (by omega) (fun _ => rfl) p3 ((r3 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))) ((r3 .x4 (by decide)).trans ((r2 .x4 (by decide)).trans ((r1 .x4 (by decide)).trans htp))) (E2.frame M3 (wL_free gd.pos (by omega) hF)) lr3 w3 tp1 (fun _ => x3)
      refine srun s3 (m := cyR n + blR n) (sbind (m₂ := 0) hi ?_ le_rfl) (by omega)
      rintro u r c4 ⟨p4, r4, m4, k4, hr4⟩
      have R : RegsPreserved allClob s u := ((r1.trans r2 (c := allClob) (fun _ h => h) (fun _ h => h)).trans r3 (c := allClob) (fun _ h => h) (fun _ h => h)).trans r4 (fun _ h => h) (fun _ h => h)
      have M34 : MemEqOutside (wL gd.pos (l + 1) F) t2 u := M3.trans m4
      have M : MemEqOutside (wL gd.pos l F) s u := (M1.trans M2).trans (M34.mono (in_next (by omega)))
      have K := cost_add k1 (cost_add k2 (cost_add (cost_st k k) (cost_add k4 (cost_st 0 0))))
      cases r with
      | inl k' => exact sdone (Steps.refl _) ⟨p4, R, M, cost_mono K (by omega) (by omega), hr4⟩ le_rfl
      | inr os =>
        obtain ⟨v10, hlen, hlm⟩ := hr4
        refine sdone (Steps.refl _) ⟨p4, R, M, cost_mono K (by omega) (by omega), v10, by rw [List.length_cons, hlen], fun j hj => ?_⟩ le_rfl
        rcases j with _ | j
        · exact lim_frame hF (by omega) lm2 M34
        · have := hlm j (by omega)
          rw [show l + (j + 1) = l + 1 + j by omega]; exact this

/-- **`ht_sign` from its parts.** -/
theorem sign_of (hN : EntrySpec) (hX : ExitSpec) (hS : SibSpec) (hS0 : Sib0Spec) (hC : Ag0Spec) (hT : TreeRSpec) (hK : KeepSpec) (hO : TopSpec) : HtSignSpec := by
  intro s seed t3 gd s0 d0 msg hpc hgp htp hro hms hgd hseed htop hdp hsp hhi hlf hmer hnd hco hwd hdl hL hR hk1 hk2
  have hM : MS_STATE = 0x110000 := rfl
  have hE : MS_TAB_END = 0xdd3000 := rfl
  obtain ⟨sp8, splo, _⟩ := hsp
  obtain ⟨F, hFe⟩ : ∃ F, (s.getReg .x2).toNat = F + 224 := ⟨(s.getReg .x2).toNat - 224, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 224) := by rw [← hFe, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hF : Fr F := ⟨by omega, by omega, by omega⟩
  obtain ⟨hlo, hhi', hh⟩ := hF.num
  have hu6 : gd.pos.uLog ≤ 6 := by
    have h1 := (pos_nums gd.pos (l := 1) (by decide)).2.1; have h3 := (pos_nums gd.pos (l := 3) (by decide)).2.1
    change shallow 1 gd.pos.lf1.val ≤ 1 at h1; change shallow 3 gd.pos.lf3.val ≤ 1 at h3
    unfold HTPos.uLog HTPos.sh; omega
  obtain ⟨t1, s1, p1, v2, v20, sv1, fm1, pt1, r1, m1⟩ := hN s F gd.pos.uLog msg hF hpc hgp h2 hu6 hgd.uLog hL hR
  have env1 : Env t1 seed t3 gd := Env.frame ⟨hro, hms, hgd, hseed, htop, hdp⟩ m1 (by rng; unfold Free; dsimp only; omega)
  have nd1 : NodeAt t1 ADDR_AUTH0 s0.nd := node_frame (a := 0x1360) m1 hnd (by decide) (by rng; omega)
  have co1 : CoefAt t1 0x4700#64 s0.coefs := coef_frame (a := 0x4700) m1 hco (by decide) (by rng; omega)
  have wd1 : WDigs t1 d0 (htL 0) := wdigs_frame m1 hwd (by decide) (by rng; omega)
  have B := limits
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := rgn gd.pos (show 0 < 4 by decide)
  have fre := wL_free gd.pos (l := 0) (by decide) hF
  have e47 : slotA (1 + htChainOff 0) = slotA 47 ∧ slotA 47 = 0x25e0 ∧ lay4 gd.pos 0 = gd.pos.uLog := ⟨rfl, rfl, rfl⟩
  -- the end, from any state at `hs_ret`
  have fin : ∀ t2 : MachineState, t2.pc = hsP 174 → RegsPreserved allClob t1 t2 → MemEqOutside (wL gd.pos 0 F) t1 t2 → ∃ u, Steps signImage t2 17 17 u ∧
      Ret s u callerClob [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20, 0x1a40),
        (slotA 47, slotA 133), (mnodeA gd.pos.uLog, mnodeA 37), (0x4000, 0x40a0), (0x4100, 0x4428), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), stk s 528] ∧
      u.getReg .x10 = t2.getReg .x10 ∧ ∀ a, u.getMem a = t2.getMem a := by
    intro t2 p2 r2 m2
    unfold wL at m2
    rw [e47.1, e47.2.2] at m2
    have sv2 : Sv s t2 F := fun i hi => (fr m2 (by omega) (by rng; omega)).trans (sv1 i hi)
    obtain ⟨u, su, pu, w10, ru, mu⟩ := hX s t2 F hF p2 h2 ((r2 _ (by decide)).trans v2) sv2 (r1.trans r2 (by decide) (by decide))
    refine ⟨u, su, ⟨pu, ru, fun a ha => ?_⟩, w10, mu⟩
    simp only [stk, hFe, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mu, m2 a (by rng; omega), m1 a (by rng; omega)]
  rw [signLayers60S]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = HS_CYC := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = HS_BL := ⟨_, rfl⟩
  obtain ⟨C, hC3⟩ : ∃ C, C = cyR 3 := ⟨_, rfl⟩
  obtain ⟨D, hB3⟩ : ∃ D, D = blR 3 := ⟨_, rfl⟩
  rw [← hZ, ← hW, ← hC3, ← hB3] at B
  rw [← hZ, ← hW]
  -- the sibling leaf of layer 0, read
  obtain ⟨t2, k2, c2, hkk, hcc, s2, p2, sb2, v8, r2, m2⟩ := hS0 t1 seed t3 gd F s0 hF p1 ((r1 .x3 (by decide)).trans hgp) ((r1 .x4 (by decide)).trans htp) v2 v20 env1 hlf hmer nd1 co1
  have M2 := m2.mono (in_sib0r (p := gd.pos))
  unfold sib0R at m2
  have wd2 : WDigs t2 d0 (htL 0) := wdigs_frame m2 wd1 (by decide) (by rng; omega)
  refine srun (s1.trans s2) (m := 30 + 300 + (C + D) + 17) ?_ (by clear * - B hkk; omega)
  -- the repeated call
  have hC1 := hC t2 gd msg F s0 d0 hF p2 ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) (fm1.frame m2 (by omega) (by rng; omega)) hk1 hk2 sb2 wd2 hdl
  refine sbind (m₂ := 300 + (C + D) + 17) hC1 ?_ (by omega)
  rintro t4 _ c4 ⟨p4, lr4, got4, r4, m4, k4⟩
  have M4 := m4.mono (in_ag0 (p := gd.pos) (F := F))
  have R4 := r2.trans r4 (c := allClob) (fun _ h => h) (fun _ h => h)
  unfold ag0R at m4
  have sb4 := sb2.frame hF (by decide) m4 lr4 (by rng; omega) (by rng; omega) (by rng; omega)
  have pt4 : PT t4 F (laySlot gd.pos 0) := (PT.frame pt1 m2 (by omega) (by rng; omega)).frame m4 (by omega) (by rng; omega)
  obtain ⟨t5, k, hk, s5, p5, lr5, w5, r5, m5, -⟩ := hK t4 gd.pos F 0 0 s0 d0 hF (by decide) p4 ((R4 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp)) sb4 got4 pt4
  have M5 := (M2.trans M4).trans (m5.mono (in_keep (p := gd.pos) (l := 0) (by decide)))
  have hrun := rest_run hS hT hK hO (seed := seed) (t3 := t3) (gd := gd) hF 3 0 0 s0 d0 t5 rfl (fun h => absurd h (by decide)) p5 ((r5 .x3 (by decide)).trans ((R4 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))) ((r5 .x4 (by decide)).trans ((R4 .x4 (by decide)).trans ((r1 .x4 (by decide)).trans htp))) (env1.frame M5 fre) lr5 w5 (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  rw [← hC3, ← hB3] at hrun
  refine srun s5 (m := C + D + 17) (SimRun.then_steps_var (M := 17) hrun ?_) (by omega)
  rintro t6 r c6 ⟨p6, r6, m6, k6, hr6⟩ _
  rw [← hC3, ← hB3] at k6
  obtain ⟨u, su, hret, w10, mu⟩ := fin t6 p6 ((R4.trans r5 (c := allClob) (fun _ h => h) (fun _ h => h)).trans r6 (fun _ h => h) (fun _ h => h)) (M5.trans m6)
  refine ⟨17, 17, u, le_rfl, su, hret, cost_mono (cost_add (cost_st (29 + k2) (29 + c2)) (cost_add k4 (cost_add (cost_st k k) (cost_add k6 (cost_st 17 17)))))
    (by clear * - B hcc hk; omega) (by clear * - B; omega), ?_⟩
  cases r with
  | inl j => exact ⟨hr6.1, w10.trans hr6.2⟩
  | inr os =>
    obtain ⟨v10, hlen, hlm⟩ := hr6
    exact ⟨w10.trans v10, hlen, fun l hl => lim_frame hF hl (by have := hlm l hl; rwa [Nat.zero_add] at this) (fun a _ => mu a)⟩

end ShrincsGolfCandidate.S2769.Machine.HtS
