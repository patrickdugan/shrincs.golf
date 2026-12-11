import ShrincsGolfCandidate.Match.Machine.FtsSignOwn

/-! # `bgs_sign`: the 15 rounds, with the two buffers swapped after each -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

shrincs_block bO5 := symRun {} ((CODE_bgs_sign.drop 37).take 5) 0x28a8#64 40

def rdClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]

def Bufs (src dst : Nat) : Prop := src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000
theorem Bufs.swap {src dst : Nat} (h : Bufs src dst) : Bufs dst src := by unfold Bufs at *; omega

/-- State at the head of round `r`. -/
structure RdEnv (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (r src dst : Nat) (tops : List (Node × Node)) : Prop where
  pc : s.pc = 0x2828#64
  ro : RodataAt s
  dig : DigestInMem s gd
  sd : SkSeedInMem s seed
  tp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops
  sp : StackOK s 144
  hi : (s.getReg .x2).toNat ≤ RODATA_LO
  h3 : s.getReg .x3 = 0x1000#64
  h4 : s.getReg .x4 = 0x1000000#64
  h8 : s.getReg .x8 = BitVec.ofNat 64 src
  h9 : s.getReg .x9 = BitVec.ofNat 64 dst
  h22 : s.getReg .x22 = BitVec.ofNat 64 r

/-- Words changed when the edges go to slots `[1 + a, 1 + b)` and the guard to `g` slots from slot 0. -/
def rdR (a b g sp : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (sp - 144, sp), (slotA (1 + a), slotA (1 + b)),
    (slotA 0, slotA g)]

theorem rdR_out {a b g sp n w : Nat} (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (h1' : n + w < 0x1240 ∨ 0x1260 ≤ n) (h2 : n + w < 0x4500 ∨ 0x4540 ≤ n)
    (h3 : n + w < 0x5c200 ∨ 0x5c600 ≤ n) (h4 : n + w < 0xa0000 ∨ 0xb0000 ≤ n) (h5 : n + w < sp - 144 ∨ sp ≤ n)
    (h6 : n + w < slotA (1 + a) ∨ slotA (1 + b) ≤ n) (h7 : n + w < slotA 0 ∨ slotA g ≤ n) : ∀ x ∈ rdR a b g sp, n + w < x.1 ∨ x.2 ≤ n := by
  simp only [rdR, List.forall_mem_cons]
  exact ⟨h1, h1', h2, h3, h4, h5, h6, h7, fun _ h => absurd h List.not_mem_nil⟩

/-- Cycles besides the hash calls, steps and compressions of a round. -/
def rdK (r : Nat) : Nat := nCap r * 12011 + 335

theorem bge_val {r : Nat} (hr : r < 15) {x : Word} (hx : x = BitVec.ofNat 64 r) :
    (if !(x + 18446744073709551615#64).slt 0#64 then 0x2828#64 else 0x28bc#64) = (if r = 0 then 0x28bc#64 else 0x2828#64) ∧
      (r ≠ 0 → x + 18446744073709551615#64 = BitVec.ofNat 64 (r - 1)) := by
  subst hx; revert r; decide

theorem oneRound {F : Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst : Nat}
    {tops : List (Node × Node)} (h : RdEnv s seed gd r src dst tops) (hr : r < 15) (hbuf : Bufs src dst) :
    SimRun signImage s (seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0) (nCap r * (F + 11) + 335)
      (fun t os c => t.pc = (if r = 0 then 0x28bc#64 else 0x2828#64) ∧ (r ≠ 0 → t.getReg .x22 = BitVec.ofNat 64 (r - 1)) ∧
        t.getReg .x8 = BitVec.ofNat 64 dst ∧ t.getReg .x9 = BitVec.ofNat 64 src ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
        t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ RegsPreserved rdClob s t ∧
        MemEqOutside (rdR (eEnd r) (eEnd (r + 1)) (gSlot r) (s.getReg .x2).toNat) s t ∧ os.length = nOwners gd.pos.U r ∧
        (∀ j < nOwners gd.pos.U r, OwnOut t gd r dst j (os.getD j ((0, 0), 0, []))) ∧ Cost c (rdK r) (nCap r * B r)) := by
  obtain ⟨hc, hc0⟩ := nOwners_cap gd.pos r
  obtain ⟨u, k, y, hk, hy, su, pu, u18, u19, u20, u21, u23, uf, ru, mu⟩ := roundPre s h.pc h.h3 h.h4 gd r hr h.h22 h.ro h.dig
  have u2 := ru .x2 (by decide)
  obtain ⟨e1, e2, e3⟩ := h.sp
  have hL := h.hi
  have near : ∀ n w, n + w < 0x1240 ∨ 0x1260 ≤ n → ∀ x ∈ [((0x1240 : Nat), (0x1260 : Nat))], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by
    simpa using h
  have hu : OwEnv u seed gd r src dst tops := by
    refine ⟨ro_frame mu (fun n hn => near n 0 (by unfold RODATA_LO at hn; omega)) h.ro, dig_frame mu (fun n a b c => near n 0 (by omega)) h.dig,
      seed_frame mu (near 0x10 8 (by decide)) h.sd, uf, h.tp.imp id fun ⟨a, b⟩ => ⟨a, tops_frame mu ?_ ?_ (fun n hn hn' => near n 16 ?_) b⟩,
      ⟨by rw [u2]; exact e1, by rw [u2]; exact e2, by rw [u2]; exact e3⟩, by rw [u2]; exact hL, (ru _ (by decide)).trans h.h3, (ru _ (by decide)).trans h.h4,
      (ru _ (by decide)).trans h.h8, (ru _ (by decide)).trans h.h9, u18, u19, u21, (ru _ (by decide)).trans h.h22, u23⟩
    · unfold Bufs at hbuf; omega
    · rw [a]; exact (nOwners_cap gd.pos (r + 1)).1
    · unfold Bufs at hbuf; omega
  obtain ⟨m, hm⟩ : ∃ m, nOwners gd.pos.U r = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
  have h1 := ownLoop hO hr hbuf m 0 u (by omega) hu pu u20
  rw [← hm, Nat.zero_add] at h1
  have hF : nOwners gd.pos.U r * (F + 11) ≤ nCap r * (F + 11) := Nat.mul_le_mul_right _ hc
  have hB : nOwners gd.pos.U r * B r ≤ nCap r * B r := Nat.mul_le_mul_right _ hc
  have hst : 64 * nOwners gd.pos.U r ≤ 0x8000 := by
    unfold nCap at hc; split_ifs at hc <;> omega
  refine SimRun.conseq (m₁ := k + nOwners gd.pos.U r * (F + 11) + 5) (SimRun.then_steps_var (SimRun.steps_then su h1) ?_) (by omega) (fun t a c h _ => h)
  rintro t os c ⟨c, ⟨pt, rt, mt, hl, ho, hcost⟩, _, rfl⟩ _
  rw [u2] at mt
  have q : ∀ x ∉ callerClob ++ [.x18, .x19, .x20, .x21, .x23], t.getReg x = s.getReg x := fun x hx => by
    rw [rt x, ru x hx]
    intro h'; apply hx
    rcases List.mem_cons.1 h' with rfl | h'
    · decide
    · exact List.mem_append_left _ h'
  have t22 : t.getReg .x22 = BitVec.ofNat 64 r := (q _ (by decide)).trans h.h22
  refine ⟨5, 5, _, le_rfl, symRun_sound bO5 (bsAt 37 5 (by decide)) t pt trivial, ?_, fun h0 => ?_, (q .x9 (by decide)).trans h.h9,
    (q .x8 (by decide)).trans h.h8, (rt .x18 (by decide)).trans u18, (rt .x21 (by decide)).trans u21, ?_, ?_, hl, fun j hj => by have := ho j hj; rw [Nat.zero_add] at this; exact this, ?_⟩
  · have e := (bge_val hr t22).1
    simp only [Result.toState, SymState.toState_pc, bO5.res, E.eval, CmpOp.eval, BinOp.eval]
    exact e
  · exact (bge_val hr t22).2 h0
  · exact (ru.trans rt (c := rdClob) (by decide) (by decide)).trans (SymState.regsPreserved (clob := rdClob) rfl t _) (fun _ h => h) (fun _ h => h)
  · refine fun a ha => (frame_sub mt (fun n hn => ?_) a ha).trans (frame_sub mu (fun n hn => ?_) a ha)
    · simp only [rdR, List.forall_mem_cons] at hn
      obtain ⟨q1, q1', q2, q3, q4, q5, q6, q7, _⟩ := hn
      rw [eEnd_eq r hr, eEnd_succ r hr, eEnd_eq r hr, ← Nat.add_assoc] at q6
      have w1 := wL_le (decide (0 ≤ gd.owner r)) r
      have w2 := wG_le (decide (0 ≤ gd.owner r)) r
      refine owR_out (w := 0) q1 q2 q3 ?_ q5 ?_ ?_
      · unfold Bufs at hbuf; omega
      · unfold slotA at *; omega
      · unfold slotA at *; omega
    · simp only [rdR, List.forall_mem_cons] at hn
      exact near n 0 hn.2.1
  · exact cost_mono (cost_add (cost_add (cost_steps (K := 330) hy) hcost) (cost_steps (K := 5) le_rfl)) (by unfold rdK; omega) (by omega)

/-! ### All rounds -/

def rF (F : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * (F + 11) + 335 + rF F r
def rK : Nat → Nat
  | 0 => 0
  | r + 1 => rdK r + rK r
def rB (B : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => nCap r * B r + rB B r

theorem fst_getD (os : List ((Node × Node) × Node × List Node)) (j : Nat) : (os.map Prod.fst).getD j 0 = (os.getD j ((0, 0), 0, [])).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases os[j]? <;> rfl

theorem getD_app_l {l r : List Node} {i : Nat} (h : i < l.length) : (l ++ r).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_r {l r : List Node} {i : Nat} (h : l.length ≤ i) : (l ++ r).getD i 0 = r.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The rounds leave the round-0 tops in a buffer, and the guard value and all edges in their slots. -/
def RdOut (s t : MachineState) (gd : GoodDigest) (fb n : Nat) (o : List (Node × Node) × Node × List Node) : Prop :=
  t.pc = 0x28bc#64 ∧ t.getReg .x8 = BitVec.ofNat 64 fb ∧ TopsAt t fb o.1 ∧ o.1.length = gd.pos.U ∧
  t.getReg .x18 = BitVec.ofNat 64 (gd.owner 0) ∧ t.getReg .x21 = BitVec.ofNat 64 gd.pos.U ∧ RegsPreserved rdClob s t ∧
  MemEqOutside (rdR 0 (eEnd n) (gSlot (n - 1)) (s.getReg .x2).toNat) s t ∧ (n = 15 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
  o.2.2.length = eEnd n ∧ ∀ i < eEnd n, NodeAt t (BitVec.ofNat 64 (slotA (1 + i))) (o.2.2.getD i 0)

theorem allRounds {F : Nat} {B : Nat → Nat} (hO : OwnerSpec F B) {seed : BitVec 128} {gd : GoodDigest} :
    ∀ (r : Nat), r < 15 → ∀ (s : MachineState) (src dst : Nat) (tops : List (Node × Node)), RdEnv s seed gd r src dst tops → Bufs src dst →
    SimRun signImage s (ftsRoundsM seed gd (r + 1) tops) (rF F (r + 1)) (fun t o c => RdOut s t gd (if r % 2 = 0 then dst else src) (r + 1) o ∧ Cost c (rK (r + 1)) (rB B (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro hr s src dst tops h hbuf
    have h1 := (oneRound hO h hr hbuf).map (fun os => ((os.map Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ((0, 0), 0, [])).2.2) :
      List (Node × Node) × Node × List Node))
    have e : ftsRoundsM seed gd (0 + 1) tops = (fun os => ((os.map Prod.fst, (0 : Node), [] ++ (os.getD (gd.owner 0) ((0, 0), 0, [])).2.2) :
        List (Node × Node) × Node × List Node)) <$> seqM (ftsOwnerM seed gd.pos.nat 0 tops (gd.ch.leaf 0) (gd.ch.digits 0)) (nOwners gd.pos.U 0) 0 := by
      rw [ftsRoundsM, map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h1.conseq (by simp only [rF]; omega) ?_
    rintro t o c ⟨os, ⟨p1, _, a8, _, a18, a21, r1, m1, l1, o1, c1⟩, rfl⟩ _
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    have g3 := (g3 rfl).2
    refine ⟨⟨p1, a8, fun i hi => ?_, by rw [List.length_map, l1]; rfl, a18, a21, r1, m1, fun c => absurd c (by decide), ?_,
      fun i hi => ?_⟩, cost_mono c1 (by simp only [rK]; omega) (by simp only [rB]; omega)⟩
    · rw [List.length_map, l1] at hi
      rw [fst_getD]; exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
    · rw [List.nil_append]; exact g4
    · have := g3 i hi
      rw [show 1 + ftsEdgeOff 0 + i = 1 + i from rfl] at this
      exact this
  | succ r ih =>
    intro hr s src dst tops h hbuf
    have h1 := oneRound hO h hr hbuf
    let fin := fun (os : List ((Node × Node) × Node × List Node)) (x : List (Node × Node) × Node × List Node) =>
      ((x.1, if r + 1 = 14 then (os.getD (gd.owner (r + 1)) ((0, 0), 0, [])).2.1 else x.2.1, x.2.2 ++ (os.getD (gd.owner (r + 1)) ((0, 0), 0, [])).2.2) :
        List (Node × Node) × Node × List Node)
    have e : ftsRoundsM seed gd (r + 1 + 1) tops = seqM (ftsOwnerM seed gd.pos.nat (r + 1) tops (gd.ch.leaf (r + 1)) (gd.ch.digits (r + 1)))
        (nOwners gd.pos.U (r + 1)) 0 >>= fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.map Prod.fst) := by
      rw [ftsRoundsM]
      refine bind_congr fun os => ?_
      rw [map_eq_bind_pure_comp]; rfl
    rw [e]
    obtain ⟨e1, e2, e3⟩ := h.sp
    have hL := h.hi
    have hb1 := eEnd_le (r + 1 + 1) (by omega)
    have hb2 := eEnd_succ (r + 1) hr
    have hg := gSlot_le (r + 1)
    have h2 := h1.bind (ideal₂ := fun os => fin os <$> ftsRoundsM seed gd (r + 1) (os.map Prod.fst)) (m₂ := rF F (r + 1)) (fun t os c ht _ => by
      obtain ⟨p1, a22, a8, a9, _, _, r1, m1, l1, o1, _⟩ := ht
      have g2 := r1 .x2 (by decide)
      have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1240 ∨ 0x1260 ≤ n → n + w < 0x2000 ∨ 0xb0000 ≤ n → n + w < (s.getReg .x2).toNat - 144 ∨ (s.getReg .x2).toNat ≤ n →
          ∀ x ∈ rdR (eEnd (r + 1)) (eEnd (r + 1 + 1)) (gSlot (r + 1)) (s.getReg .x2).toNat, n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => by
        refine rdR_out a b ?_ ?_ ?_ d ?_ ?_ <;> (try unfold slotA) <;> omega
      refine (ih (by omega) t dst src (os.map Prod.fst) ⟨p1, ?_, ?_, ?_, Or.inr ⟨by rw [List.length_map, l1], fun i hi => ?_⟩, ?_, ?_, (r1 _ (by decide)).trans h.h3, (r1 _ (by decide)).trans h.h4, a8, a9, a22 (by omega)⟩ hbuf.swap).map (fin os)
      · exact ro_frame m1 (fun n hn => far n 0 (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by unfold RODATA_LO at hn; omega) (by omega)) h.ro
      · exact dig_frame m1 (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega)) h.dig
      · exact seed_frame m1 (far 0x10 8 (by omega) (by omega) (by omega) (by omega)) h.sd
      · rw [List.length_map, l1] at hi
        rw [fst_getD]
        exact ⟨(o1 i hi).1, (o1 i hi).2.1⟩
      · exact ⟨by rw [g2]; exact e1, by rw [g2]; exact e2, by rw [g2]; exact e3⟩
      · rw [g2]; exact hL)
    refine h2.conseq (by simp only [rF]; omega) ?_
    rintro v o c ⟨t, os, c1, c2, ⟨_, _, _, _, _, _, r1, m1, l1, o1, k1⟩, _, ⟨x, ⟨⟨p2, b8, b2, l2, a18, a21, r2, m2, _, n2, d2⟩, k2⟩, rfl⟩, _, rfl⟩ _
    rw [r1 .x2 (by decide)] at m2
    have hg0 : gSlot (r + 1 - 1) = 0 := if_neg (by omega)
    rw [hg0] at m2
    obtain ⟨_, _, g3, g4⟩ := o1 _ (owner_lt gd hr)
    obtain ⟨g3, g5⟩ := g3 rfl
    have slot : ∀ j < 47, j = 0 ∨ 1 + eEnd (r + 1) ≤ j → ∀ x ∈ rdR 0 (eEnd (r + 1)) 0 (s.getReg .x2).toNat, slotA j + 16 < x.1 ∨ x.2 ≤ slotA j := fun j hj hj' => by
      refine rdR_out ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unfold slotA <;> omega
    have hfb : (if r % 2 = 0 then src else dst) = if (r + 1) % 2 = 0 then dst else src := by split_ifs <;> first | rfl | omega
    rw [hfb] at b8 b2
    refine ⟨⟨p2, b8, b2, l2, a18, a21, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, fun c => ?_, ?_, fun i hi => ?_⟩,
      cost_mono (cost_add k1 k2) (by simp only [rK]; omega) (by simp only [rB]; omega)⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [rdR, List.forall_mem_cons] at hn
        obtain ⟨q1, q1', q2, q3, q4, q5, q6, q7, _⟩ := hn
        refine rdR_out (w := 0) q1 q1' q2 q3 q4 q5 ?_ ?_ <;> simp only [Nat.add_sub_cancel] at q7 <;> unfold slotA at * <;> omega
    · have c' : r + 1 = 14 := by omega
      change NodeAt v _ (if r + 1 = 14 then _ else _)
      rw [if_pos c']
      exact node_frame m2 (by decide) (slot 0 (by decide) (Or.inl rfl)) (g3 c')
    · change (x.2.2 ++ _).length = _
      rw [List.length_append, n2, g4, hb2]
    · change NodeAt v _ ((x.2.2 ++ _).getD i 0)
      by_cases c : i < eEnd (r + 1)
      · rw [getD_app_l (by rw [n2]; exact c)]; exact d2 i c
      · rw [getD_app_r (by rw [n2]; omega), n2]
        have := g5 (i - eEnd (r + 1)) (by omega)
        rw [← eEnd_eq (r + 1) hr, show 1 + eEnd (r + 1) + (i - eEnd (r + 1)) = 1 + i by omega] at this
        exact node_frame m2 (by unfold slotA; omega) (slot (1 + i) (by omega) (Or.inr (by omega))) this

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
