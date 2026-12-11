import ShrincsGolfCandidate.Match.Machine.FtsSignBase

/-! # `bgs_sign`: the loop over the owners of a round -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### The edge list of an owner has one entry per level -/

def normL (n : Nat) (l : List Node) : List Node := (List.range n).map fun i => l.getD i 0
theorem normL_length (n : Nat) (l : List Node) : (normL n l).length = n := by simp [normL]
theorem normL_self {n : Nat} {l : List Node} (h : l.length = n) : normL n l = l := by
  apply List.ext_getElem (by rw [normL_length, h])
  intro i h1 h2
  simp [normL, h2]
theorem normL_getD {n i : Nat} (l : List Node) (h : i < n) : (normL n l).getD i 0 = l.getD i 0 := by
  simp [normL, List.getD_eq_getElem?_getD, h]

theorem climb_norm (pos r ow lf : Nat) (ds : List Nat) : ∀ d cur,
    (fun x => (x.1, normL d x.2)) <$> ftsClimbM pos r ow lf ds d cur = ftsClimbM pos r ow lf ds d cur
  | 0, cur => by rw [ftsClimbM, map_pure]; rfl
  | d + 1, cur => by
    rw [ftsClimbM, map_bind]
    refine bind_congr fun ch => ?_
    have key : ∀ nxt : List Node, (fun x : List Node × List Node => (x.1, normL (d + 1) x.2)) <$> (ftsClimbM pos r ow lf ds d nxt >>= fun x =>
          pure (x.1, x.2 ++ [(ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2])) =
        ftsClimbM pos r ow lf ds d nxt >>= fun x => pure (x.1, x.2 ++ [(ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2]) := fun nxt => by
      rw [← climb_norm pos r ow lf ds d nxt, bind_map_left, map_bind]
      refine bind_congr fun x => ?_
      rw [map_pure]
      exact congrArg pure (Prod.ext rfl (normL_self ((List.length_append).trans (congrArg (· + 1) (normL_length d x.2)))))
    dsimp only
    split_ifs
    · rw [pure_bind]; exact key _
    · rw [map_bind]; exact bind_congr fun nxt => key nxt

def normO (r : Nat) (o : (Node × Node) × Node × List Node) : (Node × Node) × Node × List Node := (o.1, o.2.1, normL (roundL r) o.2.2)

theorem owner_norm (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    normO r <$> ftsOwnerM seed pos r tops lf ds ow = ftsOwnerM seed pos r tops lf ds ow := by
  rw [ftsOwnerM, map_bind]
  refine bind_congr fun lv => ?_
  rw [← climb_norm pos r ow lf ds (roundL r)]
  rw [bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rw [map_pure, normO, normL_self (normL_length _ _)]

/-- Edge slots and guard slots written, if the opened owner is among the owners (`a`). -/
def wL (a : Bool) (r : Nat) : Nat := if a then roundL r else 0
def wG (a : Bool) (r : Nat) : Nat := if a then gSlot r else 0

/-- Words that some owners of round `r` change, when their tops go to `[lo, hi)`; `a` says whether the opened owner is one of them. -/
def owR (a : Bool) (r lo hi sp : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (lo, hi), (sp - 144, sp),
    (slotA (1 + ftsEdgeOff r), slotA (1 + ftsEdgeOff r + wL a r)), (slotA 0, slotA (wG a r))]

/-- `n` is outside the words of `owR`. -/
theorem owR_out {a : Bool} {r lo hi sp n w : Nat} (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (h2 : n + w < 0x4500 ∨ 0x4540 ≤ n)
    (h3 : n + w < 0x5c200 ∨ 0x5c600 ≤ n) (h4 : n + w < lo ∨ hi ≤ n) (h5 : n + w < sp - 144 ∨ sp ≤ n)
    (h6 : n + w < slotA (1 + ftsEdgeOff r) ∨ slotA (1 + ftsEdgeOff r + wL a r) ≤ n)
    (h7 : n + w < slotA 0 ∨ slotA (wG a r) ≤ n) : ∀ x ∈ owR a r lo hi sp, n + w < x.1 ∨ x.2 ≤ n := by
  simp only [owR, List.forall_mem_cons]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ h => absurd h List.not_mem_nil⟩

theorem off_le : ∀ r < 15, ftsEdgeOff r + roundL r ≤ 46 := by decide
theorem gSlot_le (r : Nat) : gSlot r ≤ 1 := by unfold gSlot; split_ifs <;> decide
theorem wL_le (a : Bool) (r : Nat) : wL a r ≤ roundL r := by unfold wL; split_ifs <;> omega
theorem wG_le (a : Bool) (r : Nat) : wG a r ≤ gSlot r := by unfold wG; split_ifs <;> omega

/-- The easy case: far from slots, buffers and hash words. -/
theorem owR_far {a : Bool} {r lo hi sp n w : Nat} (hr : r < 15) (h1 : n + w < 0x1000 ∨ 0x1060 ≤ n) (h2 : n + w < 0x2000 ∨ 0x5c600 ≤ n)
    (h4 : n + w < lo ∨ hi ≤ n) (h5 : n + w < sp - 144 ∨ sp ≤ n) : ∀ x ∈ owR a r lo hi sp, n + w < x.1 ∨ x.2 ≤ n := by
  have := off_le r hr; have := gSlot_le r; have := wL_le a r; have := wG_le a r
  refine owR_out h1 ?_ ?_ h4 h5 ?_ ?_ <;> (try unfold slotA) <;> omega

/-- Everything the owners of round `r` read; it survives an owner. -/
structure OwEnv (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (r src dst : Nat) (tops : List (Node × Node)) : Prop where
  ro : RodataAt s
  dig : DigestInMem s gd
  sd : SkSeedInMem s seed
  ds : FDigs s r (gd.ch.digits r)
  tp : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops
  sp : StackOK s 144
  hi : (s.getReg .x2).toNat ≤ RODATA_LO
  h3 : s.getReg .x3 = 0x1000#64
  h4 : s.getReg .x4 = 0x1000000#64
  h8 : s.getReg .x8 = BitVec.ofNat 64 src
  h9 : s.getReg .x9 = BitVec.ofNat 64 dst
  h18 : s.getReg .x18 = BitVec.ofNat 64 (gd.owner r)
  h19 : s.getReg .x19 = BitVec.ofNat 64 (gd.ch.leaf r)
  h21 : s.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r)
  h22 : s.getReg .x22 = BitVec.ofNat 64 r
  h23 : s.getReg .x23 = BitVec.ofNat 64 6

/-- A digest survives any change outside its words. -/
theorem dig_frame {rs : List (Nat × Nat)} {s t : MachineState} {gd : GoodDigest} (h : MemEqOutside rs s t)
    (hd : ∀ n, 0x10e0 ≤ n → n < 0x1120 ∨ 0x1400 ≤ n → n < 0x1578 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) (g : DigestInMem s gd) : DigestInMem t gd := by
  have q : ∀ n, 0x10e0 ≤ n → n < 0x1120 ∨ 0x1400 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) :=
    fun n h1 h2 h3 => getMem_frame h (by omega) (hd n h1 h2 h3)
  refine ⟨(q 0x10e0 (by decide) (by decide) (by decide)).trans g.pos, fun l hl => ?_, (q 0x1110 (by decide) (by decide) (by decide)).trans g.own0,
    (q 0x1118 (by decide) (by decide) (by decide)).trans g.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [← g.leaf l hl, bv_ofNat_add 0x10e0]; exact q _ (by omega) (by omega) (by omega)
  · rw [← g.leaves r hr, bv_ofNat_add 0x1400]; exact q _ (by omega) (by omega) (by omega)
  · rw [← g.owners r hr, bv_ofNat_add 0x1480]; exact q _ (by omega) (by omega) (by omega)
  · have := r.isLt; rw [← g.words r, bv_ofNat_add 0x1500]; exact q _ (by omega) (by omega) (by omega)

theorem ro_frame {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t)
    (hd : ∀ n, RODATA_LO ≤ n → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) (g : RodataAt s) : RodataAt t := fun i hi => by
  rw [← g i hi]; exact getMem_frame h (by unfold RODATA_LO; omega) (hd _ (by omega))

theorem seed_frame {rs : List (Nat × Nat)} {s t : MachineState} {seed : BitVec 128} (h : MemEqOutside rs s t)
    (hd : ∀ r ∈ rs, 0x18 < r.1 ∨ r.2 ≤ 0x10) (g : SkSeedInMem s seed) : SkSeedInMem t seed :=
  ⟨(getMem_frame h (n := 0x10) (by decide) fun r hr => by have := hd r hr; omega).trans g.1,
    (getMem_frame h (n := 0x18) (by decide) fun r hr => by have := hd r hr; omega).trans g.2⟩

theorem tops_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {tops : List (Node × Node)} (h : MemEqOutside rs s t)
    (ha : a < 2 ^ 32) (hl : tops.length ≤ 512) (hd : ∀ n, a ≤ n → n + 16 < a + 0x8000 → ∀ r ∈ rs, n + 16 < r.1 ∨ r.2 ≤ n)
    (g : TopsAt s a tops) : TopsAt t a tops := fun i hi =>
  ⟨node_frame h (by omega) (hd _ (by omega) (by omega)) (g i hi).1, node_frame h (by omega) (hd _ (by omega) (by omega)) (g i hi).2⟩

theorem OwEnv.next {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {r src dst lo hi : Nat} {tops : List (Node × Node)} {a : Bool}
    (h : OwEnv s seed gd r src dst tops) (hr : r < 15) (hbuf : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000)
    (hlo : dst ≤ lo) (hhi : hi ≤ dst + 0x8000)
    (hg : RegsPreserved (.x20 :: callerClob) s t) (hm : MemEqOutside (owR a r lo hi (s.getReg .x2).toNat) s t) : OwEnv t seed gd r src dst tops := by
  obtain ⟨_, e2, e3⟩ := h.sp
  have g2 := hg .x2 (by decide)
  have far : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x2000 ∨ 0x5c600 ≤ n → n + w < lo ∨ hi ≤ n → n + w < 0x200000 →
      ∀ x ∈ owR a r lo hi (s.getReg .x2).toNat, n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => owR_far hr a b c (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ro_frame hm (fun n hn => ?_) h.ro
    have := h.hi
    exact owR_far (w := 0) hr (by unfold RODATA_LO at *; omega) (by unfold RODATA_LO at *; omega) (by unfold RODATA_LO at *; omega) (by omega)
  · exact dig_frame hm (fun n a b c => far n 0 (by omega) (by omega) (by omega) (by omega)) h.dig
  · exact seed_frame hm (far 0x10 8 (by omega) (by omega) (by omega) (by omega)) h.sd
  · intro d hd
    have h4 : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide
    rw [← h.ds d hd, bv_ofNat_add 0x1240]
    exact getMem_frame hm (n := 0x1240 + 8 * d) (by omega) (far (0x1240 + 8 * d) 0 (by omega) (by omega) (by omega) (by omega))
  · refine h.tp.imp id fun ⟨a, b⟩ => ⟨a, tops_frame hm (by omega) ?_ (fun n hn hn' => far n 16 (by omega) (by omega) (by omega) (by omega)) b⟩
    rw [a]; exact (nOwners_cap gd.pos (r + 1)).1
  · exact ⟨by rw [g2]; exact h.sp.1, by rw [g2]; exact e2, by rw [g2]; exact e3⟩
  · rw [g2]; exact h.hi
  all_goals rw [hg _ (by decide)]
  exacts [h.h3, h.h4, h.h8, h.h9, h.h18, h.h19, h.h21, h.h22, h.h23]

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
