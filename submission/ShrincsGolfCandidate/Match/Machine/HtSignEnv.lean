import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.HtSignSearch
import ShrincsGolfCandidate.Match.Machine.HtSignOpen

/-! # `ht_sign`: what is kept, what a layer writes, and the way down a chosen tree -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Simplify a statement about all ranges of a list. -/
macro "rng" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])
macro "rngat" h:ident : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at $h:ident ⊢)

theorem getF {s : MachineState} {a k : Nat} {v : Word} (h : s.getMem (BitVec.ofNat 64 a + BitVec.ofNat 64 k) = v) : s.getMem (BitVec.ofNat 64 (a + k)) = v := by
  rwa [BitVec.ofNat_add]

/-- A word outside the written ranges. -/
theorem fr {rs : List (Nat × Nat)} {s t : MachineState} (hm : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ rng ∈ rs, a < rng.1 ∨ rng.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hm _ fun r h => by rw [bv_ofNat_toNat_of_lt ha]; exact hr r h

/-- A range that leaves the inputs of `ht_sign` alone. -/
def Free (r : Nat × Nat) : Prop := 0x20 ≤ r.1 ∧ r.2 ≤ RO_R0 ∧ (r.2 ≤ 0x10e0 ∨ 0x1120 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1578 ≤ r.1) ∧ (r.2 ≤ 0x10000 ∨ 0x58000 ≤ r.1)

/-- The inputs of `ht_sign`. -/
structure Env (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) : Prop where
  ro : RodataAt s
  ms : MsTabs s
  gd : DigestInMem s gd
  seed : SkSeedInMem s seed
  top : TopTreeAt s t3
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)

/-! ### Chosen trees -/

def dep : Tr → Nat
  | .tip _ => 0
  | .join _ _ a b => max (dep a) (dep b) + 1

/-- A tree of depth `m` at node `i` stays inside the heap of `2 ^ h` pairs. -/
theorem vt_frame {rs : List (Nat × Nat)} {s t : MachineState} {H N : Nat} (hH : H + 64 * N < 2 ^ 63) (hm : MemEqOutside rs s t)
    (hr : ∀ rng ∈ rs, rng.2 ≤ H ∨ H + 64 * N ≤ rng.1) : ∀ (x : VT) (tr : Tr) (i m : Nat), dep tr ≤ m → Fit tr x → (i + 1) * 2 ^ m ≤ 2 * N →
      VTAt s (BitVec.ofNat 64 H) x i → VTAt t (BitVec.ofNat 64 H) x i := by
  have nf : ∀ (i : Nat) (v : Node), i + 1 ≤ 2 * N → NodeAt s (BitVec.ofNat 64 H + BitVec.ofNat 64 (32 * i)) v → NodeAt t (BitVec.ofNat 64 H + BitVec.ofNat 64 (32 * i)) v := fun i v hi h => by
    rw [← BitVec.ofNat_add] at h ⊢
    exact node_frame hm h (by omega) fun r hrm => by have := hr r hrm; omega
  have le : ∀ i m : Nat, (i + 1) * 2 ^ m ≤ 2 * N → i + 1 ≤ 2 * N := fun i m h => (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)).trans h
  intro x
  induction x with
  | low v n =>
    intro tr i m _ _ hi h
    have h1 := le i m hi
    refine ⟨nf i v h1 h.1, ?_⟩
    rw [← BitVec.ofNat_add]
    exact (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans ((congrArg s.getMem (BitVec.ofNat_add ..)).trans h.2)
  | up v x y ihx ihy =>
    intro tr i m hd hf hi h
    cases tr with
    | tip r => exact hf.elim
    | join b n a c =>
      simp only [dep] at hd
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.pow_succ] at hi
      have h2 : (2 * i + 1 + 1) * 2 ^ m ≤ 2 * N := by rw [show (2 * i + 1 + 1) * 2 ^ m = (i + 1) * (2 ^ m * 2) by ring]; exact hi
      exact ⟨nf i v (le i (m + 1) (by rw [Nat.pow_succ]; exact hi)) h.1, ihx a _ m (by omega) hf.2.1 ((Nat.mul_le_mul_right _ (by omega)).trans h2) h.2.1, ihy c _ m (by omega) hf.2.2 h2 h.2.2⟩

theorem dep_ht : ∀ l < 4, dep (htShape l) = htHeight l - 1 := by decide +kernel

theorem pair_frame {rs : List (Nat × Nat)} {s t : MachineState} {l H : Nat} {p : VT × VT} (hl : l < 4) (hH : H + 64 * 2 ^ htHeight l < 2 ^ 63) (h : PairAt s (BitVec.ofNat 64 H) (htShape l) p)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ H ∨ H + 64 * 2 ^ htHeight l ≤ rng.1) : PairAt t (BitVec.ofNat 64 H) (htShape l) p := by
  obtain ⟨hf, h1, h2⟩ := h
  have hd := dep_ht l hl
  have hh : 9 ≤ htHeight l := by interval_cases l <;> decide
  refine ⟨hf, ?_, ?_⟩
  all_goals
    revert hf hd
    cases htShape l with
    | tip r => exact fun hf => hf.elim
    | join b n x y =>
      intro hf hd
      simp only [dep] at hd
      have e : 2 * 2 ^ htHeight l = 8 * 2 ^ (htHeight l - 2) := by
        obtain ⟨k, hk⟩ : ∃ k, htHeight l = k + 2 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
        rw [hk, Nat.add_sub_cancel, Nat.pow_add]; ring
      first
        | exact vt_frame hH hm hr p.1 x 2 (htHeight l - 2) (by omega) hf.1 (by omega) h1
        | exact vt_frame hH hm hr p.2 y 3 (htHeight l - 2) (by omega) hf.2 (by omega) h2

/-! ### Leaves -/

/-- Heap index of leaf `lf`. -/
abbrev lfN (l lf : Nat) : Nat := 2 ^ (htHeight l - shallow l lf) + leafIdx l lf
theorem lfN_lt : ∀ l < 4, ∀ lf < htN l, lfN l lf < 2 * 2 ^ htHeight l ∧ 4 ≤ lfN l lf := by decide +kernel

theorem leaves_frame {rs : List (Nat × Nat)} {s t : MachineState} {l H : Nat} {nds : List Node} (hl : l < 4) (hH : H + 64 * 2 ^ htHeight l < 2 ^ 63) (h : LeavesAt s (BitVec.ofNat 64 H) l nds)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ H ∨ H + 64 * 2 ^ htHeight l ≤ rng.1) : LeavesAt t (BitVec.ofNat 64 H) l nds :=
  ⟨h.len, h.lt, fun lf hlf => by
    have h1 : 2 ^ (htHeight l - shallow l lf) + leafIdx l lf < _ := (lfN_lt l hl lf hlf).1
    have h2 := h.mem lf hlf
    rw [← BitVec.ofNat_add] at h2 ⊢
    exact node_frame hm h2 (by omega) fun r hrm => by have := hr r hrm; omega⟩

theorem Env.frame {s t : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {rs : List (Nat × Nat)} (h : Env s seed t3 gd)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, Free rng) : Env t seed t3 gd := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have k1 : ∀ n : Nat, 0x10e0 ≤ n → n < 0x1120 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.1; omega
  have k2 : ∀ n : Nat, 0x1400 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.1; omega
  have e : ∀ (b a : Nat), (BitVec.ofNat 64 b : Word) + BitVec.ofNat 64 a = BitVec.ofNat 64 (b + a) := fun _ _ => (BitVec.ofNat_add ..).symm
  have hp : ∀ r ∈ rs, r.2 ≤ 0x50000 ∨ 0x50000 + 64 * 2 ^ htHeight 3 ≤ r.1 := fun r hrm => by have := (hr r hrm).2.2.2.2; change _ ∨ 0x50000 + 64 * 512 ≤ _; omega
  refine ⟨fun i hi => (fr hm (by omega) fun r hrm => ?_).trans (h.ro i hi), fun k hk i hi => ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun l hl => dp_frame hl (h.dp l hl) hm fun r hrm => ?_⟩
  · have := (hr r hrm).2.1; omega
  · rw [← h.ms k hk i hi, e]
    exact fr hm (by omega) fun r hrm => by have := (hr r hrm).2.1; omega
  · refine ⟨(k1 0x10e0 (by decide) (by decide)).trans h.gd.pos, fun l hl => ?_, (k1 0x1110 (by decide) (by decide)).trans h.gd.own0, (k1 0x1118 (by decide) (by decide)).trans h.gd.uLog,
      fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
    · rw [← h.gd.leaf l hl, ADDR_POS, e]; exact k1 _ (by omega) (by omega)
    · rw [← h.gd.leaves r hr, ADDR_LEAVES, e]; exact k2 _ (by omega) (by omega)
    · rw [← h.gd.owners r hr, ADDR_OWNERS, e]; exact k2 _ (by omega) (by omega)
    · have := r.isLt; rw [← h.gd.words r, ADDR_BGS_RK, e]; exact k2 _ (by omega) (by omega)
  · exact (fr (a := 0x10) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.1
  · exact (fr (a := 0x18) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.2
  · exact leaves_frame (H := 0x50000) (by decide) (by decide) h.top.leaves hm hp
  · exact pair_frame (H := 0x50000) (by decide) (by decide) h.top.pair hm hp
  · have := (hr r hrm).2.2.2.2; omega

theorem meta_of_ro {s : MachineState} (h : RodataAt s) {l : Nat} (hl : l < 4) : MetaAt s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := h.meta hl

/-! ### Numbers of a layer -/

/-- Path nodes that layer `l` writes, and the slot after them. -/
abbrev nP (p : HTPos) (l : Nat) : Nat := pathLen l (p.leafAt l) - 1
abbrev pEnd (p : HTPos) (l : Nat) : Nat := laySlot p l + nP p l

theorem pos_nums (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l ∧ shallow l (p.leafAt l) ≤ 1 ∧ 4 ≤ p.uLog ∧ p.uLog ≤ laySlot p l ∧ pEnd p l ≤ 37 ∧
    7 ≤ nP p l ∧ nP p l ≤ 9 ∧ (l < 3 → laySlot p (l + 1) = pEnd p l) ∧ (l = 3 → pEnd p l = 37) ∧ nP p l + 1 = htHeight l - shallow l (p.leafAt l) := by
  obtain ⟨⟨a0, h0⟩, ⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩⟩ := p
  simp only [htN] at h0 h1 h2 h3
  have n0 : ¬ 512 ≤ a0 := by omega
  have n2 : ¬ 512 ≤ a2 := by omega
  by_cases c1 : 960 ≤ a1 <;> by_cases c3 : 312 ≤ a3 <;> interval_cases l <;>
    simp [pEnd, nP, laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, HTPos.leafAt, shallow, htHeight, htDeep, htN, n0, n2, c1, c3, h0, h1, h2, h3]

theorem off_nums {l : Nat} (hl : l < 4) : 0x25e0 ≤ slotA (1 + htChainOff l) ∧ slotA (1 + htChainOff (l + 1)) = slotA (1 + htChainOff l) + 32 * htL l ∧
    slotA (1 + htChainOff (l + 1)) ≤ 0x30a0 := by
  interval_cases l <;> decide

/-! ### The way down a chosen tree -/

/-- Heap index at the end of the route `bs` from node `i`. -/
def walk : Nat → List Bool → Nat
  | i, [] => i
  | i, b :: bs => walk (2 * i + b.toNat) bs
/-- The route ends at a nonce node. -/
def Ends : Tr → List Bool → Bool
  | .tip _, bs => bs.isEmpty
  | .join _ _ _ _, [] => false
  | .join _ _ a c, b :: bs => Ends (if b then c else a) bs

theorem walk_div (bs : List Bool) : ∀ i, walk i bs / 2 ^ bs.length = i := by
  induction bs with
  | nil => intro i; simp [walk]
  | cons b bs ih =>
    intro i
    rw [walk, List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem xor_one (i : Nat) : (2 * i) ^^^ 1 = 2 * i + 1 ∧ (2 * i + 1) ^^^ 1 = 2 * i := by
  constructor
  · rw [Nat.xor_one_of_even (even_two_mul i)]
  · rw [Nat.xor_one_of_odd (odd_two_mul_add_one i)]; rfl

/-- Siblings and nonce of a route, where the program reads them. -/
structure PathAt (s : MachineState) (heap : Word) (e : Nat) (n : Nat) (o : List Node × Nat) : Prop where
  len : o.1.length = n
  mer : ∀ x ∈ o.1, InMerkle x
  sib : ∀ j < n, NodeAt s (heap + BitVec.ofNat 64 (32 * (e / 2 ^ j ^^^ 1))) (o.1.getD j 0)
  non : s.getMem (heap + BitVec.ofNat 64 (32 * e + 24)) = BitVec.ofNat 64 o.2

theorem fit_val : ∀ {tr : Tr} {x : VT}, Fit tr x → InMerkle x.val
  | .tip _, .low _ _, h => h.1
  | .join _ _ _ _, .up _ _ _, h => h.1

theorem vt_val {s : MachineState} {heap : Word} {i : Nat} : ∀ {x : VT}, VTAt s heap x i → NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val
  | .low _ _, h => h.1
  | .up _ _ _, h => h.1

/-- One more sibling on top. -/
theorem PathAt.snoc {s : MachineState} {heap : Word} {i : Nat} {b : Bool} {bs : List Bool} {o : List Node × Nat} {v : Node}
    (h : PathAt s heap (walk (2 * i + b.toNat) bs) bs.length o) (hv : NodeAt s (heap + BitVec.ofNat 64 (32 * (2 * i + (!b).toNat))) v) (hk : InMerkle v) :
    PathAt s heap (walk i (b :: bs)) (b :: bs).length (o.1 ++ [v], o.2) := by
  refine ⟨by simp [h.len], fun x hx => ?_, fun j hj => ?_, h.non⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.mer x hx
    · rw [List.mem_singleton.1 hx]; exact hk
  rw [List.length_cons] at hj
  rcases Nat.lt_or_ge j bs.length with hj' | hj'
  · rw [List.getD_append _ _ _ _ (by rw [h.len]; exact hj')]; exact h.sib j hj'
  · obtain rfl : j = bs.length := by omega
    rw [walk, walk_div, List.getD_append_right _ _ _ _ (by rw [h.len]), h.len, Nat.sub_self, List.getD_cons_zero]
    have := xor_one i
    cases b
    · rw [Bool.toNat_false, Nat.add_zero, this.1]; exact hv
    · rw [Bool.toNat_true, this.2]; exact hv

theorem path_at {s : MachineState} {heap : Word} : ∀ (x : VT) (tr : Tr) (i : Nat) (bs : List Bool), Fit tr x → Ends tr bs = true → VTAt s heap x i →
    PathAt s heap (walk i bs) bs.length (x.path bs)
  | .low v n, .tip r, i, [], _, _, h => ⟨rfl, fun x hx => absurd hx List.not_mem_nil, fun j hj => absurd hj (Nat.not_lt_zero j), h.2⟩
  | .low v n, .tip r, i, b :: bs, _, he, _ => by simp [Ends] at he
  | .low v n, .join _ _ _ _, i, bs, hf, _, _ => hf.elim
  | .up v x y, .tip r, i, bs, hf, _, _ => hf.elim
  | .up v x y, .join _ _ a c, i, [], _, he, _ => by simp [Ends] at he
  | .up v x y, .join _ _ a c, i, false :: bs, hf, he, h => PathAt.snoc (path_at x a (2 * i) bs hf.2.1 he h.2.1) (vt_val h.2.2) (fit_val hf.2.2)
  | .up v x y, .join _ _ a c, i, true :: bs, hf, he, h => PathAt.snoc (path_at y c (2 * i + 1) bs hf.2.2 he h.2.2) (vt_val h.2.1) (fit_val hf.2.1)

theorem open_at {s : MachineState} {heap : Word} {tr : Tr} {p : VT × VT} {bs : List Bool} (h : PairAt s heap tr p) (he : Ends tr bs = true) (hb : bs ≠ []) :
    PathAt s heap (walk 1 bs) bs.length (openPair p bs) := by
  obtain ⟨hf, h1, h2⟩ := h
  cases tr with
  | tip r => exact hf.elim
  | join _ _ a c =>
    match bs, hb, he with
    | false :: bs, _, he => exact PathAt.snoc (i := 1) (b := false) (path_at p.1 a 2 bs hf.1 he h1) (vt_val h2) (fit_val hf.2)
    | true :: bs, _, he => exact PathAt.snoc (i := 1) (b := true) (path_at p.2 c 3 bs hf.2 he h2) (vt_val h1) (fit_val hf.1)

/-- The route of a leaf, and its sibling leaf. -/
theorem route_ok : ∀ l < 4, ∀ lf < htN l, Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf / 2 ∧ (leafRoute l lf).length = pathLen l lf - 1 := by
  decide +kernel
theorem sib_ok : ∀ l < 4, ∀ lf < htN l, leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 ∧ lf ^^^ 1 < htN l ∧ lfN l (lf ^^^ 1) = lfN l lf ^^^ 1 := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine.HtS
