import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
import ShrincsGolfCandidate.Match.Machine.CodeWDigB

/-! # Lane S0: what the attempt loop keeps, and the search for a digest -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Runs -/

/-- Straight-line steps, then a run. -/
theorem srun {image : Image} {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) (hm : k + m ≤ m') : SimRun image s ideal m' Q :=
  (SimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)

/-- Straight-line steps that end the computation. -/
theorem sdone {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t) (hq : Q t v ⟨k, cyc, 0, 0⟩) (hm : k ≤ m) : SimRun image s (pure v) m Q :=
  (SimRun.of_steps_val v hs).conseq hm (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact hq)

/-- A run, then the rest of the ideal computation. -/
theorem sbind {image : Image} {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop} (h : SimRun image s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun image t (f a) m₂ (fun u b c' => Q u b (c.add c'))) (hm : m₁ + m₂ ≤ m) : SimRun image s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

/-! ### Blocks of the main program -/

/-- Instruction index in R3 `CODE_sg_start` (159 words). -/
def mIdx (i : Nat) : Nat :=
  if i < 21 then i
  else if i < 32 then i - 5
  else if i < 90 then i - 10
  else if i < 100 then i - 13
  else if i < 135 then i - 17
  else if i < 149 then i - 21
  else if i < 160 then i - 26
  else i - 27

/-- Address of R2-indexed instruction `i`. -/
abbrev mP (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * mIdx i)
abbrev mC (i n : Nat) : List (BitVec 32) := (CODE_sg_start.drop (mIdx i)).take n

/-- Address of raw R3-indexed instruction `i`. -/
abbrev rawMP (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * i)
abbrev rawMC (i n : Nat) : List (BitVec 32) := (CODE_sg_start.drop i).take n

theorem m_steps (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r) (hin : mIdx i + n ≤ CODE_sg_start.length) (s : MachineState)
    (hpc : s.pc = mP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_sg_start (mIdx i) n hin) s hpc ho

theorem m_steps_na (i n : Nat) {r : Result} (h : symRun { noAlias := true } (mC i n) (mP i) 60 = some r) (hin : mIdx i + n ≤ CODE_sg_start.length) (s : MachineState)
    (hpc : s.pc = mP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_sg_start (mIdx i) n hin) s hpc ho

theorem raw_m_steps (i n : Nat) {r : Result} (h : symRun {} (rawMC i n) (rawMP i) 60 = some r) (hin : i + n ≤ CODE_sg_start.length) (s : MachineState)
    (hpc : s.pc = rawMP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_sg_start i n hin) s hpc ho

/-! ### Memory that the loop keeps -/

/-- Top node `i` without its 19 matched bits. -/
def TA (t3 : Scheme.Top) (i : Nat) : Nat := (if i = 0 then t3.pair.1 else t3.pair.2).val.toNat / 2 ^ mBit 3 1

/-- Residues and quotients of the two top nodes. -/
def TopAt (s : MachineState) (t3 : Scheme.Top) : Prop :=
  s.getMem 0x1380#64 = BitVec.ofNat 64 (TA t3 0 % HMSG_T) ∧ s.getMem 0x1388#64 = BitVec.ofNat 64 (TA t3 1 % HMSG_T) ∧
  W2At s 0x1390#64 (TA t3 0 / HMSG_T) ∧ W2At s 0x13a0#64 (TA t3 1 / HMSG_T)

structure Fixed (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) : Prop where
  sd : SkSeedInMem s seed
  ms : MsgInMem s msg
  ro : RodataAt s
  tb : MsTabs s
  lv : TopTreeAt s t3
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)
  top : TopAt s t3
  /-- The table of the digest decoder (2,760), between the counting tables and the data section. -/
  mt : CodeW.Dig.M.MidTabAt s

/-- Addresses behind `Fixed`. -/
def Prot (n : Nat) : Prop := n < 80 ∨ 0x1380 ≤ n ∧ n < 0x13b0 ∨ 0x10000 ≤ n ∧ n < 0x40000 ∨ 0x50000 ≤ n ∧ n < 0x58000 ∨ RO_R0 ≤ n
instance (n : Nat) : Decidable (Prot n) := by unfold Prot; infer_instance

/-! ### Frames of trees -/

theorem node_keep {s t : MachineState} {nd : Node} {n : Nat} (hn : n < 2 ^ 32) (h : NodeAt s (BitVec.ofNat 64 n) nd)
    (hm : ∀ a : Word, n ≤ a.toNat ∧ a.toNat ≤ n + 16 → t.getMem a = s.getMem a) : NodeAt t (BitVec.ofNat 64 n) nd := by
  have e : ∀ k ≤ 16, t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun k hk => by
    rw [bv_ofNat_add]; exact hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  exact ⟨(hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans h.1, (e 8 (by omega)).trans h.2.1, (e 16 (by omega)).trans h.2.2⟩

/-- Levels below a node. -/
def dep : Tr → Nat
  | .tip _ => 0
  | .join _ _ a b => max (dep a) (dep b) + 1

theorem VTAt.frame {s t : MachineState} {H N : Nat} (hH : H + 32 * N < 2 ^ 32) (hm : ∀ a : Word, H ≤ a.toNat → a.toNat < H + 32 * N → t.getMem a = s.getMem a) :
    ∀ (tr : Tr) (x : VT) (i n : Nat), Fit tr x → dep tr ≤ n → (i + 1) * 2 ^ n ≤ N → VTAt s (BitVec.ofNat 64 H) x i → VTAt t (BitVec.ofNat 64 H) x i
  | .tip _, .low v m, i, n, _, _, hN, h => by
    have : (i + 1) * 1 ≤ (i + 1) * 2 ^ n := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    obtain ⟨h1, h2⟩ := h
    rw [bv_ofNat_add] at h1 h2
    refine ⟨?_, ?_⟩ <;> rw [bv_ofNat_add]
    · exact node_keep (by omega) h1 fun a ha => hm a (by omega) (by omega)
    · exact (hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans h2
  | .join _ _ a b, .up v x y, i, 0, _, hd, _, _ => by simp [dep] at hd
  | .join _ _ a b, .up v x y, i, n + 1, hf, hd, hN, h => by
    have h1 : (i + 1) * 1 ≤ (i + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    have e : (i + 1) * 2 ^ (n + 1) = (2 * i + 1 + 1) * 2 ^ n := by rw [pow_succ]; ring
    have h2 : (2 * i + 1) * 2 ^ n ≤ (2 * i + 1 + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    simp only [dep] at hd
    obtain ⟨g1, g2, g3⟩ := h
    rw [bv_ofNat_add] at g1
    refine ⟨?_, VTAt.frame hH hm a x (2 * i) n hf.2.1 (by omega) (by omega) g2, VTAt.frame hH hm b y (2 * i + 1) n hf.2.2 (by omega) (by omega) g3⟩
    rw [bv_ofNat_add]; exact node_keep (by omega) g1 fun a ha => hm a (by omega) (by omega)
  | .tip _, .up _ _ _, _, _, hf, _, _, _ => hf.elim
  | .join _ _ _ _, .low _ _, _, _, hf, _, _, _ => hf.elim

theorem LeavesAt.frame {s t : MachineState} {nds : List Node} (h : LeavesAt s ADDR_L3_HEAP 3 nds)
    (hm : ∀ a : Word, 0x50000 ≤ a.toNat → a.toNat < 0x58000 → t.getMem a = s.getMem a) : LeavesAt t ADDR_L3_HEAP 3 nds := by
  refine ⟨h.len, h.lt, fun lf hlf => ?_⟩
  have hi : 2 ^ (htHeight 3 - shallow 3 lf) + leafIdx 3 lf < 1023 := by
    have e : htN 3 = 412 := rfl
    have d : htDeep 3 = 312 := rfl
    unfold shallow leafIdx; rw [d, show htHeight 3 = 9 from rfl]; split_ifs <;> norm_num <;> omega
  have := h.mem lf hlf
  rw [show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add] at this ⊢
  exact node_keep (by omega) this fun a ha => hm a (by omega) (by omega)

/-- The two children of the root of the top tree. -/
theorem shape3 : ∃ b n x y, htShape 3 = .join b n x y ∧ dep x ≤ 7 ∧ dep y ≤ 7 := by
  have hd : ∀ t : Tr, dep t ≤ 8 → (match t with | .join _ _ _ _ => true | _ => false) = true → ∃ b n x y, t = .join b n x y ∧ dep x ≤ 7 ∧ dep y ≤ 7 := by
    intro t h1 h2
    cases t with
    | tip r => cases h2
    | join b n x y => simp only [dep] at h1; exact ⟨b, n, x, y, rfl, by omega, by omega⟩
  exact hd _ (by decide +kernel) (by decide +kernel)

theorem _root_.ShrincsGolfCandidate.S2769.Machine.TopTreeAt.frame {s t : MachineState} {t3 : Scheme.Top} (h : TopTreeAt s t3)
    (hm : ∀ a : Word, 0x50000 ≤ a.toNat ∧ a.toNat < 0x58000 → t.getMem a = s.getMem a) : TopTreeAt t t3 := by
  refine ⟨LeavesAt.frame h.leaves fun a h1 h2 => hm a ⟨h1, h2⟩, ?_⟩
  obtain ⟨b, n, x, y, e, hx, hy⟩ := shape3
  have hf := h.pair.fit
  refine ⟨hf, ?_, ?_⟩ <;> rw [e] at hf
  · exact VTAt.frame (H := 0x50000) (N := 1024) (by decide) (fun a h1 h2 => hm a ⟨h1, by omega⟩) x _ 2 7 hf.1 hx (by decide) h.pair.left
  · exact VTAt.frame (H := 0x50000) (N := 1024) (by decide) (fun a h1 h2 => hm a ⟨h1, by omega⟩) y _ 3 7 hf.2 hy (by decide) h.pair.right

/-! ### What the loop keeps -/

theorem Fixed.frame {s t : MachineState} {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} (h : Fixed s seed msg t3)
    (hm : ∀ a : Word, Prot a.toNat → t.getMem a = s.getMem a) : Fixed t seed msg t3 := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_R0 = 0xffe4f0 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have e : ∀ n, n < 2 ^ 64 → Prot n → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => hm _ (by rwa [bv_ofNat_toNat_of_lt h1])
  refine ⟨⟨(hm _ (by decide)).trans h.sd.1, (hm _ (by decide)).trans h.sd.2⟩, fun i hi => (e _ (by omega) (Or.inl (by omega))).trans (h.ms i hi),
    fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.ro i hi), fun k hk i hi => ?_, h.lv.frame fun a ha => hm a (Or.inr (Or.inr (Or.inr (Or.inl ha)))), fun l hl k hk x hx => ?_, ?_, ⟨fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.r0 i hi),
     fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.r1 i hi),
     fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.r14 i hi),
     fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.mid i hi)⟩⟩
  · have := h.tb k hk i hi
    rw [bv_ofNat_add] at this ⊢
    exact (e _ (by omega) (by unfold Prot; omega)).trans this
  · have h1 : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
    have h2 : htV l ≤ 444 := by interval_cases l <;> decide
    exact (e _ (by omega) (by unfold Prot; omega)).trans (h.dp l hl k hk x hx)
  · obtain ⟨a, b, c, d⟩ := h.top
    exact ⟨(hm _ (by decide)).trans a, (hm _ (by decide)).trans b, ⟨(hm _ (by decide)).trans c.1, (hm _ (by decide)).trans c.2⟩,
      ⟨(hm _ (by decide)).trans d.1, (hm _ (by decide)).trans d.2⟩⟩

/-- A bitmap. -/
def Bits (s : MachineState) (base n : Nat) (f : Nat → Bool) : Prop := ∀ i < n, (s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64)))).getLsbD (i % 64) = f i

def f3 (b3 : List Nat) (i : Nat) : Bool := b3.contains i
def f2 (b2 : List (Nat × Nat)) (i : Nat) : Bool := b2.contains (i / 512, i % 512)

structure Regs (s : MachineState) (t3 : Scheme.Top) (r0 : RVal) (trial rej : Nat) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0
  x3 : s.getReg .x3 = 0x1000#64
  x4 : s.getReg .x4 = 0x1000000#64
  x8 : s.getReg .x8 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  x9 : s.getReg .x9 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  x18 : s.getReg .x18 = BitVec.ofNat 64 trial
  x19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)
  x20 : s.getReg .x20 = BitVec.ofNat 64 rej
  x21 : s.getReg .x21 = 0x1380#64
  x22 : s.getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T)

/-- Everything that holds at the head of the loop, apart from the hash input. -/
structure Env (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : RVal) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    Prop where
  fx : Fixed s seed msg t3
  m3 : Bits s 0x60000 512 (f3 b3)
  m2 : Bits s 0x61000 (2 ^ 18) (f2 b2)
  rg : Regs s t3 r0 trial rej

theorem Bits.frame {s t : MachineState} {base n : Nat} {f : Nat → Bool} (h : Bits s base n f) (hb : base + n < 2 ^ 40)
    (hm : ∀ a : Word, base ≤ a.toNat → a.toNat < base + n / 8 + 8 → t.getMem a = s.getMem a) : Bits t base n f := fun i hi => by
  have e : (BitVec.ofNat 64 (base + 8 * (i / 64))).toNat = base + 8 * (i / 64) := bv_ofNat_toNat_of_lt (by omega)
  rw [hm _ (by rw [e]; omega) (by rw [e]; omega)]; exact h i hi

/-- Registers that the loop body may change. -/
def bClob : List Reg := callerClob ++ [.x24, .x25]

theorem Env.frame {s t : MachineState} {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : RVal} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (hr : RegsPreserved bClob s t)
    (hm : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → t.getMem a = s.getMem a) : Env t seed msg t3 r0 trial rej b3 b2 where
  fx := h.fx.frame fun a ha => hm a (Or.inl ha)
  m3 := h.m3.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  m2 := h.m2.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  rg := ⟨(hr _ (by decide)).trans h.rg.x2, (hr _ (by decide)).trans h.rg.x3, (hr _ (by decide)).trans h.rg.x4, (hr _ (by decide)).trans h.rg.x8, (hr _ (by decide)).trans h.rg.x9, (hr _ (by decide)).trans h.rg.x18,
    (hr _ (by decide)).trans h.rg.x19, (hr _ (by decide)).trans h.rg.x20, (hr _ (by decide)).trans h.rg.x21, (hr _ (by decide)).trans h.rg.x22, (hr _ (by decide)).trans h.rg.x23⟩

/-- The fixed words of the hash input. -/
def BufAt (s : MachineState) (msg : Message) : Prop := s.getMem 0x1000#64 = 3#64 ∧ (∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
  s.getMem 0x1038#64 = 0#64

theorem BufAt.frame {s t : MachineState} {msg : Message} (h : BufAt s msg) (hm : ∀ a : Word, 0x1000 ≤ a.toNat ∧ a.toNat < 0x1008 ∨ 0x1018 ≤ a.toNat ∧ a.toNat < 0x1040 → t.getMem a = s.getMem a) :
    BufAt t msg := ⟨(hm _ (by decide)).trans h.1, fun i hi => (hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.1 i hi), (hm _ (by decide)).trans h.2.2⟩

/-! ### Numbers -/

/-- Salt number `i`. -/
theorem rAt_words (r0 : RVal) (i : Nat) (hi : i < 2 ^ 64) :
    let lo : Word := BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 i
    lo = (rAt r0 i).extractLsb' 0 64 ∧ ((BitVec.ofNat 64 (r0.toNat / 2 ^ 64) + (if lo.ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64)) <<< 31) >>> 31 =
      ((rAt r0 i).extractLsb' 64 33).setWidth 64 := by
  intro lo
  have h0 : r0.toNat < 2 ^ 97 := r0.isLt
  have hr : (rAt r0 i).toNat = (r0.toNat + i) % 2 ^ 97 := by
    unfold rAt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ R_BITS by unfold R_BITS; omega)]
  have hl : lo.toNat = (r0.toNat + i) % 2 ^ 64 := by
    simp only [lo, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hc : (if lo.ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64) = BitVec.ofNat 64 ((r0.toNat % 2 ^ 64 + i) / 2 ^ 64) := by
    rw [bv_ult_eq, hl, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
    by_cases h : r0.toNat % 2 ^ 64 + i < 2 ^ 64
    · rw [if_neg (by rw [decide_eq_true_eq]; omega), Nat.div_eq_of_lt h]
    · rw [if_pos (by rw [decide_eq_true_eq]; omega), show (r0.toNat % 2 ^ 64 + i) / 2 ^ 64 = 1 by omega]
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [hl, BitVec.extractLsb'_toNat, hr, Nat.shiftRight_zero]; omega
  · rw [hc, bv_ofNat_add, show r0.toNat / 2 ^ 64 + (r0.toNat % 2 ^ 64 + i) / 2 ^ 64 = (r0.toNat + i) / 2 ^ 64 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, hr, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    omega

/-- Testing a bit via mask `1 <<< (i % 64)`. -/
theorem bit_test_mask (w : Word) (i : Nat) : ((w &&& (1#64 <<< ((BitVec.ofNat 64 i).toNat % 64))) != 0#64) = w.getLsbD (i % 64) := by
  rw [show (BitVec.ofNat 64 i).toNat % 64 = i % 64 by rw [BitVec.toNat_ofNat]; omega]
  have hk : i % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize i % 64 = k at hk
  rw [← BitVec.twoPow_eq]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne]
  constructor
  · intro h
    by_contra hg
    apply h
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_twoPow, BitVec.getElem_zero]
    by_cases hjk : j = k
    · subst hjk; simp [← BitVec.getLsbD_eq_getElem hj, show w.getLsbD j = false from Bool.eq_false_iff.mpr hg]
    · simp [hjk]
  · intro h heq
    have := congrArg (fun v : BitVec 64 => v.getLsbD k) heq
    rw [BitVec.getLsbD_and, BitVec.getLsbD_twoPow, decide_eq_true hk, decide_eq_true rfl, Bool.and_true, h] at this
    simp at this

/-- Setting a bit. -/
theorem bit_set (w : Word) (i j : Nat) (hj : j < 64) : (w ||| (1#64 <<< ((BitVec.ofNat 64 i).toNat % 64))).getLsbD j = (w.getLsbD j || decide (j = i % 64)) := by
  rw [show (BitVec.ofNat 64 i).toNat % 64 = i % 64 by rw [BitVec.toNat_ofNat]; omega, BitVec.getLsbD_or]
  congr 1
  have hk : i % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize i % 64 = k at hk
  rw [← BitVec.twoPow_eq, BitVec.getLsbD_twoPow]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- The bitmap after one more bit. -/
theorem Bits.set {s t : MachineState} {base n i : Nat} {f g : Nat → Bool} (h : Bits s base n f) (hi : i < n) (hb : base + n < 2 ^ 40)
    (hw : t.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) = s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) ||| (1#64 <<< ((BitVec.ofNat 64 i).toNat % 64)))
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (base + 8 * (i / 64)) → t.getMem a = s.getMem a) (hg : ∀ j < n, g j = (f j || decide (j = i))) : Bits t base n g := fun j hj => by
  rw [hg j hj]
  by_cases he : j / 64 = i / 64
  · rw [he, hw, bit_set _ _ _ (Nat.mod_lt _ (by decide)), ← he, h j hj]
    congr 1; rw [decide_eq_decide]; omega
  · rw [hm _ fun h' => he (by have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega), h j hj,
      decide_eq_false (by rintro rfl; exact he rfl), Bool.or_false]

/-- The top sibling of a leaf. -/
theorem topSib_val (t3 : Scheme.Top) {lf : Nat} (h : lf < 412) : topSib t3 lf = if lf / 256 = 0 then t3.pair.2.val else t3.pair.1.val := by
  have hd : htDeep 3 = 312 := rfl
  have h9 : htHeight 3 = 9 := rfl
  have key : ∀ n i, route (n + 1) i = i.testBit n :: route n i := fun n i => by
    unfold route; rw [List.range_succ, List.reverse_append]; rfl
  have lst : ∀ (b : Bool) (bs : List Bool) (x : Node), (x :: (openPair t3.pair (b :: bs)).1).getLastD 0 = (if b then t3.pair.1 else t3.pair.2).val := fun b bs x => by
    simp only [openPair]; rw [← List.cons_append, List.getLastD_concat]
  unfold topSib authPath leafRoute pathLen shallow leafIdx
  rw [hd, h9]
  by_cases h1 : 312 ≤ lf
  · have tb : ((312 / 2 + (lf - 312)) / 2).testBit 6 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    rw [if_pos h1, if_pos h1, show 9 - 1 - 1 = 6 + 1 from rfl, key, lst, tb, if_neg (show ¬ lf / 256 = 0 by omega)]; rfl
  · rw [if_neg h1, if_neg h1, show 9 - 0 - 1 = 7 + 1 from rfl, key, lst]
    by_cases h2 : lf / 256 = 0
    · rw [if_pos h2, show (lf / 2).testBit 7 = false by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega]; rfl
    · rw [if_neg h2, show (lf / 2).testBit 7 = true by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega]; rfl
/-- What is split into remainder and carry. -/
theorem topStrip (t3 : Scheme.Top) {lf : Nat} (h : lf < 412) : authTopStrip (topSib t3 lf) =
    if lf / 256 = 0 then (TA t3 1 / HMSG_T, TA t3 1 % HMSG_T) else (TA t3 0 / HMSG_T, TA t3 0 % HMSG_T) := by
  rw [topSib_val t3 h]; split <;> rfl

end ShrincsGolfCandidate.S2769.Machine.SgTop
