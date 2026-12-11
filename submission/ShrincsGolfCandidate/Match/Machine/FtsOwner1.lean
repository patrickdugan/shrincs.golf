import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # `bgs_build_owner`, first part: tools, calls, chains, parents, leaves of rounds 0 to 13 (`FtsOwner1.lean`)

Port of `S2795/Machine/FtsOwner*.lean`. -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

section Tools

/-! ### Values that only the ideal computation returns -/

theorem query_inj {α : Type} {q q' : Query} {g g' : BitVec 256 → OracleComp HashSpec α}
    (h : (hQuery q >>= g) = (hQuery q' >>= g')) : q = q' ∧ g = g' := by
  have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec α) = PFunctor.FreeM.liftBind q' g' := h
  cases h'; exact ⟨rfl, rfl⟩

theorem simQ_inv {β : Type} {R : Execution → β → Nat → Nat → Prop} {E : OracleComp HashSpec Execution} {q : Query}
    {g : BitVec 256 → OracleComp HashSpec β} (h : ExecSim R E (hQuery q >>= g)) :
    ∃ f, E = (hQuery q >>= f) ∧ ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
  generalize hI : (hQuery q >>= g) = I at h
  cases h with
  | pure _ =>
    have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec β) = PFunctor.FreeM.pure _ := hI
    cases h'
  | query_bind h =>
    obtain ⟨rfl, rfl⟩ := query_inj hI
    exact ⟨_, rfl, h⟩

/-- A run that fits every guess `y` of the value of `p` fits the true value. -/
theorem sim_ghost {X β : Type} [Inhabited X] (p : OracleComp HashSpec X) (G : X → X → OracleComp HashSpec β) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ y, ExecSim R E (p >>= fun x => G x y)) → ExecSim R E (p >>= fun x => G x x) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro R E h; exact h a
  | query_bind q k ih =>
    intro R E h
    obtain ⟨f, rfl, _⟩ := simQ_inv (g := fun u => k u >>= fun x => G x default) (h default)
    refine ExecSim.query_bind (g := fun u => k u >>= fun x => G x x) fun a => ih a _ _ fun y => ?_
    obtain ⟨f', hf, h'⟩ := simQ_inv (g := fun u => k u >>= fun x => G x y) (h y)
    obtain ⟨_, rfl⟩ := query_inj hf
    exact h' a

/-- The machine does not need the middle value of a computation that it runs in one go. -/
theorem run_ghost {X α : Type} [Inhabited X] {image : Image} {s : MachineState} {p : OracleComp HashSpec X} {g : X → OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : SimRun image s (p >>= g) m P) :
    SimRun image s (p >>= fun x => g x >>= fun a => pure (a, x)) m (fun t b c => P t b.1 c) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I, I = (p >>= fun x => g x >>= fun a => pure (a, x)) := ⟨_, rfl⟩
  have ex : ∀ a, Out (p >>= g) a → ∃ x, Out I (a, x) := fun a ha => ha (fun a => ∃ x, Out I (a, x)) <|
    (Out.all p).bind fun x hx => (Out.all (g x)).mono fun a ha => ⟨x, hI ▸ hx.bind (ha.bind (Out.pure _))⟩
  obtain ⟨f, hf1, hf2⟩ : ∃ f : α → X → X, (∀ a y, Out (p >>= g) a → Out I (a, f a y)) ∧ ∀ a y, Out I (a, y) → f a y = y :=
    ⟨fun a y => if Out I (a, y) then y else if h : ∃ x, Out I (a, x) then h.choose else y, fun a y ha => by
      dsimp only; split_ifs with h1 h2
      · exact h1
      · exact h2.choose_spec
      · exact absurd (ex a ha) h2, fun a y h => if_pos h⟩
  intro fuel hfuel β cont R hcont
  rw [← hI] at hcont ⊢
  rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all I).mono fun b hb => by rw [hf2 b.1 b.2 hb]), hI]
  have := sim_ghost p (fun x y => g x >>= fun a => cont (a, f a y)) R (Riscv.execute image fuel s) fun y => by
    have := h fuel hfuel (fun a => cont (a, f a y)) R fun t a c hp hc => hcont t (a, f a y) c ⟨hp.1, hf1 a y hp.2⟩ hc
    simpa only [bind_assoc] using this
  simpa only [bind_assoc, pure_bind] using this

/-! ### Runs -/

/-- `SimRun` in sign with one number `K` for the steps and for the cycles besides the hash calls, and at most `B` compressions. -/
def Run (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat) (P : MachineState → α → Prop) : Prop :=
  SimRun signImage s p K (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B)

variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}

theorem Run.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} (h : Run s p K B P) (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    Run s p K' B' Q := SimRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by omega, by omega⟩

theorem Run.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : Run s (pure a) 0 0 P :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, Nat.zero_le _, le_rfl⟩

theorem Run.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k c : Nat} (hs : Steps signImage s k c t) (hk : k ≤ c) (h : Run t p K B P) :
    Run s p (c + K) B P :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
    obtain ⟨c1, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, Nat.zero_add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega⟩

theorem Run.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Run s p K B P) (h' : ∀ t a, P t a → Run t (f a) K' B' Q) : Run s (p >>= f) (K + K') (B + B') Q :=
  (SimRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K' ∧ c.blocks ≤ B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩

/-- Ordinary steps after a run. -/
theorem Run.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {c : Nat} (h : Run s p K B P)
    (h' : ∀ t a, P t a → ∃ u k, k ≤ c ∧ Steps signImage t k c u ∧ Q u a) : Run s p (K + c) B Q := by
  have h2 : Run s (p >>= pure) (K + c) (B + 0) Q := Run.bind h fun t a ha => by
    obtain ⟨u, k, hk, hs, hq⟩ := h' t a ha
    exact Run.steps hs hk (Run.ret hq)
  rwa [bind_pure] at h2

/-- A loop: `Inv i as` holds at its head (after the last round: behind it). -/
theorem Run.seq {f : Nat → OracleComp HashSpec α} {n : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → Run u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t) (h0 : Inv 0 [] s) :
    Run s (seqM f n 0) (n * K) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      Run u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero => intro i as u hi hl hI; obtain rfl : i = n := by omega
              simp only [Nat.zero_mul]; exact Run.ret (by simpa using ⟨hl, hI⟩)
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := Run.bind (h i as u (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs)) (K' := m * K) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := Run.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb => Run.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n 0 [] s (by omega) rfl h0

/-! ### Addresses as numbers -/

theorem shl_nat (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem shr_nat {a : Nat} (k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this, fun h => by rw [h]⟩

theorem ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem av8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

theorem av1 {a : Nat} (h : a + 1 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 1 = true :=
  accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (Nat.mod_one _)

/-- The frame of a run, at an address given as a number. -/
theorem mem_nat {rs : List (Nat × Nat)} (h : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ (by rwa [bv_ofNat_toNat_of_lt ha])

/-- A node at an address given as a number. -/
def Nd (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem nd_iff {a : Nat} {nd : Node} : NodeAt s (BitVec.ofNat 64 a) nd ↔ Nd s a nd := by simp only [NodeAt, Nd, bv_ofNat_add]

theorem Nd.frame {rs : List (Nat × Nat)} {a : Nat} {nd : Node} (h : Nd s a nd) (hm : MemEqOutside rs s t) (ha : a + 24 ≤ 2 ^ 64)
    (hr : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : Nd t a nd :=
  ⟨(mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.1, (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.1,
    (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.2⟩

/-- Three stores write a node. -/
theorem store3 {k0 k1 k2 : Addr} {v0 v1 v2 : E} {a : Nat} {nd : Node} (ht : ∀ x, t.getMem x = memEval s [(k2, v2), (k1, v1), (k0, v0)] x)
    (ha : a + 24 ≤ 2 ^ 64) (h0 : k0.eval s = BitVec.ofNat 64 a) (h1 : k1.eval s = BitVec.ofNat 64 (a + 8)) (h2 : k2.eval s = BitVec.ofNat 64 (a + 16))
    (e0 : v0.eval s = nodeLo0 nd) (e1 : v1.eval s = nodeLo1 nd) (e2 : v2.eval s = BitVec.ofNat 64 (nodeHiBit nd)) :
    Nd t a nd ∧ MemEqOutside [(a, a + 24)] s t := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [ht]; simp only [memEval, h0, h1, h2, e0]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e1]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e2, if_true]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 24 → x ≠ BitVec.ofNat 64 (a + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [ht]; simp only [memEval, h0, h1, h2]
    rw [if_neg (hn 16 (by omega)), if_neg (hn 8 (by omega)), if_neg (by simpa using hn 0 (by omega))]

/-! ### Frames -/

/-- `t` differs from `s` only in registers `cl` and memory `rs`. -/
def Fr (cl : List Reg) (rs : List (Nat × Nat)) (s t : MachineState) : Prop := RegsPreserved cl s t ∧ MemEqOutside rs s t

theorem Fr.refl (cl : List Reg) (rs : List (Nat × Nat)) (s : MachineState) : Fr cl rs s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every range of `rs` lies inside one of `rs'`. -/
def Sub (rs rs' : List (Nat × Nat)) : Prop := ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2

theorem Sub.refl (rs : List (Nat × Nat)) : Sub rs rs := fun r h => ⟨r, h, le_rfl, le_rfl⟩

theorem Fr.weaken {cl cl' : List Reg} {rs rs' : List (Nat × Nat)} (h : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cl') (hr : Sub rs rs') : Fr cl' rs' s t :=
  ⟨h.1.mono hc, h.2.mono fun a ha r hr' => by obtain ⟨r', h1, h2, h3⟩ := hr r hr'; have := ha r' h1; omega⟩

theorem Fr.trans {u : MachineState} {cl : List Reg} {rs : List (Nat × Nat)} (h : Fr cl rs s t) (h' : Fr cl rs t u) : Fr cl rs s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) fun _ h => h, h.2.trans h'.2⟩

end Tools

variable {s t : MachineState}

/-! ### Code blocks -/

/-- Instruction index in R3 `CODE_bgs_build_owner` (202 words). -/
def boIdx (i : Nat) : Nat :=
  if i < 62 then i
  else if i < 75 then i - 3
  else if i < 106 then i - 6
  else if i < 145 then i - 19
  else if i < 163 then i - 21
  else if i < 196 then i - 23
  else if i < 209 then i - 35
  else if i < 211 then i - 39
  else i - 16

/-- Address of R2-indexed instruction `i`. -/
abbrev pcO (i : Nat) : BitVec 64 := SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * boIdx i)

/-- Address of raw R3-indexed instruction `i`. -/
abbrev rawPcO (i : Nat) : BitVec 64 := SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * i)

macro "bbo_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((CODE_bgs_build_owner.drop (boIdx $i)).take $k) (pcO $i) 40)

macro "raw_bbo " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((CODE_bgs_build_owner.drop $i).take $k) (rawPcO $i) 40)

theorem blk {cfg : Config} {f i k : Nat} {r : Result} (hr : symRun cfg ((CODE_bgs_build_owner.drop (boIdx i)).take k) (pcO i) f = some r) (hk : boIdx i + k ≤ 202)
    (hpc : s.pc = pcO i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_SG_bgs_build_owner (boIdx i) k hk) s hpc ho

theorem rawBlk {cfg : Config} {f i k : Nat} {r : Result} (hr : symRun cfg ((CODE_bgs_build_owner.drop i).take k) (rawPcO i) f = some r) (hk : i + k ≤ 202)
    (hpc : s.pc = rawPcO i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_SG_bgs_build_owner i k hk) s hpc ho

theorem frR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs = true) (hm : r.st.mem = []) (rs : List (Nat × Nat)) : Fr cl rs s (r.toState s) :=
  ⟨SymState.regsPreserved h s _, fun a _ => SymState.memEq_of_nil hm s _ a⟩

open Lean.Parser.Tactic in
/-- Evaluate the registers, checks and jumps of a block; addresses become sums of numbers. -/
macro "ev " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])

theorem Nd.w0 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a) : s.getMem (BitVec.ofNat 64 b) = nodeLo0 nd := e ▸ h.1
theorem Nd.w1 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 8) : s.getMem (BitVec.ofNat 64 b) = nodeLo1 nd := e ▸ h.2.1
theorem Nd.w2 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 16) : s.getMem (BitVec.ofNat 64 b) = BitVec.ofNat 64 (nodeHiBit nd) := e ▸ h.2.2

/-- `n` nodes, 32 bytes apart. -/
def Arr (s : MachineState) (A n : Nat) (g : Nat → Node) : Prop := ∀ j < n, Nd s (A + 32 * j) (g j)

theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) : (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- The array grows by one node. -/
theorem Arr.push {α : Type} {A i : Nat} {as : List α} {a d : α} {f : α → Node} {rs : List (Nat × Nat)} (h : Arr s A i fun j => f (as.getD j d)) (hl : as.length = i)
    (hA : A + 32 * i + 24 ≤ 2 ^ 64) (hn : Nd t (A + 32 * i) (f a)) (hm : MemEqOutside rs s t) (hr : ∀ r ∈ rs, A + 32 * i ≤ r.1 ∨ r.2 ≤ A) :
    Arr t A (i + 1) fun j => f ((as ++ [a]).getD j d) := by
  intro j hj
  simp only [getD_push]
  rcases (show j < i ∨ j = i by omega) with hji | rfl
  · rw [if_pos (by omega)]
    exact (h j hji).frame hm (by omega) fun r h' => by have := hr r h'; omega
  · rw [if_neg (by omega), if_pos hl.symm]; exact hn

theorem Arr.frame {A n : Nat} {g : Nat → Node} {rs : List (Nat × Nat)} (h : Arr s A n g) (hm : MemEqOutside rs s t) (hA : A + 32 * n ≤ 2 ^ 64)
    (hr : ∀ r ∈ rs, A + 32 * n ≤ r.1 ∨ r.2 ≤ A) : Arr t A n g :=
  fun j hj => (h j hj).frame hm (by omega) fun r h' => by have := hr r h'; omega

/-! ### Calls -/

abbrev hbR : Nat × Nat := (0x1000, 0x1060)

theorem chainCall (hpc : s.pc = SG_PC_run_chain) (hgp : s.getReg .x3 = 0x1000#64) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos r ow d j st n : Nat) (nd : Node)
    (hb : st + n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d 0 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = BitVec.ofNat 64 st) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = if r = 14 ∧ d = 2 then 1#64 else 0#64) :
    Run s (ftsChainM pos r ow d j st n nd) (26 + 23 * n) n fun t x => t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM]
  refine (runChain_spec codeAt_SG_run_chain s hpc hgp KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n _ nd hb h.1 h.2.1 h.2.2 h13 h14 h15 h16
    (by rw [h17]; simp)).conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩

theorem mergeCall (hpc : s.pc = SG_PC_hash_merge_m) (hgp : s.getReg .x3 = 0x1000#64) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (kind r w j d : Nat) (a b : Node)
    (h10 : s.getReg .x10 = packHdr0 0 kind r j d 0 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 w)
    (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    Run s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b])) 20 1 fun t x => t.pc = R ∧ HoutAt t x ∧ Fr callerClob [hbR] s t := by
  refine (hashMergeM_spec codeAt_SG_hash_merge_m s hpc hgp kind r w j d a b h10 h11 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).conseq (by decide) ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩ _
  refine ⟨⟨h1.trans hR, fun i hi => ?_, h6.mono (by decide), h7⟩, by simp only; omega, le_rfl⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [h2, h3, h4, h5]

private def sgHnc1Blk : List (BitVec 32) := CODE_SG_hout_node_c1
shrincs_block sgHnc1Sym := symRun {} sgHnc1Blk 0x1000#64 6
private theorem sgHnc1Indep : allPcIndep sgHnc1Blk = true := rfl
private theorem sgHnc1Pres : regFilePreserved houtNodeC1Clob sgHnc1Sym.res.st.regs = true := rfl
private theorem sgHnc1MemNil : sgHnc1Sym.res.st.mem = [] := rfl

theorem c1Call (hpc : s.pc = SG_PC_hout_node_c1) (hgp : s.getReg .x3 = 0x1000#64) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) {x : BitVec 256}
    (h : HoutAt s x) : ∃ t, Steps signImage s 14 17 t ∧ t.pc = R ∧ NodeRegs t .x10 .x11 .x12 (chainNodeOf x) ∧ Fr callerClob [] s t := by
  have hst1 := symRun_reloc sgHnc1Sym sgHnc1Indep codeAt_SG_hout_node_c1 s hpc (by simp [Result.obligs, sgHnc1Sym.res, Oblig.all])
  set u := sgHnc1Sym.res.st.toState s (sgHnc1Sym.res.pc.eval s + (SG_PC_hout_node_c1 - 0x1000#64)) with hu
  have hupc : u.pc = SG_PC_hout_nodem + 4#64 := by simp [hu, sgHnc1Sym.res, E.eval]; decide
  have hregs1 : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved sgHnc1Pres s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil sgHnc1MemNil s _
  have hu5 : u.getReg .x5 = 7#64 := by simp [hu, sgHnc1Sym.res, RegFile.get, E.eval]
  obtain ⟨t, st2, tp, v0, v1, v2, hregs2, hmem2⟩ := houtCore_chain_spec codeAt_SG_hout_nodem u hupc
    ((hregs1 .x3 (by decide)).trans hgp) hu5 x ((hmem1 _).trans (h 0 (by decide))) ((hmem1 _).trans (h 1 (by decide))) ((hmem1 _).trans (h 2 (by decide)))
  exact ⟨t, Steps.of_eq (hst1.trans st2) rfl rfl, (tp.trans (by rw [hregs1 .x1 (by decide)])).trans hR,
    ⟨v0, v1, v2⟩, (hregs1.trans hregs2 (fun _ h => h) (fun _ h => h)).mono (by decide), fun a _ => (hmem2 a).trans (hmem1 a)⟩

/-! ### Header words -/

theorem hdr {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
    ((BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16) ||| BitVec.ofNat 64 d <<< 28 = packHdr0 0 k r j d 0 0 := by
  have h := packHdr0_or_fields 0 k r j d 0 (by decide) hk hr hj hd (by decide)
  rw [shl_nat k 8] at h
  simpa using h

theorem hdr0 {k r j : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) :
    (BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 k r j 0 0 0 := by
  simpa using hdr hk hr hj (show 0 < 32 by decide)

/-! ### Chains in two parts -/

theorem chain_add (pos r ow d j : Nat) : ∀ a st b nd, ftsChainM pos r ow d j st (a + b) nd =
    ftsChainM pos r ow d j st a nd >>= ftsChainM pos r ow d j (st + a) b
  | 0, st, b, nd => by simp [ftsChainM]
  | a + 1, st, b, nd => by
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [ftsChainM, bind_assoc]
    refine bind_congr fun x => ?_
    rw [chain_add pos r ow d j a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]

/-- A chain that runs in one go. -/
theorem chain_full {pos r ow d j e : Nat} {nd : Node} {K B : Nat} {P : MachineState → Node → Prop} (he : e ≤ cap r d)
    (h : Run s (ftsChainM pos r ow d j 0 (cap r d) nd) K B P) : Run s (ftsChainSaveM pos r ow d j e nd) K B fun t b => P t b.1 := by
  have e1 := chain_add pos r ow d j (cap r d - e) 0 e nd
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1] at h
  exact run_ghost h

/-! ### What stays fixed -/

/-- One call: round, owner, position, free stack bytes, output address, opened leaf and digits, and whether the owner is the opened one. -/
structure Own where
  (r ow pos F dst lf : Nat) (act : Bool) (ds : List Nat)

structure Own.Ok (o : Own) : Prop where
  r : o.r < 15
  F8 : o.F % 8 = 0
  F0 : 0x200000 ≤ o.F
  F1 : o.F + 144 ≤ 0xfffa70
  d8 : o.dst % 8 = 0
  d0 : 0xa0000 ≤ o.dst
  d1 : o.dst + 64 ≤ 0xb0000
  lf : o.lf < 2 ^ roundL o.r
  ds : ∀ d, o.ds.getD d 0 ≤ cap o.r d

/-- Row of the round table. -/
def rowW (r : Nat) : BitVec 64 := roWords.getD (89 + r) 0

theorem row_facts : ∀ r < 15, (∀ d < roundL r, (extractByte (rowW r) d).zeroExtend 64 = BitVec.ofNat 64 (cap r d)) ∧
    (r ≠ 14 → (extractByte (rowW r) 4).zeroExtend 64 = BitVec.ofNat 64 (roundL r)) ∧
    (extractByte (rowW r) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := by decide +kernel

theorem shape : ∀ r < 15, roundL r ≤ 4 ∧ 2 ≤ roundL r ∧ (r = 14 → roundL r = 2) ∧ 1 + ftsEdgeOff r + roundL r ≤ 47 ∧ ∀ d < 4, cap r d ≤ 14 ∨ r = 14 ∧ d = 2 := by
  decide +kernel

structure Ctx (o : Own) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 o.F
  x3 : s.getReg .x3 = 0x1000#64
  x8 : s.getReg .x8 = BitVec.ofNat 64 o.r
  x19 : s.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1
  x20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (roundL o.r)
  out : s.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst
  rowP : s.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r)
  row : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r
  dig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)

/-- Registers that the climb changes. -/
def cClob : List Reg := callerClob ++ [.x22, .x23, .x24, .x25, .x26, .x27]
/-- Everything that the climb may write. -/
def cWr (o : Own) : List (Nat × Nat) := [(0x1000, 0x1060), (0x2000, 0x2600), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (o.F + 120, o.F + 144)]

theorem Ctx.frame {o : Own} (ok : o.Ok) (h : Ctx o s) {cl : List Reg} {rs : List (Nat × Nat)} (hf : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cClob) (hr : Sub rs (cWr o)) : Ctx o t := by
  have hf := hf.weaken hc hr
  have h1 := ok.r; have h2 := ok.F0; have h3 := ok.F1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have key : ∀ a, a + 8 ≤ 0x1000000 → (0x1060 ≤ a ∧ a < 0x2000 ∨ 0x200000 ≤ a ∧ (a < o.F + 120 ∨ o.F + 144 ≤ a)) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat hf.2 (by omega) fun r hr => by
    simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  exact ⟨(hf.1 _ (by decide)).trans h.x2, (hf.1 _ (by decide)).trans h.x3, (hf.1 _ (by decide)).trans h.x8, (hf.1 _ (by decide)).trans h.x19, (hf.1 _ (by decide)).trans h.x20,
    (hf.1 _ (by decide)).trans h.x21, (key _ (by omega) (by omega)).trans h.out, (key _ (by omega) (by omega)).trans h.rowP,
    (key _ (by omega) (by omega)).trans h.row, fun d hd => (key _ (by omega) (by omega)).trans (h.dig d hd)⟩

/-- Node whose chain is opened at level `d`. -/
def Own.sib (o : Own) (d : Nat) : Nat := o.lf / 2 ^ (roundL o.r - 1 - d) ^^^ 1
def Own.slot (o : Own) (d : Nat) : Nat := slotA (1 + ftsEdgeOff o.r + d)

theorem Own.Ok.slot_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.slot d % 8 = 0 ∧ 0x2000 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := by
  have := (shape o.r ok.r).2.2.2.1
  unfold Own.slot slotA; omega

theorem Own.Ok.sib_lt {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.sib d < 2 ^ (d + 1) := by
  refine Nat.xor_lt_two_pow ?_ (Nat.one_lt_two_pow (by omega))
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show d + 1 + (roundL o.r - 1 - d) = roundL o.r by omega]
  exact ok.lf

theorem Own.Ok.cap_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : cap o.r d ≤ 14 ∧ ¬ (o.r = 14 ∧ d = 2) := by
  have h := shape o.r ok.r
  have h1 : ¬ (o.r = 14 ∧ d = 2) := by rintro ⟨h1, rfl⟩; have := h.2.2.1 h1; omega
  exact ⟨(h.2.2.2.2 d (by omega)).resolve_right h1, h1⟩

/-! ### Shared node store (`0x5c200 + 32 * x6`) -/

bbo_block st5c 211 7

theorem st5c_run {idx : Nat} {nd : Node} {R : BitVec 64} (hpc : s.pc = pcO 211) (hi : idx < 32)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 idx) (h29 : s.getReg .x29 &&& ~~~1#64 = R) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = R ∧ Nd t (0x5c200 + 32 * idx) nd ∧
      Fr [.x5, .x6] [(0x5c200 + 32 * idx, 0x5c200 + 32 * idx + 24)] s t := by
  have hm := store3 (s := s) (t := st5c.res.toState s) (a := 0x5c200 + 32 * idx) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h6, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h6, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h6, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨st5c.res.toState s, blk st5c (by decide) hpc ?_, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [st5c.res, h6, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [st5c.res]; simpa [BitVec.add_zero] using h29

/-! ### Shared helpers `rc1` (172), `rc0` (175), `m6` (178) -/

raw_bbo bRc1 172 3
raw_bbo bRcGo 176 2
raw_bbo bRc0 175 3
raw_bbo bM6a 178 14
raw_bbo bM6b 192 1
raw_bbo bM6c 193 2

theorem rc1_run (hpc : s.pc = rawPcO 172) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x13 = s.getReg .x25 ∧ t.getReg .x14 = s.getReg .x20 ∧
      t.getReg .x17 = 1#64 ∧ Fr [.x13, .x14, .x17] [] s t := by
  have s1 := rawBlk bRc1 (by decide) hpc trivial
  have f1 : Fr [.x13, .x14, .x17] [] s (bRc1.res.toState s) := frR rfl rfl _
  have p1 : (bRc1.res.toState s).pc = rawPcO 176 := by ev [bRc1.res]; decide
  have s2 := rawBlk bRcGo (by decide) p1 trivial
  have f2 : Fr [.x13, .x14, .x17] [] (bRc1.res.toState s) (bRcGo.res.toState (bRc1.res.toState s)) := frR rfl rfl _
  refine ⟨_, (s1.trans s2).of_eq rfl rfl, rfl, rfl, rfl, rfl, f1.trans f2⟩

theorem rc0_run (hpc : s.pc = rawPcO 175) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x14 = s.getReg .x20 ∧
      t.getReg .x17 = 0#64 ∧ Fr [.x14, .x17] [] s t :=
  ⟨bRc0.res.toState s, rawBlk bRc0 (by decide) hpc trivial, rfl, rfl, rfl, frR rfl rfl _⟩

theorem hdrM6 {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
    (((BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 d <<< 28) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16) =
      packHdr0 0 k r j d 0 0 := by
  rw [← hdr hk hr hj hd]
  generalize BitVec.ofNat 64 (k * 256) = a; generalize BitVec.ofNat 64 d <<< 28 = b
  generalize BitVec.ofNat 64 r <<< 12 = c; generalize BitVec.ofNat 64 j <<< 16 = e
  rw [BitVec.or_assoc a b c, BitVec.or_comm b c, ← BitVec.or_assoc a c b,
      BitVec.or_assoc (a ||| c) b e, BitVec.or_comm b e, ← BitVec.or_assoc (a ||| c) e b]

theorem m6_run {F r w kind idx d base : Nat} {a b : Node} {R : BitVec 64}
    (hpc : s.pc = rawPcO 178) (h3 : s.getReg .x3 = 0x1000#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hF0 : 0x200000 ≤ F) (hF1 : F + 144 ≤ 0x1000000)
    (hk : kind < 16) (hr : r < 16) (hidx : idx < 16) (hd : d < 32)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h20 : s.getReg .x20 = BitVec.ofNat 64 w)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 base)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (kind * 256) ||| BitVec.ofNat 64 d <<< 28)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 idx) (h1 : s.getReg .x1 &&& ~~~1#64 = R)
    (hb8 : base % 8 = 0) (hblo : 0x5c400 ≤ base) (hbhi : base + 64 ≤ F)
    (ha : Nd s base a) (hb : Nd s (base + 32) b) :
    Run s (do let ans ← hQuery (wireCircuit 1 le_rfl kind r w idx d 0 [a, b]); pure (chainNodeOf ans)) 61 1 fun t nd =>
      t.pc = R ∧ Nd t (0x5c200 + 32 * idx) nd ∧
      Fr callerClob [hbR, (F + 120, F + 136), (0x5c200 + 32 * idx, 0x5c200 + 32 * idx + 24)] s t := by
  have hm1 : ∀ x, (bM6a.res.toState s).getMem x =
      if x = BitVec.ofNat 64 (F + 128) then BitVec.ofNat 64 idx
      else if x = BitVec.ofNat 64 (F + 120) then s.getReg .x1
      else s.getMem x := fun x => by
    rw [Result.toState_getMem]; ev [bM6a.res, memEval, h2, h11, bv_ofNat_add]
  have s1 := rawBlk bM6a (by decide) hpc (by
    ev [bM6a.res, h2, h5, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals first | exact av8 (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega))
  have f1 : Fr callerClob [(F + 120, F + 136)] s (bM6a.res.toState s) := ⟨SymState.regsPreserved rfl s _, fun x hx => by
    have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, 120 ≤ k → k < 136 → x ≠ BitVec.ofNat 64 (F + k) := by
      rintro k hk1 hk2 rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [hm1, if_neg (hn 128 (by omega) (by omega)), if_neg (hn 120 (by omega) (by omega))]⟩
  have p1 : (bM6a.res.toState s).pc = SG_PC_hash_merge_m := rfl
  have ra1 : (bM6a.res.toState s).getReg .x1 &&& ~~~1#64 = rawPcO 192 := by ev [bM6a.res]; decide
  have a10 : (bM6a.res.toState s).getReg .x10 = packHdr0 0 kind r idx d 0 0 := by
    ev [bM6a.res, h8, h10, h11]; exact hdrM6 hk hr (by omega) hd
  have a11 : (bM6a.res.toState s).getReg .x11 = BitVec.ofNat 64 w := h20
  have na : NodeRegs (bM6a.res.toState s) .x12 .x13 .x14 a := by
    refine ⟨?_, ?_, ?_⟩ <;> ev [bM6a.res, h5, bv_ofNat_add, BitVec.add_zero]
    · exact ha.w0 rfl
    · exact ha.w1 rfl
    · exact ha.w2 rfl
  have nb : NodeRegs (bM6a.res.toState s) .x15 .x16 .x17 b := by
    refine ⟨?_, ?_, ?_⟩ <;> ev [bM6a.res, h5, bv_ofNat_add]
    · exact hb.w0 (by omega)
    · exact hb.w1 (by omega)
    · exact hb.w2 (by omega)
  have m120 : (bM6a.res.toState s).getMem (BitVec.ofNat 64 (F + 120)) = s.getReg .x1 := by
    rw [hm1, if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_pos rfl]
  have m128 : (bM6a.res.toState s).getMem (BitVec.ofNat 64 (F + 128)) = BitVec.ofNat 64 idx := by
    rw [hm1, if_pos rfl]
  refine (Run.steps s1 le_rfl (Run.bind (mergeCall p1 ((f1.1 _ (by decide)).trans h3) ra1 kind r w idx d a b a10 a11 na nb)
    (K' := 1 + (17 + (2 + (7 + 0)))) (B' := 0) fun t2 ans h2' => ?_)).mono (by simp only [bM6a.res]; omega) le_rfl fun _ _ h => h
  obtain ⟨p2, o2, f2⟩ := h2'
  have s3 : Steps signImage t2 1 1 (bM6b.res.toState t2) := (rawBlk bM6b (by decide) p2 trivial).of_eq rfl rfl
  have f3 : Fr callerClob [] t2 (bM6b.res.toState t2) := frR rfl rfl _
  obtain ⟨t4, s4, p4, n4, f4⟩ := c1Call (s := bM6b.res.toState t2) (R := rawPcO 193) rfl
    ((f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h3)))
    (by ev [bM6b.res]; decide) (fun i hi => (f3.2 _ (by simp)).trans (o2 i hi))
  have f14 : Fr callerClob [hbR, (F + 120, F + 136)] s t4 :=
    (((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (fun _ h => h) (by simp [Sub]))).trans
      (f3.weaken (fun _ h => h) (by simp [Sub]))).trans (f4.weaken (fun _ h => h) (by simp [Sub]))
  have t4_2 : t4.getReg .x2 = BitVec.ofNat 64 F := (f14.1 _ (by decide)).trans h2
  have kF : ∀ k, 120 ≤ k → k < 136 → t4.getMem (BitVec.ofNat 64 (F + k)) = (bM6a.res.toState s).getMem (BitVec.ofNat 64 (F + k)) := fun k _ _ => by
    rw [f4.2 _ (by simp), f3.2 _ (by simp)]; exact mem_nat f2.2 (by omega) (by simp; omega)
  have s5 : Steps signImage t4 2 2 (bM6c.res.toState t4) := (rawBlk bM6c (by decide) p4
    (by ev [bM6c.res, t4_2, bv_ofNat_add]; exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega)⟩)).of_eq rfl rfl
  have f5 : Fr [.x6, .x29] [] t4 (bM6c.res.toState t4) := frR rfl rfl _
  have p5 : (bM6c.res.toState t4).pc = pcO 211 := by ev [bM6c.res]; decide
  have c6 : (bM6c.res.toState t4).getReg .x6 = BitVec.ofNat 64 idx := by
    ev [bM6c.res, t4_2, bv_ofNat_add]; exact (kF 128 (by omega) (by omega)).trans m128
  have c29 : (bM6c.res.toState t4).getReg .x29 &&& ~~~1#64 = R := by
    ev [bM6c.res, t4_2, bv_ofNat_add]; rw [kF 120 (by omega) (by omega), m120]; exact h1
  obtain ⟨t6, s6, p6, N6, f6⟩ := st5c_run (s := bM6c.res.toState t4) (idx := idx) p5 (by omega) c6 c29
    ⟨(f5.1 _ (by decide)).trans n4.1, (f5.1 _ (by decide)).trans n4.2.1, (f5.1 _ (by decide)).trans n4.2.2⟩
  refine Run.steps s3 le_rfl (Run.steps s4 (by decide) (Run.steps s5 le_rfl (Run.steps s6 le_rfl (Run.ret ⟨p6, N6, ?_⟩))))
  exact ((f14.weaken (fun _ h => h) (by simp [Sub])).trans (f5.weaken (by decide) (by simp [Sub]))).trans
    (f6.weaken (by decide) (by simp [Sub]))

/-! ### One chain -/

bbo_block jA 120 14
bbo_block jB 134 9
bbo_block jC 145 13
bbo_block jTail 160 1
bbo_block jE 158 3
bbo_block jF1 163 2
bbo_block jF2 165 2

/-- Load node `j` and compare `j` with the opened sibling. -/
theorem jA_run {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 120) (c : Ctx o s) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x26 then pcO 134 else pcO 158) ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD o.r j d 0 0 ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  refine ⟨jA.res.toState s, blk jA (by decide) hpc ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, frR rfl rfl _⟩
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [jA.res, h27]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x26 <;> simp [h] <;> rfl
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w0 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w1 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w2 (by omega)
  · ev [jA.res, h27, h24, c.x8]; exact hdr (k := 3) (j := j) (by decide) (by omega) (by omega) (by omega)

/-- First part of the opened chain. -/
theorem jB_run {o : Own} (ok : o.Ok) {d : Nat} {hd0 : BitVec 64} (hpc : s.pc = pcO 134) (c : Ctx o s) (hd : d < roundL o.r)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d)) (h13 : s.getReg .x13 = hd0) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 145 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (o.F + 120)) = hd0 ∧ t.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 (o.ds.getD d 0) ∧
      t.getMem (BitVec.ofNat 64 (o.F + 136)) = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) ∧
      Fr [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17] [(o.F + 120, o.F + 144)] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  have hcl : roundL o.r ≤ (caps o.r).length := by unfold roundL caps; split_ifs <;> first | decide | omega
  have hc := ok.cap_le hd
  have hD : s.getMem (BitVec.ofNat 64 (4096 + d * 8 + 576)) = BitVec.ofNat 64 (o.ds.getD d 0) := by
    rw [← c.dig d (by omega)]; congr 2; omega
  have hsub : BitVec.ofNat 64 (cap o.r d) - BitVec.ofNat 64 (o.ds.getD d 0) = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) := bv_ofNat_sub (ok.ds d) (by omega)
  have hm : ∀ x, (jB.res.toState s).getMem x = if x = BitVec.ofNat 64 (o.F + 136) then BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) else
      if x = BitVec.ofNat 64 (o.F + 128) then BitVec.ofNat 64 (o.ds.getD d 0) else if x = BitVec.ofNat 64 (o.F + 120) then hd0 else s.getMem x := fun x => by
    rw [Result.toState_getMem]
    ev [jB.res, memEval, c.x2, c.x3, h24, h25, h13, shl_nat, bv_ofNat_add, hD, hsub]
  have s1 := blk jB (by decide) hpc (by
    ev [jB.res, c.x2, c.x3, h24, shl_nat, bv_ofNat_add]
    refine ⟨av8 (by omega) (by omega), av8 (by omega) (by omega), ?_, av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
    rw [Ne, ofNat_inj (by omega) (by omega)]; omega)
  have f1 : Fr [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17] [(o.F + 120, o.F + 144)] s (jB.res.toState s) := ⟨SymState.regsPreserved rfl s _, fun x hx => by
    have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, 120 ≤ k → k < 144 → x ≠ BitVec.ofNat 64 (o.F + k) := by
      rintro k hk hk' rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [hm, if_neg (hn 136 (by omega) (by omega)), if_neg (hn 128 (by omega) (by omega)), if_neg (hn 120 (by omega) (by omega))]⟩
  obtain ⟨t2, s2, p2, v14, v17, f2⟩ := rc0_run (s := jB.res.toState s) (by ev [jB.res]; decide)
  refine ⟨t2, (s1.trans s2).of_eq rfl rfl, p2, (f2.1 _ (by decide)).trans (by ev [jB.res]; decide), v14.trans ((f1.1 _ (by decide)).trans c.x20),
    (f2.1 _ (by decide)).trans rfl, (f2.1 _ (by decide)).trans (by ev [jB.res, c.x3, h24, h25, shl_nat, bv_ofNat_add, hD, hsub]), v17, ?_, ?_, ?_,
    f1.trans (f2.weaken (by decide) (by simp [Sub]))⟩
  · rw [f2.2 _ (by simp), hm, if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_pos rfl]
  · rw [f2.2 _ (by simp), hm, if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_pos rfl]
  · rw [f2.2 _ (by simp), hm, if_pos rfl]

/-- Save the edge, then the second part. -/
theorem jC_run {o : Own} (ok : o.Ok) {d e n : Nat} {hd0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 145) (c : Ctx o s) (hd : d < roundL o.r)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h : NodeRegs s .x10 .x11 .x12 nd) (m0 : s.getMem (BitVec.ofNat 64 (o.F + 120)) = hd0)
    (m1 : s.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 e) (m2 : s.getMem (BitVec.ofNat 64 (o.F + 136)) = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 163 ∧ t.getReg .x13 = hd0 ∧
      t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧ t.getReg .x15 = BitVec.ofNat 64 n ∧ t.getReg .x16 = BitVec.ofNat 64 e ∧ t.getReg .x17 = 0#64 ∧
      Nd t (o.slot d) nd ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.slot_le hd
  have hb : UnOp.eval (.ld .bu 7) (rowW o.r) = BitVec.ofNat 64 (1 + ftsEdgeOff o.r) := (row_facts o.r ok.r).2.2
  have hS : (1 + ftsEdgeOff o.r + d) * 32 + 0x2000 = o.slot d := by unfold Own.slot slotA; omega
  have hm := store3 (s := s) (t := jC.res.toState s) (a := o.slot d) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1) (by ev [c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  have s1 := blk jC (by decide) hpc (by
    ev [jC.res, c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | exact av8 (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact av1 (by omega) | omega)
  have f1 : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] s (jC.res.toState s) :=
    ⟨SymState.regsPreserved rfl s _, hm.2⟩
  have s2 := blk jTail (by decide) (s := jC.res.toState s) (by ev [jC.res]; decide) trivial
  have f2 : Fr [.x1] [] (jC.res.toState s) (jTail.res.toState (jC.res.toState s)) := frR rfl rfl []
  obtain ⟨t3, s3, p3, v14, v17, f3⟩ := rc0_run (s := jTail.res.toState (jC.res.toState s)) (by ev [jTail.res]; decide)
  have f23 : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [] (jC.res.toState s) t3 :=
    (f2.weaken (by decide) (by simp [Sub])).trans (f3.weaken (by decide) (by simp [Sub]))
  refine ⟨t3, ((s1.trans s2).trans s3).of_eq rfl rfl, p3, (f3.1 _ (by decide)).trans (by ev [jTail.res]; decide), ?_, v14.trans ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans c.x20)),
    ?_, ?_, v17, hm.1.frame f23.2 (by omega) (by simp), f1.trans (f23.weaken (fun _ h => h) (by simp [Sub]))⟩
  · rw [f3.1 _ (by decide), f2.1 _ (by decide)]; ev [jC.res, c.x2, bv_ofNat_add, m0]
  · rw [f3.1 _ (by decide), f2.1 _ (by decide)]; ev [jC.res, c.x2, bv_ofNat_add, m2]
  · rw [f3.1 _ (by decide), f2.1 _ (by decide)]; ev [jC.res, c.x2, bv_ofNat_add, m1]

/-- Whole chain. -/
theorem jE_run {o : Own} {cp : Nat} (hpc : s.pc = pcO 158) (c : Ctx o s) (h25 : s.getReg .x25 = BitVec.ofNat 64 cp) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 163 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 cp ∧ t.getReg .x17 = 0#64 ∧ Fr [.x1, .x14, .x15, .x16, .x17] [] s t := by
  have s1 := blk jE (by decide) hpc trivial
  have f1 : Fr [.x1, .x14, .x15, .x16, .x17] [] s (jE.res.toState s) := frR rfl rfl _
  obtain ⟨t2, s2, p2, v14, v17, f2⟩ := rc0_run (s := jE.res.toState s) (by ev [jE.res]; decide)
  exact ⟨t2, (s1.trans s2).of_eq rfl rfl, p2, (f2.1 _ (by decide)).trans (by ev [jE.res]; decide), v14.trans ((f1.1 _ (by decide)).trans c.x20),
    (f2.1 _ (by decide)).trans rfl, (f2.1 _ (by decide)).trans h25, v17, f1.trans (f2.weaken (by decide) (by simp [Sub]))⟩

/-- Store the end of chain `j` and close the loop. -/
theorem jF_run {j n : Nat} {nd : Node} (hpc : s.pc = pcO 163) (hj : j < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h22 : s.getReg .x22 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = (if j + 1 < n then pcO 120 else pcO 167) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c400 + 32 * j) nd ∧ Fr (.x27 :: callerClob) [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t := by
  have s1 := blk jF1 (by decide) hpc trivial
  have f1 : Fr [.x6, .x29] [] s (jF1.res.toState s) := frR rfl rfl _
  have h6 : (jF1.res.toState s).getReg .x6 = BitVec.ofNat 64 (j + 16) := by ev [jF1.res, h27, bv_ofNat_add]
  have h29 : (jF1.res.toState s).getReg .x29 &&& ~~~1#64 = pcO 165 := by ev [jF1.res]; decide
  obtain ⟨t2, s2, p2, N2, f2⟩ := st5c_run (s := jF1.res.toState s) (idx := j + 16) rfl (by omega) h6 h29
    ⟨(f1.1 _ (by decide)).trans h.1, (f1.1 _ (by decide)).trans h.2.1, (f1.1 _ (by decide)).trans h.2.2⟩
  have haddr : 0x5c200 + 32 * (j + 16) = 0x5c400 + 32 * j := by omega
  rw [haddr] at N2 f2
  have s3 := blk jF2 (by decide) p2 trivial
  have f3 : Fr [.x27] [] t2 (jF2.res.toState t2) := frR rfl rfl _
  have t2_27 : t2.getReg .x27 = BitVec.ofNat 64 j := (f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h27)
  have t2_22 : t2.getReg .x22 = BitVec.ofNat 64 n := (f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h22)
  refine ⟨jF2.res.toState t2, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, ?_, N2.frame f3.2 (by omega) (by simp),
    ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (Sub.refl _))).trans (f3.weaken (by decide) (by simp [Sub]))⟩
  · ev [jF2.res, t2_27, t2_22, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : j + 1 < n <;> simp [h] <;> decide
  · ev [jF2.res, t2_27, bv_ofNat_add]

/-- What one chain may write besides its end. -/
def edR (o : Own) (d : Nat) : List (Nat × Nat) := [hbR, (o.F + 120, o.F + 144), if o.act then (o.slot d, o.slot d + 24) else hbR]

/-- Chain `j` of level `d`, up to the store of its end. -/
theorem chain_one {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 120) (c : Ctx o s) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    Run s (ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) nd) (96 + 23 * cap o.r d) (cap o.r d) fun t b =>
      t.pc = pcO 163 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ Fr callerClob (if o.act ∧ j = o.sib d then edR o d else [hbR]) s t ∧
        (o.act → j = o.sib d → Nd t (o.slot d) b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, f1⟩ := jA_run ok hpc c hd hj h24 h27 hn
  have hcap := ok.cap_le hd
  have hsl := ok.sib_lt hd
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := (shape o.r ok.r).1; omega)
  have hiff : BitVec.ofNat 64 j = s.getReg .x26 ↔ o.act = true ∧ j = o.sib d := by
    rw [h26]
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  have c1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  have sbh : Sub [hbR] (cWr o) := by simp [Sub, cWr]
  by_cases hopen : o.act = true ∧ j = o.sib d
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, m0, m1, m2, f2⟩ := jB_run ok p1 c1 hd ((f1.1 _ (by decide)).trans h24) ((f1.1 _ (by decide)).trans h25) a1
    have f2' : Fr callerClob (edR o d) t1 t2 := f2.weaken (by decide) (by simp [Sub, edR])
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub, cWr])
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_pos hopen]
    unfold ftsChainSaveM
    have hds := ok.ds d
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (chainCall p2 c2.x3 (R := pcO 145) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 (by rw [if_neg hcap.2]; exact e2)) (K' := 17 + (26 + 23 * o.ds.getD d 0 + 0)) (B' := o.ds.getD d 0 + 0) fun t3 mid h3 => ?_))).mono
      (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    have hk : ∀ k, 120 ≤ k → k < 144 → t3.getMem (BitVec.ofNat 64 (o.F + k)) = t2.getMem (BitVec.ofNat 64 (o.F + k)) := fun k _ _ => mem_nat f3.2 (by omega) (by
      simp only [List.mem_singleton, forall_eq]; omega)
    obtain ⟨t4, s4, p4, ra4, a4, b4, d4, e4, g4, N4, f4⟩ := jC_run ok p3 c3 hd (by rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h24) n3
      ((hk 120 (by omega) (by omega)).trans m0) ((hk 128 (by omega) (by omega)).trans m1) ((hk 136 (by omega) (by omega)).trans m2)
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (chainCall p4 ((f4.1 _ (by decide)).trans c3.x3) (R := pcO 163) (by rw [ra4]; decide) o.pos o.r o.ow d j _ _ mid (by omega) n4 a4 b4 d4 e4
      (by rw [if_neg hcap.2]; exact g4)) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, f5⟩ := h5
    have hb : Sub [hbR] (edR o d) := by simp [Sub, edR]
    have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
    refine Run.ret ⟨p5, n5, ((((f1.weaken hid (by simp [Sub])).trans f2').trans (f3.weaken hid hb)).trans
      (f4.weaken (by decide) (by simp [Sub, edR, hopen.1]))).trans (f5.weaken hid hb), fun _ _ => ?_⟩
    exact N4.frame f5.2 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, f2⟩ := jE_run p1 c1 ((f1.1 _ (by decide)).trans h25)
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full (ok.ds d) (chainCall p2 ((f2.1 _ (by decide)).trans c1.x3) (R := pcO 163) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 (by rw [if_neg hcap.2]; exact e2))))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans h3, fun h h' => absurd ⟨h, h'⟩ hopen⟩

abbrev endR : Nat × Nat := (0x5c400, 0x5c600)

/-! ### All chains of a level -/

theorem chains_run {o : Own} (ok : o.Ok) {d : Nat} {cur : List Node} (hpc : s.pc = pcO 120) (c : Ctx o s) (hd : d < roundL o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (seqM (fun j => ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0) (2 ^ (d + 1) * (108 + 23 * cap o.r d))
      (2 ^ (d + 1) * cap o.r d) fun t as => as.length = 2 ^ (d + 1) ∧ t.pc = pcO 167 ∧ Fr (.x27 :: callerClob) (endR :: edR o d) s t ∧
        (Arr t 0x5c400 (2 ^ (d + 1)) fun j => (as.getD j 0).1) ∧ (o.act → Nd t (o.slot d) (as.getD (o.sib d) 0).2) := by
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := (shape o.r ok.r).1; omega)
  have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hsl := ok.sib_lt hd; have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
  have hsub : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  have hout : ∀ a, 0x5c200 ≤ a → a + 24 ≤ 0x5c400 → ∀ r ∈ endR :: edR o d, a + 24 ≤ r.1 ∨ r.2 ≤ a := by
    intro a _ _ r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · left; exact ‹_›
    · right; simp only; omega
    · left; simp only; omega
    · right; split <;> simp only <;> omega
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ (d + 1) then pcO 120 else pcO 167) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) (endR :: edR o d) s u ∧ (Arr u 0x5c400 i fun j => (as.getD j 0).1) ∧
    (o.act → o.sib d < i → Nd u (o.slot d) (as.getD (o.sib d) 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    refine (Run.andThen (c := 11) (chain_one ok hupc (c.frame ok hf (by decide) hsub) hd (by omega) ((hf.1 _ (by decide)).trans h24) ((hf.1 _ (by decide)).trans h25)
      ((hf.1 _ (by decide)).trans h26) hu27 ((hcur i hi).frame hf.2 (by omega) (hout _ (by omega) (by omega)))) ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := jF_run p1 (n := 2 ^ (d + 1)) (by omega) hs16 n1 ((f1.1 _ (by decide)).trans hu27)
      (by rw [f1.1 _ (by decide), hf.1 _ (by decide)]; exact h22)
    have f1' : Fr (.x27 :: callerClob) (endR :: edR o d) u t1 := f1.weaken (by decide) (by split <;> simp [Sub, edR])
    have f2' : Fr (.x27 :: callerClob) (endR :: edR o d) t1 t2 := f2.weaken (fun _ h => h) (by
      simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨endR, by simp, by simp, by simp only; omega⟩)
    refine ⟨t2, 11, le_rfl, s2, p2, q2, hf.trans (f1'.trans f2'), ?_, fun ha hs => ?_⟩
    · have harr1 : Arr t1 0x5c400 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        intro r hr
        split at hr
        · simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · right; simp
          · left; simp only; omega
          · right; split <;> simp only <;> omega
        · simp only [List.mem_singleton] at hr; subst hr; right; simp)
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c400 + 32 * i, 0x5c400 + 32 * i + 24)], o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by simp; omega
      rw [getD_push]
      rcases (show o.sib d < i ∨ i = o.sib d by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp; omega
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hsl⟩

/-! ### The parents (via `m6`) -/

bbo_block pA 175 9
bbo_block pF2 196 2

theorem pA_run {o : Own} (ok : o.Ok) {d j : Nat} (hpc : s.pc = pcO 175) (hd : d < roundL o.r) (hj : j < 8)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = rawPcO 178 ∧ t.getReg .x1 = pcO 196 ∧
      t.getReg .x5 = BitVec.ofNat 64 (0x5c400 + 64 * j) ∧
      t.getReg .x10 = BitVec.ofNat 64 (KIND_BGS_NODE * 256) ||| BitVec.ofNat 64 d <<< 28 ∧
      t.getReg .x11 = BitVec.ofNat 64 j ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  refine ⟨pA.res.toState s, blk pA (by decide) hpc trivial, by ev [pA.res]; decide, by ev [pA.res]; decide, ?_, ?_, ?_, frR rfl rfl _⟩
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega
  · ev [pA.res, h24]; rfl
  · ev [pA.res, h27]

theorem nodes_run {o : Own} (ok : o.Ok) {d : Nat} {ends : List Node} (hpc : s.pc = pcO 175) (c : Ctx o s) (hd : d < roundL o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ d)) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hends : Arr s 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0) :
    Run s (seqM (fun p => ftsNodeM o.pos o.r o.ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0) (2 ^ d * 72) (2 ^ d * 1) fun t as =>
      as.length = 2 ^ d ∧ t.pc = pcO 198 ∧ Fr (.x27 :: callerClob) [hbR, (o.F + 120, o.F + 136), (0x5c200, 0x5c400)] s t ∧ Arr t 0x5c200 (2 ^ d) fun j => as.getD j 0 := by
  have hL := (shape o.r ok.r).1
  have hs8 : 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  have hF0 := ok.F0; have hF1 := ok.F1; have hF8 := ok.F8; have hr := ok.r
  have hcw : Sub [hbR, (o.F + 120, o.F + 136), (0x5c200, 0x5c400)] (cWr o) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, by simp⟩
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], le_rfl, by simp⟩
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ d then pcO 175 else pcO 198) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) [hbR, (o.F + 120, o.F + 136), (0x5c200, 0x5c400)] s u ∧ Arr u 0x5c200 i fun j => as.getD j 0) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr⟩
    rw [if_pos hi] at hupc
    have hE : Arr u 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0 := hends.frame hf.2 (by omega) (by simp; omega)
    have c0 : Ctx o u := c.frame ok hf (by decide) hcw
    obtain ⟨t1, s1, p1, ra1, a5, a10, a11, f1⟩ := pA_run ok hupc hd (by omega) ((hf.1 _ (by decide)).trans h24) hu27
    have ha : Nd t1 (0x5c400 + 64 * i) (ends.getD (2 * i) 0) := by
      have := (hE (2 * i) (by omega)).frame f1.2 (by omega) (by simp)
      rwa [show 0x5c400 + 32 * (2 * i) = 0x5c400 + 64 * i by omega] at this
    have hb : Nd t1 (0x5c400 + 64 * i + 32) (ends.getD (2 * i + 1) 0) := by
      have := (hE (2 * i + 1) (by omega)).frame f1.2 (by omega) (by simp)
      rwa [show 0x5c400 + 32 * (2 * i + 1) = 0x5c400 + 64 * i + 32 by omega] at this
    have hm6 := m6_run (F := o.F) (r := o.r) (w := bgsWord1 o.pos 0 o.ow) (kind := KIND_BGS_NODE) (idx := i) (d := d)
      (base := 0x5c400 + 64 * i) (a := ends.getD (2 * i) 0) (b := ends.getD (2 * i + 1) 0) (R := pcO 196)
      p1 ((f1.1 _ (by decide)).trans c0.x3) ((f1.1 _ (by decide)).trans c0.x2) hF8 hF0 (by omega)
      (by decide) (by omega) (by omega) (by omega) ((f1.1 _ (by decide)).trans c0.x8) ((f1.1 _ (by decide)).trans c0.x20)
      a5 a10 a11 (by rw [ra1]; decide) (by omega) (by omega) (by omega) ha hb
    refine (Run.steps s1 le_rfl (Run.andThen (c := 2) hm6 ?_)).mono (by omega) le_rfl fun _ _ h => h
    rintro t2 nd ⟨p2, N2, f2⟩
    have f12 : Fr callerClob [hbR, (o.F + 120, o.F + 136), (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t2 :=
      (f1.weaken (fun _ h => h) (by simp [Sub])).trans f2
    have s3 := blk pF2 (by decide) p2 trivial
    have f3 : Fr [.x27] [] t2 (pF2.res.toState t2) := frR rfl rfl _
    have t2_27 : t2.getReg .x27 = BitVec.ofNat 64 i := (f12.1 _ (by decide)).trans hu27
    have t2_22 : t2.getReg .x22 = BitVec.ofNat 64 (2 ^ d) := (f12.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h22)
    have f13 : Fr (.x27 :: callerClob) [hbR, (o.F + 120, o.F + 136), (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u (pF2.res.toState t2) :=
      (f12.weaken (by decide) (Sub.refl _)).trans (f3.weaken (by decide) (by simp [Sub]))
    refine ⟨pF2.res.toState t2, 2, le_rfl, s3, ?_, ?_, hf.trans (f13.weaken (fun _ h => h) ?_), ?_⟩
    · ev [pF2.res, t2_27, t2_22, bv_ofNat_add, ult_nat (show i + 1 < 2 ^ 64 by omega) (show 2 ^ d < 2 ^ 64 by omega), decide_eq_true_eq]
      by_cases h : i + 1 < 2 ^ d <;> simp [h] <;> decide
    · ev [pF2.res, t2_27, bv_ofNat_add]
    · simp [Sub]; omega
    · exact harr.push (f := id) hl (by omega) (N2.frame f3.2 (by omega) (by simp)) f13.2 (by simp; omega)
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩

bbo_block glA 87 6
bbo_block glC2 106 2

theorem glA_run {bc x src : Nat} (hpc : s.pc = pcO 87) (hx : x < 16)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h23 : s.getReg .x23 = BitVec.ofNat 64 bc) (h24 : s.getReg .x24 = BitVec.ofNat 64 x)
    (hs : src + 64 * (bc + x) + 64 ≤ 0x1000000) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = rawPcO 178 ∧ t.getReg .x1 = pcO 106 ∧
      t.getReg .x5 = BitVec.ofNat 64 (src + 64 * (bc + x)) ∧
      t.getReg .x10 = BitVec.ofNat 64 (KIND_BGS_LEAF * 256) ||| BitVec.ofNat 64 0 <<< 28 ∧
      t.getReg .x11 = BitVec.ofNat 64 x ∧ Fr callerClob [] s t := by
  refine ⟨glA.res.toState s, blk glA (by decide) hpc trivial, by ev [glA.res]; decide, by ev [glA.res]; decide, ?_, rfl, ?_, frR rfl rfl _⟩
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]; congr 1; omega
  · ev [glA.res, h24]

abbrev curR : Nat × Nat := (0x5c200, 0x5c400)

theorem gl_loop {F r ow L pos src bc : Nat} {tops : List (Node × Node)} (hpc : s.pc = pcO 87) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hF0 : 0x200000 ≤ F) (hF1 : F + 144 ≤ 0x1000000)
    (h3 : s.getReg .x3 = 0x1000#64) (hr : r < 14) (hL : L ≤ 4)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc) (h24 : s.getReg .x24 = BitVec.ofNat 64 0) (h25 : s.getReg .x25 = BitVec.ofNat 64 (2 ^ L))
    (hs8 : src % 8 = 0) (hs : src + 64 * (bc + 16) ≤ F) (hlo : 0x5c400 ≤ src) (hch : ∀ x < 2 ^ L, child r ow x = bc + x)
    (ht : ∀ x < 2 ^ L, Nd s (src + 64 * (bc + x)) (tops.getD (bc + x) 0).1 ∧ Nd s (src + 64 * (bc + x) + 32) (tops.getD (bc + x) 0).2) :
    Run s (seqM (fun x => do
        let t := tops.getD (child r ow x) 0
        let ans ← hQuery (wireBgsMerge pos r ow x t.1 t.2)
        pure (chainNodeOf ans, (0 : Node))) (2 ^ L) 0) (2 ^ L * 70) (2 ^ L * 1)
      fun t as => as.length = 2 ^ L ∧ t.pc = pcO 108 ∧ Fr (.x24 :: callerClob) [hbR, (F + 120, F + 136), curR] s t ∧ Arr t 0x5c200 (2 ^ L) fun j => (as.getD j 0).1 := by
  have hL16 : 2 ^ L ≤ 16 := Nat.pow_le_pow_right (by decide) hL
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ L then pcO 87 else pcO 108) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧
    Fr (.x24 :: callerClob) [hbR, (F + 120, F + 136), curR] s u ∧ Arr u 0x5c200 i fun j => (as.getD j 0).1) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr⟩
    rw [if_pos hi] at hupc
    have hm : MemEqOutside [hbR, (F + 120, F + 136), curR] s u := hf.2
    have hfr : ∀ a, 0x5c400 ≤ a → a + 24 ≤ F → ∀ r ∈ [hbR, (F + 120, F + 136), curR], a + 24 ≤ r.1 ∨ r.2 ≤ a := by
      intro a ha1 ha2 r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl
      · right; simp only; omega
      · left; simp only; omega
      · right; simp only; omega
    obtain ⟨t1, s1, p1, ra1, a5, a10, a11, f1⟩ := glA_run hupc (by omega) ((hf.1 _ (by decide)).trans h18)
      ((hf.1 _ (by decide)).trans h23) hu24 (by omega)
    have ha := ((ht i hi).1.frame hm (by omega) (hfr _ (by omega) (by omega))).frame f1.2 (by omega) (by simp)
    have hb := ((ht i hi).2.frame hm (by omega) (hfr _ (by omega) (by omega))).frame f1.2 (by omega) (by simp)
    simp only [hch i hi]
    have hm6 := m6_run (F := F) (r := r) (w := bgsWord1 pos 0 ow) (kind := KIND_BGS_LEAF) (idx := i) (d := 0)
      (base := src + 64 * (bc + i)) (a := (tops.getD (bc + i) 0).1) (b := (tops.getD (bc + i) 0).2) (R := pcO 106)
      p1 ((f1.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h3)) ((f1.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h2))
      hF8 hF0 hF1 (by decide) (by omega) (by omega) (by decide)
      ((f1.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h8)) ((f1.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h20))
      a5 a10 a11 (by rw [ra1]; decide) (by omega) (by omega) (by omega) ha hb
    have hq : (do let ans ← hQuery (wireBgsMerge pos r ow i (tops.getD (bc + i) 0).1 (tops.getD (bc + i) 0).2); pure (chainNodeOf ans, (0 : Node))) =
        ((do let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_LEAF r (bgsWord1 pos 0 ow) i 0 0 [(tops.getD (bc + i) 0).1, (tops.getD (bc + i) 0).2]); pure (chainNodeOf ans)) >>= fun nd => pure (nd, (0 : Node))) := by
      simp [wireBgsMerge]
    rw [hq]
    refine (Run.steps s1 le_rfl (Run.bind hm6 (K' := 2 + 0) (B' := 0) fun t2 nd ⟨p2, N2, f2⟩ => ?_)).mono (by omega) le_rfl fun _ _ h => h
    have f12 : Fr callerClob [hbR, (F + 120, F + 136), (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t2 :=
      (f1.weaken (fun _ h => h) (by simp [Sub])).trans f2
    have s3 : Steps signImage t2 2 2 (glC2.res.toState t2) := (blk glC2 (by decide) p2 trivial).of_eq rfl rfl
    have f3 : Fr [.x24] [] t2 (glC2.res.toState t2) := frR rfl rfl _
    have t2_24 : t2.getReg .x24 = BitVec.ofNat 64 i := (f12.1 _ (by decide)).trans hu24
    have t2_25 : t2.getReg .x25 = BitVec.ofNat 64 (2 ^ L) := (f12.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h25)
    have f13 : Fr (.x24 :: callerClob) [hbR, (F + 120, F + 136), (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u (glC2.res.toState t2) :=
      (f12.weaken (by decide) (Sub.refl _)).trans (f3.weaken (by decide) (by simp [Sub]))
    refine Run.steps s3 le_rfl (Run.ret ⟨?_, ?_, hf.trans (f13.weaken (fun _ h => h) ?_), ?_⟩)
    · ev [glC2.res, t2_24, t2_25, bv_ofNat_add, ult_nat (show i + 1 < 2 ^ 64 by omega) (show 2 ^ L < 2 ^ 64 by omega), decide_eq_true_eq]
      by_cases h : i + 1 < 2 ^ L <;> simp [h] <;> decide
    · ev [glC2.res, t2_24, bv_ofNat_add]
    · simp [Sub, curR]; omega
    · exact harr.push hl (by omega) (N2.frame f3.2 (by omega) (by simp)) f13.2 (by simp; omega)
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
