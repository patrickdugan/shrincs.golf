import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.SearchUP

/-!
# Search of trees 0 to 2: the offers of the first phase (`u1_offers`, `u_offer`, `u_word`, `u_hit`)

* `offM`: `offP` (`SearchUP.lean`) on chosen nodes instead of indices. An accepted pair comes with the answer of its message call, because the program keeps the digits of that word.
* `tryM_offP`: `tryM` with the waiting pairs `ps` is `offP` on `ps`, then `tryM` with no pair waiting. An equation of computations: same result, same calls, same order.
* `OneSpec`: one offer. `U1Spec`: all partners of a new entry, from `ms_go` back to `m1_look` (word 48), to the twin check (word 69), or to `u_fail`.

Own cycles: 66 for each new entry, 58 for each offer, and `cWd` more for an answer that decodes (at most 14 in a search).
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-- `inl (some (p, a))`: `p` is accepted, with answer `a`. `inl none`: the search has failed. `inr (n, j)`: go on. -/
abbrev Off (α : Type) : Type := Option (α × BitVec 256) ⊕ (Nat × Nat)

def offM (c : Ctx) (A : Judge) (k : Nat) : List (VT × VT) → Nat → Nat → OracleComp HashSpec (Off (VT × VT))
  | [], n, j => pure (.inr (n, j))
  | p :: ps, n, j => do
    let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
    if A a then pure (.inl (some (p, a))) else if A.stop j a || n == 1 then pure (.inl none) else offM c A k ps (n - 1) (A.left j a)

variable {c : Ctx} {A : Judge} {rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))} {b : Nat} {tl tr : Tr} {k : Nat}

theorem PSt.pick_val (st : PSt) (j : Nat) : (st.pick j).val = st.at' j := by cases st <;> rfl

/-- With a pair that waits, nothing is read. -/
theorem fillM_wait {nl nr : St → OracleComp HashSpec (Option VT × St)} {H : Half} (h : H.q ≠ []) (fuel : Nat) : fillM b nl nr fuel H = pure (true, H) := by
  have e : H.q.isEmpty = false := by simpa using h
  cases fuel <;> simp [fillM, e]

/-- `tryM` with pairs that wait. -/
theorem tryM_off (H : Half) : ∀ (q : List (VT × VT)) (n j : Nat), 1 ≤ n →
    tryM c A rest b tl tr k n j { H with q := q } = (offM c A k q n j >>= fun
      | .inl o => pure (o.map Prod.fst)
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] })
  | [], n, j, _ => by simp [offM]
  | p :: q, n + 1, j, _ => by
    simp only [tryM, offM]
    rw [fillM_wait (by simp), pure_bind, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : A.stop j a = true
      · simp [h1, h2]
      · cases n with
        | zero => simp [h1, h2, tryM]
        | succ n => simp only [h1, h2]; simpa using tryM_off H q (n + 1) (A.left j a) (by omega)

/-- Indices for chosen nodes. -/
theorem offM_offP (l r : PSt) : ∀ (ps : List (Nat × Nat)) (n j : Nat),
    offM c A k (ps.map fun p => (l.pick p.1, r.pick p.2)) n j = (offP c A k l r ps n j >>= fun
      | .inl o => pure (.inl (o.map fun x => ((l.pick x.1.1, r.pick x.1.2), x.2)))
      | .inr y => pure (.inr y))
  | [], n, j => by simp [offM, offP]
  | p :: ps, n, j => by
    simp only [List.map_cons, offM, offP, PSt.pick_val, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : (A.stop j a || n == 1) = true
      · simp only [h1, h2]; simp
      · simp only [h1, h2]; simpa using offM_offP l r ps (n - 1) (A.left j a)

/-- **The offers of the program are those of `tryM`**: same result, same calls in the same order. -/
theorem tryM_offP (H : Half) (l r : PSt) (ps : List (Nat × Nat)) (n j : Nat) (hn : 1 ≤ n) (hq : H.q = ps.map fun p => (l.pick p.1, r.pick p.2)) :
    tryM c A rest b tl tr k n j H = (offP c A k l r ps n j >>= fun
      | .inl o => pure (o.map fun x => (l.pick x.1.1, r.pick x.1.2))
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] }) := by
  have e : H = { H with q := ps.map fun p => (l.pick p.1, r.pick p.2) } := by rw [← hq]
  rw [e, tryM_off H _ n j hn, offM_offP, bind_assoc]
  refine bind_congr fun y => ?_
  rcases y with (_ | x) | y <;> simp

/-! ### One answer -/

/-- The three cases of an answer, as the program sees them. -/
theorem accU_none {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} (h : decodeHWotsTarget y cr a = none) (j : Nat) :
    Scheme.accU ok y cr a = false ∧ (Scheme.accU ok y cr).stop j a = false ∧ (Scheme.accU ok y cr).left j a = j := by
  simp [Scheme.accU, Judge.stop, Judge.left, h]
theorem accU_some {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget y cr a = some ds) (j : Nat) :
    Scheme.accU ok y cr a = ok ds ∧ (ok ds = false → (Scheme.accU ok y cr).stop j a = (j == 0) ∧ (Scheme.accU ok y cr).left j a = j - 1) := by
  refine ⟨by simp [Scheme.accU, h], fun e => ?_⟩
  simp [Scheme.accU, Judge.stop, Judge.left, h, e]

end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z

set_option maxRecDepth 8000

def Amt (image : Image) (s : MachineState) {α : Type} (i : OracleComp HashSpec α) (K : Nat) (Q : MachineState → α → Nat → Nat → Prop) : Prop :=
  SimRun image s i K fun t a c => ∃ k ≤ K, c.steps ≤ k ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + k ∧ Q t a k c.blocks

theorem Amt.mono {image : Image} {α : Type} {s : MachineState} {i : OracleComp HashSpec α} {K K' : Nat} {Q Q' : MachineState → α → Nat → Nat → Prop} (h : Amt image s i K Q) (hK : K ≤ K')
    (hQ : ∀ t a k n, k ≤ K → Q t a k n → Q' t a k n) : Amt image s i K' Q' :=
  SimRun.conseq h hK fun t a _ ⟨k, h0, h1, h2, h3⟩ _ => ⟨k, h0.trans hK, h1, h2, hQ t a k _ h0 h3⟩

theorem Amt.pure {image : Image} {α : Type} {s : MachineState} {a : α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} (h : Q s a 0 0) : Amt image s (pure a) K Q :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq (Nat.zero_le K) fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨0, Nat.zero_le _, le_rfl, by simp, h⟩

theorem Amt.steps {image : Image} {α : Type} {s t : MachineState} {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} (hs : Steps image s n cyc t) (h1 : n ≤ k1)
    (h2 : cyc ≤ k1) (h : Amt image t i K fun u a k m => Q u a (k1 + k) m) : Amt image s i (k1 + K) Q :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨k, h3, h4, h5, hq⟩, _, hc⟩ _ => by
    subst hc; exact ⟨k1 + k, by omega, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega, by simpa [ExecCost.add] using hq⟩

theorem Amt.bind {image : Image} {α β : Type} {s : MachineState} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K M : Nat} {P : MachineState → α → Nat → Nat → Prop}
    {Q : MachineState → β → Nat → Nat → Prop} (h : Amt image s i K P) (hK : K ≤ M)
    (h' : ∀ t a k m, k ≤ K → P t a k m → Amt image t (j a) (M - k) fun u b k' m' => Q u b (k + k') (m + m')) : Amt image s (i >>= j) M Q := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h fuel (hK.trans hfuel) (fun a => j a >>= cont) R
  rintro t a c₁ ⟨⟨k, k0, k1, k2, hp⟩, o₁⟩ hst₁
  apply h' t a k _ k0 hp (fuel - c₁.steps) (by omega) cont
    (fun e b tb tc => R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tb) (c₁.calls + tc))
  rintro u b c₂ ⟨⟨k', l0, l1, l2, hq⟩, o₂⟩ hst₂
  have hc := hcont u b (c₁.add c₂) ⟨⟨k + k', by omega, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, Nat.mul_add]; omega, hq⟩, o₁.bind o₂⟩
    (by simp only [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g x y hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

theorem Amt.run {image : Image} {α : Type} {s : MachineState} {i : OracleComp HashSpec α} {K B : Nat} {Q : MachineState → α → Nat → Nat → Prop} (h : Amt image s i K Q) (hB : ∀ t a k m, Q t a k m → m ≤ B) :
    SimRun image s i K fun t a c => (∃ k m, k ≤ K ∧ Q t a k m) ∧ S2795.Machine.Specs.Cost c K B :=
  SimRun.conseq h le_rfl fun t a c ⟨k, h0, _, h2, h3⟩ _ => ⟨⟨k, _, h0, h3⟩, by omega, hB _ _ _ _ h3⟩

theorem Amt.inv {image : Image} {α : Type} {s : MachineState} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : Amt image s i K Q) (hP : PathInv P i) :
    Amt image s i K fun t a k m => Q t a k m ∧ P a :=
  (SimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, p⟩ _ => ⟨k, h0, h1, h2, h3, p⟩

theorem ok_to_av4 {a : Word} (h : accessValid a 8 = true) : accessValid a 4 = true := by
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  omega

theorem ok_to_av2_add {a : Word} (h : accessValid a 8 = true) {d : Nat} (hd : d = 2 ∨ d = 4 ∨ d = 6) :
    accessValid (a + BitVec.ofNat 64 d) 2 = true := by
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha : (a + BitVec.ofNat 64 d).toNat = a.toNat + d := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [ha]; omega

theorem ofSrAmt {image : Image} {α : Type} {s : MachineState} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop}
    (h : Sr.Amt image s i K Q) : Amt image s i K Q := h.toSimRun

/-! ### Memory -/

abbrev UB : Nat := 0x4900
/-- Word `k` (a byte offset) of the block. -/
abbrev ub (s : MachineState) (k : Nat) : Word := s.getMem (BitVec.ofNat 64 (UB + k))

/-- The leaf above the tree: its layer, tree and leaf number, the carry, and the address of its metadata row. -/
structure Up where
  y : Nat
  tree : Nat
  lf : Nat
  cr : Nat
  m : Nat

structure UpOK (U : Up) : Prop where
  y : 0 ≤ U.y ∧ U.y < 4
  lf : U.lf < 4096
  cr : U.cr < 2 ^ 64
  m : U.m % 8 = 0 ∧ U.m + 128 ≤ 2 ^ 24

/-- What no offer changes: the fixed words of the message block, carry and metadata, and what `unrank_wots` reads. -/
structure UFix (U : Up) (s : MachineState) : Prop where
  hd : ub s 0 = BitVec.ofNat 64 (TAG_H_WOTS + U.y * 2 ^ 8 + U.lf * 2 ^ 12)
  tree : ub s 8 = BitVec.ofNat 64 U.tree
  z6 : ub s 48 = 0#64
  z7 : ub s 56 = 0#64
  cr : ub s 96 = BitVec.ofNat 64 U.cr
  m : ub s 104 = BitVec.ofNat 64 U.m
  mt : MetaAt s (BitVec.ofNat 64 U.m) U.y
  dp : DpInMem s (dpA U.y) (htW U.y) (htV U.y)

/-- Constants of the offers, set by `u_const`. `pt`: place of the partner's value, `UB + 16` or `UB + 32`. -/
structure OC (U : Up) (pt : Nat) (s : MachineState) : Prop where
  t0 : s.getReg .x5 = 0#64
  a0 : s.getReg .x10 = BitVec.ofNat 64 UB
  a1 : s.getReg .x11 = 64#64
  a2 : s.getReg .x12 = BitVec.ofNat 64 (UB + 64)
  a3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX U.y % 2 ^ 64)
  a4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX U.y / 2 ^ 64)
  a5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM U.y)
  a6 : s.getReg .x16 = BitVec.ofNat 64 pt
  a7 : s.getReg .x17 = BitVec.ofNat 64 U.cr
  s1 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)
  s7 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y)
  s11 : s.getReg .x27 = BitVec.ofNat 64 UB

/-- The message call of the pair: `v` in the fixed place, `w` in the partner's place. -/
def msgQ (U : Up) (pt : Nat) (v w : Node) : Query := if pt = UB + 32 then wireHWots U.y U.tree U.lf 0 v w else wireHWots U.y U.tree U.lf 0 w v
/-- The place that the partner does not use. -/
def fixA (pt : Nat) : Nat := if pt = UB + 32 then UB + 16 else UB + 32

/-- Registers of an offer. Kept: s0, s2 to s9, s11 and sp, gp, tp; also s1 and s7 (same values again). -/
def offClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x28, .x29, .x30, .x31]
/-- Memory of an offer: partner's value, answer, refused words left, digits, frame word 136, stack of `unrank_wots`. -/
def offR (F pt : Nat) : List (Nat × Nat) := [(pt, pt + 16), (UB + 64, UB + 96), (UB + 120, UB + 128), (0x1260, 0x1310), (F - 48, F), (F + 136, F + 144)]

/-- Extra own cycles of an answer that decodes: the word and the test, then `u_const` if it is refused. -/
abbrev cW1 : Nat := 13800
/-- The same with `u_hit`. -/
abbrev cWd : Nat := 13900

/-! ### Statements -/

/-- **One offer**: `u_offer` at `uo`, return address in `ra`, partner's value `w` at `s5`. -/
def OneSpec (image : Image) (uo hit fail : Word) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt e n j : Nat) (v w : Node), s.pc = uo → UpOK U → UFix U s → OC U pt s → (pt = UB + 16 ∨ pt = UB + 32) → ub s 136 = BitVec.ofNat 64 pt →
    s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → MS_TAB_END + 48 ≤ F → F + 144 ≤ U.m → s.getReg .x1 &&& ~~~1#64 = s.getReg .x1 →
    s.getReg .x21 = BitVec.ofNat 64 e → e % 8 = 0 → 0x110000 ≤ e → e + 24 ≤ MS_TAB_END → Val s e w → Val s (fixA pt) v →
    s.getReg .x26 = BitVec.ofNat 64 (n + 1) → n < 2 ^ 32 → ub s 120 = BitVec.ofNat 64 j → j < 2 ^ 32 → s.getReg .x3 = 0x1000#64 →
    Amt image s (hQuery (msgQ U pt v w)) (48 + cW1) fun t a κ m => m = 1 ∧ RegsPreserved offClob s t ∧ MemEqOutside (offR F pt) s t ∧
      match decodeHWotsTarget U.y U.cr a with
      | none => κ ≤ 48 ∧ t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 j
      | some ds => if skipOK U.y ds = true then t.pc = hit ∧ WDigs t ds (htL U.y) ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Val t pt w
        else if j = 0 then t.pc = fail
        else t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 (j - 1)

/-- Memory of all offers for one new entry: the block, digits, the waiting pair of the root, the two indices in the heap, frame word 136, stack of `unrank_wots`. -/
def u1R (T : Tab) : List (Nat × Nat) :=
  [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 112, UB + 152), (0x1260, 0x1310), (Tab.sa 1 + 24, Tab.sa 1 + 32), (T.hp + 88, T.hp + 96), (T.hp + 120, T.hp + 128), (T.F - 48, T.F), (T.F + 136, T.F + 144)]

/-- The search between two rounds: `n` offers and `j` refused words left, first phase. -/
structure UAt (T : Tab) (U : Up) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  n : ub s 112 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  w : ub s 144 = 0#64
  tb : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb

/-- What the offers need of the table besides `TabOK`: words 1 and 2 of row 0 are s5 and s7 of `ms_search`, read again after the offers. -/
structure TabU (T : Tab) : Prop where
  r1 : T.w 0 1 = BitVec.ofNat 64 T.R
  r2 : T.w 0 2 = if T.few then 7#64 else 0#64

/-- **All partners of a new entry**: `u1_offers` at `u1`, at the root with `h.q ≠ []`. -/
def U1Spec (image : Image) (b u1 fail : Word) : Prop :=
  ∀ (s : MachineState) (T : Tab) (U : Up) (c : Ctx) (β N k n j : Nat) (tl tr : Tr) (h : HalfP), s.pc = u1 → TabOK T → TabU T → Fits T c (.join β N tl tr) 1 k 0 → UpOK U →
    MS_TAB_END + 48 ≤ T.F → T.F + 144 ≤ U.m → T.F + 144 ≤ T.tb → 0x5000 ≤ T.hp → (∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) →
    Env T s → AtJ T s 1 0 → HalfOK T β N tl tr 1 0 [] h s → h.q ≠ [] → UAt T U n j s → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
    Amt image s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j) (69 + 58 * h.q.length + cWd * (j + 1)) fun t r κ m =>
      RegsPreserved allClob s t ∧ MemEqOutside (u1R T) s t ∧ t.getReg .x2 = BitVec.ofNat 64 T.F ∧ m ≤ n ∧
      match r with
      | .inr (n', j') => t.pc = ad b 48 ∧ Env T t ∧ AtJ T t 1 0 ∧ HalfOK T β N tl tr 1 0 [] { h with q := [] } t ∧ UAt T U n' j' t ∧ 1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧
          κ ≤ 69 + 58 * m + cWd * (j - j')
      | .inl none => t.pc = fail ∧ κ ≤ 69 + 58 * m + cWd * (j + 1)
      | .inl (some (p, a)) => t.pc = ad b 69 ∧ Env T t ∧ p ∈ h.q ∧ LazyAt T t (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) ∧ ub t 144 = 1#64 ∧
          t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
          t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
          (∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)) ∧ κ ≤ 69 + 58 * m + cWd * (j + 1)

/-! ### Second phase -/

/-- The message block still holds the call of the pair `v`, `w`. -/
structure MsgAt (U : Up) (v w : Node) (s : MachineState) : Prop where
  hd : ub s 0 = BitVec.ofNat 64 (TAG_H_WOTS + U.y * 2 ^ 8 + U.lf * 2 ^ 12)
  tree : ub s 8 = BitVec.ofNat 64 U.tree
  l : Val s (UB + 16) v
  r : Val s (UB + 32) w
  z6 : ub s 48 = 0#64
  z7 : ub s 56 = 0#64

/-- What `batchP` leaves at nodes 2 and 3 (part of `Two` in SrTopMain): entries, the usable chain `ul` of node 2, the usable buckets of node 3. `l`, `r`: both states; `st`: half-steps of the root. -/
structure TwoAt (T : Tab) (β st : Nat) (l r : PSt) (ul ur : List Nat) (s : MachineState) : Prop where
  bt : T.bt 2 = β ∧ T.bt 3 = β
  half : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st
  st : st < 2 ^ 17
  entL : EntsAt s (T.eb 2) l.es
  roomL : l.es.length ≤ T.room 2
  entR : EntsAt s (T.eb 3) r.es
  roomR : r.es.length ≤ T.room 3
  ulL : ∀ x ∈ ul, x < l.es.length
  urL : ∀ x ∈ ur, x < r.es.length
  hdU : s.getMem (BitVec.ofNat 64 (T.ub 2)) = BitVec.ofNat 64 (hd1 ul + 2 ^ 32 * hd1 ul.reverse)
  chU : Chain 48 s (T.eb 2) ul
  bkU : Bkts 48 s (T.ub 3) (T.eb 3) (T.bt 3) r.es ur

/-- Memory of the second phase of the offers. -/
def u2R (T : Tab) : List (Nat × Nat) :=
  [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 120, UB + 184), (0x1260, 0x1310), (T.hp + 88, T.hp + 96), (T.hp + 120, T.hp + 128), (T.F - 48, T.F), (T.F + 136, T.F + 144)]

/-- Own cycles: start, `u_hit`, 30 for each usable left entry, 12 for each pair that the first phase has offered; then 62 for each offer, and the answers that decode. -/
def u2C (β st : Nat) (l r : PSt) (ul ur : List Nat) (j : Nat) : Nat := 160 + 31 * ul.length + 12 * ((pairsP β l r ul ur).filter fun p => !newI st p).length + cW1 * (j + 1)

/-- **Second phase**: `u2_root` at `u2`, with `W = 3`. The call `offP` is the one in `restUP`. An accepted pair ends at `ms_pick` (word 82), after `uh_second`. It needs the image that saves s2 before
`ld s2,0(t0)`. -/
def U2Spec (image : Image) (b u2 fail : Word) : Prop :=
  ∀ (s : MachineState) (T : Tab) (U : Up) (c : Ctx) (β N k n j st : Nat) (tl tr : Tr) (l r : PSt) (ul ur : List Nat), s.pc = u2 → TabOK T → TabU T → Fits T c (.join β N tl tr) 1 k 0 → UpOK U →
    4 ≤ T.tip0 → MS_TAB_END + 48 ≤ T.F → T.F + 144 ≤ U.m → T.F + 144 ≤ T.tb → 0x5000 ≤ T.hp → (∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) →
    Env T s → AtN T s 1 → TwoAt T β st l r ul ur s → UFix U s → ub s 112 = BitVec.ofNat 64 n → ub s 120 = BitVec.ofNat 64 j → ub s 144 = 3#64 →
    s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
    Amt image s (offP c (accU (skipOK U.y) U.y U.cr) k l r ((pairsP β l r ul ur).filter (newI st)) n j) (u2C β st l r ul ur j + 62 * n) fun t y κ m =>
      RegsPreserved allClob s t ∧ MemEqOutside (u2R T) s t ∧ t.getReg .x2 = BitVec.ofNat 64 T.F ∧ m ≤ n ∧ κ ≤ u2C β st l r ul ur j + 62 * m ∧
      match y with
      | .inl (some (p, a)) => t.pc = ad b 82 ∧ Env T t ∧ p ∈ (pairsP β l r ul ur).filter (newI st) ∧ ub t 144 = 1#64 ∧ MsgAt U (l.at' p.1) (r.at' p.2) t ∧
          t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
          t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
          ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)
      | _ => t.pc = fail

/-! ### Loop invariant -/

/-- At `uo_loop`: the pairs `q` are left, `n` offers and `j` refused words. `ps`: partners (`Chain 32` of node `3 - x`, as in `WaitAt`), `e`: the fixed entry, `x = 0`: it is a left one. -/
structure LoopU (T : Tab) (U : Up) (h : HalfP) (e : Nat) (ps : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U (if h.s % 2 = 1 then UB + 32 else UB + 16) s
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s8 : s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1)
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 (T.eb (2 + h.s % 2))
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ps)
  ch : Chain 32 s (T.eb (2 + h.s % 2)) ps
  fx : Val s (if h.s % 2 = 1 then UB + 16 else UB + 32) ((if h.s % 2 = 1 then h.l else h.r).at' e)
  i : ub s 128 = BitVec.ofNat 64 e
  pt : ub s 136 = BitVec.ofNat 64 (if h.s % 2 = 1 then UB + 32 else UB + 16)
  n1 : 1 ≤ n
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  w : ub s 144 = 0#64

/-- The pair of the fixed entry `e` and the partner `x`, as `WaitAt` has it. -/
def prU (st e x : Nat) : Nat × Nat := if st % 2 = 1 then (e, x) else (x, e)

/-- The query of an offer in the program is that of `offP`. -/
theorem msgQ_ask {U : Up} {c : Ctx} {k : Nat} (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) (h : HalfP) (e x : Nat) :
    msgQ U (if h.s % 2 = 1 then UB + 32 else UB + 16) ((if h.s % 2 = 1 then h.l else h.r).at' e) ((if h.s % 2 = 1 then h.r else h.l).at' x) =
      c.ask k 0 0 (h.l.at' (prU h.s e x).1) (h.r.at' (prU h.s e x).2) := by
  unfold msgQ prU
  by_cases h1 : h.s % 2 = 1
  · simp [h1, hc]
  · simp [h1, hc]

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
