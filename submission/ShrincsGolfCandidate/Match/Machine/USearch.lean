import ShrincsGolfCandidate.Match.Machine.UJoin
import ShrincsGolfCandidate.Match.Machine.UPhase2
import ShrincsGolfCandidate.Match.Machine.SrTopEnd

/-!
# 2,762: `ms_search` for trees 0 to 2 is `fullUP` (`USearch.lean`)

* `chkS`: the twin check. `restS`: `restUP`, from word 116 with state 0. `tryS`: `tryP`, from word 48.
* **`msU_of`**: `MsUSpec` from `U2Spec`.
* Own cycles besides those of `SrSum`: 85 for a round of the first phase, at most 70 for an offer, also if the second phase skips it later (`old_le`: it skips no more pairs than were offered).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top

set_option maxRecDepth 8000

/-- The program in the sign image. -/
local notation "bS" => SG_B_ms_search

/-! ### Memory -/

/-- All that the search writes after its entry. -/
abbrev RU (T : Tab) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (UB, UB + 0xb8), (T.hp + 64, T.hp + 64 * T.tip0), (0x110000, srTabHi), (T.F - 48, T.F), (T.F + 112, T.F + 144)]

theorem Amt.go {image : Image} {α : Type} {s t : MachineState} {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Prop} (hs : Steps image s n cyc t) (h1 : n ≤ k1) (h2 : cyc ≤ k1)
    (h3 : k1 ≤ K) (h : Amt image t i (K - k1) fun u a _ m => Q u a m) : Amt image s i K fun u a _ m => Q u a m :=
  (Amt.steps hs h1 h2 h).mono (by omega) fun _ _ _ _ _ h => h

variable {T : Tab} {U : Up} {c : Ctx} {β N k : Nat} {tl tr : Tr}

/-- The exit of `ms_search` in sign. -/
theorem leaveU : Leave signImage SG_B_ms_search 17 := leave_sg

/-- One call of the search. -/
structure GJ (T : Tab) (U : Up) (c : Ctx) (β N k : Nat) (tl tr : Tr) : Prop where
  g : GU T U
  lim : Lim T
  h4 : 4 ≤ T.tip0
  f : Fits T c (.join β N tl tr) 1 k 0
  ask : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w
  fl : T.w 0 3 = 1#64

theorem wr_RU {s t : MachineState} (h : MemEqOutside (Wr T) s t) : MemEqOutside (RU T) s t := fun a ha => h a fun r hr => ha r (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
theorem mv_RU {s t : MachineState} (h : MemEqOutside [(UB + 144, UB + 152)] s t) : MemEqOutside (RU T) s t := out_sub h (by simp)
theorem pk_RU {s t : MachineState} (h : MemEqOutside (pkW T) s t) : MemEqOutside (RU T) s t := out_sub h (by simp)
theorem u1_RU (J : GJ T U c β N k tl tr) {s t : MachineState} (h : MemEqOutside (u1R T) s t) : MemEqOutside (RU T) s t := out_sub h (by
  have h4 := J.h4; have hE : 0x200000 ≤ srTabHi := J.g.nums.2.2.2.2.1
  have hs : Tab.sa 1 = 0x110020 := rfl
  simp only [u1R, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_implies, implies_true, and_true, false_and, exists_false, or_false]; omega)
theorem u2_RU (J : GJ T U c β N k tl tr) {s t : MachineState} (h : MemEqOutside (u2R T) s t) : MemEqOutside (RU T) s t := out_sub h (by
  have h4 := J.h4
  simp only [u2R, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_implies, implies_true, and_true, false_and, exists_false, or_false]; omega)

/-- `UFix` needs only these words. -/
theorem fixK (J : GJ T U c β N k tl tr) {s t : MachineState} (h : ∀ n, (UB ≤ n ∧ n < UB + 112 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) → gm t n = gm s n) (fx : UFix U s) : UFix U t := by
  have h1 := J.g.nums; have h2 := J.g.F2; have hy := J.g.up.y
  refine ⟨(h _ (by omega)).trans fx.hd, (h _ (by omega)).trans fx.tree, (h _ (by omega)).trans fx.z6, (h _ (by omega)).trans fx.z7, (h _ (by omega)).trans fx.cr, (h _ (by omega)).trans fx.m, ?_, ?_⟩
  · intro i hi; rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact h _ (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact h _ (by omega)

/-- What the search machine does not write. -/
theorem wr_keep (J : GJ T U c β N k tl tr) {s t : MachineState} (h : MemEqOutside (Wr T) s t) (n : Nat) (hn : 0x1060 ≤ n ∧ n < 0x110000 ∨ T.F ≤ n ∧ n < T.F + 112 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) : gm t n = gm s n := by
  have hF := J.g.ok.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact out_at h (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
theorem mv_keep {s t : MachineState} (h : MemEqOutside [(UB + 144, UB + 152)] s t) (n : Nat) (hn : n < UB + 144 ∨ UB + 152 ≤ n ∧ n < 2 ^ 24) : gm t n = gm s n := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hB : UB = 0x4900 := rfl
  exact out_at h (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)

theorem Mv.env (J : GJ T U c β N k tl tr) {p : Nat} {s t : MachineState} (m : Mv p s t) (E : Env T s) : Env T t := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h3 := J.g.F; have h4 := J.g.tb
  have hB : UB = 0x4900 := rfl
  refine Env.out E J.g.ok (fun q hq => m.regs q (by revert q; decide)) m.mem ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] <;> omega

theorem Mv.all {p : Nat} {s t : MachineState} (m : Mv p s t) : RegsPreserved allClob s t := m.regs.mono (by decide)

theorem digs_keep {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {y : Nat} (hy : y < 4) (h : MemEqOutside rs s t) (hd : ∀ r ∈ rs, r.2 ≤ 0x1260 ∨ 0x1310 ≤ r.1) (w : WDigs s ds (htL y)) : WDigs t ds (htL y) := fun i hi => by
  have hL : ∀ y < 4, htL y ≤ 22 := by decide
  have := hL y hy
  refine (h _ fun r hr => ?_).trans (w i hi)
  have e : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  rw [e]; have := hd r hr; omega

/-! ### The end -/

structure FinU (T : Tab) (U : Up) (tl tr : Tr) (s u : MachineState) (y : Option ((VT × VT) × BitVec 256)) : Prop where
  pc : u.pc = ad bS 321
  sp : u.getReg .x2 = BitVec.ofNat 64 T.F
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (RU T) s u
  res : match y with
    | none => u.getReg .x10 = 0#64
    | some (p, a) => u.getReg .x10 = 1#64 ∧ (Fit tl p.1 ∧ Fit tr p.2) ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3 ∧ ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ WDigs u ds (htL U.y)

theorem FinU.of {s t u : MachineState} {y : Option ((VT × VT) × BitVec 256)} (h : FinU T U tl tr t u y) (r : RegsPreserved allClob s t) (m : MemEqOutside (RU T) s t) : FinU T U tl tr s u y :=
  ⟨h.pc, h.sp, r.trans h.regs (fun _ h => h) (fun _ h => h), m.trans h.mem, h.res⟩

theorem sp_keep {s t : MachineState} (h : RegsPreserved allClob s t) : t.getReg .x2 = s.getReg .x2 := h _ (by decide)

/-- `u_fail` to the end. -/
theorem failS {s : MachineState} (hpc : s.pc = ufP) (sp : s.getReg .x2 = BitVec.ofNat 64 T.F) : ∃ u, Steps signImage s 2 2 u ∧ FinU T U tl tr s u none := by
  obtain ⟨t, p, e, q, r, m⟩ := fail_run s hpc
  exact ⟨t, q, p, (r _ (by decide)).trans sp, r.mono (by decide), fun a _ => m a, e⟩

/-- The chosen tree, from word 82 with state 1. -/
theorem pickU (J : GJ T U c β N k tl tr) {l r : PSt} {x1 x2 : Nat} {a : BitVec 256} {ds : List Nat} {s : MachineState} (hpc : s.pc = ad bS 82) (f : Flg T s) (w : ub s 144 = 1#64) (P : PSrc T c tl tr (k - 1) l r x1 x2 s)
    (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 74 * T.tip0 ∧ Steps signImage s n' k' u ∧ FinU T U tl tr s u (some ((l.pick x1, r.pick x2), a)) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, m, e9⟩ := (mvClean J.g.ok f hpc).1 w
  obtain ⟨k0, hk0, q0⟩ := m.run
  have E := m.env J f.env
  obtain ⟨u, n', k', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := pickS1 srAtU J.g.ok J.g.tb (PSrc.out J.g.ok P m.mem (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)) E e9 ((mv_keep m.mem _ (by omega)).trans w1) ((mv_keep m.mem _ (by omega)).trans w2) m.pc
  refine ⟨u, _, _, ?_, ?_, q0.trans b3.toSteps, b4, b5.trans E.sp, m.all.trans b7 (fun _ h => h) (fun _ h => h), (mv_RU m.mem).trans (pk_RU b8), b6, ⟨P.wl.pick P.h1, P.wr.pick P.h2⟩, b9, b10, ds, hd, ?_⟩
  · omega
  · omega
  · exact digs_keep J.g.up.y.2 b8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) (digs_keep J.g.up.y.2 m.mem (by simp) hw)

/-! ### The twin check (69 to 82 or 116) -/

theorem chkS (J : GJ T U c β N k tl tr) {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {s : MachineState} (hpc : s.pc = ad bS 69) (E : Env T s) (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb)
    (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q)) (el : Even tl l) (er : Even tr r) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2 * T.tip0 - 2) 2 ∧ Steps signImage s n' k' u ∧ Env T u ∧ LazyAt T u (.join β N tl tr) 1 0 (.join [] l r st q) ∧ RegsPreserved allClob s u ∧ MemEqOutside (Wr T) s u ∧ Top.KM s u ∧
      (u.pc = ad bS 82 ∧ (l.twins || r.twins) = false ∨ u.pc = ad bS 112 ∧ (l.twins || r.twins) = true) := by
  have h4 := J.h4
  have f := J.f
  have fl := f.2.2.2.2.2.1
  have fr := f.2.2.2.2.2.2
  obtain ⟨s1, h1, a8, a27, m1⟩ := tF2 srAtU.search s hpc
  have E1 : Env T s1 := Env.out (rs := []) E J.g.ok (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have la1 : LazyAt T s1 (.join β N tl tr) 1 0 (.join [] l r st q) := LazyAt.frameZ J.g.ok f le_rfl (fun _ _ _ _ _ => m1 _) la
  have sm : Small T (.join [] l r st q) := fun j es hj j1 => by
    rcases hj with ⟨rfl, -⟩ | h | h
    · exact absurd rfl j1
    · exact small_of fl (by decide) el h
    · exact small_of fr (by decide) er h
  obtain ⟨u, n', k', b1, b2, b3, E2, la2, g2, ⟨o2, km⟩, res⟩ := twS srAtU J.g.ok J.lim f sm (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl E1 la1 ⟨a8, (h1.keep .x9).trans e9, a27⟩ h1.pc
  rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega] at b2
  have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st q) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
    rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
    constructor
    · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
      exacts [absurd rfl j1, x1 j es h, x2 j es h]
    · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
      · have := (AtE.nd fl la.2.2.2.2.2.1 h).1; omega
      · have := (AtE.nd fr la.2.2.2.2.2.2 h).1; omega
  refine ⟨u, _, _, by omega, by omega, (h1.run.trans b3).toSteps, E2, la2, h1.regs.trans g2 (by decide) (by decide), fun a ha => (o2 a ha).trans (m1 a), fun a x1 x2 => (km a x1 x2).trans (m1 _), ?_⟩
  rcases res with ⟨pu, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
  · exact .inl ⟨pu, tw.2 fun j es hj j1 => by obtain ⟨x1, x2, -⟩ := AtE.nd f la hj; exact nd j (by omega) x2 es hj⟩
  · refine .inr ⟨pu, ?_⟩
    by_contra h
    exact nd (tw.1 (by simpa using h) j es hj j1)

/-- An accepted pair of the first phase, from word 69 with state 1. -/
theorem accS (J : GJ T U c β N k tl tr) {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {p : Nat × Nat} {a : BitVec 256} {ds : List Nat} {s : MachineState} (hpc : s.pc = ad bS 69) (f : Flg T s)
    (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q)) (el : Even tl l) (er : Even tr r) (wl : Wf tl l) (wr : Wf tr r) (hp : p ∈ q) (w : ub s 144 = 1#64)
    (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 p.1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 p.2) (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 ∧ Steps signImage s n' k' u ∧ FinU T U tl tr s u (if l.twins || r.twins then none else some ((l.pick p.1, r.pick p.2), a)) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h3 := J.g.F; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, n1, k1, b1, b2, b3, E, la2, g, o, -, res⟩ := chkS J hpc f.env e9 la el er
  have F : Flg T t := ⟨E, (wr_keep J o _ (by omega)).trans f.tb, f.fl⟩
  have w' : ub t 144 = 1#64 := (wr_keep J o _ (by omega)).trans w
  rcases res with ⟨pc, tw⟩ | ⟨pc, tw⟩
  · obtain ⟨-, -, -, -, l5, l6, l7⟩ := la2
    obtain ⟨p1, p2⟩ := l5 p hp
    obtain ⟨u, n', k', c1, c2, c3, c4⟩ := pickU J pc F w' ⟨J.f.2.2.2.2.2.1, J.f.2.2.2.2.2.2, wl, wr, p1, p2, LazyAt.ent l6, LazyAt.ent l7⟩ ((wr_keep J o _ (by omega)).trans w1) ((wr_keep J o _ (by omega)).trans w2) hd
      (digs_keep J.g.up.y.2 o (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) hw)
    rw [tw]
    exact ⟨u, _, _, by omega, by omega, b3.trans c3, c4.of g (wr_RU o)⟩
  · obtain ⟨u, m, e⟩ := (mvStop J.g.ok F pc).2 (by rw [w']; decide)
    obtain ⟨k0, hk0, q0⟩ := m.run
    rw [tw]
    exact ⟨u, _, _, by omega, by omega, b3.trans q0, (⟨m.pc, (m.env J E).sp, m.all, mv_RU m.mem, e⟩ : FinU T U tl tr t u none).of g (wr_RU o)⟩

/-! ### The second phase -/

theorem mark_keep {s t : MachineState} (h : ∀ n, 0x120000 ≤ n → n < 0x128000 → gm t n = gm s n) (m : MarkZ s) : MarkZ t := fun i hi =>
  (h _ (by simp only [aMK]; omega) (by simp only [aMK]; omega)).trans (m i hi)

/-- Own cycles of `restUP`. -/
def restC (T : Tab) (tl tr : Tr) (l r : PSt) (n j m : Nat) : Nat :=
  (Wk.wT 212 T tl 2 - 212 * tot l) + (Wk.wT 212 T tr 3 - 212 * tot r) + twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 + 31 * tl.cap + 12 * m + cW1 * (j + 1) + 62 * n + 220

/-- The last step of `restUP`. -/
def lastU (l r : PSt) : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat) → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | .inl (some (p, a)) => pure (some ((l.pick p.1, r.pick p.2), a))
  | _ => pure none

theorem restUP_eq (A : Judge) {n j : Nat} {h : HalfP} (tw : (h.l.twins || h.r.twins) = false) : restUP c A β tl tr k n j h = (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 h.l
      let (r', _, ur) ← batchP c tr (k - 1) 1 h.r
      pure (l', ul, r', ur)) >>= fun y => offP c A k y.1 y.2.2.1 ((pairsP β y.1 y.2.2.1 y.2.1 y.2.2.2).filter (newI h.s)) n j >>= lastU y.1 y.2.2.1 := by
  rw [restUP, if_neg (by rw [tw]; decide)]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun x => bind_congr fun z => bind_congr fun y => ?_
  rcases y with (_ | ⟨p, a⟩) | y <;> rfl

theorem restS (J : GJ T U c β N k tl tr) (h2 : U2Spec signImage bS SG_PC_u2_root ufP) {h : HalfP} {n j : Nat} {s : MachineState} (hpc : s.pc = ad bS 112) (E : Env T s) (H : HalfOK T β N tl tr 1 0 [] h s)
    (u : UAt T U n j s) (mz : MarkZ s) (wl : Wf tl h.l) (wr : Wf tr h.r) (pl : Pd tl h.l) (pr : Pd tr h.r) (n1 : 1 ≤ n) (n2 : n < 2 ^ 32) (j2 : j < 2 ^ 32) :
    Amt signImage s (restUP c (accU (skipOK U.y) U.y U.cr) β tl tr k n j h) (restC T tl tr h.l h.r n j (mH β h)) fun v y _ m =>
      FinU T U tl tr s v y ∧ m + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n := by
  have g1 := J.g.nums; have g2 := J.g.hp; have g3 := J.g.F; have g4 := J.h4; have g5 := J.g.tb
  have hB : UB = 0x4900 := rfl
  have hT := J.g.ok
  obtain ⟨-, -, -, fb, fc, fl, fr⟩ := J.f
  have t1 := tot_hard H.el
  have t2 := tot_hard H.er
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  obtain ⟨s1, m1, e1, w1⟩ := (mvStop hT ⟨E, u.tb, J.fl⟩ hpc).1 u.w
  obtain ⟨k1, hk1, q1⟩ := m1.run
  have E1 := m1.env J E
  have L1 : LazyAt T s1 (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := LazyAt.frameZ hT J.f le_rfl (fun j _ hj a ha => mv_keep m1.mem a (by
    have := Own.rangeZ hT hj ha; have := hT.F; have hM : MEMORY_BYTES = 2 ^ 24 := rfl; omega)) H.lazy
  obtain ⟨s2, n', k2, b1, b2, q2, E2, L2, r2, o2, km, res⟩ := chkS J m1.pc E1 e1 L1 H.el H.er
  have F2 : Flg T s2 := ⟨E2, (wr_keep J o2 _ (by omega)).trans ((mv_keep m1.mem _ (by omega)).trans u.tb), J.fl⟩
  have w2 : ub s2 144 = 2#64 := (wr_keep J o2 _ (by omega)).trans w1
  have R2 : RegsPreserved allClob s s2 := m1.all.trans r2 (fun _ h => h) (fun _ h => h)
  have O2 : MemEqOutside (RU T) s s2 := (mv_RU m1.mem).trans (wr_RU o2)
  unfold restC
  rcases res with ⟨p2, tw⟩ | ⟨p2, tw⟩
  swap
  · -- a twin
    rw [restUP, if_pos tw]
    obtain ⟨v, m, e⟩ := (mvStop hT F2 p2).2 (by rw [w2]; decide)
    obtain ⟨k0, hk0, q0⟩ := m.run
    refine Amt.go (k1 := k1 + k2 + k0) ((q1.trans q2).trans q0) (by omega) (by omega) (by omega) (Amt.pure ?_)
    exact ⟨(⟨m.pc, (m.env J E2).sp, m.all, mv_RU m.mem, e⟩ : FinU T U tl tr s2 v none).of R2 O2, by omega⟩
  rw [restUP_eq _ tw]
  obtain ⟨s3, m3, e3, w3⟩ := (mvClean hT F2 p2).2 w2
  obtain ⟨k3, hk3, q3⟩ := m3.run
  have E3 := m3.env J E2
  have L3 : LazyAt T s3 (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := LazyAt.frameZ hT J.f le_rfl (fun j _ hj a ha => mv_keep m3.mem a (by
    have := Own.rangeZ hT hj ha; have := hT.F; have hM : MEMORY_BYTES = 2 ^ 24 := rfl; omega)) L2
  have R3 : RegsPreserved allClob s s3 := R2.trans m3.all (fun _ h => h) (fun _ h => h)
  have O3 : MemEqOutside (RU T) s s3 := O2.trans (mv_RU m3.mem)
  have key3 : ∀ x, (UB ≤ x ∧ x < UB + 144 ∨ 0x10000 ≤ x ∧ x < 0x110000 ∨ T.F ≤ x ∧ x < T.F + 112 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) → gm s3 x = gm s x := fun x hx =>
    (mv_keep m3.mem _ (by omega)).trans ((wr_keep J o2 _ (by omega)).trans (mv_keep m1.mem _ (by omega)))
  have M3 : MarkZ s3 := mark_keep (fun x h1 h2 => (mv_keep m3.mem _ (by omega)).trans ((km x h1 h2).trans (mv_keep m1.mem _ (by omega)))) mz
  obtain ⟨-, half, -, -, -, l6, l7⟩ := L3
  rw [← H.ll, min_self] at l6
  rw [← H.lr, min_self] at l7
  have x1 : 212 * tot h.l ≤ Wk.wT 212 T tl 2 := (Nat.mul_le_mul_left _ t1).trans ((TopE.hard_le tl 2).trans (Nat.le_add_right _ _))
  have x2 : 212 * tot h.r ≤ Wk.wT 212 T tr 3 := (Nat.mul_le_mul_left _ t2).trans ((TopE.hard_le tr 3).trans (Nat.le_add_right _ _))
  have pre : PathInv (fun y : PSt × List Nat × PSt × List Nat => h.l.es <+: y.1.es ∧ h.r.es <+: y.2.2.1.es) (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 h.l
      let (r', _, ur) ← batchP c tr (k - 1) 1 h.r
      pure (l', ul, r', ur)) := PathInv.bind (batch_pre c tl _ _ h.l) fun y hy => PathInv.bind (batch_pre c tr _ _ h.r) fun z hz => by
    obtain ⟨l', nl, ul⟩ := y
    obtain ⟨r', nr, ur⟩ := z
    exact ⟨hy, hz⟩
  have B := Top.Amt.inv (batch2 srAtU (batch_all srAtU (cL := 212) (by decide)) hT J.lim J.h4 J.f E3 ⟨l6, l7, H.el, H.er, pl, pr, wl, wr, M3⟩ x1 x2 e3 m3.pc) pre
  generalize hX : cW1 * (j + 1) = X
  refine Amt.go (k1 := k1 + k2 + k3) ((q1.trans q2).trans q3) (by omega) (by omega) (by omega) (Amt.bind (ofSrAmt B) (by omega) ?_)
  rintro s4 ⟨l', ul, r', ur⟩ κ4 n4 hκ4 ⟨⟨w8, c1, c2⟩, pr1, pr2⟩
  dsimp only at w8 pr1 pr2 ⊢
  have r9 : s4.getReg .x9 = BitVec.ofNat 64 T.tb := w8.at1.2
  obtain ⟨n2a, n2b⟩ := EntT.node le_rfl w8.entL (AtE.root l' 2)
  obtain ⟨n3a, n3b⟩ := EntT.node (by decide) w8.entR (AtE.root r' 3)
  have b3 : T.bt 3 = β := by rw [← fb]; exact (hT.bt 2 nd2).2.1
  have rm2 := (hT.cap 2 nd2).2.2
  have rm3 := (hT.cap 3 nd3).2.2
  -- to `u2_root`
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have eo : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  obtain ⟨s5, q5, m5⟩ := goR srAtU s4 w8.pc (by rw [r9, eo]; exact ok (by omega) (by omega) (by have := hT.tb.2.2; rcases this with h | h <;> omega))
  rw [if_neg (by rw [r9, eo, flagM w8.env, J.fl]; decide)] at q5
  obtain ⟨s6, q6, p6, r6, m6⟩ := far_run 3 (by decide) s5 q5.pc
  have M6 : ∀ a, s6.getMem a = s4.getMem a := fun a => (m6 a).trans (m5 a)
  have g6 : RegsPreserved [.x5] s4 s6 := fun r hr => (r6 r).trans (q5.regs r hr)
  have E6 : Env T s6 := Env.out (rs := []) w8.env hT (fun q hq => g6 q (by revert q; decide)) (fun a _ => M6 a) (by simp) (by simp)
  have key6 : ∀ x, (UB ≤ x ∧ x < UB + 144 ∨ 0x10000 ≤ x ∧ x < 0x110000 ∨ T.F ≤ x ∧ x < T.F + 112 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) → gm s6 x = gm s x := fun x hx =>
    (M6 _).trans ((wr_keep J w8.mem _ (by omega)).trans (key3 x hx))
  have half6 : gm s6 (Tab.sa 1 + 8) = BitVec.ofNat 64 h.s := ((M6 _).trans (keep_own hT w8.chg (j := 1) le_rfl (by omega) (by
    rintro (x | x)
    · have := x.geZ; omega
    · have := x.geZ; omega) (.inl ⟨by omega, by omega⟩))).trans half
  have l1 := pr1.length_le
  have l2 := pr2.length_le
  have T6 : TwoAt T β h.s l' r' ul ur s6 := {
    bt := ⟨fb, b3⟩
    half := half6
    st := by have := H.ll; have := H.lr; omega
    entL := EntsAt.same n2a fun _ _ _ _ => M6 _
    roomL := n2b
    entR := EntsAt.same n3a fun _ _ _ _ => M6 _
    roomR := n3b
    ulL := w8.ulL
    urL := w8.urL
    hdU := (M6 _).trans w8.hdU
    chU := chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (M6 _)) w8.chU
    bkU := fun w hw => ⟨(M6 _).trans (w8.bkU w hw).1, chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (M6 _)) (w8.bkU w hw).2⟩ }
  have old : ((pairsP β l' r' ul ur).filter fun p => !newI h.s p).length ≤ mH β h := old_le (chain_nodup w8.chU) (fun w hw => chain_nodup (by have := w8.bkU w (b3.symm ▸ hw); rw [b3] at this; exact this.2)) pr1 pr2 H.ll H.lr
  have ulC := w8.ulC
  have R6 : RegsPreserved allClob s s6 := (R3.trans w8.regs (fun _ h => h) (fun _ h => h)).trans g6 (fun _ h => h) (by decide)
  have O6 : MemEqOutside (RU T) s s6 := (O3.trans (wr_RU w8.mem)).trans fun a _ => M6 a
  have S := h2 s6 T U c β N k n j h.s tl tr l' r' ul ur p6 hT J.g.tu J.f J.g.up J.h4 J.g.F J.g.F2 J.g.tb J.g.hp J.ask E6 ⟨(g6 _ (by decide)).trans w8.at1.1, (g6 _ (by decide)).trans w8.at1.2⟩ T6
    (fixK J (fun x hx => key6 x (by omega)) u.fix) ((key6 _ (by omega)).trans u.n) ((key6 _ (by omega)).trans u.j) ((M6 _).trans ((wr_keep J w8.mem _ (by omega)).trans w3)) ((key6 _ (by omega)).trans u.tb) n1 n2 j2
  unfold u2C at S
  rw [hX] at S
  rw [mul_add] at c2
  refine Amt.go (Q := fun v y m' => FinU T U tl tr s v y ∧ n4 + m' + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n) (k1 := 4) (q5.run.toSteps.trans q6) le_rfl le_rfl (by omega) (Amt.bind S (by omega) ?_)
  rintro s7 y κ7 n7 hκ7 ⟨r7, o7, sp7, m7, c7, res⟩
  have R7 := R6.trans r7 (c := allClob) (fun _ h => h) (fun _ h => h)
  have O7 := O6.trans (u2_RU J o7)
  have fin0 : s7.pc = ufP → Amt signImage s7 (pure none : OracleComp HashSpec (Option ((VT × VT) × BitVec 256))) (2 + 0) fun v y _ m' => FinU T U tl tr s v y ∧ n4 + (n7 + m') + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n := fun hp => by
    obtain ⟨v, q, F⟩ := failS (U := U) (tl := tl) (tr := tr) hp sp7
    exact Amt.steps (k1 := 2) q le_rfl le_rfl (Amt.pure ⟨F.of R7 O7, by omega⟩)
  rcases y with (_ | ⟨p, a⟩) | y
  · exact (fin0 res).mono (by omega) fun _ _ _ _ _ h => h
  · obtain ⟨p7, E7, hp, w7, -, tb7, -, i1, i2, ds, d1, -, d3⟩ := res
    have pm := pairs_mem (List.mem_filter.1 hp).1
    have P7 : PSrc T c tl tr (k - 1) l' r' p.1 p.2 s7 := by
      have P6 : PSrc T c tl tr (k - 1) l' r' p.1 p.2 s6 := ⟨fl, fr, w8.wl, w8.wr, w8.ulL _ pm.1, w8.urL _ pm.2, ent_keep hT fl le_rfl w8.wl w8.entL (S := fun _ => False) (fun a _ _ _ _ => M6 _) fun _ _ h => h,
        ent_keep hT fr (by decide) w8.wr w8.entR (S := fun _ => False) (fun a _ _ _ _ => M6 _) fun _ _ h => h⟩
      have key : ∀ x, 0x190000 ≤ x → x < srTabHi → gm s7 x = gm s6 x := fun x y1 y2 => by
        have hE : srTabHi = MS_TAB_END := rfl
        have hM : MEMORY_BYTES = 2 ^ 24 := rfl
        exact out_at o7 (by omega) (by simp only [u2R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      refine ⟨fl, fr, P6.wl, P6.wr, P6.h1, P6.h2, EntT.same P6.el (fun j es a _ x hx z hz => ?_) le_rfl, EntT.same P6.er (fun j es a _ x hx z hz => ?_) (by decide)⟩
      · obtain ⟨j1, j2, -⟩ := AtE.nd' fl P6.wl a
        have := (EntT.node le_rfl P6.el a).2
        have := (hT.eb j ⟨j1, j2⟩).2
        exact key _ (by omega) (by omega)
      · obtain ⟨j1, j2, -⟩ := AtE.nd' fr P6.wr a
        have := (EntT.node (by decide) P6.er a).2
        have := (hT.eb j ⟨by omega, j2⟩).2
        exact key _ (by omega) (by omega)
    obtain ⟨v, n', k', z1, z2, z3, z4⟩ := pickU J p7 ⟨E7, tb7, J.fl⟩ w7 P7 i1 i2 d1 d3
    exact (Amt.steps (k1 := k') (K := 0) z3 z1 le_rfl (Amt.pure ⟨z4.of R7 O7, by omega⟩)).mono (by omega) fun _ _ _ _ _ h => h
  · exact (fin0 res).mono (by omega) fun _ _ _ _ _ h => h

/-! ### The first phase -/

/-- `m1_pair` at the root, then `ms_far`, to `u1_offers` (`found_blk` with the registers that the offers need). -/
theorem foundU (J : GJ T U c β N k tl tr) {s : MachineState} (hpc : s.pc = ad bS 56) (hE : Env T s) {st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtJ T s 1 0) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k', m ≤ 17 ∧ k' ≤ 17 ∧ Steps signImage s m k' t ∧ t.pc = SG_PC_u1_offers ∧ Env T t ∧ AtJ T t 1 0 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hT := J.g.ok
  have h0 := hT.tip0
  have g1 := J.g.nums
  obtain ⟨n, hA, -⟩ := hA
  have hs0 := srAtU.search.body
  obtain ⟨t1, a1, p1, r1, K1, M1⟩ := S2795.Machine.TreeT.call_step (callAt (i := 39) hs0 17 530 _ _ rfl rfl (by decide) (by decide)) s (by rw [hpc])
  have k1 : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => K1 r (by simpa using hr)
  obtain ⟨t2, R2, x10, x11, p2, K2, M2⟩ := pair_spec srAtU hT t1 1 st p q p1 le_rfl (by omega) ((k1 _ (by decide)).trans hA.2.1) ((M1 _).trans hw) (by
    obtain ⟨e, ps, w0, w1, w2, w3⟩ := hq
    exact ⟨e, ps, w0, (M1 _).trans w1, (M1 _).trans w2, Chain.frameZ (n := ps.sum + 1) (fun j _ => M1 _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w3⟩)
  obtain ⟨m, k', hm, hk, a2⟩ := R2
  have x8 : t2.getReg .x8 = 1#64 := (K2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1)
  have a3 := symRun_reloc l6 rfl (srAtU.search.sub 57 2 (by decide)) t2 (by rw [p2, r1]; exact adad bS 56 1) trivial
  have r := SymState.regsPreserved (st := l6.res.st) (clob := [.x6]) rfl t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have M3 := SymState.memEq_of_nil (st := l6.res.st) rfl t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))) :=
    (K1.trans K2 (by decide) (by decide)).trans r (fun _ h => h) (by decide)
  have M : ∀ a, (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).getMem a = s.getMem a := fun a => (M3 a).trans ((M2 a).trans (M1 a))
  have pc : (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).pc = ad bS 67 := by
    rw [SymState.toState_pc]
    simp only [l6.res, E.eval, x8]
    exact bv_reloc_off bS _ 0x1028#64 _ rfl
  generalize l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64)) = v at *
  have e9 : v.getReg .x9 = BitVec.ofNat 64 T.tb := (K _ (by decide)).trans hA.1.2
  have eo : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  have fl : s.getMem (BitVec.ofNat 64 (T.tb + 24)) = 1#64 := (flagM hE).trans J.fl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨v1, q1, m1⟩ := goF srAtU v pc (by rw [e9, eo]; exact ok (by omega) (by omega) (by have := hT.tb.2.2; rcases this with h | h <;> omega))
  rw [if_neg (by rw [e9, eo, M, fl]; decide)] at q1
  obtain ⟨v2, q2, p2', r2, m2⟩ := far_run 0 (by decide) v1 q1.pc
  have K' : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s v2 := fun r hr => (r2 r).trans ((q1.regs r fun h => hr (by revert h; cases r <;> decide)).trans (K r hr))
  have M' : ∀ a, v2.getMem a = s.getMem a := fun a => (m2 a).trans ((m1 a).trans (M a))
  exact ⟨v2, 1 + m + 2 + 3 + 1, 1 + k' + 2 + 3 + 1, by omega, by omega, (((a1.trans a2.toSteps).trans a3).trans q1.run.toSteps).trans q2, p2', Env.out (rs := []) hE hT (fun q hq => K' q (by revert q; decide)) (fun a _ => M' a) (by simp) (by simp),
    ⟨n, ⟨⟨(K' _ (by decide)).trans hA.1.1, (K' _ (by decide)).trans hA.1.2⟩, (K' _ (by decide)).trans hA.2.1, (K' _ (by decide)).trans hA.2.2⟩, fun h => absurd rfl h⟩, K'.mono (by decide), M'⟩

/-- A round has no more pairs than a list has entries. -/
theorem wait_len {s : MachineState} {st n : Nat} {q : List (Nat × Nat)} (h : WaitAt T s 1 st q) (hq : ∀ p ∈ q, p.1 < n ∧ p.2 < n) : q.length ≤ n := by
  obtain ⟨e, ps, rfl, -, -, ch⟩ := h
  have sub : ps ⊆ List.range n := fun x hx => by
    have := hq _ (List.mem_map_of_mem hx)
    rw [List.mem_range]; split_ifs at this <;> [exact this.2; exact this.1]
  rw [List.length_map]
  simpa using (List.subperm_of_subset (chain_nodup ch) sub).length_le

/-- Own cycles of `tryP`. -/
def tryC (T : Tab) (tl tr : Tr) (l r : PSt) (f n j m : Nat) : Nat :=
  (Wk.wT 212 T tl 2 - 212 * tot l) + (Wk.wT 212 T tr 3 - 212 * tot r) + 88 * f + 70 * n + 12 * m + cWd * (j + 1) + (twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 + 89 * tl.cap + 400)

theorem tryS (J : GJ T U c β N k tl tr) (h2 : U2Spec signImage bS SG_PC_u2_root ufP) : ∀ (f n j : Nat) (h : HalfP) (s : MachineState), s.pc = ad bS 48 → Env T s → AtJ T s 1 0 → HalfOK T β N tl tr 1 0 [] h s → h.q = [] →
    UAt T U n j s → MarkZ s → Wf tl h.l → Wf tr h.r → Pd tl h.l → Pd tr h.r → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 → tl.cap + tr.cap < f + h.s →
    Amt signImage s (tryP c (accU (skipOK U.y) U.y U.cr) β tl tr k f n j h) (tryC T tl tr h.l h.r f n j (mH β h)) fun v y _ m => FinU T U tl tr s v y ∧ m + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n
  | 0, n, j, h, s, _, _, _, H, _, _, _, _, _, _, _, _, _, _, hf => by
    have := H.ll; have := H.lr; have := Even.capZ H.el; have := Even.capZ H.er; omega
  | f + 1, n, j, h, s, hpc, E, A, H, hq, u, mz, wl, wr, pl, pr, n1, n2, j2, hf => by
    have g1 := J.g.nums; have g2 := J.g.hp; have g3 := J.g.F; have g4 := J.h4
    have hT := J.g.ok
    have hB : UB = 0x4900 := rfl
    have hs : Tab.sa 1 = 0x110020 := rfl
    have hP : PutS signImage bS T := putS_all srAtU hT (read_spec srAtU hT)
    have hPr : PairS signImage bS T c := pairS_all srAtU hT
    have fc : tl.cap = tr.cap := J.f.2.2.2.2.1
    have fl := J.f.2.2.2.2.2.1
    have fr := J.f.2.2.2.2.2.2
    have zl := fz_le hT fl (by omega)
    have zr := fz_le hT fr (by omega)
    rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
    rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
    have ml := most_hard tl
    have mr := most_hard tr
    have t1 := tot_hard H.el
    have t2 := tot_hard H.er
    have x1 : 212 * tl.hardAt ≤ Wk.wT 212 T tl 2 := (TopE.hard_le tl 2).trans (Nat.le_add_right _ _)
    have x2 : 212 * tr.hardAt ≤ Wk.wT 212 T tr 3 := (TopE.hard_le tr 3).trans (Nat.le_add_right _ _)
    have G := fill_ok srAtU hT hP J.f (Z.next_spec srAtU hT hP hPr tl _ _ _ fl (by omega)) (Z.next_spec srAtU hT hP hPr tr _ _ _ fr (by omega)) (rd := 0) (es := []) (tl.cap + tr.cap) h (by omega) s hpc E A H
    have I1 := fill_wf (b := β) (next_wf c tl (k - 1) 0) (next_wf c tr (k - 1) 1) (tl.cap + tr.cap) h h ⟨wl, wr, le_rfl, le_rfl, by simp [hq]⟩
    have I2 := fill_pd (b := β) (n := N) (es := []) (next_pd c tl (k - 1) 0) (next_pd c tr (k - 1) 1) (tl.cap + tr.cap) h ⟨by rw [hq]; exact ⟨Nat.zero_le _, List.nodup_nil, by simp⟩, pl, pr⟩
    have I3 := fill_cnt (β := β) (next_es c tl (k - 1) 0) (next_es c tr (k - 1) 1) (tl.cap + tr.cap) h H.ll H.lr
    rw [tryP]
    unfold tryC
    generalize hX : cWd * (j + 1) = X
    refine Amt.bind (ofSrAmt (Top.Amt.inv (Top.Amt.inv (Top.Amt.inv G I1) I2) I3)) (by simp only [have_tot, cJ]; omega) ?_
    rintro s1 ⟨ok, h'⟩ κ m hκ ⟨⟨⟨⟨I, H', c1, res⟩, i1⟩, i2⟩, i3⟩
    dsimp only at H' c1 res i1 i2 i3 ⊢
    rw [have_tot, have_tot, have_tot, have_tot] at c1
    have t1' := tot_hard H'.el
    have t2' := tot_hard H'.er
    have cm := i3.m
    rw [hq, List.length_nil, Nat.add_zero] at cm
    have R1 := I.keep.1
    have O1 : MemEqOutside (Wr T) s s1 := I.keep.2
    have k1 : ∀ x, (0x1060 ≤ x ∧ x < 0x110000 ∨ T.F ≤ x ∧ x < T.F + 112 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) → gm s1 x = gm s x := wr_keep J O1
    have u1 : UAt T U n j s1 := ⟨fixK J (fun x hx => k1 x (by omega)) u.fix, (k1 _ (by omega)).trans u.n, (k1 _ (by omega)).trans u.j, (k1 _ (by omega)).trans u.w, (k1 _ (by omega)).trans u.tb⟩
    have z1 : MarkZ s1 := mark_keep (fun x h1 h2 => chg_of I.same x (by have hM : MEMORY_BYTES = 2 ^ 24 := rfl; omega) (by have := hT.F; unfold Scr; omega) fun i a1 a2 _ ho => by
      have := own_rng hT a1 a2 ho; omega) mz
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at res ⊢
      obtain ⟨c2, p1, q0⟩ := res
      rw [q0, List.length_nil, Nat.add_zero] at cm
      have bj := bud2 j
      rw [hX] at bj
      have S := restS J h2 p1 I.env H' u1 z1 i1.l i1.r i2.l i2.r n1 n2 j2
      rw [cm] at S
      unfold restC at S
      generalize 13800 * (j + 1) = Y at bj S
      refine S.mono (by dsimp only [cJ] at c2; omega) fun v y κ' m' _ ⟨F, x⟩ => ⟨F.of R1 (wr_RU O1), by omega⟩
    | true =>
      simp only [if_true] at res ⊢
      obtain ⟨c2, p1, q0, A1⟩ := res
      have ql : h'.q.length ≤ tl.cap := wait_len H'.lazy.2.2.1 fun p hp => by
        have := H'.lazy.2.2.2.2.1 p hp; have := Even.capZ H'.el; have := Even.capZ H'.er; omega
      have hs' := i3.lt hq q0
      obtain ⟨p, q, hpq⟩ := List.exists_cons_of_ne_nil q0
      obtain ⟨s2, mm, kk, b1, b2, b3, p2, E2, A2, R2, M2⟩ := foundU J p1 I.env A1 H'.lazy.2.1 (hpq ▸ H'.lazy.2.2.1)
      have H2 : HalfOK T β N tl tr 1 0 [] h' s2 := ⟨LazyAt.frameZ hT J.f le_rfl (fun _ _ _ _ _ => M2 _) H'.lazy, H'.ll, H'.lr, H'.el, H'.er⟩
      have u2 : UAt T U n j s2 := ⟨fixK J (fun x _ => M2 _) u1.fix, (M2 _).trans u1.n, (M2 _).trans u1.j, (M2 _).trans u1.w, (M2 _).trans u1.tb⟩
      have S := u1Spec s2 T U c β N k n j tl tr h' p2 hT J.g.tu J.f J.g.up J.g.F J.g.F2 J.g.tb J.g.hp J.ask E2 A2 H2 q0 u2 n1 n2 j2
      rw [hX] at S
      dsimp only [cJ] at c2
      refine Amt.go (Q := fun v y m' => FinU T U tl tr s v y ∧ m + m' + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n) (k1 := 17) b3 b1 b2 (by omega) (Amt.bind S (by omega) ?_)
      rintro s3 y κ3 m3 hκ3 ⟨r3, o3, sp3, n3, res⟩
      have R3 : RegsPreserved allClob s s3 := (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
      have O3 : MemEqOutside (RU T) s s3 := ((wr_RU O1).trans fun a _ => M2 a).trans (u1_RU J o3)
      rcases y with (_ | ⟨p', a⟩) | ⟨n', j'⟩
      · obtain ⟨v, q, F⟩ := failS (U := U) (tl := tl) (tr := tr) res.1 sp3
        exact (Amt.steps (k1 := 2) (K := 0) q le_rfl le_rfl (Amt.pure ⟨F.of R3 O3, by omega⟩)).mono (by have := res.2; omega) fun _ _ _ _ _ h => h
      · obtain ⟨p3, E3, hp, la3, w3, tb3, e93, i1', i2', ⟨ds, d1, -, d3⟩, c3⟩ := res
        obtain ⟨v, n', k', z1, z2, z3, z4⟩ := accS J p3 ⟨E3, tb3, J.fl⟩ e93 la3 H'.el H'.er i1.l i1.r hp w3 i1' i2' d1 d3
        exact (Amt.steps (k1 := k') (K := 0) z3 z1 le_rfl (Amt.pure ⟨z4.of R3 O3, by omega⟩)).mono (by omega) fun _ _ _ _ _ h => h
      · obtain ⟨p3, E3, A3, H3, u3, n1', nn, mq, jj, c3⟩ := res
        have z3 : MarkZ s3 := mark_keep (fun x h1 h2 => (out1 J.g o3 x (by omega)).trans (M2 _)) z1
        have S3 := tryS J h2 f n' j' { h' with q := [] } s3 p3 E3 A3 H3 rfl u3 z3 i1.l i1.r i2.l i2.r n1' (by omega) (by omega) (by dsimp only; omega)
        have eM : mH β { h' with q := [] } = mH β h + h'.q.length := cm
        rw [eM] at S3
        unfold tryC at S3
        have bj : cWd * (j' + 1) + cWd * (j - j') = X := by rw [← hX, ← mul_add]; congr 1; omega
        dsimp only at S3 ⊢
        generalize cWd * (j' + 1) = X1 at bj S3
        generalize cWd * (j - j') = X2 at bj c3
        refine S3.mono (by omega) fun v y κ' m' _ ⟨F, x⟩ => ⟨F.of R3 O3, by omega⟩

/-! ### `MsUSpec` -/

/-- Only the root of the tree asks the message call. -/
theorem fits_up {K y tree lf : Nat} : ∀ {t : Tr} {i k x : Nat}, k < K → Fits T c t i k x → Fits T (upCtx c K y tree lf) t i k x
  | .tip _, _, k, _, hk, ⟨a, b, d, e, f⟩ => ⟨a, b, d, e, fun n hn => by
      have := f n hn
      simpa only [upCtx, if_neg (Nat.ne_of_lt hk)] using this⟩
  | .join .., _, k, _, hk, ⟨a, b, d, e, f, l, r⟩ => ⟨a, b, fun h => ⟨(d h).1, by simpa only [upCtx, if_neg (Nat.ne_of_lt hk)] using (d h).2⟩, e, f, fits_up (by omega) l, fits_up (by omega) r⟩

/-- Offers of the root, and the limit of the lists below it. -/
def rootN : Tr → Nat × Nat | .join _ n l _ => (n, l.cap) | _ => (0, 0)
theorem root_ok : ∀ l < 3, (rootN (htShape l)).1 = mTop l ∧ (rootN (htShape l)).2 ≤ 7603 ∧ mTop l < 2 ^ 32 ∧ 1 ≤ mTop l ∧ Wk.msSum l (htShape l) + 2000000 ≤ msCyc l := by decide +kernel
theorem lay_ok : ∀ y < 4, htN y ≤ 4096 ∧ htCarryT y < 2 ^ 64 := by decide +kernel

/-- **`ms_search` for trees 0 to 2**, from the second phase of the offers. -/
theorem msU_of (h2 : U2Spec signImage SG_B_ms_search SG_PC_u2_root ufP) : MsUSpec := by
  intro s l tree tn lf cr nds m tab heap hpc hgp hl htr _ hlf hcr hub hup htab t8 sp1 t1 h32 h5 h6 hin hst a0 a1 a2
  obtain ⟨st8, st0, st1⟩ := hst
  have hcase : MsCase (htCtx l tree nds) (htShape l) (htHeight l) l tree := .ht l tree nds (by omega) htr
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hB : UB = 0x4900 := rfl
  have hk : l < 7 := by omega
  obtain ⟨rN, rC, rL, rP, rF⟩ := root_ok l hl
  obtain ⟨y1, y2⟩ := lay_ok (l + 1) (by omega)
  have u1 := hup.al; have u2 := hup.lo; have u3 := hup.hi
  set sp := (s.getReg .x2).toNat with hsp
  have sm : 3224093 + 126 + Wk.wAll 212 (htShape l) + Top.twC (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))) (2 * (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))).tip0 - 2) 2 + 74 * (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))).tip0 + frC (htShape l) + 2000000 ≤ msCyc l := by
    rwa [Wk.msSum, ← Wk.twC_eq l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))] at rF
  have f0 := TopE.fits_tab hcase (fun h => absurd h (by omega)) (sp - 144) tab.toNat heap.toNat
  have hT : TabOK (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))) := msT_ok hk (by omega) (by omega) (by omega) t8 (by omega) t1 (by omega) (by omega) h6
  have et : BitVec.ofNat 64 tab.toNat = tab := by simp
  have eh : BitVec.ofNat 64 heap.toNat = heap := by simp
  have em : BitVec.ofNat 64 m.toNat = m := by simp
  have htab' : MsTabAt s (BitVec.ofNat 64 tab.toNat) l := by rw [et]; exact htab
  have P : Pre (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))) s := {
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
  have h4 : 4 ≤ tip0 l := (by decide : ∀ k < 7, 4 ≤ tip0 k) l hk
  have hH : 1 ≤ htHeight l := (by decide : ∀ l < 3, 1 ≤ htHeight l) l hl
  have hLim := msT_lim (F := sp - 144) (tb := tab.toNat) (hp := heap.toNat) (x2 := BitVec.ofNat 64 tree) (inp := msLv (htCtx l tree nds) (htHeight l)) hk
  have hfl : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))).w 0 3 = 1#64 := (flag_tab l hk).trans (if_neg (by omega))
  have F0 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))).F = sp - 144 := rfl
  have F1 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))).tb = tab.toNat := rfl
  have F2 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))).hp = heap.toNat := rfl
  have F3 : (msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l))).tip0 = tip0 l := rfl
  generalize msT l (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (msLv (htCtx l tree nds) (htHeight l)) = T at *
  generalize htShape l = t at *
  cases t with
  | tip r => have := f0.1; omega
  | join β N tl tr =>
  obtain rfl : N = mTop l := rN
  have rC : tl.cap ≤ 7603 := rC
  have fc : tl.cap = tr.cap := f0.2.2.2.2.1
  have f : Fits T (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tn lf) (.join β (mTop l) tl tr) 1 (htHeight l) 0 :=
    ⟨f0.1, f0.2.1, fun h => absurd rfl h, f0.2.2.2.1, fc, fits_up (by omega) f0.2.2.2.2.2.1, fits_up (by omega) f0.2.2.2.2.2.2⟩
  have J : GJ T ⟨l + 1, tn, lf, cr, m.toNat⟩ (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tn lf) β (mTop l) (htHeight l) tl tr :=
    ⟨⟨hT, ⟨P.w0.2.1, P.w0.2.2⟩, ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by omega, by dsimp only; omega, by omega, by omega⟩,
      hLim, by omega, f, fun v w => by simp only [upCtx, if_true], hfl⟩
  have e := Wk.wAll_eq hT 212 f
  obtain ⟨s1, k1, hk1, b1, E1, a8, a9, a24, S1, z1, z2, o1⟩ := frameIn_sg T s hT hpc P
  have kp : ∀ x, (x < 0x110000 ∨ T.F + 112 ≤ x ∧ x < 2 ^ 24) → gm s1 x = gm s x := fun x hx => out_at o1 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  have fx : UFix ⟨l + 1, tn, lf, cr, m.toNat⟩ s := ⟨hub.hdr, hub.tree, hub.z0, hub.z1, hub.carry, hub.row.trans em.symm, by dsimp only; rw [em]; exact hup.row, hup.dp⟩
  have u0 : UAt T ⟨l + 1, tn, lf, cr, m.toNat⟩ (mTop l) SKIP_K s1 := ⟨fixK J (fun x hx => kp x (by omega)) fx, (kp _ (by omega)).trans hub.offers, (kp _ (by omega)).trans hub.refused, (kp _ (by omega)).trans hub.state, S1.1⟩
  have la1 : LazyAt T s1 (.join β (mTop l) tl tr) 1 0 (PSt.init (.join β (mTop l) tl tr)) := lazy_init hT z1 z2 f le_rfl
  have H1 : HalfOK T β (mTop l) tl tr 1 0 [] ⟨PSt.init tl, PSt.init tr, 0, []⟩ s1 := ⟨la1, by simp [Z.init_es], by simp [Z.init_es], even_init tl, even_init tr⟩
  have mz : MarkZ s1 := fun i hi => z1 _ (by simp only [aMK]; omega) (by simp only [aMK]; omega) (by simp only [aMK]; omega)
  have S := tryS J h2 (tl.cap + tr.cap + 1) (mTop l) SKIP_K ⟨PSt.init tl, PSt.init tr, 0, []⟩ s1 b1.pc E1 ⟨(s1.getReg .x25).toNat, ⟨⟨a8, a9⟩, a24, by simp⟩, fun h => absurd rfl h⟩ H1 rfl u0 mz (wf_init tl) (wf_init tr)
    (pd_init tl) (pd_init tr) rP rL (by decide) (by dsimp only; omega)
  have i0 : ∀ t : Tr, tot (PSt.init t) = 0 := fun t => (have_tot _).symm.trans (have_init t)
  have m0 : mH β ⟨PSt.init tl, PSt.init tr, 0, []⟩ = 0 := by simp [mH, mN]
  simp only [i0, m0, tryC, Nat.mul_zero, Nat.sub_zero, Nat.add_zero] at S
  have kS : cWd * (SKIP_K + 1) ≤ 200000 := by decide
  have top : Amt signImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tn lf) (accU (skipOK (l + 1)) (l + 1) cr) (.join β (mTop l) tl tr) (htHeight l)) (msCyc l + PC * mTop l) fun u y _ m' =>
      m' ≤ mTop l + (tl.hardAt + tr.hardAt) ∧ Ret s u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      match y with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (.join β (mTop l) tl tr) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)) := by
    rw [fullUP, ← bind_pure (tryP ..)]
    simp only [frC] at sm
    unfold PC
    refine Amt.go (k1 := 3224095) b1.run.toSteps hk1 hk1 (by omega) (Amt.bind S (by omega) ?_)
    rintro v y κ m1 hκ ⟨fin, c1⟩
    have S3 : Sav T s v := S1.out hT fin.mem (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    obtain ⟨w, r1, r2, r3, r4, r5⟩ := retS srAtU leaveU hT P.sp S3 fin.sp (b1.regs.trans fin.regs (fun _ h => h) (fun r hr => List.mem_cons_of_mem _ hr)) fin.pc
    refine (Amt.steps (k1 := 17) (K := 0) r1.toSteps le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨by omega, ⟨r2, r3, fun a ha => ?_⟩, ?_⟩
    · simp only [uMem, stk, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      have hA : ADDR_UB = 0x4900 := rfl
      rw [r5, fin.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        o1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    · have vt : ∀ {x : VT} {i : Nat}, VTAt v (BitVec.ofNat 64 T.hp) x i → VTAt w heap x i := fun {x} => by
        rw [F2, eh]
        induction x with
        | low a n => intro i h; simpa only [VTAt, NodeAt, r5] using h
        | up a x y hx hy => intro i h; exact ⟨by simpa only [NodeAt, r5] using h.1, hx h.2.1, hy h.2.2⟩
      have res := fin.res
      rcases y with _ | ⟨p, a⟩
      · exact r4.trans res
      · obtain ⟨d1, d2, d3, d4, ds, d5, d6⟩ := res
        exact ⟨r4.trans d1, ⟨d2, vt d3, vt d4⟩, fun i hi => by
          have d5 : decodeHWotsTarget (l + 1) cr a = some ds := d5
          rw [d5, r5]; exact d6 i hi⟩
  refine (top.run (B := mTop l + (tl.hardAt + tr.hardAt)) fun _ _ _ _ h => h.1).conseq (by omega) fun u y cst ⟨⟨_, _, _, _, h1, h2⟩, c⟩ _ => ⟨h1, c, h2⟩

/-- **`MsUSpec`**, without hypotheses. -/
theorem msU : MsUSpec := msU_of u2Spec

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
