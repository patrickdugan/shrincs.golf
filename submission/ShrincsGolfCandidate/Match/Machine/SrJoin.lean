import ShrincsGolfCandidate.Match.Machine.SrBatchX
import ShrincsGolfCandidate.Match.Machine.SrUse
import ShrincsGolfCandidate.Match.Machine.SrMore

/-!
# Tree search, second phase: a join below the root (`JoinStmt`)

`join_stmt : MoreStmtB image b → UseStmt image b → TailStmt image b → JoinStmt image b`.

`MoreStmtB` (SrMore): `m2_join` to `m2_full`. `UseStmt` (SrBatchX): `m2_full` to `m2_lists`. `TailStmt` (SrUse): `m2_lists` to `m2_next`.

**Cycles**, with `n` the limit of the node, `a` that of the children, `e` entries before: `cEnt (n - e) + cHlf (nl + nr - st) + 20` for `moreP`, `119 a + 48 n + cEnt n + 39`
for `useP`, `tailC (2 n) n + 3 zW` for the rest. Without the parts that are equal: `119 a + 48 n + 59` of `140 a + 110 n + 120`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Cycles -/

theorem tailC_mono {m m' u u' : Nat} (h : m ≤ m') (h' : u ≤ u') : tailC m u ≤ tailC m' u' := by
  unfold tailC
  have h1 : Nat.clog 2 m * (16 * m + 21) ≤ Nat.clog 2 m' * (16 * m' + 21) := Nat.mul_le_mul (Nat.clog_mono_right 2 h) (by omega)
  omega

/-- The sum for one node. -/
theorem join_cyc {n a e h z nx nu f m u : Nat} (h1 : e ≤ n) (h2 : nx ≤ 2 * a) (h3 : nu ≤ a) (h4 : f ≤ n) (h5 : m ≤ 2 * n) (h6 : u ≤ n) :
    cEnt * (n - e) + cHlf * h + 20 + (3 * nx + 118 * nu + 48 * f + cEnt * n + 41 + (tailC m u + 3 * z)) ≤ cEnt * (2 * n - e) + cHlf * h + wJoin n a + 3 * z := by
  have := tailC_mono h5 h6
  unfold wJoin cEnt cHlf; omega

/-! ### Frames -/

/-- What the parts before `m2_lists` write: scratch, work arrays, the state of `i`, entries and lazy buckets. -/
abbrev JR (T : Tab) (i : Nat) : List (Nat × Nat) := (0x118000, 0x190000) :: MR T i

theorem mr_jr {i : Nat} {s t : MachineState} (h : MemEqOutside (MR T i) s t) : MemEqOutside (JR T i) s t := fun a ha => h a fun r hr => ha r (List.mem_cons_of_mem _ hr)
theorem xr_jr {i : Nat} {s t : MachineState} (h : MemEqOutside (XR T i) s t) : MemEqOutside (JR T i) s t := outSub h (by
  simp only [List.forall_mem_cons]
  exact ⟨⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩, ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩, ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩,
    ⟨(0x118000, 0x190000), by simp, le_rfl, le_rfl⟩, ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, le_rfl, le_rfl⟩, fun _ h => absurd h List.not_mem_nil⟩)

/-- All of it is allowed at a join. -/
theorem jr_post (hT : TabOK T) {i : Nat} (hi : T.Nd i) (hj : i < T.tip0) {s t : MachineState} (h : MemEqOutside (JR T i) s t) :
    MemEqOutside (WrB T) s t ∧ ChgB T (fun j => j = i ∨ j = 2 * i ∨ j = 2 * i + 1) s t := by
  have i2 := hi.1
  have tp := hT.tip0.2
  have n0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have e := hT.eb _ hi
  have e0 := hT.eb _ n0
  have e1 := hT.eb _ n1
  have l0 := hT.lb _ n0
  have l1 := hT.lb _ n1
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  refine ⟨fun a ha => h a ?_, fun a ha h1 h2 h3 => outB h ha ?_⟩
  · have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x110000, srTabHi) (by simp)
    have a2 := ha (T.F + 112, T.F + 144) (by simp)
    dsimp only at a0 a1 a2
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  · have o := h3 i (by omega) (by omega) (Or.inl rfl)
    have o0 := h3 (2 * i) (by omega) (by omega) (Or.inr (Or.inl rfl))
    have o1 := h3 (2 * i + 1) (by omega) (by omega) (Or.inr (Or.inr rfl))
    have b1 : ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) := fun x => o (Or.inr ⟨hi, Or.inl x⟩)
    have b2 : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun x => o (Or.inl x)
    have b3 : ¬ (T.eb (2 * i) ≤ a ∧ a < T.eb (2 * i) + 24 * T.room (2 * i)) := fun x => o0 (Or.inr ⟨n0, Or.inl x⟩)
    have b4 : ¬ (T.lb (2 * i) ≤ a ∧ a < T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i)) := fun x => o0 (Or.inr ⟨n0, Or.inr (Or.inl x)⟩)
    have b5 : ¬ (T.eb (2 * i + 1) ≤ a ∧ a < T.eb (2 * i + 1) + 24 * T.room (2 * i + 1)) := fun x => o1 (Or.inr ⟨n1, Or.inl x⟩)
    have b6 : ¬ (T.lb (2 * i + 1) ≤ a ∧ a < T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1)) := fun x => o1 (Or.inr ⟨n1, Or.inr (Or.inl x)⟩)
    unfold Scr at h1
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-- The usable buckets of a child are not in `MR`. -/
theorem ub_mr (hT : TabOK T) {i e : Nat} (hi : T.Nd i) (hj : i < T.tip0) (he : e < 2) {s t : MachineState} (h : MemEqOutside (MR T i) s t) :
    ∀ x < 2 ^ T.bt (2 * i + e), t.getMem (BitVec.ofNat 64 (T.ub (2 * i + e) + 8 * x)) = s.getMem (BitVec.ofNat 64 (T.ub (2 * i + e) + 8 * x)) := fun x hx => by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have i2 := hi.1
  have tp := hT.tip0.2
  have F0 := hT.F
  have n0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have ne : T.Nd (2 * i + e) := ⟨by omega, by omega⟩
  have e' := hT.eb _ hi
  have e0 := hT.eb _ n0
  have e1 := hT.eb _ n1
  have u := hT.ub _ ne
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have own : Own T (2 * i + e) (T.ub (2 * i + e) + 8 * x) := Or.inr ⟨ne, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  have key : ∀ d < 2, ¬ (T.lb (2 * i + d) ≤ T.ub (2 * i + e) + 8 * x ∧ T.ub (2 * i + e) + 8 * x < T.lb (2 * i + d) + 8 * 2 ^ T.bt (2 * i + d)) := fun d hd hx' => by
    by_cases c : d = e
    · subst c
      have := hT.lu _ ne (by omega); omega
    · have := hT.sep (2 * i + d) (2 * i + e) _ (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl hx')⟩) own
      omega
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  rw [Nat.add_zero] at k0
  refine outB h (by omega) ?_
  simp only [List.forall_mem_cons]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-! ### The node -/

theorem join_stmt (hMo : MoreStmtB image b) (hUs : UseStmt image b) (hTa : TailStmt image b) : JoinStmt image b := by
  intro T c i k x a l r nl nr ul ur es st q s hT hLim hE hi hj hq hpc hA hmk hN hst hW hI hDl hDr h1 h2 h3 h4 h5
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x120000 := rfl
  have i2 := hi.1
  have tp := hT.tip0.2
  have F0 := hT.F
  have n0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have e' := hT.eb _ hi
  have l' := hT.lb _ hi
  have e0 := hT.eb _ n0
  have e1 := hT.eb _ n1
  have u0 := hT.ub _ n0
  have u1 := hT.ub _ n1
  have l0 := hT.lb _ n0
  have l1 := hT.lb _ n1
  have r0 := hDl.room
  have r1 := hDr.room
  have m0 := hLim.kid _ n0 (by omega)
  have m1 := hLim.kid _ n1 (by omega)
  have hcap := hLim.cap i hi hj
  have hroom : T.room i = 2 * T.cap i := if_pos hj
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have hsa0 : 0x110000 ≤ Tab.sa (2 * i) ∧ Tab.sa (2 * i) + 32 ≤ 0x118000 ∧ Tab.sa i + 32 ≤ Tab.sa (2 * i) := by unfold Tab.sa; omega
  have hp0 : 0 < 2 ^ T.bt (2 * i) := by positivity
  have hul := hDl.use
  have hur := hDr.use
  unfold UseB at hul hur
  rw [if_pos (by omega)] at hul
  rw [if_neg (by omega)] at hur
  have hle := hI.len
  unfold nodeP
  refine AmtP.mono (K := cEnt * (T.cap i - es.length) + cHlf * (nl + nr - st) + 20 + (3 * l.es.length + 118 * ul.length + 48 * T.cap i + cEnt * T.cap i + 41 +
    (tailC (2 * T.cap i) (T.cap i) + 3 * zW T i))) ?_ (join_cyc hle h3 h4 le_rfl le_rfl le_rfl) fun _ _ _ h => h
  -- m2_more
  refine AmtP.bind (hMo T c i k x es.length l r nl nr es st q s hT hE hi hj hq hpc hA hN hst hW hI hDl.full hDr.full hDl.le hDr.le (hDl.k (by omega)) (hDr.k (by omega)) h5) ?_
  rintro u F mu ⟨pu, Eu, Gu, Ou, Au, Nu, ⟨st', q', Iu⟩, Lu, xu, fu, yu, gu⟩
  have hF := Iu.len
  have mu' : MarkZ u := fun j hj => by
    rw [outB Ou (by omega) (by
      simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
    exact hmk j hj
  have cu := (outB Ou (a := Tab.sa (2 * i)) (by omega) (by
    simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans hDl.cnt
  have Lu' : UseB T u (2 * i) l.es ul := by
    unfold UseB; rw [if_pos (by omega)]
    exact ⟨(ub_mr hT (e := 0) hi hj (by omega) Ou 0 hp0).trans hul.1, hul.2.congr fun j hj => fu j (hDl.lt j hj)⟩
  have Ru : UseB T u (2 * i + 1) r.es ur := by
    unfold UseB; rw [if_neg (by omega)]
    exact fun y hy => ⟨(ub_mr hT (e := 1) hi hj (by omega) Ou y hy).trans (hur y hy).1, (hur y hy).2.congr fun j hj => gu j (hDr.lt j (List.mem_of_mem_filter hj))⟩
  -- m2_full to m2_lists
  refine AmtP.bind (AmtP.mono (hUs T c i k x es.length l r nl nr ul ur F st' q' u hT hLim Eu hi hj hq pu Au mu' Nu Iu hDl.le hDr.le cu xu yu r0 r1 Lu' hDl.lt hDl.nodup Ru hDr.lt hDr.nodup)
    (by omega) fun _ _ _ h => h) ?_
  rintro w ⟨es', out⟩ mw ⟨pw, Ew, Gw, Ow, Aw, kw, Nw, fw, sw, aw, dw, ow, Lw, hsz, hol⟩
  dsimp only at Aw Nw sw aw dw ow Lw hsz hol
  -- m2_lists
  obtain ⟨z, Rz, Pz, Oz⟩ := hTa T i es.length F.length es' out w hT Ew hi pw Aw.1 kw Aw.2.2 sw Nw fw (by omega) (by omega) (by omega) aw (by omega) ow dw
  have hK := tailC_mono hsz hol
  refine (AmtP.run (K := 0) (Rz.mn (K' := tailC (2 * T.cap i) (T.cap i) + 3 * zW T i) (by omega)) (AmtP.pure ?_)).mono le_rfl fun _ _ _ h => h
  have Osw : MemEqOutside (JR T i) s w := fun a ha => (xr_jr Ow a ha).trans (mr_jr Ou a ha)
  obtain ⟨j1, j2⟩ := jr_post hT hi hj Osw
  -- the children after the last two parts
  have kid : ∀ e < 2, ∀ y, T.eb (2 * i + e) ≤ y → y < T.eb (2 * i + e) + 24 * T.room (2 * i + e) → z.getMem (BitVec.ofNat 64 y) = u.getMem (BitVec.ofNat 64 y) := fun e he y y1 y2 => by
    have ne : T.Nd (2 * i + e) := ⟨by omega, by omega⟩
    have ee := hT.eb _ ne
    have ow : Own T (2 * i + e) y := Or.inr ⟨ne, Or.inl ⟨y1, y2⟩⟩
    have uu := hT.ub _ hi
    have nt : ¬ (T.eb i ≤ y ∧ y < T.eb i + 24 * T.room i) := fun hy => by
      have := hT.sep i (2 * i + e) y (by omega) hi.2 (by omega) ne.2 (Or.inr ⟨hi, Or.inl hy⟩) ow
      omega
    rw [outB Oz (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩),
      outB Ow (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
  have hlo : (loneP es' out).length ≤ out.length := List.length_filter_le _ _
  refine ⟨⟨Pz.env, (Gu.trans Gw (fun _ h => h) (fun _ h => h)).trans Pz.regs (fun _ h => h) (fun _ h => h), fun a ha => (Pz.mem a ha).trans (j1 a ha), fun a a1 a2 a3 a4 => ?_, Pz.pc, Pz.at_, Pz.mark, Pz.node⟩,
    xu.congr fun y h1 h2 => kid 0 (by omega) y h1 (by rw [Nat.add_zero]; omega), yu.congr fun y h1 h2 => kid 1 (by omega) y h1 (by omega), by dsimp only; omega, hF, by dsimp only; omega,
    by dsimp only; omega, hsz⟩
  exact (Pz.chg a a1 a2 a3 fun j c1 c2 c3 => a4 j c1 c2 (Or.inl c3)).trans (j2 a a1 a2 a3 a4)

end ShrincsGolfCandidate.S2769.Machine.Sr
