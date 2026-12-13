import ShrincsGolfCandidate.Match.Tapered.SkelScheme

/-! Deterministic evaluation and exact compression accounting for the
one-block FTS programs. The laws here are instantiated by evalWithAnswerFn
and compBlocks in the contest adapter. -/
namespace ShrincsGolfCandidate.Match.Tapered
set_option autoImplicit false
set_option Elab.async false
variable {M : Type → Type} [Monad M] {ask : Block → M Answer}

structure Run (ask : Block → M Answer) where
  out : {α : Type} → M α → α
  charge : {α : Type} → M α → Nat
  out_pure : ∀ {α : Type} (x : α), out (pure x) = x
  out_bind : ∀ {α β : Type} (x : M α) (f : α → M β), out (x >>= f) = out (f (out x))
  charge_pure : ∀ {α : Type} (x : α), charge (pure x) = 0
  charge_bind : ∀ {α β : Type} (x : M α) (f : α → M β),
    charge (x >>= f) = charge x + charge (f (out x))
  one : ∀ b, charge (ask b) = 1

namespace Run
variable (u : Run ask)

theorem table_at {α : Type} [Inhabited α] (f : Nat → M α) {n i : Nat} (hi : i < n) :
    u.out (table f n) i = u.out (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [table, u.out_bind, u.out_pure]
    split
    · subst i; rfl
    · exact ih (by omega)

theorem table_charge {α : Type} [Inhabited α] {f : Nat → M α} {k : Nat}
    (h : ∀ i, u.charge (f i) = k) (n : Nat) : u.charge (table f n) = n * k := by
  induction n with
  | zero => simp only [table, u.charge_pure, Nat.zero_mul]
  | succ n ih => simp only [table, u.charge_bind, u.charge_pure, h, ih, Nat.succ_mul, Nat.add_zero]

theorem walk_charge (s : Site) (n st : Nat) (x : Node) :
    u.charge (walk ask s n st x) = n := by
  induction n generalizing st x with
  | zero => exact u.charge_pure _
  | succ n ih =>
    rw [walk, u.charge_bind, u.one, ih, Nat.add_comm]

theorem save_charge (s : Site) (e : Fin 7) (x : Node) :
    u.charge (save ask s e x) = 6 := by
  simp only [save, u.charge_bind, u.charge_pure, u.walk_charge]
  omega

theorem walk_split (s : Site) (n k st : Nat) (x : Node) :
    u.out (walk ask s k (st+n) (u.out (walk ask s n st x))) =
    u.out (walk ask s (n+k) st x) := by
  induction n generalizing st x with
  | zero => simp only [walk, u.out_pure, Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    rw [Nat.succ_add, walk, u.out_bind, walk, u.out_bind,
      show st + (n+1) = st+1+n by omega]
    exact ih _ _

theorem endpoint (s : Site) (e : Fin 7) (x : Node) :
    (u.out (save ask s e x)).endpoint = u.out (walk ask s 6 0 x) := by
  simp only [save, u.out_bind, u.out_pure]
  have h := u.walk_split s (6-e.val) e.val 0 x
  rw [Nat.zero_add, show 6-e.val+e.val = 6 by omega] at h
  exact h

theorem resume (s : Site) (e : Fin 7) (x : Node) :
    u.out (walk ask s e.val (6-e.val) (u.out (save ask s e x)).cut) =
      (u.out (save ask s e x)).endpoint := by
  simp only [save, u.out_bind, u.out_pure]

def buildCost : Nat → Nat
  | 0 => (RING_M+1)/2 + RING_M * 7
  | n+1 => buildCost n + (width (48-n+1) * 6 + width (48-n))

theorem rounds_charge (r : Route) (seed : Seed) (n : Nat) :
    u.charge (ftsRoundsM ask r seed n) = buildCost n := by
  induction n with
  | zero =>
    have hp : ∀ j, u.charge (pairSeed ask r seed j) = 1 := fun _ => u.one _
    have hb : ∀ (p : Nat → Answer) i, u.charge (bottomCell ask r p i) = 7 := by
      intros; simp only [bottomCell, u.charge_bind, u.save_charge, u.one, u.charge_pure]
    simp only [ftsRoundsM, u.charge_bind, u.charge_pure, u.table_charge hp,
      u.table_charge (hb _), Nat.add_zero, Nat.mul_one, buildCost]
  | succ n ih =>
    have ha : ∀ (p : Nat → Saved) i, u.charge (parentCell ask r (48-n) p i) = 1 := by
      intros; simp only [parentCell, u.charge_bind, u.one, u.charge_pure]
    simp only [ftsRoundsM, u.charge_bind, u.charge_pure, ih,
      u.table_charge (ha _), Nat.add_zero, Nat.mul_one, buildCost]
    rw [u.table_charge (fun i => u.save_charge _ _ _)]

theorem sign_charge (r : Route) (seed : Seed) :
    u.charge (ftsSignM ask r seed) = FTS_BUILD := by
  rw [ftsSignM, u.charge_bind, u.charge_pure, Nat.add_zero, u.rounds_charge]
  decide +kernel

theorem verify_rounds_charge (r : Route) (o : Opening) (n : Nat) :
    u.charge (ftsVerifyRoundsM ask r o n) = 1 + 7*n + depthSum r.depth n := by
  induction n with
  | zero =>
    simp only [ftsVerifyRoundsM, u.charge_bind, u.walk_charge, u.one, u.charge_pure, depthSum]
    omega
  | succ n ih =>
    simp only [ftsVerifyRoundsM, u.charge_bind, u.walk_charge, u.one, u.charge_pure, ih, depthSum]
    omega

theorem verify_charge (r : Route) (o : Opening) (other : Node) :
    u.charge (ftsVerifyM ask r o other) = FTS_VERIFY := by
  rw [ftsVerifyM, u.charge_bind, u.charge_pure, u.verify_rounds_charge, r.total]
  decide

private theorem bottom_correct (r : Route) (prf : Nat → Answer) (i : Nat)
    (o : Opening) (hi : i = r.index 49)
    (hc : o.privateCut = (u.out (bottomCell ask r prf i)).cut) :
    u.out (ftsVerifyRoundsM ask r o 0) = (u.out (bottomCell ask r prf i)).endpoint := by
  subst i
  simp only [ftsVerifyRoundsM, u.out_bind, u.out_pure, hc, bottomCell, u.resume]

private theorem step_correct (r : Route) (o : Opening) (n : Nat) (cells : Nat → Saved)
    (ends : Nat → Saved)
    (he : ∀ i, i < width (48-n+1) → ends i =
      u.out (save ask (incoming r (48-n+1) i) (r.depth (48-n)) (cells i).endpoint))
    (hc : o.edge (48-n) = (ends (r.sibling (48-n))).cut)
    (ih : u.out (ftsVerifyRoundsM ask r o n) = (cells (r.index (48-n+1))).endpoint) :
    u.out (ftsVerifyRoundsM ask r o (n+1)) =
      (u.out (parentCell ask r (48-n) ends (r.index (48-n)))).endpoint := by
  let l := 48-n
  have ha : u.out (walk ask (incoming r (l+1) (r.index (l+1))) 6 0
      (cells (r.index (l+1))).endpoint) = (ends (r.index (l+1))).endpoint := by
    rw [he _ (r.index_lt _), u.endpoint]
  have hb : u.out (walk ask (incoming r (l+1) (r.sibling l)) (r.depth l).val
      (6-(r.depth l).val) (o.edge l)) = (ends (r.sibling l)).endpoint := by
    rw [hc, he _ (r.sibling_lt _), u.resume]
  have hp : orient (r.branch l) (ends (r.index (l+1))).endpoint (ends (r.sibling l)).endpoint =
      ((ends (child l (r.index l) false)).endpoint, (ends (child l (r.index l) true)).endpoint) := by
    rw [Route.index, Route.sibling]
    cases r.branch l <;> rfl
  simp only [ftsVerifyRoundsM, parentCell, u.out_bind, u.out_pure, ih]
  rw [ha, hb, hp]

/-- The first n upward steps only inspect the bottom cut and those n sibling
cuts. Later steps may add entries without changing any earlier result. -/
theorem rounds_correct (r : Route) (seed : Seed) (n : Nat) (hn : n ≤ 49)
    (o : Opening) (hc : o.privateCut = (u.out (ftsRoundsM ask r seed n)).proof.privateCut)
    (he : ∀ j, 49-n ≤ j → o.edge j = (u.out (ftsRoundsM ask r seed n)).proof.edge j) :
    u.out (ftsVerifyRoundsM ask r o n) =
      ((u.out (ftsRoundsM ask r seed n)).cells (r.index (49-n))).endpoint := by
  induction n generalizing o with
  | zero =>
    have hl : r.index 49 < RING_M := r.index_lt 49
    simp only [ftsRoundsM, u.out_bind, u.out_pure, Nat.sub_zero, u.table_at _ hl] at hc ⊢
    exact u.bottom_correct r _ _ o rfl hc
  | succ n ih =>
    have ht := he (48-n) (by omega)
    have hl := r.index_lt (48-n)
    simp only [ftsRoundsM, u.out_bind, u.out_pure, if_true, show 49-(n+1) = 48-n by omega,
      u.table_at _ hl] at hc he ht ⊢
    refine u.step_correct r o n (u.out (ftsRoundsM ask r seed n)).cells _ (fun i hi =>
      u.table_at _ hi) ht ?_
    rw [show 48-n+1 = 49-n by omega]
    refine ih (by omega) o hc ?_
    intro j hj
    rw [he j (by omega), if_neg (by omega)]

theorem verify_sign (r : Route) (seed : Seed) :
    let sg := u.out (ftsSignM ask r seed)
    u.out (ftsVerifyM ask r sg.proof sg.other) = sg.roots := by
  have h := u.rounds_correct r seed 49 (by decide)
    (u.out (ftsRoundsM ask r seed 49)).proof rfl (fun _ _ => rfl)
  simp only [ftsSignM, ftsVerifyM, u.out_bind, u.out_pure, h]
  rw [show 49-49 = 0 by decide, Route.index]
  cases r.root <;> rfl

/-- The salt search can change all route bits and depths. Only the position
and secret seed determine the commitments. -/
theorem same_row (r t : Route) (hp : r.pos = t.pos) (seed : Seed) (n : Nat)
    (hn : n ≤ 49) (i : Nat) (hi : i < width (49-n)) :
    ((u.out (ftsRoundsM ask r seed n)).cells i).endpoint =
      ((u.out (ftsRoundsM ask t seed n)).cells i).endpoint := by
  induction n generalizing i with
  | zero =>
    have hi' : i < RING_M := hi
    have hseed : pairSeed ask r seed = pairSeed ask t seed := by
      funext j; simp only [pairSeed, seeds, hp]
    simp only [ftsRoundsM, u.out_bind, u.out_pure, u.table_at _ hi', bottomCell,
      u.endpoint, terminal, bottom, hseed, hp]
  | succ n ih =>
    have e : 49-(n+1) = 48-n := by omega
    rw [e] at hi
    have he : ∀ j, j < width (48-n+1) →
        (u.out (save ask (incoming r (48-n+1) j) (r.depth (48-n))
          ((u.out (ftsRoundsM ask r seed n)).cells j).endpoint)).endpoint =
        (u.out (save ask (incoming t (48-n+1) j) (t.depth (48-n))
          ((u.out (ftsRoundsM ask t seed n)).cells j).endpoint)).endpoint := by
      intro j hj
      rw [show 48-n+1 = 49-n by omega] at hj
      rw [u.endpoint, u.endpoint, ih (by omega) _ hj]
      simp only [incoming, hp]
    simp only [ftsRoundsM, u.out_bind, u.out_pure, u.table_at _ hi, parentCell,
      u.table_at _ (child_lt hi false), u.table_at _ (child_lt hi true),
      he _ (child_lt hi false), he _ (child_lt hi true), merge, hp]

theorem same_roots (r t : Route) (hp : r.pos = t.pos) (seed : Seed) :
    (u.out (ftsSignM ask r seed)).roots = (u.out (ftsSignM ask t seed)).roots := by
  simp only [ftsSignM, u.out_bind, u.out_pure]
  rw [u.same_row r t hp seed 49 (by decide) 0 (by decide),
      u.same_row r t hp seed 49 (by decide) 1 (by decide)]

end Run

/-- The private cut permits the guard alphabet. Every other cut fits
the ordinary chain alphabet, even for depth zero or six. -/
def Signed.Encodable (s : Signed) : Prop :=
  s.other.toNat < merkleRadix ∧ s.proof.privateCut.toNat < guardRadix ∧
    ∀ j, j < 49 → (s.proof.edge j).toNat < chainRadix

theorem reduce_lt {k : Nat} (hk : 0 < k) (x : Answer) : (reduce k x).toNat < k := by
  rw [reduce, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hk)

namespace Run
variable (u : Run ask)

theorem cut_lt {k : Nat} (s : Site) (h1 : chainRadix ≤ k)
    (h2 : s.op = 2 → guardRadix ≤ k) (e : Fin 7) (x : Node) (hx : x.toNat < k) :
    (u.out (save ask s e x)).cut.toNat < k := by
  simp only [save, u.out_bind, u.out_pure]
  generalize (6-e.val) = n
  generalize 0 = st
  induction n generalizing st x with
  | zero => simpa only [walk, u.out_pure] using hx
  | succ n ih =>
    rw [walk, u.out_bind]
    apply ih
    split
    · rename_i h
      exact Nat.lt_of_lt_of_le (reduce_lt (by decide : 0 < guardRadix) _) (h2 h.1)
    · exact Nat.lt_of_lt_of_le (reduce_lt (by decide : 0 < chainRadix) _) h1

def Row.Fits (row : Row) (n : Nat) : Prop :=
  (∀ i, i < width (49-n) → (row.cells i).endpoint.toNat <
    (if n = 49 then merkleRadix else chainRadix)) ∧
  row.proof.privateCut.toNat < guardRadix ∧
  ∀ j, (row.proof.edge j).toNat < chainRadix

theorem row_fits (r : Route) (seed : Seed) (n : Nat) (hn : n ≤ 49) :
    Row.Fits (u.out (ftsRoundsM ask r seed n)) n := by
  induction n with
  | zero =>
    have hi : r.index 49 < RING_M := r.index_lt 49
    simp only [Row.Fits, ftsRoundsM, u.out_bind, u.out_pure, u.table_at _ hi, bottomCell]
    refine ⟨?_, ?_, fun _ => by decide⟩
    · intro i h
      have hl : i < RING_M := h
      simp only [u.table_at _ hl, bottomCell, u.out_bind, u.out_pure]
      exact reduce_lt (by decide : 0 < chainRadix) _
    · refine u.cut_lt _ (by decide) (fun _ => Nat.le_refl _) _ _ ?_
      rw [BitVec.toNat_setWidth]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le
        (BitVec.isLt _) (by decide : 2^128 ≤ guardRadix))
  | succ n ih =>
    obtain ⟨hi, hp, he⟩ := ih (by omega)
    have eq : 49-(n+1) = 48-n := by omega
    simp only [Row.Fits, ftsRoundsM, u.out_bind, u.out_pure, eq]
    refine ⟨?_, hp, ?_⟩
    · intro i h
      simp only [u.table_at _ h, parentCell, u.out_bind, u.out_pure]
      simp only [show 48-n = 0 ↔ n+1 = 49 by omega]
      apply reduce_lt
      split <;> decide
    · intro j
      split
      · rw [u.table_at _ (r.sibling_lt _)]
        apply u.cut_lt _ (Nat.le_refl _) (by simp [incoming])
        have h := r.sibling_lt (48-n)
        rw [show 48-n+1 = 49-n by omega] at h
        simpa only [if_neg (by omega : n ≠ 49)] using hi _ h
      · exact he _

theorem sign_encodable (r : Route) (seed : Seed) :
    (u.out (ftsSignM ask r seed)).Encodable := by
  obtain ⟨hi, hp, he⟩ := u.row_fits r seed 49 (by decide)
  simp only [ftsSignM, u.out_bind, u.out_pure, Signed.Encodable]
  exact ⟨hi _ (by cases r.root <;> decide), hp, fun j _ => he j⟩

end Run
end ShrincsGolfCandidate.Match.Tapered
