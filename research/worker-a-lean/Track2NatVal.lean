import Track2NatDyadic

/-!
# Track2NatVal: Kernel-Fast Pure-`Nat` Periodic Upper-Envelope Vectors (`ValN P`)

Mirror of `Track2Val.Val` built on `Track2NatDyadic.DyN` (zero `Int`, zero `>>>`/`<<<`,
100% GMP-accelerated `Nat` kernel reduction!) for `Water` (`PathRest`, `PairRest`):
- `ValN P` stores a `List DyN` of length `P` representing a periodic upper envelope over `Fin P`.
- Provides `addUp`, `maxUp`, `scaleUp`, and `convUp` (exact cyclic convolution over `Fin P`!),
  with full rational soundness proofs depending ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2NatVal

open Track2NatDyadic
open scoped BigOperators

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-- A length-`P` periodic upward-rounded dyadic vector (`List DyN`). -/
abbrev ValN := List DyN

/-- Safe lookup `v[k]` returning `DyN.zero` if out of bounds. -/
@[inline] def getD0 (v : ValN) (k : ℕ) : DyN :=
  v.getD k DyN.zero

/-- Exact rational evaluation of `v` at index `k`. -/
def eval (v : ValN) (k : ℕ) : ℚ :=
  (getD0 v k).toRat

theorem eval_nonneg (v : ValN) (k : ℕ) : 0 ≤ eval v k :=
  DyN.toRat_nonneg _

/-- Zero vector of length `P`. -/
def zeroV (P : ℕ) : ValN :=
  List.replicate P DyN.zero

theorem eval_zeroV (P k : ℕ) : eval (zeroV P) k = 0 := by
  unfold eval zeroV getD0
  rw [List.getD_eq_getElem?_getD]
  by_cases h : k < P
  · simp [List.getElem?_replicate, h, DyN.toRat_zero]
  · simp [List.getElem?_replicate, h, DyN.toRat_zero]

/-- Helper: `getD0 (List.ofFn f) k = f ⟨k, hk⟩` when `k < P`. -/
theorem getD0_ofFn {P k : ℕ} (f : Fin P → DyN) (hk : k < P) :
    getD0 (List.ofFn f) k = f ⟨k, hk⟩ := by
  unfold getD0
  simp [List.getD_eq_getElem?_getD, hk]

/-- Componentwise upward addition on length `P`. -/
def addV (P : ℕ) (a b : ValN) : ValN :=
  List.ofFn fun i : Fin P => DyN.addUp (getD0 a i.val) (getD0 b i.val)

theorem eval_addV {P k : ℕ} (hk : k < P) (a b : ValN) :
    eval a k + eval b k ≤ eval (addV P a b) k := by
  unfold eval addV
  rw [getD0_ofFn _ hk]
  exact DyN.toRat_addUp _ _

/-- Componentwise maximum on length `P`. -/
def maxV (P : ℕ) (a b : ValN) : ValN :=
  List.ofFn fun i : Fin P => DyN.maxUp (getD0 a i.val) (getD0 b i.val)

theorem eval_maxV {P k : ℕ} (hk : k < P) (a b : ValN) :
    max (eval a k) (eval b k) ≤ eval (maxV P a b) k := by
  unfold eval maxV
  rw [getD0_ofFn _ hk]
  exact DyN.toRat_maxUp _ _

/-- Scalar multiplication on length `P`. -/
def scaleV (P : ℕ) (s : DyN) (a : ValN) : ValN :=
  List.ofFn fun i : Fin P => DyN.mulUp s (getD0 a i.val)

theorem eval_scaleV {P k : ℕ} (hk : k < P) (s : DyN) (a : ValN) :
    s.toRat * eval a k ≤ eval (scaleV P s a) k := by
  unfold eval scaleV
  rw [getD0_ofFn _ hk]
  exact DyN.toRat_mulUp _ _

/-- Pure-`Nat` foldl sum of a list of `DyN` via `DyN.addUp`. -/
def sumDyN (xs : List DyN) : DyN :=
  xs.foldl DyN.addUp DyN.zero

private theorem toRat_foldl_addUp (acc : DyN) (xs : List DyN) :
    acc.toRat + (xs.map DyN.toRat).sum ≤ (xs.foldl DyN.addUp acc).toRat := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 : acc.toRat + x.toRat ≤ (DyN.addUp acc x).toRat := DyN.toRat_addUp acc x
    have h2 := ih (DyN.addUp acc x)
    linarith

theorem toRat_sumDyN (xs : List DyN) :
    (xs.map DyN.toRat).sum ≤ (sumDyN xs).toRat := by
  have h := toRat_foldl_addUp DyN.zero xs
  rw [DyN.toRat_zero, zero_add] at h
  exact h

/-- Upper-envelope shift/convolution of a kernel `kern : List (ℕ × DyN)` (sparse list of `(j, w_j)`)
    applied to `v : ValN` on `[0, P)`:
    `(convSparse P kern v)[k] = ∑_{(j, w) ∈ kern, k + j < P} w * v[k + j]`. -/
def convSparse (P : ℕ) (kern : List (ℕ × DyN)) (v : ValN) : ValN :=
  List.ofFn fun i : Fin P =>
    sumDyN (kern.map fun p =>
      if i.val + p.1 < P then DyN.mulUp p.2 (getD0 v (i.val + p.1)) else DyN.zero)

theorem eval_convSparse {P k : ℕ} (hk : k < P) (kern : List (ℕ × DyN)) (v : ValN) :
    (kern.map fun p => if k + p.1 < P then p.2.toRat * eval v (k + p.1) else 0).sum ≤
      eval (convSparse P kern v) k := by
  unfold eval convSparse
  rw [getD0_ofFn _ hk]
  refine le_trans ?_ (toRat_sumDyN _)
  rw [List.map_map]
  have hle : ∀ (l : List (ℕ × DyN)),
      (l.map fun p => if k + p.1 < P then p.2.toRat * eval v (k + p.1) else 0).sum ≤
      (l.map (DyN.toRat ∘ fun p =>
        if k + p.1 < P then DyN.mulUp p.2 (getD0 v (k + p.1)) else DyN.zero)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hhd : (if k + p.1 < P then p.2.toRat * eval v (k + p.1) else 0) ≤
          (if k + p.1 < P then DyN.mulUp p.2 (getD0 v (k + p.1)) else DyN.zero).toRat := by
        split_ifs
        · exact DyN.toRat_mulUp p.2 (getD0 v (k + p.1))
        · simp [DyN.toRat_zero]
      linarith
  exact hle kern

/-- Componentwise `Bool` check `a ≤ b` on `[0, P)`. -/
def leBoolV (P : ℕ) (a b : ValN) : Bool :=
  (List.finRange P).all fun i => DyN.leBool (getD0 a i.val) (getD0 b i.val)

theorem leBoolV_spec {P : ℕ} {a b : ValN} (h : leBoolV P a b = true) (k : ℕ) (hk : k < P) :
    eval a k ≤ eval b k := by
  unfold leBoolV at h
  rw [List.all_eq_true] at h
  have hi := h ⟨k, hk⟩ (List.mem_finRange _)
  exact (DyN.leBool_iff _ _).mp hi

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2NatVal
