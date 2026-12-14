import ShrincsGolfCandidate.Match.SearchAll
import ShrincsGolfCandidate.Match.PairUse

section
/-! Kernel evaluation of the cost recursion `Mo_join`. Moments are over `S = 2 ^ 64`, chances over `W = 2 ^ 32`.
A table lists bounds for `Mo z s j`, `j = 0, 1, ...`. The chance of fewer than `T` pairs is taken at some lengths
only and kept until the next one. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

/-! ### Programs -/

/-- Continue with the literal value of `n` (for the kernel). -/
noncomputable def fn {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)
theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl

def S : ℕ := 18446744073709551616
def W : ℕ := 4294967296

/-- Points: key of a length (product or sum of the two lists), cost there. -/
inductive Pl
  | nil
  | cons (p g : ℕ) (t : Pl)

/-- Product over `S`, rounded up. -/
def up (a b : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul a b) S)

/-- Costs at `2 j, 2 j + 1, ...` entries; `a = A j`, then `B j, ...` and `A (j + 1), ...`; `x` bounds `z ^ (2 j)`. -/
noncomputable def pts (key : ℕ → ℕ → ℕ) (z : ℕ) (Bs : List ℕ) : ℕ → ℕ → ℕ → List ℕ → Pl :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → Pl) (fun _ _ _ _ => .nil)
    (fun b _ ih j x a As => fn (up (up x a) b) fun g => fn (key j j) fun p => .cons p g
      (List.rec (motive := fun _ => Pl) .nil (fun a' as _ => fn (up x z) fun x => fn (up (up x a') b) fun g =>
        fn (key (Nat.succ j) j) fun p => .cons p g (fn (up x z) fun x => fn (Nat.succ j) fun j => ih j x a' as)) As)) Bs

/-- Keep the points number `n` from a sparse set; `s` is the number of the first one. -/
noncomputable def thin (D : ℕ) (l : Pl) : ℕ → ℕ → Pl :=
  Pl.rec (motive := fun _ => ℕ → ℕ → Pl) (fun _ _ => .nil)
    (fun p g _ ih s n => fn (Nat.succ s) fun s' => cond (Nat.beq s n)
      (.cons p g (fn (Nat.add s' (Nat.div s D)) fun n => ih s' n)) (ih s' n)) l

/-- Drop the points with key at most `X`. -/
noncomputable def dropP (X : ℕ) (l : Pl) : Pl :=
  Pl.rec (motive := fun _ => Pl) .nil (fun p g t ih => cond (Nat.ble p X) ih (.cons p g t)) l

noncomputable def lastG (l : Pl) : ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ) (fun d => d) (fun _ g _ ih _ => ih g) l

noncomputable def headP (l : Pl) : ℕ := Pl.rec (motive := fun _ => ℕ) S (fun p _ _ _ => p) l

/-- One point. -/
noncomputable def one (v g q acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  fn v fun v => cond (Nat.blt v q) (fn (Nat.add acc (Nat.mul g (Nat.sub q v))) fun acc => k v acc) (k q acc)

/-- Mean cost over all points of a list. -/
noncomputable def run (u : ℕ → ℕ) (gE : ℕ) (l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun q acc => Nat.add acc (Nat.mul q gE)) (fun p g _ ih q acc => one (u p) g q acc ih) l

/-- The same over `l` up to the key `pc`, then over `cs`. -/
noncomputable def run1 (u : ℕ → ℕ) (gE pc : ℕ) (cs l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
    (fun p g _ ih q acc => cond (Nat.blt p pc) (one (u p) g q acc ih) (run u gE cs q acc)) l

/-- The same with rows of the pair table. -/
noncomputable def run0 (u : ℕ → ℕ) (gE pc T : ℕ) (cs : Pl) (rs : List ℕ) : Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ → ℕ) (run1 u gE pc cs)
    (fun r _ ih l => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
      (fun p g t _ q acc => cond (Nat.blt p pc)
        (one (u p) g q acc fun q acc => one (Nat.mul (ent r T) 4096) g q acc (ih t)) (run u gE cs q acc)) l) rs

/-- The smaller of two bounds. -/
def mn (a q : ℕ) : ℕ := cond (Nat.ble a q) a q

/-- Fourth-moment numerator: `c ^ 4 E (a - N) ^ 4` for `a = mu + s / c`, `v = p (c - 1)`, the `- 6 v (n + m)` term dropped. -/
def qn (c1 p v s : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul (Nat.mul s s) (Nat.add (Nat.mul s s) (Nat.mul 6 v)))
      (Nat.mul v (Nat.add (Nat.mul (Nat.succ c1) (Nat.succ c1)) (Nat.add 12 (Nat.add (Nat.mul (Nat.mul 3 (Nat.add c1 2)) p) (Nat.mul 4 s))))))
    (Nat.mul v (Nat.add (Nat.mul 6 (Nat.succ c1)) (Nat.mul (Nat.mul 4 s) c1)))

/-- Fewer than `T` pairs, `X = (T - 1) c`, `c1 = c - 1`: the smaller of the one-sided Chebyshev bound and the
fourth-moment bound at shift `s = v / d`. -/
noncomputable def cheb (X c1 p : ℕ) : ℕ := cond (Nat.ble p X) W
  (fn (Nat.mul p c1) fun v => fn (Nat.sub p X) fun d => fn (Nat.div v d) fun s => fn (Nat.mul (Nat.add d s) (Nat.add d s)) fun e =>
    mn (Nat.succ (Nat.div (Nat.mul v W) (Nat.add v (Nat.mul d d)))) (Nat.succ (Nat.div (Nat.mul (qn c1 p v s) W) (Nat.mul e e))))

/-- Check the bounds `vs` for `T, ...`; each holds back to the one before.
The pair rows use zero-based index `T - 1`, so the test on `T` is inclusive. -/
noncomputable def cells (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl → Pl → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Pl → Pl → Bool) (fun _ _ _ _ => true)
    (fun v _ ih T pv l cs => fn (Nat.mul (Nat.pred T) c) fun X => fn (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
      (fun (l cs : Pl) => fn (headP cs) fun pc =>
        cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T (thresholds c)) (run0 (cheb X (Nat.pred c)) gE pc (Nat.pred T) cs rs G W 0) (run1 (cheb X (Nat.pred c)) gE pc cs l W 0))
          (Nat.mul v W)) (fn (Nat.add T (cond (Nat.blt T D) 1 (Nat.div T D))) fun T => ih T v l cs) false) false)
        (dropP X l) (dropP thr cs)) vs

/-- Expand: one entry for each `j`. `T` is the last index of the next cell, `k` copies of the value go up to it. -/
def expd (D : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | v :: vs, T, k => List.replicate k v ++ expd D vs (T + (if T < D then 1 else T / D)) (if T < D then 1 else T / D)

/-- Table from its cells: `j = 0`, then `1, 2, ...`. -/
def full (D : ℕ) (vs : List ℕ) : List ℕ := S :: expd D vs 1 1

/-- Rows of the pair table from two entries on. -/
def prow (b : ℕ) : List ℕ := (tab b).tail.tail

/-- Points from two entries on, for lists of at most `C`. -/
noncomputable def grid (key : ℕ → ℕ → ℕ) (z C : ℕ) (A B : List ℕ) : Pl :=
  pts key z (B.tail.take C) 1 (up z z) (A.getD 1 0) (A.tail.tail.take (C - 1))

/-- One level: matched bits `b`, tables `A`, `B` of the children with lists of at most `C`, cells `vs`.
Keep the dense grid through the last packed length `s` by adding `s^2 / 4 + 1`
to the product cutoff. At five bits, `s = 144` gives `5185`. -/
noncomputable def lev (z b C : ℕ) (A B vs : List ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => fn (lastG G 0) fun gE => cells (2 ^ b) gE 200 (match b with | 5 => 5185 | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
      (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)

end ShrincsGolfCandidate.Match.Cost

/-! Soundness of the cost evaluation. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

lemma S_pos : (0 : ℝ) < S := by norm_num [S]
lemma W_pos : (0 : ℝ) < W := by norm_num [W]

lemma up_ge {x y : ℝ} {a b : ℕ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x * S ≤ a) (hb : y * S ≤ b) : x * y * S ≤ up a b := by
  have h1 : (a * b : ℝ) ≤ S * (up a b : ℕ) := by
    have : a * b < S * (a * b / S + 1) := Nat.lt_mul_div_succ _ (by decide)
    exact_mod_cast this.le
  have h2 : x * S * (y * S) ≤ a * b := mul_le_mul ha hb (mul_nonneg hy S_pos.le) (Nat.cast_nonneg _)
  have : S * (x * y * S) ≤ (S : ℝ) * (up a b : ℕ) := by nlinarith
  exact le_of_mul_le_mul_left this S_pos

/-! ### Means over sparse points -/

section pts
variable (key : ℕ → ℕ → ℕ) (E : ℕ) (G P : ℕ → ℝ)

/-- Key of a length. -/
def Ky (s : ℕ) : ℕ := key ((s + 1) / 2) (s / 2)

/-- Points with growing keys, each with a bound for the cost. -/
def Okp : ℕ → Pl → Prop
  | _, .nil => True
  | p0, .cons p g t => (∃ s ≤ E, p = Ky key s ∧ G s * S ≤ g) ∧ p0 < p ∧ Okp p t

/-- All points `t, t + 1, ..., E`. -/
def Sq : ℕ → Pl → Prop
  | t, .nil => t = E + 1
  | t, .cons p g l => t ≤ E ∧ p = Ky key t ∧ G t * S ≤ g ∧ Sq (t + 1) l

/-- What is left of the sum. -/
noncomputable def Dd (s : ℕ) : ℝ := ∑ t ∈ Ico s E, P t * (G (t + 1) - G t)

def Inv (R s q acc : ℕ) : Prop := (acc : ℝ) + W * S * (Dd E G P s + q / W * G s) ≤ R

variable {key E G P}

lemma Okp.mono {p0 p1 : ℕ} (h : p0 ≤ p1) : ∀ {l}, Okp key E G p1 l → Okp key E G p0 l
  | .nil, _ => trivial
  | .cons _ _ _, ⟨a, b, c⟩ => ⟨a, h.trans_lt b, c⟩

lemma ok_head {p0 p : ℕ} : ∀ {l}, Okp key E G p0 l → p < headP l → Okp key E G p l
  | .nil, _, _ => trivial
  | .cons _ _ _, ⟨a, _, c⟩, h => ⟨a, h, c⟩

lemma dropP_ok (X : ℕ) : ∀ {l p0}, Okp key E G p0 l → Okp key E G p0 (dropP X l)
  | .nil, _, _ => trivial
  | .cons p g t, p0, h => by
    change Okp key E G p0 (cond (Nat.ble p X) (dropP X t) (.cons p g t))
    cases Nat.ble p X
    · exact h
    · exact dropP_ok X (h.2.2.mono h.2.1.le)

lemma Sq.okp (hK : ∀ s, 2 ≤ s → Ky key s < Ky key (s + 1)) : ∀ {l t p0}, 2 ≤ t → p0 < Ky key t → Sq key E G t l → Okp key E G p0 l
  | .nil, _, _, _, _, _ => trivial
  | .cons _ _ _, t, _, ht, hp, ⟨a, b, c, d⟩ => ⟨⟨t, a, b, c⟩, b ▸ hp, Sq.okp hK (by omega) (b ▸ hK t ht) d⟩

lemma thin_ok (hK : ∀ s, 2 ≤ s → Ky key s < Ky key (s + 1)) (D : ℕ) : ∀ {l t p0} (n : ℕ), 2 ≤ t → p0 < Ky key t →
    Sq key E G t l → Okp key E G p0 (thin D l t n)
  | .nil, _, _, _, _, _, _ => trivial
  | .cons p g l, t, p0, n, ht, hp, ⟨a, b, c, d⟩ => by
    change Okp key E G p0 (cond (Nat.beq t n) (.cons p g (thin D l (t + 1) (t + 1 + t / D))) (thin D l (t + 1) n))
    cases Nat.beq t n
    · exact thin_ok hK D n (by omega) (hp.trans (hK t ht)) d
    · exact ⟨⟨t, a, b, c⟩, b ▸ hp, thin_ok hK D _ (by omega) (b ▸ hK t ht) d⟩

lemma lastG_ok : ∀ {l t} (d : ℕ), Sq key E G t l → (G E * S ≤ d ∧ t = E + 1 ∨ t ≤ E) → G E * S ≤ lastG l d
  | .nil, t, d, h, h' => by
    have : t = E + 1 := h
    rcases h' with h' | h'
    · exact h'.1
    · omega
  | .cons p g l, t, d, ⟨a, _, c, e⟩, _ => by
    refine lastG_ok (l := l) g e ?_
    by_cases ht : t = E
    · subst ht; exact Or.inl ⟨c, rfl⟩
    · exact Or.inr (by omega)

variable (hG : ∀ t < E, G t ≤ G (t + 1)) (hP : ∀ s t, s ≤ t → P t ≤ P s)

include hG in
lemma G_mono {s t : ℕ} (h : s ≤ t) (ht : t ≤ E) : G s ≤ G t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih => exact (ih (by omega)).trans (hG t (by omega))

include hG hP in
lemma Dd_step {s s' : ℕ} (h : s ≤ s') (hs' : s' ≤ E) {c : ℝ} (hc : P s ≤ c) :
    Dd E G P s ≤ c * (G s' - G s) + Dd E G P s' := by
  unfold Dd
  rw [← sum_Ico_consecutive _ h hs']
  refine add_le_add_left ?_ _
  rw [← sum_Ico_sub G h, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mem_Ico] at ht
  exact mul_le_mul_of_nonneg_right ((hP s t ht.1).trans hc) (sub_nonneg.2 (hG t (by omega)))

include hG hP in
lemma one_ok {s s' v g q acc : ℕ} {k : ℕ → ℕ → ℕ} (h : s ≤ s') (hs' : s' ≤ E) (hq : P s ≤ q / W) (hv : P s' ≤ v / W)
    (hg : G s' * S ≤ g) (hk : ∀ s'' q' acc' : ℕ, s'' ≤ s' → P s'' ≤ q' / W → Inv E G P (k q' acc') s'' q' acc') :
    Inv E G P (one v g q acc k) s q acc := by
  have e : one v g q acc k = cond (Nat.blt v q) (k v (acc + g * (q - v))) (k q acc) := rfl
  rw [e]
  cases hb : Nat.blt v q
  · exact hk s q acc h hq
  · have hvq : v < q := Nat.le_of_ble_eq_true hb
    have h1 := hk s' v (acc + g * (q - v)) le_rfl hv
    have h2 := Dd_step hG hP h hs' hq
    unfold Inv at h1 ⊢
    refine le_trans ?_ h1
    have w := W_pos
    have h3 : W * S * Dd E G P s ≤ W * S * (q / W * (G s' - G s) + Dd E G P s') :=
      mul_le_mul_of_nonneg_left h2 (by have := S_pos; positivity)
    have h4 : (W : ℝ) * S * (q / W * (G s' - G s) + Dd E G P s') = q * (G s' * S) - q * (G s * S) + W * S * Dd E G P s' := by
      field_simp
    have h5 : (W : ℝ) * S * (q / W * G s) = q * (G s * S) := by field_simp
    have h6 : (W : ℝ) * S * (v / W * G s') = v * (G s' * S) := by field_simp
    have h7 : ((q : ℝ) - v) * (G s' * S) ≤ (q - v) * g :=
      mul_le_mul_of_nonneg_left hg (sub_nonneg.2 (by exact_mod_cast hvq.le))
    rw [mul_add, mul_add, h5, h6]
    push_cast [Nat.cast_sub hvq.le]
    nlinarith

variable {u : ℕ → ℕ} {gE : ℕ} (hu : ∀ s ≤ E, P s ≤ u (Ky key s) / W) (hE : G E * S ≤ gE)
  (hK' : ∀ s t, Ky key s < Ky key t → s ≤ t)

include hG hP hu hE hK' in
lemma run_ok : ∀ (l : Pl) (p0 s q acc : ℕ), Okp key E G p0 l → Ky key s ≤ p0 → s ≤ E → P s ≤ q / W →
    Inv E G P (run u gE l q acc) s q acc
  | .nil, p0, s, q, acc, _, _, hs, hq => by
    have h := Dd_step hG hP hs le_rfl hq
    have e : run u gE .nil q acc = acc + q * gE := rfl
    have e2 : Dd E G P E = 0 := by simp [Dd]
    have w := W_pos
    rw [e2, add_zero] at h
    unfold Inv
    rw [e]; push_cast
    have h3 : (W : ℝ) * S * (Dd E G P s + q / W * G s) ≤ W * S * (q / W * G E) :=
      mul_le_mul_of_nonneg_left (by linarith) (by have := S_pos; positivity)
    have h4 : (W : ℝ) * S * (q / W * G E) = q * (G E * S) := by field_simp
    have h5 : (q : ℝ) * (G E * S) ≤ q * gE := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
    linarith
  | .cons p g t, p0, s, q, acc, ⟨⟨s', a, b, c⟩, d, e⟩, hp, hs, hq => by
    have hss : s ≤ s' := hK' s s' (by rw [← b]; omega)
    refine one_ok hG hP (s' := s') hss a hq (by rw [b]; exact hu s' a) c fun s'' q' acc' h1 h2 => ?_
    by_cases h3 : Ky key s'' ≤ p
    · exact run_ok t p s'' q' acc' e h3 (by omega) h2
    · exact absurd (hK' s' s'' (by rw [← b]; omega)) (by
        intro h4
        have : s'' = s' := by omega
        exact h3 (by rw [this, b]))

include hG hP hu hE hK' in
lemma run1_ok (cs : Pl) : ∀ (l : Pl) (p0 s q acc : ℕ), Okp key E G p0 l → Okp key E G p0 cs → Ky key s ≤ p0 → s ≤ E →
    P s ≤ q / W → Inv E G P (run1 u gE (headP cs) cs l q acc) s q acc
  | .nil, p0, s, q, acc, _, hc, hp, hs, hq => run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
  | .cons p g t, p0, s, q, acc, ⟨⟨s', a, b, c⟩, d, e⟩, hc, hp, hs, hq => by
    change Inv E G P (cond (Nat.blt p (headP cs)) (one (u p) g q acc (run1 u gE (headP cs) cs t)) (run u gE cs q acc)) s q acc
    cases hb : Nat.blt p (headP cs)
    · exact run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
    · have hc' := ok_head hc (Nat.le_of_ble_eq_true hb)
      have hss : s ≤ s' := hK' s s' (by rw [← b]; omega)
      refine one_ok hG hP (s' := s') hss a hq (by rw [b]; exact hu s' a) c fun s'' q' acc' h1 h2 => ?_
      by_cases h3 : Ky key s'' ≤ p
      · exact run1_ok cs t p s'' q' acc' e hc' h3 (by omega) h2
      · exact absurd (hK' s' s'' (by rw [← b]; omega)) (by
          intro h4
          have : s'' = s' := by omega
          exact h3 (by rw [this, b]))

/-- Rows for the lengths `t, t + 1, ...`. -/
def Rw (P : ℕ → ℝ) (T : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | t, r :: rs => P t ≤ (ent r T * 4096 : ℕ) / W ∧ Rw P T (t + 1) rs

include hG hP hu hE hK' in
lemma run0_ok (hK : ∀ s, 2 ≤ s → Ky key s < Ky key (s + 1)) (T : ℕ) (cs : Pl) : ∀ (rs : List ℕ) (l : Pl) (t p0 s q acc : ℕ), Rw P T t rs →
    2 ≤ t → Sq key E G t l → p0 < Ky key t → Okp key E G p0 cs → Ky key s ≤ p0 → s ≤ E →
    P s ≤ q / W → Inv E G P (run0 u gE (headP cs) T cs rs l q acc) s q acc
  | [], l, t, p0, s, q, acc, _, ht, hl, hpt, hc, hp, hs, hq =>
    run1_ok hG hP hu hE hK' cs l p0 s q acc (hl.okp hK ht hpt) hc hp hs hq
  | r :: rs, .nil, t, p0, s, q, acc, _, ht, hl, hpt, hc, hp, hs, hq => run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
  | r :: rs, .cons p g l, t, p0, s, q, acc, hr, ht, ⟨a, b, c, e⟩, hpt, hc, hp, hs, hq => by
    change Inv E G P (cond (Nat.blt p (headP cs)) (one (u p) g q acc fun q acc => one (ent r T * 4096) g q acc
      (run0 u gE (headP cs) T cs rs l)) (run u gE cs q acc)) s q acc
    cases hb : Nat.blt p (headP cs)
    · exact run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
    · have hc' := ok_head hc (Nat.le_of_ble_eq_true hb)
      have hss : s ≤ t := hK' s t (by omega)
      refine one_ok hG hP (s' := t) hss a hq (by rw [b]; exact hu t a) c fun s1 q1 acc1 h1 h2 => ?_
      refine one_ok hG hP (s' := t) h1 a h2 hr.1 c fun s2 q2 acc2 h3 h4 => ?_
      have h5 : Ky key s2 ≤ p := by
        by_contra h
        have h6 := hK' t s2 (by omega)
        have : s2 = t := by omega
        exact h (by rw [this, b])
      exact run0_ok hK T cs rs l (t + 1) p s2 q2 acc2 hr.2 (by omega) e (b ▸ hK t ht) hc' h5 (by omega) h4

end pts

/-! ### The grid -/

/-- Cost of `s` entries, from the tables of the children. -/
noncomputable def cost (z : ℝ) (A B : List ℕ) (s : ℕ) : ℝ :=
  z ^ s * ((A.getD ((s + 1) / 2) 0 : ℝ) / S * ((B.getD (s / 2) 0 : ℝ) / S))

lemma cost_ge {z : ℝ} (hz : 0 ≤ z) {A B : List ℕ} {s x : ℕ} (hx : z ^ s * S ≤ x) :
    cost z A B s * S ≤ up (up x (A.getD ((s + 1) / 2) 0)) (B.getD (s / 2) 0) := by
  have := S_pos
  unfold cost
  rw [← mul_assoc]
  refine up_ge (by positivity) (by positivity) (up_ge (by positivity) (by positivity) hx ?_) ?_
  · rw [div_mul_cancel₀ _ this.ne']
  · rw [div_mul_cancel₀ _ this.ne']

lemma pts_ok (key : ℕ → ℕ → ℕ) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * S ≤ zn) (A B : List ℕ) (C : ℕ) :
    ∀ (Bs : List ℕ) (j x : ℕ) (As : List ℕ), z ^ (2 * j) * S ≤ x → Bs.length + j = C + 1 → As.length + (j + 1) = C + 1 →
      (∀ i < Bs.length, Bs.getD i 0 = B.getD (j + i) 0) → (∀ i < As.length, As.getD i 0 = A.getD (j + 1 + i) 0) →
      Sq key (2 * C) (cost z A B) (2 * j) (pts key zn Bs j x (A.getD j 0) As)
  | [], j, x, As, _, h1, h2, _, _ => by simp at h1; omega
  | b :: Bs, j, x, As, hx, h1, h2, hB, hA => by
    have hb : b = B.getD j 0 := by simpa using hB 0 (by simp)
    have g1 := cost_ge (A := A) (B := B) hz hx
    rw [show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega, ← hb] at g1
    simp only [List.length_cons] at h1
    refine ⟨by omega, by rw [Ky, show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega], g1, ?_⟩
    cases As with
    | nil =>
      simp only [List.length_nil] at h2
      change 2 * j + 1 = 2 * C + 1
      omega
    | cons a As =>
      simp only [List.length_cons] at h2
      have ha : a = A.getD (j + 1) 0 := by simpa using hA 0 (by simp)
      have hx1 : z ^ (2 * j + 1) * S ≤ up x zn := by
        rw [pow_succ]; exact up_ge (by positivity) hz hx hzn
      have hx2 : z ^ (2 * (j + 1)) * S ≤ up (up x zn) zn := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ]; exact up_ge (by positivity) hz hx1 hzn
      have g2 := cost_ge (A := A) (B := B) hz hx1
      rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega, ← hb, ← ha] at g2
      refine ⟨by omega, by rw [Ky, show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega], g2, ?_⟩
      have := pts_ok key hz hzn A B C Bs (j + 1) _ As hx2 (by omega) (by omega)
        (fun i hi => by
          have := hB (i + 1) (by simpa using hi)
          rw [List.getD_cons_succ] at this
          rw [this]; congr 1; ring)
        (fun i hi => by
          have := hA (i + 1) (by simpa using hi)
          rw [List.getD_cons_succ] at this
          rw [this]; congr 1; ring)
      rw [← ha] at this
      exact this

lemma grid_ok (key : ℕ → ℕ → ℕ) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * S ≤ zn) {A B : List ℕ} {C : ℕ}
    (hC : 0 < C) (hA : C < A.length) (hB : C < B.length) :
    Sq key (2 * C) (cost z A B) 2 (grid key zn C A B) := by
  have t : ∀ (L : List ℕ) (k n i : ℕ), i < n → ((L.drop k).take n).getD i 0 = L.getD (k + i) 0 := by
    intro L k n i hi
    simp [List.getD_eq_getElem?_getD, hi]
  refine pts_ok key hz hzn A B C _ 1 _ _ ?_ ?_ ?_ ?_ ?_
  · rw [mul_one, pow_two]; exact up_ge hz hz hzn hzn
  · simp; omega
  · simp; omega
  · intro i hi
    rw [← List.drop_one]
    exact t B 1 C i (by simp at hi; omega)
  · intro i hi
    rw [← List.drop_one, ← List.drop_one, List.drop_drop]
    exact t A 2 (C - 1) i (by simp at hi; omega)

end ShrincsGolfCandidate.Match.Cost

end

section
-- (merged from ShrincsGolfCandidate/Match/SearchQuart.lean)
/-! Third and fourth central moments of the pair count, and the fourth-moment tail bound
(Markov on `(a - cnt) ^ 4`), a sharper cell than `cantelli` away from the mean. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

section
variable {R : Type*} [Fintype R] [Nonempty R]

/-- Split off the first entry of a list. -/
lemma ex_cons (n : ℕ) (F : (Fin (n + 1) → R) → ℝ) :
    𝔼 f : Fin (n + 1) → R, F f = 𝔼 x : R, 𝔼 f : Fin n → R, F (Fin.cons x f) := by
  rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n + 1) => R), ex_prod]
  refine expect_congr rfl fun x _ => expect_congr rfl fun f _ => ?_
  simp [Fin.consEquiv]

/-- Third and fourth moments of a sum of independent centred terms. -/
lemma iid_34 (h : R → ℝ) (h0 : 𝔼 r, h r = 0) : ∀ n : ℕ,
    𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 3 = n * 𝔼 r, h r ^ 3 ∧
    𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 4 = n * 𝔼 r, h r ^ 4 + 3 * n * ((n : ℝ) - 1) * (𝔼 r, h r ^ 2) ^ 2
  | 0 => by simp
  | n + 1 => by
    obtain ⟨a1, a2⟩ := iid_sq h h0 n
    obtain ⟨a3, a4⟩ := iid_34 h h0 n
    have sp : ∀ F : ℝ → ℝ, 𝔼 f : Fin (n + 1) → R, F (∑ i, h (f i))
        = 𝔼 x : R, 𝔼 f : Fin n → R, F (h x + ∑ i, h (f i)) := by
      intro F
      rw [ex_cons n]
      refine expect_congr rfl fun x _ => expect_congr rfl fun f _ => ?_
      rw [Fin.sum_univ_succ]; simp
    constructor
    · rw [sp fun x => x ^ 3]
      have e : ∀ x : R, 𝔼 f : Fin n → R, (h x + ∑ i, h (f i)) ^ 3
          = h x ^ 3 + (3 * (n * 𝔼 r, h r ^ 2)) * h x + n * 𝔼 r, h r ^ 3 := by
        intro x
        have : ∀ f : Fin n → R, (h x + ∑ i, h (f i)) ^ 3
            = h x ^ 3 + (3 * h x ^ 2) * ∑ i, h (f i) + (3 * h x) * (∑ i, h (f i)) ^ 2 + (∑ i, h (f i)) ^ 3 :=
          fun f => by ring
        simp only [this]
        rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect,
          ← mul_expect, a1, a2, a3]
        ring
      simp only [e]
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect, h0, Fintype.expect_const]
      push_cast; ring
    · rw [sp fun x => x ^ 4]
      have e : ∀ x : R, 𝔼 f : Fin n → R, (h x + ∑ i, h (f i)) ^ 4
          = h x ^ 4 + (6 * (n * 𝔼 r, h r ^ 2)) * h x ^ 2 + (4 * (n * 𝔼 r, h r ^ 3)) * h x +
            (n * 𝔼 r, h r ^ 4 + 3 * n * ((n : ℝ) - 1) * (𝔼 r, h r ^ 2) ^ 2) := by
        intro x
        have : ∀ f : Fin n → R, (h x + ∑ i, h (f i)) ^ 4
            = h x ^ 4 + (4 * h x ^ 3) * ∑ i, h (f i) + (6 * h x ^ 2) * (∑ i, h (f i)) ^ 2 +
              (4 * h x) * (∑ i, h (f i)) ^ 3 + (∑ i, h (f i)) ^ 4 :=
          fun f => by ring
        simp only [this]
        rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, expect_add_distrib, Fintype.expect_const,
          ← mul_expect, ← mul_expect, ← mul_expect, a1, a2, a3, a4]
        ring
      simp only [e]
      rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, h0,
        Fintype.expect_const]
      push_cast; ring
end

section
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

/-- Centred indicator of `x = r`. -/
noncomputable def kk (r x : R) : ℝ := (if x = r then (1 : ℝ) else 0) - 1 / Fintype.card R

lemma card_ne : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

lemma kk_ex (r : R) : 𝔼 x, kk r x = 0 := by
  simp only [kk]; rw [expect_sub_distrib, ex_hit, Fintype.expect_const, sub_self]

lemma kk_pow (r : R) (j : ℕ) : 𝔼 x, kk r x ^ j =
    1 / Fintype.card R * (1 - 1 / Fintype.card R) ^ j + (1 - 1 / Fintype.card R) * (-(1 / Fintype.card R)) ^ j := by
  have hc := card_ne (R := R)
  have : ∀ x, kk r x ^ j = ((1 - 1 / Fintype.card R) ^ j - (-(1 / (Fintype.card R : ℝ))) ^ j) *
      (if x = r then (1 : ℝ) else 0) + (-(1 / (Fintype.card R : ℝ))) ^ j := by
    intro x; simp only [kk]; split_ifs <;> ring
  simp only [this]
  rw [expect_add_distrib, ← mul_expect, ex_hit, Fintype.expect_const]
  ring

lemma kk_sum (x : R) : ∑ r, kk r x = 0 := by
  have hc := card_ne (R := R)
  simp only [kk, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

lemma kk_sq_sum (x : R) : ∑ r, kk r x ^ 2 = 1 - 1 / Fintype.card R := by
  have hc := card_ne (R := R)
  have : ∀ r, kk r x ^ 2 = (1 - 2 / Fintype.card R) * (if x = r then (1 : ℝ) else 0) + 1 / (Fintype.card R : ℝ) ^ 2 := by
    intro r; simp only [kk]; split_ifs <;> ring
  simp only [this]
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

/-- Centred count of `r` in a list. -/
noncomputable def Sg {m : ℕ} (r : R) (g : Fin m → R) : ℝ := ∑ j, kk r (g j)
/-- Sum of the squared centred counts. -/
noncomputable def Qg {m : ℕ} (g : Fin m → R) : ℝ := ∑ r, Sg r g ^ 2

lemma Sg_sum {m : ℕ} (g : Fin m → R) : ∑ r, Sg r g = 0 := by
  unfold Sg; rw [sum_comm]; simp [kk_sum]

lemma Sg_cons {m : ℕ} (x : R) (g : Fin m → R) (r : R) : Sg r (Fin.cons x g : Fin (m + 1) → R) = kk r x + Sg r g := by
  unfold Sg; rw [Fin.sum_univ_succ]; simp

lemma Qg_cons {m : ℕ} (x : R) (g : Fin m → R) :
    Qg (Fin.cons x g : Fin (m + 1) → R) = (1 - 1 / Fintype.card R) + 2 * Sg x g + Qg g := by
  have h1 : ∑ r, kk r x * Sg r g = Sg x g := by
    have : ∀ r, kk r x * Sg r g = (if x = r then Sg r g else 0) - 1 / Fintype.card R * Sg r g := by
      intro r; simp only [kk]; split_ifs <;> ring
    simp only [this]
    rw [sum_sub_distrib, ← mul_sum, Sg_sum, mul_zero, sub_zero]
    simp
  unfold Qg
  simp only [Sg_cons]
  have : ∀ r, (kk r x + Sg r g) ^ 2 = kk r x ^ 2 + 2 * (kk r x * Sg r g) + Sg r g ^ 2 := fun r => by ring
  simp only [this]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, kk_sq_sum, h1]

lemma Sg_ex {m : ℕ} (g : Fin m → R) : 𝔼 x, Sg x g = 0 := by
  rw [Fintype.expect_eq_sum_div_card, Sg_sum, zero_div]

lemma Sg_ex2 {m : ℕ} (g : Fin m → R) : 𝔼 x, Sg x g ^ 2 = Qg g / Fintype.card R := by
  rw [Fintype.expect_eq_sum_div_card]; rfl

/-- First two moments of `Qg`. -/
lemma Qg_mom : ∀ m : ℕ, 𝔼 g : Fin m → R, Qg g = m * (1 - 1 / Fintype.card R) ∧
    𝔼 g : Fin m → R, Qg g ^ 2 = (m : ℝ) ^ 2 * (1 - 1 / Fintype.card R) ^ 2 +
      2 * m * ((m : ℝ) - 1) * (1 / Fintype.card R) * (1 - 1 / Fintype.card R)
  | 0 => by simp [Qg, Sg]
  | m + 1 => by
    obtain ⟨a1, a2⟩ := Qg_mom m
    have hc := card_ne (R := R)
    set q : ℝ := 1 - 1 / Fintype.card R with hq
    constructor
    · rw [ex_cons m, expect_comm]
      have e : ∀ g : Fin m → R, 𝔼 x, Qg (Fin.cons x g : Fin (m + 1) → R) = q + Qg g := by
        intro g
        simp only [Qg_cons]
        rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, Fintype.expect_const, ← mul_expect, Sg_ex]
        ring
      simp only [e]
      rw [expect_add_distrib, Fintype.expect_const, a1]
      push_cast; ring
    · rw [ex_cons m, expect_comm]
      have e : ∀ g : Fin m → R, 𝔼 x, Qg (Fin.cons x g : Fin (m + 1) → R) ^ 2
          = q ^ 2 + (2 * q + 4 / Fintype.card R) * Qg g + Qg g ^ 2 := by
        intro g
        simp only [Qg_cons, ← hq]
        have : ∀ x, (q + 2 * Sg x g + Qg g) ^ 2 = 4 * Sg x g ^ 2 + (4 * q + 4 * Qg g) * Sg x g + (q + Qg g) ^ 2 :=
          fun x => by ring
        simp only [this]
        rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, Sg_ex, Sg_ex2, Fintype.expect_const]
        field_simp; ring
      simp only [e]
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, a1, a2]
      push_cast; ring

/-- The pair count, centred: a sum over the first list of the centred counts in the second. -/
lemma cnt_center (n m : ℕ) (p : (Fin n → R) × (Fin m → R)) :
    (cnt p.1 p.2 : ℝ) - n * m / Fintype.card R = ∑ i, Sg (p.1 i) p.2 := by
  have : (cnt p.1 p.2 : ℝ) = ∑ i, ∑ j, if p.2 j = p.1 i then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if p.2 j = p.1 i then (1 : ℝ) else 0), sum_boole]
    simp only [cnt, eq_comm]
  simp only [Sg, kk, sum_sub_distrib, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Third and fourth central moments of the pair count.** -/
theorem cnt_m34 (n m : ℕ) :
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 3 =
      n * (m * 𝔼 x, kk (Classical.arbitrary R) x ^ 3) ∧
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 4 =
      n * (m * 𝔼 x, kk (Classical.arbitrary R) x ^ 4 + 3 * m * ((m : ℝ) - 1) * (𝔼 x, kk (Classical.arbitrary R) x ^ 2) ^ 2) +
      3 * n * ((n : ℝ) - 1) * (𝔼 g : Fin m → R, Qg g ^ 2) / (Fintype.card R : ℝ) ^ 2 := by
  have hc := card_ne (R := R)
  have sw : ∀ F : (Fin n → R) × (Fin m → R) → ℝ, 𝔼 p, F p = 𝔼 g, 𝔼 f, F (f, g) := fun F => by
    rw [ex_prod, expect_comm]
  have h0 : ∀ g : Fin m → R, 𝔼 r, Sg r g = 0 := Sg_ex
  have kc : ∀ (j : ℕ) (r : R), 𝔼 x, kk r x ^ j = 𝔼 x, kk (Classical.arbitrary R) x ^ j := fun j r => by
    rw [kk_pow, kk_pow]
  have inner : ∀ (j : ℕ) (r : R), 𝔼 g : Fin m → R, (∑ i, kk r (g i)) ^ 3 = m * 𝔼 x, kk r x ^ 3 ∧
      𝔼 g : Fin m → R, (∑ i, kk r (g i)) ^ 4 = m * 𝔼 x, kk r x ^ 4 + 3 * m * ((m : ℝ) - 1) * (𝔼 x, kk r x ^ 2) ^ 2 :=
    fun _ r => iid_34 (kk r) (kk_ex r) m
  simp only [cnt_center]
  constructor
  · rw [sw]
    have : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (∑ i, Sg (f i) g) ^ 3 = n * 𝔼 r, Sg r g ^ 3 :=
      fun g => (iid_34 (fun r => Sg r g) (h0 g) n).1
    simp only [this]
    rw [← mul_expect, expect_comm]
    have e : ∀ r : R, 𝔼 g : Fin m → R, Sg r g ^ 3 = m * 𝔼 x, kk (Classical.arbitrary R) x ^ 3 := fun r => by
      rw [← kc 3 r]; exact (inner 0 r).1
    simp only [e, Fintype.expect_const]
  · rw [sw]
    have : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (∑ i, Sg (f i) g) ^ 4 =
        n * 𝔼 r, Sg r g ^ 4 + 3 * n * ((n : ℝ) - 1) * (Qg g / Fintype.card R) ^ 2 := fun g => by
      rw [(iid_34 (fun r => Sg r g) (h0 g) n).2, Sg_ex2]
    simp only [this]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, expect_comm]
    have e : ∀ r : R, 𝔼 g : Fin m → R, Sg r g ^ 4 = m * 𝔼 x, kk (Classical.arbitrary R) x ^ 4 +
        3 * m * ((m : ℝ) - 1) * (𝔼 x, kk (Classical.arbitrary R) x ^ 2) ^ 2 := fun r => by
      rw [← kc 4 r, ← kc 2 r]; exact (inner 0 r).2
    simp only [e, Fintype.expect_const]
    have : ∀ g : Fin m → R, (Qg g / Fintype.card R) ^ 2 = Qg g ^ 2 / (Fintype.card R : ℝ) ^ 2 := fun g => by ring
    simp only [this]
    rw [← expect_div]
    ring

/-- The moments in closed form. -/
theorem cnt_m34_closed (n m : ℕ) :
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 3 =
      n * m * (Fintype.card R - 1) * (Fintype.card R - 2) / (Fintype.card R : ℝ) ^ 3 ∧
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 4 =
      n * m * (Fintype.card R - 1) * ((Fintype.card R : ℝ) ^ 2 - 6 * Fintype.card R + 12 +
        3 * (Fintype.card R + 1) * (n * m) - 6 * (n + m)) / (Fintype.card R : ℝ) ^ 4 := by
  have hc := card_ne (R := R)
  obtain ⟨e3, e4⟩ := cnt_m34 (R := R) n m
  obtain ⟨-, q2⟩ := Qg_mom (R := R) m
  rw [e3, e4, q2, kk_pow, kk_pow, kk_pow]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **Fourth-moment tail bound** for fewer than `T` pairs, any shift `a > T - 1`. -/
theorem quart_tail (n m T : ℕ) (a : ℝ) (ha : (T : ℝ) - 1 < a) :
    pT R n m T * (a - T + 1) ^ 4 ≤ 𝔼 p : (Fin n → R) × (Fin m → R), (a - cnt p.1 p.2) ^ 4 ∧
    𝔼 p : (Fin n → R) × (Fin m → R), (a - cnt p.1 p.2) ^ 4 =
      (a - n * m / Fintype.card R) ^ 4 +
      6 * (a - n * m / Fintype.card R) ^ 2 * (n * m / Fintype.card R * (1 - 1 / Fintype.card R)) -
      4 * (a - n * m / Fintype.card R) * (n * m * (Fintype.card R - 1) * (Fintype.card R - 2) / (Fintype.card R : ℝ) ^ 3) +
      n * m * (Fintype.card R - 1) * ((Fintype.card R : ℝ) ^ 2 - 6 * Fintype.card R + 12 +
        3 * (Fintype.card R + 1) * (n * m) - 6 * (n + m)) / (Fintype.card R : ℝ) ^ 4 := by
  classical
  obtain ⟨h1, h2⟩ := cnt_var (R := R) n m
  obtain ⟨h3, h4⟩ := cnt_m34_closed (R := R) n m
  set μ : ℝ := n * m / Fintype.card R
  have hd : 0 < a - T + 1 := by linarith
  constructor
  · rw [pT, pr, expect_mul]
    refine ex_le_ex fun p => ?_
    split_ifs with h
    · rw [one_mul]
      have : (cnt p.1 p.2 : ℝ) + 1 ≤ T := by exact_mod_cast h
      exact pow_le_pow_left₀ hd.le (by linarith) 4
    · rw [zero_mul]; positivity
  · have e : ∀ p : (Fin n → R) × (Fin m → R), (a - cnt p.1 p.2) ^ 4 =
        (a - μ) ^ 4 - (4 * (a - μ) ^ 3) * ((cnt p.1 p.2 : ℝ) - μ) + (6 * (a - μ) ^ 2) * ((cnt p.1 p.2 : ℝ) - μ) ^ 2 -
          (4 * (a - μ)) * ((cnt p.1 p.2 : ℝ) - μ) ^ 3 + ((cnt p.1 p.2 : ℝ) - μ) ^ 4 := fun p => by ring
    simp only [e]
    rw [expect_add_distrib, expect_sub_distrib, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
      ← mul_expect, ← mul_expect, ← mul_expect, h1, h2, h3, h4]
    ring
end

end ShrincsGolfCandidate.Match
end

section
-- (merged from ShrincsGolfCandidate/Match/CostLevel.lean)
/-! One level of the cost recursion: a passed check `lev` gives the table of a node from the tables of its children. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

/-- Chance of fewer than `T` pairs after `s` entries. -/
noncomputable def pr2 (b T s : ℕ) : ℝ := pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T

lemma pr2_anti (b T : ℕ) : ∀ s t, s ≤ t → pr2 b T t ≤ pr2 b T s := fun _ _ h => Pair.pT_anti h T
lemma pr2_le (b T s : ℕ) : pr2 b T s ≤ 1 := pr_le_one _
lemma pr2_nonneg (b T s : ℕ) : 0 ≤ pr2 b T s := pr_nonneg _
lemma pr2_mono (b s : ℕ) {T T' : ℕ} (h : T ≤ T') : pr2 b T s ≤ pr2 b T' s := pr_mono fun _ hp => lt_of_lt_of_le hp h

lemma Kmul_lt (s : ℕ) (h : 2 ≤ s) : Ky Nat.mul s < Ky Nat.mul (s + 1) := by
  unfold Ky
  have e : (s + 1) / 2 = (s + 1 + 1) / 2 ∧ s / 2 < (s + 1) / 2 ∨ (s + 1) / 2 < (s + 1 + 1) / 2 ∧ s / 2 = (s + 1) / 2 := by omega
  have h1 : 0 < s / 2 := by omega
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a]; exact Nat.mul_lt_mul_of_pos_left b (by omega)
  · exact Nat.mul_lt_mul_of_lt_of_le a b.le (by omega)

lemma Kmul_le (s t : ℕ) (h : Ky Nat.mul s < Ky Nat.mul t) : s ≤ t := by
  by_contra hc
  exact absurd (Nat.mul_le_mul (show (t + 1) / 2 ≤ (s + 1) / 2 by omega) (show t / 2 ≤ s / 2 by omega)) (not_le.2 h)

lemma sub_cast_le (A B : ℕ) : (A : ℝ) - B ≤ ((A - B : ℕ) : ℝ) := by
  rcases le_total B A with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]; exact_mod_cast h

/-- The fourth-moment cell, any shift `σ`. -/
lemma quart_ok (b T s σ : ℕ) (hT : 1 ≤ T) (hlt : (T - 1) * 2 ^ b < Ky Nat.mul s) :
    pr2 b T s * ((Ky Nat.mul s - (T - 1) * 2 ^ b + σ : ℕ) : ℝ) ^ 4
      ≤ (qn (2 ^ b - 1) (Ky Nat.mul s) (Ky Nat.mul s * (2 ^ b - 1)) σ : ℕ) := by
  set p := Ky Nat.mul s with hp
  set X := (T - 1) * 2 ^ b with hX
  set n := (s + 1) / 2
  set m := s / 2
  set c : ℝ := (2 : ℝ) ^ b with hc
  have c0 : (0 : ℝ) < c := by positivity
  have c1 : (1 : ℝ) ≤ c := one_le_pow₀ (by norm_num)
  have pc : (p : ℝ) = n * m := by rw [hp, Ky]; exact Nat.cast_mul _ _
  have Xc : (X : ℝ) = (T - 1) * c := by rw [hX, hc]; push_cast [Nat.cast_sub hT]; ring
  have hlt' : (X : ℝ) < p := by exact_mod_cast hlt
  have ha : (T : ℝ) - 1 < (p + σ) / c := by
    rw [lt_div_iff₀ c0, ← Xc]; have : (0 : ℝ) ≤ σ := Nat.cast_nonneg _; linarith
  obtain ⟨h1, h2⟩ := quart_tail (R := Fin (2 ^ b)) n m T ((p + σ) / c) ha
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  rw [← hc] at h2
  have e1 : ((p - X + σ : ℕ) : ℝ) = (p : ℝ) - X + σ := by push_cast [Nat.cast_sub hlt.le]; ring
  have cm : ((2 ^ b - 1 : ℕ) : ℝ) = c - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, hc]; push_cast; ring
  have key : pr2 b T s * ((p : ℝ) - X + σ) ^ 4 = c ^ 4 * (pT (Fin (2 ^ b)) n m T * ((p + σ) / c - T + 1) ^ 4) := by
    rw [Xc]; unfold pr2; field_simp; ring
  have hF : c ^ 4 * ((((p : ℝ) + σ) / c - n * m / c) ^ 4 +
      6 * (((p : ℝ) + σ) / c - n * m / c) ^ 2 * (n * m / c * (1 - 1 / c)) -
      4 * (((p : ℝ) + σ) / c - n * m / c) * (n * m * (c - 1) * (c - 2) / c ^ 3) +
      n * m * (c - 1) * (c ^ 2 - 6 * c + 12 + 3 * (c + 1) * (n * m) - 6 * (n + m)) / c ^ 4) =
      (σ : ℝ) ^ 4 + 6 * σ ^ 2 * (p * (c - 1)) - 4 * σ * (p * (c - 1)) * (c - 2) +
        p * (c - 1) * (c ^ 2 - 6 * c + 12 + 3 * (c + 1) * p) - 6 * (p * (c - 1)) * (n + m) := by
    rw [pc]; field_simp; ring
  have hnm : (0 : ℝ) ≤ 6 * (p * (c - 1)) * (n + m) := by
    have : (0 : ℝ) ≤ c - 1 := by linarith
    positivity
  have hq : (σ : ℝ) ^ 4 + 6 * σ ^ 2 * (p * (c - 1)) - 4 * σ * (p * (c - 1)) * (c - 2) +
      p * (c - 1) * (c ^ 2 - 6 * c + 12 + 3 * (c + 1) * p) ≤ (qn (2 ^ b - 1) p (p * (2 ^ b - 1)) σ : ℕ) := by
    generalize hk : 2 ^ b - 1 = k at cm ⊢
    unfold qn
    refine le_trans (le_of_eq ?_) (sub_cast_le _ _)
    simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    push_cast
    rw [cm]; ring
  rw [e1, key]
  calc c ^ 4 * (pT (Fin (2 ^ b)) n m T * ((p + σ) / c - T + 1) ^ 4) ≤ c ^ 4 * _ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [h2]
    _ ≤ _ := by rw [hF]; linarith

lemma cheb_eq (X c1 p : ℕ) : cheb X c1 p = cond (Nat.ble p X) W
      (mn (p * c1 * W / (p * c1 + (p - X) * (p - X)) + 1)
        (qn c1 p (p * c1) (p * c1 / (p - X)) * W /
            ((p - X + p * c1 / (p - X)) * (p - X + p * c1 / (p - X)) *
              ((p - X + p * c1 / (p - X)) * (p - X + p * c1 / (p - X)))) + 1)) := rfl

lemma cell_pick (P : ℝ) (x y : ℕ) (hx : P ≤ (x : ℝ) / W) (hy : P ≤ (y : ℝ) / W) :
    P ≤ ((cond false W (mn x y) : ℕ) : ℝ) / W := by
  unfold mn; cases Nat.ble x y
  · exact hy
  · exact hx

lemma cheb_ok (b T s : ℕ) (hT : 1 ≤ T) :
    pr2 b T s ≤ (cheb ((T - 1) * 2 ^ b) (2 ^ b - 1) (Ky Nat.mul s) : ℕ) / W := by
  set p := Ky Nat.mul s with hp
  set X := (T - 1) * 2 ^ b with hX
  have w := W_pos
  rw [cheb_eq]
  cases hb : Nat.ble p X
  · have hlt : X < p := by
      by_contra h
      rw [Nat.ble_eq_true_of_le (not_lt.1 h)] at hb; cases hb
    have c0 : (0 : ℝ) < 2 ^ b := by positivity
    have pc : (p : ℝ) = ((s + 1) / 2 : ℕ) * (s / 2 : ℕ) := by rw [hp, Ky]; exact Nat.cast_mul _ _
    have Xc : (X : ℝ) = (T - 1) * 2 ^ b := by rw [hX]; push_cast [Nat.cast_sub hT]; ring
    have hlt' : (X : ℝ) < p := by exact_mod_cast hlt
    set v : ℕ := p * (2 ^ b - 1) with hv
    set d : ℕ := p - X with hd
    have hA : pr2 b T s ≤ ((v * W / (v + d * d) + 1 : ℕ) : ℝ) / W := by
      have hc := cantelli (R := Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T (p / 2 ^ b) (p / 2 ^ b * (1 - 1 / 2 ^ b))
        (by rw [pc]; simp) (by simp) (by rw [lt_div_iff₀ c0, ← Xc]; exact hlt')
      have vc : (v : ℝ) = p * (2 ^ b - 1) := by
        rw [hv]; push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := b))]; ring
      have dc : (d : ℝ) = p - X := by rw [hd, Nat.cast_sub hlt.le]
      have d0 : 0 < d * d := Nat.mul_pos (by omega) (by omega)
      have d0' : (0 : ℝ) < v + d * d := by exact_mod_cast Nat.add_pos_right v d0
      have e1 : (p : ℝ) / 2 ^ b * (1 - 1 / 2 ^ b) / (p / 2 ^ b * (1 - 1 / 2 ^ b) + (p / 2 ^ b - T + 1) ^ 2) = v / (v + d * d) := by
        have : (p : ℝ) / 2 ^ b - T + 1 = d / 2 ^ b := by rw [dc, Xc]; field_simp; ring
        have h2 : (p : ℝ) / 2 ^ b * (1 - 1 / 2 ^ b) = v / (2 ^ b) ^ 2 := by rw [vc]; field_simp
        rw [this, h2, div_pow, ← add_div, div_div_div_cancel_right₀ (by positivity), pow_two (d : ℝ)]
      rw [e1] at hc
      refine hc.trans ?_
      have h3 : v * W < (v + d * d) * (v * W / (v + d * d) + 1) := Nat.lt_mul_div_succ _ (Nat.add_pos_right v d0)
      rw [div_le_div_iff₀ d0' w]
      have : ((v * W : ℕ) : ℝ) ≤ ((v + d * d) * (v * W / (v + d * d) + 1) : ℕ) := by exact_mod_cast h3.le
      push_cast at this ⊢
      linarith
    have hQ : pr2 b T s ≤ ((qn (2 ^ b - 1) p v (v / d) * W / ((d + v / d) * (d + v / d) * ((d + v / d) * (d + v / d))) + 1 : ℕ) : ℝ) / W := by
      have hq := quart_ok b T s (v / d) hT hlt
      set ee : ℕ := d + v / d
      have e0 : 0 < ee := Nat.add_pos_left (by omega) _
      have e4 : (0 : ℝ) < (ee : ℝ) ^ 4 := by positivity
      set Q := qn (2 ^ b - 1) p v (v / d)
      have h3 : Q * W < (ee * ee * (ee * ee)) * (Q * W / (ee * ee * (ee * ee)) + 1) := Nat.lt_mul_div_succ _ (by positivity)
      set D := Q * W / (ee * ee * (ee * ee))
      have h3' : (Q : ℝ) * W ≤ (ee : ℝ) ^ 4 * ((D : ℝ) + 1) := by
        have h := (Nat.cast_le (α := ℝ)).2 h3.le
        push_cast at h
        linarith [show (ee : ℝ) ^ 4 * ((D : ℝ) + 1) = (ee : ℝ) * ee * (ee * ee) * ((D : ℝ) + 1) by ring]
      have hq' : pr2 b T s * (ee : ℝ) ^ 4 ≤ Q := hq
      rw [le_div_iff₀ w]
      push_cast
      refine le_of_mul_le_mul_right ?_ e4
      calc pr2 b T s * W * (ee : ℝ) ^ 4 = (pr2 b T s * (ee : ℝ) ^ 4) * W := by ring
        _ ≤ (Q : ℝ) * W := mul_le_mul_of_nonneg_right hq' w.le
        _ ≤ (ee : ℝ) ^ 4 * ((D : ℝ) + 1) := h3'
        _ = ((D : ℝ) + 1) * (ee : ℝ) ^ 4 := by ring
    exact cell_pick _ _ _ hA hQ
  · simp only [cond_true]
    rw [div_self w.ne']
    exact pr2_le b T s

/-- The rows of the pair table. -/
lemma prow_ok (b T : ℕ) (hT : T < thresholds (2 ^ b)) : Rw (pr2 b (T + 1)) T 2 (prow b) := by
  have key : ∀ (rs : List ℕ) (t : ℕ), (∀ i, ∀ h : i < rs.length, ∃ h' : t + i < (tab b).length, rs[i] = (tab b)[t + i]) →
      Rw (pr2 b (T + 1)) T t rs := by
    intro rs
    induction rs with
    | nil => intro t _; trivial
    | cons r rs ih =>
      intro t h
      obtain ⟨h1, h2⟩ := h 0 (by simp)
      refine ⟨?_, ih (t + 1) fun i hi => ?_⟩
      · have := pair_law (R := Fin (2 ^ b)) (b := b) (by simp) h1 hT
        simp only [List.getElem_cons_zero, add_zero] at h2 this
        rw [h2]
        refine this.trans (le_of_eq ?_)
        rw [W]; push_cast
        rw [div_eq_div_iff (by norm_num) (by norm_num)]; ring
      · obtain ⟨h3, h4⟩ := h (i + 1) (by simpa using hi)
        have e : t + (i + 1) = t + 1 + i := by ring
        refine ⟨by omega, ?_⟩
        rw [List.getElem_cons_succ] at h4
        rw [h4]; congr 1
  refine key _ 2 fun i hi => ?_
  have e : prow b = (tab b).drop 2 := by rw [prow, ← List.drop_one, ← List.drop_one, List.drop_drop]
  have hi' : i < ((tab b).drop 2).length := by rw [← e]; exact hi
  have hl : 2 + i < (tab b).length := by rw [List.length_drop] at hi'; omega
  refine ⟨hl, ?_⟩
  simp only [e, List.getElem_drop]

/-- Growing table. -/
def Mon (A : List ℕ) : Prop := ∀ i, i + 1 < A.length → A.getD i 0 ≤ A.getD (i + 1) 0

/-- Right side of the recursion. -/
noncomputable def rhs (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : ℝ := G 0 + ∑ t ∈ range E, pr2 b T t * (G (t + 1) - G t)

lemma rhs_eq (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : rhs E b G T = G 0 + Dd E G (pr2 b T) 0 := by
  rw [rhs, Dd, range_eq_Ico]

lemma rhs_mono {E b : ℕ} {G : ℕ → ℝ} (hG : ∀ t < E, G t ≤ G (t + 1)) {T T' : ℕ} (h : T ≤ T') : rhs E b G T ≤ rhs E b G T' :=
  add_le_add_right (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (pr2_mono b t h)
    (sub_nonneg.2 (hG t (mem_range.1 ht)))) _

/-- A passed mean bounds the recursion. -/
lemma rhs_of_inv {E b T R v : ℕ} {G : ℕ → ℝ} (h : Inv E G (pr2 b T) R 0 W 0) (hv : R ≤ v * W) : rhs E b G T ≤ v / S := by
  have w := W_pos
  have s := S_pos
  unfold Inv at h
  have hv' : (R : ℝ) ≤ v * W := by exact_mod_cast hv
  rw [rhs_eq, le_div_iff₀ s]
  rw [div_self w.ne', one_mul, Nat.cast_zero, zero_add] at h
  have : W * ((G 0 + Dd E G (pr2 b T) 0) * S) ≤ W * (v : ℝ) := by nlinarith
  exact le_of_mul_le_mul_left this w

/-- Length of the next cell. -/
def stp2 (D T : ℕ) : ℕ := if T < D then 1 else T / D

lemma cells_ok {E b gE M D : ℕ} {G : ℕ → ℝ} {Gl : Pl} (hG : ∀ t < E, G t ≤ G (t + 1)) (hGl : Sq Nat.mul E G 2 Gl) (hE : G E * S ≤ gE) :
    ∀ (vs : List ℕ) (T pv : ℕ) (l cs : Pl) (k : ℕ), cells (2 ^ b) gE D M (prow b) Gl vs T pv l cs = true → 1 ≤ T → k ≤ T →
      Okp Nat.mul E G 0 l → Okp Nat.mul E G 0 cs → ∀ i < (expd D vs T k).length,
        rhs E b G (T - k + 1 + i) ≤ ((expd D vs T k).getD i 0 : ℝ) / S ∧ pv ≤ (expd D vs T k).getD i 0 ∧
        (i + 1 < (expd D vs T k).length → (expd D vs T k).getD i 0 ≤ (expd D vs T k).getD (i + 1) 0)
  | [], _, _, _, _, _, _, _, _, _, _, i, hi => by simp [expd] at hi
  | v :: vs, T, pv, l, cs, k, h, hT, hk, hl, hc, i, hi => by
    set X := (T - 1) * 2 ^ b with hX
    set thr := X + (X / 8 + (16 * 2 ^ b + M)) with hthr
    have hstep : T + cond (Nat.blt T D) 1 (T / D) = T + stp2 D T := by
      unfold stp2
      by_cases h : T < D
      · rw [if_pos h, show Nat.blt T D = true from Nat.ble_eq_true_of_le h]; rfl
      · rw [if_neg h, show Nat.blt T D = false from Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')]; rfl
    have h' : cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T (thresholds (2 ^ b))) (run0 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0))
          (v * W)) (cells (2 ^ b) gE D M (prow b) Gl vs (T + cond (Nat.blt T D) 1 (T / D)) v (dropP X l) (dropP thr cs)) false) false = true := h
    rw [hstep] at h'
    obtain ⟨h1, h2, h3⟩ : Nat.ble pv v = true ∧ Nat.ble
          (cond (Nat.ble T (thresholds (2 ^ b))) (run0 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (cheb X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0)) (v * W) = true ∧
          cells (2 ^ b) gE D M (prow b) Gl vs (T + stp2 D T) v (dropP X l) (dropP thr cs) = true := by
      revert h'
      generalize Nat.ble pv v = a
      generalize Nat.ble _ (v * W) = c
      cases a <;> cases c <;> simp
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    have hl' := dropP_ok X hl
    have hc' := dropP_ok thr hc
    have w := W_pos
    have q0 : pr2 b T 0 ≤ (W : ℕ) / W := by rw [div_self w.ne']; exact pr2_le _ _ _
    have hv : rhs E b G T ≤ v / S := by
      refine rhs_of_inv (R := _) ?_ h2
      cases hlim : Nat.ble T (thresholds (2 ^ b))
      · exact run1_ok hG (pr2_anti b T) (fun s _ => cheb_ok b T s hT) hE Kmul_le _ _ 0 0 W 0 hl' hc' (by simp [Ky]) (Nat.zero_le _) q0
      · have hlim := Nat.le_of_ble_eq_true hlim
        refine run0_ok hG (pr2_anti b T) (fun s _ => cheb_ok b T s hT) hE Kmul_le Kmul_lt (T - 1) _ _ _ 2 0 0 W 0 ?_ le_rfl hGl
          (by decide) hc' (by simp [Ky]) (Nat.zero_le _) q0
        have := prow_ok b (T - 1) (by omega)
        rwa [Nat.sub_add_cancel hT] at this
    have hs : stp2 D T ≤ T + stp2 D T := Nat.le_add_left _ _
    have ih := cells_ok (M := M) (D := D) hG hGl hE vs (T + stp2 D T) v (dropP X l) (dropP thr cs) (stp2 D T) h3 (by omega) hs hl' hc'
    have e : expd D (v :: vs) T k = List.replicate k v ++ expd D vs (T + stp2 D T) (stp2 D T) := rfl
    rw [e] at hi ⊢
    set L := expd D vs (T + stp2 D T) (stp2 D T)
    have left : ∀ i < k, (List.replicate k v ++ L).getD i 0 = v := fun i hi => by
      rw [List.getD_append _ _ _ _ (by simpa using hi)]; simp [List.getD_eq_getElem?_getD, hi]
    have right : ∀ i, k ≤ i → (List.replicate k v ++ L).getD i 0 = L.getD (i - k) 0 := fun i hi => by
      rw [List.getD_append_right _ _ _ _ (by simpa using hi)]; simp
    rw [List.length_append, List.length_replicate] at hi ⊢
    by_cases hik : i < k
    · rw [left i hik]
      refine ⟨(rhs_mono hG (by omega)).trans hv, h1, fun hi1 => ?_⟩
      by_cases h4 : i + 1 < k
      · rw [left _ h4]
      · rw [right _ (by omega)]; exact (ih (i + 1 - k) (by omega)).2.1
    · rw [right i (by omega)]
      obtain ⟨a1, a2, a3⟩ := ih (i - k) (by omega)
      refine ⟨?_, h1.trans a2, fun hi1 => ?_⟩
      · rwa [show T + stp2 D T - stp2 D T + 1 + (i - k) = T - k + 1 + i by omega] at a1
      · rw [right _ (by omega), show i + 1 - k = i - k + 1 by omega]
        exact a3 (by omega)

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (z : ℝ)

/-- `A` bounds the moments below the node. -/
def Bd (s : Shp) (A : List ℕ) : Prop := ∀ j ≤ s.cap, Mo π res z s j ≤ (A.getD j 0 : ℝ) / S

variable {π res z}

lemma cost_mono (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ} (hA : C < A.length) (hB : C < B.length) :
    ∀ t < 2 * C, cost z A B t ≤ cost z A B (t + 1) := by
  intro t ht
  have s := S_pos
  unfold cost
  have h1 : A.getD ((t + 1) / 2) 0 ≤ A.getD ((t + 1 + 1) / 2) 0 := by
    rcases (by omega : (t + 1 + 1) / 2 = (t + 1) / 2 ∨ (t + 1 + 1) / 2 = (t + 1) / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mA _ (by omega)
  have h2 : B.getD (t / 2) 0 ≤ B.getD ((t + 1) / 2) 0 := by
    rcases (by omega : (t + 1) / 2 = t / 2 ∨ (t + 1) / 2 = t / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mB _ (by omega)
  have h1' : (A.getD ((t + 1) / 2) 0 : ℝ) ≤ A.getD ((t + 1 + 1) / 2) 0 := by exact_mod_cast h1
  have h2' : (B.getD (t / 2) 0 : ℝ) ≤ B.getD ((t + 1) / 2) 0 := by exact_mod_cast h2
  have h3 : z ^ t ≤ z ^ (t + 1) := pow_le_pow_right₀ hz (by omega)
  gcongr

/-- The recursion with the tables of the children. -/
lemma join_rhs [Nonempty V] (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ}
    (hA : C < A.length) (hB : C < B.length) (b n T : ℕ) (l r : Shp) (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) (hC : l.cap ≤ C)
    (hl : Bd π res z l A) (hr : Bd π res z r B) : Mo π res z (join b n l r) T ≤ rhs (2 * C) b (cost z A B) T := by
  have hm := cost_mono hz mA mB hA hB
  have h := Mo_join π res z hz b n T l r hb hc (fun j => (A.getD j 0 : ℝ) / S) (fun j => (B.getD j 0 : ℝ) / S) hl
    (fun j hj => hr j (by omega)) (pr2 b T) (fun s _ => le_rfl) (fun s hs => hm s (by omega))
  refine h.trans ?_
  unfold rhs
  refine add_le_add (le_of_eq (by simp [cost])) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t ht _ =>
    mul_nonneg (pr2_nonneg _ _ _) (sub_nonneg.2 (hm t (mem_range.1 ht)))

lemma full_ok {zn b C : ℕ} {A B vs : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (mA : Mon A) (mB : Mon B)
    (a0 : A.getD 0 0 = S) (b0 : B.getD 0 0 = S) (h : lev zn b C A B vs = true) :
    (C < A.length ∧ C < B.length) ∧ Mon (full 200 vs) ∧ (full 200 vs).getD 0 0 = S ∧
      ∀ T < (full 200 vs).length, rhs (2 * C) b (cost z A B) T ≤ ((full 200 vs).getD T 0 : ℝ) / S := by
  simp only [lev, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have z0 : 0 ≤ z := by linarith
  have s := S_pos
  have hg := grid_ok Nat.mul z0 hzn h3 h1 h2
  have hm := cost_mono hz mA mB h1 h2
  rw [fn_eq] at h4
  have k := cells_ok hm hg (lastG_ok 0 hg (Or.inr (by omega))) vs 1 S _ _ 1 h4 le_rfl le_rfl
    (hg.okp Kmul_lt le_rfl (by decide)) (thin_ok Kmul_lt 48 2 le_rfl (by decide) hg)
  refine ⟨⟨h1, h2⟩, fun i hi => ?_, rfl, fun T hT => ?_⟩
  · simp only [full, List.length_cons] at hi ⊢
    cases i with
    | zero => exact (k 0 (by omega)).2.1
    | succ i => exact (k i (by omega)).2.2 (by omega)
  · simp only [full, List.length_cons] at hT ⊢
    cases T with
    | zero =>
      have : ∀ t, pr2 b 0 t = 0 := fun t => by simp [pr2, pT, pr]
      simp only [rhs, this, zero_mul, sum_const_zero, add_zero]
      rw [cost, show (0 + 1) / 2 = 0 from rfl, a0, b0, pow_zero, List.getD_cons_zero, div_self s.ne']
      norm_num
    | succ T =>
      have := (k T (by omega)).1
      rw [show 1 - 1 + 1 + T = T + 1 by omega] at this
      rwa [List.getD_cons_succ]

end

end ShrincsGolfCandidate.Match.Cost
end
