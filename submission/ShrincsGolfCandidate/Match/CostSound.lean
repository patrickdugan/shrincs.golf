import ShrincsGolfCandidate.Match.SearchAll
import ShrincsGolfCandidate.Match.PairUse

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
