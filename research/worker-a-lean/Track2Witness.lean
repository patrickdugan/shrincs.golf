import Track2Sites
import Track2GeomNum

/-!
# Track2Witness: Exact Virtual-Sibling Witness Frontier & No-Reuse Geometry

Bridges `CodeWCovGame.extra_sources`, `RingSpread.dest`, `Track2Sites.sites_card_le_siteBound`,
and `Track2GeomNum.depth11_recycle_ok` to prove:
1. `halfPos_eq_prev_dest` & `halfPos_succ_eq_jump_dest`: exact half-offset witness positions
   in `dest` normalized coordinates.
2. `extra_frontier_step`: exact one-step propagation of `extra` nodes along `nextFrontier F H`.
3. `nextFrontier_card_eq`: exact `2 * n - 2 * a - b` run/interior/boundary cardinality identity
   for ALL finite sets `F ⊆ Finset.range (2 ^ k)` (proving `water_virtual.py:shapes` for all `n`!).
4. `route_index_eq_dest`: every route's evolution over `g` steps is `dest l g u (r.index l)` for some `u < 2^g`.
5. `no_witness_reuse_le_10`: connecting `Track2GeomNum.depth11_recycle_ok` to `Route` — no single
   donor route can occupy two witness positions at levels `i + j` and `i + k` with `j < k < 10`,
   and at `k = 10` only `j ≤ 2` is possible!
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Witness

open Classical
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Sites
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2GeomNum

set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

/-- Modular inverse of 2 mod `RING_M = 2203` (`2 * 1102 = 2204 ≡ 1 mod 2203`). -/
def HALF_M : ℕ := 1102

/-- Half-offset witness position `v₀ + (2*a - 1) * X(i + k)` at level `i + k`. -/
def halfPos (i k v₀ a : ℕ) : ℕ :=
  combRing.addM v₀ (combRing.mulM ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + k)))

theorem halfPos_lt (i k v₀ a : ℕ) : halfPos i k v₀ a < RING_M :=
  combRing.addM_lt _ _

private theorem mulM_two_X_succ (m t : ℕ) :
    combRing.mulM (2 * t) (combRing.X (m + 1)) = combRing.mulM t (combRing.X m) := by
  have h1 : combRing.mulM (t * 2) (combRing.X (m + 1)) = combRing.mulM t (combRing.X m) := by
    conv => rhs; rw [← combRing.two_mul_X_succ m, ← combRing.mulM_assoc]
    unfold GateC.PrimeRing3.mulM
    rw [Nat.mod_mul_mod]
  rwa [Nat.mul_comm 2 t]

theorem dest_succ_even (i k a v₀ : ℕ) (hi : 10 ≤ i) :
    dest i (k + 1) (2 * a) v₀ = dest i k a v₀ := by
  have h := dest_step hi k a v₀ false
  have hc := (child_ring (by omega : 10 ≤ i + k) (dest_lt i k a v₀)).1
  simpa only [Bool.toNat_false, add_zero, Nat.mul_comm a 2, hc] using h

theorem dest_succ_odd (i k a v₀ : ℕ) (hi : 10 ≤ i) :
    dest i (k + 1) (2 * a + 1) v₀ = jump (i + k) (dest i k a v₀) := by
  have h := dest_step hi k a v₀ true
  have hc := (child_ring (by omega : 10 ≤ i + k) (dest_lt i k a v₀)).2
  rw [hc] at h
  simpa only [Bool.toNat_true, Nat.mul_comm a 2, jump] using h

theorem jump_halfPos (i k v₀ a : ℕ) (hi : 10 ≤ i) :
    jump (i + k) (halfPos i k v₀ a) = dest i k a v₀ := by
  unfold jump halfPos
  rw [combRing.addM_assoc]
  have hsum :
      combRing.addM (combRing.mulM ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + k)))
        (combRing.X (i + k)) =
      combRing.mulM (2 * a) (combRing.X (i + k)) := by
    unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
    have hM : combRing.M = RING_M := rfl
    have hpos : 0 < RING_M := by decide
    rw [hM, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : (((2 * a + RING_M - 1) % RING_M) * combRing.X (i + k) + combRing.X (i + k)) % RING_M =
        (((2 * a + RING_M - 1) % RING_M + 1) * combRing.X (i + k)) % RING_M := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1, Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (2 * a + RING_M - 1 + 1) % RING_M = (2 * a) % RING_M := by
      rw [show 2 * a + RING_M - 1 + 1 = 2 * a + RING_M by omega, Nat.add_mod_right]
    rw [h2, ← Nat.mul_mod]
  rw [hsum]
  have heq : combRing.addM v₀ (combRing.mulM (2 * a) (combRing.X (i + k))) =
      dest i (k + 1) (2 * a) v₀ := by
    unfold dest
    rw [show i + (k + 1) - 1 = i + k by omega]
  rw [heq, dest_succ_even i k a v₀ hi]

theorem halfPos_eq_prev_dest (i k v₀ a : ℕ) (hi : 10 ≤ i) :
    halfPos i k v₀ a = prev (i + k) (dest i k a v₀) := by
  apply jump_inj (halfPos_lt i k v₀ a) (prev_lt (i + k) (dest i k a v₀))
  rw [jump_halfPos i k v₀ a hi, jump_prev (dest_lt i k a v₀) (i + k)]

theorem halfPos_succ_eq_jump_dest (i k v₀ a : ℕ) (hi : 10 ≤ i) :
    halfPos i k v₀ (a + 1) = jump (i + k) (dest i k a v₀) := by
  rw [← dest_succ_odd i k a v₀ hi]
  unfold halfPos dest
  rw [show i + (k + 1) - 1 = i + k by omega]
  congr 1
  unfold GateC.PrimeRing3.mulM
  have hM : combRing.M = RING_M := rfl
  rw [hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h1 : (2 * (a + 1) + RING_M - 1) % RING_M = (2 * a + 1) % RING_M := by
    have hpos : 0 < RING_M := by decide
    rw [show 2 * (a + 1) + RING_M - 1 = (2 * a + 1) + RING_M by omega, Nat.add_mod_right]
  rw [Nat.mul_mod, h1, ← Nat.mul_mod]

/-- Exact one-step virtual-node propagation in normalized `dest` coordinates. -/
theorem extra_frontier_step {S : Set Route} {i k v₀ x : ℕ}
    (hi : 10 ≤ i) (hu : i + k < 49) (he : extra S (i + k) (dest i k x v₀)) :
    (¬onPath S (i + k) (halfPos i k v₀ x) →
      extra S (i + (k + 1)) (dest i (k + 1) (2 * x) v₀)) ∧
    (¬onPath S (i + k) (halfPos i k v₀ (x + 1)) →
      extra S (i + (k + 1)) (dest i (k + 1) (2 * x + 1) v₀)) := by
  obtain ⟨hl, hr⟩ := extra_sources (by omega : 10 ≤ i + k) hu he
  rw [← halfPos_eq_prev_dest i k v₀ x hi] at hl
  rw [← halfPos_succ_eq_jump_dest i k v₀ x hi] at hr
  constructor
  · intro hno
    have hex := hl.resolve_left hno
    rw [← Nat.add_assoc, dest_succ_even i k x v₀ hi]
    exact hex
  · intro hno
    have hex := hr.resolve_left hno
    rw [← Nat.add_assoc, dest_succ_odd i k x v₀ hi, ← halfPos_succ_eq_jump_dest i k v₀ x hi]
    exact hex

/-! ### 2. Exact `nextFrontier` and `2 * n - 2 * a - b` Run/Interior/Boundary Cardinality -/

/-- Exact next required frontier after removing children covered by witness indices `H`. -/
def nextFrontier (F H : Finset ℕ) : Finset ℕ :=
  (F.filter (fun x => x ∉ H)).image (2 * ·) ∪
  (F.filter (fun x => x + 1 ∉ H)).image (fun x => 2 * x + 1)

theorem nextFrontier_subset_range {k : ℕ} {F H : Finset ℕ} (hF : F ⊆ Finset.range (2 ^ k)) :
    nextFrontier F H ⊆ Finset.range (2 ^ (k + 1)) := by
  intro y hy
  rw [Finset.mem_range, pow_succ]
  rcases Finset.mem_union.mp hy with hl | hr
  · rcases Finset.mem_image.mp hl with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_range.mp (hF (Finset.mem_filter.mp hx).1)
    omega
  · rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_range.mp (hF (Finset.mem_filter.mp hx).1)
    omega

theorem nextFrontier_extra {S : Set Route} {i k v₀ : ℕ} (hi : 10 ≤ i) (hu : i + k < 49)
    {F H : Finset ℕ}
    (hF : ∀ x ∈ F, extra S (i + k) (dest i k x v₀))
    (hH : ∀ a, onPath S (i + k) (halfPos i k v₀ a) → a ∈ H) :
    ∀ y ∈ nextFrontier F H, extra S (i + (k + 1)) (dest i (k + 1) y v₀) := by
  intro y hy
  rcases Finset.mem_union.mp hy with hl | hr
  · rcases Finset.mem_image.mp hl with ⟨x, hx, rfl⟩
    obtain ⟨hxF, hxH⟩ := Finset.mem_filter.mp hx
    exact (extra_frontier_step hi hu (hF x hxF)).1 (fun hp => hxH (hH x hp))
  · rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    obtain ⟨hxF, hxH⟩ := Finset.mem_filter.mp hx
    exact (extra_frontier_step hi hu (hF x hxF)).2 (fun hp => hxH (hH (x + 1) hp))

/-- Left endpoints of contiguous runs in `F`. -/
def leftEnds (F : Finset ℕ) : Finset ℕ :=
  F.filter (fun x => x = 0 ∨ x - 1 ∉ F)

/-- Right endpoints (`x + 1`) of contiguous runs in `F`. -/
def rightEnds (F : Finset ℕ) : Finset ℕ :=
  (F.filter (fun x => x + 1 ∉ F)).image (· + 1)

/-- Interior boundary positions `a` where both `a - 1 ∈ F` and `a ∈ F`. -/
def interiors (F : Finset ℕ) : Finset ℕ :=
  F.filter (fun x => 0 < x ∧ x - 1 ∈ F)

private theorem card_filter_add_not (F : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (F.filter p).card + (F.filter (fun x => ¬p x)).card = F.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

theorem leftEnds_disjoint_rightEnds (F : Finset ℕ) :
    Disjoint (leftEnds F) (rightEnds F) := by
  rw [Finset.disjoint_left]
  intro a hl hr
  obtain ⟨haF, _⟩ := Finset.mem_filter.mp hl
  rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
  exact (Finset.mem_filter.mp hx).2 haF

theorem interiors_disjoint_leftEnds (F : Finset ℕ) :
    Disjoint (interiors F) (leftEnds F) := by
  rw [Finset.disjoint_left]
  intro a hi hl
  obtain ⟨_, hpos, hprev⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, h0 | hnot⟩ := Finset.mem_filter.mp hl
  · omega
  · exact hnot hprev

theorem interiors_disjoint_rightEnds (F : Finset ℕ) :
    Disjoint (interiors F) (rightEnds F) := by
  rw [Finset.disjoint_left]
  intro a hi hr
  obtain ⟨haF, _⟩ := Finset.mem_filter.mp hi
  rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
  exact (Finset.mem_filter.mp hx).2 haF

theorem rightEnds_card_eq_leftEnds_card (F : Finset ℕ) :
    (rightEnds F).card = (leftEnds F).card := by
  have hL : (leftEnds F).card + (interiors F).card = F.card := by
    rw [← Finset.card_union_of_disjoint (interiors_disjoint_leftEnds F).symm]
    congr 1
    ext a
    simp only [Finset.mem_union, leftEnds, interiors, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h0 : a = 0
      · exact Or.inl ⟨h, Or.inl h0⟩
      · by_cases hp : a - 1 ∈ F
        · exact Or.inr ⟨h, Nat.pos_of_ne_zero h0, hp⟩
        · exact Or.inl ⟨h, Or.inr hp⟩
  have hR : (rightEnds F).card + (interiors F).card = F.card := by
    have h1 : (rightEnds F).card = (F.filter (fun x => x + 1 ∉ F)).card :=
      Finset.card_image_of_injective _ (fun _ _ h => by omega)
    have h2 : (interiors F).card = (F.filter (fun x => x + 1 ∈ F)).card := by
      refine Finset.card_bij (fun a _ => a - 1) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haF, hpos, hprev⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hprev, by rwa [Nat.sub_add_cancel hpos]⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (Finset.mem_filter.mp ha₁).2.1
        have h2 := (Finset.mem_filter.mp ha₂).2.1
        omega
      · intro b hb
        obtain ⟨hbF, hb1⟩ := Finset.mem_filter.mp hb
        exact ⟨b + 1, Finset.mem_filter.mpr ⟨hb1, by omega, by simpa using hbF⟩, by simp⟩
    rw [h1, h2, Nat.add_comm]
    exact card_filter_add_not F (fun x => x + 1 ∈ F)
  omega

/-- **Exact `2 * n - 2 * a - b` Frontier Cardinality Theorem** (for ALL `n` and ALL `F`!):
    Each interior witness removes 2 children, each boundary witness removes 1 child! -/
theorem nextFrontier_card_eq (F H : Finset ℕ) :
    (nextFrontier F H).card + 2 * (H ∩ interiors F).card +
      (H ∩ (leftEnds F ∪ rightEnds F)).card = 2 * F.card := by
  have hdisj : Disjoint ((F.filter (fun x => x ∉ H)).image (2 * ·))
      ((F.filter (fun x => x + 1 ∉ H)).image (fun x => 2 * x + 1)) := by
    rw [Finset.disjoint_left]
    intro y hl hr
    rcases Finset.mem_image.mp hl with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨b, _, hb⟩
    omega
  rw [nextFrontier, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by omega),
    Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  have hA : (F.filter (fun x => x ∉ H)).card + (F.filter (fun x => x ∈ H)).card = F.card := by
    rw [Nat.add_comm]; exact card_filter_add_not F (fun x => x ∈ H)
  have hB : (F.filter (fun x => x + 1 ∉ H)).card + (F.filter (fun x => x + 1 ∈ H)).card = F.card := by
    rw [Nat.add_comm]; exact card_filter_add_not F (fun x => x + 1 ∈ H)
  have h1 : (F.filter (fun x => x ∈ H)).card =
      (H ∩ leftEnds F).card + (H ∩ interiors F).card := by
    rw [← Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (interiors_disjoint_leftEnds F).symm)]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, leftEnds, interiors]
    constructor
    · rintro ⟨haF, haH⟩
      by_cases h0 : a = 0
      · exact Or.inl ⟨haH, haF, Or.inl h0⟩
      · by_cases hp : a - 1 ∈ F
        · exact Or.inr ⟨haH, haF, Nat.pos_of_ne_zero h0, hp⟩
        · exact Or.inl ⟨haH, haF, Or.inr hp⟩
    · rintro (⟨haH, haF, _⟩ | ⟨haH, haF, _⟩) <;> exact ⟨haF, haH⟩
  have h2 : (F.filter (fun x => x + 1 ∈ H)).card =
      (H ∩ rightEnds F).card + (H ∩ interiors F).card := by
    rw [← Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (interiors_disjoint_rightEnds F).symm)]
    refine Finset.card_bij (fun x _ => x + 1) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxF, hxH⟩ := Finset.mem_filter.mp hx
      simp only [Finset.mem_union, Finset.mem_inter, rightEnds, interiors, Finset.mem_image, Finset.mem_filter]
      by_cases h1F : x + 1 ∈ F
      · exact Or.inr ⟨hxH, h1F, by omega, by simpa using hxF⟩
      · exact Or.inl ⟨hxH, ⟨x, ⟨hxF, h1F⟩, rfl⟩⟩
    · intro _ _ _ _ h; omega
    · intro a ha
      rcases Finset.mem_union.mp ha with hl | hr
      · obtain ⟨haH, haR⟩ := Finset.mem_inter.mp hl
        rcases Finset.mem_image.mp haR with ⟨x, hx, rfl⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, haH⟩, rfl⟩
      · obtain ⟨haH, haI⟩ := Finset.mem_inter.mp hr
        obtain ⟨_, hpos, hprev⟩ := Finset.mem_filter.mp haI
        exact ⟨a - 1, Finset.mem_filter.mpr ⟨hprev, by rwa [Nat.sub_add_cancel hpos]⟩, Nat.sub_add_cancel hpos⟩
  have hLR : (H ∩ (leftEnds F ∪ rightEnds F)).card =
      (H ∩ leftEnds F).card + (H ∩ rightEnds F).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (leftEnds_disjoint_rightEnds F))
  omega

/-! ### 3. Soundness of `Track2GeomNum.arcDisjoint` & `depth11_recycle_ok` -/

private theorem mod_sub_of_ge {x m : ℕ} (h1 : m ≤ x) (h2 : x < 2 * m) :
    x % m = x - m := by
  have hx : x = (x - m) + m := by omega
  conv_lhs => rw [hx]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem arcDisjoint_sound {s1 l1 s2 l2 b u : ℕ}
    (hs1 : s1 < Track2GeomNum.M) (hs2 : s2 < Track2GeomNum.M)
    (hb : b < l1) (hu : u < l2)
    (hdisj : arcDisjoint s1 l1 s2 l2 = true) :
    (s1 + b) % Track2GeomNum.M ≠ (s2 + u) % Track2GeomNum.M := by
  unfold arcDisjoint at hdisj
  cases h1 : Nat.ble l1 ((s2 + Track2GeomNum.M - s1) % Track2GeomNum.M)
  · simp [h1] at hdisj
  · simp only [h1] at hdisj
    have hle1 : l1 ≤ (s2 + Track2GeomNum.M - s1) % Track2GeomNum.M := Nat.le_of_ble_eq_true h1
    have hle2 : l2 ≤ (s1 + Track2GeomNum.M - s2) % Track2GeomNum.M := Nat.le_of_ble_eq_true hdisj
    intro heq
    by_cases hcmp : s1 ≤ s2
    · have hm1 : (s2 + Track2GeomNum.M - s1) % Track2GeomNum.M = s2 - s1 := by
        rw [show s2 + Track2GeomNum.M - s1 = (s2 - s1) + Track2GeomNum.M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1] at hle1
      have hm2 : (s1 + Track2GeomNum.M - s2) % Track2GeomNum.M = s1 + Track2GeomNum.M - s2 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm2] at hle2
      have ha : (s1 + b) % Track2GeomNum.M = s1 + b := Nat.mod_eq_of_lt (by omega)
      rw [ha] at heq
      by_cases hwrap : s2 + u < Track2GeomNum.M
      · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
      · rw [mod_sub_of_ge (by omega) (by omega)] at heq; omega
    · have hm2 : (s1 + Track2GeomNum.M - s2) % Track2GeomNum.M = s1 - s2 := by
        rw [show s1 + Track2GeomNum.M - s2 = (s1 - s2) + Track2GeomNum.M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm2] at hle2
      have hm1 : (s2 + Track2GeomNum.M - s1) % Track2GeomNum.M = s2 + Track2GeomNum.M - s1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm1] at hle1
      have ha : (s2 + u) % Track2GeomNum.M = s2 + u := Nat.mod_eq_of_lt (by omega)
      rw [ha] at heq
      by_cases hwrap : s1 + b < Track2GeomNum.M
      · rw [Nat.mod_eq_of_lt hwrap] at heq; omega
      · rw [mod_sub_of_ge (by omega) (by omega)] at heq; omega

private theorem depth11LoopX_sound {span nowLen np a : ℕ}
    (h : depth11LoopX span nowLen np = true) (ha : a < np) :
    arcDisjoint 1101 nowLen (((a + 1101) % Track2GeomNum.M * span) % Track2GeomNum.M) span = true := by
  induction np with
  | zero => omega
  | succ np ih =>
    unfold depth11LoopX at h
    dsimp only at h
    cases hd : arcDisjoint 1101 nowLen (((np + 1101) % Track2GeomNum.M * span) % Track2GeomNum.M) span
    · rw [hd] at h; cases h
    · rw [hd] at h
      by_cases he : a = np
      · subst he; exact hd
      · exact ih h (by omega)

private theorem depth11LoopJ_sound {k nowLen lim j : ℕ}
    (h : depth11LoopJ k nowLen lim = true) (hj : j < lim) (hnot : ¬(k = 10 ∧ j ≤ 2)) :
    depth11LoopX (2 ^ (k - j)) nowLen (2 ^ j + 1) = true := by
  induction lim with
  | zero => omega
  | succ lim ih =>
    unfold depth11LoopJ at h
    dsimp only at h
    cases hb : (Nat.beq k 10 && Nat.ble lim 2)
    · rw [hb] at h
      cases hx : depth11LoopX (2 ^ (k - lim)) nowLen (2 ^ lim + 1)
      · rw [hx] at h; cases h
      · rw [hx] at h
        by_cases he : j = lim
        · subst he; exact hx
        · exact ih h (by omega)
    · rw [hb] at h
      by_cases he : j = lim
      · subst he
        exfalso
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
        exact hnot ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2⟩
      · exact ih h (by omega)

private theorem depth11LoopK_sound {rem k : ℕ}
    (h : depth11LoopK rem = true) (hk1 : 10 - rem < k) (hk2 : k ≤ 10) :
    depth11LoopJ k (2 ^ k + 1) k = true := by
  induction rem with
  | zero => omega
  | succ rem ih =>
    unfold depth11LoopK at h
    dsimp only at h
    cases hj : depth11LoopJ (10 - rem) (2 ^ (10 - rem) + 1) (10 - rem)
    · rw [hj] at h; cases h
    · rw [hj] at h
      by_cases he : k = 10 - rem
      · subst he; exact hj
      · exact ih h (by omega)

/-! ### 4. Route Evolution & Depth-11 No-Reuse Theorem -/

/-- Relative path bits of route `r` from layer `l` through `l + g - 1`. -/
def routeBits (r : Route) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => routeBits r l g * 2 + (r.branch (l + g)).toNat

theorem routeBits_lt (r : Route) (l g : ℕ) : routeBits r l g < 2 ^ g := by
  induction g with
  | zero => simp [routeBits]
  | succ g ih =>
    rw [routeBits, pow_succ]
    cases r.branch (l + g) <;> simp <;> omega

theorem route_index_eq_dest (r : Route) {l : ℕ} (hl : 10 ≤ l) (g : ℕ) :
    r.index (l + g) = dest l g (routeBits r l g) (r.index l) := by
  induction g with
  | zero =>
    simp only [add_zero, routeBits, dest, GateC.PrimeRing3.addM, GateC.PrimeRing3.mulM,
      zero_mul, Nat.zero_mod, add_zero]
    exact (Nat.mod_eq_of_lt (index_lt r l)).symm
  | succ g ih =>
    rw [← Nat.add_assoc, Route.index, ih, routeBits, ← dest_step hl]

theorem mul_two_pow_X (m d : ℕ) :
    combRing.mulM (2 ^ d) (combRing.X (m + d)) = combRing.X m := by
  induction d with
  | zero =>
    simp only [pow_zero, add_zero, combRing.one_mulM]
    exact Nat.mod_eq_of_lt (combRing.X_lt m)
  | succ d ih =>
    rw [pow_succ, ← Nat.add_assoc, Nat.mul_comm (2 ^ d) 2, mulM_two_X_succ (m + d) (2 ^ d)]
    exact ih

private theorem mul_half_mod (a : ℕ) :
    ((2 * a + RING_M - 1) * HALF_M) % RING_M = (a + 1101) % RING_M := by
  have h2H : (2 * HALF_M) % RING_M = 1 := by decide
  have hadd : 1101 + HALF_M = RING_M := by decide
  have h1 : (2 * a + RING_M - 1) * HALF_M + HALF_M = a * (2 * HALF_M) + RING_M * HALF_M := by
    have hsub : 2 * a + RING_M - 1 + 1 = 2 * a + RING_M := by
      have : 1 ≤ RING_M := by decide
      omega
    calc (2 * a + RING_M - 1) * HALF_M + HALF_M
        = (2 * a + RING_M - 1 + 1) * HALF_M := by ring
      _ = (2 * a + RING_M) * HALF_M := by rw [hsub]
      _ = a * (2 * HALF_M) + RING_M * HALF_M := by ring
  have hL : ((2 * a + RING_M - 1) * HALF_M + HALF_M) % RING_M = a % RING_M := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mul_mod, h2H, mul_one, Nat.mod_mod]
  have hR : ((a + 1101) + HALF_M) % RING_M = a % RING_M := by
    rw [Nat.add_assoc, hadd, Nat.add_mod_right]
  let x := ((2 * a + RING_M - 1) * HALF_M) % RING_M
  let y := (a + 1101) % RING_M
  have hx : x < RING_M := Nat.mod_lt _ (by decide)
  have hy : y < RING_M := Nat.mod_lt _ (by decide)
  have hH : HALF_M < RING_M := by decide
  have hxy : (x + HALF_M) % RING_M = (y + HALF_M) % RING_M := by
    show (((2 * a + RING_M - 1) * HALF_M) % RING_M + HALF_M) % RING_M =
        ((a + 1101) % RING_M + HALF_M) % RING_M
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hL, ← hR]
    simp only [Nat.add_mod, Nat.mod_mod]
  change x = y
  by_cases hc1 : x + HALF_M < RING_M <;> by_cases hc2 : y + HALF_M < RING_M
  · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hxy; omega
  · rw [Nat.mod_eq_of_lt hc1, mod_sub_of_ge (by omega) (by omega)] at hxy; omega
  · rw [mod_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt hc2] at hxy; omega
  · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at hxy; omega

/-- **Depth-11 No-Reuse Theorem (`Track2GeomNum.depth11_recycle_ok` lifted to `Route`)**:
    No single route `r` can hit a witness at `halfPos i j v₀ a` (`a ≤ 2^j`) and later hit a
    witness at `halfPos i k v₀ b` (`b ≤ 2^k`) for `j < k ≤ 10`, EXCEPT possibly when `k = 10`
    and `j ≤ 2`! -/
theorem no_witness_reuse_le_10 (r : Route) {i j k v₀ a b : ℕ}
    (hi : 10 ≤ i) (hk10 : k ≤ 10) (hjk : j < k)
    (ha : a ≤ 2 ^ j) (hb : b ≤ 2 ^ k)
    (hj : r.index (i + j) = halfPos i j v₀ a)
    (hk : r.index (i + k) = halfPos i k v₀ b) :
    k = 10 ∧ j ≤ 2 := by
  let g := k - j
  have hgk : i + k = (i + j) + g := by omega
  have hev := route_index_eq_dest r (by omega : 10 ≤ i + j) g
  rw [← hgk, hj, hk] at hev
  let u := routeBits r (i + j) g
  have hu : u < 2 ^ g := routeBits_lt r (i + j) g
  have hXeq : combRing.mulM (2 ^ g) (combRing.X (i + k)) = combRing.X (i + j) := by
    rw [hgk]; exact mul_two_pow_X (i + j) g
  have hLHS : halfPos i k v₀ b =
      combRing.addM v₀ (combRing.mulM (2 * b + RING_M - 1) (combRing.X (i + k))) := by
    unfold halfPos GateC.PrimeRing3.mulM
    have hM : combRing.M = RING_M := rfl
    rw [hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hRHS : dest (i + j) g u (halfPos i j v₀ a) =
      combRing.addM v₀ (combRing.mulM ((2 * a + RING_M - 1) * 2 ^ g + 2 * u) (combRing.X (i + k))) := by
    unfold dest halfPos
    rw [combRing.addM_assoc]
    congr 1
    have h1 : combRing.mulM ((2 * a + RING_M - 1) % RING_M) (combRing.X (i + j)) =
        combRing.mulM ((2 * a + RING_M - 1) * 2 ^ g) (combRing.X (i + k)) := by
      rw [← hXeq, ← combRing.mulM_assoc]
      unfold GateC.PrimeRing3.mulM
      have hM : combRing.M = RING_M := rfl
      rw [hM]
      simp only [Nat.mul_mod, Nat.mod_mod]
    have h2 : combRing.mulM u (combRing.X (i + j + g - 1)) =
        combRing.mulM (2 * u) (combRing.X (i + k)) := by
      have hi1 : i + k = (i + j + g - 1) + 1 := by omega
      rw [hi1, mulM_two_X_succ]
    rw [h1, h2]
    unfold GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
    have hM : combRing.M = RING_M := rfl
    rw [hM, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]
  rw [hLHS, hRHS, combRing.addM_comm v₀, combRing.addM_comm v₀] at hev
  have hcancel1 := combRing.addM_right_cancel (combRing.mulM_lt _ _) (combRing.mulM_lt _ _) v₀ hev
  have hp : Nat.Prime combRing.M := by change Nat.Prime 2203; decide +kernel
  have hcop : combRing.M.Coprime (combRing.X (i + k)) :=
    hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero _)) (combRing.X_lt _))
  have hmod2 : (2 * b + RING_M - 1) % RING_M = ((2 * a + RING_M - 1) * 2 ^ g + 2 * u) % RING_M := by
    have hmeq : Nat.ModEq combRing.M ((2 * b + RING_M - 1) * combRing.X (i + k))
        (((2 * a + RING_M - 1) * 2 ^ g + 2 * u) * combRing.X (i + k)) := hcancel1
    exact Nat.ModEq.cancel_right_of_coprime hcop hmeq
  have hmulH : ((2 * b + RING_M - 1) * HALF_M) % RING_M =
      (((2 * a + RING_M - 1) * 2 ^ g + 2 * u) * HALF_M) % RING_M := by
    rw [Nat.mul_mod, hmod2, ← Nat.mul_mod]
  have h2H : (2 * HALF_M) % RING_M = 1 := by decide
  have hR2 : (((2 * a + RING_M - 1) * 2 ^ g + 2 * u) * HALF_M) % RING_M =
      ((((a + 1101) % RING_M) * 2 ^ g) % RING_M + u) % RING_M := by
    have hstep : ((2 * a + RING_M - 1) * 2 ^ g + 2 * u) * HALF_M =
        ((2 * a + RING_M - 1) * HALF_M) * 2 ^ g + u * (2 * HALF_M) := by ring
    rw [hstep, Nat.add_mod, Nat.mul_mod _ (2 ^ g), mul_half_mod,
      Nat.mul_mod u (2 * HALF_M), h2H, mul_one, Nat.mod_mod]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [mul_half_mod, hR2, Nat.add_comm b 1101] at hmulH
  by_contra hnot
  have hkJ := depth11LoopK_sound depth11_recycle_ok (by omega : 10 - 10 < k) hk10
  have hjX := depth11LoopJ_sound hkJ hjk hnot
  have hdisj := depth11LoopX_sound hjX (by omega : a < 2 ^ j + 1)
  have hM : Track2GeomNum.M = RING_M := rfl
  have hne := arcDisjoint_sound (by decide : 1101 < Track2GeomNum.M)
    (Nat.mod_lt _ (by decide)) (by omega : b < 2 ^ k + 1) hu hdisj
  rw [hM] at hne
  exact hne hmulH

#print axioms extra_frontier_step
#print axioms nextFrontier_card_eq
#print axioms no_witness_reuse_le_10

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Track2Witness
