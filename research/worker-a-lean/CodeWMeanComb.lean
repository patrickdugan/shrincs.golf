import ShrincsGolfCandidate.Match.Tapered.CodeWCovFrontier
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanFactor

/-!
# Stage 4e-core: Exact `PathID`-Level Ring & Prefix Combiner Foundations (`CodeWMeanComb`)

This module establishes the pure `PathID`-level combiner decomposition and weighted
certificate/tree decoupling bounds needed for the `q`-donor mean-table closure:

1. Direct vs. combiner decomposition on `Fin q → PathID` (`mcDirect`, `hasComb`,
   `mcDirect_le_mcOf`, `mcOf_eq_mcDirect_of_not_hasComb`, `blockPayoff`, `blockPayoffDirect`).
2. Exact prefix-combiner reduction to layer 10 (`prefix_extra_step`, `prefix_extra_to_layer10`,
   `prefix_extra_pair`, `prefix_extra_quad`, `center_10_eq`, `center_10_one`,
   `pair_ready_of_extra`, and generalized certificate uniqueness `pays_unique_gen` / `pays_unique_row`).
3. Pure-`PathID` marginal bound (`pos_le_path`), core injection factorization
   (`avgPaths_inj_weighted_prod_le` / `avgPaths_inj_weighted_le`), certificate weighted bound
   (`avgPaths_occurs_weighted_le`), and tree-union weighted bounds (`avgPaths_tree_weighted_le`,
   `avgPaths_short_weighted_le`, `avgPaths_deep_weighted_le`, `avgPaths_pair_short_weighted_le`).
4. Exact single-step ring combiner (`bothDirect`) weighted decoupling
   (`avgPaths_bothDirect_prod_le` / `avgPaths_bothDirect_weighted_le`).
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanComb
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanFactor
open S2795.Budgets.SignV (qE qE_div)
open scoped ENNReal BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1000000

/-! ### 1. Direct vs. Combiner Decomposition on `Fin q → PathID` -/

theorem onPath_imp_known {S : Set Route} {l v : ℕ} (hl : l ≤ 49) (h : onPath S l v) :
    known S l v := by
  by_cases h49 : l = 49
  · subst h49
    simpa only [known, Nat.sub_self, knownRev] using h
  · exact (known_step (by omega)).mpr (.inl h)

open Classical in
/-- Pure direct (non-combiner) cut mask for block `b` and coordinate `u`. -/
noncomputable def mcDirect {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) : Bool :=
  let i := 5 * b.val + u.val
  decide (i < 49 ∧ onPath (pathSet p ps) (i + 1) ((pathOf p pid).sibling i))

/-- Existence of any extra (combiner-derived) sibling cut along target path `pid`. -/
def hasComb {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) : Prop :=
  ∃ i : Fin 49, extra (pathSet p ps) (i.val + 1) ((pathOf p pid).sibling i.val)

theorem mcDirect_le_mcOf {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) (u : Fin 5) :
    mcDirect p pid ps b u = true → mcOf p pid ps b u = true := by
  unfold mcDirect mcOf
  simp only [decide_eq_true_eq]
  rintro ⟨hlt, hon⟩
  exact ⟨hlt, onPath_imp_known (by omega) hon⟩

theorem mcOf_eq_mcDirect_of_not_hasComb {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (hno : ¬ hasComb p pid ps) :
    mcOf p pid ps = mcDirect p pid ps := by
  funext b u
  apply Bool.eq_iff_iff.mpr
  unfold mcOf mcDirect
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hk⟩
    refine ⟨hlt, ?_⟩
    by_contra hon
    exact hno ⟨⟨5 * b.val + u.val, hlt⟩, hk, hon⟩
  · rintro ⟨hlt, hon⟩
    exact ⟨hlt, onPath_imp_known (by omega) hon⟩

/-- Exact block depth-expectation payoff using full `mcOf` (direct + combiner cuts). -/
noncomputable def blockPayoff {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) : ℚ :=
  avgK q (fun X => (cdf5 (blockHeight (mcOf p pid ps b) (dOf p pid ps b) X) : ℚ) / (rankCount : ℚ))

/-- Direct-only block depth-expectation payoff using `mcDirect`. -/
noncomputable def blockPayoffDirect {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) : ℚ :=
  avgK q (fun X => (cdf5 (blockHeight (mcDirect p pid ps b) (dOf p pid ps b) X) : ℚ) / (rankCount : ℚ))

theorem cdf5_le_rankCount (v : Fin 5 → ℕ) : cdf5 v ≤ rankCount := by
  unfold cdf5
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem cdf5_mono {v w : Fin 5 → ℕ} (h : ∀ u, v u ≤ w u) : cdf5 v ≤ cdf5 w := by
  unfold cdf5
  refine Finset.card_le_card fun c hc => ?_
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, fun u => lt_of_lt_of_le (hc.2 u) (h u)⟩

theorem blockHeight_mono_mc {k : ℕ} {mc1 mc2 : Fin 5 → Bool}
    (hmc : ∀ u, mc1 u = true → mc2 u = true)
    (D : Fin 5 → Finset (Fin k)) (X : Fin k → Fin 5 → Fin 7) (u : Fin 5) :
    blockHeight mc1 D X u ≤ blockHeight mc2 D X u := by
  unfold blockHeight
  cases h1 : mc1 u
  · cases h2 : mc2 u
    · exact le_rfl
    · simpa only [Bool.false_eq_true, if_false, if_true] using
        Finset.sup_le fun d _ => (X d u).isLt
  · rw [hmc u h1]

theorem avgK_nonneg (k : ℕ) {F : (Fin k → Fin 5 → Fin 7) → ℚ} (hF : ∀ X, 0 ≤ F X) :
    0 ≤ avgK k F := by
  unfold avgK
  exact div_nonneg (Finset.sum_nonneg fun _ _ => hF _) (by positivity)

theorem avgK_le_one (k : ℕ) {F : (Fin k → Fin 5 → Fin 7) → ℚ} (hF : ∀ X, F X ≤ 1) :
    avgK k F ≤ 1 := by
  unfold avgK
  have hrc : (0 : ℚ) < (rankCount : ℚ) := by
    have : 0 < rankCount := by decide
    exact_mod_cast this
  have hpos : (0 : ℚ) < (rankCount : ℚ) ^ k := pow_pos hrc k
  rw [div_le_one hpos]
  calc
    ∑ x : Fin k → Fin rankCount, F (fun d => wordVec (x d))
      ≤ ∑ _x : Fin k → Fin rankCount, (1 : ℚ) := Finset.sum_le_sum fun x _ => hF _
    _ = ((Fintype.card (Fin k → Fin rankCount) : ℕ) : ℚ) := by simp
    _ = (rankCount : ℚ) ^ k := by simp

theorem avgK_mono (k : ℕ) {F G : (Fin k → Fin 5 → Fin 7) → ℚ} (h : ∀ X, F X ≤ G X) :
    avgK k F ≤ avgK k G := by
  unfold avgK
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

theorem blockPayoff_nonneg {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) (b : Fin 10) :
    0 ≤ blockPayoff p pid ps b :=
  avgK_nonneg q fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem blockPayoffDirect_nonneg {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) :
    0 ≤ blockPayoffDirect p pid ps b :=
  avgK_nonneg q fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem blockPayoff_le_one {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) (b : Fin 10) :
    blockPayoff p pid ps b ≤ 1 := by
  apply avgK_le_one
  intro X
  have hrc : (0 : ℚ) < (rankCount : ℚ) := by
    have : 0 < rankCount := by decide
    exact_mod_cast this
  rw [div_le_one hrc]
  exact_mod_cast cdf5_le_rankCount _

theorem blockPayoffDirect_le_one {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID)
    (b : Fin 10) :
    blockPayoffDirect p pid ps b ≤ 1 := by
  apply avgK_le_one
  intro X
  have hrc : (0 : ℚ) < (rankCount : ℚ) := by
    have : 0 < rankCount := by decide
    exact_mod_cast this
  rw [div_le_one hrc]
  exact_mod_cast cdf5_le_rankCount _

theorem prod_blockPayoff_nonneg {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    0 ≤ ∏ b : Fin 10, blockPayoff p pid ps b :=
  Finset.prod_nonneg fun b _ => blockPayoff_nonneg p pid ps b

theorem prod_blockPayoff_le_one {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    ∏ b : Fin 10, blockPayoff p pid ps b ≤ 1 :=
  Finset.prod_le_one (fun b _ => blockPayoff_nonneg p pid ps b)
    (fun b _ => blockPayoff_le_one p pid ps b)

theorem prod_blockPayoffDirect_nonneg {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    0 ≤ ∏ b : Fin 10, blockPayoffDirect p pid ps b :=
  Finset.prod_nonneg fun b _ => blockPayoffDirect_nonneg p pid ps b

theorem prod_blockPayoffDirect_le_one {q : ℕ} (p : Pos) (pid : PathID) (ps : Fin q → PathID) :
    ∏ b : Fin 10, blockPayoffDirect p pid ps b ≤ 1 :=
  Finset.prod_le_one (fun b _ => blockPayoffDirect_nonneg p pid ps b)
    (fun b _ => blockPayoffDirect_le_one p pid ps b)

theorem blockPayoffDirect_le_blockPayoff {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) (b : Fin 10) :
    blockPayoffDirect p pid ps b ≤ blockPayoff p pid ps b := by
  apply avgK_mono
  intro X
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast cdf5_mono (blockHeight_mono_mc (mcDirect_le_mcOf p pid ps b) _ X)

theorem blockPayoff_eq_direct_of_not_hasComb {q : ℕ} (p : Pos) (pid : PathID)
    (ps : Fin q → PathID) (hno : ¬ hasComb p pid ps) (b : Fin 10) :
    blockPayoff p pid ps b = blockPayoffDirect p pid ps b := by
  unfold blockPayoff blockPayoffDirect
  rw [mcOf_eq_mcDirect_of_not_hasComb p pid ps hno]

/-! ### 2. Exact Prefix-Combiner Reduction to Layer 10 -/

theorem prefix_extra_step {S : Set Route} {l i : ℕ} (hl : l < 10) (he : extra S l i) :
    extra S (l + 1) (2 * i) ∧ extra S (l + 1) (2 * i + 1) := by
  obtain ⟨hk, hn⟩ := he
  have hstep := ((known_step (by omega : l < 49)).mp hk).resolve_left hn
  have hchild (b : Bool) : extra S (l + 1) (child l i b) := by
    refine ⟨?_, ?_⟩
    · rcases hstep.2 b with hk' | ⟨r, hr, hsib, _⟩
      · exact hk'
      · have hp := prefix_parent hl r (!r.branch l)
        unfold Route.sibling at hsib
        rw [hsib, child, if_pos hl] at hp
        have hi : r.index l = i := by cases b <;> simp at hp <;> omega
        exact (hn ⟨r, hr, hi⟩).elim
    · rintro ⟨r, hr, hind⟩
      have hp := prefix_parent hl r (r.branch l)
      rw [Route.index] at hind
      rw [hind, child, if_pos hl] at hp
      have hi : r.index l = i := by cases b <;> simp at hp <;> omega
      exact hn ⟨r, hr, hi⟩
  have h0 : child l i false = 2 * i := by simp [child, hl]
  have h1 : child l i true = 2 * i + 1 := by simp [child, hl]
  exact ⟨h0 ▸ hchild false, h1 ▸ hchild true⟩

theorem prefix_extra_to_layer10 {S : Set Route} :
    ∀ {l : ℕ}, l ≤ 10 → ∀ i, extra S l i →
      ∀ off < 2 ^ (10 - l), extra S 10 (2 ^ (10 - l) * i + off) := by
  intro l hl
  generalize hd : 10 - l = d
  induction d generalizing l with
  | zero =>
    have hl10 : l = 10 := by omega
    subst hl10
    intro i he off hoff
    have hoff0 : off = 0 := by omega
    subst hoff0
    simpa using he
  | succ d ih =>
    intro i he off hoff
    have hlt : l < 10 := by omega
    obtain ⟨h0, h1⟩ := prefix_extra_step hlt he
    by_cases hhalf : off < 2 ^ d
    · have hrec := ih (by omega : l + 1 ≤ 10) (by omega) (2 * i) h0 off hhalf
      have hidx : 2 ^ d * (2 * i) + off = 2 ^ (d + 1) * i + off := by
        rw [pow_succ]; ring
      rwa [hidx] at hrec
    · have hrec := ih (by omega : l + 1 ≤ 10) (by omega) (2 * i + 1) h1 (off - 2 ^ d)
        (by rw [pow_succ] at hoff; omega)
      have hidx : 2 ^ d * (2 * i + 1) + (off - 2 ^ d) = 2 ^ (d + 1) * i + off := by
        have hmul : 2 ^ d * (2 * i + 1) = 2 ^ (d + 1) * i + 2 ^ d := by
          rw [pow_succ]; ring
        rw [hmul, Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_not_lt hhalf)]
      rwa [hidx] at hrec

theorem prefix_extra_pair {S : Set Route} {l i : ℕ} (hl : l < 10) (he : extra S l i) :
    extra S 10 (2 ^ (10 - l) * i) ∧ extra S 10 (2 ^ (10 - l) * i + 1) := by
  have h2 : 2 ≤ 2 ^ (10 - l) := by
    have : 1 ≤ 10 - l := by omega
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
  exact ⟨by simpa using prefix_extra_to_layer10 (by omega) i he 0 (by omega),
    prefix_extra_to_layer10 (by omega) i he 1 (by omega)⟩

theorem prefix_extra_quad {S : Set Route} {l i : ℕ} (hl : l ≤ 8) (he : extra S l i) :
    ∀ off < 4, extra S 10 (2 ^ (10 - l) * i + off) := by
  have h4 : 4 ≤ 2 ^ (10 - l) := by
    have : 2 ≤ 10 - l := by omega
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) this)
  intro off hoff
  exact prefix_extra_to_layer10 (by omega) i he off (by omega)

theorem prefix_layer10_pair_lt_ringM {l i : ℕ} (hl : l < 10) (hi : i < width l) :
    2 ^ (10 - l) * i + 1 < RING_M := by
  have hw : i < 2 ^ (l + 1) := by
    unfold width at hi
    rw [if_pos (by omega)] at hi
    exact hi
  have hmul : 2 ^ (10 - l) * (i + 1) ≤ 2 ^ 11 := by
    calc
      2 ^ (10 - l) * (i + 1) ≤ 2 ^ (10 - l) * 2 ^ (l + 1) := Nat.mul_le_mul_left _ hw
      _ = 2 ^ ((10 - l) + (l + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ 11 := by congr 1; omega
  have h2 : 2 ≤ 2 ^ (10 - l) := by
    have : 1 ≤ 10 - l := by omega
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
  have h2048 : 2 ^ 11 < RING_M := by decide
  rw [Nat.mul_add, mul_one] at hmul
  omega

theorem center_10_eq (w j : ℕ) : center 10 w j = (w + j) % RING_M := by
  unfold center GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
  change (w + 2 * j * combRing.X 10 % RING_M) % RING_M = (w + j) % RING_M
  have hx : 2 * combRing.X 10 ≡ 1 [MOD RING_M] := by
    rw [xC]
    simpa only [zero_add, pow_one, add_zero] using scale_x 0
  have hmul : 2 * j * combRing.X 10 ≡ j [MOD RING_M] := by
    have h1 := hx.mul_left j
    rw [mul_one] at h1
    simpa only [mul_assoc, mul_left_comm j 2] using h1
  exact (Nat.ModEq.add_left w ((Nat.mod_modEq _ _).trans hmul))

theorem center_10_one {w : ℕ} (hw : w + 1 < RING_M) : center 10 w 1 = w + 1 := by
  rw [center_10_eq, Nat.mod_eq_of_lt hw]

theorem pair_ready_of_extra {S : Set Route} {w : ℕ} (hw : w + 1 < RING_M)
    (he0 : extra S 10 w) (he1 : extra S 10 (w + 1))
    (hnodeep : ¬ ∃ u : Fin 30, ∃ y : Fin RING_M, deep S (10 + u.val) y.val) :
    ready S 9 10 w 0 [true, true] := by
  have hr (x : ℕ) (hx : extra S 10 x) : recover S 9 10 x := by
    have hds := deep_or_short (t := 0) (by decide) (by simpa only [add_zero] using hx)
    rcases hds with hshort | ⟨u, _, y, hdeep⟩
    · simpa only [Nat.sub_zero, show min 39 9 = 9 by decide, add_zero] using hshort
    · exact (hnodeep ⟨u, y, hdeep⟩).elim
  simp only [ready, center_zero (by omega : w < RING_M), center_10_one hw, true_implies, and_true]
  exact ⟨hr w he0, hr (w + 1) he1⟩

/-- Generalized label bounds for any initial row length `m₀ * 2 ^ d`. -/
theorem label_bounds_gen (k d m₀ : ℕ) (xs : Row) (hx : xs.length = m₀ * 2 ^ d)
    (c : Cert) (hc : c ∈ trees k d xs) :
    c.Nodup ∧ ∀ u ∈ c, d ≤ u.1 ∧ u.1 < d + k ∧ u.2 ≤ m₀ * 2 ^ u.1 := by
  induction k generalizing d xs c with
  | zero =>
    rw [trees] at hc
    split at hc <;> simp_all
  | succ k ih =>
    rw [trees, List.mem_flatMap] at hc
    obtain ⟨s, hs, hc⟩ := hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hn, hm, he⟩ := row_slots xs s hs
    have hlen : s.next.length = m₀ * 2 ^ (d + 1) := by
      rw [he, hx, pow_succ']; ring
    obtain ⟨hn', hm'⟩ := ih (d + 1) s.next hlen t ht
    simp only [attach, List.nodup_append]
    constructor
    · refine ⟨hn.map (fun a b h => congrArg Prod.snd h), hn', ?_⟩
      rintro u hu _ hu' rfl
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      exact Nat.not_succ_le_self d (hm' (d, j) hu').1
    · intro u hu
      rcases List.mem_append.mp hu with h | h
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        exact ⟨le_rfl, by simp, by rw [← hx]; exact hm _ hj⟩
      · obtain ⟨h1, h2, h3⟩ := hm' _ h
        exact ⟨by omega, by omega, h3⟩

/-- Generalized ordered uniqueness for any row multiplier `m₀` with `m₀ * 2 ^ y.1 ≤ 512` and `y.1 ≤ 9`. -/
theorem ordered_unique_gen (h : Route) {l v m₀ : ℕ} (hl : 10 ≤ l) {x y : Label}
    (hx : x.2 ≤ m₀ * 2 ^ x.1) (hy : y.2 ≤ m₀ * 2 ^ y.1)
    (hlt : x.1 ≤ y.1) (hu : y.1 ≤ 9) (hm512 : m₀ * 2 ^ y.1 ≤ 512)
    (ha : pays l v h x) (hb : pays l v h y) : x = y := by
  let d := y.1 - x.1
  let t := l + x.1 - 10
  have hs : d + x.1 = y.1 := by unfold d; omega
  have h1 : 2 ^ d ≤ 512 := Nat.pow_le_pow_right (by decide) (by omega : d ≤ 9)
  have h2 : 2 ^ d * x.2 ≤ 512 := by
    calc
      2 ^ d * x.2 ≤ 2 ^ d * (m₀ * 2 ^ x.1) := Nat.mul_le_mul_left _ hx
      _ = m₀ * (2 ^ d * 2 ^ x.1) := by ring
      _ = m₀ * 2 ^ y.1 := by rw [← pow_add, hs]
      _ ≤ 512 := hm512
  unfold pays at ha hb
  rw [show l + x.1 = 10 + t by unfold t; omega] at ha
  rw [show l + y.1 = 10 + (t + d) by unfold t; omega] at hb
  obtain ⟨hd, hj⟩ := slot_gap h t v x.2 y.2 d h1 h2 (hy.trans hm512) ha hb
  exact Prod.ext (by omega) hj

/-- Generalized certificate label uniqueness covering `[true]` (`k ≤ 10`), `[true, true]` (`k ≤ 9`),
    and any row with `xs.length * 2 ^ (k - 1) ≤ 512` and `k ≤ 10`. -/
theorem pays_unique_gen {k l v : ℕ} {xs : Row} (hk : k ≤ 10)
    (hm : xs.length * 2 ^ (k - 1) ≤ 512) {c : Cert} (hc : c ∈ trees k 0 xs)
    (h : Route) (hl : 10 ≤ l) {x y : Label} (hx : x ∈ c) (hy : y ∈ c)
    (ha : pays l v h x) (hb : pays l v h y) : x = y := by
  have hbnd := (label_bounds_gen k 0 xs.length xs (by simp) c hc).2
  obtain ⟨_, ha1, ha2⟩ := hbnd x hx
  obtain ⟨_, hb1, hb2⟩ := hbnd y hy
  rcases le_total x.1 y.1 with hd | hd
  · have hy512 : xs.length * 2 ^ y.1 ≤ 512 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : y.1 ≤ k - 1))).trans hm
    exact ordered_unique_gen h hl ha2 hb2 hd (by omega) hy512 ha hb
  · have hx512 : xs.length * 2 ^ x.1 ≤ 512 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : x.1 ≤ k - 1))).trans hm
    exact (ordered_unique_gen h hl hb2 ha2 hd (by omega) hx512 hb ha).symm

/-- Specialized certificate uniqueness for width-2 rows (`xs.length = 2`, `k ≤ 9`). -/
theorem pays_unique_row {k l v : ℕ} {xs : Row} (hlen : xs.length = 2) (hk : k ≤ 9)
    {c : Cert} (hc : c ∈ trees k 0 xs) (h : Route) (hl : 10 ≤ l)
    {x y : Label} (hx : x ∈ c) (hy : y ∈ c)
    (ha : pays l v h x) (hb : pays l v h y) : x = y := by
  have hm : xs.length * 2 ^ (k - 1) ≤ 512 := by
    rw [hlen]
    have hpow : 2 ^ (k - 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2 * 2 ^ (k - 1) ≤ 2 * 2 ^ 8 := Nat.mul_le_mul_left 2 hpow
      _ = 512 := by decide
  exact pays_unique_gen (by omega) hm hc h hl hx hy ha hb

/-! ### 3. Pure-`PathID` Weighted Combiner Decoupling -/

/-- Uniform expectation over a single `PathID`. -/
def avgPaths1 (f : PathID → ℚ) : ℚ :=
  (∑ a : PathID, f a) / (2 ^ 50 : ℚ)

theorem avgPaths_nonneg (q : ℕ) {f : (Fin q → PathID) → ℚ} (hf : ∀ ps, 0 ≤ f ps) :
    0 ≤ avgPaths q f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by positivity)

theorem avgPaths_mono (q : ℕ) {f g : (Fin q → PathID) → ℚ} (h : ∀ ps, f ps ≤ g ps) :
    avgPaths q f ≤ avgPaths q g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

theorem avgPaths_add (q : ℕ) (f g : (Fin q → PathID) → ℚ) :
    avgPaths q (fun ps => f ps + g ps) = avgPaths q f + avgPaths q g := by
  unfold avgPaths
  rw [Finset.sum_add_distrib, add_div]

theorem avgPaths_sum {ι : Type*} (q : ℕ) (s : Finset ι) (f : ι → (Fin q → PathID) → ℚ) :
    avgPaths q (fun ps => ∑ i ∈ s, f i ps) = ∑ i ∈ s, avgPaths q (f i) := by
  unfold avgPaths
  rw [Finset.sum_comm, Finset.sum_div]

private theorem card_filter_route_index (p : Pos) (t v : ℕ) :
    (Finset.univ.filter fun x : Fin routes => (Route.ofRank p x).index (10 + t) = v).card =
      (Finset.univ.filter fun a : PathID => (pathOf p a).index (10 + t) = v).card *
        rankCount ^ 10 := by
  rw [Finset.card_filter, Finset.card_filter, ← eChoice.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : PathID) (z : DepthID),
      (if (Route.ofRank p (eChoice (a, z))).index (10 + t) = v then (1 : ℕ) else 0) =
      (if (pathOf p a).index (10 + t) = v then 1 else 0) := by
    intro a z
    rw [ofRank_index_eq p (eChoice (a, z)) (10 + t), eChoice.symm_apply_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm (rankCount ^ 10)]
  rw [← Finset.sum_mul]

/-- Pure `PathID` marginal upper bound derived from `CodeWCovGame.pos_le`. -/
theorem pos_le_path (p : Pos) (t v : ℕ) (ht : t ≤ 39) :
    ((Finset.univ.filter fun a : PathID => (pathOf p a).index (10 + t) = v).card : ℚ) /
        (2 ^ 50 : ℚ) ≤ marginal t := by
  have hpr :
      Pr[fun x => (Route.ofRank p x).index (10 + t) = v | draws1] =
        qE (((Finset.univ.filter fun a : PathID => (pathOf p a).index (10 + t) = v).card : ℚ) /
          (2 ^ 50 : ℚ)) := by
    rw [draws1, probEvent_uniformSample, Fintype.card_fin, card_filter_route_index p t v]
    have hroutes : routes = 2 ^ 50 * rankCount ^ 10 := rfl
    rw [hroutes, Nat.cast_mul, Nat.cast_mul]
    have hrc_ne : ((rankCount ^ 10 : ℕ) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero 10 (by decide : rankCount ≠ 0))
    have hrc_top : ((rankCount ^ 10 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.mul_div_mul_right _ _ hrc_ne hrc_top]
    have hq := qE_div
      (Finset.univ.filter fun a : PathID => (pathOf p a).index (10 + t) = v).card
      (Nat.two_pow_pos 50)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hq.symm
  have hle_enn :
      qE (((Finset.univ.filter fun a : PathID => (pathOf p a).index (10 + t) = v).card : ℚ) /
        (2 ^ 50 : ℚ)) ≤ qE (marginal t) := by
    rw [← hpr]
    exact pos_le p t v ht
  unfold qE at hle_enn
  have hmarg_r : (0 : ℝ) ≤ (marginal t : ℝ) := by exact_mod_cast marginal_nn t
  have hle_r :
      ((((Finset.univ.filter fun a : PathID => (pathOf p a).index (10 + t) = v).card : ℚ) /
        (2 ^ 50 : ℚ) : ℚ) : ℝ) ≤ (marginal t : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff hmarg_r).mp hle_enn
  exact_mod_cast hle_r

theorem avgPaths1_index_le (p : Pos) (t v : ℕ) (ht : t ≤ 39) :
    avgPaths1 (fun a => if (pathOf p a).index (10 + t) = v then 1 else 0) ≤ marginal t := by
  unfold avgPaths1
  dsimp only
  rw [Finset.sum_boole]
  exact pos_le_path p t v ht

/-- Cardinality of the complement of the image of `f : Fin m ↪ Fin q`. -/
theorem card_compl_range {m q : ℕ} (f : Fin m ↪ Fin q) :
    Fintype.card {i : Fin q // i ∉ Set.range f} = q - m := by
  classical
  have hcard_img : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hcompl : (Finset.univ \ Finset.univ.image f).card = q - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_img]
  have heq : Fintype.card {i : Fin q // i ∉ Set.range f} =
      (Finset.univ \ Finset.univ.image f).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp [Set.mem_range]
  exact heq.trans hcompl

/-- Canonical bijection indexing the `q - m` coordinates outside `Set.range f`. -/
noncomputable def remEquiv {m q : ℕ} (f : Fin m ↪ Fin q) :
    Fin (q - m) ≃ {i : Fin q // i ∉ Set.range f} :=
  (Fintype.equivFinOfCardEq (card_compl_range f)).symm

/-- Splitting `Fin q → PathID` into the `m` coordinates in `Set.range f` and the `q - m` remaining coordinates. -/
noncomputable def splitByEmb {m q : ℕ} (f : Fin m ↪ Fin q) :
    (Fin q → PathID) ≃ (Fin m → PathID) × (Fin (q - m) → PathID) where
  toFun ps := (fun j => ps (f j), fun r => ps (remEquiv f r).val)
  invFun p i :=
    if h : i ∈ Set.range f then p.1 (Classical.choose h) else p.2 ((remEquiv f).symm ⟨i, h⟩)
  left_inv ps := by
    funext i
    by_cases h : i ∈ Set.range f
    · simp only [dif_pos h, Classical.choose_spec h]
    · simp only [dif_neg h, Equiv.apply_symm_apply]
  right_inv p := by
    apply Prod.ext <;> funext j
    · have h : f j ∈ Set.range f := ⟨j, rfl⟩
      simp only [dif_pos h]
      exact congrArg p.1 (f.injective (Classical.choose_spec h))
    · have h : (remEquiv f j).val ∉ Set.range f := (remEquiv f j).property
      simp only [dif_neg h, Subtype.coe_eta, Equiv.symm_apply_apply]

/-- **Core Injection Factorization (Product-Weighted Version)**:
    Allows each paying donor `j : Fin m` to carry its own non-negative weight `W j (ps (f j))`
    while decoupling the remaining `q - m` coordinates into `avgPaths (q - m) Ψ`. -/
theorem avgPaths_inj_weighted_prod_le {m q : ℕ} (f : Fin m ↪ Fin q)
    (P : Fin m → PathID → Prop) [∀ j, DecidablePred (P j)]
    (W : Fin m → PathID → ℚ) (hW_nn : ∀ j a, 0 ≤ W j a)
    (B : Fin m → ℚ) (hB : ∀ j, avgPaths1 (fun a => if P j a then W j a else 0) ≤ B j)
    (Φ : (Fin q → PathID) → ℚ)
    (Ψ : (Fin (q - m) → PathID) → ℚ) (hΨ_nn : ∀ ys, 0 ≤ Ψ ys)
    (hbound : ∀ ps : Fin q → PathID, (∀ j, P j (ps (f j))) →
      Φ ps ≤ (∏ j : Fin m, W j (ps (f j))) * Ψ (fun r => ps (remEquiv f r).val)) :
    avgPaths q (fun ps => if (∀ j, P j (ps (f j))) then Φ ps else 0)
      ≤ (∏ j : Fin m, B j) * avgPaths (q - m) Ψ := by
  have hmq : m ≤ q := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hpt : ∀ ps : Fin q → PathID,
      (if (∀ j, P j (ps (f j))) then Φ ps else 0) ≤
      (∏ j : Fin m, if P j (ps (f j)) then W j (ps (f j)) else 0) *
        Ψ (fun r => ps (remEquiv f r).val) := by
    intro ps
    by_cases hp : ∀ j, P j (ps (f j))
    · simp only [if_pos hp]
      have hprod : (∏ j : Fin m, if P j (ps (f j)) then W j (ps (f j)) else 0) =
          ∏ j : Fin m, W j (ps (f j)) :=
        Finset.prod_congr rfl fun j _ => if_pos (hp j)
      rw [hprod]
      exact hbound ps hp
    · rw [if_neg hp]
      obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp hp
      have hz : (∏ j : Fin m, if P j (ps (f j)) then W j (ps (f j)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
      rw [hz, zero_mul]
  have hstep1 := avgPaths_mono q hpt
  have hfact :
      avgPaths q (fun ps =>
        (∏ j : Fin m, if P j (ps (f j)) then W j (ps (f j)) else 0) *
          Ψ (fun r => ps (remEquiv f r).val)) =
      (∏ j : Fin m, avgPaths1 (fun a => if P j a then W j a else 0)) * avgPaths (q - m) Ψ := by
    unfold avgPaths avgPaths1
    rw [← (splitByEmb f).symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (xs : Fin m → PathID) (ys : Fin (q - m) → PathID),
        (∏ j : Fin m, if P j ((splitByEmb f).symm (xs, ys) (f j))
            then W j ((splitByEmb f).symm (xs, ys) (f j)) else 0) *
          Ψ (fun r => (splitByEmb f).symm (xs, ys) (remEquiv f r).val) =
        (∏ j : Fin m, if P j (xs j) then W j (xs j) else 0) * Ψ ys := by
      intro xs ys
      have heq := (splitByEmb f).apply_symm_apply (xs, ys)
      have h1 : (fun j => (splitByEmb f).symm (xs, ys) (f j)) = xs := congrArg Prod.fst heq
      have h2 : (fun r => (splitByEmb f).symm (xs, ys) (remEquiv f r).val) = ys :=
        congrArg Prod.snd heq
      rw [h2]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj := congrFun h1 j
      rw [hj]
    simp_rw [hsplit]
    rw [← Finset.sum_mul_sum, ← Fintype.prod_sum (fun j a => if P j a then W j a else 0),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, div_mul_div_comm, ← pow_add,
      Nat.add_sub_of_le hmq]
  refine hstep1.trans ?_
  rw [hfact]
  refine mul_le_mul_of_nonneg_right ?_ (avgPaths_nonneg (q - m) hΨ_nn)
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => hB j)
  unfold avgPaths1
  refine div_nonneg (Finset.sum_nonneg fun a _ => ?_) (by positivity)
  split_ifs
  · exact hW_nn j a
  · exact le_rfl

/-- **Core Injection Factorization (`avgPaths_inj_weighted_le`)**:
    Decouples `m` independent coordinates `f : Fin m ↪ Fin q` satisfying predicates `P j`
    from any upper bound `Ψ` depending only on the remaining `q - m` coordinates. -/
theorem avgPaths_inj_weighted_le {m q : ℕ} (f : Fin m ↪ Fin q)
    (P : Fin m → PathID → Prop) [∀ j, DecidablePred (P j)]
    (B : Fin m → ℚ) (hB : ∀ j, avgPaths1 (fun a => if P j a then 1 else 0) ≤ B j)
    (Φ : (Fin q → PathID) → ℚ)
    (Ψ : (Fin (q - m) → PathID) → ℚ) (hΨ_nn : ∀ ys, 0 ≤ Ψ ys)
    (hbound : ∀ ps : Fin q → PathID, (∀ j, P j (ps (f j))) →
      Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val)) :
    avgPaths q (fun ps => if (∀ j, P j (ps (f j))) then Φ ps else 0)
      ≤ (∏ j : Fin m, B j) * avgPaths (q - m) Ψ := by
  refine avgPaths_inj_weighted_prod_le f P (fun _ _ => 1) (fun _ _ => zero_le_one) B hB
    Φ Ψ hΨ_nn ?_
  intro ps hp
  simpa only [Finset.prod_const_one, one_mul] using hbound ps hp

open Classical in
/-- **Certificate Weighted Bound (`avgPaths_occurs_weighted_le`)**:
    For any certificate `c ∈ trees k 0 xs` (with `k ≤ 10`, `xs.length * 2^(k-1) ≤ 512`, `t + k ≤ 39`),
    decouples the `c.length` distinct paying donors from the remaining `q - c.length` donors. -/
theorem avgPaths_occurs_weighted_le {q k t v : ℕ} {xs : Row} (p : Pos)
    (ht : t + k ≤ 39) (hk : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    {c : Cert} (hc : c ∈ trees k 0 xs)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (Ψ : (Fin (q - c.length) → PathID) → ℚ) (hΨ_nn : ∀ ys, 0 ≤ Ψ ys)
    (hbound : ∀ (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID),
      (∀ j, pays (10 + t) v (pathOf p (ps (f j))) (c.get j)) →
      Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val)) :
    avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c then Φ ps else 0)
      ≤ (q.descFactorial c.length : ℚ) * (marginal t) ^ c.length * avgPaths (q - c.length) Ψ := by
  let P (j : Fin c.length) (a : PathID) : Prop := pays (10 + t) v (pathOf p a) (c.get j)
  let G (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID) : ℚ :=
    if (∀ j, P j (ps (f j))) then Φ ps else 0
  have hL := label_bounds_gen k 0 xs.length xs (by simp) c hc
  have hpt : ∀ ps : Fin q → PathID,
      (if occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) ≤
      ∑ f : Fin c.length ↪ Fin q, G f ps := by
    intro ps
    by_cases ho : occurs (pathSet p ps) (10 + t) v c
    · rw [if_pos ho]
      have h0 (j : Fin c.length) : ∃ i : Fin q, P j (ps i) := by
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := ho (c.get j) (c.get_mem j)
        exact ⟨i, hi⟩
      choose f hf using h0
      have hinj : Function.Injective f := by
        intro i j he
        have hi := hf i
        rw [he] at hi
        exact hL.1.get_inj_iff.mp
          (pays_unique_gen hk hm hc (pathOf p (ps (f j))) (by omega)
            (c.get_mem i) (c.get_mem j) hi (hf j))
      let emb : Fin c.length ↪ Fin q := ⟨f, hinj⟩
      have hterm : Φ ps = G emb ps := (if_pos hf).symm
      rw [hterm]
      exact Finset.single_le_sum (f := fun g => G g ps)
        (fun g _ => by unfold G; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]) (Finset.mem_univ emb)
    · rw [if_neg ho]
      refine Finset.sum_nonneg fun g _ => ?_
      unfold G
      split_ifs
      · exact hΦ_nn ps
      · exact le_rfl
  have hB (j : Fin c.length) : avgPaths1 (fun a => if P j a then 1 else 0) ≤ marginal t := by
    have hj_lt : (c.get j).1 < k := by
      simpa only [zero_add] using (hL.2 _ (c.get_mem j)).2.1
    have hP : (fun a => if P j a then (1 : ℚ) else 0) =
        (fun a => if (pathOf p a).index (10 + (t + (c.get j).1)) =
            slot (10 + t + (c.get j).1) v (c.get j).2 then 1 else 0) := by
      funext a
      simp only [P, pays, Nat.add_assoc]
    rw [hP]
    exact (avgPaths1_index_le p (t + (c.get j).1) _ (by omega)).trans
      (marginal_step_rat (Nat.le_add_right t _) (by omega))
  calc
    avgPaths q (fun ps => if occurs (pathSet p ps) (10 + t) v c then Φ ps else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin c.length ↪ Fin q, G f ps) :=
        avgPaths_mono q hpt
    _ = ∑ f : Fin c.length ↪ Fin q, avgPaths q (G f) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _f : Fin c.length ↪ Fin q, (∏ _j : Fin c.length, marginal t) * avgPaths (q - c.length) Ψ :=
        Finset.sum_le_sum fun f _ =>
          avgPaths_inj_weighted_le f P (fun _ => marginal t) hB Φ Ψ hΨ_nn (hbound f)
    _ = (q.descFactorial c.length : ℚ) * (marginal t) ^ c.length * avgPaths (q - c.length) Ψ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

open Classical in
/-- Auxiliary weighted union over any sublist `cs` of `trees k 0 xs`. -/
private theorem avgPaths_cert_list_weighted_le {q k t v m : ℕ} {xs : Row} (p : Pos)
    (ht : t + k ≤ 39) (hk : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (w : Law) (b M_rem : ℚ) (hb : 0 ≤ b) (hM : 0 ≤ M_rem)
    (hp : ∀ n ≥ m, (q.descFactorial n : ℚ) * marginal t ^ n ≤ b * w.z ^ n)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (cs : List Cert) (hcs : ∀ c ∈ cs, c ∈ trees k 0 xs)
    (hrem : ∀ c ∈ cs, m ≤ c.length →
      ∃ Ψ : (Fin (q - c.length) → PathID) → ℚ,
        (∀ ys, 0 ≤ Ψ ys) ∧ avgPaths (q - c.length) Ψ ≤ M_rem ∧
        (∀ (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID),
          (∀ j, pays (10 + t) v (pathOf p (ps (f j))) (c.get j)) →
          Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val))) :
    avgPaths q (fun ps =>
      if (∃ c ∈ cs, m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c) then Φ ps else 0)
      ≤ b * series w.z cs * M_rem := by
  induction cs with
  | nil =>
    simp [avgPaths, series]
  | cons c cs ih =>
    have hsplit : ∀ ps : Fin q → PathID,
        (if (∃ u ∈ c :: cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0) ≤
        (if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) +
        (if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0) := by
      intro ps
      by_cases h1 : m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c
      · rw [if_pos ⟨c, List.mem_cons_self, h1⟩, if_pos h1]
        have h2 : 0 ≤ (if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u)
            then Φ ps else 0) := by
          split_ifs
          · exact hΦ_nn ps
          · exact le_rfl
        linarith
      · rw [if_neg h1, zero_add]
        by_cases h2 : ∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u
        · rw [if_pos h2, if_pos (by obtain ⟨u, hu, h⟩ := h2; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩)]
        · have h12 : ¬ ∃ u ∈ c :: cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u := by
            rintro ⟨u, hu, h⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact h1 h
            · exact h2 ⟨u, hu', h⟩
          rw [if_neg h12, if_neg h2]
    have hhead :
        avgPaths q (fun ps => if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0)
          ≤ b * w.z ^ c.length * M_rem := by
      by_cases hmc : m ≤ c.length
      · simp only [hmc, true_and]
        obtain ⟨Ψ, hΨ_nn, hΨ_le, hΨ_bd⟩ := hrem c List.mem_cons_self hmc
        have hocc := avgPaths_occurs_weighted_le p ht hk hm (hcs c List.mem_cons_self)
          Φ hΦ_nn Ψ hΨ_nn hΨ_bd
        have h1 : (q.descFactorial c.length : ℚ) * marginal t ^ c.length * avgPaths (q - c.length) Ψ ≤
            (b * w.z ^ c.length) * avgPaths (q - c.length) Ψ :=
          mul_le_mul_of_nonneg_right (hp c.length hmc) (avgPaths_nonneg _ hΨ_nn)
        have h2 : (b * w.z ^ c.length) * avgPaths (q - c.length) Ψ ≤ (b * w.z ^ c.length) * M_rem :=
          mul_le_mul_of_nonneg_left hΨ_le (mul_nonneg hb (pow_nonneg w.hz _))
        exact hocc.trans (h1.trans h2)
      · simp only [hmc, false_and, ↓reduceIte, avgPaths, Finset.sum_const_zero, zero_div]
        exact mul_nonneg (mul_nonneg hb (pow_nonneg w.hz _)) hM
    have htail := ih (fun u hu => hcs u (List.mem_cons_of_mem _ hu))
      (fun u hu => hrem u (List.mem_cons_of_mem _ hu))
    calc
      avgPaths q (fun ps =>
          if (∃ u ∈ c :: cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0)
        ≤ avgPaths q (fun ps =>
            (if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) +
            (if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0)) :=
          avgPaths_mono q hsplit
      _ = avgPaths q (fun ps => if m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c then Φ ps else 0) +
          avgPaths q (fun ps =>
            if (∃ u ∈ cs, m ≤ u.length ∧ occurs (pathSet p ps) (10 + t) v u) then Φ ps else 0) :=
          avgPaths_add q _ _
      _ ≤ b * w.z ^ c.length * M_rem + b * series w.z cs * M_rem := add_le_add hhead htail
      _ = b * series w.z (c :: cs) * M_rem := by simp [series]; ring

open Classical in
/-- **Tree-Union Weighted Bound (`avgPaths_tree_weighted_le`)**:
    Bounds the weighted expectation over all certificates `c ∈ trees k 0 xs` of length `≥ m`
    by `b * weight w false xs * M_rem`. -/
theorem avgPaths_tree_weighted_le {q k t v m : ℕ} {xs : Row} (p : Pos)
    (ht : t + k ≤ 39) (hk : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (w : Law) (b M_rem : ℚ) (hb : 0 ≤ b) (hM : 0 ≤ M_rem)
    (hp : ∀ n ≥ m, (q.descFactorial n : ℚ) * marginal t ^ n ≤ b * w.z ^ n)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (hrem : ∀ c ∈ trees k 0 xs, m ≤ c.length →
      ∃ Ψ : (Fin (q - c.length) → PathID) → ℚ,
        (∀ ys, 0 ≤ Ψ ys) ∧ avgPaths (q - c.length) Ψ ≤ M_rem ∧
        (∀ (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID),
          (∀ j, pays (10 + t) v (pathOf p (ps (f j))) (c.get j)) →
          Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val))) :
    avgPaths q (fun ps =>
      if (∃ c ∈ trees k 0 xs, m ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c) then Φ ps else 0)
      ≤ b * weight w false xs * M_rem := by
  have hlist := avgPaths_cert_list_weighted_le p ht hk hm w b M_rem hb hM hp Φ hΦ_nn
    (trees k 0 xs) (fun _ h => h) hrem
  refine hlist.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hM
  exact mul_le_mul_of_nonneg_left (trees_le w k 0 xs) hb

/-- Third-order falling-factorial discount factor `((q - 1) * (q - 2)) / q^2`. -/
def discount3 (q : ℕ) : ℚ :=
  ((q - 1 : ℕ) : ℚ) * ((q - 2 : ℕ) : ℚ) / ((q : ℚ) ^ 2)

theorem disc3_nn (q : ℕ) : 0 ≤ discount3 q := by
  unfold discount3; positivity

theorem desc3 {q n : ℕ} (hq : 0 < q) (hn : 3 ≤ n) :
    (q.descFactorial n : ℚ) ≤ discount3 q * (q : ℚ) ^ n := by
  apply desc_count hn
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_mul, Nat.cast_mul, discount3]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  exact le_of_eq (by field_simp [hq0])

theorem pair_ordinary_price {q n t : ℕ} (hq : 0 < q) (hn : 3 ≤ n) :
    (q.descFactorial n : ℚ) * marginal t ^ n ≤ discount3 q * ((q : ℚ) * marginal t) ^ n := by
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (desc3 hq hn) (pow_nonneg (marginal_nn t) _)

/-- Exact `O((q * marginal t)^3)` regular-law price for an adjacent pair `[true, true]`
    (`discount3 q * (w.c * w.a)`). -/
def regularPairPrice (q t : ℕ) : ℚ :=
  let z := (q : ℚ) * marginal t
  discount3 q * (z ^ 2 * (1 + 7 / 2 * z) * (z + z ^ 2))

theorem regularPairPrice_nn (q t : ℕ) : 0 ≤ regularPairPrice q t := by
  have := marginal_nn t
  exact mul_nonneg (disc3_nn q) (by positivity)

open Classical in
/-- **Short single-node weighted bound** (`xs = [true]`, `k ≤ 10`, `m = 2`):
    bounded by `primary q t * M_rem`. -/
theorem avgPaths_short_weighted_le {q k t v : ℕ} (p : Pos)
    (hq : 0 < q) (hQ : q ≤ 80) (ht : t + k ≤ 39) (hv : v < RING_M) (hk : k ≤ 10)
    (M_rem : ℚ) (hM : 0 ≤ M_rem)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (hrem : ∀ c ∈ trees k 0 [true], 2 ≤ c.length →
      ∃ Ψ : (Fin (q - c.length) → PathID) → ℚ,
        (∀ ys, 0 ≤ Ψ ys) ∧ avgPaths (q - c.length) Ψ ≤ M_rem ∧
        (∀ (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID),
          (∀ j, pays (10 + t) v (pathOf p (ps (f j))) (c.get j)) →
          Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val))) :
    avgPaths q (fun ps => if recover (pathSet p ps) k (10 + t) v then Φ ps else 0)
      ≤ primary q t * M_rem := by
  let w := regular ((q : ℚ) * marginal t) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn _))
    (load_le hQ (by omega))
  have h1 : ∀ ps : Fin q → PathID,
      (if recover (pathSet p ps) k (10 + t) v then Φ ps else 0) ≤
      (if (∃ c ∈ trees k 0 [true], 2 ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c)
        then Φ ps else 0) := by
    intro ps
    by_cases hr : recover (pathSet p ps) k (10 + t) v
    · obtain ⟨c, hc, ho, hlen, _⟩ := actual_tree _ k (10 + t) v 0 [true] ((single_ready hv k).mpr hr)
      rw [if_pos hr, if_pos ⟨c, hc, hlen (by decide), ho⟩]
    · rw [if_neg hr]
      split_ifs
      · exact hΦ_nn ps
      · exact le_rfl
  have hm : ([true] : Row).length * 2 ^ (k - 1) ≤ 512 := by
    simp only [List.length_singleton, one_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - 1 ≤ 9)).trans_eq (by decide)
  have htree := avgPaths_tree_weighted_le (xs := [true]) p ht hk hm w (discount q) M_rem
    (disc_nn q) hM (fun n hn => ordinary_price hq hn) Φ hΦ_nn hrem
  have hwt : discount q * weight w false [true] = primary q t := by
    simp [weight, unitCost, w, regular, primary]
  rw [hwt] at htree
  exact (avgPaths_mono q h1).trans htree

open Classical in
/-- **Deep single-node weighted bound** (`xs = [true]`, `k = 10`, `m = 11`):
    bounded by `tailPrice q t * M_rem`. -/
theorem avgPaths_deep_weighted_le {q t v : ℕ} (p : Pos)
    (hq : 0 < q) (hQ : q ≤ 80) (ht : t ≤ 29) (hv : v < RING_M)
    (M_rem : ℚ) (hM : 0 ≤ M_rem)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (hrem : ∀ c ∈ trees 10 0 [true], 11 ≤ c.length →
      ∃ Ψ : (Fin (q - c.length) → PathID) → ℚ,
        (∀ ys, 0 ≤ Ψ ys) ∧ avgPaths (q - c.length) Ψ ≤ M_rem ∧
        (∀ (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID),
          (∀ j, pays (10 + t) v (pathOf p (ps (f j))) (c.get j)) →
          Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val))) :
    avgPaths q (fun ps => if deep (pathSet p ps) (10 + t) v then Φ ps else 0)
      ≤ tailPrice q t * M_rem := by
  have h1 : ∀ ps : Fin q → PathID,
      (if deep (pathSet p ps) (10 + t) v then Φ ps else 0) ≤
      (if (∃ c ∈ trees 10 0 [true], 11 ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c)
        then Φ ps else 0) := by
    intro ps
    by_cases hd : deep (pathSet p ps) (10 + t) v
    · obtain ⟨c, hc, ho, _, hlen⟩ := actual_tree _ 10 (10 + t) v 0 [true] ((single_ready hv 10).mpr hd.1)
      rw [if_pos hd, if_pos ⟨c, hc, hlen (by decide) (fun h' => hd.2 ((single_ready hv 9).mp h')), ho⟩]
    · rw [if_neg hd]
      split_ifs
      · exact hΦ_nn ps
      · exact le_rfl
  have hm : ([true] : Row).length * 2 ^ (10 - 1) ≤ 512 := by decide
  have htree := avgPaths_tree_weighted_le (xs := [true]) p (by omega) le_rfl hm tilted
    (tailFactor q t) M_rem (tail_nn q t) hM (fun n hn => long_price hq hQ (by omega) hn)
    Φ hΦ_nn hrem
  have hwt : tailFactor q t * weight tilted false [true] = tailPrice q t := by
    simp [weight, unitCost, tailPrice]
  rw [hwt] at htree
  exact (avgPaths_mono q h1).trans htree

open Classical in
/-- **Adjacent-pair short weighted bound** (`xs = [true, true]`, `k ≤ 9`, `m = 3`):
    bounded by `regularPairPrice q t * M_rem = O((q * marginal t)^3) * M_rem`. -/
theorem avgPaths_pair_short_weighted_le {q k t v : ℕ} (p : Pos)
    (hq : 0 < q) (hQ : q ≤ 80) (ht : t + k ≤ 39) (hk : k ≤ 9)
    (M_rem : ℚ) (hM : 0 ≤ M_rem)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (hrem : ∀ c ∈ trees k 0 [true, true], 3 ≤ c.length →
      ∃ Ψ : (Fin (q - c.length) → PathID) → ℚ,
        (∀ ys, 0 ≤ Ψ ys) ∧ avgPaths (q - c.length) Ψ ≤ M_rem ∧
        (∀ (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID),
          (∀ j, pays (10 + t) v (pathOf p (ps (f j))) (c.get j)) →
          Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val))) :
    avgPaths q (fun ps => if ready (pathSet p ps) k (10 + t) v 0 [true, true] then Φ ps else 0)
      ≤ regularPairPrice q t * M_rem := by
  let w := regular ((q : ℚ) * marginal t) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn _))
    (load_le hQ (by omega))
  have h1 : ∀ ps : Fin q → PathID,
      (if ready (pathSet p ps) k (10 + t) v 0 [true, true] then Φ ps else 0) ≤
      (if (∃ c ∈ trees k 0 [true, true], 3 ≤ c.length ∧ occurs (pathSet p ps) (10 + t) v c)
        then Φ ps else 0) := by
    intro ps
    by_cases hr : ready (pathSet p ps) k (10 + t) v 0 [true, true]
    · obtain ⟨c, hc, ho, hlen, _⟩ := actual_tree _ k (10 + t) v 0 [true, true] hr
      rw [if_pos hr, if_pos ⟨c, hc, hlen (by decide), ho⟩]
    · rw [if_neg hr]
      split_ifs
      · exact hΦ_nn ps
      · exact le_rfl
  have hm : ([true, true] : Row).length * 2 ^ (k - 1) ≤ 512 := by
    simp only [List.length_cons, List.length_nil]
    have hpow : 2 ^ (k - 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2 * 2 ^ (k - 1) ≤ 2 * 2 ^ 8 := Nat.mul_le_mul_left 2 hpow
      _ = 512 := by decide
  have htree := avgPaths_tree_weighted_le (xs := [true, true]) p ht (by omega) hm w
    (discount3 q) M_rem (disc3_nn q) hM (fun n hn => pair_ordinary_price hq hn) Φ hΦ_nn hrem
  have hwt : discount3 q * weight w false [true, true] = regularPairPrice q t := by
    simp [weight, unitCost, w, regular, regularPairPrice]
  rw [hwt] at htree
  exact (avgPaths_mono q h1).trans htree

/-! ### 4. Exact Single-Step Ring Combiner (`bothDirect`) Weighted Decoupling -/

open Classical in
/-- **Single-Step `bothDirect` Product-Weighted Decoupling**:
    Splits `bothDirect (pathSet p ps) (10 + t) v` into all `q * (q - 1)` ordered pairs
    `f : Fin 2 ↪ Fin q` hitting `(prev (10+t) v, jump (10+t) v)`, allowing the two paying
    donors to carry independent weights `W₀, W₁` (e.g. tracking `ADJ1` / `ON_P` future payoffs)
    while decoupling the remaining `q - 2` donors into `avgPaths (q - 2) Ψ`. -/
theorem avgPaths_bothDirect_prod_le {q : ℕ} (p : Pos) (t v : ℕ) (hv : v < RING_M)
    (W₀ W₁ : PathID → ℚ) (hW₀_nn : ∀ a, 0 ≤ W₀ a) (hW₁_nn : ∀ a, 0 ≤ W₁ a)
    (B₀ B₁ : ℚ)
    (hB₀ : avgPaths1 (fun a => if (pathOf p a).index (10 + t) = prev (10 + t) v then W₀ a else 0) ≤ B₀)
    (hB₁ : avgPaths1 (fun a => if (pathOf p a).index (10 + t) = jump (10 + t) v then W₁ a else 0) ≤ B₁)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (Ψ : (Fin (q - 2) → PathID) → ℚ) (hΨ_nn : ∀ ys, 0 ≤ Ψ ys)
    (hbound : ∀ (f : Fin 2 ↪ Fin q) (ps : Fin q → PathID),
      (pathOf p (ps (f 0))).index (10 + t) = prev (10 + t) v →
      (pathOf p (ps (f 1))).index (10 + t) = jump (10 + t) v →
      Φ ps ≤ W₀ (ps (f 0)) * W₁ (ps (f 1)) * Ψ (fun r => ps (remEquiv f r).val)) :
    avgPaths q (fun ps => if bothDirect (pathSet p ps) (10 + t) v then Φ ps else 0)
      ≤ ((q * (q - 1) : ℕ) : ℚ) * (B₀ * B₁) * avgPaths (q - 2) Ψ := by
  let P (j : Fin 2) (a : PathID) : Prop :=
    if j.val = 0 then (pathOf p a).index (10 + t) = prev (10 + t) v
    else (pathOf p a).index (10 + t) = jump (10 + t) v
  let W (j : Fin 2) (a : PathID) : ℚ := if j.val = 0 then W₀ a else W₁ a
  let B (j : Fin 2) : ℚ := if j.val = 0 then B₀ else B₁
  have hW_nn : ∀ j a, 0 ≤ W j a := fun j a => by
    fin_cases j
    · exact hW₀_nn a
    · exact hW₁_nn a
  have hB : ∀ j, avgPaths1 (fun a => if P j a then W j a else 0) ≤ B j := fun j => by
    fin_cases j
    · simpa only [P, W, B, Fin.val_zero, ↓reduceIte] using hB₀
    · simpa only [P, W, B, Fin.val_one, one_ne_zero, ↓reduceIte] using hB₁
  let G (f : Fin 2 ↪ Fin q) (ps : Fin q → PathID) : ℚ :=
    if (∀ j, P j (ps (f j))) then Φ ps else 0
  have hpt : ∀ ps : Fin q → PathID,
      (if bothDirect (pathSet p ps) (10 + t) v then Φ ps else 0) ≤
      ∑ f : Fin 2 ↪ Fin q, G f ps := by
    intro ps
    by_cases hbd : bothDirect (pathSet p ps) (10 + t) v
    · rw [if_pos hbd]
      obtain ⟨⟨_, ⟨d₀, rfl⟩, h0⟩, ⟨_, ⟨d₁, rfl⟩, h1⟩⟩ := hbd
      have hne : d₀ ≠ d₁ := by
        rintro rfl
        exact combRing.external_parents_ne (10 + t) hv (h0.symm.trans h1)
      let fFun : Fin 2 → Fin q := fun j => if j.val = 0 then d₀ else d₁
      have hinj : Function.Injective fFun := by
        intro i j he
        fin_cases i <;> fin_cases j <;> simp [fFun] at he ⊢
        · exact (hne he).elim
        · exact (hne he.symm).elim
      let emb : Fin 2 ↪ Fin q := ⟨fFun, hinj⟩
      have hholds : ∀ j : Fin 2, P j (ps (emb j)) := by
        intro j
        fin_cases j
        · simpa only [P, emb, fFun, Function.Embedding.coeFn_mk, Fin.val_zero, ↓reduceIte] using h0
        · simpa only [P, emb, fFun, Function.Embedding.coeFn_mk, Fin.val_one, one_ne_zero,
            ↓reduceIte] using h1
      have hterm : Φ ps = G emb ps := (if_pos hholds).symm
      rw [hterm]
      exact Finset.single_le_sum (f := fun g => G g ps)
        (fun g _ => by unfold G; split_ifs <;> [exact hΦ_nn ps; exact le_rfl]) (Finset.mem_univ emb)
    · rw [if_neg hbd]
      refine Finset.sum_nonneg fun g _ => ?_
      unfold G
      split_ifs
      · exact hΦ_nn ps
      · exact le_rfl
  have hprodB : (∏ j : Fin 2, B j) = B₀ * B₁ := by
    simp [Fin.prod_univ_two, B]
  have hdesc2 : q.descFactorial 2 = q * (q - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      mul_one, Nat.mul_comm]
  calc
    avgPaths q (fun ps => if bothDirect (pathSet p ps) (10 + t) v then Φ ps else 0)
      ≤ avgPaths q (fun ps => ∑ f : Fin 2 ↪ Fin q, G f ps) :=
        avgPaths_mono q hpt
    _ = ∑ f : Fin 2 ↪ Fin q, avgPaths q (G f) :=
        avgPaths_sum q Finset.univ _
    _ ≤ ∑ _f : Fin 2 ↪ Fin q, (B₀ * B₁) * avgPaths (q - 2) Ψ := by
        refine Finset.sum_le_sum fun f _ => ?_
        rw [← hprodB]
        refine avgPaths_inj_weighted_prod_le f P W hW_nn B hB Φ Ψ hΨ_nn ?_
        intro ps hp
        have hp0 : (pathOf p (ps (f 0))).index (10 + t) = prev (10 + t) v := by
          simpa only [P, Fin.val_zero, ↓reduceIte] using hp 0
        have hp1 : (pathOf p (ps (f 1))).index (10 + t) = jump (10 + t) v := by
          simpa only [P, Fin.val_one, one_ne_zero, ↓reduceIte] using hp 1
        simpa only [Fin.prod_univ_two, W, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] using
          hbound f ps hp0 hp1
    _ = ((q * (q - 1) : ℕ) : ℚ) * (B₀ * B₁) * avgPaths (q - 2) Ψ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, hdesc2, nsmul_eq_mul]
        ring

open Classical in
/-- **Single-Step `bothDirect` Weighted Bound (`avgPaths_bothDirect_weighted_le`)**:
    Bounds the weighted expectation on `bothDirect (pathSet p ps) (10 + t) v` by
    `q * (q - 1) * (marginal t)^2 * avgPaths (q - 2) Ψ`. -/
theorem avgPaths_bothDirect_weighted_le {q : ℕ} (p : Pos) (t v : ℕ)
    (ht : t ≤ 39) (hv : v < RING_M)
    (Φ : (Fin q → PathID) → ℚ) (hΦ_nn : ∀ ps, 0 ≤ Φ ps)
    (Ψ : (Fin (q - 2) → PathID) → ℚ) (hΨ_nn : ∀ ys, 0 ≤ Ψ ys)
    (hbound : ∀ (f : Fin 2 ↪ Fin q) (ps : Fin q → PathID),
      (pathOf p (ps (f 0))).index (10 + t) = prev (10 + t) v →
      (pathOf p (ps (f 1))).index (10 + t) = jump (10 + t) v →
      Φ ps ≤ Ψ (fun r => ps (remEquiv f r).val)) :
    avgPaths q (fun ps => if bothDirect (pathSet p ps) (10 + t) v then Φ ps else 0)
      ≤ ((q * (q - 1) : ℕ) : ℚ) * (marginal t) ^ 2 * avgPaths (q - 2) Ψ := by
  have h := avgPaths_bothDirect_prod_le p t v hv
    (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
    (marginal t) (marginal t)
    (avgPaths1_index_le p t (prev (10 + t) v) ht)
    (avgPaths1_index_le p t (jump (10 + t) v) ht)
    Φ hΦ_nn Ψ hΨ_nn (fun f ps h0 h1 => by simpa only [one_mul] using hbound f ps h0 h1)
  simpa only [sq] using h

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanComb
