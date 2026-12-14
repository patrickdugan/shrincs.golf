import ShrincsGolfCandidate.Match.SearchNode
import ShrincsGolfCandidate.Match.NumParam

section
/-! One node of the search when hash answers are uniform and node values are a projection `π` of them. A value
has at most a share `κ` of the answers; the matched bits of a value are uniform. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

section raw
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]

/-- The answer at one point, projected, hits a value fixed by the others with probability at most `κ`. -/
lemma pr_coord_le [Nonempty V] {N : Type*} [DecidableEq N] (π : V → N) (κ : ℝ)
    (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V) (a : γ) (φ : (γ → V) → N) (G : (γ → V) → Prop)
    (hφ : ∀ h v, φ (Function.update h a v) = φ h) (hG : ∀ h v, G (Function.update h a v) ↔ G h) :
    pr (fun h => π (h a) = φ h ∧ G h) ≤ κ * pr G := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  -- sum over the answers at `a`
  have e : ∀ h, (π (h a) = φ h ∧ G h) ↔ ∃ v ∈ (univ : Finset V), h a = v ∧ (π v = φ h ∧ G h) :=
    fun h => ⟨fun H => ⟨h a, mem_univ _, rfl, H⟩, fun ⟨v, _, e, H⟩ => by rw [e]; exact H⟩
  have step : ∀ v, pr (fun h : γ → V => h a = v ∧ (π v = φ h ∧ G h))
      = pr (fun h : γ → V => π v = φ h ∧ G h) / Fintype.card V := fun v =>
    pr_coord a (fun _ => v) (fun h => π v = φ h ∧ G h) (fun _ _ => rfl) fun h u => by rw [hφ, hG]
  calc pr (fun h => π (h a) = φ h ∧ G h)
      ≤ ∑ v, pr (fun h : γ → V => h a = v ∧ (π v = φ h ∧ G h)) := by
        unfold pr
        rw [← expect_sum_comm]
        refine ex_le_ex fun h => ?_
        exact (ind_le (Q := h a = h a ∧ (π (h a) = φ h ∧ G h)) fun H => ⟨rfl, H⟩).trans (single_le_sum
          (f := fun v => @ite ℝ (h a = v ∧ (π v = φ h ∧ G h)) (Classical.propDecidable _) 1 0)
          (fun v _ => by split_ifs <;> norm_num) (mem_univ (h a)))
    _ = 𝔼 h : γ → V, (∑ v, if π v = φ h ∧ G h then (1 : ℝ) else 0) / Fintype.card V := by
        rw [sum_congr rfl fun v _ => step v, ← expect_div, expect_sum_comm, sum_div]
        refine sum_congr rfl fun v _ => ?_
        congr 1
        exact expect_congr rfl fun h _ => by congr
    _ ≤ 𝔼 h : γ → V, κ * (if G h then (1 : ℝ) else 0) := by
        refine ex_le_ex fun h => ?_
        by_cases hg : G h
        · simp only [hg, and_true, if_true, mul_one]
          rw [div_le_iff₀ hV, sum_boole]
          exact hκ (φ h)
        · simp [hg]
    _ = κ * pr G := by rw [← mul_expect]; rfl

/-- One node: too few matched twin-free pairs. `δ` is for lists that lose two entries to one coincidence;
two coincidences cost `M ^ 4 / |V| ^ 2`. -/
theorem node_raw [Nonempty V] {N : Type*} [DecidableEq N] (π : V → N) (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (res : N → R) (hb : Bal fun v => res (π v)) (U I J : Finset γ) (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) (δ : ℝ)
    (d1 : pT R (n - 2) n T ≤ δ) (d2 : pT R (n - 1) (n - 1) T ≤ δ) (d3 : pT R n (n - 2) T ≤ δ) :
    pr (fun h : γ → V => cntU res U I J (fun x => π (h x)) < T) ≤ pT R n n T
      + (M : ℝ) ^ 2 * (κ * δ)
      + (M : ℝ) ^ 4 * κ ^ 2 := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have κ0 : 0 ≤ κ := by
    have := (Nat.cast_nonneg (α := ℝ) _).trans (hκ (π (Classical.arbitrary V)))
    exact nonneg_of_mul_nonneg_left this hV
  set E1 : (γ → V) → Prop := fun h => cntS (fun v => res (π v)) I J h < T
  set E2 : γ × γ → (γ → V) → Prop := fun a h => π (h a.1) = π (h a.2) ∧ cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T
  set E3 : (γ × γ) × (γ × γ) → (γ → V) → Prop := fun a h => π (h a.1.1) = π (h a.1.2) ∧ π (h a.2.1) = π (h a.2.2)
  set Q : Finset ((γ × γ) × (γ × γ)) := (U.offDiag ×ˢ U.offDiag).filter
    fun a => a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2
  have cover : ∀ h : γ → V, cntU res U I J (fun x => π (h x)) < T →
      (E1 h ∨ ∃ a ∈ U.offDiag, E2 a h) ∨ ∃ a ∈ Q, E3 a h := by
    intro h hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    by_cases hc : ∃ a ∈ U.offDiag, π (h a.1) = π (h a.2)
    · obtain ⟨a, ha, hab⟩ := hc
      have h2' : T ≤ cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        by_contra hh; exact h2 a ha ⟨hab, not_le.1 hh⟩
      have hu : ∀ x ∈ U, x ≠ a.1 → x ≠ a.2 → Uniq U (fun x => π (h x)) x := by
        intro x hx hx1 hx2 y hy hyx hyv
        refine h3 ((x, y), a) ?_ ⟨hyv.symm, hab⟩
        simp only [Q, mem_filter, mem_product, mem_offDiag]
        exact ⟨⟨⟨hx, hy, hyx.symm⟩, mem_offDiag.1 ha⟩, hx1, hx2⟩
      refine absurd (h2'.trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp ⊢
      obtain ⟨⟨⟨p1, p2, p3⟩, p4, p5, p6⟩, p7⟩ := hp
      exact ⟨⟨p1, p4⟩, hu _ (hI p1) p2 p3, hu _ (hJ p4) p5 p6, p7⟩
    · push Not at hc
      have hu : ∀ x ∈ U, Uniq U (fun x => π (h x)) x := fun x hx y hy hyx => hc (y, x) (mem_offDiag.2 ⟨hy, hx, hyx⟩)
      refine absurd ((not_lt.1 h1).trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1, hu _ (hI hp.1.1), hu _ (hJ hp.1.2), hp.2⟩
  have cU : (#U.offDiag : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : #U.offDiag ≤ M ^ 2 := by
      rw [offDiag_card, sq]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hM hM)
    exact_mod_cast this
  have cQ : (#Q : ℝ) ≤ (M : ℝ) ^ 4 := by
    calc (#Q : ℝ) ≤ #U.offDiag * #U.offDiag := by
          exact_mod_cast (card_filter_le _ _).trans (card_product _ _).le
      _ ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have b1 : pr E1 ≤ pT R n n T := pr_cntS_le (fun v => res (π v)) hb I J hd hn hm
  have b2 : pr (fun h => ∃ a ∈ U.offDiag, E2 a h) ≤
      #U.offDiag * (κ * δ) := by
    refine pr_exists _ _ _ fun a ha => ?_
    obtain ⟨_, _, hne⟩ := mem_offDiag.1 ha
    have sz : ∀ K : Finset γ, #K - #(({a.1, a.2} : Finset γ) ∩ K) ≤ #(K \ {a.1, a.2}) := fun K => by
      have := card_sdiff_add_card_inter K {a.1, a.2}
      rw [inter_comm] at this
      omega
    have two : #(({a.1, a.2} : Finset γ) ∩ I) + #(({a.1, a.2} : Finset γ) ∩ J) ≤ 2 := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right hd))]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans card_le_two
    have sI := sz I
    have sJ := sz J
    have hd' := disjoint_of_subset_left (sdiff_subset (s := I) (t := {a.1, a.2}))
      (disjoint_of_subset_right (sdiff_subset (s := J) (t := {a.1, a.2})) hd)
    have main : pr (fun h => cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T) ≤ δ := by
      rcases (by omega : #(({a.1, a.2} : Finset γ) ∩ I) = 0 ∨ (#(({a.1, a.2} : Finset γ) ∩ I) ≤ 1 ∧
          #(({a.1, a.2} : Finset γ) ∩ J) ≤ 1) ∨ #(({a.1, a.2} : Finset γ) ∩ J) = 0) with h | h | h
      · exact (pr_cntS_le (fun v => res (π v)) hb _ _ hd' (by omega) (by omega)).trans d3
      · exact (pr_cntS_le (fun v => res (π v)) hb _ _ hd' (by omega) (by omega)).trans d2
      · exact (pr_cntS_le (fun v => res (π v)) hb _ _ hd' (by omega) (by omega)).trans d1
    refine (pr_coord_le π κ hκ a.1 (fun h => π (h a.2))
      (fun h => cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left main κ0)
    · intro h v; simp [Function.update_of_ne hne.symm]
    · intro h v
      have : cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) (Function.update h a.1 v)
          = cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        unfold cntS
        congr 1
        refine filter_congr fun p hp => ?_
        simp only [mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp
        rw [Function.update_of_ne hp.1.2.1, Function.update_of_ne hp.2.2.1]
      rw [this]
  have b3 : pr (fun h => ∃ a ∈ Q, E3 a h) ≤ #Q * κ ^ 2 := by
    refine pr_exists _ _ _ fun a ha => ?_
    simp only [Q, mem_filter, mem_product, mem_offDiag] at ha
    obtain ⟨⟨⟨_, _, n1⟩, _, _, n2⟩, n3, n4⟩ := ha
    have one : pr (fun h : γ → V => π (h a.2.1) = π (h a.2.2)) ≤ κ := by
      have := pr_coord_le π κ hκ a.2.1 (fun h => π (h a.2.2)) (fun _ => True)
        (fun h v => by simp [Function.update_of_ne n2.symm]) (fun _ _ => Iff.rfl)
      simp only [and_true] at this
      exact this.trans (mul_le_of_le_one_right κ0 (pr_le_one _))
    refine (pr_coord_le π κ hκ a.1.1 (fun h => π (h a.1.2)) (fun h => π (h a.2.1) = π (h a.2.2)) ?_ ?_).trans
      ((mul_le_mul_of_nonneg_left one κ0).trans (le_of_eq (sq κ).symm))
    · intro h v; simp [Function.update_of_ne n1.symm]
    · intro h v; simp [Function.update_of_ne n3.symm, Function.update_of_ne n4.symm]
  have p0 : 0 ≤ κ * δ := mul_nonneg κ0 ((pr_nonneg _).trans d1)
  calc _ ≤ _ := pr_mono cover
    _ ≤ (pr E1 + pr fun h => ∃ a ∈ U.offDiag, E2 a h) + pr fun h => ∃ a ∈ Q, E3 a h :=
        (pr_or _ _).trans (add_le_add_left (pr_or _ _) _)
    _ ≤ _ := add_le_add (add_le_add b1 (b2.trans (mul_le_mul_of_nonneg_right cU p0)))
        (b3.trans (mul_le_mul_of_nonneg_right cQ (by positivity)))

end raw

end ShrincsGolfCandidate.Match

end

/-! Nested search in a tree of any shape. `tip r`: a node with `r` nonces. `join b n l r`: a node that hashes
pairs of child values agreeing in `b` bits, at most `n` of them. The whole tree is `join b 1 l r`: one pair.

Two phases. The lazy phase lists pairs in the order in which a search finds them that adds one entry to the
left and the right child in turn. If it meets equal values at one node, a second phase examines all lists
and drops every value that has a twin. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

inductive Shp
  | tip (r : ℕ)
  | join (b n : ℕ) (l r : Shp)

namespace Shp

/-- Longest list at the node. -/
def cap : Shp → ℕ
  | tip r => r
  | join _ n _ _ => n

/-- Siblings have equally long lists. -/
def WF : Shp → Prop
  | tip _ => True
  | join _ n l r => 0 < n ∧ 0 < l.cap ∧ l.cap = r.cap ∧ l.WF ∧ r.WF

/-- Hash inputs: a nonce, or two child values of type `N`. -/
def Inp (N : Type) : Shp → Type
  | tip r => Fin r
  | join _ _ _ _ => N × N

/-- Random functions of all nodes strictly below. Answers have type `V`; node values are a projection of them. -/
def Orc (N V : Type) : Shp → Type
  | tip _ => Unit
  | join _ _ l r => (Orc N V l × (Inp N l → V)) × (Orc N V r × (Inp N r → V))

variable {N V : Type}

instance Inp.fin [Fintype N] : ∀ s, Fintype (Inp N s)
  | tip r => inferInstanceAs (Fintype (Fin r))
  | join _ _ _ _ => inferInstanceAs (Fintype (N × N))

instance Inp.dec [DecidableEq N] : ∀ s, DecidableEq (Inp N s)
  | tip r => inferInstanceAs (DecidableEq (Fin r))
  | join _ _ _ _ => inferInstanceAs (DecidableEq (N × N))

noncomputable instance Orc.fin [Fintype N] [DecidableEq N] [Fintype V] : ∀ s, Fintype (Orc N V s)
  | tip _ => inferInstanceAs (Fintype Unit)
  | join _ _ l r =>
    letI := Orc.fin l
    letI := Orc.fin r
    inferInstanceAs (Fintype ((Orc N V l × (Inp N l → V)) × (Orc N V r × (Inp N r → V))))

instance Orc.ne [Nonempty V] : ∀ s, Nonempty (Orc N V s)
  | tip _ => inferInstanceAs (Nonempty Unit)
  | join _ _ l r =>
    haveI := Orc.ne l
    haveI := Orc.ne r
    inferInstanceAs (Nonempty ((Orc N V l × (Inp N l → V)) × (Orc N V r × (Inp N r → V))))

/-- Split: what lies below the children, and the functions of the children. -/
def spl (N V : Type) (b n : ℕ) (l r : Shp) :
    (Orc N V l × Orc N V r) × (Inp N l ⊕ Inp N r → V) ≃ Orc N V (join b n l r) :=
  ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ V)).trans (Equiv.prodProdProdComm _ _ _ _)

end Shp

open Shp

/-! ### Order of discovery -/

section disc
variable {V : Type}

/-- Half-steps until `T` pairs are found. -/
def tauH (r : V → V → Bool) (xs ys : List V) (T : ℕ) : ℕ :=
  #{s ∈ range (xs.length + ys.length) | (disc r xs ys s).length < T}

lemma disc_prefix (r : V → V → Bool) (xs ys : List V) {s s' : ℕ} (h : s ≤ s') :
    disc r xs ys s <+: disc r xs ys s' := by
  induction s', h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (List.prefix_append _ _)

/-- The steps with fewer than `T` pairs are exactly the first `tauH`. -/
lemma lt_tauH (r : V → V → Bool) (xs ys : List V) (T s : ℕ) :
    s < tauH r xs ys T ↔ s < xs.length + ys.length ∧ (disc r xs ys s).length < T := by
  classical
  set K := xs.length + ys.length
  have dc : ∀ a b, a ≤ b → (disc r xs ys b).length < T → (disc r xs ys a).length < T :=
    fun a b h hb => ((disc_prefix r xs ys h).length_le).trans_lt hb
  constructor
  · intro h
    by_contra hc
    have : {u ∈ range K | (disc r xs ys u).length < T} ⊆ range s := by
      intro u hu
      rw [mem_filter, mem_range] at hu
      rw [mem_range]
      by_contra hus
      exact hc ⟨by omega, dc s u (by omega) hu.2⟩
    have := card_le_card this
    rw [card_range] at this
    exact absurd h (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    have : range (s + 1) ⊆ {u ∈ range K | (disc r xs ys u).length < T} := by
      intro u hu
      rw [mem_range] at hu
      exact mem_filter.2 ⟨mem_range.2 (by omega), dc u s (by omega) h2⟩
    have := card_le_card this
    rw [card_range] at this
    exact this

/-- The first `T` pairs are found within `tauH` half-steps. -/
theorem disc_take (r : V → V → Bool) (xs ys : List V) (T : ℕ)
    (h : T ≤ (disc r xs ys (xs.length + ys.length)).length) :
    (disc r xs ys (xs.length + ys.length)).take T = (disc r xs ys (tauH r xs ys T)).take T := by
  set K := xs.length + ys.length
  have hle : tauH r xs ys T ≤ K := (card_filter_le _ _).trans (card_range _).le
  have hT : T ≤ (disc r xs ys (tauH r xs ys T)).length := by
    by_contra hc
    rcases lt_or_eq_of_le hle with hk | hk
    · exact absurd ((lt_tauH r xs ys T _).2 ⟨hk, not_le.1 hc⟩) (lt_irrefl _)
    · rw [hk] at hc; exact hc h
  obtain ⟨t, ht⟩ := disc_prefix r xs ys hle
  rw [← ht, List.take_append_of_le_length hT]

lemma mem_take_of (l : List V) {i k : ℕ} {x : V} (h : i < k) (hx : l[i]? = some x) : x ∈ l.take k :=
  List.mem_of_getElem? (i := i) (by rw [List.getElem?_take, if_pos h, hx])

lemma notMem_take_of (l : List V) (hl : l.Nodup) {i : ℕ} {x : V} (hx : l[i]? = some x) : x ∉ l.take i := by
  intro h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_take] at hj
  split_ifs at hj with hji
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hj
  have := (List.Nodup.getElem_inj_iff hl).1 (e1.trans e2.symm)
  omega

/-- The pairs of the first `s` half-steps come from the first entries of both lists. -/
lemma mem_disc (r : V → V → Bool) (xs ys : List V) : ∀ s p, p ∈ disc r xs ys s →
    r p.1 p.2 = true ∧ p.1 ∈ xs.take ((s + 1) / 2) ∧ p.2 ∈ ys.take (s / 2)
  | 0, p, h => by simp [disc] at h
  | s + 1, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, b, c⟩ := mem_disc r xs ys s p h
      exact ⟨a, (List.take_subset_take_left xs (by omega)) b, (List.take_subset_take_left ys (by omega)) c⟩
    · unfold newp at h
      split_ifs at h with hs
      · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at h
        obtain ⟨x, hx, y, ⟨hy, e⟩, rfl⟩ := h
        refine ⟨e, ?_, (List.take_subset_take_left ys (by omega)) hy⟩
        exact mem_take_of xs (by omega) hx
      · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at h
        obtain ⟨y, hy, x, ⟨hx, e⟩, rfl⟩ := h
        refine ⟨e, (List.take_subset_take_left xs (by omega)) hx, ?_⟩
        exact mem_take_of ys (by omega) hy

lemma disc_nodup (r : V → V → Bool) (xs ys : List V) (hx : xs.Nodup) (hy : ys.Nodup) :
    ∀ s, (disc r xs ys s).Nodup
  | 0 => List.nodup_nil
  | s + 1 => by
    refine List.nodup_append'.2 ⟨disc_nodup r xs ys hx hy s, ?_, ?_⟩
    · unfold newp
      split_ifs
      · cases xs[s / 2]? with
        | none => simp
        | some x =>
          simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact ((hy.sublist (List.take_sublist _ _)).filter _).map fun a b h => (Prod.mk.inj h).2
      · cases ys[s / 2]? with
        | none => simp
        | some y =>
          simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact ((hx.sublist (List.take_sublist _ _)).filter _).map fun a b h => (Prod.mk.inj h).1
    · intro p hp hq
      obtain ⟨_, h1, h2⟩ := mem_disc r xs ys s p hp
      unfold newp at hq
      split_ifs at hq with hs
      · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at hq
        obtain ⟨x, hx', y, _, rfl⟩ := hq
        rw [show (s + 1) / 2 = s / 2 by omega] at h1
        exact notMem_take_of xs hx hx' h1
      · simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at hq
        obtain ⟨y, hy', x, _, rfl⟩ := hq
        exact notMem_take_of ys hy hy' h2

lemma length_filter_range (P : ℕ → Bool) (m : ℕ) :
    ((List.range m).filter P).length = ∑ i ∈ range m, if P i then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, sum_range_succ]
    cases h : P m <;> simp [h]

/-- Number of pairs found, as a double sum. -/
lemma disc_length (r : V → V → Bool) (F G : ℕ → V) (n : ℕ) : ∀ s ≤ n + n,
    (disc r ((List.range n).map F) ((List.range n).map G) s).length
      = ∑ i ∈ range ((s + 1) / 2), ∑ j ∈ range (s / 2), if r (F i) (G j) then 1 else 0
  | 0, _ => rfl
  | s + 1, h => by
    have tk : ∀ (H : ℕ → V) k, k ≤ n → ((List.range n).map H).take k = (List.range k).map H := by
      intro H k hk; rw [← List.map_take, List.take_range, min_eq_left hk]
    have gt : ∀ (H : ℕ → V) k, k < n → ((List.range n).map H)[k]? = some (H k) := by
      intro H k hk; simp [hk]
    simp only [disc, List.length_append]
    rw [disc_length r F G n s (by omega)]
    unfold newp
    split_ifs with hs
    · rw [gt F _ (by omega), tk G _ (by omega)]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
        List.filter_map, length_filter_range, Function.comp]
      rw [show (s + 1 + 1) / 2 = s / 2 + 1 by omega, show (s + 1) / 2 = s / 2 by omega, sum_range_succ]
    · rw [gt G _ (by omega), tk F _ (by omega)]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
        List.filter_map, length_filter_range, Function.comp]
      rw [show (s + 1 + 1) / 2 = s / 2 + 1 by omega, show (s + 1) / 2 = s / 2 + 1 by omega]
      simp only [sum_range_succ _ (s / 2), sum_add_distrib]
      ring

end disc

/-- Summation by parts for a stopping index. -/
lemma abel (G : ℕ → ℝ) (K τ : ℕ) (h : τ ≤ K) :
    G τ = G 0 + ∑ s ∈ range K, (if s < τ then (1 : ℝ) else 0) * (G (s + 1) - G s) := by
  have : ∑ s ∈ range K, (if s < τ then (1 : ℝ) else 0) * (G (s + 1) - G s)
      = ∑ s ∈ range τ, (G (s + 1) - G s) := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext s; simp only [mem_filter, mem_range]; omega
  rw [this, sum_range_sub]; ring

section values
variable {N V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The relation "equal residues". -/
def eqr {b : ℕ} (res : N → Fin (2 ^ b)) (x y : N) : Bool := decide (res x = res y)

/-- Fewer than `T` pairs after `s` half-steps, for independent uniform entries. -/
lemma pr_disc_le {b : ℕ} (π : V → N) (res : N → Fin (2 ^ b)) (hb : Bal fun v => res (π v)) (n s T : ℕ) (hs : s ≤ n + n) :
    pr (fun h : Fin n ⊕ Fin n → V => (disc (eqr res) (List.ofFn fun i => π (h (Sum.inl i)))
      (List.ofFn fun i => π (h (Sum.inr i))) s).length < T) ≤ pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T := by
  classical
  set v0 : N := π (Classical.arbitrary V)
  set I : Finset (Fin n ⊕ Fin n) := ({i : Fin n | i.1 < (s + 1) / 2} : Finset _).map .inl
  set J : Finset (Fin n ⊕ Fin n) := ({i : Fin n | i.1 < s / 2} : Finset _).map .inr
  have cI : ∀ k ≤ n, #({i : Fin n | i.1 < k} : Finset _) = k := by
    intro k hk
    refine Eq.trans ?_ (card_range k)
    refine card_bij (fun i _ => i.1) (fun i hi => mem_range.2 (mem_filter.1 hi).2)
      (fun i _ j _ h => Fin.ext h) fun j hj => ⟨⟨j, (mem_range.1 hj).trans_le hk⟩, ?_, rfl⟩
    simpa using hj
  refine le_trans (pr_mono fun h hh => ?_) (pr_cntS_le (fun v => res (π v)) hb I J (by rw [disjoint_left]; simp [I, J])
    (by rw [card_map, cI _ (by omega)]) (by rw [card_map, cI _ (by omega)]))
  refine lt_of_le_of_lt (le_of_eq ?_) hh
  have e : ∀ f : Fin n → N, List.ofFn f = (List.range n).map fun i => if hi : i < n then f ⟨i, hi⟩ else v0 := by
    intro f
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have : i < n := by simpa using h1
    simp [this]
  rw [e, e, disc_length _ _ _ _ _ hs, ← sum_product', sum_boole]
  simp only [Nat.cast_id, cntS]
  symm
  refine card_bij' (fun p hp => (Sum.inl ⟨p.1, ?_⟩, Sum.inr ⟨p.2, ?_⟩))
    (fun q _ => (q.1.elim (fun i => i.1) (fun i => i.1), q.2.elim (fun i => i.1) (fun i => i.1))) ?_ ?_ ?_ ?_
  · have := (mem_product.1 (mem_filter.1 hp).1).1; rw [mem_range] at this; omega
  · have := (mem_product.1 (mem_filter.1 hp).1).2; rw [mem_range] at this; omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_range, eqr, decide_eq_true_eq] at hp
    have a1 : p.1 < n := by omega
    have a2 : p.2 < n := by omega
    simp only [a1, a2, dif_pos] at hp
    simp [I, J, hp.1.1, hp.1.2, hp.2]
  · rintro ⟨q1, q2⟩ hq
    simp only [I, J, mem_filter, mem_product, mem_map, mem_univ, true_and] at hq
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb', rfl⟩⟩, e⟩ := hq
    simp [eqr, ha, hb', a.2, b.2] at e ⊢
    exact e
  · intro p hp; rfl
  · rintro ⟨q1, q2⟩ hq
    simp only [I, J, mem_filter, mem_product, mem_map, mem_univ, true_and] at hq
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb', rfl⟩⟩, e⟩ := hq
    rfl

end values

end ShrincsGolfCandidate.Match
