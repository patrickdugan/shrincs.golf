import ShrincsGolfCandidate.Match.Tapered.CodeWMeanKernel
import ShrincsGolfCandidate.Match.Tapered.CodeWMeanSingleDom

/-!
# Stage 5c: Certified `q`-Independent 1-Donor PMF Tables, Pure-`ℕ` Backward DP Checker, and Direct Seam Checker

This module connects `CodeWMeanDP.dp_backward_sound`, `CodeWMeanKernel`, and
`CodeWMeanSingleDom.seamDirectExact` to fast pure-`ℕ` `decide +kernel` verification:
1. Fast structural kernel primitives: `QuadTrie` (`O(n log₄ n)` aggregation & lockstep scaling check
   using native GMP `Nat.div`/`Nat.mod`), flat 17-slot `Vec17`, bit-free 5-bit mask helpers,
   `covMask` zero-coverage filter, and `SoundCov1` zero-fake-bit rare-outcome compression.
2. Exact pure-`ℕ` 1-donor 5-step / 4-step PMF engine (`stepPMFNat`, `blockExactNat`,
   `lastBlockExactNat`) and `q`-independent certified integer-ceiling tables (`D_PMF = 10^12`):
   `blockPMFNat`, `lastBlockPMFNat`, `leavePMFNat`, `farLeavePMFNat`, `farLastLeavePMFNat`,
   `onEndNat`, `offEndNat`, `stayProbNat`, `leaveOnNat`, `leaveOffNat`, `farLastStayNat`,
   `farLastLeaveMassNat`.
3. Universal `GroupDom` / `LastGroupDom` multi-donor convolution, generalized `state_split_le_jumpCap`,
   `O(q)` 1D ON/OFF Tier-3 fast path, and `dpCheckNat` → `ringMultiVal_le_of_dpCheckNat`.
4. Exact multinomial 12-class seam factorization (`J0`, `J1`, block-2 convolution + jump-cap tails)
   and `seamCheckNat` → `seamDirectExact_le_of_seamCheckNat`.
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanKernel
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanSingleDom
open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

/-! ### 1. Fast Structural Kernel Primitives (`ceilDiv`, `QuadTrie`, `Vec17`, `covMask`, `SoundCov1`) -/

/-- Exact integer ceiling division `⌈num / den⌉`. -/
def ceilDiv (num den : ℕ) : ℕ :=
  (num + den - 1) / den

theorem nat_le_ceilDiv_mul {num den : ℕ} (hden : 0 < den) :
    num ≤ ceilDiv num den * den := by
  unfold ceilDiv
  have hdm := Nat.div_add_mod (num + den - 1) den
  have hlt := Nat.mod_lt (num + den - 1) hden
  have hcomm : den * ((num + den - 1) / den) = ((num + den - 1) / den) * den := Nat.mul_comm _ _
  omega

theorem div_le_ceilDiv_rat {num den : ℕ} (hden : 0 < den) :
    (num : ℚ) / (den : ℚ) ≤ (ceilDiv num den : ℚ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hden)]
  exact_mod_cast nat_le_ceilDiv_mul hden

theorem div_le_ceilDiv_scaled {num den D : ℕ} (hden : 0 < den) (hD : 0 < D) :
    (num : ℚ) / (den : ℚ) ≤ (ceilDiv (num * D) den : ℚ) / (D : ℚ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden) (Nat.cast_pos.mpr hD)]
  exact_mod_cast nat_le_ceilDiv_mul (num := num * D) hden

/-! #### Purely Structural 4-Way Bit-Trie (`QuadTrie`) -/

/-- Fixed-depth base-4 LSB-first trie on `ℕ` keys, 100% structurally recursive using GMP `/ 4` and `% 4`. -/
inductive QuadTrie (α : Type*) where
  | empty : QuadTrie α
  | leaf (a : α) (v : ℕ) : QuadTrie α
  | node (c0 c1 c2 c3 : QuadTrie α) : QuadTrie α

def QuadTrie.insert {α : Type*} : ℕ → ℕ → α → ℕ → QuadTrie α → QuadTrie α
  | 0, _, a, v, .empty => .leaf a v
  | 0, _, _, v, .leaf a0 v0 => .leaf a0 (v0 + v)
  | 0, _, _, _, t => t
  | d + 1, k, a, v, t =>
    let q := k / 4
    let r := k % 4
    match t with
    | .empty =>
      match r with
      | 0 => .node (QuadTrie.insert d q a v .empty) .empty .empty .empty
      | 1 => .node .empty (QuadTrie.insert d q a v .empty) .empty .empty
      | 2 => .node .empty .empty (QuadTrie.insert d q a v .empty) .empty
      | _ => .node .empty .empty .empty (QuadTrie.insert d q a v .empty)
    | .node c0 c1 c2 c3 =>
      match r with
      | 0 => .node (QuadTrie.insert d q a v c0) c1 c2 c3
      | 1 => .node c0 (QuadTrie.insert d q a v c1) c2 c3
      | 2 => .node c0 c1 (QuadTrie.insert d q a v c2) c3
      | _ => .node c0 c1 c2 (QuadTrie.insert d q a v c3)
    | .leaf a0 v0 => .leaf a0 (v0 + v)

def QuadTrie.lookup {α : Type*} : ℕ → ℕ → QuadTrie α → ℕ
  | 0, _, .leaf _ v => v
  | 0, _, _ => 0
  | d + 1, k, .node c0 c1 c2 c3 =>
    match k % 4 with
    | 0 => QuadTrie.lookup d (k / 4) c0
    | 1 => QuadTrie.lookup d (k / 4) c1
    | 2 => QuadTrie.lookup d (k / 4) c2
    | _ => QuadTrie.lookup d (k / 4) c3
  | _ + 1, _, _ => 0

def QuadTrie.toListAcc {α : Type*} : QuadTrie α → List (α × ℕ) → List (α × ℕ)
  | .empty, acc => acc
  | .leaf a v, acc => (a, v) :: acc
  | .node c0 c1 c2 c3, acc =>
      QuadTrie.toListAcc c0 (QuadTrie.toListAcc c1 (QuadTrie.toListAcc c2 (QuadTrie.toListAcc c3 acc)))

def QuadTrie.ofList {α : Type*} (depth : ℕ) (key : α → ℕ) (l : List (α × ℕ)) : QuadTrie α :=
  l.foldl (fun acc e => QuadTrie.insert depth (key e.1) e.1 e.2 acc) .empty

def trieAggNat {α : Type*} (depth : ℕ) (key : α → ℕ) (l : List (α × ℕ)) : List (α × ℕ) :=
  QuadTrie.toListAcc (QuadTrie.ofList depth key l) []

/-- Lockstep `O(n)` pure-`ℕ` ceiling check between two 4-way tries of the same depth. -/
def QuadTrie.leScaled {α : Type*} (D_ex D_t : ℕ) : QuadTrie α → QuadTrie α → Bool
  | .empty, _ => true
  | .leaf _ v1, .leaf _ v2 => decide (v1 * D_t ≤ v2 * D_ex)
  | .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
      QuadTrie.leScaled D_ex D_t a0 b0 &&
      QuadTrie.leScaled D_ex D_t a1 b1 &&
      QuadTrie.leScaled D_ex D_t a2 b2 &&
      QuadTrie.leScaled D_ex D_t a3 b3
  | _, _ => false

def QuadTrie.sumF {α : Type*} (F : α → ℚ) : QuadTrie α → ℚ
  | .empty => 0
  | .leaf a v => (v : ℚ) * F a
  | .node c0 c1 c2 c3 =>
      QuadTrie.sumF F c0 + QuadTrie.sumF F c1 + QuadTrie.sumF F c2 + QuadTrie.sumF F c3

def QuadTrie.Valid {α : Type*} : ℕ → (α → Prop) → (α → ℕ) → QuadTrie α → Prop
  | 0, _, _, .empty => True
  | 0, P, key, .leaf a _ => P a ∧ key a = 0
  | 0, _, _, .node _ _ _ _ => False
  | _ + 1, _, _, .empty => True
  | _ + 1, _, _, .leaf _ _ => False
  | d + 1, P, key, .node c0 c1 c2 c3 =>
      QuadTrie.Valid d (fun a => P a ∧ key a % 4 = 0) (fun a => key a / 4) c0 ∧
      QuadTrie.Valid d (fun a => P a ∧ key a % 4 = 1) (fun a => key a / 4) c1 ∧
      QuadTrie.Valid d (fun a => P a ∧ key a % 4 = 2) (fun a => key a / 4) c2 ∧
      QuadTrie.Valid d (fun a => P a ∧ key a % 4 = 3) (fun a => key a / 4) c3

theorem QuadTrie.valid_empty {α : Type*} (d : ℕ) (P : α → Prop) (key : α → ℕ) :
    QuadTrie.Valid d P key (.empty : QuadTrie α) := by
  cases d <;> trivial

theorem QuadTrie.toListAcc_sum {α : Type*} (F : α → ℚ) :
    ∀ (t : QuadTrie α) (acc : List (α × ℕ)),
      ((QuadTrie.toListAcc t acc).map fun e => (e.2 : ℚ) * F e.1).sum =
        QuadTrie.sumF F t + (acc.map fun e => (e.2 : ℚ) * F e.1).sum
  | .empty, acc => by simp [QuadTrie.toListAcc, QuadTrie.sumF]
  | .leaf a v, acc => by simp [QuadTrie.toListAcc, QuadTrie.sumF]
  | .node c0 c1 c2 c3, acc => by
    simp only [QuadTrie.toListAcc, QuadTrie.sumF, QuadTrie.toListAcc_sum F c0,
      QuadTrie.toListAcc_sum F c1, QuadTrie.toListAcc_sum F c2, QuadTrie.toListAcc_sum F c3]
    ring

theorem QuadTrie.sumF_nonneg {α : Type*} {F : α → ℚ} (hF : ∀ a, 0 ≤ F a) :
    ∀ t : QuadTrie α, 0 ≤ QuadTrie.sumF F t
  | .empty => le_rfl
  | .leaf a v => mul_nonneg (Nat.cast_nonneg v) (hF a)
  | .node c0 c1 c2 c3 =>
      add_nonneg (add_nonneg (add_nonneg (sumF_nonneg hF c0) (sumF_nonneg hF c1))
        (sumF_nonneg hF c2)) (sumF_nonneg hF c3)

theorem QuadTrie.insert_valid {α : Type*} :
    ∀ (d : ℕ) (P : α → Prop) (key : α → ℕ) (t : QuadTrie α) (a : α) (v : ℕ),
      QuadTrie.Valid d P key t → P a → key a < 4 ^ d →
      QuadTrie.Valid d P key (QuadTrie.insert d (key a) a v t)
  | 0, P, key, t, a, v, ht, hPa, hlt => by
    have hk0 : key a = 0 := by omega
    cases t with
    | empty => exact ⟨hPa, hk0⟩
    | leaf _ _ => exact ht
    | node _ _ _ _ => exact ht
  | d + 1, P, key, t, a, v, ht, hPa, hlt => by
    have hdiv : key a / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
      omega
    have hrem : key a % 4 = 0 ∨ key a % 4 = 1 ∨ key a % 4 = 2 ∨ key a % 4 = 3 := by omega
    cases t with
    | empty =>
      rcases hrem with hr | hr | hr | hr <;>
      · simp only [QuadTrie.insert, hr]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          first
          | exact insert_valid d _ _ .empty a v (valid_empty d _ _) ⟨hPa, hr⟩ hdiv
          | exact valid_empty d _ _
    | node c0 c1 c2 c3 =>
      rcases hrem with hr | hr | hr | hr <;>
      · simp only [QuadTrie.insert, hr]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          first
          | exact insert_valid d _ _ _ a v ht.1 ⟨hPa, hr⟩ hdiv
          | exact insert_valid d _ _ _ a v ht.2.1 ⟨hPa, hr⟩ hdiv
          | exact insert_valid d _ _ _ a v ht.2.2.1 ⟨hPa, hr⟩ hdiv
          | exact insert_valid d _ _ _ a v ht.2.2.2 ⟨hPa, hr⟩ hdiv
          | exact ht.1 | exact ht.2.1 | exact ht.2.2.1 | exact ht.2.2.2
    | leaf _ _ => exact False.elim ht

theorem QuadTrie.insert_sumF {α : Type*} (F : α → ℚ) :
    ∀ (d : ℕ) (P : α → Prop) (key : α → ℕ)
      (_hinj : ∀ a b, P a → P b → key a = key b → a = b)
      (t : QuadTrie α) (a : α) (v : ℕ),
      QuadTrie.Valid d P key t → P a → key a < 4 ^ d →
      QuadTrie.sumF F (QuadTrie.insert d (key a) a v t) =
        QuadTrie.sumF F t + (v : ℚ) * F a
  | 0, P, key, hinj, t, a, v, ht, hPa, hlt => by
    have hk0 : key a = 0 := by omega
    cases t with
    | empty => simp [QuadTrie.insert, QuadTrie.sumF]
    | leaf a0 v0 =>
      have heq : a0 = a := hinj a0 a ht.1 hPa (ht.2.trans hk0.symm)
      subst heq
      simp only [QuadTrie.insert, QuadTrie.sumF, Nat.cast_add]; ring
    | node _ _ _ _ => exact False.elim ht
  | d + 1, P, key, hinj, t, a, v, ht, hPa, hlt => by
    have hdiv : key a / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 * 4 ^ d := by ring
      omega
    have hinjr : ∀ r, ∀ x y, (P x ∧ key x % 4 = r) → (P y ∧ key y % 4 = r) →
        key x / 4 = key y / 4 → x = y := fun r x y hx hy hd =>
      hinj x y hx.1 hy.1 (by omega)
    have hrem : key a % 4 = 0 ∨ key a % 4 = 1 ∨ key a % 4 = 2 ∨ key a % 4 = 3 := by omega
    cases t with
    | empty =>
      rcases hrem with hr | hr | hr | hr <;>
      · simp only [QuadTrie.insert, hr, QuadTrie.sumF]
        rw [insert_sumF F d _ _ (hinjr _) .empty a v (valid_empty d _ _) ⟨hPa, hr⟩ hdiv]
        simp only [QuadTrie.sumF]; ring
    | node c0 c1 c2 c3 =>
      rcases hrem with hr | hr | hr | hr
      · simp only [QuadTrie.insert, hr, QuadTrie.sumF]
        rw [insert_sumF F d _ _ (hinjr 0) c0 a v ht.1 ⟨hPa, hr⟩ hdiv]; ring
      · simp only [QuadTrie.insert, hr, QuadTrie.sumF]
        rw [insert_sumF F d _ _ (hinjr 1) c1 a v ht.2.1 ⟨hPa, hr⟩ hdiv]; ring
      · simp only [QuadTrie.insert, hr, QuadTrie.sumF]
        rw [insert_sumF F d _ _ (hinjr 2) c2 a v ht.2.2.1 ⟨hPa, hr⟩ hdiv]; ring
      · simp only [QuadTrie.insert, hr, QuadTrie.sumF]
        rw [insert_sumF F d _ _ (hinjr 3) c3 a v ht.2.2.2 ⟨hPa, hr⟩ hdiv]; ring
    | leaf _ _ => exact False.elim ht

theorem QuadTrie.ofList_valid_and_sumF {α : Type*} (depth : ℕ) (P : α → Prop) (key : α → ℕ)
    (hinj : ∀ a b, P a → P b → key a = key b → a = b)
    (F : α → ℚ) (l : List (α × ℕ))
    (hlP : ∀ e ∈ l, P e.1) (hlK : ∀ e ∈ l, key e.1 < 4 ^ depth) :
    QuadTrie.Valid depth P key (QuadTrie.ofList depth key l) ∧
    QuadTrie.sumF F (QuadTrie.ofList depth key l) = (l.map fun e => (e.2 : ℚ) * F e.1).sum := by
  have aux : ∀ (l' : List (α × ℕ)) (init : QuadTrie α),
      QuadTrie.Valid depth P key init →
      (∀ e ∈ l', P e.1) → (∀ e ∈ l', key e.1 < 4 ^ depth) →
      QuadTrie.Valid depth P key
        (l'.foldl (fun acc e => QuadTrie.insert depth (key e.1) e.1 e.2 acc) init) ∧
      QuadTrie.sumF F (l'.foldl (fun acc e => QuadTrie.insert depth (key e.1) e.1 e.2 acc) init) =
        QuadTrie.sumF F init + (l'.map fun e => (e.2 : ℚ) * F e.1).sum := by
    intro l'
    induction l' with
    | nil => intro init hinit _ _; exact ⟨hinit, by simp⟩
    | cons hd tl ih =>
      intro init hinit hP hK
      have hhdP := hP hd List.mem_cons_self
      have hhdK := hK hd List.mem_cons_self
      have hv1 := QuadTrie.insert_valid depth P key init hd.1 hd.2 hinit hhdP hhdK
      have hs1 := QuadTrie.insert_sumF F depth P key hinj init hd.1 hd.2 hinit hhdP hhdK
      have ⟨hv2, hs2⟩ := ih _ hv1
        (fun e he => hP e (List.mem_cons_of_mem _ he))
        (fun e he => hK e (List.mem_cons_of_mem _ he))
      refine ⟨hv2, ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, hs2, hs1]
      ring
  have ⟨hv, hs⟩ := aux l .empty (QuadTrie.valid_empty depth P key) hlP hlK
  exact ⟨hv, by simpa [QuadTrie.ofList, QuadTrie.sumF] using hs⟩

theorem trieAggNat_sum {α : Type*} (depth : ℕ) (P : α → Prop) (key : α → ℕ)
    (hinj : ∀ a b, P a → P b → key a = key b → a = b)
    (l : List (α × ℕ)) (hlP : ∀ e ∈ l, P e.1) (hlK : ∀ e ∈ l, key e.1 < 4 ^ depth)
    (F : α → ℚ) :
    ((trieAggNat depth key l).map fun e => (e.2 : ℚ) * F e.1).sum =
      (l.map fun e => (e.2 : ℚ) * F e.1).sum := by
  unfold trieAggNat
  rw [QuadTrie.toListAcc_sum, List.map_nil, List.sum_nil, add_zero]
  exact (QuadTrie.ofList_valid_and_sumF depth P key hinj F l hlP hlK).2

theorem QuadTrie.lookup_of_mem_toListAcc {α : Type*} :
    ∀ (d : ℕ) (P : α → Prop) (key : α → ℕ) (t : QuadTrie α),
      QuadTrie.Valid d P key t →
      ∀ (acc : List (α × ℕ)) (e : α × ℕ),
        e ∈ QuadTrie.toListAcc t acc →
        (e ∈ acc ∨ (P e.1 ∧ QuadTrie.lookup d (key e.1) t = e.2))
  | 0, P, key, t, ht, acc, e, hmem => by
    cases t with
    | empty => exact Or.inl hmem
    | leaf a v =>
      simp only [QuadTrie.toListAcc, List.mem_cons] at hmem
      rcases hmem with rfl | hacc
      · exact Or.inr ⟨ht.1, rfl⟩
      · exact Or.inl hacc
    | node _ _ _ _ => exact False.elim ht
  | d + 1, P, key, t, ht, acc, e, hmem => by
    cases t with
    | empty => exact Or.inl hmem
    | leaf _ _ => exact False.elim ht
    | node c0 c1 c2 c3 =>
      simp only [QuadTrie.toListAcc] at hmem
      rcases lookup_of_mem_toListAcc d _ _ c0 ht.1 _ e hmem with h1 | ⟨hP, hlk⟩
      · rcases lookup_of_mem_toListAcc d _ _ c1 ht.2.1 _ e h1 with h2 | ⟨hP, hlk⟩
        · rcases lookup_of_mem_toListAcc d _ _ c2 ht.2.2.1 _ e h2 with h3 | ⟨hP, hlk⟩
          · rcases lookup_of_mem_toListAcc d _ _ c3 ht.2.2.2 acc e h3 with hacc | ⟨hP, hlk⟩
            · exact Or.inl hacc
            · exact Or.inr ⟨hP.1, by simp only [QuadTrie.lookup, hP.2, hlk]⟩
          · exact Or.inr ⟨hP.1, by simp only [QuadTrie.lookup, hP.2, hlk]⟩
        · exact Or.inr ⟨hP.1, by simp only [QuadTrie.lookup, hP.2, hlk]⟩
      · exact Or.inr ⟨hP.1, by simp only [QuadTrie.lookup, hP.2, hlk]⟩

/-- Lockstep `QuadTrie.leScaled` implies exact scaled `sumF` domination for all non-negative `F`. -/
theorem QuadTrie.sumF_le_of_leScaled {α : Type*} {D_ex D_t : ℕ}
    (hDex : 0 < D_ex) (hDt : 0 < D_t) (F : α → ℚ) (hF : ∀ a, 0 ≤ F a) :
    ∀ (d : ℕ) (P : α → Prop) (key : α → ℕ)
      (_hinj : ∀ a b, P a → P b → key a = key b → a = b)
      (t1 t2 : QuadTrie α),
      QuadTrie.Valid d P key t1 → QuadTrie.Valid d P key t2 →
      QuadTrie.leScaled D_ex D_t t1 t2 = true →
      QuadTrie.sumF F t1 / (D_ex : ℚ) ≤ QuadTrie.sumF F t2 / (D_t : ℚ)
  | 0, P, key, hinj, t1, t2, hv1, hv2, hle => by
    cases t1 with
    | empty =>
      simp only [QuadTrie.sumF, zero_div]
      exact div_nonneg (QuadTrie.sumF_nonneg hF t2) (Nat.cast_nonneg _)
    | leaf a1 v1 =>
      cases t2 with
      | leaf a2 v2 =>
        simp only [QuadTrie.leScaled, decide_eq_true_eq] at hle
        have ha : a1 = a2 := hinj a1 a2 hv1.1 hv2.1 (hv1.2.trans hv2.2.symm)
        subst ha
        simp only [QuadTrie.sumF, mul_div_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hF a1)
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hDex) (Nat.cast_pos.mpr hDt)]
        exact_mod_cast hle
      | empty => simp [QuadTrie.leScaled] at hle
      | node _ _ _ _ => exact False.elim hv2
    | node _ _ _ _ => exact False.elim hv1
  | d + 1, P, key, hinj, t1, t2, hv1, hv2, hle => by
    have hinjr : ∀ r, ∀ x y, (P x ∧ key x % 4 = r) → (P y ∧ key y % 4 = r) →
        key x / 4 = key y / 4 → x = y := fun r x y hx hy hd =>
      hinj x y hx.1 hy.1 (by omega)
    cases t1 with
    | empty =>
      simp only [QuadTrie.sumF, zero_div]
      exact div_nonneg (QuadTrie.sumF_nonneg hF t2) (Nat.cast_nonneg _)
    | leaf _ _ => exact False.elim hv1
    | node a0 a1 a2 a3 =>
      cases t2 with
      | node b0 b1 b2 b3 =>
        simp only [QuadTrie.leScaled, Bool.and_eq_true] at hle
        simp only [QuadTrie.sumF, add_div]
        exact add_le_add
          (add_le_add
            (add_le_add
              (sumF_le_of_leScaled hDex hDt F hF d _ _ (hinjr 0) a0 b0 hv1.1 hv2.1 hle.1.1.1)
              (sumF_le_of_leScaled hDex hDt F hF d _ _ (hinjr 1) a1 b1 hv1.2.1 hv2.2.1 hle.1.1.2))
            (sumF_le_of_leScaled hDex hDt F hF d _ _ (hinjr 2) a2 b2 hv1.2.2.1 hv2.2.2.1 hle.1.2))
          (sumF_le_of_leScaled hDex hDt F hF d _ _ (hinjr 3) a3 b3 hv1.2.2.2 hv2.2.2.2 hle.2)
      | empty => simp [QuadTrie.leScaled] at hle
      | leaf _ _ => exact False.elim hv2

/-! #### Bit-Free 5-Bit Mask Arithmetic (Native GMP Only — Zero `Nat.lor`/`Nat.land` in Kernel Loops) -/

def pow2u : Fin 5 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 8 | ⟨_, _⟩ => 16

def setBitFast (m : ℕ) (u : Fin 5) (b : Bool) : ℕ :=
  if b then
    let p := pow2u u
    if (m / p) % 2 == 0 then m + p else m
  else m

def or5Fast (a b : ℕ) : ℕ :=
  (if a % 2 == 1 || b % 2 == 1 then 1 else 0) +
  (if (a / 2) % 2 == 1 || (b / 2) % 2 == 1 then 2 else 0) +
  (if (a / 4) % 2 == 1 || (b / 4) % 2 == 1 then 4 else 0) +
  (if (a / 8) % 2 == 1 || (b / 8) % 2 == 1 then 8 else 0) +
  (if (a / 16) % 2 == 1 || (b / 16) % 2 == 1 then 16 else 0)

def andNot5Fast (a b : ℕ) : ℕ :=
  (if a % 2 == 1 && b % 2 == 0 then 1 else 0) +
  (if (a / 2) % 2 == 1 && (b / 2) % 2 == 0 then 2 else 0) +
  (if (a / 4) % 2 == 1 && (b / 4) % 2 == 0 then 4 else 0) +
  (if (a / 8) % 2 == 1 && (b / 8) % 2 == 0 then 8 else 0) +
  (if (a / 16) % 2 == 1 && (b / 16) % 2 == 0 then 16 else 0)

def oneCovFast (mc mw : ℕ) : CovSummary :=
  if mc == 31 then .cutOnly 31
  else
    let w := andNot5Fast mw mc
    if w == 0 then .cutOnly mc else .one mc w

theorem setBitFast_eq_setBit5 :
    ∀ (m : Fin 32) (u : Fin 5) (b : Bool), setBitFast m.val u b = (setBit5 m u b).val := by
  decide +kernel

theorem or5Fast_eq_lor :
    ∀ (a b : Fin 32), or5Fast a.val b.val = a.val ||| b.val := by
  decide +kernel

theorem oneCovFast_eq_oneCov :
    ∀ (a b : Fin 32), oneCovFast a.val b.val = oneCov (a, b) := by
  decide +kernel

theorem setBitFast_lt {m : ℕ} (hm : m < 32) (u : Fin 5) (b : Bool) :
    setBitFast m u b < 32 := by
  have h := setBitFast_eq_setBit5 ⟨m, hm⟩ u b
  rw [h]; exact (setBit5 ⟨m, hm⟩ u b).isLt

/-! #### Flat 17-Slot `Vec17` Structure for Fast Kernel Arithmetic -/

/-- Flat 17-field `RState` count vector for `O(1)` kernel updates without `Array`/`List` traversal. -/
structure Vec17 where
  nON0  : ℕ
  nFAR  : ℕ
  nS1a  : ℕ
  nS1b  : ℕ
  nONW  : ℕ
  nS1W  : ℕ
  nW1a  : ℕ
  nW1b  : ℕ
  nW1W  : ℕ
  nW2L  : ℕ
  nW2   : ℕ
  nC41  : ℕ
  nC42  : ℕ
  nMAX  : ℕ
  nONP  : ℕ
  nADJ  : ℕ
  nC41W : ℕ
  deriving DecidableEq, Repr

namespace Vec17

def zero : Vec17 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def get (v : Vec17) : RState → ℕ
  | .ON_0  => v.nON0
  | .FAR   => v.nFAR
  | .S1_a  => v.nS1a
  | .S1_b  => v.nS1b
  | .ON_W  => v.nONW
  | .S1_W  => v.nS1W
  | .W1_a  => v.nW1a
  | .W1_b  => v.nW1b
  | .W1_W  => v.nW1W
  | .W2L   => v.nW2L
  | .W2    => v.nW2
  | .C4_1  => v.nC41
  | .C4_2  => v.nC42
  | .MAX   => v.nMAX
  | .ON_P  => v.nONP
  | .ADJ1  => v.nADJ
  | .C4_1W => v.nC41W

def toStateVec (v : Vec17) : StateVec := v.get

def ofStateVec (v : StateVec) : Vec17 :=
  ⟨v .ON_0, v .FAR, v .S1_a, v .S1_b, v .ON_W, v .S1_W, v .W1_a, v .W1_b,
   v .W1_W, v .W2L, v .W2, v .C4_1, v .C4_2, v .MAX, v .ON_P, v .ADJ1, v .C4_1W⟩

def add (u v : Vec17) : Vec17 :=
  ⟨u.nON0 + v.nON0, u.nFAR + v.nFAR, u.nS1a + v.nS1a, u.nS1b + v.nS1b,
   u.nONW + v.nONW, u.nS1W + v.nS1W, u.nW1a + v.nW1a, u.nW1b + v.nW1b,
   u.nW1W + v.nW1W, u.nW2L + v.nW2L, u.nW2 + v.nW2, u.nC41 + v.nC41,
   u.nC42 + v.nC42, u.nMAX + v.nMAX, u.nONP + v.nONP, u.nADJ + v.nADJ,
   u.nC41W + v.nC41W⟩

def addSlot (v : Vec17) (s : RState) (n : ℕ) : Vec17 :=
  match s with
  | .ON_0  => { v with nON0  := v.nON0  + n }
  | .FAR   => { v with nFAR  := v.nFAR  + n }
  | .S1_a  => { v with nS1a  := v.nS1a  + n }
  | .S1_b  => { v with nS1b  := v.nS1b  + n }
  | .ON_W  => { v with nONW  := v.nONW  + n }
  | .S1_W  => { v with nS1W  := v.nS1W  + n }
  | .W1_a  => { v with nW1a  := v.nW1a  + n }
  | .W1_b  => { v with nW1b  := v.nW1b  + n }
  | .W1_W  => { v with nW1W  := v.nW1W  + n }
  | .W2L   => { v with nW2L  := v.nW2L  + n }
  | .W2    => { v with nW2   := v.nW2   + n }
  | .C4_1  => { v with nC41  := v.nC41  + n }
  | .C4_2  => { v with nC42  := v.nC42  + n }
  | .MAX   => { v with nMAX  := v.nMAX  + n }
  | .ON_P  => { v with nONP  := v.nONP  + n }
  | .ADJ1  => { v with nADJ  := v.nADJ  + n }
  | .C4_1W => { v with nC41W := v.nC41W + n }

def single (s : RState) (n : ℕ) : Vec17 := zero.addSlot s n

def sum (v : Vec17) : ℕ :=
  v.nON0 + v.nFAR + v.nS1a + v.nS1b + v.nONW + v.nS1W + v.nW1a + v.nW1b +
  v.nW1W + v.nW2L + v.nW2 + v.nC41 + v.nC42 + v.nMAX + v.nONP + v.nADJ + v.nC41W

def nonFarSum (v : Vec17) : ℕ :=
  v.nON0 + v.nS1a + v.nS1b + v.nONW + v.nS1W + v.nW1a + v.nW1b +
  v.nW1W + v.nW2L + v.nW2 + v.nC41 + v.nC42 + v.nMAX + v.nONP + v.nADJ + v.nC41W

def maxOnP (q nu : ℕ) : Vec17 :=
  { zero with nMAX := q - nu, nONP := nu }

def nonFarEntries (v : Vec17) : List (RState × ℕ) :=
  ([(.ON_0, v.nON0), (.S1_a, v.nS1a), (.S1_b, v.nS1b), (.ON_W, v.nONW),
    (.S1_W, v.nS1W), (.W1_a, v.nW1a), (.W1_b, v.nW1b), (.W1_W, v.nW1W),
    (.W2L, v.nW2L), (.W2, v.nW2), (.C4_1, v.nC41), (.C4_2, v.nC42),
    (.MAX, v.nMAX), (.ON_P, v.nONP), (.ADJ1, v.nADJ), (.C4_1W, v.nC41W)]).filter
    fun e => 0 < e.2

def allEntries (v : Vec17) : List (RState × ℕ) :=
  if 0 < v.nFAR then (.FAR, v.nFAR) :: v.nonFarEntries else v.nonFarEntries

theorem toStateVec_ofStateVec (v : StateVec) : (ofStateVec v).toStateVec = v := by
  funext s; cases s <;> rfl

theorem ofStateVec_toStateVec (v : Vec17) : ofStateVec v.toStateVec = v := by
  cases v; rfl

theorem toStateVec_zero : zero.toStateVec = vecZero := by
  funext s; cases s <;> rfl

theorem toStateVec_add (u v : Vec17) :
    (u.add v).toStateVec = vecAdd u.toStateVec v.toStateVec := by
  funext s; cases s <;> rfl

theorem toStateVec_addSlot (v : Vec17) (s : RState) (n : ℕ) :
    (v.addSlot s n).toStateVec = vecAdd v.toStateVec (vecSingle s n) := by
  funext r; cases s <;> cases r <;> simp [toStateVec, get, addSlot, vecAdd, vecSingle]

theorem toStateVec_single (s : RState) (n : ℕ) :
    (single s n).toStateVec = vecSingle s n := by
  rw [single, toStateVec_addSlot, toStateVec_zero, zero_vecAdd]

theorem toStateVec_maxOnP (q nu : ℕ) :
    (maxOnP q nu).toStateVec = vecMaxOnP q nu := by
  funext s; cases s <;> simp [maxOnP, toStateVec, get, zero, vecMaxOnP, vecAdd, vecSingle]

theorem sum_eq_finset_sum (v : Vec17) :
    v.sum = ∑ s : RState, v.toStateVec s := by
  have huniv : (Finset.univ : Finset RState) =
      {.ON_0, .FAR, .S1_a, .S1_b, .ON_W, .S1_W, .W1_a, .W1_b,
       .W1_W, .W2L, .W2, .C4_1, .C4_2, .MAX, .ON_P, .ADJ1, .C4_1W} := by
    ext s; cases s <;> simp
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, toStateVec, get, sum]
  omega

theorem sum_add (u v : Vec17) : (u.add v).sum = u.sum + v.sum := by
  simp only [sum, add]; omega

theorem sum_single (s : RState) (n : ℕ) : (single s n).sum = n := by
  cases s <;> simp [single, addSlot, zero, sum]

theorem sum_eq_nonFar_add_far (v : Vec17) : v.sum = v.nonFarSum + v.nFAR := by
  simp only [sum, nonFarSum]; omega

def repList (v : Vec17) : List RState :=
  List.replicate v.nON0 .ON_0 ++ List.replicate v.nFAR .FAR ++
  List.replicate v.nS1a .S1_a ++ List.replicate v.nS1b .S1_b ++
  List.replicate v.nONW .ON_W ++ List.replicate v.nS1W .S1_W ++
  List.replicate v.nW1a .W1_a ++ List.replicate v.nW1b .W1_b ++
  List.replicate v.nW1W .W1_W ++ List.replicate v.nW2L .W2L ++
  List.replicate v.nW2 .W2 ++ List.replicate v.nC41 .C4_1 ++
  List.replicate v.nC42 .C4_2 ++ List.replicate v.nMAX .MAX ++
  List.replicate v.nONP .ON_P ++ List.replicate v.nADJ .ADJ1 ++
  List.replicate v.nC41W .C4_1W

theorem repList_length (v : Vec17) : (repList v).length = v.sum := by
  simp only [repList, List.length_append, List.length_replicate, sum]

def rep (v : Vec17) : Fin v.sum → RState :=
  fun i => (repList v).get ⟨i.val, by rw [repList_length]; exact i.isLt⟩

theorem card_filter_list_get (L : List RState) (s : RState) :
    (Finset.univ.filter fun d : Fin L.length => L.get d = s).card = L.count s := by
  rw [List.count_eq_length_filter]
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.length_cons, List.filter_cons]
    rw [Fin.card_filter_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    simp only [← List.get_eq_getElem] at ih ⊢
    rw [ih]
    by_cases h : hd = s
    · subst h; simp [Nat.add_comm]
    · have hb : (hd == s) = false := beq_false_of_ne h
      simp [h, hb]

theorem countVec_rep (v : Vec17) : countVec (rep v) = v.toStateVec := by
  funext s
  unfold countVec rep
  have hbij :
      (Finset.univ.filter fun d : Fin v.sum =>
        (repList v).get ⟨d.val, by rw [repList_length]; exact d.isLt⟩ = s).card =
      (Finset.univ.filter fun d : Fin (repList v).length => (repList v).get d = s).card := by
    let e : Fin v.sum ≃ Fin (repList v).length := finCongr (repList_length v).symm
    refine Finset.card_nbij e (fun d hd => ?_) (fun _ _ _ _ h => e.injective h) (fun j hj => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨e.symm j, by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj, e.apply_symm_apply j⟩
  rw [hbij, card_filter_list_get]
  have hcr : ∀ (r : RState) (n : ℕ), (List.replicate n r).count s = if r = s then n else 0 := by
    intro r n
    rw [List.count_replicate]
    by_cases h : r = s
    · subst h; simp
    · have hb : (r == s) = false := beq_false_of_ne h; simp [h, hb]
  simp only [repList, List.count_append, hcr]
  cases s <;> simp [toStateVec, get]

def leCheck (v w : Vec17) (moves : List (RState × RState × ℕ)) : Bool :=
  projCheck v.toStateVec w.toStateVec moves

theorem vecLe_of_leCheck {v w : Vec17} {moves : List (RState × RState × ℕ)}
    (h : leCheck v w moves = true) : VecLe v.toStateVec w.toStateVec :=
  vecLe_of_projCheck h

end Vec17

/-! #### `RStateLe` Top Element, `ADJ1` Unreachability, `SoundCov1`, and `covMask` -/

theorem rstateLe_onP (r : RState) : RStateLe r .ON_P :=
  rstateLe_of_bool (by cases r <;> decide)

theorem blockProb_adj1_zero_self (m : Fin 32 × Fin 32) :
    blockProb .ADJ1 (.ADJ1, m) = 0 := by
  have h1 : blockProb .ADJ1 (.ADJ1, m) =
      ∑ x : BlockOut, blockProb .ADJ1 x * (if x = (.ADJ1, m) then 1 else 0) := by
    rw [Finset.sum_eq_single (.ADJ1, m)]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, sum_blockProb_eq_list]
  have hno : ∀ e ∈ blockPMFList .ADJ1, e.1.1 ≠ .ADJ1 := by
    have hall : (blockPMFList .ADJ1).all (fun e => decide (e.1.1 ≠ .ADJ1)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hall
    intro e he
    exact of_decide_eq_true (hall e he)
  rw [List.sum_eq_zero]
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨e, he, rfl⟩ := hy
  have hne : e.1 ≠ (.ADJ1, m) := fun h => hno e he (congrArg Prod.fst h)
  simp [hne]

/-- NO `RState` (including `.ADJ1` itself!) can ever end a 5-step block in `.ADJ1`. -/
theorem blockProb_adj1_zero_all (s : RState) (m : Fin 32 × Fin 32) :
    blockProb s (.ADJ1, m) = 0 := by
  by_cases hs : s = .ADJ1
  · subst hs; exact blockProb_adj1_zero_self m
  · exact blockProb_adj1_zero hs m

lemma bitAt_or_nat (a b : ℕ) (u : Fin 5) :
    bitAt (a ||| b) u = (bitAt a u || bitAt b u) := by
  unfold bitAt
  have h := Nat.testBit_or a b u.val
  simp only [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod] at h ⊢
  rcases Nat.mod_two_eq_zero_or_one ((a ||| b) >>> u.val) with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one (a >>> u.val) with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one (b >>> u.val) with hb | hb <;>
  simp_all

/-- Zero-fake-bit rare-outcome collapse: promoting word bits `mw` to cut bits `mc ||| mw`
    is 100% sound for `CovSummary.Sound` on `{d}` without inventing any uncovered bit. -/
theorem oneCovCollapse_sound {q : ℕ} (d : Fin q) (ms : Fin q → Fin 32 × Fin 32) :
    (CovSummary.cutOnly ((ms d).1.val ||| (ms d).2.val)).Sound
      {d} (subsetMc {d} ms) (subsetD {d} ms) := by
  refine ⟨?_, ?_⟩
  · intro u hmc
    have hb : bitAt (ms d).1.val u = true := by simpa [subsetMc] using hmc
    rw [bitAt_or_nat, hb]; rfl
  · intro u hf
    rw [bitAt_or_nat, Bool.or_eq_false_iff] at hf
    ext x
    simp only [subsetD, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl
    simp [hf.2]

/-- Single-donor `CovSummary` soundness witness: either exact `oneCov m` or zero-fake-bit collapse. -/
def SoundCov1 (m : Fin 32 × Fin 32) (cs : CovSummary) : Prop :=
  cs = oneCov m ∨ cs = .cutOnly (m.1.val ||| m.2.val)

theorem SoundCov1.sound {q : ℕ} {d : Fin q} {ms : Fin q → Fin 32 × Fin 32} {cs : CovSummary}
    (h : SoundCov1 (ms d) cs) :
    cs.Sound {d} (subsetMc {d} ms) (subsetD {d} ms) := by
  rcases h with rfl | rfl
  · exact oneCov_sound d ms
  · exact oneCovCollapse_sound d ms

/-- Exact 5-bit covered-position mask of a `CovSummary` (`0..31`) for fast zero-coverage filtering. -/
def covMask : CovSummary → ℕ
  | .cutOnly mc => mc &&& 31
  | .one mc m1 => (mc ||| m1) &&& 31
  | .two mc m1 m2 => (mc ||| m1 ||| m2) &&& 31
  | .many mc c0 c1 c2 c3 c4 =>
      (mc &&& 31) |||
      (if 0 < c0 then 1 else 0) |||
      (if 0 < c1 then 2 else 0) |||
      (if 0 < c2 then 4 else 0) |||
      (if 0 < c3 then 8 else 0) |||
      (if 0 < c4 then 16 else 0)

lemma bitAt_and_nat (a b : ℕ) (u : Fin 5) :
    bitAt (a &&& b) u = (bitAt a u && bitAt b u) := by
  unfold bitAt
  have h := Nat.testBit_and a b u.val
  simp only [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod] at h ⊢
  rcases Nat.mod_two_eq_zero_or_one ((a &&& b) >>> u.val) with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one (a >>> u.val) with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one (b >>> u.val) with hb | hb <;>
  simp_all

lemma bitAt_and31 (m : ℕ) (u : Fin 5) : bitAt (m &&& 31) u = bitAt m u := by
  rw [bitAt_and_nat, show bitAt 31 u = true by fin_cases u <;> decide, Bool.and_true]

lemma bitAt_if_pow2 (p : Prop) [Decidable p] (k u : Fin 5) :
    bitAt (if p then 2 ^ k.val else 0) u = (decide (k = u) && decide p) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, decide_true, Bool.and_true]
    fin_cases k <;> fin_cases u <;> decide
  · simp only [hp, ↓reduceIte, decide_false, Bool.and_false]
    fin_cases u <;> decide

lemma bitAt_or5_if (m : ℕ) (p0 p1 p2 p3 p4 : Prop)
    [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] (u : Fin 5) :
    bitAt (m ||| (if p0 then 1 else 0) ||| (if p1 then 2 else 0) |||
      (if p2 then 4 else 0) ||| (if p3 then 8 else 0) ||| (if p4 then 16 else 0)) u =
      (bitAt m u || ![decide p0, decide p1, decide p2, decide p3, decide p4] u) := by
  simp only [bitAt_or_nat]
  have h0 := bitAt_if_pow2 p0 ⟨0, by decide⟩ u
  have h1 := bitAt_if_pow2 p1 ⟨1, by decide⟩ u
  have h2 := bitAt_if_pow2 p2 ⟨2, by decide⟩ u
  have h3 := bitAt_if_pow2 p3 ⟨3, by decide⟩ u
  have h4 := bitAt_if_pow2 p4 ⟨4, by decide⟩ u
  norm_num at h0 h1 h2 h3 h4
  rw [h0, h1, h2, h3, h4]
  fin_cases u <;> simp

lemma bitAt_covMask_many (mc c0 c1 c2 c3 c4 : ℕ) (u : Fin 5) :
    bitAt (covMask (.many mc c0 c1 c2 c3 c4)) u =
      (bitAt mc u || decide (0 < ![c0, c1, c2, c3, c4] u)) := by
  unfold covMask
  rw [bitAt_or5_if, bitAt_and31]
  fin_cases u <;> rfl

lemma bitAt_covMask_addMask (cs : CovSummary) (mc_d mw_d : ℕ) (u : Fin 5)
    (h : bitAt (covMask (covAddMask cs mc_d mw_d)) u = true) :
    bitAt (covMask cs) u = true ∨ bitAt mc_d u = true ∨ bitAt mw_d u = true := by
  by_contra hnot
  push Not at hnot
  have hcs : bitAt (covMask cs) u = false := Bool.eq_false_iff.mpr hnot.1
  have hmc : bitAt mc_d u = false := Bool.eq_false_iff.mpr hnot.2.1
  have hmw : bitAt mw_d u = false := Bool.eq_false_iff.mpr hnot.2.2
  cases cs with
  | cutOnly mc =>
    have hmc0 : bitAt mc u = false := by simpa [covMask, bitAt_and31] using hcs
    unfold covAddMask at h
    dsimp only at h
    split_ifs at h with h1 h2
    · have h31 : bitAt ((mc ||| mc_d) &&& 31) u = true := by
        rw [beq_iff_eq.mp h1]; fin_cases u <;> decide
      rw [bitAt_and31, bitAt_or_nat, hmc0, hmc] at h31; exact Bool.false_ne_true h31
    · simp only [covMask, bitAt_and31, bitAt_or_nat, hmc0, hmc] at h; exact Bool.false_ne_true h
    · simp only [covMask, bitAt_or_nat, bitAt_and_nat, hmc0, hmc, hmw] at h
      exact Bool.false_ne_true h
  | one mc m1 =>
    have h0 : bitAt mc u = false ∧ bitAt m1 u = false := by
      simpa [covMask, bitAt_and31, bitAt_or_nat, Bool.or_eq_false_iff] using hcs
    unfold covAddMask at h
    dsimp only at h
    by_cases h1 : ((mc ||| mc_d) &&& 31) == 31
    · have h31 : bitAt ((mc ||| mc_d) &&& 31) u = true := by
        rw [beq_iff_eq.mp h1]; fin_cases u <;> decide
      rw [bitAt_and31, bitAt_or_nat, h0.1, hmc] at h31; exact Bool.false_ne_true h31
    · have h1f : (((mc ||| mc_d) &&& 31) == 31) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h <;>
      · simp only [covMask, bitAt_or_nat, bitAt_and_nat,
          h0.1, h0.2, hmc, hmw, Bool.or_false, Bool.false_and] at h
        exact Bool.false_ne_true h
  | two mc m1 m2 =>
    have h0 : bitAt mc u = false ∧ bitAt m1 u = false ∧ bitAt m2 u = false := by
      have := hcs
      simp only [covMask, bitAt_and31, bitAt_or_nat, Bool.or_eq_false_iff] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    unfold covAddMask at h
    dsimp only at h
    by_cases h1 : ((mc ||| mc_d) &&& 31) == 31
    · have h31 : bitAt ((mc ||| mc_d) &&& 31) u = true := by
        rw [beq_iff_eq.mp h1]; fin_cases u <;> decide
      rw [bitAt_and31, bitAt_or_nat, h0.1, hmc] at h31; exact Bool.false_ne_true h31
    · have h1f : (((mc ||| mc_d) &&& 31) == 31) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
      set mc' := (mc ||| mc_d) &&& 31
      set rem := 31 ^^^ mc'
      set u1 := m1 &&& rem
      set u2 := m2 &&& rem
      set mw := mw_d &&& rem
      have hmc' : bitAt mc' u = false := by simp only [mc', bitAt_and31, bitAt_or_nat, h0.1, hmc]; rfl
      have hu1 : bitAt u1 u = false := by simp only [u1, bitAt_and_nat, h0.2.1, Bool.false_and]
      have hu2 : bitAt u2 u = false := by simp only [u2, bitAt_and_nat, h0.2.2, Bool.false_and]
      have hmw' : bitAt mw u = false := by simp only [mw, bitAt_and_nat, hmw, Bool.false_and]
      have hkill_cut : bitAt (covMask (.cutOnly mc')) u = true → False := by
        intro hc; simp only [covMask, bitAt_and31, hmc'] at hc; exact Bool.false_ne_true hc
      have hkill_one : ∀ a, bitAt a u = false → bitAt (covMask (.one mc' a)) u = true → False := by
        intro a ha hc; simp only [covMask, bitAt_and31, bitAt_or_nat, hmc', ha] at hc; exact Bool.false_ne_true hc
      have hkill_two : ∀ a b, bitAt a u = false → bitAt b u = false →
          bitAt (covMask (.two mc' a b)) u = true → False := by
        intro a b ha hb hc; simp only [covMask, bitAt_and31, bitAt_or_nat, hmc', ha, hb] at hc
        exact Bool.false_ne_true hc
      by_cases e1 : u1 = 0 <;> by_cases e2 : u2 = 0 <;> by_cases ew : mw = 0
      · simp only [e1, e2, ew, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
        exact hkill_cut h
      · have hewf : (mw == 0) = false := beq_false_of_ne ew
        simp only [e1, e2, beq_self_eq_true, Bool.and_self, hewf, Bool.false_eq_true, ↓reduceIte] at h
        exact hkill_one mw hmw' h
      · have he2f : (u2 == 0) = false := beq_false_of_ne e2
        simp only [e1, ew, beq_self_eq_true, he2f, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
        exact hkill_one u2 hu2 h
      · have he2f : (u2 == 0) = false := beq_false_of_ne e2
        have hewf : (mw == 0) = false := beq_false_of_ne ew
        simp only [e1, beq_self_eq_true, he2f, hewf, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
        split_ifs at h
        · exact hkill_two u2 mw hu2 hmw' h
        · exact hkill_two mw u2 hmw' hu2 h
      · have he1f : (u1 == 0) = false := beq_false_of_ne e1
        simp only [e2, ew, beq_self_eq_true, he1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        exact hkill_one u1 hu1 h
      · have he1f : (u1 == 0) = false := beq_false_of_ne e1
        have hewf : (mw == 0) = false := beq_false_of_ne ew
        simp only [e2, beq_self_eq_true, he1f, hewf, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        split_ifs at h
        · exact hkill_two u1 mw hu1 hmw' h
        · exact hkill_two mw u1 hmw' hu1 h
      · have he1f : (u1 == 0) = false := beq_false_of_ne e1
        have he2f : (u2 == 0) = false := beq_false_of_ne e2
        simp only [ew, beq_self_eq_true, he1f, he2f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        split_ifs at h
        · exact hkill_two u1 u2 hu1 hu2 h
        · exact hkill_two u2 u1 hu2 hu1 h
      · have he1f : (u1 == 0) = false := beq_false_of_ne e1
        have he2f : (u2 == 0) = false := beq_false_of_ne e2
        have hewf : (mw == 0) = false := beq_false_of_ne ew
        simp only [he1f, he2f, hewf, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        rw [bitAt_covMask_many] at h
        rw [hmc', Bool.false_or, decide_eq_true_eq] at h
        have hu5 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by fin_cases u <;> simp
        rcases hu5 with rfl | rfl | rfl | rfl | rfl <;>
          simp [hmc', hu1, hu2, hmw'] at h
  | many mc c0 c1 c2 c3 c4 =>
    rw [bitAt_covMask_many] at hcs
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Nat.le_zero] at hcs
    unfold covAddMask at h
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have hmc0 : bitAt ((mc ||| mc_d) &&& 31) u = false := by
      rw [bitAt_and31, bitAt_or_nat, hcs.1, hmc]; rfl
    set mc_new := (((mc ||| mc_d) &&& 31) |||
        (if 5 ≤ (if bitAt ((mc ||| mc_d) &&& 31) 0 = true then 5 else c0 + if bitAt mw_d 0 = true then 1 else 0) then 1 else 0) |||
        (if 5 ≤ (if bitAt ((mc ||| mc_d) &&& 31) 1 = true then 5 else c1 + if bitAt mw_d 1 = true then 1 else 0) then 2 else 0) |||
        (if 5 ≤ (if bitAt ((mc ||| mc_d) &&& 31) 2 = true then 5 else c2 + if bitAt mw_d 2 = true then 1 else 0) then 4 else 0) |||
        (if 5 ≤ (if bitAt ((mc ||| mc_d) &&& 31) 3 = true then 5 else c3 + if bitAt mw_d 3 = true then 1 else 0) then 8 else 0) |||
        (if 5 ≤ (if bitAt ((mc ||| mc_d) &&& 31) 4 = true then 5 else c4 + if bitAt mw_d 4 = true then 1 else 0) then 16 else 0))
    have hu5 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by fin_cases u <;> simp
    have hbit_mc : bitAt mc_new u = false := by
      simp only [mc_new, bitAt_or5_if, hmc0, Bool.false_or]
      rcases hu5 with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hcs ⊢
         simp [hmc0, hmw, hcs.2])
    by_cases h31 : ((mc_new &&& 31) == 31) = true
    · have ht : bitAt (mc_new &&& 31) u = true := by rw [beq_iff_eq.mp h31]; fin_cases u <;> decide
      rw [bitAt_and31] at ht
      exact Bool.false_ne_true (hbit_mc.symm.trans ht)
    · change bitAt (covMask (if ((mc_new &&& 31) == 31) = true then .cutOnly 31 else _)) u = true at h
      rw [if_neg h31, bitAt_covMask_many, bitAt_and31, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hmc_t | hpos
      · exact Bool.false_ne_true (hbit_mc.symm.trans hmc_t)
      · rcases hu5 with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hcs hpos
           simp [hmc0, hmw, hcs.2] at hpos)

theorem bitAt_covMask_merge (cs1 cs2 : CovSummary) (u : Fin 5)
    (h : bitAt (covMask (covMerge cs1 cs2)) u = true) :
    bitAt (covMask cs1) u = true ∨ bitAt (covMask cs2) u = true := by
  by_contra hnot
  push Not at hnot
  have h1 : bitAt (covMask cs1) u = false := Bool.eq_false_iff.mpr hnot.1
  have h2 : bitAt (covMask cs2) u = false := Bool.eq_false_iff.mpr hnot.2
  have hb0 : bitAt 0 u = false := by fin_cases u <;> decide
  have hcut : ∀ mc cs, bitAt (covMask (.cutOnly mc)) u = false → bitAt (covMask cs) u = false →
      bitAt (covMask (covAddMask cs mc 0)) u = true → False := by
    intro mc cs hmc hcs ha
    have hmc' : bitAt mc u = false := by simpa [covMask, bitAt_and31] using hmc
    rcases bitAt_covMask_addMask cs mc 0 u ha with x | x | x
    · rw [hcs] at x; exact Bool.false_ne_true x
    · rw [hmc'] at x; exact Bool.false_ne_true x
    · rw [hb0] at x; exact Bool.false_ne_true x
  have hone : ∀ mc m cs, bitAt (covMask (.one mc m)) u = false → bitAt (covMask cs) u = false →
      bitAt (covMask (covAddMask cs mc m)) u = true → False := by
    intro mc m cs hm hcs ha
    have hm' : bitAt mc u = false ∧ bitAt m u = false := by
      simpa [covMask, bitAt_and31, bitAt_or_nat, Bool.or_eq_false_iff] using hm
    rcases bitAt_covMask_addMask cs mc m u ha with x | x | x
    · rw [hcs] at x; exact Bool.false_ne_true x
    · rw [hm'.1] at x; exact Bool.false_ne_true x
    · rw [hm'.2] at x; exact Bool.false_ne_true x
  have htwo : ∀ mc m1 m2 cs, bitAt (covMask (.two mc m1 m2)) u = false →
      bitAt (covMask cs) u = false →
      bitAt (covMask (covAddMask (covAddMask cs mc m1) 0 m2)) u = true → False := by
    intro mc m1 m2 cs hm hcs ha
    have hm' : bitAt mc u = false ∧ bitAt m1 u = false ∧ bitAt m2 u = false := by
      simp only [covMask, bitAt_and31, bitAt_or_nat, Bool.or_eq_false_iff] at hm
      exact ⟨hm.1.1, hm.1.2, hm.2⟩
    rcases bitAt_covMask_addMask _ 0 m2 u ha with x | x | x
    · rcases bitAt_covMask_addMask cs mc m1 u x with y | y | y
      · rw [hcs] at y; exact Bool.false_ne_true y
      · rw [hm'.1] at y; exact Bool.false_ne_true y
      · rw [hm'.2.1] at y; exact Bool.false_ne_true y
    · rw [hb0] at x; exact Bool.false_ne_true x
    · rw [hm'.2.2] at x; exact Bool.false_ne_true x
  cases cs1 with
  | cutOnly mc1 =>
    cases mc1 with
    | zero => simp [covMerge, h2] at h
    | succ mc1 =>
      cases cs2 with
      | cutOnly mc2 =>
        cases mc2 with
        | zero => simp [covMerge, h1] at h
        | succ mc2 => exact hcut _ _ h2 h1 h
      | one mc2 m2 => exact hcut _ _ h1 h2 h
      | two mc2 m2a m2b => exact hcut _ _ h1 h2 h
      | many mc2 b0 b1 b2 b3 b4 => exact hcut _ _ h1 h2 h
  | one mc1 m1 =>
    cases cs2 with
    | cutOnly mc2 =>
      cases mc2 with
      | zero => simp [covMerge, h1] at h
      | succ mc2 => exact hcut _ _ h2 h1 h
    | one mc2 m2 => exact hone _ _ _ h2 h1 h
    | two mc2 m2a m2b => exact hone _ _ _ h1 h2 h
    | many mc2 b0 b1 b2 b3 b4 => exact hone _ _ _ h1 h2 h
  | two mc1 m1a m1b =>
    cases cs2 with
    | cutOnly mc2 =>
      cases mc2 with
      | zero => simp [covMerge, h1] at h
      | succ mc2 => exact hcut _ _ h2 h1 h
    | one mc2 m2 => exact hone _ _ _ h2 h1 h
    | two mc2 m2a m2b => exact htwo _ _ _ _ h2 h1 h
    | many mc2 b0 b1 b2 b3 b4 => exact htwo _ _ _ _ h1 h2 h
  | many mc1 a0 a1 a2 a3 a4 =>
    cases cs2 with
    | cutOnly mc2 =>
      cases mc2 with
      | zero => simp [covMerge, h1] at h
      | succ mc2 => exact hcut _ _ h2 h1 h
    | one mc2 m2 => exact hone _ _ _ h2 h1 h
    | two mc2 m2a m2b => exact htwo _ _ _ _ h2 h1 h
    | many mc2 b0 b1 b2 b3 b4 =>
      rw [bitAt_covMask_many] at h1 h2
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Nat.le_zero] at h1 h2
      unfold covMerge at h
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      have hmc0 : bitAt ((mc1 ||| mc2) &&& 31) u = false := by
        rw [bitAt_and31, bitAt_or_nat, h1.1, h2.1]; rfl
      set mc_new := (((mc1 ||| mc2) &&& 31) |||
          (if 5 ≤ (if bitAt ((mc1 ||| mc2) &&& 31) 0 = true then 5 else a0 + b0) then 1 else 0) |||
          (if 5 ≤ (if bitAt ((mc1 ||| mc2) &&& 31) 1 = true then 5 else a1 + b1) then 2 else 0) |||
          (if 5 ≤ (if bitAt ((mc1 ||| mc2) &&& 31) 2 = true then 5 else a2 + b2) then 4 else 0) |||
          (if 5 ≤ (if bitAt ((mc1 ||| mc2) &&& 31) 3 = true then 5 else a3 + b3) then 8 else 0) |||
          (if 5 ≤ (if bitAt ((mc1 ||| mc2) &&& 31) 4 = true then 5 else a4 + b4) then 16 else 0))
      have hu5 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by fin_cases u <;> simp
      have hbit_mc : bitAt mc_new u = false := by
        simp only [mc_new, bitAt_or5_if, hmc0, Bool.false_or]
        rcases hu5 with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h1 h2 ⊢
           simp [hmc0, h1.2, h2.2])
      by_cases h31 : ((mc_new &&& 31) == 31) = true
      · have ht : bitAt (mc_new &&& 31) u = true := by rw [beq_iff_eq.mp h31]; fin_cases u <;> decide
        rw [bitAt_and31] at ht
        exact Bool.false_ne_true (hbit_mc.symm.trans ht)
      · change bitAt (covMask (if ((mc_new &&& 31) == 31) = true then .cutOnly 31 else _)) u = true at h
        rw [if_neg h31, bitAt_covMask_many, bitAt_and31, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with hmc_t | hpos
        · exact Bool.false_ne_true (hbit_mc.symm.trans hmc_t)
        · rcases hu5 with rfl | rfl | rfl | rfl | rfl <;>
            (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h1 h2 hpos
             simp [hmc0, h1.2, h2.2] at hpos)

/-- Zero-coverage filter soundness: if `covMask cs ≠ 31`, then `covEvalNat cs = 0`. -/
theorem covEvalNat_zero_of_mask_ne {cs : CovSummary} (h : covMask cs ≠ 31) :
    covEvalNat cs = 0 := by
  have hlt : covMask cs < 32 := by
    cases cs with
    | cutOnly mc => exact Nat.and_lt_two_pow mc (by decide : 31 < 2 ^ 5)
    | one mc m1 => exact Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)
    | two mc m1 m2 => exact Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)
    | many mc c0 c1 c2 c3 c4 =>
      change (((((mc &&& 31) ||| (if 0 < c0 then 1 else 0)) ||| (if 0 < c1 then 2 else 0)) |||
        (if 0 < c2 then 4 else 0)) ||| (if 0 < c3 then 8 else 0)) ||| (if 0 < c4 then 16 else 0) < 2 ^ 5
      have h0 : mc &&& 31 < 2 ^ 5 := Nat.and_lt_two_pow mc (by decide : 31 < 2 ^ 5)
      repeat apply Nat.or_lt_two_pow
      · exact h0
      · split_ifs <;> decide
      · split_ifs <;> decide
      · split_ifs <;> decide
      · split_ifs <;> decide
      · split_ifs <;> decide
  have hex : ∃ u : Fin 5, bitAt (covMask cs) u = false := by
    have hfin : ∀ n : Fin 32, n.val ≠ 31 → ∃ u : Fin 5, bitAt n.val u = false := by decide +kernel
    exact hfin ⟨covMask cs, hlt⟩ h
  obtain ⟨u, hu⟩ := hex
  cases cs with
  | cutOnly mc =>
    have hne : ((mc &&& 31) == 31) = false := by simp only [beq_eq_false_iff_ne]; exact h
    simp [covEvalNat, hne]
  | one mc m1 =>
    have h2 : (((mc ||| m1) &&& 31) == 31) = false := by simp only [beq_eq_false_iff_ne]; exact h
    have h1 : ((mc &&& 31) == 31) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hm
      have ht : bitAt (covMask (.one mc m1)) u = true := by
        simp only [covMask, bitAt_and31, bitAt_or_nat]
        have hmu : bitAt mc u = true := by
          have := congrArg (fun x => bitAt x u) hm
          rw [bitAt_and31] at this; rw [this]; fin_cases u <;> decide
        simp [hmu]
      exact Bool.false_ne_true (hu.symm.trans ht)
    simp [covEvalNat, h1, h2]
  | two mc m1 m2 =>
    have h2 : (((mc ||| m1 ||| m2) &&& 31) == 31) = false := by simp only [beq_eq_false_iff_ne]; exact h
    have h1 : ((mc &&& 31) == 31) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hm
      have ht : bitAt (covMask (.two mc m1 m2)) u = true := by
        simp only [covMask, bitAt_and31, bitAt_or_nat]
        have hmu : bitAt mc u = true := by
          have := congrArg (fun x => bitAt x u) hm
          rw [bitAt_and31] at this; rw [this]; fin_cases u <;> decide
        simp [hmu]
      exact Bool.false_ne_true (hu.symm.trans ht)
    simp [covEvalNat, h1, h2]
  | many mc c0 c1 c2 c3 c4 =>
    rw [bitAt_covMask_many, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Nat.le_zero] at hu
    simp only [covEvalNat, fnaLookup]
    rw [if_pos ⟨u, hu.1, hu.2⟩]

theorem covEvalNat_merge_zero_of_mask {cs1 cs2 : CovSummary}
    (h : ((covMask cs1 ||| covMask cs2) &&& 31) ≠ 31) :
    covEvalNat (covMerge cs1 cs2) = 0 := by
  apply covEvalNat_zero_of_mask_ne
  intro h31
  apply h
  have hfin : ∀ n : Fin 32, (∀ u : Fin 5, bitAt n.val u = true) → n.val = 31 := by decide +kernel
  refine hfin ⟨(covMask cs1 ||| covMask cs2) &&& 31, Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)⟩ ?_
  intro u
  rw [bitAt_and31, bitAt_or_nat]
  have hm : bitAt (covMask (covMerge cs1 cs2)) u = true := by
    rw [h31]; fin_cases u <;> decide
  rcases bitAt_covMask_merge cs1 cs2 u hm with h1 | h2
  · simp [h1]
  · simp [h2]

/-! ### 2. Exact Pure-`ℕ` 1-Donor Block Engine & Certified `q`-Independent PMF Tables (`D_PMF = 10^12`) -/

def D_STEP  : ℕ := 2000000000
def D_STEP4 : ℕ := D_STEP ^ 4
def D_STEP5 : ℕ := D_STEP ^ 5
def D_PMF   : ℕ := 1000000000000
def D_CONV  : ℕ := 10 ^ 24
def D_ROW   : ℕ := D_CONV * D_COV

def hLoFAR_n : ℕ := 427246
def hFAR_n   : ℕ := 468289
def hW2_n    : ℕ := 492611
def hW10_n   : ℕ := 980393
def hMAX_n   : ℕ := 1953125
def pwLo12_n : ℕ := 244140
def pwLo13_n : ℕ := 366210
def pwLo14_n : ℕ := 427246

def w1aLo_n : Fin 5 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => pwLo12_n | ⟨4, _⟩ => pwLo13_n
def w1aHi_n : Fin 5 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => hW10_n | ⟨2, _⟩ => hW2_n | ⟨3, _⟩ => hW2_n | ⟨4, _⟩ => hW2_n
def w1bLo_n : Fin 5 → ℕ := fun _ => 0
def w1bHi_n : Fin 5 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => hW10_n | ⟨3, _⟩ => hW10_n | ⟨4, _⟩ => hW10_n
def w2lLo_n : Fin 5 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => pwLo12_n | ⟨2, _⟩ => pwLo13_n | ⟨3, _⟩ => pwLo14_n | ⟨4, _⟩ => hLoFAR_n
def w2lHi_n : Fin 5 → ℕ
  | ⟨0, _⟩ => hW2_n | ⟨1, _⟩ => hW2_n | ⟨2, _⟩ => hW2_n | ⟨3, _⟩ => hW2_n | ⟨4, _⟩ => hFAR_n
def w2Lo_n : Fin 5 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => pwLo12_n | ⟨3, _⟩ => pwLo13_n | ⟨4, _⟩ => pwLo14_n
def w2Hi_n : Fin 5 → ℕ
  | ⟨0, _⟩ => hW10_n | ⟨1, _⟩ => hW2_n | ⟨2, _⟩ => hW2_n | ⟨3, _⟩ => hW2_n | ⟨4, _⟩ => hW2_n

/-- Zero-pruned exact pure-`ℕ` sandwich step PMF (exact denominator `D_STEP = 2 * 10^9`). -/
def sandwichPMFNat (u : Fin 5) (hl hh : ℕ) (stay : StepState) :
    List (StepState × Bool × Bool × ℕ) :=
  if hh == 0 then [(stay, false, false, D_STEP)]
  else
    let c20 := bktOf u
    let d := hh - hl
    let base := [(stay, false, false, D_STEP - 4 * hh)]
    let withDelta :=
      if d == 0 then base
      else (.ofR .ON_W, false, false, d) :: (.C2_W, false, false, d) ::
           (.C2_W, true, false, d) :: (.C4_IN, false, true, d) :: base
    if hl == 0 then withDelta
    else (.ofR .ON_0, false, false, hl) :: (c20, false, false, hl) ::
         (c20, true, false, hl) :: (.C4_0, false, true, hl) :: withDelta

/-- Zero-pruned exact pure-`ℕ` collapsed step PMF (exact denominator `D_STEP = 2 * 10^9`). -/
def collapsePMFNat (hh : ℕ) (stay : StepState) :
    List (StepState × Bool × Bool × ℕ) :=
  if hh == 0 then [(stay, false, false, D_STEP)]
  else
    [ (.ofR .ON_P, false, false, hh),
      (.ofR .MAX,  false, false, hh),
      (.ofR .MAX,  true,  false, hh),
      (.ofR .MAX,  false, true,  hh),
      (stay,       false, false, D_STEP - 4 * hh) ]

/-- Exact pure-`ℕ` 1-step PMF matching `MeanKernel.stepPMF` with denominator `D_STEP = 2 * 10^9`. -/
def stepPMFNat (u : Fin 5) (st : StepState) : List (StepState × Bool × Bool × ℕ) :=
  match st with
  | .ofR .ON_0  => [ (.ofR .ON_0, false, true, 1000000000), (bktOf u, true, false, 1000000000) ]
  | .ofR .ON_W  => [ (.ofR .ON_W, false, true, 1000000000 - hW10_n),
                     (.ofR .ON_P, false, true, hW10_n),
                     (.C2_W,      true,  false, 1000000000) ]
  | .ofR .ON_P  => [ (.ofR .ON_P, false, true, 1000000000), (.ofR .MAX, true, false, 1000000000) ]
  | .ofR .ADJ1  => [ (.ofR .ON_0, false, false, 500000000),
                     (.C2_0a,     true,  false, 500000000),
                     (.C4_0,      false, true,  500000000),
                     (.C2_0a,     false, false, 500000000) ]
  | .C2_0a | .C2_0b | .ofR .S1_a | .ofR .S1_b | .C4_0 | .ofR .C4_1 =>
      [ (st, false, false, D_STEP) ]
  | .ofR .FAR   => sandwichPMFNat u hLoFAR_n hFAR_n (.ofR .FAR)
  | .ofR .W2L   => sandwichPMFNat u (w2lLo_n u) (w2lHi_n u) (.ofR .W2L)
  | .ofR .W2    => sandwichPMFNat u (w2Lo_n u) (w2Hi_n u) (.ofR .W2)
  | .ofR .W1_a  => sandwichPMFNat u (w1aLo_n u) (w1aHi_n u) (.ofR .W1_a)
  | .ofR .W1_b  => sandwichPMFNat u (w1bLo_n u) (w1bHi_n u) (.ofR .W1_b)
  | .ofR .W1_W  => sandwichPMFNat u 0 hW10_n (.ofR .W1_W)
  | .ofR .S1_W  => sandwichPMFNat u 0 hW10_n (.ofR .S1_W)
  | .C2_W       => collapsePMFNat hW10_n .C2_W
  | .C4_IN      => collapsePMFNat hW10_n .C4_IN
  | .ofR .C4_1W => collapsePMFNat hW10_n (.ofR .C4_1W)
  | .ofR .C4_2  => collapsePMFNat hMAX_n (.ofR .C4_2)
  | .ofR .MAX   => collapsePMFNat hMAX_n (.ofR .MAX)

theorem sandwichEval_eq_nat (u : Fin 5) {hl hh : ℕ}
    (hle : hl ≤ hh) (hcap : 4 * hh ≤ D_STEP) (stay : StepState)
    (G : StepState → Bool → Bool → ℚ) :
    sandwichEval u ((hl : ℚ) / 10 ^ 9) ((hh : ℚ) / 10 ^ 9) stay G =
      ((sandwichPMFNat u hl hh stay).map fun e => (e.2.2.2 : ℚ) * G e.1 e.2.1 e.2.2.1).sum /
        (D_STEP : ℚ) := by
  unfold sandwichEval sandwichPMFNat
  have hsub1 : ((hh - hl : ℕ) : ℚ) = (hh : ℚ) - (hl : ℚ) := Nat.cast_sub hle
  have hsub2 : ((D_STEP - 4 * hh : ℕ) : ℚ) = (D_STEP : ℚ) - 4 * (hh : ℚ) := by
    rw [Nat.cast_sub hcap]; push_cast; rfl
  by_cases hh0 : hh = 0
  · subst hh0
    have hl0 : hl = 0 := by omega
    subst hl0; simp [D_STEP]
  · have hhf : (hh == 0) = false := beq_false_of_ne hh0
    simp only [hhf, Bool.false_eq_true, ↓reduceIte]
    by_cases hd0 : hh - hl = 0
    · have heq : hl = hh := by omega
      subst heq
      have hlf : (hl == 0) = false := beq_false_of_ne hh0
      simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte, hlf, Bool.false_eq_true,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsub2]
      norm_num [D_STEP]; ring
    · have hdf : (hh - hl == 0) = false := beq_false_of_ne hd0
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      by_cases hl0 : hl = 0
      · subst hl0
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hsub1, hsub2]
        norm_num [D_STEP]; ring
      · have hlf : (hl == 0) = false := beq_false_of_ne hl0
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hsub1, hsub2]
        norm_num [D_STEP]; ring

theorem collapseEval_eq_nat {hh : ℕ} (hcap : 4 * hh ≤ D_STEP) (stay : StepState)
    (G : StepState → Bool → Bool → ℚ) :
    collapseEval ((hh : ℚ) / 10 ^ 9) stay G =
      ((collapsePMFNat hh stay).map fun e => (e.2.2.2 : ℚ) * G e.1 e.2.1 e.2.2.1).sum /
        (D_STEP : ℚ) := by
  unfold collapseEval collapsePMFNat
  have hsub2 : ((D_STEP - 4 * hh : ℕ) : ℚ) = (D_STEP : ℚ) - 4 * (hh : ℚ) := by
    rw [Nat.cast_sub hcap]; push_cast; rfl
  split_ifs with h0
  · have hh0 : hh = 0 := beq_iff_eq.mp h0
    subst hh0; simp [D_STEP]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsub2]
    norm_num [D_STEP]; ring

theorem stepEval_eq_stepPMFNat (u : Fin 5) (st : StepState) (G : StepState → Bool → Bool → ℚ) :
    stepEval u st G =
      ((stepPMFNat u st).map fun e => (e.2.2.2 : ℚ) * G e.1 e.2.1 e.2.2.1).sum / (D_STEP : ℚ) := by
  cases st with
  | ofR r =>
    cases r with
    | ON_0 =>
      simp only [stepEval, stepPMFNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      norm_num [D_STEP]; ring
    | ON_W =>
      simp only [stepEval, stepPMFNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hW10, hW10_n]
      norm_num [D_STEP]; ring
    | ON_P =>
      simp only [stepEval, stepPMFNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      norm_num [D_STEP]; ring
    | ADJ1 =>
      simp only [stepEval, stepPMFNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      norm_num [D_STEP]; ring
    | S1_a | S1_b | C4_1 =>
      simp [stepEval, stepPMFNat, D_STEP]
    | FAR =>
      simpa only [stepEval, stepPMFNat, hLoFAR, hFAR, hLoFAR_n, hFAR_n, Nat.cast_ofNat] using
        sandwichEval_eq_nat u (hl := hLoFAR_n) (hh := hFAR_n) (by decide) (by decide) (.ofR .FAR) G
    | W2L =>
      have h1 : w2lLo u = (w2lLo_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w2lLo, w2lLo_n, pwLo12, pwLo13, pwLo14, hLoFAR,
          pwLo12_n, pwLo13_n, pwLo14_n, hLoFAR_n]
      have h2 : w2lHi u = (w2lHi_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w2lHi, w2lHi_n, hW2, hFAR, hW2_n, hFAR_n]
      have hle : w2lLo_n u ≤ w2lHi_n u := by fin_cases u <;> decide
      have hcap : 4 * w2lHi_n u ≤ D_STEP := by fin_cases u <;> decide
      simpa only [stepEval, stepPMFNat, h1, h2] using sandwichEval_eq_nat u hle hcap (.ofR .W2L) G
    | W2 =>
      have h1 : w2Lo u = (w2Lo_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w2Lo, w2Lo_n, pwLo12, pwLo13, pwLo14, pwLo12_n, pwLo13_n, pwLo14_n]
      have h2 : w2Hi u = (w2Hi_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w2Hi, w2Hi_n, hW10, hW2, hW10_n, hW2_n]
      have hle : w2Lo_n u ≤ w2Hi_n u := by fin_cases u <;> decide
      have hcap : 4 * w2Hi_n u ≤ D_STEP := by fin_cases u <;> decide
      simpa only [stepEval, stepPMFNat, h1, h2] using sandwichEval_eq_nat u hle hcap (.ofR .W2) G
    | W1_a =>
      have h1 : w1aLo u = (w1aLo_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w1aLo, w1aLo_n, pwLo12, pwLo13, pwLo12_n, pwLo13_n]
      have h2 : w1aHi u = (w1aHi_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w1aHi, w1aHi_n, hW10, hW2, hW10_n, hW2_n]
      have hle : w1aLo_n u ≤ w1aHi_n u := by fin_cases u <;> decide
      have hcap : 4 * w1aHi_n u ≤ D_STEP := by fin_cases u <;> decide
      simpa only [stepEval, stepPMFNat, h1, h2] using sandwichEval_eq_nat u hle hcap (.ofR .W1_a) G
    | W1_b =>
      have h1 : w1bLo u = (w1bLo_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w1bLo, w1bLo_n]
      have h2 : w1bHi u = (w1bHi_n u : ℚ) / 10 ^ 9 := by
        fin_cases u <;> norm_num [w1bHi, w1bHi_n, hW10, hW10_n]
      have hle : w1bLo_n u ≤ w1bHi_n u := by fin_cases u <;> decide
      have hcap : 4 * w1bHi_n u ≤ D_STEP := by fin_cases u <;> decide
      simpa only [stepEval, stepPMFNat, h1, h2] using sandwichEval_eq_nat u hle hcap (.ofR .W1_b) G
    | W1_W =>
      have h0 : (0 : ℚ) = ((0 : ℕ) : ℚ) / 10 ^ 9 := by norm_num
      simpa only [stepEval, stepPMFNat, hW10, hW10_n, Nat.cast_ofNat, h0] using
        sandwichEval_eq_nat u (hl := 0) (hh := hW10_n) (by decide) (by decide) (.ofR .W1_W) G
    | S1_W =>
      have h0 : (0 : ℚ) = ((0 : ℕ) : ℚ) / 10 ^ 9 := by norm_num
      simpa only [stepEval, stepPMFNat, hW10, hW10_n, Nat.cast_ofNat, h0] using
        sandwichEval_eq_nat u (hl := 0) (hh := hW10_n) (by decide) (by decide) (.ofR .S1_W) G
    | C4_1W =>
      simpa only [stepEval, stepPMFNat, hW10, hW10_n, Nat.cast_ofNat] using
        collapseEval_eq_nat (hh := hW10_n) (by decide) (.ofR .C4_1W) G
    | C4_2 =>
      simpa only [stepEval, stepPMFNat, hMAX, hMAX_n, Nat.cast_ofNat] using
        collapseEval_eq_nat (hh := hMAX_n) (by decide) (.ofR .C4_2) G
    | MAX =>
      simpa only [stepEval, stepPMFNat, hMAX, hMAX_n, Nat.cast_ofNat] using
        collapseEval_eq_nat (hh := hMAX_n) (by decide) (.ofR .MAX) G
  | C2_0a | C2_0b | C4_0 => simp [stepEval, stepPMFNat, D_STEP]
  | C2_W =>
    simpa only [stepEval, stepPMFNat, hW10, hW10_n, Nat.cast_ofNat] using
      collapseEval_eq_nat (hh := hW10_n) (by decide) .C2_W G
  | C4_IN =>
    simpa only [stepEval, stepPMFNat, hW10, hW10_n, Nat.cast_ofNat] using
      collapseEval_eq_nat (hh := hW10_n) (by decide) .C4_IN G

/-! #### Fast Plain-`ℕ` Multi-Step Block Engine (`blockExactNat`, `lastBlockExactNat`) -/

def stepStateCode : StepState → ℕ
  | .ofR r => r.toFin.val
  | .C2_0a => 17 | .C2_0b => 18 | .C2_W => 19 | .C4_0 => 20 | .C4_IN => 21

theorem stepStateCode_lt (st : StepState) : stepStateCode st < 22 := by
  cases st with
  | ofR r => have := r.toFin.isLt; simp only [stepStateCode]; omega
  | C2_0a | C2_0b | C2_W | C4_0 | C4_IN => decide

theorem stepStateCode_inj {s1 s2 : StepState} (h : stepStateCode s1 = stepStateCode s2) :
    s1 = s2 := by
  cases s1 with
  | ofR r1 =>
    cases s2 with
    | ofR r2 =>
      simp only [stepStateCode] at h
      exact congrArg StepState.ofR (RState.equivFin.injective (Fin.ext h))
    | C2_0a | C2_0b | C2_W | C4_0 | C4_IN =>
      have := r1.toFin.isLt; simp only [stepStateCode] at h; omega
  | C2_0a | C2_0b | C2_W | C4_0 | C4_IN =>
    cases s2 with
    | ofR r2 => have := r2.toFin.isLt; simp only [stepStateCode] at h; omega
    | C2_0a | C2_0b | C2_W | C4_0 | C4_IN =>
      simp only [stepStateCode] at h; first | rfl | omega

def IsStepNat (x : StepState × ℕ × ℕ) : Prop := x.2.1 < 32 ∧ x.2.2 < 32

def keyStepNat (x : StepState × ℕ × ℕ) : ℕ :=
  (stepStateCode x.1 * 32 + x.2.1) * 32 + x.2.2

theorem keyStepNat_lt {x : StepState × ℕ × ℕ} (h : IsStepNat x) : keyStepNat x < 4 ^ 8 := by
  have h1 := stepStateCode_lt x.1
  unfold keyStepNat IsStepNat at *; omega

theorem keyStepNat_inj {a b : StepState × ℕ × ℕ} (ha : IsStepNat a) (hb : IsStepNat b)
    (h : keyStepNat a = keyStepNat b) : a = b := by
  unfold keyStepNat IsStepNat at *
  have hst : stepStateCode a.1 = stepStateCode b.1 := by omega
  have hmc : a.2.1 = b.2.1 := by omega
  have hmw : a.2.2 = b.2.2 := by omega
  exact Prod.ext (stepStateCode_inj hst) (Prod.ext hmc hmw)

def IsBlockNat (x : RState × ℕ × ℕ) : Prop := x.2.1 < 32 ∧ x.2.2 < 32

def keyBlockNat (x : RState × ℕ × ℕ) : ℕ :=
  (x.1.toFin.val * 32 + x.2.1) * 32 + x.2.2

theorem keyBlockNat_lt {x : RState × ℕ × ℕ} (h : IsBlockNat x) : keyBlockNat x < 4 ^ 8 := by
  have h1 := x.1.toFin.isLt; unfold keyBlockNat IsBlockNat at *; omega

theorem keyBlockNat_inj {a b : RState × ℕ × ℕ} (ha : IsBlockNat a) (hb : IsBlockNat b)
    (h : keyBlockNat a = keyBlockNat b) : a = b := by
  unfold keyBlockNat IsBlockNat at *
  have hr : a.1.toFin.val = b.1.toFin.val := by omega
  have hmc : a.2.1 = b.2.1 := by omega
  have hmw : a.2.2 = b.2.2 := by omega
  exact Prod.ext (RState.equivFin.injective (Fin.ext hr)) (Prod.ext hmc hmw)

def IsMaskNat (m : ℕ × ℕ) : Prop := m.1 < 32 ∧ m.2 < 32

def keyMaskNat (m : ℕ × ℕ) : ℕ := m.1 * 32 + m.2

theorem keyMaskNat_lt {m : ℕ × ℕ} (h : IsMaskNat m) : keyMaskNat m < 4 ^ 5 := by
  unfold keyMaskNat IsMaskNat at *; omega

theorem keyMaskNat_inj {a b : ℕ × ℕ} (ha : IsMaskNat a) (hb : IsMaskNat b)
    (h : keyMaskNat a = keyMaskNat b) : a = b := by
  unfold keyMaskNat IsMaskNat at *
  exact Prod.ext (by omega) (by omega)

/-- Canonical 1-donor `CovSummary` predicate (`.cutOnly` or `.one` with masks `< 32`). -/
def IsCov1 : CovSummary → Prop
  | .cutOnly mc => mc < 32
  | .one mc m1 => mc < 32 ∧ m1 < 32
  | _ => False

def keyCov1 : CovSummary → ℕ
  | .cutOnly mc => mc
  | .one mc m1 => 32 + mc * 32 + m1
  | _ => 2000

theorem keyCov1_lt {cs : CovSummary} (h : IsCov1 cs) : keyCov1 cs < 1056 := by
  cases cs with
  | cutOnly mc => simp only [IsCov1] at h; simp only [keyCov1]; omega
  | one mc m1 => simp only [IsCov1] at h; simp only [keyCov1]; omega
  | two _ _ _ => exact False.elim h
  | many _ _ _ _ _ _ => exact False.elim h

theorem keyCov1_inj {a b : CovSummary} (ha : IsCov1 a) (hb : IsCov1 b)
    (h : keyCov1 a = keyCov1 b) : a = b := by
  cases a with
  | cutOnly mc1 =>
    cases b with
    | cutOnly mc2 => simp only [keyCov1] at h; rw [h]
    | one mc2 m2 => simp only [IsCov1] at ha; simp only [keyCov1] at h; omega
    | two _ _ _ => exact False.elim hb
    | many _ _ _ _ _ _ => exact False.elim hb
  | one mc1 m1 =>
    cases b with
    | cutOnly mc2 => simp only [IsCov1] at hb; simp only [keyCov1] at h; omega
    | one mc2 m2 =>
      simp only [IsCov1] at ha hb; simp only [keyCov1] at h
      exact congrArg₂ CovSummary.one (by omega) (by omega)
    | two _ _ _ => exact False.elim hb
    | many _ _ _ _ _ _ => exact False.elim hb
  | two _ _ _ => exact False.elim ha
  | many _ _ _ _ _ _ => exact False.elim ha

def keyRStateCov1 (x : RState × CovSummary) : ℕ :=
  x.1.toFin.val * 1056 + keyCov1 x.2

theorem keyRStateCov1_lt {x : RState × CovSummary} (h : IsCov1 x.2) :
    keyRStateCov1 x < 4 ^ 8 := by
  have h1 := x.1.toFin.isLt; have h2 := keyCov1_lt h; unfold keyRStateCov1; omega

theorem keyRStateCov1_inj {a b : RState × CovSummary} (ha : IsCov1 a.2) (hb : IsCov1 b.2)
    (h : keyRStateCov1 a = keyRStateCov1 b) : a = b := by
  unfold keyRStateCov1 at h
  have ha2 := keyCov1_lt ha; have hb2 := keyCov1_lt hb
  have hr : a.1.toFin.val = b.1.toFin.val := by omega
  have hc : keyCov1 a.2 = keyCov1 b.2 := by omega
  exact Prod.ext (RState.equivFin.injective (Fin.ext hr)) (keyCov1_inj ha hb hc)

theorem isCov1_oneCov (m : Fin 32 × Fin 32) : IsCov1 (oneCov m) := by
  unfold oneCov covAddMask
  dsimp only
  split_ifs with h1 h2
  · simp [IsCov1]
  · change ((0 ||| m.1.val) &&& 31) < 2 ^ 5
    exact Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)
  · refine ⟨?_, ?_⟩
    · change ((0 ||| m.1.val) &&& 31) < 2 ^ 5
      exact Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)
    · have hlt : 31 ^^^ ((0 ||| m.1.val) &&& 31) < 2 ^ 5 :=
        Nat.xor_lt_two_pow (by decide : 31 < 2 ^ 5) (Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5))
      exact Nat.and_lt_two_pow _ hlt

theorem isCov1_collapse (m : Fin 32 × Fin 32) :
    IsCov1 (.cutOnly (m.1.val ||| m.2.val)) := by
  change m.1.val ||| m.2.val < 2 ^ 5
  exact Nat.or_lt_two_pow m.1.isLt m.2.isLt

def nextU' (u : Fin 5) : Fin 5 := nextU u

def intraStepRawNat (u : Fin 5) (cur : List ((StepState × ℕ × ℕ) × ℕ)) :
    List ((StepState × ℕ × ℕ) × ℕ) :=
  cur.flatMap fun e =>
    (stepPMFNat u e.1.1).map fun s =>
      ((s.1, setBitFast e.1.2.1 u s.2.1, setBitFast e.1.2.2 u s.2.2.1), e.2 * s.2.2.2)

def intraStepQuad (u : Fin 5) (cur : List ((StepState × ℕ × ℕ) × ℕ)) :
    List ((StepState × ℕ × ℕ) × ℕ) :=
  let t := cur.foldl (fun acc e =>
    (stepPMFNat u e.1.1).foldl (fun acc2 s =>
      let mc' := setBitFast e.1.2.1 u s.2.1
      let mw' := setBitFast e.1.2.2 u s.2.2.1
      QuadTrie.insert 8 (keyStepNat (s.1, mc', mw')) (s.1, mc', mw') (e.2 * s.2.2.2) acc2) acc) .empty
  QuadTrie.toListAcc t []

theorem intraStepQuad_eq (u : Fin 5) (cur : List ((StepState × ℕ × ℕ) × ℕ)) :
    intraStepQuad u cur = trieAggNat 8 keyStepNat (intraStepRawNat u cur) := by
  unfold intraStepQuad trieAggNat QuadTrie.ofList intraStepRawNat
  have aux : ∀ (l : List ((StepState × ℕ × ℕ) × ℕ)) (init : QuadTrie (StepState × ℕ × ℕ)),
      l.foldl (fun acc e =>
        (stepPMFNat u e.1.1).foldl (fun acc2 s =>
          let mc' := setBitFast e.1.2.1 u s.2.1
          let mw' := setBitFast e.1.2.2 u s.2.2.1
          QuadTrie.insert 8 (keyStepNat (s.1, mc', mw')) (s.1, mc', mw') (e.2 * s.2.2.2) acc2) acc) init =
      (l.flatMap fun e =>
        (stepPMFNat u e.1.1).map fun s =>
          ((s.1, setBitFast e.1.2.1 u s.2.1, setBitFast e.1.2.2 u s.2.2.1), e.2 * s.2.2.2)).foldl
        (fun acc e => QuadTrie.insert 8 (keyStepNat e.1) e.1 e.2 acc) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.foldl_map]
      exact ih _
  exact congrArg (fun t => QuadTrie.toListAcc t []) (aux cur .empty)

theorem intraStepQuad_valid (u : Fin 5) {cur : List ((StepState × ℕ × ℕ) × ℕ)}
    (hcur : ∀ e ∈ cur, IsStepNat e.1) :
    ∀ e ∈ intraStepQuad u cur, IsStepNat e.1 := by
  rw [intraStepQuad_eq]
  have hraw : ∀ e ∈ intraStepRawNat u cur, IsStepNat e.1 := by
    intro e he
    unfold intraStepRawNat at he
    rw [List.mem_flatMap] at he
    obtain ⟨e0, he0, hm⟩ := he
    rw [List.mem_map] at hm
    obtain ⟨s, _, rfl⟩ := hm
    exact ⟨setBitFast_lt (hcur e0 he0).1 u s.2.1, setBitFast_lt (hcur e0 he0).2 u s.2.2.1⟩
  have hv := (QuadTrie.ofList_valid_and_sumF 8 IsStepNat keyStepNat
    (fun _ _ ha hb h => keyStepNat_inj ha hb h) (fun _ => 0) _ hraw
    (fun e he => keyStepNat_lt (hraw e he))).1
  intro e he
  rcases QuadTrie.lookup_of_mem_toListAcc 8 IsStepNat keyStepNat _ hv [] e he with hnil | ⟨hP, _⟩
  · exact absurd hnil List.not_mem_nil
  · exact hP

def intraPMFFromNat : (k : ℕ) → Fin 5 → List ((StepState × ℕ × ℕ) × ℕ) →
    List ((StepState × ℕ × ℕ) × ℕ)
  | 0, _, cur => cur
  | k + 1, u, cur => intraPMFFromNat k (nextU' u) (intraStepQuad u cur)

theorem intraPMFFromNat_valid :
    ∀ (k : ℕ) (u : Fin 5) (cur : List ((StepState × ℕ × ℕ) × ℕ)),
      (∀ e ∈ cur, IsStepNat e.1) →
      ∀ e ∈ intraPMFFromNat k u cur, IsStepNat e.1
  | 0, _, _, hcur => hcur
  | k + 1, u, cur, hcur =>
      intraPMFFromNat_valid k (nextU' u) (intraStepQuad u cur) (intraStepQuad_valid u hcur)

def accumMaskNat : {k : ℕ} → Fin 5 → ℕ × ℕ → (Fin k → Bool × Bool) → ℕ × ℕ
  | 0, _, m, _ => m
  | _ + 1, u, m, tr =>
      accumMaskNat (nextU' u) (setBitFast m.1 u (tr 0).1, setBitFast m.2 u (tr 0).2) (Fin.tail tr)

theorem accumMaskNat_eq :
    ∀ {k : ℕ} (u : Fin 5) (m : Fin 32 × Fin 32) (tr : Fin k → Bool × Bool),
      accumMaskNat u (m.1.val, m.2.val) tr =
        ((accumMask u m tr).1.val, (accumMask u m tr).2.val)
  | 0, _, _, _ => rfl
  | k + 1, u, m, tr => by
    unfold accumMaskNat accumMask
    have h1 := setBitFast_eq_setBit5 m.1 u (tr 0).1
    have h2 := setBitFast_eq_setBit5 m.2 u (tr 0).2
    rw [h1, h2]
    have hnu : nextU' u = nextU u := by
      unfold nextU' nextU; rfl
    rw [hnu]
    exact accumMaskNat_eq (nextU u) (setBit5 m.1 u (tr 0).1, setBit5 m.2 u (tr 0).2) (Fin.tail tr)

theorem intraPMFFromNat_sum :
    ∀ (k : ℕ) (u : Fin 5) (cur : List ((StepState × ℕ × ℕ) × ℕ)),
      (∀ e ∈ cur, IsStepNat e.1) →
      ∀ (F : StepState × ℕ × ℕ → ℚ),
        ((intraPMFFromNat k u cur).map fun e => (e.2 : ℚ) * F e.1).sum / ((D_STEP : ℚ) ^ k) =
          (cur.map fun e => (e.2 : ℚ) *
            intraEval k u e.1.1 (fun tr stF => F (stF, accumMaskNat u e.1.2 tr))).sum
  | 0, u, cur, _, F => by
    simp only [intraPMFFromNat, pow_zero, div_one, intraEval, accumMaskNat]
  | k + 1, u, cur, hcur, F => by
    unfold intraPMFFromNat
    have hpow : (D_STEP : ℚ) ^ (k + 1) = (D_STEP : ℚ) ^ k * (D_STEP : ℚ) := pow_succ _ k
    rw [hpow, ← div_div, intraPMFFromNat_sum k (nextU' u) (intraStepQuad u cur)
      (intraStepQuad_valid u hcur) F]
    have hraw : ∀ e ∈ intraStepRawNat u cur, IsStepNat e.1 := by
      intro e he
      unfold intraStepRawNat at he
      rw [List.mem_flatMap] at he
      obtain ⟨e0, he0, hm⟩ := he
      rw [List.mem_map] at hm
      obtain ⟨s, _, rfl⟩ := hm
      exact ⟨setBitFast_lt (hcur e0 he0).1 u s.2.1, setBitFast_lt (hcur e0 he0).2 u s.2.2.1⟩
    rw [intraStepQuad_eq,
      trieAggNat_sum 8 IsStepNat keyStepNat (fun _ _ ha hb h => keyStepNat_inj ha hb h)
        (intraStepRawNat u cur) hraw (fun e he => keyStepNat_lt (hraw e he))
        (fun e => intraEval k (nextU' u) e.1 (fun tr stF => F (stF, accumMaskNat (nextU' u) e.2 tr)))]
    have hflat : ∀ (l : List ((StepState × ℕ × ℕ) × ℕ)),
        ((intraStepRawNat u l).map fun e => (e.2 : ℚ) *
          intraEval k (nextU' u) e.1.1 (fun tr stF => F (stF, accumMaskNat (nextU' u) e.1.2 tr))).sum /
            (D_STEP : ℚ) =
        (l.map fun e => (e.2 : ℚ) *
          intraEval (k + 1) u e.1.1 (fun tr stF => F (stF, accumMaskNat u e.1.2 tr))).sum := by
      intro l
      induction l with
      | nil => simp [intraStepRawNat]
      | cons hd tl ih =>
        rcases hd with ⟨⟨st, mc, mw⟩, p⟩
        have hcons : intraStepRawNat u (((st, mc, mw), p) :: tl) =
            ((stepPMFNat u st).map fun s =>
              ((s.1, setBitFast mc u s.2.1, setBitFast mw u s.2.2.1), p * s.2.2.2)) ++
            intraStepRawNat u tl := rfl
        rw [hcons, List.map_append, List.sum_append, add_div, ih]
        simp only [List.map_cons, List.sum_cons]
        congr 1
        rw [List.map_map]
        have hstep :
            ((stepPMFNat u st).map fun s =>
              ((p * s.2.2.2 : ℕ) : ℚ) *
                intraEval k (nextU' u) s.1
                  (fun tr stF => F (stF, accumMaskNat (nextU' u) (setBitFast mc u s.2.1, setBitFast mw u s.2.2.1) tr))).sum /
              (D_STEP : ℚ) =
            (p : ℚ) * (((stepPMFNat u st).map fun s =>
              (s.2.2.2 : ℚ) *
                intraEval k (nextU' u) s.1
                  (fun tr stF => F (stF, accumMaskNat (nextU' u) (setBitFast mc u s.2.1, setBitFast mw u s.2.2.1) tr))).sum /
              (D_STEP : ℚ)) := by
          rw [← mul_div_assoc]
          congr 1
          clear ih
          generalize stepPMFNat u st = L
          induction L with
          | nil => simp
          | cons s sl ihl =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihl, Nat.cast_mul]
            ring
        change (((stepPMFNat u st).map fun s =>
              ((p * s.2.2.2 : ℕ) : ℚ) *
                intraEval k (nextU' u) s.1
                  (fun tr stF => F (stF, accumMaskNat (nextU' u) (setBitFast mc u s.2.1, setBitFast mw u s.2.2.1) tr))).sum /
              (D_STEP : ℚ)) = _
        rw [hstep, ← stepEval_eq_stepPMFNat u st (fun st' bmc bmw =>
          intraEval k (nextU' u) st'
            (fun tr stF => F (stF, accumMaskNat (nextU' u) (setBitFast mc u bmc, setBitFast mw u bmw) tr)))]
        congr 1
    exact hflat cur

def blockExactTrie (s : RState) : QuadTrie (RState × ℕ × ℕ) :=
  let raw := intraPMFFromNat 5 ⟨0, by decide⟩ [((.ofR s, 0, 0), 1)]
  QuadTrie.ofList 8 keyBlockNat (raw.map fun e => ((endState e.1.1, e.1.2), e.2))

def blockExactNat (s : RState) : List ((RState × ℕ × ℕ) × ℕ) :=
  QuadTrie.toListAcc (blockExactTrie s) []

def lastBlockExactTrie (s : RState) : QuadTrie (ℕ × ℕ) :=
  let raw := intraPMFFromNat 4 ⟨0, by decide⟩ [((.ofR s, 0, 0), 1)]
  QuadTrie.ofList 5 keyMaskNat (raw.map fun e => ((e.1.2.1, setBitFast e.1.2.2 ⟨4, by decide⟩ (isOn e.1.1)), e.2))

def lastBlockExactNat (s : RState) : List ((ℕ × ℕ) × ℕ) :=
  QuadTrie.toListAcc (lastBlockExactTrie s) []

theorem blockExactTrie_valid (s : RState) :
    QuadTrie.Valid 8 IsBlockNat keyBlockNat (blockExactTrie s) := by
  have h0 : ∀ e ∈ ([((StepState.ofR s, (0 : ℕ), (0 : ℕ)), 1)] : List ((StepState × ℕ × ℕ) × ℕ)),
      IsStepNat e.1 := by
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [IsStepNat]
  have hraw := intraPMFFromNat_valid 5 ⟨0, by decide⟩ _ h0
  have hmap : ∀ e ∈ ((intraPMFFromNat 5 ⟨0, by decide⟩ [((.ofR s, 0, 0), 1)]).map
      fun e => ((endState e.1.1, e.1.2), e.2)), IsBlockNat e.1 := by
    intro e he; rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he; exact hraw e0 he0
  exact (QuadTrie.ofList_valid_and_sumF 8 IsBlockNat keyBlockNat
    (fun _ _ ha hb h => keyBlockNat_inj ha hb h) (fun _ => 0) _ hmap
    (fun e he => keyBlockNat_lt (hmap e he))).1

theorem lastBlockExactTrie_valid (s : RState) :
    QuadTrie.Valid 5 IsMaskNat keyMaskNat (lastBlockExactTrie s) := by
  have h0 : ∀ e ∈ ([((StepState.ofR s, (0 : ℕ), (0 : ℕ)), 1)] : List ((StepState × ℕ × ℕ) × ℕ)),
      IsStepNat e.1 := by
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [IsStepNat]
  have hraw := intraPMFFromNat_valid 4 ⟨0, by decide⟩ _ h0
  have hmap : ∀ e ∈ ((intraPMFFromNat 4 ⟨0, by decide⟩ [((.ofR s, 0, 0), 1)]).map
      fun e => ((e.1.2.1, setBitFast e.1.2.2 ⟨4, by decide⟩ (isOn e.1.1)), e.2)), IsMaskNat e.1 := by
    intro e he; rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨(hraw e0 he0).1, setBitFast_lt (hraw e0 he0).2 ⟨4, by decide⟩ (isOn e0.1.1)⟩
  exact (QuadTrie.ofList_valid_and_sumF 5 IsMaskNat keyMaskNat
    (fun _ _ ha hb h => keyMaskNat_inj ha hb h) (fun _ => 0) _ hmap
    (fun e he => keyMaskNat_lt (hmap e he))).1

theorem sum_blockProb_eq_exactNat (s : RState) (F : RState × ℕ × ℕ → ℚ) :
    ∑ x : BlockOut, blockProb s x * F (x.1, x.2.1.val, x.2.2.val) =
      ((blockExactNat s).map fun e => (e.2 : ℚ) * F e.1).sum / (D_STEP5 : ℚ) := by
  rw [← blockEval_eq_sum_blockProb]
  unfold blockExactNat blockExactTrie D_STEP5
  have h0 : ∀ e ∈ ([((StepState.ofR s, (0 : ℕ), (0 : ℕ)), 1)] : List ((StepState × ℕ × ℕ) × ℕ)),
      IsStepNat e.1 := by
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [IsStepNat]
  have hraw := intraPMFFromNat_valid 5 ⟨0, by decide⟩ _ h0
  have hmap : ∀ e ∈ ((intraPMFFromNat 5 ⟨0, by decide⟩ [((.ofR s, 0, 0), 1)]).map
      fun e => ((endState e.1.1, e.1.2), e.2)), IsBlockNat e.1 := by
    intro e he; rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he; exact hraw e0 he0
  rw [QuadTrie.toListAcc_sum, List.map_nil, List.sum_nil, add_zero]
  rw [(QuadTrie.ofList_valid_and_sumF 8 IsBlockNat keyBlockNat
    (fun _ _ ha hb h => keyBlockNat_inj ha hb h) F _ hmap
    (fun e he => keyBlockNat_lt (hmap e he))).2]
  rw [List.map_map, Nat.cast_pow]
  have h1 := intraPMFFromNat_sum 5 ⟨0, by decide⟩ _ h0 (fun e => F (endState e.1, e.2))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one, one_mul,
    add_zero, Function.comp_def] at h1 ⊢
  rw [h1]
  unfold blockEval
  congr 1; funext tr stF
  have hacc := accumMaskNat_eq ⟨0, by decide⟩ (⟨0, by decide⟩, ⟨0, by decide⟩) tr
  have h5 : ∀ (b0 b1 b2 b3 b4 : Bool),
      setBit5 (setBit5 (setBit5 (setBit5 (setBit5 ⟨0, by decide⟩ ⟨0, by decide⟩ b0)
        ⟨1, by decide⟩ b1) ⟨2, by decide⟩ b2) ⟨3, by decide⟩ b3) ⟨4, by decide⟩ b4 =
      packBits5 ![b0, b1, b2, b3, b4] := by decide +kernel
  have hpack : accumMask ⟨0, by decide⟩ (⟨0, by decide⟩, ⟨0, by decide⟩) tr = packTrace5 tr := by
    have hmc : (fun u : Fin 5 => (tr u).1) = ![(tr 0).1, (tr 1).1, (tr 2).1, (tr 3).1, (tr 4).1] := by
      funext u; fin_cases u <;> rfl
    have hmw : (fun u : Fin 5 => (tr u).2) = ![(tr 0).2, (tr 1).2, (tr 2).2, (tr 3).2, (tr 4).2] := by
      funext u; fin_cases u <;> rfl
    apply Prod.ext
    · change setBit5 (setBit5 (setBit5 (setBit5 (setBit5 ⟨0, by decide⟩ ⟨0, by decide⟩ (tr 0).1)
          ⟨1, by decide⟩ (tr 1).1) ⟨2, by decide⟩ (tr 2).1) ⟨3, by decide⟩ (tr 3).1)
          ⟨4, by decide⟩ (tr 4).1 = packBits5 (fun u => (tr u).1)
      rw [hmc]; exact h5 _ _ _ _ _
    · change setBit5 (setBit5 (setBit5 (setBit5 (setBit5 ⟨0, by decide⟩ ⟨0, by decide⟩ (tr 0).2)
          ⟨1, by decide⟩ (tr 1).2) ⟨2, by decide⟩ (tr 2).2) ⟨3, by decide⟩ (tr 3).2)
          ⟨4, by decide⟩ (tr 4).2 = packBits5 (fun u => (tr u).2)
      rw [hmw]; exact h5 _ _ _ _ _
  change _ = F (endState stF, accumMaskNat ⟨0, by decide⟩ (0, 0) tr)
  rw [hacc, hpack]

theorem sum_lastBlockProb_eq_exactNat (s : RState) (F : ℕ × ℕ → ℚ) :
    ∑ x : Fin 32 × Fin 32, lastBlockProb s x * F (x.1.val, x.2.val) =
      ((lastBlockExactNat s).map fun e => (e.2 : ℚ) * F e.1).sum / (D_STEP4 : ℚ) := by
  rw [← lastBlockEval_eq_sum_lastBlockProb]
  unfold lastBlockExactNat lastBlockExactTrie D_STEP4
  have h0 : ∀ e ∈ ([((StepState.ofR s, (0 : ℕ), (0 : ℕ)), 1)] : List ((StepState × ℕ × ℕ) × ℕ)),
      IsStepNat e.1 := by
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [IsStepNat]
  have hraw := intraPMFFromNat_valid 4 ⟨0, by decide⟩ _ h0
  have hmap : ∀ e ∈ ((intraPMFFromNat 4 ⟨0, by decide⟩ [((.ofR s, 0, 0), 1)]).map
      fun e => ((e.1.2.1, setBitFast e.1.2.2 ⟨4, by decide⟩ (isOn e.1.1)), e.2)), IsMaskNat e.1 := by
    intro e he; rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨(hraw e0 he0).1, setBitFast_lt (hraw e0 he0).2 ⟨4, by decide⟩ (isOn e0.1.1)⟩
  rw [QuadTrie.toListAcc_sum, List.map_nil, List.sum_nil, add_zero]
  rw [(QuadTrie.ofList_valid_and_sumF 5 IsMaskNat keyMaskNat
    (fun _ _ ha hb h => keyMaskNat_inj ha hb h) F _ hmap
    (fun e he => keyMaskNat_lt (hmap e he))).2]
  rw [List.map_map, Nat.cast_pow]
  have h1 := intraPMFFromNat_sum 4 ⟨0, by decide⟩ _ h0
    (fun e => F (e.2.1, setBitFast e.2.2 ⟨4, by decide⟩ (isOn e.1)))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one, one_mul,
    add_zero, Function.comp_def] at h1 ⊢
  rw [h1]
  unfold lastBlockEval
  congr 1; funext tr stF
  have hacc := accumMaskNat_eq ⟨0, by decide⟩ (⟨0, by decide⟩, ⟨0, by decide⟩) tr
  have h4c : ∀ (b0 b1 b2 b3 : Bool),
      setBit5 (setBit5 (setBit5 (setBit5 ⟨0, by decide⟩ ⟨0, by decide⟩ b0)
        ⟨1, by decide⟩ b1) ⟨2, by decide⟩ b2) ⟨3, by decide⟩ b3 =
      packBits5 ![b0, b1, b2, b3, false] := by decide +kernel
  have h4w : ∀ (b0 b1 b2 b3 b4 : Bool),
      setBit5 (setBit5 (setBit5 (setBit5 (setBit5 ⟨0, by decide⟩ ⟨0, by decide⟩ b0)
        ⟨1, by decide⟩ b1) ⟨2, by decide⟩ b2) ⟨3, by decide⟩ b3) ⟨4, by decide⟩ b4 =
      packBits5 ![b0, b1, b2, b3, b4] := by decide +kernel
  have hpack :
      (let m := accumMask ⟨0, by decide⟩ (⟨0, by decide⟩, ⟨0, by decide⟩) tr
       (m.1, setBit5 m.2 ⟨4, by decide⟩ (isOn stF))) = packTraceLast tr (isOn stF) := by
    have hmc : (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).1 else false) =
        ![(tr 0).1, (tr 1).1, (tr 2).1, (tr 3).1, false] := by
      funext u; fin_cases u <;> rfl
    have hmw : (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).2 else isOn stF) =
        ![(tr 0).2, (tr 1).2, (tr 2).2, (tr 3).2, isOn stF] := by
      funext u; fin_cases u <;> rfl
    apply Prod.ext
    · change setBit5 (setBit5 (setBit5 (setBit5 ⟨0, by decide⟩ ⟨0, by decide⟩ (tr 0).1)
          ⟨1, by decide⟩ (tr 1).1) ⟨2, by decide⟩ (tr 2).1) ⟨3, by decide⟩ (tr 3).1 =
        packBits5 (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).1 else false)
      rw [hmc]; exact h4c _ _ _ _
    · change setBit5 (setBit5 (setBit5 (setBit5 (setBit5 ⟨0, by decide⟩ ⟨0, by decide⟩ (tr 0).2)
          ⟨1, by decide⟩ (tr 1).2) ⟨2, by decide⟩ (tr 2).2) ⟨3, by decide⟩ (tr 3).2)
          ⟨4, by decide⟩ (isOn stF) =
        packBits5 (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).2 else isOn stF)
      rw [hmw]; exact h4w _ _ _ _ _
  have hstep4 := setBitFast_eq_setBit5 (accumMask ⟨0, by decide⟩ (⟨0, by decide⟩, ⟨0, by decide⟩) tr).2
    ⟨4, by decide⟩ (isOn stF)
  change F ((packTraceLast tr (isOn stF)).1.val, (packTraceLast tr (isOn stF)).2.val) =
    F ((accumMaskNat ⟨0, by decide⟩ (0, 0) tr).1,
       setBitFast (accumMaskNat ⟨0, by decide⟩ (0, 0) tr).2 ⟨4, by decide⟩ (isOn stF))
  rw [hacc, hstep4, ← hpack]

/-! #### `q`-Independent Certified Integer-Ceiling 1-Donor Tables (`D_PMF = 10^12`) -/

def blockPMFNat : RState → List ((RState × CovSummary) × ℕ)
  | .ON_0 => [
    ((.S1_a, .cutOnly 1), 500000000000),
    ((.S1_b, .one 2 1), 250000000000),
    ((.S1_b, .one 4 3), 125000000000),
    ((.S1_b, .one 8 7), 62500000000),
    ((.S1_b, .one 16 15), 31250000000),
    ((.ON_0, .one 0 31), 31250000000)
  ]
  | .FAR => [
    ((.ON_0, .cutOnly 0), 212823826),
    ((.ON_W, .cutOnly 0), 20444728),
    ((.S1_a, .cutOnly 0), 213623000),
    ((.ON_P, .cutOnly 0), 140134),
    ((.FAR, .cutOnly 0), 995325873572),
    ((.S1_W, .cutOnly 0), 102014262),
    ((.S1_b, .cutOnly 0), 852493127),
    ((.C4_1, .one 0 16), 212823826),
    ((.ON_P, .cutOnly 16), 120397),
    ((.ON_0, .one 0 16), 106511670),
    ((.C4_1W, .one 0 16), 20444728),
    ((.ON_W, .one 0 16), 10221916),
    ((.S1_W, .cutOnly 16), 30676676),
    ((.S1_b, .cutOnly 16), 319335495),
    ((.S1_b, .one 16 8), 53305760),
    ((.C4_1, .one 0 8), 213023339),
    ((.S1_W, .one 16 8), 5115750),
    ((.ON_P, .cutOnly 8), 120321),
    ((.C4_1W, .one 0 8), 20423769),
    ((.S1_W, .cutOnly 8), 30645227),
    ((.S1_b, .cutOnly 8), 319634858),
    ((.ON_P, .cutOnly 24), 75410),
    ((.ON_0, .one 0 24), 53305760),
    ((.ON_W, .one 0 24), 5110734),
    ((.S1_b, .one 8 4), 53355732),
    ((.C4_1, .one 0 4), 213223039),
    ((.ON_P, .cutOnly 4), 120181),
    ((.S1_W, .one 8 4), 5110505),
    ((.C4_1W, .one 0 4), 20402831),
    ((.S1_W, .cutOnly 4), 30613810),
    ((.S1_b, .cutOnly 4), 319934501),
    ((.ON_P, .cutOnly 20), 75403),
    ((.S1_b, .one 16 12), 26677866),
    ((.S1_W, .one 16 12), 2557763),
    ((.ON_P, .cutOnly 12), 62749),
    ((.ON_P, .cutOnly 28), 20201),
    ((.ON_0, .one 0 28), 26677866),
    ((.ON_W, .one 0 28), 2555255),
    ((.S1_b, .one 4 2), 53405750),
    ((.C4_1, .one 0 2), 213422926),
    ((.S1_W, .one 4 2), 5105266),
    ((.ON_P, .cutOnly 2), 120065),
    ((.C4_1W, .one 0 2), 20381915),
    ((.S1_W, .cutOnly 2), 30582426),
    ((.S1_b, .cutOnly 2), 320234426),
    ((.ON_P, .cutOnly 18), 75326),
    ((.ON_P, .cutOnly 10), 62703),
    ((.ON_P, .cutOnly 26), 12698),
    ((.S1_b, .one 8 6), 26702875),
    ((.ON_P, .cutOnly 6), 62582),
    ((.S1_W, .one 8 6), 2555141),
    ((.ON_P, .cutOnly 22), 7695),
    ((.S1_b, .one 16 14), 13351438),
    ((.S1_W, .one 16 14), 1278826),
    ((.ON_P, .cutOnly 14), 12651),
    ((.ON_P, .cutOnly 30), 11321),
    ((.ON_0, .one 0 30), 13351438),
    ((.ON_W, .one 0 30), 1277572),
    ((.C4_1, .one 0 1), 213623000),
    ((.S1_a, .cutOnly 1), 213623000),
    ((.ON_P, .cutOnly 1), 99948),
    ((.C4_1W, .one 0 1), 20361020),
    ((.S1_W, .cutOnly 1), 20361020),
    ((.ON_P, .cutOnly 17), 60199),
    ((.ON_P, .cutOnly 9), 50111),
    ((.ON_P, .cutOnly 25), 10148),
    ((.ON_P, .cutOnly 5), 50014),
    ((.ON_P, .cutOnly 21), 147),
    ((.ON_P, .cutOnly 13), 5118),
    ((.ON_P, .cutOnly 29), 5040),
    ((.ON_P, .cutOnly 3), 39925),
    ((.ON_P, .cutOnly 19), 118),
    ((.ON_P, .cutOnly 11), 98),
    ((.ON_P, .cutOnly 27), 20),
    ((.ON_P, .cutOnly 7), 79),
    ((.ON_P, .cutOnly 23), 1),
    ((.ON_P, .cutOnly 15), 1),
    ((.ON_P, .cutOnly 31), 1)
  ]
  | .S1_a => [
    ((.W1_a, .cutOnly 0), 1000000000000)
  ]
  | .S1_b => [
    ((.W1_b, .cutOnly 0), 1000000000000)
  ]
  | .ON_W => [
    ((.ON_P, .one 1 16), 122307780),
    ((.MAX, .one 1 16), 244373874),
    ((.MAX, .one 1 8), 243898912),
    ((.MAX, .one 17 8), 61453138),
    ((.ON_P, .one 1 24), 61214255),
    ((.MAX, .one 9 4), 61333465),
    ((.MAX, .one 1 4), 243424412),
    ((.MAX, .one 17 12), 30637515),
    ((.ON_P, .one 1 28), 30637282),
    ((.MAX, .one 1 2), 242950372),
    ((.MAX, .one 18 1), 183699390),
    ((.MAX, .one 2 1), 608443325),
    ((.S1_W, .one 2 1), 248288632808),
    ((.MAX, .one 10 1), 183342586),
    ((.MAX, .one 6 1), 121950626),
    ((.ON_P, .cutOnly 1), 244373874),
    ((.ON_P, .one 2 1), 122425824),
    ((.S1_W, .cutOnly 1), 496089946976),
    ((.MAX, .cutOnly 1), 973218923),
    ((.MAX, .one 2 17), 122425824),
    ((.ON_P, .one 2 17), 61273567),
    ((.MAX, .cutOnly 17), 366681653),
    ((.MAX, .one 18 9), 30786759),
    ((.MAX, .one 2 9), 122188109),
    ((.ON_P, .cutOnly 9), 597324),
    ((.MAX, .cutOnly 9), 365968744),
    ((.ON_P, .cutOnly 25), 955766),
    ((.ON_P, .one 2 25), 30667084),
    ((.MAX, .one 2 5), 121950626),
    ((.ON_P, .cutOnly 5), 596162),
    ((.MAX, .cutOnly 5), 365256527),
    ((.ON_P, .cutOnly 21), 1790237),
    ((.ON_P, .cutOnly 13), 1014912),
    ((.ON_P, .cutOnly 29), 121779),
    ((.MAX, .one 20 3), 92029677),
    ((.MAX, .one 4 3), 365554664),
    ((.S1_W, .one 4 3), 124266265739),
    ((.MAX, .one 12 3), 61213848),
    ((.ON_P, .cutOnly 3), 475907),
    ((.MAX, .cutOnly 3), 242950372),
    ((.ON_P, .one 4 3), 61332821),
    ((.MAX, .one 4 19), 61332821),
    ((.ON_P, .cutOnly 19), 1429119),
    ((.ON_P, .one 4 19), 30696856),
    ((.MAX, .one 4 11), 61213848),
    ((.ON_P, .cutOnly 11), 1490879),
    ((.ON_P, .cutOnly 27), 720504),
    ((.MAX, .one 24 7), 30726600),
    ((.MAX, .one 8 7), 213652769),
    ((.ON_P, .cutOnly 7), 1191631),
    ((.S1_W, .one 8 7), 62194167434),
    ((.ON_P, .one 8 7), 30726600),
    ((.MAX, .one 8 23), 30726600),
    ((.ON_P, .cutOnly 23), 720156),
    ((.S1_W, .one 16 15), 31127630977),
    ((.ON_P, .cutOnly 15), 600014),
    ((.MAX, .one 16 15), 122369024),
    ((.ON_P, .cutOnly 31), 240759),
    ((.ON_W, .one 0 31), 31097113666),
    ((.ON_P, .one 0 31), 152886335)
  ]
  | .S1_W => [
    ((.W1_W, .cutOnly 0), 990234441506),
    ((.ON_W, .cutOnly 0), 486363112),
    ((.ON_P, .cutOnly 0), 956930),
    ((.S1_W, .cutOnly 0), 2431815557),
    ((.MAX, .cutOnly 0), 2386501),
    ((.ON_P, .cutOnly 16), 1555189),
    ((.C4_1W, .one 0 16), 486363112),
    ((.ON_W, .one 0 16), 243420438),
    ((.S1_W, .cutOnly 16), 730022431),
    ((.MAX, .cutOnly 16), 1316308),
    ((.S1_W, .one 16 8), 121949336),
    ((.ON_P, .cutOnly 8), 1554610),
    ((.C4_1W, .one 0 8), 486363112),
    ((.S1_W, .cutOnly 8), 730022431),
    ((.MAX, .cutOnly 8), 1314444),
    ((.ON_P, .cutOnly 24), 1797004),
    ((.ON_W, .one 0 24), 121829778),
    ((.ON_P, .cutOnly 4), 1553678),
    ((.S1_W, .one 8 4), 121949336),
    ((.C4_1W, .one 0 4), 486363112),
    ((.S1_W, .cutOnly 4), 730022431),
    ((.MAX, .cutOnly 4), 1313281),
    ((.ON_P, .cutOnly 20), 1797819),
    ((.S1_W, .one 16 12), 61034565),
    ((.ON_P, .cutOnly 12), 1496419),
    ((.ON_P, .cutOnly 28), 482103),
    ((.ON_W, .one 0 28), 60974727),
    ((.S1_W, .one 4 2), 121949336),
    ((.ON_P, .cutOnly 2), 1553212),
    ((.C4_1W, .one 0 2), 486363112),
    ((.S1_W, .cutOnly 2), 730022431),
    ((.MAX, .cutOnly 2), 1312816),
    ((.ON_P, .cutOnly 18), 1797816),
    ((.ON_P, .cutOnly 10), 1496535),
    ((.ON_P, .cutOnly 26), 303058),
    ((.ON_P, .cutOnly 6), 1493913),
    ((.S1_W, .one 8 6), 61034565),
    ((.ON_P, .cutOnly 22), 183787),
    ((.S1_W, .one 16 14), 30547260),
    ((.ON_P, .cutOnly 14), 302177),
    ((.ON_P, .cutOnly 30), 270421),
    ((.ON_W, .one 0 30), 30517312),
    ((.ON_P, .cutOnly 1), 2387439),
    ((.C4_1W, .one 0 1), 486363112),
    ((.S1_W, .cutOnly 1), 486363112),
    ((.ON_P, .cutOnly 17), 1437969),
    ((.ON_P, .cutOnly 9), 1196992),
    ((.ON_P, .cutOnly 25), 242399),
    ((.ON_P, .cutOnly 5), 1194663),
    ((.ON_P, .cutOnly 21), 3511),
    ((.ON_P, .cutOnly 13), 122252),
    ((.ON_P, .cutOnly 29), 120386),
    ((.ON_P, .cutOnly 3), 953681),
    ((.ON_P, .cutOnly 19), 2803),
    ((.ON_P, .cutOnly 11), 2337),
    ((.ON_P, .cutOnly 27), 474),
    ((.ON_P, .cutOnly 7), 1869),
    ((.ON_P, .cutOnly 23), 6),
    ((.ON_P, .cutOnly 15), 4),
    ((.ON_P, .cutOnly 31), 1)
  ]
  | .W1_a => [
    ((.ON_0, .cutOnly 0), 182386057),
    ((.ON_W, .cutOnly 0), 62952350),
    ((.ON_P, .cutOnly 0), 420923),
    ((.W2L, .cutOnly 0), 995092248752),
    ((.S1_W, .cutOnly 0), 918757330),
    ((.MAX, .cutOnly 0), 1018491),
    ((.S1_b, .cutOnly 0), 304096674),
    ((.C4_1, .one 0 16), 182386057),
    ((.ON_P, .cutOnly 16), 1263124),
    ((.ON_0, .one 0 16), 60855309),
    ((.C4_1W, .one 0 16), 62952350),
    ((.ON_W, .one 0 16), 61874151),
    ((.S1_W, .cutOnly 16), 124887221),
    ((.S1_b, .cutOnly 16), 243241366),
    ((.C4_1, .one 0 8), 121710617),
    ((.S1_W, .one 16 8), 61395387),
    ((.ON_P, .cutOnly 8), 1203002),
    ((.C4_1W, .one 0 8), 123626860),
    ((.S1_W, .cutOnly 8), 246297131),
    ((.S1_b, .cutOnly 8), 121710617),
    ((.ON_P, .cutOnly 24), 665866),
    ((.ON_W, .one 0 24), 61335195),
    ((.ON_P, .cutOnly 4), 1559567),
    ((.S1_W, .one 8 4), 122188922),
    ((.C4_1W, .one 0 4), 244859482),
    ((.S1_W, .cutOnly 4), 488997504),
    ((.ON_P, .cutOnly 20), 1084142),
    ((.S1_W, .one 16 12), 61154476),
    ((.ON_P, .cutOnly 12), 961765),
    ((.ON_P, .cutOnly 28), 421806),
    ((.ON_W, .one 0 28), 61094520),
    ((.ON_P, .cutOnly 2), 1914353),
    ((.C4_1W, .one 0 2), 487318639),
    ((.S1_W, .cutOnly 2), 487318639),
    ((.ON_P, .cutOnly 18), 1439390),
    ((.ON_P, .cutOnly 10), 1198173),
    ((.ON_P, .cutOnly 26), 242638),
    ((.ON_P, .cutOnly 6), 956483),
    ((.ON_P, .cutOnly 22), 2811),
    ((.ON_P, .cutOnly 14), 1874),
    ((.ON_P, .cutOnly 30), 4)
  ]
  | .W1_b => [
    ((.ON_W, .cutOnly 0), 488276044),
    ((.W2, .cutOnly 0), 994129168507),
    ((.ON_P, .cutOnly 0), 1199110),
    ((.S1_W, .cutOnly 0), 1464828132),
    ((.ON_P, .cutOnly 16), 1439870),
    ((.C4_1W, .one 0 16), 488276044),
    ((.ON_W, .one 0 16), 244377844),
    ((.S1_W, .cutOnly 16), 732893709),
    ((.S1_W, .one 16 8), 122428979),
    ((.ON_P, .cutOnly 8), 1679225),
    ((.C4_1W, .one 0 8), 488276044),
    ((.S1_W, .cutOnly 8), 732893709),
    ((.ON_P, .cutOnly 24), 1560839),
    ((.ON_W, .one 0 24), 122308951),
    ((.ON_P, .cutOnly 4), 1438933),
    ((.C4_1W, .one 0 4), 488276044),
    ((.S1_W, .cutOnly 4), 488276044),
    ((.ON_P, .cutOnly 20), 1440810),
    ((.ON_P, .cutOnly 12), 959294),
    ((.ON_P, .cutOnly 28), 1878)
  ]
  | .W1_W => [
    ((.ON_W, .cutOnly 0), 486363112),
    ((.W2, .cutOnly 0), 990234441506),
    ((.ON_P, .cutOnly 0), 956930),
    ((.S1_W, .cutOnly 0), 2431815557),
    ((.MAX, .cutOnly 0), 2386501),
    ((.ON_P, .cutOnly 16), 1555189),
    ((.C4_1W, .one 0 16), 486363112),
    ((.ON_W, .one 0 16), 243420438),
    ((.S1_W, .cutOnly 16), 730022431),
    ((.MAX, .cutOnly 16), 1316308),
    ((.S1_W, .one 16 8), 121949336),
    ((.ON_P, .cutOnly 8), 1554610),
    ((.C4_1W, .one 0 8), 486363112),
    ((.S1_W, .cutOnly 8), 730022431),
    ((.MAX, .cutOnly 8), 1314444),
    ((.ON_P, .cutOnly 24), 1797004),
    ((.ON_W, .one 0 24), 121829778),
    ((.ON_P, .cutOnly 4), 1553678),
    ((.S1_W, .one 8 4), 121949336),
    ((.C4_1W, .one 0 4), 486363112),
    ((.S1_W, .cutOnly 4), 730022431),
    ((.MAX, .cutOnly 4), 1313281),
    ((.ON_P, .cutOnly 20), 1797819),
    ((.S1_W, .one 16 12), 61034565),
    ((.ON_P, .cutOnly 12), 1496419),
    ((.ON_P, .cutOnly 28), 482103),
    ((.ON_W, .one 0 28), 60974727),
    ((.S1_W, .one 4 2), 121949336),
    ((.ON_P, .cutOnly 2), 1553212),
    ((.C4_1W, .one 0 2), 486363112),
    ((.S1_W, .cutOnly 2), 730022431),
    ((.MAX, .cutOnly 2), 1312816),
    ((.ON_P, .cutOnly 18), 1797816),
    ((.ON_P, .cutOnly 10), 1496535),
    ((.ON_P, .cutOnly 26), 303058),
    ((.ON_P, .cutOnly 6), 1493913),
    ((.S1_W, .one 8 6), 61034565),
    ((.ON_P, .cutOnly 22), 183787),
    ((.S1_W, .one 16 14), 30547260),
    ((.ON_P, .cutOnly 14), 302177),
    ((.ON_P, .cutOnly 30), 270421),
    ((.ON_W, .one 0 30), 30517312),
    ((.ON_P, .cutOnly 1), 2387439),
    ((.C4_1W, .one 0 1), 486363112),
    ((.S1_W, .cutOnly 1), 486363112),
    ((.ON_P, .cutOnly 17), 1437969),
    ((.ON_P, .cutOnly 9), 1196992),
    ((.ON_P, .cutOnly 25), 242399),
    ((.ON_P, .cutOnly 5), 1194663),
    ((.ON_P, .cutOnly 21), 3511),
    ((.ON_P, .cutOnly 13), 122252),
    ((.ON_P, .cutOnly 29), 120386),
    ((.ON_P, .cutOnly 3), 953681),
    ((.ON_P, .cutOnly 19), 2803),
    ((.ON_P, .cutOnly 11), 2337),
    ((.ON_P, .cutOnly 27), 474),
    ((.ON_P, .cutOnly 7), 1869),
    ((.ON_P, .cutOnly 23), 6),
    ((.ON_P, .cutOnly 15), 4),
    ((.ON_P, .cutOnly 31), 1)
  ]
  | .W2L => [
    ((.ON_0, .cutOnly 0), 212782380),
    ((.ON_W, .cutOnly 0), 20440747),
    ((.ON_P, .cutOnly 0), 966672),
    ((.FAR, .cutOnly 0), 995132039648),
    ((.S1_W, .cutOnly 0), 483555581),
    ((.S1_b, .cutOnly 0), 730468717),
    ((.C4_1, .one 0 16), 212782380),
    ((.ON_P, .cutOnly 16), 684102),
    ((.ON_0, .one 0 16), 106496112),
    ((.C4_1W, .one 0 16), 20440747),
    ((.ON_W, .one 0 16), 16277025),
    ((.S1_W, .cutOnly 16), 36733745),
    ((.S1_b, .cutOnly 16), 319278491),
    ((.S1_b, .one 16 8), 45686095),
    ((.C4_1, .one 0 8), 212992224),
    ((.S1_W, .one 16 8), 15753548),
    ((.ON_P, .cutOnly 8), 608938),
    ((.C4_1W, .one 0 8), 32522103),
    ((.S1_W, .cutOnly 8), 63998278),
    ((.S1_b, .cutOnly 8), 304364414),
    ((.ON_P, .cutOnly 24), 232914),
    ((.ON_0, .one 0 24), 45686095),
    ((.ON_W, .one 0 24), 15738103),
    ((.S1_b, .one 8 4), 30487434),
    ((.C4_1, .one 0 4), 182744380),
    ((.ON_P, .cutOnly 4), 697459),
    ((.S1_W, .one 8 4), 30937076),
    ((.C4_1W, .one 0 4), 62828914),
    ((.S1_W, .cutOnly 4), 124642344),
    ((.S1_b, .cutOnly 4), 243719247),
    ((.ON_P, .cutOnly 20), 277834),
    ((.S1_b, .one 16 12), 15243717),
    ((.S1_W, .one 16 12), 15483733),
    ((.ON_P, .cutOnly 12), 275860),
    ((.ON_P, .cutOnly 28), 137046),
    ((.ON_0, .one 0 28), 15243717),
    ((.ON_W, .one 0 28), 15468553),
    ((.C4_1, .one 0 2), 121949734),
    ((.S1_W, .one 4 2), 61275004),
    ((.ON_P, .cutOnly 2), 964764),
    ((.C4_1W, .one 0 2), 123384454),
    ((.S1_W, .cutOnly 2), 245814195),
    ((.S1_b, .cutOnly 2), 121949734),
    ((.ON_P, .cutOnly 18), 545954),
    ((.ON_P, .cutOnly 10), 454463),
    ((.ON_P, .cutOnly 26), 92032),
    ((.ON_P, .cutOnly 6), 513154),
    ((.S1_W, .one 8 6), 30667598),
    ((.ON_P, .cutOnly 22), 91648),
    ((.S1_W, .one 16 14), 15348862),
    ((.ON_P, .cutOnly 14), 151368),
    ((.ON_P, .cutOnly 30), 135876),
    ((.ON_W, .one 0 30), 15333814),
    ((.ON_P, .cutOnly 1), 1199600),
    ((.C4_1W, .one 0 1), 244379365),
    ((.S1_W, .cutOnly 1), 244379365),
    ((.ON_P, .cutOnly 17), 722526),
    ((.ON_P, .cutOnly 9), 601444),
    ((.ON_P, .cutOnly 25), 121797),
    ((.ON_P, .cutOnly 5), 600274),
    ((.ON_P, .cutOnly 21), 1764),
    ((.ON_P, .cutOnly 13), 61427),
    ((.ON_P, .cutOnly 29), 60490),
    ((.ON_P, .cutOnly 3), 479189),
    ((.ON_P, .cutOnly 19), 1408),
    ((.ON_P, .cutOnly 11), 1175),
    ((.ON_P, .cutOnly 27), 239),
    ((.ON_P, .cutOnly 7), 939),
    ((.ON_P, .cutOnly 23), 3),
    ((.ON_P, .cutOnly 15), 2),
    ((.ON_P, .cutOnly 31), 1)
  ]
  | .W2 => [
    ((.ON_0, .cutOnly 0), 212574592),
    ((.ON_W, .cutOnly 0), 32522103),
    ((.ON_P, .cutOnly 0), 451367),
    ((.FAR, .cutOnly 0), 994111861976),
    ((.S1_W, .cutOnly 0), 949477946),
    ((.MAX, .cutOnly 0), 1465879),
    ((.S1_b, .cutOnly 0), 516671266),
    ((.C4_1, .one 0 16), 212574592),
    ((.ON_P, .cutOnly 16), 1354515),
    ((.ON_0, .one 0 16), 91193029),
    ((.C4_1W, .one 0 16), 32522103),
    ((.ON_W, .one 0 16), 31445316),
    ((.S1_W, .cutOnly 16), 63998278),
    ((.S1_b, .cutOnly 16), 303767620),
    ((.S1_b, .one 16 8), 30427655),
    ((.C4_1, .one 0 8), 182386057),
    ((.S1_W, .one 16 8), 30937076),
    ((.ON_P, .cutOnly 8), 1204285),
    ((.C4_1W, .one 0 8), 62828914),
    ((.S1_W, .cutOnly 8), 124642344),
    ((.S1_b, .cutOnly 8), 243241366),
    ((.ON_P, .cutOnly 24), 457483),
    ((.ON_0, .one 0 24), 30427655),
    ((.ON_W, .one 0 24), 30906745),
    ((.C4_1, .one 0 4), 121710617),
    ((.ON_P, .cutOnly 4), 1381167),
    ((.S1_W, .one 8 4), 61275004),
    ((.C4_1W, .one 0 4), 123384454),
    ((.S1_W, .cutOnly 4), 245814195),
    ((.S1_b, .cutOnly 4), 121710617),
    ((.ON_P, .cutOnly 20), 547178),
    ((.S1_W, .one 16 12), 30667598),
    ((.ON_P, .cutOnly 12), 544594),
    ((.ON_P, .cutOnly 28), 271722),
    ((.ON_W, .one 0 28), 30637532),
    ((.S1_W, .one 4 2), 121949336),
    ((.ON_P, .cutOnly 2), 1915434),
    ((.C4_1W, .one 0 2), 244379365),
    ((.S1_W, .cutOnly 2), 488038685),
    ((.ON_P, .cutOnly 18), 1083071),
    ((.ON_P, .cutOnly 10), 901568),
    ((.ON_P, .cutOnly 26), 182574),
    ((.ON_P, .cutOnly 6), 1018960),
    ((.S1_W, .one 8 6), 61034565),
    ((.ON_P, .cutOnly 22), 182391),
    ((.S1_W, .one 16 14), 30547260),
    ((.ON_P, .cutOnly 14), 301247),
    ((.ON_P, .cutOnly 30), 270419),
    ((.ON_W, .one 0 30), 30517312),
    ((.ON_P, .cutOnly 1), 2387439),
    ((.C4_1W, .one 0 1), 486363112),
    ((.S1_W, .cutOnly 1), 486363112),
    ((.ON_P, .cutOnly 17), 1437969),
    ((.ON_P, .cutOnly 9), 1196992),
    ((.ON_P, .cutOnly 25), 242399),
    ((.ON_P, .cutOnly 5), 1194663),
    ((.ON_P, .cutOnly 21), 3511),
    ((.ON_P, .cutOnly 13), 122252),
    ((.ON_P, .cutOnly 29), 120386),
    ((.ON_P, .cutOnly 3), 953681),
    ((.ON_P, .cutOnly 19), 2803),
    ((.ON_P, .cutOnly 11), 2337),
    ((.ON_P, .cutOnly 27), 474),
    ((.ON_P, .cutOnly 7), 1869),
    ((.ON_P, .cutOnly 23), 6),
    ((.ON_P, .cutOnly 15), 4),
    ((.ON_P, .cutOnly 31), 1)
  ]
  | .C4_1 => [
    ((.C4_2, .cutOnly 0), 1000000000000)
  ]
  | .C4_2 => [
    ((.W2, .cutOnly 0), 980620743008),
    ((.ON_P, .cutOnly 0), 965168602),
    ((.MAX, .cutOnly 0), 4816399093),
    ((.MAX, .one 2 16), 1419365),
    ((.MAX, .one 4 16), 1419365),
    ((.MAX, .one 8 16), 1419365),
    ((.MAX, .one 0 16), 965168602),
    ((.MAX, .cutOnly 16), 1449170878),
    ((.ON_P, .one 0 16), 484002277),
    ((.MAX, .one 2 8), 1419365),
    ((.MAX, .one 4 8), 1419365),
    ((.ON_P, .cutOnly 8), 2364682),
    ((.MAX, .one 0 8), 965168602),
    ((.MAX, .one 16 8), 243657526),
    ((.MAX, .cutOnly 8), 1449170878),
    ((.ON_P, .cutOnly 24), 945317),
    ((.MAX, .cutOnly 24), 1419365),
    ((.ON_P, .one 0 24), 242712210),
    ((.MAX, .one 2 4), 1419365),
    ((.MAX, .one 8 4), 243657526),
    ((.ON_P, .cutOnly 4), 2364682),
    ((.MAX, .one 0 4), 965168602),
    ((.MAX, .one 16 4), 1419365),
    ((.MAX, .cutOnly 4), 1449170878),
    ((.ON_P, .cutOnly 20), 2131132),
    ((.MAX, .cutOnly 20), 2131132),
    ((.ON_P, .cutOnly 12), 1187670),
    ((.MAX, .one 16 12), 121713611),
    ((.MAX, .cutOnly 12), 1419365),
    ((.ON_P, .cutOnly 28), 483779),
    ((.ON_P, .one 0 28), 121712685),
    ((.MAX, .one 4 2), 243657526),
    ((.MAX, .one 8 2), 1419365),
    ((.ON_P, .cutOnly 2), 2364682),
    ((.MAX, .one 0 2), 965168602),
    ((.MAX, .one 16 2), 1419365),
    ((.MAX, .cutOnly 2), 1449170878),
    ((.ON_P, .cutOnly 18), 2131132),
    ((.MAX, .cutOnly 18), 2131132),
    ((.ON_P, .cutOnly 10), 951111),
    ((.MAX, .cutOnly 10), 2131132),
    ((.ON_P, .cutOnly 26), 1200886),
    ((.MAX, .one 8 6), 121713611),
    ((.ON_P, .cutOnly 6), 1187670),
    ((.MAX, .cutOnly 6), 1419365),
    ((.ON_P, .cutOnly 22), 727769),
    ((.ON_P, .cutOnly 14), 603463),
    ((.MAX, .one 16 14), 61035158),
    ((.ON_P, .cutOnly 30), 239368),
    ((.ON_P, .one 0 30), 61035157),
    ((.MAX, .one 4 1), 1419365),
    ((.MAX, .one 8 1), 1419365),
    ((.ON_P, .cutOnly 1), 1890634),
    ((.MAX, .one 0 1), 965168602),
    ((.MAX, .one 16 1), 1419365),
    ((.MAX, .cutOnly 1), 965168602),
    ((.ON_P, .cutOnly 17), 2838729),
    ((.MAX, .cutOnly 17), 1419365),
    ((.ON_P, .cutOnly 9), 1895266),
    ((.MAX, .cutOnly 9), 1419365),
    ((.ON_P, .cutOnly 25), 960145),
    ((.ON_P, .cutOnly 5), 1895266),
    ((.MAX, .cutOnly 5), 1419365),
    ((.ON_P, .cutOnly 21), 13910),
    ((.ON_P, .cutOnly 13), 485180),
    ((.ON_P, .cutOnly 29), 477787),
    ((.ON_P, .cutOnly 3), 3784972),
    ((.ON_P, .cutOnly 19), 11122),
    ((.ON_P, .cutOnly 11), 9274),
    ((.ON_P, .cutOnly 27), 1881),
    ((.ON_P, .cutOnly 7), 7415),
    ((.ON_P, .cutOnly 23), 22),
    ((.ON_P, .cutOnly 15), 15),
    ((.ON_P, .cutOnly 31), 1)
  ]
  | .MAX => [
    ((.ON_P, .cutOnly 0), 965168602),
    ((.MAX, .cutOnly 0), 985437142100),
    ((.MAX, .one 2 16), 1419365),
    ((.MAX, .one 4 16), 1419365),
    ((.MAX, .one 8 16), 1419365),
    ((.MAX, .one 0 16), 965168602),
    ((.MAX, .cutOnly 16), 1449170878),
    ((.ON_P, .one 0 16), 484002277),
    ((.MAX, .one 2 8), 1419365),
    ((.MAX, .one 4 8), 1419365),
    ((.ON_P, .cutOnly 8), 2364682),
    ((.MAX, .one 0 8), 965168602),
    ((.MAX, .one 16 8), 243657526),
    ((.MAX, .cutOnly 8), 1449170878),
    ((.ON_P, .cutOnly 24), 945317),
    ((.MAX, .cutOnly 24), 1419365),
    ((.ON_P, .one 0 24), 242712210),
    ((.MAX, .one 2 4), 1419365),
    ((.MAX, .one 8 4), 243657526),
    ((.ON_P, .cutOnly 4), 2364682),
    ((.MAX, .one 0 4), 965168602),
    ((.MAX, .one 16 4), 1419365),
    ((.MAX, .cutOnly 4), 1449170878),
    ((.ON_P, .cutOnly 20), 2131132),
    ((.MAX, .cutOnly 20), 2131132),
    ((.ON_P, .cutOnly 12), 1187670),
    ((.MAX, .one 16 12), 121713611),
    ((.MAX, .cutOnly 12), 1419365),
    ((.ON_P, .cutOnly 28), 483779),
    ((.ON_P, .one 0 28), 121712685),
    ((.MAX, .one 4 2), 243657526),
    ((.MAX, .one 8 2), 1419365),
    ((.ON_P, .cutOnly 2), 2364682),
    ((.MAX, .one 0 2), 965168602),
    ((.MAX, .one 16 2), 1419365),
    ((.MAX, .cutOnly 2), 1449170878),
    ((.ON_P, .cutOnly 18), 2131132),
    ((.MAX, .cutOnly 18), 2131132),
    ((.ON_P, .cutOnly 10), 951111),
    ((.MAX, .cutOnly 10), 2131132),
    ((.ON_P, .cutOnly 26), 1200886),
    ((.MAX, .one 8 6), 121713611),
    ((.ON_P, .cutOnly 6), 1187670),
    ((.MAX, .cutOnly 6), 1419365),
    ((.ON_P, .cutOnly 22), 727769),
    ((.ON_P, .cutOnly 14), 603463),
    ((.MAX, .one 16 14), 61035158),
    ((.ON_P, .cutOnly 30), 239368),
    ((.ON_P, .one 0 30), 61035157),
    ((.MAX, .one 4 1), 1419365),
    ((.MAX, .one 8 1), 1419365),
    ((.ON_P, .cutOnly 1), 1890634),
    ((.MAX, .one 0 1), 965168602),
    ((.MAX, .one 16 1), 1419365),
    ((.MAX, .cutOnly 1), 965168602),
    ((.ON_P, .cutOnly 17), 2838729),
    ((.MAX, .cutOnly 17), 1419365),
    ((.ON_P, .cutOnly 9), 1895266),
    ((.MAX, .cutOnly 9), 1419365),
    ((.ON_P, .cutOnly 25), 960145),
    ((.ON_P, .cutOnly 5), 1895266),
    ((.MAX, .cutOnly 5), 1419365),
    ((.ON_P, .cutOnly 21), 13910),
    ((.ON_P, .cutOnly 13), 485180),
    ((.ON_P, .cutOnly 29), 477787),
    ((.ON_P, .cutOnly 3), 3784972),
    ((.ON_P, .cutOnly 19), 11122),
    ((.ON_P, .cutOnly 11), 9274),
    ((.ON_P, .cutOnly 27), 1881),
    ((.ON_P, .cutOnly 7), 7415),
    ((.ON_P, .cutOnly 23), 22),
    ((.ON_P, .cutOnly 15), 15),
    ((.ON_P, .cutOnly 31), 1)
  ]
  | .ON_P => [
    ((.ON_P, .one 1 16), 242712210),
    ((.MAX, .one 1 16), 484002277),
    ((.MAX, .one 1 8), 484002277),
    ((.MAX, .one 17 8), 122186732),
    ((.ON_P, .one 1 24), 121712685),
    ((.MAX, .one 9 4), 122186732),
    ((.MAX, .one 1 4), 484002277),
    ((.MAX, .one 17 12), 61035621),
    ((.ON_P, .one 1 28), 61035157),
    ((.MAX, .one 1 2), 484002277),
    ((.MAX, .one 18 1), 364424894),
    ((.MAX, .one 2 1), 247809165391),
    ((.MAX, .one 10 1), 364424894),
    ((.MAX, .one 6 1), 242712210),
    ((.ON_P, .cutOnly 1), 484002277),
    ((.ON_P, .one 2 1), 242712210),
    ((.MAX, .cutOnly 1), 494166323952),
    ((.MAX, .one 2 17), 242712210),
    ((.ON_P, .one 2 17), 121712685),
    ((.MAX, .cutOnly 17), 726714486),
    ((.MAX, .one 18 9), 61272877),
    ((.MAX, .one 2 9), 242712210),
    ((.ON_P, .cutOnly 9), 1185815),
    ((.MAX, .cutOnly 9), 726714486),
    ((.ON_P, .cutOnly 25), 1897583),
    ((.ON_P, .one 2 25), 61035157),
    ((.MAX, .one 2 5), 242712210),
    ((.ON_P, .cutOnly 5), 1185815),
    ((.MAX, .cutOnly 5), 726714486),
    ((.ON_P, .cutOnly 21), 2492232),
    ((.MAX, .cutOnly 21), 1068697),
    ((.ON_P, .cutOnly 13), 2019115),
    ((.ON_P, .cutOnly 29), 242600),
    ((.MAX, .one 20 3), 182747841),
    ((.MAX, .one 4 3), 124268651009),
    ((.MAX, .one 12 3), 121712685),
    ((.ON_P, .cutOnly 3), 948095),
    ((.MAX, .cutOnly 3), 484002277),
    ((.ON_P, .one 4 3), 121712685),
    ((.MAX, .one 4 19), 121712685),
    ((.ON_P, .cutOnly 19), 2847070),
    ((.ON_P, .one 4 19), 61035157),
    ((.MAX, .one 4 11), 121712685),
    ((.ON_P, .cutOnly 11), 2968602),
    ((.ON_P, .cutOnly 27), 1433062),
    ((.MAX, .one 24 7), 61035157),
    ((.MAX, .one 8 7), 62316894532),
    ((.ON_P, .cutOnly 7), 2373487),
    ((.ON_P, .one 8 7), 61035157),
    ((.MAX, .one 8 23), 61035157),
    ((.ON_P, .cutOnly 23), 1433295),
    ((.ON_P, .cutOnly 15), 1193949),
    ((.MAX, .one 16 15), 31250000000),
    ((.ON_P, .cutOnly 31), 478708),
    ((.ON_P, .one 0 31), 31250000000)
  ]
  | .ADJ1 => [
    ((.S1_a, .cutOnly 0), 250000000000),
    ((.S1_b, .one 4 2), 62500000000),
    ((.S1_b, .cutOnly 2), 125000000000),
    ((.S1_b, .one 8 6), 31250000000),
    ((.S1_b, .one 16 14), 15625000000),
    ((.ON_0, .one 0 30), 15625000000),
    ((.C4_1, .one 0 1), 250000000000),
    ((.S1_a, .cutOnly 1), 250000000000)
  ]
  | .C4_1W => [
    ((.C4_2, .cutOnly 0), 990234441506),
    ((.ON_P, .cutOnly 0), 488263930),
    ((.MAX, .cutOnly 0), 2427098501),
    ((.MAX, .one 0 16), 488263930),
    ((.MAX, .cutOnly 16), 732637804),
    ((.ON_P, .one 0 16), 244373874),
    ((.ON_P, .cutOnly 8), 1193468),
    ((.MAX, .one 0 8), 487315869),
    ((.MAX, .one 16 8), 122785073),
    ((.MAX, .cutOnly 8), 731214781),
    ((.ON_P, .cutOnly 24), 1909643),
    ((.ON_P, .one 0 24), 122307780),
    ((.MAX, .one 8 4), 122546198),
    ((.ON_P, .cutOnly 4), 1191148),
    ((.MAX, .one 0 4), 486368729),
    ((.MAX, .cutOnly 4), 729793140),
    ((.ON_P, .cutOnly 20), 2503720),
    ((.MAX, .cutOnly 20), 1073225),
    ((.ON_P, .cutOnly 12), 2027823),
    ((.MAX, .one 16 12), 61214722),
    ((.ON_P, .cutOnly 28), 243319),
    ((.ON_P, .one 0 28), 61214255),
    ((.MAX, .one 4 2), 122307554),
    ((.ON_P, .cutOnly 2), 1188830),
    ((.MAX, .one 0 2), 485422508),
    ((.MAX, .cutOnly 2), 728372879),
    ((.ON_P, .cutOnly 18), 2498848),
    ((.MAX, .cutOnly 18), 1071136),
    ((.ON_P, .cutOnly 10), 1905599),
    ((.MAX, .cutOnly 10), 1071136),
    ((.ON_P, .cutOnly 26), 603739),
    ((.MAX, .one 8 6), 61095513),
    ((.ON_P, .cutOnly 6), 2023877),
    ((.ON_P, .cutOnly 22), 365323),
    ((.ON_P, .cutOnly 14), 302922),
    ((.MAX, .one 16 14), 30637282),
    ((.ON_P, .cutOnly 30), 120154),
    ((.ON_P, .one 0 30), 30637282),
    ((.ON_P, .cutOnly 1), 949025),
    ((.MAX, .one 0 1), 484477205),
    ((.MAX, .cutOnly 1), 484477205),
    ((.ON_P, .cutOnly 17), 2849864),
    ((.ON_P, .cutOnly 9), 2376282),
    ((.ON_P, .cutOnly 25), 481956),
    ((.ON_P, .cutOnly 5), 2376282),
    ((.ON_P, .cutOnly 21), 6983),
    ((.ON_P, .cutOnly 13), 243542),
    ((.ON_P, .cutOnly 29), 239831),
    ((.ON_P, .cutOnly 3), 1899909),
    ((.ON_P, .cutOnly 19), 5583),
    ((.ON_P, .cutOnly 11), 4655),
    ((.ON_P, .cutOnly 27), 945),
    ((.ON_P, .cutOnly 7), 3722),
    ((.ON_P, .cutOnly 23), 11),
    ((.ON_P, .cutOnly 15), 8),
    ((.ON_P, .cutOnly 31), 1)
  ]

def lastBlockPMFNat : RState → List (CovSummary × ℕ)
  | .ON_0 => [
    (.cutOnly 1, 500000000000),
    (.one 2 1, 250000000000),
    (.one 4 3, 125000000000),
    (.one 8 7, 62500000000),
    (.one 0 31, 62500000000)
  ]
  | .FAR => [
    (.cutOnly 0, 997194029999),
    (.one 0 16, 233517353),
    (.cutOnly 8, 350380461),
    (.one 0 8, 233517353),
    (.one 0 24, 116863109),
    (.cutOnly 4, 350648578),
    (.one 0 4, 233696035),
    (.one 8 4, 58493877),
    (.cutOnly 20, 25151),
    (.cutOnly 12, 40242),
    (.one 0 28, 58483817),
    (.cutOnly 2, 350917022),
    (.one 0 2, 233874935),
    (.one 4 2, 58538604),
    (.cutOnly 18, 25125),
    (.cutOnly 10, 62825),
    (.cutOnly 26, 12575),
    (.cutOnly 6, 40122),
    (.one 8 6, 29268073),
    (.cutOnly 22, 2567),
    (.cutOnly 14, 5124),
    (.one 0 30, 29268063),
    (.cutOnly 1, 234054054),
    (.one 0 1, 234054054),
    (.cutOnly 17, 20080),
    (.cutOnly 9, 50209),
    (.cutOnly 25, 10050),
    (.cutOnly 5, 50111),
    (.cutOnly 21, 50),
    (.cutOnly 13, 5128),
    (.cutOnly 29, 5030),
    (.cutOnly 3, 40003),
    (.cutOnly 19, 40),
    (.cutOnly 11, 99),
    (.cutOnly 27, 20),
    (.cutOnly 7, 79),
    (.cutOnly 23, 1),
    (.cutOnly 15, 1)
  ]
  | .S1_a => [
    (.cutOnly 0, 1000000000000)
  ]
  | .S1_b => [
    (.cutOnly 0, 1000000000000)
  ]
  | .ON_W => [
    (.one 1 16, 244615559),
    (.one 1 8, 244615559),
    (.one 1 24, 122428510),
    (.one 1 4, 244139664),
    (.one 9 4, 61513681),
    (.one 1 28, 61274563),
    (.one 1 2, 243664232),
    (.cutOnly 1, 497796287518),
    (.one 2 1, 249264353602),
    (.one 10 1, 183881300),
    (.one 6 1, 122308953),
    (.one 2 17, 122547134),
    (.cutOnly 9, 367044069),
    (.one 2 9, 122547134),
    (.one 2 25, 61334167),
    (.cutOnly 5, 366329759),
    (.one 2 5, 122308953),
    (.cutOnly 21, 597914),
    (.cutOnly 13, 956709),
    (.cutOnly 3, 243664232),
    (.one 4 3, 124815818866),
    (.one 12 3, 61393712),
    (.cutOnly 19, 477306),
    (.one 4 19, 61393712),
    (.cutOnly 11, 1193964),
    (.one 4 11, 61393712),
    (.cutOnly 27, 239354),
    (.cutOnly 7, 954611),
    (.one 8 7, 62500000000),
    (.cutOnly 23, 240522),
    (.cutOnly 15, 481044),
    (.one 0 31, 62500000000)
  ]
  | .S1_W => [
    (.cutOnly 0, 994130603685),
    (.one 0 16, 488037395),
    (.cutOnly 8, 732415356),
    (.one 0 8, 488037395),
    (.one 0 24, 244377961),
    (.cutOnly 4, 732414189),
    (.one 0 4, 488036462),
    (.one 8 4, 122608726),
    (.cutOnly 20, 599668),
    (.cutOnly 12, 959516),
    (.one 0 28, 122368906),
    (.cutOnly 2, 732413723),
    (.one 0 2, 488035996),
    (.one 4 2, 122608084),
    (.cutOnly 18, 599667),
    (.cutOnly 10, 1499463),
    (.cutOnly 26, 300130),
    (.cutOnly 6, 957648),
    (.one 8 6, 61274797),
    (.cutOnly 22, 61304),
    (.cutOnly 14, 122374),
    (.one 0 30, 61274563),
    (.cutOnly 1, 488035996),
    (.one 0 1, 488035996),
    (.cutOnly 17, 479639),
    (.cutOnly 9, 1199334),
    (.cutOnly 25, 240057),
    (.cutOnly 5, 1197000),
    (.cutOnly 21, 1173),
    (.cutOnly 13, 122492),
    (.cutOnly 29, 120147),
    (.cutOnly 3, 955547),
    (.cutOnly 19, 936),
    (.cutOnly 11, 2342),
    (.cutOnly 27, 470),
    (.cutOnly 7, 1872),
    (.cutOnly 23, 2),
    (.cutOnly 15, 4)
  ]
  | .W1_a => [
    (.cutOnly 0, 997053399234),
    (.one 0 16, 245940916),
    (.cutOnly 8, 368972336),
    (.one 0 8, 245940916),
    (.one 0 24, 123031421),
    (.cutOnly 4, 490438444),
    (.one 0 4, 245700633),
    (.one 8 4, 122669862),
    (.cutOnly 20, 361619),
    (.cutOnly 12, 602501),
    (.one 0 28, 122549125),
    (.cutOnly 2, 488755454),
    (.one 0 2, 488755454),
    (.cutOnly 18, 480113),
    (.cutOnly 10, 1200518),
    (.cutOnly 26, 240293),
    (.cutOnly 6, 958355),
    (.cutOnly 22, 939),
    (.cutOnly 14, 1878)
  ]
  | .W1_b => [
    (.cutOnly 0, 997060983634),
    (.one 0 16, 489475623),
    (.cutOnly 8, 734573873),
    (.one 0 8, 489475623),
    (.one 0 24, 245098250),
    (.cutOnly 4, 489475623),
    (.one 0 4, 489475623),
    (.cutOnly 20, 480586),
    (.cutOnly 12, 961171)
  ]
  | .W1_W => [
    (.cutOnly 0, 994130603685),
    (.one 0 16, 488037395),
    (.cutOnly 8, 732415356),
    (.one 0 8, 488037395),
    (.one 0 24, 244377961),
    (.cutOnly 4, 732414189),
    (.one 0 4, 488036462),
    (.one 8 4, 122608726),
    (.cutOnly 20, 599668),
    (.cutOnly 12, 959516),
    (.one 0 28, 122368906),
    (.cutOnly 2, 732413723),
    (.one 0 2, 488035996),
    (.one 4 2, 122608084),
    (.cutOnly 18, 599667),
    (.cutOnly 10, 1499463),
    (.cutOnly 26, 300130),
    (.cutOnly 6, 957648),
    (.one 8 6, 61274797),
    (.cutOnly 22, 61304),
    (.cutOnly 14, 122374),
    (.one 0 30, 61274563),
    (.cutOnly 1, 488035996),
    (.one 0 1, 488035996),
    (.cutOnly 17, 479639),
    (.cutOnly 9, 1199334),
    (.cutOnly 25, 240057),
    (.cutOnly 5, 1197000),
    (.cutOnly 21, 1173),
    (.cutOnly 13, 122492),
    (.cutOnly 29, 120147),
    (.cutOnly 3, 955547),
    (.cutOnly 19, 936),
    (.cutOnly 11, 2342),
    (.cutOnly 27, 470),
    (.cutOnly 7, 1872),
    (.cutOnly 23, 2),
    (.cutOnly 15, 4)
  ]
  | .W2L => [
    (.cutOnly 0, 997047155922),
    (.one 0 16, 245790421),
    (.cutOnly 8, 368791354),
    (.one 0 8, 245790421),
    (.one 0 24, 123000934),
    (.cutOnly 4, 368908927),
    (.one 0 4, 245908577),
    (.one 8 4, 61576990),
    (.cutOnly 20, 92673),
    (.cutOnly 12, 154249),
    (.one 0 28, 61545894),
    (.cutOnly 2, 368608721),
    (.one 0 2, 245818007),
    (.one 4 2, 61546513),
    (.cutOnly 18, 182105),
    (.cutOnly 10, 455352),
    (.cutOnly 26, 91143),
    (.cutOnly 6, 302722),
    (.one 8 6, 30788248),
    (.cutOnly 22, 30570),
    (.cutOnly 14, 61081),
    (.one 0 30, 30788188),
    (.cutOnly 1, 245219927),
    (.one 0 1, 245219927),
    (.cutOnly 17, 241001),
    (.cutOnly 9, 602621),
    (.cutOnly 25, 120620),
    (.cutOnly 5, 601448),
    (.cutOnly 21, 590),
    (.cutOnly 13, 61548),
    (.cutOnly 29, 60370),
    (.cutOnly 3, 480127),
    (.cutOnly 19, 471),
    (.cutOnly 11, 1177),
    (.cutOnly 27, 236),
    (.cutOnly 7, 941),
    (.cutOnly 23, 1),
    (.cutOnly 15, 2)
  ]
  | .W2 => [
    (.cutOnly 0, 996316121246),
    (.one 0 16, 245759330),
    (.cutOnly 8, 368729787),
    (.one 0 8, 245759330),
    (.one 0 24, 122970458),
    (.cutOnly 4, 368608014),
    (.one 0 4, 245757698),
    (.one 8 4, 61576783),
    (.cutOnly 20, 182514),
    (.cutOnly 12, 303954),
    (.one 0 28, 61515711),
    (.cutOnly 2, 489716509),
    (.one 0 2, 245338783),
    (.one 4 2, 122489113),
    (.cutOnly 18, 361262),
    (.cutOnly 10, 903333),
    (.cutOnly 26, 180810),
    (.cutOnly 6, 600736),
    (.one 8 6, 61274681),
    (.cutOnly 22, 60838),
    (.cutOnly 14, 121558),
    (.one 0 30, 61274563),
    (.cutOnly 1, 488035996),
    (.one 0 1, 488035996),
    (.cutOnly 17, 479639),
    (.cutOnly 9, 1199334),
    (.cutOnly 25, 240057),
    (.cutOnly 5, 1197000),
    (.cutOnly 21, 1173),
    (.cutOnly 13, 122492),
    (.cutOnly 29, 120147),
    (.cutOnly 3, 955547),
    (.cutOnly 19, 936),
    (.cutOnly 11, 2342),
    (.cutOnly 27, 470),
    (.cutOnly 7, 1872),
    (.cutOnly 23, 2),
    (.cutOnly 15, 4)
  ]
  | .C4_1 => [
    (.cutOnly 0, 1000000000000)
  ]
  | .C4_2 => [
    (.cutOnly 0, 988332647904),
    (.one 0 16, 968004553),
    (.one 4 16, 1423535),
    (.one 2 16, 1423535),
    (.cutOnly 8, 1453428971),
    (.one 0 8, 968004553),
    (.one 4 8, 1423535),
    (.one 2 8, 1423535),
    (.one 0 24, 485424419),
    (.cutOnly 4, 1453428971),
    (.one 0 4, 968004553),
    (.one 8 4, 244373464),
    (.one 2 4, 1423535),
    (.cutOnly 20, 948095),
    (.cutOnly 12, 2371630),
    (.one 0 28, 243425370),
    (.cutOnly 2, 1453428971),
    (.one 0 2, 968004553),
    (.one 8 2, 1423535),
    (.one 4 2, 244373464),
    (.cutOnly 18, 948095),
    (.cutOnly 10, 3085489),
    (.cutOnly 26, 1189299),
    (.cutOnly 6, 2371630),
    (.one 8 6, 122071242),
    (.cutOnly 22, 243065),
    (.cutOnly 14, 485200),
    (.one 0 30, 122070313),
    (.cutOnly 1, 968004553),
    (.one 0 1, 968004553),
    (.one 8 1, 1423535),
    (.one 4 1, 1423535),
    (.cutOnly 17, 1896190),
    (.cutOnly 9, 3319724),
    (.cutOnly 25, 950881),
    (.cutOnly 5, 3319724),
    (.cutOnly 21, 4646),
    (.cutOnly 13, 486129),
    (.cutOnly 29, 476838),
    (.cutOnly 3, 3792379),
    (.cutOnly 19, 3715),
    (.cutOnly 11, 9292),
    (.cutOnly 27, 1863),
    (.cutOnly 7, 7429),
    (.cutOnly 23, 8),
    (.cutOnly 15, 15)
  ]
  | .MAX => [
    (.cutOnly 0, 988332647904),
    (.one 0 16, 968004553),
    (.one 4 16, 1423535),
    (.one 2 16, 1423535),
    (.cutOnly 8, 1453428971),
    (.one 0 8, 968004553),
    (.one 4 8, 1423535),
    (.one 2 8, 1423535),
    (.one 0 24, 485424419),
    (.cutOnly 4, 1453428971),
    (.one 0 4, 968004553),
    (.one 8 4, 244373464),
    (.one 2 4, 1423535),
    (.cutOnly 20, 948095),
    (.cutOnly 12, 2371630),
    (.one 0 28, 243425370),
    (.cutOnly 2, 1453428971),
    (.one 0 2, 968004553),
    (.one 8 2, 1423535),
    (.one 4 2, 244373464),
    (.cutOnly 18, 948095),
    (.cutOnly 10, 3085489),
    (.cutOnly 26, 1189299),
    (.cutOnly 6, 2371630),
    (.one 8 6, 122071242),
    (.cutOnly 22, 243065),
    (.cutOnly 14, 485200),
    (.one 0 30, 122070313),
    (.cutOnly 1, 968004553),
    (.one 0 1, 968004553),
    (.one 8 1, 1423535),
    (.one 4 1, 1423535),
    (.cutOnly 17, 1896190),
    (.cutOnly 9, 3319724),
    (.cutOnly 25, 950881),
    (.cutOnly 5, 3319724),
    (.cutOnly 21, 4646),
    (.cutOnly 13, 486129),
    (.cutOnly 29, 476838),
    (.cutOnly 3, 3792379),
    (.cutOnly 19, 3715),
    (.cutOnly 11, 9292),
    (.cutOnly 27, 1863),
    (.cutOnly 7, 7429),
    (.cutOnly 23, 8),
    (.cutOnly 15, 15)
  ]
  | .ON_P => [
    (.one 1 16, 485424419),
    (.one 1 8, 485424419),
    (.one 1 24, 243425370),
    (.one 1 4, 485424419),
    (.one 9 4, 122545753),
    (.one 1 28, 122070313),
    (.one 1 2, 485424419),
    (.cutOnly 1, 495618330781),
    (.one 2 1, 248537302018),
    (.one 10 1, 365495682),
    (.one 6 1, 243425370),
    (.one 2 17, 243425370),
    (.cutOnly 9, 728849788),
    (.one 2 9, 243425370),
    (.one 2 25, 122070313),
    (.cutOnly 5, 728849788),
    (.one 2 5, 243425370),
    (.cutOnly 21, 1189299),
    (.cutOnly 13, 1903158),
    (.cutOnly 3, 485424419),
    (.one 4 3, 124633789063),
    (.one 12 3, 122070313),
    (.cutOnly 19, 950881),
    (.one 4 19, 122070313),
    (.cutOnly 11, 2378598),
    (.one 4 11, 122070313),
    (.cutOnly 27, 476838),
    (.cutOnly 7, 1901761),
    (.one 8 7, 62500000000),
    (.cutOnly 23, 478700),
    (.cutOnly 15, 957400),
    (.one 0 31, 62500000000)
  ]
  | .ADJ1 => [
    (.cutOnly 0, 250000000000),
    (.cutOnly 2, 125000000000),
    (.one 4 2, 62500000000),
    (.one 8 6, 31250000000),
    (.one 0 30, 31250000000),
    (.cutOnly 1, 250000000000),
    (.one 0 1, 250000000000)
  ]
  | .C4_1W => [
    (.cutOnly 0, 994126331795),
    (.one 0 16, 488747747),
    (.cutOnly 8, 733363306),
    (.one 0 8, 488747747),
    (.one 0 24, 244615559),
    (.cutOnly 4, 731937488),
    (.one 0 4, 487797824),
    (.one 8 4, 122906275),
    (.cutOnly 20, 1194648),
    (.cutOnly 12, 1911531),
    (.one 0 28, 122428510),
    (.cutOnly 2, 730513054),
    (.one 0 2, 486848823),
    (.one 4 2, 122666930),
    (.cutOnly 18, 1192324),
    (.cutOnly 10, 2982560),
    (.cutOnly 26, 597914),
    (.cutOnly 6, 1907811),
    (.one 8 6, 61275030),
    (.cutOnly 22, 122013),
    (.cutOnly 14, 243558),
    (.one 0 30, 61274563),
    (.cutOnly 1, 485900743),
    (.one 0 1, 485900743),
    (.cutOnly 17, 951814),
    (.cutOnly 9, 2380932),
    (.cutOnly 25, 477306),
    (.cutOnly 5, 2380932),
    (.cutOnly 21, 2332),
    (.cutOnly 13, 244018),
    (.cutOnly 29, 239354),
    (.cutOnly 3, 1903627),
    (.cutOnly 19, 1865),
    (.cutOnly 11, 4664),
    (.cutOnly 27, 935),
    (.cutOnly 7, 3729),
    (.cutOnly 23, 4),
    (.cutOnly 15, 8)
  ]

def onEndNat : RState → ℕ
  | .ON_0 => 31250000000
  | .FAR => 452527224
  | .S1_a => 0
  | .S1_b => 0
  | .ON_W => 32048824492
  | .S1_W => 948985000
  | .W1_a => 493147902
  | .W1_b => 857364460
  | .W1_W => 948985000
  | .W2L => 465050179
  | .W2 => 493363328
  | .C4_1 => 0
  | .C4_2 => 1888994125
  | .MAX => 1888994125
  | .ON_P => 32835008111
  | .ADJ1 => 15625000000
  | .C4_1W => 954023134

def offEndNat : RState → ℕ
  | .ON_0 => 968750000000
  | .FAR => 999547472777
  | .S1_a => 1000000000000
  | .S1_b => 1000000000000
  | .ON_W => 967951175509
  | .S1_W => 999051015001
  | .W1_a => 999506852099
  | .W1_b => 999142635541
  | .W1_W => 999051015001
  | .W2L => 999534949822
  | .W2 => 999506636673
  | .C4_1 => 1000000000000
  | .C4_2 => 998111005876
  | .MAX => 998111005876
  | .ON_P => 967164991890
  | .ADJ1 => 984375000000
  | .C4_1W => 999045976867

def stayProbNat : RState → ℕ
  | .ON_0 => 0
  | .FAR => 995325873572
  | .S1_a => 1000000000000
  | .S1_b => 1000000000000
  | .ON_W => 0
  | .S1_W => 990234441506
  | .W1_a => 995092248752
  | .W1_b => 994129168507
  | .W1_W => 990234441506
  | .W2L => 995132039648
  | .W2 => 994111861976
  | .C4_1 => 1000000000000
  | .C4_2 => 980620743008
  | .MAX => 985437142100
  | .ON_P => 0
  | .ADJ1 => 0
  | .C4_1W => 990234441506

def leaveOnNat : RState → ℕ
  | .ON_0 => 31250000000
  | .FAR => 452527224
  | .S1_a => 0
  | .S1_b => 0
  | .ON_W => 32048824492
  | .S1_W => 948985000
  | .W1_a => 493147902
  | .W1_b => 857364460
  | .W1_W => 948985000
  | .W2L => 465050179
  | .W2 => 493363328
  | .C4_1 => 0
  | .C4_2 => 1888994125
  | .MAX => 1888994125
  | .ON_P => 32835008111
  | .ADJ1 => 15625000000
  | .C4_1W => 954023134

def leaveOffNat : RState → ℕ
  | .ON_0 => 968750000000
  | .FAR => 4221599205
  | .S1_a => 0
  | .S1_b => 0
  | .ON_W => 967951175509
  | .S1_W => 8816573496
  | .W1_a => 4414603347
  | .W1_b => 5013467034
  | .W1_W => 8816573496
  | .W2L => 4402910174
  | .W2 => 5394774697
  | .C4_1 => 0
  | .C4_2 => 17490262868
  | .MAX => 12673863776
  | .ON_P => 967164991890
  | .ADJ1 => 984375000000
  | .C4_1W => 8811535362

def farLastStayNat : ℕ := 997194029999
def farLastLeaveMassNat : ℕ := 2805970002


/-- Natural ending state of a donor staying in `s` with zero hits across 5 steps. -/
def stayRState (s : RState) : RState := endState (.ofR s)

/-- Zero `(mc, mw)` mask pair `((0 : Fin 32), (0 : Fin 32))`. -/
def zeroMask5 : Fin 32 × Fin 32 := (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Stay `BlockOut` for a donor starting in `s`. -/
def stayOutOf (s : RState) : BlockOut := (stayRState s, zeroMask5)

/-- Certified integer-ceiling leave PMF for `s` (excluding `(stayRState s, .cutOnly 0)` when off-path). -/
def leavePMFNat (s : RState) : List ((RState × CovSummary) × ℕ) :=
  if isOnRState (stayRState s) then blockPMFNat s
  else (blockPMFNat s).filter fun e => e.1 != (stayRState s, .cutOnly 0)

def farLeavePMFNat : List ((RState × CovSummary) × ℕ) := leavePMFNat .FAR
def farLastLeavePMFNat : List (CovSummary × ℕ) :=
  (lastBlockPMFNat .FAR).filter fun e => e.1 != .cutOnly 0

def farStayNat      : ℕ := stayProbNat .FAR
def farLeaveOnNat   : ℕ := leaveOnNat .FAR
def farLeaveOffNat  : ℕ := leaveOffNat .FAR
def farLeaveMassNat : ℕ := leaveOnNat .FAR + leaveOffNat .FAR

/-! #### Exact Rational Probabilities & Soundness Predicates -/

def onEndProb (s : RState) : ℚ :=
  ∑ x : BlockOut, if isOnRState x.1 then blockProb s x else 0

def offEndProb (s : RState) : ℚ :=
  ∑ x : BlockOut, if isOnRState x.1 then 0 else blockProb s x

def stateStayProb (s : RState) : ℚ :=
  blockProb s (stayOutOf s)

def stateLeaveProb (s : RState) (x : BlockOut) : ℚ :=
  if x = stayOutOf s then 0 else blockProb s x

def stateLeaveOnProb (s : RState) : ℚ :=
  ∑ x : BlockOut, if isOnRState x.1 then stateLeaveProb s x else 0

def stateLeaveOffProb (s : RState) : ℚ :=
  ∑ x : BlockOut, if isOnRState x.1 then 0 else stateLeaveProb s x

def farLastStayProb : ℚ := lastBlockProb .FAR zeroMask5

def farLastLeaveProb (m : Fin 32 × Fin 32) : ℚ :=
  if m = zeroMask5 then 0 else lastBlockProb .FAR m

def farLastLeaveMass : ℚ := ∑ m : Fin 32 × Fin 32, farLastLeaveProb m

theorem onEndProb_nonneg (s : RState) : 0 ≤ onEndProb s :=
  Finset.sum_nonneg fun x _ => by split_ifs; exact blockProb_nonneg s x; exact le_rfl

theorem offEndProb_nonneg (s : RState) : 0 ≤ offEndProb s :=
  Finset.sum_nonneg fun x _ => by split_ifs; exact le_rfl; exact blockProb_nonneg s x

theorem stateStayProb_nonneg (s : RState) : 0 ≤ stateStayProb s :=
  blockProb_nonneg s _

theorem stateLeaveProb_nonneg (s : RState) (x : BlockOut) : 0 ≤ stateLeaveProb s x := by
  unfold stateLeaveProb; split_ifs; exact le_rfl; exact blockProb_nonneg s x

theorem stateLeaveOnProb_nonneg (s : RState) : 0 ≤ stateLeaveOnProb s :=
  Finset.sum_nonneg fun x _ => by split_ifs; exact stateLeaveProb_nonneg s x; exact le_rfl

theorem stateLeaveOffProb_nonneg (s : RState) : 0 ≤ stateLeaveOffProb s :=
  Finset.sum_nonneg fun x _ => by split_ifs; exact le_rfl; exact stateLeaveProb_nonneg s x

theorem farLastStayProb_nonneg : 0 ≤ farLastStayProb := lastBlockProb_nonneg .FAR _

theorem farLastLeaveProb_nonneg (m : Fin 32 × Fin 32) : 0 ≤ farLastLeaveProb m := by
  unfold farLastLeaveProb; split_ifs; exact le_rfl; exact lastBlockProb_nonneg .FAR m

theorem farLastLeaveMass_nonneg : 0 ≤ farLastLeaveMass :=
  Finset.sum_nonneg fun m _ => farLastLeaveProb_nonneg m

theorem farLastStay_add_leave : farLastStayProb + farLastLeaveMass = 1 := by
  unfold farLastStayProb farLastLeaveMass farLastLeaveProb
  have h1 : lastBlockProb .FAR zeroMask5 =
      ∑ m : Fin 32 × Fin 32, if m = zeroMask5 then lastBlockProb .FAR m else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ zeroMask5]; simp
  rw [h1, ← Finset.sum_add_distrib]
  have h2 : ∀ m : Fin 32 × Fin 32,
      (if m = zeroMask5 then lastBlockProb .FAR m else 0) +
      (if m = zeroMask5 then 0 else lastBlockProb .FAR m) = lastBlockProb .FAR m := fun m => by
    split_ifs <;> ring
  simp_rw [h2]
  have h1 := (lastBlockEval_eq_sum_lastBlockProb .FAR (fun _ => 1)).symm.trans (lastBlockEval_const_one .FAR)
  simpa only [mul_one] using h1

/-- Sound 1-donor regular-block integer-ceiling PMF certificate. -/
def SoundBlockPMF (D : ℕ) (s : RState) (t : List ((RState × CovSummary) × ℕ)) : Prop :=
  ∃ φ : BlockOut → RState × CovSummary,
    (∀ x : BlockOut, RStateLe x.1 (φ x).1) ∧
    (∀ x : BlockOut, SoundCov1 x.2 (φ x).2) ∧
    (∀ F : RState × CovSummary → ℚ, (∀ y, 0 ≤ F y) →
      ∑ x : BlockOut, blockProb s x * F (φ x) ≤
        ((t.map fun e => (e.2 : ℚ) * F e.1).sum) / (D : ℚ))

/-- Sound 1-donor leave-component integer-ceiling PMF certificate (`x ≠ stayOutOf s`). -/
def SoundLeavePMF (D : ℕ) (s : RState) (t : List ((RState × CovSummary) × ℕ)) : Prop :=
  ∃ φ : BlockOut → RState × CovSummary,
    (∀ x : BlockOut, RStateLe x.1 (φ x).1) ∧
    (∀ x : BlockOut, SoundCov1 x.2 (φ x).2) ∧
    (∀ F : RState × CovSummary → ℚ, (∀ y, 0 ≤ F y) →
      ∑ x : BlockOut, stateLeaveProb s x * F (φ x) ≤
        ((t.map fun e => (e.2 : ℚ) * F e.1).sum) / (D : ℚ))

/-- Sound 1-donor last-block integer-ceiling PMF certificate. -/
def SoundLastPMF (D : ℕ) (s : RState) (t : List (CovSummary × ℕ)) : Prop :=
  ∃ φ : Fin 32 × Fin 32 → CovSummary,
    (∀ m : Fin 32 × Fin 32, SoundCov1 m (φ m)) ∧
    (∀ F : CovSummary → ℚ, (∀ y, 0 ≤ F y) →
      ∑ m : Fin 32 × Fin 32, lastBlockProb s m * F (φ m) ≤
        ((t.map fun e => (e.2 : ℚ) * F e.1).sum) / (D : ℚ))

/-- Sound 1-donor `.FAR` last-block leave-component integer-ceiling PMF certificate. -/
def SoundFarLastLeavePMF (D : ℕ) (t : List (CovSummary × ℕ)) : Prop :=
  ∃ φ : Fin 32 × Fin 32 → CovSummary,
    (∀ m : Fin 32 × Fin 32, SoundCov1 m (φ m)) ∧
    (∀ F : CovSummary → ℚ, (∀ y, 0 ≤ F y) →
      ∑ m : Fin 32 × Fin 32, farLastLeaveProb m * F (φ m) ≤
        ((t.map fun e => (e.2 : ℚ) * F e.1).sum) / (D : ℚ))

/-! #### Bit-Free 1-Shot Per-State Table & Scalar Certifiers -/

def compressBlockKeyNat (s : RState) (x : RState × ℕ × ℕ) (p : ℕ) : RState × CovSummary :=
  if s == .ON_0 || D_STEP5 ≤ p * 1000000 then (x.1, oneCovFast x.2.1 x.2.2)
  else (.ON_P, .cutOnly (or5Fast x.2.1 x.2.2))

def compressLastKeyNat (s : RState) (m : ℕ × ℕ) (p : ℕ) : CovSummary :=
  if s == .ON_0 || D_STEP4 ≤ p * 1000000 then oneCovFast m.1 m.2
  else .cutOnly (or5Fast m.1 m.2)

def isCov1Bool : CovSummary → Bool
  | .cutOnly mc => decide (mc < 32)
  | .one mc m1 => decide (mc < 32 ∧ m1 < 32)
  | _ => false

theorem isCov1_of_bool {cs : CovSummary} (h : isCov1Bool cs = true) : IsCov1 cs := by
  cases cs with
  | cutOnly mc => unfold IsCov1; exact of_decide_eq_true h
  | one mc m1 => unfold IsCov1; exact of_decide_eq_true h
  | two _ _ _ => simp [isCov1Bool] at h
  | many _ _ _ _ _ _ => simp [isCov1Bool] at h

/-- Single-pass bit-free kernel certifier checking `blockPMFNat`, `leavePMFNat`, and all 5 scalars. -/
def certBlockState (s : RState) : Bool :=
  let raw := blockExactNat s
  let stOut : RState × ℕ × ℕ := (stayRState s, 0, 0)
  let tEx := QuadTrie.ofList 8 keyRStateCov1 (raw.map fun e => (compressBlockKeyNat s e.1 e.2, e.2))
  let tCeil := QuadTrie.ofList 8 keyRStateCov1 (blockPMFNat s)
  let rawLv := raw.filter fun e => e.1 != stOut
  let tLvEx := QuadTrie.ofList 8 keyRStateCov1 (rawLv.map fun e => (compressBlockKeyNat s e.1 e.2, e.2))
  let tLvCeil := QuadTrie.ofList 8 keyRStateCov1 (leavePMFNat s)
  let onSum := raw.foldl (fun acc e => if isOnRState e.1.1 then acc + e.2 else acc) 0
  let offSum := raw.foldl (fun acc e => if isOnRState e.1.1 then acc else acc + e.2) 0
  let stSum := raw.foldl (fun acc e => if e.1 == stOut then acc + e.2 else acc) 0
  let lvOnSum := raw.foldl (fun acc e =>
    if e.1 != stOut && isOnRState e.1.1 then acc + e.2 else acc) 0
  let lvOffSum := raw.foldl (fun acc e =>
    if e.1 != stOut && !isOnRState e.1.1 then acc + e.2 else acc) 0
  ((blockPMFNat s).all fun e => isCov1Bool e.1.2) &&
  ((leavePMFNat s).all fun e => isCov1Bool e.1.2) &&
  QuadTrie.leScaled D_STEP5 D_PMF tEx tCeil &&
  QuadTrie.leScaled D_STEP5 D_PMF tLvEx tLvCeil &&
  decide (onSum * D_PMF ≤ onEndNat s * D_STEP5) &&
  decide (offSum * D_PMF ≤ offEndNat s * D_STEP5) &&
  decide (stSum * D_PMF ≤ stayProbNat s * D_STEP5) &&
  decide (lvOnSum * D_PMF ≤ leaveOnNat s * D_STEP5) &&
  decide (lvOffSum * D_PMF ≤ leaveOffNat s * D_STEP5)

/-- Single-pass bit-free kernel certifier checking `lastBlockPMFNat` (and `.FAR` leave/scalars). -/
def certLastState (s : RState) : Bool :=
  let raw := lastBlockExactNat s
  let tEx := QuadTrie.ofList 6 keyCov1 (raw.map fun e => (compressLastKeyNat s e.1 e.2, e.2))
  let tCeil := QuadTrie.ofList 6 keyCov1 (lastBlockPMFNat s)
  let baseOk :=
    ((lastBlockPMFNat s).all fun e => isCov1Bool e.1) &&
    QuadTrie.leScaled D_STEP4 D_PMF tEx tCeil
  if s == .FAR then
    let rawLv := raw.filter fun e => e.1 != (0, 0)
    let tLvEx := QuadTrie.ofList 6 keyCov1 (rawLv.map fun e => (compressLastKeyNat s e.1 e.2, e.2))
    let tLvCeil := QuadTrie.ofList 6 keyCov1 farLastLeavePMFNat
    let stSum := raw.foldl (fun acc e => if e.1 == (0, 0) then acc + e.2 else acc) 0
    let lvSum := raw.foldl (fun acc e => if e.1 != (0, 0) then acc + e.2 else acc) 0
    baseOk &&
    (farLastLeavePMFNat.all fun e => isCov1Bool e.1) &&
    QuadTrie.leScaled D_STEP4 D_PMF tLvEx tLvCeil &&
    decide (stSum * D_PMF ≤ farLastStayNat * D_STEP4) &&
    decide (lvSum * D_PMF ≤ farLastLeaveMassNat * D_STEP4)
  else baseOk

theorem foldl_add_if_eq_sum {α : Type*} (p : α → Bool) (l : List (α × ℕ)) :
    ((l.foldl (fun acc e => if p e.1 then acc + e.2 else acc) 0 : ℕ) : ℚ) =
      (l.map fun e => (e.2 : ℚ) * (if p e.1 then 1 else 0)).sum := by
  have aux : ∀ (l' : List (α × ℕ)) (init : ℕ),
      ((l'.foldl (fun acc e => if p e.1 then acc + e.2 else acc) init : ℕ) : ℚ) =
        (init : ℚ) + (l'.map fun e => (e.2 : ℚ) * (if p e.1 then 1 else 0)).sum := by
    intro l'
    induction l' with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      cases hp : p hd.1 <;> simp [Nat.cast_add]; ring
  simpa using aux l 0

theorem list_filter_map_sum {α : Type*} (p : α → Bool) (l : List (α × ℕ)) (f : α × ℕ → ℚ) :
    ((l.filter fun e => p e.1).map f).sum =
      (l.map fun e => if p e.1 then f e else 0).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p hd.1 <;> simp [ih]

theorem certBlockState_sound (s : RState) (h : certBlockState s = true) :
    SoundBlockPMF D_PMF s (blockPMFNat s) ∧
    SoundLeavePMF D_PMF s (leavePMFNat s) ∧
    onEndProb s ≤ (onEndNat s : ℚ) / (D_PMF : ℚ) ∧
    offEndProb s ≤ (offEndNat s : ℚ) / (D_PMF : ℚ) ∧
    stateStayProb s ≤ (stayProbNat s : ℚ) / (D_PMF : ℚ) ∧
    stateLeaveOnProb s ≤ (leaveOnNat s : ℚ) / (D_PMF : ℚ) ∧
    stateLeaveOffProb s ≤ (leaveOffNat s : ℚ) / (D_PMF : ℚ) := by
  unfold certBlockState at h
  dsimp only at h
  repeat rw [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcovB, hcovLv⟩, hleB⟩, hleLv⟩, hon⟩, hoff⟩, hst⟩, hlvOn⟩, hlvOff⟩ := h
  rw [List.all_eq_true] at hcovB hcovLv
  rw [decide_eq_true_eq] at hon hoff hst hlvOn hlvOff
  have hD5 : 0 < D_STEP5 := by decide
  have hDP : 0 < D_PMF := by decide
  let φN : RState × ℕ × ℕ → RState × CovSummary := fun x =>
    compressBlockKeyNat s x (QuadTrie.lookup 8 (keyBlockNat x) (blockExactTrie s))
  let φ : BlockOut → RState × CovSummary := fun x => φN (x.1, x.2.1.val, x.2.2.val)
  have hφ_le : ∀ x : BlockOut, RStateLe x.1 (φ x).1 := fun x => by
    unfold φ φN compressBlockKeyNat
    split_ifs
    · exact .refl
    · exact rstateLe_onP x.1
  have hφ_cov : ∀ x : BlockOut, SoundCov1 x.2 (φ x).2 := fun x => by
    unfold φ φN compressBlockKeyNat
    split_ifs
    · exact Or.inl (oneCovFast_eq_oneCov x.2.1 x.2.2)
    · exact Or.inr (congrArg CovSummary.cutOnly (or5Fast_eq_lor x.2.1 x.2.2))
  have hvalid_raw := blockExactTrie_valid s
  have hraw_info : ∀ e ∈ blockExactNat s,
      IsBlockNat e.1 ∧ φN e.1 = compressBlockKeyNat s e.1 e.2 := by
    intro e he
    rcases QuadTrie.lookup_of_mem_toListAcc 8 IsBlockNat keyBlockNat (blockExactTrie s)
      hvalid_raw [] e he with hnil | ⟨hP, hlk⟩
    · exact absurd hnil List.not_mem_nil
    · exact ⟨hP, by simp only [φN, hlk]⟩
  have hcompress_cov1 : ∀ (x : RState × ℕ × ℕ) (p : ℕ), IsBlockNat x →
      IsCov1 (compressBlockKeyNat s x p).2 := by
    intro x p hx; unfold compressBlockKeyNat
    split_ifs
    · rw [oneCovFast_eq_oneCov ⟨x.2.1, hx.1⟩ ⟨x.2.2, hx.2⟩]
      exact isCov1_oneCov (⟨x.2.1, hx.1⟩, ⟨x.2.2, hx.2⟩)
    · rw [or5Fast_eq_lor ⟨x.2.1, hx.1⟩ ⟨x.2.2, hx.2⟩]
      exact isCov1_collapse (⟨x.2.1, hx.1⟩, ⟨x.2.2, hx.2⟩)
  have hSoundB : SoundBlockPMF D_PMF s (blockPMFNat s) := by
    refine ⟨φ, hφ_le, hφ_cov, fun F hF => ?_⟩
    rw [show (∑ x : BlockOut, blockProb s x * F (φ x)) =
        ∑ x : BlockOut, blockProb s x * F (φN (x.1, x.2.1.val, x.2.2.val)) from rfl]
    rw [sum_blockProb_eq_exactNat s (fun x => F (φN x))]
    have hmap : ((blockExactNat s).map fun e => (e.2 : ℚ) * F (φN e.1)).sum =
        (((blockExactNat s).map fun e => (compressBlockKeyNat s e.1 e.2, e.2)).map
          fun e => (e.2 : ℚ) * F e.1).sum := by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left fun e he => by
        change (e.2 : ℚ) * F (φN e.1) = (e.2 : ℚ) * F (compressBlockKeyNat s e.1 e.2)
        rw [(hraw_info e he).2])
    rw [hmap]
    have hEx := QuadTrie.ofList_valid_and_sumF 8 (fun x => IsCov1 x.2) keyRStateCov1
      (fun _ _ ha hb he => keyRStateCov1_inj ha hb he) F
      ((blockExactNat s).map fun e => (compressBlockKeyNat s e.1 e.2, e.2))
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact hcompress_cov1 e0.1 e0.2 (hraw_info e0 he0).1)
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact keyRStateCov1_lt (hcompress_cov1 e0.1 e0.2 (hraw_info e0 he0).1))
    have hCeil := QuadTrie.ofList_valid_and_sumF 8 (fun x => IsCov1 x.2) keyRStateCov1
      (fun _ _ ha hb he => keyRStateCov1_inj ha hb he) F (blockPMFNat s)
      (fun e he => isCov1_of_bool (hcovB e he))
      (fun e he => keyRStateCov1_lt (isCov1_of_bool (hcovB e he)))
    rw [← hEx.2, ← hCeil.2]
    exact QuadTrie.sumF_le_of_leScaled hD5 hDP F hF 8 (fun x => IsCov1 x.2) keyRStateCov1
      (fun _ _ ha hb he => keyRStateCov1_inj ha hb he) _ _ hEx.1 hCeil.1 hleB
  let stOutN : RState × ℕ × ℕ := (stayRState s, 0, 0)
  have hstOut_iff : ∀ x : BlockOut, ((x.1, x.2.1.val, x.2.2.val) = stOutN) ↔ x = stayOutOf s := by
    intro ⟨r, m1, m2⟩
    simp only [stOutN, stayOutOf, zeroMask5, Prod.mk.injEq, Fin.ext_iff]
  have hSoundLv : SoundLeavePMF D_PMF s (leavePMFNat s) := by
    refine ⟨φ, hφ_le, hφ_cov, fun F hF => ?_⟩
    have hrew : (∑ x : BlockOut, stateLeaveProb s x * F (φ x)) =
        ∑ x : BlockOut, blockProb s x *
          (if (x.1, x.2.1.val, x.2.2.val) != stOutN then F (φN (x.1, x.2.1.val, x.2.2.val)) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold stateLeaveProb
      by_cases hx : x = stayOutOf s
      · have hxN : (x.1, x.2.1.val, x.2.2.val) = stOutN := (hstOut_iff x).mpr hx
        rw [if_pos hx, hxN, bne_self_eq_false]; simp
      · have hxN : (x.1, x.2.1.val, x.2.2.val) ≠ stOutN := fun h => hx ((hstOut_iff x).mp h)
        have hb : ((x.1, x.2.1.val, x.2.2.val) != stOutN) = true := bne_iff_ne.mpr hxN
        rw [if_neg hx, hb]; rfl
    rw [hrew, sum_blockProb_eq_exactNat s (fun x => if x != stOutN then F (φN x) else 0)]
    have hfilt : ((blockExactNat s).map fun e =>
          (e.2 : ℚ) * (if e.1 != stOutN then F (φN e.1) else 0)).sum =
        ((((blockExactNat s).filter fun e => e.1 != (stayRState s, 0, 0)).map
          fun e => (compressBlockKeyNat s e.1 e.2, e.2)).map fun e => (e.2 : ℚ) * F e.1).sum := by
      rw [List.map_map, list_filter_map_sum (p := fun x => x != (stayRState s, 0, 0))]
      exact congrArg List.sum (List.map_congr_left fun e he => by
        change (e.2 : ℚ) * (if e.1 != (stayRState s, 0, 0) then F (φN e.1) else 0) =
          if e.1 != (stayRState s, 0, 0) then (e.2 : ℚ) * F (compressBlockKeyNat s e.1 e.2) else 0
        rw [(hraw_info e he).2]
        cases e.1 != (stayRState s, 0, 0) <;> simp)
    rw [hfilt]
    have hEx := QuadTrie.ofList_valid_and_sumF 8 (fun x => IsCov1 x.2) keyRStateCov1
      (fun _ _ ha hb he => keyRStateCov1_inj ha hb he) F
      (((blockExactNat s).filter fun e => e.1 != (stayRState s, 0, 0)).map
        fun e => (compressBlockKeyNat s e.1 e.2, e.2))
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact hcompress_cov1 e0.1 e0.2 (hraw_info e0 (List.mem_of_mem_filter he0)).1)
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact keyRStateCov1_lt (hcompress_cov1 e0.1 e0.2 (hraw_info e0 (List.mem_of_mem_filter he0)).1))
    have hCeil := QuadTrie.ofList_valid_and_sumF 8 (fun x => IsCov1 x.2) keyRStateCov1
      (fun _ _ ha hb he => keyRStateCov1_inj ha hb he) F (leavePMFNat s)
      (fun e he => isCov1_of_bool (hcovLv e he))
      (fun e he => keyRStateCov1_lt (isCov1_of_bool (hcovLv e he)))
    rw [← hEx.2, ← hCeil.2]
    exact QuadTrie.sumF_le_of_leScaled hD5 hDP F hF 8 (fun x => IsCov1 x.2) keyRStateCov1
      (fun _ _ ha hb he => keyRStateCov1_inj ha hb he) _ _ hEx.1 hCeil.1 hleLv
  have hscalar : ∀ (p : RState × ℕ × ℕ → Bool) (n : ℕ),
      ((blockExactNat s).foldl (fun acc e => if p e.1 then acc + e.2 else acc) 0) * D_PMF ≤
        n * D_STEP5 →
      (∑ x : BlockOut, if p (x.1, x.2.1.val, x.2.2.val) then blockProb s x else 0) ≤
        (n : ℚ) / (D_PMF : ℚ) := by
    intro p n hle
    have hsum : (∑ x : BlockOut, if p (x.1, x.2.1.val, x.2.2.val) then blockProb s x else 0) =
        ∑ x : BlockOut, blockProb s x * (if p (x.1, x.2.1.val, x.2.2.val) then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => by cases p (x.1, x.2.1.val, x.2.2.val) <;> simp
    rw [hsum, sum_blockProb_eq_exactNat s (fun x => if p x then 1 else 0),
      ← foldl_add_if_eq_sum p (blockExactNat s)]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hD5) (Nat.cast_pos.mpr hDP)]
    exact_mod_cast hle
  refine ⟨hSoundB, hSoundLv, ?_, ?_, ?_, ?_, ?_⟩
  · exact hscalar (fun x => isOnRState x.1) (onEndNat s) hon
  · have hrew : offEndProb s =
        ∑ x : BlockOut, if !isOnRState x.1 then blockProb s x else 0 := by
      unfold offEndProb
      refine Finset.sum_congr rfl fun x _ => by cases isOnRState x.1 <;> simp
    have hfold :
        (blockExactNat s).foldl (fun acc e => if !isOnRState e.1.1 then acc + e.2 else acc) 0 =
        (blockExactNat s).foldl (fun acc e => if isOnRState e.1.1 then acc else acc + e.2) 0 := by
      generalize blockExactNat s = L
      congr 1; funext acc e; cases isOnRState e.1.1 <;> rfl
    rw [hrew]; exact hscalar (fun x => !isOnRState x.1) (offEndNat s) (by rw [hfold]; exact hoff)
  · have hrew : stateStayProb s =
        ∑ x : BlockOut, if (x.1, x.2.1.val, x.2.2.val) == stOutN then blockProb s x else 0 := by
      unfold stateStayProb
      rw [Finset.sum_eq_single (stayOutOf s)]
      · have h1 := (hstOut_iff (stayOutOf s)).mpr rfl
        rw [h1, beq_self_eq_true]; simp
      · intro x _ hne
        have h1 : (x.1, x.2.1.val, x.2.2.val) ≠ stOutN := fun h => hne ((hstOut_iff x).mp h)
        have hb : ((x.1, x.2.1.val, x.2.2.val) == stOutN) = false := beq_false_of_ne h1
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hrew]; exact hscalar (fun x => x == stOutN) (stayProbNat s) hst
  · have hrew : stateLeaveOnProb s =
        ∑ x : BlockOut,
          if (x.1, x.2.1.val, x.2.2.val) != stOutN && isOnRState x.1 then blockProb s x else 0 := by
      unfold stateLeaveOnProb stateLeaveProb
      refine Finset.sum_congr rfl fun x _ => by
        by_cases hx : x = stayOutOf s
        · have hxN := (hstOut_iff x).mpr hx
          rw [if_pos hx, hxN, bne_self_eq_false]; simp
        · have hxN : (x.1, x.2.1.val, x.2.2.val) ≠ stOutN := fun h => hx ((hstOut_iff x).mp h)
          have hb : ((x.1, x.2.1.val, x.2.2.val) != stOutN) = true := bne_iff_ne.mpr hxN
          rw [if_neg hx, hb]; cases isOnRState x.1 <;> simp
    rw [hrew]
    exact hscalar (fun x => x != (stayRState s, 0, 0) && isOnRState x.1) (leaveOnNat s) hlvOn
  · have hrew : stateLeaveOffProb s =
        ∑ x : BlockOut,
          if (x.1, x.2.1.val, x.2.2.val) != stOutN && !isOnRState x.1 then blockProb s x else 0 := by
      unfold stateLeaveOffProb stateLeaveProb
      refine Finset.sum_congr rfl fun x _ => by
        by_cases hx : x = stayOutOf s
        · have hxN := (hstOut_iff x).mpr hx
          rw [if_pos hx, hxN, bne_self_eq_false]; simp
        · have hxN : (x.1, x.2.1.val, x.2.2.val) ≠ stOutN := fun h => hx ((hstOut_iff x).mp h)
          have hb : ((x.1, x.2.1.val, x.2.2.val) != stOutN) = true := bne_iff_ne.mpr hxN
          rw [if_neg hx, hb]; cases isOnRState x.1 <;> simp
    rw [hrew]
    exact hscalar (fun x => x != (stayRState s, 0, 0) && !isOnRState x.1) (leaveOffNat s) hlvOff

theorem certLastState_sound (s : RState) (h : certLastState s = true) :
    SoundLastPMF D_PMF s (lastBlockPMFNat s) ∧
    (s = .FAR →
      SoundFarLastLeavePMF D_PMF farLastLeavePMFNat ∧
      farLastStayProb ≤ (farLastStayNat : ℚ) / (D_PMF : ℚ) ∧
      farLastLeaveMass ≤ (farLastLeaveMassNat : ℚ) / (D_PMF : ℚ)) := by
  have hD4 : 0 < D_STEP4 := by decide
  have hDP : 0 < D_PMF := by decide
  let φN : ℕ × ℕ → CovSummary := fun m =>
    compressLastKeyNat s m (QuadTrie.lookup 5 (keyMaskNat m) (lastBlockExactTrie s))
  let φ : Fin 32 × Fin 32 → CovSummary := fun m => φN (m.1.val, m.2.val)
  have hφ_cov : ∀ m : Fin 32 × Fin 32, SoundCov1 m (φ m) := fun m => by
    unfold φ φN compressLastKeyNat
    split_ifs
    · exact Or.inl (oneCovFast_eq_oneCov m.1 m.2)
    · exact Or.inr (congrArg CovSummary.cutOnly (or5Fast_eq_lor m.1 m.2))
  have hvalid_raw := lastBlockExactTrie_valid s
  have hraw_info : ∀ e ∈ lastBlockExactNat s,
      IsMaskNat e.1 ∧ φN e.1 = compressLastKeyNat s e.1 e.2 := by
    intro e he
    rcases QuadTrie.lookup_of_mem_toListAcc 5 IsMaskNat keyMaskNat (lastBlockExactTrie s)
      hvalid_raw [] e he with hnil | ⟨hP, hlk⟩
    · exact absurd hnil List.not_mem_nil
    · exact ⟨hP, by simp only [φN, hlk]⟩
  have hcompress_cov1 : ∀ (m : ℕ × ℕ) (p : ℕ), IsMaskNat m →
      IsCov1 (compressLastKeyNat s m p) := by
    intro m p hm; unfold compressLastKeyNat
    split_ifs
    · rw [oneCovFast_eq_oneCov ⟨m.1, hm.1⟩ ⟨m.2, hm.2⟩]
      exact isCov1_oneCov (⟨m.1, hm.1⟩, ⟨m.2, hm.2⟩)
    · rw [or5Fast_eq_lor ⟨m.1, hm.1⟩ ⟨m.2, hm.2⟩]
      exact isCov1_collapse (⟨m.1, hm.1⟩, ⟨m.2, hm.2⟩)
  have hKeyLt : ∀ cs : CovSummary, IsCov1 cs → keyCov1 cs < 4 ^ 6 := fun cs hc => by
    have := keyCov1_lt hc; omega
  have hbase :
      ((lastBlockPMFNat s).all fun e => isCov1Bool e.1) = true ∧
      QuadTrie.leScaled D_STEP4 D_PMF
        (QuadTrie.ofList 6 keyCov1 ((lastBlockExactNat s).map fun e => (compressLastKeyNat s e.1 e.2, e.2)))
        (QuadTrie.ofList 6 keyCov1 (lastBlockPMFNat s)) = true := by
    unfold certLastState at h
    dsimp only at h
    split_ifs at h
    · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
    · simp only [Bool.and_eq_true] at h; exact h
  have hSoundL : SoundLastPMF D_PMF s (lastBlockPMFNat s) := by
    refine ⟨φ, hφ_cov, fun F hF => ?_⟩
    rw [show (∑ m : Fin 32 × Fin 32, lastBlockProb s m * F (φ m)) =
        ∑ m : Fin 32 × Fin 32, lastBlockProb s m * F (φN (m.1.val, m.2.val)) from rfl]
    rw [sum_lastBlockProb_eq_exactNat s (fun m => F (φN m))]
    have hmap : ((lastBlockExactNat s).map fun e => (e.2 : ℚ) * F (φN e.1)).sum =
        (((lastBlockExactNat s).map fun e => (compressLastKeyNat s e.1 e.2, e.2)).map
          fun e => (e.2 : ℚ) * F e.1).sum := by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left fun e he => by
        change (e.2 : ℚ) * F (φN e.1) = (e.2 : ℚ) * F (compressLastKeyNat s e.1 e.2)
        rw [(hraw_info e he).2])
    rw [hmap]
    have hcovL : ∀ e ∈ lastBlockPMFNat s, isCov1Bool e.1 = true := List.all_eq_true.mp hbase.1
    have hEx := QuadTrie.ofList_valid_and_sumF 6 IsCov1 keyCov1
      (fun _ _ ha hb he => keyCov1_inj ha hb he) F
      ((lastBlockExactNat s).map fun e => (compressLastKeyNat s e.1 e.2, e.2))
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact hcompress_cov1 e0.1 e0.2 (hraw_info e0 he0).1)
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact hKeyLt _ (hcompress_cov1 e0.1 e0.2 (hraw_info e0 he0).1))
    have hCeil := QuadTrie.ofList_valid_and_sumF 6 IsCov1 keyCov1
      (fun _ _ ha hb he => keyCov1_inj ha hb he) F (lastBlockPMFNat s)
      (fun e he => isCov1_of_bool (hcovL e he))
      (fun e he => hKeyLt _ (isCov1_of_bool (hcovL e he)))
    rw [← hEx.2, ← hCeil.2]
    exact QuadTrie.sumF_le_of_leScaled hD4 hDP F hF 6 IsCov1 keyCov1
      (fun _ _ ha hb he => keyCov1_inj ha hb he) _ _ hEx.1 hCeil.1 hbase.2
  refine ⟨hSoundL, ?_⟩
  intro hs
  subst hs
  unfold certLastState at h
  have hfarEq : ((RState.FAR == RState.FAR) = true) := rfl
  simp only [hfarEq, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hcovLv⟩, hleLv⟩, hst⟩, hlv⟩ := h
  have hz_iff : ∀ m : Fin 32 × Fin 32, ((m.1.val, m.2.val) = (0, 0)) ↔ m = zeroMask5 := by
    intro ⟨m1, m2⟩
    simp only [zeroMask5, Prod.mk.injEq, Fin.ext_iff]
  have hSoundLv : SoundFarLastLeavePMF D_PMF farLastLeavePMFNat := by
    refine ⟨φ, hφ_cov, fun F hF => ?_⟩
    have hrew : (∑ m : Fin 32 × Fin 32, farLastLeaveProb m * F (φ m)) =
        ∑ m : Fin 32 × Fin 32, lastBlockProb .FAR m *
          (if (m.1.val, m.2.val) != (0, 0) then F (φN (m.1.val, m.2.val)) else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold farLastLeaveProb
      by_cases hm : m = zeroMask5
      · have hmN := (hz_iff m).mpr hm
        rw [if_pos hm, hmN, bne_self_eq_false]; simp
      · have hmN : (m.1.val, m.2.val) ≠ (0, 0) := fun h => hm ((hz_iff m).mp h)
        have hb : ((m.1.val, m.2.val) != (0, 0)) = true := bne_iff_ne.mpr hmN
        rw [if_neg hm, hb]; rfl
    rw [hrew, sum_lastBlockProb_eq_exactNat .FAR (fun m => if m != (0, 0) then F (φN m) else 0)]
    have hfilt : ((lastBlockExactNat .FAR).map fun e =>
          (e.2 : ℚ) * (if e.1 != (0, 0) then F (φN e.1) else 0)).sum =
        ((((lastBlockExactNat .FAR).filter fun e => e.1 != (0, 0)).map
          fun e => (compressLastKeyNat .FAR e.1 e.2, e.2)).map fun e => (e.2 : ℚ) * F e.1).sum := by
      rw [List.map_map, list_filter_map_sum (p := fun m => m != (0, 0))]
      exact congrArg List.sum (List.map_congr_left fun e he => by
        change (e.2 : ℚ) * (if e.1 != (0, 0) then F (φN e.1) else 0) =
          if e.1 != (0, 0) then (e.2 : ℚ) * F (compressLastKeyNat .FAR e.1 e.2) else 0
        rw [(hraw_info e he).2]
        cases e.1 != (0, 0) <;> simp)
    rw [hfilt]
    have hEx := QuadTrie.ofList_valid_and_sumF 6 IsCov1 keyCov1
      (fun _ _ ha hb he => keyCov1_inj ha hb he) F
      (((lastBlockExactNat .FAR).filter fun e => e.1 != (0, 0)).map
        fun e => (compressLastKeyNat .FAR e.1 e.2, e.2))
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact hcompress_cov1 e0.1 e0.2 (hraw_info e0 (List.mem_of_mem_filter he0)).1)
      (fun e he => by
        rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
        exact hKeyLt _ (hcompress_cov1 e0.1 e0.2 (hraw_info e0 (List.mem_of_mem_filter he0)).1))
    have hCeil := QuadTrie.ofList_valid_and_sumF 6 IsCov1 keyCov1
      (fun _ _ ha hb he => keyCov1_inj ha hb he) F farLastLeavePMFNat
      (fun e he => isCov1_of_bool (hcovLv e he))
      (fun e he => hKeyLt _ (isCov1_of_bool (hcovLv e he)))
    rw [← hEx.2, ← hCeil.2]
    exact QuadTrie.sumF_le_of_leScaled hD4 hDP F hF 6 IsCov1 keyCov1
      (fun _ _ ha hb he => keyCov1_inj ha hb he) _ _ hEx.1 hCeil.1 hleLv
  have hscalarL : ∀ (p : ℕ × ℕ → Bool) (n : ℕ),
      ((lastBlockExactNat .FAR).foldl (fun acc e => if p e.1 then acc + e.2 else acc) 0) * D_PMF ≤
        n * D_STEP4 →
      (∑ m : Fin 32 × Fin 32, if p (m.1.val, m.2.val) then lastBlockProb .FAR m else 0) ≤
        (n : ℚ) / (D_PMF : ℚ) := by
    intro p n hle
    have hsum : (∑ m : Fin 32 × Fin 32, if p (m.1.val, m.2.val) then lastBlockProb .FAR m else 0) =
        ∑ m : Fin 32 × Fin 32, lastBlockProb .FAR m * (if p (m.1.val, m.2.val) then 1 else 0) := by
      refine Finset.sum_congr rfl fun m _ => by cases p (m.1.val, m.2.val) <;> simp
    rw [hsum, sum_lastBlockProb_eq_exactNat .FAR (fun m => if p m then 1 else 0),
      ← foldl_add_if_eq_sum p (lastBlockExactNat .FAR)]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hD4) (Nat.cast_pos.mpr hDP)]
    exact_mod_cast hle
  refine ⟨hSoundLv, ?_, ?_⟩
  · have hrew : farLastStayProb =
        ∑ m : Fin 32 × Fin 32, if (m.1.val, m.2.val) == (0, 0) then lastBlockProb .FAR m else 0 := by
      unfold farLastStayProb
      rw [Finset.sum_eq_single zeroMask5]
      · simp [zeroMask5]
      · intro m _ hne
        have hmN : (m.1.val, m.2.val) ≠ (0, 0) := fun h => hne ((hz_iff m).mp h)
        have hb : ((m.1.val, m.2.val) == (0, 0)) = false := beq_false_of_ne hmN
        simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hrew]; exact hscalarL (fun m => m == (0, 0)) farLastStayNat hst
  · have hrew : farLastLeaveMass =
        ∑ m : Fin 32 × Fin 32, if (m.1.val, m.2.val) != (0, 0) then lastBlockProb .FAR m else 0 := by
      unfold farLastLeaveMass farLastLeaveProb
      refine Finset.sum_congr rfl fun m _ => by
        by_cases hm : m = zeroMask5
        · have hmN := (hz_iff m).mpr hm
          rw [if_pos hm, hmN, bne_self_eq_false]; simp
        · have hmN : (m.1.val, m.2.val) ≠ (0, 0) := fun h => hm ((hz_iff m).mp h)
          have hb : ((m.1.val, m.2.val) != (0, 0)) = true := bne_iff_ne.mpr hmN
          rw [if_neg hm, hb]; simp
    rw [hrew]; exact hscalarL (fun m => m != (0, 0)) farLastLeaveMassNat hlv

/-! #### 17 Per-State Kernel Certificates (`decide +kernel`, `q`-Independent!) -/

theorem certBlock_ON_0  : certBlockState .ON_0  = true := by decide +kernel
theorem certBlock_FAR   : certBlockState .FAR   = true := by decide +kernel
theorem certBlock_S1_a  : certBlockState .S1_a  = true := by decide +kernel
theorem certBlock_S1_b  : certBlockState .S1_b  = true := by decide +kernel
theorem certBlock_ON_W  : certBlockState .ON_W  = true := by decide +kernel
theorem certBlock_S1_W  : certBlockState .S1_W  = true := by decide +kernel
theorem certBlock_W1_a  : certBlockState .W1_a  = true := by decide +kernel
theorem certBlock_W1_b  : certBlockState .W1_b  = true := by decide +kernel
theorem certBlock_W1_W  : certBlockState .W1_W  = true := by decide +kernel
theorem certBlock_W2L   : certBlockState .W2L   = true := by decide +kernel
theorem certBlock_W2    : certBlockState .W2    = true := by decide +kernel
theorem certBlock_C4_1  : certBlockState .C4_1  = true := by decide +kernel
theorem certBlock_C4_2  : certBlockState .C4_2  = true := by decide +kernel
theorem certBlock_MAX   : certBlockState .MAX   = true := by decide +kernel
theorem certBlock_ON_P  : certBlockState .ON_P  = true := by decide +kernel
theorem certBlock_ADJ1  : certBlockState .ADJ1  = true := by decide +kernel
theorem certBlock_C4_1W : certBlockState .C4_1W = true := by decide +kernel

theorem certBlockState_all (s : RState) : certBlockState s = true := by
  cases s with
  | ON_0  => exact certBlock_ON_0
  | FAR   => exact certBlock_FAR
  | S1_a  => exact certBlock_S1_a
  | S1_b  => exact certBlock_S1_b
  | ON_W  => exact certBlock_ON_W
  | S1_W  => exact certBlock_S1_W
  | W1_a  => exact certBlock_W1_a
  | W1_b  => exact certBlock_W1_b
  | W1_W  => exact certBlock_W1_W
  | W2L   => exact certBlock_W2L
  | W2    => exact certBlock_W2
  | C4_1  => exact certBlock_C4_1
  | C4_2  => exact certBlock_C4_2
  | MAX   => exact certBlock_MAX
  | ON_P  => exact certBlock_ON_P
  | ADJ1  => exact certBlock_ADJ1
  | C4_1W => exact certBlock_C4_1W

theorem certLast_ON_0  : certLastState .ON_0  = true := by decide +kernel
theorem certLast_FAR   : certLastState .FAR   = true := by decide +kernel
theorem certLast_S1_a  : certLastState .S1_a  = true := by decide +kernel
theorem certLast_S1_b  : certLastState .S1_b  = true := by decide +kernel
theorem certLast_ON_W  : certLastState .ON_W  = true := by decide +kernel
theorem certLast_S1_W  : certLastState .S1_W  = true := by decide +kernel
theorem certLast_W1_a  : certLastState .W1_a  = true := by decide +kernel
theorem certLast_W1_b  : certLastState .W1_b  = true := by decide +kernel
theorem certLast_W1_W  : certLastState .W1_W  = true := by decide +kernel
theorem certLast_W2L   : certLastState .W2L   = true := by decide +kernel
theorem certLast_W2    : certLastState .W2    = true := by decide +kernel
theorem certLast_C4_1  : certLastState .C4_1  = true := by decide +kernel
theorem certLast_C4_2  : certLastState .C4_2  = true := by decide +kernel
theorem certLast_MAX   : certLastState .MAX   = true := by decide +kernel
theorem certLast_ON_P  : certLastState .ON_P  = true := by decide +kernel
theorem certLast_ADJ1  : certLastState .ADJ1  = true := by decide +kernel
theorem certLast_C4_1W : certLastState .C4_1W = true := by decide +kernel

theorem certLastState_all (s : RState) : certLastState s = true := by
  cases s with
  | ON_0  => exact certLast_ON_0
  | FAR   => exact certLast_FAR
  | S1_a  => exact certLast_S1_a
  | S1_b  => exact certLast_S1_b
  | ON_W  => exact certLast_ON_W
  | S1_W  => exact certLast_S1_W
  | W1_a  => exact certLast_W1_a
  | W1_b  => exact certLast_W1_b
  | W1_W  => exact certLast_W1_W
  | W2L   => exact certLast_W2L
  | W2    => exact certLast_W2
  | C4_1  => exact certLast_C4_1
  | C4_2  => exact certLast_C4_2
  | MAX   => exact certLast_MAX
  | ON_P  => exact certLast_ON_P
  | ADJ1  => exact certLast_ADJ1
  | C4_1W => exact certLast_C4_1W

theorem blockPMFNat_sound (s : RState) : SoundBlockPMF D_PMF s (blockPMFNat s) :=
  (certBlockState_sound s (certBlockState_all s)).1

theorem leavePMFNat_sound (s : RState) : SoundLeavePMF D_PMF s (leavePMFNat s) :=
  (certBlockState_sound s (certBlockState_all s)).2.1

theorem onEndProb_le_nat (s : RState) : onEndProb s ≤ (onEndNat s : ℚ) / (D_PMF : ℚ) :=
  (certBlockState_sound s (certBlockState_all s)).2.2.1

theorem offEndProb_le_nat (s : RState) : offEndProb s ≤ (offEndNat s : ℚ) / (D_PMF : ℚ) :=
  (certBlockState_sound s (certBlockState_all s)).2.2.2.1

theorem stateStayProb_le_nat (s : RState) : stateStayProb s ≤ (stayProbNat s : ℚ) / (D_PMF : ℚ) :=
  (certBlockState_sound s (certBlockState_all s)).2.2.2.2.1

theorem stateLeaveOnProb_le_nat (s : RState) :
    stateLeaveOnProb s ≤ (leaveOnNat s : ℚ) / (D_PMF : ℚ) :=
  (certBlockState_sound s (certBlockState_all s)).2.2.2.2.2.1

theorem stateLeaveOffProb_le_nat (s : RState) :
    stateLeaveOffProb s ≤ (leaveOffNat s : ℚ) / (D_PMF : ℚ) :=
  (certBlockState_sound s (certBlockState_all s)).2.2.2.2.2.2

theorem lastBlockPMFNat_sound (s : RState) : SoundLastPMF D_PMF s (lastBlockPMFNat s) :=
  (certLastState_sound s (certLastState_all s)).1

theorem farLastLeavePMFNat_sound : SoundFarLastLeavePMF D_PMF farLastLeavePMFNat :=
  ((certLastState_sound .FAR (certLastState_all .FAR)).2 rfl).1

theorem farLastStayProb_le_nat : farLastStayProb ≤ (farLastStayNat : ℚ) / (D_PMF : ℚ) :=
  ((certLastState_sound .FAR (certLastState_all .FAR)).2 rfl).2.1

theorem farLastLeaveMass_le_nat : farLastLeaveMass ≤ (farLastLeaveMassNat : ℚ) / (D_PMF : ℚ) :=
  ((certLastState_sound .FAR (certLastState_all .FAR)).2 rfl).2.2

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
