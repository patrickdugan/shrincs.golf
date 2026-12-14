import ShrincsGolfCandidate.Match.Tapered.CodeWMeanDP

/-!
# Stage 5b: Executable 1-Donor Block PMFs, Integer-Ceiling Tables, Group Convolution, `FAR` Jump-Cap Tail, and Computable `VecLe`

This module bridges `CodeWMeanDP.dp_backward_sound` to pure-`ℕ` kernel verification:
1. Exact executable 1-donor step & block PMF lists (`stepPMF`, `aggList`, `intraPMF`,
   `blockPMFList`, `lastBlockPMFList`) matching `MeanChain.stepEval`, `MeanDP.blockProb`,
   and `MeanDP.lastBlockProb` identically.
2. Sound integer-ceiling PMF scaling (`pmfLeScaled`, `pmfLeScaledCheck`, `list_sum_le_scaled`),
   `oneCov`, and subset `CovSummary.Sound` preservation under `covMerge`.
3. Disjoint donor group merge (`blockCovExact_le_covMerge`, `sum_prod_cov_le_merge`,
   `sum_prod_last_cov_le_merge`), exact `FAR` stay/leave binomial split + jump-cap tail
   (`far_split_le_jumpCap`), and integer-scaled `covEvalNat` (`covEval_le_covEvalNat`).
4. Computable `StateVec` algebra & `VecLe` certificates (`vecAdd`, `vecSingle`, `vecPromote`,
   `vecMap`, `vecLe_add`, `vecLe_promote_n`, `vecLe_vecMap`, `vecLe_of_projCheck`).
-/

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanKernel
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Closure
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Mean
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanChain
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanDP
open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ### 1. Exact Executable 1-Donor Step & Block PMFs -/

/-- Exact 1-step two-sided sandwich transition list matching `sandwichEval`. -/
def sandwichPMF (u : Fin 5) (hl hh : ℚ) (stay : StepState) :
    List (StepState × Bool × Bool × ℚ) :=
  let c20 := bktOf u
  [ (.ofR .ON_0, false, false, hl / 2),
    (c20,        false, false, hl / 2),
    (c20,        true,  false, hl / 2),
    (.C4_0,      false, true,  hl / 2),
    (.ofR .ON_W, false, false, (hh - hl) / 2),
    (.C2_W,      false, false, (hh - hl) / 2),
    (.C2_W,      true,  false, (hh - hl) / 2),
    (.C4_IN,     false, true,  (hh - hl) / 2),
    (stay,       false, false, 1 - 2 * hh) ]

/-- Exact 1-step collapsed second-hit transition list matching `collapseEval`. -/
def collapsePMF (hh : ℚ) (stay : StepState) :
    List (StepState × Bool × Bool × ℚ) :=
  [ (.ofR .ON_P, false, false, hh / 2),
    (.ofR .MAX,  false, false, hh / 2),
    (.ofR .MAX,  true,  false, hh / 2),
    (.ofR .MAX,  false, true,  hh / 2),
    (stay,       false, false, 1 - 2 * hh) ]

/-- Exact executable 1-step PMF list matching `MeanChain.stepEval` term-for-term. -/
def stepPMF (u : Fin 5) (st : StepState) : List (StepState × Bool × Bool × ℚ) :=
  match st with
  | .ofR .ON_0  => [ (.ofR .ON_0, false, true, 1 / 2), (bktOf u, true, false, 1 / 2) ]
  | .ofR .ON_W  =>
      [ (.ofR .ON_W, false, true, 1 / 2 - hW10 / 2),
        (.ofR .ON_P, false, true, hW10 / 2),
        (.C2_W,      true,  false, 1 / 2) ]
  | .ofR .ON_P  => [ (.ofR .ON_P, false, true, 1 / 2), (.ofR .MAX, true, false, 1 / 2) ]
  | .ofR .ADJ1  =>
      [ (.ofR .ON_0, false, false, 1 / 4),
        (.C2_0a,     true,  false, 1 / 4),
        (.C4_0,      false, true,  1 / 4),
        (.C2_0a,     false, false, 1 / 4) ]
  | .C2_0a | .C2_0b | .ofR .S1_a | .ofR .S1_b | .C4_0 | .ofR .C4_1 =>
      [ (st, false, false, 1) ]
  | .ofR .FAR   => sandwichPMF u hLoFAR hFAR (.ofR .FAR)
  | .ofR .W2L   => sandwichPMF u (w2lLo u) (w2lHi u) (.ofR .W2L)
  | .ofR .W2    => sandwichPMF u (w2Lo u) (w2Hi u) (.ofR .W2)
  | .ofR .W1_a  => sandwichPMF u (w1aLo u) (w1aHi u) (.ofR .W1_a)
  | .ofR .W1_b  => sandwichPMF u (w1bLo u) (w1bHi u) (.ofR .W1_b)
  | .ofR .W1_W  => sandwichPMF u 0 hW10 (.ofR .W1_W)
  | .ofR .S1_W  => sandwichPMF u 0 hW10 (.ofR .S1_W)
  | .C2_W       => collapsePMF hW10 .C2_W
  | .C4_IN      => collapsePMF hW10 .C4_IN
  | .ofR .C4_1W => collapsePMF hW10 (.ofR .C4_1W)
  | .ofR .C4_2  => collapsePMF hMAX (.ofR .C4_2)
  | .ofR .MAX   => collapsePMF hMAX (.ofR .MAX)

private theorem sandwichPMF_nonneg (u : Fin 5) {hl hh : ℚ}
    (h0 : 0 ≤ hl) (hle : hl ≤ hh) (hcap : 2 * hh ≤ 1) (stay : StepState) :
    ∀ e ∈ sandwichPMF u hl hh stay, 0 ≤ e.2.2.2 := by
  intro e he
  simp only [sandwichPMF, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

private theorem collapsePMF_nonneg {hh : ℚ} (h0 : 0 ≤ hh) (hcap : 2 * hh ≤ 1) (stay : StepState) :
    ∀ e ∈ collapsePMF hh stay, 0 ≤ e.2.2.2 := by
  intro e he
  simp only [collapsePMF, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> linarith

theorem stepPMF_nonneg (u : Fin 5) (st : StepState) :
    ∀ e ∈ stepPMF u st, 0 ≤ e.2.2.2 := by
  cases st with
  | ofR r =>
    cases r with
    | ON_0 =>
      intro e he
      simp only [stepPMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num
    | ON_W =>
      intro e he
      simp only [stepPMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> norm_num [hW10]
    | ON_P =>
      intro e he
      simp only [stepPMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num
    | ADJ1 =>
      intro e he
      simp only [stepPMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> norm_num
    | S1_a | S1_b | C4_1 =>
      intro e he
      simp only [stepPMF, List.mem_singleton] at he
      subst he; norm_num
    | FAR =>
      exact sandwichPMF_nonneg u (by norm_num [hLoFAR]) (by norm_num [hLoFAR, hFAR])
        (by norm_num [hFAR]) _
    | W2L =>
      exact sandwichPMF_nonneg u
        (by fin_cases u <;> norm_num [w2lLo, pwLo12, pwLo13, pwLo14, hLoFAR])
        (by fin_cases u <;> norm_num [w2lLo, w2lHi, pwLo12, pwLo13, pwLo14, hLoFAR, hFAR, hW2])
        (by fin_cases u <;> norm_num [w2lHi, hFAR, hW2]) _
    | W2 =>
      exact sandwichPMF_nonneg u
        (by fin_cases u <;> norm_num [w2Lo, pwLo12, pwLo13, pwLo14])
        (by fin_cases u <;> norm_num [w2Lo, w2Hi, pwLo12, pwLo13, pwLo14, hW2, hW10])
        (by fin_cases u <;> norm_num [w2Hi, hW2, hW10]) _
    | W1_a =>
      exact sandwichPMF_nonneg u
        (by fin_cases u <;> norm_num [w1aLo, pwLo12, pwLo13])
        (by fin_cases u <;> norm_num [w1aLo, w1aHi, pwLo12, pwLo13, hW2, hW10])
        (by fin_cases u <;> norm_num [w1aHi, hW2, hW10]) _
    | W1_b =>
      exact sandwichPMF_nonneg u
        (by fin_cases u <;> norm_num [w1bLo])
        (by fin_cases u <;> norm_num [w1bLo, w1bHi, hW10])
        (by fin_cases u <;> norm_num [w1bHi, hW10]) _
    | W1_W | S1_W =>
      exact sandwichPMF_nonneg u le_rfl (by norm_num [hW10]) (by norm_num [hW10]) _
    | C4_1W =>
      exact collapsePMF_nonneg (by norm_num [hW10]) (by norm_num [hW10]) _
    | C4_2 | MAX =>
      exact collapsePMF_nonneg (by norm_num [hMAX]) (by norm_num [hMAX]) _
  | C2_0a | C2_0b | C4_0 =>
    intro e he
    simp only [stepPMF, List.mem_singleton] at he
    subst he; norm_num
  | C2_W | C4_IN =>
    exact collapsePMF_nonneg (by norm_num [hW10]) (by norm_num [hW10]) _

theorem stepEval_eq_stepPMF (u : Fin 5) (st : StepState) (G : StepState → Bool → Bool → ℚ) :
    stepEval u st G = ((stepPMF u st).map fun e => e.2.2.2 * G e.1 e.2.1 e.2.2.1).sum := by
  cases st with
  | ofR r =>
    cases r <;> simp only [stepEval, stepPMF, sandwichEval, sandwichPMF, collapseEval, collapsePMF,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> ring
  | C2_0a | C2_0b | C2_W | C4_0 | C4_IN =>
    simp only [stepEval, stepPMF, collapseEval, collapsePMF,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- Insert `(k, v)` into an aggregated association list, summing duplicate keys and dropping zeros. -/
def aggInsert {α : Type*} [DecidableEq α] (k : α) (v : ℚ) : List (α × ℚ) → List (α × ℚ)
  | [] => if v = 0 then [] else [(k, v)]
  | (k', v') :: rest =>
      if k = k' then (k', v' + v) :: rest
      else (k', v') :: aggInsert k v rest

/-- Executable duplicate-key aggregation on `List (α × ℚ)`. -/
def aggList {α : Type*} [DecidableEq α] : List (α × ℚ) → List (α × ℚ)
  | [] => []
  | (k, v) :: rest => aggInsert k v (aggList rest)

theorem aggInsert_sum {α : Type*} [DecidableEq α] (k : α) (v : ℚ) (l : List (α × ℚ))
    (F : α → ℚ) :
    ((aggInsert k v l).map fun e => e.2 * F e.1).sum =
      v * F k + (l.map fun e => e.2 * F e.1).sum := by
  induction l with
  | nil =>
    unfold aggInsert
    split_ifs with hv
    · simp [hv]
    · simp
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    unfold aggInsert
    split_ifs with heq
    · subst heq
      simp only [List.map_cons, List.sum_cons]
      ring
    · simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem aggInsert_nonneg {α : Type*} [DecidableEq α] {k : α} {v : ℚ} {l : List (α × ℚ)}
    (hv : 0 ≤ v) (hl : ∀ e ∈ l, 0 ≤ e.2) :
    ∀ e ∈ aggInsert k v l, 0 ≤ e.2 := by
  induction l with
  | nil =>
    intro e he
    unfold aggInsert at he
    split_ifs at he with hv0
    · simp at he
    · simp only [List.mem_singleton] at he
      subst he; exact hv
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    intro e he
    unfold aggInsert at he
    split_ifs at he with heq
    · rcases List.mem_cons.mp he with rfl | hr
      · exact add_nonneg (hl _ List.mem_cons_self) hv
      · exact hl e (List.mem_cons_of_mem _ hr)
    · rcases List.mem_cons.mp he with rfl | hr
      · exact hl _ List.mem_cons_self
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) e hr

theorem aggInsert_mem_fst {α : Type*} [DecidableEq α] {k : α} {v : ℚ} {l : List (α × ℚ)}
    {P : α → Prop} (hk : P k) (hl : ∀ e ∈ l, P e.1) :
    ∀ e ∈ aggInsert k v l, P e.1 := by
  induction l with
  | nil =>
    intro e he
    unfold aggInsert at he
    split_ifs at he
    · simp at he
    · simp only [List.mem_singleton] at he; subst he; exact hk
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    intro e he
    unfold aggInsert at he
    split_ifs at he with heq
    · rcases List.mem_cons.mp he with rfl | hr
      · exact hl (k', v') List.mem_cons_self
      · exact hl e (List.mem_cons_of_mem _ hr)
    · rcases List.mem_cons.mp he with rfl | hr
      · exact hl _ List.mem_cons_self
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) e hr

theorem aggList_sum {α : Type*} [DecidableEq α] (l : List (α × ℚ)) (F : α → ℚ) :
    ((aggList l).map fun e => e.2 * F e.1).sum = (l.map fun e => e.2 * F e.1).sum := by
  induction l with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [aggList, aggInsert_sum, ih, List.map_cons, List.sum_cons]

theorem aggList_nonneg {α : Type*} [DecidableEq α] {l : List (α × ℚ)}
    (hl : ∀ e ∈ l, 0 ≤ e.2) : ∀ e ∈ aggList l, 0 ≤ e.2 := by
  induction l with
  | nil => intro e he; simp [aggList] at he
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    exact aggInsert_nonneg (hl _ List.mem_cons_self)
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem aggList_mem_fst {α : Type*} [DecidableEq α] {l : List (α × ℚ)} {P : α → Prop}
    (hl : ∀ e ∈ l, P e.1) : ∀ e ∈ aggList l, P e.1 := by
  induction l with
  | nil => intro e he; simp [aggList] at he
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    exact aggInsert_mem_fst (hl _ List.mem_cons_self)
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- Set bit `u : Fin 5` of a 5-bit mask `m : Fin 32` when `b = true`. -/
def setBit5 (m : Fin 32) (u : Fin 5) (b : Bool) : Fin 32 :=
  if b then
    ⟨m.val ||| 2 ^ u.val, by
      have h1 : m.val < 2 ^ 5 := m.isLt
      have h2 : 2 ^ u.val < 2 ^ 5 := by fin_cases u <;> decide
      exact Nat.or_lt_two_pow h1 h2⟩
  else m

/-- Accumulate a `k`-step `(mc, mw)` trace starting at offset `u : Fin 5` into `Fin 32 × Fin 32`. -/
def accumMask : {k : ℕ} → Fin 5 → Fin 32 × Fin 32 → (Fin k → Bool × Bool) → Fin 32 × Fin 32
  | 0, _, m, _ => m
  | _ + 1, u, m, tr =>
      accumMask (nextU u) (setBit5 m.1 u (tr 0).1, setBit5 m.2 u (tr 0).2) (Fin.tail tr)

private theorem accumMask_5_aux :
    ∀ (b0 b1 b2 b3 b4 : Bool),
      setBit5 (setBit5 (setBit5 (setBit5 (setBit5 0 ⟨0, by decide⟩ b0)
        ⟨1, by decide⟩ b1) ⟨2, by decide⟩ b2) ⟨3, by decide⟩ b3) ⟨4, by decide⟩ b4 =
      packBits5 ![b0, b1, b2, b3, b4] := by
  decide +kernel

private theorem accumMask_5 (tr : Fin 5 → Bool × Bool) :
    accumMask 0 (0, 0) tr = packTrace5 tr := by
  have h1 : (fun u : Fin 5 => (tr u).1) =
      ![(tr 0).1, (tr 1).1, (tr 2).1, (tr 3).1, (tr 4).1] := by
    funext u; fin_cases u <;> rfl
  have h2 : (fun u : Fin 5 => (tr u).2) =
      ![(tr 0).2, (tr 1).2, (tr 2).2, (tr 3).2, (tr 4).2] := by
    funext u; fin_cases u <;> rfl
  apply Prod.ext
  · change setBit5 (setBit5 (setBit5 (setBit5 (setBit5 0 ⟨0, by decide⟩ (tr 0).1)
        ⟨1, by decide⟩ (tr 1).1) ⟨2, by decide⟩ (tr 2).1) ⟨3, by decide⟩ (tr 3).1)
        ⟨4, by decide⟩ (tr 4).1 = packBits5 (fun u => (tr u).1)
    rw [h1]; exact accumMask_5_aux _ _ _ _ _
  · change setBit5 (setBit5 (setBit5 (setBit5 (setBit5 0 ⟨0, by decide⟩ (tr 0).2)
        ⟨1, by decide⟩ (tr 1).2) ⟨2, by decide⟩ (tr 2).2) ⟨3, by decide⟩ (tr 3).2)
        ⟨4, by decide⟩ (tr 4).2 = packBits5 (fun u => (tr u).2)
    rw [h2]; exact accumMask_5_aux _ _ _ _ _

private theorem accumMask_4_last (tr : Fin 4 → Bool × Bool) (on49 : Bool) :
    let m := accumMask 0 (0, 0) tr
    (m.1, setBit5 m.2 ⟨4, by decide⟩ on49) = packTraceLast tr on49 := by
  have h1 : (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).1 else false) =
      ![(tr 0).1, (tr 1).1, (tr 2).1, (tr 3).1, false] := by
    funext u; fin_cases u <;> rfl
  have h2 : (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).2 else on49) =
      ![(tr 0).2, (tr 1).2, (tr 2).2, (tr 3).2, on49] := by
    funext u; fin_cases u <;> rfl
  apply Prod.ext
  · change setBit5 (setBit5 (setBit5 (setBit5 0 ⟨0, by decide⟩ (tr 0).1)
        ⟨1, by decide⟩ (tr 1).1) ⟨2, by decide⟩ (tr 2).1) ⟨3, by decide⟩ (tr 3).1 =
        packBits5 (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).1 else false)
    rw [h1, ← accumMask_5_aux (tr 0).1 (tr 1).1 (tr 2).1 (tr 3).1 false]
    rfl
  · change setBit5 (setBit5 (setBit5 (setBit5 (setBit5 0 ⟨0, by decide⟩ (tr 0).2)
        ⟨1, by decide⟩ (tr 1).2) ⟨2, by decide⟩ (tr 2).2) ⟨3, by decide⟩ (tr 3).2)
        ⟨4, by decide⟩ on49 =
        packBits5 (fun u : Fin 5 => if h : u.val < 4 then (tr ⟨u.val, h⟩).2 else on49)
    rw [h2]; exact accumMask_5_aux _ _ _ _ _

/-- One intra-block expansion step on a weighted list of `(StepState × Fin 32 × Fin 32)` states. -/
def intraStepRaw (u : Fin 5) (cur : List ((StepState × Fin 32 × Fin 32) × ℚ)) :
    List ((StepState × Fin 32 × Fin 32) × ℚ) :=
  cur.flatMap fun ((st, mc, mw), pr) =>
    (stepPMF u st).map fun (st', bmc, bmw, pstep) =>
      ((st', setBit5 mc u bmc, setBit5 mw u bmw), pr * pstep)

/-- Iterated `k`-step intra-block PMF list with step-wise duplicate-key aggregation. -/
def intraPMFFrom : (k : ℕ) → Fin 5 → List ((StepState × Fin 32 × Fin 32) × ℚ) →
    List ((StepState × Fin 32 × Fin 32) × ℚ)
  | 0, _, cur => cur
  | k + 1, u, cur => intraPMFFrom k (nextU u) (aggList (intraStepRaw u cur))

/-- Executable `k`-step intra-block PMF starting from `(st, 0, 0)` with weight `1`. -/
def intraPMF (k : ℕ) (u : Fin 5) (st : StepState) :
    List ((StepState × Fin 32 × Fin 32) × ℚ) :=
  intraPMFFrom k u [((st, 0, 0), 1)]

private theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_mul_left {α : Type*} (c : ℚ) (l : List α) (g : α → ℚ) :
    (l.map fun a => c * g a).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.map_cons, List.sum_cons, ih, mul_add]

theorem intraStepRaw_nonneg (u : Fin 5) {cur : List ((StepState × Fin 32 × Fin 32) × ℚ)}
    (hcur : ∀ e ∈ cur, 0 ≤ e.2) :
    ∀ e ∈ intraStepRaw u cur, 0 ≤ e.2 := by
  intro e he
  unfold intraStepRaw at he
  rw [List.mem_flatMap] at he
  obtain ⟨⟨⟨st, mc, mw⟩, pr⟩, hmem, hmap⟩ := he
  rw [List.mem_map] at hmap
  obtain ⟨⟨st', bmc, bmw, pstep⟩, hstep, rfl⟩ := hmap
  exact mul_nonneg (hcur _ hmem) (stepPMF_nonneg u st _ hstep)

theorem intraPMFFrom_nonneg : ∀ (k : ℕ) (u : Fin 5)
    {cur : List ((StepState × Fin 32 × Fin 32) × ℚ)},
    (∀ e ∈ cur, 0 ≤ e.2) → ∀ e ∈ intraPMFFrom k u cur, 0 ≤ e.2
  | 0, _, _, hcur => hcur
  | k + 1, u, _, hcur =>
      intraPMFFrom_nonneg k (nextU u) (aggList_nonneg (intraStepRaw_nonneg u hcur))

theorem intraPMF_nonneg (k : ℕ) (u : Fin 5) (st : StepState) :
    ∀ e ∈ intraPMF k u st, 0 ≤ e.2 :=
  intraPMFFrom_nonneg k u (by intro e he; simp only [List.mem_singleton] at he; subst he; norm_num)

theorem intraPMFFrom_sum :
    ∀ (k : ℕ) (u : Fin 5) (cur : List ((StepState × Fin 32 × Fin 32) × ℚ))
      (F : StepState × Fin 32 × Fin 32 → ℚ),
      ((intraPMFFrom k u cur).map fun e => e.2 * F e.1).sum =
        (cur.map fun e =>
          e.2 * intraEval k u e.1.1 (fun tr stF => F (stF, accumMask u e.1.2 tr))).sum
  | 0, _, cur, F => by
      simp only [intraPMFFrom, intraEval, accumMask]
  | k + 1, u, cur, F => by
      rw [intraPMFFrom, intraPMFFrom_sum k (nextU u)]
      rw [aggList_sum (intraStepRaw u cur)
        (fun x => intraEval k (nextU u) x.1 (fun tr stF => F (stF, accumMask (nextU u) x.2 tr)))]
      unfold intraStepRaw
      rw [list_sum_flatMap]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rcases e with ⟨⟨st, mc, mw⟩, pr⟩
      simp only [List.map_map, Function.comp_def, mul_assoc]
      rw [list_sum_mul_left, ← stepEval_eq_stepPMF u st (fun st' bmc bmw =>
        intraEval k (nextU u) st' (fun tr stF =>
          F (stF, accumMask (nextU u) (setBit5 mc u bmc, setBit5 mw u bmw) tr)))]
      rfl

/-- Executable 5-step regular-block PMF list for `s : RState`. -/
def blockPMFList (s : RState) : List (BlockOut × ℚ) :=
  aggList ((intraPMF 5 0 (.ofR s)).map fun ((stF, m), pr) => ((endState stF, m), pr))

/-- Executable 4-step last-block PMF list for `s : RState` (including terminal layer-49 `isOn` bit). -/
def lastBlockPMFList (s : RState) : List ((Fin 32 × Fin 32) × ℚ) :=
  aggList ((intraPMF 4 0 (.ofR s)).map fun ((stF, m), pr) =>
    ((m.1, setBit5 m.2 ⟨4, by decide⟩ (isOn stF)), pr))

theorem blockPMFList_nonneg (s : RState) : ∀ e ∈ blockPMFList s, 0 ≤ e.2 := by
  apply aggList_nonneg
  intro e he
  rw [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact intraPMF_nonneg 5 0 (.ofR s) x hx

theorem lastBlockPMFList_nonneg (s : RState) : ∀ e ∈ lastBlockPMFList s, 0 ≤ e.2 := by
  apply aggList_nonneg
  intro e he
  rw [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact intraPMF_nonneg 4 0 (.ofR s) x hx

theorem sum_blockProb_eq_list (s : RState) (F : BlockOut → ℚ) :
    ∑ x : BlockOut, blockProb s x * F x = ((blockPMFList s).map fun e => e.2 * F e.1).sum := by
  rw [← blockEval_eq_sum_blockProb]
  unfold blockPMFList blockEval
  rw [aggList_sum, List.map_map]
  have h1 := intraPMFFrom_sum 5 0 [((.ofR s, 0, 0), 1)]
    (fun (stF, m) => F (endState stF, m))
  simp only [intraPMF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    one_mul, add_zero, Function.comp_def] at h1 ⊢
  rw [h1]
  congr 1
  funext tr stF
  rw [accumMask_5]

theorem sum_lastBlockProb_eq_list (s : RState) (F : Fin 32 × Fin 32 → ℚ) :
    ∑ x : Fin 32 × Fin 32, lastBlockProb s x * F x =
      ((lastBlockPMFList s).map fun e => e.2 * F e.1).sum := by
  rw [← lastBlockEval_eq_sum_lastBlockProb]
  unfold lastBlockPMFList lastBlockEval
  rw [aggList_sum, List.map_map]
  have h1 := intraPMFFrom_sum 4 0 [((.ofR s, 0, 0), 1)]
    (fun (stF, m) => F (m.1, setBit5 m.2 ⟨4, by decide⟩ (isOn stF)))
  simp only [intraPMF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    one_mul, add_zero, Function.comp_def] at h1 ⊢
  rw [h1]
  congr 1
  funext tr stF
  rw [accumMask_4_last]

/-! ### 2. Sound Integer-Ceiling PMF Tables & `oneCov` / `covMerge` Soundness -/

/-- Exact soundness predicate: integer ceiling table `t / D` dominates rational PMF list `l` at every key. -/
def pmfLeScaled {α : Type*} [DecidableEq α] (D : ℕ)
    (l : List (α × ℚ)) (t : List (α × ℕ)) : Prop :=
  ∀ a : α,
    ((l.filter (fun e => e.1 == a)).map Prod.snd).sum ≤
      (((t.filter (fun e => e.1 == a)).map Prod.snd).sum : ℚ) / (D : ℚ)

/-- Executable Boolean checker for `pmfLeScaled` (only checks keys occurring in `l`). -/
def pmfLeScaledCheck {α : Type*} [DecidableEq α] (D : ℕ)
    (l : List (α × ℚ)) (t : List (α × ℕ)) : Bool :=
  (l.map Prod.fst).all fun a =>
    decide (((l.filter (fun e => e.1 == a)).map Prod.snd).sum ≤
      (((t.filter (fun e => e.1 == a)).map Prod.snd).sum : ℚ) / (D : ℚ))

theorem pmfLeScaled_of_check {α : Type*} [DecidableEq α] {D : ℕ}
    {l : List (α × ℚ)} {t : List (α × ℕ)} (h : pmfLeScaledCheck D l t = true) :
    pmfLeScaled D l t := by
  intro a
  by_cases ha : a ∈ l.map Prod.fst
  · unfold pmfLeScaledCheck at h
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h a ha)
  · have hfilt : l.filter (fun e => e.1 == a) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he hbeq
      exact ha (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hbeq⟩)
    rw [hfilt, List.map_nil, List.sum_nil]
    positivity

private theorem list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (l : List (α × ℚ)) (hl : ∀ e ∈ l, e.1 ∈ s) (F : α → ℚ) :
    (l.map fun e => e.2 * F e.1).sum =
      ∑ a ∈ s, ((l.filter (fun e => e.1 == a)).map Prod.snd).sum * F a := by
  induction l with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    have hk : k ∈ s := hl _ List.mem_cons_self
    have ih' := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons, ih']
    have hsplit :
        ∑ a ∈ s, ((List.filter (fun e : α × ℚ => e.1 == a) ((k, v) :: rest)).map Prod.snd).sum * F a =
        (∑ a ∈ s, (if k = a then v * F a else 0)) +
        ∑ a ∈ s, ((rest.filter (fun e : α × ℚ => e.1 == a)).map Prod.snd).sum * F a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [List.filter_cons]
      by_cases hka : k = a
      · subst hka
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, add_mul]
      · have hbeq : (k == a) = false := beq_false_of_ne hka
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hka, zero_add]
    rw [hsplit, Finset.sum_ite_eq s k (fun a => v * F a), if_pos hk]

private theorem list_filter_map_nat_sum {α : Type*} [DecidableEq α]
    (t : List (α × ℕ)) (a : α) :
    (((t.map fun x => (x.1, (x.2 : ℚ))).filter fun e => e.1 == a).map Prod.snd).sum =
      (((t.filter fun e => e.1 == a).map Prod.snd).sum : ℚ) := by
  induction t with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨k, n⟩
    simp only [List.map_cons, List.filter_cons]
    by_cases hka : (k == a) = true
    · simp only [hka, ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    · have hf : (k == a) = false := Bool.eq_false_iff.mpr hka
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]

/-- **Integer-Ceiling PMF Domination (`list_sum_le_scaled`)**:
    Works for ANY `[DecidableEq α]` (including non-`Fintype` `CovSummary` / `RState × CovSummary`). -/
theorem list_sum_le_scaled {α : Type*} [DecidableEq α]
    (D : ℕ) (_hD : 0 < D) (l : List (α × ℚ)) (t : List (α × ℕ))
    (hle : pmfLeScaled D l t) (F : α → ℚ) (hF : ∀ a, 0 ≤ F a) :
    (l.map fun e => e.2 * F e.1).sum ≤
      ((t.map fun e => (e.2 : ℚ) * F e.1).sum) / (D : ℚ) := by
  let s : Finset α := (l.map Prod.fst).toFinset ∪ (t.map Prod.fst).toFinset
  have hl : ∀ e ∈ l, e.1 ∈ s := fun e he =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
  have ht_q : ∀ e ∈ t.map (fun x => (x.1, (x.2 : ℚ))), e.1 ∈ s := by
    intro e he
    rw [List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hL := list_map_sum_eq_finset_sum s l hl F
  have hR := list_map_sum_eq_finset_sum s (t.map fun x => (x.1, (x.2 : ℚ))) ht_q F
  have hR_lhs : ((t.map fun x => (x.1, (x.2 : ℚ))).map fun e => e.2 * F e.1).sum =
      (t.map fun e => (e.2 : ℚ) * F e.1).sum := by
    rw [List.map_map]; rfl
  rw [hL, ← hR_lhs, hR, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [list_filter_map_nat_sum t a, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (hle a) (hF a)

/-- Project a single donor's `(mc, mw)` mask pair into a 1-donor `CovSummary`. -/
def oneCov (m : Fin 32 × Fin 32) : CovSummary :=
  covAddMask (.cutOnly 0) m.1.val m.2.val

/-- Cut mask induced by a donor subset `S : Finset (Fin q)`. -/
def subsetMc {q : ℕ} (S : Finset (Fin q)) (ms : Fin q → Fin 32 × Fin 32) (u : Fin 5) : Bool :=
  decide (∃ d ∈ S, bitAt (ms d).1.val u = true)

/-- Word-donor sets induced by a donor subset `S : Finset (Fin q)`. -/
def subsetD {q : ℕ} (S : Finset (Fin q)) (ms : Fin q → Fin 32 × Fin 32) (u : Fin 5) :
    Finset (Fin q) :=
  S.filter fun d => bitAt (ms d).2.val u = true

theorem subsetMc_empty {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    subsetMc (∅ : Finset (Fin q)) ms = fun _ => false := by
  funext u; simp [subsetMc]

theorem subsetD_empty {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    subsetD (∅ : Finset (Fin q)) ms = fun _ => ∅ := by
  funext u; simp [subsetD]

theorem subsetMc_univ {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    subsetMc Finset.univ ms = donorsMc (fun d => (ms d).1) := by
  funext u; simp [subsetMc, donorsMc]

theorem subsetD_univ {q : ℕ} (ms : Fin q → Fin 32 × Fin 32) :
    subsetD Finset.univ ms = donorsD (fun d => (ms d).2) := by
  funext u; ext d; simp [subsetD, donorsD]

theorem subsetMc_union {q : ℕ} (S₁ S₂ : Finset (Fin q)) (ms : Fin q → Fin 32 × Fin 32) (u : Fin 5) :
    subsetMc (S₁ ∪ S₂) ms u = (subsetMc S₁ ms u || subsetMc S₂ ms u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [subsetMc, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
  constructor
  · rintro ⟨d, h1 | h2, hb⟩
    · exact Or.inl ⟨d, h1, hb⟩
    · exact Or.inr ⟨d, h2, hb⟩
  · rintro (⟨d, h1, hb⟩ | ⟨d, h2, hb⟩)
    · exact ⟨d, Or.inl h1, hb⟩
    · exact ⟨d, Or.inr h2, hb⟩

theorem subsetD_union {q : ℕ} (S₁ S₂ : Finset (Fin q)) (ms : Fin q → Fin 32 × Fin 32) (u : Fin 5) :
    subsetD (S₁ ∪ S₂) ms u = subsetD S₁ ms u ∪ subsetD S₂ ms u := by
  ext d; simp only [subsetD, Finset.mem_union, Finset.mem_filter]; tauto

theorem oneCov_sound {q : ℕ} (d : Fin q) (ms : Fin q → Fin 32 × Fin 32) :
    (oneCov (ms d)).Sound {d} (subsetMc {d} ms) (subsetD {d} ms) := by
  have hadd := CovSummary.Sound.addFresh (k := q) (S := ∅) (d := d) (Finset.notMem_empty d)
    (mc := fun _ => false) (mc' := fun u => bitAt (ms d).1.val u)
    (D := fun _ => ∅) (D' := fun u => if bitAt (ms d).2.val u then {d} else ∅)
    CovSummary.Sound.zero (mc_d := (ms d).1.val) (mw_d := (ms d).2.val)
    (fun _ h => h)
    (fun u => by
      by_cases hb : bitAt (ms d).2.val u = true
      · simp [hb]
      · simp [hb])
  have hS : insert d (∅ : Finset (Fin q)) = {d} := by ext x; simp
  have hmc : (fun u => false || bitAt (ms d).1.val u) = subsetMc {d} ms := by
    funext u; simp [subsetMc]
  have hD : (fun u => (∅ : Finset (Fin q)) ∪ if bitAt (ms d).2.val u then {d} else ∅) =
      subsetD {d} ms := by
    funext u; ext x
    simp only [Finset.empty_union, subsetD, Finset.mem_filter, Finset.mem_singleton]
    by_cases hx : x = d
    · subst hx
      by_cases hb : bitAt (ms x).2.val u = true <;> simp [hb]
    · by_cases hb : bitAt (ms d).2.val u = true <;> simp [hb, hx]
  rw [hS, hmc, hD] at hadd
  exact hadd

theorem covMerge_sound_subset {q : ℕ} {S₁ S₂ : Finset (Fin q)} (hdisj : Disjoint S₁ S₂)
    {ms : Fin q → Fin 32 × Fin 32} {cs₁ cs₂ : CovSummary}
    (h1 : cs₁.Sound S₁ (subsetMc S₁ ms) (subsetD S₁ ms))
    (h2 : cs₂.Sound S₂ (subsetMc S₂ ms) (subsetD S₂ ms)) :
    (covMerge cs₁ cs₂).Sound (S₁ ∪ S₂) (subsetMc (S₁ ∪ S₂) ms) (subsetD (S₁ ∪ S₂) ms) := by
  have hm := CovSummary.Sound.merge hdisj h1 h2
  have hmc : (fun u => subsetMc S₁ ms u || subsetMc S₂ ms u) = subsetMc (S₁ ∪ S₂) ms :=
    funext fun u => (subsetMc_union S₁ S₂ ms u).symm
  have hD : (fun u => subsetD S₁ ms u ∪ subsetD S₂ ms u) = subsetD (S₁ ∪ S₂) ms :=
    funext fun u => (subsetD_union S₁ S₂ ms u).symm
  rwa [hmc, hD] at hm

/-- Pointwise Disjoint Group Merge Bound: if `cs₁, cs₂` are sound on a partition `S₁ ∪ S₂ = univ`,
    then `blockCovExact ms ≤ covEval (covMerge cs₁ cs₂)`. -/
theorem blockCovExact_le_covMerge {q : ℕ} {S₁ S₂ : Finset (Fin q)}
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ)
    {ms : Fin q → Fin 32 × Fin 32} {cs₁ cs₂ : CovSummary}
    (h1 : cs₁.Sound S₁ (subsetMc S₁ ms) (subsetD S₁ ms))
    (h2 : cs₂.Sound S₂ (subsetMc S₂ ms) (subsetD S₂ ms)) :
    blockCovExact ms ≤ covEval (covMerge cs₁ cs₂) := by
  have hm := covMerge_sound_subset hdisj h1 h2
  rw [hunion, subsetMc_univ, subsetD_univ] at hm
  exact blockCovExact_le_covEval hm

/-! ### 3. Computable `StateVec` Algebra & `VecLe` Helpers -/

/-- Zero donor count vector. -/
def vecZero : StateVec := fun _ => 0

/-- Pointwise addition of two `StateVec` count vectors. -/
def vecAdd (u v : StateVec) : StateVec := fun s => u s + v s

/-- Single-state count vector with `n` donors in state `s`. -/
def vecSingle (s : RState) (n : ℕ) : StateVec := fun r => if r = s then n else 0

/-- Promote `n` donors from `s₁` to `s₂` in count vector `v`. -/
def vecPromote (v : StateVec) (s₁ s₂ : RState) (n : ℕ) : StateVec :=
  fun s => if s = s₂ then (if s = s₁ then v s else v s + n)
           else if s = s₁ then v s - n else v s

/-- Push forward a count vector `v` along a state map `f : RState → RState`. -/
def vecMap (f : RState → RState) (v : StateVec) : StateVec :=
  fun s => ∑ r : RState, if f r = s then v r else 0

/-- Count vector of a finite family of `BlockOut`s. -/
def subCountVec {α : Type*} [Fintype α] (xs : α → BlockOut) : StateVec :=
  fun s => (Finset.univ.filter fun d => (xs d).1 = s).card

theorem vecAdd_comm (u v : StateVec) : vecAdd u v = vecAdd v u :=
  funext fun _ => Nat.add_comm _ _

theorem vecAdd_assoc (u v w : StateVec) : vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) :=
  funext fun _ => Nat.add_assoc _ _ _

theorem vecAdd_zero (u : StateVec) : vecAdd u vecZero = u :=
  funext fun _ => Nat.add_zero _

theorem zero_vecAdd (u : StateVec) : vecAdd vecZero u = u :=
  funext fun _ => Nat.zero_add _

theorem vecStep_add_right {u₁ u₂ : StateVec} (h : VecStep u₁ u₂) (w : StateVec) :
    VecStep (vecAdd u₁ w) (vecAdd u₂ w) := by
  cases h with
  | promote s₁ s₂ hle hpos =>
    have hpos' : 0 < vecAdd u₁ w s₁ := by unfold vecAdd; omega
    have hstep := VecStep.promote (vecAdd u₁ w) s₁ s₂ hle hpos'
    have heq :
        (fun s => if s = s₂ then (if s = s₁ then vecAdd u₁ w s else vecAdd u₁ w s + 1)
                  else if s = s₁ then vecAdd u₁ w s - 1 else vecAdd u₁ w s) =
        vecAdd (fun s => if s = s₂ then (if s = s₁ then u₁ s else u₁ s + 1)
                         else if s = s₁ then u₁ s - 1 else u₁ s) w := by
      funext s
      unfold vecAdd
      dsimp only
      by_cases h2 : s = s₂ <;> by_cases h1 : s = s₁
      · rw [if_pos h2, if_pos h1, if_pos h2, if_pos h1]
      · rw [if_pos h2, if_neg h1, if_pos h2, if_neg h1]; omega
      · rw [if_neg h2, if_pos h1, if_neg h2, if_pos h1]; subst h1; omega
      · rw [if_neg h2, if_neg h1, if_neg h2, if_neg h1]
    rwa [heq] at hstep

theorem vecLe_add_right {u₁ u₂ : StateVec} (h : VecLe u₁ u₂) (w : StateVec) :
    VecLe (vecAdd u₁ w) (vecAdd u₂ w) := by
  induction h with
  | refl => exact vecLe_refl _
  | tail _ hstep ih => exact vecLe_trans ih (.single (vecStep_add_right hstep w))

theorem vecLe_add_left (w : StateVec) {v₁ v₂ : StateVec} (h : VecLe v₁ v₂) :
    VecLe (vecAdd w v₁) (vecAdd w v₂) := by
  rw [vecAdd_comm w v₁, vecAdd_comm w v₂]
  exact vecLe_add_right h w

theorem vecLe_add {u₁ u₂ v₁ v₂ : StateVec} (hu : VecLe u₁ u₂) (hv : VecLe v₁ v₂) :
    VecLe (vecAdd u₁ v₁) (vecAdd u₂ v₂) :=
  vecLe_trans (vecLe_add_right hu v₁) (vecLe_add_left u₂ hv)

theorem vecLe_promote_n (v : StateVec) {s₁ s₂ : RState} (hle : RStateLe s₁ s₂) :
    ∀ n ≤ v s₁, VecLe v (vecPromote v s₁ s₂ n) := by
  intro n
  induction n generalizing v with
  | zero =>
    intro _
    have h0 : vecPromote v s₁ s₂ 0 = v := by
      funext s; unfold vecPromote; split_ifs <;> simp
    rw [h0]; exact vecLe_refl v
  | succ n ih =>
    intro hn
    have hpos : 0 < v s₁ := by omega
    let v1 := vecPromote v s₁ s₂ 1
    have h1 : VecStep v v1 := VecStep.promote v s₁ s₂ hle hpos
    by_cases hsame : s₁ = s₂
    · subst hsame
      have heq : vecPromote v s₁ s₁ (n + 1) = v := by
        funext s; unfold vecPromote; split_ifs <;> simp
      rw [heq]; exact vecLe_refl v
    · have hv1_s1 : v1 s₁ = v s₁ - 1 := by
        simp [v1, vecPromote, hsame]
      have hrec := ih v1 (by omega)
      have hcomp : vecPromote v1 s₁ s₂ n = vecPromote v s₁ s₂ (n + 1) := by
        funext s
        unfold v1 vecPromote
        by_cases h2 : s = s₂ <;> by_cases h1' : s = s₁
        · exact (hsame (h1'.symm.trans h2)).elim
        · rw [if_pos h2, if_neg h1', if_pos h2, if_neg h1', if_pos h2, if_neg h1']; omega
        · rw [if_neg h2, if_pos h1', if_neg h2, if_pos h1', if_neg h2, if_pos h1']; omega
        · rw [if_neg h2, if_neg h1', if_neg h2, if_neg h1', if_neg h2, if_neg h1']
      rw [hcomp] at hrec
      exact vecLe_trans (.single h1) hrec

theorem vecLe_single {s₁ s₂ : RState} (h : RStateLe s₁ s₂) (n : ℕ) :
    VecLe (vecSingle s₁ n) (vecSingle s₂ n) := by
  have hp := vecLe_promote_n (vecSingle s₁ n) h n (by simp [vecSingle])
  have heq : vecPromote (vecSingle s₁ n) s₁ s₂ n = vecSingle s₂ n := by
    funext s
    unfold vecPromote vecSingle
    by_cases h2 : s = s₂ <;> by_cases h1 : s = s₁
    · rw [if_pos h2, if_pos h1, if_pos h1, if_pos h2]
    · rw [if_pos h2, if_neg h1, if_neg h1, if_pos h2]; omega
    · rw [if_neg h2, if_pos h1, if_pos h1, if_neg h2]; omega
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
  rwa [heq] at hp

theorem vecLe_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u w : ι → StateVec) (h : ∀ i ∈ s, VecLe (u i) (w i)) :
    VecLe (fun r => ∑ i ∈ s, u i r) (fun r => ∑ i ∈ s, w i r) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact vecLe_refl _
  | insert a t ha ih =>
    have h1 : (fun r => ∑ i ∈ insert a t, u i r) = vecAdd (u a) (fun r => ∑ i ∈ t, u i r) := by
      funext r; simp [vecAdd, Finset.sum_insert ha]
    have h2 : (fun r => ∑ i ∈ insert a t, w i r) = vecAdd (w a) (fun r => ∑ i ∈ t, w i r) := by
      funext r; simp [vecAdd, Finset.sum_insert ha]
    rw [h1, h2]
    exact vecLe_add (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Any pointwise-increasing state map `f : RState → RState` induces `VecLe v (vecMap f v)`. -/
theorem vecLe_vecMap (f : RState → RState) (hf : ∀ s, RStateLe s (f s)) (v : StateVec) :
    VecLe v (vecMap f v) := by
  have h1 : v = fun s => ∑ r : RState, vecSingle r (v r) s := by
    funext s; simp [vecSingle]
  have h2 : vecMap f v = fun s => ∑ r : RState, vecSingle (f r) (v r) s := by
    funext s
    unfold vecMap vecSingle
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases he : f r = s
    · simp [he]
    · simp [he, Ne.symm he]
  rw [h2]
  conv_lhs => rw [h1]
  exact vecLe_finset_sum Finset.univ (fun r => vecSingle r (v r)) (fun r => vecSingle (f r) (v r))
    fun r _ => vecLe_single (hf r) (v r)

/-- Computable `Bool` relation matching `RStateLe` on all 17 `RState`s. -/
def rstateLeBool (s₁ s₂ : RState) : Bool :=
  if s₁ == s₂ then true
  else match s₁, s₂ with
  | _, .ON_P => true
  | .ON_0, .ON_W => true
  | .FAR, .W2L | .FAR, .W2 | .FAR, .W1_W | .FAR, .S1_W | .FAR, .C4_1W | .FAR, .C4_2
  | .FAR, .MAX | .FAR, .ON_W => true
  | .W2L, .W2 | .W2L, .W1_W | .W2L, .S1_W | .W2L, .C4_1W | .W2L, .C4_2
  | .W2L, .MAX | .W2L, .ON_W => true
  | .W2, .W1_W | .W2, .S1_W | .W2, .C4_1W | .W2, .C4_2 | .W2, .MAX | .W2, .ON_W => true
  | .W1_a, .W1_W | .W1_a, .S1_W | .W1_a, .C4_1W | .W1_a, .C4_2 | .W1_a, .MAX | .W1_a, .ON_W => true
  | .W1_b, .W1_W | .W1_b, .S1_W | .W1_b, .C4_1W | .W1_b, .C4_2 | .W1_b, .MAX | .W1_b, .ON_W => true
  | .W1_W, .S1_W | .W1_W, .C4_1W | .W1_W, .C4_2 | .W1_W, .MAX | .W1_W, .ON_W => true
  | .S1_a, .S1_W | .S1_a, .C4_1W | .S1_a, .MAX | .S1_a, .ON_W => true
  | .S1_b, .S1_W | .S1_b, .C4_1W | .S1_b, .MAX | .S1_b, .ON_W => true
  | .S1_W, .C4_1W | .S1_W, .MAX | .S1_W, .ON_W => true
  | .C4_1, .C4_1W | .C4_1, .MAX => true
  | .C4_1W, .MAX => true
  | .C4_2, .MAX => true
  | _, _ => false

theorem rstateLe_of_bool {s₁ s₂ : RState} (h : rstateLeBool s₁ s₂ = true) : RStateLe s₁ s₂ := by
  have hfar_w2 : RStateLe .FAR .W2 := rstateLe_trans rstateLe_far_w2l rstateLe_w2l_w2
  have hfar_w1W : RStateLe .FAR .W1_W := rstateLe_trans hfar_w2 rstateLe_w2_w1W
  have hw2l_w1W : RStateLe .W2L .W1_W := rstateLe_trans rstateLe_w2l_w2 rstateLe_w2_w1W
  have h_w1W_all : ∀ {s}, RStateLe s .W1_W →
      RStateLe s .S1_W ∧ RStateLe s .C4_1W ∧ RStateLe s .C4_2 ∧
      RStateLe s .MAX ∧ RStateLe s .ON_W ∧ RStateLe s .ON_P := fun hs =>
    ⟨rstateLe_trans hs rstateLe_w1W_s1W,
     rstateLe_trans (rstateLe_trans hs rstateLe_w1W_s1W) rstateLe_s1W_c41W,
     rstateLe_trans hs rstateLe_w1W_c42,
     rstateLe_trans hs rstateLe_w1W_max,
     rstateLe_trans hs rstateLe_w1W_onW,
     rstateLe_trans hs rstateLe_w1W_onP⟩
  have h_s1W_all : ∀ {s}, RStateLe s .S1_W →
      RStateLe s .C4_1W ∧ RStateLe s .MAX ∧ RStateLe s .ON_W ∧ RStateLe s .ON_P := fun hs =>
    ⟨rstateLe_trans hs rstateLe_s1W_c41W,
     rstateLe_trans hs rstateLe_s1W_max,
     rstateLe_trans hs rstateLe_s1W_onW,
     rstateLe_trans hs rstateLe_s1W_onP⟩
  cases s₁ <;> cases s₂ <;> simp [rstateLeBool] at h
  · exact rstateLe_refl _
  · exact rstateLe_on0_onW
  · exact rstateLe_on0_onP
  · exact rstateLe_refl _
  · exact (h_w1W_all hfar_w1W).2.2.2.2.1
  · exact (h_w1W_all hfar_w1W).1
  · exact hfar_w1W
  · exact rstateLe_far_w2l
  · exact hfar_w2
  · exact (h_w1W_all hfar_w1W).2.2.1
  · exact (h_w1W_all hfar_w1W).2.2.2.1
  · exact (h_w1W_all hfar_w1W).2.2.2.2.2
  · exact (h_w1W_all hfar_w1W).2.1
  · exact rstateLe_refl _
  · exact (h_s1W_all rstateLe_s1a_s1W).2.2.1
  · exact rstateLe_s1a_s1W
  · exact (h_s1W_all rstateLe_s1a_s1W).2.1
  · exact (h_s1W_all rstateLe_s1a_s1W).2.2.2
  · exact (h_s1W_all rstateLe_s1a_s1W).1
  · exact rstateLe_refl _
  · exact (h_s1W_all rstateLe_s1b_s1W).2.2.1
  · exact rstateLe_s1b_s1W
  · exact (h_s1W_all rstateLe_s1b_s1W).2.1
  · exact (h_s1W_all rstateLe_s1b_s1W).2.2.2
  · exact (h_s1W_all rstateLe_s1b_s1W).1
  · exact rstateLe_refl _
  · exact rstateLe_onW_onP
  · exact rstateLe_s1W_onW
  · exact rstateLe_refl _
  · exact rstateLe_s1W_max
  · exact rstateLe_s1W_onP
  · exact rstateLe_s1W_c41W
  · exact (h_w1W_all rstateLe_w1a_w1W).2.2.2.2.1
  · exact (h_w1W_all rstateLe_w1a_w1W).1
  · exact rstateLe_refl _
  · exact rstateLe_w1a_w1W
  · exact (h_w1W_all rstateLe_w1a_w1W).2.2.1
  · exact (h_w1W_all rstateLe_w1a_w1W).2.2.2.1
  · exact (h_w1W_all rstateLe_w1a_w1W).2.2.2.2.2
  · exact (h_w1W_all rstateLe_w1a_w1W).2.1
  · exact (h_w1W_all rstateLe_w1b_w1W).2.2.2.2.1
  · exact (h_w1W_all rstateLe_w1b_w1W).1
  · exact rstateLe_refl _
  · exact rstateLe_w1b_w1W
  · exact (h_w1W_all rstateLe_w1b_w1W).2.2.1
  · exact (h_w1W_all rstateLe_w1b_w1W).2.2.2.1
  · exact (h_w1W_all rstateLe_w1b_w1W).2.2.2.2.2
  · exact (h_w1W_all rstateLe_w1b_w1W).2.1
  · exact rstateLe_w1W_onW
  · exact rstateLe_w1W_s1W
  · exact rstateLe_refl _
  · exact rstateLe_w1W_c42
  · exact rstateLe_w1W_max
  · exact rstateLe_w1W_onP
  · exact rstateLe_trans rstateLe_w1W_s1W rstateLe_s1W_c41W
  · exact (h_w1W_all hw2l_w1W).2.2.2.2.1
  · exact (h_w1W_all hw2l_w1W).1
  · exact hw2l_w1W
  · exact rstateLe_refl _
  · exact rstateLe_w2l_w2
  · exact (h_w1W_all hw2l_w1W).2.2.1
  · exact (h_w1W_all hw2l_w1W).2.2.2.1
  · exact (h_w1W_all hw2l_w1W).2.2.2.2.2
  · exact (h_w1W_all hw2l_w1W).2.1
  · exact (h_w1W_all rstateLe_w2_w1W).2.2.2.2.1
  · exact (h_w1W_all rstateLe_w2_w1W).1
  · exact rstateLe_w2_w1W
  · exact rstateLe_refl _
  · exact (h_w1W_all rstateLe_w2_w1W).2.2.1
  · exact (h_w1W_all rstateLe_w2_w1W).2.2.2.1
  · exact (h_w1W_all rstateLe_w2_w1W).2.2.2.2.2
  · exact (h_w1W_all rstateLe_w2_w1W).2.1
  · exact rstateLe_refl _
  · exact rstateLe_c41_max
  · exact rstateLe_c41_onP
  · exact rstateLe_c41_c41W
  · exact rstateLe_refl _
  · exact rstateLe_c42_max
  · exact rstateLe_c42_onP
  · exact rstateLe_refl _
  · exact rstateLe_max_onP
  · exact rstateLe_refl _
  · exact rstateLe_adj1_onP
  · exact rstateLe_refl _
  · exact rstateLe_c41W_max
  · exact rstateLe_c41W_onP
  · exact rstateLe_refl _

/-- Apply a certified sequence of promotions `(s₁, s₂, n)` to `v`, checking soundness at each step. -/
def applyMoves (v : StateVec) : List (RState × RState × ℕ) → Option StateVec
  | [] => some v
  | (s₁, s₂, n) :: rest =>
      if rstateLeBool s₁ s₂ && decide (n ≤ v s₁) then
        applyMoves (vecPromote v s₁ s₂ n) rest
      else none

/-- Computable certificate checker verifying `VecLe v w` via an explicit list of promotions. -/
def projCheck (v w : StateVec) (moves : List (RState × RState × ℕ)) : Bool :=
  match applyMoves v moves with
  | some v' => (List.finRange 17).all fun i => decide (v' (RState.ofFin i) = w (RState.ofFin i))
  | none => false

theorem vecLe_of_applyMoves {v w : StateVec} {moves : List (RState × RState × ℕ)}
    (h : applyMoves v moves = some w) : VecLe v w := by
  induction moves generalizing v with
  | nil =>
    simp only [applyMoves, Option.some.injEq] at h
    subst h; exact vecLe_refl v
  | cons mv rest ih =>
    rcases mv with ⟨s₁, s₂, n⟩
    unfold applyMoves at h
    split_ifs at h with hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact vecLe_trans (vecLe_promote_n v (rstateLe_of_bool hc.1) n hc.2) (ih h)

theorem vecLe_of_projCheck {v w : StateVec} {moves : List (RState × RState × ℕ)}
    (h : projCheck v w moves = true) : VecLe v w := by
  unfold projCheck at h
  cases hm : applyMoves v moves with
  | none => rw [hm] at h; simp at h
  | some v' =>
    rw [hm] at h
    have heq : v' = w := by
      funext s
      have hall := (List.all_eq_true.mp h) (RState.toFin s) (List.mem_finRange _)
      have hinv : RState.ofFin (RState.toFin s) = s := RState.equivFin.left_inv s
      rw [hinv] at hall
      exact of_decide_eq_true hall
    rw [← heq]
    exact vecLe_of_applyMoves hm

/-! ### 4. Multi-Donor Group Convolution, `FAR` Stay/Leave Binomial Split, & `covEvalNat` -/

/-- Splitting `Fin q → α` along a partition `S₁ ∪ S₂ = Finset.univ` (`Disjoint S₁ S₂`). -/
def splitPartition {α : Type*} {q : ℕ} {S₁ S₂ : Finset (Fin q)}
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ) :
    (Fin q → α) ≃ (S₁ → α) × (S₂ → α) where
  toFun xs := (fun d => xs d.val, fun d => xs d.val)
  invFun p i :=
    if h1 : i ∈ S₁ then p.1 ⟨i, h1⟩
    else p.2 ⟨i, by
      have hu : i ∈ S₁ ∪ S₂ := hunion ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hu).resolve_left h1⟩
  left_inv xs := by
    funext i
    by_cases h1 : i ∈ S₁ <;> simp [h1]
  right_inv p := by
    apply Prod.ext <;> funext d
    · simp [d.property]
    · have hnot : d.val ∉ S₁ := Finset.disjoint_right.mp hdisj d.property
      simp [hnot]

theorem countVec_splitPartition {q : ℕ} {S₁ S₂ : Finset (Fin q)}
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ) (xs : Fin q → BlockOut) :
    countVec (fun d => (xs d).1) =
      vecAdd (subCountVec (fun d : S₁ => xs d.val)) (subCountVec (fun d : S₂ => xs d.val)) := by
  funext s
  unfold countVec vecAdd subCountVec
  have hf1 : (Finset.univ.filter fun d : S₁ => (xs d.val).1 = s).card =
      (S₁.filter fun d => (xs d).1 = s).card := by
    refine Finset.card_bij (fun d _ => d.val)
      (fun d hd => Finset.mem_filter.mpr ⟨d.property, (Finset.mem_filter.mp hd).2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun d hd => ⟨⟨d, (Finset.mem_filter.mp hd).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, rfl⟩)
  have hf2 : (Finset.univ.filter fun d : S₂ => (xs d.val).1 = s).card =
      (S₂.filter fun d => (xs d).1 = s).card := by
    refine Finset.card_bij (fun d _ => d.val)
      (fun d hd => Finset.mem_filter.mpr ⟨d.property, (Finset.mem_filter.mp hd).2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun d hd => ⟨⟨d, (Finset.mem_filter.mp hd).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, rfl⟩)
  rw [hf1, hf2, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj), ← Finset.filter_union, hunion]

theorem prod_splitPartition {q : ℕ} {S₁ S₂ : Finset (Fin q)}
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ) (f : Fin q → ℚ) :
    ∏ d : Fin q, f d = (∏ d : S₁, f d.val) * (∏ d : S₂, f d.val) := by
  have hp1 : ∏ d : S₁, f d.val = ∏ d ∈ S₁, f d :=
    Finset.prod_attach S₁ f
  have hp2 : ∏ d : S₂, f d.val = ∏ d ∈ S₂, f d :=
    Finset.prod_attach S₂ f
  rw [hp1, hp2, ← Finset.prod_union hdisj, hunion]

/-- **Disjoint Donor Group Merge Theorem (`sum_prod_cov_le_merge`)**:
    Factors a `q`-donor 1-block sum across any partition `S₁ ∪ S₂ = univ`, bounding
    `blockCovExact` by `covEval (covMerge cs₁ cs₂)` and summing count vectors via `vecAdd`. -/
theorem sum_prod_cov_le_merge {q : ℕ} {S₁ S₂ : Finset (Fin q)}
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ)
    (w : Fin q → BlockOut → ℚ) (hw : ∀ d x, 0 ≤ w d x)
    (cs₁ : (S₁ → Fin 32 × Fin 32) → CovSummary)
    (cs₂ : (S₂ → Fin 32 × Fin 32) → CovSummary)
    (h1 : ∀ ms : Fin q → Fin 32 × Fin 32,
      (cs₁ (fun d => ms d.val)).Sound S₁ (subsetMc S₁ ms) (subsetD S₁ ms))
    (h2 : ∀ ms : Fin q → Fin 32 × Fin 32,
      (cs₂ (fun d => ms d.val)).Sound S₂ (subsetMc S₂ ms) (subsetD S₂ ms))
    (V : StateVec → ℚ) (hV : ∀ v, 0 ≤ V v) :
    ∑ xs : Fin q → BlockOut,
      (∏ d : Fin q, w d (xs d)) *
        (blockCovExact (fun d => (xs d).2) * V (countVec (fun d => (xs d).1))) ≤
    ∑ xs₁ : S₁ → BlockOut, ∑ xs₂ : S₂ → BlockOut,
      ((∏ d : S₁, w d.val (xs₁ d)) * (∏ d : S₂, w d.val (xs₂ d))) *
        (covEval (covMerge (cs₁ (fun d => (xs₁ d).2)) (cs₂ (fun d => (xs₂ d).2))) *
          V (vecAdd (subCountVec xs₁) (subCountVec xs₂))) := by
  let e := splitPartition (α := BlockOut) hdisj hunion
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun xs₁ _ => Finset.sum_le_sum fun xs₂ _ => ?_
  set xs := e.symm (xs₁, xs₂)
  have hfst : (fun d : S₁ => xs d.val) = xs₁ := congrArg Prod.fst (e.apply_symm_apply (xs₁, xs₂))
  have hsnd : (fun d : S₂ => xs d.val) = xs₂ := congrArg Prod.snd (e.apply_symm_apply (xs₁, xs₂))
  have hprod : (∏ d : Fin q, w d (xs d)) =
      (∏ d : S₁, w d.val (xs₁ d)) * (∏ d : S₂, w d.val (xs₂ d)) := by
    rw [prod_splitPartition hdisj hunion (fun d => w d (xs d))]
    have p1 : (fun d : S₁ => w d.val (xs d.val)) = fun d : S₁ => w d.val (xs₁ d) := by
      funext d; rw [congrFun hfst d]
    have p2 : (fun d : S₂ => w d.val (xs d.val)) = fun d : S₂ => w d.val (xs₂ d) := by
      funext d; rw [congrFun hsnd d]
    rw [p1, p2]
  have hcnt : countVec (fun d => (xs d).1) = vecAdd (subCountVec xs₁) (subCountVec xs₂) := by
    rw [countVec_splitPartition hdisj hunion xs, hfst, hsnd]
  have hcov : blockCovExact (fun d => (xs d).2) ≤
      covEval (covMerge (cs₁ (fun d => (xs₁ d).2)) (cs₂ (fun d => (xs₂ d).2))) := by
    have h1' := h1 (fun d => (xs d).2)
    have h2' := h2 (fun d => (xs d).2)
    have m1 : (fun d : S₁ => (xs d.val).2) = fun d : S₁ => (xs₁ d).2 := by
      funext d; rw [congrFun hfst d]
    have m2 : (fun d : S₂ => (xs d.val).2) = fun d : S₂ => (xs₂ d).2 := by
      funext d; rw [congrFun hsnd d]
    rw [m1] at h1'; rw [m2] at h2'
    exact blockCovExact_le_covMerge hdisj hunion h1' h2'
  rw [hprod, hcnt]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Finset.prod_nonneg fun d _ => hw _ _) (Finset.prod_nonneg fun d _ => hw _ _))
  exact mul_le_mul_of_nonneg_right hcov (hV _)

/-- Last-block Disjoint Donor Group Merge Theorem (over `Fin 32 × Fin 32`). -/
theorem sum_prod_last_cov_le_merge {q : ℕ} {S₁ S₂ : Finset (Fin q)}
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = Finset.univ)
    (w : Fin q → Fin 32 × Fin 32 → ℚ) (hw : ∀ d x, 0 ≤ w d x)
    (cs₁ : (S₁ → Fin 32 × Fin 32) → CovSummary)
    (cs₂ : (S₂ → Fin 32 × Fin 32) → CovSummary)
    (h1 : ∀ ms : Fin q → Fin 32 × Fin 32,
      (cs₁ (fun d => ms d.val)).Sound S₁ (subsetMc S₁ ms) (subsetD S₁ ms))
    (h2 : ∀ ms : Fin q → Fin 32 × Fin 32,
      (cs₂ (fun d => ms d.val)).Sound S₂ (subsetMc S₂ ms) (subsetD S₂ ms)) :
    ∑ ms : Fin q → Fin 32 × Fin 32,
      (∏ d : Fin q, w d (ms d)) * blockCovExact ms ≤
    ∑ ms₁ : S₁ → Fin 32 × Fin 32, ∑ ms₂ : S₂ → Fin 32 × Fin 32,
      ((∏ d : S₁, w d.val (ms₁ d)) * (∏ d : S₂, w d.val (ms₂ d))) *
        covEval (covMerge (cs₁ ms₁) (cs₂ ms₂)) := by
  let e := splitPartition (α := Fin 32 × Fin 32) hdisj hunion
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun ms₁ _ => Finset.sum_le_sum fun ms₂ _ => ?_
  set ms := e.symm (ms₁, ms₂)
  have hfst : (fun d : S₁ => ms d.val) = ms₁ := congrArg Prod.fst (e.apply_symm_apply (ms₁, ms₂))
  have hsnd : (fun d : S₂ => ms d.val) = ms₂ := congrArg Prod.snd (e.apply_symm_apply (ms₁, ms₂))
  have hprod : (∏ d : Fin q, w d (ms d)) =
      (∏ d : S₁, w d.val (ms₁ d)) * (∏ d : S₂, w d.val (ms₂ d)) := by
    rw [prod_splitPartition hdisj hunion (fun d => w d (ms d))]
    have p1 : (fun d : S₁ => w d.val (ms d.val)) = fun d : S₁ => w d.val (ms₁ d) := by
      funext d; rw [congrFun hfst d]
    have p2 : (fun d : S₂ => w d.val (ms d.val)) = fun d : S₂ => w d.val (ms₂ d) := by
      funext d; rw [congrFun hsnd d]
    rw [p1, p2]
  have h1' := h1 ms
  have h2' := h2 ms
  rw [hfst] at h1'; rw [hsnd] at h2'
  rw [hprod]
  exact mul_le_mul_of_nonneg_left (blockCovExact_le_covMerge hdisj hunion h1' h2')
    (mul_nonneg (Finset.prod_nonneg fun d _ => hw _ _) (Finset.prod_nonneg fun d _ => hw _ _))

/-! #### `FAR` Stay/Leave Binomial Split + Jump-Cap Tail (`far_split_le_jumpCap`) -/

/-- The unique no-hit, no-mask outcome for a `.FAR` donor. -/
def farStayOut : BlockOut := (.FAR, (0, 0))

/-- Exact probability that a `.FAR` donor stays in `.FAR` with zero `(mc, mw)` masks. -/
def farStayProb : ℚ := blockProb .FAR farStayOut

/-- Leave probability kernel for a `.FAR` donor (supported on `x ≠ farStayOut`). -/
def farLeaveProb (x : BlockOut) : ℚ :=
  if x = farStayOut then 0 else blockProb .FAR x

/-- On-path predicate on block-boundary states `{ON_0, ON_W, ON_P}`. -/
def isOnRState : RState → Bool
  | .ON_0 | .ON_W | .ON_P => true
  | _ => false

/-- Total leave probability mass `1 - farStayProb` for a `.FAR` donor. -/
def farLeaveMass : ℚ := ∑ x : BlockOut, farLeaveProb x

/-- Leave mass landing in `{ON_0, ON_W, ON_P}`. -/
def farLeaveOnMass : ℚ := ∑ x : BlockOut, if isOnRState x.1 then farLeaveProb x else 0

/-- Leave mass landing outside `{ON_0, ON_W, ON_P}`. -/
def farLeaveOffMass : ℚ := ∑ x : BlockOut, if isOnRState x.1 then 0 else farLeaveProb x

theorem farStayProb_nonneg : 0 ≤ farStayProb := blockProb_nonneg .FAR farStayOut

theorem farLeaveProb_nonneg (x : BlockOut) : 0 ≤ farLeaveProb x := by
  unfold farLeaveProb
  split_ifs
  · exact le_rfl
  · exact blockProb_nonneg .FAR x

theorem farStay_add_leave : farStayProb + farLeaveMass = 1 := by
  have htot : ∑ x : BlockOut, blockProb .FAR x = 1 := by
    have h := blockEval_eq_sum_blockProb .FAR (fun _ => 1)
    simp only [blockEval_const_one, mul_one] at h
    exact h.symm
  have h1 : farStayProb = ∑ x : BlockOut, if x = farStayOut then blockProb .FAR x else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ farStayOut, if_pos (Finset.mem_univ _)]
    rfl
  rw [h1, farLeaveMass, ← Finset.sum_add_distrib, ← htot]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold farLeaveProb
  by_cases hx : x = farStayOut <;> simp [hx]

theorem farLeaveOn_add_off : farLeaveOnMass + farLeaveOffMass = farLeaveMass := by
  unfold farLeaveOnMass farLeaveOffMass farLeaveMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases isOnRState x.1 <;> simp

private theorem bktOf_ne_adj1 (u : Fin 5) : bktOf u ≠ .ofR .ADJ1 := by
  unfold bktOf; split <;> decide

private theorem stepPMF_ne_adj1 (u : Fin 5) {st : StepState} (hne : st ≠ .ofR .ADJ1) :
    ∀ e ∈ stepPMF u st, e.1 ≠ .ofR .ADJ1 := by
  cases st with
  | ofR r =>
    cases r with
    | ADJ1 => exact (hne rfl).elim
    | ON_0 =>
      intro e he
      simp only [stepPMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · decide
      · exact bktOf_ne_adj1 u
    | ON_W | ON_P | S1_a | S1_b | C4_1 =>
      intro e he
      simp only [stepPMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    | FAR | W2L | W2 | W1_a | W1_b | W1_W | S1_W =>
      intro e he
      simp only [stepPMF, sandwichPMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only; first | decide | exact bktOf_ne_adj1 u
    | C4_1W | C4_2 | MAX =>
      intro e he
      simp only [stepPMF, collapsePMF, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  | C2_0a | C2_0b | C4_0 =>
    intro e he
    simp only [stepPMF, List.mem_singleton] at he
    subst he; decide
  | C2_W | C4_IN =>
    intro e he
    simp only [stepPMF, collapsePMF, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem intraPMFFrom_ne_adj1 :
    ∀ (k : ℕ) (u : Fin 5) {cur : List ((StepState × Fin 32 × Fin 32) × ℚ)},
      (∀ e ∈ cur, e.1.1 ≠ .ofR .ADJ1) → ∀ e ∈ intraPMFFrom k u cur, e.1.1 ≠ .ofR .ADJ1
  | 0, _, _, hcur => hcur
  | k + 1, u, _, hcur => by
    apply intraPMFFrom_ne_adj1 k (nextU u)
    apply aggList_mem_fst (P := fun x : StepState × Fin 32 × Fin 32 => x.1 ≠ .ofR .ADJ1)
    intro e he
    unfold intraStepRaw at he
    rw [List.mem_flatMap] at he
    obtain ⟨⟨⟨st, mc, mw⟩, pr⟩, hmem, hmap⟩ := he
    rw [List.mem_map] at hmap
    obtain ⟨step, hstep, rfl⟩ := hmap
    exact stepPMF_ne_adj1 u (hcur _ hmem) step hstep

/-- No non-`ADJ1` state (in particular `.FAR`) can ever reach `.ADJ1` at the end of a block. -/
theorem blockProb_adj1_zero {s : RState} (hs : s ≠ .ADJ1) (m : Fin 32 × Fin 32) :
    blockProb s (.ADJ1, m) = 0 := by
  have hsum0 : ∑ x : BlockOut, blockProb s x * (if x.1 = .ADJ1 then (1 : ℚ) else 0) = 0 := by
    rw [sum_blockProb_eq_list]
    have hno : ∀ e ∈ blockPMFList s, e.1.1 ≠ .ADJ1 := by
      apply aggList_mem_fst (P := fun x : BlockOut => x.1 ≠ .ADJ1)
      intro e he
      rw [List.mem_map] at he
      obtain ⟨⟨⟨stF, m'⟩, pr⟩, hmem, rfl⟩ := he
      have hne := intraPMFFrom_ne_adj1 5 0
        (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact fun h => hs (by cases h; rfl))
        _ hmem
      cases stF with
      | ofR r => cases r <;> simp [endState] at hne ⊢
      | C2_0a | C2_0b | C2_W | C4_0 | C4_IN => simp [endState]
    have hzero : ∀ e ∈ blockPMFList s, e.2 * (if e.1.1 = .ADJ1 then (1 : ℚ) else 0) = 0 := by
      intro e he
      rw [if_neg (hno e he), mul_zero]
    exact List.sum_eq_zero (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact hzero e he)
  have hge := Finset.single_le_sum
    (f := fun x : BlockOut => blockProb s x * if x.1 = .ADJ1 then (1 : ℚ) else 0)
    (fun x _ => mul_nonneg (blockProb_nonneg s x) (by split_ifs <;> norm_num))
    (Finset.mem_univ (.ADJ1, m))
  simp only [↓reduceIte, mul_one] at hge
  linarith [blockProb_nonneg s (.ADJ1, m)]

/-- Every non-`ADJ1` state sits below `.ON_P` (if on-path) or below `.MAX` (if off-path). -/
theorem rstate_le_max_or_onP {r : RState} (hne : r ≠ .ADJ1) :
    if isOnRState r then RStateLe r .ON_P else RStateLe r .MAX := by
  cases r with
  | ADJ1 => exact (hne rfl).elim
  | ON_0 => exact rstateLe_on0_onP
  | ON_W => exact rstateLe_onW_onP
  | ON_P => exact rstateLe_refl .ON_P
  | FAR => exact rstateLe_of_bool (by decide)
  | S1_a => exact rstateLe_of_bool (by decide)
  | S1_b => exact rstateLe_of_bool (by decide)
  | S1_W => exact rstateLe_s1W_max
  | W1_a => exact rstateLe_of_bool (by decide)
  | W1_b => exact rstateLe_of_bool (by decide)
  | W1_W => exact rstateLe_w1W_max
  | W2L => exact rstateLe_of_bool (by decide)
  | W2 => exact rstateLe_w2_max
  | C4_1 => exact rstateLe_c41_max
  | C4_2 => exact rstateLe_c42_max
  | MAX => exact rstateLe_refl .MAX
  | C4_1W => exact rstateLe_c41W_max

/-- Pad `k` leaving `BlockOut`s into `Fin nf → BlockOut` by putting `farStayOut` on indices `≥ k`. -/
def padFar {nf k : ℕ} (ys : Fin k → BlockOut) : Fin nf → BlockOut :=
  fun d => if h : d.val < k then ys ⟨d.val, h⟩ else farStayOut

/-- Count vector with `nu` copies of `.ON_P` and `nf - nu` copies of `.MAX`. -/
def vecMaxOnP (nf nu : ℕ) : StateVec :=
  vecAdd (vecSingle .MAX (nf - nu)) (vecSingle .ON_P nu)

/-- Exact count of non-`ADJ1` outcomes bounded by `vecMaxOnP nf nu`, where `nu` is the count of ON outcomes. -/
theorem countVec_le_vecMaxOnP {nf : ℕ} (xs : Fin nf → BlockOut)
    (hnadj : ∀ d, (xs d).1 ≠ .ADJ1) :
    VecLe (countVec (fun d => (xs d).1))
      (vecMaxOnP nf (Finset.univ.filter fun d : Fin nf => isOnRState (xs d).1 = true).card) := by
  let f : RState → RState := fun r => if isOnRState r then .ON_P else .MAX
  have h1 : VecLe (countVec (fun d => (xs d).1))
      (fun r => ∑ s : RState, if f s = r then countVec (fun d => (xs d).1) s else 0) := by
    have hstep : ∀ s : RState,
        VecLe (vecSingle s (countVec (fun d => (xs d).1) s))
          (vecSingle (f s) (countVec (fun d => (xs d).1) s)) := by
      intro s
      by_cases hs : s = .ADJ1
      · subst hs
        have h0 : countVec (fun d => (xs d).1) .ADJ1 = 0 := by
          unfold countVec
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro d _; exact hnadj d
        have hv0 : vecSingle .ADJ1 0 = vecSingle (f .ADJ1) 0 := by
          funext r; simp [vecSingle]
        rw [h0, hv0]; exact vecLe_refl _
      · have hle : RStateLe s (f s) := by
          unfold f
          have := rstate_le_max_or_onP hs
          cases hon : isOnRState s <;> simpa [hon] using this
        exact vecLe_single hle _
    have hl : countVec (fun d => (xs d).1) =
        fun r => ∑ s : RState, vecSingle s (countVec (fun d => (xs d).1) s) r := by
      funext r; simp [vecSingle]
    have hr : (fun r => ∑ s : RState, if f s = r then countVec (fun d => (xs d).1) s else 0) =
        fun r => ∑ s : RState, vecSingle (f s) (countVec (fun d => (xs d).1) s) r := by
      funext r
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold vecSingle
      by_cases h : f s = r
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hr]
    conv_lhs => rw [hl]
    exact vecLe_finset_sum Finset.univ _ _ fun s _ => hstep s
  have heq : (fun r => ∑ s : RState, if f s = r then countVec (fun d => (xs d).1) s else 0) =
      vecMaxOnP nf (Finset.univ.filter fun d : Fin nf => isOnRState (xs d).1 = true).card := by
    let nu := (Finset.univ.filter fun d : Fin nf => isOnRState (xs d).1 = true).card
    have hon_sum : (∑ s : RState, if isOnRState s = true then countVec (fun d => (xs d).1) s else 0) = nu := by
      have hcard : ∀ s : RState,
          (if isOnRState s = true then countVec (fun d => (xs d).1) s else 0) =
          ∑ d : Fin nf, if (xs d).1 = s ∧ isOnRState (xs d).1 = true then 1 else 0 := by
        intro s
        by_cases hs : isOnRState s = true
        · simp only [hs, ↓reduceIte, countVec, Finset.card_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases he : (xs d).1 = s <;> simp [he, hs]
        · rw [if_neg hs]
          symm
          refine Finset.sum_eq_zero fun d _ => ?_
          split_ifs with h
          · exact (hs (h.1 ▸ h.2)).elim
          · rfl
      simp_rw [hcard]
      rw [Finset.sum_comm]
      simp only [nu, Finset.card_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : isOnRState (xs d).1 = true
      · simp [hd]
      · simp [hd]
    have htot : (∑ s : RState, countVec (fun d => (xs d).1) s) = nf := sum_countVec _
    have hoff_sum : (∑ s : RState, if isOnRState s = true then 0 else countVec (fun d => (xs d).1) s) =
        nf - nu := by
      have hadd : (∑ s : RState, if isOnRState s = true then countVec (fun d => (xs d).1) s else 0) +
          (∑ s : RState, if isOnRState s = true then 0 else countVec (fun d => (xs d).1) s) = nf := by
        rw [← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl fun s _ => by split_ifs <;> simp).trans htot
      omega
    funext r
    unfold vecMaxOnP vecAdd vecSingle
    cases r with
    | ON_P =>
      simp only [↓reduceIte, show (.ON_P : RState) ≠ .MAX by decide, zero_add]
      have : ∀ s : RState, (f s = .ON_P) ↔ (isOnRState s = true) := by
        intro s; unfold f; cases isOnRState s <;> decide
      simp_rw [this]
      exact hon_sum
    | MAX =>
      simp only [↓reduceIte, show (.MAX : RState) ≠ .ON_P by decide, add_zero]
      have : ∀ s : RState, (f s = .MAX) ↔ ¬ (isOnRState s = true) := by
        intro s; unfold f; cases isOnRState s <;> decide
      simp_rw [this]
      have hflip : (∑ s : RState, if ¬ isOnRState s = true then countVec (fun d => (xs d).1) s else 0) =
          ∑ s : RState, if isOnRState s = true then 0 else countVec (fun d => (xs d).1) s :=
        Finset.sum_congr rfl fun s _ => by by_cases h : isOnRState s = true <;> simp [h]
      rw [hflip]
      exact hoff_sum
    | ON_0 | FAR | S1_a | S1_b | ON_W | S1_W | W1_a | W1_b | W1_W | W2L | W2 | C4_1 | C4_2 | ADJ1 | C4_1W =>
      simp only [reduceCtorEq, ↓reduceIte, add_zero]
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with hf
      · unfold f at hf; cases h : isOnRState s <;> simp [h] at hf
      · rfl
  rwa [heq] at h1

private theorem sum_leave_on_binom {k : ℕ} (ceilVal : ℕ → ℚ) :
    ∑ ys : Fin k → BlockOut,
      (∏ d : Fin k, farLeaveProb (ys d)) *
        ceilVal (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true).card =
    ∑ nu ∈ Finset.range (k + 1),
      (Nat.choose k nu : ℚ) * farLeaveOnMass ^ nu * farLeaveOffMass ^ (k - nu) * ceilVal nu := by
  have hgroup :
      ∑ ys : Fin k → BlockOut,
        (∏ d : Fin k, farLeaveProb (ys d)) *
          ceilVal (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true).card =
      ∑ U : Finset (Fin k),
        (∑ ys : Fin k → BlockOut,
          if (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true) = U
          then ∏ d : Fin k, farLeaveProb (ys d) else 0) * ceilVal U.card := by
    have h1 : ∀ ys : Fin k → BlockOut,
        (∏ d : Fin k, farLeaveProb (ys d)) *
          ceilVal (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true).card =
        ∑ U : Finset (Fin k),
          (if (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true) = U
           then ∏ d : Fin k, farLeaveProb (ys d) else 0) * ceilVal U.card := by
      intro ys
      rw [Finset.sum_eq_single (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true)]
      · simp
      · intro U _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_mul]
  rw [hgroup]
  have hU : ∀ U : Finset (Fin k),
      (∑ ys : Fin k → BlockOut,
        if (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true) = U
        then ∏ d : Fin k, farLeaveProb (ys d) else 0) =
      farLeaveOnMass ^ U.card * farLeaveOffMass ^ (k - U.card) := by
    intro U
    have hprod_eq : ∀ ys : Fin k → BlockOut,
        (if (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true) = U
         then ∏ d : Fin k, farLeaveProb (ys d) else 0) =
        ∏ d : Fin k, (if d ∈ U then (if isOnRState (ys d).1 = true then farLeaveProb (ys d) else 0)
                      else (if isOnRState (ys d).1 = true then 0 else farLeaveProb (ys d))) := by
      intro ys
      by_cases hEq : (Finset.univ.filter fun d : Fin k => isOnRState (ys d).1 = true) = U
      · rw [if_pos hEq]
        refine Finset.prod_congr rfl fun d _ => ?_
        have hmem : d ∈ U ↔ isOnRState (ys d).1 = true := by
          rw [← hEq]; simp
        by_cases hd : d ∈ U
        · simp [hd, hmem.mp hd]
        · have hnf : ¬ isOnRState (ys d).1 = true := fun h => hd (hmem.mpr h)
          simp [hd, hnf]
      · rw [if_neg hEq]
        have hex : ∃ d : Fin k, ¬ (isOnRState (ys d).1 = true ↔ d ∈ U) := by
          by_contra hall
          apply hEq
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Classical.not_not.mp (not_exists.mp hall d)
        obtain ⟨d₀, hd₀⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ d₀) ?_
        by_cases h1 : d₀ ∈ U <;> by_cases h2 : isOnRState (ys d₀).1 = true <;> simp_all
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (d : Fin k) (x : BlockOut) =>
      if d ∈ U then (if isOnRState x.1 = true then farLeaveProb x else 0)
      else (if isOnRState x.1 = true then 0 else farLeaveProb x))]
    have hfac : ∀ d : Fin k,
        (∑ x : BlockOut,
          if d ∈ U then (if isOnRState x.1 = true then farLeaveProb x else 0)
          else (if isOnRState x.1 = true then 0 else farLeaveProb x)) =
        if d ∈ U then farLeaveOnMass else farLeaveOffMass := by
      intro d
      by_cases hd : d ∈ U <;> simp [hd, farLeaveOnMass, farLeaveOffMass]
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hc1 : (Finset.univ.filter fun d : Fin k => d ∈ U).card = U.card := by
      congr 1; ext d; simp
    have hc2 : (Finset.univ.filter fun d : Fin k => d ∉ U).card = k - U.card := by
      have heq : (Finset.univ.filter fun d : Fin k => d ∉ U) = Finset.univ \ U := by
        ext d; simp
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    rw [hc1, hc2]
  simp_rw [hU]
  have hpart :
      ∑ U : Finset (Fin k),
        farLeaveOnMass ^ U.card * farLeaveOffMass ^ (k - U.card) * ceilVal U.card =
      ∑ nu ∈ Finset.range (k + 1),
        ∑ U ∈ (Finset.univ : Finset (Fin k)).powersetCard nu,
          farLeaveOnMass ^ U.card * farLeaveOffMass ^ (k - U.card) * ceilVal U.card := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext U
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨U.card, Nat.lt_succ_of_le (by simpa using U.card_le_univ), rfl⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro U ha hb
      rw [Finset.mem_powersetCard] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun nu _ => ?_
  have hconst : ∀ U ∈ (Finset.univ : Finset (Fin k)).powersetCard nu,
      farLeaveOnMass ^ U.card * farLeaveOffMass ^ (k - U.card) * ceilVal U.card =
      farLeaveOnMass ^ nu * farLeaveOffMass ^ (k - nu) * ceilVal nu := by
    intro U hU
    rw [(Finset.mem_powersetCard.mp hU).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-- **Exact `FAR` Stay/Leave Binomial Split + Jump-Cap Tail Theorem (`far_split_le_jumpCap`)**:
    Splits `nf` independent `.FAR` donors at jump cap `k_jump`:
    - For `k ≤ k_jump` leavers: exact `C(nf, k) * p_stay^(nf - k)` times the `k`-fold leave sum.
    - For `k > k_jump` leavers: bounded by the exact binomial ON/OFF tail `ceilVal nu`, where `nu`
      counts leavers landing in `{ON_0, ON_W, ON_P}`. -/
theorem far_split_le_jumpCap (nf k_jump : ℕ)
    (G : (Fin nf → BlockOut) → ℚ)
    (hG_perm : ∀ (σ : Equiv.Perm (Fin nf)) (xs : Fin nf → BlockOut), G (xs ∘ σ) = G xs)
    (ceilVal : ℕ → ℚ)
    (hG_tail : ∀ xs : Fin nf → BlockOut, (∀ d, (xs d).1 ≠ .ADJ1) →
      G xs ≤ ceilVal (Finset.univ.filter fun d : Fin nf => isOnRState (xs d).1 = true).card) :
    ∑ xs : Fin nf → BlockOut, (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs ≤
      (∑ k ∈ Finset.range (min nf k_jump + 1),
        (Nat.choose nf k : ℚ) * farStayProb ^ (nf - k) *
          ∑ ys : Fin k → BlockOut, (∏ j : Fin k, farLeaveProb (ys j)) * G (padFar ys)) +
      (∑ k ∈ (Finset.range (nf + 1)).filter (fun k => k_jump < k),
        (Nat.choose nf k : ℚ) * farStayProb ^ (nf - k) *
          ∑ nu ∈ Finset.range (k + 1),
            (Nat.choose k nu : ℚ) * farLeaveOnMass ^ nu * farLeaveOffMass ^ (k - nu) *
              ceilVal nu) := by
  have hgroup :
      ∑ xs : Fin nf → BlockOut, (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs =
      ∑ L : Finset (Fin nf),
        ∑ xs : Fin nf → BlockOut,
          if (Finset.univ.filter fun d : Fin nf => xs d ≠ farStayOut) = L
          then (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs else 0 := by
    have h1 : ∀ xs : Fin nf → BlockOut,
        (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs =
        ∑ L : Finset (Fin nf),
          if (Finset.univ.filter fun d : Fin nf => xs d ≠ farStayOut) = L
          then (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs else 0 := by
      intro xs
      rw [Finset.sum_eq_single (Finset.univ.filter fun d : Fin nf => xs d ≠ farStayOut)]
      · simp
      · intro L _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    conv_lhs =>
      arg 2
      ext xs
      rw [h1 xs]
    exact Finset.sum_comm
  rw [hgroup]
  -- Evaluate the exact sum for any fixed leaver set `L` of size `k` using permutation symmetry
  have hL_eval : ∀ (L : Finset (Fin nf)),
      (∑ xs : Fin nf → BlockOut,
        if (Finset.univ.filter fun d : Fin nf => xs d ≠ farStayOut) = L
        then (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs else 0) =
      farStayProb ^ (nf - L.card) *
        ∑ ys : Fin L.card → BlockOut, (∏ j : Fin L.card, farLeaveProb (ys j)) * G (padFar ys) := by
    intro L
    let k := L.card
    have hk_le : k ≤ nf := by simpa [k] using L.card_le_univ
    let S_k : Finset (Fin nf) := Finset.univ.filter fun d : Fin nf => d.val < k
    have hcard_Sk : S_k.card = k := by
      have hbij : S_k.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun d hd => ⟨d.val, (Finset.mem_filter.mp hd).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    have he1 : Nonempty (S_k ≃ L) :=
      ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard_Sk, k])⟩
    have he2 : Nonempty (({d : Fin nf // d ∉ S_k}) ≃ ({d : Fin nf // d ∉ L})) := by
      refine ⟨Fintype.equivOfCardEq ?_⟩
      have c1 : Fintype.card {d : Fin nf // d ∉ S_k} = nf - k := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun d : Fin nf => d ∉ S_k) = Finset.univ \ S_k := by ext d; simp
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_Sk]
      have c2 : Fintype.card {d : Fin nf // d ∉ L} = nf - k := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun d : Fin nf => d ∉ L) = Finset.univ \ L := by ext d; simp
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      exact c1.trans c2.symm
    let e1 : S_k ≃ L := Classical.choice he1
    let e2 : {d : Fin nf // d ∉ S_k} ≃ {d : Fin nf // d ∉ L} := Classical.choice he2
    let σ : Equiv.Perm (Fin nf) :=
      { toFun := fun d => if h : d ∈ S_k then (e1 ⟨d, h⟩).val else (e2 ⟨d, h⟩).val
        invFun := fun d => if h : d ∈ L then (e1.symm ⟨d, h⟩).val else (e2.symm ⟨d, h⟩).val
        left_inv := fun d => by
          by_cases h : d ∈ S_k
          · simp only [dif_pos h, dif_pos (e1 ⟨d, h⟩).property, Subtype.coe_eta, Equiv.symm_apply_apply]
          · simp only [dif_neg h, dif_neg (e2 ⟨d, h⟩).property, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun d => by
          by_cases h : d ∈ L
          · simp only [dif_pos h, dif_pos (e1.symm ⟨d, h⟩).property, Subtype.coe_eta, Equiv.apply_symm_apply]
          · simp only [dif_neg h, dif_neg (e2.symm ⟨d, h⟩).property, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hσ_mem : ∀ d : Fin nf, σ d ∈ L ↔ d ∈ S_k := by
      intro d
      by_cases h : d ∈ S_k
      · simp [σ, h, (e1 ⟨d, h⟩).property]
      · simp [σ, h, (e2 ⟨d, h⟩).property]
    -- Reindex `xs ↦ xs ∘ σ.symm` to reduce `L` to `S_k`
    let eFun : (Fin nf → BlockOut) ≃ (Fin nf → BlockOut) :=
      { toFun := fun xs => xs ∘ σ.symm
        invFun := fun xs => xs ∘ σ
        left_inv := fun xs => by funext d; simp
        right_inv := fun xs => by funext d; simp }
    rw [← eFun.sum_comp]
    have hred : ∀ xs : Fin nf → BlockOut,
        (if (Finset.univ.filter fun d : Fin nf => (xs (σ.symm d)) ≠ farStayOut) = L
         then (∏ d : Fin nf, blockProb .FAR (xs (σ.symm d))) * G (xs ∘ σ.symm) else 0) =
        (if (Finset.univ.filter fun d : Fin nf => xs d ≠ farStayOut) = S_k
         then (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs else 0) := by
      intro xs
      have hfilt : ((Finset.univ.filter fun d : Fin nf => xs (σ.symm d) ≠ farStayOut) = L) ↔
          ((Finset.univ.filter fun d : Fin nf => xs d ≠ farStayOut) = S_k) := by
        constructor
        · intro h
          ext d
          have hd := Finset.ext_iff.mp h (σ d)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
            hσ_mem] at hd ⊢
          exact hd
        · intro h
          ext d
          have hd := Finset.ext_iff.mp h (σ.symm d)
          have hmem : σ.symm d ∈ S_k ↔ d ∈ L := by
            have := hσ_mem (σ.symm d)
            simpa only [Equiv.apply_symm_apply] using this.symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hd ⊢
          exact hd
      have hpr : ∏ d : Fin nf, blockProb .FAR (xs (σ.symm d)) = ∏ d : Fin nf, blockProb .FAR (xs d) :=
        Equiv.prod_comp σ.symm (fun d => blockProb .FAR (xs d))
      exact ite_congr (propext hfilt) (fun _ => by rw [hpr, hG_perm σ.symm xs]) (fun _ => rfl)
    have hsum_red :
        ∑ xs : Fin nf → BlockOut,
          (if (Finset.univ.filter fun d : Fin nf => eFun xs d ≠ farStayOut) = L
           then (∏ d : Fin nf, blockProb .FAR (eFun xs d)) * G (eFun xs) else 0) =
        ∑ xs : Fin nf → BlockOut,
          (if (Finset.univ.filter fun d : Fin nf => xs d ≠ farStayOut) = S_k
           then (∏ d : Fin nf, blockProb .FAR (xs d)) * G xs else 0) :=
      Finset.sum_congr rfl fun xs _ => hred xs
    rw [hsum_red]
    -- Now split `Fin nf → BlockOut` into `S_k` (`Fin k`) and complement `Fin nf \ S_k`
    let eS : (Fin nf → BlockOut) ≃ (Fin k → BlockOut) × ({d : Fin nf // ¬ d.val < k} → BlockOut) :=
      { toFun := fun xs => (fun j => xs ⟨j.val, by omega⟩, fun d => xs d.val)
        invFun := fun p d => if h : d.val < k then p.1 ⟨d.val, h⟩ else p.2 ⟨d, h⟩
        left_inv := fun xs => by funext d; by_cases h : d.val < k <;> simp [h]
        right_inv := fun p => by
          apply Prod.ext <;> funext j
          · simp [j.isLt]
          · simp [j.property] }
    rw [← eS.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ys _ => ?_
    let stayAll : {d : Fin nf // ¬ d.val < k} → BlockOut := fun _ => farStayOut
    have honly : ∀ zs : {d : Fin nf // ¬ d.val < k} → BlockOut,
        (if (Finset.univ.filter fun d : Fin nf => eS.symm (ys, zs) d ≠ farStayOut) = S_k
         then (∏ d : Fin nf, blockProb .FAR (eS.symm (ys, zs) d)) * G (eS.symm (ys, zs)) else 0) =
        if zs = stayAll then
          farStayProb ^ (nf - k) * ((∏ j : Fin k, farLeaveProb (ys j)) * G (padFar ys))
        else 0 := by
      intro zs
      by_cases hzs : zs = stayAll
      · subst hzs
        have hpad : eS.symm (ys, stayAll) = padFar ys := by
          funext d; unfold padFar stayAll; simp [eS]
        rw [if_pos rfl, hpad]
        by_cases hys : ∀ j : Fin k, ys j ≠ farStayOut
        · have hfilt : (Finset.univ.filter fun d : Fin nf => padFar ys d ≠ farStayOut) = S_k := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_k, padFar]
            by_cases hd : d.val < k
            · simp [hd, hys ⟨d.val, hd⟩]
            · simp [hd]
          rw [if_pos hfilt]
          have hdisj : Disjoint S_k (Finset.univ \ S_k) := disjoint_sdiff_self_right
          have hunion : S_k ∪ (Finset.univ \ S_k) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
          rw [← hunion, Finset.prod_union hdisj]
          have hp1 : ∏ d ∈ S_k, blockProb .FAR (padFar ys d) = ∏ j : Fin k, farLeaveProb (ys j) := by
            refine Finset.prod_bij (fun d hd => ⟨d.val, (Finset.mem_filter.mp hd).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
              (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun d hd => by
                have hlt : d.val < k := (Finset.mem_filter.mp hd).2
                simp [padFar, hlt, farLeaveProb, hys ⟨d.val, hlt⟩])
          have hp2 : ∏ d ∈ Finset.univ \ S_k, blockProb .FAR (padFar ys d) = farStayProb ^ (nf - k) := by
            have hconst : ∀ d ∈ Finset.univ \ S_k, blockProb .FAR (padFar ys d) = farStayProb := by
              intro d hd
              have hnot : ¬ d.val < k := by
                have := (Finset.mem_sdiff.mp hd).2
                simpa [S_k] using this
              simp [padFar, hnot, farStayProb]
            rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_sdiff,
              Finset.inter_univ, Finset.card_fin, hcard_Sk]
          rw [hp1, hp2]; ring
        · obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp hys
          have hjeq : ys j₀ = farStayOut := Classical.not_not.mp hj₀
          have hfilt : (Finset.univ.filter fun d : Fin nf => padFar ys d ≠ farStayOut) ≠ S_k := by
            intro heq
            have hm := Finset.ext_iff.mp heq ⟨j₀.val, by omega⟩
            simp [S_k, padFar, j₀.isLt, hjeq] at hm
          rw [if_neg hfilt]
          have h0 : ∏ j : Fin k, farLeaveProb (ys j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [farLeaveProb, hjeq])
          rw [h0, zero_mul, mul_zero]
      · rw [if_neg hzs]
        have hex : ∃ d : {d : Fin nf // ¬ d.val < k}, zs d ≠ farStayOut := by
          by_contra hall
          apply hzs
          funext d
          exact Classical.not_not.mp (not_exists.mp hall d)
        obtain ⟨d₀, hd₀⟩ := hex
        have hfilt : (Finset.univ.filter fun d : Fin nf => eS.symm (ys, zs) d ≠ farStayOut) ≠ S_k := by
          intro heq
          have hm := Finset.ext_iff.mp heq d₀.val
          simp [S_k, eS, d₀.property, hd₀] at hm
        rw [if_neg hfilt]
    simp_rw [honly]
    rw [Finset.sum_ite_eq' Finset.univ stayAll, if_pos (Finset.mem_univ _)]
  simp_rw [hL_eval]
  -- Group `L : Finset (Fin nf)` by cardinality `k = L.card ∈ Finset.range (nf + 1)`
  have hbyK :
      ∑ L : Finset (Fin nf),
        farStayProb ^ (nf - L.card) *
          ∑ ys : Fin L.card → BlockOut, (∏ j : Fin L.card, farLeaveProb (ys j)) * G (padFar ys) =
      ∑ k ∈ Finset.range (nf + 1),
        (Nat.choose nf k : ℚ) * farStayProb ^ (nf - k) *
          ∑ ys : Fin k → BlockOut, (∏ j : Fin k, farLeaveProb (ys j)) * G (padFar ys) := by
    have hpart :
        ∑ L : Finset (Fin nf),
          farStayProb ^ (nf - L.card) *
            ∑ ys : Fin L.card → BlockOut, (∏ j : Fin L.card, farLeaveProb (ys j)) * G (padFar ys) =
        ∑ k ∈ Finset.range (nf + 1),
          ∑ L ∈ (Finset.univ : Finset (Fin nf)).powersetCard k,
            farStayProb ^ (nf - L.card) *
              ∑ ys : Fin L.card → BlockOut, (∏ j : Fin L.card, farLeaveProb (ys j)) * G (padFar ys) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext L
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, true_iff]
        exact ⟨L.card, Nat.lt_succ_of_le (by simpa using L.card_le_univ), rfl⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L ha hb
        rw [Finset.mem_powersetCard] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    rw [hpart]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∀ L ∈ (Finset.univ : Finset (Fin nf)).powersetCard k,
        farStayProb ^ (nf - L.card) *
          ∑ ys : Fin L.card → BlockOut, (∏ j : Fin L.card, farLeaveProb (ys j)) * G (padFar ys) =
        farStayProb ^ (nf - k) *
          ∑ ys : Fin k → BlockOut, (∏ j : Fin k, farLeaveProb (ys j)) * G (padFar ys) := by
      intro L hL
      have hcard : L.card = k := (Finset.mem_powersetCard.mp hL).2
      subst hcard; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [hbyK]
  -- Split `Finset.range (nf + 1)` into `k ≤ k_jump` and `k_jump < k`
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (nf + 1)) (fun k => k ≤ k_jump)]
  have hhead_eq : (Finset.range (nf + 1)).filter (fun k => k ≤ k_jump) =
      Finset.range (min nf k_jump + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have htail_eq : (Finset.range (nf + 1)).filter (fun k => ¬ k ≤ k_jump) =
      (Finset.range (nf + 1)).filter (fun k => k_jump < k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hhead_eq, htail_eq]
  refine add_le_add le_rfl ?_
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ nf := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg farStayProb_nonneg _))
  rw [← sum_leave_on_binom ceilVal]
  refine Finset.sum_le_sum fun ys _ => ?_
  by_cases hnadj : ∀ j : Fin k, (ys j).1 ≠ .ADJ1
  · refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => farLeaveProb_nonneg _)
    have hpad_nadj : ∀ d : Fin nf, (padFar ys d).1 ≠ .ADJ1 := by
      intro d; unfold padFar
      split_ifs with h
      · exact hnadj ⟨d.val, h⟩
      · decide
    have hcard_on :
        (Finset.univ.filter fun d : Fin nf => isOnRState (padFar ys d).1 = true).card =
        (Finset.univ.filter fun j : Fin k => isOnRState (ys j).1 = true).card := by
      refine Finset.card_bij
        (fun d hd => ⟨d.val, by
          by_contra hnot
          have hmem := (Finset.mem_filter.mp hd).2
          simp [padFar, hnot, farStayOut, isOnRState] at hmem⟩)
        (fun d hd => by
          rw [Finset.mem_filter] at hd ⊢
          have hlt : d.val < k := by
            by_contra hnot
            have hmem := hd.2
            simp [padFar, hnot, farStayOut, isOnRState] at hmem
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [padFar, hlt] using hd.2)
        (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
        (fun j hj => by
          refine ⟨⟨j.val, by omega⟩, ?_, rfl⟩
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, by simpa [padFar, j.isLt] using hj.2⟩)
    rw [← hcard_on]
    exact hG_tail (padFar ys) hpad_nadj
  · obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp hnadj
    have hjeq : (ys j₀).1 = .ADJ1 := Classical.not_not.mp hj₀
    have h0 : farLeaveProb (ys j₀) = 0 := by
      unfold farLeaveProb
      split_ifs
      · rfl
      · rcases hys : ys j₀ with ⟨r, m⟩
        have hr : r = .ADJ1 := by rw [hys] at hjeq; exact hjeq
        subst hr
        exact blockProb_adj1_zero (by decide : (.FAR : RState) ≠ .ADJ1) m
    have hp0 : ∏ j : Fin k, farLeaveProb (ys j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) h0
    rw [hp0, zero_mul, zero_mul]

/-! #### Integer-Scaled `covEvalNat` (`covEval_le_covEvalNat`) -/

/-- Exact denominator `10^9` matching `fnaLookup`. -/
def D_COV : ℕ := 1000000000

/-- Exact integer ceiling of `(num / den) * D_COV`. -/
def ceilScale (num den : ℕ) : ℕ :=
  (num * D_COV + den - 1) / den

theorem nat_div_le_ceilScale {num den : ℕ} (hden : 0 < den) :
    (num : ℚ) / (den : ℚ) ≤ (ceilScale num den : ℚ) / (D_COV : ℚ) := by
  have hD : 0 < D_COV := by decide
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden) (Nat.cast_pos.mpr hD)]
  have hnat : num * D_COV ≤ ceilScale num den * den := by
    unfold ceilScale
    have hdm := Nat.div_add_mod (num * D_COV + den - 1) den
    have hlt := Nat.mod_lt (num * D_COV + den - 1) hden
    have hmul : den * ((num * D_COV + den - 1) / den) = ((num * D_COV + den - 1) / den) * den :=
      Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

/-- Pure-`ℕ` integer ceiling of `covEval cs * 10^9` for fast kernel arithmetic. -/
def covEvalNat (cs : CovSummary) : ℕ :=
  match cs with
  | .cutOnly mc => if (mc &&& 31) == 31 then D_COV else 0
  | .one mc m1 =>
    if (mc &&& 31) == 31 then D_COV
    else if ((mc ||| m1) &&& 31) == 31 then
      ceilScale (e1NumVal (pop5 (31 ^^^ (mc &&& 31)))) (rankCount ^ 2)
    else 0
  | .two mc m1 m2 =>
    if (mc &&& 31) == 31 then D_COV
    else if ((mc ||| m1 ||| m2) &&& 31) == 31 then
      let rem := 31 ^^^ (mc &&& 31)
      let u1 := m1 &&& rem
      let u2 := m2 &&& rem
      let c := pop5 (u1 &&& u2)
      let a := pop5 (u1 &&& (31 ^^^ (u2 &&& 31)))
      let b := pop5 (u2 &&& (31 ^^^ (u1 &&& 31)))
      ceilScale (e2NumVal (min a b) (max a b) c) (rankCount ^ 3)
    else 0
  | .many mc c0 c1 c2 c3 c4 =>
    fnaLookup (bitAt mc) ![c0, c1, c2, c3, c4]

/-- **Integer-Scaled `covEval` Upper Bound (`covEval_le_covEvalNat`)**:
    For every `cs : CovSummary`, `covEval cs ≤ (covEvalNat cs : ℚ) / (10^9 : ℚ)`. -/
theorem covEval_le_covEvalNat (cs : CovSummary) :
    covEval cs ≤ (covEvalNat cs : ℚ) / (10 ^ 9 : ℚ) := by
  have hD : (D_COV : ℚ) = (10 ^ 9 : ℚ) := by norm_num [D_COV]
  have hrc2 : 0 < rankCount ^ 2 := by decide
  have hrc3 : 0 < rankCount ^ 3 := by decide
  cases cs with
  | cutOnly mc =>
    simp only [covEval, covEvalNat]
    split_ifs <;> norm_num [D_COV]
  | one mc m1 =>
    simp only [covEval, covEvalNat]
    split_ifs
    · norm_num [D_COV]
    · rw [← hD]
      simpa only [Nat.cast_pow] using
        nat_div_le_ceilScale (num := e1NumVal (pop5 (31 ^^^ (mc &&& 31)))) hrc2
    · norm_num
  | two mc m1 m2 =>
    simp only [covEval, covEvalNat]
    split_ifs
    · norm_num [D_COV]
    · rw [← hD]
      simpa only [Nat.cast_pow] using
        nat_div_le_ceilScale (den := rankCount ^ 3) hrc3
    · norm_num
  | many mc c0 c1 c2 c3 c4 =>
    simp only [covEval, covEvalNat]
    norm_num

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanKernel
