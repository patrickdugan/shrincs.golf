import ShrincsGolfCandidate.Match.Tapered.CodeWMeanTablesData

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


/-! ### 3. Multi-Donor `GroupDom`, Stay/Leave Jump-Cap Split, Tier-3 Fast Path, & Backward DP Checker -/

/-! #### Fast Hash-Bucket Aggregation (`BucketTrie`, Zero Injectivity Burden!) -/

def aggNatInsert {α : Type*} [DecidableEq α] (k : α) (v : ℕ) : List (α × ℕ) → List (α × ℕ)
  | [] => [(k, v)]
  | (k', v') :: rest => if k = k' then (k', v' + v) :: rest else (k', v') :: aggNatInsert k v rest

theorem aggNatInsert_sum {α : Type*} [DecidableEq α] (k : α) (v : ℕ) (l : List (α × ℕ)) (F : α → ℚ) :
    ((aggNatInsert k v l).map fun e => (e.2 : ℚ) * F e.1).sum =
      (v : ℚ) * F k + (l.map fun e => (e.2 : ℚ) * F e.1).sum := by
  induction l with
  | nil => simp [aggNatInsert]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [aggNatInsert]
    split_ifs with h
    · subst h; simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring
    · simp only [List.map_cons, List.sum_cons, ih]; ring

theorem aggNatInsert_mem_fst {α : Type*} [DecidableEq α] {k : α} {v : ℕ} {l : List (α × ℕ)}
    {P : α → Prop} (hk : P k) (hl : ∀ e ∈ l, P e.1) :
    ∀ e ∈ aggNatInsert k v l, P e.1 := by
  induction l with
  | nil =>
    intro e he; simp only [aggNatInsert, List.mem_singleton] at he; subst he; exact hk
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    intro e he
    simp only [aggNatInsert] at he
    split_ifs at he with h
    · simp only [List.mem_cons] at he
      rcases he with rfl | hr
      · exact hl (k', v') List.mem_cons_self
      · exact hl e (List.mem_cons_of_mem _ hr)
    · simp only [List.mem_cons] at he
      rcases he with rfl | hr
      · exact hl (k', v') List.mem_cons_self
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) e hr

/-- Fixed-depth base-4 hash-bucket trie resolving collisions with `aggNatInsert`.
    Requires ZERO injectivity proof on the hash function and runs in `O(depth)` GMP ops! -/
inductive BucketTrie (α : Type*) where
  | empty : BucketTrie α
  | bucket (l : List (α × ℕ)) : BucketTrie α
  | node (c0 c1 c2 c3 : BucketTrie α) : BucketTrie α

def BucketTrie.insert {α : Type*} [DecidableEq α] :
    ℕ → ℕ → α → ℕ → BucketTrie α → BucketTrie α
  | 0, _, a, v, .empty => .bucket [(a, v)]
  | 0, _, a, v, .bucket l => .bucket (aggNatInsert a v l)
  | 0, _, _, _, t => t
  | d + 1, k, a, v, t =>
    let q := k / 4
    let r := k % 4
    match t with
    | .empty =>
      match r with
      | 0 => .node (BucketTrie.insert d q a v .empty) .empty .empty .empty
      | 1 => .node .empty (BucketTrie.insert d q a v .empty) .empty .empty
      | 2 => .node .empty .empty (BucketTrie.insert d q a v .empty) .empty
      | _ => .node .empty .empty .empty (BucketTrie.insert d q a v .empty)
    | .node c0 c1 c2 c3 =>
      match r with
      | 0 => .node (BucketTrie.insert d q a v c0) c1 c2 c3
      | 1 => .node c0 (BucketTrie.insert d q a v c1) c2 c3
      | 2 => .node c0 c1 (BucketTrie.insert d q a v c2) c3
      | _ => .node c0 c1 c2 (BucketTrie.insert d q a v c3)
    | .bucket l => .bucket (aggNatInsert a v l)

def BucketTrie.toListAcc {α : Type*} : BucketTrie α → List (α × ℕ) → List (α × ℕ)
  | .empty, acc => acc
  | .bucket l, acc => l ++ acc
  | .node c0 c1 c2 c3, acc =>
      BucketTrie.toListAcc c0 (BucketTrie.toListAcc c1 (BucketTrie.toListAcc c2 (BucketTrie.toListAcc c3 acc)))

def bucketAggNat {α : Type*} [DecidableEq α] (depth : ℕ) (hash : α → ℕ)
    (l : List (α × ℕ)) : List (α × ℕ) :=
  let t := l.foldl (fun acc e =>
    if e.2 == 0 then acc else BucketTrie.insert depth (hash e.1) e.1 e.2 acc) .empty
  BucketTrie.toListAcc t []

def BucketTrie.sumF {α : Type*} (F : α → ℚ) : BucketTrie α → ℚ
  | .empty => 0
  | .bucket l => (l.map fun e => (e.2 : ℚ) * F e.1).sum
  | .node c0 c1 c2 c3 =>
      BucketTrie.sumF F c0 + BucketTrie.sumF F c1 + BucketTrie.sumF F c2 + BucketTrie.sumF F c3

def BucketTrie.Shape {α : Type*} : ℕ → BucketTrie α → Prop
  | 0, .empty => True
  | 0, .bucket _ => True
  | 0, .node _ _ _ _ => False
  | _ + 1, .empty => True
  | _ + 1, .bucket _ => False
  | d + 1, .node c0 c1 c2 c3 =>
      BucketTrie.Shape d c0 ∧ BucketTrie.Shape d c1 ∧ BucketTrie.Shape d c2 ∧ BucketTrie.Shape d c3

def BucketTrie.AllFst {α : Type*} (P : α → Prop) : BucketTrie α → Prop
  | .empty => True
  | .bucket l => ∀ e ∈ l, P e.1
  | .node c0 c1 c2 c3 =>
      BucketTrie.AllFst P c0 ∧ BucketTrie.AllFst P c1 ∧ BucketTrie.AllFst P c2 ∧ BucketTrie.AllFst P c3

theorem BucketTrie.shape_empty {α : Type*} (d : ℕ) :
    BucketTrie.Shape d (.empty : BucketTrie α) := by cases d <;> trivial

theorem BucketTrie.toListAcc_sum {α : Type*} (F : α → ℚ) :
    ∀ (t : BucketTrie α) (acc : List (α × ℕ)),
      ((BucketTrie.toListAcc t acc).map fun e => (e.2 : ℚ) * F e.1).sum =
        BucketTrie.sumF F t + (acc.map fun e => (e.2 : ℚ) * F e.1).sum
  | .empty, acc => by simp [BucketTrie.toListAcc, BucketTrie.sumF]
  | .bucket l, acc => by simp [BucketTrie.toListAcc, BucketTrie.sumF, List.map_append, List.sum_append]
  | .node c0 c1 c2 c3, acc => by
    simp only [BucketTrie.toListAcc, BucketTrie.sumF, BucketTrie.toListAcc_sum F c0,
      BucketTrie.toListAcc_sum F c1, BucketTrie.toListAcc_sum F c2, BucketTrie.toListAcc_sum F c3]
    ring

theorem BucketTrie.toListAcc_allFst {α : Type*} {P : α → Prop} :
    ∀ (t : BucketTrie α) (acc : List (α × ℕ)),
      BucketTrie.AllFst P t → (∀ e ∈ acc, P e.1) → ∀ e ∈ BucketTrie.toListAcc t acc, P e.1
  | .empty, _, _, hacc => hacc
  | .bucket l, acc, hl, hacc => fun e he => by
    simp only [BucketTrie.toListAcc, List.mem_append] at he
    rcases he with h1 | h2; exact hl e h1; exact hacc e h2
  | .node c0 c1 c2 c3, acc, ⟨h0, h1, h2, h3⟩, hacc =>
    toListAcc_allFst c0 _ h0 (toListAcc_allFst c1 _ h1 (toListAcc_allFst c2 _ h2
      (toListAcc_allFst c3 acc h3 hacc)))

theorem BucketTrie.insert_spec {α : Type*} [DecidableEq α] (F : α → ℚ) (P : α → Prop) :
    ∀ (d k : ℕ) (a : α) (v : ℕ) (t : BucketTrie α),
      BucketTrie.Shape d t → BucketTrie.AllFst P t → P a →
      BucketTrie.Shape d (BucketTrie.insert d k a v t) ∧
      BucketTrie.AllFst P (BucketTrie.insert d k a v t) ∧
      BucketTrie.sumF F (BucketTrie.insert d k a v t) = BucketTrie.sumF F t + (v : ℚ) * F a
  | 0, _, a, v, t, hsh, hall, hPa => by
    cases t with
    | empty =>
      refine ⟨trivial, fun e he => by simp at he; subst he; exact hPa, by simp [BucketTrie.insert, BucketTrie.sumF]⟩
    | bucket l =>
      refine ⟨trivial, aggNatInsert_mem_fst hPa hall, ?_⟩
      simp only [BucketTrie.insert, BucketTrie.sumF, aggNatInsert_sum]; ring
    | node _ _ _ _ => exact False.elim hsh
  | d + 1, k, a, v, t, hsh, hall, hPa => by
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    cases t with
    | empty =>
      rcases hrem with hr | hr | hr | hr <;>
      · simp only [BucketTrie.insert, hr]
        have ⟨hs, ha, hsum⟩ := insert_spec F P d (k / 4) a v .empty (shape_empty d) trivial hPa
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        all_goals
          first
          | exact hs | exact shape_empty d | exact ha | exact trivial
          | (simp only [BucketTrie.sumF, hsum]; ring)
    | node c0 c1 c2 c3 =>
      rcases hrem with hr | hr | hr | hr
      · have ⟨hs, ha, hsum⟩ := insert_spec F P d (k / 4) a v c0 hsh.1 hall.1 hPa
        simp only [BucketTrie.insert, hr]
        exact ⟨⟨hs, hsh.2.1, hsh.2.2.1, hsh.2.2.2⟩, ⟨ha, hall.2.1, hall.2.2.1, hall.2.2.2⟩,
          by simp only [BucketTrie.sumF, hsum]; ring⟩
      · have ⟨hs, ha, hsum⟩ := insert_spec F P d (k / 4) a v c1 hsh.2.1 hall.2.1 hPa
        simp only [BucketTrie.insert, hr]
        exact ⟨⟨hsh.1, hs, hsh.2.2.1, hsh.2.2.2⟩, ⟨hall.1, ha, hall.2.2.1, hall.2.2.2⟩,
          by simp only [BucketTrie.sumF, hsum]; ring⟩
      · have ⟨hs, ha, hsum⟩ := insert_spec F P d (k / 4) a v c2 hsh.2.2.1 hall.2.2.1 hPa
        simp only [BucketTrie.insert, hr]
        exact ⟨⟨hsh.1, hsh.2.1, hs, hsh.2.2.2⟩, ⟨hall.1, hall.2.1, ha, hall.2.2.2⟩,
          by simp only [BucketTrie.sumF, hsum]; ring⟩
      · have ⟨hs, ha, hsum⟩ := insert_spec F P d (k / 4) a v c3 hsh.2.2.2 hall.2.2.2 hPa
        simp only [BucketTrie.insert, hr]
        exact ⟨⟨hsh.1, hsh.2.1, hsh.2.2.1, hs⟩, ⟨hall.1, hall.2.1, hall.2.2.1, ha⟩,
          by simp only [BucketTrie.sumF, hsum]; ring⟩
    | bucket _ => exact False.elim hsh

theorem bucketAggNat_sum_and_mem {α : Type*} [DecidableEq α] (depth : ℕ) (hash : α → ℕ)
    (P : α → Prop) (l : List (α × ℕ)) (hlP : ∀ e ∈ l, P e.1) (F : α → ℚ) :
    (∀ e ∈ bucketAggNat depth hash l, P e.1) ∧
    ((bucketAggNat depth hash l).map fun e => (e.2 : ℚ) * F e.1).sum =
      (l.map fun e => (e.2 : ℚ) * F e.1).sum := by
  have aux : ∀ (l' : List (α × ℕ)) (init : BucketTrie α),
      BucketTrie.Shape depth init → BucketTrie.AllFst P init → (∀ e ∈ l', P e.1) →
      let res := l'.foldl (fun acc e =>
        if e.2 == 0 then acc else BucketTrie.insert depth (hash e.1) e.1 e.2 acc) init
      BucketTrie.Shape depth res ∧ BucketTrie.AllFst P res ∧
      BucketTrie.sumF F res = BucketTrie.sumF F init + (l'.map fun e => (e.2 : ℚ) * F e.1).sum := by
    intro l'
    induction l' with
    | nil => intro init hsh hall _; exact ⟨hsh, hall, by simp⟩
    | cons hd tl ih =>
      intro init hsh hall hP
      have hhd := hP hd List.mem_cons_self
      have htl : ∀ e ∈ tl, P e.1 := fun e he => hP e (List.mem_cons_of_mem _ he)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with hz
      · have hz0 : hd.2 = 0 := beq_iff_eq.mp hz
        have ⟨hs, ha, hsum⟩ := ih init hsh hall htl
        exact ⟨hs, ha, by rw [hsum, hz0]; simp⟩
      · have ⟨hs1, ha1, hsum1⟩ := BucketTrie.insert_spec F P depth (hash hd.1) hd.1 hd.2 init hsh hall hhd
        have ⟨hs2, ha2, hsum2⟩ := ih _ hs1 ha1 htl
        exact ⟨hs2, ha2, by rw [hsum2, hsum1]; ring⟩
  have ⟨_, ha, hsum⟩ := aux l .empty (BucketTrie.shape_empty depth) trivial hlP
  refine ⟨BucketTrie.toListAcc_allFst _ [] ha (fun _ h => absurd h List.not_mem_nil), ?_⟩
  unfold bucketAggNat
  rw [BucketTrie.toListAcc_sum, List.map_nil, List.sum_nil, add_zero, hsum]
  simp [BucketTrie.sumF]

/-- Fast hash functions for `CovSummary`, `Vec17`, and `Vec17 × CovSummary`. -/
def hashCov : CovSummary → ℕ
  | .cutOnly mc => mc
  | .one mc m1 => 37 + mc * 31 + m1
  | .two mc m1 m2 => 1097 + mc * 1021 + m1 * 31 + m2
  | .many mc c0 c1 c2 c3 c4 => 33199 + mc * 777 + c0 * 125 + c1 * 25 + c2 * 5 + c3 * 3 + c4

def hashVec17 (v : Vec17) : ℕ :=
  v.nON0 * 3 + v.nFAR * 7 + v.nS1a * 13 + v.nS1b * 19 + v.nONW * 29 + v.nS1W * 37 +
  v.nW1a * 43 + v.nW1b * 53 + v.nW1W * 61 + v.nW2L * 71 + v.nW2 * 79 + v.nC41 * 89 +
  v.nC42 * 97 + v.nMAX * 103 + v.nONP * 109 + v.nADJ * 127 + v.nC41W * 131

def hashVecCov (x : Vec17 × CovSummary) : ℕ :=
  hashVec17 x.1 * 65521 + hashCov x.2

/-! #### `ringMultiValVec`: `StateVec`-Indexed Value Function -/

theorem vecStep_sum_eq {u v : StateVec} (h : VecStep u v) :
    (∑ s : RState, u s) = ∑ s : RState, v s := by
  cases h with
  | promote s₁ s₂ _ hpos =>
    by_cases heq : s₁ = s₂
    · subst heq
      refine Finset.sum_congr rfl fun s _ => by dsimp only; split_ifs <;> rfl
    · have h1 : (∑ s : RState, u s) = u s₁ + u s₂ +
          ∑ s ∈ (Finset.univ.erase s₁).erase s₂, u s := by
        rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ s₁),
            ← Finset.add_sum_erase (Finset.univ.erase s₁) u
              (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ s₂⟩)]
        ring
      have h2 : (∑ s : RState,
            if s = s₂ then (if s = s₁ then u s else u s + 1)
            else if s = s₁ then u s - 1 else u s) =
          (u s₁ - 1) + (u s₂ + 1) + ∑ s ∈ (Finset.univ.erase s₁).erase s₂, u s := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁),
            ← Finset.add_sum_erase (Finset.univ.erase s₁) _
              (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ s₂⟩)]
        have hs1 : (if s₁ = s₂ then (if s₁ = s₁ then u s₁ else u s₁ + 1)
            else if s₁ = s₁ then u s₁ - 1 else u s₁) = u s₁ - 1 := by simp [heq]
        have hs2 : (if s₂ = s₂ then (if s₂ = s₁ then u s₂ else u s₂ + 1)
            else if s₂ = s₁ then u s₂ - 1 else u s₂) = u s₂ + 1 := by simp [Ne.symm heq]
        rw [hs1, hs2]
        have hrest : ∑ s ∈ (Finset.univ.erase s₁).erase s₂,
            (if s = s₂ then (if s = s₁ then u s else u s + 1)
             else if s = s₁ then u s - 1 else u s) =
            ∑ s ∈ (Finset.univ.erase s₁).erase s₂, u s := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hne2 : s ≠ s₂ := (Finset.mem_erase.mp hs).1
          have hne1 : s ≠ s₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          simp [hne1, hne2]
        rw [hrest]; ring
      rw [h1, h2]; omega

theorem vecLe_sum_eq {u v : StateVec} (h : VecLe u v) :
    (∑ s : RState, u s) = ∑ s : RState, v s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (vecStep_sum_eq hstep)

theorem ringMultiVal_cast {q₁ q₂ : ℕ} (h : q₁ = q₂) (k : ℕ) (sts : Fin q₁ → RState) :
    ringMultiVal k sts = ringMultiVal k (fun i : Fin q₂ => sts (i.cast h.symm)) := by
  subst h; rfl

/-- `StateVec`-indexed version of `ringMultiVal k`, invariant under permutations and monotone in `VecLe`. -/
def ringMultiValVec (k : ℕ) (v : StateVec) : ℚ :=
  ringMultiVal k (Vec17.rep (Vec17.ofStateVec v))

theorem ringMultiValVec_nonneg (k : ℕ) (v : StateVec) : 0 ≤ ringMultiValVec k v :=
  ringMultiVal_nonneg k _

theorem ringMultiValVec_eq {q : ℕ} (k : ℕ) (sts : Fin q → RState) :
    ringMultiVal k sts = ringMultiValVec k (countVec sts) := by
  unfold ringMultiValVec
  have hq : (Vec17.ofStateVec (countVec sts)).sum = q := by
    rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
  rw [ringMultiVal_cast hq.symm k sts]
  apply ringMultiVal_eq_of_countVec_eq
  rw [Vec17.countVec_rep, Vec17.toStateVec_ofStateVec]
  funext s; unfold countVec
  refine Finset.card_bij (fun i _ => i.cast hq) (fun i hi => ?_)
    (fun _ _ _ _ h => Fin.cast_injective hq h) (fun j hj => ?_)
  · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
  · rw [Finset.mem_filter] at hj
    exact ⟨j.cast hq.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hj.2⟩, by ext; rfl⟩

theorem ringMultiValVec_mono (k : ℕ) {v₁ v₂ : StateVec} (h : VecLe v₁ v₂) :
    ringMultiValVec k v₁ ≤ ringMultiValVec k v₂ := by
  unfold ringMultiValVec
  have hsum : (Vec17.ofStateVec v₁).sum = (Vec17.ofStateVec v₂).sum := by
    rw [Vec17.sum_eq_finset_sum, Vec17.sum_eq_finset_sum,
      Vec17.toStateVec_ofStateVec, Vec17.toStateVec_ofStateVec]
    exact vecLe_sum_eq h
  rw [ringMultiVal_cast hsum k (Vec17.rep (Vec17.ofStateVec v₁))]
  apply ringMultiVal_le_of_vecLe
  have hcnt : countVec (fun i : Fin (Vec17.ofStateVec v₂).sum =>
      Vec17.rep (Vec17.ofStateVec v₁) (i.cast hsum.symm)) = v₁ := by
    have h1 := Vec17.countVec_rep (Vec17.ofStateVec v₁)
    rw [Vec17.toStateVec_ofStateVec] at h1
    refine Eq.trans ?_ h1
    funext s; unfold countVec
    refine Finset.card_bij (fun i _ => i.cast hsum.symm) (fun i hi => ?_)
      (fun _ _ _ _ h => Fin.cast_injective hsum.symm h) (fun j hj => ?_)
    · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
    · rw [Finset.mem_filter] at hj
      exact ⟨j.cast hsum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hj.2⟩, by ext; rfl⟩
  rw [hcnt, Vec17.countVec_rep, Vec17.toStateVec_ofStateVec]
  exact h

theorem ringMultiValVec_le_of_bound {q : ℕ} {α : Type*} {k : ℕ}
    {proj : Vec17 → α} {y : α → ℚ}
    (hbound : ∀ sts : Fin q → RState,
      ringMultiVal k sts ≤ y (proj (Vec17.ofStateVec (countVec sts))))
    (v : Vec17) (hv : v.sum = q) :
    ringMultiValVec k v.toStateVec ≤ y (proj v) := by
  let sts : Fin q → RState := fun i => Vec17.rep v (i.cast hv.symm)
  have hcnt : countVec sts = v.toStateVec := by
    have h1 := Vec17.countVec_rep v
    refine Eq.trans ?_ h1
    funext s; unfold countVec sts
    refine Finset.card_bij (fun i _ => i.cast hv.symm) (fun i hi => ?_)
      (fun _ _ _ _ h => Fin.cast_injective hv.symm h) (fun j hj => ?_)
    · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
    · rw [Finset.mem_filter] at hj
      exact ⟨j.cast hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hcc : (j.cast hv).cast hv.symm = j := Fin.ext rfl
        rw [hcc]; exact hj.2⟩, by ext; rfl⟩
  have heq := ringMultiValVec_eq k sts
  rw [hcnt] at heq
  rw [← heq]
  simpa only [hcnt, Vec17.ofStateVec_toStateVec] using hbound sts

/-! #### Compositional `CovSound`, `GroupDom`, & `LastGroupDom` Algebra -/

/-- Polymorphic `CovSummary.Sound` over any finite donor index type `ι`, canonically transported
    to `Fin (Fintype.card ι)` via `Fintype.equivFin ι`. -/
def CovSound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cs : CovSummary) (mc : Fin 5 → Bool) (D : Fin 5 → Finset ι) : Prop :=
  cs.Sound Finset.univ mc (fun u => (D u).map (Fintype.equivFin ι).toEmbedding)

theorem covSound_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {cs : CovSummary}
    {mc₁ mc₂ : Fin 5 → Bool} {D₁ D₂ : Fin 5 → Finset ι}
    (hmc : mc₁ = mc₂) (hD : D₁ = D₂) (h : CovSound cs mc₁ D₁) : CovSound cs mc₂ D₂ := by
  subst hmc; subst hD; exact h

/-- `dist` (scaled by `D`) soundly dominates the independent `BlockOut` product `∏ d : ι, prob d (xs d)`
    for EVERY `VecLe`-monotone, non-negative `CovSound` payoff. -/
def GroupDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prob : ι → BlockOut → ℚ) (D : ℕ)
    (dist : List ((Vec17 × CovSummary) × ℕ)) : Prop :=
  (∀ e ∈ dist, e.1.1.sum = Fintype.card ι) ∧
  ∀ (W : StateVec → CovSummary → ℚ),
    (∀ v cs, 0 ≤ W v cs) →
    (∀ v₁ v₂ cs, VecLe v₁ v₂ → W v₁ cs ≤ W v₂ cs) →
    ∀ (F : (ι → BlockOut) → ℚ),
      (∀ xs, 0 ≤ F xs) →
      (∀ xs (cs : CovSummary),
        CovSound cs
          (fun u => decide (∃ d : ι, bitAt (xs d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : ι => bitAt (xs d).2.2.val u = true) →
        F xs ≤ W (subCountVec xs) cs) →
      ∑ xs : ι → BlockOut, (∏ d : ι, prob d (xs d)) * F xs ≤
        ((dist.map fun e => (e.2 : ℚ) * W e.1.1.toStateVec e.1.2).sum) / (D : ℚ)

/-- Last-block (`Fin 32 × Fin 32`) analogue of `GroupDom`. -/
def LastGroupDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prob : ι → (Fin 32 × Fin 32) → ℚ) (D : ℕ)
    (dist : List (CovSummary × ℕ)) : Prop :=
  ∀ (W : CovSummary → ℚ),
    (∀ cs, 0 ≤ W cs) →
    ∀ (F : (ι → Fin 32 × Fin 32) → ℚ),
      (∀ xs, 0 ≤ F xs) →
      (∀ xs (cs : CovSummary),
        CovSound cs
          (fun u => decide (∃ d : ι, bitAt (xs d).1.val u = true))
          (fun u => Finset.univ.filter fun d : ι => bitAt (xs d).2.val u = true) →
        F xs ≤ W cs) →
      ∑ xs : ι → Fin 32 × Fin 32, (∏ d : ι, prob d (xs d)) * F xs ≤
        ((dist.map fun e => (e.2 : ℚ) * W e.1).sum) / (D : ℚ)

/-- Transport `CovSummary.Sound` along an embedding `e : Fin q₁ ↪ Fin q₂`. -/
theorem covSummary_sound_emb {q₁ q₂ : ℕ} (e : Fin q₁ ↪ Fin q₂)
    {S : Finset (Fin q₁)} {mc : Fin 5 → Bool} {D : Fin 5 → Finset (Fin q₁)} {cs : CovSummary}
    (hs : cs.Sound S mc D) :
    cs.Sound (S.map e) mc (fun u => (D u).map e) := by
  cases cs with
  | cutOnly mc0 =>
    refine ⟨hs.1, fun u hf => ?_⟩
    dsimp only; rw [hs.2 u hf]; simp
  | one mc0 m1 =>
    obtain ⟨d1, hd1, hmc, hD⟩ := hs
    refine ⟨e d1, Finset.mem_map.mpr ⟨d1, hd1, rfl⟩, hmc, fun u hf => ?_⟩
    obtain ⟨hsub, hbit⟩ := hD u hf
    refine ⟨fun x hx => ?_, fun hmem => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      have hy1 : y = d1 := Finset.mem_singleton.mp (hsub hy)
      subst hy1; exact Finset.mem_singleton_self _
    · obtain ⟨y, hy, hyEq⟩ := Finset.mem_map.mp hmem
      have hy1 : y = d1 := e.injective hyEq
      subst hy1; exact hbit hy
  | two mc0 m1 m2 =>
    obtain ⟨d1, hd1, d2, hd2, hne, hmc, hD⟩ := hs
    refine ⟨e d1, Finset.mem_map.mpr ⟨d1, hd1, rfl⟩, e d2, Finset.mem_map.mpr ⟨d2, hd2, rfl⟩,
      fun h => hne (e.injective h), hmc, fun u hf => ?_⟩
    obtain ⟨hsub, hb1, hb2⟩ := hD u hf
    refine ⟨fun x hx => ?_, fun hmem => ?_, fun hmem => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      rcases Finset.mem_insert.mp (hsub hy) with rfl | h2
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · obtain ⟨y, hy, hyEq⟩ := Finset.mem_map.mp hmem
      have : y = d1 := e.injective hyEq; subst this; exact hb1 hy
    · obtain ⟨y, hy, hyEq⟩ := Finset.mem_map.mp hmem
      have : y = d2 := e.injective hyEq; subst this; exact hb2 hy
  | many mc0 c0 c1 c2 c3 c4 =>
    refine ⟨hs.1, fun u hf => ?_⟩
    rw [Finset.card_map]; exact hs.2 u hf

/-- Enlarge the ambient donor set `S ⊆ T` in `CovSummary.Sound`. -/
theorem covSummary_sound_mono_set {q : ℕ} {S T : Finset (Fin q)} (hsub : S ⊆ T)
    {mc : Fin 5 → Bool} {D : Fin 5 → Finset (Fin q)} {cs : CovSummary}
    (hs : cs.Sound S mc D) : cs.Sound T mc D := by
  cases cs with
  | cutOnly _ => exact hs
  | one _ _ => obtain ⟨d1, hd1, hmc, hD⟩ := hs; exact ⟨d1, hsub hd1, hmc, hD⟩
  | two _ _ _ => obtain ⟨d1, hd1, d2, hd2, hne, hmc, hD⟩ := hs; exact ⟨d1, hsub hd1, d2, hsub hd2, hne, hmc, hD⟩
  | many _ _ _ _ _ _ => exact hs

/-- Transport `CovSound` along any embedding `emb : ι ↪ Fin q` into `Fin q` (yields `CovSummary.Sound Finset.univ`). -/
theorem covSound_embed_to_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (emb : ι ↪ Fin q) {cs : CovSummary} {mc : Fin 5 → Bool} {D : Fin 5 → Finset ι}
    (h : CovSound cs mc D) :
    cs.Sound Finset.univ mc (fun u => (D u).map emb) := by
  let e : Fin (Fintype.card ι) ↪ Fin q := (Fintype.equivFin ι).symm.toEmbedding.trans emb
  have h1 := covSummary_sound_mono_set (Finset.subset_univ _) (covSummary_sound_emb e h)
  have hD : (fun u => ((D u).map (Fintype.equivFin ι).toEmbedding).map e) = fun u => (D u).map emb := by
    funext u; ext d; simp only [Finset.mem_map, e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by simp only [Equiv.symm_apply_apply]⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨(Fintype.equivFin ι) a, ⟨a, ha, rfl⟩, by simp only [Equiv.symm_apply_apply]⟩
  rwa [hD] at h1

/-- Transport `CovSound` across any bijection `e : ι₁ ≃ ι₂`. -/
theorem covSound_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ≃ ι₂)
    {cs : CovSummary} {mc : Fin 5 → Bool} {D : Fin 5 → Finset ι₁}
    (h : CovSound cs mc D) :
    CovSound cs mc (fun u => (D u).map e.toEmbedding) := by
  unfold CovSound at h ⊢
  let emb : Fin (Fintype.card ι₁) ↪ Fin (Fintype.card ι₂) :=
    ((Fintype.equivFin ι₁).symm.trans (e.trans (Fintype.equivFin ι₂))).toEmbedding
  have h1 := covSummary_sound_mono_set (Finset.subset_univ _) (covSummary_sound_emb emb h)
  have hD : (fun u => ((D u).map (Fintype.equivFin ι₁).toEmbedding).map emb) =
      fun u => ((D u).map e.toEmbedding).map (Fintype.equivFin ι₂).toEmbedding := by
    funext u; ext y; simp only [Finset.mem_map, emb, Equiv.toEmbedding_apply, Equiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, by simp only [Equiv.symm_apply_apply]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨Fintype.equivFin ι₁ a, ⟨a, ha, rfl⟩, by simp only [Equiv.symm_apply_apply]⟩
  rwa [hD] at h1

/-- Merge `CovSound` across a disjoint sum `ι₁ ⊕ ι₂`. -/
theorem covMerge_sound_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {m₁ : ι₁ → Fin 32 × Fin 32} {m₂ : ι₂ → Fin 32 × Fin 32}
    {cs₁ cs₂ : CovSummary}
    (h1 : CovSound cs₁
      (fun u => decide (∃ d : ι₁, bitAt (m₁ d).1.val u = true))
      (fun u => Finset.univ.filter fun d : ι₁ => bitAt (m₁ d).2.val u = true))
    (h2 : CovSound cs₂
      (fun u => decide (∃ d : ι₂, bitAt (m₂ d).1.val u = true))
      (fun u => Finset.univ.filter fun d : ι₂ => bitAt (m₂ d).2.val u = true)) :
    CovSound (covMerge cs₁ cs₂)
      (fun u => decide (∃ d : ι₁ ⊕ ι₂, bitAt (Sum.elim m₁ m₂ d).1.val u = true))
      (fun u => Finset.univ.filter fun d : ι₁ ⊕ ι₂ => bitAt (Sum.elim m₁ m₂ d).2.val u = true) := by
  unfold CovSound at h1 h2 ⊢
  let e : ι₁ ⊕ ι₂ ≃ Fin (Fintype.card (ι₁ ⊕ ι₂)) := Fintype.equivFin (ι₁ ⊕ ι₂)
  let emb1 : Fin (Fintype.card ι₁) ↪ Fin (Fintype.card (ι₁ ⊕ ι₂)) :=
    ⟨fun i => e (Sum.inl ((Fintype.equivFin ι₁).symm i)),
     fun _ _ h => (Fintype.equivFin ι₁).symm.injective (Sum.inl.inj (e.injective h))⟩
  let emb2 : Fin (Fintype.card ι₂) ↪ Fin (Fintype.card (ι₁ ⊕ ι₂)) :=
    ⟨fun j => e (Sum.inr ((Fintype.equivFin ι₂).symm j)),
     fun _ _ h => (Fintype.equivFin ι₂).symm.injective (Sum.inr.inj (e.injective h))⟩
  have h1' := covSummary_sound_emb emb1 h1
  have h2' := covSummary_sound_emb emb2 h2
  have hdisj : Disjoint (Finset.univ.map emb1) (Finset.univ.map emb2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨b, _, hab⟩ := Finset.mem_map.mp hx2
    exact Sum.inl_ne_inr (e.injective hab.symm)
  have hmer := covSummary_sound_mono_set (Finset.subset_univ _) (CovSummary.Sound.merge hdisj h1' h2')
  have hmc : (fun u => decide (∃ d : ι₁, bitAt (m₁ d).1.val u = true) ||
        decide (∃ d : ι₂, bitAt (m₂ d).1.val u = true)) =
      fun u => decide (∃ d : ι₁ ⊕ ι₂, bitAt (Sum.elim m₁ m₂ d).1.val u = true) := by
    funext u; apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  have hD : (fun u =>
        ((Finset.univ.filter fun d : ι₁ => bitAt (m₁ d).2.val u = true).map (Fintype.equivFin ι₁).toEmbedding).map emb1 ∪
        ((Finset.univ.filter fun d : ι₂ => bitAt (m₂ d).2.val u = true).map (Fintype.equivFin ι₂).toEmbedding).map emb2) =
      fun u => (Finset.univ.filter fun d : ι₁ ⊕ ι₂ => bitAt (Sum.elim m₁ m₂ d).2.val u = true).map e.toEmbedding := by
    funext u; ext y
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨b, hb, rfl⟩, rfl⟩)
      · refine ⟨Sum.inl a, ha, ?_⟩
        show e (Sum.inl a) = e (Sum.inl ((Fintype.equivFin ι₁).symm (Fintype.equivFin ι₁ a)))
        rw [Equiv.symm_apply_apply]
      · refine ⟨Sum.inr b, hb, ?_⟩
        show e (Sum.inr b) = e (Sum.inr ((Fintype.equivFin ι₂).symm (Fintype.equivFin ι₂ b)))
        rw [Equiv.symm_apply_apply]
    · rintro ⟨d, hd, rfl⟩
      cases d with
      | inl a =>
        refine Or.inl ⟨Fintype.equivFin ι₁ a, ⟨a, hd, rfl⟩, ?_⟩
        show e (Sum.inl ((Fintype.equivFin ι₁).symm (Fintype.equivFin ι₁ a))) = e (Sum.inl a)
        rw [Equiv.symm_apply_apply]
      | inr b =>
        refine Or.inr ⟨Fintype.equivFin ι₂ b, ⟨b, hd, rfl⟩, ?_⟩
        show e (Sum.inr ((Fintype.equivFin ι₂).symm (Fintype.equivFin ι₂ b))) = e (Sum.inr b)
        rw [Equiv.symm_apply_apply]
  rw [hmc, hD] at hmer
  exact hmer

/-- Transport `GroupDom` across a bijection `e : ι₁ ≃ ι₂`. -/
theorem groupDom_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {prob : ι₂ → BlockOut → ℚ} {D : ℕ} {dist : List ((Vec17 × CovSummary) × ℕ)}
    (h : GroupDom (fun i => prob (e i)) D dist) :
    GroupDom prob D dist := by
  refine ⟨fun x hx => (h.1 x hx).trans (Fintype.card_congr e), fun W hWnn hWmono F hFnn hF => ?_⟩
  let eF : (ι₁ → BlockOut) ≃ (ι₂ → BlockOut) := Equiv.arrowCongr e (Equiv.refl BlockOut)
  rw [← eF.sum_comp]
  have h1 : ∑ xs : ι₁ → BlockOut, (∏ d : ι₂, prob d (eF xs d)) * F (eF xs) =
      ∑ xs : ι₁ → BlockOut, (∏ i : ι₁, prob (e i) (xs i)) * F (eF xs) := by
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [← e.prod_comp]; congr 1
    refine Finset.prod_congr rfl fun i _ => by simp [eF]
  rw [h1]
  refine h.2 W hWnn hWmono (fun xs => F (eF xs)) (fun xs => hFnn _) ?_
  intro xs cs hcs
  have hcnt : subCountVec (eF xs) = subCountVec xs := by
    funext s; unfold subCountVec
    refine Finset.card_bij (fun d _ => e.symm d) (fun d hd => ?_)
      (fun _ _ _ _ heq => e.symm.injective heq) (fun i hi => ?_)
    · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, by simpa [eF] using hd.2⟩
    · rw [Finset.mem_filter] at hi
      exact ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eF] using hi.2⟩, e.symm_apply_apply i⟩
  rw [← hcnt]
  refine hF (eF xs) cs ?_
  have hre := covSound_equiv e hcs
  have hmc : (fun u => decide (∃ d : ι₁, bitAt (xs d).2.1.val u = true)) =
      fun u => decide (∃ d : ι₂, bitAt (eF xs d).2.1.val u = true) := by
    funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa [eF] using hi⟩, fun ⟨d, hd⟩ => ⟨e.symm d, by simpa [eF] using hd⟩⟩
  have hD : (fun u => (Finset.univ.filter fun d : ι₁ => bitAt (xs d).2.2.val u = true).map e.toEmbedding) =
      fun u => Finset.univ.filter fun d : ι₂ => bitAt (eF xs d).2.2.val u = true := by
    funext u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ => by subst heq; simpa [eF] using hi,
      fun hd => ⟨e.symm d, by simpa [eF] using hd, e.apply_symm_apply d⟩⟩
  rw [hmc, hD] at hre
  exact hre

/-- Transport `LastGroupDom` across a bijection `e : ι₁ ≃ ι₂`. -/
theorem lastGroupDom_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {prob : ι₂ → (Fin 32 × Fin 32) → ℚ} {D : ℕ} {dist : List (CovSummary × ℕ)}
    (h : LastGroupDom (fun i => prob (e i)) D dist) :
    LastGroupDom prob D dist := by
  intro W hWnn F hFnn hF
  let eF : (ι₁ → Fin 32 × Fin 32) ≃ (ι₂ → Fin 32 × Fin 32) := Equiv.arrowCongr e (Equiv.refl _)
  rw [← eF.sum_comp]
  have h1 : ∑ xs : ι₁ → Fin 32 × Fin 32, (∏ d : ι₂, prob d (eF xs d)) * F (eF xs) =
      ∑ xs : ι₁ → Fin 32 × Fin 32, (∏ i : ι₁, prob (e i) (xs i)) * F (eF xs) := by
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [← e.prod_comp]; congr 1
    refine Finset.prod_congr rfl fun i _ => by simp [eF]
  rw [h1]
  refine h W hWnn (fun xs => F (eF xs)) (fun xs => hFnn _) ?_
  intro xs cs hcs
  refine hF (eF xs) cs ?_
  have hre := covSound_equiv e hcs
  have hmc : (fun u => decide (∃ d : ι₁, bitAt (xs d).1.val u = true)) =
      fun u => decide (∃ d : ι₂, bitAt (eF xs d).1.val u = true) := by
    funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa [eF] using hi⟩, fun ⟨d, hd⟩ => ⟨e.symm d, by simpa [eF] using hd⟩⟩
  have hD : (fun u => (Finset.univ.filter fun d : ι₁ => bitAt (xs d).2.val u = true).map e.toEmbedding) =
      fun u => Finset.univ.filter fun d : ι₂ => bitAt (eF xs d).2.val u = true := by
    funext u; ext d; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ => by subst heq; simpa [eF] using hi,
      fun hd => ⟨e.symm d, by simpa [eF] using hd, e.apply_symm_apply d⟩⟩
  rw [hmc, hD] at hre
  exact hre

/-- Empty group (`Fin 0`) unit distribution at denominator `D_CONV`. -/
def unitDist : List ((Vec17 × CovSummary) × ℕ) :=
  [((Vec17.zero, .cutOnly 0), D_CONV)]

def unitLastDist : List (CovSummary × ℕ) :=
  [(.cutOnly 0, D_CONV)]

theorem covSound_zero_all {ι : Type*} [Fintype ι] [DecidableEq ι] :
    CovSound (.cutOnly 0) (fun _ => false) (fun _ : Fin 5 => (∅ : Finset ι)) := by
  unfold CovSound
  have hD : (fun _ : Fin 5 => (∅ : Finset ι).map (Fintype.equivFin ι).toEmbedding) = fun _ => ∅ := by
    funext u; simp
  rw [hD]; exact CovSummary.Sound.zero

theorem groupDom_empty (prob : Fin 0 → BlockOut → ℚ) :
    GroupDom prob D_CONV unitDist := by
  refine ⟨fun e he => by simp [unitDist] at he; subst he; rfl, fun W _ _ F _ hF => ?_⟩
  have h1 : ∑ xs : Fin 0 → BlockOut, (∏ d : Fin 0, prob d (xs d)) * F xs = F Fin.elim0 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro x _ hne; exact absurd (funext fun i => i.elim0) hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1]
  have hDC : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
  simp only [unitDist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    mul_div_cancel_left₀ _ hDC, Vec17.toStateVec_zero]
  have hcnt : subCountVec (Fin.elim0 : Fin 0 → BlockOut) = vecZero := by
    funext s; simp [subCountVec, vecZero]
  rw [← hcnt]
  refine hF Fin.elim0 (.cutOnly 0) ?_
  exact covSound_eq (by funext u; apply Bool.eq_iff_iff.mpr; simp)
    (by funext u; ext d; exact d.elim0) covSound_zero_all

theorem lastGroupDom_empty (prob : Fin 0 → (Fin 32 × Fin 32) → ℚ) :
    LastGroupDom prob D_CONV unitLastDist := by
  intro W _ F _ hF
  have h1 : ∑ xs : Fin 0 → Fin 32 × Fin 32, (∏ d : Fin 0, prob d (xs d)) * F xs = F Fin.elim0 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro x _ hne; exact absurd (funext fun i => i.elim0) hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1]
  have hDC : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
  simp only [unitLastDist, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    mul_div_cancel_left₀ _ hDC]
  refine hF Fin.elim0 (.cutOnly 0) ?_
  exact covSound_eq (by funext u; apply Bool.eq_iff_iff.mpr; simp)
    (by funext u; ext d; exact d.elim0) covSound_zero_all

theorem covSound_of_fin {q : ℕ} {cs : CovSummary} {mc : Fin 5 → Bool} {D : Fin 5 → Finset (Fin q)}
    (h : cs.Sound Finset.univ mc D) : CovSound cs mc D := by
  unfold CovSound
  exact covSummary_sound_mono_set (Finset.subset_univ _)
    (covSummary_sound_emb (Fintype.equivFin (Fin q)).toEmbedding h)

/-- Single-donor `GroupDom` from any `SoundBlockPMF` or `SoundLeavePMF`! -/
theorem groupDom_single_of_sound {prob : BlockOut → ℚ} {D : ℕ}
    {t : List ((RState × CovSummary) × ℕ)}
    (h : ∃ φ : BlockOut → RState × CovSummary,
      (∀ x : BlockOut, RStateLe x.1 (φ x).1) ∧
      (∀ x : BlockOut, SoundCov1 x.2 (φ x).2) ∧
      (∀ F : RState × CovSummary → ℚ, (∀ y, 0 ≤ F y) →
        ∑ x : BlockOut, prob x * F (φ x) ≤ ((t.map fun e => (e.2 : ℚ) * F e.1).sum) / (D : ℚ)))
    (hprob : ∀ x, 0 ≤ prob x) :
    GroupDom (fun _ : Fin 1 => prob) D (t.map fun e => ((Vec17.single e.1.1 1, e.1.2), e.2)) := by
  obtain ⟨φ, hφle, hφcov, hφsum⟩ := h
  refine ⟨fun e he => by
    rw [List.mem_map] at he; obtain ⟨e0, _, rfl⟩ := he
    exact Vec17.sum_single e0.1.1 1, fun W hWnn hWmono F hFnn hF => ?_⟩
  let e1 : BlockOut ≃ (Fin 1 → BlockOut) :=
    { toFun := fun x _ => x, invFun := fun f => f 0,
      left_inv := fun _ => rfl, right_inv := fun f => funext fun i => by fin_cases i; rfl }
  rw [← e1.sum_comp]
  have hle : ∑ x : BlockOut, (∏ _ : Fin 1, prob x) * F (e1 x) ≤
      ∑ x : BlockOut, prob x * W (vecSingle (φ x).1 1) (φ x).2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Fin.prod_univ_one]
    refine mul_le_mul_of_nonneg_left ?_ (hprob x)
    have hcnt : subCountVec (e1 x) = vecSingle x.1 1 := by
      funext s; unfold subCountVec vecSingle e1
      by_cases hs : s = x.1
      · subst hs; simp
      · have hne : x.1 ≠ s := Ne.symm hs; simp [hs, hne]
    have hsound := (hφcov x).sound (q := 1) (d := 0) (ms := fun _ => x.2)
    have hS : ({(0 : Fin 1)} : Finset (Fin 1)) = Finset.univ := by ext i; fin_cases i; simp
    rw [hS] at hsound
    calc F (e1 x) ≤ W (subCountVec (e1 x)) (φ x).2 :=
          hF (e1 x) (φ x).2 (covSound_eq
            (by funext u; apply Bool.eq_iff_iff.mpr; simp [subsetMc, e1])
            (by funext u; ext i; fin_cases i; simp [subsetD, e1])
            (covSound_of_fin hsound))
      _ = W (vecSingle x.1 1) (φ x).2 := by rw [hcnt]
      _ ≤ W (vecSingle (φ x).1 1) (φ x).2 := hWmono _ _ _ (vecLe_single (hφle x) 1)
  refine hle.trans ?_
  have hs := hφsum (fun y => W (vecSingle y.1 1) y.2) (fun y => hWnn _ _)
  refine hs.trans_eq ?_
  congr 1; rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ => by
    simp only [Function.comp_def, Vec17.toStateVec_single])

theorem lastGroupDom_single_of_sound {prob : (Fin 32 × Fin 32) → ℚ} {D : ℕ}
    {t : List (CovSummary × ℕ)}
    (h : ∃ φ : Fin 32 × Fin 32 → CovSummary,
      (∀ m : Fin 32 × Fin 32, SoundCov1 m (φ m)) ∧
      (∀ F : CovSummary → ℚ, (∀ y, 0 ≤ F y) →
        ∑ m : Fin 32 × Fin 32, prob m * F (φ m) ≤ ((t.map fun e => (e.2 : ℚ) * F e.1).sum) / (D : ℚ)))
    (hprob : ∀ m, 0 ≤ prob m) :
    LastGroupDom (fun _ : Fin 1 => prob) D t := by
  obtain ⟨φ, hφcov, hφsum⟩ := h
  intro W hWnn F hFnn hF
  let e1 : (Fin 32 × Fin 32) ≃ (Fin 1 → Fin 32 × Fin 32) :=
    { toFun := fun m _ => m, invFun := fun f => f 0,
      left_inv := fun _ => rfl, right_inv := fun f => funext fun i => by fin_cases i; rfl }
  rw [← e1.sum_comp]
  have hle : ∑ m : Fin 32 × Fin 32, (∏ _ : Fin 1, prob m) * F (e1 m) ≤
      ∑ m : Fin 32 × Fin 32, prob m * W (φ m) := by
    refine Finset.sum_le_sum fun m _ => ?_
    simp only [Fin.prod_univ_one]
    refine mul_le_mul_of_nonneg_left ?_ (hprob m)
    have hsound := (hφcov m).sound (q := 1) (d := 0) (ms := fun _ => m)
    have hS : ({(0 : Fin 1)} : Finset (Fin 1)) = Finset.univ := by ext i; fin_cases i; simp
    rw [hS] at hsound
    exact hF (e1 m) (φ m) (covSound_eq
      (by funext u; apply Bool.eq_iff_iff.mpr; simp [subsetMc, e1])
      (by funext u; ext i; fin_cases i; simp [subsetD, e1])
      (covSound_of_fin hsound))
  exact hle.trans (hφsum W hWnn)

/-- Deterministic zero-mask donor group (`w` donors all deterministically emitting `(r₀, (0, 0))`). -/
theorem groupDom_det (r₀ : RState) (w : ℕ) :
    GroupDom (fun _ : Fin w => fun x => if x = (r₀, zeroMask5) then (1 : ℚ) else 0) D_CONV
      [((Vec17.single r₀ w, .cutOnly 0), D_CONV)] := by
  refine ⟨fun e he => by simp at he; subst he; simpa using Vec17.sum_single r₀ w, fun W _ _ F _ hF => ?_⟩
  let xs0 : Fin w → BlockOut := fun _ => (r₀, zeroMask5)
  have h1 : ∑ xs : Fin w → BlockOut,
      (∏ d : Fin w, if xs d = (r₀, zeroMask5) then (1 : ℚ) else 0) * F xs = F xs0 := by
    rw [Finset.sum_eq_single xs0]
    · simp [xs0]
    · intro xs _ hne
      have hex : ∃ d : Fin w, xs d ≠ (r₀, zeroMask5) := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨d0, hd0⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ d0) (if_neg hd0), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1]
  have hDC : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    mul_div_cancel_left₀ _ hDC, Vec17.toStateVec_single]
  have hcnt : subCountVec xs0 = vecSingle r₀ w := by
    funext s; unfold subCountVec vecSingle xs0
    by_cases hs : s = r₀
    · subst hs; simp
    · have hne : r₀ ≠ s := Ne.symm hs; simp [hs, hne]
  rw [← hcnt]
  refine hF xs0 (.cutOnly 0) ?_
  exact covSound_eq
    (by funext u; apply Bool.eq_iff_iff.mpr; simp [xs0, zeroMask5, bitAt])
    (by funext u; ext i; simp [xs0, zeroMask5, bitAt])
    covSound_zero_all

/-- Executable pure-`ℕ` convolution of two `D_CONV`/`D2`-scaled distributions, with `pStep`,
    hash-bucket aggregation, and ceiling rescaling back to `D_CONV`! -/
def convolveDist (pStep : Vec17 → Vec17) (D1 D2 : ℕ)
    (d1 d2 : List ((Vec17 × CovSummary) × ℕ)) : List ((Vec17 × CovSummary) × ℕ) :=
  let raw := d1.flatMap fun e1 =>
    d2.map fun e2 =>
      ((pStep (e1.1.1.add e2.1.1), covMerge e1.1.2 e2.1.2), e1.2 * e2.2)
  let agg := bucketAggNat 5 hashVecCov raw
  agg.map fun e => (e.1, ceilDiv (e.2 * D_CONV) (D1 * D2))

/-- Executable pure-`ℕ` last-block convolution of two `CovSummary` distributions, rescaled to `D_CONV`. -/
def convolveLastDist (D1 D2 : ℕ)
    (d1 d2 : List (CovSummary × ℕ)) : List (CovSummary × ℕ) :=
  let raw := d1.flatMap fun e1 =>
    d2.map fun e2 => (covMerge e1.1 e2.1, e1.2 * e2.2)
  let agg := bucketAggNat 5 hashCov raw
  agg.map fun e => (e.1, ceilDiv (e.2 * D_CONV) (D1 * D2))

theorem flatMap_map_mul_sum {α β γ : Type*}
    (d1 : List (α × ℕ)) (d2 : List (β × ℕ)) (f : α → β → γ) (G : γ → ℚ) :
    ((d1.flatMap fun e1 => d2.map fun e2 => (f e1.1 e2.1, e1.2 * e2.2)).map
        fun e => (e.2 : ℚ) * G e.1).sum =
      (d1.map fun e1 => (e1.2 : ℚ) *
        (d2.map fun e2 => (e2.2 : ℚ) * G (f e1.1 e2.1)).sum).sum := by
  induction d1 with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    rw [List.map_map]
    clear ih
    induction d2 with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons, Function.comp_def, Nat.cast_mul] at ihb ⊢
      rw [ihb]; ring

theorem list_sum_div_le_ceilDiv {α : Type*} (l : List (α × ℕ))
    (D12 D_out : ℕ) (h12 : 0 < D12) (hOut : 0 < D_out) (F : α → ℚ) (hF : ∀ a, 0 ≤ F a) :
    (l.map fun e => (e.2 : ℚ) * F e.1).sum / (D12 : ℚ) ≤
      ((l.map fun e => (e.1, ceilDiv (e.2 * D_out) D12)).map fun e => (e.2 : ℚ) * F e.1).sum / (D_out : ℚ) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, add_div]
    refine add_le_add ?_ ih
    rw [mul_div_right_comm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_ceilDiv_scaled h12 hOut) (hF hd.1)

theorem list_sum_mul_div_const {α : Type*} (l : List (α × ℕ)) (G : α → ℚ) (c : ℚ) :
    (l.map fun e => (e.2 : ℚ) * (G e.1 / c)).sum =
      (l.map fun e => (e.2 : ℚ) * G e.1).sum / c := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_div, mul_div_assoc]

/-- **Master Convolution Soundness Theorem (`groupDom_convolve`)**:
    Composes ANY two disjoint donor groups `ι₁` and `ι₂`, applies ANY count-preserving
    `VecLe`-monotone `pStep`, aggregates via `BucketTrie`, and ceiling-rescales to `D_CONV`! -/
theorem groupDom_convolve {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {prob₁ : ι₁ → BlockOut → ℚ} {prob₂ : ι₂ → BlockOut → ℚ} {D1 D2 : ℕ}
    (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hprob₂ : ∀ d x, 0 ≤ prob₂ d x)
    {d1 d2 : List ((Vec17 × CovSummary) × ℕ)}
    (h1 : GroupDom prob₁ D1 d1) (h2 : GroupDom prob₂ D2 d2)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec) :
    GroupDom (Sum.elim prob₁ prob₂) D_CONV (convolveDist pStep D1 D2 d1 d2) := by
  have hDC : 0 < D_CONV := by decide
  have hD12 : 0 < D1 * D2 := Nat.mul_pos hD1 hD2
  have hrawP : ∀ e ∈ (d1.flatMap fun e1 => d2.map fun e2 =>
      ((pStep (e1.1.1.add e2.1.1), covMerge e1.1.2 e2.1.2), e1.2 * e2.2)),
      e.1.1.sum = Fintype.card (ι₁ ⊕ ι₂) := by
    intro e he
    rw [List.mem_flatMap] at he; obtain ⟨e1, he1, hm⟩ := he
    rw [List.mem_map] at hm; obtain ⟨e2, he2, rfl⟩ := hm
    rw [hpStep_sum, Vec17.sum_add, h1.1 e1 he1, h2.1 e2 he2, Fintype.card_sum]
  constructor
  · intro e he
    unfold convolveDist at he
    rw [List.mem_map] at he; obtain ⟨e0, he0, rfl⟩ := he
    exact (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun x : Vec17 × CovSummary => x.1.sum = Fintype.card (ι₁ ⊕ ι₂)) _ hrawP (fun _ => 0)).1 e0 he0
  · intro W hWnn hWmono F hFnn hF
    let eS : (ι₁ → BlockOut) × (ι₂ → BlockOut) ≃ (ι₁ ⊕ ι₂ → BlockOut) :=
      { toFun := fun p => Sum.elim p.1 p.2
        invFun := fun f => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun x => by cases x <;> rfl }
    rw [← eS.sum_comp, Fintype.sum_prod_type]
    have hprod : ∀ (xs₁ : ι₁ → BlockOut) (xs₂ : ι₂ → BlockOut),
        (∏ d : ι₁ ⊕ ι₂, Sum.elim prob₁ prob₂ d (eS (xs₁, xs₂) d)) =
        (∏ a : ι₁, prob₁ a (xs₁ a)) * (∏ b : ι₂, prob₂ b (xs₂ b)) := fun xs₁ xs₂ => by
      rw [Fintype.prod_sum_type]; rfl
    simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
    let W1 : StateVec → CovSummary → ℚ := fun v1 cs1 =>
      (d2.map fun e2 => (e2.2 : ℚ) * W (vecAdd v1 e2.1.1.toStateVec) (covMerge cs1 e2.1.2)).sum /
        (D2 : ℚ)
    have hW1_nn : ∀ v1 cs1, 0 ≤ W1 v1 cs1 := fun v1 cs1 =>
      div_nonneg (List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨e2, _, rfl⟩ := hy
        exact mul_nonneg (Nat.cast_nonneg _) (hWnn _ _)) (Nat.cast_nonneg _)
    have hW1_mono : ∀ v1 v1' cs1, VecLe v1 v1' → W1 v1 cs1 ≤ W1 v1' cs1 := fun v1 v1' cs1 hv => by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      generalize d2 = L2
      induction L2 with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hWmono _ _ _ (vecLe_add_right hv _)) (Nat.cast_nonneg _)) ih
    have hF1 : ∀ (xs₁ : ι₁ → BlockOut) (cs₁ : CovSummary),
        CovSound cs₁
          (fun u => decide (∃ d : ι₁, bitAt (xs₁ d).2.1.val u = true))
          (fun u => Finset.univ.filter fun d : ι₁ => bitAt (xs₁ d).2.2.val u = true) →
        (∑ xs₂ : ι₂ → BlockOut, (∏ b : ι₂, prob₂ b (xs₂ b)) * F (eS (xs₁, xs₂))) ≤
          W1 (subCountVec xs₁) cs₁ := by
      intro xs₁ cs₁ hcs₁
      refine h2.2 (fun v2 cs2 => W (vecAdd (subCountVec xs₁) v2) (covMerge cs₁ cs2))
        (fun _ _ => hWnn _ _)
        (fun _ _ _ hv => hWmono _ _ _ (vecLe_add_left _ hv))
        (fun xs₂ => F (eS (xs₁, xs₂))) (fun _ => hFnn _) ?_
      intro xs₂ cs₂ hcs₂
      have hcnt : subCountVec (eS (xs₁, xs₂)) = vecAdd (subCountVec xs₁) (subCountVec xs₂) := by
        funext s; unfold subCountVec vecAdd
        have heq : {d : ι₁ ⊕ ι₂ // (Sum.elim xs₁ xs₂ d).1 = s} ≃
            {a : ι₁ // (xs₁ a).1 = s} ⊕ {b : ι₂ // (xs₂ b).1 = s} :=
          { toFun := fun ⟨d, hd⟩ => match d, hd with
              | Sum.inl a, ha => Sum.inl ⟨a, ha⟩
              | Sum.inr b, hb => Sum.inr ⟨b, hb⟩
            invFun := fun x => match x with
              | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
              | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
            left_inv := fun ⟨d, _⟩ => by cases d <;> rfl
            right_inv := fun x => by rcases x with ⟨a, _⟩ | ⟨b, _⟩ <;> rfl }
        simp only [eS, Equiv.coe_fn_mk]
        rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
          Fintype.card_congr heq, Fintype.card_sum]
      rw [← hcnt]
      have hmer := covMerge_sound_sum (m₁ := fun a => (xs₁ a).2) (m₂ := fun b => (xs₂ b).2) hcs₁ hcs₂
      have heq_m : ∀ d : ι₁ ⊕ ι₂, Sum.elim (fun a => (xs₁ a).2) (fun b => (xs₂ b).2) d = (eS (xs₁, xs₂) d).2 :=
        fun d => by cases d <;> rfl
      simp_rw [heq_m] at hmer
      exact hF (eS (xs₁, xs₂)) (covMerge cs₁ cs₂) hmer
    have hstep1 := h1.2 W1 hW1_nn hW1_mono
      (fun xs₁ => ∑ xs₂ : ι₂ → BlockOut, (∏ b : ι₂, prob₂ b (xs₂ b)) * F (eS (xs₁, xs₂)))
      (fun xs₁ => Finset.sum_nonneg fun xs₂ _ =>
        mul_nonneg (Finset.prod_nonneg fun b _ => hprob₂ b _) (hFnn _))
      hF1
    refine hstep1.trans ?_
    have hpull :
        (d1.map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum / (D1 : ℚ) =
        (d1.map fun e1 => (e1.2 : ℚ) *
          (d2.map fun e2 => (e2.2 : ℚ) *
            W (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2)).sum).sum /
          ((D1 * D2 : ℕ) : ℚ) := by
      have hdiv := list_sum_mul_div_const d1
        (fun x => (d2.map fun e2 => (e2.2 : ℚ) *
          W (vecAdd x.1.toStateVec e2.1.1.toStateVec) (covMerge x.2 e2.1.2)).sum) (D2 : ℚ)
      simp only [W1, hdiv, div_div, Nat.cast_mul, mul_comm (D2 : ℚ) (D1 : ℚ)]
    rw [hpull]
    have hpStep_sum_le :
        (d1.map fun e1 => (e1.2 : ℚ) *
          (d2.map fun e2 => (e2.2 : ℚ) *
            W (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2)).sum).sum ≤
        (d1.map fun e1 => (e1.2 : ℚ) *
          (d2.map fun e2 => (e2.2 : ℚ) *
            W (pStep (e1.1.1.add e2.1.1)).toStateVec (covMerge e1.1.2 e2.1.2)).sum).sum := by
      generalize d1 = L1
      generalize d2 = L2
      induction L1 with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) iha
        clear iha
        induction L2 with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ihb
          rw [← Vec17.toStateVec_add]
          exact hWmono _ _ _ (hpStep_le _)
    refine (div_le_div_of_nonneg_right hpStep_sum_le (Nat.cast_nonneg _)).trans ?_
    rw [← flatMap_map_mul_sum d1 d2
      (fun a b => (pStep (a.1.add b.1), covMerge a.2 b.2))
      (fun x => W x.1.toStateVec x.2)]
    rw [← (bucketAggNat_sum_and_mem 5 hashVecCov
      (fun x : Vec17 × CovSummary => x.1.sum = Fintype.card (ι₁ ⊕ ι₂)) _ hrawP
      (fun x => W x.1.toStateVec x.2)).2]
    unfold convolveDist
    dsimp only
    generalize bucketAggNat 5 hashVecCov _ = agg
    exact list_sum_div_le_ceilDiv agg (D1 * D2) D_CONV hD12 hDC
      (fun x => W x.1.toStateVec x.2) (fun x => hWnn _ _)

/-- **Last-Block Convolution Soundness Theorem (`lastGroupDom_convolve`)**. -/
theorem lastGroupDom_convolve {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {prob₁ : ι₁ → (Fin 32 × Fin 32) → ℚ} {prob₂ : ι₂ → (Fin 32 × Fin 32) → ℚ} {D1 D2 : ℕ}
    (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hprob₂ : ∀ d m, 0 ≤ prob₂ d m)
    {d1 d2 : List (CovSummary × ℕ)}
    (h1 : LastGroupDom prob₁ D1 d1) (h2 : LastGroupDom prob₂ D2 d2) :
    LastGroupDom (Sum.elim prob₁ prob₂) D_CONV (convolveLastDist D1 D2 d1 d2) := by
  have hDC : 0 < D_CONV := by decide
  have hD12 : 0 < D1 * D2 := Nat.mul_pos hD1 hD2
  intro W hWnn F hFnn hF
  let eS : (ι₁ → Fin 32 × Fin 32) × (ι₂ → Fin 32 × Fin 32) ≃ (ι₁ ⊕ ι₂ → Fin 32 × Fin 32) :=
    { toFun := fun p => Sum.elim p.1 p.2
      invFun := fun f => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun x => by cases x <;> rfl }
  rw [← eS.sum_comp, Fintype.sum_prod_type]
  have hprod : ∀ (xs₁ : ι₁ → Fin 32 × Fin 32) (xs₂ : ι₂ → Fin 32 × Fin 32),
      (∏ d : ι₁ ⊕ ι₂, Sum.elim prob₁ prob₂ d (eS (xs₁, xs₂) d)) =
      (∏ a : ι₁, prob₁ a (xs₁ a)) * (∏ b : ι₂, prob₂ b (xs₂ b)) := fun xs₁ xs₂ => by
    rw [Fintype.prod_sum_type]; rfl
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
  let W1 : CovSummary → ℚ := fun cs1 =>
    (d2.map fun e2 => (e2.2 : ℚ) * W (covMerge cs1 e2.1)).sum / (D2 : ℚ)
  have hW1_nn : ∀ cs1, 0 ≤ W1 cs1 := fun cs1 =>
    div_nonneg (List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨e2, _, rfl⟩ := hy
      exact mul_nonneg (Nat.cast_nonneg _) (hWnn _)) (Nat.cast_nonneg _)
  have hF1 : ∀ (xs₁ : ι₁ → Fin 32 × Fin 32) (cs₁ : CovSummary),
      CovSound cs₁
        (fun u => decide (∃ d : ι₁, bitAt (xs₁ d).1.val u = true))
        (fun u => Finset.univ.filter fun d : ι₁ => bitAt (xs₁ d).2.val u = true) →
      (∑ xs₂ : ι₂ → Fin 32 × Fin 32, (∏ b : ι₂, prob₂ b (xs₂ b)) * F (eS (xs₁, xs₂))) ≤ W1 cs₁ := by
    intro xs₁ cs₁ hcs₁
    refine h2 (fun cs2 => W (covMerge cs₁ cs2)) (fun _ => hWnn _)
      (fun xs₂ => F (eS (xs₁, xs₂))) (fun _ => hFnn _) ?_
    intro xs₂ cs₂ hcs₂
    exact hF (eS (xs₁, xs₂)) (covMerge cs₁ cs₂) (covMerge_sound_sum hcs₁ hcs₂)
  have hstep1 := h1 W1 hW1_nn
    (fun xs₁ => ∑ xs₂ : ι₂ → Fin 32 × Fin 32, (∏ b : ι₂, prob₂ b (xs₂ b)) * F (eS (xs₁, xs₂)))
    (fun xs₁ => Finset.sum_nonneg fun xs₂ _ =>
      mul_nonneg (Finset.prod_nonneg fun b _ => hprob₂ b _) (hFnn _))
    hF1
  refine hstep1.trans ?_
  have hpull :
      (d1.map fun e1 => (e1.2 : ℚ) * W1 e1.1).sum / (D1 : ℚ) =
      (d1.map fun e1 => (e1.2 : ℚ) *
        (d2.map fun e2 => (e2.2 : ℚ) * W (covMerge e1.1 e2.1)).sum).sum / ((D1 * D2 : ℕ) : ℚ) := by
    have hdiv := list_sum_mul_div_const d1
      (fun cs1 => (d2.map fun e2 => (e2.2 : ℚ) * W (covMerge cs1 e2.1)).sum) (D2 : ℚ)
    simp only [W1, hdiv, div_div, Nat.cast_mul, mul_comm (D2 : ℚ) (D1 : ℚ)]
  rw [hpull, ← flatMap_map_mul_sum d1 d2 covMerge W]
  rw [← (bucketAggNat_sum_and_mem 5 hashCov (fun _ : CovSummary => True) _ (fun _ _ => trivial) W).2]
  unfold convolveLastDist
  dsimp only
  generalize bucketAggNat 5 hashCov _ = agg
  exact list_sum_div_le_ceilDiv agg (D1 * D2) D_CONV hD12 hDC W hWnn

/-! #### Certified 1-Donor Distributions, Powers, and Non-FAR Folding -/

def blockDist1 (s : RState) : List ((Vec17 × CovSummary) × ℕ) :=
  (blockPMFNat s).map fun e => ((Vec17.single e.1.1 1, e.1.2), e.2)

def leaveDist1 (s : RState) : List ((Vec17 × CovSummary) × ℕ) :=
  (leavePMFNat s).map fun e => ((Vec17.single e.1.1 1, e.1.2), e.2)

theorem groupDom_block1 (s : RState) :
    GroupDom (fun _ : Fin 1 => blockProb s) D_PMF (blockDist1 s) :=
  groupDom_single_of_sound (blockPMFNat_sound s) (blockProb_nonneg s)

theorem groupDom_leave1 (s : RState) :
    GroupDom (fun _ : Fin 1 => stateLeaveProb s) D_PMF (leaveDist1 s) :=
  groupDom_single_of_sound (leavePMFNat_sound s) (stateLeaveProb_nonneg s)

theorem lastGroupDom_block1 (s : RState) :
    LastGroupDom (fun _ : Fin 1 => lastBlockProb s) D_PMF (lastBlockPMFNat s) :=
  lastGroupDom_single_of_sound (lastBlockPMFNat_sound s) (lastBlockProb_nonneg s)

theorem lastGroupDom_farLeave1 :
    LastGroupDom (fun _ : Fin 1 => farLastLeaveProb) D_PMF farLastLeavePMFNat :=
  lastGroupDom_single_of_sound farLastLeavePMFNat_sound farLastLeaveProb_nonneg

def convolvePow (pStep : Vec17 → Vec17) (stepDist : List ((Vec17 × CovSummary) × ℕ)) (D_step : ℕ) :
    ℕ → List ((Vec17 × CovSummary) × ℕ)
  | 0 => unitDist
  | n + 1 => convolveDist pStep D_CONV D_step (convolvePow pStep stepDist D_step n) stepDist

def convolveLastPow (stepDist : List (CovSummary × ℕ)) (D_step : ℕ) :
    ℕ → List (CovSummary × ℕ)
  | 0 => unitLastDist
  | n + 1 => convolveLastDist D_CONV D_step (convolveLastPow stepDist D_step n) stepDist

def finAddOneEquiv (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun := fun x => match x with
    | Sum.inl i => i.castSucc
    | Sum.inr _ => Fin.last n
  invFun := fun j => if h : j.val < n then Sum.inl ⟨j.val, h⟩ else Sum.inr 0
  left_inv := fun x => by
    cases x with
    | inl i => simp [i.isLt]
    | inr u => fin_cases u; simp
  right_inv := fun j => by
    by_cases h : j.val < n
    · simp [h]
    · have hj : j.val = n := by omega
      simp [h]; ext; exact hj.symm

theorem groupDom_pow {prob : BlockOut → ℚ} {D_step : ℕ} (hD : 0 < D_step)
    (hprob : ∀ x, 0 ≤ prob x) {stepDist : List ((Vec17 × CovSummary) × ℕ)}
    (h1 : GroupDom (fun _ : Fin 1 => prob) D_step stepDist)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec) :
    ∀ n : ℕ, GroupDom (fun _ : Fin n => prob) D_CONV (convolvePow pStep stepDist D_step n)
  | 0 => groupDom_empty _
  | n + 1 => by
    have hDC : 0 < D_CONV := by decide
    have ih := groupDom_pow hD hprob h1 pStep hpStep_sum hpStep_le n
    have hc := groupDom_convolve hDC hD (fun _ x => hprob x) ih h1 pStep hpStep_sum hpStep_le
    refine groupDom_equiv (finAddOneEquiv n) ?_
    have heq : (fun i : Fin n ⊕ Fin 1 => prob) =
        Sum.elim (fun _ : Fin n => prob) (fun _ : Fin 1 => prob) := by
      funext i; cases i <;> rfl
    rw [heq]; exact hc

theorem lastGroupDom_pow {prob : (Fin 32 × Fin 32) → ℚ} {D_step : ℕ} (hD : 0 < D_step)
    (hprob : ∀ m, 0 ≤ prob m) {stepDist : List (CovSummary × ℕ)}
    (h1 : LastGroupDom (fun _ : Fin 1 => prob) D_step stepDist) :
    ∀ n : ℕ, LastGroupDom (fun _ : Fin n => prob) D_CONV (convolveLastPow stepDist D_step n)
  | 0 => lastGroupDom_empty _
  | n + 1 => by
    have hDC : 0 < D_CONV := by decide
    have ih := lastGroupDom_pow hD hprob h1 n
    have hc := lastGroupDom_convolve hDC hD (fun _ m => hprob m) ih h1
    refine lastGroupDom_equiv (finAddOneEquiv n) ?_
    have heq : (fun i : Fin n ⊕ Fin 1 => prob) =
        Sum.elim (fun _ : Fin n => prob) (fun _ : Fin 1 => prob) := by
      funext i; cases i <;> rfl
    rw [heq]; exact hc

def nonFarStates : List RState :=
  [.ON_0, .S1_a, .S1_b, .ON_W, .S1_W, .W1_a, .W1_b, .W1_W,
   .W2L, .W2, .C4_1, .C4_2, .MAX, .ON_P, .ADJ1, .C4_1W]

def allRStates : List RState := .FAR :: nonFarStates

theorem nonFarStates_nodup : nonFarStates.Nodup := by decide
theorem allRStates_nodup : allRStates.Nodup := by decide
theorem mem_nonFarStates_iff (s : RState) : s ∈ nonFarStates ↔ s ≠ .FAR := by
  cases s <;> decide
theorem mem_allRStates (s : RState) : s ∈ allRStates := by
  cases s <;> decide

def convolveStateList (pStep : Vec17 → Vec17) (v : Vec17) :
    List RState → List ((Vec17 × CovSummary) × ℕ)
  | [] => unitDist
  | s :: rest =>
    let acc := convolveStateList pStep v rest
    let c := v.get s
    if c == 0 then acc
    else convolveDist pStep D_CONV D_CONV acc (convolvePow pStep (blockDist1 s) D_PMF c)

def convolveLastStateList (v : Vec17) : List RState → List (CovSummary × ℕ)
  | [] => unitLastDist
  | s :: rest =>
    let acc := convolveLastStateList v rest
    let c := v.get s
    if c == 0 then acc
    else convolveLastDist D_CONV D_CONV acc (convolveLastPow (lastBlockPMFNat s) D_PMF c)

def convolveNonFar (pStep : Vec17 → Vec17) (v : Vec17) : List ((Vec17 × CovSummary) × ℕ) :=
  convolveStateList pStep v nonFarStates

def convolveLastNonFar (v : Vec17) : List (CovSummary × ℕ) :=
  convolveLastStateList v nonFarStates

theorem groupDom_stateList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sts : ι → RState) (v : Vec17)
    (hv : ∀ s : RState, (Finset.univ.filter fun d : ι => sts d = s).card = v.get s)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ w, (pStep w).sum = w.sum)
    (hpStep_le : ∀ w, VecLe w.toStateVec (pStep w).toStateVec) :
    ∀ L : List RState, L.Nodup →
      GroupDom (fun d : {d : ι // sts d ∈ L} => blockProb (sts d.1)) D_CONV
        (convolveStateList pStep v L)
  | [], _ => by
    let e0 : Fin 0 ≃ {d : ι // sts d ∈ ([] : List RState)} :=
      { toFun := Fin.elim0, invFun := fun ⟨_, h⟩ => absurd h List.not_mem_nil,
        left_inv := fun i => i.elim0, right_inv := fun ⟨_, h⟩ => absurd h List.not_mem_nil }
    exact groupDom_equiv e0 (groupDom_empty _)
  | s :: rest, hnd => by
    have hDC : 0 < D_CONV := by decide
    have hDP : 0 < D_PMF := by decide
    rw [List.nodup_cons] at hnd
    have ih := groupDom_stateList sts v hv pStep hpStep_sum hpStep_le rest hnd.2
    simp only [convolveStateList]
    by_cases hc : v.get s = 0
    · have hbeq : (v.get s == 0) = true := beq_iff_eq.mpr hc
      rw [if_pos hbeq]
      have hnone : ∀ d : ι, sts d ≠ s := by
        intro d hd
        have hpos : 0 < (Finset.univ.filter fun i : ι => sts i = s).card :=
          Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
        have hhs := hv s; omega
      let eR : {d : ι // sts d ∈ rest} ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
          invFun := fun ⟨d, hd⟩ => ⟨d, (List.mem_cons.mp hd).resolve_left (hnone d)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact groupDom_equiv eR ih
    · have hbeq : (v.get s == 0) = false := beq_false_of_ne hc
      rw [if_neg (by simp [hbeq])]
      have hcardS : Fintype.card {d : ι // sts d = s} = v.get s := by
        rw [Fintype.card_subtype]; exact hv s
      let eS : Fin (v.get s) ≃ {d : ι // sts d = s} :=
        (Fintype.equivFinOfCardEq hcardS).symm
      let eSplit : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun x => match x with
            | Sum.inl ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
            | Sum.inr j => ⟨(eS j).1, by rw [(eS j).2]; exact List.mem_cons_self⟩
          invFun := fun ⟨d, hd⟩ =>
            if h : sts d = s then Sum.inr (eS.symm ⟨d, h⟩)
            else Sum.inl ⟨d, (List.mem_cons.mp hd).resolve_left h⟩
          left_inv := fun x => by
            cases x with
            | inl d =>
              have hne : sts d.1 ≠ s := fun heq => hnd.1 (heq ▸ d.2)
              simp [hne]
            | inr j => simp [(eS j).2]
          right_inv := fun ⟨d, hd⟩ => by
            by_cases h : sts d = s <;> simp [h] }
      have hpow := groupDom_pow hDP (blockProb_nonneg s) (groupDom_block1 s)
        pStep hpStep_sum hpStep_le (v.get s)
      have hconv := groupDom_convolve hDC hDC (fun _ x => blockProb_nonneg s x)
        ih hpow pStep hpStep_sum hpStep_le
      refine groupDom_equiv eSplit ?_
      have heq : (fun x : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) =>
            blockProb (sts (eSplit x).1)) =
          Sum.elim (fun d : {d : ι // sts d ∈ rest} => blockProb (sts d.1))
            (fun _ : Fin (v.get s) => blockProb s) := by
        funext x; cases x with
        | inl d => rfl
        | inr j => simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, (eS j).2]
      rw [heq]; exact hconv

theorem lastGroupDom_stateList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sts : ι → RState) (v : Vec17)
    (hv : ∀ s : RState, (Finset.univ.filter fun d : ι => sts d = s).card = v.get s) :
    ∀ L : List RState, L.Nodup →
      LastGroupDom (fun d : {d : ι // sts d ∈ L} => lastBlockProb (sts d.1)) D_CONV
        (convolveLastStateList v L)
  | [], _ => by
    let e0 : Fin 0 ≃ {d : ι // sts d ∈ ([] : List RState)} :=
      { toFun := Fin.elim0, invFun := fun ⟨_, h⟩ => absurd h List.not_mem_nil,
        left_inv := fun i => i.elim0, right_inv := fun ⟨_, h⟩ => absurd h List.not_mem_nil }
    exact lastGroupDom_equiv e0 (lastGroupDom_empty _)
  | s :: rest, hnd => by
    have hDC : 0 < D_CONV := by decide
    have hDP : 0 < D_PMF := by decide
    rw [List.nodup_cons] at hnd
    have ih := lastGroupDom_stateList sts v hv rest hnd.2
    simp only [convolveLastStateList]
    by_cases hc : v.get s = 0
    · have hbeq : (v.get s == 0) = true := beq_iff_eq.mpr hc
      rw [if_pos hbeq]
      have hnone : ∀ d : ι, sts d ≠ s := by
        intro d hd
        have hpos : 0 < (Finset.univ.filter fun i : ι => sts i = s).card :=
          Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
        have hhs := hv s; omega
      let eR : {d : ι // sts d ∈ rest} ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
          invFun := fun ⟨d, hd⟩ => ⟨d, (List.mem_cons.mp hd).resolve_left (hnone d)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact lastGroupDom_equiv eR ih
    · have hbeq : (v.get s == 0) = false := beq_false_of_ne hc
      rw [if_neg (by simp [hbeq])]
      have hcardS : Fintype.card {d : ι // sts d = s} = v.get s := by
        rw [Fintype.card_subtype]; exact hv s
      let eS : Fin (v.get s) ≃ {d : ι // sts d = s} :=
        (Fintype.equivFinOfCardEq hcardS).symm
      let eSplit : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) ≃ {d : ι // sts d ∈ s :: rest} :=
        { toFun := fun x => match x with
            | Sum.inl ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
            | Sum.inr j => ⟨(eS j).1, by rw [(eS j).2]; exact List.mem_cons_self⟩
          invFun := fun ⟨d, hd⟩ =>
            if h : sts d = s then Sum.inr (eS.symm ⟨d, h⟩)
            else Sum.inl ⟨d, (List.mem_cons.mp hd).resolve_left h⟩
          left_inv := fun x => by
            cases x with
            | inl d =>
              have hne : sts d.1 ≠ s := fun heq => hnd.1 (heq ▸ d.2)
              simp [hne]
            | inr j => simp [(eS j).2]
          right_inv := fun ⟨d, hd⟩ => by
            by_cases h : sts d = s <;> simp [h] }
      have hpow := lastGroupDom_pow hDP (lastBlockProb_nonneg s) (lastGroupDom_block1 s) (v.get s)
      have hconv := lastGroupDom_convolve hDC hDC (fun _ m => lastBlockProb_nonneg s m) ih hpow
      refine lastGroupDom_equiv eSplit ?_
      have heq : (fun x : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) =>
            lastBlockProb (sts (eSplit x).1)) =
          Sum.elim (fun d : {d : ι // sts d ∈ rest} => lastBlockProb (sts d.1))
            (fun _ : Fin (v.get s) => lastBlockProb s) := by
        funext x; cases x with
        | inl d => rfl
        | inr j => simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, (eS j).2]
      rw [heq]; exact hconv

theorem groupDom_nonFar {q : ℕ} (sts : Fin q → RState) (v : Vec17)
    (hv : countVec sts = v.toStateVec)
    (pStep : Vec17 → Vec17)
    (hpStep_sum : ∀ w, (pStep w).sum = w.sum)
    (hpStep_le : ∀ w, VecLe w.toStateVec (pStep w).toStateVec) :
    GroupDom (fun d : {d : Fin q // sts d ≠ .FAR} => blockProb (sts d.1)) D_CONV
      (convolveNonFar pStep v) := by
  have hhv : ∀ s : RState, (Finset.univ.filter fun d : Fin q => sts d = s).card = v.get s :=
    fun s => congrFun hv s
  let e : {d : Fin q // sts d ∈ nonFarStates} ≃ {d : Fin q // sts d ≠ .FAR} :=
    { toFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mp hd⟩
      invFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mpr hd⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact groupDom_equiv e (groupDom_stateList sts v hhv pStep hpStep_sum hpStep_le nonFarStates nonFarStates_nodup)

theorem lastGroupDom_nonFar {q : ℕ} (sts : Fin q → RState) (v : Vec17)
    (hv : countVec sts = v.toStateVec) :
    LastGroupDom (fun d : {d : Fin q // sts d ≠ .FAR} => lastBlockProb (sts d.1)) D_CONV
      (convolveLastNonFar v) := by
  have hhv : ∀ s : RState, (Finset.univ.filter fun d : Fin q => sts d = s).card = v.get s :=
    fun s => congrFun hv s
  let e : {d : Fin q // sts d ∈ nonFarStates} ≃ {d : Fin q // sts d ≠ .FAR} :=
    { toFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mp hd⟩
      invFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mpr hd⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact lastGroupDom_equiv e (lastGroupDom_stateList sts v hhv nonFarStates nonFarStates_nodup)

/-! #### Fast `chooseFastStep`, `powScale`, `NatLookupTrie`, and `covMask` `or5Fast` Filter -/

/-- `O(k)` kernel-fast binomial coefficient `chooseFastStep n k = Nat.choose n k`. -/
def chooseFastStep (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseFastStep n k * (n - k) / (k + 1)

theorem chooseFastStep_eq (n : ℕ) : ∀ k : ℕ, chooseFastStep n k = Nat.choose n k
  | 0 => by simp [chooseFastStep]
  | k + 1 => by
    simp only [chooseFastStep, chooseFastStep_eq n k]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Iterative rescaled power `powScale D a m ≥ (a / D)^m * D_CONV` with bounded GMP size. -/
def powScale (D a : ℕ) : ℕ → ℕ
  | 0 => D_CONV
  | m + 1 => ceilDiv (powScale D a m * a) D

theorem pow_div_le_powScale {D a : ℕ} (hD : 0 < D) :
    ∀ m : ℕ, ((a : ℚ) / (D : ℚ)) ^ m ≤ (powScale D a m : ℚ) / (D_CONV : ℚ)
  | 0 => by
    have hDC : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
    simp [powScale, div_self hDC]
  | m + 1 => by
    have hDC : 0 < D_CONV := by decide
    have ih := pow_div_le_powScale (a := a) hD m
    rw [pow_succ]
    calc ((a : ℚ) / (D : ℚ)) ^ m * ((a : ℚ) / (D : ℚ))
        ≤ ((powScale D a m : ℚ) / (D_CONV : ℚ)) * ((a : ℚ) / (D : ℚ)) :=
          mul_le_mul_of_nonneg_right ih (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = ((powScale D a m * a : ℕ) : ℚ) / (D : ℚ) / (D_CONV : ℚ) := by
          simp only [Nat.cast_mul]; ring
      _ ≤ (ceilDiv (powScale D a m * a) D : ℚ) / (D_CONV : ℚ) :=
          div_le_div_of_nonneg_right (div_le_ceilDiv_rat hD) (Nat.cast_nonneg _)

theorem rat_pow_le_powScale {p : ℚ} {D a : ℕ} (hD : 0 < D) (hp : 0 ≤ p)
    (hle : p ≤ (a : ℚ) / (D : ℚ)) (m : ℕ) :
    p ^ m ≤ (powScale D a m : ℚ) / (D_CONV : ℚ) :=
  (pow_le_pow_left₀ hp hle m).trans (pow_div_le_powScale (a := a) hD m)

/-- Base-4 `ℕ → ℕ` lookup trie giving `O(depth)` (`≤ 7` GMP ops) array lookup in `decide +kernel`. -/
inductive NatLookupTrie where
  | empty : NatLookupTrie
  | leaf (v : ℕ) : NatLookupTrie
  | node (c0 c1 c2 c3 : NatLookupTrie) : NatLookupTrie

def NatLookupTrie.set : ℕ → ℕ → ℕ → NatLookupTrie → NatLookupTrie
  | 0, _, v, _ => .leaf v
  | d + 1, k, v, t =>
    let q := k / 4; let r := k % 4
    match t with
    | .node c0 c1 c2 c3 =>
      match r with
      | 0 => .node (NatLookupTrie.set d q v c0) c1 c2 c3
      | 1 => .node c0 (NatLookupTrie.set d q v c1) c2 c3
      | 2 => .node c0 c1 (NatLookupTrie.set d q v c2) c3
      | _ => .node c0 c1 c2 (NatLookupTrie.set d q v c3)
    | _ =>
      match r with
      | 0 => .node (NatLookupTrie.set d q v .empty) .empty .empty .empty
      | 1 => .node .empty (NatLookupTrie.set d q v .empty) .empty .empty
      | 2 => .node .empty .empty (NatLookupTrie.set d q v .empty) .empty
      | _ => .node .empty .empty .empty (NatLookupTrie.set d q v .empty)

def NatLookupTrie.get : ℕ → ℕ → NatLookupTrie → ℕ
  | 0, _, .leaf v => v
  | 0, _, _ => 0
  | d + 1, k, .node c0 c1 c2 c3 =>
    match k % 4 with
    | 0 => NatLookupTrie.get d (k / 4) c0
    | 1 => NatLookupTrie.get d (k / 4) c1
    | 2 => NatLookupTrie.get d (k / 4) c2
    | _ => NatLookupTrie.get d (k / 4) c3
  | _ + 1, _, _ => 0

def NatLookupTrie.ofList (d : ℕ) (l : List ℕ) : NatLookupTrie :=
  l.zipIdx.foldl (fun t e => NatLookupTrie.set d e.2 e.1 t) .empty

theorem NatLookupTrie.get_empty (d k : ℕ) : NatLookupTrie.get d k .empty = 0 := by
  cases d <;> rfl

theorem NatLookupTrie.get_set :
    ∀ (d k k' v : ℕ) (t : NatLookupTrie), k < 4 ^ d → k' < 4 ^ d →
      NatLookupTrie.get d k' (NatLookupTrie.set d k v t) =
        if k' = k then v else NatLookupTrie.get d k' t
  | 0, k, k', v, _, hk, hk' => by
    have hk0 : k = 0 := by omega
    have hk'0 : k' = 0 := by omega
    subst hk0; subst hk'0; simp [NatLookupTrie.set, NatLookupTrie.get]
  | d + 1, k, k', v, t, hk, hk' => by
    have hq : k / 4 < 4 ^ d := by rw [pow_succ'] at hk; omega
    have hq' : k' / 4 < 4 ^ d := by rw [pow_succ'] at hk'; omega
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hr' : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
    have hdiag : ∀ (t0 : NatLookupTrie), k % 4 = k' % 4 →
        (if k' / 4 = k / 4 then v else NatLookupTrie.get d (k' / 4) t0) =
        if k' = k then v else NatLookupTrie.get d (k' / 4) t0 := fun t0 hmod => by
      by_cases hqq : k' / 4 = k / 4
      · have heq : k' = k := by omega
        rw [if_pos hqq, if_pos heq]
      · have hne : k' ≠ k := by omega
        rw [if_neg hqq, if_neg hne]
    cases t with
    | node c0 c1 c2 c3 =>
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;>
      · simp only [NatLookupTrie.set, NatLookupTrie.get, h1, h2]
        first
        | (rw [get_set d (k / 4) (k' / 4) v _ hq hq']; exact hdiag _ (by omega))
        | ((have hne : k' ≠ k := by omega); rw [if_neg hne])
    | empty =>
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;>
      · simp only [NatLookupTrie.set, NatLookupTrie.get, h1, h2, get_empty]
        first
        | (rw [get_set d (k / 4) (k' / 4) v .empty hq hq', hdiag .empty (by omega), get_empty])
        | ((have hne : k' ≠ k := by omega); rw [if_neg hne])
    | leaf _ =>
      rcases hr with h1 | h1 | h1 | h1 <;> rcases hr' with h2 | h2 | h2 | h2 <;>
      · simp only [NatLookupTrie.set, NatLookupTrie.get, h1, h2, get_empty]
        first
        | (rw [get_set d (k / 4) (k' / 4) v .empty hq hq', hdiag .empty (by omega), get_empty])
        | ((have hne : k' ≠ k := by omega); rw [if_neg hne])

theorem NatLookupTrie.get_ofList (d : ℕ) (l : List ℕ) (hlen : l.length ≤ 4 ^ d)
    (i : ℕ) (hi : i < l.length) :
    (NatLookupTrie.ofList d l).get d i = l.getD i 0 := by
  have aux : ∀ (l' : List ℕ) (start : ℕ) (t : NatLookupTrie),
      start + l'.length ≤ 4 ^ d →
      ∀ j : ℕ, j < 4 ^ d →
        ((l'.zipIdx start).foldl (fun acc e => NatLookupTrie.set d e.2 e.1 acc) t).get d j =
          if h : start ≤ j ∧ j < start + l'.length then l'.getD (j - start) 0
          else t.get d j := by
    intro l'
    induction l' with
    | nil =>
      intro start t _ j _
      simp only [List.zipIdx_nil, List.foldl_nil, List.length_nil, add_zero]
      split_ifs with h; omega; rfl
    | cons hd tl ih =>
      intro start t hbound j hj
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons] at hbound ⊢
      have hstart : start < 4 ^ d := by omega
      rw [ih (start + 1) (NatLookupTrie.set d start hd t) (by omega) j hj]
      by_cases htl : start + 1 ≤ j ∧ j < start + 1 + tl.length
      · have hfull : start ≤ j ∧ j < start + (tl.length + 1) := by omega
        rw [dif_pos htl, dif_pos hfull]
        have hsub : j - start = (j - (start + 1)) + 1 := by omega
        rw [hsub]; rfl
      · rw [dif_neg htl, NatLookupTrie.get_set d start j hd t hstart hj]
        by_cases heq : j = start
        · subst heq
          have hfull : j ≤ j ∧ j < j + (tl.length + 1) := by omega
          rw [if_pos rfl, dif_pos hfull, Nat.sub_self]; rfl
        · have hnot : ¬ (start ≤ j ∧ j < start + (tl.length + 1)) := by omega
          rw [if_neg heq, dif_neg hnot]
  have h0 := aux l 0 .empty (by simpa using hlen) i (by omega)
  have hi0 : 0 ≤ i ∧ i < 0 + l.length := by omega
  simpa only [NatLookupTrie.ofList, dif_pos hi0, Nat.sub_zero] using h0

theorem covMask_lt (cs : CovSummary) : covMask cs < 32 := by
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

theorem covEvalNat_merge_zero_of_or5 {cs1 cs2 : CovSummary}
    (h : or5Fast (covMask cs1) (covMask cs2) ≠ 31) :
    covEvalNat (covMerge cs1 cs2) = 0 := by
  apply covEvalNat_merge_zero_of_mask
  have h1 := covMask_lt cs1
  have h2 := covMask_lt cs2
  have hor := or5Fast_eq_lor ⟨covMask cs1, h1⟩ ⟨covMask cs2, h2⟩
  have hlt : covMask cs1 ||| covMask cs2 < 32 := Nat.or_lt_two_pow (n := 5) h1 h2
  have hand : ((covMask cs1 ||| covMask cs2) &&& 31) = covMask cs1 ||| covMask cs2 := by
    have h32 : ∀ n : Fin 32, (n.val &&& 31) = n.val := by decide +kernel
    exact h32 ⟨_, hlt⟩
  rw [hand, ← hor]
  exact h

/-! #### Polymorphic Exact Stay/Leave Binomial Decomposition (`iid_stay_leave_split`) -/

/-- Exact stay/leave binomial decomposition for `n` i.i.d. draws from ANY distribution `p : Ω → ℚ`
    with distinguished stay outcome `stay : Ω` and ANY permutation-invariant payoff `G`. -/
theorem iid_stay_leave_split {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℚ) (stay : Ω) (n : ℕ) (G : (Fin n → Ω) → ℚ)
    (hG_perm : ∀ (σ : Equiv.Perm (Fin n)) (xs : Fin n → Ω), G (xs ∘ σ) = G xs) :
    ∑ xs : Fin n → Ω, (∏ d : Fin n, p (xs d)) * G xs =
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℚ) * (p stay) ^ (n - k) *
        ∑ ys : Fin k → Ω,
          (∏ j : Fin k, if ys j = stay then 0 else p (ys j)) *
          G (fun d => if h : d.val < k then ys ⟨d.val, h⟩ else stay) := by
  let pad : ∀ {k : ℕ}, (Fin k → Ω) → (Fin n → Ω) :=
    fun {k} ys d => if h : d.val < k then ys ⟨d.val, h⟩ else stay
  have hpartL :
      ∑ xs : Fin n → Ω, (∏ d : Fin n, p (xs d)) * G xs =
      ∑ L : Finset (Fin n), ∑ xs : Fin n → Ω,
        if (Finset.univ.filter fun d : Fin n => xs d ≠ stay) = L
        then (∏ d : Fin n, p (xs d)) * G xs else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (Finset.univ.filter fun d : Fin n => xs d ≠ stay)]
    simp
  rw [hpartL]
  have hL_eval : ∀ L : Finset (Fin n),
      (∑ xs : Fin n → Ω,
        if (Finset.univ.filter fun d : Fin n => xs d ≠ stay) = L
        then (∏ d : Fin n, p (xs d)) * G xs else 0) =
      (p stay) ^ (n - L.card) *
        ∑ ys : Fin L.card → Ω,
          (∏ j : Fin L.card, if ys j = stay then 0 else p (ys j)) * G (pad ys) := by
    intro L
    set k := L.card
    have hk_le : k ≤ n := by simpa [k] using L.card_le_univ
    let S_k : Finset (Fin n) := Finset.univ.filter fun d : Fin n => d.val < k
    have hcard_Sk : S_k.card = k := by
      have hbij : S_k.card = (Finset.univ : Finset (Fin k)).card :=
        Finset.card_bij (fun d hd => ⟨d.val, (Finset.mem_filter.mp hd).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    have he1 : Nonempty (S_k ≃ L) :=
      ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard_Sk, k])⟩
    have he2 : Nonempty (({d : Fin n // d ∉ S_k}) ≃ ({d : Fin n // d ∉ L})) := by
      refine ⟨Fintype.equivOfCardEq ?_⟩
      have c1 : Fintype.card {d : Fin n // d ∉ S_k} = n - k := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun d : Fin n => d ∉ S_k) = Finset.univ \ S_k := by ext d; simp
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_Sk]
      have c2 : Fintype.card {d : Fin n // d ∉ L} = n - k := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun d : Fin n => d ∉ L) = Finset.univ \ L := by ext d; simp
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      exact c1.trans c2.symm
    let e1 : S_k ≃ L := Classical.choice he1
    let e2 : {d : Fin n // d ∉ S_k} ≃ {d : Fin n // d ∉ L} := Classical.choice he2
    let σ : Equiv.Perm (Fin n) :=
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
    have hσ_mem : ∀ d : Fin n, σ d ∈ L ↔ d ∈ S_k := fun d => by
      by_cases h : d ∈ S_k
      · simp [σ, h, (e1 ⟨d, h⟩).property]
      · simp [σ, h, (e2 ⟨d, h⟩).property]
    let eFun : (Fin n → Ω) ≃ (Fin n → Ω) :=
      { toFun := fun xs => xs ∘ σ.symm, invFun := fun xs => xs ∘ σ,
        left_inv := fun xs => by funext d; simp, right_inv := fun xs => by funext d; simp }
    rw [← eFun.sum_comp]
    have hred : ∀ xs : Fin n → Ω,
        (if (Finset.univ.filter fun d : Fin n => (eFun xs) d ≠ stay) = L
         then (∏ d : Fin n, p ((eFun xs) d)) * G (eFun xs) else 0) =
        (if (Finset.univ.filter fun d : Fin n => xs d ≠ stay) = S_k
         then (∏ d : Fin n, p (xs d)) * G xs else 0) := by
      intro xs
      have hfilt : ((Finset.univ.filter fun d : Fin n => xs (σ.symm d) ≠ stay) = L) ↔
          ((Finset.univ.filter fun d : Fin n => xs d ≠ stay) = S_k) := by
        constructor
        · intro h; ext d
          have hd := Finset.ext_iff.mp h (σ d)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
            hσ_mem] at hd ⊢
          exact hd
        · intro h; ext d
          have hd := Finset.ext_iff.mp h (σ.symm d)
          have hmem : σ.symm d ∈ S_k ↔ d ∈ L := by
            simpa only [Equiv.apply_symm_apply] using (hσ_mem (σ.symm d)).symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem] at hd ⊢
          exact hd
      have hpr : ∏ d : Fin n, p (xs (σ.symm d)) = ∏ d : Fin n, p (xs d) :=
        Equiv.prod_comp σ.symm (fun d => p (xs d))
      exact ite_congr (propext hfilt) (fun _ => by
        change (∏ d : Fin n, p (xs (σ.symm d))) * G (xs ∘ σ.symm) = (∏ d : Fin n, p (xs d)) * G xs
        rw [hpr, hG_perm σ.symm xs]) (fun _ => rfl)
    simp_rw [hred]
    let eS : (Fin n → Ω) ≃ (Fin k → Ω) × ({d : Fin n // ¬ d.val < k} → Ω) :=
      { toFun := fun xs => (fun j => xs ⟨j.val, by omega⟩, fun d => xs d.val)
        invFun := fun q d => if h : d.val < k then q.1 ⟨d.val, h⟩ else q.2 ⟨d, h⟩
        left_inv := fun xs => by funext d; by_cases h : d.val < k <;> simp [h]
        right_inv := fun q => by
          apply Prod.ext <;> funext j
          · simp [j.isLt]
          · simp [j.property] }
    rw [← eS.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ys _ => ?_
    let stayAll : {d : Fin n // ¬ d.val < k} → Ω := fun _ => stay
    have honly : ∀ zs : {d : Fin n // ¬ d.val < k} → Ω,
        (if (Finset.univ.filter fun d : Fin n => eS.symm (ys, zs) d ≠ stay) = S_k
         then (∏ d : Fin n, p (eS.symm (ys, zs) d)) * G (eS.symm (ys, zs)) else 0) =
        if zs = stayAll then
          (p stay) ^ (n - k) * ((∏ j : Fin k, if ys j = stay then 0 else p (ys j)) * G (pad ys))
        else 0 := by
      intro zs
      by_cases hzs : zs = stayAll
      · subst hzs
        have hpad : eS.symm (ys, stayAll) = pad ys := by
          funext d; unfold pad stayAll; simp [eS]
        rw [if_pos rfl, hpad]
        by_cases hys : ∀ j : Fin k, ys j ≠ stay
        · have hfilt : (Finset.univ.filter fun d : Fin n => pad ys d ≠ stay) = S_k := by
            ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_k, pad]
            by_cases hd : d.val < k
            · simp [hd, hys ⟨d.val, hd⟩]
            · simp [hd]
          rw [if_pos hfilt]
          have hdisj : Disjoint S_k (Finset.univ \ S_k) := disjoint_sdiff_self_right
          have hunion : S_k ∪ (Finset.univ \ S_k) = Finset.univ :=
            Finset.union_sdiff_of_subset (Finset.subset_univ _)
          rw [← hunion, Finset.prod_union hdisj]
          have hp1 : ∏ d ∈ S_k, p (pad ys d) = ∏ j : Fin k, if ys j = stay then 0 else p (ys j) := by
            refine Finset.prod_bij (fun d hd => ⟨d.val, (Finset.mem_filter.mp hd).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
              (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun d hd => by
                have hlt : d.val < k := (Finset.mem_filter.mp hd).2
                simp [pad, hlt, hys ⟨d.val, hlt⟩])
          have hp2 : ∏ d ∈ Finset.univ \ S_k, p (pad ys d) = (p stay) ^ (n - k) := by
            have hconst : ∀ d ∈ Finset.univ \ S_k, p (pad ys d) = p stay := by
              intro d hd
              have hnot : ¬ d.val < k := by simpa [S_k] using (Finset.mem_sdiff.mp hd).2
              simp [pad, hnot]
            rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_sdiff,
              Finset.inter_univ, Finset.card_fin, hcard_Sk]
          rw [hp1, hp2]; ring
        · obtain ⟨j₀, hj₀⟩ := Classical.not_forall.mp hys
          have hjeq : ys j₀ = stay := Classical.not_not.mp hj₀
          have hfilt : (Finset.univ.filter fun d : Fin n => pad ys d ≠ stay) ≠ S_k := by
            intro heq
            have hm := Finset.ext_iff.mp heq ⟨j₀.val, by omega⟩
            simp [S_k, pad, j₀.isLt, hjeq] at hm
          rw [if_neg hfilt]
          have h0 : ∏ j : Fin k, (if ys j = stay then 0 else p (ys j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hjeq])
          rw [h0, zero_mul, mul_zero]
      · rw [if_neg hzs]
        have hex : ∃ d : {d : Fin n // ¬ d.val < k}, zs d ≠ stay := by
          by_contra hall; apply hzs; funext d; exact Classical.not_not.mp (not_exists.mp hall d)
        obtain ⟨d₀, hd₀⟩ := hex
        have hfilt : (Finset.univ.filter fun d : Fin n => eS.symm (ys, zs) d ≠ stay) ≠ S_k := by
          intro heq
          have hm := Finset.ext_iff.mp heq d₀.val
          simp [S_k, eS, d₀.property, hd₀] at hm
        rw [if_neg hfilt]
    simp_rw [honly]
    rw [Finset.sum_ite_eq' Finset.univ stayAll, if_pos (Finset.mem_univ _)]
  simp_rw [hL_eval]
  have hpart :
      ∑ L : Finset (Fin n),
        (p stay) ^ (n - L.card) *
          ∑ ys : Fin L.card → Ω,
            (∏ j : Fin L.card, if ys j = stay then 0 else p (ys j)) * G (pad ys) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (p stay) ^ (n - L.card) *
            ∑ ys : Fin L.card → Ω,
              (∏ j : Fin L.card, if ys j = stay then 0 else p (ys j)) * G (pad ys) := by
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
  have hconst : ∀ L ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (p stay) ^ (n - L.card) *
        ∑ ys : Fin L.card → Ω,
          (∏ j : Fin L.card, if ys j = stay then 0 else p (ys j)) * G (pad ys) =
      (p stay) ^ (n - k) *
        ∑ ys : Fin k → Ω,
          (∏ j : Fin k, if ys j = stay then 0 else p (ys j)) * G (pad ys) := by
    intro L hL
    have hcard : L.card = k := (Finset.mem_powersetCard.mp hL).2
    subst hcard; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul, mul_assoc]

/-! #### `O(q)` 1D ON/OFF Poisson-Binomial Engine (Tier-3 Fast Path & Jump-Cap Tails) -/

/-- `OnDistDom prob D d`: the 1D integer distribution `d` (scaled by `D`) soundly dominates
    the distribution of `#{i | isOnRState (xs i).1}` under `∏ i, prob i (xs i)`. -/
def OnDistDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prob : ι → BlockOut → ℚ) (D : ℕ) (d : List ℕ) : Prop :=
  ∀ (val : ℕ → ℚ), (∀ nu, 0 ≤ val nu) →
    ∀ (F : (ι → BlockOut) → ℚ), (∀ xs, 0 ≤ F xs) →
      (∀ xs, (∀ i, (xs i).1 ≠ .ADJ1) →
        F xs ≤ val ((Finset.univ.filter fun i : ι => isOnRState (xs i).1 = true).card)) →
      ∑ xs : ι → BlockOut, (∏ i : ι, prob i (xs i)) * F xs ≤
        ((d.zipIdx.map fun e => (e.1 : ℚ) * val e.2).sum) / (D : ℚ)

def onDistUnit : List ℕ := [D_CONV]

def onDistStepAux (D_step pOff pOn prev : ℕ) : List ℕ → List ℕ
  | [] => if prev == 0 then [] else [ceilDiv (prev * pOn) D_step]
  | a :: rest => ceilDiv (a * pOff + prev * pOn) D_step :: onDistStepAux D_step pOff pOn a rest

def onDistStep (D_step pOff pOn : ℕ) (d : List ℕ) : List ℕ :=
  onDistStepAux D_step pOff pOn 0 d

def onDistStepN (D_step pOff pOn : ℕ) : ℕ → List ℕ → List ℕ
  | 0, d => d
  | n + 1, d => onDistStep D_step pOff pOn (onDistStepN D_step pOff pOn n d)

def onDistOfStateList (v : Vec17) : List RState → List ℕ → List ℕ
  | [], d => d
  | s :: rest, d =>
    onDistStepN D_PMF (offEndNat s) (onEndNat s) (v.get s) (onDistOfStateList v rest d)

def onDistOfVec (v : Vec17) : List ℕ := onDistOfStateList v allRStates onDistUnit
def onDistOfNonFar (v : Vec17) : List ℕ := onDistOfStateList v nonFarStates onDistUnit

def onDistEvalNat (yOfOn : ℕ → ℕ) (d : List ℕ) : ℕ :=
  (d.zipIdx.map fun e => e.1 * yOfOn e.2).sum

theorem onDistEvalNat_cast (yOfOn : ℕ → ℕ) (S_Y : ℕ) (d : List ℕ) :
    (d.zipIdx.map fun e => (e.1 : ℚ) * ((yOfOn e.2 : ℚ) / (S_Y : ℚ))).sum =
      (onDistEvalNat yOfOn d : ℚ) / (S_Y : ℚ) := by
  unfold onDistEvalNat
  generalize d.zipIdx = L
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih, add_div, mul_div_assoc]

theorem onDistDom_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {prob : ι₂ → BlockOut → ℚ} {D : ℕ} {d : List ℕ}
    (h : OnDistDom (fun i => prob (e i)) D d) :
    OnDistDom prob D d := by
  intro val hval F hFnn hF
  let eF : (ι₁ → BlockOut) ≃ (ι₂ → BlockOut) := Equiv.arrowCongr e (Equiv.refl BlockOut)
  rw [← eF.sum_comp]
  have h1 : ∑ xs : ι₁ → BlockOut, (∏ j : ι₂, prob j (eF xs j)) * F (eF xs) =
      ∑ xs : ι₁ → BlockOut, (∏ i : ι₁, prob (e i) (xs i)) * F (eF xs) := by
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [← e.prod_comp]; congr 1
    refine Finset.prod_congr rfl fun i _ => by simp [eF]
  rw [h1]
  refine h val hval (fun xs => F (eF xs)) (fun _ => hFnn _) ?_
  intro xs hnadj
  have hcard : (Finset.univ.filter fun j : ι₂ => isOnRState (eF xs j).1 = true).card =
      (Finset.univ.filter fun i : ι₁ => isOnRState (xs i).1 = true).card := by
    refine Finset.card_bij (fun j _ => e.symm j) (fun j hj => ?_) (fun _ _ _ _ he => e.symm.injective he) (fun i hi => ?_)
    · rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by simpa [eF] using hj.2⟩
    · rw [Finset.mem_filter] at hi
      refine ⟨e i, ?_, e.symm_apply_apply i⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa [eF] using hi.2⟩
  rw [← hcard]
  exact hF (eF xs) (fun j => by simpa [eF] using hnadj (e.symm j))

theorem onDistDom_empty (prob : Fin 0 → BlockOut → ℚ) :
    OnDistDom prob D_CONV onDistUnit := by
  intro val _ F _ hF
  have h1 : ∑ xs : Fin 0 → BlockOut, (∏ i : Fin 0, prob i (xs i)) * F xs = F Fin.elim0 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro x _ hne; exact absurd (funext fun i => i.elim0) hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1]
  have hDC : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
  simp only [onDistUnit, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, mul_div_cancel_left₀ _ hDC]
  have hc0 : (Finset.univ.filter fun i : Fin 0 => isOnRState (Fin.elim0 i : BlockOut).1 = true).card = 0 := by simp
  rw [← hc0]
  exact hF Fin.elim0 (fun i => i.elim0)

theorem onDistDom_detOff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r₀ : RState) (hr0 : isOnRState r₀ = false) (hrn : r₀ ≠ .ADJ1) :
    OnDistDom (fun _ : ι => fun x => if x = (r₀, zeroMask5) then (1 : ℚ) else 0) D_CONV onDistUnit := by
  intro val _ F _ hF
  let xs0 : ι → BlockOut := fun _ => (r₀, zeroMask5)
  have h1 : ∑ xs : ι → BlockOut,
      (∏ i : ι, if xs i = (r₀, zeroMask5) then (1 : ℚ) else 0) * F xs = F xs0 := by
    rw [Finset.sum_eq_single xs0]
    · simp [xs0]
    · intro xs _ hne
      have hex : ∃ i : ι, xs i ≠ (r₀, zeroMask5) := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1]
  have hDC : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
  simp only [onDistUnit, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, mul_div_cancel_left₀ _ hDC]
  have hc0 : (Finset.univ.filter fun i : ι => isOnRState (xs0 i).1 = true).card = 0 := by
    simp [xs0, hr0]
  rw [← hc0]
  exact hF xs0 (fun _ => hrn)

theorem onDistStepAux_sum_ge (D_step pOff pOn : ℕ) (hD : 0 < D_step)
    (val : ℕ → ℚ) (hval : ∀ nu, 0 ≤ val nu) :
    ∀ (d : List ℕ) (prev idx : ℕ),
      (prev : ℚ) * ((pOn : ℚ) / (D_step : ℚ)) * val idx +
      ((d.zipIdx idx).map fun e =>
        (e.1 : ℚ) * (((pOff : ℚ) / (D_step : ℚ)) * val e.2 +
          ((pOn : ℚ) / (D_step : ℚ)) * val (e.2 + 1))).sum ≤
      (((onDistStepAux D_step pOff pOn prev d).zipIdx idx).map fun e => (e.1 : ℚ) * val e.2).sum
  | [], prev, idx => by
    simp only [List.zipIdx_nil, List.map_nil, List.sum_nil, add_zero, onDistStepAux]
    by_cases hp : prev = 0
    · subst hp; simp
    · have hbeq : (prev == 0) = false := beq_false_of_ne hp
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.zipIdx_cons, List.zipIdx_nil,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hle : (prev : ℚ) * ((pOn : ℚ) / (D_step : ℚ)) ≤ (ceilDiv (prev * pOn) D_step : ℚ) := by
        rw [← mul_div_assoc, ← Nat.cast_mul]; exact div_le_ceilDiv_rat hD
      exact mul_le_mul_of_nonneg_right hle (hval idx)
  | a :: rest, prev, idx => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, onDistStepAux]
    have ih := onDistStepAux_sum_ge D_step pOff pOn hD val hval rest a (idx + 1)
    have hhd :
        (prev : ℚ) * ((pOn : ℚ) / (D_step : ℚ)) * val idx +
          (a : ℚ) * ((pOff : ℚ) / (D_step : ℚ)) * val idx ≤
        (ceilDiv (a * pOff + prev * pOn) D_step : ℚ) * val idx := by
      have hle : (prev : ℚ) * ((pOn : ℚ) / (D_step : ℚ)) + (a : ℚ) * ((pOff : ℚ) / (D_step : ℚ)) ≤
          (ceilDiv (a * pOff + prev * pOn) D_step : ℚ) := by
        have heq : (prev : ℚ) * ((pOn : ℚ) / (D_step : ℚ)) + (a : ℚ) * ((pOff : ℚ) / (D_step : ℚ)) =
            ((a * pOff + prev * pOn : ℕ) : ℚ) / (D_step : ℚ) := by
          simp only [Nat.cast_add, Nat.cast_mul]; ring
        rw [heq]; exact div_le_ceilDiv_rat hD
      calc (prev : ℚ) * ((pOn : ℚ) / (D_step : ℚ)) * val idx +
              (a : ℚ) * ((pOff : ℚ) / (D_step : ℚ)) * val idx
          = ((prev : ℚ) * ((pOn : ℚ) / (D_step : ℚ)) + (a : ℚ) * ((pOff : ℚ) / (D_step : ℚ))) * val idx := by ring
        _ ≤ (ceilDiv (a * pOff + prev * pOn) D_step : ℚ) * val idx :=
          mul_le_mul_of_nonneg_right hle (hval idx)
    linarith

theorem onDistDom_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {prob₁ : ι → BlockOut → ℚ} {D_d : ℕ} {d : List ℕ}
    (h1 : OnDistDom prob₁ D_d d)
    {prob₂ : BlockOut → ℚ} {D_step pOff pOn : ℕ} (hDstep : 0 < D_step)
    (hprob₂ : ∀ x, 0 ≤ prob₂ x)
    (hnadj₂ : ∀ m, prob₂ (.ADJ1, m) = 0)
    (hoff : (∑ x : BlockOut, if isOnRState x.1 then 0 else prob₂ x) ≤ (pOff : ℚ) / (D_step : ℚ))
    (hon : (∑ x : BlockOut, if isOnRState x.1 then prob₂ x else 0) ≤ (pOn : ℚ) / (D_step : ℚ)) :
    OnDistDom (Sum.elim prob₁ (fun _ : Fin 1 => prob₂)) D_d (onDistStep D_step pOff pOn d) := by
  intro val hval F hFnn hF
  let eS : (ι → BlockOut) × BlockOut ≃ (ι ⊕ Fin 1 → BlockOut) :=
    { toFun := fun p => Sum.elim p.1 (fun _ => p.2)
      invFun := fun f => (fun a => f (Sum.inl a), f (Sum.inr 0))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun x => by
        cases x with
        | inl a => rfl
        | inr j => fin_cases j; rfl }
  rw [← eS.sum_comp, Fintype.sum_prod_type]
  have hprod : ∀ (xs₁ : ι → BlockOut) (x₂ : BlockOut),
      (∏ j : ι ⊕ Fin 1, Sum.elim prob₁ (fun _ : Fin 1 => prob₂) j (eS (xs₁, x₂) j)) =
      (∏ a : ι, prob₁ a (xs₁ a)) * prob₂ x₂ := fun xs₁ x₂ => by
    rw [Fintype.prod_sum_type, Fin.prod_univ_one]; rfl
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
  let val' : ℕ → ℚ := fun nu =>
    ((pOff : ℚ) / (D_step : ℚ)) * val nu + ((pOn : ℚ) / (D_step : ℚ)) * val (nu + 1)
  have hval' : ∀ nu, 0 ≤ val' nu := fun nu =>
    add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hval nu))
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hval (nu + 1)))
  have hinner : ∀ xs₁ : ι → BlockOut, (∀ i, (xs₁ i).1 ≠ .ADJ1) →
      (∑ x₂ : BlockOut, prob₂ x₂ * F (eS (xs₁, x₂))) ≤
        val' ((Finset.univ.filter fun i : ι => isOnRState (xs₁ i).1 = true).card) := by
    intro xs₁ hnadj₁
    set nu := (Finset.univ.filter fun i : ι => isOnRState (xs₁ i).1 = true).card
    have hpt : ∀ x₂ : BlockOut,
        prob₂ x₂ * F (eS (xs₁, x₂)) ≤
        (if isOnRState x₂.1 then 0 else prob₂ x₂) * val nu +
        (if isOnRState x₂.1 then prob₂ x₂ else 0) * val (nu + 1) := by
      intro x₂
      by_cases hadj : x₂.1 = .ADJ1
      · rcases x₂ with ⟨r, m⟩; dsimp only at hadj; subst hadj
        rw [hnadj₂ m, zero_mul]
        exact add_nonneg (mul_nonneg (by split_ifs <;> simp) (hval nu))
          (mul_nonneg (by split_ifs <;> simp) (hval (nu + 1)))
      · have hnall : ∀ j : ι ⊕ Fin 1, (eS (xs₁, x₂) j).1 ≠ .ADJ1 := fun j => by
          cases j with
          | inl i => exact hnadj₁ i
          | inr _ => exact hadj
        have hcnt :
            (Finset.univ.filter fun j : ι ⊕ Fin 1 => isOnRState (eS (xs₁, x₂) j).1 = true).card =
            nu + if isOnRState x₂.1 then 1 else 0 := by
          have heq : {j : ι ⊕ Fin 1 // isOnRState (eS (xs₁, x₂) j).1 = true} ≃
              {i : ι // isOnRState (xs₁ i).1 = true} ⊕ {u : Fin 1 // isOnRState x₂.1 = true} :=
            { toFun := fun ⟨j, hj⟩ => match j, hj with
                | Sum.inl i, hi => Sum.inl ⟨i, hi⟩
                | Sum.inr u, hu => Sum.inr ⟨u, hu⟩
              invFun := fun y => match y with
                | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩
                | Sum.inr ⟨u, hu⟩ => ⟨Sum.inr u, hu⟩
              left_inv := fun ⟨j, _⟩ => by cases j <;> rfl
              right_inv := fun y => by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
          simp only [← Fintype.card_subtype]
          rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_subtype]
          congr 1
          by_cases hon2 : isOnRState x₂.1 = true
          · rw [if_pos hon2, Fintype.card_subtype]
            simp [hon2]
          · rw [if_neg hon2, Fintype.card_subtype]
            simp [hon2]
        have hFx := hF (eS (xs₁, x₂)) hnall
        rw [hcnt] at hFx
        by_cases hon2 : isOnRState x₂.1 = true
        · simp only [hon2, ↓reduceIte, zero_mul, zero_add] at hFx ⊢
          exact mul_le_mul_of_nonneg_left hFx (hprob₂ x₂)
        · simp only [hon2, Bool.false_eq_true, ↓reduceIte, add_zero, zero_mul] at hFx ⊢
          exact mul_le_mul_of_nonneg_left hFx (hprob₂ x₂)
    calc (∑ x₂ : BlockOut, prob₂ x₂ * F (eS (xs₁, x₂)))
        ≤ ∑ x₂ : BlockOut,
            ((if isOnRState x₂.1 then 0 else prob₂ x₂) * val nu +
             (if isOnRState x₂.1 then prob₂ x₂ else 0) * val (nu + 1)) :=
          Finset.sum_le_sum fun x₂ _ => hpt x₂
      _ = (∑ x₂ : BlockOut, if isOnRState x₂.1 then 0 else prob₂ x₂) * val nu +
          (∑ x₂ : BlockOut, if isOnRState x₂.1 then prob₂ x₂ else 0) * val (nu + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
      _ ≤ val' nu :=
          add_le_add (mul_le_mul_of_nonneg_right hoff (hval nu))
            (mul_le_mul_of_nonneg_right hon (hval (nu + 1)))
  have hstep1 := h1 val' hval'
    (fun xs₁ => ∑ x₂ : BlockOut, prob₂ x₂ * F (eS (xs₁, x₂)))
    (fun xs₁ => Finset.sum_nonneg fun x₂ _ => mul_nonneg (hprob₂ x₂) (hFnn _))
    hinner
  refine hstep1.trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hge := onDistStepAux_sum_ge D_step pOff pOn hDstep val hval d 0 0
  simpa only [Nat.cast_zero, zero_mul, zero_add, onDistStep, val'] using hge

theorem onDistDom_stepN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {prob₁ : ι → BlockOut → ℚ} {D_d : ℕ} {d : List ℕ}
    (h1 : OnDistDom prob₁ D_d d)
    {prob₂ : BlockOut → ℚ} {D_step pOff pOn : ℕ} (hDstep : 0 < D_step)
    (hprob₂ : ∀ x, 0 ≤ prob₂ x)
    (hnadj₂ : ∀ m, prob₂ (.ADJ1, m) = 0)
    (hoff : (∑ x : BlockOut, if isOnRState x.1 then 0 else prob₂ x) ≤ (pOff : ℚ) / (D_step : ℚ))
    (hon : (∑ x : BlockOut, if isOnRState x.1 then prob₂ x else 0) ≤ (pOn : ℚ) / (D_step : ℚ)) :
    ∀ n : ℕ, OnDistDom (Sum.elim prob₁ (fun _ : Fin n => prob₂)) D_d
      (onDistStepN D_step pOff pOn n d)
  | 0 => by
    let e0 : ι ≃ ι ⊕ Fin 0 :=
      { toFun := Sum.inl, invFun := fun x => match x with | Sum.inl a => a | Sum.inr j => j.elim0,
        left_inv := fun _ => rfl, right_inv := fun x => by cases x with | inl _ => rfl | inr j => exact j.elim0 }
    exact onDistDom_equiv e0 h1
  | n + 1 => by
    have ih := onDistDom_stepN h1 hDstep hprob₂ hnadj₂ hoff hon n
    have hs := onDistDom_step ih hDstep hprob₂ hnadj₂ hoff hon
    let e : (ι ⊕ Fin n) ⊕ Fin 1 ≃ ι ⊕ Fin (n + 1) :=
      { toFun := fun x => match x with
          | Sum.inl (Sum.inl a) => Sum.inl a
          | Sum.inl (Sum.inr i) => Sum.inr i.castSucc
          | Sum.inr _ => Sum.inr (Fin.last n)
        invFun := fun x => match x with
          | Sum.inl a => Sum.inl (Sum.inl a)
          | Sum.inr j => if h : j.val < n then Sum.inl (Sum.inr ⟨j.val, h⟩) else Sum.inr 0
        left_inv := fun x => by
          cases x with
          | inl y => cases y with | inl _ => rfl | inr i => simp [i.isLt]
          | inr u => fin_cases u; simp
        right_inv := fun x => by
          cases x with
          | inl _ => rfl
          | inr j =>
            by_cases h : j.val < n
            · simp [h]
            · have hj : j.val = n := by omega
              simp [h]; ext; exact hj.symm }
    refine onDistDom_equiv e ?_
    have heq : (fun x : (ι ⊕ Fin n) ⊕ Fin 1 => Sum.elim prob₁ (fun _ : Fin (n + 1) => prob₂) (e x)) =
        Sum.elim (Sum.elim prob₁ (fun _ : Fin n => prob₂)) (fun _ : Fin 1 => prob₂) := by
      funext x; rcases x with (a | i) | u <;> rfl
    rw [heq]; exact hs

theorem onDistDom_stateList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sts : ι → RState) (v : Vec17)
    (hv : ∀ s : RState, (Finset.univ.filter fun d : ι => sts d = s).card = v.get s) :
    ∀ L : List RState, L.Nodup →
      OnDistDom (fun d : {d : ι // sts d ∈ L} => blockProb (sts d.1)) D_CONV
        (onDistOfStateList v L onDistUnit)
  | [], _ => by
    let e0 : Fin 0 ≃ {d : ι // sts d ∈ ([] : List RState)} :=
      { toFun := Fin.elim0, invFun := fun ⟨_, h⟩ => absurd h List.not_mem_nil,
        left_inv := fun i => i.elim0, right_inv := fun ⟨_, h⟩ => absurd h List.not_mem_nil }
    exact onDistDom_equiv e0 (onDistDom_empty _)
  | s :: rest, hnd => by
    have hDP : 0 < D_PMF := by decide
    rw [List.nodup_cons] at hnd
    have ih := onDistDom_stateList sts v hv rest hnd.2
    have hstep := onDistDom_stepN ih hDP (blockProb_nonneg s) (blockProb_adj1_zero_all s)
      (offEndProb_le_nat s) (onEndProb_le_nat s) (v.get s)
    have hcardS : Fintype.card {d : ι // sts d = s} = v.get s := by
      rw [Fintype.card_subtype]; exact hv s
    let eS : Fin (v.get s) ≃ {d : ι // sts d = s} := (Fintype.equivFinOfCardEq hcardS).symm
    let eSplit : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) ≃ {d : ι // sts d ∈ s :: rest} :=
      { toFun := fun x => match x with
          | Sum.inl ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem s hd⟩
          | Sum.inr j => ⟨(eS j).1, by rw [(eS j).2]; exact List.mem_cons_self⟩
        invFun := fun ⟨d, hd⟩ =>
          if h : sts d = s then Sum.inr (eS.symm ⟨d, h⟩)
          else Sum.inl ⟨d, (List.mem_cons.mp hd).resolve_left h⟩
        left_inv := fun x => by
          cases x with
          | inl d => have hne : sts d.1 ≠ s := fun heq => hnd.1 (heq ▸ d.2); simp [hne]
          | inr j => simp [(eS j).2]
        right_inv := fun ⟨d, hd⟩ => by by_cases h : sts d = s <;> simp [h] }
    refine onDistDom_equiv eSplit ?_
    have heq : (fun x : {d : ι // sts d ∈ rest} ⊕ Fin (v.get s) => blockProb (sts (eSplit x).1)) =
        Sum.elim (fun d : {d : ι // sts d ∈ rest} => blockProb (sts d.1))
          (fun _ : Fin (v.get s) => blockProb s) := by
      funext x; cases x with
      | inl _ => rfl
      | inr j => simp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inr, (eS j).2]
    rw [heq]; exact hstep

theorem onDistDom_ofVec {q : ℕ} (sts : Fin q → RState) (v : Vec17)
    (hv : countVec sts = v.toStateVec) :
    OnDistDom (fun d : Fin q => blockProb (sts d)) D_CONV (onDistOfVec v) := by
  have hhv : ∀ s : RState, (Finset.univ.filter fun d : Fin q => sts d = s).card = v.get s :=
    fun s => congrFun hv s
  let e : {d : Fin q // sts d ∈ allRStates} ≃ Fin q :=
    { toFun := fun ⟨d, _⟩ => d, invFun := fun d => ⟨d, mem_allRStates _⟩,
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
  exact onDistDom_equiv e (onDistDom_stateList sts v hhv allRStates allRStates_nodup)

theorem onDistDom_ofNonFar {q : ℕ} (sts : Fin q → RState) (v : Vec17)
    (hv : countVec sts = v.toStateVec) :
    OnDistDom (fun d : {d : Fin q // sts d ≠ .FAR} => blockProb (sts d.1)) D_CONV
      (onDistOfNonFar v) := by
  have hhv : ∀ s : RState, (Finset.univ.filter fun d : Fin q => sts d = s).card = v.get s :=
    fun s => congrFun hv s
  let e : {d : Fin q // sts d ∈ nonFarStates} ≃ {d : Fin q // sts d ≠ .FAR} :=
    { toFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mp hd⟩
      invFun := fun ⟨d, hd⟩ => ⟨d, (mem_nonFarStates_iff _).mpr hd⟩
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
  exact onDistDom_equiv e (onDistDom_stateList sts v hhv nonFarStates nonFarStates_nodup)

/-- Reusable tail loop over `k = k0 .. k0 + steps - 1` accumulating
    `choose n k * powScale stay (n - k) * onDistEvalNat yOfOn (stepN k d)`. -/
def tailStepLoop (n stayNat lvOff lvOn : ℕ) (yOfOn : ℕ → ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | steps + 1, k, cBin, dCur, acc =>
    let term := cBin * powScale D_PMF stayNat (n - k) * onDistEvalNat yOfOn dCur
    let cNext := cBin * (n - k) / (k + 1)
    let dNext := onDistStep D_PMF lvOff lvOn dCur
    tailStepLoop n stayNat lvOff lvOn yOfOn steps (k + 1) cNext dNext (acc + term)

theorem tailStepLoop_eq (n stayNat lvOff lvOn : ℕ) (yOfOn : ℕ → ℕ) (d0 : List ℕ) :
    ∀ (steps k acc : ℕ),
      tailStepLoop n stayNat lvOff lvOn yOfOn steps k (Nat.choose n k)
        (onDistStepN D_PMF lvOff lvOn k d0) acc =
      acc + ∑ j ∈ Finset.range steps,
        Nat.choose n (k + j) * powScale D_PMF stayNat (n - (k + j)) *
          onDistEvalNat yOfOn (onDistStepN D_PMF lvOff lvOn (k + j) d0)
  | 0, _, acc => by simp [tailStepLoop]
  | steps + 1, k, acc => by
    simp only [tailStepLoop]
    have hch : Nat.choose n k * (n - k) / (k + 1) = Nat.choose n (k + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [hch]
    have hstep : onDistStep D_PMF lvOff lvOn (onDistStepN D_PMF lvOff lvOn k d0) =
        onDistStepN D_PMF lvOff lvOn (k + 1) d0 := rfl
    rw [hstep, tailStepLoop_eq n stayNat lvOff lvOn yOfOn d0 steps (k + 1)]
    rw [Finset.sum_range_succ']
    have hshift : ∀ j ∈ Finset.range steps,
        Nat.choose n (k + 1 + j) * powScale D_PMF stayNat (n - (k + 1 + j)) *
          onDistEvalNat yOfOn (onDistStepN D_PMF lvOff lvOn (k + 1 + j) d0) =
        Nat.choose n (k + (j + 1)) * powScale D_PMF stayNat (n - (k + (j + 1))) *
          onDistEvalNat yOfOn (onDistStepN D_PMF lvOff lvOn (k + (j + 1)) d0) := by
      intro j _
      have he : k + 1 + j = k + (j + 1) := by omega
      rw [he]
    rw [Finset.sum_congr rfl hshift]
    simp only [add_zero]
    omega

/-! #### Executable Pure-`ℕ` Backward-DP Row Evaluators & Universal Certified DP Theorem -/

def sumLastPairNat (fp : List (CovSummary × ℕ × ℕ))
    (distNF : List (CovSummary × ℕ × ℕ)) : ℕ :=
  distNF.foldl (fun acc1 e1 =>
    fp.foldl (fun acc2 e2 =>
      if or5Fast e1.2.1 e2.2.1 == 31 then
        acc2 + e1.2.2 * e2.2.2 * covEvalNat (covMerge e1.1 e2.1)
      else acc2) acc1) 0

theorem sumLastPairNat_eq (fp distNF : List (CovSummary × ℕ)) :
    sumLastPairNat (fp.map fun e => (e.1, covMask e.1, e.2))
      (distNF.map fun e => (e.1, covMask e.1, e.2)) =
    (distNF.map fun e1 =>
      (fp.map fun e2 => e1.2 * e2.2 * covEvalNat (covMerge e1.1 e2.1)).sum).sum := by
  have hinner : ∀ (e1 : CovSummary × ℕ) (l2 : List (CovSummary × ℕ)) (acc : ℕ),
      (l2.map fun e => (e.1, covMask e.1, e.2)).foldl (fun a e2 =>
        if or5Fast (covMask e1.1) e2.2.1 == 31 then
          a + e1.2 * e2.2.2 * covEvalNat (covMerge e1.1 e2.1)
        else a) acc =
      acc + (l2.map fun e2 => e1.2 * e2.2 * covEvalNat (covMerge e1.1 e2.1)).sum := by
    intro e1 l2
    induction l2 with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      by_cases hm : or5Fast (covMask e1.1) (covMask hd.1) = 31
      · rw [if_pos (beq_iff_eq.mpr hm), ih]; omega
      · have h0 := covEvalNat_merge_zero_of_or5 hm
        rw [if_neg (by simp [beq_false_of_ne hm]), ih, h0, mul_zero]; omega
  have houter : ∀ (l1 : List (CovSummary × ℕ)) (acc : ℕ),
      (l1.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc1 e1 =>
        (fp.map fun e => (e.1, covMask e.1, e.2)).foldl (fun acc2 e2 =>
          if or5Fast e1.2.1 e2.2.1 == 31 then
            acc2 + e1.2.2 * e2.2.2 * covEvalNat (covMerge e1.1 e2.1)
          else acc2) acc1) acc =
      acc + (l1.map fun e1 =>
        (fp.map fun e2 => e1.2 * e2.2 * covEvalNat (covMerge e1.1 e2.1)).sum).sum := by
    intro l1
    induction l1 with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      rw [hinner hd fp acc, ih]; omega
  simpa only [sumLastPairNat, zero_add] using houter distNF 0

def sumLastHeadLoop (nf : ℕ) (farLastPows : List (List (CovSummary × ℕ × ℕ)))
    (distNF : List (CovSummary × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, cBin, acc =>
    let w := cBin * powScale D_PMF farLastStayNat (nf - k)
    let fp := farLastPows.getD k []
    let s := sumLastPairNat fp distNF
    let cNext := cBin * (nf - k) / (k + 1)
    sumLastHeadLoop nf farLastPows distNF steps (k + 1) cNext (acc + w * s)

def sumLastTailLoop (nf : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, cBin, acc =>
    let term := cBin * powScale D_PMF farLastStayNat (nf - k) *
      powScale D_PMF farLastLeaveMassNat k
    let cNext := cBin * (nf - k) / (k + 1)
    sumLastTailLoop nf steps (k + 1) cNext (acc + term)

/-- Pure-`ℕ` certified last-block (`k = 0`) row evaluator with `O(1)` Tier-3 fast path. -/
def evalLastRowNat (S_Y k_jump : ℕ) (fastPred : Vec17 → Bool)
    (farLastPows : List (List (CovSummary × ℕ × ℕ))) (v : Vec17) : ℕ :=
  if fastPred v then S_Y
  else
    let nf := v.nFAR
    let distNF := (convolveLastNonFar v).map fun e => (e.1, covMask e.1, e.2)
    let kMax := min nf k_jump
    let headNum := sumLastHeadLoop nf farLastPows distNF (kMax + 1) 0 1 0
    let tailNum :=
      if k_jump < nf then
        let k0 := k_jump + 1
        sumLastTailLoop nf (nf - k_jump) k0 (chooseFastStep nf k0) 0 * (D_CONV * D_COV)
      else 0
    ceilDiv ((headNum + tailNum) * S_Y) (D_CONV ^ 3 * D_COV)

def sumStepPairNat (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie) (nfStay : ℕ)
    (fp : List (Vec17 × CovSummary × ℕ × ℕ))
    (distNF : List (Vec17 × CovSummary × ℕ × ℕ)) : ℕ :=
  distNF.foldl (fun acc1 e1 =>
    fp.foldl (fun acc2 e2 =>
      if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
        let c := covEvalNat (covMerge e1.2.1 e2.2.1)
        if c == 0 then acc2
        else
          let y := yPrevTrie.get 7 (proj ((e1.1.add e2.1).addSlot .FAR nfStay))
          acc2 + e1.2.2.2 * e2.2.2.2 * c * y
      else acc2) acc1) 0

theorem sumStepPairNat_eq (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie) (nfStay : ℕ)
    (fp distNF : List ((Vec17 × CovSummary) × ℕ)) :
    sumStepPairNat proj yPrevTrie nfStay
      (fp.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
      (distNF.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)) =
    (distNF.map fun e1 =>
      (fp.map fun e2 =>
        e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
          yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR nfStay))).sum).sum := by
  have hinner : ∀ (e1 : (Vec17 × CovSummary) × ℕ) (l2 : List ((Vec17 × CovSummary) × ℕ)) (acc : ℕ),
      (l2.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).foldl (fun a e2 =>
        if or5Fast (covMask e1.1.2) e2.2.2.1 == 31 then
          let c := covEvalNat (covMerge e1.1.2 e2.2.1)
          if c == 0 then a
          else
            let y := yPrevTrie.get 7 (proj ((e1.1.1.add e2.1).addSlot .FAR nfStay))
            a + e1.2 * e2.2.2.2 * c * y
        else a) acc =
      acc + (l2.map fun e2 =>
        e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
          yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR nfStay))).sum := by
    intro e1 l2
    induction l2 with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      by_cases hm : or5Fast (covMask e1.1.2) (covMask hd.1.2) = 31
      · rw [if_pos (beq_iff_eq.mpr hm)]
        by_cases hc : covEvalNat (covMerge e1.1.2 hd.1.2) = 0
        · rw [if_pos (beq_iff_eq.mpr hc), ih, hc]; simp
        · rw [if_neg (by simp [beq_false_of_ne hc]), ih]; omega
      · have h0 := covEvalNat_merge_zero_of_or5 hm
        rw [if_neg (by simp [beq_false_of_ne hm]), ih, h0]; simp
  have houter : ∀ (l1 : List ((Vec17 × CovSummary) × ℕ)) (acc : ℕ),
      (l1.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).foldl (fun acc1 e1 =>
        (fp.map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)).foldl (fun acc2 e2 =>
          if or5Fast e1.2.2.1 e2.2.2.1 == 31 then
            let c := covEvalNat (covMerge e1.2.1 e2.2.1)
            if c == 0 then acc2
            else
              let y := yPrevTrie.get 7 (proj ((e1.1.add e2.1).addSlot .FAR nfStay))
              acc2 + e1.2.2.2 * e2.2.2.2 * c * y
          else acc2) acc1) acc =
      acc + (l1.map fun e1 =>
        (fp.map fun e2 =>
          e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
            yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR nfStay))).sum).sum := by
    intro l1
    induction l1 with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      rw [hinner hd fp acc, ih]; omega
  simpa only [sumStepPairNat, zero_add] using houter distNF 0

def sumStepHeadLoop (nf : ℕ) (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie)
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (distNF : List (Vec17 × CovSummary × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, k, cBin, acc =>
    let w := cBin * powScale D_PMF farStayNat (nf - k)
    let fp := farPows.getD k []
    let s := sumStepPairNat proj yPrevTrie (nf - k) fp distNF
    let cNext := cBin * (nf - k) / (k + 1)
    sumStepHeadLoop nf proj yPrevTrie farPows distNF steps (k + 1) cNext (acc + w * s)

/-- Pure-`ℕ` certified interior-block (`k = 1..6`) row evaluator with `O(q)` Tier-3 fast path. -/
def evalStepRowNat (q k_jump : ℕ) (pStep : Vec17 → Vec17) (fastPred : Vec17 → Bool)
    (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie)
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ))) (v : Vec17) : ℕ :=
  let yOfOn : ℕ → ℕ := fun nu => yPrevTrie.get 7 (proj (Vec17.maxOnP q nu))
  if fastPred v then
    ceilDiv (onDistEvalNat yOfOn (onDistOfVec v)) D_CONV
  else
    let nf := v.nFAR
    let distNF := (convolveNonFar pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    let kMax := min nf k_jump
    let headNum := sumStepHeadLoop nf proj yPrevTrie farPows distNF (kMax + 1) 0 1 0
    let tailNum :=
      if k_jump < nf then
        let k0 := k_jump + 1
        let d0 := onDistStepN D_PMF farLeaveOffNat farLeaveOnNat k0 (onDistOfNonFar v)
        tailStepLoop nf farStayNat farLeaveOffNat farLeaveOnNat yOfOn
          (nf - k_jump) k0 (chooseFastStep nf k0) d0 0 * (D_CONV * D_COV)
      else 0
    ceilDiv (headNum + tailNum) (D_CONV ^ 3 * D_COV)

/-- Universal pure-`ℕ` executable 7-layer backward-DP witness checker (`k = 0..6`). -/
def dpCheckNat (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17) (fastPred : Vec17 → Bool)
    (states : Array Vec17) (proj : Vec17 → ℕ) (yNat : Array (Array ℕ)) : Bool :=
  let N := states.size
  decide (0 < S_Y) &&
  decide (N ≤ 4 ^ 7) &&
  decide (yNat.size = 7) &&
  (yNat.toList.all fun row => decide (row.size = N)) &&
  let farLastPows := (List.range (min q k_jump + 1)).map fun k =>
    (convolveLastPow farLastLeavePMFNat D_PMF k).map fun e => (e.1, covMask e.1, e.2)
  let farPows := (List.range (min q k_jump + 1)).map fun k =>
    (convolvePow pStep (leaveDist1 .FAR) D_PMF k).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
  let stList := states.toList
  let y0 := yNat.getD 0 #[]
  let ok0 := (stList.zip y0.toList).all fun p =>
    decide (evalLastRowNat S_Y k_jump fastPred farLastPows p.1 ≤ p.2)
  ok0 &&
  (List.range 6).all fun k =>
    let yPrevTrie := NatLookupTrie.ofList 7 (yNat.getD k #[]).toList
    let yCur := yNat.getD (k + 1) #[]
    (stList.zip yCur.toList).all fun p =>
      decide (evalStepRowNat q k_jump pStep fastPred proj yPrevTrie farPows p.1 ≤ p.2)

/-! #### Soundness Proof of `evalLastRowNat`, `evalStepRowNat`, and `dpCheckNat` -/

theorem sumLastHeadLoop_eq (nf : ℕ) (farLastPows : List (List (CovSummary × ℕ × ℕ)))
    (distNF : List (CovSummary × ℕ × ℕ)) :
    ∀ (steps k acc : ℕ),
      sumLastHeadLoop nf farLastPows distNF steps k (Nat.choose nf k) acc =
      acc + ∑ j ∈ Finset.range steps,
        Nat.choose nf (k + j) * powScale D_PMF farLastStayNat (nf - (k + j)) *
          sumLastPairNat (farLastPows.getD (k + j) []) distNF
  | 0, _, acc => by simp [sumLastHeadLoop]
  | steps + 1, k, acc => by
    simp only [sumLastHeadLoop]
    have hch : Nat.choose nf k * (nf - k) / (k + 1) = Nat.choose nf (k + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [hch, sumLastHeadLoop_eq nf farLastPows distNF steps (k + 1), Finset.sum_range_succ']
    have hsh : ∀ j ∈ Finset.range steps,
        Nat.choose nf (k + 1 + j) * powScale D_PMF farLastStayNat (nf - (k + 1 + j)) *
          sumLastPairNat (farLastPows.getD (k + 1 + j) []) distNF =
        Nat.choose nf (k + (j + 1)) * powScale D_PMF farLastStayNat (nf - (k + (j + 1))) *
          sumLastPairNat (farLastPows.getD (k + (j + 1)) []) distNF := by
      intro j _
      have he : k + 1 + j = k + (j + 1) := by omega
      rw [he]
    rw [Finset.sum_congr rfl hsh]; simp only [add_zero]; omega

theorem sumLastTailLoop_eq (nf : ℕ) :
    ∀ (steps k acc : ℕ),
      sumLastTailLoop nf steps k (Nat.choose nf k) acc =
      acc + ∑ j ∈ Finset.range steps,
        Nat.choose nf (k + j) * powScale D_PMF farLastStayNat (nf - (k + j)) *
          powScale D_PMF farLastLeaveMassNat (k + j)
  | 0, _, acc => by simp [sumLastTailLoop]
  | steps + 1, k, acc => by
    simp only [sumLastTailLoop]
    have hch : Nat.choose nf k * (nf - k) / (k + 1) = Nat.choose nf (k + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [hch, sumLastTailLoop_eq nf steps (k + 1), Finset.sum_range_succ']
    have hsh : ∀ j ∈ Finset.range steps,
        Nat.choose nf (k + 1 + j) * powScale D_PMF farLastStayNat (nf - (k + 1 + j)) *
          powScale D_PMF farLastLeaveMassNat (k + 1 + j) =
        Nat.choose nf (k + (j + 1)) * powScale D_PMF farLastStayNat (nf - (k + (j + 1))) *
          powScale D_PMF farLastLeaveMassNat (k + (j + 1)) := by
      intro j _
      have he : k + 1 + j = k + (j + 1) := by omega
      rw [he]
    rw [Finset.sum_congr rfl hsh]; simp only [add_zero]; omega

theorem sumStepHeadLoop_eq (nf : ℕ) (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie)
    (farPows : List (List (Vec17 × CovSummary × ℕ × ℕ)))
    (distNF : List (Vec17 × CovSummary × ℕ × ℕ)) :
    ∀ (steps k acc : ℕ),
      sumStepHeadLoop nf proj yPrevTrie farPows distNF steps k (Nat.choose nf k) acc =
      acc + ∑ j ∈ Finset.range steps,
        Nat.choose nf (k + j) * powScale D_PMF farStayNat (nf - (k + j)) *
          sumStepPairNat proj yPrevTrie (nf - (k + j)) (farPows.getD (k + j) []) distNF
  | 0, _, acc => by simp [sumStepHeadLoop]
  | steps + 1, k, acc => by
    simp only [sumStepHeadLoop]
    have hch : Nat.choose nf k * (nf - k) / (k + 1) = Nat.choose nf (k + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [hch, sumStepHeadLoop_eq nf proj yPrevTrie farPows distNF steps (k + 1), Finset.sum_range_succ']
    have hsh : ∀ j ∈ Finset.range steps,
        Nat.choose nf (k + 1 + j) * powScale D_PMF farStayNat (nf - (k + 1 + j)) *
          sumStepPairNat proj yPrevTrie (nf - (k + 1 + j)) (farPows.getD (k + 1 + j) []) distNF =
        Nat.choose nf (k + (j + 1)) * powScale D_PMF farStayNat (nf - (k + (j + 1))) *
          sumStepPairNat proj yPrevTrie (nf - (k + (j + 1))) (farPows.getD (k + (j + 1)) []) distNF := by
      intro j _
      have he : k + 1 + j = k + (j + 1) := by omega
      rw [he]
    rw [Finset.sum_congr rfl hsh]; simp only [add_zero]; omega

theorem list_getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (defv : α)
    (k : ℕ) (hk : k < n) :
    ((List.range n).map f).getD k defv = f k := by
  have hlt : k < ((List.range n).map f).length := by simp [hk]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]

/-- Soundness of `evalLastRowNat` for ANY `sts : Fin q → RState` with `countVec sts = v.toStateVec`. -/
theorem evalLastRowNat_sound (S_Y q k_jump : ℕ) (hSY : 0 < S_Y) (fastPred : Vec17 → Bool)
    (sts : Fin q → RState) (v : Vec17) (hv : countVec sts = v.toStateVec) :
    let farLastPows := (List.range (min q k_jump + 1)).map fun k =>
      (convolveLastPow farLastLeavePMFNat D_PMF k).map fun e => (e.1, covMask e.1, e.2)
    ringMultiVal 0 sts ≤ (evalLastRowNat S_Y k_jump fastPred farLastPows v : ℚ) / (S_Y : ℚ) := by
  intro farLastPows
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  have hDCOV : 0 < D_COV := by decide
  have hD3 : 0 < D_CONV ^ 3 * D_COV := by positivity
  unfold ringMultiVal
  unfold evalLastRowNat
  by_cases hfast : fastPred v = true
  · rw [if_pos hfast, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSY))]
    have hle1 : ∑ ms : Fin q → Fin 32 × Fin 32,
        (∏ d : Fin q, lastBlockProb (sts d) (ms d)) * blockCovExact ms ≤
        ∑ ms : Fin q → Fin 32 × Fin 32, (∏ d : Fin q, lastBlockProb (sts d) (ms d)) * 1 :=
      Finset.sum_le_sum fun ms _ =>
        mul_le_mul_of_nonneg_left (blockCovExact_le_one ms)
          (Finset.prod_nonneg fun d _ => lastBlockProb_nonneg _ _)
    refine hle1.trans ?_
    simp_rw [mul_one]
    rw [← Fintype.prod_sum]
    have h1 : ∀ d : Fin q, ∑ m : Fin 32 × Fin 32, lastBlockProb (sts d) m = 1 := fun d => by
      simpa only [mul_one] using
        (lastBlockEval_eq_sum_lastBlockProb (sts d) (fun _ => 1)).symm.trans (lastBlockEval_const_one _)
    simp [h1]
  · rw [if_neg hfast]
    -- Split `Fin q` into non-FAR `{d // sts d ≠ .FAR}` and FAR `Fin v.nFAR`
    set nf := v.nFAR
    have hnf_card : Fintype.card {d : Fin q // sts d = .FAR} = nf := by
      rw [Fintype.card_subtype]
      exact congrFun hv .FAR
    have hnf_le_q : nf ≤ q := by
      have := Fintype.card_subtype_le (fun d : Fin q => sts d = .FAR)
      rw [Fintype.card_fin] at this; omega
    let eFar : Fin nf ≃ {d : Fin q // sts d = .FAR} := (Fintype.equivFinOfCardEq hnf_card).symm
    let eSplit : {d : Fin q // sts d ≠ .FAR} ⊕ Fin nf ≃ Fin q :=
      { toFun := fun x => match x with | Sum.inl d => d.1 | Sum.inr j => (eFar j).1
        invFun := fun d => if h : sts d = .FAR then Sum.inr (eFar.symm ⟨d, h⟩) else Sum.inl ⟨d, h⟩
        left_inv := fun x => by
          cases x with
          | inl d => simp [d.2]
          | inr j => simp [(eFar j).2]
        right_inv := fun d => by by_cases h : sts d = .FAR <;> simp [h] }
    let eM : ({d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32) × (Fin nf → Fin 32 × Fin 32) ≃
        (Fin q → Fin 32 × Fin 32) :=
      { toFun := fun p d => Sum.elim p.1 p.2 (eSplit.symm d)
        invFun := fun ms => (fun d => ms d.1, fun j => ms (eFar j).1)
        left_inv := fun ⟨m1, m2⟩ => by
          apply Prod.ext
          · funext d; simp [eSplit, d.2]
          · funext j; simp [eSplit, (eFar j).2]
        right_inv := fun ms => by
          funext d; by_cases h : sts d = .FAR <;> simp [eSplit, h] }
    rw [← eM.sum_comp, Fintype.sum_prod_type]
    have hprodM : ∀ m1 m2,
        (∏ d : Fin q, lastBlockProb (sts d) (eM (m1, m2) d)) =
        (∏ d : {d : Fin q // sts d ≠ .FAR}, lastBlockProb (sts d.1) (m1 d)) *
        (∏ j : Fin nf, lastBlockProb .FAR (m2 j)) := fun m1 m2 => by
      rw [← eSplit.prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun d _ => by simp [eM, eSplit, d.2]
      · refine Finset.prod_congr rfl fun j _ => by simp [eM, eSplit, (eFar j).2]
    simp_rw [hprodM]
    -- Pull `m2` (FAR) to the outside and apply `iid_stay_leave_split`
    rw [Finset.sum_comm]
    have houter_eq :
        (∑ m2 : Fin nf → Fin 32 × Fin 32, ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
          (∏ d, lastBlockProb (sts d.1) (m1 d)) * (∏ j, lastBlockProb .FAR (m2 j)) *
            blockCovExact (eM (m1, m2))) =
        ∑ m2 : Fin nf → Fin 32 × Fin 32, (∏ j : Fin nf, lastBlockProb .FAR (m2 j)) *
          (∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
            (∏ d, lastBlockProb (sts d.1) (m1 d)) * blockCovExact (eM (m1, m2))) := by
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m1 _ => by ring
    rw [houter_eq]
    let G : (Fin nf → Fin 32 × Fin 32) → ℚ := fun m2 =>
      ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
        (∏ d, lastBlockProb (sts d.1) (m1 d)) * blockCovExact (eM (m1, m2))
    have hG_perm : ∀ (σ : Equiv.Perm (Fin nf)) (m2 : Fin nf → Fin 32 × Fin 32),
        G (m2 ∘ σ) = G m2 := by
      intro σ m2
      refine Finset.sum_congr rfl fun m1 _ => congrArg _ ?_
      let τ : Equiv.Perm (Fin q) :=
        eSplit.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans eSplit)
      have heq : eM (m1, m2 ∘ σ) = eM (m1, m2) ∘ τ := by
        funext d
        simp only [eM, τ, Function.comp_apply, Equiv.coe_fn_mk, Equiv.trans_apply,
          Equiv.symm_apply_apply]
        cases eSplit.symm d <;> rfl
      rw [heq]; exact blockCovExact_perm τ (eM (m1, m2))
    rw [show (∑ m2, (∏ j, lastBlockProb .FAR (m2 j)) * G m2) =
        ∑ k ∈ Finset.range (nf + 1),
          (Nat.choose nf k : ℚ) * farLastStayProb ^ (nf - k) *
            ∑ ys : Fin k → Fin 32 × Fin 32,
              (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5) from
      iid_stay_leave_split (lastBlockProb .FAR) zeroMask5 nf G hG_perm]
    -- Split `range (nf + 1)` into `k ≤ k_jump` (`range (min nf k_jump + 1)`) and `k > k_jump`
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (nf + 1)) (fun k => k ≤ k_jump)]
    have hhead_set : (Finset.range (nf + 1)).filter (fun k => k ≤ k_jump) =
        Finset.range (min nf k_jump + 1) := by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hhead_set]
    -- Bound each head term `k ≤ min nf k_jump`
    have hhead_le :
        (∑ k ∈ Finset.range (min nf k_jump + 1),
          (Nat.choose nf k : ℚ) * farLastStayProb ^ (nf - k) *
            ∑ ys : Fin k → Fin 32 × Fin 32,
              (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
        (sumLastHeadLoop nf farLastPows ((convolveLastNonFar v).map fun e => (e.1, covMask e.1, e.2))
          (min nf k_jump + 1) 0 1 0 : ℚ) / ((D_CONV ^ 3 * D_COV : ℕ) : ℚ) := by
      have hloop := sumLastHeadLoop_eq nf farLastPows
        ((convolveLastNonFar v).map fun e => (e.1, covMask e.1, e.2)) (min nf k_jump + 1) 0 0
      simp only [Nat.choose_zero_right, zero_add] at hloop
      rw [hloop, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_lt : k < min nf k_jump + 1 := Finset.mem_range.mp hk
      have hk_le_nf : k ≤ nf := by omega
      have hk_lt_q : k < min q k_jump + 1 := by omega
      have hfp : farLastPows.getD k [] =
          (convolveLastPow farLastLeavePMFNat D_PMF k).map fun e => (e.1, covMask e.1, e.2) :=
        list_getD_map_range (min q k_jump + 1) _ [] k hk_lt_q
      rw [hfp, sumLastPairNat_eq]
      -- Bound the inner double sum over `(m1, ys)` via `lastGroupDom_nonFar` & `lastGroupDom_pow`
      have hNF := lastGroupDom_nonFar sts v hv
      have hLV := lastGroupDom_pow hDP farLastLeaveProb_nonneg lastGroupDom_farLeave1 k
      let W0 : CovSummary → ℚ := fun cs => (covEvalNat cs : ℚ) / (D_COV : ℚ)
      have hW0_nn : ∀ cs, 0 ≤ W0 cs := fun cs => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcov_bd : ∀ (m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32)
          (ys : Fin k → Fin 32 × Fin 32) (cs1 cs2 : CovSummary),
          CovSound cs1
            (fun u => decide (∃ d, bitAt (m1 d).1.val u = true))
            (fun u => Finset.univ.filter fun d => bitAt (m1 d).2.val u = true) →
          CovSound cs2
            (fun u => @decide (∃ j : Fin k, bitAt (ys j).1.val u = true) Fintype.decidableExistsFintype)
            (fun u => Finset.univ.filter fun j => bitAt (ys j).2.val u = true) →
          blockCovExact (eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
            W0 (covMerge cs1 cs2) := by
        intro m1 ys cs1 cs2 hcs1 hcs2
        have hmer := covMerge_sound_sum hcs1 hcs2
        let msTot : Fin q → Fin 32 × Fin 32 :=
          eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)
        let emb : {d : Fin q // sts d ≠ .FAR} ⊕ Fin k ↪ Fin q :=
          ⟨fun x => match x with
            | Sum.inl d => d.1
            | Sum.inr j => (eFar ⟨j.val, by omega⟩).1,
           fun x y hxy => by
            dsimp only at hxy
            cases x with
            | inl d1 => cases y with
              | inl d2 => exact congrArg Sum.inl (Subtype.ext hxy)
              | inr j2 => exfalso; dsimp only at hxy; exact d1.2 (by rw [hxy]; exact (eFar ⟨j2.val, by omega⟩).2)
            | inr j1 => cases y with
              | inl d2 => exfalso; dsimp only at hxy; exact d2.2 (by rw [← hxy]; exact (eFar ⟨j1.val, by omega⟩).2)
              | inr j2 =>
                have : (⟨j1.val, by omega⟩ : Fin nf) = ⟨j2.val, by omega⟩ :=
                  eFar.injective (Subtype.ext hxy)
                exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Fin nf => x.val) this))⟩
        have hsoundQ : (covMerge cs1 cs2).Sound Finset.univ
            (fun u => decide (∃ d : Fin q, bitAt (msTot d).1.val u = true))
            (fun u => Finset.univ.filter fun d : Fin q => bitAt (msTot d).2.val u = true) := by
          have h1 := covSound_embed_to_fin emb hmer
          have hmc_eq : (fun u => decide (∃ x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin k,
                bitAt (Sum.elim m1 ys x).1.val u = true)) =
              fun u => decide (∃ d : Fin q, bitAt (msTot d).1.val u = true) := by
            funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨x, hx⟩
              cases x with
              | inl d => exact ⟨d.1, by simpa [msTot, eM, eSplit, d.2] using hx⟩
              | inr j => exact ⟨(eFar ⟨j.val, by omega⟩).1, by
                  simpa [msTot, eM, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx⟩
            · rintro ⟨d, hd⟩
              by_cases hf : sts d = .FAR
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf,
                  Sum.elim_inr] at hd
                split_ifs at hd with hlt
                · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd⟩
                · simp [zeroMask5, bitAt] at hd
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf,
                  Sum.elim_inl] at hd
                exact ⟨Sum.inl ⟨d, hf⟩, hd⟩
          have hD_eq : (fun u : Fin 5 =>
              (Finset.univ.filter fun x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin k =>
                bitAt (Sum.elim m1 ys x).2.val u = true).map emb) =
              fun u => Finset.univ.filter fun d : Fin q => bitAt (msTot d).2.val u = true := by
            have hembL : ∀ d' : {d : Fin q // sts d ≠ .FAR}, emb (Sum.inl d') = d'.1 := fun _ => rfl
            have hembR : ∀ j : Fin k, emb (Sum.inr j) = (eFar ⟨j.val, by omega⟩).1 := fun _ => rfl
            funext u; ext d
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩
              cases x with
              | inl d' => rw [hembL]; simpa [msTot, eM, eSplit, d'.2] using hx
              | inr j => rw [hembR]; simpa [msTot, eM, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx
            · intro hd
              by_cases hf : sts d = .FAR
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf,
                  Sum.elim_inr] at hd
                split_ifs at hd with hlt
                · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd, by
                    show (eFar ⟨(eFar.symm ⟨d, hf⟩).val, _⟩).1 = d
                    rw [show (⟨(eFar.symm ⟨d, hf⟩).val, _⟩ : Fin nf) = eFar.symm ⟨d, hf⟩ from Fin.ext rfl,
                      eFar.apply_symm_apply]⟩
                · simp [zeroMask5, bitAt] at hd
              · simp only [msTot, eM, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf,
                  Sum.elim_inl] at hd
                exact ⟨Sum.inl ⟨d, hf⟩, hd, rfl⟩
          rwa [hmc_eq, hD_eq] at h1
        have hce := blockCovExact_le_covEval (ms := msTot) hsoundQ
        have hD10 : (D_COV : ℚ) = (10 ^ 9 : ℚ) := by norm_num [D_COV]
        exact hce.trans (by dsimp only [W0]; rw [hD10]; exact covEval_le_covEvalNat _)
      -- Apply `hNF` then `hLV`
      have hinner_bd :
          (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) *
            G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
          (((convolveLastNonFar v).map fun e1 =>
            ((convolveLastPow farLastLeavePMFNat D_PMF k).map fun e2 =>
              e1.2 * e2.2 * covEvalNat (covMerge e1.1 e2.1)).sum).sum : ℚ) /
            ((D_CONV * D_CONV * D_COV : ℕ) : ℚ) := by
        rw [show (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j, farLastLeaveProb (ys j)) *
            G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) =
            ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
              (∏ d, lastBlockProb (sts d.1) (m1 d)) *
              (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j, farLastLeaveProb (ys j)) *
                blockCovExact (eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5))) from by
          simp only [G, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m1 _ => ?_
          refine Finset.sum_congr rfl fun ys _ => by ring]
        let W1 : CovSummary → ℚ := fun cs1 =>
          ((convolveLastPow farLastLeavePMFNat D_PMF k).map fun e2 =>
            (e2.2 : ℚ) * W0 (covMerge cs1 e2.1)).sum / (D_CONV : ℚ)
        have hW1_nn : ∀ cs1, 0 ≤ W1 cs1 := fun cs1 =>
          div_nonneg (List.sum_nonneg fun y hy => by
            rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
            exact mul_nonneg (Nat.cast_nonneg _) (hW0_nn _)) (Nat.cast_nonneg _)
        have hstep := hNF W1 hW1_nn
          (fun m1 => ∑ ys : Fin k → Fin 32 × Fin 32, (∏ j, farLastLeaveProb (ys j)) *
            blockCovExact (eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)))
          (fun m1 => Finset.sum_nonneg fun ys _ =>
            mul_nonneg (Finset.prod_nonneg fun j _ => farLastLeaveProb_nonneg _) (blockCovExact_nonneg _))
          (fun m1 cs1 hcs1 => hLV (fun cs2 => W0 (covMerge cs1 cs2)) (fun _ => hW0_nn _)
            (fun ys => blockCovExact (eM (m1, fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)))
            (fun _ => blockCovExact_nonneg _) (fun ys cs2 hcs2 => hcov_bd m1 ys cs1 cs2 hcs1 hcs2))
        refine hstep.trans_eq ?_
        have hpull1 := list_sum_mul_div_const (convolveLastNonFar v)
          (fun cs1 => ((convolveLastPow farLastLeavePMFNat D_PMF k).map fun e2 =>
            (e2.2 : ℚ) * W0 (covMerge cs1 e2.1)).sum) (D_CONV : ℚ)
        simp only [W1, hpull1, div_div]
        have hpull2 : ∀ cs1 : CovSummary,
            ((convolveLastPow farLastLeavePMFNat D_PMF k).map fun e2 =>
              (e2.2 : ℚ) * W0 (covMerge cs1 e2.1)).sum =
            ((convolveLastPow farLastLeavePMFNat D_PMF k).map fun e2 =>
              (e2.2 : ℚ) * (covEvalNat (covMerge cs1 e2.1) : ℚ)).sum / (D_COV : ℚ) := fun cs1 =>
          list_sum_mul_div_const _ (fun cs2 => (covEvalNat (covMerge cs1 cs2) : ℚ)) (D_COV : ℚ)
        simp_rw [hpull2]
        rw [list_sum_mul_div_const (convolveLastNonFar v)
          (fun cs1 => ((convolveLastPow farLastLeavePMFNat D_PMF k).map fun e2 =>
            (e2.2 : ℚ) * (covEvalNat (covMerge cs1 e2.1) : ℚ)).sum) (D_COV : ℚ), div_div]
        congr 1
        · clear hNF hLV hstep hpull1 hpull2
          induction convolveLastNonFar v with
          | nil => simp
          | cons e1 tl ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            congr 1
            generalize convolveLastPow farLastLeavePMFNat D_PMF k = L2
            induction L2 with
            | nil => simp
            | cons e2 t2 ih2 =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ← ih2]; ring
        · simp only [Nat.cast_mul]; ring
      have hst_bd := rat_pow_le_powScale hDP farLastStayProb_nonneg farLastStayProb_le_nat (nf - k)
      have hmul := mul_le_mul hst_bd hinner_bd
        (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => farLastLeaveProb_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => lastBlockProb_nonneg _ _)
            (blockCovExact_nonneg _)))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose nf k))
      rw [mul_assoc]
      refine hmul2.trans_eq ?_
      simp only [Nat.cast_mul, Nat.cast_pow]; ring
    -- Bound tail `k > k_jump`
    have htail_le :
        (∑ k ∈ (Finset.range (nf + 1)).filter (fun k => ¬ k ≤ k_jump),
          (Nat.choose nf k : ℚ) * farLastStayProb ^ (nf - k) *
            ∑ ys : Fin k → Fin 32 × Fin 32,
              (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
        ((if k_jump < nf then
            sumLastTailLoop nf (nf - k_jump) (k_jump + 1) (chooseFastStep nf (k_jump + 1)) 0 *
              (D_CONV * D_COV)
          else 0 : ℕ) : ℚ) / ((D_CONV ^ 3 * D_COV : ℕ) : ℚ) := by
      by_cases hkn : k_jump < nf
      · rw [if_pos hkn, chooseFastStep_eq, sumLastTailLoop_eq]
        simp only [zero_add]
        have hfilt : (Finset.range (nf + 1)).filter (fun k => ¬ k ≤ k_jump) =
            (Finset.range (nf - k_jump)).image (fun j => k_jump + 1 + j) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨k - (k_jump + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hfilt, Finset.sum_image (fun a _ b _ h => by omega)]
        rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_le_sum fun j _ => ?_
        set k := k_jump + 1 + j
        have hG1 : ∀ m2, G m2 ≤ 1 := fun m2 => by
          calc G m2 ≤ ∑ m1 : {d : Fin q // sts d ≠ .FAR} → Fin 32 × Fin 32,
                (∏ d, lastBlockProb (sts d.1) (m1 d)) * 1 :=
              Finset.sum_le_sum fun m1 _ =>
                mul_le_mul_of_nonneg_left (blockCovExact_le_one _)
                  (Finset.prod_nonneg fun d _ => lastBlockProb_nonneg _ _)
            _ = 1 := by
              simp_rw [mul_one]; rw [← Fintype.prod_sum]
              have h1 : ∀ d : {d : Fin q // sts d ≠ .FAR},
                  ∑ m : Fin 32 × Fin 32, lastBlockProb (sts d.1) m = 1 := fun d => by
                simpa only [mul_one] using
                  (lastBlockEval_eq_sum_lastBlockProb (sts d.1) (fun _ => 1)).symm.trans
                    (lastBlockEval_const_one _)
              simp [h1]
        have hys_bd :
            (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
            farLastLeaveMass ^ k := by
          calc _ ≤ ∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) * 1 :=
                Finset.sum_le_sum fun ys _ =>
                  mul_le_mul_of_nonneg_left (hG1 _) (Finset.prod_nonneg fun _ _ => farLastLeaveProb_nonneg _)
            _ = farLastLeaveMass ^ k := by
                simp_rw [mul_one]; rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                rfl
        have hst := rat_pow_le_powScale hDP farLastStayProb_nonneg farLastStayProb_le_nat (nf - k)
        have hlv := rat_pow_le_powScale hDP farLastLeaveMass_nonneg farLastLeaveMass_le_nat k
        have hprod_le : farLastStayProb ^ (nf - k) *
            (∑ ys : Fin k → Fin 32 × Fin 32, (∏ j : Fin k, farLastLeaveProb (ys j)) *
              G (fun j => if h : j.val < k then ys ⟨j.val, h⟩ else zeroMask5)) ≤
            ((powScale D_PMF farLastStayNat (nf - k) : ℚ) / (D_CONV : ℚ)) *
            ((powScale D_PMF farLastLeaveMassNat k : ℚ) / (D_CONV : ℚ)) :=
          mul_le_mul hst (hys_bd.trans hlv)
            (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => farLastLeaveProb_nonneg _)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => lastBlockProb_nonneg _ _)
                (blockCovExact_nonneg _)))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hm2 := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg (Nat.choose nf k))
        rw [mul_assoc]
        refine hm2.trans_eq ?_
        have hDC0 : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
        have hDCOV0 : (D_COV : ℚ) ≠ 0 := by norm_num [D_COV]
        simp only [Nat.cast_mul, Nat.cast_pow]; field_simp
      · rw [if_neg hkn]
        have hempty : (Finset.range (nf + 1)).filter (fun k => ¬ k ≤ k_jump) = ∅ := by
          ext k; simp; omega
        rw [hempty, Finset.sum_empty]; simp
    have hsum := add_le_add hhead_le htail_le
    rw [← add_div, ← Nat.cast_add] at hsum
    exact hsum.trans (div_le_ceilDiv_scaled hD3 hSY)

/-- Soundness of `evalStepRowNat` for ANY `sts : Fin q → RState` with `countVec sts = v.toStateVec`
    given inductive upper bound `yPrevTrie` on `ringMultiVal k`. -/
theorem evalStepRowNat_sound (S_Y q k_jump k : ℕ) (hSY : 0 < S_Y)
    (pStep : Vec17 → Vec17) (fastPred : Vec17 → Bool)
    (hpStep_sum : ∀ w, (pStep w).sum = w.sum)
    (hpStep_le : ∀ w, VecLe w.toStateVec (pStep w).toStateVec)
    (proj : Vec17 → ℕ) (yPrevTrie : NatLookupTrie)
    (hyPrev : ∀ sts' : Fin q → RState,
      ringMultiVal k sts' ≤ (yPrevTrie.get 7 (proj (Vec17.ofStateVec (countVec sts'))) : ℚ) / (S_Y : ℚ))
    (sts : Fin q → RState) (v : Vec17) (hv : countVec sts = v.toStateVec) :
    let farPows := (List.range (min q k_jump + 1)).map fun j =>
      (convolvePow pStep (leaveDist1 .FAR) D_PMF j).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2)
    ringMultiVal (k + 1) sts ≤
      (evalStepRowNat q k_jump pStep fastPred proj yPrevTrie farPows v : ℚ) / (S_Y : ℚ) := by
  intro farPows
  have hDP : 0 < D_PMF := by decide
  have hDC : 0 < D_CONV := by decide
  have hDCOV : 0 < D_COV := by decide
  have hD3 : 0 < D_CONV ^ 3 * D_COV := by positivity
  unfold ringMultiVal
  let yOfOn : ℕ → ℕ := fun nu => yPrevTrie.get 7 (proj (Vec17.maxOnP q nu))
  have hval_bd : ∀ (xs : Fin q → BlockOut), (∀ d, (xs d).1 ≠ .ADJ1) →
      blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1) ≤
        (yOfOn ((Finset.univ.filter fun d : Fin q => isOnRState (xs d).1 = true).card) : ℚ) / (S_Y : ℚ) := by
    intro xs hnadj
    set nu := (Finset.univ.filter fun d : Fin q => isOnRState (xs d).1 = true).card
    have hnu_le : nu ≤ q := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun d => isOnRState (xs d).1 = true)
      simpa using this
    have hcov1 : blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1) ≤
        ringMultiVal k (fun d => (xs d).1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (blockCovExact_le_one _) (ringMultiVal_nonneg k _)
    refine hcov1.trans ?_
    rw [ringMultiValVec_eq k (fun d => (xs d).1)]
    have hleMax : VecLe (countVec (fun d => (xs d).1)) (Vec17.maxOnP q nu).toStateVec := by
      rw [Vec17.toStateVec_maxOnP]
      exact countVec_le_vecMaxOnP xs hnadj
    refine (ringMultiValVec_mono k hleMax).trans ?_
    have hsumMax : (Vec17.maxOnP q nu).sum = q := by
      simp only [Vec17.maxOnP, Vec17.sum, Vec17.zero]; omega
    exact ringMultiValVec_le_of_bound (proj := fun w => proj w)
      (y := fun idx => (yPrevTrie.get 7 idx : ℚ) / (S_Y : ℚ)) hyPrev (Vec17.maxOnP q nu) hsumMax
  unfold evalStepRowNat
  by_cases hfast : fastPred v = true
  · rw [if_pos hfast]
    have hdom := onDistDom_ofVec sts v hv
    have hbd := hdom (fun nu => (yOfOn nu : ℚ) / (S_Y : ℚ))
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun xs => blockCovExact (fun d => (xs d).2) * ringMultiVal k (fun d => (xs d).1))
      (fun _ => mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))
      hval_bd
    rw [onDistEvalNat_cast, div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ), ← div_div] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right (div_le_ceilDiv_rat hDC) (Nat.cast_nonneg _))
  · rw [if_neg hfast]
    -- Split `Fin q` into non-FAR `{d // sts d ≠ .FAR}` and FAR `Fin v.nFAR`
    set nf := v.nFAR
    have hnf_card : Fintype.card {d : Fin q // sts d = .FAR} = nf := by
      rw [Fintype.card_subtype]; exact congrFun hv .FAR
    have hnf_le_q : nf ≤ q := by
      have := Fintype.card_subtype_le (fun d : Fin q => sts d = .FAR)
      rw [Fintype.card_fin] at this; omega
    let eFar : Fin nf ≃ {d : Fin q // sts d = .FAR} := (Fintype.equivFinOfCardEq hnf_card).symm
    let eSplit : {d : Fin q // sts d ≠ .FAR} ⊕ Fin nf ≃ Fin q :=
      { toFun := fun x => match x with | Sum.inl d => d.1 | Sum.inr j => (eFar j).1
        invFun := fun d => if h : sts d = .FAR then Sum.inr (eFar.symm ⟨d, h⟩) else Sum.inl ⟨d, h⟩
        left_inv := fun x => by
          cases x with | inl d => simp [d.2] | inr j => simp [(eFar j).2]
        right_inv := fun d => by by_cases h : sts d = .FAR <;> simp [h] }
    let eX : ({d : Fin q // sts d ≠ .FAR} → BlockOut) × (Fin nf → BlockOut) ≃ (Fin q → BlockOut) :=
      { toFun := fun p d => Sum.elim p.1 p.2 (eSplit.symm d)
        invFun := fun xs => (fun d => xs d.1, fun j => xs (eFar j).1)
        left_inv := fun ⟨x1, x2⟩ => by
          apply Prod.ext
          · funext d; simp [eSplit, d.2]
          · funext j; simp [eSplit, (eFar j).2]
        right_inv := fun xs => by funext d; by_cases h : sts d = .FAR <;> simp [eSplit, h] }
    rw [← eX.sum_comp, Fintype.sum_prod_type]
    have hprodX : ∀ x1 x2,
        (∏ d : Fin q, blockProb (sts d) (eX (x1, x2) d)) =
        (∏ d : {d : Fin q // sts d ≠ .FAR}, blockProb (sts d.1) (x1 d)) *
        (∏ j : Fin nf, blockProb .FAR (x2 j)) := fun x1 x2 => by
      rw [← eSplit.prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun d _ => by simp [eX, eSplit, d.2]
      · refine Finset.prod_congr rfl fun j _ => by simp [eX, eSplit, (eFar j).2]
    simp_rw [hprodX]
    rw [Finset.sum_comm]
    let G : (Fin nf → BlockOut) → ℚ := fun x2 =>
      ∑ x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut,
        (∏ d, blockProb (sts d.1) (x1 d)) *
        (blockCovExact (fun d => (eX (x1, x2) d).2) * ringMultiVal k (fun d => (eX (x1, x2) d).1))
    have houter_eq :
        (∑ x2 : Fin nf → BlockOut, ∑ x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut,
          (∏ d, blockProb (sts d.1) (x1 d)) * (∏ j, blockProb .FAR (x2 j)) *
            (blockCovExact (fun d => (eX (x1, x2) d).2) * ringMultiVal k (fun d => (eX (x1, x2) d).1))) =
        ∑ x2 : Fin nf → BlockOut, (∏ j : Fin nf, blockProb .FAR (x2 j)) * G x2 := by
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => by ring
    rw [houter_eq]
    have hG_perm : ∀ (σ : Equiv.Perm (Fin nf)) (x2 : Fin nf → BlockOut), G (x2 ∘ σ) = G x2 := by
      intro σ x2
      refine Finset.sum_congr rfl fun x1 _ => congrArg _ ?_
      let τ : Equiv.Perm (Fin q) :=
        eSplit.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans eSplit)
      have heq : eX (x1, x2 ∘ σ) = eX (x1, x2) ∘ τ := by
        funext d
        simp only [eX, τ, Function.comp_apply, Equiv.coe_fn_mk, Equiv.trans_apply,
          Equiv.symm_apply_apply]
        cases eSplit.symm d <;> rfl
      rw [heq]
      have h1 : blockCovExact (fun d => (eX (x1, x2) (τ d)).2) =
          blockCovExact (fun d => (eX (x1, x2) d).2) :=
        blockCovExact_perm τ (fun d => (eX (x1, x2) d).2)
      have h2 : ringMultiVal k (fun d => (eX (x1, x2) (τ d)).1) =
          ringMultiVal k (fun d => (eX (x1, x2) d).1) :=
        ringMultiVal_eq_of_countVec_eq k (by
          funext s; unfold countVec
          refine Finset.card_bij (fun d _ => τ d) (fun d hd => ?_) (fun _ _ _ _ h => τ.injective h) (fun d hd => ?_)
          · rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, hd.2⟩
          · rw [Finset.mem_filter] at hd
            exact ⟨τ.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd.2⟩,
              τ.apply_symm_apply d⟩)
      dsimp only [Function.comp_apply]
      rw [h1, h2]
    rw [show (∑ x2, (∏ j, blockProb .FAR (x2 j)) * G x2) =
        ∑ m ∈ Finset.range (nf + 1),
          (Nat.choose nf m : ℚ) * stateStayProb .FAR ^ (nf - m) *
            ∑ ys : Fin m → BlockOut,
              (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) from
      iid_stay_leave_split (blockProb .FAR) (stayOutOf .FAR) nf G hG_perm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (nf + 1)) (fun m => m ≤ k_jump)]
    have hhead_set : (Finset.range (nf + 1)).filter (fun m => m ≤ k_jump) =
        Finset.range (min nf k_jump + 1) := by ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hhead_set]
    -- Bound Head (`m ≤ min nf k_jump`)
    have hhead_le :
        (∑ m ∈ Finset.range (min nf k_jump + 1),
          (Nat.choose nf m : ℚ) * stateStayProb .FAR ^ (nf - m) *
            ∑ ys : Fin m → BlockOut,
              (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
        (sumStepHeadLoop nf proj yPrevTrie farPows
          ((convolveNonFar pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
          (min nf k_jump + 1) 0 1 0 : ℚ) / (((D_CONV ^ 3 * D_COV : ℕ) : ℚ) * (S_Y : ℚ)) := by
      have hloop := sumStepHeadLoop_eq nf proj yPrevTrie farPows
        ((convolveNonFar pStep v).map fun e => (e.1.1, e.1.2, covMask e.1.2, e.2))
        (min nf k_jump + 1) 0 0
      simp only [Nat.choose_zero_right, zero_add] at hloop
      rw [hloop, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_lt : m < min nf k_jump + 1 := Finset.mem_range.mp hm
      have hm_le_nf : m ≤ nf := by omega
      have hm_lt_q : m < min q k_jump + 1 := by omega
      have hfp : farPows.getD m [] =
          (convolvePow pStep (leaveDist1 .FAR) D_PMF m).map fun e =>
            (e.1.1, e.1.2, covMask e.1.2, e.2) :=
        list_getD_map_range (min q k_jump + 1) _ [] m hm_lt_q
      rw [hfp, sumStepPairNat_eq]
      -- Apply `groupDom_nonFar` & `groupDom_pow` with `W v cs = (covEvalNat cs / D_COV) * ringMultiValVec k (vecAdd v (vecSingle .FAR (nf - m)))`
      have hNF := groupDom_nonFar sts v hv pStep hpStep_sum hpStep_le
      have hLV := groupDom_pow hDP (stateLeaveProb_nonneg .FAR) (groupDom_leave1 .FAR)
        pStep hpStep_sum hpStep_le m
      let W0 : StateVec → CovSummary → ℚ := fun vtot cs =>
        ((covEvalNat cs : ℚ) / (D_COV : ℚ)) * ringMultiValVec k (vecAdd vtot (vecSingle .FAR (nf - m)))
      have hW0_nn : ∀ vt cs, 0 ≤ W0 vt cs := fun vt cs =>
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ringMultiValVec_nonneg k _)
      have hW0_mono : ∀ vt1 vt2 cs, VecLe vt1 vt2 → W0 vt1 cs ≤ W0 vt2 cs := fun vt1 vt2 cs hv12 =>
        mul_le_mul_of_nonneg_left (ringMultiValVec_mono k (vecLe_add_right hv12 _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      -- Show `F (x1, ys) ≤ W0 (vecAdd (subCountVec x1) (subCountVec ys)) (covMerge cs1 cs2)`
      have hF_bd : ∀ (x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut) (ys : Fin m → BlockOut)
          (cs1 cs2 : CovSummary),
          CovSound cs1
            (fun u => decide (∃ d, bitAt (x1 d).2.1.val u = true))
            (fun u => Finset.univ.filter fun d => bitAt (x1 d).2.2.val u = true) →
          CovSound cs2
            (fun u => @decide (∃ j : Fin m, bitAt (ys j).2.1.val u = true) Fintype.decidableExistsFintype)
            (fun u => Finset.univ.filter fun j => bitAt (ys j).2.2.val u = true) →
          blockCovExact (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
            ringMultiVal k (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).1) ≤
            W0 (vecAdd (subCountVec x1) (subCountVec ys)) (covMerge cs1 cs2) := by
        intro x1 ys cs1 cs2 hcs1 hcs2
        let xsTot := eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)
        -- 1. `countVec (fun d => (xsTot d).1) = vecAdd (vecAdd (subCountVec x1) (subCountVec ys)) (vecSingle .FAR (nf - m))`
        have hcnt : countVec (fun d => (xsTot d).1) =
            vecAdd (vecAdd (subCountVec x1) (subCountVec ys)) (vecSingle .FAR (nf - m)) := by
          funext s
          have heq : {d : Fin q // (xsTot d).1 = s} ≃
              ({d : {d : Fin q // sts d ≠ .FAR} // (x1 d).1 = s} ⊕ {j : Fin m // (ys j).1 = s}) ⊕
              {j : Fin nf // ¬ j.val < m ∧ (.FAR : RState) = s} :=
            { toFun := fun ⟨d, hd⟩ =>
                if hf : sts d = .FAR then
                  if hlt : (eFar.symm ⟨d, hf⟩).val < m then
                    Sum.inl (Sum.inr ⟨⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, by
                      simpa only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                        dif_pos hf, Sum.elim_inr, dif_pos hlt] using hd⟩)
                  else
                    Sum.inr ⟨eFar.symm ⟨d, hf⟩, hlt, by
                      simpa only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                        dif_pos hf, Sum.elim_inr, dif_neg hlt, stayOutOf, stayRState, endState] using hd⟩
                else
                  Sum.inl (Sum.inl ⟨⟨d, hf⟩, by
                    simpa only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                      dif_neg hf, Sum.elim_inl] using hd⟩)
              invFun := fun y => match y with
                | Sum.inl (Sum.inl ⟨d, hd⟩) => ⟨d.1, by simpa [xsTot, eX, eSplit, d.2] using hd⟩
                | Sum.inl (Sum.inr ⟨j, hj⟩) => ⟨(eFar ⟨j.val, by omega⟩).1, by
                    simpa [xsTot, eX, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hj⟩
                | Sum.inr ⟨j, hnot, hs⟩ => ⟨(eFar j).1, by
                    simpa [xsTot, eX, eSplit, (eFar j).2, hnot, stayOutOf, stayRState, endState] using hs⟩
              left_inv := fun ⟨d, hd⟩ => by
                by_cases hf : sts d = .FAR
                · by_cases hlt : (eFar.symm ⟨d, hf⟩).val < m
                  · simp [hf, hlt]
                  · simp [hf, hlt]
                · simp [hf]
              right_inv := fun y => by
                rcases y with (⟨d, hd⟩ | ⟨j, hj⟩) | ⟨j, hnot, hs⟩
                · simp [d.2]
                · simp [(eFar ⟨j.val, by omega⟩).2, j.isLt]
                · simp [(eFar j).2, hnot] }
          unfold countVec subCountVec vecAdd vecSingle
          simp only [← Fintype.card_subtype]
          rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_sum]
          congr 1
          by_cases hs : s = .FAR
          · subst hs
            rw [if_pos rfl, Fintype.card_subtype]
            have hcard : (Finset.univ.filter fun j : Fin nf => ¬ j.val < m ∧ (.FAR : RState) = .FAR).card =
                nf - m := by
              have hbij : (Finset.univ.filter fun j : Fin nf => ¬ j.val < m ∧ (.FAR : RState) = .FAR).card =
                  (Finset.univ : Finset (Fin (nf - m))).card :=
                Finset.card_bij (fun j hj => ⟨j.val - m, by have := (Finset.mem_filter.mp hj).2.1; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a ha b hb h => Fin.ext (by
                    have h1 := (Finset.mem_filter.mp ha).2.1
                    have h2 := (Finset.mem_filter.mp hb).2.1
                    have := congrArg (fun x : Fin (nf - m) => x.val) h; dsimp at this; omega))
                  (fun r _ => ⟨⟨m + r.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, rfl⟩,
                    Fin.ext (by dsimp; omega)⟩)
              rw [hbij, Finset.card_fin]
            exact hcard
          · have hne : (.FAR : RState) ≠ s := Ne.symm hs
            rw [if_neg hs, Fintype.card_subtype]
            simp [hne]
        -- 2. `CovSummary.Sound` for `covMerge cs1 cs2` on `xsTot` (since `stayOutOf .FAR` has `zeroMask5`!)
        have hmer := covMerge_sound_sum (m₁ := fun d => (x1 d).2) (m₂ := fun j => (ys j).2) hcs1 hcs2
        let emb : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m ↪ Fin q :=
          ⟨fun x => match x with | Sum.inl d => d.1 | Sum.inr j => (eFar ⟨j.val, by omega⟩).1,
           fun x y hxy => by
            dsimp only at hxy
            cases x with
            | inl d1 => cases y with
              | inl d2 => exact congrArg Sum.inl (Subtype.ext hxy)
              | inr j2 => exfalso; dsimp only at hxy; exact d1.2 (by rw [hxy]; exact (eFar ⟨j2.val, by omega⟩).2)
            | inr j1 => cases y with
              | inl d2 => exfalso; dsimp only at hxy; exact d2.2 (by rw [← hxy]; exact (eFar ⟨j1.val, by omega⟩).2)
              | inr j2 =>
                have : (⟨j1.val, by omega⟩ : Fin nf) = ⟨j2.val, by omega⟩ :=
                  eFar.injective (Subtype.ext hxy)
                exact congrArg Sum.inr (Fin.ext (congrArg (fun x : Fin nf => x.val) this))⟩
        have hmc_eq : (fun u => decide (∃ x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m,
              bitAt (Sum.elim (fun d => (x1 d).2) (fun j => (ys j).2) x).1.val u = true)) =
            fun u => decide (∃ d : Fin q, bitAt (xsTot d).2.1.val u = true) := by
          funext u; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨x, hx⟩
            cases x with
            | inl d => exact ⟨d.1, by simpa [xsTot, eX, eSplit, d.2] using hx⟩
            | inr j => exact ⟨(eFar ⟨j.val, by omega⟩).1, by
                simpa [xsTot, eX, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx⟩
          · rintro ⟨d, hd⟩
            by_cases hf : sts d = .FAR
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf,
                Sum.elim_inr] at hd
              split_ifs at hd with hlt
              · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd⟩
              · simp [stayOutOf, zeroMask5, bitAt] at hd
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf,
                Sum.elim_inl] at hd
              exact ⟨Sum.inl ⟨d, hf⟩, hd⟩
        have hD_eq : ∀ u : Fin 5,
            (Finset.univ.filter fun x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m =>
              bitAt (Sum.elim (fun d => (x1 d).2) (fun j => (ys j).2) x).2.val u = true).map emb =
            Finset.univ.filter fun d : Fin q => bitAt (xsTot d).2.2.val u = true := by
          have hembL : ∀ d' : {d : Fin q // sts d ≠ .FAR}, emb (Sum.inl d') = d'.1 := fun _ => rfl
          have hembR : ∀ j : Fin m, emb (Sum.inr j) = (eFar ⟨j.val, by omega⟩).1 := fun _ => rfl
          intro u; ext d
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩
            cases x with
            | inl d' => rw [hembL]; simpa [xsTot, eX, eSplit, d'.2] using hx
            | inr j => rw [hembR]; simpa [xsTot, eX, eSplit, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hx
          · intro hd
            by_cases hf : sts d = .FAR
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf,
                Sum.elim_inr] at hd
              split_ifs at hd with hlt
              · exact ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, hd, by
                  show (eFar ⟨(eFar.symm ⟨d, hf⟩).val, _⟩).1 = d
                  rw [show (⟨(eFar.symm ⟨d, hf⟩).val, _⟩ : Fin nf) = eFar.symm ⟨d, hf⟩ from Fin.ext rfl,
                    eFar.apply_symm_apply]⟩
              · simp [stayOutOf, zeroMask5, bitAt] at hd
            · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf,
                Sum.elim_inl] at hd
              exact ⟨Sum.inl ⟨d, hf⟩, hd, rfl⟩
        have hsoundQ : (covMerge cs1 cs2).Sound Finset.univ
            (fun u => decide (∃ d : Fin q, bitAt (xsTot d).2.1.val u = true))
            (fun u => Finset.univ.filter fun d : Fin q => bitAt (xsTot d).2.2.val u = true) := by
          have h1 := covSound_embed_to_fin emb hmer
          have hD_fun : (fun u : Fin 5 =>
              (Finset.univ.filter fun x : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m =>
                bitAt (Sum.elim (fun d => (x1 d).2) (fun j => (ys j).2) x).2.val u = true).map emb) =
              fun u => Finset.univ.filter fun d : Fin q => bitAt (xsTot d).2.2.val u = true :=
            funext hD_eq
          rwa [hmc_eq, hD_fun] at h1
        have hce : blockCovExact (fun d => (xsTot d).2) ≤ (covEvalNat (covMerge cs1 cs2) : ℚ) / (D_COV : ℚ) :=
          (blockCovExact_le_covEval (ms := fun d => (xsTot d).2) hsoundQ).trans
            (by rw [show (D_COV : ℚ) = (10 ^ 9 : ℚ) by norm_num [D_COV]]; exact covEval_le_covEvalNat _)
        rw [ringMultiValVec_eq k (fun d => (xsTot d).1), hcnt]
        exact mul_le_mul_of_nonneg_right hce (ringMultiValVec_nonneg k _)
      -- Apply `hNF` then `hLV`
      have hinner_bd :
          (∑ ys : Fin m → BlockOut, (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
            G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
          (((convolveNonFar pStep v).map fun e1 =>
            ((convolvePow pStep (leaveDist1 .FAR) D_PMF m).map fun e2 =>
              e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
                yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)))).sum).sum : ℚ) /
            (((D_CONV * D_CONV * D_COV : ℕ) : ℚ) * (S_Y : ℚ)) := by
        rw [show (∑ ys : Fin m → BlockOut, (∏ j, stateLeaveProb .FAR (ys j)) *
            G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) =
            ∑ x1 : {d : Fin q // sts d ≠ .FAR} → BlockOut,
              (∏ d, blockProb (sts d.1) (x1 d)) *
              (∑ ys : Fin m → BlockOut, (∏ j, stateLeaveProb .FAR (ys j)) *
                (blockCovExact (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
                 ringMultiVal k (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).1))) from by
          simp only [G, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          refine Finset.sum_congr rfl fun ys _ => by ring]
        let d2 := convolvePow pStep (leaveDist1 .FAR) D_PMF m
        let W1 : StateVec → CovSummary → ℚ := fun v1 cs1 =>
          (d2.map fun e2 => (e2.2 : ℚ) * W0 (vecAdd v1 e2.1.1.toStateVec) (covMerge cs1 e2.1.2)).sum /
            (D_CONV : ℚ)
        have hW1_nn : ∀ v1 cs1, 0 ≤ W1 v1 cs1 := fun v1 cs1 =>
          div_nonneg (List.sum_nonneg fun y hy => by
            rw [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
            exact mul_nonneg (Nat.cast_nonneg _) (hW0_nn _ _)) (Nat.cast_nonneg _)
        have hW1_mono : ∀ v1 v1' cs1, VecLe v1 v1' → W1 v1 cs1 ≤ W1 v1' cs1 := fun v1 v1' cs1 hv12 => by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          clear hLV hNF
          induction d2 with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (mul_le_mul_of_nonneg_left (hW0_mono _ _ _ (vecLe_add_right hv12 _))
              (Nat.cast_nonneg _)) ih
        have hstep := hNF.2 W1 hW1_nn hW1_mono
          (fun x1 => ∑ ys : Fin m → BlockOut, (∏ j, stateLeaveProb .FAR (ys j)) *
            (blockCovExact (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
             ringMultiVal k (fun d => (eX (x1, fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR) d).1)))
          (fun x1 => Finset.sum_nonneg fun ys _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)
              (mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _)))
          (fun x1 cs1 hcs1 => hLV.2
            (fun v2 cs2 => W0 (vecAdd (subCountVec x1) v2) (covMerge cs1 cs2))
            (fun _ _ => hW0_nn _ _) (fun _ _ _ hv2 => hW0_mono _ _ _ (vecLe_add_left _ hv2))
            _ (fun _ => mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))
            (fun ys cs2 hcs2 => hF_bd x1 ys cs1 cs2 hcs1 hcs2))
        refine hstep.trans ?_
        -- Replace `ringMultiValVec k` by `yPrevTrie.get 7 (proj ...) / S_Y` on every valid `(e1, e2)`!
        have hcardNF : Fintype.card {d : Fin q // sts d ≠ .FAR} = q - nf := by
          rw [Fintype.card_subtype]
          have hcomp : (Finset.univ.filter fun d : Fin q => sts d ≠ .FAR) =
              Finset.univ \ (Finset.univ.filter fun d : Fin q => sts d = .FAR) := by
            ext d; simp
          rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
          have : (Finset.univ.filter fun d : Fin q => sts d = .FAR).card = nf := congrFun hv .FAR
          rw [this]
        have hW0_to_y : ∀ e1 ∈ convolveNonFar pStep v, ∀ e2 ∈ d2,
            W0 (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2) ≤
            ((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
            ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)) := by
          intro e1 he1 e2 he2
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          rw [← Vec17.toStateVec_add, ← Vec17.toStateVec_addSlot]
          have hsumTot : ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)).sum = q := by
            have hs1 : e1.1.1.sum = q - nf := (hNF.1 e1 he1).trans hcardNF
            have hs2 : e2.1.1.sum = m := by simpa using hLV.1 e2 he2
            have hsadd : ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)).sum =
                e1.1.1.sum + e2.1.1.sum + (nf - m) := by
              rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_addSlot, Vec17.toStateVec_add]
              have h1 := Vec17.sum_eq_finset_sum e1.1.1
              have h2 := Vec17.sum_eq_finset_sum e2.1.1
              have h3 := Vec17.sum_single .FAR (nf - m)
              rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_single] at h3
              simp only [vecAdd, Finset.sum_add_distrib]
              omega
            omega
          exact ringMultiValVec_le_of_bound (proj := fun w => proj w)
            (y := fun idx => (yPrevTrie.get 7 idx : ℚ) / (S_Y : ℚ)) hyPrev _ hsumTot
        have hsum_le :
            ((convolveNonFar pStep v).map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum / (D_CONV : ℚ) ≤
            ((convolveNonFar pStep v).map fun e1 => (e1.2 : ℚ) *
              ((d2.map fun e2 => (e2.2 : ℚ) *
                (((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
                 ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum /
                (D_CONV : ℚ))).sum / (D_CONV : ℚ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hmem : ∀ (l1 : List ((Vec17 × CovSummary) × ℕ)),
              (∀ e1 ∈ l1, ∀ e2 ∈ d2,
                W0 (vecAdd e1.1.1.toStateVec e2.1.1.toStateVec) (covMerge e1.1.2 e2.1.2) ≤
                ((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
                ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ))) →
              (l1.map fun e1 => (e1.2 : ℚ) * W1 e1.1.1.toStateVec e1.1.2).sum ≤
              (l1.map fun e1 => (e1.2 : ℚ) *
                ((d2.map fun e2 => (e2.2 : ℚ) *
                  (((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
                   ((yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum /
                  (D_CONV : ℚ))).sum := by
            intro l1 hl1
            induction l1 with
            | nil => simp
            | cons e1 tl ih =>
              simp only [List.map_cons, List.sum_cons]
              refine add_le_add (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (ih fun a ha => hl1 a (List.mem_cons_of_mem _ ha))
              have he1 := hl1 e1 List.mem_cons_self
              clear ih hl1 hW0_to_y hstep hNF hLV
              generalize d2 = L2 at he1 ⊢
              induction L2 with
              | nil => simp
              | cons e2 t2 ih2 =>
                simp only [List.map_cons, List.sum_cons]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left (he1 e2 List.mem_cons_self) (Nat.cast_nonneg _))
                  (ih2 fun b hb => he1 b (List.mem_cons_of_mem _ hb))
          exact hmem _ hW0_to_y
        refine hsum_le.trans_eq ?_
        have hpull1 := list_sum_mul_div_const (convolveNonFar pStep v)
          (fun x1 => (d2.map fun e2 => (e2.2 : ℚ) *
            (((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
             ((yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum)
          (D_CONV : ℚ)
        rw [hpull1, div_div]
        have hpull2 : ∀ x1 : Vec17 × CovSummary,
            (d2.map fun e2 => (e2.2 : ℚ) *
              (((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) / (D_COV : ℚ)) *
               ((yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ) / (S_Y : ℚ)))).sum =
            (d2.map fun e2 => (e2.2 : ℚ) *
              ((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) *
               (yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ))).sum /
              ((D_COV : ℚ) * (S_Y : ℚ)) := fun x1 => by
          simpa only [div_mul_div_comm] using
            list_sum_mul_div_const d2 (fun x2 => (covEvalNat (covMerge x1.2 x2.2) : ℚ) *
              (yPrevTrie.get 7 (proj ((x1.1.add x2.1).addSlot .FAR (nf - m))) : ℚ)) ((D_COV : ℚ) * (S_Y : ℚ))
        simp_rw [hpull2]
        rw [list_sum_mul_div_const (convolveNonFar pStep v)
          (fun x1 => (d2.map fun e2 => (e2.2 : ℚ) *
            ((covEvalNat (covMerge x1.2 e2.1.2) : ℚ) *
             (yPrevTrie.get 7 (proj ((x1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ))).sum)
          ((D_COV : ℚ) * (S_Y : ℚ)), div_div]
        congr 1
        · clear hNF hLV hstep hW0_to_y hsum_le hpull1 hpull2
          induction convolveNonFar pStep v with
          | nil => simp
          | cons e1 tl ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
            congr 1
            change (e1.2 : ℚ) * (d2.map fun e2 => (e2.2 : ℚ) *
                ((covEvalNat (covMerge e1.1.2 e2.1.2) : ℚ) *
                 (yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m))) : ℚ))).sum =
              ((d2.map fun e2 => e1.2 * e2.2 * covEvalNat (covMerge e1.1.2 e2.1.2) *
                yPrevTrie.get 7 (proj ((e1.1.1.add e2.1.1).addSlot .FAR (nf - m)))).sum : ℚ)
            generalize d2 = L2
            induction L2 with
            | nil => simp
            | cons e2 t2 ih2 =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ← ih2]; ring
        · simp only [Nat.cast_mul]; ring
      have hst_bd := rat_pow_le_powScale hDP (stateStayProb_nonneg .FAR) (stateStayProb_le_nat .FAR) (nf - m)
      have hmul := mul_le_mul hst_bd hinner_bd
        (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => blockProb_nonneg _ _)
            (mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose nf m))
      rw [mul_assoc]
      refine hmul2.trans_eq ?_
      simp only [farStayNat, Nat.cast_mul, Nat.cast_pow]; ring
    -- Bound Tail (`m > k_jump`) via `onDistDom_ofNonFar` + `onDistDom_stepN`!
    have htail_le :
        (∑ m ∈ (Finset.range (nf + 1)).filter (fun m => ¬ m ≤ k_jump),
          (Nat.choose nf m : ℚ) * stateStayProb .FAR ^ (nf - m) *
            ∑ ys : Fin m → BlockOut,
              (∏ j : Fin m, stateLeaveProb .FAR (ys j)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
        ((if k_jump < nf then
            tailStepLoop nf farStayNat farLeaveOffNat farLeaveOnNat yOfOn
              (nf - k_jump) (k_jump + 1) (chooseFastStep nf (k_jump + 1))
              (onDistStepN D_PMF farLeaveOffNat farLeaveOnNat (k_jump + 1) (onDistOfNonFar v)) 0 *
              (D_CONV * D_COV)
          else 0 : ℕ) : ℚ) / (((D_CONV ^ 3 * D_COV : ℕ) : ℚ) * (S_Y : ℚ)) := by
      by_cases hkn : k_jump < nf
      · rw [if_pos hkn, chooseFastStep_eq, tailStepLoop_eq]
        simp only [zero_add]
        have hfilt : (Finset.range (nf + 1)).filter (fun m => ¬ m ≤ k_jump) =
            (Finset.range (nf - k_jump)).image (fun j => k_jump + 1 + j) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨m - (k_jump + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hfilt, Finset.sum_image (fun a _ b _ h => by omega)]
        rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < nf - k_jump := Finset.mem_range.mp hj
        set m := k_jump + 1 + j
        have hm_le_nf : m ≤ nf := by omega
        have hNFon := onDistDom_ofNonFar sts v hv
        have hnadj_lv : ∀ ms, stateLeaveProb .FAR (.ADJ1, ms) = 0 := fun ms => by
          unfold stateLeaveProb; split_ifs; rfl; exact blockProb_adj1_zero_all .FAR ms
        have hcomb := onDistDom_stepN hNFon hDP (stateLeaveProb_nonneg .FAR) hnadj_lv
          (stateLeaveOffProb_le_nat .FAR) (stateLeaveOnProb_le_nat .FAR) m
        -- Evaluate `hcomb` on `(x1, ys)`
        have hinner_tail :
            (∑ ys : Fin m → BlockOut, (∏ i : Fin m, stateLeaveProb .FAR (ys i)) *
              G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) ≤
            ((onDistEvalNat yOfOn (onDistStepN D_PMF farLeaveOffNat farLeaveOnNat m (onDistOfNonFar v)) : ℚ) /
              ((D_CONV : ℚ) * (S_Y : ℚ))) := by
          let ePair : ({d : Fin q // sts d ≠ .FAR} ⊕ Fin m → BlockOut) ≃
              ({d : Fin q // sts d ≠ .FAR} → BlockOut) × (Fin m → BlockOut) :=
            { toFun := fun f => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
              invFun := fun p => Sum.elim p.1 p.2
              left_inv := fun f => funext fun x => by cases x <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          have hrew :
              (∑ ys : Fin m → BlockOut, (∏ i : Fin m, stateLeaveProb .FAR (ys i)) *
                G (fun j => if h : j.val < m then ys ⟨j.val, h⟩ else stayOutOf .FAR)) =
              ∑ z : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m → BlockOut,
                (∏ u, Sum.elim (fun d : {d : Fin q // sts d ≠ .FAR} => blockProb (sts d.1))
                  (fun _ : Fin m => stateLeaveProb .FAR) u (z u)) *
                (blockCovExact (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
                 ringMultiVal k (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).1)) := by
            rw [← ePair.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ys _ => ?_
            simp only [G, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Fintype.prod_sum_type]; simp [ePair]; ring
          rw [hrew]
          have hbd := hcomb (fun nu => (yOfOn nu : ℚ) / (S_Y : ℚ))
            (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (fun z => blockCovExact (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).2) *
              ringMultiVal k (fun d => (eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR) d).1))
            (fun _ => mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))
            (fun z hnadj => by
              let xsTot := eX ((ePair z).1, fun j => if h : j.val < m then (ePair z).2 ⟨j.val, h⟩ else stayOutOf .FAR)
              have hnadj_tot : ∀ d : Fin q, (xsTot d).1 ≠ .ADJ1 := fun d => by
                by_cases hf : sts d = .FAR
                · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_pos hf, Sum.elim_inr]
                  split_ifs with hlt
                  · exact hnadj (Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩)
                  · decide
                · simp only [xsTot, eX, eSplit, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dif_neg hf, Sum.elim_inl]
                  exact hnadj (Sum.inl ⟨d, hf⟩)
              have hcard_on : (Finset.univ.filter fun d : Fin q => isOnRState (xsTot d).1 = true).card =
                  (Finset.univ.filter fun u : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m => isOnRState (z u).1 = true).card := by
                have heq : {d : Fin q // isOnRState (xsTot d).1 = true} ≃
                    {u : {d : Fin q // sts d ≠ .FAR} ⊕ Fin m // isOnRState (z u).1 = true} :=
                  { toFun := fun ⟨d, hd⟩ =>
                      if hf : sts d = .FAR then
                        if hlt : (eFar.symm ⟨d, hf⟩).val < m then
                          ⟨Sum.inr ⟨(eFar.symm ⟨d, hf⟩).val, hlt⟩, by
                            simpa [xsTot, eX, eSplit, ePair, hf, hlt] using hd⟩
                        else
                          False.elim (by
                            simp [xsTot, eX, eSplit, hf, hlt, stayOutOf, stayRState, endState, isOnRState] at hd)
                      else
                        ⟨Sum.inl ⟨d, hf⟩, by simpa [xsTot, eX, eSplit, ePair, hf] using hd⟩
                    invFun := fun ⟨u, hu⟩ => match u, hu with
                      | Sum.inl d, hd => ⟨d.1, by simpa [xsTot, eX, eSplit, ePair, d.2] using hd⟩
                      | Sum.inr j, hj => ⟨(eFar ⟨j.val, by omega⟩).1, by
                          simpa [xsTot, eX, eSplit, ePair, (eFar ⟨j.val, by omega⟩).2, j.isLt] using hj⟩
                    left_inv := fun ⟨d, hd⟩ => by
                      dsimp only
                      by_cases hf : sts d = .FAR
                      · by_cases hlt : (eFar.symm ⟨d, hf⟩).val < m
                        · rw [dif_pos hf, dif_pos hlt]
                          exact Subtype.ext (by
                            show (eFar ⟨(eFar.symm ⟨d, hf⟩).val, _⟩).1 = d
                            rw [show (⟨(eFar.symm ⟨d, hf⟩).val, _⟩ : Fin nf) = eFar.symm ⟨d, hf⟩ from Fin.ext rfl,
                              eFar.apply_symm_apply])
                        · exfalso
                          simp [xsTot, eX, eSplit, hf, hlt, stayOutOf, stayRState, endState, isOnRState] at hd
                      · rw [dif_neg hf]
                    right_inv := fun ⟨u, hu⟩ => by
                      cases u with
                      | inl d => simp [d.2]
                      | inr j => simp [(eFar ⟨j.val, by omega⟩).2, j.isLt] }
                simp only [← Fintype.card_subtype]; exact Fintype.card_congr heq
              rw [← hcard_on]
              exact hval_bd xsTot hnadj_tot)
          refine hbd.trans_eq ?_
          rw [onDistEvalNat_cast, div_div, mul_comm (S_Y : ℚ) (D_CONV : ℚ)]
          rfl
        have hst := rat_pow_le_powScale hDP (stateStayProb_nonneg .FAR) (stateStayProb_le_nat .FAR) (nf - m)
        have hprod := mul_le_mul hst hinner_tail
          (Finset.sum_nonneg fun ys _ => mul_nonneg (Finset.prod_nonneg fun _ _ => stateLeaveProb_nonneg _ _)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => blockProb_nonneg _ _)
              (mul_nonneg (blockCovExact_nonneg _) (ringMultiVal_nonneg _ _))))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have hm2 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (Nat.choose nf m))
        rw [mul_assoc]
        refine hm2.trans_eq ?_
        have hDC0 : (D_CONV : ℚ) ≠ 0 := by norm_num [D_CONV]
        have hDCOV0 : (D_COV : ℚ) ≠ 0 := by norm_num [D_COV]
        have hSY0 : (S_Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSY)
        simp only [farStayNat, Nat.cast_mul, Nat.cast_pow]; field_simp
      · rw [if_neg hkn]
        have hempty : (Finset.range (nf + 1)).filter (fun m => ¬ m ≤ k_jump) = ∅ := by
          ext m; simp; omega
        rw [hempty, Finset.sum_empty]; simp
    have hsum := add_le_add hhead_le htail_le
    rw [← add_div, ← Nat.cast_add, ← div_div] at hsum
    exact hsum.trans (div_le_div_of_nonneg_right (div_le_ceilDiv_rat hD3) (Nat.cast_nonneg _))

theorem list_zip_all_getD {α β : Type*} (l1 : List α) (l2 : List β) (p : α → β → Bool)
    (hlen : l1.length = l2.length) (hall : (l1.zip l2).all (fun x => p x.1 x.2) = true)
    (a0 : α) (b0 : β) (i : ℕ) (hi : i < l1.length) :
    p (l1.getD i a0) (l2.getD i b0) = true := by
  have hi2 : i < l2.length := hlen ▸ hi
  have hiz : i < (l1.zip l2).length := by rw [List.length_zip]; omega
  rw [List.all_eq_true] at hall
  have hmem : (l1.zip l2)[i]'hiz ∈ l1.zip l2 := List.getElem_mem hiz
  have hp := hall _ hmem
  rw [List.getElem_zip] at hp
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi2]
  exact hp

/-- **Universal Certified 7-Layer Backward-DP Theorem (`ringMultiVal_le_of_dpCheckNat`)**:
    Given ANY concrete load `q`, finite state table `states` (`≤ 16,384` states), sound `proj`,
    and integer witness table `yNat` (scaled by `S_Y > 0`), if `dpCheckNat ... = true`, then
    for EVERY `k : Fin 7` and EVERY donor state vector `sts : Fin q → RState`,
    `ringMultiVal k.val sts ≤ yNat[k][proj (countVec sts)] / S_Y`! -/
theorem ringMultiVal_le_of_dpCheckNat
    (S_Y q k_jump : ℕ) (pStep : Vec17 → Vec17) (fastPred : Vec17 → Bool)
    (states : Array Vec17) (proj : Vec17 → ℕ) (yNat : Array (Array ℕ))
    (hpStep_sum : ∀ v, (pStep v).sum = v.sum)
    (hpStep_le : ∀ v, VecLe v.toStateVec (pStep v).toStateVec)
    (hstates_sum : ∀ i : Fin states.size, (states[i]).sum = q)
    (hproj_lt : ∀ v : Vec17, v.sum = q → proj v < states.size)
    (hproj_le : ∀ (v : Vec17) (hv : v.sum = q),
      VecLe v.toStateVec (states[proj v]'(hproj_lt v hv)).toStateVec)
    (hcheck : dpCheckNat S_Y q k_jump pStep fastPred states proj yNat = true) :
    ∀ (k : Fin 7) (sts : Fin q → RState),
      ringMultiVal k.val sts ≤
        ((yNat.getD k.val #[]).getD (proj (Vec17.ofStateVec (countVec sts))) 0 : ℚ) / (S_Y : ℚ) := by
  unfold dpCheckNat at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨hSY, hNle⟩, hySize⟩, hrowSizes⟩, hok0, hsteps⟩ := hcheck
  have hrow_sz : ∀ k : ℕ, k < 7 → (yNat.getD k #[]).size = states.size := by
    intro k hk
    have hlt : k < yNat.size := hySize ▸ hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    exact hrowSizes (yNat[k]'hlt) (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
  -- Prove by induction on `k : ℕ` for `k < 7`
  suffices hmain : ∀ k : ℕ, (hk : k < 7) → ∀ sts : Fin q → RState,
      ringMultiVal k sts ≤
        ((yNat.getD k #[]).getD (proj (Vec17.ofStateVec (countVec sts))) 0 : ℚ) / (S_Y : ℚ) by
    intro k sts; exact hmain k.val k.isLt sts
  intro k
  induction k with
  | zero =>
    intro _ sts
    set v := Vec17.ofStateVec (countVec sts)
    have hv_sum : v.sum = q := by
      rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
    have hidx_lt : proj v < states.size := hproj_lt v hv_sum
    set w := states[proj v]'hidx_lt
    have hw_sum : w.sum = q := hstates_sum ⟨proj v, hidx_lt⟩
    have hle_w : VecLe (countVec sts) w.toStateVec := by
      have := hproj_le v hv_sum
      rwa [Vec17.toStateVec_ofStateVec] at this
    let stsW : Fin q → RState := fun i => Vec17.rep w (i.cast hw_sum.symm)
    have hcntW : countVec stsW = w.toStateVec := by
      have h1 := Vec17.countVec_rep w
      refine Eq.trans ?_ h1
      funext s; unfold countVec stsW
      refine Finset.card_bij (fun i _ => i.cast hw_sum.symm) (fun i hi => ?_)
        (fun _ _ _ _ h => Fin.cast_injective hw_sum.symm h) (fun j hj => ?_)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hj
        exact ⟨j.cast hw_sum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hj.2⟩,
          by ext; rfl⟩
    have hmono : ringMultiVal 0 sts ≤ ringMultiVal 0 stsW :=
      ringMultiVal_le_of_vecLe 0 (by rw [hcntW]; exact hle_w)
    refine hmono.trans ((evalLastRowNat_sound S_Y q k_jump hSY fastPred stsW w hcntW).trans ?_)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hlen : states.toList.length = (yNat.getD 0 #[]).toList.length := by
      simpa using (hrow_sz 0 (by decide)).symm
    have hzip := list_zip_all_getD states.toList (yNat.getD 0 #[]).toList
      (fun a b => decide (evalLastRowNat S_Y k_jump fastPred _ a ≤ b))
      hlen (List.all_eq_true.mpr fun x hx => decide_eq_true (hok0 x hx)) Vec17.zero 0 (proj v) (by simpa using hidx_lt)
    rw [decide_eq_true_eq] at hzip
    have h1 : states.toList.getD (proj v) Vec17.zero = w := by
      rw [List.getD_eq_getElem _ _ (by simpa using hidx_lt)]; rfl
    have h2 : (yNat.getD 0 #[]).toList.getD (proj v) 0 = (yNat.getD 0 #[]).getD (proj v) 0 := by
      have hlt2 : proj v < (yNat.getD 0 #[]).size := by rw [hrow_sz 0 (by decide)]; exact hidx_lt
      generalize yNat.getD 0 #[] = arr at hlt2 ⊢
      rw [List.getD_eq_getElem _ _ (by simpa using hlt2),
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some]; rfl
    rw [h1, h2] at hzip
    exact_mod_cast hzip
  | succ k ih =>
    intro hk sts
    have hk6 : k < 6 := by omega
    have hk7 : k < 7 := by omega
    set v := Vec17.ofStateVec (countVec sts)
    have hv_sum : v.sum = q := by
      rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
    have hidx_lt : proj v < states.size := hproj_lt v hv_sum
    set w := states[proj v]'hidx_lt
    have hw_sum : w.sum = q := hstates_sum ⟨proj v, hidx_lt⟩
    have hle_w : VecLe (countVec sts) w.toStateVec := by
      have := hproj_le v hv_sum
      rwa [Vec17.toStateVec_ofStateVec] at this
    let stsW : Fin q → RState := fun i => Vec17.rep w (i.cast hw_sum.symm)
    have hcntW : countVec stsW = w.toStateVec := by
      have h1 := Vec17.countVec_rep w
      refine Eq.trans ?_ h1
      funext s; unfold countVec stsW
      refine Finset.card_bij (fun i _ => i.cast hw_sum.symm) (fun i hi => ?_)
        (fun _ _ _ _ h => Fin.cast_injective hw_sum.symm h) (fun j hj => ?_)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hj
        exact ⟨j.cast hw_sum, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hj.2⟩,
          by ext; rfl⟩
    have hmono : ringMultiVal (k + 1) sts ≤ ringMultiVal (k + 1) stsW :=
      ringMultiVal_le_of_vecLe (k + 1) (by rw [hcntW]; exact hle_w)
    let yPrevTrie := NatLookupTrie.ofList 7 (yNat.getD k #[]).toList
    have hyPrev : ∀ sts' : Fin q → RState,
        ringMultiVal k sts' ≤ (yPrevTrie.get 7 (proj (Vec17.ofStateVec (countVec sts'))) : ℚ) / (S_Y : ℚ) := by
      intro sts'
      have hs' : (Vec17.ofStateVec (countVec sts')).sum = q := by
        rw [Vec17.sum_eq_finset_sum, Vec17.toStateVec_ofStateVec, sum_countVec]
      have hlt' : proj (Vec17.ofStateVec (countVec sts')) < (yNat.getD k #[]).toList.length := by
        simp only [Array.length_toList, hrow_sz k hk7]; exact hproj_lt _ hs'
      have hlen' : (yNat.getD k #[]).toList.length ≤ 4 ^ 7 := by
        simp only [Array.length_toList, hrow_sz k hk7]; exact hNle
      rw [NatLookupTrie.get_ofList 7 _ hlen' _ hlt']
      have hget : (yNat.getD k #[]).toList.getD (proj (Vec17.ofStateVec (countVec sts'))) 0 =
          (yNat.getD k #[]).getD (proj (Vec17.ofStateVec (countVec sts'))) 0 := by
        have hltA : proj (Vec17.ofStateVec (countVec sts')) < (yNat.getD k #[]).size := by
          simpa using hlt'
        generalize yNat.getD k #[] = arr at hlt' hltA ⊢
        rw [List.getD_eq_getElem _ _ hlt', Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hltA, Option.getD_some]; rfl
      rw [hget]
      exact ih hk7 sts'
    have hstep := evalStepRowNat_sound S_Y q k_jump k hSY pStep fastPred
      hpStep_sum hpStep_le proj yPrevTrie hyPrev stsW w hcntW
    refine (hmono.trans hstep).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hokK := hsteps k (List.mem_range.mpr hk6)
    have hlen : states.toList.length = (yNat.getD (k + 1) #[]).toList.length := by
      simpa using (hrow_sz (k + 1) hk).symm
    have hzip := list_zip_all_getD states.toList (yNat.getD (k + 1) #[]).toList
      (fun a b => decide (evalStepRowNat q k_jump pStep fastPred proj yPrevTrie _ a ≤ b))
      hlen (List.all_eq_true.mpr fun x hx => decide_eq_true (hokK x hx)) Vec17.zero 0 (proj v) (by simpa using hidx_lt)
    rw [decide_eq_true_eq] at hzip
    have h1 : states.toList.getD (proj v) Vec17.zero = w := by
      rw [List.getD_eq_getElem _ _ (by simpa using hidx_lt)]; rfl
    have h2 : (yNat.getD (k + 1) #[]).toList.getD (proj v) 0 =
        (yNat.getD (k + 1) #[]).getD (proj v) 0 := by
      have hlt2 : proj v < (yNat.getD (k + 1) #[]).size := by rw [hrow_sz (k + 1) hk]; exact hidx_lt
      generalize yNat.getD (k + 1) #[] = arr at hlt2 ⊢
      rw [List.getD_eq_getElem _ _ (by simpa using hlt2),
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt2, Option.getD_some]; rfl
    rw [h1, h2] at hzip
    exact_mod_cast hzip

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanTables
