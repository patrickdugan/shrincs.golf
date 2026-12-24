/-
  SHRINCS-LOWERBOUND-01 — Module 1: Abstract Finite Verification Workloads

  Pure Lean 4 core (no external library dependencies).
  Models a finite verification computation DAG over canonical task identifiers `Fin n`.
  Shared subcomputations are represented natively by node identity in the DAG:
  if multiple tasks depend on the same `u : Fin n`, `u` appears once in the
  mandatory closure and is billed at most once in the schedule-independent lower bound.
-/
set_option autoImplicit false

namespace LowerBound

/-- Sum of `f v` over all `v : Fin n` satisfying boolean predicate `P v = true`.
    Because `List.finRange n` visits each `Fin n` exactly once, shared nodes are
    never double-counted. -/
def sumFin (n : Nat) (P : Fin n → Bool) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map (fun v => if P v then f v else 0)).sum

theorem sum_map_le_of_forall_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : f x ≤ g x := h x (List.mem_cons_self ..)
    have htl : (tl.map f).sum ≤ (tl.map g).sum :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    exact Nat.add_le_add hx htl

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_zero {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => simp
  | cons _ tl ih => simp [ih]

theorem sum_map_single_le {α : Type} (xs : List α) (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y tl ih =>
    simp only [List.map_cons, List.sum_cons]
    cases hx with
    | head => exact Nat.le_add_right _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

theorem sum_map_pair_le {α : Type} (xs : List α) (f : α → Nat) {x y : α}
    (hnd : xs.Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    f x + f y ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons z tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hz_not_mem, htl_nd⟩
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hne
      | tail _ hyt =>
        exact Nat.add_le_add_left (sum_map_single_le tl f hyt) (f x)
    | tail _ hxt =>
      cases hy with
      | head =>
        have := Nat.add_le_add_left (sum_map_single_le tl f hxt) (f y)
        omega
      | tail _ hyt =>
        exact Nat.le_trans (ih htl_nd hxt hyt) (Nat.le_add_left _ _)

theorem sum_map_indicator_eq {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    (hnd : xs.Nodup) (a : α) (ha : a ∈ xs) (val : Nat) :
    (xs.map (fun x => if a == x then val else 0)).sum = val := by
  induction xs with
  | nil => cases ha
  | cons z tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hz, htl⟩
    cases ha with
    | head =>
      have hzero : (tl.map (fun x => if a == x then val else 0)).sum = 0 := by
        have hle : (tl.map (fun x => if a == x then val else 0)).sum ≤
            (tl.map (fun _ => 0)).sum := by
          apply sum_map_le_of_forall_le
          intro x hx
          have hne : (a == x) = false := by
            cases h : (a == x) with
            | false => rfl
            | true =>
              have heq : a = x := beq_iff_eq.mp h
              subst heq
              exact absurd hx hz
          simp [hne]
        rw [sum_map_zero] at hle
        omega
      simp [hzero]
    | tail _ hat =>
      have hne : (a == z) = false := by
        cases h : (a == z) with
        | false => rfl
        | true =>
          have heq : a = z := beq_iff_eq.mp h
          subst heq
          exact absurd hat hz
      simp [hne, ih htl hat]

theorem sumFin_mono {n : Nat} {P Q : Fin n → Bool} {f g : Fin n → Nat}
    (hPQ : ∀ v, P v = true → Q v = true)
    (hfg : ∀ v, P v = true → f v ≤ g v) :
    sumFin n P f ≤ sumFin n Q g := by
  unfold sumFin
  apply sum_map_le_of_forall_le
  intro v _
  cases hp : P v with
  | false => exact Nat.zero_le _
  | true =>
    have hq := hPQ v hp
    simp [hq, hfg v hp]

theorem sumFin_single {n : Nat} {P : Fin n → Bool} {f : Fin n → Nat}
    {v : Fin n} (hv : P v = true) :
    f v ≤ sumFin n P f := by
  unfold sumFin
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  have h := sum_map_single_le (List.finRange n) (fun x => if P x then f x else 0) hmem
  simpa [hv] using h

theorem sumFin_pair {n : Nat} {P : Fin n → Bool} {f : Fin n → Nat}
    {u v : Fin n} (hne : u ≠ v) (hu : P u = true) (hv : P v = true) :
    f u + f v ≤ sumFin n P f := by
  unfold sumFin
  have h := sum_map_pair_le (List.finRange n) (fun x => if P x then f x else 0)
    (List.nodup_finRange n) (List.mem_finRange u) (List.mem_finRange v) hne
  simpa [hu, hv] using h

theorem sumFin_add {n : Nat} (P : Fin n → Bool) (f g : Fin n → Nat) :
    sumFin n P (fun v => f v + g v) = sumFin n P f + sumFin n P g := by
  unfold sumFin
  rw [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro v _
  cases P v <;> simp

theorem sumFin_zero {n : Nat} (P : Fin n → Bool) :
    sumFin n P (fun _ => 0) = 0 := by
  unfold sumFin
  have h : (List.finRange n).map (fun v => if P v then (0 : Nat) else 0) =
      (List.finRange n).map (fun _ => 0) := by
    apply List.map_congr_left
    intro v _
    cases P v <;> rfl
  rw [h, sum_map_zero]

/-- Partitioning a list sum by a finite key `key : α → Fin n` preserves the exact sum. -/
theorem sumFin_partition {α : Type} {n : Nat} (xs : List α)
    (key : α → Fin n) (val : α → Nat) :
    sumFin n (fun _ => true)
      (fun v => ((xs.filter (fun x => key x == v)).map val).sum) =
    (xs.map val).sum := by
  induction xs with
  | nil =>
    simp [sumFin_zero]
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit :
        (fun v : Fin n => (((x :: tl).filter (fun y => key y == v)).map val).sum) =
        (fun v : Fin n => (if key x == v then val x else 0) +
          ((tl.filter (fun y => key y == v)).map val).sum) := by
      funext v
      cases h : (key x == v) <;> simp [h]
    rw [hsplit, sumFin_add, ih]
    have hind : sumFin n (fun _ => true) (fun v => if key x == v then val x else 0) = val x := by
      unfold sumFin
      simp only [ite_true]
      exact sum_map_indicator_eq (List.finRange n) (List.nodup_finRange n)
        (key x) (List.mem_finRange (key x)) (val x)
    rw [hind]

/-- Abstract finite verification workload over `n` canonical subcomputations (`Fin n`).
    - `deps v`: direct prerequisites of task `v`.
    - `targets`: top-level target obligations that must be produced.
    - `work v`: intrinsic CPU-work units required by one evaluation of `v`.
    - `dur v`: minimum sequential elapsed duration (wall ticks) of one evaluation of `v`.
    - `mem v`: persistent memo/cache storage footprint of `v`'s artifact.
    - `scratch v`: active working-set memory required while `v` executes. -/
structure Workload (n : Nat) where
  deps : Fin n → List (Fin n)
  targets : List (Fin n)
  work : Fin n → Nat
  dur : Fin n → Nat
  mem : Fin n → Nat
  scratch : Fin n → Nat

/-- Direct dependency relation: `u` is a direct prerequisite of `v`. -/
def DepRel {n : Nat} (W : Workload n) (u v : Fin n) : Prop :=
  u ∈ W.deps v

/-- Transitive-reflexive dependency reachability: `u` lies in the dependency cone of `v`. -/
inductive Reachable {n : Nat} (W : Workload n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Reachable W v v
  | step {u w v : Fin n} : u ∈ W.deps w → Reachable W w v → Reachable W u v

theorem Reachable.trans {n : Nat} {W : Workload n} {a b c : Fin n}
    (hab : Reachable W a b) (hbc : Reachable W b c) : Reachable W a c := by
  induction hab with
  | refl => exact hbc
  | step hdep _ ih => exact Reachable.step hdep (ih hbc)

/-- A task `v` is mandatory iff it lies in the transitive dependency cone of some target. -/
def Mandatory {n : Nat} (W : Workload n) (v : Fin n) : Prop :=
  ∃ t ∈ W.targets, Reachable W v t

/-- Exact path-length-indexed reachability, used to prove completeness of the
    computable `n`-step backward fixed point `mandatoryBool`. -/
inductive ReachableIn {n : Nat} (W : Workload n) : Nat → Fin n → Fin n → Prop where
  | zero (v : Fin n) : ReachableIn W 0 v v
  | succ {k : Nat} {u w v : Fin n} :
      u ∈ W.deps w → ReachableIn W k w v → ReachableIn W (k + 1) u v

/-- A concrete dependency walk `walk` starting at `u` and ending at `v`. -/
inductive Walk {n : Nat} (W : Workload n) : Fin n → Fin n → List (Fin n) → Prop where
  | single (v : Fin n) : Walk W v v [v]
  | cons {u w v : Fin n} {tl : List (Fin n)} :
      u ∈ W.deps w → Walk W w v tl → Walk W u v (u :: tl)

theorem walk_head_mem {n : Nat} {W : Workload n} {u v : Fin n} {p : List (Fin n)}
    (hp : Walk W u v p) : u ∈ p := by
  cases hp with
  | single => exact List.mem_cons_self ..
  | cons _ _ => exact List.mem_cons_self ..

theorem walk_to_reachableIn {n : Nat} {W : Workload n} {u v : Fin n} {p : List (Fin n)}
    (hp : Walk W u v p) : ReachableIn W (p.length - 1) u v := by
  induction hp with
  | single v => exact ReachableIn.zero v
  | @cons u w v tl hdep htl ih =>
    have hpos : 0 < tl.length := by
      cases htl <;> simp
    have hlen : (u :: tl).length - 1 = (tl.length - 1) + 1 := by
      simp only [List.length_cons]
      omega
    rw [hlen]
    exact ReachableIn.succ hdep ih

theorem reachable_to_walk {n : Nat} {W : Workload n} {u v : Fin n}
    (h : Reachable W u v) : ∃ p, Walk W u v p := by
  induction h with
  | refl v => exact ⟨[v], Walk.single v⟩
  | step hdep _ ih =>
    rcases ih with ⟨p, hp⟩
    exact ⟨_ :: p, Walk.cons hdep hp⟩

theorem walk_suffix_nodup {n : Nat} {W : Workload n} {a b x : Fin n} {r : List (Fin n)}
    (hr : Walk W a b r) (hr_nd : r.Nodup) (hx : x ∈ r) :
    ∃ s, Walk W x b s ∧ s.Nodup := by
  induction hr with
  | single b =>
    have heq : x = b := List.mem_singleton.mp hx
    subst heq
    exact ⟨[x], Walk.single x, hr_nd⟩
  | @cons a c b rt hde ht ihr =>
    rw [List.nodup_cons] at hr_nd
    rcases List.mem_cons.mp hx with heq | hxt
    · subst heq
      exact ⟨x :: rt, Walk.cons hde ht, List.nodup_cons.mpr hr_nd⟩
    · exact ihr hr_nd.2 hxt

/-- Every walk can be shortcut to a duplicate-free (`Nodup`) walk with the same endpoints. -/
theorem walk_to_nodup_walk {n : Nat} {W : Workload n} {u v : Fin n} {p : List (Fin n)}
    (hp : Walk W u v p) : ∃ q, Walk W u v q ∧ q.Nodup := by
  induction hp with
  | single v =>
    exact ⟨[v], Walk.single v, by simp⟩
  | @cons u w v tl hdep htl ih =>
    rcases ih with ⟨q, hq, hq_nd⟩
    by_cases hu : u ∈ q
    · exact walk_suffix_nodup hq hq_nd hu
    · exact ⟨u :: q, Walk.cons hdep hq, List.nodup_cons.mpr ⟨hu, hq_nd⟩⟩

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, ys, hnd_cons, hmem => by
    rw [List.nodup_cons] at hnd_cons
    have ha_ys : a ∈ ys := hmem a (List.mem_cons_self ..)
    have htl_mem : ∀ x ∈ tl, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_cons.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hx))
    have hlen_tl := nodup_length_le_of_subset tl (ys.erase a) hnd_cons.2 htl_mem
    have hlen_er : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha_ys]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha_ys
      omega
    simp only [List.length_cons]
    omega

/-- Any duplicate-free list of elements in `Fin n` has length at most `n`. -/
theorem nodup_fin_length_le {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup) :
    xs.length ≤ n := by
  have hle := nodup_length_le_of_subset xs (List.finRange n) hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_finRange] using hle

/-- Every reachable pair in a `Fin n` workload is reachable in at most `n` steps. -/
theorem reachable_to_reachableIn_le {n : Nat} {W : Workload n} {u v : Fin n}
    (h : Reachable W u v) : ∃ k, k ≤ n ∧ ReachableIn W k u v := by
  rcases reachable_to_walk h with ⟨p, hp⟩
  rcases walk_to_nodup_walk hp with ⟨q, hq, hq_nd⟩
  have hlen : q.length ≤ n := nodup_fin_length_le q hq_nd
  exact ⟨q.length - 1, Nat.le_trans (Nat.sub_le _ _) hlen, walk_to_reachableIn hq⟩

/-- One backward closure step over `Fin n`. -/
def stepBack {n : Nat} (W : Workload n) (S : Fin n → Bool) (u : Fin n) : Bool :=
  S u || (List.finRange n).any (fun w => S w && (W.deps w).any (fun d => d == u))

/-- Iterate backward dependency closure `k` times. -/
def iterBack {n : Nat} (W : Workload n) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, S => S
  | k + 1, S => iterBack W k (stepBack W S)

def initTargets {n : Nat} (W : Workload n) (v : Fin n) : Bool :=
  W.targets.any (fun t => t == v)

/-- Computable exact characteristic function of `Mandatory W`. -/
def mandatoryBool {n : Nat} (W : Workload n) : Fin n → Bool :=
  iterBack W n (initTargets W)

theorem stepBack_mono {n : Nat} (W : Workload n) (S : Fin n → Bool) (v : Fin n)
    (h : S v = true) : stepBack W S v = true := by
  unfold stepBack
  simp [h]

theorem stepBack_of_dep {n : Nat} (W : Workload n) (S : Fin n → Bool) {u w : Fin n}
    (hw : S w = true) (hdep : u ∈ W.deps w) : stepBack W S u = true := by
  unfold stepBack
  have h1 : (W.deps w).any (fun d => d == u) = true :=
    List.any_eq_true.mpr ⟨u, hdep, beq_self_eq_true u⟩
  have h2 : (List.finRange n).any (fun x => S x && (W.deps x).any (fun d => d == u)) = true :=
    List.any_eq_true.mpr ⟨w, List.mem_finRange w, by simp [hw, h1]⟩
  simp [h2]

theorem stepBack_le {n : Nat} (W : Workload n) {S T : Fin n → Bool}
    (hST : ∀ v, S v = true → T v = true) (u : Fin n)
    (hu : stepBack W S u = true) : stepBack W T u = true := by
  unfold stepBack at hu ⊢
  cases Bool.or_eq_true_iff.mp hu with
  | inl hSu => simp [hST u hSu]
  | inr hany =>
    rcases List.any_eq_true.mp hany with ⟨w, hw_mem, hpair⟩
    rcases Bool.and_eq_true_iff.mp hpair with ⟨hSw, hdep⟩
    have hTw := hST w hSw
    have h2 : (List.finRange n).any (fun x => T x && (W.deps x).any (fun d => d == u)) = true :=
      List.any_eq_true.mpr ⟨w, hw_mem, by simp [hTw, hdep]⟩
    simp [h2]

theorem iterBack_mono_seed {n : Nat} (W : Workload n) (k : Nat) {S T : Fin n → Bool}
    (hST : ∀ v, S v = true → T v = true) (v : Fin n)
    (hv : iterBack W k S v = true) : iterBack W k T v = true := by
  induction k generalizing S T with
  | zero => exact hST v hv
  | succ k ih => exact ih (stepBack_le W hST) hv

theorem iterBack_mono_steps {n : Nat} (W : Workload n) {j k : Nat} (hjk : j ≤ k)
    (S : Fin n → Bool) (v : Fin n)
    (hv : iterBack W j S v = true) : iterBack W k S v = true := by
  induction hjk with
  | refl => exact hv
  | @step m _ ih =>
    have h1 : iterBack W m S v = true := ih
    -- `iterBack W (m+1) S = iterBack W m (stepBack W S)`
    exact iterBack_mono_seed W m (stepBack_mono W S) v h1

theorem iterBack_step_comm {n : Nat} (W : Workload n) (k : Nat) (S : Fin n → Bool) :
    iterBack W (k + 1) S = stepBack W (iterBack W k S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    show iterBack W (k + 1) (stepBack W S) = stepBack W (iterBack W (k + 1) S)
    rw [ih (stepBack W S)]
    rfl

theorem iterBack_sound {n : Nat} (W : Workload n) (k : Nat) (v : Fin n)
    (hv : iterBack W k (initTargets W) v = true) : Mandatory W v := by
  induction k generalizing v with
  | zero =>
    unfold iterBack initTargets at hv
    rcases List.any_eq_true.mp hv with ⟨t, ht, htv⟩
    have heq : t = v := beq_iff_eq.mp htv
    subst heq
    exact ⟨t, ht, Reachable.refl t⟩
  | succ k ih =>
    rw [iterBack_step_comm] at hv
    unfold stepBack at hv
    cases Bool.or_eq_true_iff.mp hv with
    | inl h1 => exact ih v h1
    | inr hany =>
      rcases List.any_eq_true.mp hany with ⟨w, _, hpair⟩
      rcases Bool.and_eq_true_iff.mp hpair with ⟨hw, hdep⟩
      rcases List.any_eq_true.mp hdep with ⟨d, hd_mem, hdu⟩
      have heq : d = v := beq_iff_eq.mp hdu
      subst heq
      rcases ih w hw with ⟨t, ht, hreach⟩
      exact ⟨t, ht, Reachable.step hd_mem hreach⟩

theorem iterBack_complete_in {n : Nat} (W : Workload n) (k : Nat) {u t : Fin n}
    (ht : t ∈ W.targets) (hreach : ReachableIn W k u t) :
    iterBack W k (initTargets W) u = true := by
  induction hreach with
  | zero v =>
    unfold iterBack initTargets
    exact List.any_eq_true.mpr ⟨v, ht, beq_self_eq_true v⟩
  | @succ k u w v hdep _ ih =>
    rw [iterBack_step_comm]
    exact stepBack_of_dep W (iterBack W k (initTargets W)) (ih ht) hdep

/-- Exact soundness and completeness of the computable mandatory-closure mask. -/
theorem mandatoryBool_iff {n : Nat} (W : Workload n) (v : Fin n) :
    mandatoryBool W v = true ↔ Mandatory W v := by
  constructor
  · exact iterBack_sound W n v
  · intro ⟨t, ht, hreach⟩
    rcases reachable_to_reachableIn_le hreach with ⟨k, hk, hrin⟩
    have h1 := iterBack_complete_in W k ht hrin
    exact iterBack_mono_steps W hk (initTargets W) v h1

/-- Minimum mandatory unique-node work across the DAG (with unrestricted sharing/memoization). -/
def minMandatoryWork {n : Nat} (W : Workload n) : Nat :=
  sumFin n (mandatoryBool W) W.work

/-- Deduplicated boolean mask of direct dependencies of `v`. -/
def depsMask {n : Nat} (W : Workload n) (v u : Fin n) : Bool :=
  (W.deps v).any (fun d => d == u)

theorem depsMask_iff {n : Nat} (W : Workload n) (v u : Fin n) :
    depsMask W v u = true ↔ u ∈ W.deps v := by
  unfold depsMask
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨d, hd, hdu⟩
    have heq : d = u := beq_iff_eq.mp hdu
    exact heq ▸ hd
  · intro h
    exact List.any_eq_true.mpr ⟨u, h, beq_self_eq_true u⟩

/-- Total deduplicated storage footprint of all direct inputs required by task `v`. -/
def depsMem {n : Nat} (W : Workload n) (v : Fin n) : Nat :=
  sumFin n (depsMask W v) W.mem

/-- A dependency path terminating at node `v` (stored head-first from `v` back to its origin). -/
inductive DepPath {n : Nat} (W : Workload n) : Fin n → List (Fin n) → Prop where
  | single (v : Fin n) : DepPath W v [v]
  | step {u v : Fin n} {c : List (Fin n)} :
      DepPath W u c → u ∈ W.deps v → DepPath W v (v :: c)

/-- A mandatory dependency chain terminating at some target of `W`. -/
def DepChain {n : Nat} (W : Workload n) (c : List (Fin n)) : Prop :=
  ∃ t ∈ W.targets, DepPath W t c

/-- Cumulative sequential duration along a dependency chain. -/
def chainDur {n : Nat} (W : Workload n) (c : List (Fin n)) : Nat :=
  (c.map W.dur).sum

/-- Cumulative work along a dependency chain (for comparing work-as-span vs `chainDur`). -/
def chainWork {n : Nat} (W : Workload n) (c : List (Fin n)) : Nat :=
  (c.map W.work).sum

/-- Unshared tree-expansion work from node `v` with recursion fuel `fuel`
    (no memoization: shared subcomputations are re-evaluated on every path). -/
def treeWorkFuel {n : Nat} (W : Workload n) : Nat → Fin n → Nat
  | 0, _ => 0
  | fuel + 1, v => W.work v + ((W.deps v).map (treeWorkFuel W fuel)).sum

end LowerBound
