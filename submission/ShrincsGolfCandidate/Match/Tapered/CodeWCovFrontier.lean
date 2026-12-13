import ShrincsGolfCandidate.Match.Tapered.CodeWCovGame

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 1000000

/-! An active node asks for two children. An external parent between two
active nodes supplies both touching children with one donor. The Boolean
row records demands before scanning that row's external parents. -/

abbrev Row := List Bool
structure Step where
  hits : List ℕ
  next : Row

def mark (i : ℕ) (b : Bool) (xs : List ℕ) := if b then i :: xs else xs

def start (i : ℕ) (b : Bool) (s : Step) : Step := ⟨mark i b s.hits,s.next⟩

def extend (i : ℕ) (x a b : Bool) (s : Step) : Step :=
  ⟨mark (i+1) b s.hits,(x && !a) :: (x && !b) :: s.next⟩

def opts (x : Bool) : Row := if x then [false,true] else [false]

def first : Row → Bool := (List.headD · false)

def scan (i : ℕ) (a : Bool) : Row → List Step
  | [] => [⟨[],[]⟩]
  | x :: xs => (opts (x || first xs)).flatMap fun b =>
      (scan (i+1) b xs).map (extend i x a b)

def row (xs : Row) := (opts (first xs)).flatMap fun a => (scan 0 a xs).map (start 0 a)

structure Law where
  z : ℚ
  a : ℚ
  c : ℚ
  hz : 0 ≤ z
  ha : 0 ≤ a
  hc : 0 ≤ c
  root : z * (z+c) + c * (z+a) ≤ c
  left : z * (z+c) + c * (a * (z+a)) ≤ (z+c) * a
  right : z * (z+c) + a * (a * (z+a)) ≤ (z+a) * a

variable (w : Law)

def unitCost (prev : Bool) := if prev then w.a else w.c

def weight (prev : Bool) : Row → ℚ
  | [] => 1
  | x :: xs => (if x then unitCost w prev else 1) * weight x xs

def price (prev : Bool) (s : Step) : ℚ := w.z ^ s.hits.length * weight w prev s.next

def total (prev : Bool) (ss : List Step) : ℚ := (ss.map (price w prev)).sum

theorem unit_nn (b : Bool) : 0 ≤ unitCost w b := by
  cases b
  · exact w.hc
  · exact w.ha

theorem weight_nn (prev : Bool) (xs : Row) : 0 ≤ weight w prev xs := by
  induction xs generalizing prev with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [weight]
    exact mul_nonneg (by split; exact unit_nn ..; exact zero_le_one) (ih _)

theorem total_pre {f : Step → Step} {p q : Bool} {v : ℚ} (ss : List Step)
    (h : ∀ s, price w p (f s) = v * price w q s) :
    total w p (ss.map f) = v * total w q ss := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    simp only [total,List.map_cons,List.sum_cons,mul_add] at *
    rw [h,ih]

theorem active_row (i : ℕ) (p a : Bool) (xs : Row) :
    total w p (scan i a (true::xs)) =
      (if a then 1 else unitCost w p) *
        (w.z * total w false (scan (i+1) true xs) +
          unitCost w (!a) * total w true (scan (i+1) false xs)) := by
  have he (b : Bool) :
      total w p ((scan (i+1) b xs).map (extend i true a b)) =
        ((if a then 1 else unitCost w p) * (if b then w.z else unitCost w (!a))) *
          total w (!b) (scan (i+1) b xs) := by
    apply total_pre
    intro s
    cases a <;> cases b <;> simp [price,extend,mark,weight,pow_succ] <;> ring
  simp only [scan,Bool.true_or,opts,if_true,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [show ∀ xs ys, total w p (xs ++ ys) = total w p xs + total w p ys by intros; simp [total]]
  rw [he,he]
  simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false]
  ring

def budget (p b : Bool) : Row → ℚ
  | [] => 1
  | false :: xs => weight w false xs
  | true :: xs =>
    (if b then 1 else unitCost w p) * ((w.z + unitCost w (!b)) * weight w true xs)

def entry (i : ℕ) (xs : Row) :=
  (if first xs then w.z * total w false (scan i true xs) else 0) +
    total w false (scan i false xs)

theorem inactive_row (i : ℕ) (p a : Bool) (xs : Row) :
    total w p (scan i a (false::xs)) = entry w (i+1) xs := by
  have he (b : Bool) :
      total w p ((scan (i+1) b xs).map (extend i false a b)) =
        (if b then w.z else 1) * total w false (scan (i+1) b xs) := by
    apply total_pre
    intro s
    cases b <;> simp [price,extend,mark,weight,pow_succ]
    ring
  rw [scan,entry]
  cases h : first xs <;> simp only [Bool.false_or,opts,if_true,Bool.false_eq_true,if_false,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,
    show ∀ x y, total w p (x ++ y) = total w p x + total w p y by intros; simp [total],
    he,one_mul,zero_add,add_comm]

theorem initial (xs : Row) : total w false (row xs) = entry w 0 xs := by
  have he (b : Bool) :
      total w false ((scan 0 b xs).map (start 0 b)) =
        (if b then w.z else 1) * total w false (scan 0 b xs) := by
    apply total_pre
    intro s
    cases b <;> simp [price,start,mark,pow_succ]
    ring
  rw [row,entry]
  cases h : first xs <;> simp only [opts,if_true,Bool.false_eq_true,if_false,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,
    show ∀ x y, total w false (x ++ y) = total w false x + total w false y by intros; simp [total],
    he,one_mul,zero_add,add_comm]

theorem entry_le (i : ℕ) (xs : Row)
    (ih : ∀ p b, total w p (scan i b xs) ≤ budget w p b xs) :
    entry w i xs ≤ weight w false xs := by
  unfold entry
  have ht : (if first xs then w.z * total w false (scan i true xs) else 0) ≤
      (if first xs then w.z * budget w false true xs else 0) := by
    split
    · exact mul_le_mul_of_nonneg_left (ih false true) w.hz
    · exact le_rfl
  refine le_trans (add_le_add ht (ih false false)) ?_
  cases xs with
  | nil => simp [first,budget,weight]
  | cons x xs =>
    cases x
    · simp [first,budget,weight]
    simp only [first,List.headD,budget,weight,unitCost,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,one_mul]
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right w.root (weight_nn w true xs)

theorem step_le (b : Bool) (xs : Row) :
    w.z * budget w false true xs + unitCost w b * budget w true false xs ≤
      (w.z + unitCost w b) * weight w true xs := by
  cases xs with
  | nil => simp [budget,weight]
  | cons x xs =>
    cases x
    · simp [budget,weight,add_mul]
    have hm : w.z * (w.z + w.c) + unitCost w b * (w.a * (w.z + w.a)) ≤ (w.z + unitCost w b) * w.a := by
      cases b
      · exact w.left
      · exact w.right
    simpa only [budget,weight,unitCost,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,one_mul,add_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right hm (weight_nn w true xs)

theorem scan_le (xs : Row) (i : ℕ) (p b : Bool) :
    total w p (scan i b xs) ≤ budget w p b xs := by
  induction xs generalizing i p b with
  | nil => simp [scan,budget,total,price,weight]
  | cons x xs ih =>
    cases x
    · rw [inactive_row,budget]
      exact entry_le w _ _ (ih _)
    rw [active_row,budget]
    refine mul_le_mul_of_nonneg_left ?_ (by split; exact zero_le_one; exact unit_nn ..)
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _) w.hz)
      (mul_le_mul_of_nonneg_left (ih _ _ _) (unit_nn ..))) (step_le w _ _)

theorem row_le (xs : Row) : total w false (row xs) ≤ weight w false xs := by
  rw [initial]
  exact entry_le w _ _ (scan_le w _ _)

/-- The labels are the row relative to the root and the boundary slot
in that row. A completed certificate has no remaining active nodes. -/
abbrev Label := ℕ × ℕ
abbrev Cert := List Label
def attach (d : ℕ) (s : Step) (tail : Cert) : Cert :=
  s.hits.map (fun i => (d,i)) ++ tail

def trees : ℕ → ℕ → Row → List Cert
  | 0, _, xs => if true ∈ xs then [] else [[]]
  | k+1, d, xs => (row xs).flatMap fun s => (trees k (d+1) s.next).map (attach d s)

def series (z : ℚ) (cs : List Cert) := (cs.map fun x => z^x.length).sum

theorem weight_done (xs : Row) (hx : true ∉ xs) (p : Bool) : weight w p xs = 1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp only [weight,Bool.false_eq_true,if_false,one_mul]
      exact ih (by simp_all) _
    · simp at hx

theorem price_attach (d : ℕ) (s : Step) (cs : List Cert) :
    series w.z (cs.map (attach d s)) = w.z^s.hits.length * series w.z cs := by
  induction cs with
  | nil => simp [series]
  | cons c cs ih =>
    simp only [series,List.map_cons,List.sum_cons,mul_add] at *
    rw [ih,attach,List.length_append,List.length_map,pow_add]

theorem price_flat (d : ℕ) (f : Step → List Cert)
    (hf : ∀ s, series w.z (f s) ≤ weight w false s.next) (ss : List Step) :
    series w.z (ss.flatMap (fun s => (f s).map (attach d s))) ≤ total w false ss := by
  induction ss with
  | nil => simp [series,total]
  | cons s ss ih =>
    have hh := (price_attach w d s (f s)).le.trans
      (mul_le_mul_of_nonneg_left (hf s) (pow_nonneg w.hz _))
    rw [List.flatMap_cons]
    simp only [series,List.map_append,List.sum_append,total,List.map_cons,List.sum_cons] at *
    exact add_le_add hh ih

theorem trees_le (k d : ℕ) (xs : Row) :
    series w.z (trees k d xs) ≤ weight w false xs := by
  induction k generalizing d xs with
  | zero =>
    rw [trees]
    split
    · simpa only [series,List.map_nil,List.sum_nil] using weight_nn w false xs
    · rename_i h
      simp [series,weight_done w xs h]
  | succ k ih =>
    rw [trees]
    exact (price_flat w d (fun s => trees k (d+1) s.next) (fun s => ih _ s.next) _).trans
      (row_le w xs)

theorem node_le (k : ℕ) : series w.z (trees k 0 [true]) ≤ w.c := by
  simpa only [weight,unitCost,if_true,Bool.false_eq_true,if_false,mul_one] using
    trees_le w k 0 [true]

def active : Row → ℕ
  | [] => 0
  | x::xs => x.toNat + active xs

theorem active_empty (xs : Row) : active xs = 0 ↔ true ∉ xs := by
  induction xs with
  | nil => simp [active]
  | cons x xs ih => cases x <;> simp [active,ih]

theorem mark_len (i : ℕ) (a : Bool) (xs : List ℕ) :
    (mark i a xs).length = a.toNat + xs.length := by cases a <;> simp [mark,add_comm]

theorem scan_demand (i : ℕ) (a : Bool) (xs : Row) (s : Step) (hs : s ∈ scan i a xs) :
    2*active xs ≤ a.toNat + 2*s.hits.length + active s.next ∧
      (0 < active xs → active s.next = 0 → active xs < a.toNat + s.hits.length) := by
  induction xs generalizing i a s with
  | nil =>
    simp only [scan,List.mem_singleton] at hs
    subst s
    simp [active]
  | cons x xs ih =>
    rw [scan,List.mem_flatMap] at hs
    obtain ⟨b,hb,hs⟩ := hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    have hh := ih (i+1) b t ht
    simp only [extend,active,mark_len]
    cases x <;> cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,
      Bool.true_and,Bool.false_and,Bool.not_false,Bool.not_true] at * <;> omega

theorem row_demand (xs : Row) (s : Step) (hs : s ∈ row xs) (hx : 0 < active xs) :
    active xs + 1 ≤ s.hits.length + active s.next := by
  rw [row,List.mem_flatMap] at hs
  obtain ⟨b,_,hs⟩ := hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  have hh := scan_demand _ _ _ _ ht
  simp only [start,mark_len]
  omega

variable {S : Set Route} {v l : ℕ}

def center (l v i : ℕ) := combRing.addM v (combRing.mulM (2*i) (combRing.X l))
def slot (l v i : ℕ) := prev l (center l v i)

theorem center_lt (l v i : ℕ) : center l v i < RING_M := combRing.addM_lt _ _

theorem center_zero (hv : v < RING_M) (l : ℕ) : center l v 0 = v := by
  simp only [center,GateC.PrimeRing3.addM,GateC.PrimeRing3.mulM,mul_zero,zero_mul,
    Nat.zero_mod,add_zero]
  exact Nat.mod_eq_of_lt hv

theorem center_succ (l v i : ℕ) :
    center l v (i+1) = jump l (jump l (center l v i)) := by
  have he (n : ℕ) : combRing.addM (combRing.mulM n (combRing.X l)) (combRing.X l) =
      combRing.mulM (n+1) (combRing.X l) := by
    rw [← combRing.addM_mulM_X,combRing.one_mulM,Nat.mod_eq_of_lt (combRing.X_lt l)]
  rw [center,center,jump,jump,combRing.addM_assoc v,he,combRing.addM_assoc,he,
    show 2*(i+1) = 2*i+1+1 by omega]

theorem slot_succ (l v i : ℕ) : slot l v (i+1) = jump l (center l v i) := by
  rw [slot,center_succ]
  exact combRing.addM_subM_cancel (jump_lt ..) _

theorem center_left (l v i : ℕ) : center (l+1) v (2*i) = center l v i := by
  rw [center,center,show 2*(2*i) = 2*i*2 by omega]
  have hn : combRing.mulM (2*i*2) (combRing.X (l+1)) = combRing.mulM (2*i) (combRing.X l) := by
    have hh := combRing.mulM_assoc (2*i) 2 (combRing.X (l+1))
    rw [combRing.two_mul_X_succ] at hh
    exact (show combRing.mulM (2*i*2) (combRing.X (l+1)) =
      combRing.mulM (combRing.mulM (2*i) 2) (combRing.X (l+1)) by
      unfold GateC.PrimeRing3.mulM
      rw [Nat.mod_mul_mod]).trans hh
  rw [hn]

theorem center_right (l v i : ℕ) : center (l+1) v (2*i+1) = jump l (center l v i) := by
  rw [center_succ,center_left,twice_step]

def recover (S : Set Route) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | k+1, l, u => (onPath S l (prev l u) ∨ recover S k (l+1) u) ∧
    (onPath S l (jump l u) ∨ recover S k (l+1) (jump l u))

def ready (S : Set Route) (k l v i : ℕ) : Row → Prop
  | [] => True
  | b::xs => (b = true → recover S k l (center l v i)) ∧ ready S k l v (i+1) xs

def paid (S : Set Route) (l v : ℕ) (xs : List ℕ) :=
  ∀ i ∈ xs, onPath S l (slot l v i)

theorem ready_zero (S : Set Route) (l v i : ℕ) (xs : Row) :
    ready S 0 l v i xs ↔ true ∉ xs := by
  induction xs generalizing i with
  | nil => simp [ready]
  | cons x xs ih => cases x <;> simp [ready,recover,ih]

theorem ready_empty (S : Set Route) (k l v i : ℕ) {xs : Row} (hx : true ∉ xs) :
    ready S k l v i xs := by
  induction xs generalizing i with
  | nil => exact trivial
  | cons x xs ih =>
    cases x
    · exact ⟨by simp,ih _ (by simp_all)⟩
    · simp at hx

theorem paid_pre {i : ℕ} {a : Bool} {xs : List ℕ}
    (ha : a = true → onPath S l (slot l v i)) (hp : paid S l v xs) :
    paid S l v (mark i a xs) := by
  cases a
  · exact hp
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ha rfl
    · exact hp j h

theorem choose_boundary (x : Bool) (P : Prop) :
    ∃ b ∈ opts x, (b = true → P) ∧ (x = true → (b = true ↔ P)) := by
  cases x
  · exact ⟨false,by decide,by simp,by simp⟩
  by_cases h : P
  · exact ⟨true,by decide,by simp [h],by simp [h]⟩
  · exact ⟨false,by decide,by simp,by simp [h]⟩

theorem actual_scan (S : Set Route) (l v i : ℕ) (xs : Row) (a : Bool)
    (ha : first xs = true → (a = true ↔ onPath S l (slot l v i))) :
    ∃ s ∈ scan i a xs, paid S l v s.hits ∧
      ∀ k, ready S (k+1) l v i xs ↔ ready S k (l+1) v (2*i) s.next := by
  induction xs generalizing a i with
  | nil => exact ⟨⟨[],[]⟩,by simp [scan],by simp [paid],fun k => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨b,hb,hb',hb''⟩ := choose_boundary (x || first xs) (onPath S l (slot l v (i+1)))
    obtain ⟨s,hs,hp,ht⟩ := ih (i+1) b fun h => hb'' (by simp [h])
    refine ⟨extend i x a b s,?_,paid_pre hb' hp,?_⟩
    · rw [scan,List.mem_flatMap]
      exact ⟨b,hb,List.mem_map.mpr ⟨s,hs,rfl⟩⟩
    intro k
    simp only [extend,ready,ht k,center_left,center_right,show 2*(i+1) = 2*i+1+1 by omega]
    cases x
    · simp
    · have ha' := ha rfl
      have hh := hb'' rfl
      rw [slot] at ha'
      rw [slot_succ] at hh
      rw [recover]
      cases a <;> cases b <;> simp_all [and_assoc]

theorem actual_row (S : Set Route) (l v : ℕ) (xs : Row) :
    ∃ s ∈ row xs, paid S l v s.hits ∧
      ∀ k, ready S (k+1) l v 0 xs ↔ ready S k (l+1) v 0 s.next := by
  obtain ⟨a,ha,hp,ht⟩ := choose_boundary (first xs) (onPath S l (slot l v 0))
  obtain ⟨s,hs,hh,he⟩ := actual_scan S l v 0 xs a ht
  exact ⟨start 0 a s,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,paid_pre hp hh,he⟩

def occurs (S : Set Route) (l v : ℕ) (c : Cert) :=
  ∀ di ∈ c, onPath S (l+di.1) (slot (l+di.1) v di.2)

theorem occurs_pre {d : ℕ} {s : Step} {tail : Cert} (hp : paid S (l+d) v s.hits)
    (ht : occurs S l v tail) : occurs S l v (attach d s tail) := by
  intro x hx
  rcases List.mem_append.mp hx with hh | hh
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    exact hp i hi
  · exact ht _ hh

theorem actual_tree (S : Set Route) (k l v d : ℕ) (xs : Row)
    (hr : ready S k (l+d) v 0 xs) :
    ∃ c ∈ trees k d xs, occurs S l v c ∧
      (0 < active xs → active xs + 1 ≤ c.length) ∧
      (0 < k → ¬ready S (k-1) (l+d) v 0 xs → active xs + k ≤ c.length) := by
  induction k generalizing d xs with
  | zero =>
    have h := (ready_zero ..).mp hr
    exact ⟨[],by simp [trees,h],by simp [occurs],by simp [(active_empty _).mpr h],by simp⟩
  | succ k ih =>
    obtain ⟨s,hs,hp,he⟩ := actual_row S (l+d) v xs
    have hc := (he k).mp hr
    rw [Nat.add_assoc] at hc
    obtain ⟨c,hm,ho,ha,hb⟩ := ih (d+1) _ hc
    refine ⟨attach d s c,List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨c,hm,rfl⟩⟩,
      occurs_pre hp ho,?_,?_⟩
    · intro hx
      rw [attach,List.length_append,List.length_map]
      have := row_demand xs s hs hx
      omega
    · intro _ hn
      have hx : 0 < active xs := by
        by_contra! h
        exact hn (ready_empty _ _ _ _ _ ((active_empty _).mp (by omega)))
      rw [attach,List.length_append,List.length_map]
      have := row_demand xs s hs hx
      cases k with
      | zero => omega
      | succ k =>
        have he' : ¬ready S (k+1-1) (l+(d+1)) v 0 s.next := by
          rw [← Nat.add_assoc,Nat.add_sub_cancel,←he]
          exact hn
        have := hb (by omega) he'
        omega

theorem scan_slots (i : ℕ) (a : Bool) (xs : Row) (s : Step) (hs : s ∈ scan i a xs) :
    s.hits.Nodup ∧ (∀ j ∈ s.hits, i < j ∧ j ≤ i+xs.length) ∧ s.next.length = 2*xs.length := by
  induction xs generalizing i a s with
  | nil =>
    rw [scan,List.mem_singleton] at hs
    subst s
    simp
  | cons x xs ih =>
    rw [scan,List.mem_flatMap] at hs
    obtain ⟨b,_,hs⟩ := hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨h1,h2,h3⟩ := ih (i+1) b t ht
    have hn : i+1 ∉ t.hits := fun h => (h2 _ h).1.false
    simp only [extend,List.length_cons]
    refine ⟨?_,?_,by omega⟩
    · cases b <;> simp [mark,h1,hn]
    intro j hj
    cases b
    · have := h2 j hj
      omega
    · rcases List.mem_cons.mp hj with h | h
      · omega
      · have := h2 j h
        omega

theorem row_slots (xs : Row) (s : Step) (hs : s ∈ row xs) :
    s.hits.Nodup ∧ (∀ j ∈ s.hits, j ≤ xs.length) ∧ s.next.length = 2*xs.length := by
  rw [row,List.mem_flatMap] at hs
  obtain ⟨a,_,hs⟩ := hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  obtain ⟨h1,h2,h3⟩ := scan_slots _ _ _ _ ht
  have hn : 0 ∉ t.hits := fun h => (h2 _ h).1.false
  refine ⟨?_,?_,h3⟩
  · cases a <;> simp [start,mark,h1,hn]
  intro j hj
  cases a
  · simpa using (h2 j hj).2
  · rcases List.mem_cons.mp hj with rfl | h
    · exact Nat.zero_le _
    · simpa using (h2 j h).2

theorem label_bounds (k d : ℕ) (xs : Row) (hx : xs.length = 2^d)
    (c : Cert) (hc : c ∈ trees k d xs) :
    c.Nodup ∧ ∀ u ∈ c, d ≤ u.1 ∧ u.1 < d+k ∧ u.2 ≤ 2^u.1 := by
  induction k generalizing d xs c with
  | zero =>
    rw [trees] at hc
    split at hc <;> simp_all
  | succ k ih =>
    rw [trees,List.mem_flatMap] at hc
    obtain ⟨s,hs,hc⟩ := hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hn,hm,he⟩ := row_slots xs s hs
    obtain ⟨hn',hm'⟩ := ih (d+1) s.next (by rw [he,hx,pow_succ']) t ht
    simp only [attach,List.nodup_append]
    constructor
    · refine ⟨hn.map (fun a b h => congrArg Prod.snd h),hn',?_⟩
      rintro u hu _ hu' rfl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      exact Nat.not_succ_le_self d (hm' (d,j) hu').1
    · intro u hu
      rcases List.mem_append.mp hu with h | h
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact ⟨le_rfl,by simp,by rw [← hx];exact hm _ hj⟩
      · obtain ⟨h1,h2,h3⟩ := hm' _ h
        exact ⟨by omega,by omega,h3⟩

theorem slot_code (h : Route) (t v i : ℕ) (he : h.index (10+t) = slot (10+t) v i) :
    2 * (code 0 (11+t) h).val + 1 ≡ 2^(t+1) * v + 2*i [MOD RING_M] := by
  have hx : 2^(t+1) * combRing.X (10+t) ≡ 1 [MOD RING_M] := by
    rw [xC]
    exact scale_x t
  have hl := ((code_pos h t).mul_left 2).add hx.symm
  rw [← mul_assoc,← pow_succ',← mul_add,he] at hl
  have hs : slot (10+t) v i + combRing.X (10+t) ≡ center (10+t) v i [MOD RING_M] := by
    change jump (10+t) (slot (10+t) v i) = center (10+t) v i % RING_M
    rw [Nat.mod_eq_of_lt (center_lt ..)]
    exact jump_prev (center_lt ..) _
  have hm : center (10+t) v i ≡ v + 2*i*combRing.X (10+t) [MOD RING_M] := by
    unfold center GateC.PrimeRing3.addM GateC.PrimeRing3.mulM
    exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).add_left _)
  refine (hl.trans ((hs.trans hm).mul_left _)).trans ?_
  rw [mul_add,mul_left_comm _ (2*i)]
  exact ((hx.mul_left _).add_left _).trans (by rw [mul_one])

theorem slot_wrap {d i j B : ℕ} (hd : 2^d ≤ 512) (hi : 2^d*i ≤ 512)
    (hj : j ≤ 512) (hb : B < 2^d)
    (he : 2^d+2*j ≡ 1+2*(2^d*i)+2*B [MOD RING_M]) :
    d = 0 ∧ i = j := by
  have ht := he.eq_of_lt_of_lt (by change _ < 2203; omega) (by change _ < 2203; omega)
  cases d with
  | zero => exact ⟨rfl,by simp only [pow_zero,one_mul] at ht hb; omega⟩
  | succ d =>
    have hh : 2^(d+1) = 2*2^d := pow_succ' _ _
    omega

theorem slot_gap (h : Route) (t v i j d : ℕ) (hd : 2^d ≤ 512) (hi : 2^d*i ≤ 512)
    (hj : j ≤ 512) (he : h.index (10+t) = slot (10+t) v i)
    (he' : h.index (10+(t+d)) = slot (10+(t+d)) v j) :
    d = 0 ∧ i = j := by
  let B := (code 0 (11+t+d) h).val % 2^d
  have hb : B < 2^d := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hh : (code 0 (11+(t+d)) h).val = 2^d*(code 0 (11+t) h).val + B := by
    have ht := Nat.mod_add_div (code 0 (11+t+d) h).val (2^d)
    rw [code_trunc,add_comm] at ht
    rw [← Nat.add_assoc]
    exact ht.symm
  have h1 := ((slot_code h t v i he).mul_left (2^d)).add_right (2*B)
  have h2 := slot_code h (t+d) v j he'
  let C := 2 * (code 0 (11+(t+d)) h).val
  let V := 2^(t+d+1)*v
  have h3 : C+2^d ≡ V + (2*(2^d*i)+2*B) [MOD RING_M] := by
    unfold C V
    rw [hh,show t+d+1 = d+(t+1) by omega,pow_add 2 d (t+1)]
    convert h1 using 1 <;> ring
  have h4 : C+1 ≡ V+2*j [MOD RING_M] := h2
  have hg := (h3.add (Nat.ModEq.refl 1)).symm.trans
    (show C+2^d+1 ≡ V+2*j+2^d [MOD RING_M] from by rw [Nat.add_right_comm];exact h4.add_right _)
  rw [add_assoc,add_assoc V (2*j),add_comm (2*j),add_comm _ 1,← add_assoc 1] at hg
  exact slot_wrap hd hi hj hb ((Nat.ModEq.refl V).add_left_cancel hg).symm

def pays (l v : ℕ) (h : Route) (u : Label) :=
  h.index (l+u.1) = slot (l+u.1) v u.2

theorem ordered_unique (h : Route) (hl : 10 ≤ l) {x y : Label} (hx : x.2 ≤ 2^x.1)
    (hy : y.2 ≤ 2^y.1) (hlt : x.1 ≤ y.1) (hu : y.1 ≤ 9)
    (ha : pays l v h x) (hb : pays l v h y) : x = y := by
  let d := y.1 - x.1
  let t := l+x.1-10
  have hs : d+x.1 = y.1 := by unfold d; omega
  have hq : 2^y.1 ≤ 512 := Nat.pow_le_pow_right (by decide) hu
  have h1 : 2^d ≤ 512 := Nat.pow_le_pow_right (by decide) (by omega : d ≤ 9)
  have h2 : 2^d*x.2 ≤ 512 := (Nat.mul_le_mul_left _ hx).trans (by rw [← pow_add,hs]; exact hq)
  unfold pays at ha hb
  rw [show l+x.1 = 10+t by unfold t; omega] at ha
  rw [show l+y.1 = 10+(t+d) by unfold t;omega] at hb
  obtain ⟨hd,hj⟩ := slot_gap h t v x.2 y.2 d h1 h2 (hy.trans hq) ha hb
  exact Prod.ext (by omega) hj

/-- A signing path can discharge at most one label in any ten-level
certificate. The argument also covers repeated ranks in the history. -/
theorem pays_unique {k : ℕ} (hk : k ≤ 10) {c : Cert} (hc : c ∈ trees k 0 [true])
    (h : Route) (hl : 10 ≤ l) {x y : Label} (hx : x ∈ c) (hy : y ∈ c)
    (ha : pays l v h x) (hb : pays l v h y) : x = y := by
  have hm := (label_bounds _ _ _ rfl _ hc).2
  obtain ⟨_,ha1,ha2⟩ := hm _ hx
  obtain ⟨_,hb1,hb2⟩ := hm _ hy
  rcases le_total x.1 y.1 with hd | hd
  · exact ordered_unique h hl ha2 hb2 hd (by omega) ha hb
  · exact (ordered_unique h hl hb2 ha2 hd (by omega) hb ha).symm

open S2795.Budgets.SignV (qE qE_mono qE_nat qE_mul qE_add qE_one)

theorem sampled_product {q n : ℕ} (f : Fin n ↪ Fin q) (P : Fin n → Fin routes → Prop) :
    Pr[fun a => ∀ i, P i (a (f i)) | draws q] = ∏ i, Pr[P i | draws1] := by
  let D (j : Fin q) (x : Fin routes) := ∀ i, f i = j → P i x
  have he (a : Donors q) : (∀ i, P i (a (f i))) ↔ ∀ j, D j (a j) :=
    ⟨fun h j i e => e ▸ h i,fun h i => h _ i rfl⟩
  simp only [he,donors_product q D]
  symm
  apply Fintype.prod_of_injective f f.injective
  · intro j hj
    have h : D j = fun _ => True := by
      ext x
      exact iff_true_intro fun i e => (hj ⟨i,e⟩).elim
    simp [h,draws1]
  · intro i
    have h : D (f i) = P i := by
      ext x
      exact ⟨fun h => h i rfl,fun h j e => by rw [f.injective e];exact h⟩
    rw [h]

theorem marginal_step : ∀ t < 39, GateC.Q.le (GateC.pPosQ RING_M (t+1))
    (GateC.pPosQ RING_M t) := by decide +kernel

theorem marginal_le {t u : ℕ} (ht : t ≤ u) (hu : u ≤ 39) : posMass u ≤ posMass t := by
  induction u,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih => exact le_trans (qE_mono (vc_mono (marginal_step u hu))) (ih (by omega))

/-- Different rows are sampled from the same donors. A successful
certificate induces an injection from labels to signature indices. -/
theorem cert_probability (p : Pos) (q t v : ℕ) {k : ℕ}
    (ht : t+k ≤ 39) (hk : k ≤ 10) {c : Cert} (hc : c ∈ trees k 0 [true]) :
    Pr[fun a => occurs (sampleSet p a) (10+t) v c | draws q] ≤
      (q.descFactorial c.length : ENNReal) * posMass t ^ c.length := by
  classical
  let P (i : Fin c.length) (x : Fin routes) := pays (10+t) v (Route.ofRank p x) (c.get i)
  let G (f : Fin c.length ↪ Fin q) (a : Donors q) := ∀ i, P i (a (f i))
  have hL := label_bounds _ _ _ rfl _ hc
  have hp (i : Fin c.length) : Pr[P i | draws1] ≤ posMass t := by
    have hu := (hL.2 _ (c.get_mem i)).2.1
    unfold P pays
    rw [Nat.add_assoc]
    exact (pos_le p _ _ (by omega)).trans (marginal_le (by omega) (by omega))
  have hg (f : Fin c.length ↪ Fin q) (_ : f ∈ Finset.univ) :
      Pr[G f | draws q] ≤ posMass t ^ c.length := by
    unfold G
    rw [sampled_product f P]
    simpa using (Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hp i))
  have h := donors_union _ _ _ hg
  rw [Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at h
  refine le_trans ?_ h
  refine probEvent_mono fun a _ ha => ?_
  have h0 (i : Fin c.length) : ∃ j : Fin q, P i (a j) := by
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := ha _ (c.get_mem i)
    exact ⟨j,hj⟩
  choose f hf using h0
  have hi : Function.Injective f := by
    intro i j he
    have hh := hf i
    rw [he] at hh
    exact hL.1.get_inj_iff.mp (pays_unique hk hc _ (by omega) (c.get_mem i) (c.get_mem j) hh (hf j))
  exact ⟨⟨f,hi⟩,Finset.mem_univ _,hf⟩

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
