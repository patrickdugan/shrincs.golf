import ShrincsGolfCandidate.Match.Tapered.CodeWCovGame

import ShrincsGolfCandidate.S2795.CenBound

import ShrincsGolfCandidate.S2795.Tail
import ShrincsGolfCandidate.S2795.Closing

import ShrincsGolfCandidate.S2795.Transfer

import ShrincsGolfCandidate.S2795.CenLoad

import ShrincsGolfCandidate.S2795.CenThin
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMBridge2899

import ShrincsGolfCandidate.Match.Tapered.UnsentBud60Gen
import ShrincsGolfCandidate.S2795.Cost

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

open S2795.Budgets.SignV (qE qE_mono qE_nat qE_mul qE_add qE_one)
open GateC (pPosQ P1Q CrecQ crecStepQ Q_zero_le_one Q_ofNat_nonneg Q_mul_nonneg Q_add_nonneg
  pPosQ_nonneg P1Q_nonneg CrecQ_bounds)

def regular (z : ℚ) (h : 0 ≤ z) (hu : z ≤ 1/25) : Law where
  z := z
  a := z + z^2
  c := z^2*(1+7/2*z)
  hz := h
  ha := by positivity
  hc := by positivity
  root := by
    have hp : 0 ≤ 1/2 - 23/2*z - 7/2*z^2 := by nlinarith
    linarith only [mul_nonneg (pow_nonneg h 3) hp]
  left := by
    have hc : z^2*(1+7/2*z) ≤ 2*z^2 := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have ha : z+z^2 ≤ 2*z := by nlinarith
    have he : z^2*(1+7/2*z) * ((z+z^2)*(z+(z+z^2))) ≤ (2*z^2) * (2*z * (3*z)) :=
      mul_le_mul hc (mul_le_mul ha (by linarith) (by positivity) (by positivity)) (by positivity)
        (by positivity)
    linarith only [he,mul_nonneg (pow_nonneg h 3) (show 0 ≤ 1-12*z by linarith),
      show 0 ≤ z^4*(1+7/2*z) by positivity]
  right := by
    have hp : z + z^2 ≤ 2*z := by nlinarith
    have hc : z^2*(1+7/2*z) ≤ 2*z^2 := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have he : (z+z^2) * ((z+z^2)*(z+(z+z^2))) ≤ (2*z) * (2*z * (3*z)) :=
      mul_le_mul hp (mul_le_mul hp (by linarith) (by positivity) (by positivity))
        (by positivity) (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left hc h,
      mul_nonneg (sq_nonneg z) (show 0 ≤ 1-14*z by linarith),
      pow_nonneg h 3,pow_nonneg h 4]

def tilted : Law where
  z := 9/40
  a := 31/100
  c := 107/500
  hz := by norm_num
  ha := by norm_num
  hc := by norm_num
  root := by norm_num
  left := by norm_num
  right := by norm_num

def marginal (t : ℕ) := vC (pPosQ RING_M t)

theorem marginal_nn (t : ℕ) : 0 ≤ marginal t := vC_nn (pPosQ_nonneg ..)

theorem marginal_step_rat {t u : ℕ} (ht : t ≤ u) (hu : u ≤ 39) :
    marginal u ≤ marginal t := by
  induction u,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih => exact le_trans (vc_mono (marginal_step u hu)) (ih (by omega))

theorem marginal_zero : marginal 0 = 1/2048 := by
  change ((1 : ℤ) : ℚ) / ((2048 : ℕ) : ℚ) = 1/2048
  norm_num

theorem load_le {q t : ℕ} (hq : q ≤ 80) (ht : t ≤ 39) :
    (q : ℚ) * marginal t ≤ 1/25 := by
  have h := mul_le_mul (by exact_mod_cast hq : (q : ℚ) ≤ 80)
    (marginal_step_rat (Nat.zero_le _) ht) (marginal_nn _) (by norm_num)
  rw [marginal_zero] at h
  linarith

def discount (q : ℕ) : ℚ := ((q-1 : ℕ) : ℚ) / (q : ℚ)
def tiltRatio (q t : ℕ) : ℚ := ((q : ℚ)*marginal t) / tilted.z
def tailFactor (q t : ℕ) := (discount q / 2) * tiltRatio q t ^ 11

theorem disc_nn (q : ℕ) : 0 ≤ discount q := by unfold discount; positivity

theorem ratio_nn (q t : ℕ) : 0 ≤ tiltRatio q t :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (marginal_nn t)) tilted.hz

theorem tail_nn (q t : ℕ) : 0 ≤ tailFactor q t :=
  mul_nonneg (div_nonneg (disc_nn _) (by norm_num)) (pow_nonneg (ratio_nn ..) _)

theorem desc_count {q n m : ℕ} (hm : m ≤ n) {b : ℚ}
    (hs : (q.descFactorial m : ℚ) ≤ b * q^m) :
    (q.descFactorial n : ℚ) ≤ b * q^n := by
  induction n,hm using Nat.le_induction with
  | base => exact hs
  | succ n _ ih =>
    rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ',mul_left_comm b]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le q n)) ih (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem desc2 {q n : ℕ} (hq : 0 < q) (hn : 2 ≤ n) :
    (q.descFactorial n : ℚ) ≤ discount q * (q : ℚ)^n := by
  apply desc_count hn
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
    mul_one,Nat.cast_mul,discount,sq,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hq.ne')]

theorem desc11_check : ∀ q < 81, 2*q*q.descFactorial 11 ≤ (q-1)*q^11 := by decide +kernel

theorem desc11 {q n : ℕ} (hq : 0 < q) (hQ : q ≤ 80) (hn : 11 ≤ n) :
    (q.descFactorial n : ℚ) ≤ discount q / 2 * (q : ℚ)^n := by
  apply desc_count hn
  rw [discount,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h : 2*(q : ℚ)*(q.descFactorial 11 : ℚ) ≤ ((q-1 : ℕ) : ℚ)*q^11 := by
    exact_mod_cast desc11_check q (by omega)
  linarith

theorem ordinary_price {q n t : ℕ} (hq : 0 < q) (hn : 2 ≤ n) :
    (q.descFactorial n : ℚ) * marginal t ^ n ≤ discount q * ((q : ℚ) * marginal t)^n := by
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (desc2 hq hn) (pow_nonneg (marginal_nn t) _)

theorem long_price {q n t : ℕ} (hq : 0 < q) (hQ : q ≤ 80) (ht : t ≤ 39) (hn : 11 ≤ n) :
    (q.descFactorial n : ℚ) * marginal t ^ n ≤ tailFactor q t * tilted.z^n := by
  have hz : (0 : ℚ) < tilted.z := by change 0 < (9/40 : ℚ); norm_num
  have hr : tiltRatio q t ≤ 1 := (div_le_one hz).mpr
    ((load_le hQ ht).trans (by change (1/25 : ℚ) ≤ 9/40;norm_num))
  have he : tiltRatio q t * tilted.z = (q : ℚ)*marginal t := div_mul_cancel₀ _ hz.ne'
  calc
    _ ≤ (discount q / 2 * (q : ℚ)^n) * marginal t ^ n :=
      mul_le_mul_of_nonneg_right (desc11 hq hQ hn) (pow_nonneg (marginal_nn t) _)
    _ = (discount q / 2 * tiltRatio q t ^ n) * tilted.z^n := by
      rw [mul_assoc,← mul_pow,← he,mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (ratio_nn q t) hr hn)
        (div_nonneg (disc_nn q) (by norm_num))) (pow_nonneg hz.le _)

theorem qpow {a : ℚ} (ha : 0 ≤ a) (n : ℕ) : qE (a^n) = (qE a)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,qE_one]
  | succ n ih => rw [pow_succ',pow_succ',qE_mul ha,ih]

theorem series_nn (z : ℚ) (hz : 0 ≤ z) (cs : List Cert) : 0 ≤ series z cs := by
  induction cs with
  | nil => simp [series]
  | cons c cs ih =>
    simp only [series,List.map_cons,List.sum_cons] at *
    exact add_nonneg (pow_nonneg hz _) ih

theorem cert_union (p : Pos) (q t v k : ℕ) (cs : List Cert) (m : ℕ) (w : Law)
    (b : ℚ) (hb : 0 ≤ b) (ht : t+k ≤ 39) (hk : k ≤ 10)
    (hh : ∀ c ∈ cs, c ∈ trees k 0 [true])
    (hp : ∀ n ≥ m, (q.descFactorial n : ℚ) * marginal t ^ n ≤ b * w.z ^ n) :
    Pr[fun a => ∃ c ∈ cs, m ≤ c.length ∧ occurs (sampleSet p a) (10+t) v c | draws q] ≤
      qE (b * series w.z cs) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hr := ih fun e he => hh _ (List.mem_cons_of_mem _ he)
    have hd : Pr[fun a => m ≤ c.length ∧ occurs (sampleSet p a) (10+t) v c | draws q] ≤
        qE (b * w.z^c.length) := by
      by_cases h : m ≤ c.length
      · simp only [h,true_and]
        have hq := qE_mono (hp c.length h)
        rw [qE_mul (Nat.cast_nonneg _) _,qE_nat,qpow (marginal_nn _)] at hq
        exact (cert_probability p q t v ht hk (hh c List.mem_cons_self)).trans hq
      · simp [h]
    have he : series w.z (c :: cs) = w.z^c.length + series w.z cs := by simp [series]
    rw [he,mul_add,qE_add (mul_nonneg hb (pow_nonneg w.hz _)) (mul_nonneg hb (series_nn _ w.hz cs))]
    refine le_trans ?_ ((probEvent_or_le _ _ _).trans (add_le_add hd hr))
    refine probEvent_mono fun a _ hx => ?_
    obtain ⟨u,hu,hu'⟩ := hx
    rcases List.mem_cons.mp hu with rfl | he
    · exact Or.inl hu'
    · exact Or.inr ⟨u,he,hu'⟩

theorem node_probability (p : Pos) (q t v k m : ℕ) (w : Law)
    (b : ℚ) (hb : 0 ≤ b) (ht : t+k ≤ 39) (hk : k ≤ 10)
    (hp : ∀ n ≥ m, (q.descFactorial n : ℚ) * marginal t ^ n ≤ b * w.z ^ n) :
    Pr[fun a => ∃ c ∈ trees k 0 [true], m ≤ c.length ∧
      occurs (sampleSet p a) (10+t) v c | draws q] ≤ qE (b * w.c) :=
  (cert_union p q t v k _ m w b hb ht hk (fun _ h => h) hp).trans
    (qE_mono (mul_le_mul_of_nonneg_left (node_le w k) hb))

def primary (q t : ℕ) :=
  discount q * (((q : ℚ)*marginal t)^2 * (1+7/2*((q : ℚ)*marginal t)))

def tailPrice (q t : ℕ) := tailFactor q t * tilted.c

theorem primary_nn (q t : ℕ) : 0 ≤ primary q t := by
  have := marginal_nn t
  exact mul_nonneg (disc_nn _) (by positivity)

theorem tail_price_nn (q t : ℕ) : 0 ≤ tailPrice q t := mul_nonneg (tail_nn ..) tilted.hc

theorem single_ready (hv : v < RING_M) (k : ℕ) :
    ready S k l v 0 [true] ↔ recover S k l v := by simp [ready,center_zero hv]

theorem short_prob (p : Pos) (q t v k : ℕ) (hq : 0 < q) (hQ : q ≤ 80)
    (ht : t+k ≤ 39) (hv : v < RING_M) (hk : k ≤ 10) :
    Pr[fun a => recover (sampleSet p a) k (10+t) v | draws q] ≤ qE (primary q t) := by
  let w := regular ((q : ℚ)*marginal t) (mul_nonneg (Nat.cast_nonneg _) (marginal_nn _))
    (load_le hQ (by omega))
  have hp := node_probability p q t v k 2 w (discount q) (disc_nn q) ht hk
    (fun n hn => ordinary_price hq hn)
  refine le_trans ?_ hp
  refine probEvent_mono fun a _ ha => ?_
  obtain ⟨c,hc,ho,h,_⟩ := actual_tree _ k (10+t) v 0 [true] ((single_ready hv k).mpr ha)
  exact ⟨c,hc,h (by decide),ho⟩

def deep (S : Set Route) (l v : ℕ) :=
  recover S 10 l v ∧ ¬ recover S 9 l v

theorem deep_prob (p : Pos) (q t v : ℕ) (hq : 0 < q) (hQ : q ≤ 80)
    (ht : t ≤ 29) (hv : v < RING_M) :
    Pr[fun a => deep (sampleSet p a) (10+t) v | draws q] ≤ qE (tailPrice q t) := by
  have hp := node_probability p q t v 10 11 tilted (tailFactor q t) (tail_nn ..)
    (by omega) le_rfl (fun n hn => long_price hq hQ (by omega) hn)
  refine le_trans ?_ hp
  refine probEvent_mono fun a _ ha => ?_
  obtain ⟨c,hc,ho,_,h⟩ := actual_tree _ 10 (10+t) v 0 [true] ((single_ready hv 10).mpr ha.1)
  exact ⟨c,hc,h (by decide) (fun h' => ha.2 ((single_ready hv 9).mp h')),ho⟩

theorem deep_or_short {t : ℕ} (ht : t ≤ 39) (he : extra S (10+t) v) :
    recover S (min (39-t) 9) (10+t) v ∨
    ∃ u : Fin 30, t ≤ u.val ∧ ∃ y : Fin RING_M, deep S (10+u.val) y.val := by
  generalize hk : 39-t = k
  induction k generalizing t v with
  | zero =>
    have h : t = 39 := by omega
    subst t
    exact (no_extra_49 S _ he).elim
  | succ k ih =>
    have hv := known_lt he.1
    obtain ⟨hx,hy⟩ := extra_sources (by omega : 10 ≤ 10+t) (by omega) he
    by_cases hb : ∃ u : Fin 30, t ≤ u.val ∧ ∃ y : Fin RING_M, deep S (10+u.val) y.val
    · exact Or.inr hb
    have hc (x : ℕ) (h : extra S (10+t+1) x) : recover S (min k 9) (10+t+1) x := by
      rw [Nat.add_assoc] at h ⊢
      refine (ih (by omega) h (by omega)).resolve_right ?_
      rintro ⟨u,hu,hy⟩
      exact hb ⟨u,by omega,hy⟩
    have hr : recover S (min k 9+1) (10+t) v := by
      rw [recover]
      exact ⟨hx.imp_right (hc _),hy.imp_right (hc _)⟩
    apply Or.inl
    by_cases hh : k < 9
    · rwa [show min (k+1) 9 = min k 9+1 by omega]
    rw [show min k 9 = 9 by omega] at hr
    rw [show min (k+1) 9 = 9 by omega]
    by_contra hn
    exact hb ⟨⟨t,by omega⟩,le_rfl,⟨v,hv⟩,hr,hn⟩

theorem tail_le {q t u : ℕ} (ht : t ≤ u) (hu : u ≤ 39) : tailPrice q u ≤ tailPrice q t := by
  unfold tailPrice tailFactor
  apply mul_le_mul_of_nonneg_right _ tilted.hc
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (disc_nn _) (by norm_num))
  refine pow_le_pow_left₀ (ratio_nn q u) ?_ 11
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (marginal_step_rat ht hu) (Nat.cast_nonneg _)) tilted.hz

def fullPrice (q t : ℕ) : ℚ := primary q t + 66090 * tailPrice q t

/-- A deep witness is charged to the first ten-level subtree from the
bottom. The union ranges over 30 possible rows and 2203 ring positions. -/
theorem full_prob (p : Pos) (q t v : ℕ) (hq : 0 < q) (hQ : q ≤ 80)
    (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => extra (sampleSet p a) (10+t) v | draws q] ≤ qE (fullPrice q t) := by
  let D := fun u : Fin 30 × Fin RING_M => fun a : Donors q =>
    t ≤ u.1.val ∧ deep (sampleSet p a) (10+u.1.val) u.2.val
  have hd (u : Fin 30 × Fin RING_M) (_ : u ∈ Finset.univ) :
      Pr[D u | draws q] ≤ qE (tailPrice q t) := by
    by_cases hu : t ≤ u.1.val
    · simp only [D,hu,true_and]
      exact (deep_prob p q u.1.val u.2.val hq hQ (by omega) u.2.isLt).trans
        (qE_mono (tail_le hu (by omega)))
    · simp [D,hu]
  have h := donors_union _ _ _ hd
  have hn : Fintype.card (Fin 30 × Fin RING_M) = 66090 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rfl
  rw [Finset.card_univ,hn,Nat.cast_ofNat] at h
  have hc : qE 66090 = 66090 := by simpa using qE_nat 66090
  rw [fullPrice,qE_add (primary_nn ..) (mul_nonneg (by norm_num) (tail_price_nn ..)),
    qE_mul (by norm_num : (0 : ℚ) ≤ 66090),hc]
  refine le_trans ?_ ((probEvent_or_le _ _ _).trans (add_le_add
    (short_prob p q t v (min (39-t) 9) hq hQ (by omega) hv (by omega)) h))
  refine probEvent_mono fun a _ he => ?_
  rcases deep_or_short ht.le he with ha | ⟨u,hu,y,hy⟩
  · exact Or.inl ha
  · exact Or.inr ⟨(u,y),Finset.mem_univ _,hu,hy⟩

theorem fullQ_price (q t : ℕ) (hq : 1 ≤ q) : vC (fullQ q t) = fullPrice q t := by
  have hm (x y : GateC.Q) : vC (GateC.Q.mul x y) = vC x * vC y := by
    simp only [vC,GateC.Q.mul,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]
  have ha (x y : GateC.Q) : vC (GateC.Q.add x y) = vC x + vC y := by
    simp only [vC,GateC.Q.add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    rw [div_add_div _ _ (by exact_mod_cast x.den_pos.ne') (by exact_mod_cast y.den_pos.ne')]
    ring
  have hv (x : GateC.Q) : vC (pow11 x) = vC x ^ 11 := by
    simp only [pow11,GateC.Q.sq,hm]
    ring
  have hd : vC (GateC.Q.mkQ ((q-1 : ℕ) : ℤ) (max 1 q) (by omega)) = discount q := by
    simp only [vC,discount,GateC.Q.mkQ,max_eq_right hq,Int.cast_natCast]
  have hz : vC (GateC.Q.mul (GateC.Q.ofNat q) (pPosQ GateC.champM t)) = (q : ℚ)*marginal t := by
    rw [hm]
    have he : vC (GateC.Q.ofNat q) = q := by simp [vC,GateC.Q.ofNat]
    rw [he]
    rfl
  have ht : vC (GateC.Q.mkQ (66090*107) 1000) = 66090*107/1000 := by norm_num [vC,GateC.Q.mkQ]
  have h1 : vC GateC.Q.one = 1 := by norm_num [vC,GateC.Q.one,GateC.Q.ofNat]
  have h2 : vC (GateC.Q.mkQ 7 2) = 7/2 := by norm_num [vC,GateC.Q.mkQ]
  have h3 : vC (GateC.Q.mkQ 40 9) = 40/9 := by norm_num [vC,GateC.Q.mkQ]
  have h4 : vC (GateC.Q.ofNat q) = q := by simp [vC,GateC.Q.ofNat]
  simp only [fullQ,hm,hd,ha,GateC.Q.sq,h1,h2,h3,ht,hv,h4,fullPrice,primary,tailPrice,tailFactor,
    tilted,tiltRatio]
  rw [hm,h4] at hz
  simp only [hz]
  ring

/-- A fixed off-path vertex under the genuine rank sampler, including
reconstruction from lower rows at endpoint probability one. -/
theorem crec_sampled (p : Pos) (q t v : ℕ) (hq : 1 ≤ q) (hQ : q ≤ 80)
    (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => extra (sampleSet p a) (10+t) v | draws q] ≤
      qE (vC (CrecQ RING_M GateC.Q.one q (39-t))) := by
  by_cases h : q = 1
  · subst q
    exact single_crec p t v ht
  by_cases hh : q = 2
  · subst q
    exact two_extra_prob p t v ht hv
  by_cases h3 : q = 3
  · subst q
    exact three_extra_prob p t v ht hv
  by_cases he : t = 38
  · subst t
    exact last_crec p q v (by omega) hv
  have hs := full_prob p q t v hq hQ ht hv
  rw [← fullQ_price q t hq] at hs
  exact hs.trans (qE_mono (vc_mono (GateC.Q.le_trans
    (full_check q (by omega) (by omega) t (by omega)) (bottom_bound q t (by omega)))))

theorem cascade_all (p : Pos) (q t v : ℕ) (hq : 1 ≤ q) (hQ : q ≤ 80)
    (ht : t < 39) (hv : v < RING_M) :
    Pr[fun a => extra (histAt (List.ofFn fun i => (p,a i)) p) (10+t) v | draws q] ≤
      qE (vC (GateC.Q.mul (GateC.cascade q) (P1Q RING_M GateC.Q.one q t))) := by
  simp only [sample_history]
  exact (crec_sampled p q t v hq hQ ht hv).trans
    (qE_mono (vc_mono (GateC.cascade_le q t hq hQ ht)))

abbrev Batch (q : ℕ) := Fin q → Answer

def answers (q : ℕ) : ProbComp (Batch q) := $ᵗ (Batch q)

/-- The target table may vary from query to query. No restriction on the
event over accepted ranks, which can depend jointly on the entire sample. -/
def accepts {q : ℕ} (t : Fin q → Pos → Carry) (p : Fin q → Pos)
    (P : Donors q → Prop) (x : Batch q) : Prop :=
  ∃ a : Donors q, P a ∧ ∀ i, decodeHMsgTarget (t i) (x i) = some (p i,a i)

theorem accepts_card {q : ℕ} (t : Fin q → Pos → Carry) (p : Fin q → Pos)
    (P : Donors q → Prop) [DecidablePred P] [DecidablePred (accepts t p P)] :
    (Finset.univ.filter (accepts t p P)).card =
      (Finset.univ.filter P).card * copies ^ q := by
  classical
  let s := (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin q → Fin copies))
  have hc : s.card = (Finset.univ.filter P).card * copies ^ q := by
    unfold s
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin]
  refine Eq.trans (Eq.symm ?_) hc
  apply Finset.card_bij (fun u _ i => answerOf (t i (p i)) (p i,u.1 i) (u.2 i))
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.1,
      (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2,
      fun i => (target_spec _ _ _).mpr ⟨u.2 i,rfl⟩⟩
  · intro u _ v _ e
    have he i := (answer_inj (congrFun e i)).2
    exact Prod.ext (funext fun i => (Prod.mk.inj (he i).1).2) (funext fun i => (he i).2)
  · intro x hx
    obtain ⟨a,ha,he⟩ := (Finset.mem_filter.mp hx).2
    choose k hk using fun i => (target_spec _ _ _).mp (he i)
    exact ⟨(a,k),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,
      Finset.mem_univ _⟩,funext hk⟩

/-- Factoring out the position test keeps the ranks uniform, even when
the same position occurs repeatedly. The factor is a joint probability,
so the statement also covers a zero-probability position event. -/
theorem accepts_probability {q : ℕ} (t : Fin q → Pos → Carry) (p : Fin q → Pos)
    (P : Donors q → Prop) :
    Pr[accepts t p P | answers q] =
      Pr[accepts t p (fun _ => True) | answers q] * Pr[P | draws q] := by
  classical
  have hn : (Fintype.card (Donors q) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [answers,draws,probEvent_uniformSample,probEvent_uniformSample,probEvent_uniformSample,
    accepts_card,accepts_card,Finset.filter_true,Finset.card_univ,Nat.cast_mul,Nat.cast_mul,
    mul_div_assoc,mul_div_assoc,mul_comm (Fintype.card (Donors q) : ENNReal),mul_assoc,
    ENNReal.mul_div_cancel hn (ENNReal.natCast_ne_top _),mul_comm]

theorem position_mass {q : ℕ} (t : Fin q → Pos → Carry) (p : Fin q → Pos) :
    Pr[accepts t p (fun _ => True) | answers q] =
      (((routes * copies : ℕ) : ENNReal) / ((2^256 : ℕ) : ENNReal)) ^ q := by
  classical
  rw [answers,probEvent_uniformSample,accepts_card,Finset.filter_true,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bitVec,
    ← mul_pow,Nat.cast_pow,Nat.cast_pow,div_eq_mul_inv,div_eq_mul_inv,mul_pow,ENNReal.inv_pow]

theorem decoded_cascade (p : Pos) (q l v : ℕ) (t : Fin q → Pos → Carry)
    (hq : 1 ≤ q) (hQ : q ≤ 80) (hl : l < 39) (hv : v < RING_M) :
    Pr[accepts t (fun _ => p) (fun a =>
        extra (histAt (List.ofFn fun i => (p,a i)) p) (10+l) v) | answers q] ≤
      (((routes * copies : ℕ) : ENNReal) / ((2^256 : ℕ) : ENNReal)) ^ q *
        qE (vC (GateC.Q.mul (GateC.cascade q) (P1Q RING_M GateC.Q.one q l))) := by
  rw [accepts_probability,position_mass]
  exact mul_le_mul' le_rfl (cascade_all p q l v hq hQ hl hv)

open Bgs4.Ext2899.R97
open S2795.Cen (mL mC at1 oth)
variable {A : Finset Pos}

abbrev Allowed (A : Finset Pos) := ↥A × Fin routes

def includeRank (x : Allowed A) : Digest := (x.1.val,x.2)

noncomputable def liveDraw (hA : A.Nonempty) : ProbComp Digest :=
  letI : Nonempty ↥A := hA.to_subtype
  letI := SampleableType.ofFintype (Allowed A)
  includeRank <$> ($ᵗ (Allowed A) : ProbComp (Allowed A))

noncomputable def rate (A : Finset Pos) (p : Pos) : ENNReal :=
  if p ∈ A then (A.card : ENNReal)⁻¹ else 0

theorem rate_one (hA : A.Nonempty) : ∑ p, rate A p = 1 := by
  have hn : (A.card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  simp only [rate,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _)

/-- The actual finite sampler on a nonempty set of usable positions
satisfies the exact tape law of the base coverage argument. -/
theorem tape_law (hA : A.Nonempty) :
    S2795.Cen.Law Prod.fst Prod.snd (rate A) (liveDraw hA) (sampleList (liveDraw hA)) where
  one := rate_one hA
  zero g := by simp only [sampleList,expectedValue_pure]
  succ n g := by simp only [sampleList,expectedValue_bind,expectedValue_pure]
  draw F := by
    rw [liveDraw,expectedValue_map,expectedValue_def,tsum_fintype]
    simp only [probOutput_uniformSample,Allowed,Fintype.card_prod,Fintype.card_coe,
      Nat.cast_mul,Fintype.sum_prod_type,includeRank,rate,ite_mul,zero_mul,
      Finset.sum_ite_mem,Finset.univ_inter]
    rw [Finset.sum_subtype A (p := fun i => i ∈ A) (fun i => Iff.rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum,ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)),mul_assoc,mC]

theorem rank_mean (q : ℕ) (φ : List (Fin routes) → ENNReal) :
    mL q φ = expectedValue (draws q) (fun a => φ (List.ofFn a)) := by
  induction q generalizing φ with
  | zero =>
    rw [mL,draws,expectedValue_def,tsum_fintype]
    simp only [probOutput_uniformSample,List.ofFn_zero,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← mul_assoc]
    rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),one_mul]
  | succ q ih =>
    let e := Fin.consEquiv (n := q) (fun _ => Fin routes)
    rw [mL,mC,draws,expectedValue_def,← e.tsum_eq,tsum_fintype,Fintype.sum_prod_type]
    simp only [probOutput_uniformSample,Donors]
    rw [Fintype.card_congr e.symm,Fintype.card_prod,Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih,draws,expectedValue_def,tsum_fintype,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [probOutput_uniformSample,List.ofFn_succ,e,Fin.consEquiv,
      Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,mul_assoc]

def decodedLive (A : Finset Pos) (t : Pos → Carry) (P : Digest → Prop) (x : Answer) : Prop :=
  ∃ d, decodeHMsgTarget t x = some d ∧ d.1 ∈ A ∧ P d

theorem live_card (t : Pos → Carry) (P : Digest → Prop)
    [DecidablePred (decodedLive A t P)] [DecidablePred (fun x : Allowed A => P (includeRank x))] :
    (Finset.univ.filter (decodedLive A t P)).card =
      (Finset.univ.filter (fun x : Allowed A => P (includeRank x))).card * copies := by
  classical
  let s := (Finset.univ.filter (fun x : Allowed A => P (includeRank x))) ×ˢ
    (Finset.univ : Finset (Fin copies))
  have hc : s.card = _ := Finset.card_product _ _
  rw [Finset.card_univ,Fintype.card_fin] at hc
  refine Eq.trans (Eq.symm ?_) hc
  apply Finset.card_bij (fun u _ => targetAnswer t (includeRank u.1,u.2))
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,includeRank u.1,
      (target_spec _ _ _).mpr ⟨u.2,rfl⟩,u.1.1.property,
      (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2⟩
  · intro u _ v _ e
    have he := Prod.mk.inj ((target_bijection t).1 _ _ e)
    have hd := Prod.mk.inj he.1
    exact Prod.ext (Prod.ext (Subtype.ext hd.1) hd.2) he.2
  · intro x hx
    obtain ⟨d,hh,ha,hp⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨k,hk⟩ := (target_spec _ _ _).mp hh
    exact ⟨((⟨d.1,ha⟩,d.2),k),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,Finset.mem_univ _⟩,hk⟩

theorem live_probability (hA : A.Nonempty) (t : Pos → Carry) (P : Digest → Prop) :
    Pr[decodedLive A t P | $ᵗ Answer] =
      Pr[decodedLive A t (fun _ => True) | $ᵗ Answer] * Pr[P | liveDraw hA] := by
  classical
  let _ : Nonempty ↥A := hA.to_subtype
  have hn : (Fintype.card (Allowed A) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [liveDraw,probEvent_map,probEvent_uniformSample,probEvent_uniformSample,probEvent_uniformSample,
    live_card,live_card,Finset.filter_true,Finset.card_univ,Nat.cast_mul,Nat.cast_mul,
    mul_div_assoc,mul_div_assoc,mul_comm (Fintype.card (Allowed A) : ENNReal),mul_assoc,
    ENNReal.mul_div_cancel hn (ENNReal.natCast_ne_top _),mul_comm]
  rfl

def load (sd : List Digest) (p : Pos) := (at1 Prod.fst Prod.snd p sd).length

noncomputable def loadMass (A : Finset Pos) (p : Pos) (n q : ℕ) : ENNReal :=
  (n.choose q : ENNReal) * rate A p ^ q * oth (rate A) p ^ (n-q)

def atSet (p : Pos) (l : List (Fin routes)) : Set Route :=
  {r | ∃ a ∈ l, Route.ofRank p a = r}

theorem atSet_history (p : Pos) (sd : List Digest) :
    atSet p (at1 Prod.fst Prod.snd p sd) = histAt sd p := by
  ext r
  simp only [atSet,at1,histAt,Set.mem_ofPred_eq,List.mem_filterMap,
    Option.ite_none_right_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨a,⟨⟨p',a'⟩,h,rfl,rfl⟩,e⟩
    exact ⟨_,h,e⟩
  · rintro ⟨a,h,e⟩
    exact ⟨a,⟨(p,a),h,rfl,rfl⟩,e⟩

theorem atSet_ranks {q : ℕ} (p : Pos) (a : Donors q) :
    atSet p (List.ofFn a) = sampleSet p a := by
  ext r
  simp [atSet,List.mem_ofFn,sampleSet]

/-- Exact disintegration by the number of visits to one position in the
detached signing tape. This applies to an arbitrary function of the set
of disclosed routes, including a joint test on two challenge paths. -/
theorem tape_load (hA : A.Nonempty) (p : Pos) (n q : ℕ) (F : Set Route → ENNReal) :
    expectedValue (sampleList (liveDraw hA) n) (fun sd =>
      if load sd p = q then F (histAt sd p) else 0) =
      loadMass A p n q * expectedValue (draws q) (fun a => F (sampleSet p a)) := by
  have e := (tape_law hA).eq_load p n q (fun l => F (atSet p l))
  rw [rank_mean] at e
  simp only [atSet_ranks,atSet_history] at e
  exact e

theorem tape_event (hA : A.Nonempty) (p : Pos) (n q : ℕ) (P : Set Route → Prop) :
    Pr[fun sd => load sd p = q ∧ P (histAt sd p) | sampleList (liveDraw hA) n] =
      loadMass A p n q * Pr[fun a => P (sampleSet p a) | draws q] := by
  classical
  have h := tape_load hA p n q (fun S => if P S then 1 else 0)
  rw [← expectedValue_ite_one,← expectedValue_ite_one]
  simp only [ite_and]
  exact h

theorem tape_cascade (hA : A.Nonempty) (p : Pos) (n q l v : ℕ)
    (hq : 1 ≤ q) (hQ : q ≤ 80) (hl : l < 39) (hv : v < RING_M) :
    Pr[fun sd => load sd p = q ∧ extra (histAt sd p) (10+l) v | sampleList (liveDraw hA) n] ≤
      loadMass A p n q * qE (vC (GateC.Q.mul (GateC.cascade q) (P1Q RING_M GateC.Q.one q l))) := by
  rw [tape_event hA p n q (fun S => extra S (10+l) v)]
  have e := cascade_all p q l v hq hQ hl hv
  simp only [sample_history] at e
  exact mul_le_mul' le_rfl e

open Bgs4.Ext2899.EarlyTail
open S2795.Cost (r97Cost r97Cost_le_r97 detFMHyp_r97)
abbrev Counter := ZMod (2^97)

def startCounter (a : Answer) : Counter :=
  ((Contest.low (2^SALT_BITS) a.toNat).val : Counter)

def counterNonce (x : Counter) : Nonce := splitSalt ⟨x.val,x.val_lt⟩

theorem counter_number (x : Counter) : nonceNum (counterNonce x) = x.val :=
  nonce_split _

theorem counter_search (a : Answer) (i : Trial) :
    counterNonce (startCounter a + i.val) =
      trialNonce (Contest.low (2^SALT_BITS) a.toNat) i := by
  apply nonce_inj
  rw [counter_number,trial_number,startCounter,← Nat.cast_add,ZMod.val_natCast]
  rfl

theorem start_uniform (r : Counter) :
    Pr[= r | startCounter <$> ($ᵗ Answer : ProbComp Answer)] = ((2 : ENNReal)^97)⁻¹ := by
  rw [probOutput_map]
  let s : Salt := ⟨r.val,r.val_lt⟩
  rw [← Contest.Scan.salt_probability s]
  have e : (fun a => startCounter a = r) =
      (fun a : Answer => Contest.low (2^SALT_BITS) a.toNat = s) := by
    funext a
    apply propext
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [startCounter,ZMod.val_natCast,Nat.mod_eq_of_lt
        (show (Contest.low (2^SALT_BITS) a.toNat).val < 2^97 from Fin.isLt _)] at hv
      exact Fin.ext hv
    · intro h
      rw [startCounter,h]
      exact ZMod.natCast_zmod_val r
  rw [e]

/-- Detached HMsg parameters at a fixed target table and live set.
The separate cost for non-message queries is supplied by the caller. -/
noncomputable def det (hA : A.Nonempty) (t : Pos → Carry) (other : ProbComp Bool) :
    Prm Counter Digest := by
  classical
  exact { line := fun r i => r + i
          T := 2^CAP_POW
          r0Dist := startCounter <$> ($ᵗ Answer : ProbComp Answer)
          acc := (fun a => decide (decodedLive A t (fun _ => True) a)) <$>
            ($ᵗ Answer : ProbComp Answer)
          dist := liveDraw hA
          oth := other }

variable (hA : A.Nonempty) (t : Pos → Carry) (other : ProbComp Bool)

theorem det_line (a : Answer) (i : Trial) :
    counterNonce ((det hA t other).line (startCounter a) i.val) =
      trialNonce (Contest.low (2^SALT_BITS) a.toNat) i := counter_search a i

theorem det_accept :
    (det hA t other).accProb = Pr[decodedLive A t (fun _ => True) | $ᵗ Answer] := by
  classical
  simp only [Prm.accProb,det,probOutput_map,decide_eq_true_eq]

theorem det_mass :
    (det hA t other).accProb =
      ((A.card * routes * copies : ℕ) : ENNReal) / ((2^256 : ℕ) : ENNReal) := by
  classical
  rw [det_accept,probEvent_uniformSample,live_card,Finset.filter_true,
    Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_bitVec]

/-- No separate firewall term. All recursive disclosures are included
in the same event as direct coverage under the real decoder. -/
theorem det_Ycov (sd : List Digest) :
    Ycov (det hA t other) covL sd = Pr[decodedLive A t (covL sd) | $ᵗ Answer] := by
  rw [live_probability hA,← det_accept hA t other,probEvent_eq_ev_ind]
  unfold Ycov Prm.accProb
  rw [expectedValue_def,tsum_fintype,Fintype.sum_bool]
  simp only [if_true,Bool.false_eq_true,if_false,mul_zero,add_zero]
  rfl

/-- The load parameter in the integer Poisson tables uses precisely
the early cap for this 97-bit game. -/
theorem det_length : ShrincsGolf.LIFETIME + S2795.EARLY_CAP = GateC.Renewal.lamM_num := by decide

noncomputable def hitRate := (2 - (det hA t other).accProb) / (2 : ENNReal)^97

theorem det_early (adv : Adv Counter Message Digest) (queries lifetime : ℕ)
    (hc : queries ≤ 2^127) :
    DetFMHyp (det hA t other) adv queries lifetime (hitRate hA t other) ∧
      hitRate hA t other ≠ ⊤ ∧ hitRate hA t other ≤ ((2 : ENNReal)^96)⁻¹ ∧
      (queries : ENNReal) * hitRate hA t other ≤ 2^31 :=
  detFMHyp_r97 (det hA t other) (fun _ _ => rfl) start_uniform adv queries lifetime hc

/-- Reduction to the two remaining coverage moments at the exact tape
length. The obligations quantify only over independent digest samples. -/
theorem det_cost (adv : Adv Counter Message Digest) (queries : ℕ)
    (hc : queries ≤ 2^127) (cc B m₂ θ : ENNReal) (hθ : θ ≠ 0) (hT : θ ≠ ⊤)
    (hm : expectedValue (sampleList (liveDraw hA) GateC.Renewal.lamM_num)
      (fun sd => max cc (Pr[decodedLive A t (covL sd) | $ᵗ Answer])) ≤ B)
    (hs : expectedValue (sampleList (liveDraw hA) GateC.Renewal.lamM_num)
      (fun sd => Pr[covL sd | liveDraw hA] ^ 2) ≤ m₂) :
    r97Cost (det hA t other) covL cc adv queries ShrincsGolf.LIFETIME ≤
      (queries : ENNReal) * B + ENNReal.ofReal (Real.exp (-255)) +
      (θ * ((queries : ENNReal) * hitRate hA t other +
        ((queries : ENNReal) * hitRate hA t other)^2) + θ⁻¹ * m₂) := by
  obtain ⟨hf,hq,_,hd⟩ := det_early hA t other adv queries ShrincsGolf.LIFETIME hc
  refine r97Cost_le_r97 _ _ covL_mono _ _ _ ?_ hf hq hd ?_ θ hθ hT
  · unfold MaxFormHyp
    simp only [det_Ycov,det_length]
    exact hm
  · unfold Cov2Hyp cov
    simp only [probEvent_eq_ev_ind] at hs
    exact hs

noncomputable def point (p : Pos) (S : Set Route) : ENNReal :=
  Pr[fun r => covered S (Route.ofRank p r) | draws1]

theorem coverage_live (sd : List Digest) :
    Pr[covL sd | liveDraw hA] =
      ∑ p, rate A p * point p (histAt sd p) := by
  rw [probEvent_eq_ev_ind]
  have h := (tape_law hA).draw (fun p a => ind (covL sd (p,a)))
  simp only [Prod.mk.eta] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [point,probEvent_eq_ev_ind,draws1,expectedValue_def,tsum_fintype,mC,Finset.mul_sum]
  simp only [probOutput_uniformSample]
  rfl

include hA in
theorem coverage_decoded (sd : List Digest) :
    Pr[decodedLive A t (covL sd) | $ᵗ Answer] =
      ((A.card * routes * copies : ℕ) : ENNReal) / ((2^256 : ℕ) : ENNReal) *
        ∑ p, rate A p * point p (histAt sd p) := by
  rw [live_probability hA,← det_accept hA t (pure false),det_mass,coverage_live]

theorem point_mass (sd : List Digest) (p : Pos) :
    point p (histAt sd p) = ((∑ a : PathID, pathMass sd p a : ℕ) : ENNReal) / (routes : ENNReal) :=
  coverage_probability sd p

theorem point_pair (sd : List Digest) (p : Pos) :
    point p (histAt sd p) ^ 2 =
      Pr[fun xy => covL sd (p,xy.1) ∧ covL sd (p,xy.2) |
        ($ᵗ (Fin routes × Fin routes) : ProbComp (Fin routes × Fin routes))] := by
  rw [point_mass,pair_probability,div_eq_mul_inv,mul_pow,← Finset.sum_mul_sum,Nat.cast_mul,
    div_eq_mul_inv,ENNReal.inv_pow,sq]

open GateC.Renewal (lamM_num pwM_ub pwW_ub lamM_den lamW_den activeCaps expNegW_ub expNegM_ub
  poolSize expTop massTable expoArg lowerSeries factNat tier_arithmetic numerator80 over80
  priceTotal champ_poisson_weights_certified)
open S2795.Cen (binom_le expsum_le)
set_option maxHeartbeats 750000

theorem factorial_spec (n : ℕ) : factNat n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factNat,ih,Nat.factorial_succ]

theorem tier_exp (b : Bool) :
    Real.exp (-(((lamM_num-80 : ℕ) : ℝ) * (1 / (poolSize b : ℝ)))) ≤
      (expTop b : ℝ) / 2^180 := by
  have hn := (tier_arithmetic b).1
  have hh := (tier_arithmetic b).2.2.1
  have hx : lowerSeries (expoArg b) = S2795.Sheet.expsum (expoArg b) := by
    simp only [lowerSeries,S2795.Sheet.expsum,factorial_spec]
  rw [factorial_spec,hx] at hh
  have ha : (expoArg b : ℝ) / 2^80 ≤ ((lamM_num-80 : ℕ) : ℝ) * (1 / (poolSize b : ℝ)) := by
    have h : (expoArg b : ℝ) * (poolSize b : ℝ) ≤ ((lamM_num-80 : ℕ) : ℝ) * 2^80 := by
      exact_mod_cast Nat.div_mul_le_self ((lamM_num-80)*2^80) (poolSize b)
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact h
  have hb := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_mul, Nat.cast_mul (expTop b),Nat.cast_pow,Nat.cast_ofNat] at hb
  have hc := expsum_le (expoArg b)
  have hf : 0 < ((Nat.factorial 89 * 2^(80*89) : ℕ) : ℝ) := by
    rw [Nat.cast_pos]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.two_pow_pos _)
  let F := ((Nat.factorial 89 * 2^(80*89) : ℕ) : ℝ)
  have hd : (2 : ℝ)^180 ≤ (expTop b : ℝ) * Real.exp ((expoArg b : ℝ) / 2^80) := by
    have h := hb.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    rw [mul_comm F,← mul_assoc] at h
    exact le_of_mul_le_mul_right h hf
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) (Nat.cast_nonneg _))

theorem tier_weight (b : Bool) (i : ℕ) (hi : i < 80) :
    expTop b * lamM_num^(i+1) ≤
      (massTable b).getD i 0 * ((i+1).factorial * poolSize b^(i+1)) := by
  have h := List.all_eq_true.mp champ_poisson_weights_certified i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← factorial_spec]
  cases b
  · exact h.1.1
  · exact h.2

theorem tier_binomial (b : Bool) (i : ℕ) (hi : i < 80) :
    (lamM_num.choose (i+1) : ℝ) * (1 / (poolSize b : ℝ))^(i+1) *
      (1 - 1 / (poolSize b : ℝ))^(lamM_num-(i+1)) ≤
      ((massTable b).getD i 0 : ℝ) / 2^180 := by
  have hn := (tier_arithmetic b).1
  have hu : (1 : ℝ) / (poolSize b : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hn
  refine (binom_le (by positivity) hu (show i+1 ≤ 80 from hi)
    (by decide : 80 ≤ lamM_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tier_exp b)
    (by positivity : 0 ≤ (1 / (poolSize b : ℝ))^(i+1)))
    (by positivity : 0 ≤ (lamM_num : ℝ)^(i+1) / ((i+1).factorial : ℝ))).trans ?_
  have hh := (Nat.cast_le (α := ℝ)).mpr (tier_weight b i hi)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hh
  rw [div_pow,one_pow,div_mul_div_comm,div_mul_div_comm,one_mul,
    mul_comm ((lamM_num : ℝ)^(i+1)),← mul_assoc _ _ ((2 : ℝ)^180),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

noncomputable def tierFrac (a d : ℕ) := (a : ENNReal) / (d : ENNReal)

theorem frac_real {d : ℕ} (a : ℕ) (hd : 0 < d) :
    ENNReal.ofReal ((a : ℝ) / (d : ℝ)) = tierFrac a d := by
  rw [tierFrac,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

theorem live_mass_eq (p : Pos) (hp : p ∈ A) (n q : ℕ) :
    loadMass A p n q = ENNReal.ofReal
      ((n.choose q : ℝ) * (1 / (A.card : ℝ))^q * (1 - 1 / (A.card : ℝ))^(n-q)) := by
  have hn : 1 ≤ A.card := Finset.card_pos.mpr ⟨p,hp⟩
  have hk : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hn
  have hu : (1 : ℝ) / (A.card : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hk,one_mul,← Nat.cast_one (R := ℝ)]
    exact Nat.cast_le.mpr hn
  have hz : 0 ≤ 1 / (A.card : ℝ) := div_nonneg zero_le_one hk.le
  have hr : rate A p = ENNReal.ofReal (1 / (A.card : ℝ)) := by
    rw [rate,if_pos hp,ENNReal.ofReal_div_of_pos hk,
      ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]
  have ho : oth (rate A) p = ENNReal.ofReal (1 - 1 / (A.card : ℝ)) := by
    apply (ENNReal.add_right_inj (by rw [hr]; exact ENNReal.ofReal_ne_top : rate A p ≠ ⊤)).mp
    rw [(tape_law (A := A) ⟨p,hp⟩).add_oth,hr,
      ← ENNReal.ofReal_add hz (sub_nonneg.mpr hu),add_sub_cancel,ENNReal.ofReal_one]
  rw [loadMass,hr,ho,← ENNReal.ofReal_pow hz,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr hu),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz _))]

theorem live_mass_0 (p : Pos) (hp : p ∈ A) (n : ℕ) :
    loadMass A p n 0 ≤ 1 := by
  rw [loadMass,Nat.choose_zero_right,pow_zero,Nat.cast_one,one_mul,one_mul]
  exact pow_le_one₀ zero_le ((tape_law (A := A) ⟨p,hp⟩).oth_le p)

theorem tier_mass (b : Bool) (p : Pos) (hp : p ∈ A) (hc : A.card = poolSize b)
    (i : ℕ) (hi : i < 80) :
    loadMass A p lamM_num (i+1) ≤ tierFrac ((massTable b).getD i 0) (2^180) := by
  rw [live_mass_eq p hp,hc,← frac_real _ (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (tier_binomial b i hi)

theorem tier_tail (b : Bool) (ha : A.Nonempty) (hc : poolSize b ≤ A.card) (p : Pos) :
    expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => if 81 ≤ load sd p then 1 else 0) ≤
      tierFrac (GateC.Renewal.over80 b) (2^180 * 10^42) := by
  have hn := (tier_arithmetic b).1
  refine ((tape_law ha).ge_load p lamM_num 81).trans ?_
  have hr : rate A p ≤ ENNReal.ofReal (1 / (poolSize b : ℝ)) := by
    rw [rate,ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]
    split
    · exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hc)
    · exact zero_le
  refine (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hr _)).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← frac_real _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (Nat.choose_le_pow_div 81 lamM_num) (by positivity)).trans ?_)
  have h := (tier_arithmetic b).2.2.2.1
  rw [factorial_spec] at h
  rw [div_pow,one_pow,div_mul_div_comm,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem move_mass {a b c d x y : ENNReal} (hab : a + b = 1) (hcd : c + d = 1)
    (hac : a ≤ c) (hy : y ≤ x) : a*x + b*y ≤ c*x + d*y := by
  have hn : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hab.le)
  have hb : b = (c-a) + d := by
    apply (ENNReal.add_right_inj hn).mp
    rw [hab,← add_assoc,add_tsub_cancel_of_le hac,hcd]
  rw [hb,add_mul,← add_assoc]
  calc a*x + (c-a)*y + d*y ≤ a*x + (c-a)*x + d*y :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hy)) le_rfl
       _ = _ := by rw [← add_mul,add_tsub_cancel_of_le hac]

/-- Larger usable pools decrease the expectation of every increasing
function of the ranks seen at p. Compare whole tapes before truncation,
since single binomial masses need not decrease. -/
theorem thin_mono {B : Finset Pos} (ha : A.Nonempty) (hb : B.Nonempty) (p : Pos)
    (hr : rate A p ≤ rate B p) (n : ℕ)
    (f : List (Fin routes) → ENNReal)
    (hf : ∀ l k, (∀ x ∈ l, x ∈ k) → f l ≤ f k) :
    expectedValue (sampleList (liveDraw ha) n) (fun sd => f (at1 Prod.fst Prod.snd p sd)) ≤
    expectedValue (sampleList (liveDraw hb) n) (fun sd => f (at1 Prod.fst Prod.snd p sd)) := by
  induction n generalizing f with
  | zero => rw [(tape_law ha).zero,(tape_law hb).zero]
  | succ n ih =>
    rw [(tape_law ha).step p f n,(tape_law hb).step p f n]
    refine (add_le_add (mul_le_mul' le_rfl (S2795.Cen.mC_mono ?_))
      (mul_le_mul' le_rfl (ih f hf))).trans
      (move_mass ((tape_law ha).add_oth p) ((tape_law hb).add_oth p) hr ?_)
    · intro x
      refine ih (fun l => f (x :: l)) fun l k h => hf _ _ ?_
      intro y hy
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (h y))
    · rw [← S2795.Cen.mC_const (Body := Fin routes) (expectedValue _ _)]
      exact S2795.Cen.mC_mono fun x => expectedValue_mono _ fun sd =>
        hf _ _ (fun y hy => List.mem_cons_of_mem _ hy)

theorem thin_threshold (b : Bool) (ha : A.Nonempty) (p : Pos)
    (hc : poolSize b ≤ A.card) (n : ℕ) (f : Set Route → ENNReal) (hf : Monotone f) :
    ∃ B : Finset Pos, ∃ hp : p ∈ B, B.card = poolSize b ∧
      expectedValue (sampleList (liveDraw ha) n) (fun sd => f (histAt sd p)) ≤
      expectedValue (sampleList (liveDraw (A := B) ⟨p,hp⟩) n) (fun sd => f (histAt sd p)) := by
  have hm := (tier_arithmetic b).1
  have hn : poolSize b ≤ (Finset.univ : Finset Pos).card := by
    rw [Finset.card_univ,Fintype.card_fin,digest_mass.1]
    exact (tier_arithmetic b).2.1
  obtain ⟨B,hp,_,he⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({p} : Finset Pos)) (by rw [Finset.card_singleton]; exact hm : ({p} : Finset Pos).card ≤ poolSize b) hn
  have hbp := hp (Finset.mem_singleton_self p)
  have hr : rate A p ≤ rate B p := by
    rw [rate,rate,if_pos hbp,he]
    split
    · exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hc)
    · exact zero_le
  refine ⟨B,hbp,he,?_⟩
  simp only [← atSet_history]
  refine thin_mono ha ⟨p,hbp⟩ p hr n (fun l => f (atSet p l)) fun l k h => hf ?_
  rintro r ⟨x,hx,rfl⟩
  exact ⟨x,h x hx,rfl⟩

noncomputable def rowWeight (b : Bool) (i : ℕ) :=
  tierFrac ((massTable b).getD i 0) (2^180)

theorem tape_price (b : Bool) (p : Pos) (hp : p ∈ A) (hc : A.card = poolSize b)
    (f : Set Route → ENNReal) (hf : f ∅ = 0) (hu : ∀ S, f S ≤ 1) :
    expectedValue (sampleList (liveDraw (A := A) ⟨p,hp⟩) lamM_num) (fun sd => f (histAt sd p)) ≤
      (∑ i ∈ Finset.range 80, rowWeight b i *
        expectedValue (draws (i+1)) (fun a => f (sampleSet p a))) +
      tierFrac (over80 b) (2^180 * 10^42) := by
  let g := fun i (sd : List Digest) => if load sd p = i+1 then f (histAt sd p) else 0
  have cover (sd : List Digest) :
      f (histAt sd p) ≤ (∑ i ∈ Finset.range 80, g i sd) + if 81 ≤ load sd p then 1 else 0 := by
    split
    · exact (hu _).trans le_add_self
    rename_i hn
    by_cases hk : load sd p = 0
    · have he : histAt sd p = ∅ := by
        rw [← atSet_history,List.length_eq_zero_iff.mp (show (at1 Prod.fst Prod.snd p sd).length = 0 from hk)]
        ext
        simp [atSet]
      rw [he,hf]
      exact zero_le
    rw [add_zero]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => g i sd) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (show load sd p - 1 < 80 by omega)))
    dsimp [g]
    rw [if_pos (by omega)]
  refine (expectedValue_mono _ cover).trans ?_
  rw [expectedValue_add,S2795.Cen.ev_sum]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (tier_tail b (A := A) ⟨p,hp⟩ hc.ge p)
  unfold g
  rw [tape_load (A := A) ⟨p,hp⟩ p lamM_num (i+1) f]
  exact mul_le_mul' (tier_mass b p hp hc i (Finset.mem_range.mp hi)) le_rfl

theorem increasing_price (b : Bool) (ha : A.Nonempty) (p : Pos) (hc : poolSize b ≤ A.card)
    (f : Set Route → ENNReal) (hf : f ∅ = 0) (hu : ∀ S, f S ≤ 1) (hm : Monotone f) :
    expectedValue (sampleList (liveDraw ha) lamM_num) (fun sd => f (histAt sd p)) ≤
      (∑ i ∈ Finset.range 80, rowWeight b i *
        expectedValue (draws (i+1)) (fun a => f (sampleSet p a))) +
      tierFrac (over80 b) (2^180 * 10^42) := by
  obtain ⟨B,hp,he,h⟩ := thin_threshold b ha p hc lamM_num f hm
  exact h.trans (tape_price b p hp he f hf hu)

noncomputable def rowCap (i : ℕ) := tierFrac (activeCaps.getD i 0) (10^42)

theorem frac_mult (a b d e : ℕ) :
    tierFrac a d * tierFrac b e = tierFrac (a*b) (d*e) := by
  simp only [tierFrac,Nat.cast_mul,div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ac_rfl

theorem frac_order {a b d e : ℕ} (hd : 0 < d) (he : 0 < e) (h : a*e ≤ b*d) :
    tierFrac a d ≤ tierFrac b e := by
  have h₁ : (d : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h₂ : (e : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  rw [tierFrac,tierFrac,ENNReal.div_le_iff h₁ (ENNReal.natCast_ne_top _),
    div_eq_mul_inv, mul_right_comm,← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h₂) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

theorem price_arithmetic (b : Bool) :
    (∑ i ∈ Finset.range 80, rowWeight b i * rowCap i) +
      tierFrac (over80 b) (2^180*10^42) ≤ tierFrac (priceTotal b) (2^127*10^6) := by
  have hg (g : ℕ → ℕ) (n : ℕ) :
      (List.range n).foldl (fun a i => a + g i) 0 = ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]; rfl
  refine le_trans (le_of_eq ?_) (frac_order (by positivity) (by positivity)
    (tier_arithmetic b).2.2.2.2)
  simp only [rowWeight,rowCap,frac_mult]
  rw [numerator80,hg]
  simp only [tierFrac,Nat.cast_add,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul,add_mul]

def RowMean (p : Pos) (i : ℕ) : Prop :=
  expectedValue (draws (i+1)) (fun a => point p (sampleSet p a)) ≤ rowCap i

theorem row_one (p : Pos) : RowMean p 0 := by
  have h (a : Donors 1) : point p (sampleSet p a) = 1 / (routes : ENNReal) := by
    rw [← sample_history]
    simp only [List.ofFn_succ,List.ofFn_zero]
    exact one_probability p (a 0)
  unfold RowMean
  simp only [h,S2795.Cen.ev_const]
  have he : tierFrac 1 routes ≤ rowCap 0 :=
    frac_order (by decide) (by decide) (by decide +kernel)
  simpa only [tierFrac,Nat.cast_one] using he

theorem point_null (p : Pos) : point p ∅ = 0 := by
  have he : (fun r => covered (∅ : Set Route) (Route.ofRank p r)) = (fun _ => False) := by
    ext r
    simp [covered]
  rw [point,he]
  simp

theorem point_mono (p : Pos) : Monotone (point p) :=
  fun _ _ h => probEvent_mono fun _ _ => covered_mono h

/-- Reduce the expected coverage at any usable pool size to row
inequalities at q = 2..80. The q = 1 term and the full tail are paid here. -/
theorem point_price (b : Bool) (ha : A.Nonempty) (p : Pos) (hc : poolSize b ≤ A.card)
    (hr : ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    expectedValue (sampleList (liveDraw ha) lamM_num) (fun sd => point p (histAt sd p)) ≤
      tierFrac (priceTotal b) (2^127*10^6) := by
  refine (increasing_price b ha p hc (point p) (point_null p) (fun _ => probEvent_le_one)
    (point_mono p)).trans ?_
  refine le_trans (add_le_add (Finset.sum_le_sum fun i hi => mul_le_mul' le_rfl ?_) le_rfl)
    (price_arithmetic b)
  cases i with
  | zero => exact row_one p
  | succ i => exact hr _ (Nat.succ_pos _) (Finset.mem_range.mp hi)

theorem mean_price (b : Bool) (ha : A.Nonempty) (hc : poolSize b ≤ A.card)
    (hr : ∀ p ∈ A, ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    expectedValue (sampleList (liveDraw ha) lamM_num) (fun sd => Pr[covL sd | liveDraw ha]) ≤
      tierFrac (priceTotal b) (2^127*10^6) := by
  simp only [coverage_live ha]
  rw [S2795.Cen.ev_sum]
  conv_rhs => rw [← one_mul (tierFrac _ _),← rate_one ha,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [S2795.Cen.ev_mul]
  by_cases hp : p ∈ A
  · exact mul_le_mul' le_rfl (point_price b ha p hc (hr p hp))
  · simp [rate,hp]

open GateC.Renewal (square_arithmetic squareNumerator)

theorem terminal_share (p : Pos) (u : ℕ) :
    Pr[fun a => (Route.ofRank p a).index 49 = u | draws1] ≤ tierFrac 1 2200 := by
  refine (position_bound p 39 u (by decide)).trans ?_
  have h := frac_order (a := (2^50+RING_M-1)/RING_M) (b := 1)
    (d := 2^50) (e := 2200) (by decide) (by decide) (by decide)
  rw [tierFrac,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

/-- Every covered target must reach one of the donors' private
terminals. This necessary condition holds at every combination depth. -/
theorem terminal_cap (p : Pos) {q : ℕ} (a : Donors q) :
    point p (sampleSet p a) ≤ tierFrac q 2200 := by
  let P := fun i x => (Route.ofRank p x).index 49 = (Route.ofRank p (a i)).index 49
  have h (s : Finset (Fin q)) :
      Pr[fun x => ∃ i ∈ s, P i x | draws1] ≤ s.card * tierFrac 1 2200 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.exists_mem_insert,Finset.card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm _ (tierFrac 1 2200)]
      exact (probEvent_or_le draws1 _ _).trans (add_le_add (terminal_share p _) ih)
  have hh := h Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,tierFrac,Nat.cast_one,← mul_div_assoc,mul_one] at hh
  refine le_trans ?_ hh
  refine probEvent_mono fun x _ hc => ?_
  obtain ⟨r,⟨i,rfl⟩,e,_⟩ := hc.2
  exact ⟨i,Finset.mem_univ _,e.symm⟩

theorem row_square (p : Pos) (i : ℕ) (h : RowMean p i) :
    expectedValue (draws (i+1)) (fun a => point p (sampleSet p a) ^ 2) ≤
      tierFrac (i+1) 2200 * rowCap i := by
  refine (expectedValue_mono _ (h := fun a => tierFrac (i+1) 2200 * point p (sampleSet p a))
    (fun a => ?_)).trans ?_
  · rw [sq]
    exact mul_le_mul' (terminal_cap _ _) le_rfl
  · rw [S2795.Cen.ev_mul]
    exact mul_le_mul' le_rfl h

noncomputable def inflate : ENNReal := ENNReal.ofReal (1 + 1 / 10^11)

theorem inflate_ge : 1 ≤ inflate := by
  unfold inflate
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem inflate_other (ha : A.Nonempty) (hc : 100000000001 ≤ A.card) (p : Pos) :
    1 ≤ inflate * oth (rate A) p := by
  have h := (tape_law ha).add_oth p
  by_cases hp : p ∈ A
  · have hr : rate A p = ENNReal.ofReal (1 / (A.card : ℝ)) := by
      rw [rate,if_pos hp,ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]
    have hn : (100000000001 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hc
    have hu : 1 / (A.card : ℝ) ≤ 1 / 100000000001 :=
      one_div_le_one_div_of_le (by norm_num) hn
    have ho : oth (rate A) p = ENNReal.ofReal (1 - 1 / (A.card : ℝ)) := by
      apply (ENNReal.add_right_inj (by rw [hr]; exact ENNReal.ofReal_ne_top : rate A p ≠ ⊤)).mp
      rw [h,hr,← ENNReal.ofReal_add (by positivity) (by linarith),add_sub_cancel,ENNReal.ofReal_one]
    rw [ho,inflate,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [rate,if_neg hp,zero_add] at h
    rw [h,mul_one]
    exact inflate_ge

theorem inflate_pow : inflate^(2*lamM_num) ≤ (3 : ENNReal)^23 := by
  have h (n : ℕ) (hn : n ≤ 23*10^11) : (1 + 1 / 10^11 : ℝ)^n ≤ (3 : ℝ)^23 := by
    calc
      _ ≤ Real.exp (1/10^11)^n :=
        pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = Real.exp ((n : ℝ) * (1/10^11)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp ((23 : ℕ) * (1 : ℝ)) := by
        have hh : (n : ℝ) ≤ 23*10^11 := by exact_mod_cast hn
        exact Real.exp_le_exp.mpr (by norm_num; linarith)
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  unfold inflate
  have he := ENNReal.ofReal_le_ofReal (h (2*lamM_num) (by decide))
  rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat] at he

theorem row_sum_square (b : Bool) :
    (∑ i ∈ Finset.range 80, rowWeight b i * (tierFrac (i+1) 2200 * rowCap i)) +
      tierFrac (over80 b) (2^180*10^42) ≤ tierFrac (31 * poolSize b) (10^48) := by
  have hg (g : ℕ → ℕ) (n : ℕ) :
      (List.range n).foldl (fun a i => a + g i) 0 = ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]; rfl
  have ht : tierFrac (over80 b) (2^180*10^42) ≤
      tierFrac (2200 * over80 b) (2^180*(2200*10^42)) :=
    frac_order (by positivity) (by positivity) (le_of_eq (by ac_rfl))
  refine le_trans (add_le_add le_rfl ht) ?_
  refine le_trans (le_of_eq ?_) (frac_order (by positivity) (by positivity)
    (square_arithmetic b).2.1)
  simp only [rowWeight,rowCap,frac_mult]
  rw [squareNumerator,hg]
  simp only [tierFrac,Nat.cast_add,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul,add_mul]

theorem point_square (b : Bool) (ha : A.Nonempty) (p : Pos) (hc : poolSize b ≤ A.card)
    (hr : ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => point p (histAt sd p) ^ 2) ≤ tierFrac (31 * poolSize b) (10^48) := by
  refine (increasing_price b ha p hc (fun S => point p S ^ 2) (by rw [point_null]; simp)
    (fun _ => pow_le_one₀ zero_le probEvent_le_one)
    (fun _ _ h => pow_le_pow_left₀ zero_le (point_mono p h) 2)).trans ?_
  refine le_trans (add_le_add (Finset.sum_le_sum fun i hi => mul_le_mul' le_rfl
    (row_square p i ?_)) le_rfl) (row_sum_square b)
  cases i with
  | zero => exact row_one p
  | succ i => exact hr _ (Nat.succ_pos _) (Finset.mem_range.mp hi)

theorem diag_square (b : Bool) (ha : A.Nonempty) (hc : poolSize b ≤ A.card)
    (hr : ∀ p ∈ A, ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    (∑ p, rate A p ^ 2 * expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => point p (histAt sd p) ^ 2)) ≤ tierFrac 31 (10^48) := by
  conv_rhs => rw [← one_mul (tierFrac _ _),← rate_one ha,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p ∈ A
  · rw [sq,mul_assoc]
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (point_square b ha p hc (hr p hp))).trans ?_)
    have he : rate A p = tierFrac 1 A.card := by
      rw [rate,if_pos hp,tierFrac,Nat.cast_one,one_div]
    rw [he,frac_mult]
    refine frac_order (Nat.mul_pos (Finset.card_pos.mpr ha) (by positivity)) (by positivity) ?_
    rw [one_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
  · simp [rate,hp]

/-- Apply the two-position tape law at its full length. No contribution
from a rare, unusually long local list is dropped. -/
theorem tape_second (ha : A.Nonempty) (hc : 100000000001 ≤ A.card) (n : ℕ) :
    expectedValue (sampleList (liveDraw ha) n) (fun sd => Pr[covL sd | liveDraw ha] ^ 2) ≤
      (∑ p, rate A p ^ 2 * expectedValue (sampleList (liveDraw ha) n)
        (fun sd => point p (histAt sd p) ^ 2)) +
        inflate^(2*n) * expectedValue (sampleList (liveDraw ha) n)
          (fun sd => Pr[covL sd | liveDraw ha]) ^ 2 := by
  let f := fun p (l : List (Fin routes)) => if l.length ≤ n then point p (atSet p l) else 0
  have hk (p : Pos) (l : List (Fin routes)) (h : n < l.length) : f p l = 0 :=
    if_neg h.not_ge
  have hv (p : Pos) (sd) (hm : sd ∈ support (sampleList (liveDraw ha) n)) :
      f p (at1 Prod.fst Prod.snd p sd) = point p (histAt sd p) := by
    have hl : (at1 Prod.fst Prod.snd p sd).length ≤ n :=
      (List.length_filterMap_le _ _).trans (sampleList_length_of_mem _ _ _ hm).le
    unfold f
    rw [if_pos hl,atSet_history]
  have he sd (hm : sd ∈ support (sampleList (liveDraw ha) n)) :
      (∑ p, rate A p * f p (at1 Prod.fst Prod.snd p sd)) = Pr[covL sd | liveDraw ha] := by
    rw [coverage_live]
    exact Finset.sum_congr rfl fun p _ => congrArg _ (hv p sd hm)
  refine le_trans (expectedValue_mono_of_support ?_)
    (((tape_law ha).second inflate_ge (inflate_other ha hc) n n f hk).trans ?_)
  · intro sd hm
    rw [he sd hm]
  · refine add_le_add (Finset.sum_le_sum fun p _ =>
      mul_le_mul' le_rfl (expectedValue_mono_of_support ?_))
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (expectedValue_mono_of_support ?_) _))
    · intro sd hm
      rw [hv p sd hm]
    · intro sd hm
      rw [he sd hm]

theorem cross_square (b : Bool) (ha : A.Nonempty) (hc : poolSize b ≤ A.card)
    (hr : ∀ p ∈ A, ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    inflate^(2*lamM_num) * expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => Pr[covL sd | liveDraw ha]) ^ 2 ≤ tierFrac 1 (10^48) := by
  have hm := (mean_price b ha hc hr).trans (frac_order (by positivity) (by positivity)
    (square_arithmetic b).2.2)
  refine (mul_le_mul' inflate_pow (pow_le_pow_left₀ zero_le hm 2)).trans ?_
  have he : (3 : ENNReal)^23 = tierFrac (3^23) 1 := by
    rw [tierFrac,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,div_one]
  rw [he,sq,frac_mult,frac_mult]
  exact frac_order (by positivity) (by positivity) (by decide +kernel)

/-- Full second moment in the detached game, using the terminal constraint
for the diagonal in positions. No assumption of independent target paths. -/
theorem second_price (b : Bool) (ha : A.Nonempty) (hc : poolSize b ≤ A.card)
    (hr : ∀ p ∈ A, ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    expectedValue (sampleList (liveDraw ha) lamM_num) (fun sd => Pr[covL sd | liveDraw ha] ^ 2) ≤
      tierFrac 32 (10^48) := by
  refine (tape_second ha ((square_arithmetic b).1.trans hc) lamM_num).trans
    ((add_le_add (diag_square b ha hc hr) (cross_square b ha hc hr)).trans ?_)
  simp only [tierFrac,div_eq_mul_inv,← add_mul,← Nat.cast_add]
  exact le_rfl

/-- AM–GM parameters for the two budgets of the early-hit estimate. -/
noncomputable def balance (n : ℕ) : ℝ :=
  if n ≤ 2^65 then 1/2^39 else 1/2^72

theorem balance_pos (n : ℕ) : 0 < balance n := by
  unfold balance
  split <;> positivity

theorem early_real (n : ℕ) (hn : 380688 ≤ n) (x : ℝ) (hx : 0 ≤ x)
    (hr : x ≤ n * ((2 : ℝ)^96)⁻¹) (hu : x ≤ 2^31) :
    balance n * (x + x^2) + (balance n)⁻¹ * (32 / 10^48) ≤
    (n : ℝ) * (12 / (1000 * 2^127)) := by
  have hn' : (380688 : ℝ) ≤ n := by exact_mod_cast hn
  unfold balance
  split
  · rename_i h
    have hh : (n : ℝ) ≤ 2^65 := by exact_mod_cast h
    have hw : x ≤ 1/2^31 := by linarith
    have hx2 : x^2 ≤ x*(1/2^31) := by rw [sq]; exact mul_le_mul_of_nonneg_left hw hx
    linarith
  · rename_i h
    have hh : (2 : ℝ)^65 < n := by exact_mod_cast lt_of_not_ge h
    have hx2 : x^2 ≤ x * (2^31) := by rw [sq]; exact mul_le_mul_of_nonneg_left hu hx
    linarith

theorem early_price (n : ℕ) (hn : 380688 ≤ n) (x : ENNReal)
    (hr : x ≤ n * ((2 : ENNReal)^96)⁻¹) (hu : x ≤ 2^31) :
    ENNReal.ofReal (balance n) * (x + x^2) +
      (ENNReal.ofReal (balance n))⁻¹ * tierFrac 32 (10^48) ≤
    (n : ENNReal) * tierFrac 12 (1000 * 2^127) := by
  have ht : x ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hu
  have hr' : x.toReal ≤ n * ((2 : ℝ)^96)⁻¹ := by
    have h := ENNReal.toReal_mono (by finiteness) hr
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] using h
  have hu' : x.toReal ≤ 2^31 := by
    have h := ENNReal.toReal_mono (by finiteness) hu
    simpa only [ENNReal.toReal_pow,ENNReal.toReal_ofNat] using h
  have h := ENNReal.ofReal_le_ofReal (early_real n hn x.toReal ENNReal.toReal_nonneg hr' hu')
  have hv := balance_pos n
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hv.le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ht,ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  rw [← frac_real 32 (by positivity),← frac_real 12 (by positivity)]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact h

/-- The early-hit second moment now uses only the one-path rows.
The centred maximum still needs the shared-history fractional estimate. -/
theorem det_bound (b : Bool) (ha : A.Nonempty) (hc : poolSize b ≤ A.card)
    (targets : Pos → Carry) (othDraw : ProbComp Bool)
    (adv : Adv Counter Message Digest) (n : ℕ) (hlo : 380688 ≤ n) (hhi : n ≤ 2^127)
    (cc B : ENNReal) (hr : ∀ p ∈ A, ∀ i, 1 ≤ i → i < 80 → RowMean p i)
    (hm : expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => max cc (Pr[decodedLive A targets (covL sd) | $ᵗ Answer])) ≤ B) :
    r97Cost (det ha targets othDraw) covL cc adv n ShrincsGolf.LIFETIME ≤
      (n : ENNReal) * B + ENNReal.ofReal (Real.exp (-255)) +
      (n : ENNReal) * tierFrac 12 (1000 * 2^127) := by
  have he := det_early ha targets othDraw adv n ShrincsGolf.LIFETIME hhi
  refine (det_cost ha targets othDraw adv n hhi cc B _ (ENNReal.ofReal (balance n))
    (ENNReal.ofReal_pos.mpr (balance_pos n)).ne' ENNReal.ofReal_ne_top hm
    (second_price b ha hc hr)).trans ?_
  exact add_le_add le_rfl (early_price n hlo _ (mul_le_mul' le_rfl he.2.2.1) he.2.2.2)

open GateC.Renewal (lamM_num poolSize priceTotal tier_arithmetic)
open S2795.Cen (ev_max_le_centred_ofReal)
set_option maxHeartbeats 700000

/-- Pull all degrees of a local tape back to the positions used by
the 5D CDFs. No ordering or independence of the other positions is needed. -/
def localTape (p : Pos) (l : List (Fin routes)) : List Digest := l.map fun a => (p,a)

theorem local_set (p : Pos) (l : List (Fin routes)) :
    histAt (localTape p l) p = atSet p l := by
  ext r
  simp [histAt,atSet,localTape]

abbrev LocalValue := Pos → List (Fin routes) → ENNReal

noncomputable def mix (A : Finset Pos) (u : LocalValue) (sd : List Digest) :=
  ∑ p, rate A p * u p (at1 Prod.fst Prod.snd p sd)

noncomputable def thinLight (d t : ℕ) : LocalValue := fun p l =>
  if l.length ≤ 27 then
    tierFrac (∑ a : PathID, clipped (localTape p l) p d t a) (d*routes)
  else 0

noncomputable def thinHeavy (d t : ℕ) : LocalValue := fun p l =>
  if l.length ≤ 27 then
    tierFrac (∑ a : PathID, heavy d t (pathMass (localTape p l) p a)) (d*routes)
  else point p (atSet p l)

theorem local_split (p : Pos) (l : List (Fin routes)) (d t : ℕ) (hd : 0 < d) :
    point p (atSet p l) = thinLight d t p l + thinHeavy d t p l := by
  unfold thinLight thinHeavy
  split
  · rw [← local_set,point_mass,add_comm]
    simp only [clipped,tierFrac,div_eq_mul_inv,← add_mul,← Nat.cast_add]
    rw [split_total,Nat.cast_mul,Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_mul_mul_comm,ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top _),one_mul]
  · rw [zero_add]

theorem mix_split (ha : A.Nonempty) (sd : List Digest) (d t : ℕ) (hd : 0 < d) :
    Pr[covL sd | liveDraw ha] = mix A (thinLight d t) sd + mix A (thinHeavy d t) sd := by
  rw [coverage_live,mix,mix,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← atSet_history,local_split _ _ d t hd,mul_add]

/-- At low loads use the binned excess and the three parts of the
joint histogram. At high loads the entire path is in the excess. -/
noncomputable def pathUpper (d t : ℕ) : LocalValue := fun p l =>
  if l.length ≤ 27 then
    tierFrac (binSum (localTape p l) p (heavy d t)) (d*routes)
  else point p (atSet p l)

noncomputable def pairUpper (d t : ℕ) : LocalValue := fun p l =>
  let sd := localTape p l
  if l.length ≤ 27 then
    tierFrac (binSum sd p (diag d t) + clippedBins sd p d t + earlyPair (clipped sd p d t))
      ((d*routes)^2)
  else 0

theorem path_upper (d t : ℕ) (p : Pos) (l : List (Fin routes)) :
    thinHeavy d t p l ≤ pathUpper d t p l := by
  unfold thinHeavy pathUpper
  split
  · exact ENNReal.div_le_div_right (Nat.cast_le.mpr
      (hist_bound _ _ (heavy_mono d t) (by simp [heavy]))) _
  · exact le_rfl

theorem pair_upper (d t : ℕ) (p : Pos) (l : List (Fin routes)) :
    thinLight d t p l ^ 2 ≤ pairUpper d t p l := by
  dsimp only [thinLight,pairUpper]
  split
  · rw [sq,frac_mult,← sq,← sq]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (light_second _ _ _ _)) _
  · simp

noncomputable def rowAvg (p : Pos) (q : ℕ) (g : LocalValue) :=
  expectedValue (draws q) (fun a => g p (List.ofFn a))

theorem local_load (ha : A.Nonempty) (p : Pos) (n q : ℕ) (g : LocalValue) :
    expectedValue (sampleList (liveDraw ha) n) (fun sd =>
      if load sd p = q then g p (at1 Prod.fst Prod.snd p sd) else 0) =
      loadMass A p n q * rowAvg p q g := by
  have e := (tape_law ha).eq_load p n q (g p)
  rw [rank_mean] at e
  exact e

/-- A live pool may be larger than the one used for the main table.
The change in the probability of missing this position on every other draw
is bounded uniformly, including the first few loads below the mode. -/
theorem miss_inflation (n : ℕ) (hn : n ≤ lamM_num) :
    (1 - 1 / (positions : ℝ))^n ≤
      10003 / 10000 * (1 - 1 / (poolSize false : ℝ))^n := by
  let x : ℝ := 1 / 4000000000000000
  have h : 1 - 1 / (positions : ℝ) ≤
      (1 + x) * (1 - 1 / (poolSize false : ℝ)) := by
    norm_num [positions,N,poolSize,GateC.Renewal.lamM_den,x]
  have hp : 0 ≤ 1 - 1 / (positions : ℝ) := by norm_num [positions,N]
  have hm : 0 ≤ 1 - 1 / (poolSize false : ℝ) := by
    norm_num [poolSize,GateC.Renewal.lamM_den]
  refine (pow_le_pow_left₀ hp h n).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hm _)
  have ht : 1 + x ≤ Real.exp x := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by unfold x; positivity) ht n).trans ?_
  rw [← Real.exp_nat_mul, ← inv_inv (Real.exp _), ← Real.exp_neg,
    ← one_div,div_le_iff₀ (Real.exp_pos _)]
  have h₁ := Real.add_one_le_exp (-((n : ℝ) * x))
  have h₂ : (n : ℝ) ≤ 1101660160000 := by exact_mod_cast hn
  unfold x at *
  linarith

noncomputable def maxLoad (q : ℕ) : ENNReal :=
  if q = 0 then 1 else ENNReal.ofReal (10003 / 10000) * rowWeight false (q-1)

theorem live_mass_bound (p : Pos) (hp : p ∈ A) (hc : poolSize false ≤ A.card)
    (n q : ℕ) (h : n ≤ lamM_num) :
    loadMass A p n q ≤ ENNReal.ofReal (10003 / 10000) *
      ENNReal.ofReal ((n.choose q : ℝ) * (1 / (poolSize false : ℝ))^q *
        (1 - 1 / (poolSize false : ℝ))^(n-q)) := by
  rw [live_mass_eq p hp,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : 1 ≤ A.card := Finset.card_pos.mpr ⟨p,hp⟩
  have hn' : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hn
  have hk := (GateC.Renewal.tier_arithmetic false).1
  have hu : (1 : ℝ) / (A.card : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hn',one_mul,← Nat.cast_one (R := ℝ)]
    exact Nat.cast_le.mpr hn
  have hi : 1 / (A.card : ℝ) ≤ 1 / (poolSize false : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hc)
  have ha : A.card ≤ positions := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ A
  have hm : 1 - 1 / (A.card : ℝ) ≤ 1 - 1 / (positions : ℝ) :=
    sub_le_sub_left (one_div_le_one_div_of_le hn' (Nat.cast_le.mpr ha)) _
  have hw := (pow_le_pow_left₀ (sub_nonneg.mpr hu) hm (n - q)).trans
    (miss_inflation _ ((Nat.sub_le _ _).trans h))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg zero_le_one hn'.le) hi q)
    (Nat.cast_nonneg _)) hw (pow_nonneg (sub_nonneg.mpr hu) _)
    (mul_nonneg (Nat.cast_nonneg (n.choose q)) (pow_nonneg (by positivity) q))).trans
      (le_of_eq ?_)
  exact mul_left_comm _ _ _

theorem live_load_le (p : Pos) (hp : p ∈ A) (hc : poolSize false ≤ A.card)
    (q : ℕ) (hq : q ≤ 80) : loadMass A p lamM_num q ≤ maxLoad q := by
  cases q with
  | zero => exact live_mass_0 p hp _
  | succ i =>
    refine (live_mass_bound p hp hc lamM_num (i+1) le_rfl).trans ?_
    rw [maxLoad,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,rowWeight,
      ← frac_real _ (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (tier_binomial false i hq))

noncomputable def pathRow (p : Pos) (d t q : ℕ) :=
  if q ≤ 27 then rowAvg p q (pathUpper d t) else rowCap (q-1)

/-- The two finite histogram obligations (K = 27 cutoff, exact passed ZERO-FE v7.34 budgets).
The second clause of `PathLe` is the exact `(q / 2200)`-weighted sum used to tighten `second_price`. -/
def PathLe (A : Finset Pos) (p : Pos) (d t : ℕ) :=
  ((∑ q ∈ Finset.range 81, loadMass A p lamM_num q * pathRow p d t q) +
    tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 23505 (10^39)) ∧
  ((∑ q ∈ Finset.range 81, loadMass A p lamM_num q * (tierFrac q 2200 * pathRow p d t q)) +
    tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 2379 (10^40))

def PairLe_Unified (A : Finset Pos) (p : Pos) (d t : ℕ) :=
  (∑ q ∈ Finset.range 28, loadMass A p lamM_num q * rowAvg p q (pairUpper d t)) ≤
    tierFrac 46122 (10^61)

theorem heavy_row (p : Pos) (d t q : ℕ) (hq : q < 81)
    (hr : ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    rowAvg p q (thinHeavy d t) ≤ pathRow p d t q := by
  rw [pathRow]
  split
  · exact expectedValue_mono _ fun _ => path_upper d t _ _
  rename_i hn
  have he : q-1+1 = q := by omega
  have h : expectedValue (draws q) (fun a => point p (sampleSet p a)) ≤ rowCap (q-1) := by
    have h' := hr (q-1) (by omega) (by omega)
    unfold RowMean at h'
    rwa [he] at h'
  unfold rowAvg
  simp only [thinHeavy,List.length_ofFn,if_neg hn,atSet_ranks]
  exact h

theorem heavy_sq_row (p : Pos) (d t q : ℕ) (hd : 0 < d) (hq : q < 81)
    (hr : ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    rowAvg p q (fun p l => thinHeavy d t p l ^ 2) ≤ tierFrac q 2200 * pathRow p d t q := by
  have hpt : ∀ a : Donors q,
      thinHeavy d t p (List.ofFn a) ^ 2 ≤ tierFrac q 2200 * thinHeavy d t p (List.ofFn a) := by
    intro a
    rw [sq]
    have hle : thinHeavy d t p (List.ofFn a) ≤ point p (atSet p (List.ofFn a)) := by
      rw [local_split p (List.ofFn a) d t hd]; exact le_add_self
    have htc : point p (atSet p (List.ofFn a)) ≤ tierFrac q 2200 := by
      rw [atSet_ranks]; exact terminal_cap p a
    exact mul_le_mul' (hle.trans htc) le_rfl
  refine (expectedValue_mono _ hpt).trans ?_
  rw [S2795.Cen.ev_mul]
  exact mul_le_mul' le_rfl (heavy_row p d t q hq hr)

theorem local_rows (ha : A.Nonempty) (p : Pos) (n k : ℕ) (g : LocalValue) (f : ℕ → ENNReal)
    (he : ∀ q < k, rowAvg p q g ≤ f q) :
    expectedValue (sampleList (liveDraw ha) n) (fun sd =>
      if load sd p < k then g p (at1 Prod.fst Prod.snd p sd) else 0) ≤
      ∑ q ∈ Finset.range k, loadMass A p n q * f q := by
  have h (sd : List Digest) : (if load sd p < k then g p (at1 Prod.fst Prod.snd p sd) else 0) =
      ∑ q ∈ Finset.range k, if load sd p = q then g p (at1 Prod.fst Prod.snd p sd) else 0 := by
    simp only [Finset.sum_ite_eq,Finset.mem_range]
  simp only [h]
  rw [S2795.Cen.ev_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [local_load ha p n i g]
  exact mul_le_mul' le_rfl (he i (Finset.mem_range.mp hi))

theorem path_payment (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (p : Pos) (d t : ℕ)
    (hr : ∀ i, 1 ≤ i → i < 80 → RowMean p i) (h : PathLe A p d t) :
    expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => thinHeavy d t p (at1 Prod.fst Prod.snd p sd)) ≤ tierFrac 23505 (10^39) := by
  have e := local_rows ha p lamM_num 81 (thinHeavy d t) (pathRow p d t)
    (fun q hq => heavy_row p d t q hq hr)
  refine le_trans ?_ ((add_le_add e (tier_tail false ha hc p)).trans h.1)
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun sd => ?_
  by_cases hl : load sd p < 81
  · rw [if_pos hl]
    exact le_self_add
  rw [if_neg hl,if_pos (Nat.le_of_not_gt hl),zero_add,thinHeavy,if_neg]
  · exact probEvent_le_one
  · unfold load at hl
    omega

theorem path_sq_payment (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (p : Pos) (d t : ℕ)
    (hd : 0 < d) (hr : ∀ i, 1 ≤ i → i < 80 → RowMean p i) (h : PathLe A p d t) :
    expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => thinHeavy d t p (at1 Prod.fst Prod.snd p sd) ^ 2) ≤ tierFrac 2379 (10^40) := by
  have e := local_rows ha p lamM_num 81 (fun p l => thinHeavy d t p l ^ 2)
    (fun q => tierFrac q 2200 * pathRow p d t q)
    (fun q hq => heavy_sq_row p d t q hd hq hr)
  refine le_trans ?_ ((add_le_add e (tier_tail false ha hc p)).trans h.2)
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun sd => ?_
  by_cases hl : load sd p < 81
  · rw [if_pos hl]
    exact le_self_add
  rw [if_neg hl,if_pos (Nat.le_of_not_gt hl),zero_add,thinHeavy,if_neg]
  · exact pow_le_one₀ zero_le probEvent_le_one
  · unfold load at hl
    omega

theorem pair_payment (ha : A.Nonempty) (p : Pos) (d t : ℕ) (h : PairLe_Unified A p d t) :
    expectedValue (sampleList (liveDraw ha) lamM_num)
      (fun sd => thinLight d t p (at1 Prod.fst Prod.snd p sd) ^ 2) ≤ tierFrac 46122 (10^61) := by
  have e := local_rows ha p lamM_num 28 (fun p l => thinLight d t p l ^ 2)
    (fun q => rowAvg p q (pairUpper d t))
    (fun q _ => expectedValue_mono _ (fun _ => pair_upper d t _ _))
  refine le_trans ?_ (e.trans h)
  refine expectedValue_mono _ fun sd => ?_
  split
  · exact le_rfl
  · rename_i hn
    unfold load at hn
    rw [thinLight,if_neg (by omega)]
    simp

def Rows (A : Finset Pos) := ∀ p ∈ A, ∀ i, 1 ≤ i → i < 80 → RowMean p i

noncomputable abbrev Hist (A : Finset Pos) (ha : A.Nonempty) := sampleList (liveDraw ha) lamM_num

theorem heavy_mix (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (d t : ℕ)
    (hr : Rows A) (hh : ∀ p ∈ A, PathLe A p d t) :
    expectedValue (Hist A ha) (mix A (thinHeavy d t)) ≤ tierFrac 23505 (10^39) := by
  unfold mix
  rw [S2795.Cen.ev_sum]
  conv_rhs => rw [← one_mul (tierFrac _ _),← rate_one ha,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [S2795.Cen.ev_mul]
  by_cases hp : p ∈ A
  · exact mul_le_mul' le_rfl (path_payment ha hc p d t (hr p hp) (hh p hp))
  · simp [rate,hp]

theorem light_payment (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (p : Pos) (hp : p ∈ A)
    (d t : ℕ) (hd : 0 < d) (hr : ∀ i, 1 ≤ i → i < 80 → RowMean p i) :
    expectedValue (Hist A ha) (fun sd => thinLight d t p (at1 Prod.fst Prod.snd p sd)) ≤
      tierFrac 333963 (10^39) := by
  have hrow : ∀ q < 28, rowAvg p q (thinLight d t) ≤ if q = 0 then 0 else rowCap (q - 1) := by
    intro q hq
    have hle : rowAvg p q (thinLight d t) ≤ expectedValue (draws q) (fun a => point p (sampleSet p a)) := by
      refine expectedValue_mono _ fun a => ?_
      rw [← atSet_ranks,local_split p (List.ofFn a) d t hd]; exact le_self_add
    refine hle.trans ?_
    cases q with
    | zero =>
      simp only [if_true]
      have h0 : ∀ a : Donors 0, point p (sampleSet p a) = 0 := fun a => by
        have he : sampleSet p a = ∅ := by ext r; simp [sampleSet]
        rw [he,point_null]
      simp [h0,S2795.Cen.ev_const]
    | succ i =>
      simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      cases i with
      | zero => exact row_one p
      | succ j => exact hr (j + 1) (Nat.succ_pos _) (by omega)
  have e := local_rows ha p lamM_num 28 (thinLight d t) (fun q => if q = 0 then 0 else rowCap (q - 1)) hrow
  have htrunc : expectedValue (Hist A ha) (fun sd => thinLight d t p (at1 Prod.fst Prod.snd p sd)) ≤
      expectedValue (Hist A ha) (fun sd => if load sd p < 28 then thinLight d t p (at1 Prod.fst Prod.snd p sd) else 0) := by
    refine expectedValue_mono _ fun sd => ?_
    split
    · exact le_rfl
    · rename_i hn
      unfold load at hn
      rw [thinLight,if_neg (by omega)]
  refine (htrunc.trans e).trans ?_
  rw [Finset.sum_range_succ',if_pos rfl,mul_zero,add_zero]
  have hml : (∑ i ∈ Finset.range 27, loadMass A p lamM_num (i + 1) * (if i + 1 = 0 then 0 else rowCap (i + 1 - 1))) ≤
      ∑ i ∈ Finset.range 27, maxLoad (i + 1) * rowCap i := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    exact mul_le_mul' (live_load_le p hp hc (i + 1) (by have := Finset.mem_range.mp hi; omega)) le_rfl
  refine hml.trans ?_
  have hg (g : ℕ → ℕ) (n : ℕ) :
      (List.range n).foldl (fun a i => a + g i) 0 = ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]; rfl
  have hsum : (∑ i ∈ Finset.range 27, maxLoad (i + 1) * rowCap i) =
      tierFrac (10003 * GateC.Renewal.numerator27) (10000 * 2^180 * 10^42) := by
    have hterm (i : ℕ) : maxLoad (i + 1) * rowCap i =
        tierFrac (10003 * ((GateC.Renewal.massTable false).getD i 0 * GateC.Renewal.activeCaps.getD i 0))
          (10000 * 2^180 * 10^42) := by
      rw [maxLoad,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,
        show ENNReal.ofReal (10003 / 10000) = tierFrac 10003 10000 by
          simpa only [Nat.cast_ofNat] using frac_real 10003 (by decide : 0 < 10000),
        rowWeight,rowCap,frac_mult,frac_mult]
      rw [Nat.mul_assoc]
    simp_rw [hterm]
    rw [GateC.Renewal.numerator27,hg,Finset.mul_sum]
    simp only [tierFrac,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  rw [hsum]
  exact frac_order (by positivity) (by positivity) GateC.Renewal.light27_arithmetic

theorem light_mix (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (d t : ℕ)
    (hd : 0 < d) (hr : Rows A) :
    expectedValue (Hist A ha) (mix A (thinLight d t)) ≤ tierFrac 333963 (10^39) := by
  unfold mix
  rw [S2795.Cen.ev_sum]
  conv_rhs => rw [← one_mul (tierFrac _ _),← rate_one ha,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [S2795.Cen.ev_mul]
  by_cases hp : p ∈ A
  · exact mul_le_mul' le_rfl (light_payment ha hc p hp d t hd (hr p hp))
  · simp [rate,hp]

theorem light_diag (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (d t : ℕ)
    (hh : ∀ p ∈ A, PairLe_Unified A p d t) :
    (∑ p, rate A p^2 * expectedValue (Hist A ha)
      (fun sd => thinLight d t p (at1 Prod.fst Prod.snd p sd) ^ 2)) ≤ tierFrac 430494 (10^73) := by
  conv_rhs => rw [← one_mul (tierFrac _ _),← rate_one ha,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p ∈ A
  · rw [sq,mul_assoc]
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pair_payment ha p d t (hh p hp))).trans ?_)
    have he : rate A p ≤ tierFrac 1 (poolSize false) := by
      rw [rate,if_pos hp,tierFrac,Nat.cast_one,one_div]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hc)
    refine (mul_le_mul' he le_rfl).trans ?_
    rw [frac_mult]
    exact frac_order (by decide) (by decide) (by decide +kernel)
  · simp [rate,hp]

theorem inflate_light : inflate^(2*27) ≤ 1 + tierFrac 1 (10^9) := by
  rw [inflate,← ENNReal.ofReal_pow (by positivity),← frac_real 1 (by positivity),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

theorem light_variance {x : ENNReal} (hx : x ≤ tierFrac 333963 (10^39)) :
    tierFrac 430494 (10^73) + inflate^(2*27) * x^2 ≤ x^2 + tierFrac 430495 (10^73) := by
  refine (add_le_add le_rfl (mul_le_mul' inflate_light le_rfl)).trans ?_
  rw [add_mul,one_mul,add_left_comm]
  refine add_le_add le_rfl ((add_le_add le_rfl
    (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hx 2))).trans ?_)
  rw [sq,frac_mult,frac_mult,← frac_real _ (by positivity),← frac_real _ (by positivity),
    ← frac_real _ (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem variance_mix (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (d t : ℕ)
    (hd : 0 < d) (hr : Rows A) (hh : ∀ p ∈ A, PairLe_Unified A p d t) :
    expectedValue (Hist A ha) (fun sd => mix A (thinLight d t) sd ^ 2) ≤
      expectedValue (Hist A ha) (mix A (thinLight d t)) ^ 2 + tierFrac 430495 (10^73) := by
  have hk (p : Pos) (l : List (Fin routes)) (h : 27 < l.length) : thinLight d t p l = 0 :=
    if_neg h.not_ge
  have hn := (GateC.Renewal.square_arithmetic false).1.trans hc
  refine ((tape_law ha).second inflate_ge (inflate_other ha hn) lamM_num 27 _ hk).trans ?_
  exact (add_le_add (light_diag ha hc d t hh) le_rfl).trans
    (light_variance (light_mix ha hc d t hd hr))

theorem heavy_diag (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (d t : ℕ)
    (hd : 0 < d) (hr : Rows A) (hh : ∀ p ∈ A, PathLe A p d t) :
    (∑ p, rate A p^2 * expectedValue (Hist A ha)
      (fun sd => thinHeavy d t p (at1 Prod.fst Prod.snd p sd) ^ 2)) ≤ tierFrac 222051 (10^53) := by
  conv_rhs => rw [← one_mul (tierFrac _ _),← rate_one ha,Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p ∈ A
  · rw [sq,mul_assoc]
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (path_sq_payment ha hc p d t hd (hr p hp) (hh p hp))).trans ?_)
    have he : rate A p ≤ tierFrac 1 (poolSize false) := by
      rw [rate,if_pos hp,tierFrac,Nat.cast_one,one_div]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hc)
    refine (mul_le_mul' he le_rfl).trans ?_
    rw [frac_mult]
    exact frac_order (by decide) (by decide) (by decide +kernel)
  · simp [rate,hp]

theorem tape_second_heavy (ha : A.Nonempty) (hc : 100000000001 ≤ A.card) (d t : ℕ) :
    expectedValue (Hist A ha) (fun sd => mix A (thinHeavy d t) sd ^ 2) ≤
      (∑ p, rate A p ^ 2 * expectedValue (Hist A ha)
        (fun sd => thinHeavy d t p (at1 Prod.fst Prod.snd p sd) ^ 2)) +
        inflate^(2*lamM_num) * expectedValue (Hist A ha) (mix A (thinHeavy d t)) ^ 2 := by
  let f := fun p (l : List (Fin routes)) => if l.length ≤ lamM_num then thinHeavy d t p l else 0
  have hk (p : Pos) (l : List (Fin routes)) (h : lamM_num < l.length) : f p l = 0 :=
    if_neg h.not_ge
  have hv (p : Pos) (sd) (hm : sd ∈ support (Hist A ha)) :
      f p (at1 Prod.fst Prod.snd p sd) = thinHeavy d t p (at1 Prod.fst Prod.snd p sd) := by
    have hl : (at1 Prod.fst Prod.snd p sd).length ≤ lamM_num :=
      (List.length_filterMap_le _ _).trans (sampleList_length_of_mem _ _ _ hm).le
    exact if_pos hl
  have he sd (hm : sd ∈ support (Hist A ha)) :
      (∑ p, rate A p * f p (at1 Prod.fst Prod.snd p sd)) = mix A (thinHeavy d t) sd :=
    Finset.sum_congr rfl fun p _ => congrArg _ (hv p sd hm)
  refine le_trans (expectedValue_mono_of_support ?_)
    (((tape_law ha).second inflate_ge (inflate_other ha hc) lamM_num lamM_num f hk).trans ?_)
  · intro sd hm; rw [he sd hm]
  · refine add_le_add (Finset.sum_le_sum fun p _ =>
      mul_le_mul' le_rfl (expectedValue_mono_of_support fun sd hm => by rw [hv p sd hm]))
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (expectedValue_mono_of_support fun sd hm => by rw [he sd hm]) _))

theorem add_sq_amgm (a b : ENNReal) :
    (a + b)^2 ≤ (1 + 10^8 : ENNReal) * a^2 + (1 + tierFrac 1 (10^8)) * b^2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp [ENNReal.top_pow]
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp [ENNReal.top_pow]
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ a = ENNReal.ofReal x :=
    ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ha).symm⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = ENNReal.ofReal y :=
    ⟨b.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hb).symm⟩
  rw [show (1 + 10^8 : ENNReal) = ENNReal.ofReal (1 + 10^8) by norm_num,
    ← frac_real 1 (by positivity),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add hx hy,← ENNReal.ofReal_pow (add_nonneg hx hy),
    ← ENNReal.ofReal_pow hx,← ENNReal.ofReal_pow hy,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := sq_nonneg ((10^4 : ℝ) * x - y / (10^4 : ℝ))
  nlinarith

theorem main_second_price (ha : A.Nonempty) (hc : poolSize false ≤ A.card) (d t : ℕ)
    (hd : 0 < d) (hr : Rows A) (hh : ∀ p ∈ A, PathLe A p d t)
    (hp : ∀ p ∈ A, PairLe_Unified A p d t) :
    expectedValue (Hist A ha) (fun sd => Pr[covL sd | liveDraw ha] ^ 2) ≤
      tierFrac 22206 (10^52) := by
  have hsplit : expectedValue (Hist A ha) (fun sd => Pr[covL sd | liveDraw ha] ^ 2) ≤
      (1 + 10^8 : ENNReal) * expectedValue (Hist A ha) (fun sd => mix A (thinLight d t) sd ^ 2) +
      (1 + tierFrac 1 (10^8)) * expectedValue (Hist A ha) (fun sd => mix A (thinHeavy d t) sd ^ 2) := by
    have hpt : expectedValue (Hist A ha) (fun sd => Pr[covL sd | liveDraw ha] ^ 2) ≤
        expectedValue (Hist A ha) (fun sd =>
          (1 + 10^8 : ENNReal) * mix A (thinLight d t) sd ^ 2 +
          (1 + tierFrac 1 (10^8)) * mix A (thinHeavy d t) sd ^ 2) :=
      expectedValue_mono _ fun sd => by rw [mix_split ha sd d t hd]; exact add_sq_amgm _ _
    refine hpt.trans ?_
    rw [expectedValue_add,S2795.Cen.ev_mul,S2795.Cen.ev_mul]
  have hlight : expectedValue (Hist A ha) (fun sd => mix A (thinLight d t) sd ^ 2) ≤
      tierFrac 333963 (10^39) ^ 2 + tierFrac 430495 (10^73) :=
    (variance_mix ha hc d t hd hr hp).trans
      (add_le_add (pow_le_pow_left₀ zero_le (light_mix ha hc d t hd hr) 2) le_rfl)
  have hheavy : expectedValue (Hist A ha) (fun sd => mix A (thinHeavy d t) sd ^ 2) ≤
      tierFrac 222051 (10^53) + (3 : ENNReal)^23 * tierFrac 23505 (10^39) ^ 2 :=
    (tape_second_heavy ha ((GateC.Renewal.square_arithmetic false).1.trans hc) d t).trans
      (add_le_add (heavy_diag ha hc d t hd hr hh)
        (mul_le_mul' inflate_pow (pow_le_pow_left₀ zero_le (heavy_mix ha hc d t hr hh) 2)))
  refine hsplit.trans ((add_le_add (mul_le_mul' le_rfl hlight) (mul_le_mul' le_rfl hheavy)).trans ?_)
  rw [← frac_real _ (by positivity),← frac_real _ (by positivity),← frac_real _ (by positivity),
    ← frac_real _ (by positivity),← frac_real _ (by positivity),← frac_real _ (by positivity),
    show (1 + 10^8 : ENNReal) = ENNReal.ofReal (1 + 10^8) by norm_num,
    show (3 : ENNReal)^23 = ENNReal.ofReal ((3 : ℝ)^23) by norm_num,
    ← ENNReal.ofReal_one,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

noncomputable def mainBalance (n : ℕ) : ℝ :=
  if n ≤ 2^65 then 3 / 2^42 else 1 / 2^79

theorem mainBalance_pos (n : ℕ) : 0 < mainBalance n := by
  unfold mainBalance; split <;> positivity

theorem main_early_real (n : ℕ) (hn : 380688 ≤ n) (x : ℝ) (hx : 0 ≤ x)
    (hr : x ≤ n * ((2 : ℝ)^96)⁻¹) (hu : x ≤ 2^31) :
    mainBalance n * (x + x^2) + (mainBalance n)⁻¹ * (22206 / 10^52) ≤
    (n : ℝ) * (2921 / (10^6 * 2^127)) := by
  have hn' : (380688 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mainBalance
  split
  · rename_i h
    have hh : (n : ℝ) ≤ 2^65 := by exact_mod_cast h
    have hw : x ≤ 1/2^31 := by linarith
    have hx2 : x^2 ≤ x*(1/2^31) := by rw [sq]; exact mul_le_mul_of_nonneg_left hw hx
    linarith
  · rename_i h
    have hh : (2 : ℝ)^65 < n := by exact_mod_cast lt_of_not_ge h
    have hx2 : x^2 ≤ x * (2^31) := by rw [sq]; exact mul_le_mul_of_nonneg_left hu hx
    linarith

theorem main_early_price (n : ℕ) (hn : 380688 ≤ n) (x : ENNReal)
    (hr : x ≤ n * ((2 : ENNReal)^96)⁻¹) (hu : x ≤ 2^31) :
    ENNReal.ofReal (mainBalance n) * (x + x^2) +
      (ENNReal.ofReal (mainBalance n))⁻¹ * tierFrac 22206 (10^52) ≤
    (n : ENNReal) * tierFrac 2921 (10^6 * 2^127) := by
  have ht : x ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hu
  have hr' : x.toReal ≤ n * ((2 : ℝ)^96)⁻¹ := by
    have h := ENNReal.toReal_mono (by finiteness) hr
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] using h
  have hu' : x.toReal ≤ 2^31 := by
    have h := ENNReal.toReal_mono (by finiteness) hu
    simpa only [ENNReal.toReal_pow,ENNReal.toReal_ofNat] using h
  have h := ENNReal.ofReal_le_ofReal (main_early_real n hn x.toReal ENNReal.toReal_nonneg hr' hu')
  have hv := mainBalance_pos n
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hv.le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ht,ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  rw [← frac_real 22206 (by positivity),← frac_real 2921 (by positivity)]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact h

/-- The charge for a non-message query, in unscaled probability units. -/
noncomputable def queryCharge : ℝ := (2^59+135) / (135*2^179)

theorem accepted_share (ha : A.Nonempty) (tgt : Pos → Carry) :
    Pr[decodedLive A tgt (fun _ => True) | $ᵗ Answer] ≤ ENNReal.ofReal (1/154000) := by
  rw [← det_accept ha tgt (pure false),det_mass]
  have hc : A.card ≤ positions := by
    have h := Finset.card_le_univ A
    rwa [Fintype.card_fin] at h
  have hn : A.card * routes * copies * 154000 ≤ 1 * 2^256 := by
    rw [one_mul]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hc))).trans ?_
    exact le_trans (le_of_eq (show _ = copies * digestSpace by
      unfold digestSpace HMSG_T
      ac_rfl)) digest_mass.2.2.1
  have he : tierFrac (A.card * routes * copies) (2^256) ≤ tierFrac 1 154000 :=
    frac_order (by decide) (by decide) hn
  rw [← frac_real 1 (by decide)] at he
  simpa only [tierFrac,Nat.cast_one,Nat.cast_ofNat] using he

theorem decoded_value (ha : A.Nonempty) (tgt : Pos → Carry) (sd : List Digest) :
    Pr[decodedLive A tgt (covL sd) | $ᵗ Answer] ≤
      ENNReal.ofReal (1/154000) * Pr[covL sd | liveDraw ha] := by
  rw [live_probability ha]
  exact mul_le_mul' (accepted_share ha tgt) le_rfl

/-- The centred maximum bound in VCVio. The numerical premises are
restricted to finite means of the actual same-history histograms. -/
theorem max_price (ha : A.Nonempty) (hc : poolSize false ≤ A.card)
    (tgt : Pos → Carry) (d t : ℕ) (hd : 0 < d) (hr : Rows A)
    (hh : ∀ p ∈ A, PathLe A p d t) (hp : ∀ p ∈ A, PairLe_Unified A p d t) :
    expectedValue (Hist A ha) (fun sd =>
      max (ENNReal.ofReal queryCharge) (Pr[decodedLive A tgt (covL sd) | $ᵗ Answer])) ≤
      tierFrac 996799 (10^6 * 2^127) := by
  have hl := light_mix ha hc d t hd hr
  have hv := variance_mix ha hc d t hd hr hp
  have he := heavy_mix ha hc d t hr hh
  rw [← frac_real _ (by positivity)] at hl hv he ⊢
  have h := ev_max_le_centred_ofReal (Hist A ha) (cR := queryCharge)
    (aR := 1/154000) (s := 0) (by norm_num) (by positivity)
    (by unfold queryCharge; norm_num) (by positivity) (by positivity) (by positivity)
    (fun sd => Pr[covL sd | liveDraw ha]) (mix A (thinLight d t)) (mix A (thinHeavy d t))
    (fun sd => (mix_split ha sd d t hd).le) hl hv he
  refine le_trans (expectedValue_mono _
    (fun sd => max_le_max le_rfl (decoded_value ha tgt sd)))
    (h.trans (ENNReal.ofReal_le_ofReal ?_))
  unfold queryCharge
  norm_num

theorem main_price (ha : A.Nonempty) (hc : poolSize false ≤ A.card)
    (tgt : Pos → Carry) (othDraw : ProbComp Bool) (adv : Adv Counter Message Digest)
    (n : ℕ) (hlo : 380688 ≤ n) (hhi : n ≤ 2^127)
    (d t : ℕ) (hd : 0 < d) (hr : Rows A)
    (hh : ∀ p ∈ A, PathLe A p d t) (hp : ∀ p ∈ A, PairLe_Unified A p d t) :
    S2795.Cost.r97Cost (det ha tgt othDraw) covL (ENNReal.ofReal queryCharge)
      adv n ShrincsGolf.LIFETIME ≤
        (n : ENNReal) * tierFrac 999720 (10^6 * 2^127) + ENNReal.ofReal (Real.exp (-255)) := by
  have he := det_early ha tgt othDraw adv n ShrincsGolf.LIFETIME hhi
  have h1 := (det_cost ha tgt othDraw adv n hhi _ _ _ (ENNReal.ofReal (mainBalance n))
    (ENNReal.ofReal_pos.mpr (mainBalance_pos n)).ne' ENNReal.ofReal_ne_top
    (max_price ha hc tgt d t hd hr hh hp) (main_second_price ha hc d t hd hr hh hp)).trans
      (add_le_add le_rfl (main_early_price n hlo _ (mul_le_mul' le_rfl he.2.2.1) he.2.2.2))
  refine h1.trans ?_
  rw [add_right_comm,← mul_add]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  rw [← frac_real _ (by positivity),← frac_real _ (by positivity),
    ← frac_real _ (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The weak tier only needs the first moment of coverage. -/
theorem weak_max (ha : A.Nonempty) (hc : poolSize true ≤ A.card) (tgt : Pos → Carry)
    (hr : Rows A) :
    expectedValue (Hist A ha) (fun sd =>
      max (ENNReal.ofReal queryCharge) (Pr[decodedLive A tgt (covL sd) | $ᵗ Answer])) ≤
      tierFrac 14 (10 * 2^127) := by
  have e (sd : List Digest) :
      max (ENNReal.ofReal queryCharge) (Pr[decodedLive A tgt (covL sd) | $ᵗ Answer]) ≤
      ENNReal.ofReal queryCharge +
        ENNReal.ofReal (1/154000) * Pr[covL sd | liveDraw ha] :=
    max_le le_self_add ((decoded_value ha tgt sd).trans le_add_self)
  refine (expectedValue_mono _ e).trans ?_
  rw [expectedValue_add,S2795.Cen.ev_const,S2795.Cen.ev_mul]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (mean_price true ha hc hr))).trans ?_
  rw [← frac_real _ (by positivity),← frac_real _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by unfold queryCharge; positivity)
      (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num [queryCharge,priceTotal])

theorem weak_price (ha : A.Nonempty) (hc : poolSize true ≤ A.card)
    (tgt : Pos → Carry) (othDraw : ProbComp Bool) (adv : Adv Counter Message Digest)
    (n : ℕ) (hlo : 380688 ≤ n) (hhi : n ≤ 2^127) (hr : Rows A) :
    S2795.Cost.r97Cost (det ha tgt othDraw) covL (ENNReal.ofReal queryCharge)
      adv n ShrincsGolf.LIFETIME ≤
        (n : ENNReal) * tierFrac 1412 (1000 * 2^127) + ENNReal.ofReal (Real.exp (-255)) := by
  refine (det_bound true ha hc tgt othDraw adv n hlo hhi _ _ hr
    (weak_max ha hc tgt hr)).trans ?_
  rw [add_right_comm,← mul_add]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  rw [← frac_real _ (by positivity),← frac_real _ (by positivity),
    ← frac_real _ (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)



theorem rank_at_iff (p : Pos) (l : List (Fin routes)) (P : Route → Prop) :
    (∃ r ∈ atSet p l, P r) ↔ ∃ a ∈ l, P (Route.ofRank p a) := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,⟨a,ha,rfl⟩,h⟩

theorem shift_index (p w : Pos) (a : Fin routes) :
    (Route.ofRank p a).index = (Route.ofRank w a).index :=
  funext (index_same rfl rfl)

theorem shift_sibling (p w : Pos) (a : Fin routes) :
    (Route.ofRank p a).sibling = (Route.ofRank w a).sibling := by
  funext i
  rw [Route.sibling,Route.sibling,shift_index p w]
  rfl

theorem shift_depth (p w : Pos) (a : Fin routes) :
    (Route.ofRank p a).depth = (Route.ofRank w a).depth := rfl

theorem shift_cut (p w : Pos) (l : List (Fin routes)) :
    cut (atSet p l) = cut (atSet w l) := by
  funext i j e
  simp only [cut,rank_at_iff,shift_sibling p w,shift_depth p w]

theorem shift_known (p w : Pos) (l : List (Fin routes)) :
    known (atSet p l) = known (atSet w l) := by
  suffices he : ∀ k, knownRev (atSet p l) k = knownRev (atSet w l) k from
    funext fun i => he (49-i)
  intro k
  induction k with
  | zero =>
    funext j
    simp only [knownRev,onPath,rank_at_iff,shift_index p w]
  | succ k ih =>
    funext j
    simp only [knownRev,ih,onPath,rank_at_iff,shift_index p w,shift_cut p w l]

theorem shift_height (p w : Pos) (l : List (Fin routes)) (a : Fin routes) :
    height (atSet p l) (Route.ofRank p a) = height (atSet w l) (Route.ofRank w a) := by
  funext i
  classical
  have h : Finset.univ.filter (available (atSet p l) (Route.ofRank p a) i) =
      Finset.univ.filter (available (atSet w l) (Route.ofRank w a) i) := by
    refine Finset.filter_congr fun e _ => ?_
    simp only [available,rank_at_iff,shift_index p w,shift_sibling p w,shift_depth p w,
      shift_cut p w l,shift_known p w l]
  unfold height
  rw [h]

theorem shift_point (p w : Pos) (l : List (Fin routes)) :
    point p (atSet p l) = point w (atSet w l) := by
  rw [← local_set,← local_set,point_mass,point_mass]
  simp only [pathMass,local_set,pathOf,shift_height p w]

theorem shift_mean (p w : Pos) (i : ℕ) : RowMean p i ↔ RowMean w i := by
  unfold RowMean
  simp only [← atSet_ranks,shift_point p w]

theorem shift_path (p w : Pos) (d t : ℕ) : pathUpper d t p = pathUpper d t w := by
  funext l
  simp only [pathUpper,binSum,H_path,pathMass,pathCell,local_set,pathOf,shift_height p w,
    shift_point p w]

theorem shift_pair (p w : Pos) (d t : ℕ) : pairUpper d t p = pairUpper d t w := by
  funext l
  have hc (a : Start9) (b : End9) : caps9 (localTape p l) p a b = caps9 (localTape w l) w a b := by
    funext i
    simp only [caps9,local_set,pathOf,shift_height p w]
  have hl : clipped (localTape p l) p d t = clipped (localTape w l) w d t := by
    funext a
    simp only [clipped,pathMass,local_set,pathOf,shift_height p w]
  simp only [pairUpper,binSum,H_path,pathMass,pathCell,clippedBins,hl,H_la_pair,pairCell9,
    pairCount9,hc,pre9,local_set,pathOf,shift_height p w]
  rfl

theorem shift_row (p w : Pos) (d t q : ℕ) : pathRow p d t q = pathRow w d t q := by
  simp only [pathRow,rowAvg,shift_path p w]

def origin : Pos := ⟨0,by decide⟩

/-- The numerical certificates no longer quantify over hypertree positions,
live pools, messages or adversaries. The first row has a separate proof. -/
def MeanRows := ∀ i, 1 ≤ i → i < 80 → RowMean origin i

def PathTable (d t : ℕ) :=
  ((∑ q ∈ Finset.range 81, maxLoad q * pathRow origin d t q) +
    tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 23505 (10^39)) ∧
  ((∑ q ∈ Finset.range 81, maxLoad q * (tierFrac q 2200 * pathRow origin d t q)) +
    tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 2379 (10^40))

def PairTable (d t : ℕ) :=
  (∑ q ∈ Finset.range 28, maxLoad q * rowAvg origin q (pairUpper d t)) ≤
    tierFrac 46122 (10^61)

theorem all_positions (h : MeanRows) : Rows A :=
  fun p _ i hl hu => (shift_mean p origin i).mpr (h i hl hu)

theorem path_table (hc : poolSize false ≤ A.card) {d t : ℕ} (h : PathTable d t)
    (p : Pos) (hp : p ∈ A) : PathLe A p d t := by
  refine ⟨le_trans (add_le_add (Finset.sum_le_sum fun q hq => ?_) le_rfl) h.1,
    le_trans (add_le_add (Finset.sum_le_sum fun q hq => ?_) le_rfl) h.2⟩
  · rw [shift_row p origin]
    exact mul_le_mul' (live_load_le p hp hc q (by simp only [Finset.mem_range] at hq; omega)) le_rfl
  · rw [shift_row p origin]
    exact mul_le_mul' (live_load_le p hp hc q (by simp only [Finset.mem_range] at hq; omega)) le_rfl

theorem pair_table (hc : poolSize false ≤ A.card) {d t : ℕ} (h : PairTable d t)
    (p : Pos) (hp : p ∈ A) : PairLe_Unified A p d t := by
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) h
  simp only [rowAvg,shift_pair p origin]
  exact mul_le_mul' (live_load_le p hp hc q (by simp only [Finset.mem_range] at hq; omega)) le_rfl

/-- Adding donors can only increase coverage. It therefore suffices to
certify the last load of each constant block of the renewal table. -/
theorem mean_mono (p : Pos) :
    Monotone (fun n => mL n (fun l => point p (atSet p l))) := by
  apply monotone_nat_of_le_succ
  intro n
  change mL n _ ≤ mC (fun x : Fin routes => mL n (fun l => point p (atSet p (x :: l))))
  rw [← S2795.Cen.mC_const (Body := Fin routes) (mL n (fun l => point p (atSet p l)))]
  exact S2795.Cen.mC_mono fun x => S2795.Cen.mL_mono n fun l _ => point_mono p (by
    rintro r ⟨a,h,rfl⟩
    exact ⟨a,List.mem_cons_of_mem _ h,rfl⟩)

theorem mean_of_larger (p : Pos) {i j : ℕ} (h : i ≤ j) (he : rowCap i = rowCap j)
    (hj : RowMean p j) : RowMean p i := by
  have hm := mean_mono p (Nat.succ_le_succ h)
  dsimp only at hm
  rw [rank_mean,rank_mean] at hm
  simp only [atSet_ranks] at hm
  unfold RowMean
  rw [he]
  exact hm.trans hj

def lastLoad (q : ℕ) : ℕ :=
  if q ≤ 4 then 4 else if q ≤ 6 then 6 else if q ≤ 8 then 8 else if q ≤ 42 then q
  else if q ≤ 44 then 44 else if q ≤ 46 then 46 else if q ≤ 48 then 48
  else if q ≤ 52 then 52 else if q ≤ 56 then 56 else if q ≤ 64 then 64 else 71

def meanLoads : List ℕ :=
  [4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 46, 48, 52, 56, 64, 71]

open GateC.Renewal (activeCaps) in
theorem last_checked : ∀ i : Fin 70, i.val+2 ≤ lastLoad (i.val+2) ∧
    lastLoad (i.val+2) ∈ meanLoads ∧
    activeCaps.getD (i.val+1) 0 = activeCaps.getD (lastLoad (i.val+2)-1) 0 := by
  decide +kernel

def MeanTable := ∀ q ∈ meanLoads, RowMean origin (q-1)

theorem row_terminal (p : Pos) (i : ℕ) (hl : 71 ≤ i) (hu : i < 80) : RowMean p i := by
  unfold RowMean
  refine (expectedValue_mono _ fun a => terminal_cap p a).trans ?_
  rw [S2795.Cen.ev_const,rowCap]
  have h := GateC.Renewal.terminal72_arithmetic ⟨i - 71, by omega⟩
  have h1 : 72 + (i - 71) = i + 1 := by omega
  have h2 : 71 + (i - 71) = i := by omega
  rw [h1,h2] at h
  exact frac_order (by decide) (by positivity) h

theorem means_from_table (h : MeanTable) : MeanRows := by
  intro i hlo hi
  by_cases h71 : i < 71
  · obtain ⟨hle,hm,he⟩ := last_checked ⟨i - 1, by omega⟩
    dsimp only at hle hm he
    have h1 : i - 1 + 1 = i := by omega
    have h2 : i - 1 + 2 = i + 1 := by omega
    rw [h2] at hle hm he
    rw [h1] at he
    exact mean_of_larger origin (Nat.le_sub_one_of_lt hle)
      (congrArg (fun a => tierFrac a (10^42)) he) (h _ hm)
  · exact row_terminal origin i (by omega) hi

theorem main_from_tables (ha : A.Nonempty) (hc : poolSize false ≤ A.card)
    (tgt : Pos → Carry) (othDraw : ProbComp Bool) (adv : Adv Counter Message Digest)
    (n : ℕ) (hlo : 380688 ≤ n) (hhi : n ≤ 2^127)
    (d t : ℕ) (hd : 0 < d) (hr : MeanTable)
    (hh : PathTable d t) (hp : PairTable d t) :
    S2795.Cost.r97Cost (det ha tgt othDraw) covL (ENNReal.ofReal queryCharge)
      adv n ShrincsGolf.LIFETIME ≤
        (n : ENNReal) * tierFrac 999720 (10^6 * 2^127) + ENNReal.ofReal (Real.exp (-255)) :=
  main_price ha hc tgt othDraw adv n hlo hhi d t hd (all_positions (means_from_table hr))
    (path_table hc hh) (pair_table hc hp)

theorem weak_from_table (ha : A.Nonempty) (hc : poolSize true ≤ A.card)
    (tgt : Pos → Carry) (othDraw : ProbComp Bool) (adv : Adv Counter Message Digest)
    (n : ℕ) (hlo : 380688 ≤ n) (hhi : n ≤ 2^127) (hr : MeanTable) :
    S2795.Cost.r97Cost (det ha tgt othDraw) covL (ENNReal.ofReal queryCharge)
      adv n ShrincsGolf.LIFETIME ≤
        (n : ENNReal) * tierFrac 1412 (1000 * 2^127) + ENNReal.ofReal (Real.exp (-255)) :=
  weak_price ha hc tgt othDraw adv n hlo hhi (all_positions (means_from_table hr))

/-- Failures are indexed by the same suffixes as the signing query
footprints. Each suffix removes at most one fibre of positions. -/
abbrev KeyLeaf := Fin 4 × ℕ

def owner (l : Fin 4) (p : Pos) : KeyLeaf := (l,Contest.Retry.key p l.val)

open Classical in
noncomputable def usable (F : Set KeyLeaf) : Finset Pos :=
  Finset.univ.filter fun p => ∀ l, owner l p ∉ F

def leavesAt (l : Fin 4) := positions / HT.span l.val

def cutoff (weak : Bool) (l : Fin 4) : ℕ :=
  match l.val with
  | 0 => 614408
  | 1 => if weak then 146 else 83
  | 2 => if weak then 13 else 3
  | _ => if weak then 6 else 1

noncomputable def failureRate (l : Fin 4) : ℝ :=
  ((2 : ℝ)^B l.val)⁻¹ + if l.val = 0 then ((41277 : ℝ)/10^7)^14 else 0

theorem failureRate_nn (l : Fin 4) : 0 ≤ failureRate l := by
  unfold failureRate
  split <;> positivity

theorem rate_bottom : ENNReal.ofReal (failureRate 0) = qE (Contest.Counter.failFactor 0) := by
  apply congrArg ENNReal.ofReal
  norm_num [failureRate,Contest.Counter.failFactor,Contest.Counter.skq,q_skip,B,S2795.SKIP_K]

theorem rate_upper (l : Fin 4) (hl : 0 < l.val) :
    ENNReal.ofReal (failureRate l) = ENNReal.ofReal (1 / 2 ^ B l.val) := by
  rw [failureRate,if_neg hl.ne',add_zero,one_div]

theorem leaf_count (l : Fin 4) : (Finset.univ.image (owner l)).card ≤ leavesAt l := by
  have he : positions = HT.span l.val * leavesAt l := by revert l; decide +kernel
  let f (p : Pos) : Fin (leavesAt l) := ⟨Contest.Retry.key p l.val,by
    have h : 0 < HT.span l.val := by revert l; decide +kernel
    rw [Contest.Retry.key,Nat.div_lt_iff_lt_mul h,mul_comm,← he]
    exact p.isLt⟩
  exact (S2795.Tail.card_le (owner l) f (fun i => (l,i.val)) (fun _ => rfl)).trans
    (Fintype.card_fin _).le

theorem leaf_span (l : Fin 4) (x : KeyLeaf) :
    ∑ p with owner l p = x, (1 : ℕ) ≤ HT.span l.val := by
  have h : 0 < HT.span l.val := by revert l; decide +kernel
  let f (p : Pos) : Fin (HT.span l.val) := ⟨p.val % HT.span l.val,Nat.mod_lt _ h⟩
  refine (S2795.Tail.fibre_le (owner l) x (fun _ => 1) f (fun _ => 1) ?_ (fun _ => le_rfl)).trans ?_
  · intro p q he hf
    have hs : p.val / HT.span l.val = q.val / HT.span l.val := congrArg Prod.snd he
    have hr : p.val % HT.span l.val = q.val % HT.span l.val := congrArg Fin.val hf
    apply Fin.ext
    exact (Nat.mod_add_div _ (HT.span l.val)).symm.trans
      (by rw [hs,hr,Nat.mod_add_div])
  · simp

theorem pool_loss (b : Bool) :
    poolSize b + ∑ l : Fin 4, HT.span l.val * (cutoff b l - 1) ≤ ∑ _ : Pos, (1 : ℕ) := by
  have h (k : ℕ) : (∑ _ : Fin k, (1 : ℕ)) = k := by simp
  refine le_trans ?_ (h positions).ge
  rw [Fin.sum_univ_four]
  cases b <;> decide +kernel

noncomputable def leafRisk (b : Bool) (l : Fin 4) :=
  ((leavesAt l).choose (cutoff b l) : ℝ) * failureRate l ^ cutoff b l

theorem risk_zero (b : Bool) : leafRisk b 0 ≤ 2 * ((2 : ℝ)^164)⁻¹ := by
  exact S2795.Tail.tail_with_cap (n := positions) (k := 614408) (B := 19)
    (x := ((41277 : ℝ)/10^7)^14) (by positivity)
    (S2795.Tail.tail_stirling_ratio (a := 9978) (d := 10000) (m := 320)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by norm_num)

theorem risk_other (b : Bool) (l : Fin 4) (hl : 0 < l.val) (k : ℕ)
    (h : leavesAt l ^ cutoff b l * 2^k ≤ (cutoff b l).factorial * 2^(B l.val * cutoff b l)) :
    leafRisk b l ≤ ((2 : ℝ)^k)⁻¹ := by
  rw [leafRisk,failureRate,if_neg hl.ne',add_zero]
  exact S2795.Tail.tail_num h

def tailBits (b : Bool) := if b then 160 else 24

theorem tier_risk (b : Bool) : ∑ l, leafRisk b l ≤ 1 / (2 : ℝ)^tailBits b := by
  rw [Fin.sum_univ_four]
  cases b
  · exact (add_le_add (add_le_add (add_le_add (risk_zero false)
      (risk_other false 1 (by decide) 28 (by decide +kernel)))
      (risk_other false 2 (by decide) 33 (by decide +kernel)))
      (risk_other false 3 (by decide) 25 (by decide +kernel))).trans (by norm_num [tailBits])
  · exact (add_le_add (add_le_add (add_le_add (risk_zero true)
      (risk_other true 1 (by decide) 164 (by decide +kernel)))
      (risk_other true 2 (by decide) 164 (by decide +kernel)))
      (risk_other true 3 (by decide) 161 (by decide +kernel))).trans (by norm_num [tailBits])

variable {Env : Type}

/-- No assumption of independence. This is the joint failure condition
needed at the boundary with the planted hypertree. -/
def FailureLaw (σ : ProbComp Env) (F : Env → Set KeyLeaf) : Prop :=
  ∀ s : Finset KeyLeaf, Pr[fun e => ∀ x ∈ s, x ∈ F e | σ] ≤
    ∏ x ∈ s, ENNReal.ofReal (failureRate x.1)

theorem pool_tail (σ : ProbComp Env) (F : Env → Set KeyLeaf)
    (hf : FailureLaw σ F) (b : Bool) :
    Pr[fun e => (usable (F e)).card < poolSize b | σ] ≤
      ENNReal.ofReal (1 / (2 : ℝ)^tailBits b) := by
  classical
  have h := S2795.Tail.prob_le (M := poolSize b) σ F (fun _ : Pos => 1) owner
    (fun l => HT.span l.val) (cutoff b) leavesAt
    (fun x => ENNReal.ofReal (failureRate x.1)) (fun l => ENNReal.ofReal (failureRate l))
    hf (fun _ _ => rfl) leaf_count leaf_span (pool_loss b)
  have card (s : Finset Pos) : (∑ _ ∈ s, (1 : ℕ)) = s.card := by simp
  simp only [card] at h
  refine h.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal (tier_risk b)))
  unfold leafRisk
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (failureRate_nn _) _)]
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (failureRate_nn _),le_refl]

/-- Detached cost per planted key, with no additional firewall event.
A key below both thresholds is charged the unconditional bound of two. -/
noncomputable def keyExpense (P : Prm Counter Digest) (a : Adv Counter Message Digest)
    (n : ℕ) :=
  S2795.Cost.r97Cost P covL (ENNReal.ofReal queryCharge) a n ShrincsGolf.LIFETIME

def LiveKey (F : Set KeyLeaf) (P : Prm Counter Digest) :=
  ∀ ha : (usable F).Nonempty, ∃ t other, P = det ha t other

noncomputable def allowance (n : ℕ) :=
  ENNReal.ofReal ((n : ℝ) * (999750 / (10^6 * 2^127)))

theorem to_allowance (n : ℕ) (hn : 380688 ≤ n) :
    ((n : ENNReal) * tierFrac 999720 (10^6 * 2^127) + ENNReal.ofReal (Real.exp (-255)) ≤
       allowance n) ∧
    ((n : ENNReal) * tierFrac 1412 (1000 * 2^127) + ENNReal.ofReal (Real.exp (-255)) ≤
       2 * allowance n) := by
  have hl : (380688 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Bgs4.Ext2899.EarlyTail.exp_neg255_le
  unfold allowance
  rw [← frac_real _ (by positivity),← frac_real _ (by positivity),← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> push_cast <;> linarith

theorem universal_expense (P : Prm Counter Digest) (a : Adv Counter Message Digest)
    (n : ℕ) (hn : n ≤ 2^127) : keyExpense P a n ≤ 2 := by
  apply S2795.Cost.r97Cost_le_two_of_mul_le_one
  rw [← ENNReal.ofReal_natCast n,← ENNReal.ofReal_mul (by unfold queryCharge; positivity),
    ENNReal.ofReal_le_one]
  have h : (n : ℝ) ≤ 2^127 := by exact_mod_cast hn
  unfold queryCharge
  linarith

theorem average_expense (σ : ProbComp Env) (F : Env → Set KeyLeaf) (P : Env → Prm Counter Digest)
    (a : Env → Adv Counter Message Digest) (hf : FailureLaw σ F) (hk : ∀ e, LiveKey (F e) (P e))
    (n : ℕ) (hlo : 380688 ≤ n) (hhi : n ≤ 2^127)
    (d t : ℕ) (hd : 0 < d) (hr : MeanTable) (hh : PathTable d t) (hp : PairTable d t) :
    expectedValue σ (fun e => keyExpense (P e) (a e) n) ≤
      (1 + 2 * ENNReal.ofReal (1 / 2^24)) * allowance n + 2 * ENNReal.ofReal (1 / 2^160) := by
  refine S2795.Security.twoTier_avg σ _ (fun e => (usable (F e)).card) (k := 2)
    (β := allowance n) ?_ ?_ (fun e => universal_expense _ (a e) n hhi)
    (pool_tail σ F hf false) (pool_tail σ F hf true)
  · intro e h
    have ha := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < poolSize false) h)
    obtain ⟨w,o,he⟩ := hk e ha
    rw [he]
    exact (main_from_tables ha h w o (a e) n hlo hhi d t hd hr hh hp).trans (to_allowance n hlo).1
  · intro e h
    have ha := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < poolSize true) h)
    obtain ⟨w,o,he⟩ := hk e ha
    rw [he]
    exact (weak_from_table ha h w o (a e) n hlo hhi hr).trans (to_allowance n hlo).2

open S2795.Transfer (calls calls_bind calls_pure calls_hQuery calls_map experiment IdealSecure)
open S2795.Scheme (seqM)
open S2769 (nGrps grpCalls grpLeaves)
open Contest (ask chainM buildLeafM leavesM keygenIdeal makeTopM idealProgram sizes)

theorem seq_calls (h : Hash) {α : Type} (f : ℕ → OracleComp HashSpec α) :
    ∀ n i, calls h (seqM f n i) = ∑ j ∈ Finset.range n, calls h (f (i+j))
  | 0,_ => rfl
  | n+1,i => by
    rw [seqM,calls_bind,calls_bind,calls_pure,seq_calls h f n (i+1),Finset.sum_range_succ']
    simp only [Nat.add_zero,Nat.zero_add,Nat.add_comm,Nat.add_left_comm]

theorem walk_calls (h : Hash) (p : Pos) (c : ℕ) (xs : List Node) :
    ∀ k j a, calls h (HT.walkM ask p 3 c xs k j a) = k
  | 0,_,_ => rfl
  | k+1,j,a => by
    rw [HT.walkM,calls_bind,ask,calls_hQuery,walk_calls h p c xs k,Nat.add_comm]

theorem chain_calls (h : Hash) (p : Pos) (co ds : List ℕ) (xs : List Node) (c : ℕ) :
    calls h (chainM p 3 co ds xs c) = 42 := by
  simp only [chainM,if_true,Contest.sparseM,calls_bind,walk_calls,calls_pure]

theorem leaf_calls (h : Hash) (p : Pos) (co ds : List ℕ) :
    calls h (buildLeafM p 3 co ds) = 925 := by
  simp only [buildLeafM,calls_bind,seq_calls,chain_calls,ask,calls_hQuery,calls_pure,
    Finset.sum_const,Finset.card_range,smul_eq_mul]
  rfl

theorem top_calls (h : Hash) (seed : Seed) (p : Pos) :
    calls h (leavesM seed p 3 []) = 381547 := by
  simp only [leavesM,Contest.coeffsM,calls_bind,seq_calls,leaf_calls,ask,calls_hQuery,
    calls_pure,Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.zero_add,Nat.add_zero,Nat.mul_one]
  have hr (f : ℕ → ℕ) (n : ℕ) :
      (∑ j ∈ Finset.range n, f j) = ((List.range n).map f).sum := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,List.range_succ,ih]; simp
  rw [hr]
  decide +kernel

theorem key_floor (h : Hash) (sk : SecretKey) : 381547 ≤ calls h (idealProgram .keygen sk) := by
  change 381547 ≤ calls h (some <$> keygenIdeal sk)
  rw [calls_map,keygenIdeal,calls_bind,makeTopM,calls_bind,top_calls]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem below_floor (adv : Adversary sizes) (n : ℕ) (hn : n < 381547) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ n | experiment idealProgram adv] = 0 :=
  S2795.Transfer.security_below_keygen_of idealProgram 381547 key_floor adv n hn

/-- The reduction can spend an extra 10⁻⁴ per query in units of 2⁻¹²⁷
on the remaining root and site charges, in addition to the bias and cap. -/
noncomputable def reductionPrice (n : ℕ) (v : ENNReal) :=
  ENNReal.ofReal (1 + 1 / 2^80) *
    (v + ENNReal.ofReal ((n : ℝ) / (10000 * 2^127))) + ENNReal.ofReal (1 / 2^145)

theorem reduction_total (n : ℕ) (hn : 380688 ≤ n) :
    reductionPrice n ((1 + 2 * ENNReal.ofReal (1 / 2^24)) * allowance n +
      2 * ENNReal.ofReal (1 / 2^160)) ≤ (n : ENNReal) / 2^SECURITY_BITS := by
  have hl : (380688 : ℝ) ≤ n := by exact_mod_cast hn
  have h : ENNReal.ofReal ((n : ℝ) / 2^127) = (n : ENNReal) / 2^SECURITY_BITS := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat,SECURITY_BITS]
  rw [← h,reductionPrice,allowance,← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The remaining middle-budget simulation obligation, separate from the
three numerical certificates. The adversary can depend on the full planted
environment. The joint failure estimate is required for that same law. -/
def PlantedReduction : Prop :=
  ∀ (adv : Adversary sizes) (n : ℕ), 381547 ≤ n → n ≤ 2^127 →
    ∃ (Ω : Type) (σ : ProbComp Ω) (F : Ω → Set KeyLeaf) (P : Ω → Prm Counter Digest)
      (a : Ω → Adv Counter Message Digest),
      FailureLaw σ F ∧ (∀ e, LiveKey (F e) (P e)) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ n | experiment idealProgram adv] ≤
        reductionPrice n (expectedValue σ (fun e => keyExpense (P e) (a e) n))

/-- Conditional assembly only. All four hypotheses require independent proofs. -/
theorem secure_of_reduction (hs : PlantedReduction) (d t : ℕ) (hd : 0 < d)
    (hr : MeanTable) (hh : PathTable d t) (hp : PairTable d t) : IdealSecure idealProgram := by
  intro adv n _
  by_cases hlo : n < 381547
  · rw [below_floor adv n hlo]
    exact zero_le
  by_cases hhi : n ≤ 2^127
  · obtain ⟨Ω,σ,F,P,a,hf,hk,h⟩ := hs adv n (Nat.le_of_not_lt hlo) hhi
    have hn : 380688 ≤ n := by omega
    have e := average_expense σ F P a hf hk n hn hhi d t hd hr hh hp
    refine h.trans (le_trans ?_ (reduction_total n hn))
    exact add_le_add (mul_le_mul' le_rfl (add_le_add e le_rfl)) le_rfl
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)),one_mul]
    exact_mod_cast (Nat.lt_of_not_le hhi).le

open Contest.Retry (FreshAt Own)
open S2795.Budgets (RCache roRun roRun_preserves_fresh)
open Contest (counterM cachedTreeM Saved)

/-- A sweep uses one representative per leaf. The inputs may depend
on all previously sampled answers. The output retains the oracle cache. -/
inductive LeafWork
  | bottom (p : Pos) (args : RCache → Node × (Node × Node))
  | upper (p : Pos) (l : ℕ) (hl : l < 3)
      (args : RCache → Seed × Contest.Saved × List ℕ × Node)

def workPos : LeafWork → Pos
  | .bottom p _ | .upper p _ _ _ => p

def workLevel : LeafWork → Fin 4
  | .bottom .. => 0
  | .upper _ l hl _ => ⟨l+1,by omega⟩

def workKey (j : LeafWork) := owner (workLevel j) (workPos j)
def unused (j : LeafWork) := FreshAt (workPos j) (workLevel j).val

def failing {α : Type} (x : Option α × RCache) := (x.1.isNone,x.2)

noncomputable def workDraw (j : LeafWork) (c : RCache) : ProbComp (Bool × RCache) :=
  match j with
  | .bottom p a => failing <$> roRun (counterM p (a c).1 (a c).2) c
  | .upper p l _ a =>
    failing <$> roRun (cachedTreeM (a c).1 p l (a c).2.1 (a c).2.2.1 (a c).2.2.2) c

theorem work_failure (j : LeafWork) (c : RCache) (h : unused j c) :
    Pr[fun x => x.1 = true | workDraw j c] ≤ ENNReal.ofReal (failureRate (workKey j).1) := by
  cases j with
  | bottom p a =>
    simp only [workDraw,probEvent_map,Function.comp_def,failing,Option.isNone_iff_eq_none]
    rw [show (workKey (.bottom p a)).1 = 0 from rfl,rate_bottom]
    exact Contest.Counter.counter_failure p _ _ c
      (fun _ _ => h _ (Own.word 0 _ _ _ (by decide)))
  | upper p l hl a =>
    simp only [workDraw,probEvent_map,Function.comp_def,failing,Option.isNone_iff_eq_none]
    rw [rate_upper _ (show 0 < l+1 by omega)]
    exact Contest.Offers.cached_failure _ p hl _ _ _ c (Contest.Retry.FreshAt.layer hl h)

theorem disjoint_work {j k : LeafWork} (hne : workKey j ≠ workKey k) {q : Query}
    (hj : Own (workPos j) (workLevel j).val q) (hk : Own (workPos k) (workLevel k).val q) :
    False :=
  hne (Prod.ext (Fin.ext (hj.unique hk).1) (hj.unique hk).2)

theorem work_unused {j k : LeafWork} (hne : workKey j ≠ workKey k) {c : RCache}
    (h : unused k c) (x : Bool × RCache) (hx : x ∈ support (workDraw j c)) : unused k x.2 := by
  intro q hq
  cases j with
  | bottom p a =>
    rw [workDraw,support_map,Set.mem_image] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact roRun_preserves_fresh (Contest.Retry.counter_only ..)
      (fun hj => disjoint_work hne hj hq) c (h q hq) y hy
  | upper p l hl a =>
    rw [workDraw,support_map,Set.mem_image] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact roRun_preserves_fresh (Contest.Retry.cached_only _ p hl _ _ _)
      (fun hj => hj.elim hq.not_plain (fun hv => disjoint_work hne hv hq)) c (h q hq) y hy

abbrev SweepState := Set KeyLeaf × RCache

def recordWork (k : KeyLeaf) (x : Bool × RCache) (y : SweepState) : SweepState :=
  ({i | if i = k then x.1 = true else i ∈ y.1},y.2)

noncomputable def sweep : List LeafWork → RCache → ProbComp SweepState
  | [],c => pure (∅,c)
  | j :: js,c => workDraw j c >>= fun x => recordWork (workKey j) x <$> sweep js x.2

def Ready (js : List LeafWork) (c : RCache) :=
  (js.map workKey).Nodup ∧ ∀ j ∈ js, unused j c

theorem rest_ready {j : LeafWork} {js : List LeafWork} {c : RCache}
    (h : Ready (j :: js) c) {x : Bool × RCache} (hx : x ∈ support (workDraw j c)) :
    Ready js x.2 := by
  obtain ⟨hn,ha⟩ := List.nodup_cons.mp h.1
  refine ⟨ha,fun k hk => work_unused (fun he => hn ?_) (h.2 k (List.mem_cons_of_mem _ hk)) x hx⟩
  exact List.mem_map.mpr ⟨k,hk,he.symm⟩

/-- A sweep of actual signing searches, all using a single lazy oracle.
Every subset of failures pays the product of its own rates, even when
the partial tree inputs are chosen after the preceding searches. -/
theorem sweep_law (js : List LeafWork) (c : RCache) (h : Ready js c) :
    FailureLaw (sweep js c) Prod.fst := by
  induction js generalizing c with
  | nil =>
    intro s
    by_cases he : s = ∅
    · rw [he,Finset.prod_empty]
      exact probEvent_le_one
    obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr he
    rw [sweep]
    refine (probEvent_eq_zero ?_).le.trans zero_le
    rintro x hx hf
    rw [support_pure,Set.mem_singleton_iff] at hx
    subst x
    exact hf k hk
  | cons j js ih =>
    intro s
    rw [sweep]
    have tail (x : Bool × RCache) (hx : x ∈ support (workDraw j c)) :
        Pr[fun y => ∀ k ∈ s, k ∈ y.1 | recordWork (workKey j) x <$> sweep js x.2] ≤
          ∏ k ∈ s.erase (workKey j), ENNReal.ofReal (failureRate k.1) := by
      rw [probEvent_map]
      refine (probEvent_mono ?_).trans (ih _ (rest_ready h hx) (s.erase (workKey j)))
      intro y _ hy k hk
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
      exact (if_neg hne : (if k = workKey j then x.1 = true else k ∈ y.1) = _).mp (hy k hm)
    by_cases hj : workKey j ∈ s
    · rw [← Finset.mul_prod_erase s _ hj]
      refine (probEvent_bind_le_probEvent_mul (fun x hx _ => tail x hx) ?_).trans
        (mul_le_mul' (work_failure j c (h.2 j List.mem_cons_self)) le_rfl)
      intro x _ hx
      rw [probEvent_map]
      refine probEvent_eq_zero fun y _ hy => hx ?_
      have hm : if workKey j = workKey j then x.1 = true else workKey j ∈ y.1 := hy _ hj
      rwa [if_pos rfl] at hm
    · simp only [Finset.erase_eq_of_notMem hj] at tail
      exact probEvent_bind_le_of_forall_le tail

theorem extend_failures {Ω Env : Type} {σ : ProbComp Ω} {τ : Ω → ProbComp Env}
    {F : Ω → Set KeyLeaf} {G : Env → Set KeyLeaf}
    (h : FailureLaw σ F) (hg : ∀ w, ∀ e ∈ support (τ w), G e ⊆ F w) :
    FailureLaw (σ >>= τ) G :=
  fun s => (probEvent_bind_le_probEvent fun w _ hw =>
    probEvent_eq_zero fun e he ha => hw fun k hk => hg w e he (ha k hk)).trans (h s)

abbrev LeafIndex := (l : Fin 4) × Fin (leavesAt l)

def positionAt (x : LeafIndex) : Pos :=
  ⟨x.2.val * HT.span x.1.val,by
    have h : 0 < HT.span x.1.val := (HT.span_mul _ x.1.isLt).1
    exact (Nat.mul_lt_mul_of_pos_right x.2.isLt h).trans_le (Nat.div_mul_le_self _ _)⟩

structure LeafInputs where
  bottom : Pos → RCache → Node × (Node × Node)
  upper : Pos → ℕ → RCache → Seed × Contest.Saved × List ℕ × Node

def workAt (a : LeafInputs) (x : LeafIndex) : LeafWork :=
  match h : x.1.val with
  | 0 => .bottom (positionAt x) (a.bottom (positionAt x))
  | l+1 => .upper (positionAt x) l (by have := x.1.isLt; omega) (a.upper (positionAt x) l)

def suffix (x : LeafIndex) : KeyLeaf := (x.1,x.2.val)

theorem suffix_injective : Function.Injective suffix := by
  rintro ⟨l,i⟩ ⟨k,j⟩ h
  simp only [suffix,Prod.mk.injEq] at h
  obtain ⟨rfl,e⟩ := h
  rw [Fin.ext e]

theorem workAt_key (a : LeafInputs) (x : LeafIndex) : workKey (workAt a x) = suffix x := by
  have hp : workPos (workAt a x) = positionAt x := by unfold workAt; split <;> rfl
  have hl : workLevel (workAt a x) = x.1 := by
    unfold workAt
    split <;> apply Fin.ext <;> simp only [workLevel] <;> omega
  rw [workKey,hp,hl]
  exact Prod.ext rfl (Nat.mul_div_cancel _ (HT.span_mul _ x.1.isLt).1)

noncomputable def allWork (a : LeafInputs) : List LeafWork :=
  (Finset.univ : Finset LeafIndex).toList.map (workAt a)

theorem distinct_work (a : LeafInputs) : ((allWork a).map workKey).Nodup := by
  rw [allWork,List.map_map,show workKey ∘ workAt a = suffix from funext (workAt_key a)]
  exact Finset.nodup_toList _ |>.map suffix_injective

theorem every_owner (a : LeafInputs) (p : Pos) (l : Fin 4) :
    owner l p ∈ (allWork a).map workKey := by
  have he : positions = leavesAt l * HT.span l.val := by revert l; decide +kernel
  let i : Fin (leavesAt l) := ⟨Contest.Retry.key p l.val,by
    rw [Contest.Retry.key,Nat.div_lt_iff_lt_mul (HT.span_mul _ l.isLt).1,← he]
    exact p.isLt⟩
  rw [allWork,List.map_map]
  exact List.mem_map.mpr ⟨⟨l,i⟩,Finset.mem_toList.mpr (Finset.mem_univ _),workAt_key _ _⟩

abbrev Starts := Seed → Option Contest.Top → LeafInputs
abbrev TreeState := Seed × Option Contest.Top × SweepState

noncomputable def treeDraw (seeds : ProbComp Seed) (args : Starts) : ProbComp TreeState := do
  let seed ← seeds
  let y ← roRun (makeTopM seed) ∅
  let z ← sweep (allWork (args seed y.1)) y.2
  pure (seed,y.1,z)

def treeFailures (u : TreeState) := u.2.2.1

theorem after_top (seed : Seed) (a : LeafInputs) {y : Option Contest.Top × RCache}
    (hy : y ∈ support (roRun (makeTopM seed) ∅)) : Ready (allWork a) y.2 := by
  refine ⟨distinct_work a,fun j _ q hq => ?_⟩
  exact roRun_preserves_fresh
    (Contest.Retry.from_top seed _ _ (workLevel j).isLt hq) (fun h => h rfl) ∅ rfl y hy

/-- All four levels of the actual leaf searches can share the lazy oracle
left by keygen's top tree. This includes both outcomes of the top search. -/
theorem tree_law (seeds : ProbComp Seed) (args : Starts) :
    FailureLaw (treeDraw seeds args) treeFailures := by
  intro s
  rw [treeDraw]
  refine probEvent_bind_le_of_forall_le fun seed _ => ?_
  refine probEvent_bind_le_of_forall_le fun y hy => ?_
  exact extend_failures (τ := fun z => pure (seed,y.1,z)) (G := treeFailures)
    (sweep_law _ _ (after_top seed (args seed y.1) hy))
    (by intro z u hu; rw [support_pure,Set.mem_singleton_iff] at hu; subst u; exact Set.Subset.rfl) s

/-- On a key with no usable leaf the detached game may be arbitrary.
The unconditional cap already accounts for the whole weak tail. -/
noncomputable def forKey (F : Set KeyLeaf) (t : Pos → Carry) (other : ProbComp Bool) :
    Prm Counter Digest := by
  classical
  exact if ha : (usable F).Nonempty then det ha t other
    else det (A := {origin}) (Finset.singleton_nonempty _) t other

theorem forKey_live (F : Set KeyLeaf) (t : Pos → Carry) (other : ProbComp Bool) :
    LiveKey F (forKey F t other) := by
  intro ha
  exact ⟨t,other,dif_pos ha⟩

/-- At zero or one donor there is no loss in either histogram. -/
theorem short_count (p : Pos) (l : List (Fin routes)) (hl : l.length ≤ 1) :
    ∑ a, pathMass (localTape p l) p a = l.length := by
  classical
  rw [← coverage_count]
  cases l with
  | nil => simp [localTape,covL,covered,histAt]
  | cons a l =>
    have he : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst l
    simp [localTape,singleton_coverage]
    have he : (Finset.univ.filter fun x => a = x) = {a} := by ext; simp [eq_comm]
    rw [he,Finset.card_singleton]

theorem unit_edge (sd : List Digest) (p : Pos) (a : PathID) (h : pathMass sd p a = 1) :
    pathEdge (pathCell sd p a) = 1 := by
  have hp : 0 < pathMass sd p a := h.symm ▸ Nat.zero_lt_one
  have he : (rankCount^10)^32 < 2^(pathCell sd p a+10) * pathMass sd p a ^ 32 :=
    (path_bin_spec _ 10 hp (by decide)).2
  rw [h,one_pow,mul_one,pow_add] at he
  have hu : 2^pathCell sd p a * pathEdge (pathCell sd p a)^32 ≤ (rankCount^10)^32 :=
    (edge_spec (by decide : 0 < 32)).1
  have hl := (pathCell_spec sd p hp).2
  by_contra hn
  have ht : 2 ≤ pathEdge (pathCell sd p a) := by omega
  exact (hu.trans_lt he).not_ge (Nat.mul_le_mul_left _
    ((by decide : (2:ℕ)^10 ≤ 2^32).trans (Nat.pow_le_pow_left ht _)))

theorem short_bins (sd : List Digest) (p : Pos) (h : ∑ a, pathMass sd p a ≤ 1)
    (f : ℕ → ℕ) (hz : f 0 = 0) :
    binSum sd p f = ∑ a, f (pathMass sd p a) ∧
    (∑ a, f (pathMass sd p a)) = f 1 * ∑ a, pathMass sd p a := by
  have hm (a : PathID) : pathMass sd p a ≤ 1 :=
    le_trans (Finset.single_le_sum (f := pathMass sd p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)) h
  rw [binSum,hist_exact sd p (fun k => f (pathEdge k)),Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun a _ => ?_
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hm a) with ha|ha
    · simp [ha,hz]
    · simp [ha,unit_edge sd p a ha]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hm a) with ha|ha <;> simp [ha,hz]

theorem short_late (sd : List Digest) (p : Pos) (h : ∑ a, pathMass sd p a ≤ 1)
    (d t : ℕ) : clippedBins sd p d t = 0 := by
  have hb := (short_bins sd p h (fun n => n^2) (by decide)).2
  have hc := split_pairs (pathMass sd p)
  have hw : latePair (pathMass sd p) = 0 := by
    simp only [one_pow,one_mul] at hb
    have ht : (∑ a, pathMass sd p a)^2 ≤ ∑ a, pathMass sd p a := by
      rw [sq]; exact (Nat.mul_le_mul_right _ h).trans (Nat.one_mul _).le
    omega
  apply Finset.sum_eq_zero
  intro a ha
  rw [hist9_exact sd p a (fun k => min (d^2*(pre9 sd p a^2 * pairEdge k)) (t^2))]
  refine Finset.sum_eq_zero fun bc hbc => ?_
  split
  · rename_i hp
    have he : pathMass sd p (path9 a bc.1) * pathMass sd p (path9 a bc.2) ≤ 0 := by
      rw [← hw,latePair]
      exact le_trans (Finset.single_le_sum (f := fun x : End9 × End9 =>
          pathMass sd p (path9 a x.1) * pathMass sd p (path9 a x.2)) (fun _ _ => Nat.zero_le _) hbc)
        (Finset.single_le_sum (f := fun i => ∑ x ∈ off9,
          pathMass sd p (path9 i x.1) * pathMass sd p (path9 i x.2)) (fun _ _ => Nat.zero_le _) ha)
    rw [pair_mass9] at he
    have hz : pre9 sd p a ^ 2 = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (Nat.le_mul_of_pos_right _ hp) he)
    simp [hz]
  · rfl

theorem short_upper (d t : ℕ) (p : Pos) (l : List (Fin routes)) (hl : l.length ≤ 1) :
    pathUpper d t p l = tierFrac (heavy d t 1 * l.length) (d*routes) ∧
    pairUpper d t p l = tierFrac (diag d t 1 * l.length) ((d*routes)^2) := by
  let sd := localTape p l
  have he := short_count p l hl
  have h := he.le.trans hl
  have hd := short_bins sd p h (diag d t) (by simp [diag,light])
  have hf := short_bins sd p h (heavy d t) (by simp [heavy])
  have hc : ∑ a, clipped sd p d t a = light d t 1 * l.length :=
    (short_bins sd p h (light d t) (by simp [light])).2.trans (congrArg _ he)
  have hp := split_pairs (clipped sd p d t)
  have hx : ∑ a, clipped sd p d t a ^ 2 = diag d t 1 * l.length := hd.2.trans (congrArg _ he)
  rw [hc,hx,mul_pow,show l.length^2 = l.length by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with h|h <;> simp [h]] at hp
  have hz : earlyPair (clipped sd p d t) = 0 := by unfold diag at hp; omega
  have hh : l.length ≤ 27 := by omega
  refine ⟨?_,?_⟩
  · rw [pathUpper,if_pos hh,hf.1,hf.2,he]
  · simp only [pairUpper,if_pos hh,short_late sd p h,hz,hd.1,hd.2,he,add_zero,sd]

theorem short_row (d t q : ℕ) (hq : q ≤ 1) :
    pathRow origin d t q = tierFrac (heavy d t 1 * q) (d*routes) ∧
    rowAvg origin q (pairUpper d t) = tierFrac (diag d t 1 * q) ((d*routes)^2) := by
  have he (a : Donors q) := short_upper d t origin (List.ofFn a)
    (by rwa [List.length_ofFn])
  rw [pathRow,if_pos (by omega : q ≤ 27)]
  simp only [List.length_ofFn] at he
  simp only [rowAvg,fun a => (he a).1,fun a => (he a).2,S2795.Cen.ev_const,and_self]

def PathRest (d t : ℕ) :=
  (maxLoad 1 * tierFrac (heavy d t 1) (d*routes) +
    (∑ q ∈ Finset.Ico 2 81, maxLoad q * pathRow origin d t q) +
    tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 23505 (10^39)) ∧
  (maxLoad 1 * (tierFrac 1 2200 * tierFrac (heavy d t 1) (d*routes)) +
    (∑ q ∈ Finset.Ico 2 81, maxLoad q * (tierFrac q 2200 * pathRow origin d t q)) +
    tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 2379 (10^40))

def PairRest (d t : ℕ) :=
  maxLoad 1 * tierFrac (diag d t 1) ((d*routes)^2) +
    (∑ q ∈ Finset.Ico 2 28, maxLoad q * rowAvg origin q (pairUpper d t)) ≤
      tierFrac 46122 (10^61)

theorem extend_path {d t : ℕ} (h : PathRest d t) : PathTable d t := by
  refine ⟨?_,?_⟩
  · rw [← Finset.sum_range_add_sum_Ico _ (by decide : 2 ≤ 81),
      Finset.sum_range_succ,Finset.sum_range_one,(short_row d t 0 (by decide)).1,
      (short_row d t 1 le_rfl).1,Nat.mul_zero,Nat.mul_one,
      show tierFrac 0 (d*routes) = 0 by simp [tierFrac],mul_zero,zero_add]
    exact h.1
  · rw [← Finset.sum_range_add_sum_Ico _ (by decide : 2 ≤ 81),
      Finset.sum_range_succ,Finset.sum_range_one,(short_row d t 0 (by decide)).1,
      (short_row d t 1 le_rfl).1,Nat.mul_zero,Nat.mul_one,
      show tierFrac 0 (d*routes) = 0 by simp [tierFrac],mul_zero,mul_zero,zero_add]
    exact h.2

theorem extend_pair {d t : ℕ} (h : PairRest d t) : PairTable d t := by
  rw [PairTable,← Finset.sum_range_add_sum_Ico _ (by decide : 2 ≤ 28),
    Finset.sum_range_succ,Finset.sum_range_one,(short_row d t 0 (by decide)).2,
    (short_row d t 1 le_rfl).2,Nat.mul_zero,Nat.mul_one,
    show tierFrac 0 ((d*routes)^2) = 0 by simp [tierFrac],mul_zero,zero_add]
  exact h

/-- Bin 764 is 23.875 bits. Bracket its integer endpoint by two
consecutive powers without enumerating the range in edge. -/
def waterCut : ℕ := 370150608313519499900607

theorem edge_bracket {k t : ℕ} (ht : t ≤ rankCount^10) (hl : 2^k*t^32 ≤ (rankCount^10)^32)
    (hu : (rankCount^10)^32 < 2^k*(t+1)^32) : pathEdge k = t := by
  unfold pathEdge
  refine le_antisymm ?_ (edge_upper ht hl)
  by_contra! h
  have hb := (edge_spec (cap := rankCount^10) (den := (rankCount^10)^32)
    (k := k) (by decide : 0 < 32)).1
  exact hu.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans hb)

theorem waterCut_eq : pathEdge 764 = waterCut :=
  edge_bracket (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem at_waterCut :
    (PathRest 1 waterCut ↔
      ((∑ q ∈ Finset.Ico 2 81, maxLoad q * pathRow origin 1 waterCut q) +
        tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 23505 (10^39)) ∧
      ((∑ q ∈ Finset.Ico 2 81, maxLoad q * (tierFrac q 2200 * pathRow origin 1 waterCut q)) +
        tierFrac (GateC.Renewal.over80 false) (2^180 * 10^42) ≤ tierFrac 2379 (10^40))) ∧
    (PairRest 1 waterCut ↔
      maxLoad 1 * tierFrac 1 (routes^2) +
        (∑ q ∈ Finset.Ico 2 28, maxLoad q * rowAvg origin q (pairUpper 1 waterCut)) ≤
          tierFrac 46122 (10^61)) := by
  simp only [PathRest,PairRest,show heavy 1 waterCut 1 = 0 by decide,
    show diag 1 waterCut 1 = 1 by decide,one_mul,show tierFrac 0 routes = 0 by simp [tierFrac],
    mul_zero,zero_add,iff_self,and_self]

/-- A sufficient simulation bound with no separate key-law hypothesis.
Further draws may retain the set of failed suffixes or shrink it. -/
def TreeSimulation : Prop :=
  ∀ (adv : Adversary sizes) (n : ℕ), 381547 ≤ n → n ≤ 2^127 →
    ∃ (seeds : ProbComp Seed) (args : Starts) (Ω : Type) (next : TreeState → ProbComp Ω)
      (F : Ω → Set KeyLeaf) (t : Ω → Pos → Carry) (other : Ω → ProbComp Bool)
      (a : Ω → Adv Counter Message Digest),
      (∀ w, ∀ e ∈ support (next w), F e ⊆ treeFailures w) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ n | experiment idealProgram adv] ≤
        reductionPrice n (expectedValue (treeDraw seeds args >>= next)
          (fun e => keyExpense (forKey (F e) (t e) (other e)) (a e) n))

theorem planted_of_tree (h : TreeSimulation) : PlantedReduction := by
  intro adv n hlo hhi
  obtain ⟨seeds,args,Ω,next,F,t,other,a,hf,hp⟩ := h adv n hlo hhi
  exact ⟨Ω,treeDraw seeds args >>= next,F,fun e => forKey (F e) (t e) (other e),a,
    extend_failures (tree_law seeds args) hf,fun e => forKey_live (F e) (t e) (other e),hp⟩

theorem secure_of_tree (hs : TreeSimulation) (d t : ℕ) (hd : 0 < d)
    (hr : MeanTable) (hh : PathRest d t) (hp : PairRest d t) : IdealSecure idealProgram :=
  secure_of_reduction (planted_of_tree hs) d t hd hr (extend_path hh) (extend_pair hp)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier
