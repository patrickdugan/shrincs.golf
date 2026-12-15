import ReadField

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
open ShrincsGolf Contest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] ftsRoundsM walk Route.index Route.sibling wire

variable {M : Type → Type} [Monad M] {call : Block → M Answer}
  (u v : Run call) (r : Route) (seed : Seed)

def beforeStage (k : Nat) : Prop :=
  ∀ s : Site, s.Valid → stage s < k → ∀ a b, u.out (call (wire s a b)) =
    v.out (call (wire s a b))

theorem earlier {j k : Nat} (h : beforeStage u v k) (hj : j ≤ k) :
    beforeStage u v j :=
  fun s hs ht => h s hs (Nat.lt_of_lt_of_le ht hj)

theorem row_width (i : Nat) : width i ≤ RING_M := by
  unfold width
  split
  · rename_i h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i+1 ≤ 11 by omega)) (by decide)
  · exact Nat.le_refl _

theorem walk_agree (s : Site) (hs : s.Valid) (ht : s.step = 0)
    (ho : s.op = 1 ∨ s.op = 2) (n : Nat) (hn : n ≤ 6) (x : Node)
    (h : beforeStage u v (stage s + n)) :
    u.out (walk call s n 0 x) = v.out (walk call s n 0 x) := by
  induction n with
  | zero => rw [walk,u.out_pure,v.out_pure]
  | succ k ih =>
    have he := ih (by omega) (earlier u v h (by omega))
    have hv : ({s with step := k}).Valid :=
      ⟨hs.1,hs.2.1,hs.2.2.1,by dsimp; omega⟩
    have hw := h _ hv (by rcases ho with ho|ho <;> simp [stage,ho,ht] <;> omega)
    rw [← u.walk_split s k 1,← v.walk_split s k 1,he,walk,u.out_bind,v.out_bind,
      walk,u.out_pure,walk,v.out_pure,Nat.zero_add,chainStep,hw]

def rowOutput (n j : Nat) :=
  ((u.out (ftsRoundsM call r seed n)).cells j).endpoint

def rowSite (n j : Nat) : Site :=
  if n = 0 then bottom r j else merge r (49-n) j

def rowArgs (n j : Nat) : Node × Node :=
  match n with
  | 0 =>
    let y := u.out (pairSeed call r seed (j/2))
    (u.out (walk call (terminal r j) 6 0
      ((y.extractLsb' (128*(j%2)) 128).setWidth 129)),0)
  | k+1 =>
    let get := fun b =>
      let i := child (48-k) j b
      u.out (walk call (incoming r (48-k+1) i) 6 0 (rowOutput u r seed k i))
    (get false,get true)

theorem row_eq_wire (n j : Nat) (hn : n < 49) (hj : j < width (49-n)) :
    rowOutput u r seed n j = reduce chainRadix (u.out (call
      (wire (rowSite r n j) (rowArgs u r seed n j).1 (rowArgs u r seed n j).2))) := by
  unfold rowOutput
  cases n with
  | zero =>
    change j < RING_M at hj
    have hd : j/2 < (RING_M+1)/2 := by omega
    rw [ftsRoundsM,u.out_bind,u.out_bind,u.out_pure]
    simp only [u.table_at _ hj,bottomCell,u.out_bind,u.out_pure,u.endpoint,
      u.table_at _ hd,rowSite,rowArgs,if_true]
  | succ k =>
    have he : 49-(k+1) = 48-k := by omega
    rw [he] at hj
    rw [ftsRoundsM,u.out_bind,u.out_bind,u.out_bind,u.out_pure]
    simp only [u.table_at _ hj,parentCell,u.out_bind,u.out_pure,
      u.table_at _ (child_lt hj _),u.endpoint,if_neg (by omega : 48-k ≠ 0),
      rowSite,rowArgs,rowOutput,he,Nat.succ_ne_zero,if_false]

theorem row_output_of_args (n j : Nat) (hn : n < 49) (hj : j < width (49-n))
    (args : beforeStage u v (14*n+7) → rowArgs u r seed n j = rowArgs v r seed n j)
    (h : beforeStage u v (14*n+8)) :
    rowOutput u r seed n j = rowOutput v r seed n j := by
  rw [row_eq_wire u r seed n j hn hj,row_eq_wire v r seed n j hn hj,
    args (earlier u v h (by omega))]
  have hj' := Nat.lt_of_lt_of_le hj (row_width _)
  rw [h (rowSite r n j)
    (by unfold rowSite; split <;> simp [bottom,merge,Site.Valid,hj'])
    (by unfold rowSite; split <;> simp [stage,bottom,merge] <;> omega)]

theorem row_args_agree (n j : Nat) (hn : n < 49) (hj : j < width (49-n))
    (h : beforeStage u v (14*n+7)) :
    rowArgs u r seed n j = rowArgs v r seed n j := by
  induction n generalizing j with
  | zero =>
    change j < RING_M at hj
    have hy := h (seeds r (j/2)) (by simp [seeds,Site.Valid]; omega) (by simp [stage,seeds])
    have hw := walk_agree u v (terminal r j) (by simp [terminal,Site.Valid,hj])
      rfl (Or.inr rfl) 6 (by decide) (u.out (pairSeed call r seed (j/2)) |>.extractLsb'
        (128*(j%2)) 128 |>.setWidth 129) (earlier u v h (by simp [stage,terminal]))
    simp only [rowArgs,hw]
    simp only [pairSeed,hy]
  | succ k ih =>
    have he : 49-(k+1) = 48-k := by omega
    rw [he] at hj
    have same (b : Bool) :=
      let i := child (48-k) j b
      have hi : i < width (48-k+1) := child_lt hj b
      have hi' : i < width (49-k) := by rw [show 49-k = 48-k+1 by omega]; exact hi
      have hm := Nat.lt_of_lt_of_le hi (row_width _)
      have hw := walk_agree u v (incoming r (48-k+1) i)
        (by simp [Site.Valid,incoming,hm] <;> omega) rfl (Or.inl rfl) 6 (by decide)
        (rowOutput u r seed k i) (earlier u v h (by simp [stage,incoming]; omega))
      have hr := row_output_of_args u v r seed k i (by omega) hi' (ih i (by omega) hi')
        (earlier u v h (by omega))
      hw.trans (congrArg (fun x => v.out (walk call (incoming r (48-k+1) i) 6 0 x)) hr)
    exact Prod.ext (same false) (same true)

#print axioms walk_agree
#print axioms row_eq_wire
#print axioms row_output_of_args
#print axioms row_args_agree
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.Adaptive
