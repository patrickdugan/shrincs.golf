import WaterSuffix
import WaterTailNum
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
noncomputable section
attribute [local irreducible] known Route.blocks Route.ofRank

open TailNum
def tail_forbidden (x : PathID) : Finset PathID :=
  (Finset.range 14).biUnion fun t => (near x (35+t)).biUnion (layerAt (35+t))

theorem tail_forbidden_card (x : PathID) : (tail_forbidden x).card ≤ 70 * 2^39 := by
  refine le_trans (cover_card _ _ (5*2^39) ?_) (by rw [Finset.card_range]; decide)
  intro t ht
  refine le_trans (cover_card _ _ (2^39) ?_) (Nat.mul_le_mul_right _ (near_card ..))
  intro v _
  have hu := Finset.mem_range.mp ht
  rw [show 35+t = 10+(25+t) by omega]
  exact layerAt_card (25+t) v (by omega)

attribute [local irreducible] near layerAt tail_forbidden
set_option maxHeartbeats 60000 in
theorem tail_away {x y : PathID} (h : y ∉ tail_forbidden x) {l : ℕ} (hl : 35 ≤ l) (hu : l < 49) :
    loc y l ∉ near x l := by
  intro ha
  refine h ?_
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [tail_forbidden,Finset.mem_biUnion,layerAt,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨t,Finset.mem_range.mpr (by omega),?_⟩
  exact ⟨_,ha,rfl⟩

theorem tail_separate {x y : PathID} (h : y ∉ tail_forbidden x) : TailApart x y ∧ TailApart y x := by
  have back {a b l : ℕ} (ha : a < RING_M) (hb : b < RING_M) (he : a = jump l b) :
      b = prev l a := jump_inj hb (prev_lt ..) (he.symm.trans (jump_prev ha l).symm)
  constructor <;> intro l hl hu <;> have hn := tail_away h hl hu <;> simp [near] at hn
  · exact ⟨hn.1,hn.2.1,hn.2.2.1⟩
  · refine ⟨Ne.symm hn.1,fun he => hn.2.2.2.1 (back (index_lt ..) (index_lt ..) he),fun he => ?_⟩
    have h1 := back (index_lt ..) (jump_lt ..) he
    exact hn.2.2.2.2 (back (prev_lt ..) (index_lt ..) h1.symm)

def tail_safe (ps : Paths q) : Finset PathID :=
  Finset.univ \ Finset.univ.biUnion (fun i => tail_forbidden (ps i))

def tail_clean (n : ℕ) := Finset.univ.filter (TailClear (q:=n))

attribute [local irreducible] loc tail_safe
theorem tail_safe_size (ps : Paths q) : 2^50 - q*(70*2^39) ≤ (tail_safe ps).card := by
  have h := cover_card (Finset.univ : Finset (Fin q)) (fun i => tail_forbidden (ps i))
    (70*2^39) fun i _ => tail_forbidden_card (ps i)
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [tail_safe,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left h _

theorem tail_clear_cons (ps : Paths q) (h : TailClear ps) {x : PathID} (hx : x ∈ tail_safe ps) :
    TailClear (q:=q+1) (Fin.cons x ps) := by
  have hh (i : Fin q) := tail_separate (x:=ps i) (y:=x) (by
    rw [tail_safe,Finset.mem_sdiff,Finset.mem_biUnion] at hx
    exact fun hn => hx.2 ⟨i,Finset.mem_univ _,hn⟩)
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ] <;> intro hne
  · exact False.elim (hne rfl)
  · exact (hh _).2
  · exact (hh _).1
  · exact h _ _ (fun he => hne (congrArg Fin.succ he))

theorem tail_clean_step (n : ℕ) :
    (tail_clean n).card * (2^50 - n*(70*2^39)) ≤ (tail_clean (n+1)).card := by
  have hs : ∑ ps ∈ tail_clean n, (tail_safe ps).card ≤ (tail_clean (n+1)).card := by
    rw [tail_clean,tail_clean,Finset.card_filter,← (Fin.consEquiv (n:=n) (fun _ => PathID)).sum_comp,
      Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_filter]
    refine Finset.sum_le_sum fun ps _ => ?_
    split
    · rename_i hc
      rw [← Finset.card_filter]
      refine Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      exact tail_clear_cons ps hc hx
    · exact Nat.zero_le _
  refine le_trans ?_ hs
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum (s:=tail_clean n) (fun ps _ => tail_safe_size ps))

theorem tail_clean_count (n : ℕ) : guaranteed n ≤ (tail_clean n).card := by
  induction n with
  | zero =>
    rw [guaranteed,tail_clean]
    exact Finset.card_pos.mpr ⟨fun i => Fin.elim0 i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    rw [guaranteed]
    exact (Nat.mul_le_mul_right _ ih).trans (tail_clean_step n)

theorem tail_clear_min (n : ℕ) :
    minimum n ≤ ∑ a, retain TailClear ones n a := by
  rw [← (eDonors n).symm.sum_comp,Fintype.sum_prod_type]
  simp only [retain,Equiv.apply_symm_apply,ones,Finset.sum_const,Finset.card_univ,
    tapes,smul_eq_mul,← Finset.mul_sum,← Finset.card_filter]
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (tail_clean_count n)

theorem tail_covered :
    229426 * total ones ≤ 1000000 * total (retain TailClear ones) := by
  have h : weighted minimum ≤ total (retain TailClear ones) :=
    Finset.sum_le_sum fun n _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tail_clear_min n))
  refine le_trans ?_ (Nat.mul_le_mul_left _ h)
  rw [ones_value,weighted_eq,weighted_eq]
  exact coverage

theorem path_coverage : 229426 * total ones ≤ 1000000 * total (excluded pathRisk ones) := by
  refine tail_covered.trans (Nat.mul_le_mul_left _ (total_mono ?_))
  intro n _ a
  rw [retain,excluded]
  split
  · rename_i hc
    rw [if_neg (tail_excluded hc)]
  · exact Nat.zero_le _

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
