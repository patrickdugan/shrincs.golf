import ShrincsGolfCandidate.Match.Tapered.CodeWMeanComb
import WaterClear
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
attribute [local irreducible] Route.ofRank
noncomputable section
def layerAt (l v : ℕ) := Finset.univ.filter fun y : PathID => loc y l = v

theorem layerAt_card (t v : ℕ) (ht : t ≤ 39) :
    (layerAt (10+t) v).card ≤ 2^39 := by
  have hm := (MeanComb.pos_le_path origin t v ht).trans (marginal_step_rat (Nat.zero_le t) ht)
  rw [marginal_zero] at hm
  have hc : ((layerAt (10+t) v).card : ℚ) / 2^50 ≤ (2:ℚ)^39 / 2^50 :=
    hm.trans (by norm_num)
  exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℚ)<2^50)).mp hc

def near (x : PathID) (l : ℕ) : Finset ℕ :=
  let a := loc x l
  {a, jump l a, jump l (jump l a), prev l a, prev l (prev l a)}

theorem near_card (x : PathID) (l : ℕ) : (near x l).card ≤ 5 := by
  unfold near
  dsimp
  iterate 4 refine (Finset.card_insert_le ..).trans (Nat.succ_le_succ ?_)
  simp

def forbidden (x : PathID) : Finset PathID :=
  (Finset.range 39).biUnion fun t => (near x (10+t)).biUnion (layerAt (10+t))

theorem cover_card {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (k : ℕ) (h : ∀ a ∈ s, (f a).card ≤ k) : (s.biUnion f).card ≤ s.card * k := by
  refine Finset.card_biUnion_le.trans ?_
  simpa only [Finset.sum_const,smul_eq_mul] using (Finset.sum_le_sum h)

theorem forbidden_card (x : PathID) : (forbidden x).card ≤ 195 * 2^39 := by
  refine le_trans (cover_card _ _ (5*2^39) ?_) (by rw [Finset.card_range]; decide)
  intro t ht
  refine le_trans (cover_card _ _ (2^39) ?_) (Nat.mul_le_mul_right _ (near_card ..))
  exact fun v _ => layerAt_card t v (Nat.le_of_lt (Finset.mem_range.mp ht))

attribute [local irreducible] near layerAt forbidden
set_option maxHeartbeats 60000 in
theorem away {x y : PathID} (h : y ∉ forbidden x) {l : ℕ} (hl : 10 ≤ l) (hu : l < 49) :
    loc y l ∉ near x l := by
  intro ha
  refine h ?_
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [forbidden,Finset.mem_biUnion,layerAt,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨t,Finset.mem_range.mpr (by omega),?_⟩
  exact ⟨_,ha,rfl⟩

theorem separate {x y : PathID} (h : y ∉ forbidden x) : Apart x y ∧ Apart y x := by
  have back {a b l : ℕ} (ha : a < RING_M) (hb : b < RING_M) (he : a = jump l b) :
      b = prev l a := jump_inj hb (prev_lt ..) (he.symm.trans (jump_prev ha l).symm)
  constructor <;> intro l hl hu <;> have hn := away h hl hu <;> simp [near] at hn
  · exact ⟨hn.1,hn.2.1,hn.2.2.1⟩
  · refine ⟨Ne.symm hn.1,fun he => hn.2.2.2.1 (back (index_lt ..) (index_lt ..) he),fun he => ?_⟩
    have h1 := back (index_lt ..) (jump_lt ..) he
    exact hn.2.2.2.2 (back (prev_lt ..) (index_lt ..) h1.symm)
end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
