import ShrincsGolfCandidate.Match.Tapered.CodeWCovGame

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open Classical
set_option Elab.async false
set_option maxHeartbeats 340000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.index Route.sibling known
noncomputable section
variable {S : Set Route} {i d v t : ℕ}

def sites (S : Set Route) (i : ℕ) := (Finset.range RING_M).filter (known S i)

theorem mem_sites : v ∈ sites S i ↔ known S i v :=
  ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (known_lt h),h⟩⟩

theorem known_edge {i v : ℕ} (hi : i < 49) (h : known S i v) (b : Bool) :
    known S (i+1) (child i v b) ∨ cut S i (child i v b) 0 := by
  rcases (known_step hi).mp h with ⟨g,hg,rfl⟩|h
  · by_cases hb : b = g.branch i
    · rw [hb,← Route.index]
      left
      by_cases he : i+1=49
      · rw [he,known,Nat.sub_self,knownRev]
        exact ⟨g,hg,congrArg g.index he.symm⟩
      · exact (known_step (by omega)).mpr (.inl ⟨g,hg,rfl⟩)
    · have hn : b = !g.branch i := by cases b <;> cases he : g.branch i <;> simp [he] at hb ⊢
      exact Or.inr ⟨g,hg,by rw [hn,Route.sibling],Fin.zero_le _⟩
  · exact h.2 b


/-- The endpoint of d bits whose big-endian value is t. -/
def dest (i d t v : ℕ) :=
  combRing.addM v (combRing.mulM t (combRing.X (i+d-1)))

theorem dest_lt (i d t v : ℕ) : dest i d t v < RING_M :=
  combRing.addM_lt ..

theorem dest_left {w : ℕ} (hv : v < RING_M) (hw : w < RING_M)
    (h : dest i d t v = dest i d t w) : v = w :=
  combRing.addM_right_cancel hv hw _ h

theorem dest_right {w : ℕ} (ht : t < RING_M) (hw : w < RING_M)
    (h : dest i d t v = dest i d w v) : t = w := by
  unfold dest at h
  rw [combRing.addM_comm v,combRing.addM_comm v] at h
  have hh := combRing.addM_right_cancel (combRing.mulM_lt ..) (combRing.mulM_lt ..) _ h
  refine Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime ?_ hh) ht hw
  have hp : Nat.Prime combRing.M := by change Nat.Prime 2203; decide +kernel
  exact hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (combRing.X_ne_zero _)) (combRing.X_lt _))

theorem dest_step (hi : 10 ≤ i) (d t v : ℕ) (b : Bool) :
    dest i (d+1) (t*2+b.toNat) v = child (i+d) (dest i d t v) b := by
  have he : combRing.mulM (t*2) (combRing.X (i+d)) =
      combRing.mulM t (combRing.X (i+d-1)) := by
    conv => rhs; rw [← combRing.two_mul_X_succ, Nat.sub_add_cancel (by omega : 1 ≤ i+d),
      ← combRing.mulM_assoc]
    unfold GateC.PrimeRing3.mulM
    rw [Nat.mod_mul_mod]
  have h := child_ring (by omega : 10 ≤ i+d) (dest_lt i d t v)
  cases b
  · rw [h.1]
    simp only [dest,show i+(d+1)-1=i+d by omega,Bool.toNat_false,add_zero,he]
  · rw [h.2]
    simp only [dest,show i+(d+1)-1=i+d by omega,Bool.toNat_true,
      ← combRing.addM_mulM_X,he,combRing.one_mulM,Nat.mod_eq_of_lt (combRing.X_lt _),
      combRing.addM_assoc]

def keep (S : Set Route) (i d t : ℕ) :=
  (sites S i).filter fun v => known S (i+d) (dest i d t v)

variable (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)
include hs in
theorem keep_step (hi : 10 ≤ i) (hu : i+d < 49) (t : ℕ) (b : Bool) :
    (keep S i d t).card ≤ (keep S i (d+1) (t*2+b.toNat)).card + B.card := by
  let f := dest i (d+1) (t*2+b.toNat)
  let bad := (sites S i).filter (fun v => cut S (i+d) (f v) 0)
  have hb : bad.card ≤ B.card := by
    refine le_trans ?_ (Finset.card_image_le (f:=fun g : Route => g.sibling (i+d)) (s:=B))
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      obtain ⟨g,hg,he,_⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨g,hs _ hg,he⟩
    · intro v hv w hw h
      exact dest_left (known_lt (mem_sites.mp (Finset.mem_filter.mp hv).1))
        (known_lt (mem_sites.mp (Finset.mem_filter.mp hw).1)) h
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ bad).trans
    (Nat.add_le_add_left hb _))
  intro v hv
  obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hv
  have h := known_edge hu hk b
  rw [← dest_step hi] at h
  exact Finset.mem_union.mpr (h.imp (fun h => Finset.mem_filter.mpr ⟨hm,h⟩)
    (fun h => Finset.mem_filter.mpr ⟨hm,h⟩))

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Spread
