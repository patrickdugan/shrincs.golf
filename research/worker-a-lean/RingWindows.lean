import RingCount

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Spread
open Classical
set_option Elab.async false
set_option maxHeartbeats 340000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.index Route.sibling known
noncomputable section
variable {S : Set Route} {i d v t : ℕ}

variable (B : Finset Route) (hs : ∀ g ∈ S, g ∈ B)

variable {j : ℕ}

/-- Descendants of cuts made during a window of j steps. -/
def fringe (i : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => (B.image fun g => g.sibling (i+j)) ∪
      (((fringe i j) ×ˢ (Finset.univ : Finset Bool)).image
        fun a => child (i+j) a.1 a.2)

theorem fringe_size (i j : ℕ) : (fringe B i j).card ≤ (2^j-1)*B.card := by
  induction j with
  | zero => simp [fringe]
  | succ j ih =>
    rw [fringe]
    refine (Finset.card_union_le ..).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    rw [show 2^(j+1)-1 = 1+(2^j-1)*2 by
      rw [pow_succ]; have := Nat.two_pow_pos j; omega,add_mul,one_mul,mul_right_comm _ 2]
    omega

def arrival (S : Set Route) (i j : ℕ) := sites S (i+j) ∪ fringe B i j

theorem arrival_size (S : Set Route) (i j : ℕ) :
    (arrival B S i j).card ≤ (sites S (i+j)).card + (2^j-1)*B.card :=
  (Finset.card_union_le ..).trans (Nat.add_le_add_left (fringe_size B i j) _)

include hs in
theorem onward (hu : i+j < 49) (h : v ∈ arrival B S i j) (b : Bool) :
    child (i+j) v b ∈ arrival B S i (j+1) := by
  rw [arrival,fringe]
  rcases Finset.mem_union.mp h with h|h
  · rcases known_edge hu (mem_sites.mp h) b with he|⟨g,hg,he,_⟩
    · exact Finset.mem_union.mpr (.inl (mem_sites.mpr he))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
        (.inl (Finset.mem_image.mpr ⟨g,hs _ hg,he⟩))))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
      (Finset.mem_image.mpr ⟨(v,b),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩))))

def survive (S : Set Route) (i d j t : ℕ) :=
  (sites S i).filter fun v => dest i (d+j) t v ∈ arrival B S (i+d) j

include hs in
theorem roll (hi : 10 ≤ i) (hu : i+d+j ≤ 49) (ht : t < 2^(d+j)) :
    (sites S i).card ≤ (survive B S i d j t).card + d*B.card := by
  induction j generalizing t with
  | zero =>
    refine (fixed_suffix B hs hi hu ht).trans
      (Nat.add_le_add_right (Finset.card_le_card ?_) _)
    intro v hv
    obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv,Finset.mem_union.mpr (.inl (mem_sites.mpr hk))⟩
  | succ j ih =>
    rw [← Nat.add_assoc,pow_succ] at ht
    refine (ih (by omega) (show t/2 < 2^(d+j) by omega)).trans
      (Nat.add_le_add_right (Finset.card_le_card ?_) _)
    intro v hv
    obtain ⟨hv,hk⟩ := Finset.mem_filter.mp hv
    have he : t/2*2 + (decide (t%2=1)).toNat = t := by
      by_cases h : t%2=1 <;> simp [h] <;> omega
    have h := onward B hs (by omega : i+d+j<49) hk (decide (t%2=1))
    rw [Nat.add_assoc i d j,← dest_step hi,he] at h
    exact Finset.mem_filter.mpr ⟨hv,h⟩

theorem total_survive (S : Set Route) (i : ℕ) (hd : d+j ≤ 11) :
    ∑ t ∈ Finset.range (2^(d+j)), (survive B S i d j t).card ≤
      (sites S i).card * (arrival B S (i+d) j).card := by
  let A := sites S i
  let T := Finset.range (2^(d+j))
  let f (v : ℕ) := T.filter fun t => dest i (d+j) t v ∈ arrival B S (i+d) j
  have hb (v : ℕ) (_ : v ∈ A) : (f v).card ≤ (arrival B S (i+d) j).card := by
    have ht (t : ℕ) (h : t ∈ f v) : t < RING_M :=
      lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (by decide))
    exact Finset.card_le_card_of_injOn (fun t => dest i (d+j) t v)
      (fun t h => (Finset.mem_filter.mp h).2)
      (fun t h w g => dest_right (ht t h) (ht w g))
  have he : (∑ t ∈ T, (survive B S i d j t).card) = ∑ v ∈ A, (f v).card := by
    simp only [survive,f,Finset.card_filter,A]
    rw [Finset.sum_comm]
  rw [he]
  simpa only [Finset.sum_const,smul_eq_mul,A] using Finset.sum_le_sum hb

include hs in
theorem spread_wide (hi : 10 ≤ i) (hu : i+d+j ≤ 49) (hd : d+j ≤ 11) :
    2^(d+j) * (sites S i).card ≤ (sites S i).card * (arrival B S (i+d) j).card +
      2^(d+j) * (d*B.card) := by
  have h := Finset.sum_le_sum (s:=Finset.range (2^(d+j)))
    (fun _ ht => roll B hs hi hu (Finset.mem_range.mp ht))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_range,
    smul_eq_mul,smul_eq_mul] at h
  exact h.trans (Nat.add_le_add_right (total_survive B _ _ hd) _)

include hs in
theorem step {q n k : ℕ} (hi : 10 ≤ i) (hu : i+d+j ≤ 49) (hd : d+j = 11)
    (hq : B.card ≤ q) (hn : (sites S (i+d+j)).card ≤ n)
    (hc : n + (2^j-1)*q < 2048 ∧ (k+1)*(2048-(n+(2^j-1)*q)) > 2048*(d*q)) :
    (sites S i).card ≤ k := by
  have hr := spread_wide B hs hi hu hd.le
  rw [hd,show (2:ℕ)^11=2048 by decide] at hr
  have h1 := (arrival_size B S (i+d) j).trans (Nat.add_le_add hn (Nat.mul_le_mul_left _ hq))
  have h2 := hr.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h1)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)))
  by_contra! h
  have h3 := hc.2.trans_le (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_sub,Nat.mul_comm _ 2048] at h3
  omega

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Spread
