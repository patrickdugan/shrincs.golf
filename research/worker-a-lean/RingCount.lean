import RingSpread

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

include hs in
theorem fixed_suffix (hi : 10 ≤ i) (hu : i+d ≤ 49) (ht : t < 2^d) :
    (sites S i).card ≤ (keep S i d t).card + d*B.card := by
  induction d generalizing t with
  | zero =>
    have h : t = 0 := by simp at ht; exact ht
    subst t
    rw [zero_mul,add_zero]
    apply Finset.card_le_card
    intro v hv
    have hh := mem_sites.mp hv
    have he : dest i 0 0 v = v := by
      simp only [dest,GateC.PrimeRing3.addM,GateC.PrimeRing3.mulM,zero_mul,Nat.zero_mod,add_zero]
      exact Nat.mod_eq_of_lt (known_lt hh)
    exact Finset.mem_filter.mpr ⟨hv,by rwa [he,add_zero]⟩
  | succ d ih =>
    rw [pow_succ] at ht
    have h := ih (by omega) (show t/2 < 2^d by omega)
    have hh := keep_step B hs hi (by omega : i+d<49) (t/2) (decide (t%2=1))
    have he : t/2*2 + (decide (t%2=1)).toNat = t := by
      by_cases h : t%2=1 <;> simp [h] <;> omega
    rw [he] at hh
    rw [Nat.succ_mul]
    omega

theorem total_keep (S : Set Route) (i : ℕ) (hd : d ≤ 11) :
    ∑ t ∈ Finset.range (2^d), (keep S i d t).card ≤
      (sites S i).card * (sites S (i+d)).card := by
  let A := sites S i
  let T := Finset.range (2^d)
  let f (v : ℕ) := T.filter fun t => known S (i+d) (dest i d t v)
  have hb (v : ℕ) (_ : v ∈ A) : (f v).card ≤ (sites S (i+d)).card := by
    have ht (t : ℕ) (h : t ∈ f v) : t < RING_M :=
      lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (by decide))
    exact Finset.card_le_card_of_injOn (fun t => dest i d t v)
      (fun t h => mem_sites.mpr (Finset.mem_filter.mp h).2)
      (fun t h w g => dest_right (ht t h) (ht w g))
  have he : (∑ t ∈ T, (keep S i d t).card) = ∑ v ∈ A, (f v).card := by
    simp only [keep,f,Finset.card_filter,A]
    rw [Finset.sum_comm]
  rw [he]
  simpa only [Finset.sum_const,smul_eq_mul,A] using Finset.sum_le_sum hb

include hs in
theorem spread (hi : 10 ≤ i) (hu : i+d ≤ 49) (hd : d ≤ 11) :
    2^d * (sites S i).card ≤ (sites S i).card * (sites S (i+d)).card +
      2^d * (d*B.card) := by
  have h := Finset.sum_le_sum (s:=Finset.range (2^d))
    (fun _ ht => fixed_suffix B hs hi hu (Finset.mem_range.mp ht))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_range,
    smul_eq_mul,smul_eq_mul] at h
  exact h.trans (Nat.add_le_add_right (total_keep _ _ hd) _)

include hs in
theorem back (hi : 10 ≤ i) (hu : i < 49) :
    (sites S i).card ≤ (sites S (i+1)).card + B.card := by
  have h := fixed_suffix B hs hi (by omega : i+1≤49) (by decide : 0<2^1)
  rw [one_mul] at h
  refine h.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)
  intro v hv
  have he := (Finset.mem_filter.mp hv).2
  have hv' := known_lt (mem_sites.mp (Finset.mem_filter.mp hv).1)
  have heq : dest i 1 0 v = v := by
    simp only [dest,GateC.PrimeRing3.addM,GateC.PrimeRing3.mulM,zero_mul,Nat.zero_mod,add_zero]
    exact Nat.mod_eq_of_lt hv'
  exact mem_sites.mpr (by rwa [heq] at he)

include hs in
theorem terminal : (sites S 49).card ≤ B.card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s:=B) (f:=fun g => g.index 49))
  intro v hv
  have h := mem_sites.mp hv
  rw [known,Nat.sub_self,knownRev] at h
  obtain ⟨g,hg,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨g,hs _ hg,rfl⟩

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Spread
