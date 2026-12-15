import WaterAt
namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}


open Classical
noncomputable section

def livePair (ps : Paths q) (g : EndCost) (x y : PathID) :=
  if x ∈ targets ps ∧ y ∈ targets ps then twoAt ps g x y else 0

theorem clear_early (sd : List Digest) (x y : PathID)
    (h : pathMass sd origin x = 0 ∨ pathMass sd origin y = 0) :
    early (view2 sd x y) = 0 := by
  rw [raw_size,raw_size] at h
  change min (size10 (record sd x)) waterCut * min (size10 (record sd y)) waterCut = 0
  rcases h with h | h <;> simp [h]

theorem clear_late (sd : List Digest) (s : Start9) (e f : End9)
    (h : pathMass sd origin (path9 s e) = 0 ∨ pathMass sd origin (path9 s f) = 0) :
    late (view2 sd (path9 s e) (path9 s f)) = 0 := by
  have hm (b : End9) : pathMass sd origin (path9 s b) =
      pre9 sd origin s * count5 (record sd (path9 s b) 9) := by
    rw [raw_size,size10,Fin.prod_univ_castSucc,raw_pre sd s b]
    rfl
  rw [hm,hm] at h
  unfold late
  have hp : pre (leftSide (view2 sd (path9 s e) (path9 s f))) = pre9 sd origin s :=
    (raw_pre sd s e).symm
  simp only [hp,view2]
  simp only [Nat.mul_eq_zero] at h
  rcases h with (h|h)|(h|h) <;> simp [h]

theorem livePair_eq (ps : Paths q) (x y : PathID) (g : EndCost) (f : Readings → ℕ)
    (he : finalValue g = f) (hz : ∀ sd : List Digest,
      pathMass sd origin x = 0 ∨ pathMass sd origin y = 0 → f (view2 sd x y) = 0) :
    livePair ps g x y = ∑ z : Tape q, f (view2 (sdAt ps z) x y) := by
  rw [livePair,twoAt_eq,he]
  split
  · rfl
  · rename_i hn
    symm
    refine Finset.sum_eq_zero fun z _ => hz _ ?_
    by_cases hx : x ∈ targets ps
    · exact Or.inr (zero_outside ps z y (fun hy => hn ⟨hx,hy⟩))
    · exact Or.inl (zero_outside ps z x hx)

def lateAt (ps : Paths q) :=
  ∑ s : Start9, ∑ e ∈ off9, livePair ps lastCost (path9 s e.1) (path9 s e.2)

def earlyAt (ps : Paths q) :=
  ∑ st ∈ unequal Start9, ∑ e : End9, ∑ f : End9,
    livePair ps firstCost (path9 st.1 e) (path9 st.2 f)

theorem lateAt_eq (ps : Paths q) :
    lateAt ps = ∑ z : Tape q, clippedBins (sdAt ps z) origin 1 waterCut := by
  have he (sd : List Digest) : clippedBins sd origin 1 waterCut =
      ∑ s : Start9, ∑ e ∈ off9, late (view2 sd (path9 s e.1) (path9 s e.2)) := by
    unfold clippedBins
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [one_pow,one_mul]
    rw [hist9_exact sd origin s (fun k => min (pre9 sd origin s ^ 2 * pairEdge k) (waterCut^2))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [raw_pre sd s e.1]
    simp only [late,pairFast_eq]
    rfl
  simp_rw [he]
  conv_rhs => rw [Finset.sum_comm]
  unfold lateAt
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => livePair_eq ps _ _ _ _ lastCost_eq
    (fun sd => clear_late sd s e.1 e.2)

theorem earlyAt_eq (ps : Paths q) :
    earlyAt ps = ∑ z : Tape q, earlyPair (clipped (sdAt ps z) origin 1 waterCut) := by
  have he (sd : List Digest) : earlyPair (clipped sd origin 1 waterCut) =
      ∑ st ∈ unequal Start9, ∑ e : End9, ∑ f : End9,
        early (view2 sd (path9 st.1 e) (path9 st.2 f)) := by
    unfold earlyPair partial9
    refine Finset.sum_congr rfl fun st _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [clipped,light,one_mul,raw_size]
    rfl
  simp_rw [he]
  conv_rhs => rw [Finset.sum_comm]
  unfold earlyAt
  refine Finset.sum_congr rfl fun st _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => livePair_eq ps _ _ _ _ firstCost_eq
    (fun sd => clear_early sd _ _)

def pairAt (ps : Paths q) :=
  (∑ x ∈ targets ps, oneAt ps 3270 (diag 1 waterCut) x) + lateAt ps + earlyAt ps

theorem pairAt_eq (ps : Paths q) :
    pairAt ps = ∑ z : Tape q, pairScore q (unpack ps z) := by
  rw [pairAt,one_sum _ _ _ zero_diag,lateAt_eq,earlyAt_eq,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  rfl

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
