import WaterHistogram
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

def Aligned (e : Equiv.Perm (Fin q)) (a b : Channel q) : Prop :=
  a.mask = b.mask ∧ ∀ u i, i ∈ a.readers u ↔ e i ∈ b.readers u

variable {ps ts : Paths q} {e : Equiv.Perm (Fin q)} {a b a' b' : Channel q}

theorem align (h : counts ps = counts ts) (k : Fin 10) :
    ∃ e : Equiv.Perm (Fin q), ∀ x, Aligned e (instrument ps x k) (instrument ts x k) := by
  obtain ⟨e,he⟩ := block_perm h k
  refine ⟨e,fun x => ⟨?_,?_⟩⟩
  · funext u
    simp only [instrument, mcOf, known, same_known h]
  · intro u i
    have hi := congrFun (he i) u
    simp only [chunk,Prod.mk.injEq,loc,routeAt] at hi
    simp only [instrument,dOf,Finset.mem_filter,Finset.mem_univ,true_and]
    split
    · rename_i hh
      rw [hh] at hi
      rw [hi.1]
    · rw [hi.2]

theorem Aligned.live (h : Aligned e a b) : Live a ↔ Live b := by
  refine forall_congr' fun u => or_congr (by rw [h.1]) ?_
  exact move_exists e (h.2 u)

theorem Aligned.force (h : Aligned e a b) : Forced a ↔ Forced b := by
  refine move_exists e (fun i => forall_congr' fun u => and_congr (by rw [h.1]) ?_)
  constructor
  · rintro ha j hj
    obtain ⟨d,rfl⟩ := e.surjective j
    exact Finset.mem_singleton.mpr (congrArg e (Finset.mem_singleton.mp (ha ((h.2 u d).mpr hj))))
  · intro hb j hj
    exact Finset.mem_singleton.mpr (e.injective (Finset.mem_singleton.mp (hb ((h.2 u j).mp hj))))

theorem Aligned.limit (h : Aligned e a b) (v : Heights) (i : Fin q) :
    a.limit v i = b.limit v (e i) := by
  funext u
  simp only [Channel.limit,h.1,h.2]

theorem aligned_cdf (ha : Aligned e a a') (hb : Aligned e b b') (v w : Heights) :
    bothCDF a b v w = bothCDF a' b' v w := by
  unfold bothCDF
  apply ite_congr
  · simp only [Channel.compatible,ha.1,hb.1]
  · intro _
    conv_rhs => rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ => by rw [ha.limit,hb.limit]
  · exact fun _ => rfl

theorem aligned_count (ha : Aligned e a a') (hb : Aligned e b b') :
    bothCount a b = bothCount a' b' := by
  funext u
  simp only [bothCount,aligned_cdf ha hb]

theorem aligned_single (ha : Aligned e a a') :
    oneCount a = oneCount a' := by
  simp only [oneCount,aligned_cdf ha ha]

theorem aligned_tab (B : ℕ) (n : ℕ) (u v : Fin n → Channel q) (f : ℕ → ℕ)
    (h : ∀ i, oneCount (u i) = oneCount (v i)) :
    tabulate B n u f = tabulate B n v f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tabulate,tabulate,ih _ _ (fun i => h i.succ)]
    have he : bucket (u 0) = bucket (v 0) := by funext j; simp only [bucket,h 0]
    simp only [applyRow,he]

theorem same_oneAt (h : counts ps = counts ts) (B : ℕ) (f : ℕ → ℕ) (x : PathID) :
    oneAt ps B f x = oneAt ts B f x := by
  unfold oneAt
  refine congrArg (fun t => get t 0) (aligned_tab _ _ _ _ _ fun i => ?_)
  obtain ⟨_,he⟩ := align h i
  exact aligned_single (he x)

theorem same_twoAt (h : counts ps = counts ts) (g : EndCost) (x y : PathID) :
    twoAt ps g x y = twoAt ts g x y := by
  refine congrArg (fun w => step9 w g) (funext fun i => ?_)
  obtain ⟨_,he⟩ := align h i
  exact aligned_count (he x) (he y)

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
