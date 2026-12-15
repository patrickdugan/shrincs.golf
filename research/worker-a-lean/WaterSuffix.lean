import WaterPotential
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

/-- Only the last three five-slot blocks need to be forced. -/
def TailApart (x y : PathID) : Prop :=
  ∀ l, 35 ≤ l → l < 49 →
    loc y l ≠ loc x l ∧ loc y l ≠ jump l (loc x l) ∧ loc y l ≠ jump l (jump l (loc x l))

def TailClear (ps : Paths q) : Prop :=
  ∀ i j, i ≠ j → TailApart (ps i) (ps j)

variable {ps : Paths q} {x : PathID} {l : ℕ}

theorem tail_parent (h : TailClear ps) (i j : Fin q) (hl : 35 ≤ l) (hu : l < 49)
    (b c : Bool) (he : child l (loc (ps i) l) b = child l (loc (ps j) l) c) : i = j := by
  by_contra hn
  obtain ⟨h0,h1,_⟩ := h i j hn l hl hu
  have h2 := (h j i (Ne.symm hn) l hl hu).2.1
  have ai := child_ring (show 10 ≤ l by omega) (index_lt (routeAt (ps i)) l)
  have aj := child_ring (show 10 ≤ l by omega) (index_lt (routeAt (ps j)) l)
  unfold loc at he
  cases b <;> cases c
  · rw [ai.1,aj.1] at he; exact h0 he.symm
  · rw [ai.1,aj.2] at he; exact h2 he
  · rw [ai.2,aj.1] at he; exact h1 he.symm
  · rw [ai.2,aj.2] at he
    exact h0 (jump_inj (index_lt ..) (index_lt ..) he).symm

theorem tail_direct (h : TailClear ps) (hl : 35 ≤ l) (hu : l ≤ 49) {v : ℕ}
    (hk : known (pathSet origin ps) l v) : ∃ d, loc (ps d) l = v := by
  have ho : onPath (pathSet origin ps) l v := by
    induction hu using Nat.decreasingInduction generalizing v with
    | self => simpa only [known,Nat.sub_self,knownRev] using hk
    | of_succ r hr ih =>
      by_contra hn
      have hx {w} : ¬extra (pathSet origin ps) (r+1) w :=
        fun he => he.2 (ih (by omega) he.1)
      obtain ⟨ha,hb⟩ := extra_sources (by omega) hr (S:=pathSet origin ps) (v:=v) ⟨hk,hn⟩
      obtain ⟨_,⟨i,rfl⟩,hi⟩ := ha.resolve_right hx
      obtain ⟨_,⟨j,rfl⟩,hj⟩ := hb.resolve_right hx
      have hv := known_lt hk
      have ei : loc (ps i) r = prev r v := hi
      have ej : loc (ps j) r = jump r v := hj
      have hij : i ≠ j := by
        rintro rfl
        exact combRing.external_parents_ne r hv (ei.symm.trans ej)
      apply (h i j hij r hl hr).2.2
      rw [ei,ej,jump_prev hv]
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := ho
  exact ⟨i,hi⟩

theorem tail_track (h : TailClear ps) (hx : x ∈ targets ps) :
    ∃ i, ∀ l, 35 ≤ l → l ≤ 49 → loc (ps i) l = loc x l := by
  obtain ⟨i,hi⟩ := tail_direct h (l:=35) le_rfl (by decide) (target_known hx _ (by decide))
  refine ⟨i,fun l hl hu => ?_⟩
  induction l, hl using Nat.le_induction with
  | base => exact hi
  | succ l hl ih =>
    have hp := ih (by omega)
    obtain ⟨j,hj⟩ := tail_direct h (by omega) hu (target_known hx _ hu)
    have hij : i = j := by
      apply tail_parent h i j hl (by omega) ((routeAt x).branch l) ((routeAt (ps j)).branch l)
      rw [hp]
      exact hj.symm
    rw [hij]
    exact hj

theorem tail_forces (h : TailClear ps) (hx : x ∈ targets ps) (b : Fin 10) (hb : 7 ≤ b.val) :
    Forced (instrument ps x b) := by
  obtain ⟨i,hi⟩ := tail_track h hx
  refine ⟨i,fun u => ?_⟩
  let l := 5*b.val + u.val
  have hl : 35 ≤ l := by unfold l; omega
  have hu : l ≤ 49 := by unfold l; omega
  have hp := hi l hl hu
  constructor
  · simp only [instrument,mcOf,decide_eq_false_iff_not]
    rintro ⟨hlt,hk⟩
    have hr : l < 49 := hlt
    obtain ⟨j,hj⟩ := tail_direct h (l:=l+1) (by omega) hr hk
    have hij : i = j := by
      apply tail_parent h i j hl hr (!(routeAt x).branch l) ((routeAt (ps j)).branch l)
      rw [hp]
      exact hj.symm
    subst j
    exact sibling_ne (routeAt x) l ((hi (l+1) (by omega) hr).symm.trans hj)
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    apply Finset.mem_singleton.mpr
    split at he
    · apply tail_parent h j i (l:=48) (by decide) (by decide)
        ((routeAt (ps j)).branch 48) ((routeAt (ps i)).branch 48)
      exact he.trans (hi 49 (by decide) le_rfl).symm
    · rename_i hn
      apply tail_parent h j i hl (by unfold l at *; omega)
        (!(routeAt (ps j)).branch l) (!(routeAt x).branch l)
      rw [hp]
      exact he

theorem tail_excluded (h : TailClear ps) : ¬pathRisk ps := by
  rintro ⟨_,x,hx,he⟩
  have hs : openBlocks ps x ⊆ Finset.univ.filter (fun b : Fin 10 => b.val < 7) := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge
      (fun hn => (Finset.mem_filter.mp hb).2 (tail_forces h hx b hn))⟩
  exact (by decide : ¬8 ≤ (Finset.univ.filter (fun b : Fin 10 => b.val < 7)).card)
    (he.trans (Finset.card_le_card hs))

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
