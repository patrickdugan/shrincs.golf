import WaterRisk

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
attribute [local irreducible] known Route.blocks Route.ofRank
def routeAt (x : PathID) := pathOf origin x
def loc (x : PathID) (l : ℕ) := (routeAt x).index l
def Apart (x y : PathID) : Prop :=
  ∀ l, 10 ≤ l → l < 49 →
    loc y l ≠ loc x l ∧ loc y l ≠ jump l (loc x l) ∧ loc y l ≠ jump l (jump l (loc x l))
def Clear (ps : Paths q) : Prop :=
  ∀ i j, i ≠ j → Apart (ps i) (ps j)

variable {ps : Paths q} {x : PathID} {l : ℕ}

theorem clear_parent (h : Clear ps) (i j : Fin q) (hl : 10 ≤ l) (hu : l < 49)
    (b c : Bool) (he : child l (loc (ps i) l) b = child l (loc (ps j) l) c) : i = j := by
  by_contra hn
  obtain ⟨h0,h1,_⟩ := h i j hn l hl hu
  have h2 := (h j i (Ne.symm hn) l hl hu).2.1
  have ai := child_ring hl (index_lt (routeAt (ps i)) l)
  have aj := child_ring hl (index_lt (routeAt (ps j)) l)
  unfold loc at he
  cases b <;> cases c
  · rw [ai.1,aj.1] at he; exact h0 he.symm
  · rw [ai.1,aj.2] at he; exact h2 he
  · rw [ai.2,aj.1] at he; exact h1 he.symm
  · rw [ai.2,aj.2] at he
    exact h0 (jump_inj (index_lt ..) (index_lt ..) he).symm

theorem clear_direct (h : Clear ps) (hu : l ≤ 49) {v : ℕ} (hk : known (pathSet origin ps) l v) :
    ∃ d, loc (ps d) l = v := by
  have ho : onPath (pathSet origin ps) l v := by
    by_cases he : l = 49
    · subst l
      simpa only [known,Nat.sub_self,knownRev] using hk
    by_contra hn
    obtain ⟨r,hr,hr',w,hw,_,i,j,hij,hi,hj,_⟩ :=
      combined (fun d => routeAt (ps d)) (S:=pathSet origin ps) rfl
        ⟨l,by omega,v,hk,hn⟩
    have ei : loc (ps i) r = prev r w := hi
    have ej : loc (ps j) r = jump r w := hj
    apply (h i j hij r hr (by omega)).2.2
    rw [ei,ej,jump_prev hw]
  obtain ⟨_,⟨d,rfl⟩,he⟩ := ho
  exact ⟨d,he⟩

theorem target_slot (hx : x ∈ targets ps) (l : ℕ) (hl : l ≤ 49) :
    available (pathSet origin ps) (routeAt x) l 0 := by
  let i : Fin 10 := ⟨l/5,by omega⟩
  let u : Fin 5 := ⟨l%5,by omega⟩
  have he : 5*i.val + u.val = l := by simp only [i,u]; omega
  have hv := (Finset.mem_filter.mp hx).2 i u
  simp only [instrument,mcOf,dOf,he,decide_eq_true_eq,Finset.filter_nonempty_iff] at hv
  rw [available]
  split
  · rename_i h
    rw [h] at hv
    rcases hv with ⟨hh,_⟩|⟨d,_,hd⟩
    · omega
    · exact ⟨_,⟨d,rfl⟩,by simpa only [if_true,routeAt] using hd,Fin.zero_le _⟩
  · rename_i h
    rcases hv with ⟨_,hh⟩|⟨d,_,hd⟩
    · exact Or.inl hh
    · rw [if_neg h] at hd
      exact Or.inr ⟨_,⟨d,rfl⟩,hd,Fin.zero_le _⟩

theorem target_known (hx : x ∈ targets ps) (l : ℕ) (hl : l ≤ 49) :
    known (pathSet origin ps) l (loc x l) := by
  induction hl using Nat.decreasingInduction with
  | self =>
    have hh := target_slot hx 49 le_rfl
    rw [available,if_pos rfl] at hh
    obtain ⟨r,hr,he,_⟩ := hh
    rw [known,Nat.sub_self,knownRev]
    exact ⟨r,hr,he⟩
  | of_succ j hj ih =>
    refine (known_step hj).mpr (.inr ⟨(routeAt x).index_lt j,fun b => ?_⟩)
    by_cases he : b = (routeAt x).branch j
    · rw [he]
      exact Or.inl ih
    have he' : b = !(routeAt x).branch j := by
      cases b <;> cases h : (routeAt x).branch j <;> simp [h] at he ⊢
    rw [he']
    have hv := target_slot hx j (by omega)
    rw [available,if_neg (by omega)] at hv
    exact hv


theorem target_eq (h : Clear ps) (hx : x ∈ targets ps) : ∃ i, x = ps i := by
  obtain ⟨i,hi⟩ := clear_direct h (l:=10) (by decide) (target_known hx 10 (by decide))
  have hs (l : ℕ) (hl : 10 ≤ l) (hu : l ≤ 49) : loc (ps i) l = loc x l := by
    induction l, hl using Nat.le_induction with
    | base => exact hi
    | succ l hl ih =>
      have hp := ih (by omega)
      obtain ⟨j,hj⟩ := clear_direct h hu (target_known hx _ hu)
      have hij : i = j := by
        apply clear_parent h i j hl (by omega) ((routeAt x).branch l) ((routeAt (ps j)).branch l)
        rw [hp]
        exact hj.symm
      rw [hij]
      exact hj
  have hp (j : ℕ) (hj : j ≤ 10) : loc (ps i) j = loc x j := by
    induction hj using Nat.decreasingInduction with
    | self => exact hi
    | of_succ j hj ih =>
      unfold loc
      rw [← prefix_parent hj (routeAt (ps i)) ((routeAt (ps i)).branch j),
          ← prefix_parent hj (routeAt x) ((routeAt x).branch j)]
      exact congrArg (· / 2) ih
  exact ⟨i,(path_ident fun l hl => if he : l ≤ 10 then hp _ he else hs _ (by omega) hl).symm⟩

theorem few_targets (h : Clear ps) : (targets ps).card ≤ q := by
  have he : targets ps ⊆ Finset.univ.image ps := by
    intro x hx
    obtain ⟨i,rfl⟩ := target_eq h hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact (Finset.card_le_card he).trans (Finset.card_image_le.trans_eq
    (Finset.card_univ.trans (Fintype.card_fin _)))


theorem clear_forces (h : Clear ps) (i : Fin q) (b : Fin 10) (hb : 2 ≤ b.val) :
    Forced (instrument ps (ps i) b) := by
  refine ⟨i,fun u => ?_⟩
  let l := 5*b.val + u.val
  have hl : 10 ≤ l := by unfold l; omega
  have hu : l ≤ 49 := by unfold l; omega
  constructor
  · simp only [instrument,mcOf,decide_eq_false_iff_not]
    rintro ⟨hlt,hk⟩
    obtain ⟨j,hj⟩ := clear_direct h hlt hk
    have hij : i = j :=
      clear_parent h i j hl hlt (!(routeAt (ps i)).branch l) ((routeAt (ps j)).branch l) hj.symm
    subst j
    exact sibling_ne _ _ hj
  · intro j hj
    have he := (Finset.mem_filter.mp hj).2
    apply Finset.mem_singleton.mpr
    split at he
    · exact clear_parent h j i (l:=48) (by decide) (by decide)
        ((routeAt (ps j)).branch 48) ((routeAt (ps i)).branch 48) he
    · rename_i hn
      exact clear_parent h j i hl (by unfold l at *; omega)
        (!(routeAt (ps j)).branch l) (!(routeAt (ps i)).branch l) he

theorem few_open (h : Clear ps) (hx : x ∈ targets ps) :
    (openBlocks ps x).card ≤ 2 := by
  obtain ⟨i,rfl⟩ := target_eq h hx
  have hs : openBlocks ps (ps i) ⊆ ({0,1} : Finset (Fin 10)) := by
    intro b hb
    have ht : b.val < 2 := by
      by_contra! hn
      exact (Finset.mem_filter.mp hb).2 (clear_forces h i b hn)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hs).trans (by decide)

theorem clear_excluded (h : Clear ps) (hq : q ≤ 32) : ¬ pathRisk ps ∧ ¬ pairRisk ps := by
  constructor
  · rintro ⟨_,x,hx,ho⟩
    have := few_open h hx
    omega
  · exact fun hh => hh.2.not_ge (room_low ps ((few_targets h).trans (by omega))
      (fun _ hx => (few_open h hx).trans (by decide)))

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
