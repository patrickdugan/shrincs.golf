import WaterSmall

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
attribute [local irreducible] known Route.blocks Route.unrank

theorem path_ident {x y : PathID}
    (h : ∀ l ≤ 49, (pathOf origin x).index l = (pathOf origin y).index l) : x = y := by
  let r := pathOf origin x
  let t := pathOf origin y
  have hr : r.root = t.root := by
    have he : r.root.toNat = t.root.toNat := h 0 (by decide)
    cases a : r.root <;> cases b : t.root <;> simp [a,b] at he ⊢
  have hb : r.branch = t.branch := by
    funext l
    by_cases hl : l < 49
    · have he := h (l+1) hl
      rw [Route.index,Route.index,h l (by omega)] at he
      exact child_inj t l he
    · simp [r,t,pathOf,Route.ofRank,hl]
  have hd : r.depth = t.depth := by
    have hz (z : PathID) : (packChoices z 0).val / 2^50 = 0 := by
      simp only [packChoices, Fin.val_zero,Nat.mul_zero,Nat.add_zero]
      exact Nat.div_eq_of_lt z.isLt
    simp only [r,t,pathOf,Route.ofRank,hz]
  have extR (r t : Route) (hp : r.pos = t.pos) (hr : r.root = t.root)
      (hb : r.branch = t.branch) (hd : r.depth = t.depth) : r = t := by
    cases r; cases t
    simp only [Route.mk.injEq]
    exact ⟨hp,hr,hb,hd⟩
  have eq : r = t := extR _ _ rfl hr hb hd
  exact congrArg Prod.fst (choice_bijective.1 (a₁:=(x,0)) (a₂:=(y,0)) (Route.ofRank_inj eq).2)

theorem sole_support (a : Donors q) (hq : 0 < q) (x : PathID)
    (h : ∀ d, (eChoice.symm (a d)).1 = x)
    (y : PathID) (hy : 0 < pathMass (tapeOf a) origin y) : y = x := by
  have hs : pathSet origin (fun _ : Fin q => x) = {pathOf origin x} := by
    ext t
    exact ⟨fun ⟨_,e⟩ => e.symm, fun e => ⟨⟨0,hq⟩,(show t = pathOf origin x from e).symm⟩⟩
  have ht : histAt (tapeOf a) origin = sampleSet origin a := by
    rw [tapeOf,localTape,List.map_ofFn]
    exact sample_history origin a
  rw [pathMass,← count_path] at hy
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hy
  have hc := (Finset.mem_filter.mp hz).2
  change covered (histAt (tapeOf a) origin) (Route.ofRank origin (packChoices y z)) at hc
  rw [ht] at hc
  symm
  apply path_ident
  intro l hl
  have hk := (known_sampleSet_iff origin a (fun _ => x) (fun d => (h d).symm) l _).mp
    (covered_path hc l hl)
  rw [hs,index_same (paths_same origin y z).1 (paths_same origin y z).2] at hk
  exact one_path _ hl hk

def Lone (sd : List Digest) (x : PathID) :=
  ∀ y : PathID, 0 < pathMass sd origin y → y = x

theorem lone_sum {sd : List Digest} {x : PathID} (h : Lone sd x)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ y, f (pathMass sd origin y) = f (pathMass sd origin x) := by
  refine Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => ?_
  rw [Nat.eq_zero_of_not_pos (fun e => hy (h y e)),hf]

theorem lone_bin {sd : List Digest} {x : PathID} (h : Lone sd x) (f : ℕ → ℕ) :
    binSum sd origin f = if 0 < pathMass sd origin x then f (pathEdge (pathCell sd origin x)) else 0 := by
  rw [binSum,hist_exact sd origin (fun k => f (pathEdge k))]
  refine Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => ?_
  exact if_neg (fun e => hy (h y e))

theorem lone_pair (a : Donors q) {x : PathID} (h : Lone (tapeOf a) x) :
    pairScore q a ≤ waterCut^2 := by
  let sd := tapeOf a
  have he := split_pairs (pathMass sd origin)
  have hi : (∑ y, pathMass sd origin y) = pathMass sd origin x :=
    lone_sum h id rfl
  have hj : (∑ y, pathMass sd origin y ^ 2) = pathMass sd origin x ^ 2 :=
    lone_sum h (fun z => z^2) (by decide)
  rw [hi,hj] at he
  have hl := late_le sd
  have hr := early_le sd
  have hb : binSum sd origin (diag 1 waterCut) ≤ waterCut^2 := by
    rw [lone_bin h]
    split
    · exact Nat.pow_le_pow_left (min_le_right _ _) 2
    · exact Nat.zero_le _
  change binSum sd origin (diag 1 waterCut) + clippedBins sd origin 1 waterCut +
    earlyPair (clipped sd origin 1 waterCut) ≤ _
  omega

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
