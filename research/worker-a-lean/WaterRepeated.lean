import WaterPair

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical
attribute [local irreducible] Route.ofRank known

theorem repeated_mask (x : PathID) (hq : 0 < q) (i : Fin 10) (u : Fin 5) :
    (instrument (fun _ : Fin q => x) x i).mask u = false := by
  have he : pathSet origin (fun _ : Fin q => x) = {pathOf origin x} := by
    ext t
    exact ⟨fun ⟨_,h⟩ => h.symm, fun h => ⟨⟨0,hq⟩,(show t = pathOf origin x from h).symm⟩⟩
  simp only [instrument,mcOf,he,decide_eq_false_iff_not]
  rintro ⟨hi,hk⟩
  exact sibling_ne _ _ (one_path _ hi hk)

theorem repeated_readers (x : PathID) (i : Fin 10) (u : Fin 5) :
    (instrument (fun _ : Fin q => x) x i).readers u = Finset.univ := by
  simp [instrument,dOf]

theorem repeated_CDF (x : PathID) (hq : 0 < q) (i : Fin 10) (v : Heights) :
    let c := instrument (fun _ : Fin q => x) x i
    (Finset.univ.filter fun z : Words q => c.level z ≤ v).card = (Mean.ltBoundDP v)^q := by
  let c := instrument (fun _ : Fin q => x) x i
  have hc : c.compatible v := by
    intro u hu
    rw [show c.mask u = false from repeated_mask x hq i u] at hu
    contradiction
  have hl (d : Fin q) : c.limit v d = v := by
    funext u
    simp only [Channel.limit,c,repeated_mask x hq,repeated_readers,Finset.mem_univ,if_true,
      Bool.false_eq_true,if_false]
  have hf : (Finset.univ.filter fun z : Words q => c.level z ≤ v).card = bothCDF c c v v := by
    rw [bothCDF_eq]
    congr 1
    ext z
    simp only [Finset.mem_filter,and_self]
  refine hf.trans ?_
  simp only [bothCDF,hc,and_self,if_true,hl,inf_idem,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

theorem repeated_eleven (x : PathID) (i : Fin 10) :
    let c := instrument (fun _ : Fin 11 => x) x i
    (Finset.univ.filter fun z : Words 11 => c.level z ≤ (fun _ => (6 : Fin 8))).card =
      65019051483642355507200000000000 := by
  refine (repeated_CDF x (by decide : 0 < 11) i (fun _ => 6)).trans ?_
  rw [show Mean.ltBoundDP (fun _ => 6) = 780 by decide +kernel]
  decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
