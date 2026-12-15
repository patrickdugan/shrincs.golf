import WaterLone

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {q : ℕ}

open Classical

def sameChannel : Channel 2 := ⟨fun _ => false, fun _ => Finset.univ⟩

theorem same_block : ∑ z : Words 2, count5 (sameChannel.level z) = 146734400 := by
  have hd : ∀ u : Fin 5, sameChannel.mask u = false →
      sameChannel.readers u ⊆ {0,1} ∧ (sameChannel.readers u).Nonempty := by
    intro u _
    exact ⟨by change (Finset.univ : Finset (Fin 2)) ⊆ {0,1}; decide +kernel, ⟨0,Finset.mem_univ _⟩⟩
  have he := Mean.cdf5_avgK_eq_E2 2 sameChannel.mask sameChannel.readers 0 1 (by decide) hd
  have hg : Mean.avgK 2 (fun X =>
      (cdf5 (Mean.blockHeight sameChannel.mask sameChannel.readers X) : ℚ) / rankCount) =
      (146734400 : ℚ) / (rankCount:ℚ)^3 := by
    refine he.trans ?_
    decide +kernel
  rw [Mean.avgK,← Finset.sum_div,div_div,← pow_succ'] at hg
  have hn := (div_left_inj' (by decide +kernel : (rankCount:ℚ)^3 ≠ 0)).mp hg
  have hcast : (∑ z : Words 2, (count5 (sameChannel.level z) : ℚ)) = 146734400 := hn
  exact_mod_cast hcast

noncomputable section

def clone (x : PathID) (z : Tape q) : Donors q :=
  (eDonors q).symm (fun _ => x,z)

theorem clone_lone (hq : 0 < q) (x : PathID) (z : Tape q) :
    Lone (tapeOf (clone x z)) x := by
  refine sole_support _ hq x fun d => ?_
  rw [← eDonors_fst,clone,Equiv.apply_symm_apply]

theorem clone_raw (x : PathID) (z : Tape 2) :
    raw (clone x z) = ∏ i : Fin 10, count5 (sameChannel.level (z i)) := by
  have hinst (i : Fin 10) :
      instrument (fun _ : Fin 2 => x) x i = sameChannel :=
    congrArg₂ Channel.mk (funext (repeated_mask x (by decide : 0 < 2) i))
      (funext (repeated_readers x i))
  have hf : raw (clone x z) = pathMass (tapeOf (clone x z)) origin x :=
    lone_sum (clone_lone (by decide) x z) id rfl
  rw [hf,raw_size,size10]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [clone,record_eq,hinst]

theorem two_raw (x : PathID) :
    ∑ z : Tape 2, raw (clone x z) = 146734400^10 := by
  simp_rw [clone_raw]
  rw [← Fintype.prod_sum (fun _ : Fin 10 => fun z : Words 2 => count5 (sameChannel.level z))]
  simp only [same_block,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem lone_path (a : Donors q) {x : PathID} (h : Lone (tapeOf a) x) :
    pathScore q a ≤ 2 * raw a := by
  have hf : raw a = pathMass (tapeOf a) origin x := lone_sum h id rfl
  change binSum (tapeOf a) origin (heavy 1 waterCut) ≤ _
  rw [hf,lone_bin h]
  split
  · rename_i hp
    have hb := (path_bin_spec (height (histAt (tapeOf a) origin) (pathOf origin x))
      10 hp (by decide)).2
    have he := (edge_spec (cap:=rankCount^10) (den:=(rankCount^10)^32)
      (k:=pathCell (tapeOf a) origin x) (by decide : 0 < 32)).1
    have hu : 2^pathCell (tapeOf a) origin x * pathEdge (pathCell (tapeOf a) origin x)^32 <
        2^(pathCell (tapeOf a) origin x+10) * pathMass (tapeOf a) origin x^32 := he.trans_lt hb
    rw [pow_add,mul_assoc] at hu
    have hn := (Nat.mul_lt_mul_left (by positivity : (0:ℕ) < 2^pathCell (tapeOf a) origin x)).mp hu
    rw [heavy,one_mul]
    apply (Nat.sub_le _ _).trans
    rw [← Nat.pow_le_pow_iff_left (by decide : (32:ℕ) ≠ 0),mul_pow]
    exact hn.le.trans (Nat.mul_le_mul_right _ (by decide))

  · exact Nat.zero_le _

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
