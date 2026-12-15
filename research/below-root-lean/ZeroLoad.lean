import ZeroMerge

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
open Contest
open Classical
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Route.index Route.sibling known

namespace ZeroMerge
variable {S : Set Route}

noncomputable section

def peak (p : Pos) {q : ℕ} (a : Donors q) :=
  ∃ d, saturated (localTape p (List.ofFn a)) d

theorem peak_bits (p : Pos) {q : ℕ} (a : Donors q) (ha : peak p a) :
    50 ≤ q ∧ ∃ b : Bool, ∀ i, (a i).val.testBit 0 = b := by
  obtain ⟨d,_,hl,hg⟩ := ha
  constructor
  · have ht := hl.trans (List.length_filter_le ..)
    simpa only [localTape,List.length_map,List.length_ofFn] using ht
  have he : p = d.1 := by
    have hr := List.length_pos_iff_exists_mem.mp (Nat.lt_of_lt_of_le (by decide : 0 < 50) hl)
    obtain ⟨g,hg'⟩ := hr
    obtain ⟨hu,hp⟩ := List.mem_filter.mp hg'
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
    exact of_decide_eq_true hp
  refine ⟨!d.route.root,fun i => ?_⟩
  have hm : (p,a i) ∈ traffic (localTape p (List.ofFn a)) d.1 :=
    List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨a i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩,decide_eq_true he⟩
  have hn : (a i).val.testBit 0 ≠ d.route.root := hg _ hm
  revert hn
  cases (a i).val.testBit 0 <;> cases d.route.root <;> decide

def allBits (q : ℕ) (b : Bool) :=
  Finset.univ.filter (fun a : Donors q => ∀ i, (a i).val.testBit 0 = b)

def halve (r : Fin routes) : Fin (routes/2) :=
  ⟨r.val/2,by have hr := r.isLt; have hev : routes = 2*(routes/2) := (by decide); omega⟩

theorem bit_count (q : ℕ) (b : Bool) : (allBits q b).card ≤ (routes/2)^q := by
  let f := fun a : Donors q => fun i => halve (a i)
  have hi : Set.InjOn f (allBits q b) := by
    intro a ha d hd had
    funext i
    have h : (a i).val / 2 = (d i).val / 2 := congrArg Fin.val (congrFun had i)
    have he := ((Finset.mem_filter.mp ha).2 i).trans ((Finset.mem_filter.mp hd).2 i).symm
    rw [Nat.testBit_zero,Nat.testBit_zero] at he
    apply Fin.ext
    simp at he
    omega
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans (by simp)

theorem peak_count (p : Pos) (q : ℕ) :
    (Finset.univ.filter (peak p (q:=q))).card ≤
      if 50 ≤ q then 2*(routes/2)^q else 0 := by
  split
  · refine (Finset.card_le_card (show Finset.univ.filter (peak p (q:=q)) ⊆ allBits q false ∪ allBits q true from ?_)).trans ?_
    · intro y hy
      obtain ⟨_,b,hb⟩ := peak_bits p y (Finset.mem_filter.mp hy).2
      cases b
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))
    · rw [two_mul]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add (bit_count ..) (bit_count ..))
  · rename_i h
    have hz : Finset.univ.filter (peak p (q:=q)) = ∅ := Finset.eq_empty_of_forall_notMem
      fun y hy => h (peak_bits p y (Finset.mem_filter.mp hy).2).1
    rw [hz, Finset.card_empty]
theorem peak_scaled (p : Pos) (q : ℕ) :
    (Finset.univ.filter (peak p (q:=q))).card * 2^q ≤
      if 50 ≤ q then 2*Fintype.card (Donors q) else 0 := by
  refine (Nat.mul_le_mul_right _ (peak_count p q)).trans ?_
  split
  · simp only [Donors,Fintype.card_fun,Fintype.card_fin,mul_assoc,← mul_pow]
    rw [show routes/2 * 2 = routes by decide]
  · rw [Nat.zero_mul]
end

end ZeroMerge
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
