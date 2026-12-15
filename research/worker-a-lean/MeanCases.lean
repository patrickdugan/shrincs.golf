import MeanFamilies

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
variable {q m : ℕ} (p : Pos) (x : PathID)

def quad (w : ℕ) : Family := ⟨10,w,8,[true,true,true,true],5,false⟩
def late (w : ℕ) (j : Fin 4) : Family := ⟨10,w+j.val,9,[true],10,true⟩
def pair (w : ℕ) : Family := ⟨10,w,9,[true,true],3,false⟩

def ordinary (i v : ℕ) : Family :=
  ⟨i+1,v,min (39-(i-9)) 9,[true],if i = 9 then 2 else 3,false⟩

def localCases (i v : ℕ) : Finset Family :=
  let w := 2^(10-(i+1))*v
  if i < 8 then insert (quad w) (Finset.univ.image (late w))
  else if i = 8 then {pair w}
  else {ordinary i v}

def deepCases (t : ℕ) : Finset Family :=
  ((Finset.univ : Finset (Fin 30 × Fin RING_M)).filter (fun r => t ≤ r.1.val)).image
    (fun r => ⟨10+r.1.val,r.2.val,10,[true],11,true⟩)

def casesAt (i v : ℕ) : Finset Family := localCases i v ∪ deepCases (i-9)

theorem pair_hit {S : Set Route} {v : ℕ} (h : ready S 9 10 v 0 [true,true]) :
    Family.hit S (pair v) := by
  obtain ⟨c,hc,ho,hlen,_⟩ := actual_tree S 9 10 v 0 [true,true] h
  exact ⟨by simp [Family.valid,pair], c,hc,⟨hlen (by decide),by simp [pair]⟩,ho⟩

theorem quad_hit {S : Set Route} {v : ℕ} (h : ready S 8 10 v 0 [true,true,true,true]) :
    Family.hit S (quad v) := by
  obtain ⟨c,hc,ho,hlen,_⟩ := actual_tree S 8 10 v 0 [true,true,true,true] h
  exact ⟨by simp [Family.valid,quad],c,hc,⟨hlen (by decide),by simp [quad]⟩,ho⟩

theorem late_hit {S : Set Route} {w : ℕ} (j : Fin 4) (hv : w + j.val < RING_M)
    (h : recover S 9 10 (w+j.val)) (hn : ¬ recover S 8 10 (w+j.val)) :
    Family.hit S (late w j) := by
  obtain ⟨c,hc,ho,hlen,hend⟩ := terminal_tree S 9 10 (w+j.val) 0 [true] (by decide)
    ((single_ready hv 9).mpr h) (fun r => hn ((single_ready hv 8).mp r))
  exact ⟨by simp [Family.valid,late],c,hc,⟨hlen,fun _ => hend⟩,ho⟩

theorem ordinary_hit {S : Set Route} {i v : ℕ} (hi : 9 ≤ i) (hi' : i < 47)
    (hv : v < RING_M) (h : recover S (min (39-(i-9)) 9) (i+1) v)
    (hb : i < 10 ∨ ¬ bothDirect S (i+1) v) :
    Family.hit S (ordinary i v) := by
  let k := min (39-(i-9)) 9
  have hk : 1 ≤ k ∧ k ≤ 9 := by unfold k; omega
  obtain ⟨c,hc,ho,hlen,_⟩ := actual_tree S k (i+1) v 0 [true] ((single_ready hv k).mpr h)
  have hval : (ordinary i v).valid := by
    change 10 ≤ i+1 ∧ k ≤ 10 ∧ 1 * 2 ^ (k-1) ≤ 512
    rw [one_mul]
    exact ⟨by omega,by omega, Nat.pow_le_pow_right (by decide) (by omega : k-1 ≤ 9)⟩
  refine ⟨hval,c,hc,⟨?_,by simp [ordinary]⟩,ho⟩
  change (if i = 9 then 2 else 3) ≤ c.length
  split
  · exact hlen (by decide)
  · exact cascade_cert_len_ge3 hk.1 hv hc ho (hb.resolve_left (by omega))

theorem early_hit {i v : ℕ} (ps : Fin q → PathID) (hi : i < 8)
    (hv : v < width (i+1)) (he : extra (pathSet p ps) (i+1) v) (hn : ¬ hasDeep p ps) :
    ∃ a ∈ localCases i v, Family.hit (pathSet p ps) a := by
  let w := 2^(10-(i+1))*v
  have hw : w + 3 < RING_M := by
    rw [width,if_pos (by omega : i+1 ≤ 10)] at hv
    have hmul : 2^(10-(i+1)) * (v+1) ≤ 2048 := by
      calc
        _ ≤ 2^(10-(i+1)) * 2^(i+1+1) := Nat.mul_le_mul_left _ hv
        _ = 2048 := by rw [←pow_add,show 10-(i+1)+(i+1+1) = 11 by omega]; decide
    have hp : 4 ≤ 2^(10-(i+1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 10-(i+1))
    rw [Nat.mul_add,Nat.mul_one] at hmul
    change w+3 < 2203
    unfold w
    omega
  rw [localCases, if_pos hi]
  by_cases h : ∀ j : Fin 4, recover (pathSet p ps) 8 10 (w+j.val)
  · exact ⟨quad w,Finset.mem_insert_self ..,quad_hit (quad_ready_of_extra hw (h 0) (h 1) (h 2) (h 3))⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have h9 : recover (pathSet p ps) 9 10 (w+j.val) := by
    have hq : extra (pathSet p ps) 10 (w+j.val) := prefix_extra_quad (by omega) he j.val j.isLt
    rcases deep_or_short (t:=0) (by decide) hq with hr | ⟨u,_,y,hd⟩
    · exact hr
    · exact (hn ⟨u,y,hd⟩).elim
  exact ⟨late w j, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩),
    late_hit j (by omega) h9 hj⟩

theorem deep_in {S : Set Route} {i v : ℕ} (u : Fin 30) (y : Fin RING_M)
    (hu : i-9 ≤ u.val) (hd : deep S (10+u.val) y.val) :
    ∃ a ∈ casesAt i v, Family.hit S a := by
  exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(u,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩),deep_hit u y hd⟩

theorem hit_of_needed {i : ℕ} (ps : Fin q → PathID) (hi : i < 47)
    (hn : needed p x ps i) :
    ∃ a ∈ casesAt i ((pathOf p x).sibling i), Family.hit (pathSet p ps) a := by
  let v := (pathOf p x).sibling i
  have hv : v < width (i+1) := (pathOf p x).sibling_lt i
  obtain ⟨he,hb⟩ := hn
  by_cases hi9 : i < 9
  · by_cases hd : hasDeep p ps
    · obtain ⟨u,y,hy⟩ := hd
      exact deep_in u y (by omega) hy
    by_cases hi8 : i < 8
    · obtain ⟨a,ha,ht⟩ := early_hit p ps hi8 hv he hd
      exact ⟨a,Finset.mem_union_left _ ha,ht⟩
    have hp := prefix_extra_pair (by omega) he
    have hr := pair_ready_of_extra (prefix_layer10_pair_lt_ringM (by omega) hv) hp.1 hp.2 hd
    refine ⟨_,Finset.mem_union_left _ ?_,pair_hit hr⟩
    simp only [localCases, if_neg hi8, if_pos (by omega : i=8),Finset.mem_singleton,v]
  have hr : v < RING_M := by
    have hw : width (i+1) ≤ RING_M := by
      unfold width
      split
      · rw [show i+1 = 10 by omega]
        decide
      · exact le_rfl
    exact hv.trans_le hw
  have he' : extra (pathSet p ps) (10+(i-9)) v := by
    rw [show 10+(i-9) = i+1 by omega]
    exact he
  rcases deep_or_short (t:=i-9) (by omega) he' with h | ⟨u,hu,y,hy⟩
  · rw [show 10+(i-9) = i+1 by omega] at h
    refine ⟨_,Finset.mem_union_left _ ?_,ordinary_hit (by omega) hi hr h hb⟩
    simp [localCases,show ¬ i<8 by omega,show i≠8 by omega,v]
  · exact deep_in u y hu hy

noncomputable def fixedPrice (q i : ℕ) : ℚ :=
  ∑ a ∈ casesAt i ((pathOf p x).sibling i), total p x q i a

open Classical in
theorem fixed_le_with (q i : ℕ) (hi : i < 47) (C : Family → ℚ)
    (hc : ∀ a, avgPaths q (fun ps => if Family.hit (pathSet p ps) a then gain p x ps i else 0) ≤ C a) :
    avgPaths q (fun ps => gain p x ps i) ≤ ∑ a ∈ casesAt i ((pathOf p x).sibling i), C a := by
  classical
  let G := fun (a : Family) (ps : Fin q → PathID) =>
    if Family.hit (pathSet p ps) a then gain p x ps i else 0
  have hg (ps : Fin q → PathID) (a : Family) : 0 ≤ G a ps := by
    unfold G
    split
    · exact gain_nonneg p x ps i
    · exact le_rfl
  refine le_trans ?_ (Finset.sum_le_sum fun a _ => hc a)
  rw [← avgPaths_sum]
  refine avgPaths_mono q fun ps => ?_
  by_cases hn : needed p x ps i
  · obtain ⟨a,ha,ht⟩ := hit_of_needed p x ps hi hn
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => G a ps) (fun a _ => hg ps a) ha)
    rw [show G a ps = gain p x ps i from if_pos ht]
  · rw [gain_zero p x ps i (fun h => hn h.2)]
    simp

theorem fixed_le (q i : ℕ) (hi : i < 47) :
    avgPaths q (fun ps => gain p x ps i) ≤ fixedPrice p x q i :=
  fixed_le_with p x q i hi _ (family_le p x q i)

noncomputable def jointPrice (q i : ℕ) : ℚ := avgPaths1 fun y => fixedPrice p y q i

theorem term_le (q i : ℕ) (hi : i < 47) : term p q i ≤ jointPrice p q i := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s:=Finset.univ) fun y _ => fixed_le p y q i hi)
    (by positivity : (0 : ℚ) ≤ 2^50)

open GateC.Renewal (activeCaps) in
theorem rowMean_of_joint (q : ℕ) (hq : 1 ≤ q)
    (h : seamDirectExact q + ringCombBothDirectExact q +
      ∑ i ∈ Finset.range 47, jointPrice p q i ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) :
    RowMean p (q-1) :=
  rowMean_of_marginals p q hq le_rfl le_rfl (term_le p q) h

theorem eleven_of_joint
    (h : seamDirectExact 11 + ringCombBothDirectExact 11 +
      ∑ i ∈ Finset.range 47, jointPrice origin 11 i ≤ 73377005 / 10^42) :
    RowMean origin 10 := by
  exact rowMean_of_joint origin 11 (by decide) (h.trans (by decide +kernel))

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
