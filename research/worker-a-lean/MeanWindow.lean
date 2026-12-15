import MeanZero

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
variable {q m : ℕ} (p : Pos) (x : PathID)

/-- A previous paying index cannot be reused on a later level
inside the 512-slot uniqueness window. -/
def available (ps : Fin q → PathID) (n v t k : ℕ) (D : Finset (Fin q)) : Prop :=
  ∀ d r j, t ≤ r → r < t+k → j ≤ n * 2^r →
    pays 10 v (pathOf p (ps d)) (r,j) → d ∈ D

theorem unique_window (ps : Fin q → PathID) (k : ℕ) {n v t : ℕ}
    (s : Finset ℕ) (D : Finset (Fin q)) (hk : t+k ≤ 10) (hn : n * 2^(t+k) ≤ 1024)
    (hr : ∀ a ∈ s, a < n * 2^t)
    (hs : ∀ a ∈ s, extra (pathSet p ps) (10+t) (center (10+t) v a))
    (hd : available p ps n v t k D) :
    2^(k+1)*s.card + 2*q ≤ (39-(t+k+1))*q + 2*(2*q) + 2^(k+1)*D.card := by
  classical
  induction k generalizing t s D with
  | zero =>
    rw [Nat.add_zero] at hn
    have hn' : 2^1 * (n*2^t) ≤ RING_M := by change _ ≤ 2203; omega
    have h := window p ps 1 s (by omega) (by omega) hn' hr hs
    rw [show 49-(10+t+1) = 39-(t+0+1) by omega] at h
    exact h.trans (Nat.le_add_right _ _)
  | succ k ih =>
    let A := Finset.univ.filter (fun d : Fin q =>
      ∃ j ≤ n * 2^t, pays 10 v (pathOf p (ps d)) (t,j))
    have sub : A ⊆ D := by
      intro d ha
      obtain ⟨j,hj,hp⟩ := (Finset.mem_filter.mp ha).2
      exact hd d t j le_rfl (by omega) hj hp
    have hnext : available p ps n v (t+1) k (D \ A) := by
      intro d r j htr hrk hj hp
      refine Finset.mem_sdiff.mpr ⟨hd d r j (by omega) (by omega) hj hp,?_⟩
      intro ha
      obtain ⟨b,hb,hb'⟩ := (Finset.mem_filter.mp ha).2
      have h512 : n*2^r ≤ 512 := by
        have hle := (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0<2)
          (by omega : r+1 ≤ t+(k+1)))).trans hn
        rw [pow_succ,← mul_assoc] at hle
        omega
      have eq := ordered_unique_gen (pathOf p (ps d)) (m₀:=n) (x:=(t,b)) (y:=(r,j))
        le_rfl hb hj (show t ≤ r by omega) (show r ≤ 9 by omega) h512 hb' hp
      have : t = r := congrArg Prod.fst eq
      omega
    have hn' : n*2^t ≤ 1024 :=
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0<2)
        (Nat.le_add_right _ _))).trans hn
    have hsrc : ∀ d a, a ∈ s →
        ((pathOf p (ps d)).index (10+t) = prev (10+t) (center (10+t) v a) ∨
         (pathOf p (ps d)).index (10+t) = jump (10+t) (center (10+t) v a)) → d ∈ A := by
      intro d a ha he
      have hab := hr a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases he with h|h
      · exact ⟨a,by omega,h⟩
      · exact ⟨a+1,by omega,by simpa only [pays,slot_succ] using h⟩
    obtain ⟨u,hu,hu',hu''⟩ := step_budget p ps s (by omega) (by omega)
      (fun a ha => (hr a ha).trans_le (hn'.trans (by decide : 1024 ≤ RING_M))) hs A hsrc
    have hr' : ∀ a ∈ u, a < n * 2^(t+1) := by
      intro a ha
      obtain ⟨b,hb,he⟩ := hu'' a ha
      have := hr b hb
      rw [pow_succ,← mul_assoc]
      omega
    have h := ih u (D \ A) (by omega) (by rwa [show t+1+k=t+(k+1) by omega]) hr' hu' hnext
    rw [show t+1+k=t+(k+1) by omega] at h
    have hmul := Nat.mul_le_mul_left (2^(k+1)) hu
    have hsplit : D.card = (D \ A).card + A.card := by
      rw [Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]
    rw [Nat.mul_add,←mul_assoc,←mul_assoc] at hmul
    rw [hsplit,pow_succ _ (k+1),Nat.mul_add]
    have hstep : 2^(k+1)*(D \ A).card ≤ 2^(k+1)*2*(D \ A).card :=
      Nat.mul_le_mul_right _ (by omega)
    omega

def blocked (q i : ℕ) : Prop :=
  i < 9 ∧ (39-(i+2))*q + 2*(2*q) + 2^(i+2)*q < 2048 + 2*q

instance instBlocked (q i : ℕ) : Decidable (blocked q i) := by unfold blocked; infer_instance

theorem blocked_zero (ps : Fin q → PathID) {i : ℕ} (hb : blocked q i) :
    gain p x ps i = 0 := by
  apply gain_zero
  rintro ⟨_,he,_⟩
  obtain ⟨hi,hq⟩ := hb
  let n := 2^(10-(i+1))
  let v := n * (pathOf p x).sibling i
  have hs : ∀ a ∈ Finset.range n, extra (pathSet p ps) (10+0) (center (10+0) v a) := by
    intro a ha
    have hn : extra (pathSet p ps) 10 (v+a) :=
      prefix_extra_to_layer10 (by omega) _ he _ (Finset.mem_range.mp ha)
    rw [Nat.add_zero, center_10_lt_ringM (known_lt hn.1)]
    exact hn
  have hn : n*2^(0+(i+1)) ≤ 1024 := by
    unfold n
    rw [← pow_add, show 10-(i+1)+(0+(i+1)) = 10 by omega]
    decide
  have h := unique_window p ps (i+1) (Finset.range n) Finset.univ (by omega) hn
    (by simp) hs (fun d _ _ _ _ _ _ => Finset.mem_univ d)
  rw [Finset.card_range,Finset.card_univ,Fintype.card_fin,Nat.zero_add] at h
  have hm : 2^(i+2)*n = 2048 := by
    unfold n
    rw [←pow_add,show i+2+(10-(i+1))=11 by omega]
    decide
  rw [show i+1+1=i+2 by omega,hm] at h
  exact hq.not_ge h

theorem blocked_term (q i : ℕ) (h : blocked q i) : term p q i = 0 := by
  simp [term,avgPaths1,avgPaths,fun y ps => blocked_zero p y ps h]

def live (q : ℕ) : Finset ℕ := (Finset.range 47).filter (fun i => ¬ blocked q i)

theorem live_eleven : live 11 = Finset.Ico 6 47 := by decide +kernel

noncomputable def jointTotal (q : ℕ) : ℚ :=
  seamDirectExact q + ringCombBothDirectExact q + ∑ i ∈ live q, jointPrice p q i

open GateC.Renewal (activeCaps)
theorem row_of_live (q : ℕ) (hq : 1 ≤ q)
    (h : jointTotal p q ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) : RowMean p (q-1) := by
  have he : ∑ i ∈ live q, term p q i = ∑ i ∈ Finset.range 47, term p q i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    exact blocked_term p _ _ (by by_contra hb; exact hn (Finset.mem_filter.mpr ⟨hi,hb⟩))
  apply MeanWeighted.rowMean_of_target_average p q hq
  refine (weighted_bound p q).trans ?_
  rw [← he]
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi =>
    term_le p q i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))) h

theorem eleven_of_live
    (h : seamDirectExact 11 + ringCombBothDirectExact 11 +
      ∑ i ∈ Finset.Ico 6 47, jointPrice origin 11 i ≤ 73377005 / 10^42) :
    RowMean origin 10 := by
  apply row_of_live origin 11 (by decide)
  rw [jointTotal, live_eleven]
  exact h.trans (by decide +kernel)

theorem table_of_live
    (h : ∀ q ∈ meanLoads, jointTotal origin q ≤ (activeCaps.getD (q-1) 0 : ℚ) / 10^42) :
    MeanTable := by
  intro q hq
  have hpos : 1 ≤ q := by
    by_contra hn
    rw [show q = 0 by omega] at hq
    exact (by decide +kernel : 0 ∉ meanLoads) hq
  exact row_of_live origin q hpos (h q hq)

def skipCount (q : ℕ) : ℕ :=
  ((List.range 9).filter (fun i => decide (blocked q i))).length

theorem skip_count : (meanLoads.map skipCount).sum = 119 := by decide +kernel

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
