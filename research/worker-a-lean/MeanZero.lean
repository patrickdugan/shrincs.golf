import MeanCases

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
variable {q m : ℕ} (p : Pos) (x : PathID)

theorem centers_inj {l a b : ℕ} (hl : 10 ≤ l) (v : ℕ)
    (ha : a < RING_M) (hb : b < RING_M) (he : center l v a = center l v b) : a = b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hr : v + (2*a*combRing.X (10+t)) % RING_M ≡
      v + (2*b*combRing.X (10+t)) % RING_M [MOD RING_M] := he
  have h : 2*a*combRing.X (10+t) ≡ 2*b*combRing.X (10+t) [MOD RING_M] :=
    (Nat.mod_modEq _ _).symm.trans (((Nat.ModEq.refl v).add_left_cancel hr).trans
      (Nat.mod_modEq _ _))
  have hx : 2^(t+1) * combRing.X (10+t) ≡ 1 [MOD RING_M] := by rw [xC]; exact scale_x t
  have heq (n : ℕ) : 2^t * (2*n*combRing.X (10+t)) ≡ n [MOD RING_M] := by
    rw [show 2^t * (2*n*combRing.X (10+t)) = n * (2^(t+1) * combRing.X (10+t)) by
      rw [pow_succ]; ac_rfl]
    simpa using hx.mul_left n
  exact ((heq a).symm.trans ((h.mul_left (2^t)).trans (heq b))).eq_of_lt_of_lt ha hb

/-- A set of extra vertices at one layer has at most q possible direct
left sources per remaining layer. The left child preserves the index. -/
theorem depth_cap (ps : Fin q → PathID) (s : Finset ℕ) {l : ℕ}
    (hl : 10 ≤ l) (he : l ≤ 49) (hs : ∀ a ∈ s, extra (pathSet p ps) l a) :
    s.card ≤ (49-l)*q := by
  classical
  generalize hd : 49-l = d
  induction d generalizing s l with
  | zero =>
    have hz : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
      not_extra_49 _ a (by simpa only [show l = 49 by omega] using hs a ha)
    simp [hz]
  | succ d ih =>
    let t := s.filter (fun a => extra (pathSet p ps) (l+1) a)
    let f := fun i => jump l ((pathOf p (ps i)).index l)
    have ht : t.card ≤ d*q :=
      ih t (l:=l+1) (by omega) (by omega) (fun _ h => (Finset.mem_filter.mp h).2) (by omega)
    have sub : s ⊆ t ∪ Finset.univ.image f := by
      intro a ha
      rcases (extra_sources hl (by omega) (hs a ha)).1 with ⟨_,⟨i,rfl⟩,hi⟩|hx
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, by unfold f; rw [hi,jump_prev (known_lt (hs a ha).1)]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hx⟩)
    have hf : (Finset.univ.image f).card ≤ q := by simpa using
      (Finset.card_image_le (s:=Finset.univ) (f:=f))
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add ht hf).trans (by rw [Nat.succ_mul])))

theorem step_budget (ps : Fin q → PathID) (s : Finset ℕ) {l v : ℕ}
    (hl : 10 ≤ l) (hu : l < 49) (hr : ∀ a ∈ s, a < RING_M)
    (hs : ∀ a ∈ s, extra (pathSet p ps) l (center l v a)) :
    ∀ D : Finset (Fin q), (∀ d a, a ∈ s →
      ((pathOf p (ps d)).index l = prev l (center l v a) ∨
       (pathOf p (ps d)).index l = jump l (center l v a)) → d ∈ D) →
    ∃ t : Finset ℕ, 2*s.card ≤ t.card + 2*D.card ∧
      (∀ a ∈ t, extra (pathSet p ps) (l+1) (center (l+1) v a)) ∧
      ∀ a ∈ t, ∃ b ∈ s, a = 2*b ∨ a = 2*b+1 := by
  classical
  intro D hdirect
  let P := fun a => extra (pathSet p ps) (l+1) (center (l+1) v a)
  let left := s.filter fun a => P (2*a)
  let right := s.filter fun a => P (2*a+1)
  let L := left.image (fun a => 2*a)
  let R := right.image (fun a => 2*a+1)
  have cost (f g : ℕ → ℕ) (hinj : Set.InjOn f (↑s : Set ℕ))
      (hf : ∀ a, f a = prev l (center l v a) ∨ f a = jump l (center l v a))
      (h : ∀ a ∈ s, onPath (pathSet p ps) l (f a) ∨ P (g a)) :
      s.card ≤ (s.filter (fun a => P (g a))).card + D.card := by
    let bad := s.filter fun a => ¬ P (g a)
    let y := fun d => (pathOf p (ps d)).index l
    have hsub : bad.image f ⊆ D.image y := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha,hn⟩ := Finset.mem_filter.mp ha
      obtain ⟨_,⟨d,rfl⟩,hd⟩ := (h a ha).resolve_right hn
      exact Finset.mem_image.mpr ⟨d,hdirect d a ha (by rw [hd]; exact hf a),hd⟩
    have hbad : bad.card ≤ D.card := by
      rw [← Finset.card_image_of_injOn (f:=f) (hinj.mono (Finset.filter_subset _ _))]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have ht := Finset.card_filter_add_card_filter_not (s:=s) (fun a => P (g a))
    unfold bad at hbad
    omega
  have cleft : s.card ≤ left.card + D.card := by
    apply cost (fun a => prev l (center l v a)) (fun a => 2*a)
    · intro a ha b hb he
      have he' := congrArg (jump l) he
      dsimp only at he'
      rw [jump_prev (center_lt ..),jump_prev (center_lt ..)] at he'
      exact centers_inj hl v (hr a ha) (hr b hb) he'
    · exact fun _ => Or.inl rfl
    · intro a ha
      unfold P
      rw [center_left]
      exact (extra_sources hl hu (hs a ha)).1
  have cright : s.card ≤ right.card + D.card := by
    apply cost (fun a => jump l (center l v a)) (fun a => 2*a+1)
    · intro a ha b hb he
      exact centers_inj hl v (hr a ha) (hr b hb)
        (jump_inj (center_lt ..) (center_lt ..) he)
    · exact fun _ => Or.inr rfl
    · intro a ha
      unfold P
      rw [center_right]
      exact (extra_sources hl hu (hs a ha)).2
  have hd : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hb
    omega
  refine ⟨L ∪ R, ?_, ?_, ?_⟩
  · have hL : L.card = left.card := Finset.card_image_of_injective _ (by intro a b he; dsimp at he; omega)
    have hR : R.card = right.card := Finset.card_image_of_injective _ (by intro a b he; dsimp at he; omega)
    rw [Finset.card_union_of_disjoint hd,hL,hR]
    omega
  · intro a ha
    rcases Finset.mem_union.mp ha with h|h <;>
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h <;> exact (Finset.mem_filter.mp hb).2
  · intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact ⟨b,(Finset.mem_filter.mp hb).1,Or.inl rfl⟩
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact ⟨b,(Finset.mem_filter.mp hb).1,Or.inr rfl⟩

theorem step_count (ps : Fin q → PathID) (s : Finset ℕ) {l v : ℕ}
    (hl : 10 ≤ l) (hu : l < 49) (hr : ∀ a ∈ s, a < RING_M)
    (hs : ∀ a ∈ s, extra (pathSet p ps) l (center l v a)) :
    ∃ t : Finset ℕ, 2*s.card ≤ t.card + 2*q ∧
      (∀ a ∈ t, extra (pathSet p ps) (l+1) (center (l+1) v a)) ∧
      ∀ a ∈ t, ∃ b ∈ s, a = 2*b ∨ a = 2*b+1 := by
  simpa using step_budget p ps s hl hu hr hs Finset.univ
    (fun d _ _ _ => Finset.mem_univ d)

theorem window (ps : Fin q → PathID) (k : ℕ) (s : Finset ℕ) {l v n : ℕ}
    (hl : 10 ≤ l) (hu : l+k ≤ 49) (hn : 2^k*n ≤ RING_M) (hr : ∀ a ∈ s, a < n)
    (hs : ∀ a ∈ s, extra (pathSet p ps) l (center l v a)) :
    2^k*s.card + 2*q ≤ (49-(l+k))*q + 2^k*(2*q) := by
  induction k generalizing l s n with
  | zero =>
    simp only [pow_zero,one_mul] at hn ⊢
    have h := depth_cap p ps (s.image (center l v)) hl hu (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hs b hb)
    rw [Finset.card_image_of_injOn (fun a ha b hb =>
      centers_inj hl v ((hr a ha).trans_le hn) ((hr b hb).trans_le hn))] at h
    exact Nat.add_le_add_right h _
  | succ k ih =>
    have hnr : n ≤ RING_M :=
      (Nat.le_mul_of_pos_left n (Nat.two_pow_pos (k+1))).trans hn
    obtain ⟨t,hc,ht,hts⟩ := step_count p ps s hl (by omega)
      (fun a ha => (hr a ha).trans_le hnr) hs
    have hr' : ∀ a ∈ t, a < 2*n := by
      intro a ha
      obtain ⟨b,hb,he⟩ := hts a ha
      have := hr b hb
      omega
    have h := ih t (l:=l+1) (by omega) (by omega)
      (by rwa [← mul_assoc,← pow_succ]) hr' ht
    rw [show l+1+k = l+(k+1) by omega] at h
    have hle := Nat.mul_le_mul_left (2^k) hc
    rw [Nat.mul_add,← mul_assoc] at hle
    rw [pow_succ, mul_assoc (2^k) 2 (2*q),mul_left_comm (2^k) 2 (2*q)]
    omega

/-- At most 2^11 distinct centers are used. The source deficit at
the right edge of the window rules out the whole initial interval. -/
theorem no_prefix (ps : Fin q → PathID) {i : ℕ} (hi : i < 9)
    (hq : (39-(i+2))*q + 2^(i+2)*(2*q) < 2048 + 2*q) :
    ¬ extra (pathSet p ps) (i+1) ((pathOf p x).sibling i) := by
  intro he
  let n := 2^(10-(i+1))
  let v := n * (pathOf p x).sibling i
  have hmul : 2^(i+2)*n = 2048 := by
    unfold n
    rw [← pow_add, show i+2+(10-(i+1))=11 by omega]
    decide
  have hs : ∀ a ∈ Finset.range n, extra (pathSet p ps) 10 (center 10 v a) := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hn : extra (pathSet p ps) 10 (v+a) :=
      prefix_extra_to_layer10 (by omega) _ he _ ha'
    rw [center_10_lt_ringM (known_lt hn.1)]
    exact hn
  have h := window p ps (i+2) (Finset.range n) le_rfl (by omega)
    (by rw [hmul]; decide) (fun _ ha => Finset.mem_range.mp ha) hs
  rw [Finset.card_range, hmul,show 49-(10+(i+2))=39-(i+2) by omega] at h
  exact hq.not_ge h

theorem zero_early_eleven (ps : Fin 11 → PathID) {i : ℕ} (hi : i < 5) :
    gain p x ps i = 0 := by
  have h : ∀ j : Fin 5, (39-(j.val+2))*11 + 2^(j.val+2)*(2*11) < 2048 + 2*11 :=
    by decide +kernel
  exact gain_zero p x ps _ (fun hn => no_prefix p x ps (by omega) (h ⟨i,hi⟩) hn.2.1)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
