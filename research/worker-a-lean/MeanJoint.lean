import MeanPivotal

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered.Closure
open MeanFactor MeanComb MeanBridge MeanSingleDom MeanRingComb MeanPrefixComb MeanMarginal
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
variable {q m : ℕ} (p : Pos) (x : PathID)

theorem perm_gain (ps : Fin q → PathID) (σ : Equiv.Perm (Fin q)) (i : ℕ) :
    gain p x (ps ∘ σ) i = gain p x ps i := by
  have sp : pathSet p (ps ∘ σ) = pathSet p ps := by
    ext y
    exact ⟨fun ⟨d,hd⟩ => ⟨σ d,hd⟩, fun ⟨d,hd⟩ => ⟨σ.symm d, by simpa using hd⟩⟩
  have he (k : ℕ) (b : Fin 10) : mask p x (ps ∘ σ) k b = mask p x ps k b := by
    funext j
    apply Bool.eq_iff_iff.mpr
    unfold mask
    split <;> simp only [mcBDOnly,mcDirect,bdBit,mcOf,Bool.or_eq_true,decide_eq_true_eq,sp]
  have ep (k : ℕ) (b : Fin 10) : pay p x (ps ∘ σ) k b = pay p x ps k b := by
    have hs : Supports (mask p x ps k b) (dOf p x ps b) σ.toEmbedding :=
      fun _ _ d _ => Finset.mem_image.mpr ⟨σ.symm d, Finset.mem_univ _, σ.apply_symm_apply d⟩
    have hD : dOf p x (ps ∘ σ) b = restrictDonors σ.toEmbedding (dOf p x ps b) := by
      funext j
      ext d
      simp [dOf,restrictDonors]
    change MeanMarginal.covered (mask p x (ps ∘ σ) k b) (dOf p x (ps ∘ σ) b) = MeanMarginal.covered (mask p x ps k b) (dOf p x ps b)
    rw [he,hD,← covered_restrict _ _ _ hs]
  have ev (k : ℕ) : value p x (ps ∘ σ) k = value p x ps k :=
    Finset.prod_congr rfl fun b _ => ep k b
  rw [gain,gain,ev,ev]

noncomputable def slots (f : Fin m ↪ Fin q) : (Fin m ⊕ Fin (q-m)) ≃ Fin q :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (remEquiv f)).trans
    (Equiv.sumCompl (fun d => d ∈ Set.range f))

theorem slots_inl (f : Fin m ↪ Fin q) (j : Fin m) : slots f (.inl j) = f j := rfl

theorem align (f g : Fin m ↪ Fin q) : ∃ σ : Equiv.Perm (Fin q), ∀ j, σ (f j) = g j := by
  refine ⟨(slots f).symm.trans (slots g),fun j => ?_⟩
  rw [Equiv.trans_apply, ← slots_inl f, Equiv.symm_apply_apply, slots_inl]


open Classical in
noncomputable def assigned (P : Fin m → PathID → Prop) (i : ℕ) (f : Fin m ↪ Fin q)
    (ps : Fin q → PathID) : ℚ :=
  if ∀ j, P j (ps (f j)) then gain p x ps i else 0

theorem assigned_eq (P : Fin m → PathID → Prop) (i : ℕ) (f g : Fin m ↪ Fin q) :
    avgPaths q (assigned p x P i f) = avgPaths q (assigned p x P i g) := by
  classical
  obtain ⟨σ,hσ⟩ := align f g
  let e := Equiv.arrowCongr σ.symm (Equiv.refl PathID)
  unfold avgPaths
  rw [← Equiv.sum_comp e (assigned p x P i f)]
  congr 1
  refine Finset.sum_congr rfl fun ps _ => ?_
  change assigned p x P i f (ps ∘ σ) = _
  unfold assigned
  rw [perm_gain]
  exact if_congr (by simp only [Function.comp_apply,hσ]) rfl rfl

open Classical in
noncomputable def allowed (P : Fin m → PathID → Prop) (j : Fin m) : Finset PathID :=
  Finset.univ.filter (P j)

noncomputable def mass (P : Fin m → PathID → Prop) : ℚ :=
  ∏ j, ((allowed P j).card : ℚ) / (2^50 : ℚ)

noncomputable def conditioned (P : Fin m → PathID → Prop) (i : ℕ) (f : Fin m ↪ Fin q) : ℚ :=
  (∑ a ∈ Fintype.piFinset (allowed P),
    avgPaths (q-m) fun ys => gain p x ((splitByEmb f).symm (a,ys)) i) /
      ((Fintype.piFinset (allowed P)).card : ℚ)

theorem assigned_factor (P : Fin m → PathID → Prop) (i : ℕ) (f : Fin m ↪ Fin q) :
    avgPaths q (assigned p x P i f) = mass P * conditioned p x P i f := by
  classical
  let A := Fintype.piFinset (allowed P)
  let H := fun (a : Fin m → PathID) (ys : Fin (q-m) → PathID) =>
    gain p x ((splitByEmb f).symm (a,ys)) i
  have hm : mass P = (A.card : ℚ) / (2^50 : ℚ)^m := by
    unfold mass A
    rw [Finset.prod_div_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin,
      Fintype.card_piFinset,Nat.cast_prod]
  have sm : ∑ ps, assigned p x P i f ps = ∑ a ∈ A, ∑ ys, H a ys := by
    rw [← Equiv.sum_comp (splitByEmb f).symm (assigned p x P i f), Fintype.sum_prod_type]
    have ha : A = Finset.univ.filter (fun a => ∀ j, P j (a j)) := by
      ext a
      simp [A, Fintype.mem_piFinset,allowed]
    rw [ha,Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← show (∑ _ys : Fin (q-m) → PathID, (0 : ℚ)) = 0 from Finset.sum_const_zero,
        ← Finset.sum_ite_irrel]
    refine Finset.sum_congr rfl fun ys _ => ?_
    have eq : ∀ j, (splitByEmb f).symm (a,ys) (f j) = a j :=
      congrFun (congrArg Prod.fst ((splitByEmb f).apply_symm_apply (a,ys)))
    unfold assigned
    exact if_congr (by simp only [eq]) rfl rfl
  rw [hm,avgPaths,sm]
  change _ = _ * ((∑ a ∈ A, (∑ ys, H a ys) / (2^50 : ℚ)^(q-m)) / (A.card : ℚ))
  rw [← Finset.sum_div]
  by_cases hz : A.card = 0
  · simp [Finset.card_eq_zero.mp hz]
  have hn : (A.card : ℚ) ≠ 0 := by exact_mod_cast hz
  have hmq : m ≤ q := by simpa using Fintype.card_le_of_embedding f
  have hpow : (2^50 : ℚ)^q = (2^50 : ℚ)^m * (2^50 : ℚ)^(q-m) := by
    rw [← pow_add,Nat.add_sub_of_le hmq]
  rw [hpow]
  field_simp

/-- Charge a label only on its actual set of paying paths. -/
def demand (l v : ℕ) (c : Cert) (j : Fin c.length) (a : PathID) : Prop :=
  pays l v (pathOf p a) (c.get j)

noncomputable def price (q i l v : ℕ) (c : Cert) : ℚ :=
  if h : c.length ≤ q then
    (q.descFactorial c.length : ℚ) * (mass (demand p l v c) *
      conditioned p x (demand p l v c) i (Fin.castLEEmb h))
  else 0

theorem price_eq (q i l v : ℕ) (c : Cert) :
    price p x q i l v c =
    ∑ f : Fin c.length ↪ Fin q, avgPaths q (assigned p x (demand p l v c) i f) := by
  classical
  unfold price
  split
  · rename_i h
    let e := Fin.castLEEmb h
    rw [← assigned_factor]
    have hh : ∀ f : Fin c.length ↪ Fin q,
        avgPaths q (assigned p x (demand p l v c) i f) =
        avgPaths q (assigned p x (demand p l v c) i e) :=
      fun f => assigned_eq p x _ i f e
    simp_rw [hh]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
      Fintype.card_fin,nsmul_eq_mul]
  · rename_i hn
    symm
    apply Finset.sum_eq_zero
    intro f _
    exact (hn (by simpa using Fintype.card_le_of_embedding f)).elim

theorem assigned_nn (i l v : ℕ) (c : Cert) (f : Fin c.length ↪ Fin q) (ps : Fin q → PathID) :
    0 ≤ assigned p x (demand p l v c) i f ps := by
  unfold assigned
  split
  · exact gain_nonneg p x ps i
  · exact le_rfl

theorem price_nn (q i l v : ℕ) (c : Cert) : 0 ≤ price p x q i l v c := by
  rw [price_eq]
  exact Finset.sum_nonneg fun f _ => avgPaths_nonneg _ (assigned_nn p x _ _ _ c f)

theorem exists_payers {l v k : ℕ} {xs : Row} {c : Cert} (ps : Fin q → PathID)
    (hl : 10 ≤ l) (hk : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (hc : c ∈ trees k 0 xs) (ho : occurs (pathSet p ps) l v c) :
    ∃ f : Fin c.length ↪ Fin q, ∀ j, demand p l v c j (ps (f j)) := by
  have hs (j : Fin c.length) : ∃ i : Fin q, demand p l v c j (ps i) := by
    obtain ⟨_, ⟨i,rfl⟩,hi⟩ := ho (c.get j) (c.get_mem j)
    exact ⟨i,hi⟩
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro i j he
    have hi := hf i
    rw [he] at hi
    exact (label_bounds_gen k 0 xs.length xs (by simp) c hc).1.get_inj_iff.mp
      (pays_unique_gen hk hm hc (pathOf p (ps (f j))) hl
        (c.get_mem i) (c.get_mem j) hi (hf j))
  exact ⟨⟨f,hinj⟩,hf⟩

open Classical in
theorem weighted_occurs (q i : ℕ) {l v k : ℕ} {xs : Row} {c : Cert}
    (hl : 10 ≤ l) (hk : k ≤ 10) (hm : xs.length * 2 ^ (k - 1) ≤ 512)
    (hc : c ∈ trees k 0 xs) :
    avgPaths q (fun ps => if occurs (pathSet p ps) l v c then gain p x ps i else 0) ≤
      price p x q i l v c := by
  rw [price_eq, ← avgPaths_sum]
  refine avgPaths_mono q fun ps => ?_
  split
  · rename_i ho
    obtain ⟨f,hf⟩ := exists_payers p ps hl hk hm hc ho
    refine le_trans ?_ (Finset.single_le_sum (f := fun e =>
      assigned p x (demand p l v c) i e ps) (fun e _ => assigned_nn p x _ _ _ _ e ps)
      (Finset.mem_univ f))
    rw [assigned, if_pos hf]
  · exact Finset.sum_nonneg fun f _ => assigned_nn p x _ _ _ _ f ps

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.MeanJoint
