import ShrincsGolfCandidate.Match.SignerLog
import ShrincsGolfCandidate.S2795.Infra

section
/-! # The search is the model of `SearchAll.lean` (`SignerModel.lean`): same lists, same calls; node values are a near-uniform part of an answer -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.Match (Shp disc tauH prs lon eqr lst vls luv sel exl scan Goodn Fulln lzy Bal BalAt)

open ShrincsGolfCandidate.Match.Shp (Inp Orc)

attribute [local irreducible] merkleNodeOf

def shp : Tr → Shp
  | .tip r => .tip r
  | .join b n l r => .join b n (shp l) (shp r)

/-- The low `b` bits. -/
def rsd (b : Nat) (x : Node) : Fin (2 ^ b) := ⟨x.toNat % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
theorem agree_eq (b : Nat) : agree b = eqr (rsd b) := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp [agree, eqr, rsd]

abbrev Ans : Type := BitVec 256

section
variable (h : Hash) (c : Ctx)

/-- The functions of the model that a hash gives: below node `(k, i)`, and at it. -/
def orcT : ∀ (t : Tr) (_ _ : Nat), Orc Node Ans (shp t) × (Inp Node (shp t) → Ans)
  | .tip r, k, i => ((), fun n : Fin r => h (c.ask k i n.1 (c.lv k i).1 (c.lv k i).2))
  | .join _ _ l r, k, i => ((orcT l (k - 1) (2 * i), orcT r (k - 1) (2 * i + 1)), fun p : Node × Node => h (c.ask k i 0 p.1 p.2))

theorem cap_shp : ∀ t, (shp t).cap = t.cap
  | .tip _ => rfl
  | .join .. => rfl
theorem WFt.shp : ∀ {t}, WFt t → (Signer.shp t).WF
  | .tip _, _ => trivial
  | .join .., e => ⟨e.1, by rw [cap_shp]; exact e.2.1, by rw [cap_shp, cap_shp]; exact e.2.2.1, e.2.2.2.1.shp, e.2.2.2.2.shp⟩

theorem E_eq : ∀ (t : Tr) (k i : Nat), E h c t k i = vls merkleNodeOf rsd (shp t) (orcT h c t k i)
  | .tip r, k, i => by
    rw [E, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
  | .join b n l r, k, i => by
    rw [E, E_eq l, E_eq r, dl, agree_eq]; rfl

theorem UV_eq : ∀ (t : Tr) (k i : Nat), UV h c t k i = luv merkleNodeOf rsd (shp t) (orcT h c t k i)
  | .tip r, k, i => by
    rw [UV, E_eq]; rfl
  | .join b n l r, k, i => by
    rw [UV, D, UV_eq l, UV_eq r, E_eq h c l, E_eq h c r, agree_eq]
    rfl

theorem Gd_iff : ∀ (t : Tr) (k i : Nat), Gd h c t k i ↔ Goodn merkleNodeOf rsd (shp t) (orcT h c t k i).1
  | .tip _, _, _ => Iff.rfl
  | .join b n l r, k, i => by
    rw [Gd, D, Gd_iff l, Gd_iff r, E_eq h c l, E_eq h c r, agree_eq]; rfl

theorem sz_Lz : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → (Lz h c t k i m).sz = m + lzy merkleNodeOf rsd (shp t) m (orcT h c t k i).1
  | .tip _, _, _, m, .tip _, _ => List.length_range
  | .join b n l r, k, i, m, .join .., e => by
    obtain ⟨_, e2, _, _, e⟩ := e
    have ht : ta h c b l r k i m = tauH (eqr (rsd b)) (vls merkleNodeOf rsd (shp l) (orcT h c l (k - 1) (2 * i)))
        (vls merkleNodeOf rsd (shp r) (orcT h c r (k - 1) (2 * i + 1))) m := by rw [ta, E_eq h c l, E_eq h c r, agree_eq]
    have hz : lzy merkleNodeOf rsd (shp (.join b n l r)) m (orcT h c (.join b n l r) k i).1 = ta h c b l r k i m +
        lzy merkleNodeOf rsd (shp l) ((ta h c b l r k i m + 1) / 2) (orcT h c l (k - 1) (2 * i)).1 +
        lzy merkleNodeOf rsd (shp r) (ta h c b l r k i m / 2) (orcT h c r (k - 1) (2 * i + 1)).1 := by rw [ht]; rfl
    have a1 := sz_Lz e.l
    have a2 := sz_Lz e.r
    rw [hz, Lz, Lt.sz, a1, a2, List.length_take, min_eq_left e2]
    omega
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim

/-- **Failure is the model's failure.** -/
theorem search2_full (b n : Nat) (tl tr : Tr) (k : Nat) (hn : 0 < n) (e : evalWithAnswerFn h (searchM c (.join b n tl tr) k) = none) :
    ¬ Fulln (scan merkleNodeOf rsd) (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1 := by
  intro hF
  obtain ⟨_, _, _, _, h3⟩ := search2_spec h c b n tl tr k
  rcases h3 with ⟨_, _, _, _, h3⟩ | ⟨_, _, h3, _⟩
  · rw [e] at h3; cases h3
  · have := h3 e
    rw [UV_eq, UV_eq, agree_eq] at this
    exact ShrincsGolfCandidate.Match.full_top merkleNodeOf rsd b n (shp tl) (shp tr) (orcT h c (.join b n tl tr) k 0).1 hn hF this

/-- **On a good hash the calls are the model's lazy calls.** -/
theorem search2_lazy (b n : Nat) (tl tr : Tr) (k : Nat) (hw : WFt (.join b n tl tr))
    (hg : Goodn merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1) :
    (asked h (searchM c (.join b n tl tr) k)).length = lzy merkleNodeOf rsd (shp (.join b n tl tr)) 1 (orcT h c (.join b n tl tr) k 0).1 := by
  obtain ⟨La, Lb, h1, _, h3⟩ := search2_spec h c b n tl tr k
  rcases h3 with ⟨rfl, rfl, ⟨_, i1⟩, ⟨_, i2⟩, _⟩ | ⟨_, _, _, h3⟩
  · have ht : ta h c b tl tr k 0 1 = tauH (eqr (rsd b)) (vls merkleNodeOf rsd (shp tl) (orcT h c tl (k - 1) (2 * 0)))
        (vls merkleNodeOf rsd (shp tr) (orcT h c tr (k - 1) (2 * 0 + 1))) 1 := by rw [ta, E_eq h c tl, E_eq h c tr, agree_eq]
    have hz : lzy merkleNodeOf rsd (shp (.join b n tl tr)) 1 (orcT h c (.join b n tl tr) k 0).1 = ta h c b tl tr k 0 1 +
        lzy merkleNodeOf rsd (shp tl) ((ta h c b tl tr k 0 1 + 1) / 2) (orcT h c tl (k - 1) 0).1 +
        lzy merkleNodeOf rsd (shp tr) (ta h c b tl tr k 0 1 / 2) (orcT h c tr (k - 1) 1).1 := by rw [ht]; rfl
    rw [h1.length_eq, List.length_append, Lt.length_qs, Lt.length_qs, sz_Lz h c i1, sz_Lz h c i2, hz]
    omega
  · exact absurd ((Gd_iff h c (.join b n tl tr) k 0).2 hg) (h3 hw)

end

/-! ### Node values -/

attribute [local semireducible] merkleNodeOf

theorem toNat_merkle (v : Ans) : (merkleNodeOf v).toNat = v.toNat % 2 ^ 120 + v.toNat / 2 ^ 128 % 2 ^ 64 % HI_A * 2 ^ 120 := by
  have h1 : (v.extractLsb' 0 120).toNat = v.toNat % 2 ^ 120 := by simp [BitVec.extractLsb'_toNat]
  have h2 : (v.extractLsb' 128 64).toNat = v.toNat / 2 ^ 128 % 2 ^ 64 := by simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, h1, h2]
  refine Nat.mod_eq_of_lt ?_
  have := Nat.mod_lt v.toNat (show 0 < 2 ^ 120 by norm_num)
  have := Nat.mod_lt (v.toNat / 2 ^ 128 % 2 ^ 64) (show 0 < HI_A by decide)
  show _ + _ % HI_A * _ < _
  have hA : HI_A = 135 := rfl
  rw [hA] at *
  omega

open Finset in
theorem bal_rsd {b : Nat} (hb : b ≤ 120) : Bal fun v : Ans => rsd b (merkleNodeOf v) := by
  have hp : 2 ^ (256 - b) * 2 ^ b = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
  let e : Fin (2 ^ (256 - b)) × Fin (2 ^ b) ≃ Ans := (finProdFinEquiv.trans (finCongr hp)).trans BitVec.equivFin.symm.toEquiv
  have he : ∀ x, rsd b (merkleNodeOf (e x)) = x.2 := by
    intro x
    apply Fin.ext
    have hx : (e x).toNat = x.2.1 + 2 ^ b * x.1.1 := rfl
    show (merkleNodeOf (e x)).toNat % 2 ^ b = x.2.1
    rw [toNat_merkle, hx]
    obtain ⟨d, hd⟩ : 2 ^ b ∣ 2 ^ 120 := pow_dvd_pow 2 hb
    have : ∀ u w : Nat, (u % 2 ^ 120 + w * 2 ^ 120) % 2 ^ b = u % 2 ^ b := fun u w => by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb), Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hb).mul_left w), Nat.add_zero, Nat.mod_mod]
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.2]
  intro r
  have : #{v : Ans | rsd b (merkleNodeOf v) = r} = #{x : Fin (2 ^ (256 - b)) × Fin (2 ^ b) | x.2 = r} := by
    refine (card_equiv e fun x => ?_).symm
    simp only [mem_filter, mem_univ, true_and, he]
  rw [this, show ({x : Fin (2 ^ (256 - b)) × Fin (2 ^ b) | x.2 = r} : Finset _) = univ ×ˢ {r} by ext x; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton], card_product, card_univ, card_singleton,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bitVec, mul_one, hp]

open Finset in
/-- No node value has more than a share `2 ^ -126` of the answers. -/
theorem share_merkle (y : Node) : (#{v : Ans | merkleNodeOf v = y} : ℝ) ≤ 1 / 2 ^ 126 * Fintype.card Ans := by
  have h1 : #{v : Ans | merkleNodeOf v = y} ≤ #(range (2 ^ 8) ×ˢ (range (2 ^ 57) ×ˢ range (2 ^ 64))) := by
    refine card_le_card_of_injOn (fun v => (v.toNat / 2 ^ 120 % 2 ^ 8, v.toNat / 2 ^ 128 % 2 ^ 64 / HI_A, v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
    · have := v.isLt
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, show HI_A = 135 from rfl]
      omega
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
      have e1 := congrArg BitVec.toNat (hv.trans hw.symm)
      rw [toNat_merkle, toNat_merkle] at e1
      simp only [Prod.mk.injEq, show HI_A = 135 from rfl] at e e1
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product, card_product, card_range, card_range, card_range] at h1
  rw [Fintype.card_bitVec]
  calc (#{v : Ans | merkleNodeOf v = y} : ℝ) ≤ ((2 ^ 8 * (2 ^ 57 * 2 ^ 64) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by norm_num

/-- Every join matches at most 120 bits. -/
def Bits : Tr → Prop
  | .tip _ => True
  | .join b _ l r => b ≤ 120 ∧ Bits l ∧ Bits r
theorem Bits.bal : ∀ {t}, Bits t → BalAt merkleNodeOf rsd (shp t)
  | .tip _, _ => trivial
  | .join .., e => ⟨bal_rsd e.1, e.2.1.bal, e.2.2.bal⟩

end ShrincsGolfCandidate.S2769.Signer

end

/-!
# The search with the random oracle (`SignerRand.lean`)

`search2_fail`: chance that the search finds nothing. `V_search2_le`: exponential moment of its calls. Both start from any cache that holds no call of
the tree, for any shape.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Red (asked asked_bind)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind)
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.Match (Shp Goodn Fulln lzy Bal scan errF errG Mo pr full_fail good_fail total_moment ex_pull ex_equiv)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open scoped ENNReal BigOperators

attribute [local irreducible] merkleNodeOf

/-! ### Cells: every input of every node -/

/-- Inputs of all nodes strictly below. -/
def Cel : Shp → Type
  | .tip _ => Empty
  | .join _ _ l r => (Cel l ⊕ Inp Node l) ⊕ (Cel r ⊕ Inp Node r)

noncomputable instance Cel.fin : ∀ s, Fintype (Cel s)
  | .tip _ => inferInstanceAs (Fintype Empty)
  | .join _ _ l r =>
    letI := Cel.fin l
    letI := Cel.fin r
    inferInstanceAs (Fintype ((Cel l ⊕ Inp Node l) ⊕ (Cel r ⊕ Inp Node r)))

/-- A function of all cells is one function per node. -/
def ce : ∀ s : Shp, (Cel s → Ans) ≃ Orc Node Ans s
  | .tip _ => ⟨fun _ => (), fun _ e => e.elim, fun _ => funext fun e => e.elim, fun _ => rfl⟩
  | .join _ _ l r => (Equiv.sumArrowEquivProdArrow _ _ Ans).trans
      (((Equiv.sumArrowEquivProdArrow _ _ Ans).trans ((ce l).prodCongr (Equiv.refl _))).prodCongr
        ((Equiv.sumArrowEquivProdArrow _ _ Ans).trans ((ce r).prodCongr (Equiv.refl _))))

section
variable (c : Ctx)

/-- Call of an input of node `(k, i)`, and of a cell below it. -/
def iq : ∀ (t : Tr) (_ _ : Nat), Inp Node (shp t) → Query
  | .tip r, k, i => fun n : Fin r => c.ask k i n.1 (c.lv k i).1 (c.lv k i).2
  | .join _ _ _ _, k, i => fun p : Node × Node => c.ask k i 0 p.1 p.2
def cq : ∀ (t : Tr) (_ _ : Nat), Cel (shp t) → Query
  | .tip _, _, _ => fun e => e.elim
  | .join _ _ l r, k, i => Sum.elim (Sum.elim (cq l (k - 1) (2 * i)) (iq c l (k - 1) (2 * i))) (Sum.elim (cq r (k - 1) (2 * i + 1)) (iq c r (k - 1) (2 * i + 1)))

theorem orcT_eq (h : Hash) : ∀ (t : Tr) (k i : Nat), orcT h c t k i = (ce (shp t) fun x => h (cq c t k i x), fun x => h (iq c t k i x))
  | .tip _, _, _ => rfl
  | .join b n l r, k, i => by
    rw [orcT, orcT_eq h l, orcT_eq h r]; rfl

theorem iq_at : ∀ (t : Tr) (k i : Nat) (x : Inp Node (shp t)), ∃ n a b, At t k i k i n ∧ iq c t k i x = c.ask k i n a b
  | .tip _, _, _, x => ⟨x.1, _, _, ⟨rfl, rfl, x.2⟩, rfl⟩
  | .join .., _, _, _ => ⟨0, _, _, .inl ⟨rfl, rfl, rfl⟩, rfl⟩

theorem cq_at : ∀ (t : Tr) (k i : Nat), Fits t k → ∀ x : Cel (shp t), ∃ j i' n a b, j < k ∧ At t k i j i' n ∧ cq c t k i x = c.ask j i' n a b
  | .tip _, _, _, _, x => x.elim
  | .join b n l r, k, i, hf, x => by
    have h0 := hf.1
    rcases x with (x | x) | (x | x)
    · obtain ⟨j, i', n, a, b, g, g', e⟩ := cq_at l (k - 1) (2 * i) hf.2.1 x
      exact ⟨j, i', n, a, b, by omega, .inr (.inl g'), e⟩
    · obtain ⟨n, a, b, g', e⟩ := iq_at c l (k - 1) (2 * i) x
      exact ⟨_, _, n, a, b, by omega, .inr (.inl g'), e⟩
    · obtain ⟨j, i', n, a, b, g, g', e⟩ := cq_at r (k - 1) (2 * i + 1) hf.2.2 x
      exact ⟨j, i', n, a, b, by omega, .inr (.inr g'), e⟩
    · obtain ⟨n, a, b, g', e⟩ := iq_at c r (k - 1) (2 * i + 1) x
      exact ⟨_, _, n, a, b, by omega, .inr (.inr g'), e⟩

theorem iq_inj : ∀ (t : Tr) (k i : Nat), AskInjAt c t k i → Function.Injective (iq c t k i)
  | .tip _, _, _, hi => fun x y e => Fin.ext (hi _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, x.2⟩ ⟨rfl, rfl, y.2⟩ e).2.2.1
  | .join .., _, _, hi => fun _ _ e => Prod.ext_iff.2 (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩) e).2.2.2

theorem cq_inj : ∀ (t : Tr) (k i : Nat), AskInjAt c t k i → Fits t k → Function.Injective (cq c t k i)
  | .tip _, _, _, _, _ => fun x => x.elim
  | .join b n l r, k, i, hi, hf => by
    have side : ∀ (t : Tr) (i : Nat), AskInjAt c t (k - 1) i → Fits t (k - 1) → Function.Injective (cq c t (k - 1) i) →
        Function.Injective (Sum.elim (cq c t (k - 1) i) (iq c t (k - 1) i)) := by
      intro t i hi hf hc
      refine hc.sumElim (iq_inj c t (k - 1) i hi) fun x y e => ?_
      obtain ⟨j, i', n, a, b, g, g', e1⟩ := cq_at c t (k - 1) i hf x
      obtain ⟨n', a', b', g2, e2⟩ := iq_at c t (k - 1) i y
      rw [e1, e2] at e
      have := (hi _ _ _ _ _ _ _ _ _ _ g' g2 e).1
      omega
    have ats : ∀ (t : Tr) (i : Nat), Fits t (k - 1) → ∀ x, ∃ j i' n a b, At t (k - 1) i j i' n ∧ Sum.elim (cq c t (k - 1) i) (iq c t (k - 1) i) x = c.ask j i' n a b := by
      rintro t i hf (x | x)
      · obtain ⟨j, i', n, a, b, _, g', e1⟩ := cq_at c t (k - 1) i hf x
        exact ⟨j, i', n, a, b, g', e1⟩
      · obtain ⟨n, a, b, g, e⟩ := iq_at c t (k - 1) i x
        exact ⟨_, _, n, a, b, g, e⟩
    refine (side l _ hi.left hf.2.1 (cq_inj l _ _ hi.left hf.2.1)).sumElim (side r _ hi.right hf.2.2 (cq_inj r _ _ hi.right hf.2.2)) fun x y e => ?_
    obtain ⟨j, i1, n1, a, b, g1, e1⟩ := ats l _ hf.2.1 x
    obtain ⟨j', i', n', a', b', g2, e2⟩ := ats r _ hf.2.2 y
    rw [e1, e2] at e
    obtain ⟨rfl, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ (.inr (.inl g1)) (.inr (.inr g2)) e
    have := (g1.anc hf.2.1).2
    have := (g2.anc hf.2.2).2
    omega

/-! ### A uniform table gives uniform functions -/

theorem bal_id : Bal (id : Ans → Ans) := fun r => by simp [Finset.filter_eq']

open Classical in
/-- Average over a uniform table. -/
theorem ev_table (Q : Finset Query) (F : (Q → Ans) → ℝ) (hF : ∀ g, 0 ≤ F g) :
    expectedValue (tableDraw Q) (fun g => ENNReal.ofReal (F g)) = ENNReal.ofReal (Finset.univ.expect F) := by
  have hp : ∀ g, Pr[= g | tableDraw Q] = (Fintype.card (Q → Ans) : ℝ≥0∞)⁻¹ := fun g => by
    unfold tableDraw
    exact @probOutput_uniformSample _ (tableSampler Q) _ g
  have h0 : (0 : ℝ) < Fintype.card (Q → Ans) := by exact_mod_cast Fintype.card_pos
  unfold expectedValue
  simp only [hp]
  rw [tsum_fintype, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun g _ => hF g, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_natCast]

/-- No call of the tree is cached. -/
def Fresh (t : Tr) (k : Nat) (c0 : RCache) : Prop := ∀ x, c0 (cq c t k 0 x) = none

open Classical in
/-- **The functions of the tree are uniform and independent.** -/
theorem ev_orc {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) {c0 : RCache} (h0 : Fresh c t k c0) (Q : Finset Query)
    (hQ : ∀ x, cq c t k 0 x ∈ Q) (F : Orc Node Ans (shp t) → ℝ) (hF : ∀ o, 0 ≤ F o) :
    expectedValue (tableDraw Q) (fun g => ENNReal.ofReal (F (orcT (extend Q c0 g) c t k 0).1)) = ENNReal.ofReal (Finset.univ.expect F) := by
  rw [ev_table Q (fun g => F (orcT (extend Q c0 g) c t k 0).1) fun _ => hF _]
  congr 1
  have he : Function.Injective fun x => (⟨cq c t k 0 x, hQ x⟩ : Q) := fun x y e => cq_inj c t k 0 hc hf (Subtype.ext_iff.1 e)
  rw [← ex_equiv (ce (shp t)) F, ← ex_pull (V := Ans) id bal_id _ he fun f => F (ce (shp t) f)]
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [orcT_eq]
  refine congrArg F (congrArg (ce (shp t)) (funext fun x => ?_))
  simp [extend, h0 x, hQ x]

/-! ### Failure and cost -/

theorem ev_run {α : Type} (p : OracleComp HashSpec α) (Q : Finset Query) (hQ : footprint p ⊆ Q) (c0 : RCache) (g : α → ℝ≥0∞) :
    expectedValue (roRun p c0) (fun x => g x.1) = expectedValue (tableDraw Q) fun t => g (evalWithAnswerFn (extend Q c0 t) p) := by
  have h1 : expectedValue (roRun p c0) (fun x => g x.1) = expectedValue ((simulateQ HashSpec.randomOracle p).run' c0) g := by
    rw [StateT.run'_eq, ev_map]; rfl
  have h2 : expectedValue (tableDraw Q) (fun t => g (evalWithAnswerFn (extend Q c0 t) p)) =
      expectedValue (do let t ← tableDraw Q; pure (evalWithAnswerFn (extend Q c0 t) p)) g := by
    rw [ev_bind]; simp
  rw [h1, h2]
  refine ev_congr (fun x => ?_) _
  rw [probOutput_def, probOutput_def, hashEager p Q hQ c0]

/-- Every call of the context is one block. -/
def One (c : Ctx) : Prop := ∀ k i n a b, (c.ask k i n a b).blocks = 1

theorem compBlocks_asked (h : Hash) {α : Type} (p : OracleComp HashSpec α) : compBlocks h p = ((asked h p).map Query.blocks).sum := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
    change compBlocks h (hQuery q >>= f) = ((asked h (hQuery q >>= f)).map Query.blocks).sum
    rw [compBlocks_bind, asked_bind, List.map_append, List.sum_append]
    simp [ih]

theorem blocks_search2 (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchM c t k) = (asked h (searchM c t k)).length := by
  rw [compBlocks_asked]
  have : ∀ q ∈ asked h (searchM c t k), q.blocks = 1 := by
    cases t with
    | tip r => intro q hq; cases hq
    | join b n tl tr =>
      obtain ⟨La, Lb, p, f1, f2, _⟩ := search2_log h c b n tl tr k
      intro q hq
      rcases List.mem_append.1 (p.mem_iff.1 hq) with hq | hq
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f1.at _ _ _ hq; exact h1 ..
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f2.at _ _ _ hq; exact h1 ..
  rw [List.map_congr_left this]; simp

/-- **Hard cap**, in blocks. -/
theorem blocks_search2_le (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchM c t k) ≤ t.hard := by
  rw [blocks_search2 c h1]; exact search2_calls h c t k

open Classical in
/-- **Failure per tree**, from any cache without calls of the tree. -/
theorem search2_fail {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) {c0 : RCache} (h0 : Fresh c t k c0) :
    Pr[fun x => x.1 = none | roRun (searchM c t k) c0] ≤ ENNReal.ofReal (errF (1 / 2 ^ 126) (shp t)) := by
  cases t with
  | tip r => exact absurd ht (lt_irrefl _)
  | join b n tl tr =>
    set t := Tr.join b n tl tr with hT
    set Q := footprint (searchM c t k) ∪ Finset.univ.image (cq c t k 0)
    have e1 : Pr[fun x => x.1 = none | roRun (searchM c t k) c0] = expectedValue (roRun (searchM c t k) c0) (fun x => if x.1 = none then 1 else 0) := by
      rw [probEvent_eq_tsum_ite]; unfold expectedValue
      exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
    rw [e1, ev_run (searchM c t k) Q Finset.subset_union_left c0 fun r => if r = none then 1 else 0]
    refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orc c hc hf h0 Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => if ¬ Fulln (scan merkleNodeOf rsd) (shp t) o then (1 : ℝ) else 0) fun o => by split_ifs <;> norm_num).le.trans
      (ENNReal.ofReal_le_ofReal ((le_of_eq (Finset.expect_congr rfl fun o _ => by congr)).trans (full_fail (scan merkleNodeOf rsd) (1 / 2 ^ 126) share_merkle (shp t) hw.shp hb.bal))))
    by_cases e : evalWithAnswerFn (extend Q c0 g) (searchM c t k) = none
    · rw [if_pos e, if_pos (search2_full _ c b n tl tr k hw.1 e)]; simp
    · rw [if_neg e]; exact bot_le

open Classical in
/-- **Moment of the calls**, from any cache without calls of the tree. -/
theorem V_search2_le {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) (searchM c t k) c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) := by
  cases t with
  | tip r => exact absurd ht (lt_irrefl _)
  | join b n tl tr =>
    set t := Tr.join b n tl tr with hT
    have z0 : 0 ≤ z := by linarith
    set Q := footprint (countBlocks (searchM c t k)) ∪ Finset.univ.image (cq c t k 0)
    -- calls, as a function of the tree's functions
    set N : Orc Node Ans (shp t) → ℕ := fun o => if Goodn merkleNodeOf rsd (shp t) o then min (lzy merkleNodeOf rsd (shp t) 1 o) t.hard else t.hard
    have hN : ∀ h : Hash, compBlocks h (searchM c t k) ≤ N (orcT h c t k 0).1 := fun h => by
      have cap := blocks_search2_le c h1 h t k
      simp only [N]
      split_ifs with hg
      · refine le_min ?_ cap
        rw [blocks_search2 c h1]
        exact (search2_lazy h c b n tl tr k hw hg).le
      · exact cap
    unfold V
    rw [ev_run (countBlocks (searchM c t k)) Q Finset.subset_union_left c0 fun r => ENNReal.ofReal z ^ r.2]
    refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orc c hc hf h0 Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => z ^ N o) fun o => by positivity).le.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [evalWithAnswerFn_countBlocks, ← ENNReal.ofReal_pow z0]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hz (hN _))
    · refine (total_moment merkleNodeOf rsd z hz (shp t) t.hard N (fun o ho => ?_) fun o => ?_).trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (good_fail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle (shp t) hw.shp hb.bal) (by positivity)) _)
      · simp only [N, if_pos ho]; exact min_le_left _ _
      · simp only [N]; split_ifs; exacts [min_le_right _ _, le_rfl]

end
end ShrincsGolfCandidate.S2769.Signer
