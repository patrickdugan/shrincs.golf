import WaterChain

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
open ShrincsGolf MeanFactor
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
variable {q : ℕ}

theorem pos_bin (n : ℕ) (hp : 0 < n) (hu : n ≤ rankCount) : bin32 n < 327 := by
  have he := (bin32_spec hp hu).1
  by_contra! hn
  exact (by decide +kernel : rankCount^32 < 2^327).not_ge
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)).trans he))

def positive := Finset.univ.filter (fun h : Heights => 0 < count5 h)
def bucket (c : Channel q) (j : ℕ) :=
  ∑ h ∈ positive.filter (fun v => bin32 (count5 v) = j), oneCount c h

theorem bucket_eq (c : Channel q) (f : ℕ → ℕ) (k : ℕ) :
    advance c f k = ∑ j ∈ Finset.range 327, bucket c j * f (k+j) := by
  have hmap : ∀ v ∈ positive, bin32 (count5 v) ∈ Finset.range 327 :=
    fun v hv => Finset.mem_range.mpr (pos_bin _ (Finset.mem_filter.mp hv).2 (cdf_le _))
  have he := Finset.sum_fiberwise_of_maps_to (g:=fun v => bin32 (count5 v))
    hmap (fun v => oneCount c v * f (k + bin32 (count5 v)))
  have hx : advance c f k = ∑ v ∈ positive, oneCount c v * f (k + bin32 (count5 v)) := by
    simp only [advance,positive,Finset.sum_filter,mul_ite,mul_zero]
  rw [hx,← he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bucket,Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]

def tab (n : ℕ) (f : ℕ → ℕ) := List.ofFn (fun j : Fin n => f j.val)
def get (t : List ℕ) (k : ℕ) := t.getD k 0

theorem get_eq {k n : ℕ} (hk : k < n) (f : ℕ → ℕ) : get (tab n f) k = f k := by
  simp only [get,tab,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hk]
  rfl

def applyRow (B : ℕ) (c : Channel q) (t : List ℕ) :=
  let row := tab 327 (bucket c)
  tab B fun k => ∑ j ∈ Finset.range 327, get row j * get t (k+j)

def tabulate (B : ℕ) : (n : ℕ) → (Fin n → Channel q) → (ℕ → ℕ) → List ℕ
  | 0, _, f => tab B f
  | n+1, c, f => applyRow B (c 0) (tabulate B n (fun i => c i.succ) f)

theorem chain_zero (n : ℕ) (c : Fin n → Channel q) (f : ℕ → ℕ)
    {B : ℕ} (h : ∀ k, B ≤ k → f k = 0) (k : ℕ) (hk : B ≤ k) :
    chain n c f k = 0 := by
  induction n generalizing k with
  | zero => exact h k hk
  | succ n ih =>
    rw [chain,bucket_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [ih _ _ (by omega),mul_zero]

theorem tabulate_eq (n : ℕ) (c : Fin n → Channel q) (f : ℕ → ℕ)
    {B : ℕ} (h : ∀ k, B ≤ k → f k = 0) (k : ℕ) :
    get (tabulate B n c f) k = chain n c f k := by
  by_cases hk : k < B
  · induction n generalizing k with
    | zero => exact get_eq hk f
    | succ n ih =>
      rw [tabulate,applyRow,get_eq hk,chain,bucket_eq]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [get_eq (Finset.mem_range.mp hj)]
      by_cases hjk : k+j < B
      · rw [ih _ _ hjk]
      · rw [chain_zero n _ _ h _ (by omega)]
        cases n <;>
          simp only [tabulate,applyRow,get,tab,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
            dif_neg hjk,Option.getD_none]
  · rw [chain_zero n _ _ h k (by omega)]
    cases n <;>
      simp only [tabulate,applyRow,get,tab,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
        dif_neg hk,Option.getD_none]


theorem zero_diag (k : ℕ) (hk : 3270 ≤ k) : diag 1 waterCut (pathFast k) = 0 := by
  have he : pathFast 3270 = 0 := by decide +kernel
  rw [pathFast_eq] at he ⊢
  have hh := path_anti hk
  rw [he] at hh
  simp only [Nat.eq_zero_of_le_zero hh,diag,light,Nat.mul_zero,Nat.zero_min,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]

noncomputable section

def tableSum (B q : ℕ) (f : ℕ → ℕ) :=
  ∑ ps : Fin q → PathID, ∑ x : PathID,
    get (tabulate B 10 (instrument ps x) (fun k => f (pathFast k))) 0

theorem tableSum_eq (B q : ℕ) (f : ℕ → ℕ) (h : ∀ k, B ≤ k → f (pathFast k) = 0) :
    tableSum B q f = binned q f := by
  unfold tableSum binned
  exact Finset.sum_congr rfl fun ps _ =>
    Finset.sum_congr rfl fun x _ => tabulate_eq _ _ _ h _

def pathDP (q : ℕ) := tableSum 764 q (heavy 1 waterCut)
def pairDP (q : ℕ) := tableSum 3270 q (diag 1 waterCut) + lateRow q + earlyRow q

theorem pathDP_eq : pathDP = pathRowCount := by
  funext q
  exact (tableSum_eq 764 q (heavy 1 waterCut) (fun k hk => by
    rw [pathFast_eq,heavy_zero k hk])).trans (binned_eq q _)

theorem pairDP_eq : pairDP = pairRowCount := by
  funext q
  exact congrArg (fun z => z + lateRow q + earlyRow q)
    ((tableSum_eq 3270 q (diag 1 waterCut) zero_diag).trans (binned_eq q _))

theorem path_dp_iff : PathRest 1 waterCut ↔
    weighted pathDP * pathD ≤ pathRoom * denom routes := by
  rw [pathDP_eq]
  exact path_count_iff

theorem pair_dp_iff : PairRest 1 waterCut ↔
    weighted pairDP * (pairD * 10^59) ≤ pairRoom * denom (routes^2) := by
  rw [pairDP_eq]
  exact pair_count_iff

end
end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Water
