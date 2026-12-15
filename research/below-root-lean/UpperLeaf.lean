import UpperFold

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

variable (h : Block → Answer) (p : Pos) (l : Nat) (s : HTFields)

def suffix (es : List Node) (i d : Nat) :=
  run h p l i es d (w l-1-d) (HT.cut s l i)

theorem ends_get (es : List Node) (xs : List Nat) (c j : Nat) (hj : j < xs.length) :
    (HT.endsM (M:=Id) h p s l es xs c).getD j 0 =
      suffix h p l s es (c+j) (xs.getD j 0) := by
  induction xs generalizing c j with
  | nil => simp at hj
  | cons d ds ih =>
    rw [HT.endsM]
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.getD_cons_succ,show c+(j+1) = c+1+j by omega]
      exact ih _ _ (Nat.lt_of_succ_lt_succ hj)

def early (xs : List Nat) : List Node :=
  HT.endsM (M:=Id) h p s l [] (xs.take (L l-3)) 0

def late (xs : List Nat) : List Node :=
  HT.endsM (M:=Id) h p s l (early h p l s xs) (xs.drop (L l-3)) (L l-3)

theorem early_get {xs : List Nat} (hv : HT.validDigits l xs = true)
    (i : Nat) (hi : i < L l-3) :
    (early h p l s xs).getD i 0 = suffix h p l s [] i (xs.getD i 0) := by
  have hl := (valid_parts hv).1
  unfold early
  rw [ends_get h p l s [] _ _ _ (by rw [List.length_take]; omega), Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]

theorem late_get {xs : List Nat} (hv : HT.validDigits l xs = true)
    (j : Nat) (hj : j < 3) :
    (late h p l s xs).getD j 0 =
      suffix h p l s (early h p l s xs) (L l-3+j) (xs.getD (L l-3+j) 0) := by
  have hl := (valid_parts hv).1
  have : 3 ≤ L l := by unfold L; split <;> decide
  unfold late
  rw [ends_get h p l s _ _ _ _ (by rw [List.length_drop]; omega)]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]

def full (fs : List Node) (seed : Nat → Node) (i : Nat) :=
  run h p l i fs (w l-1) 0 (seed i)

/-- A valid block exposes the two side lanes requested k steps from
the end, unless the two traversals contain a genuine merge. -/
theorem side_lanes (es fs : List Node) (seed : Nat → Node) (j d k : Nat)
    (hd : d < w l) (hk : k < d)
    (he : suffix h p l s es (L l-3+j) d = full h p l fs seed (L l-3+j))
    (hn : ¬ meets h p l (L l-3+j) es fs d (w l-1-d) (HT.cut s l (L l-3+j))
      (run h p l (L l-3+j) fs (w l-1-d) 0 (seed (L l-3+j)))) :
    let r := (3*j+k) % fM l
    es.getD (2*r) 0 = fs.getD (2*r) 0 ∧ es.getD (2*r+1) 0 = fs.getD (2*r+1) 0 := by
  let i := L l-3+j
  have he' : run h p l i fs (w l-1-d+d) 0 (seed i) = suffix h p l s es i d := by
    rw [show w l-1-d+d = w l-1 by omega]
    exact he.symm
  rw [run_append,Nat.zero_add] at he'
  have hq := run_queries h p l i es fs d (w l-1-d) _ _ he'.symm hn (d-1-k) (by omega)
  have h1 : ¬ i < L l-3 := by unfold i; omega
  have h2 : i - (L l-3) = j := by unfold i; omega
  have h3 : w l-2-(w l-1-d+(d-1-k)) = k := by omega
  simp only [HT.step,if_neg h1,h2,h3] at hq
  exact (lanes hq).2

def mergeAt (es fs : List Node) (seed : Nat → Node) (xs : List Nat) (i : Nat) :=
  let d := xs.getD i 0
  let j := w l-1-d
  meets h p l i es fs d j (HT.cut s l i) (run h p l i fs j 0 (seed i))

/-- Compare the evaluated leaf with a reference built from complete
tail chains. Each early endpoint is recovered from a tail query. -/
theorem leaf_match {xs : List Nat} (hv : HT.validDigits l xs = true)
    (fs ts : List Node) (seed : Nat → Node)
    (ht : ∀ j < 3, ts.getD j 0 = full h p l fs seed (L l-3+j))
    (he : HT.leafM (M:=Id) h p s l xs = reduce merkleRadix (h (HT.leafBlock p l ts))) :
    let es := early h p l s xs
    let vs := late h p l s xs
    (∀ i < L l-3, es.getD i 0 = fs.getD i 0) ∧ (∀ j < 3, vs.getD j 0 = ts.getD j 0) ∨
    (HT.leafBlock p l vs ≠ HT.leafBlock p l ts ∧
      reduce merkleRadix (h (HT.leafBlock p l vs)) = reduce merkleRadix (h (HT.leafBlock p l ts))) ∨
    (∃ j < 3, mergeAt h p l s es fs seed xs (L l-3+j)) := by
  intro es vs
  by_cases hb : HT.leafBlock p l vs = HT.leafBlock p l ts
  · obtain ⟨h0,h1,h2⟩ := lanes hb
    have hvs : ∀ j < 3, vs.getD j 0 = ts.getD j 0 := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · exact h0
      · exact h1
      · exact h2
    by_cases hm : ∃ j < 3, mergeAt h p l s es fs seed xs (L l-3+j)
    · exact Or.inr (Or.inr hm)
    refine Or.inl ⟨?_,hvs⟩
    intro i hi
    obtain ⟨j,hj,k,hk,hr⟩ := fold_cover hv (i/2) (by unfold fM; omega)
    obtain ⟨hl,_,hd⟩ := valid_parts hv
    have heq := (late_get h p l s hv j hj).symm.trans ((hvs j hj).trans (ht j hj))
    have hee := side_lanes h p l s es fs seed j _ k (hd _ (by omega)) hk heq
      (fun hg => hm ⟨j,hj,hg⟩)
    dsimp only at hee
    rw [hr] at hee
    rcases (show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega) with he|he
    · exact he ▸ hee.1
    · exact he ▸ hee.2
  exact Or.inr (Or.inl ⟨hb,he⟩)

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
