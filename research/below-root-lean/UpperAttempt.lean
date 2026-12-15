import UpperLeaf

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

/-- Failure issues no cuts. Even if all chain ends were revealed,
every positive verifying digit would require an earlier state. -/
def disclosed (issued : Option (List Nat)) (i : Nat) := (issued.getD []).getD i 0

theorem prior {l c : Nat} {a : Answer} {xs : List Nat} {issued : Option (List Nat)}
    (hx : HT.decodeWord l a = some (xs,c))
    (hv : ∀ ys, issued = some ys → HT.validDigits l ys = true)
    (hne : issued ≠ some xs) :
    ∃ i < L l, w l-1-xs.getD i 0 < w l-1-disclosed issued i := by
  cases issued with
  | some ys =>
    obtain ⟨i,hi,hj,_⟩ := earlier_step hx (hv ys rfl) (fun e => hne (by rw [e]))
    exact ⟨i,hi,hj⟩
  | none =>
    obtain ⟨hl,hs,hb⟩ := valid_parts (decoded hx).1
    have hp : 0 < V l := by unfold V; split <;> decide
    have aux (ds : List Nat) (h : 0 < ds.sum) : ∃ i < ds.length, 0 < ds.getD i 0 := by
      induction ds with
      | nil => simp at h
      | cons d ds ih =>
        by_cases hd : 0 < d
        · exact ⟨0,Nat.zero_lt_succ _,hd⟩
        rw [List.sum_cons] at h
        obtain ⟨i,hi,he⟩ := ih (by omega)
        exact ⟨i+1,Nat.succ_lt_succ hi,by simpa only [List.getD_cons_succ]⟩
    obtain ⟨i,hi,hd⟩ := aux xs (by omega)
    have := hb i hi
    exact ⟨i,by omega,by rw [show disclosed none i = 0 by simp [disclosed]]; omega⟩

variable (h : Block → Answer) (p : Pos) (l : Nat)

structure Reference where
  seed : Nat → Node
  fs : List Node
  ts : List Node
  first : ∀ i < L l-3, fs.getD i 0 = full h p l [] seed i
  last : ∀ j < 3, ts.getD j 0 = full h p l fs seed (L l-3+j)

def Reference.node (u : Reference h p l) := reduce merkleRadix (h (HT.leafBlock p l u.ts))

variable (s : HTFields) (xs : List Nat) (u : Reference h p l)

def sides (fs : List Node) (i : Nat) := if i < L l-3 then [] else fs

/-- The two blocks in each branch are the verifier's and the
reference's actual leaf or aligned chain inputs. -/
def collision :=
  let q := HT.leafBlock p l (late h p l s xs)
  let r := HT.leafBlock p l u.ts
  (q ≠ r ∧ reduce merkleRadix (h q) = reduce merkleRadix (h r)) ∨
  ∃ i < L l, mergeAt h p l s (sides l (early h p l s xs) i) (sides l u.fs i) u.seed xs i

def earlier (issued : Option (List Nat)) :=
  ∃ i < L l, let j := w l-1-xs.getD i 0
             j < w l-1-disclosed issued i ∧
             HT.cut s l i = run h p l i (sides l u.fs i) j 0 (u.seed i)

/-- A failed attempt or a changed word matching this leaf requires
either a collision or an opening before the disclosed cut. -/
theorem attempt {a : Answer} {c : Nat} (issued : Option (List Nat))
    (hx : HT.decodeWord l a = some (xs,c))
    (hv : ∀ ys, issued = some ys → HT.validDigits l ys = true)
    (he : HT.leafM (M:=Id) h p s l xs = Reference.node h p l u) :
    issued = some xs ∨ collision h p l s xs u ∨ earlier h p l s xs u issued := by
  by_cases hn : issued = some xs
  · exact Or.inl hn
  have hlen : 3 ≤ L l := by unfold L; split <;> decide
  have hd := (decoded hx).1
  rcases leaf_match h p l s hd u.fs u.ts u.seed u.last he with ⟨hf,ht⟩ | hc | ⟨j,hj,hq⟩
  · obtain ⟨i,hi,hcut⟩ := prior hx hv hn
    obtain ⟨hl,_,hb⟩ := valid_parts hd
    have hrun : suffix h p l s (sides l (early h p l s xs) i) i (xs.getD i 0) =
        full h p l (sides l u.fs i) u.seed i := by
      by_cases hi' : i < L l-3
      · simp only [sides,if_pos hi']
        exact (early_get h p l s hd i hi').symm.trans ((hf i hi').trans (u.first i hi'))
      simp only [sides,if_neg hi']
      let j := i-(L l-3)
      have hj : j < 3 := by unfold j; omega
      have e := (late_get h p l s hd j hj).symm.trans ((ht j hj).trans (u.last j hj))
      rw [show L l-3+j = i by unfold j; omega] at e
      exact e
    rcases opening_or_meet h p l i _ _ _ _ _ (hb i (by omega)) hrun with e|e
    · exact Or.inr (Or.inr ⟨i,hi,hcut,e⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨i,hi,e⟩))
  · exact Or.inr (Or.inl (Or.inl hc))
  · refine Or.inr (Or.inl (Or.inr ⟨L l-3+j,by omega,?_⟩))
    simp only [sides,if_neg (show ¬ L l-3+j < L l-3 by omega)]
    exact hq

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring.UpperTree
