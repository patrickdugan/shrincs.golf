import ComparisonPlantTip
import ComparisonShift

/-!
# Planted Oracle IdealSpec and Bijection (ComparisonPlantSpec.lean)
-/

namespace ShrincsGolfCandidate.Match.Tapered.Comparison

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match.Tapered
open ShrincsGolfCandidate.Match.Tapered.Contest
open ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
open ShrincsGolfCandidate.S2769 (Tr Ctx VT Judge St Half agree PairGood merkleNodeOf
  nextM addM batchM fillM lastM restU searchM fullU)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795 (SKIP_K)
open ShrincsGolfCandidate.S2795.Budgets (extend)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Red.Gen (Plan unif)
open scoped ENNReal

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 80000

set_option exponentiation.threshold 2048
attribute [local irreducible] treeShape searchM fullU leafList srchCap srchVal encode packHT packFts

noncomputable section

/-! ### 4. Locality Lemmas for `plantIdealSpec` -/

private theorem runS_searchSkipM_ok {β : Type} (inp : Nat → Query) (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel start k i (f : Nat → Answer) c0 v,
      (runS f (searchSkipM inp dec ok fuel start k) i).1 = some (c0, v) → ok v = true
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, start, k, i, f, c0, v, h => by
    rw [searchSkipM.eq_def, runS_bind, runS_hQuery] at h
    cases hd : dec (f i) with
    | none =>
      rw [hd] at h; dsimp only at h
      exact runS_searchSkipM_ok inp dec ok fuel (start + 1) k (i + 1) f c0 v h
    | some u =>
      rw [hd] at h; dsimp only at h
      by_cases hok : ok u = true
      · rw [if_pos hok, runS_pure, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hok
      · rw [if_neg hok] at h
        cases k with
        | zero => cases h
        | succ k' => exact runS_searchSkipM_ok inp dec ok fuel (start + 1) k' (i + 1) f c0 v h

private theorem runS_searchSkipM_ge {β : Type} (inp : Nat → Query) (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel start k i (f : Nat → Answer) c0 v,
      (runS f (searchSkipM inp dec ok fuel start k) i).1 = some (c0, v) → start ≤ c0
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, start, k, i, f, c0, v, h => by
    rw [searchSkipM.eq_def, runS_bind, runS_hQuery] at h
    cases hd : dec (f i) with
    | none =>
      rw [hd] at h; dsimp only at h
      have := runS_searchSkipM_ge inp dec ok fuel (start + 1) k (i + 1) f c0 v h; omega
    | some u =>
      rw [hd] at h; dsimp only at h
      by_cases hok : ok u = true
      · rw [if_pos hok, runS_pure, Option.some.injEq, Prod.mk.injEq] at h; omega
      · rw [if_neg hok] at h
        cases k with
        | zero => cases h
        | succ k' =>
          have := runS_searchSkipM_ge inp dec ok fuel (start + 1) k' (i + 1) f c0 v h; omega

private theorem runS_searchSkipM_prefix {β : Type} (inp : Nat → Query) (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel start k i (f f' : Nat → Answer) c0 v,
      (runS f (searchSkipM inp dec ok fuel start k) i).1 = some (c0, v) →
      (∀ j, i ≤ j → j ≤ i + (c0 - start) → f j = f' j) →
      (runS f' (searchSkipM inp dec ok fuel start k) i).1 = some (c0, v)
  | 0, _, _, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, start, k, i, f, f', c0, v, h, hEq => by
    rw [searchSkipM.eq_def, runS_bind, runS_hQuery] at h ⊢
    have hfi : f i = f' i := hEq i le_rfl (by omega)
    rw [← hfi]
    cases hd : dec (f i) with
    | none =>
      rw [hd] at h; dsimp only at h ⊢
      have hge := runS_searchSkipM_ge inp dec ok fuel (start + 1) k (i + 1) f c0 v h
      exact runS_searchSkipM_prefix inp dec ok fuel (start + 1) k (i + 1) f f' c0 v h
        (fun j hj1 hj2 => hEq j (by omega) (by omega))
    | some u =>
      rw [hd] at h; dsimp only at h ⊢
      by_cases hok : ok u = true
      · rw [if_pos hok] at h ⊢; exact h
      · rw [if_neg hok] at h ⊢
        cases k with
        | zero => exact h
        | succ k' =>
          have hge := runS_searchSkipM_ge inp dec ok fuel (start + 1) k' (i + 1) f c0 v h
          exact runS_searchSkipM_prefix inp dec ok fuel (start + 1) k' (i + 1) f f' c0 v h
            (fun j hj1 hj2 => hEq j (by omega) (by omega))

private theorem runS_searchSkipM_lt {β : Type} (inp : Nat → Query) (dec : Answer → Option β) (ok : β → Bool) :
    ∀ fuel start k i (f : Nat → Answer) c0 v,
      (runS f (searchSkipM inp dec ok fuel start k) i).1 = some (c0, v) → c0 < start + fuel
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, start, k, i, f, c0, v, h => by
    rw [searchSkipM.eq_def, runS_bind, runS_hQuery] at h
    cases hd : dec (f i) with
    | none =>
      rw [hd] at h; dsimp only at h
      have := runS_searchSkipM_lt inp dec ok fuel (start + 1) k (i + 1) f c0 v h; omega
    | some u =>
      rw [hd] at h; dsimp only at h
      by_cases hok : ok u = true
      · rw [if_pos hok, runS_pure, Option.some.injEq, Prod.mk.injEq] at h; omega
      · rw [if_neg hok] at h
        cases k with
        | zero => cases h
        | succ k' =>
          have := runS_searchSkipM_lt inp dec ok fuel (start + 1) k' (i + 1) f c0 v h; omega

private theorem spec_word_valid (c : HTab) (lf : LeafIdx) (ds : List Nat)
    (h : wordAt (plantHtSpec c) lf = some ds) : HT.validDigits lf.1.val ds = true := by
  unfold wordAt at h
  by_cases h0 : lf.1.val = 0
  · rw [dif_pos h0, Option.map_eq_some_iff] at h
    obtain ⟨⟨ctr0, ds'⟩, hctr, rfl⟩ := h
    dsimp only [plantHtSpec] at hctr
    unfold ctrRes ctrProg0 at hctr
    rw [h0]
    exact runS_searchSkipM_ok _ _ _ _ _ _ _ _ _ _ hctr
  · rw [dif_neg h0, Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ys⟩, hst, rfl⟩ := h
    let l' : Fin 4 := ⟨lf.1.val - 1, by omega⟩
    have hl' : l'.val < 3 := by dsimp only [l']; have := lf.1.isLt; omega
    have hdl : DigitsLt l'.val [] := by
      intro i; simp only [List.getD_nil]
      have hlc : l'.val = 0 ∨ l'.val = 1 ∨ l'.val = 2 := by omega
      rcases hlc with h | h | h <;> rw [h] <;> decide
    have hev := eval_signTreeM_plant (0 : Seed) c (fun _ => 0) (posOf lf.1 lf.2.1 lf.2.2) l' hl' [] hdl
    dsimp only [plantHtSpec] at hst
    rw [hst] at hev
    unfold signTreeM at hev; dsimp only at hev
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hev
    generalize eq : evalWithAnswerFn (plantH (0 : Seed) c (fun _ => 0)) (fullU ..) = out at hev
    cases out with
    | none => cases hev
    | some q =>
      obtain ⟨-, zs, hy, hok⟩ := SearchProof.up_good (plantH (0 : Seed) c (fun _ => 0)) _ _ _ _ q eq
      dsimp only at hev
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ask, evalWithAnswerFn_hQuery, hy,
        Option.getD_some, Option.some.injEq, Prod.mk.injEq] at hev
      have hl_eq : l'.val + 1 = lf.1.val := by dsimp only [l']; omega
      rw [← hl_eq]; exact hev.2 ▸ hok

private def LvRelLt (ask : Nat → Nat → Nat → Node → Node → Query) (K : Nat)
    (lv lv' : Nat → Nat → Node × Node) (q q' : Query) : Prop :=
  (∃ k i n, k < K ∧ q = ask k i n (lv k i).1 (lv k i).2 ∧ q' = ask k i n (lv' k i).1 (lv' k i).2) ∨
  q = q'

private theorem next_like_lt (ask : Nat → Nat → Nat → Node → Node → Query) (K : Nat)
    (lv lv' : Nat → Nat → Node × Node) :
    ∀ (t : Tr) (k i : Nat), k < K → ∀ (s : St),
      Like (LvRelLt ask K lv lv') (nextM ⟨ask, lv⟩ t k i s) (nextM ⟨ask, lv'⟩ t k i s)
  | .tip r, k, i, hk, .tip seen => by
    unfold nextM; split_ifs
    · exact (Like.query (.inl ⟨k, i, seen.length, hk, rfl, rfl⟩)).bind fun _ => .pure _
    · exact .pure _
  | .join b n tl tr, k, i, hk, .join seen l r xs ys q => by
    unfold nextM; split_ifs
    · refine (fill_like b (next_like_lt ask K lv lv' tl (k - 1) (2 * i) (by omega))
        (next_like_lt ask K lv lv' tr (k - 1) (2 * i + 1) (by omega)) _ _).bind fun ⟨ok, h⟩ => ?_
      dsimp only; split
      · exact (Like.query (.inr rfl)).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
  | .tip _, _, _, _, .join .. => .pure _
  | .join .., _, _, _, .tip _ => .pure _

private theorem add_like_lt (ask : Nat → Nat → Nat → Node → Node → Query) (K : Nat)
    (lv lv' : Nat → Nat → Node × Node) (k i : Nat) :
    ∀ ps m, Like (LvRelLt ask K lv lv') (addM ⟨ask, lv⟩ k i ps m) (addM ⟨ask, lv'⟩ k i ps m)
  | [], _ => .pure _
  | p :: ps, m => by
    unfold addM; split_ifs
    · exact add_like_lt ask K lv lv' k i ps m
    · exact (Like.query (.inr rfl)).bind fun _ => add_like_lt ask K lv lv' k i ps _

private theorem batch_like_lt (ask : Nat → Nat → Nat → Node → Node → Query) (K : Nat)
    (lv lv' : Nat → Nat → Node × Node) :
    ∀ (t : Tr) (k i : Nat), k < K → ∀ (s : St),
      Like (LvRelLt ask K lv lv') (batchM ⟨ask, lv⟩ t k i s) (batchM ⟨ask, lv'⟩ t k i s)
  | .tip r, k, i, hk, .tip seen => by
    unfold batchM
    refine (forL_like (fun n => (Like.query (.inl ⟨k, i, n, hk, rfl, rfl⟩)).bind fun _ => .pure _) _).bind fun _ => .pure _
  | .join b n tl tr, k, i, hk, .join seen l r _ _ _ => by
    unfold batchM
    exact (batch_like_lt ask K lv lv' tl (k - 1) (2 * i) (by omega) l).bind fun _ =>
      (batch_like_lt ask K lv lv' tr (k - 1) (2 * i + 1) (by omega) r).bind fun _ =>
      (add_like_lt ask K lv lv' k i _ seen).bind fun _ => .pure _
  | .tip _, _, _, _, .join .. => .pure _
  | .join .., _, _, _, .tip _ => .pure _

private theorem lastM_like_lt (ask : Nat → Nat → Nat → Node → Node → Query) (K : Nat)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (k : Nat) :
    ∀ j ps, Like (LvRelLt ask K lv lv') (lastM ⟨ask, lv⟩ A k j ps) (lastM ⟨ask, lv'⟩ A k j ps)
  | _, [] => .pure none
  | j, p :: ps => by
    unfold lastM
    refine (Like.query (.inr rfl)).bind fun a => ?_
    split_ifs
    · exact .pure (some p)
    · exact .pure none
    · exact lastM_like_lt ask K lv lv' A k _ ps

private theorem restU_like_lt (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (b n : Nat) (tl tr : Tr) (k j : Nat) (h : Half)
    (hk : 0 < k) :
    Like (LvRelLt ask k lv lv') (restU ⟨ask, lv⟩ A b n tl tr k j h) (restU ⟨ask, lv'⟩ A b n tl tr k j h) := by
  unfold restU; split_ifs
  · exact (batch_like_lt ask k lv lv' tl (k - 1) 0 (by omega) h.l).bind fun _ =>
      (batch_like_lt ask k lv lv' tr (k - 1) 1 (by omega) h.r).bind fun _ => lastM_like_lt ask k lv lv' A k j _
  · exact .pure none

private theorem tryM_like_lt (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (b N : Nat) (tl tr : Tr) (k : Nat) (hk : 0 < k) :
    ∀ n j H, Like (LvRelLt ask k lv lv')
      (S2769.tryM ⟨ask, lv⟩ A (restU ⟨ask, lv⟩ A b N tl tr k) b tl tr k n j H)
      (S2769.tryM ⟨ask, lv'⟩ A (restU ⟨ask, lv'⟩ A b N tl tr k) b tl tr k n j H)
  | 0, _, _ => .pure none
  | n + 1, j, H => by
    unfold S2769.tryM
    refine (fill_like b (next_like_lt ask k lv lv' tl (k - 1) 0 (by omega))
      (next_like_lt ask k lv lv' tr (k - 1) 1 (by omega)) _ _).bind fun x => ?_
    dsimp only
    cases x.2.q with
    | nil => exact restU_like_lt ask lv lv' A b N tl tr k j x.2 hk
    | cons p q =>
      refine (Like.query (.inr rfl)).bind fun a => ?_
      split_ifs
      · exact .pure (some p)
      · exact .pure none
      · exact tryM_like_lt ask lv lv' A b N tl tr k hk n _ _

private theorem fullU_like_lt (ask : Nat → Nat → Nat → Node → Node → Query)
    (lv lv' : Nat → Nat → Node × Node) (A : Judge) (b n : Nat) (tl tr : Tr) (k : Nat) (hk : 0 < k) :
    Like (LvRelLt ask k lv lv') (fullU ⟨ask, lv⟩ A (.join b n tl tr) k) (fullU ⟨ask, lv'⟩ A (.join b n tl tr) k) := by
  unfold fullU; exact tryM_like_lt ask lv lv' A b n tl tr k hk n _ _

private theorem forall₂_idxOf_eq {α : Type} [DecidableEq α] {R : α → α → Prop} {q0 : α}
    (hR : ∀ x y, R x y → (x = q0 ↔ y = q0)) :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys → xs.idxOf q0 = ys.idxOf q0
  | [], [], .nil => rfl
  | x :: xs, y :: ys, .cons hxy htl => by
    simp only [List.idxOf_cons]
    by_cases hx : x = q0
    · have hy : y = q0 := (hR x y hxy).mp hx
      simp [hx, hy]
    · have hy : y ≠ q0 := fun h => hx ((hR x y hxy).mpr h)
      rw [beq_eq_false_iff_ne.2 hx, beq_eq_false_iff_ne.2 hy]
      simp [forall₂_idxOf_eq hR htl]

private theorem srchVal_dep_aux (ic ic' : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (h : ∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.2.2.1 ⟨l, tr, i⟩) :
    srchVal (ofIdeal ic) l tr = srchVal (ofIdeal ic') l tr := by
  have hst : srchStream (ofIdeal ic) l tr = srchStream (ofIdeal ic') l tr := by
    funext i; unfold srchStream; split_ifs with hi
    · exact h ⟨i, hi⟩
    · rfl
  unfold srchVal srchRun; rw [hst]
  by_cases hl : l.val < 3
  · simp only [srchProg0, if_pos hl]
    exact (fullU_like _ _ _ _ _ _ (srchStream (ofIdeal ic') l tr) 0).1
  · simp only [srchProg0, if_neg hl]
    exact (searchM_like _ _ _ _ _ (srchStream (ofIdeal ic') l tr) 0).1

private theorem wordAt_dep_up_aux (ic ic' : IdealTab) (l : Fin 4) (hl : l.val < 3)
    (tr : Fin (treeCount l.val))
    (h : ∀ i : Fin (srchCap l.val), ic.2.2.2.2.2.1 ⟨l, tr, i⟩ = ic'.2.2.2.2.2.1 ⟨l, tr, i⟩)
    (lf : LeafIdx) (hlf : lf.1.val = l.val + 1)
    (htr_lf : lf.2.1.val * N (l.val + 1) + lf.2.2.val = tr.val) :
    wordAt (plantHtSpec (ofIdeal ic)) lf = wordAt (plantHtSpec (ofIdeal ic')) lf := by
  have hst : srchStream (ofIdeal ic) l tr = srchStream (ofIdeal ic') l tr := by
    funext i; unfold srchStream; split_ifs with hi
    · exact h ⟨i, hi⟩
    · rfl
  unfold wordAt
  rw [dif_neg (by omega), dif_neg (by omega)]
  dsimp only [plantHtSpec]
  have hcongr : ∀ (l' : Fin 4) (hl' : l'.val < 3), l' = l →
      (signTreeOf (ofIdeal ic) (posOf lf.1 lf.2.1 lf.2.2) l' hl' []).map Prod.snd =
      (signTreeOf (ofIdeal ic') (posOf lf.1 lf.2.1 lf.2.2) l' hl' []).map Prod.snd := by
    intro l' hl' heq; subst heq
    have htr_pos : HT.tree (posOf lf.1 lf.2.1 lf.2.2) l'.val = tr.val := by
      have h1 := tree_up_eq (posOf lf.1 lf.2.1 lf.2.2) l'.val hl'
      rw [← hlf, tree_posOf, leaf_posOf] at h1
      have hN : N lf.1.val = N (l'.val + 1) := congrArg N hlf
      rw [h1]; exact (congrArg (fun x => lf.2.1.val * x + lf.2.2.val) hN).trans htr_lf
    have htr_fin : (⟨HT.tree (posOf lf.1 lf.2.1 lf.2.2) l'.val, tree_lt_treeCount _ l'⟩ : Fin (treeCount l'.val)) = tr :=
      Fin.ext htr_pos
    unfold signTreeOf; dsimp only; rw [htr_fin, srchVal_dep_aux ic ic' l' tr h]
    cases hval : srchVal (ofIdeal ic') l' tr with
    | none => rfl
    | some q =>
      simp only [Option.map_some]
      congr 1; congr 1
      unfold srchWordAns; rw [hst]
      obtain ⟨b, tl, tr', hsh⟩ := treeShape_join l'
      rw [if_pos hl'] at hsh
      have hlike := fullU_like_lt (up (context (posOf l' tr ⟨0, N_pos l'⟩) l'.val (leafList (ofIdeal ic) l' tr))
          (posOf l' tr ⟨0, N_pos l'⟩) l'.val).ask
        (context (posOf l' tr ⟨0, N_pos l'⟩) l'.val (leafList (ofIdeal ic) l' tr)).lv
        (context (posOf l' tr ⟨0, N_pos l'⟩) l'.val (leafList (ofIdeal ic') l' tr)).lv
        (judge (l'.val + 1) 0) b (mT l'.val) tl tr' (ht l'.val) (by have := ht_ge_9 l'; omega)
        (srchStream (ofIdeal ic') l' tr) 0
      have hrel : List.Forall₂ (LvRelLt (up (context (posOf l' tr ⟨0, N_pos l'⟩) l'.val (leafList (ofIdeal ic) l' tr))
            (posOf l' tr ⟨0, N_pos l'⟩) l'.val).ask (ht l'.val)
          (context (posOf l' tr ⟨0, N_pos l'⟩) l'.val (leafList (ofIdeal ic) l' tr)).lv
          (context (posOf l' tr ⟨0, N_pos l'⟩) l'.val (leafList (ofIdeal ic') l' tr)).lv)
          (srchRun (ofIdeal ic) l' tr).2 (srchRun (ofIdeal ic') l' tr).2 := by
        unfold srchRun; rw [hst]
        simp only [srchProg0, if_pos hl', hsh]
        exact hlike.2
      refine congrArg (fun idx => hit (l'.val + 1) 0 (srchStream (ofIdeal ic') l' tr idx)) (forall₂_idxOf_eq (fun x y hxy => ?_) hrel)
      rcases hxy with ⟨k, i, n, hk, hx, hy⟩ | rfl
      · simp only [up, if_neg (Nat.ne_of_lt hk)] at hx hy
        have hx7 : x.2.toNat % 256 = 7 := by
          rw [hx]; unfold context HT.parent HT.block asQuery; dsimp only
          rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
        have hy7 : y.2.toNat % 256 = 7 := by
          rw [hy]; unfold context HT.parent HT.block asQuery; dsimp only
          rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
        have hq8 : (asQuery (HT.wordBlock (posOf lf.1 lf.2.1 lf.2.2) (l'.val + 1) 0 (nodes q))).2.toNat % 256 = 8 := by
          unfold HT.wordBlock HT.block asQuery; dsimp only
          rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
        constructor
        · intro heq; rw [heq] at hx7; omega
        · intro heq; rw [heq] at hy7; omega
      · exact Iff.rfl
  exact hcongr ⟨lf.1.val - 1, by have := lf.1.isLt; omega⟩ (by dsimp only; have := lf.1.isLt; omega) (Fin.ext (by change lf.1.val - 1 = l.val; omega))

/-! ### 5. Instantiation of `plantIdealSpec : IdealSpec` -/

private theorem srchProg0_len_le (c0 : HTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X : Fin (srchCap l.val) → Answer) :
    (runS' (extFin' X) (srchProg0 c0 l tr) 0).2.length ≤ srchCap l.val := by
  have h1 := srchRun_updSrchSlice (toIdeal c0) l tr X
  have hprog : srchProg0 (ofIdeal (toIdeal c0)) l tr = srchProg0 c0 l tr := by
    unfold srchProg0; rw [leafList_ofIdeal_toIdeal]
  rw [hprog] at h1
  rw [← h1]
  exact (srchRun_props (ofIdeal (updSrchSlice (toIdeal c0) l tr X)) l tr).2.1

private theorem srchProg0_nontip_salt0 (c0 : HTab) (l : Fin 4) (tr : Fin (treeCount l.val))
    (X : Fin (srchCap l.val) → Answer) (idx height salt : Nat) (ab : Node × Node)
    (hidx : idx < 1024) (hht : height + 1 < ht l.val) (hsalt : salt < 128)
    (hnt : ¬ (height = 0 ∨ (height = 1 ∧ deep l.val / 2 ≤ 2 * idx)))
    (hmem : asQuery (HT.parent l.val tr.val idx height salt ab) ∈
      (runS' (extFin' X) (srchProg0 c0 l tr) 0).2) :
    salt = 0 := by
  have h1 := srchRun_updSrchSlice (toIdeal c0) l tr X
  have hprog : srchProg0 (ofIdeal (toIdeal c0)) l tr = srchProg0 c0 l tr := by
    unfold srchProg0; rw [leafList_ofIdeal_toIdeal]
  rw [hprog] at h1
  rw [← h1] at hmem
  rcases srchRun_tip_nontip (ofIdeal (updSrchSlice (toIdeal c0) l tr X)) l tr _ hmem with
    ⟨idx', height', salt', ab', hidx', hht', hsalt', hq_eq, _, hnt'⟩ | ⟨_, p, ab', _, hq_eq⟩
  · have hht10 : ht l.val ≤ 10 := treeShape_ht l
    obtain ⟨rfl, rfl, rfl, _⟩ := parent_block_decode (l := l) (tr := tr)
      hidx (by omega) hsalt hidx' (by omega) hsalt' (asQuery_inj hq_eq)
    exact hnt' hnt
  · have ht7 : (asQuery (HT.parent l.val tr.val idx height salt ab)).2.toNat % 256 = 7 := by
      unfold HT.parent HT.block asQuery; dsimp only
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
    have ht8 : (asQuery (HT.wordBlock p (l.val + 1) 0 ab')).2.toNat % 256 = 8 := by
      unfold HT.wordBlock HT.block asQuery; dsimp only
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 512 by decide)]; omega
    rw [hq_eq] at ht7; omega

private theorem pr_unif_congr {α : Type} [Fintype α] [Nonempty α]
    {S1 S2 : α → Prop} {h1 : ∃ x, S1 x} {h2 : ∃ x, S2 x} {P1 P2 : α → Prop}
    (hS : S1 = S2) (hP : P1 = P2) :
    Pr[P1 | unif S1 h1] = Pr[P2 | unif S2 h2] := by
  subst hS; subst hP; rfl

private theorem srchProg0_idx_congr (c : HTab) (l1 l2 : Fin 4)
    (t1 : Fin (treeCount l1.val)) (t2 : Fin (treeCount l2.val))
    (hl : l1 = l2) (ht : HEq t1 t2) :
    srchProg0 c l1 t1 = srchProg0 c l2 t2 := by
  subst hl; cases ht; rfl

private theorem plant_srch_nontip_bound (ic0 : IdealTab) (l : Fin 4) (tr : Fin (treeCount l.val)) (q : Query)
    (hq : (∃ idx height salt ab,
        idx < 1024 ∧ height < ht l.val - 1 ∧ salt < 128 ∧ ¬ isTipParent l height idx ∧
        q = asQuery (HT.parent l.val tr.val idx height salt ab)) ∨
      (∃ (hl : l.val < 3) (p : Pos) (ab : Node × Node),
        HT.tree p l.val = tr.val ∧ q = asQuery (HT.wordBlock p (l.val + 1) 0 ab))) :
    let Ssub : (Fin (srchCap l.val) → Answer) → Prop := fun X =>
      if l.val < 3 then ((plantHtSpec (ofIdeal (updSrchSlice ic0 l tr X))).srchVal l tr).isSome =
        ((plantHtSpec (ofIdeal ic0)).srchVal l tr).isSome
      else topSummaryOf ((plantHtSpec (ofIdeal (updSrchSlice ic0 l tr X))).srchVal l tr) =
        topSummaryOf ((plantHtSpec (ofIdeal ic0)).srchVal l tr)
    Pr[fun X => q ∈ (srchRun (ofIdeal (updSrchSlice ic0 l tr X)) l tr).2 |
        unif Ssub ⟨getSrchSlice ic0 l tr, by dsimp only [Ssub]; rw [updSrchSlice_getSrchSlice]; split_ifs <;> rfl⟩] ≤
      frN (srchCap l.val ^ 2) (2 ^ 222) := by
  have hq' : (∃ idx height salt ab, idx < 1024 ∧ height + 1 < ht l.val ∧ salt < 128 ∧
        ¬ (height = 0 ∨ (height = 1 ∧ deep l.val / 2 ≤ 2 * idx)) ∧
        q = asQuery (HT.parent l.val tr.val idx height salt ab)) ∨
      (l.val < 3 ∧ ∃ p ab, HT.tree p l.val = tr.val ∧ q = asQuery (HT.wordBlock p (l.val + 1) 0 ab)) := by
    rcases hq with ⟨idx, height, salt, ab, h1, h2, h3, h4, h5⟩ | ⟨hl, p, ab, htr, h5⟩
    · exact Or.inl ⟨idx, height, salt, ab, h1, by omega, h3, h4, h5⟩
    · exact Or.inr ⟨hl, p, ab, htr, h5⟩
  have hb := srch_nontip_shift_bound (ofIdeal ic0) l tr q
    (srchProg0_len_le (ofIdeal ic0) l tr) (srchProg0_nontip_salt0 (ofIdeal ic0) l tr)
    hq' (getSrchSlice ic0 l tr)
  have heq_val0 : srchVal (ofIdeal ic0) l tr =
      (runS' (extFin' (getSrchSlice ic0 l tr)) (srchProg0 (ofIdeal ic0) l tr) 0).1 := by
    rw [← srchVal_updSrchSlice ic0 l tr (getSrchSlice ic0 l tr), updSrchSlice_getSrchSlice]
  have hS : (fun X =>
      if l.val < 3 then ((plantHtSpec (ofIdeal (updSrchSlice ic0 l tr X))).srchVal l tr).isSome =
        ((plantHtSpec (ofIdeal ic0)).srchVal l tr).isSome
      else topSummaryOf ((plantHtSpec (ofIdeal (updSrchSlice ic0 l tr X))).srchVal l tr) =
        topSummaryOf ((plantHtSpec (ofIdeal ic0)).srchVal l tr)) =
      (fun X =>
        if l.val < 3 then (runS' (extFin' X) (srchProg0 (ofIdeal ic0) l tr) 0).1.isSome =
          (runS' (extFin' (getSrchSlice ic0 l tr)) (srchProg0 (ofIdeal ic0) l tr) 0).1.isSome
        else (runS' (extFin' X) (srchProg0 (ofIdeal ic0) l tr) 0).1.map
            (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2)) =
          (runS' (extFin' (getSrchSlice ic0 l tr)) (srchProg0 (ofIdeal ic0) l tr) 0).1.map
            (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2))) := by
    funext X
    dsimp only [plantHtSpec, topSummaryOf]
    rw [srchVal_updSrchSlice, heq_val0]
  have hP : (fun X => q ∈ (srchRun (ofIdeal (updSrchSlice ic0 l tr X)) l tr).2) =
      (fun X => q ∈ (runS' (extFin' X) (srchProg0 (ofIdeal ic0) l tr) 0).2) := by
    funext X; rw [srchRun_updSrchSlice]
  dsimp only; rw [pr_unif_congr hS hP]
  dsimp only at hb; exact hb

private theorem plant_root_early_aux (ic0 : IdealTab) (ab : Node × Node)
    (P3 : OracleComp HashSpec (Option (VT × VT)))
    (hP3 : ∀ X : Fin (srchCap 3) → Answer,
      srchVal (ofIdeal (updSrchSlice ic0 l3 tr3 X)) l3 tr3 = (runS' (extFin' X) P3 0).1)
    (hb : let res := fun X : Fin (srchCap 3) → Answer => runS' (extFin' X) P3 0
      let Ssub := fun X =>
        (res X).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2)) =
        (res (getSrchSlice ic0 l3 tr3)).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2))
      Pr[fun X => ∃ pair, (res X).1 = some pair ∧ ab = nodes pair |
        unif Ssub ⟨getSrchSlice ic0 l3 tr3, rfl⟩] ≤
        ((1 : Nat) : ℝ≥0∞) / (((2 ^ 101 / 154000) ^ 2 : Nat) : ℝ≥0∞)) :
    let Ssub : (Fin (srchCap 3) → Answer) → Prop := fun X =>
      topSummaryOf ((plantHtSpec (ofIdeal (updSrchSlice ic0 l3 tr3 X))).srchVal l3 tr3) =
        topSummaryOf ((plantHtSpec (ofIdeal ic0)).srchVal l3 tr3)
    Pr[fun X => ∃ pair, (plantHtSpec (ofIdeal (updSrchSlice ic0 l3 tr3 X))).srchVal l3 tr3 = some pair ∧ ab = nodes pair |
        unif Ssub ⟨getSrchSlice ic0 l3 tr3, by dsimp only [Ssub]; rw [updSrchSlice_getSrchSlice]⟩] ≤
      frN 1 ((2 ^ 101 / 154000) ^ 2) := by
  have heq_val0 : srchVal (ofIdeal ic0) l3 tr3 = (runS' (extFin' (getSrchSlice ic0 l3 tr3)) P3 0).1 := by
    rw [← hP3 (getSrchSlice ic0 l3 tr3), updSrchSlice_getSrchSlice]
  have hS : (fun X => topSummaryOf ((plantHtSpec (ofIdeal (updSrchSlice ic0 l3 tr3 X))).srchVal l3 tr3) =
        topSummaryOf ((plantHtSpec (ofIdeal ic0)).srchVal l3 tr3)) =
      (fun X => (runS' (extFin' X) P3 0).1.map (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2)) =
        (runS' (extFin' (getSrchSlice ic0 l3 tr3)) P3 0).1.map
          (fun pr => ((topStrip pr.1.val).2, (topStrip pr.2.val).2))) := by
    funext X; dsimp only [plantHtSpec, topSummaryOf]; rw [hP3, heq_val0]
  have hP : (fun X => ∃ pair, (plantHtSpec (ofIdeal (updSrchSlice ic0 l3 tr3 X))).srchVal l3 tr3 = some pair ∧ ab = nodes pair) =
      (fun X => ∃ pair, (runS' (extFin' X) P3 0).1 = some pair ∧ ab = nodes pair) := by
    funext X; dsimp only [plantHtSpec]; rw [hP3]
  dsimp only
  rw [pr_unif_congr hS hP]
  dsimp only at hb
  exact hb

private theorem plant_root_early_bound (ic0 : IdealTab) (ab : Node × Node) :
    let Ssub : (Fin (srchCap 3) → Answer) → Prop := fun X =>
      topSummaryOf ((plantHtSpec (ofIdeal (updSrchSlice ic0 l3 tr3 X))).srchVal l3 tr3) =
        topSummaryOf ((plantHtSpec (ofIdeal ic0)).srchVal l3 tr3)
    Pr[fun X => ∃ pair, (plantHtSpec (ofIdeal (updSrchSlice ic0 l3 tr3 X))).srchVal l3 tr3 = some pair ∧ ab = nodes pair |
        unif Ssub ⟨getSrchSlice ic0 l3 tr3, by dsimp only [Ssub]; rw [updSrchSlice_getSrchSlice]⟩] ≤
      frN 1 ((2 ^ 101 / 154000) ^ 2) := by
  have hlen3 : ∀ X : Fin (srchCap 3) → Answer,
      (runS' (extFin' X) (srchProg0 (ofIdeal ic0) ⟨3, by decide⟩ ⟨0, by decide⟩) 0).2.length ≤ srchCap 3 := by
    intro X
    rw [srchProg0_idx_congr (ofIdeal ic0) _ l3 _ tr3 (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))]
    exact srchProg0_len_le (ofIdeal ic0) l3 tr3 X
  exact plant_root_early_aux ic0 ab _
    (fun X => by
      rw [srchVal_updSrchSlice, srchProg0_idx_congr (ofIdeal ic0) l3 _ tr3 _ (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))])
    (root_early_shift_bound (ofIdeal ic0) ab hlen3 (getSrchSlice ic0 l3 tr3))

def plantIdealSpec : IdealSpec where
  S ic := plantHtSpec (ofIdeal ic)
  srchQ ic l tr := (srchRun (ofIdeal ic) l tr).2
  ctrRes_dep ic ic' p h := by
    have hst : ctrStream (ofIdeal ic) p = ctrStream (ofIdeal ic') p := by
      funext i; unfold ctrStream; split_ifs with hi
      · exact h ⟨i, hi⟩
      · rfl
    dsimp only [plantHtSpec]
    unfold ctrRes ctrProg0; rw [hst]
    exact (searchSkipM_sim _ _ _ _ _ _ _ (ctrStream (ofIdeal ic') p) 0).1
  ctrRes_prefix ic ic' p ctr0 ds0 hres hpref := by
    dsimp only [plantHtSpec] at hres ⊢
    unfold ctrRes ctrProg0 at hres ⊢
    have hlt := runS_searchSkipM_lt _ _ _ (CR 0) 0 SKIP_K 0 (ctrStream (ofIdeal ic) p) ctr0 ds0 hres
    have hsim := (searchSkipM_sim
      (fun ctr => asQuery (HT.wordBlock p 0 ctr (ftsRoots (ofIdeal ic) p)))
      (fun ctr => asQuery (HT.wordBlock p 0 ctr (ftsRoots (ofIdeal ic') p)))
      (hit 0 0) (HT.validDigits 0) (CR 0) 0 SKIP_K (ctrStream (ofIdeal ic') p) 0).1
    rw [← hsim]
    refine runS_searchSkipM_prefix _ _ _ (CR 0) 0 SKIP_K 0 _ _ ctr0 ds0 hres fun j _ hj => ?_
    unfold ctrStream
    have hjlt : j < CR 0 := by omega
    rw [dif_pos hjlt, dif_pos hjlt]
    exact hpref ⟨j, hjlt⟩ (by dsimp only; omega)
  srchVal_dep := srchVal_dep_aux
  srchQ_dep ic ic' l tr hl hs :=
    congrArg Prod.snd (srchRun_congr (ofIdeal ic) (ofIdeal ic') l tr hl hs)
  wordAt_dep_up := wordAt_dep_up_aux
  word_valid ic lf ds h := spec_word_valid (ofIdeal ic) lf ds h
  srchQ_shape ic l tr q hq := by
    rcases srchRun_tip_nontip (ofIdeal ic) l tr q hq with
      ⟨idx, height, salt, ab, h1, h2, h3, h4, h5, _⟩ | hword
    · exact Or.inl ⟨idx, height, salt, ab, h1, h2, h3, h4, h5⟩
    · exact Or.inr hword
  srch_nontip_bound := plant_srch_nontip_bound
  root_early_bound := plant_root_early_bound

/-! ### 6. Domain-Restricted Planting Bijection (`plantEquiv`, `extend_plantEquiv`) -/

def FullDom (D : Finset Query) : Prop := ∀ b : Block, asQuery b ∈ D

theorem keyLoc_is_block (seed : Seed) (c : HTab) (k : HKey) (q : Query)
    (h : keyLoc seed c k = some q) : ∃ b : Block, q = asQuery b := by
  cases k with
  | fts k =>
    unfold keyLoc at h; exact ⟨_, (Option.some.inj h).symm⟩
  | prf k =>
    rcases k with ⟨⟨l, tr, g⟩, idx⟩
    unfold keyLoc at h; exact ⟨_, (Option.some.inj h).symm⟩
  | chain k =>
    rcases k with ⟨lf, ci, st⟩
    unfold keyLoc at h; exact ⟨_, (Option.some.inj h).symm⟩
  | leaf lf =>
    unfold keyLoc at h; exact ⟨_, (Option.some.inj h).symm⟩
  | ctr p i =>
    unfold keyLoc at h; exact ⟨_, (Option.some.inj h).symm⟩
  | srch k =>
    rcases k with ⟨l, tr, i⟩
    unfold keyLoc at h
    have hmem : q ∈ (srchRun c l tr).2 := List.mem_of_getElem? h
    rcases (srchRun_props c l tr).2.2 q hmem with
      ⟨_, _, _, _, _, _, _, _, _, _, _, hq⟩ | ⟨_, _, _, hq⟩
    · exact ⟨_, hq⟩
    · exact ⟨_, hq⟩
  | root =>
    unfold keyLoc rootLocOf at h
    cases ht : topPair c with
    | none => rw [ht] at h; cases h
    | some pair => rw [ht] at h; exact ⟨_, (Option.some.inj h).symm⟩

noncomputable def plantEquiv (seed : Seed) (D : Finset Query) :
    HTab × ({q // q ∈ D} → Answer) ≃ HTab × ({q // q ∈ D} → Answer) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 ((plantPlan seed).restrict (· ∈ D)).plant_inj)

theorem extend_plantEquiv (seed : Seed) (D : Finset Query) (hFull : FullDom D)
    (c : HTab) (g : {q // q ∈ D} → Answer) :
    extend D ∅ (plantEquiv seed D (c, g)).2 = plantH seed c (extend D ∅ g) := by
  funext q
  unfold extend
  simp only [QueryCache.empty_apply, Option.getD_none]
  by_cases hq : q ∈ D
  · rw [dif_pos hq]
    have hp := (plantPlan seed).restrict_plant (· ∈ D) c (extend D ∅ g) ⟨q, hq⟩
    have hg_eq : (fun d : {r // r ∈ D} => extend D ∅ g d.1) = g := by
      funext ⟨r, hr⟩; simp [extend, hr]
    rw [hg_eq] at hp
    exact hp
  · rw [dif_neg hq]
    have hnone : ∀ k, (plantPlan seed).loc c k ≠ some q := by
      intro k hk
      obtain ⟨b, rfl⟩ := keyLoc_is_block seed c k q hk
      exact hq (hFull b)
    rw [plantH, (plantPlan seed).plant_none hnone]
    simp [hq]

end

#print axioms plantIdealSpec
#print axioms extend_plantEquiv

end ShrincsGolfCandidate.Match.Tapered.Comparison
