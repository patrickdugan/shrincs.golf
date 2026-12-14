import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.Match.SearchShape
import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.Match.SignerScan
import ShrincsGolfCandidate.S2795.RedFts

section
/-!
# The matched search with a twin rule that can be proved (`SignerSearch.lean`)

`searchM` has the type of `searchM` and the same lazy phase. The second phase (`batchM`) differs: every node first completes the list that the lazy
phase reads from (`full`), and drops a value if any input that the node has examined has the same value. So what a node examines depends only on the
hashes strictly below it, and `SearchAll.full_fail` applies. Answers are reused; a node examines at most `2 n` inputs, so `Tr.hard` stays.

`E` (complete lists), `UV` (usable values), `Lz`, `Lx` (examined inputs after the lazy and after the second phase) say what the program computes
for a fixed hash.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon)

/-! ### Model for a fixed hash -/

section
variable (h : Hash) (c : Ctx)

/-- Value of a nonce node with nonce `n`, and of an inner node with children `p`. -/
def tv (k i n : Nat) : Node := merkleNodeOf (h (c.ask k i n (c.lv k i).1 (c.lv k i).2))
def jv (k i : Nat) (p : Node × Node) : Node := merkleNodeOf (h (c.ask k i 0 p.1 p.2))

/-- Complete list of values of a node. -/
def E : Tr → Nat → Nat → List Node
  | .tip r, k, i => (List.range r).map (tv h c k i)
  | .join b n l r, k, i => (dl b n (E l (k - 1) (2 * i)) (E r (k - 1) (2 * i + 1))).map (jv h c k i)

/-- All pairs of the children, and the half-steps until `m` pairs are found. -/
def D (b : Nat) (l r : Tr) (k i : Nat) : List (Node × Node) :=
  disc (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) ((E h c l (k - 1) (2 * i)).length + (E h c r (k - 1) (2 * i + 1)).length)
def ta (b : Nat) (l r : Tr) (k i m : Nat) : Nat := tauH (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) m

/-- Usable values of a node in the second phase. -/
def UV : Tr → Nat → Nat → List Node
  | .tip r, k, i => lon (E h c (.tip r) k i) (E h c (.tip r) k i)
  | .join b n l r, k, i =>
    let C := (prs (agree b) (UV l (k - 1) (2 * i)) (UV r (k - 1) (2 * i + 1))).take n
    lon ((((D h c b l r k i).take n ++ C).dedup).map (jv h c k i)) (C.map (jv h c k i))

/-- Examined inputs, node by node. -/
inductive Lt
  | tip (l : List Nat)
  | join (J : List (Node × Node)) (a b : Lt)

/-- The calls of examined inputs. -/
def Lt.qs : Lt → Nat → Nat → List Query
  | .tip l, k, i => l.map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2
  | .join J a b, k, i => J.map (fun p => c.ask k i 0 p.1 p.2) ++ (a.qs (k - 1) (2 * i) ++ b.qs (k - 1) (2 * i + 1))

/-- Examined inputs of a state. -/
def lt : St → Lt
  | .tip seen => .tip (List.range seen.length)
  | .join seen l r _ _ _ => .join (seen.map Prod.fst) (lt l) (lt r)

/-- Examined inputs when the lazy phase has read `m` entries of the node. -/
def Lz : Tr → Nat → Nat → Nat → Lt
  | .tip _, _, _, m => .tip (List.range m)
  | .join b _ l r, k, i, m => .join ((D h c b l r k i).take m) (Lz l (k - 1) (2 * i) ((ta h c b l r k i m + 1) / 2))
      (Lz r (k - 1) (2 * i + 1) (ta h c b l r k i m / 2))

/-- Examined inputs after the second phase. -/
def Lx : Tr → Nat → Nat → Lt
  | .tip r, _, _ => .tip (List.range r)
  | .join b n l r, k, i => .join ((D h c b l r k i).take n ++ (prs (agree b) (UV h c l (k - 1) (2 * i)) (UV h c r (k - 1) (2 * i + 1))).take n).dedup
      (Lx l (k - 1) (2 * i)) (Lx r (k - 1) (2 * i + 1))

/-- A chosen node made of examined inputs; no other examined input of the same node has the same value. -/
def Alone : Tr → Nat → Nat → Lt → VT → Prop
  | .tip r, k, i, .tip l, .low v n => n < r ∧ v = tv h c k i n ∧ n ∈ l ∧ ∀ n' ∈ l, tv h c k i n' = v → n' = n
  | .join b _ tl tr, k, i, .join J x y, .up v a a' => agree b a.val a'.val = true ∧ v = jv h c k i (a.val, a'.val) ∧ (a.val, a'.val) ∈ J ∧
      (∀ p ∈ J, jv h c k i p = v → p = (a.val, a'.val)) ∧ Alone tl (k - 1) (2 * i) x a ∧ Alone tr (k - 1) (2 * i + 1) y a'
  | _, _, _, _, _ => False

theorem Alone.good : ∀ {t : Tr} {k i : Nat} {L : Lt} {v : VT}, Alone h c t k i L v → v.Good h c t k i
  | .tip _, _, _, .tip _, .low _ _, e => ⟨e.1, e.2.1⟩
  | .join .., _, _, .join .., .up .., e => ⟨e.1, e.2.1, e.2.2.2.2.1.good, e.2.2.2.2.2.good⟩
  | .tip _, _, _, .tip _, .up .., e => e.elim
  | .tip _, _, _, .join .., _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .tip _, _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .join .., .low .., e => e.elim

/-- Number of calls. -/
def Lt.sz : Lt → Nat
  | .tip l => l.length
  | .join J a b => J.length + (a.sz + b.sz)
theorem Lt.length_qs : ∀ (L : Lt) (k i : Nat), (L.qs c k i).length = L.sz
  | .tip _, _, _ => List.length_map _
  | .join J a b, k, i => by simp only [qs, sz, List.length_append, List.length_map, length_qs a, length_qs b]

end
end ShrincsGolfCandidate.S2769.Signer

/-! # The lazy phase reads its lists in the order of the model, for every hash (`SignerLazy.lean`) -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon lt_tauH disc_prefix mem_disc)

attribute [local irreducible] merkleNodeOf

/-! ### Stopping time -/

section
variable {α : Type} (r : α → α → Bool) (X Y : List α)

theorem tauH_le (T : Nat) : tauH r X Y T ≤ X.length + Y.length :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem tauH_eq {T s : Nat} (hs : s ≤ X.length + Y.length) (h1 : ∀ s' < s, (disc r X Y s').length < T) (h2 : T ≤ (disc r X Y s).length) :
    tauH r X Y T = s := by
  rcases lt_trichotomy (tauH r X Y T) s with h | h | h
  · exact absurd ((lt_tauH r X Y T _).2 ⟨by omega, h1 _ h⟩) (lt_irrefl _)
  · exact h
  · have := ((lt_tauH r X Y T s).1 h).2; omega

theorem tauH_mono {T T' : Nat} (h : T ≤ T') : tauH r X Y T ≤ tauH r X Y T' := by
  by_contra hc
  have := (lt_tauH r X Y T _).1 (not_le.1 hc)
  exact absurd ((lt_tauH r X Y T' _).2 ⟨this.1, this.2.trans_le h⟩) (lt_irrefl _)

theorem le_tauH {T : Nat} (h : T ≤ (disc r X Y (X.length + Y.length)).length) : T ≤ (disc r X Y (tauH r X Y T)).length := by
  by_contra hc
  rcases (tauH_le r X Y T).lt_or_eq with h1 | h1
  · exact absurd ((lt_tauH r X Y T _).2 ⟨h1, not_le.1 hc⟩) (lt_irrefl _)
  · rw [h1] at hc; exact hc h

theorem take_disc {T s : Nat} (hs : s ≤ X.length + Y.length) (h : T ≤ (disc r X Y s).length) :
    (disc r X Y (X.length + Y.length)).take T = (disc r X Y s).take T := by
  obtain ⟨z, hz⟩ := disc_prefix r X Y hs
  rw [← hz, List.take_append_of_le_length h]

/-- `s` half-steps look at the first entries only. -/
theorem disc_trunc (u v : Nat) : ∀ s, (s + 1) / 2 ≤ u → s / 2 ≤ v → disc r (X.take u) (Y.take v) s = disc r X Y s
  | 0, _, _ => rfl
  | s + 1, hu, hv => by
    rw [disc, disc, disc_trunc u v s (by omega) (by omega)]
    congr 1
    unfold newp
    split_ifs with hp
    · rw [List.getElem?_take_of_lt (by omega), List.take_take, min_eq_left (by omega)]
    · rw [List.getElem?_take_of_lt (by omega), List.take_take, min_eq_left (by omega)]

theorem disc_left {s : Nat} (hs : s % 2 = 0) {x : α} (hx : X[s / 2]? = some x) :
    disc r X Y (s + 1) = disc r X Y s ++ ((Y.take (s / 2)).filter fun y => r x y).map fun y => (x, y) := by
  simp [disc, newp, hs, hx]
theorem disc_right {s : Nat} (hs : s % 2 = 1) {y : α} (hy : Y[s / 2]? = some y) :
    disc r X Y (s + 1) = disc r X Y s ++ ((X.take ((s + 1) / 2)).filter fun x => r x y).map fun x => (x, y) := by
  simp [disc, newp, hs, hy, show (s + 1) / 2 = s / 2 + 1 by omega]
end

/-! ### Invariants -/

section
variable (h : Hash) (c : Ctx)

/-- Node `v` is made of the first `m` entries. -/
def Mk : Tr → Nat → Nat → Nat → VT → Prop
  | .tip _, k, i, m, .low v n => n < m ∧ v = tv h c k i n
  | .join b _ tl tr, k, i, m, .up v x y => v = jv h c k i (x.val, y.val) ∧ (x.val, y.val) ∈ (D h c b tl tr k i).take m ∧
      Mk tl (k - 1) (2 * i) ((ta h c b tl tr k i m + 1) / 2) x ∧ Mk tr (k - 1) (2 * i + 1) (ta h c b tl tr k i m / 2) y
  | _, _, _, _, _ => False

theorem Mk.mono : ∀ {t : Tr} {k i m m' : Nat} {v : VT}, m ≤ m' → Mk h c t k i m v → Mk h c t k i m' v
  | .tip _, _, _, _, _, .low _ _, hm, e => ⟨e.1.trans_le hm, e.2⟩
  | .join b _ tl tr, k, i, m, m', .up _ _ _, hm, e => by
    have ht : ta h c b tl tr k i m ≤ ta h c b tl tr k i m' := tauH_mono _ _ _ hm
    exact ⟨e.1, (List.take_prefix_take_left hm).subset e.2.1, e.2.2.1.mono (by omega), e.2.2.2.mono (by omega)⟩
  | .tip _, _, _, _, _, .up .., _, e => e.elim
  | .join .., _, _, _, _, .low .., _, e => e.elim

/-- The part of a state that the search for pairs changes, after `s` half-steps; `m` pairs are already hashed. -/
structure Fl (PL PR : Nat → St → Prop) (ML MR : Nat → VT → Prop) (X Y : List Node) (b m s : Nat) (H : Half) : Prop where
  l : PL ((s + 1) / 2) H.l
  r : PR (s / 2) H.r
  xs : H.xs.map VT.val = X.take ((s + 1) / 2)
  ys : H.ys.map VT.val = Y.take (s / 2)
  q : H.q.map (Prod.map VT.val VT.val) = (disc (agree b) X Y s).drop m
  gx : ∀ x ∈ H.xs, ML ((s + 1) / 2) x
  gy : ∀ y ∈ H.ys, MR (s / 2) y
  gq : ∀ p ∈ H.q, p.1 ∈ H.xs ∧ p.2 ∈ H.ys
  lx : (s + 1) / 2 ≤ X.length
  ly : s / 2 ≤ Y.length
  lm : m ≤ (disc (agree b) X Y s).length

/-- The lazy phase has read `m` entries of the node and met no twin. -/
def Inv : Tr → Nat → Nat → Nat → St → Prop
  | .tip r, k, i, m, .tip seen => m ≤ r ∧ seen = (List.range m).map (tv h c k i) ∧ seen.Nodup
  | .join b n tl tr, k, i, m, .join seen l r xs ys q => m ≤ n ∧ m ≤ (D h c b tl tr k i).length ∧
      seen = ((D h c b tl tr k i).take m).map (fun p => (p, jv h c k i p)) ∧ (((D h c b tl tr k i).take m).map (jv h c k i)).Nodup ∧
      Fl (fun m s => Inv tl (k - 1) (2 * i) m s) (fun m s => Inv tr (k - 1) (2 * i + 1) m s) (Mk h c tl (k - 1) (2 * i)) (Mk h c tr (k - 1) (2 * i + 1))
        (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) b m (ta h c b tl tr k i m) ⟨l, r, xs, ys, q⟩
  | _, _, _, _, _ => False

/-- What the second phase needs: every node has examined a first part of its complete list, without repeats. -/
def Pre : Tr → Nat → Nat → St → Prop
  | .tip r, k, i, .tip seen => seen.length ≤ r ∧ seen = (List.range seen.length).map (tv h c k i)
  | .join b n tl tr, k, i, .join seen l r _ _ _ => (∃ m ≤ n, seen = ((D h c b tl tr k i).take m).map (fun p => (p, jv h c k i p)) ∧
      ((D h c b tl tr k i).take m).Nodup) ∧ Pre tl (k - 1) (2 * i) l ∧ Pre tr (k - 1) (2 * i + 1) r
  | _, _, _, _ => False

theorem Inv.pre : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → Pre h c t k i s
  | .tip _, _, _, _, .tip _, e => by
    obtain ⟨h1, rfl, _⟩ := e
    simpa [Pre] using h1
  | .join .., _, _, m, .join .., e => ⟨⟨m, e.1, e.2.2.1, e.2.2.2.1.of_map⟩, Inv.pre e.2.2.2.2.l, Inv.pre e.2.2.2.2.r⟩
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim

theorem Inv.lt : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → lt s = Lz h c t k i m
  | .tip _, _, _, _, .tip _, e => by
    obtain ⟨h1, rfl, _⟩ := e
    simp [Signer.lt, Lz]
  | .join .., _, _, m, .join .., e => by
    obtain ⟨_, _, rfl, _, e⟩ := e
    simp only [Signer.lt, Lz, Inv.lt e.l, Inv.lt e.r, List.map_map]
    congr 1
    exact List.map_id _
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim

theorem D_agree {b : Nat} {l r : Tr} {k i : Nat} {p : Node × Node} (hp : p ∈ D h c b l r k i) : agree b p.1 p.2 = true := (mem_disc _ _ _ _ _ hp).1

/-- Entries of a lazy phase without twins are alone. -/
theorem Inv.alone : ∀ {t : Tr} {k i m : Nat} {s : St} {v : VT}, Inv h c t k i m s → Mk h c t k i m v → Alone h c t k i (Lz h c t k i m) v
  | .tip _, _, _, _, .tip _, .low _ n, e, g => by
    obtain ⟨h1, rfl, h2⟩ := e
    obtain ⟨g1, rfl⟩ := g
    exact ⟨g1.trans_le h1, rfl, List.mem_range.2 g1, fun n' hn' e' => List.inj_on_of_nodup_map h2 hn' (List.mem_range.2 g1) e'⟩
  | .join .., _, _, _, .join .., .up _ _ _, e, g => by
    obtain ⟨_, _, _, h2, e⟩ := e
    obtain ⟨rfl, g1, g2, g3⟩ := g
    exact ⟨D_agree h c (List.mem_of_mem_take g1), rfl, g1, fun p hp e' => List.inj_on_of_nodup_map h2 hp g1 e', Inv.alone e.l g2, Inv.alone e.r g3⟩
  | .tip _, _, _, _, .tip _, .up .., _, g => g.elim
  | .join .., _, _, _, .join .., .low .., _, g => g.elim
  | .tip _, _, _, _, .join .., _, e, _ => e.elim
  | .join .., _, _, _, .tip _, _, e, _ => e.elim

theorem Inv.nodup : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → ((E h c t k i).take m).Nodup
  | .tip _, _, _, _, .tip _, e => by
    obtain ⟨h1, rfl, h2⟩ := e
    rw [E, ← List.map_take, List.take_range, min_eq_left h1]; exact h2
  | .join b n tl tr, k, i, m, .join .., e => by
    have : (E h c (.join b n tl tr) k i).take m = ((D h c b tl tr k i).take m).map (jv h c k i) := by
      rw [E, ← List.map_take, dl, List.take_take, min_eq_left e.1]; rfl
    rw [this]; exact e.2.2.2.1
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim

theorem inv_init : ∀ (t : Tr) (k i : Nat), Inv h c t k i 0 (St.init t)
  | .tip _, _, _ => ⟨Nat.zero_le _, rfl, List.nodup_nil⟩
  | .join b n tl tr, k, i => by
    have e : ta h c b tl tr k i 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
    refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, List.nodup_nil, ?_⟩
    rw [e]
    exact ⟨inv_init tl _ _, inv_init tr _ _, rfl, rfl, rfl, by simp, by simp, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-! ### Good hashes -/

def WFt : Tr → Prop
  | .tip _ => True
  | .join _ n l r => 0 < n ∧ 0 < l.cap ∧ l.cap = r.cap ∧ WFt l ∧ WFt r

/-- All lists below are long enough and free of twins. -/
def Gd : Tr → Nat → Nat → Prop
  | .tip _, _, _ => True
  | .join b n l r, k, i => (Gd l (k - 1) (2 * i) ∧ Gd r (k - 1) (2 * i + 1)) ∧ (E h c l (k - 1) (2 * i)).Nodup ∧ (E h c r (k - 1) (2 * i + 1)).Nodup ∧
      n ≤ (D h c b l r k i).length

theorem E_len : ∀ (t : Tr) (k i : Nat), (E h c t k i).length ≤ t.cap
  | .tip _, _, _ => by simp [E, Tr.cap]
  | .join .., _, _ => by rw [E, List.length_map]; exact List.length_take_le _ _
theorem Gd.len : ∀ {t : Tr} {k i : Nat}, Gd h c t k i → (E h c t k i).length = t.cap
  | .tip _, _, _, _ => by simp [E, Tr.cap]
  | .join .., _, _, e => by rw [E, List.length_map]; exact List.length_take.trans (min_eq_left e.2.2.2)

/-- What a full stop at node `(k, i)` means after `m` entries. -/
def Bad (t : Tr) (k i m : Nat) : Prop := WFt t → Gd h c t k i → (E h c t k i).Nodup → t.cap ≤ m

/-- `nx` delivers entry `m` of the model, or stops for a reason. -/
def Nx (t : Tr) (k i : Nat) (nx : St → OracleComp HashSpec (Option VT × St)) : Prop := ∀ m s, Inv h c t k i m s →
  (asked h (nx s) ++ (lt s).qs c k i).Perm ((lt (evalWithAnswerFn h (nx s)).2).qs c k i) ∧
  ((∃ v, (evalWithAnswerFn h (nx s)).1 = some v ∧ (E h c t k i)[m]? = some v.val ∧ Mk h c t k i (m + 1) v ∧ Inv h c t k i (m + 1) (evalWithAnswerFn h (nx s)).2) ∨
    ((evalWithAnswerFn h (nx s)).1 = none ∧ Pre h c t k i (evalWithAnswerFn h (nx s)).2 ∧ Bad h c t k i m))

/-- `Fl` for the children of node `(k, i)`. -/
abbrev Flt (b : Nat) (tl tr : Tr) (k i m s : Nat) (H : Half) : Prop :=
  Fl (fun m s => Inv h c tl (k - 1) (2 * i) m s) (fun m s => Inv h c tr (k - 1) (2 * i + 1) m s) (Mk h c tl (k - 1) (2 * i)) (Mk h c tr (k - 1) (2 * i + 1))
    (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) b m s H

theorem take_next {α : Type} {X : List α} {j : Nat} {x : α} (hx : X[j]? = some x) : X.take (j + 1) = X.take j ++ [x] := by
  rw [List.take_add_one, hx]; rfl
theorem lt_of_get {α : Type} {X : List α} {j : Nat} {x : α} (hx : X[j]? = some x) : j + 1 ≤ X.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at hx; cases hx

theorem new_left (b : Nat) (x : VT) (ys : List VT) : ((ys.filter fun y => agree b x.val y.val).map fun y => (x, y)).map (Prod.map VT.val VT.val) =
    ((ys.map VT.val).filter fun y => agree b x.val y).map fun y => (x.val, y) := by
  rw [List.filter_map, List.map_map, List.map_map]; rfl
theorem new_right (b : Nat) (y : VT) (xs : List VT) : ((xs.filter fun x => agree b x.val y.val).map fun x => (x, y)).map (Prod.map VT.val VT.val) =
    ((xs.map VT.val).filter fun x => agree b x y.val).map fun x => (x, y.val) := by
  rw [List.filter_map, List.map_map, List.map_map]; rfl

theorem fill_spec {b : Nat} {tl tr : Tr} {k i : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} (hl : Nx h c tl (k - 1) (2 * i) nl)
    (hr : Nx h c tr (k - 1) (2 * i + 1) nr) (m : Nat) : ∀ fuel H s, Flt h c b tl tr k i m s H →
      (∀ s' < s, (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s').length ≤ m) → tl.cap + tr.cap ≤ fuel + s →
      (asked h (fillM b nl nr fuel H) ++ ((lt H.l).qs c (k - 1) (2 * i) ++ (lt H.r).qs c (k - 1) (2 * i + 1))).Perm
        ((lt (evalWithAnswerFn h (fillM b nl nr fuel H)).2.l).qs c (k - 1) (2 * i) ++ (lt (evalWithAnswerFn h (fillM b nl nr fuel H)).2.r).qs c (k - 1) (2 * i + 1)) ∧
      (((evalWithAnswerFn h (fillM b nl nr fuel H)).1 = true ∧ (evalWithAnswerFn h (fillM b nl nr fuel H)).2.q ≠ [] ∧
          ∃ s', Flt h c b tl tr k i m s' (evalWithAnswerFn h (fillM b nl nr fuel H)).2 ∧
            ∀ s'' < s', (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s'').length ≤ m) ∨
        ((evalWithAnswerFn h (fillM b nl nr fuel H)).1 = false ∧ (evalWithAnswerFn h (fillM b nl nr fuel H)).2.q = [] ∧
          Pre h c tl (k - 1) (2 * i) (evalWithAnswerFn h (fillM b nl nr fuel H)).2.l ∧ Pre h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (fillM b nl nr fuel H)).2.r ∧
          (tl.cap = tr.cap → WFt tl → WFt tr → Gd h c tl (k - 1) (2 * i) → Gd h c tr (k - 1) (2 * i + 1) → (E h c tl (k - 1) (2 * i)).Nodup →
            (E h c tr (k - 1) (2 * i + 1)).Nodup → (D h c b tl tr k i).length ≤ m)))
  | fuel, H, s, e, hs, hf => by
    by_cases hq : H.q = []
    swap
    · -- a pair is waiting
      have : fillM b nl nr fuel H = pure (true, H) := by
        have : (!H.q.isEmpty) = true := by simpa [List.isEmpty_iff] using hq
        cases fuel <;> simp [fillM, this]
      rw [this]
      exact ⟨by simp, .inl ⟨rfl, hq, s, e, hs⟩⟩
    have hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m := by
      have := e.q
      rw [hq] at this
      exact le_antisymm (List.drop_eq_nil_iff.1 this.symm) e.lm
    have hK : (E h c tl (k - 1) (2 * i)).length + (E h c tr (k - 1) (2 * i + 1)).length ≤ s → (D h c b tl tr k i).length ≤ m := fun hk => by
      have a := e.lx; have a' := e.ly
      rw [D, show (E h c tl (k - 1) (2 * i)).length + (E h c tr (k - 1) (2 * i + 1)).length = s by omega, hd]
    have ha : H.xs.length = (s + 1) / 2 := by
      rw [← List.length_map (f := VT.val), e.xs, List.length_take, min_eq_left e.lx]
    have hb : H.ys.length = s / 2 := by
      rw [← List.length_map (f := VT.val), e.ys, List.length_take, min_eq_left e.ly]
    have hne : (!H.q.isEmpty) = false := by simp [hq]
    match fuel with
    | 0 =>
      have : fillM b nl nr 0 H = pure (false, H) := by simp [fillM, hq]
      rw [this]
      refine ⟨by simp, .inr ⟨rfl, hq, e.l.pre, e.r.pre, fun _ _ _ _ _ _ _ => hK ?_⟩⟩
      have := E_len h c tl (k - 1) (2 * i); have := E_len h c tr (k - 1) (2 * i + 1); omega
    | fuel + 1 =>
      rw [fillM, if_neg (by simp [hne])]
      by_cases hp : s % 2 = 0
      · rw [if_pos (by omega)]
        obtain ⟨p1, p2⟩ := hl _ _ e.l
        simp only [asked_bind, evalWithAnswerFn_bind]
        generalize evalWithAnswerFn h (nl H.l) = y at p1 p2 ⊢
        obtain ⟨y, l'⟩ := y
        rcases p2 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, g1, g2⟩
        · have e2 : (s + 1) / 2 = s / 2 := by omega
          have e3 : (s + 1 + 1) / 2 = s / 2 + 1 := by omega
          rw [e2] at g1 g2 g3
          have dn := disc_left (agree b) _ (E h c tr (k - 1) (2 * i + 1)) hp g1
          have key := fill_spec hl hr m fuel { H with l := l', xs := H.xs ++ [v], q := (H.ys.filter fun y => agree b v.val y.val).map fun y => (v, y) } (s + 1)
            ⟨by rw [e3]; exact g3, by rw [e2]; exact e.r, by rw [e3, take_next g1, List.map_append, e.xs, e2]; rfl, by rw [e2]; exact e.ys,
              by
                show List.map _ _ = _
                rw [new_left, e.ys, dn, ← hd, List.drop_left],
              by
                intro x hx
                rw [e3]
                rcases List.mem_append.1 hx with hx | hx
                · exact (e.gx x hx).mono _ _ (by omega)
                · rw [List.mem_singleton.1 hx]; exact g2,
              by rw [e2]; exact e.gy,
              by
                intro p hp
                simp only [List.mem_map, List.mem_filter] at hp
                obtain ⟨y, hy, rfl⟩ := hp
                exact ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), hy.1⟩,
              by rw [e3]; exact lt_of_get g1, by rw [e2]; exact e.ly, by rw [dn, List.length_append]; omega⟩
            (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd]) (by omega)
          refine ⟨List.Perm.trans ?_ key.1, key.2⟩
          dsimp only at p1 ⊢
          rw [List.append_assoc]
          refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
          rw [← List.append_assoc]
          exact p1.append_right _
        · refine ⟨?_, .inr ⟨rfl, hq, g1, e.r.pre, fun c1 w1 w2 d1 d2 n1 n2 => hK ?_⟩⟩
          · simp only [asked_pure, List.append_nil, evalWithAnswerFn_pure]
            rw [← List.append_assoc]
            exact p1.append_right _
          · have := g2 w1 d1 n1; have := d1.len; have := d2.len; omega
      · rw [if_neg (by omega)]
        obtain ⟨p1, p2⟩ := hr _ _ e.r
        simp only [asked_bind, evalWithAnswerFn_bind]
        generalize evalWithAnswerFn h (nr H.r) = y at p1 p2 ⊢
        obtain ⟨y, r'⟩ := y
        have mv : ∀ A B C : List Query, (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := fun _ _ _ => List.perm_append_comm_assoc _ _ _
        rcases p2 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, g1, g2⟩
        · have e2 : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
          have e3 : (s + 1) / 2 = s / 2 + 1 := by omega
          have dn := disc_right (agree b) (E h c tl (k - 1) (2 * i)) _ (by omega : s % 2 = 1) g1
          have key := fill_spec hl hr m fuel { H with r := r', ys := H.ys ++ [v], q := (H.xs.filter fun x => agree b x.val v.val).map fun x => (x, v) } (s + 1)
            ⟨by rw [e2]; exact e.l, by rw [e3]; exact g3, by rw [e2]; exact e.xs, by rw [e3, take_next g1, List.map_append, e.ys]; rfl,
              by
                show List.map _ _ = _
                rw [new_right, e.xs, dn, ← hd, List.drop_left],
              by rw [e2]; exact e.gx,
              by
                intro x hx
                rw [e3]
                rcases List.mem_append.1 hx with hx | hx
                · exact (e.gy x hx).mono _ _ (by omega)
                · rw [List.mem_singleton.1 hx]; exact g2,
              by
                intro p hp
                simp only [List.mem_map, List.mem_filter] at hp
                obtain ⟨y, hy, rfl⟩ := hp
                exact ⟨hy.1, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩,
              by rw [e2]; exact e.lx, by rw [e3]; exact lt_of_get g1, by rw [dn, List.length_append]; omega⟩
            (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd]) (by omega)
          refine ⟨List.Perm.trans ?_ key.1, key.2⟩
          dsimp only at p1 ⊢
          rw [List.append_assoc]
          refine (mv _ _ _).trans (List.Perm.append_left _ ?_)
          exact (mv _ _ _).trans (p1.append_left _)
        · refine ⟨?_, .inr ⟨rfl, hq, e.l.pre, g1, fun c1 w1 w2 d1 d2 n1 n2 => ?_⟩⟩
          · simp only [asked_pure, List.append_nil, evalWithAnswerFn_pure]
            exact (mv _ _ _).trans (p1.append_left _)
          · have := g2 w2 d2 n2; have := d1.len; have := d2.len; have := e.lx; omega

/-- After a fill that found a pair, `s` is the stopping time for one more pair. -/
theorem fl_ta {b : Nat} {tl tr : Tr} {k i m s : Nat} {H : Half} (e : Flt h c b tl tr k i m s H) (hq : H.q ≠ [])
    (hs : ∀ s' < s, (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s').length ≤ m) :
    s ≤ (E h c tl (k - 1) (2 * i)).length + (E h c tr (k - 1) (2 * i + 1)).length ∧
      m + 1 ≤ (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length ∧ ta h c b tl tr k i (m + 1) = s := by
  have h1 := e.lx
  have h2 := e.ly
  have h3 : m + 1 ≤ (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length := by
    by_contra hc
    have := e.q
    rw [List.drop_eq_nil_of_le (by omega)] at this
    exact hq (List.map_eq_nil_iff.1 this)
  exact ⟨by omega, h3, tauH_eq _ _ _ (by omega) (fun s' hs' => Nat.lt_succ_of_le (hs s' hs')) h3⟩

theorem next_spec : ∀ t k i, Nx h c t k i (nextM c t k i)
  | .tip r, k, i, m, .tip seen, e => by
    obtain ⟨e1, rfl, e2⟩ := e
    rw [nextM]
    simp only [List.length_map, List.length_range]
    by_cases hm : m < r
    · rw [if_pos hm]
      simp only [asked_bind, evalWithAnswerFn_bind, asked_hQuery, asked_pure, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, List.append_nil]
      have ev : merkleNodeOf (h (c.ask k i m (c.lv k i).1 (c.lv k i).2)) = tv h c k i m := rfl
      have eE : (E h c (.tip r) k i)[m]? = some (tv h c k i m) := by simp [E, hm]
      have es : (List.range m).map (tv h c k i) ++ [tv h c k i m] = (List.range (m + 1)).map (tv h c k i) := by simp [List.range_succ]
      simp only [ev, es]
      refine ⟨?_, ?_⟩
      · simp only [lt, Lt.qs, List.length_append, List.length_singleton, List.length_map, List.length_range, List.range_succ, List.map_append, List.map_singleton]
        exact List.perm_append_comm
      · by_cases hc : tv h c k i m ∈ (List.range m).map (tv h c k i)
        · right
          refine ⟨by rw [if_pos (by simpa using hc)], ⟨by simpa using hm, by simp⟩, fun _ _ hn => ?_⟩
          exfalso
          have : ((List.range (m + 1)).map (tv h c k i)).Nodup := hn.sublist ((List.range_sublist.2 hm).map _)
          rw [← es] at this
          exact (List.nodup_append'.1 this).2.2 hc (List.mem_singleton.2 rfl)
        · left
          refine ⟨.low (tv h c k i m) m, by rw [if_neg (by simpa using hc)], eE, ⟨Nat.lt_succ_self m, rfl⟩, hm, rfl, ?_⟩
          rw [← es]
          exact List.nodup_append'.2 ⟨e2, List.nodup_singleton _, fun x hx hx' => hc (List.mem_singleton.1 hx' ▸ hx)⟩
    · rw [if_neg hm]
      refine ⟨by simp, .inr ⟨rfl, ⟨by simpa using e1, by simp⟩, fun _ _ _ => not_lt.1 hm⟩⟩
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim
  | .join b n tl tr, k, i, m, .join seen l r xs ys q, e => by
    have e0 := e
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    have hlen : seen.length = m := by rw [e3, List.length_map, List.length_take, min_eq_left e2]
    rw [nextM, hlen]
    by_cases hm : m < n
    swap
    · rw [if_neg hm]
      exact ⟨by simp, .inr ⟨rfl, e0.pre, fun _ _ _ => not_lt.1 hm⟩⟩
    rw [if_pos hm]
    obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec tl (k - 1) (2 * i)) (next_spec tr (k - 1) (2 * i + 1)) m (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩ _ e5
      (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
    simp only [asked_bind, evalWithAnswerFn_bind]
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩) = y at p1 p2 ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    have mv : ∀ A B C : List Query, (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := fun _ _ _ => List.perm_append_comm_assoc _ _ _
    rcases p2 with ⟨o1, o2, s, f1, f2⟩ | ⟨o1, o2, f1, f2, f3⟩
    · dsimp only at o1 o2 f1 p1
      subst o1
      obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o2 f2
      obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
      have hq := f1.q
      rw [List.drop_eq_getElem_cons (by omega), List.map_cons] at hq
      obtain ⟨hp, hq'⟩ := List.cons.inj hq
      have tk : (D h c b tl tr k i).take (m + 1) = (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).take (m + 1) :=
        take_disc _ _ _ t1 t2
      have hDl : m + 1 ≤ (D h c b tl tr k i).length := t2.trans (disc_prefix _ _ _ t1).length_le
      have hg : (D h c b tl tr k i)[m]? = some (p.1.val, p.2.val) := by
        have a : ((D h c b tl tr k i).take (m + 1))[m]? = (D h c b tl tr k i)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
        rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by omega), ← hp]; rfl
      have tn := take_next hg
      have hE : (E h c (.join b n tl tr) k i)[m]? = some (jv h c k i (p.1.val, p.2.val)) := by
        rw [E, dl, List.getElem?_map, List.getElem?_take_of_lt hm]
        show Option.map _ ((D h c b tl tr k i)[m]?) = _
        rw [hg]; rfl
      simp only [asked_bind, evalWithAnswerFn_bind, asked_hQuery, asked_pure, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, List.append_nil]
      have ev : merkleNodeOf (h (c.ask k i 0 p.1.val p.2.val)) = jv h c k i (p.1.val, p.2.val) := rfl
      have es : seen ++ [((p.1.val, p.2.val), jv h c k i (p.1.val, p.2.val))] = ((D h c b tl tr k i).take (m + 1)).map (fun p => (p, jv h c k i p)) := by
        rw [tn, List.map_append, e3]; rfl
      have e6 : seen.map Prod.snd = ((D h c b tl tr k i).take m).map (jv h c k i) := by rw [e3, List.map_map]; rfl
      have pm := f1.gq p (List.mem_cons_self ..)
      simp only [ev, es]
      refine ⟨?_, ?_⟩
      · rw [← es]
        simp only [lt, Lt.qs, List.map_append, List.map_singleton]
        refine List.Perm.trans ?_ (List.Perm.append_left _ p1)
        simp only [List.append_assoc]
        exact (mv _ _ _).trans (((mv _ _ _).append_left _).trans (mv _ _ _))
      · by_cases hc : jv h c k i (p.1.val, p.2.val) ∈ seen.map Prod.snd
        · right
          refine ⟨by rw [if_pos (by simpa using hc)], ⟨⟨m + 1, hm, rfl, ?_⟩, f1.l.pre, f1.r.pre⟩, fun _ _ hn => ?_⟩
          · rw [tk, ← disc_trunc (agree b) _ _ ((s + 1) / 2) (s / 2) s le_rfl le_rfl]
            exact (ShrincsGolfCandidate.Match.disc_nodup _ _ _ f1.l.nodup f1.r.nodup _).sublist (List.take_sublist _ _)
          · exfalso
            have a : (((D h c b tl tr k i).take (m + 1)).map (jv h c k i)).Nodup := hn.sublist (((List.take_sublist_take_left hm)).map _)
            rw [tn, List.map_append] at a
            rw [e6] at hc
            exact (List.nodup_append'.1 a).2.2 hc (List.mem_singleton.2 rfl)
        · left
          refine ⟨.up (jv h c k i (p.1.val, p.2.val)) p.1 p.2, by rw [if_neg (by simpa using hc)], hE, ?_, hm, hDl, rfl, ?_, ?_⟩
          · refine ⟨rfl, ?_, ?_, ?_⟩
            · rw [tn]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
            · rw [t3]; exact f1.gx _ pm.1
            · rw [t3]; exact f1.gy _ pm.2
          · rw [tn, List.map_append]
            rw [e6] at hc
            exact List.nodup_append'.2 ⟨e4, List.nodup_singleton _, fun x hx hx' => hc (List.mem_singleton.1 hx' ▸ hx)⟩
          · rw [t3]
            exact ⟨f1.l, f1.r, f1.xs, f1.ys, hq', f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, t2⟩
    · dsimp only at o1 o2 f1 f2 p1
      subst o1 o2
      simp only [asked_pure, evalWithAnswerFn_pure, List.append_nil]
      refine ⟨?_, .inr ⟨trivial, ⟨⟨m, e1, e3, e4.of_map⟩, f1, f2⟩, fun w g _ => ?_⟩⟩
      · simp only [lt, Lt.qs]
        exact (mv _ _ _).trans (p1.append_left _)
      · exact absurd (f3 w.2.2.1 w.2.2.2.1 w.2.2.2.2 g.1.1 g.1.2 g.2.1 g.2.2.1) (by have := g.2.2.2; omega)

end
end ShrincsGolfCandidate.S2769.Signer

end

/-! # Second phase, and the whole search for every hash (`SignerBatch.lean`) -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon lt_tauH disc_prefix mem_disc mem_prs prs_map prs_nodup count_map_eq_one disc_nodup)

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

theorem eval_forL {α β : Type} (f : α → OracleComp HashSpec β) : ∀ as, evalWithAnswerFn h (forL f as) = as.map fun a => evalWithAnswerFn h (f a)
  | [] => rfl
  | a :: as => by rw [forL]; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_forL f as, List.map_cons]
theorem asked_forL {α β : Type} (f : α → OracleComp HashSpec β) : ∀ as, asked h (forL f as) = as.flatMap fun a => asked h (f a)
  | [] => rfl
  | a :: as => by rw [forL]; simp only [asked_bind, asked_pure, asked_forL f as, List.append_nil, List.flatMap_cons]

theorem lookup_map {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (g : α → β) (p : α) : ∀ J : List α, (J.map fun x => (x, g x)).lookup p = if p ∈ J then some (g p) else none
  | [] => rfl
  | x :: J => by
    rw [List.map_cons, List.lookup_cons, lookup_map g p J]
    by_cases e : p = x
    · subst e; simp
    · have : (p == x) = false := by simpa using e
      rw [this]; simp [e]

theorem add_spec (k i : Nat) : ∀ (ps J : List (Node × Node)), J.Nodup → ∃ J' : List (Node × Node), evalWithAnswerFn h (addM c k i ps (J.map fun p => (p, jv h c k i p))) = J'.map (fun p => (p, jv h c k i p)) ∧
    J'.Nodup ∧ (∀ x, x ∈ J' ↔ x ∈ J ∨ x ∈ ps) ∧
    (asked h (addM c k i ps (J.map fun p => (p, jv h c k i p))) ++ J.map fun p => c.ask k i 0 p.1 p.2).Perm (J'.map fun p => c.ask k i 0 p.1 p.2)
  | [], J, hJ => ⟨J, rfl, hJ, by simp, by rw [addM]; simp⟩
  | p :: ps, J, hJ => by
    rw [addM, lookup_map]
    by_cases hp : p ∈ J
    · obtain ⟨J', h1, h2, h3, h4⟩ := add_spec k i ps J hJ
      rw [if_pos hp, if_pos Option.isSome_some]
      refine ⟨J', h1, h2, fun x => ?_, h4⟩
      rw [h3, List.mem_cons]
      exact ⟨fun a => a.imp id .inr, fun a => a.elim .inl fun a => a.elim (fun e => .inl (e ▸ hp)) .inr⟩
    · have hJ2 : (J ++ [p]).Nodup := List.nodup_append'.2 ⟨hJ, List.nodup_singleton _, fun x hx hx' => hp (List.mem_singleton.1 hx' ▸ hx)⟩
      obtain ⟨J', h1, h2, h3, h4⟩ := add_spec k i ps (J ++ [p]) hJ2
      have e : (J.map fun p => (p, jv h c k i p)) ++ [(p, merkleNodeOf (h (c.ask k i 0 p.1 p.2)))] = (J ++ [p]).map fun p => (p, jv h c k i p) := by
        rw [List.map_append]; rfl
      rw [if_neg hp, if_neg (by simp)]
      simp only [asked_bind, evalWithAnswerFn_bind, asked_hQuery, evalWithAnswerFn_hQuery, e]
      refine ⟨J', h1, h2, fun x => ?_, List.Perm.trans ?_ h4⟩
      · rw [h3, List.mem_append, List.mem_singleton, List.mem_cons, or_assoc]
      · rw [List.append_assoc]
        refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
        rw [List.map_append]
        exact List.perm_append_comm

theorem map_lone (ex : List Node) (l : List VT) : (lone ex l).map VT.val = lon ex (l.map VT.val) := by
  unfold lone lon
  rw [List.filter_map]; rfl

theorem map_pairs (b : Nat) (L R : List VT) : (pairs b L R).map (Prod.map VT.val VT.val) = prs (agree b) (L.map VT.val) (R.map VT.val) :=
  (prs_map VT.val (agree b) L R).symm
theorem mem_pairs {b : Nat} {L R : List VT} {p : VT × VT} (hp : p ∈ pairs b L R) : p.1 ∈ L ∧ p.2 ∈ R ∧ agree b p.1.val p.2.val = true :=
  (mem_prs (fun x y : VT => agree b x.val y.val) L R p).1 hp

theorem batch_spec : ∀ t k i s, Pre h c t k i s →
    (evalWithAnswerFn h (batchM c t k i s)).1 = E h c t k i ∧ (evalWithAnswerFn h (batchM c t k i s)).2.map VT.val = UV h c t k i ∧
    (∀ u ∈ (evalWithAnswerFn h (batchM c t k i s)).2, Alone h c t k i (Lx h c t k i) u) ∧
    (asked h (batchM c t k i s) ++ (lt s).qs c k i).Perm ((Lx h c t k i).qs c k i)
  | .tip r, k, i, .tip seen, e => by
    obtain ⟨e1, e2⟩ := e
    have sp : List.range seen.length ++ (List.range r).drop seen.length = List.range r := by
      have := List.take_append_drop seen.length (List.range r)
      rwa [List.take_range, min_eq_left e1] at this
    have ev : seen ++ ((List.range r).drop seen.length).map (tv h c k i) = E h c (.tip r) k i := by
      conv_lhs => rw [e2]
      rw [List.length_map, List.length_range, ← List.map_append, sp]; rfl
    rw [batchM]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_hQuery, asked_pure, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, List.append_nil, eval_forL, asked_forL]
    change (seen ++ ((List.range r).drop seen.length).map (tv h c k i)) = _ ∧ (lone (seen ++ ((List.range r).drop seen.length).map (tv h c k i))
      ((List.range r).map fun n => VT.low ((seen ++ ((List.range r).drop seen.length).map (tv h c k i)).getD n 0) n)).map VT.val = _ ∧
      (∀ u ∈ lone (seen ++ ((List.range r).drop seen.length).map (tv h c k i))
      ((List.range r).map fun n => VT.low ((seen ++ ((List.range r).drop seen.length).map (tv h c k i)).getD n 0) n), _) ∧ _
    rw [ev]
    have eg : ((List.range r).map fun n => VT.low ((E h c (.tip r) k i).getD n 0) n) = (List.range r).map fun n => VT.low (tv h c k i n) n := by
      refine List.map_congr_left fun n hn => ?_
      have : (E h c (.tip r) k i).getD n 0 = tv h c k i n := by simp [E, List.mem_range.1 hn]
      rw [this]
    rw [eg]
    refine ⟨rfl, ?_, fun u hu => ?_, ?_⟩
    · rw [map_lone, List.map_map]; rfl
    · obtain ⟨hu, hc⟩ := List.mem_filter.1 hu
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hu
      refine ⟨List.mem_range.1 hn, rfl, hn, fun n' hn' e => ?_⟩
      by_contra hne
      exact (count_map_eq_one (tv h c k i) (List.range r) List.nodup_range n hn).1 (beq_iff_eq.1 hc) n' hn' hne e
    · simp only [lt, Lt.qs, Lx]
      rw [show (((List.range r).drop seen.length).flatMap fun a => [c.ask k i a (c.lv k i).1 (c.lv k i).2]) =
        ((List.range r).drop seen.length).map fun a => c.ask k i a (c.lv k i).1 (c.lv k i).2 from List.map_eq_flatMap.symm, ← List.map_append]
      refine List.Perm.map _ (List.perm_append_comm.trans (List.Perm.of_eq sp))
  | .tip _, _, _, .join .., e => e.elim
  | .join .., _, _, .tip _, e => e.elim
  | .join b n tl tr, k, i, .join seen l r xs ys q, e => by
    obtain ⟨⟨m, hm, e1, e2⟩, pl, pr⟩ := e
    obtain ⟨a1, a2, a3, a4⟩ := batch_spec tl (k - 1) (2 * i) l pl
    obtain ⟨b1, b2, b3, b4⟩ := batch_spec tr (k - 1) (2 * i + 1) r pr
    rw [batchM]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    generalize evalWithAnswerFn h (batchM c tl (k - 1) (2 * i) l) = L at a1 a2 a3 ⊢
    generalize evalWithAnswerFn h (batchM c tr (k - 1) (2 * i + 1) r) = R at b1 b2 b3 ⊢
    have hF : dl b n L.1 R.1 = (D h c b tl tr k i).take n := by rw [a1, b1]; rfl
    set C := (pairs b L.2 R.2).take n with hCdef
    have hC : (C.map fun p => (p.1.val, p.2.val)) = (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n := by
      rw [← a2, ← b2, ← map_pairs, ← List.map_take]; rfl
    rw [hF, hC, e1]
    set F := (D h c b tl tr k i).take n with hFdef
    set G := (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n with hGdef
    obtain ⟨J, j1, j2, j3, j4⟩ := add_spec h c k i (F ++ G) ((D h c b tl tr k i).take m) e2
    rw [j1]
    have jm : ∀ x, x ∈ J ↔ x ∈ F ++ G := fun x => by
      rw [j3]
      exact ⟨fun a => a.elim (fun a => List.mem_append_left _ ((List.take_prefix_take_left hm).subset a)) id, .inr⟩
    have jp : J.Perm (F ++ G).dedup := (List.perm_ext_iff_of_nodup j2 (List.nodup_dedup _)).2 fun x => by rw [jm, List.mem_dedup]
    have gv : ∀ x ∈ F ++ G, ((J.map fun p => (p, jv h c k i p)).lookup x).getD 0 = jv h c k i x := fun x hx => by
      rw [lookup_map, if_pos ((jm x).2 hx)]; rfl
    have js : (J.map fun p => (p, jv h c k i p)).map Prod.snd = J.map (jv h c k i) := by rw [List.map_map]; rfl
    have ce : (C.map fun p => VT.up (((J.map fun p => (p, jv h c k i p)).lookup (p.1.val, p.2.val)).getD 0) p.1 p.2) =
        C.map fun p => VT.up (jv h c k i (p.1.val, p.2.val)) p.1 p.2 := by
      refine List.map_congr_left fun p hp => ?_
      rw [gv _ (List.mem_append_right _ (hC ▸ List.mem_map_of_mem hp))]
    rw [js]
    simp only [ce]
    refine ⟨?_, ?_, fun u hu => ?_, ?_⟩
    · exact List.map_congr_left fun x hx => gv x (List.mem_append_left _ hx)
    · rw [map_lone, List.map_map]
      have : C.map (VT.val ∘ fun p => VT.up (jv h c k i (p.1.val, p.2.val)) p.1 p.2) = G.map (jv h c k i) := by
        rw [← hC, List.map_map]; rfl
      rw [this]
      show _ = lon (((F ++ G).dedup).map (jv h c k i)) (G.map (jv h c k i))
      unfold lon
      refine List.filter_congr fun x _ => ?_
      rw [(jp.map (jv h c k i)).count_eq]
    · obtain ⟨hu, hc⟩ := List.mem_filter.1 hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
      have pC : (p.1.val, p.2.val) ∈ F ++ G := List.mem_append_right _ (hC ▸ List.mem_map_of_mem (f := fun p : VT × VT => (p.1.val, p.2.val)) hp)
      obtain ⟨m1, m2, m3⟩ := mem_pairs (List.mem_of_mem_take hp)
      refine ⟨m3, rfl, List.mem_dedup.2 pC, fun p' hp' e => ?_, a3 _ m1, b3 _ m2⟩
      by_contra hne
      exact (count_map_eq_one (jv h c k i) J j2 _ ((jm _).2 pC)).1 (beq_iff_eq.1 hc) p' (jp.mem_iff.2 hp') hne e
    · simp only [lt, Lt.qs, Lx, List.map_map]
      refine List.Perm.trans ?_ (((jp.map fun p => c.ask k i 0 p.1 p.2)).append (a4.append b4))
      refine List.Perm.trans ?_ (j4.append_right _)
      have e5 : ((D h c b tl tr k i).take m).map ((fun p => c.ask k i 0 p.1 p.2) ∘ Prod.fst ∘ fun p => (p, jv h c k i p)) =
          ((D h c b tl tr k i).take m).map fun p => c.ask k i 0 p.1 p.2 := rfl
      rw [e5]
      generalize asked h (addM c k i _ _) = A
      generalize asked h (batchM c tl _ _ _) = A1
      generalize asked h (batchM c tr _ _ _) = A2
      generalize List.map (fun p : Node × Node => c.ask k i 0 p.1 p.2) _ = A3
      generalize Lt.qs c (lt l) _ _ = A4
      generalize Lt.qs c (lt r) _ _ = A5
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]; omega

/-! ### The whole search -/

/-- **The search, for every hash.** Its calls are the examined inputs of two logs: those of the lazy phase, which then has found a pair, or those of
the second phase. The chosen nodes are alone in the log. -/
theorem search2_spec (b n : Nat) (tl tr : Tr) (k : Nat) : ∃ La Lb : Lt,
    (asked h (searchM c (.join b n tl tr) k)).Perm (La.qs c (k - 1) 0 ++ Lb.qs c (k - 1) 1) ∧
    (∀ p, evalWithAnswerFn h (searchM c (.join b n tl tr) k) = some p → agree b p.1.val p.2.val = true ∧ Alone h c tl (k - 1) 0 La p.1 ∧ Alone h c tr (k - 1) 1 Lb p.2) ∧
    ((La = Lz h c tl (k - 1) 0 ((ta h c b tl tr k 0 1 + 1) / 2) ∧ Lb = Lz h c tr (k - 1) 1 (ta h c b tl tr k 0 1 / 2) ∧
        (∃ s, Inv h c tl (k - 1) 0 ((ta h c b tl tr k 0 1 + 1) / 2) s) ∧ (∃ s, Inv h c tr (k - 1) 1 (ta h c b tl tr k 0 1 / 2) s) ∧
        (evalWithAnswerFn h (searchM c (.join b n tl tr) k)).isSome) ∨
      (La = Lx h c tl (k - 1) 0 ∧ Lb = Lx h c tr (k - 1) 1 ∧
        (evalWithAnswerFn h (searchM c (.join b n tl tr) k) = none → prs (agree b) (UV h c tl (k - 1) 0) (UV h c tr (k - 1) 1) = []) ∧
        (WFt (.join b n tl tr) → ¬ Gd h c (.join b n tl tr) k 0))) := by
  have i0 := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_, _, _, _, i0⟩ := i0
  rw [e0] at i0
  obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) 0 (tl.cap + tr.cap)
    ⟨St.init tl, St.init tr, [], [], []⟩ 0 i0 (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.le_add_right _ _)
  have l0 : ∀ t k i, (lt (St.init t)).qs c k i = [] := by
    intro t
    induction t with
    | tip r => exact fun _ _ => rfl
    | join b n l r hl hr => intro k i; simp [St.init, lt, Lt.qs, hl, hr]
  rw [l0, l0] at p1
  rw [searchM]
  simp only [asked_bind, evalWithAnswerFn_bind]
  simp only [Nat.mul_zero, Nat.zero_add, List.append_nil] at p1 p2
  generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩) = y at p1 p2 ⊢
  obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
  rcases p2 with ⟨o1, o2, s, f1, f2⟩ | ⟨o1, o2, f1, f2, f3⟩
  · dsimp only at o1 o2 f1 p1 ⊢
    obtain ⟨t1, t2, t3⟩ := fl_ta h c (i := 0) f1 o2 f2
    simp only [Nat.zero_add] at t3
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
    have pm := f1.gq p (List.mem_cons_self ..)
    have hd : (p.1.val, p.2.val) ∈ disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s := by
      have : (p.1.val, p.2.val) ∈ List.drop 0 (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s) := f1.q ▸ List.mem_cons_self ..
      exact this
    refine ⟨Lz h c tl (k - 1) 0 ((s + 1) / 2), Lz h c tr (k - 1) 1 (s / 2), ?_, ?_, .inl ⟨by rw [t3], by rw [t3], ⟨l', by rw [t3]; exact f1.l⟩, ⟨r', by rw [t3]; exact f1.r⟩, rfl⟩⟩
    · have a1 : lt l' = _ := Inv.lt h c f1.l
      have a2 : lt r' = _ := Inv.lt h c f1.r
      rw [← a1, ← a2]
      simpa using p1
    · intro p' hp'
      obtain rfl : p = p' := by simpa using hp'
      exact ⟨(mem_disc _ _ _ _ _ hd).1, Inv.alone h c f1.l (f1.gx _ pm.1), Inv.alone h c f1.r (f1.gy _ pm.2)⟩
  · dsimp only at o1 o2 f1 f2 f3 p1 ⊢
    subst o2
    obtain ⟨a1, a2, a3, a4⟩ := batch_spec h c tl (k - 1) 0 l' f1
    obtain ⟨b1, b2, b3, b4⟩ := batch_spec h c tr (k - 1) 1 r' f2
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    refine ⟨Lx h c tl (k - 1) 0, Lx h c tr (k - 1) 1, ?_, ?_, .inr ⟨rfl, rfl, ?_, fun w g => ?_⟩⟩
    · refine List.Perm.trans ?_ (a4.append b4)
      refine (p1.append_right _).trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]; omega
    · intro p hp
      obtain ⟨m1, m2, m3⟩ := mem_pairs (List.mem_of_head? hp)
      exact ⟨m3, a3 _ m1, b3 _ m2⟩
    · intro hn
      rw [← a2, ← b2, ← map_pairs, List.head?_eq_none_iff.1 hn]; rfl
    · have := f3 w.2.2.1 w.2.2.2.1 w.2.2.2.2 g.1.1 g.1.2 g.2.1 g.2.2.1
      have := g.2.2.2
      have := w.1
      change (D h c b tl tr k 0).length ≤ 0 at *
      omega

end
end ShrincsGolfCandidate.S2769.Signer
