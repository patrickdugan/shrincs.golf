import ShrincsGolfCandidate.Match.SearchP

/-!
# Second phase of the tree search: pure part (`SrBatch.lean`)

What the loops of `m2_more`, `m2_hl`, `ms_mark`, `m2_x` and `m2_y` need to know about `moreP`, `useP` and `pairsP`.

* `MoreI`: the index pairs of a list and of the pairs that wait are different, and all were found before half-step `s`. So `MS_MARK`, which keeps the last entry with
  given indices, agrees with `findIdx?`, which takes the first.
* `useP_append`, `pairsP_cons`, `take_pairs`: the two nested loops over left and right entries, with the cap.
* `UseI`: the indices in `MS_ES` are different and in range, so every usable entry is linked once.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769

/-- The indices of an entry. -/
def ixs (e : PEnt) : Nat × Nat := (e.li, e.ri)
/-- Half-step that finds the index pair `p`. -/
def tm (p : Nat × Nat) : Nat := max (2 * p.1) (2 * p.2 + 1)

/-! ### One half-step -/

theorem mem_newP {b : Nat} {X Y : List PEnt} {s : Nat} {p : Nat × Nat} (h : p ∈ newP b X Y s) :
    tm p = s ∧ p.1 < X.length ∧ p.2 < Y.length := by
  unfold newP at h
  split_ifs at h with hs
  · split at h
    · cases h
    · rename_i x hx
      have hx := (List.getElem?_eq_some_iff.1 hx).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
      refine ⟨?_, hx, ?_⟩ <;> (try unfold tm) <;> dsimp only <;> omega
  · split at h
    · cases h
    · rename_i y hy
      have hy := (List.getElem?_eq_some_iff.1 hy).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
      refine ⟨?_, ?_, hy⟩ <;> (try unfold tm) <;> dsimp only <;> omega

theorem nodup_newP (b : Nat) (X Y : List PEnt) (s : Nat) : (newP b X Y s).Nodup := by
  unfold newP
  split_ifs <;> split <;> first
    | exact List.nodup_nil
    | exact (List.nodup_range.filter _).map fun a b h => by simpa using h

/-- A half-step past the end of its list finds nothing [`m2_side`]. -/
theorem newP_past {b : Nat} {X Y : List PEnt} {s : Nat} (h : (if s % 2 = 0 then X.length else Y.length) ≤ s / 2) : newP b X Y s = [] := by
  unfold newP
  split_ifs at h ⊢
  all_goals rw [List.getElem?_eq_none h]

/-! ### The complete list -/

/-- Entries `es` and waiting pairs `q` after `s` half-steps over lists of `nx` and `ny` entries. -/
structure MoreI (n nx ny : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) : Prop where
  len : es.length ≤ n
  nodup : (es.map ixs ++ q).Nodup
  rng : ∀ p ∈ es.map ixs ++ q, tm p < s ∧ p.1 < nx ∧ p.2 < ny

theorem MoreI.init (n nx ny : Nat) : MoreI n nx ny [] 0 [] := ⟨Nat.zero_le _, List.nodup_nil, by simp⟩
/-- The waiting pair `p` becomes an entry. -/
theorem MoreI.ask {n nx ny : Nat} {es : List PEnt} {s : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h : MoreI n nx ny es s (p :: q)) (hn : es.length < n) {e : PEnt}
    (he : ixs e = p) : MoreI n nx ny (es ++ [e]) s q := by
  have e1 : (es ++ [e]).map ixs ++ q = es.map ixs ++ p :: q := by simp [he]
  exact ⟨by simpa using hn, e1 ▸ h.nodup, e1 ▸ h.rng⟩
/-- One more half-step. -/
theorem MoreI.read {n : Nat} {b : Nat} {X Y es : List PEnt} {s : Nat} (h : MoreI n X.length Y.length es s []) : MoreI n X.length Y.length es (s + 1) (newP b X Y s) := by
  have h2 := h.nodup; have h3 := h.rng
  rw [List.append_nil] at h2 h3
  refine ⟨h.len, List.nodup_append'.2 ⟨h2, nodup_newP _ _ _ _, fun p hp hq => ?_⟩, fun p hp => ?_⟩
  · have := (h3 p hp).1; have := (mem_newP hq).1; omega
  · rcases List.mem_append.1 hp with hp | hp
    · have := h3 p hp; exact ⟨by omega, this.2⟩
    · have := mem_newP hp; exact ⟨by omega, this.2⟩
/-- Children only grow. -/
theorem MoreI.mono {n nx ny nx' ny' : Nat} {es : List PEnt} {s : Nat} {q : List (Nat × Nat)} (h : MoreI n nx ny es s q) (hx : nx ≤ nx') (hy : ny ≤ ny') :
    MoreI n nx' ny' es s q := ⟨h.len, h.nodup, fun p hp => by have := h.rng p hp; omega⟩

/-- SafeSteps that `m2_more` still makes, at most: the fuel of `moreP`. -/
def left (n nx ny : Nat) (es : List PEnt) (s : Nat) : Nat := (n - es.length) + (nx + ny - s)

/-! ### Known pairs: `MS_HL`, `MS_HN`, `MS_MARK` -/

/-- Entries with left index `x`, in list order: the chain that starts at `MS_HL[x]`. -/
def withL (F : List PEnt) (x : Nat) : List Nat := (List.range F.length).filter fun j => (F.getD j default).li == x
/-- What `MS_MARK` holds for right index `y` while left entry `x` is in work. -/
def mark (F : List PEnt) (x y : Nat) : Nat := match F.findIdx? fun e => e.li == x && e.ri == y with | some j => j + 1 | none => 0

theorem mem_withL {F : List PEnt} {x j : Nat} : j ∈ withL F x ↔ j < F.length ∧ (F.getD j default).li = x := by simp [withL]

theorem mark_of_mem {F : List PEnt} (hF : (F.map ixs).Nodup) {j : Nat} (hj : j < F.length) : mark F (F.getD j default).li (F.getD j default).ri = j + 1 := by
  have e : F.findIdx? (fun e => e.li == (F.getD j default).li && e.ri == (F.getD j default).ri) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, by rw [List.getD_eq_getElem _ _ hj]; simp, fun i hi hh => ?_⟩
    rw [List.getD_eq_getElem _ _ hj] at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    have : (F.map ixs)[i]'(by simp; omega) = (F.map ixs)[j]'(by simpa using hj) := by simp [ixs, hh.1, hh.2]
    have := (hF.getElem_inj_iff).1 this
    omega
  rw [mark, e]
theorem mark_zero {F : List PEnt} {x y : Nat} (h : ∀ j ∈ withL F x, (F.getD j default).ri ≠ y) : mark F x y = 0 := by
  have e : F.findIdx? (fun e => e.li == x && e.ri == y) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    by_contra hh
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hh
    exact h j (mem_withL.2 ⟨hj, by rw [List.getD_eq_getElem _ _ hj]; exact hh.1⟩) (by rw [List.getD_eq_getElem _ _ hj]; exact hh.2)
  rw [mark, e]

/-- **The loop of `ms_mark`**: writing `j + 1` at the right index of every entry with left index `x` gives `mark F x`. -/
theorem mark_loop {F : List PEnt} (hF : (F.map ixs).Nodup) (x y : Nat) :
    (withL F x).foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri (j + 1)) (fun _ => 0) y = mark F x y := by
  have key : ∀ (l : List Nat) (m : Nat → Nat), (∀ j ∈ l, j ∈ withL F x) → l.foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri (j + 1)) m y =
      if ∃ j ∈ l, (F.getD j default).ri = y then mark F x y else m y := by
    intro l
    induction l with
    | nil => intro m _; simp
    | cons j l ih =>
      intro m hl
      rw [List.foldl_cons, ih _ fun i hi => hl i (List.mem_cons_of_mem _ hi)]
      by_cases h1 : ∃ i ∈ l, (F.getD i default).ri = y
      · obtain ⟨i, hi, e⟩ := h1
        rw [if_pos ⟨i, hi, e⟩, if_pos ⟨i, List.mem_cons_of_mem _ hi, e⟩]
      · rw [if_neg h1]
        by_cases h2 : (F.getD j default).ri = y
        · obtain ⟨j1, j2⟩ := mem_withL.1 (hl j List.mem_cons_self)
          have := mark_of_mem hF j1
          rw [j2, h2] at this
          rw [if_pos ⟨j, List.mem_cons_self, h2⟩, this, ← h2, Function.update_self]
        · rw [if_neg (by rintro ⟨i, hi, e⟩; rcases List.mem_cons.1 hi with rfl | hi; exacts [h2 e, h1 ⟨i, hi, e⟩]), Function.update_of_ne (Ne.symm h2)]
  rw [key _ _ fun _ h => h]
  split_ifs with h
  · rfl
  · exact (mark_zero fun j hj e => h ⟨j, hj, e⟩).symm

/-! ### The two loops over usable entries -/

theorem useP_append (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ (ps qs : List (Nat × Nat)) (es : List PEnt) (out : List Nat),
    useP c k i l r F (ps ++ qs) es out = useP c k i l r F ps es out >>= fun x => useP c k i l r F qs x.1 x.2
  | [], qs, es, out => by rw [List.nil_append]; simp only [useP, pure_bind]
  | p :: ps, qs, es, out => by
    rw [List.cons_append, useP, useP]
    cases F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
    | some j => exact useP_append c k i l r F ps qs _ _
    | none =>
      dsimp only
      rw [bind_assoc]
      congr 1; funext e
      exact useP_append c k i l r F ps qs _ _

/-- One pair, by the mark [`m2_y`]. -/
theorem useP_cons (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) (x y : Nat) (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat) :
    useP c k i l r F ((x, y) :: ps) es out = if mark F x y = 0 then askP c k i l r (x, y) >>= fun e => useP c k i l r F ps (es ++ [e]) (out ++ [es.length])
      else useP c k i l r F ps es (out ++ [mark F x y - 1]) := by
  rw [useP, mark]
  cases F.findIdx? fun e => e.li == x && e.ri == y <;> simp

/-- Partners of the left entry `x`. -/
def parts (b : Nat) (l r : PSt) (R : List Nat) (x : Nat) : List Nat := R.filter fun y => agree b (l.at' x) (r.at' y)
theorem pairsP_cons (b : Nat) (l r : PSt) (x : Nat) (L R : List Nat) : pairsP b l r (x :: L) R = (parts b l r R x).map (fun y => (x, y)) ++ pairsP b l r L R := rfl

/-- Pairs still to do at left entry `x` with partners `ys` left, when `m` places are left. -/
theorem take_pairs (b : Nat) (l r : PSt) (x : Nat) (ys L R : List Nat) (m : Nat) : (ys.map (fun y => (x, y)) ++ pairsP b l r L R).take m =
    (ys.take m).map (fun y => (x, y)) ++ (pairsP b l r L R).take (m - ys.length) := by
  rw [List.take_append, List.map_take, List.length_map]

theorem nodup_pairsP {b : Nat} {l r : PSt} {L R : List Nat} (hL : L.Nodup) (hR : R.Nodup) : (pairsP b l r L R).Nodup := by
  unfold pairsP
  refine List.nodup_flatMap.2 ⟨fun x _ => (hR.filter _).map fun a b h => by simpa using h, hL.imp fun {x x'} hne => ?_⟩
  intro p hp hq
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
  obtain ⟨_, _, e⟩ := List.mem_map.1 hq
  exact hne (congrArg Prod.fst e).symm
theorem mem_pairsP {b : Nat} {l r : PSt} {L R : List Nat} {p : Nat × Nat} (h : p ∈ pairsP b l r L R) : p.1 ∈ L ∧ p.2 ∈ R := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact ⟨hx, (List.mem_filter.1 hy).1⟩

/-! ### The used entries -/

/-- `es` extends the complete list `F` by used pairs only; every index in `out` names the entry of one used pair, in order. -/
structure UseI (F : List PEnt) (done : List (Nat × Nat)) (es : List PEnt) (out : List Nat) : Prop where
  pre : F <+: es
  ndp : (es.map ixs).Nodup
  out : out.map (fun j => (es[j]?).map ixs) = done.map some
  new : ∀ e ∈ es.drop F.length, Sr.ixs e ∈ done

theorem UseI.init {F : List PEnt} (h : (F.map ixs).Nodup) : UseI F [] F [] := ⟨List.prefix_rfl, h, rfl, by simp⟩
theorem UseI.lt {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) {j : Nat} (hj : j ∈ out) : j < es.length := by
  have : (es[j]?).map Sr.ixs ∈ done.map some := h.out ▸ List.mem_map_of_mem hj
  obtain ⟨p, -, e⟩ := List.mem_map.1 this
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 e.symm
  exact (List.getElem?_eq_some_iff.1 hx).1
theorem UseI.len {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) : out.length = done.length := by
  simpa using congrArg List.length h.out
/-- **Every used entry is linked once.** -/
theorem UseI.nodup {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) (hd : done.Nodup) : out.Nodup := by
  refine List.Nodup.of_map (fun j => (es[j]?).map Sr.ixs) ?_
  rw [h.out]; exact hd.map (Option.some_injective _)
/-- A list has at most `F.length + done.length` entries. -/
theorem UseI.size {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) : es.length ≤ F.length + done.length := by
  have h1 : ((es.drop F.length).map Sr.ixs).Nodup := by rw [List.map_drop]; exact h.ndp.sublist (List.drop_sublist _ _)
  have h2 := (h1.subperm fun p hp => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; exact h.new e he).length_le
  simp only [List.length_map, List.length_drop] at h2
  omega

theorem UseI.known {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) {x y : Nat} (hm : mark F x y ≠ 0) :
    UseI F (done ++ [(x, y)]) es (out ++ [mark F x y - 1]) := by
  refine ⟨h.pre, h.ndp, ?_, fun e he => List.mem_append_left _ (h.new e he)⟩
  rw [List.map_append, List.map_append, h.out]
  congr 1
  unfold mark at hm ⊢
  split at hm
  · rename_i j hj
    obtain ⟨hl, hh, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    simp only [Nat.add_sub_cancel, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [(List.prefix_iff_getElem?.1 h.pre) j hl]
    simp [Sr.ixs, hh.1, hh.2]
  · exact absurd rfl hm
theorem UseI.ask {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) {x y : Nat} (hm : mark F x y = 0) (hd : (x, y) ∉ done) {e : PEnt}
    (he : Sr.ixs e = (x, y)) : UseI F (done ++ [(x, y)]) (es ++ [e]) (out ++ [es.length]) := by
  have hF : (x, y) ∉ F.map Sr.ixs := fun hh => by
    obtain ⟨f, hf, e1⟩ := List.mem_map.1 hh
    have : F.findIdx? (fun e => e.li == x && e.ri == y) = none := by
      unfold mark at hm; split at hm
      · omega
      · assumption
    have := List.findIdx?_eq_none_iff.1 this f hf
    simp only [Sr.ixs, Prod.mk.injEq] at e1
    simp [e1.1, e1.2] at this
  refine ⟨h.pre.trans (List.prefix_append _ _), ?_, ?_, fun f hf => ?_⟩
  · rw [List.map_append, List.nodup_append']
    refine ⟨h.ndp, by simp, fun p hp hq => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton, he] at hq
    subst hq
    obtain ⟨f, hf, e1⟩ := List.mem_map.1 hp
    rw [← List.take_append_drop F.length es, List.prefix_iff_eq_take.1 h.pre |>.symm] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hF (e1 ▸ List.mem_map_of_mem hf)
    · exact hd (e1 ▸ h.new f hf)
  · rw [List.map_append, List.map_append]
    congr 1
    · rw [← h.out]
      refine List.map_congr_left fun j hj => ?_
      rw [List.getElem?_append_left (h.lt hj)]
    · simp [he]
  · rw [List.drop_append_of_le_length h.pre.length_le] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact List.mem_append_left _ (h.new f hf)
    · rw [List.mem_singleton.1 hf, he]; simp

end ShrincsGolfCandidate.S2769.Machine.Sr
