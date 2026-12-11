import ShrincsGolfCandidate.Match.Machine.SrWalk

/-!
# Tree search, second phase: `BatchTop` from the statements for one node (`SrWalkTop.lean`)

`walk_spec` is the induction; `batch_top` gives `BatchTop` for every price `cL ≤ 240` of a lazy entry, with `wT cL` own cycles for a subtree.
`wAll_eq`: the sum for both children of the root, as a number that depends only on the shape of the tree.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-- After the second phase of the subtree `t` at node `i`; `m` calls. -/
structure Post (T : Tab) (b : Word) (t : Tr) (i : Nat) (s : MachineState) (st : PSt) (u : MachineState) (y : PSt × Nat × List Nat) (m : Nat) : Prop where
  node : PostB T b i (Sub i) s u st.es.length y.1.es y.2.1 y.2.2
  ent : EntN T u i y.1
  le1 : st.es.length ≤ y.2.1
  le2 : y.2.1 ≤ t.cap
  le3 : y.2.2.length ≤ t.cap
  le4 : y.1.es.length ≤ 2 * t.cap
  hard : m + tot st ≤ t.hardAt

/-- Moving between nodes keeps all that only reads memory. -/
theorem Mv.postB {n p j i rd nF : Nat} {S R : Nat → Prop} {s t u : MachineState} {es : List PEnt} {us : List Nat} (h : Mv image b T n p j s t) (hp : PostB T b i S t u rd es nF us)
    (hS : ∀ j, S j → R j) : PostB T b i R s u rd es nF us :=
  ⟨hp.env, (h.regs.mono (by decide)).trans hp.regs (fun _ h => h) (fun _ h => h), fun a ha => (hp.mem a ha).trans (h.mem a),
    fun a a1 a2 a3 a4 => (hp.chg a a1 a2 a3 fun j b1 b2 b3 => a4 j b1 b2 (hS j b3)).trans (h.mem _), hp.pc, hp.at_, hp.mark, hp.node⟩

theorem markZ_mem {s t : MachineState} (h : MarkZ s) (hm : ∀ a, t.getMem a = s.getMem a) : MarkZ t := fun i hi => (hm _).trans (h i hi)

/-- **The walk.** -/
theorem walk_spec (hc : SrAt image b) (hT : TabOK T) (hL : Lim T) (h1 : TipStmt image b) (h2 : JoinStmt image b) : ∀ (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    Env T s → T.Nd i → Fits T c t i k x → s.pc = ad b 114 → AtN T s i → MarkZ s → LazyAt T s t i st.es.length st → Even t st → Pd t st →
    Amt image s (batchP c t k x st) (wW T t i - cr st) fun u y _ m => Post T b t i s st u y m
  | .tip r, i, k, x, .tip es, s, hE, hi, hF, hpc, hA, hm, hz, he, _ => by
    obtain rfl : r = T.R := hF.2.2.1
    have he' : es.length ≤ T.R := he
    obtain ⟨t, mv⟩ := mv_tip hc hT hE hA hF.1 hF.2.1 hpc
    have key := h1 T c i k x es t hT hL mv.env hi hF mv.pc mv.at_ (markZ_mem hm mv.mem) (NodeL.frameZ hi (fun a _ => mv.mem _) hz.1) he'
    have e : wW T (.tip T.R) i - cr (.tip es) = 1 + (cEnt * (T.R - es.length) + wTip T.R + 3 * zW T i) := by
      simp only [wW, cr, tot, hs, cEnt, cHlf]; omega
    rw [e, batchP]
    refine Amt.steps mv.run le_rfl le_rfl (key.bind le_rfl fun u es' κ m hκ ⟨q1, q2, q3⟩ => Amt.pure ?_)
    refine ⟨?_, ⟨hF.2.1, q3.node.ents, q3.node.room⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have := mv.postB q3 (R := Sub i) fun j hj => hj ▸ Sub.reflZ i
      rw [← q2] at this
      exact this
    · exact he'.trans_eq q2.symm
    · exact q2.le
    · refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range]; exact q2.le
    · change es'.length ≤ 2 * T.R; omega
    · change m + 0 + es.length ≤ T.R; omega
  | .join β n tl tr, i, k, x, .join es l r a q, s, hE, hi, hF, hpc, hA, hm, hz, he, hd => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
    obtain ⟨d1, d2, d3⟩ := hd
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hz
    have i2 := hi.1
    obtain ⟨rfl, hask⟩ := g3 (by omega)
    have z1 := z1 (by omega)
    rw [← e2, min_self] at z6
    rw [← e3, min_self] at z7
    have ll := g6.ltZ
    have lr := g7.ltZ
    have il : T.Nd (2 * i) := ⟨by omega, ll⟩
    have ir : T.Nd (2 * i + 1) := ⟨by omega, lr⟩
    obtain ⟨cl1, cl2, cl3⟩ := cr_le g6 e4
    obtain ⟨cr1, cr2, cr3⟩ := cr_le g7 e5
    -- left child
    obtain ⟨s1, v1⟩ := mv_down hc hT hE hA (by omega) g2 hpc
    have w1 := Amt.inv (walk_spec hc hT hL h1 h2 tl (2 * i) (k - 1) (2 * x) l s1 v1.env il g6 v1.pc v1.at_ (markZ_mem hm v1.mem) (LazyAt.frameZ hT g6 (by omega) (fun _ _ _ a _ => v1.mem _) z6) e4 d2)
      (batch_pre tl (k - 1) (2 * x) l)
    set M := wW T (.join β (T.cap i) tl tr) i - cr (.join es l r a q) with hM
    have hM' : M + (cEnt * es.length + cHlf * a) + cr l + cr r = cEnt * (2 * T.cap i) + cHlf * (2 * tl.cap) + wJoin (T.cap i) tl.cap + 3 * zW T i + 15 + wW T tl (2 * i) + wW T tr (2 * i + 1) := by
      rw [hM]; simp only [wW, cr, tot, hs, cEnt, cHlf] at cl2 cr2 ⊢; omega
    simp only [cEnt, cHlf] at hM'
    rw [batchP_join, show M = 4 + (M - 4) by omega]
    refine Amt.steps v1.run le_rfl le_rfl (w1.bind (by omega) fun u1 L κ1 m1 hκ1 ⟨p1, pre1⟩ => ?_)
    -- right child
    obtain ⟨s2, v2⟩ := mv_right hc hT p1.node.env p1.node.at_ (by omega) g2 p1.node.pc
    have f1 : ∀ j, 1 ≤ j → j < 2 * T.tip0 → ¬ Sub (2 * i) j → ∀ a, Own T j a → s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v2.mem _).trans ((chg_own hT p1.node.chg j1 j2 j3 a ha).trans (v1.mem _))
    have w2 := Amt.inv (walk_spec hc hT hL h1 h2 tr (2 * i + 1) (k - 1) (2 * x + 1) r s2 v2.env ir g7 v2.pc v2.at_ (markZ_mem p1.node.mark v2.mem)
      (LazyAt.frameZ hT g7 (by omega) (fun j hj j2 => f1 j (by have := Sub.geZ hj; omega) j2 fun h => Sub.neZ (by omega) h hj) z7) e5 d3) (batch_pre tr (k - 1) (2 * x + 1) r)
    rw [show M - 4 - κ1 = 3 + (M - 7 - κ1) by omega]
    refine Amt.steps v2.run le_rfl le_rfl (w2.bind (by omega) fun u2 R κ2 m2 hκ2 ⟨p2, pre2⟩ => ?_)
    -- the node itself
    obtain ⟨s3, v3⟩ := mv_up hc hT p2.node.env p2.node.at_ i2 g2 p2.node.pc
    have f2 : ∀ j, 1 ≤ j → j < 2 * T.tip0 → ¬ Sub (2 * i + 1) j → ∀ a, Own T j a → s3.getMem (BitVec.ofNat 64 a) = u1.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v3.mem _).trans ((chg_own hT p2.node.chg j1 j2 j3 a ha).trans (v2.mem _))
    have f3 : ∀ a, Own T i a → s3.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha =>
      (f2 i (by omega) hi.2 (fun h => by have := Sub.geZ h; omega) a ha).trans ((v2.mem _).symm.trans (f1 i (by omega) hi.2 (fun h => by have := Sub.geZ h; omega) a ha))
    have nl : NodeD T s3 (2 * i) l.es.length L.1.es L.2.1 L.2.2 := NodeD.frame il (f2 _ (by omega) ll fun h => by have := Sub.geZ h; omega) p1.node.node
    have nr : NodeD T s3 (2 * i + 1) r.es.length R.1.es R.2.1 R.2.2 := NodeD.frame ir (fun a _ => v3.mem _) p2.node.node
    have wt : WaitAt T s3 i a q := by
      obtain ⟨e, ps, rfl, y1, y2, y3⟩ := z3
      refine ⟨e, ps, rfl, (f3 _ (Or.inl ⟨by omega, by omega⟩)).trans y1, (f3 _ (Or.inl ⟨by omega, by omega⟩)).trans y2, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
      · rw [h0] at y3 ⊢
        exact chain_to (fld_keep (z6.nodeZ (by omega)).bk (nl.bk (by omega)) pre1 le_rfl) ps (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).1) y3
      · rw [h0] at y3 ⊢
        exact chain_to (fld_keep (z7.nodeZ (by omega)).bk (nr.bk (by omega)) pre2 le_rfl) ps (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2) y3
    have l1 := p1.le1
    have l2 := p1.le2
    have r1 := p2.le1
    have r2 := p2.le2
    have a64 : a < 2 ^ 64 := by
      have := (z6.nodeZ (by omega)).room
      have := hT.eb _ il
      omega
    have w3 := h2 T c i k x tl.cap L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es a q s3 hT hL v3.env hi g2 hask v3.pc v3.at_ (markZ_mem p2.node.mark v3.mem) (NodeL.frameZ hi f3 z1)
      ((f3 _ (Or.inl ⟨by omega, by omega⟩)).trans z2) wt (d1.mono l1 r1) (by rw [← e2, min_eq_left l1]; exact nl) (by rw [← e3, min_eq_left r1]; exact nr) l2 (by omega) p1.le4 p1.le3 a64
    rw [g4] at w3
    simp only [cEnt, cHlf] at w3
    rw [show M - 7 - κ1 - κ2 = 8 + (M - 15 - κ1 - κ2) by omega]
    refine Amt.steps v3.run le_rfl le_rfl (w3.bind (by omega) fun u y κ3 m3 hκ3 ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ => Amt.pure ?_)
    have far : ∀ j, 2 * (2 * i) ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun j j1 j2 => chg_own hT q1.chg (by omega) j2 (by omega)
    have kl : Sub i (2 * i) := Sub.upZ (e := 0) (by omega) (Sub.reflZ _)
    have kr : Sub i (2 * i + 1) := Sub.upZ (e := 1) (by omega) (Sub.reflZ _)
    have c3 := v3.postB q1 (R := Sub i) (by rintro j (rfl | rfl | rfl); exacts [Sub.reflZ _, kl, kr])
    have c1 := v1.postB p1.node (R := Sub i) fun j hj => Sub.upZ (e := 0) (by omega) hj
    have c2 := v2.postB p2.node (R := Sub i) fun j hj => Sub.upZ (e := 1) (by omega) hj
    refine ⟨⟨c3.env, (c1.regs.trans c2.regs (fun _ h => h) fun _ h => h).trans c3.regs (fun _ h => h) fun _ h => h, (c1.mem.trans c2.mem).trans c3.mem,
      ChgB.trans' (ChgB.trans' c1.chg c2.chg (fun _ h => h) fun _ h => h) c3.chg (fun _ h => h) fun _ h => h, c3.pc, c3.at_, c3.mark, c3.node⟩,
      ⟨hi.2, ⟨q1.node.ents, q1.node.room⟩, ?_, ?_⟩, q4, q5, q6, q8, ?_⟩
    · refine (p1.ent.frame (u := s3) (by omega) fun j hj j2 => f2 j (by have := Sub.geZ hj; omega) j2 fun h => Sub.neZ (by omega) hj h).kid (by omega) q2 far
    · exact (p2.ent.frame (u := s3) (by omega) fun j _ _ a _ => v3.mem _).kid (by omega) q3 fun j j1 => far j (by omega)
    · have := p1.hard; have := p2.hard
      simp only [tot, Tr.hardAt]; omega
  | .tip _, _, _, _, .join .., _, _, _, _, _, _, _, _, he, _ => he.elim
  | .join .., _, _, _, .tip _, _, _, _, _, _, _, _, _, he, _ => he.elim

/-! ### `BatchTop` -/

/-- In the lazy phase every entry below the top node has been read once. -/
theorem tot_hs : ∀ {t : Tr} {st : PSt}, Even t st → tot st = st.es.length + hs st
  | .tip _, .tip _, _ => rfl
  | .join .., .join .., e => by
    have a := tot_hs e.2.2.2.1
    have b := tot_hs e.2.2.2.2
    have := e.2.1; have := e.2.2.1
    simp only [tot, hs, PSt.es]; omega
  | .tip _, .join .., e => e.elim
  | .join .., .tip _, e => e.elim

/-- Own cycles of a subtree, if the lazy phase pays `cL` for an entry. The half-steps that read the list of node `i` are not paid here. -/
def wT (cL : Nat) (T : Tab) (t : Tr) (i : Nat) : Nat := wW T t i + (cL - cEnt) * t.cap

theorem batch_top (hc : SrAt image b) (h1 : TipStmt image b) (h2 : JoinStmt image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTop image b cL (wT cL) := by
  intro T c t i k x st s hT hl hE hi hF hpc hA hm hz he hd
  obtain ⟨a1, a2, -⟩ := cr_le hF he
  have key : cL * tot st ≤ cr st + (cL - cEnt) * t.cap := by
    have e := tot_hs he
    have x1 : (cL - cEnt) * st.es.length ≤ (cL - cEnt) * t.cap := Nat.mul_le_mul_left _ a1
    have x2 : cL * hs st ≤ (cEnt + cHlf) * hs st := Nat.mul_le_mul_right _ hL
    have x3 : cL * st.es.length ≤ (cEnt + (cL - cEnt)) * st.es.length := Nat.mul_le_mul_right _ (by omega)
    rw [cr, e, mul_add, mul_add]
    rw [add_mul] at x2 x3
    omega
  have w := walk_spec hc hT hl h1 h2 t i k x st s hE hi hF hpc hA hm hz he hd
  refine w.mono (by unfold wT; omega) fun u y κ m hκ p => ⟨p.node.env, p.node.regs, p.node.mem, p.node.chg, p.node.pc, p.node.at_, p.node.mark, p.ent.t, p.node.node.use, p.hard, ?_⟩
  unfold wT; omega

/-! ### The sum over the tree -/

/-- `wW` from the shape alone; `z`: buckets that the top node clears. -/
def wS : Tr → Nat → Nat
  | .tip r, z => cEnt * r + wTip r + 3 * z + 1
  | .join b n l r, z => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * z + 15 + wS l 1 + wS r (2 ^ b)

theorem zW_kids (hT : TabOK T) {i b : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hb : T.bt (2 * i) = b) : zW T (2 * i) = 1 ∧ zW T (2 * i + 1) = 2 ^ b := by
  have e := (hT.bt (2 * i) ⟨by omega, by omega⟩).2.1
  rw [show (2 * i) ^^^ 1 = 2 * i + 1 by rw [Nat.xor_one_of_even (by simp)]] at e
  exact ⟨if_pos (by omega), by rw [zW, if_neg (by omega), e, hb]⟩

theorem wW_eq (hT : TabOK T) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → wW T t i = wS t (zW T i)
  | .tip _, _, _, _, _ => rfl
  | .join b n l r, i, k, x, f => by
    obtain ⟨f1, f2, -, f4, -, f6, f7⟩ := f
    obtain ⟨z1, z2⟩ := zW_kids hT f1 f2 f4
    rw [wW, wS, wW_eq hT f6, wW_eq hT f7, z1, z2]

/-- Own cycles of the whole second phase below the root, with the lazy phase at `cL` for an entry. -/
def wAll (cL : Nat) : Tr → Nat
  | .tip _ => 0
  | .join b _ l r => wS l 1 + (cL - cEnt) * l.cap + (wS r (2 ^ b) + (cL - cEnt) * r.cap)

theorem wAll_eq (hT : TabOK T) (cL : Nat) {b n k : Nat} {l r : Tr} (f : Fits T c (.join b n l r) 1 k 0) : wT cL T l 2 + wT cL T r 3 = wAll cL (.join b n l r) := by
  obtain ⟨f1, f2, -, f4, -, f6, f7⟩ := f
  obtain ⟨z1, z2⟩ := zW_kids hT f1 f2 f4
  have a := wW_eq hT f6
  have b := wW_eq hT f7
  rw [z1] at a
  rw [z2] at b
  rw [wT, wT, wAll, ← a, ← b]

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk
