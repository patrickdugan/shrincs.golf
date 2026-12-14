import ShrincsGolfCandidate.Match.J3Game
import ShrincsGolfCandidate.Match.J3Lazy
import ShrincsGolfCandidate.Match.SpikeJReal
import ShrincsGolfCandidate.Match.RedPkJBill

section
namespace ShrincsGolfCandidate.J3

open OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open scoped ENNReal

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- At most one tag is prepended. In particular an early pop cannot create a tag. -/
theorem hq_tags (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D)
    (p : Option D × St G Msg D) (hp : p ∈ support (hqStep P r m s)) :
    p.2.core.otherBad = s.core.otherBad ∧
    (p.2.core.tag3 = s.core.tag3 ∨ ∃ g, p.2.core.tag3 = (r,m,g) :: s.core.tag3) := by
  let shape (c : Core G Msg D) := c.otherBad = s.core.otherBad ∧
    (c.tag3 = s.core.tag3 ∨ ∃ g, c.tag3 = (r,m,g) :: s.core.tag3)
  change shape p.2.core
  unfold hqStep hqPre at hp
  obtain ⟨pre,hpre,hp⟩ := (mem_support_bind_iff _ _ _).1 hp
  obtain ⟨c,hc,hl⟩ := (mem_support_bind_iff _ _ _).1 hpre
  obtain ⟨_,_,ht,_,hb,_⟩ := touch_support P m s.core c hc
  have same : shape c := ⟨hb,.inl ht⟩
  have fresh (x) (hx : x ∈ support (hqLookup.hqFresh P r m c)) : shape x.core := by
    unfold hqLookup.hqFresh at hx
    split at hx
    · simp only [support_pure,Set.mem_singleton_iff] at hx
      subst x; exact same
    · obtain ⟨b,_,h⟩ := (mem_support_bind_iff _ _ _).1 hx
      cases b with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,support_pure,Set.mem_singleton_iff] at h
        subst x; exact same
      | true =>
        simp only [↓reduceIte,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
        obtain ⟨g,_,rfl⟩ := h
        exact ⟨hb,.inr ⟨g,congrArg _ ht⟩⟩
  have hshape : shape pre.core := by
    unfold hqLookup at hl
    cases hm : c.mst m <;> rw [hm] at hl <;> dsimp only at hl <;>
      first | exact fresh pre hl | split at hl
    all_goals first | exact fresh pre hl |
      (simp only [support_pure,Set.mem_singleton_iff] at hl; subst pre; exact same)
  cases pre with
  | fin a c' =>
    simp only [support_pure,Set.mem_singleton_iff] at hp
    subst p; exact hshape
  | early x c' =>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
    obtain ⟨v,_,rfl⟩ := hp; exact hshape

def NewTag (covered : List D → D → Prop) (C : List D) (s s' : St G Msg D) : Prop :=
  ∃ e, s'.core.tag3 = e :: s.core.tag3 ∧ covered C e.2.2

open Classical in
noncomputable def tagFlag (covered : List D → D → Prop) (C : List D) (s s' : St G Msg D) :=
  decide (NewTag covered C s s')

/-- Conditional on the entire current state and fixed cap, the fresh covered-tag hazard. -/
theorem hq_hazard (P : Prm G D) (covered : List D → D → Prop) (C : List D)
    (r : G) (m : Msg) (s : St G Msg D) :
    Pr[fun p => tagFlag covered C s p.2 = true | hqStep P r m s] ≤ Ycov P covered C := by
  classical
  let V : Core G Msg D → ℝ≥0∞ := phi covered C
  have finite : V s.core ≠ ⊤ := by
    unfold V phi
    apply ENNReal.add_ne_top.mpr
    refine ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _), ?_⟩
    induction s.core.tag3 with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,ENNReal.add_ne_top]
      exact ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _),ih⟩
  apply ENNReal.le_of_add_le_add_left finite
  rw [← ev_const (hqStep P r m s) (V s.core), SpikeJ.pr_eq_ev, ← expectedValue_add, ev_const]
  refine (expectedValue_mono_of_support (h := fun p => V p.2.core) ?_).trans (hqStep_phi_le covered C P r m s)
  intro p hp
  obtain ⟨hb,ht | ⟨g,ht⟩⟩ := hq_tags P r m s p hp
  · have hn : ¬ NewTag covered C s p.2 := by
      rintro ⟨e,he,_⟩
      rw [ht] at he; have := congrArg List.length he; simp at this
    simp [V,phi,tagFlag,hn,hb,ht]
  · have iff : NewTag covered C s p.2 ↔ covered C g := by
      constructor
      · rintro ⟨e,he,cov⟩; rw [ht] at he; cases List.cons.inj he |>.1; exact cov
      · exact fun h => ⟨_,ht,h⟩
    change phi covered C s.core + (if tagFlag covered C s p.2 then 1 else 0) ≤ phi covered C p.2.core
    simp only [phi,hb,ht,List.map_cons,List.sum_cons,tagFlag,decide_eq_true_eq,iff]
    have h : (if covered C g then (1 : ℝ≥0∞) else 0) = ind (covered C g) := rfl
    rw [h, ← add_assoc, add_right_comm, add_assoc]

end ShrincsGolfCandidate.J3

end

section E1J3Player

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Red.PkJ (FibTab FSpec player callT record_hMsg signDone_checks)
open S2795.Security.Proj (Tape coinOf)
open SpikeJ.Real (memo memo_none memo_some)
open scoped ENNReal

abbrev Player := AdvY Salt Message GoodDigest Query

variable (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
variable (flag : DetSt → Query → BitVec 256 → Bool) (price : DetSt → Query → ℝ≥0∞)

/-- An open answer takes precedence over a previously recorded one. Only a miss reads the table. -/
noncomputable def hashY (st : DetSt) (q : Query) (next : BitVec 256 → DetSt → Player) : Player :=
  match hMsgFrameM q with
  | some (r, m) => .hq (ofR r) m fun o =>
    let y := fib ((r,m),o)
    next y (st.record (wordsOf w.sr raw) q y)
  | none => match openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
    | some a => .other (next a st)
    | none => match memo st q with
      | some a => .other (next a st)
      | none => .call q (flag st q) (price st q) fun y => next y (st.record (wordsOf w.sr raw) q y)

noncomputable def playerY {α : Type} : OracleComp FSpec α → ℕ → DetSt → Player :=
  OracleComp.construct (fun _ _ _ => .done) fun q _ next i st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) st
    | .inl (.inr q), next => hashY w raw fib flag price st q fun y => next y i
    | .inr m, next => .sign m fun o =>
      let a := signDone w raw st m (o.map fun y => (toR y.1, y.2))
      next a.1 i a.2

def Agrees (g : Hash) (st : DetSt) : Prop := ∀ ch ∈ st.checks, g ch.2.2.1 = ch.2.2.2

theorem agrees_record (g : Hash) (st : DetSt) (h : Agrees g st) (W : CWords) (q : Query) :
    Agrees g (st.record W q (g q)) := by
  classical
  unfold DetSt.record
  split
  · exact h
  · split
    · exact h
    · intro ch hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rfl
      · exact h _ hc

theorem player_eq (g : Hash) {α : Type} (p : OracleComp FSpec α) :
    ∀ i st, Agrees g st → player w raw g fib tp p i st =
      toAdv g (playerY w raw fib tp flag price p i st) := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => intros; rfl
  | query_bind q k ih =>
    intro i st agree
    rcases q with (n | q) | m
    · exact ih _ (i+1) st agree
    · change (match hMsgFrameM q with
          | some (r,m) => .hq (ofR r) m fun o => player w raw g fib tp (k (fib ((r,m),o))) i
              (st.record (wordsOf w.sr raw) q (fib ((r,m),o)))
          | none => .other (player w raw g fib tp (k (callT w raw g st q).1) i (callT w raw g st q).2)) =
        toAdv g (hashY w raw fib flag price st q (fun y => playerY w raw fib tp flag price (k y) i))
      unfold hashY
      cases hd : hMsgFrameM q with
      | some a =>
        obtain ⟨r,m⟩ := a
        simp only [toAdv]; congr 1; funext o
        apply ih
        rw [record_hMsg _ st hd]; exact agree
      | none =>
        dsimp only
        unfold callT
        cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
        | some a => exact congrArg _ (ih a i st agree)
        | none =>
          cases hm : memo st q with
          | none => exact congrArg _ (ih (g q) i _ (agrees_record g st agree _ q))
          | some y =>
            obtain ⟨ch,hc,hq,hy⟩ := memo_some hm
            have eq : g q = y := hq ▸ hy ▸ agree ch hc
            have old : st.record (wordsOf w.sr raw) q (g q) = st := by
              unfold DetSt.record; rw [hd]; exact if_pos ⟨ch,hc,hq⟩
            dsimp only; rw [old,eq]; exact congrArg _ (ih y i st agree)
    · apply congrArg (Bgs4.Ext2899.R97.Adv.sign m)
      funext o
      apply ih
      intro ch hc
      apply agree
      rwa [signDone_checks w raw st m _] at hc

theorem player_eq_empty (g : Hash) {α : Type} (p : OracleComp FSpec α) :
    player w raw g fib tp p 0 ⟨[], [], []⟩ =
      toAdv g (playerY w raw fib tp flag price p 0 ⟨[], [], []⟩) :=
  player_eq w raw fib tp flag price g p 0 _ (fun _ hc => nomatch hc)

end ShrincsGolfCandidate.J3

end E1J3Player

section E1J3Fresh

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Red.PkJ (FibTab FSpec signDone_checks record_hMsg prog exists_domain)
open S2795.Security.Proj (Tape coinOf exists_union)
open SpikeJ.Real (memo memo_none)
open scoped ENNReal

/-- All direct hash queries in the forger and verifier, including all answer branches. -/
noncomputable def points {α : Type} : OracleComp FSpec α → Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) fun q _ tails =>
    match q, tails with
    | .inl (.inr q), tails => insert q (Finset.univ.biUnion tails)
    | .inl (.inl _), tails => Finset.univ.biUnion tails
    | .inr _, tails => Finset.univ.biUnion tails

def Recorded (S : Finset Query) (st : DetSt) : Prop :=
  ∀ x ∈ S, ∃ ch ∈ st.checks, ch.2.2.1 = x

variable (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
variable (flag : DetSt → Query → BitVec 256 → Bool) (price : DetSt → Query → ℝ≥0∞)

set_option maxRecDepth 8192 in
theorem playerY_valid {α : Type} (p : OracleComp FSpec α) :
    ∀ i st S domain, Recorded S st → points p ⊆ domain →
      Fresh S (playerY w raw fib tp flag price p i st) ∧
        Inside domain (playerY w raw fib tp flag price p i st) := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => intros; exact ⟨trivial,trivial⟩
  | query_bind q k ih =>
    intro i st S domain hS hD
    rcases q with (n | q) | m
    · change Finset.univ.biUnion (fun x => points (k x)) ⊆ domain at hD
      exact ih _ (i+1) st S domain hS ((Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ _)).trans hD)
    · change insert q (Finset.univ.biUnion (fun x => points (k x))) ⊆ domain at hD
      obtain ⟨hq, hrest⟩ := Finset.insert_subset_iff.mp hD
      have sub (x) : points (k x) ⊆ domain :=
        (Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ x)).trans hrest
      change Fresh S (hashY w raw fib flag price st q (fun y => playerY w raw fib tp flag price (k y) i)) ∧ Inside domain (hashY w raw fib flag price st q (fun y => playerY w raw fib tp flag price (k y) i))
      unfold hashY
      cases hd : hMsgFrameM q with
      | some a =>
        obtain ⟨r,m⟩ := a
        have good (o : Option GoodDigest) := ih (fib ((r,m),o)) i
          (st.record (wordsOf w.sr raw) q (fib ((r,m),o))) S domain (by rw [record_hMsg _ st hd]; exact hS) (sub _)
        exact ⟨fun o => (good o).1,fun o => (good o).2⟩
      | none =>
        cases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
        | some a => exact ih a i st S domain hS (sub _)
        | none =>
          cases hm : memo st q with
          | some y => exact ih y i st S domain hS (sub _)
          | none =>
            have hn := memo_none hm
            have recorded (y) : Recorded (insert q S) (st.record (wordsOf w.sr raw) q y) := by
              intro x hx
              unfold DetSt.record
              rw [hd]; simp only [if_neg hn]
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact ⟨_,List.mem_cons_self ..,rfl⟩
              · obtain ⟨ch,hc,e⟩ := hS x hx
                exact ⟨ch,List.mem_cons_of_mem _ hc,e⟩
            have good (y) := ih y i _ _ domain (recorded y) (sub _)
            exact ⟨⟨fun h => hn (hS q h),fun y => (good y).1⟩,
              hq,fun y => (good y).2⟩
    · change Finset.univ.biUnion (fun x => points (k x)) ⊆ domain at hD
      let result := fun (o : Option (Salt × GoodDigest)) => signDone w raw st m (o.map fun y => (toR y.1,y.2))
      have good (o) := ih (result o).1 i (result o).2 S domain (by
        intro x hx; obtain ⟨ch,hc,e⟩ := hS x hx
        exact ⟨ch,by simpa only [result, signDone_checks] using hc,e⟩)
        ((Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ _)).trans hD)
      exact ⟨fun o => (good o).1, fun o => (good o).2⟩

/-- A common admissible domain for det_law and eager_lazy. Every branch of the projected
player stays in it, including branches outside the support of the blind experiment. -/
theorem exists_player_domain (adv : Adversary Sizes69) (Q : ℕ) :
    ∃ domain : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ domain) ∧
      ∀ w raw fib tp flag price,
        Fresh ∅ (playerY w raw fib tp flag price (prog adv w) 0 ⟨[],[],[]⟩) ∧
        Inside domain (playerY w raw fib tp flag price (prog adv w) 0 ⟨[],[],[]⟩) := by
  classical
  obtain ⟨d,hd⟩ := exists_domain Q adv
  have : Finite PublicKey := inferInstanceAs (Finite (BitVec 128))
  obtain ⟨u,hu⟩ := exists_union fun pk : PublicKey => points (withVerify adv pk)
  exact ⟨d ∪ u, fun w pm raw => (hd w pm raw).trans Finset.subset_union_left,
    fun w raw fib tp flag price => playerY_valid w raw fib tp flag price _ 0 _ ∅ _ (by simp [Recorded])
      ((hu _).trans Finset.subset_union_right)⟩

end ShrincsGolfCandidate.J3

end E1J3Fresh

section E1J3Flags

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Eager
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Red.PkJ (FibTab DigTab player FSpec runV dK decPrm callT lock record_hMsg)
open S2795.Security.Proj (Tape coinOf)
open SpikeJ.Real (memo memo_none memo_some)
open scoped ENNReal

/-- Pre-limit the original budget and keep one observable other step per flagged table call.
The existing joint law for the core and the other count then transports the flags. -/
def marked {G M D K : Type} (t : K → BitVec 256) : AdvY G M D K → ℕ → Adv G M D
  | _, 0 => .done
  | .done, _ + 1 => .done
  | .hq r m k, n + 1 => .hq r m fun a => marked t (k a) n
  | .sign m k, n + 1 => .sign m fun a => marked t (k a) n
  | .other k, n + 1 => marked t k n
  | .call q hit _ k, n + 1 =>
    let tail := marked t (k (t q)) n
    if hit (t q) then .other tail else tail

variable {G M D K : Type} [DecidableEq G] [DecidableEq M]
variable (P : Prm G D) (r0 : M → G) (T : G × M → Option D)

theorem marked_core (t : K → BitVec 256) (A : AdvY G M D K) :
    ∀ n fuel l c, n ≤ fuel →
      (erun P r0 T (marked t A n) fuel l c).1 = (erun P r0 T (toAdv t A) n l c).1 := by
  induction A with
  | done => intro n fuel l c _; cases n <;> rfl
  | other k ih =>
    intro n fuel l c h; cases n with
    | zero => rfl
    | succ n => exact ih n fuel l c (by omega)
  | call q hit g k ih =>
    intro n fuel l c h
    cases n with
    | zero => rfl
    | succ n =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [marked]; split
        · exact ih _ n fuel l c (by omega)
        · exact ih _ n (fuel+1) l c (by omega)
  | hq r m k ih =>
    intro n fuel l c h
    cases n with
    | zero => rfl
    | succ n => cases fuel with
      | zero => omega
      | succ fuel => exact ih _ n fuel l _ (by omega)
  | sign m k ih =>
    intro n fuel l c h
    cases n with
    | zero => rfl
    | succ n => cases fuel with
      | zero => omega
      | succ fuel => cases l with
        | zero => rfl
        | succ l => exact ih _ n fuel l _ (by omega)

variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (fib : FibTab) (tp : Tape)

/-- An auditable family of terminal events on the recorded checks. A flag is evaluated exactly
when the new check is consed; signs, digest calls and repeated queries preserve the list. -/
noncomputable def checkFlag (B : List Check → Prop) (st : DetSt) (q : Query) (y : BitVec 256) : Bool := by
  classical exact decide (¬ B st.checks ∧ B ((st.sd, st.sw (wordsOf w.sr raw), q, y) :: st.checks))

abbrev noPrice : DetSt → Query → ℝ≥0∞ := fun _ _ => 0

def struckChecks (xs : List Check) := (∃ ch ∈ xs, ch.bad (wordsOf w.sr raw).words w) ∨ RepHit w xs

/-- An empty history contains no struck check. -/
theorem struck_nil : ¬ struckChecks w raw [] := by simp [struckChecks,RepHit]

variable {H g : Hash} {V : DigTab}
variable (digest : ∀ r m, dK w raw (H (S2795.Wire.wireHMsg (widen r) m)) = V (ofR r,m))
variable (fiber : ∀ r m, H (S2795.Wire.wireHMsg (widen r) m) = fib ((r,m), V (ofR r,m)))
variable (other : ∀ q, hMsgFrameM q = none → H q = g q)

include digest fiber other

theorem checks_flagged (B : List Check → Prop) {α : Type} (p : OracleComp FSpec α) :
    ∀ i n l st c fuel, n ≤ fuel → Agrees g st → PkJ.J w pm raw V st c →
      B (runV w pm raw H tp p i n l st).checks →
      B st.checks ∨ 0 < (erun (decPrm (dK w raw)) (PkJ.r0Of pm) V
        (marked g (playerY w raw fib tp (checkFlag w raw B) noPrice p i st) n) fuel l c).2 := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => intros; exact .inl ‹_›
  | query_bind q k ih =>
    intro i n l st c fuel hf agree j bad
    rcases q with (a | q) | m
    · exact ih (coinOf tp i a) _ n l st c fuel hf agree j bad
    · cases n with
      | zero => exact .inl bad
      | succ n =>
        cases fuel with
        | zero => omega
        | succ fuel =>
          let tail := fun y => playerY w raw fib tp (checkFlag w raw B) noPrice (k y) i
          change B st.checks ∨ 0 < (erun _ _ _ (marked g (hashY w raw fib (checkFlag w raw B) noPrice st q tail) (n+1)) (fuel+1) l c).2
          change B (runV _ _ _ _ _ (k (callT w raw H st q).1) i n l (callT w raw H st q).2).checks at bad
          unfold hashY
          cases hd : hMsgFrameM q with
          | some a =>
            obtain ⟨r,m⟩ := a
            have yEq : H q = fib ((r,m), V (ofR r,m)) := by rw [wireHMsg_of_hMsgFrameM hd]; exact fiber r m
            have hcall : callT w raw H st q = (H q, {st with msgs := (r,m,H q) :: st.msgs}) := by
              unfold callT; rw [PkJ.openAns_hMsg hd,record_hMsg _ st hd]
            obtain ⟨ha,hj⟩ := j.hash r m (H q) (by rw [wireHMsg_of_hMsgFrameM hd]; exact digest r m)
            rw [hcall] at bad
            simp only [marked,erun,ha,tail,← yEq,record_hMsg _ st hd]
            exact ih _ i n l {st with msgs := (r,m,H q) :: st.msgs} _ fuel (by omega) agree hj bad
          | none =>
            have eq := other q hd
            unfold callT at bad
            cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
            | some a =>
              rw [ho] at bad
              exact ih a i n l st c (fuel+1) (by omega) agree j bad
            | none =>
              rw [ho,eq] at bad
              cases hm : memo st q with
              | some y =>
                obtain ⟨ch,hc,hq,hy⟩ := memo_some hm
                have gy : g q = y := hq ▸ hy ▸ agree ch hc
                have old : st.record (wordsOf w.sr raw) q (g q) = st := by
                  unfold DetSt.record; rw [hd]; exact if_pos ⟨ch,hc,hq⟩
                dsimp only at bad; rw [old,gy] at bad
                exact ih y i n l st c (fuel+1) (by omega) agree j bad
              | none =>
                have newList : st.record (wordsOf w.sr raw) q (g q) =
                    {st with checks := (st.sd,st.sw (wordsOf w.sr raw),q,g q) :: st.checks} := by
                  unfold DetSt.record; rw [hd]; exact if_neg (memo_none hm)
                let st' := st.record (wordsOf w.sr raw) q (g q)
                have hj : PkJ.J w pm raw V st' c := by rw [show st' = _ from newList]; exact ⟨j.tinv,j.msgs,j.signed,j.sigs⟩
                simp only [marked]
                split
                · exact .inr (Nat.zero_lt_succ _)
                · rename_i hn
                  by_cases prev : B st.checks
                  · exact .inl prev
                  have nb : ¬ B st'.checks := by simpa [st',newList,checkFlag,prev] using hn
                  exact .inr ((ih _ i n l st' c (fuel+1) (by omega) (agrees_record g st agree _ q) hj bad).resolve_left nb)
    · cases n with
      | zero => exact .inl bad
      | succ n => cases l with
        | zero => exact .inl bad
        | succ l =>
          cases fuel with
          | zero => omega
          | succ fuel =>
            obtain ⟨he,hj⟩ := j.sign digest m
            let o := esignLookup V m (etouch (decPrm (dK w raw)) m (PkJ.r0Of pm) V c)
            let a := signDone w raw st m (o.1.map fun y => (toR y.1,y.2))
            have he' : a = PkJ.signV w pm raw H st m := he
            have eq := PkJ.signV_checks w pm raw H st m
            have h := ih (PkJ.signV w pm raw H st m).1 i n l _ o.2 fuel (by omega)
              (show Agrees g (PkJ.signV w pm raw H st m).2 by intro ch hc; exact agree _ (eq ▸ hc)) hj bad
            rw [eq] at h
            change B st.checks ∨ 0 < (erun _ _ _ (marked g (playerY _ _ _ _ _ _ (k a.1) i a.2) n) fuel l o.2).2
            rw [he']; exact h

end ShrincsGolfCandidate.J3

end E1J3Flags

section E1J3Observe

namespace ShrincsGolfCandidate.J3

open OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open SpikeJ (play ev_play_node ev_play_stop)
open scoped ENNReal

variable {G M D K : Type} [DecidableEq G] [DecidableEq M]

def EarlyException (cov : List D → D → Prop) (b e : List D) (c : Core G M D) : Prop :=
  e.length < c.early.length ∨ ∃ k < c.early.length, Xk cov b e k

def HasTag (cov : List D → D → Prop) (C : List D) (c : Core G M D) : Prop :=
  ∃ x ∈ c.tag3, cov C x.2.2

def Observed (cov : List D → D → Prop) (b e : List D) (c : Core G M D) : Prop :=
  HasTag cov (b ++ e) c ∨ EarlyException cov b e c

open Classical in
noncomputable def fullFlag (cov : List D → D → Prop) (b e : List D) (s s' : St G M D) :=
  tagFlag cov (b ++ e) s s' || decide (¬ EarlyException cov b e s.core ∧ EarlyException cov b e s'.core)

theorem hidden_observed (cov : List D → D → Prop)
    (mono : ∀ a b g, (∀ y ∈ a, y ∈ b) → cov a g → cov b g)
    {b e : List D} {l : ℕ} {s : St G M D} (hi : Inv b e l s)
    (bad : detBadH cov s.core) : Observed cov b e s.core := by
  by_cases h : s.core.early.length ≤ e.length
  · exact (detBadH_imp cov mono hi h bad).imp_right Or.inr
  · exact .inr (.inl (by omega))

theorem hq_detects_tag (P : Prm G D) (cov : List D → D → Prop) (C : List D)
    (r : G) (m : M) (s : St G M D) (p) (hp : p ∈ support (hqStep P r m s))
    (old : ¬ HasTag cov C s.core) (new : HasTag cov C p.2.core) : tagFlag cov C s p.2 = true := by
  classical
  obtain ⟨x,hx,hc⟩ := new
  obtain ⟨_,eq | ⟨g,eq⟩⟩ := hq_tags P r m s p hp
  · exact (old ⟨x,eq ▸ hx,hc⟩).elim
  · rw [eq] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact decide_eq_true ⟨_,eq,hc⟩
    · exact (old ⟨x,hx,hc⟩).elim

theorem hq_detects_full (P : Prm G D) (cov : List D → D → Prop) (b e : List D)
    (r : G) (m : M) (s : St G M D) (p) (hp : p ∈ support (hqStep P r m s))
    (old : ¬ Observed cov b e s.core) (new : Observed cov b e p.2.core) : fullFlag cov b e s p.2 = true := by
  classical
  rcases new with h | h
  · simp [fullFlag,hq_detects_tag P cov (b ++ e) r m s p hp (fun x => old (.inl x)) h]
  · simp [fullFlag,show ¬ EarlyException cov b e s.core from fun x => old (.inr x),h]

theorem sign_logs (P : Prm G D) (m : M) (s : St G M D) (p) (hp : p ∈ support (signStep P m s)) :
    p.2.core.tag3 = s.core.tag3 ∧ p.2.core.early = s.core.early := by
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  obtain ⟨pre,⟨c,hc,rfl⟩,hp⟩ := hp
  obtain ⟨_,_,ht,he,_⟩ := touch_support P m s.core c hc
  unfold signLookup at hp
  cases h : c.mst m <;> rw [h] at hp <;> dsimp only at hp <;>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  all_goals first | (subst p; exact ⟨ht,he⟩) | (obtain ⟨v,_,rfl⟩ := hp; exact ⟨ht,he⟩)

noncomputable def won (r : Bool × ℝ≥0∞) := ind (r.1 = true)

noncomputable def markedWin (seen : Core G M D → Prop) (p : St G M D × ℕ) :=
  ind (0 < p.2 ∨ seen p.1.core)

variable (P : Prm G D) (flag : St G M D → St G M D → Bool) (seen : Core G M D → Prop)
variable (skip : ∀ s : St G M D, otherStep P s = pure s)
variable (hashDetect : ∀ r m s p, p ∈ support (hqStep P r m s) → ¬ seen s.core → seen p.2.core → flag s p.2 = true)
variable (signSame : ∀ m s p, p ∈ support (signStep P m s) → seen p.2.core → seen s.core)

include skip hashDetect signSame in
theorem marked_le_play (t : K → BitVec 256) (A : AdvY G M D K) :
    ∀ n fuel l s, n ≤ fuel → ¬ seen s.core →
      expectedValue (runO P (marked t A n) fuel l s) (markedWin seen) ≤
        expectedValue (play (eagerTree P flag t A l s) n) won := by
  classical
  have stop (s : St G M D) (hs : ¬ seen s.core) : markedWin seen (s,0) = 0 := ind_of_not (by simp [hs])
  have miss (price : ℝ≥0∞) (r : Bool × ℝ≥0∞) : won (false || r.1, price + r.2) = won r := rfl
  have hit (price : ℝ≥0∞) (r : Bool × ℝ≥0∞) : won (true || r.1, price + r.2) = 1 := ind_of rfl
  have topBound (s : St G M D) (h : ℕ) (l : ℕ) (A' : Adv G M D) :
      expectedValue (runO P A' h l s) (markedWin seen) ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
  induction A with
  | done =>
    intro n fuel l s _ hs; cases n <;> simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
  | hq r m k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n => cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [marked,runO,eagerTree,tree,ev_play_node,expectedValue_bind]
        apply expectedValue_mono_of_support; intro p hp
        cases hh : flag s p.2 with
        | true => simpa only [hit,ev_const] using topBound p.2 fuel l (marked t (k p.1) n)
        | false =>
          simp only [miss]
          exact ih _ n fuel l p.2 (by omega) (fun h => by have := hashDetect r m s p hp hs h; simp_all)
  | sign m k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n => cases fuel with
      | zero => omega
      | succ fuel => cases l with
        | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
        | succ l =>
          simp only [marked,runO,eagerTree,tree,ev_play_node,expectedValue_bind,miss]
          exact expectedValue_mono_of_support fun p hp => ih _ n fuel l p.2 (by omega) (fun h => hs (signSame m s p hp h))
  | other k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n =>
      simp only [marked,eagerTree,tree,ev_play_node,skip,expectedValue_pure,miss]
      exact ih n fuel l s (by omega) hs
  | call q event price k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n => cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [marked,eagerTree,tree,ev_play_node,callStep,skip,pure_bind,expectedValue_pure]
        cases hh : event (t q) with
        | false => simpa only [Bool.false_eq_true,↓reduceIte,miss] using ih (t q) n (fuel+1) l s (by omega) hs
        | true =>
          simp only [↓reduceIte,hit,ev_const]
          exact topBound s (fuel+1) l _

end ShrincsGolfCandidate.J3

end E1J3Observe

section E1J3Projection

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Eager S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkJ (FibTab DigTab PEnv FSpec runV dK decPrm callT lock record_hMsg prog det_law game_law
  penv SF ST cb mergeH mergeH_hMsg mergeH_other dec_fib)
open S2795.Security.Proj (Tape TS)
open S2795.Budgets (extend tableDraw)
open S2769.Security (covL)
open scoped ENNReal

noncomputable abbrev realPlayer (B : Plant → CtrTab → List Check → Prop)
    (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) :=
  playerY w raw fib tp (checkFlag w raw (B w raw)) noPrice (prog adv w) 0 ⟨[],[],[]⟩

noncomputable def coreWin (z : Core Salt Message GoodDigest × ℕ) := ind (0 < z.2 ∨ detBadH covL z.1)

/-- Count the newly struck checks using the existing game law. The same final core witnesses
the hidden win. This joint event charges their union only once. -/
theorem projection_marks (B : Plant → CtrTab → List Check → Prop) (empty : ∀ w raw, ¬ B w raw [])
    (adv : Adversary Sizes69) (Q : ℕ) (D : Finset Query)
    (domain : ∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) :
    Pr[fun x => B x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (penv D adv) fun e => expectedValue (detGameO e.P
        (marked e.g (realPlayer B adv e.w e.raw e.fib e.tp) Q) Q ShrincsGolf.LIFETIME) coreWin := by
  classical
  rw [probEvent_eq_ev_ind]
  unfold detExp penv
  simp only [expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono; intro w
  rw [ev_swap]
  apply expectedValue_mono; intro raw
  simp only [fun pm => det_law w pm raw Q adv D (domain w pm raw)]
  rw [ev_swap]
  apply expectedValue_mono; intro g
  rw [ev_swap]
  apply expectedValue_mono_of_support; intro fib hf
  let A (tp) := realPlayer B adv w raw fib tp
  have invariant : ∀ c v n, coreWin ({c with otherBad := v},n) = coreWin (c,n) := fun _ _ _ => rfl
  simp only [PkJ.PEnv.P,game_law _ _ _ _ coreWin invariant]
  simp only [ev_swap (ST (dK w raw)) (TS _)]
  rw [ev_swap]
  apply expectedValue_mono; intro tp
  apply expectedValue_mono; intro pm
  apply expectedValue_mono_of_support; intro T ht
  let g' := extend D ∅ g
  let H := mergeH g' fib T
  have fiber := mergeH_hMsg g' fib T
  have digest : ∀ r m, dK w raw (H (S2795.Wire.wireHMsg (widen r) m)) = T (ofR r,m) := by
    intro r m; rw [show H _ = _ from fiber r m]; exact dec_fib _ hf ht r m
  have other : ∀ q, hMsgFrameM q = none → H q = g' q := fun _ h => mergeH_other _ _ _ h
  have j := (lock (pm := pm) tp digest fiber other (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[],[],[]⟩ emptyCore PkJ.J.empty).1
  apply S2795.Security.Proj.ind_mono
  rintro (hb | hw)
  · exact .inl ((checks_flagged w pm raw fib tp digest fiber other (B w raw) (prog adv w)
      0 Q ShrincsGolf.LIFETIME ⟨[],[],[]⟩ emptyCore Q le_rfl (fun _ hc => nomatch hc) PkJ.J.empty hb).resolve_left (empty w raw))
  · right
    change detBadH covL (erun _ _ T (marked g' (A tp) Q) Q ShrincsGolf.LIFETIME emptyCore).1
    rw [marked_core _ _ _ _ _ Q Q ShrincsGolf.LIFETIME emptyCore le_rfl]
    have eq := player_eq_empty w raw fib tp (checkFlag w raw (B w raw)) noPrice g' (prog adv w)
    exact (show PkJ.J w pm raw T _ _ from j).win hw |> (fun h => eq ▸ h)

end ShrincsGolfCandidate.J3

end E1J3Projection

section E1J3Rates

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkJ (FibTab FSpec dK decPrm)
open S2795.Security.Proj (Tape coinOf)
open SpikeJ (Good play)
open SpikeJ.Real (memo)
open scoped ENNReal

variable {G M D K : Type} [DecidableEq G] [DecidableEq M]

/-- Every actual table node has price zero and a bounded fresh-answer hit probability. -/
def CallRate (h : ℝ≥0∞) : AdvY G M D K → Prop
  | .done => True
  | .hq _ _ k => ∀ a, CallRate h (k a)
  | .sign _ k => ∀ a, CallRate h (k a)
  | .other k => CallRate h k
  | .call _ f g k => g = 0 ∧ Pr[fun y => f y = true | ($ᵗ BitVec 256)] ≤ h ∧ ∀ y, CallRate h (k y)

theorem lazy_good (P : Prm G D) (flag : St G M D → St G M D → Bool) (h : ℝ≥0∞)
    (hq : ∀ r m s, Pr[fun p => flag s p.2 = true | hqStep P r m s] ≤ h)
    (A : AdvY G M D K) : CallRate h A → ∀ l s, Good 0 h (lazyTree P flag A l s) := by
  induction A with
  | done => intros; trivial
  | hq r m k ih =>
    intro rate l s
    exact ⟨le_rfl, ⟨h,hq r m s,le_rfl⟩,fun p => ih _ (rate _) l p.2⟩
  | sign m k ih =>
    intro rate l s
    cases l with
    | zero => trivial
    | succ l => exact ⟨le_rfl,⟨0,by simp,by simp⟩,fun p => ih _ (rate _) l p.2⟩
  | other k ih =>
    intro rate l s; exact ⟨le_rfl,⟨0,by simp,by simp⟩,fun s' => ih rate l s'⟩
  | call q event price k ih =>
    rintro ⟨rfl,hr,hk⟩ l s
    refine ⟨le_rfl,⟨h,?_,le_rfl⟩,fun p => ih _ (hk _) l p.2⟩
    rw [SpikeJ.pr_eq_ev] at hr ⊢
    simp only [callStep,expectedValue_bind,expectedValue_pure]
    have const (y : BitVec 256) := ev_const (otherStep P s) (if event y then 1 else 0)
    simpa only [const] using hr

/-- Only new, closed, non-digest queries require a fresh-answer bound. -/
def TableRate (w : Plant) (raw : CtrTab) (B : List Check → Prop) (h : ℝ≥0∞) : Prop :=
  ∀ st q, hMsgFrameM q = none → openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q = none → memo st q = none →
    Pr[fun y => checkFlag w raw B st q y = true | ($ᵗ BitVec 256)] ≤ h

theorem playerY_rate (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) (B : List Check → Prop)
    (h : ℝ≥0∞) (rate : TableRate w raw B h) {α : Type} (p : OracleComp FSpec α) :
    ∀ i st, CallRate h (playerY w raw fib tp (checkFlag w raw B) noPrice p i st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind q k ih =>
    intro i st; rcases q with (a | q) | m
    · exact ih _ (i+1) st
    · change CallRate h (hashY w raw fib (checkFlag w raw B) noPrice st q (fun y => playerY w raw fib tp _ _ (k y) i))
      unfold hashY
      cases hd : hMsgFrameM q with
      | some a => obtain ⟨r,m⟩ := a; exact fun _ => ih _ i _
      | none =>
        cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
        | some a => exact ih a i st
        | none =>
          cases hm : memo st q with
          | some y => exact ih y i st
          | none => exact ⟨rfl,rate st q hd ho hm,fun y => ih y i _⟩
    · exact fun o => ih _ i _

theorem lazy_won_le (P : Prm G D) (flag : St G M D → St G M D → Bool) (h : ℝ≥0∞)
    (hq : ∀ r m s, Pr[fun p => flag s p.2 = true | hqStep P r m s] ≤ h)
    (A : AdvY G M D K) (hr : CallRate h A) (l n : ℕ) (s : St G M D) :
    expectedValue (play (lazyTree P flag A l s) n) won ≤ 1 - (1-h)^n := by
  classical
  by_cases hh : h = ⊤
  · subst h
    cases n with
    | zero => rw [SpikeJ.ev_play_stop _ _ (.inr rfl)]; simp [won,ind]
    | succ n => simp only [ENNReal.sub_top,pow_succ,mul_zero,tsub_zero]; exact SpikeJ.ev_le_const _ fun r => ind_le_one _
  have bound := lazy_survival P flag A l n s 0 h (by simp) hh (lazy_good P flag h hq A hr l s)
  rw [zero_mul,zero_add] at bound
  have hw : ∀ r, won r ≤ SpikeJ.J r := fun r => by
    change ind (r.1 = true) ≤ (if r.1 then 1 else 0) + r.2
    cases r.1 <;> simp [ind]
  have sum := (add_le_add (expectedValue_mono _ hw) le_rfl).trans bound
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ (by simp) tsub_le_self)) sum

end ShrincsGolfCandidate.J3

end E1J3Rates

section E1J3Blind

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkJ (dK decPrm)
open S2769.Security (covL covL_mono)
open scoped ENNReal

abbrev CCore := Core Salt Message GoodDigest
abbrev CState := St Salt Message GoodDigest

theorem skip_dec (dec : BitVec 256 → Option GoodDigest) (s : CState) : otherStep (decPrm dec) s = pure s := by
  simp [otherStep,decPrm]

/-- Classify a hidden win on supported runs, preserving the simultaneous other-count flag. -/
theorem blind_marks (dec : BitVec 256 → Option GoodDigest) (A : Player) (g : Hash) (n l : ℕ)
    (b e : List GoodDigest) (length : l ≤ b.length)
    (seen R : CCore → Prop) (flag : CState → CState → Bool)
    (empty : ¬ seen emptyCore)
    (classify : ∀ s : CState, Observed covL b e s.core → seen s.core ∨ R s.core)
    (hashDetect : ∀ r m s p, p ∈ support (hqStep (decPrm dec) r m s) →
      ¬ seen s.core → seen p.2.core → flag s p.2 = true)
    (signSame : ∀ m s p, p ∈ support (signStep (decPrm dec) m s) → seen p.2.core → seen s.core) :
    expectedValue (runO (decPrm dec) (marked g A n) n l (initSt b e)) (fun p => coreWin (p.1.core,p.2)) ≤
      expectedValue (SpikeJ.play (eagerTree (decPrm dec) flag g A l (initSt b e)) n) won +
      expectedValue (runO (decPrm dec) (marked g A n) n l (initSt b e)) (fun p => ind (R p.1.core)) := by
  let P := decPrm dec
  let M := marked g A n
  let s : CState := initSt b e
  have cmp := marked_le_play P flag seen (skip_dec dec) hashDetect signSame g A n n l s le_rfl empty
  refine le_trans ?_ (add_le_add cmp le_rfl)
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support; intro p hp
  have mem : p.1 ∈ support (run P M n l s) := by
    rw [← runO_fst,mem_support_bind_iff]; exact ⟨p,hp,by simp⟩
  obtain ⟨_,hi⟩ := run_inv P b e M n l s (inv_init b e l length) _ mem
  change ind (0 < p.2 ∨ detBadH covL p.1.core) ≤ ind (0 < p.2 ∨ seen p.1.core) + ind (R p.1.core)
  by_cases h : 0 < p.2 ∨ detBadH covL p.1.core
  · rw [ind_of h]
    rcases h with hit | bad
    · rw [ind_of (Or.inl hit : 0 < p.2 ∨ seen p.1.core)]; exact le_self_add
    · rcases classify p.1 (hidden_observed covL covL_mono hi bad) with yes | rest
      · rw [ind_of (Or.inr yes : 0 < p.2 ∨ seen p.1.core)]; exact le_self_add
      · rw [ind_of rest]; exact le_add_self
  · rw [ind_of_not h]; exact zero_le

/-- Which conditional hazard is charged to survival. With the tag-only hazard, the
unsigned early and overflow probabilities are retained explicitly. -/
inductive Accounting where
  | tags
  | allFlags

def Accounting.seen (mode : Accounting) (b e : List GoodDigest) : CCore → Prop :=
  match mode with
  | .tags => HasTag covL (b ++ e)
  | .allFlags => Observed covL b e

def Accounting.residual (mode : Accounting) (b e : List GoodDigest) : CCore → Prop :=
  match mode with
  | .tags => EarlyException covL b e
  | .allFlags => fun _ => False

noncomputable def Accounting.flag (mode : Accounting) (b e : List GoodDigest) : CState → CState → Bool :=
  match mode with
  | .tags => tagFlag covL (b ++ e)
  | .allFlags => fullFlag covL b e

theorem blind_bill (mode : Accounting) (dec : BitVec 256 → Option GoodDigest) (A : Player)
    (g : Hash) (n l : ℕ) (b e : List GoodDigest) (length : l ≤ b.length) :
    expectedValue (runO (decPrm dec) (marked g A n) n l (initSt b e)) (fun p => coreWin (p.1.core,p.2)) ≤
      expectedValue (SpikeJ.play (eagerTree (decPrm dec) (mode.flag b e) g A l (initSt b e)) n) won +
      expectedValue (runO (decPrm dec) (marked g A n) n l (initSt b e)) (fun p => ind (mode.residual b e p.1.core)) := by
  apply blind_marks dec A g n l b e length (mode.seen b e)
  · cases mode <;> simp [Accounting.seen,Observed,HasTag,EarlyException,emptyCore]
  · intro s hs; cases mode
    · exact hs
    · exact .inl hs
  · cases mode
    · exact hq_detects_tag _ _ _
    · exact hq_detects_full _ _ _ _
  · intro m s p hp
    obtain ⟨ht,he⟩ := sign_logs _ m s p hp
    cases mode <;> simp only [Accounting.seen,Observed,HasTag,EarlyException,ht,he,imp_self]

end ShrincsGolfCandidate.J3

end E1J3Blind

section E1J3Bill

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open PkJ (FibTab dK decPrm prog penv SF cb)
open S2795.Security.Proj (Tape TS)
open S2795.Budgets (extend tableDraw tableSampler)
open S2769.Security (covL)
open scoped ENNReal

abbrev Bound := Plant → CtrTab → List GoodDigest → List GoodDigest → ℝ≥0∞
abbrev CheckEvent := Plant → CtrTab → List Check → Prop

structure Draws where
  fib : FibTab
  tp : Tape
  base : List GoodDigest
  early : List GoodDigest

noncomputable def tapes (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab) (N : ℕ) : ProbComp Draws := do
  let P := decPrm (dK w raw)
  let fib ← SF (dK w raw)
  let tp ← TS (cb (prog adv w))
  let b ← sampleList P.dist ShrincsGolf.LIFETIME
  let e ← sampleList P.dist N
  return ⟨fib,tp,b,e⟩

noncomputable abbrev mean (adv : Adversary Sizes69) (N : ℕ) (F : Plant → CtrTab → Draws → ℝ≥0∞) :=
  expectedValue ($ᵗ Plant) fun w => expectedValue ($ᵗ CtrTab) fun raw => expectedValue (tapes adv w raw N) (F w raw)

noncomputable abbrev runMarks (B : CheckEvent) (adv : Adversary Sizes69) (Q : ℕ) (w : Plant) (raw : CtrTab)
    (z : Draws) (g : Hash) :=
  runO (decPrm (dK w raw)) (marked g (realPlayer B adv w raw z.fib z.tp) Q) Q ShrincsGolf.LIFETIME (initSt z.base z.early)

/-- Count-preserving form of detGame_eq_blind, with independent tapes drawn before the answer table. -/
theorem blind_average (B : CheckEvent) (adv : Adversary Sizes69) (Q N : ℕ) (D : Finset Query) :
    (expectedValue (penv D adv) fun e => expectedValue (detGameO e.P
      (marked e.g (realPlayer B adv e.w e.raw e.fib e.tp) Q) Q ShrincsGolf.LIFETIME) coreWin) =
    mean adv N fun w raw z => expectedValue (tableDraw D) fun t =>
      expectedValue (runMarks B adv Q w raw z (extend D ∅ t)) (fun p => coreWin (p.1.core,p.2)) := by
  unfold penv mean
  simp only [expectedValue_bind,expectedValue_pure,PkJ.PEnv.P]
  congr 1; funext w; congr 1; funext raw
  have law (A : Adv Salt Message GoodDigest) := ev_congr_S (detGameO_eq_blind (decPrm (dK w raw)) A Q ShrincsGolf.LIFETIME N) coreWin
  rw [ev_swap (tapes adv w raw N) (tableDraw D)]
  congr 1; funext t
  unfold tapes
  simp only [expectedValue_bind,expectedValue_pure,law,runMarks]

theorem tape_lengths {adv : Adversary Sizes69} {w : Plant} {raw : CtrTab} {N : ℕ}
    {z : Draws} (hz : z ∈ support (tapes adv w raw N)) :
    z.base.length = ShrincsGolf.LIFETIME ∧ z.early.length = N := by
  unfold tapes at hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨_,_,_,_,b,hb,e,he,rfl⟩ := hz
  exact ⟨sampleList_length_of_mem _ _ b hb,sampleList_length_of_mem _ _ e he⟩

/-- Only supported tapes and table misses need rate certificates. -/
def Rates (mode : Accounting) (B : CheckEvent) (adv : Adversary Sizes69) (N : ℕ) (h : Bound) : Prop :=
  ∀ w raw z, z ∈ support (tapes adv w raw N) →
    TableRate w raw (B w raw) (h w raw z.base z.early) ∧
    ∀ r m s, Pr[fun p => mode.flag z.base z.early s p.2 = true | hqStep (decPrm (dK w raw)) r m s] ≤ h w raw z.base z.early

noncomputable def residualMean (mode : Accounting) (B : CheckEvent) (adv : Adversary Sizes69) (Q N : ℕ) (D : Finset Query) :=
  mean adv N fun w raw z => expectedValue (tableDraw D) fun t =>
    expectedValue (runMarks B adv Q w raw z (extend D ∅ t)) fun p => ind (mode.residual z.base z.early p.1.core)

/-- Real detached experiment: choose whether early exceptions are charged to the hq hazard or
carried as a separate probability. The cap-dependent hazard stays inside the tape expectation. -/
theorem det_survival_bill (mode : Accounting) (B : CheckEvent) (empty : ∀ w raw, ¬ B w raw [])
    (adv : Adversary Sizes69) (Q N : ℕ) (h : Bound) (rate : Rates mode B adv N h) :
    ∃ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) ∧
      Pr[fun x => B x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early)^Q) + residualMean mode B adv Q N D := by
  classical
  obtain ⟨D,hD,valid⟩ := exists_player_domain adv Q
  refine ⟨D,hD,(projection_marks B empty adv Q D hD).trans ?_⟩
  rw [blind_average B adv Q N D]
  unfold residualMean mean
  rw [← expectedValue_add]
  apply expectedValue_mono; intro w
  rw [← expectedValue_add]
  apply expectedValue_mono; intro raw
  rw [← expectedValue_add]
  apply expectedValue_mono_of_support; intro z hz
  let A := realPlayer B adv w raw z.fib z.tp
  let P := decPrm (dK w raw)
  let f := mode.flag z.base z.early
  let s : CState := initSt z.base z.early
  let h0 := h w raw z.base z.early
  have cmp (t : D → BitVec 256) := blind_bill mode (dK w raw) A (extend D ∅ t) Q ShrincsGolf.LIFETIME
    z.base z.early (tape_lengths hz).1.ge
  refine (expectedValue_mono (tableDraw D) cmp).trans ?_
  rw [expectedValue_add]
  apply add_le_add_left
  let := tableSampler D
  obtain ⟨hf,hi⟩ := valid w raw z.fib z.tp (checkFlag w raw (B w raw)) noPrice
  change expectedValue ($ᵗ (D → BitVec 256)) (fun t => expectedValue (SpikeJ.play
    (eagerTree P f (extend D ∅ t) A ShrincsGolf.LIFETIME s) Q) won) ≤ 1 - (1-h0)^Q
  rw [eager_lazy P f D (extend D ∅) (SpikeJ.Real.extend_in D) (fun u v q hq => by simp [extend,hq])
    A ∅ hf hi]
  obtain ⟨tab,hq⟩ := rate w raw z hz
  exact lazy_won_le P f h0 hq A (playerY_rate w raw z.fib z.tp _ _ tab _ 0 _) ShrincsGolf.LIFETIME Q s

/-- Pure survival bill for the full union under a joint per-step hazard certificate. -/
theorem real_det_survival (adv : Adversary Sizes69) (Q N : ℕ) (h : Bound)
    (rate : Rates .allFlags struckChecks adv N h) :
    Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early)^Q := by
  obtain ⟨D,_,bound⟩ := det_survival_bill .allFlags struckChecks struck_nil adv Q N h rate
  have zeroR : residualMean .allFlags struckChecks adv Q N D = 0 := by
    simp [residualMean,Accounting.residual,mean,ind,ev_const]
  rw [zeroR,add_zero] at bound; exact bound

/-- Retain the original early terms while using exactly Ycov for the digest part. -/
theorem real_tag_bill (B : CheckEvent) (empty : ∀ w raw, ¬ B w raw []) (adv : Adversary Sizes69)
    (Q N : ℕ) (h : Bound) (table : ∀ w raw z, z ∈ support (tapes adv w raw N) → TableRate w raw (B w raw) (h w raw z.base z.early))
    (digest : ∀ w raw z, z ∈ support (tapes adv w raw N) → Ycov (decPrm (dK w raw)) covL (z.base ++ z.early) ≤ h w raw z.base z.early) :
    ∃ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) ∧
      Pr[fun x => B x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        (mean adv N fun w raw z => 1 - (1 - h w raw z.base z.early)^Q) + residualMean .tags B adv Q N D :=
  det_survival_bill .tags B empty adv Q N h fun w raw z hz => ⟨table w raw z hz,
    fun r m s => (hq_hazard _ _ _ r m s).trans (digest w raw z hz)⟩

end ShrincsGolfCandidate.J3

end E1J3Bill
