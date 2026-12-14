import ShrincsGolfCandidate.Match.Tapered.MachineSearch

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

namespace Search
namespace Replay
open ShrincsGolfCandidate.Match (disc newp disc_prefix disc_nodup)
open S2769 (Tr St VT Half Ctx agree fillM nextM batchM dl addM merkleNodeOf)

abbrev Entry := (Node × Node) × Node

def seen : St → List Node
  | .tip vs => vs
  | .join es _ _ _ _ _ => es.map Prod.snd

def values (xs : List VT) := xs.map VT.val
def keys (ps : List (VT × VT)) := ps.map nodes

/-- Discovery below a record uses only child values already delivered. -/
theorem disc_extend {X Y X' Y' : List Node} {b m : ℕ}
    (hx : X <+: X') (hy : Y <+: Y') (xl : (m+1)/2 ≤ X.length)
    (yl : m/2 ≤ Y.length) : disc (agree b) X' Y' m = disc (agree b) X Y m := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [disc,disc,ih (by omega) (by omega),newp,newp]
    by_cases h : m%2=0
    · rw [if_pos h,if_pos h,List.getElem?_append_left (by omega),
        List.take_append_of_le_length (by omega)]
    · rw [if_neg h,if_neg h,List.getElem?_append_left (by omega),
        List.take_append_of_le_length (by omega)]

def newLeft (b : ℕ) (x : VT) (ys : List VT) :=
  (ys.filter fun y => agree b x.val y.val).map fun y => (x,y)
def newRight (b : ℕ) (xs : List VT) (y : VT) :=
  (xs.filter fun x => agree b x.val y.val).map fun x => (x,y)

theorem add_left (b : ℕ) (x : VT) (xs ys : List VT) (h : xs.length = ys.length) :
    disc (agree b) (values (xs++[x])) (values ys) ((xs++[x]).length+ys.length) =
    disc (agree b) (values xs) (values ys) (xs.length+ys.length) ++ keys (newLeft b x ys) := by
  rw [show (xs++[x]).length+ys.length = xs.length+ys.length+1 by simp;omega,disc]
  have he : values (xs++[x]) = values xs ++ [x.val] := by simp [values]
  rw [he,disc_extend (List.prefix_append _ _) List.prefix_rfl
    (X:=values xs) (Y:=values ys) (by simp [values];omega) (by simp [values];omega),
    newp,if_pos (by omega),List.getElem?_append_right (by simp [values];omega)]
  simp only [values,List.length_map,show (xs.length+ys.length)/2 = xs.length by omega,
    Nat.sub_self,List.getElem?_cons_zero,Option.toList_some,List.flatMap_singleton]
  rw [List.take_of_length_le (by simp;omega),List.filter_map]
  simp [keys,newLeft,List.map_map,nodes,Function.comp_def]

theorem add_right (b : ℕ) (y : VT) (xs ys : List VT) (h : xs.length = ys.length+1) :
    disc (agree b) (values xs) (values (ys++[y])) (xs.length+(ys++[y]).length) =
    disc (agree b) (values xs) (values ys) (xs.length+ys.length) ++ keys (newRight b xs y) := by
  rw [show xs.length+(ys++[y]).length = xs.length+ys.length+1 by simp [Nat.add_assoc],disc]
  have he : values (ys++[y]) = values ys ++ [y.val] := by simp [values]
  rw [he,disc_extend List.prefix_rfl (List.prefix_append _ _)
    (X:=values xs) (Y:=values ys) (by simp [values];omega) (by simp [values];omega),
    newp,if_neg (by omega),List.getElem?_append_right (by simp [values];omega)]
  simp only [values,List.length_map,show (xs.length+ys.length)/2 = ys.length by omega,
    Nat.sub_self,List.getElem?_cons_zero,Option.toList_some,List.flatMap_singleton]
  rw [List.take_of_length_le (by simp;omega),List.filter_map]
  simp [keys,newRight,List.map_map,nodes,Function.comp_def]

structure Ordered (b : ℕ) (es : List Entry) (xs ys : List VT) (q : List (VT × VT)) : Prop where
  balance : xs.length = ys.length ∨ xs.length = ys.length+1
  left : (values xs).Nodup
  right : (values ys).Nodup
  log : es.map Prod.fst ++ keys q =
    disc (agree b) (values xs) (values ys) (xs.length+ys.length)

theorem Ordered.unique {b : ℕ} {es : List Entry} {xs ys : List VT} {q}
    (h : Ordered b es xs ys q) : (es.map Prod.fst).Nodup := by
  apply (List.prefix_append _ (keys q)).nodup
  rw [h.log]
  exact disc_nodup _ _ _ h.left h.right _

theorem Ordered.first {b n : ℕ} {es : List Entry} {xs ys : List VT} {q}
    {X Y : List Node} (h : Ordered b es xs ys q) (len : es.length ≤ n)
    (hx : values xs <+: X) (hy : values ys <+: Y) :
    es.map Prod.fst <+: dl b n X Y := by
  have ll : xs.length ≤ X.length := by simpa [values] using hx.length_le
  have lr : ys.length ≤ Y.length := by simpa [values] using hy.length_le
  have bal := h.balance
  have hp := disc_prefix (agree b) X Y (s:=xs.length+ys.length)
    (s':=X.length+Y.length) (by omega)
  rw [disc_extend hx hy (by simp [values];omega) (by simp [values];omega),← h.log] at hp
  have hc := ((List.prefix_append _ _).trans hp).take n
  rw [List.take_of_length_le (by simpa using len)] at hc
  exact hc


theorem Ordered.start (b : ℕ) : Ordered b [] [] [] [] :=
  ⟨Or.inl rfl,List.nodup_nil,List.nodup_nil,rfl⟩

theorem Ordered.extendX {b : ℕ} {es : List Entry} {xs ys : List VT} {x : VT}
    (h : Ordered b es xs ys []) (he : xs.length = ys.length) (hn : x.val ∉ values xs) :
    Ordered b es (xs++[x]) ys (newLeft b x ys) := by
  refine ⟨Or.inr (by simp [he]),?_,h.right,?_⟩
  · rw [show values (xs++[x]) = values xs ++ [x.val] by simp [values]]
    exact List.nodup_append.mpr ⟨h.left,by simp,by
      intro a ha b hb e;rw [List.mem_singleton] at hb;exact hn ((e.trans hb) ▸ ha)⟩
  · have hl : es.map Prod.fst = disc (agree b) (values xs) (values ys)
        (xs.length+ys.length) := by simpa [keys] using h.log
    rw [add_left _ _ _ _ he,hl]

theorem Ordered.extendY {b : ℕ} {es : List Entry} {xs ys : List VT} {y : VT}
    (h : Ordered b es xs ys []) (he : xs.length = ys.length+1) (hn : y.val ∉ values ys) :
    Ordered b es xs (ys++[y]) (newRight b xs y) := by
  refine ⟨Or.inl (by simp [he]),h.left,?_,?_⟩
  · rw [show values (ys++[y]) = values ys ++ [y.val] by simp [values]]
    exact List.nodup_append.mpr ⟨h.right,by simp,by
      intro a ha b hb e;rw [List.mem_singleton] at hb;exact hn ((e.trans hb) ▸ ha)⟩
  · have hl : es.map Prod.fst = disc (agree b) (values xs) (values ys)
        (xs.length+ys.length) := by simpa [keys] using h.log
    rw [add_right _ _ _ _ he,hl]

theorem Ordered.pop {b : ℕ} {es : List Entry} {xs ys : List VT} {p : VT × VT} {q}
    (h : Ordered b es xs ys (p::q)) (v : Node) :
    Ordered b (es++[(nodes p,v)]) xs ys q :=
  ⟨h.balance,h.left,h.right,by rw [← h.log];simp [keys]⟩

end Replay
end Search

namespace Search
namespace Replay
open ShrincsGolfCandidate.Match (disc newp disc_prefix disc_nodup)
open S2769 (Tr St VT Half Ctx agree fillM nextM batchM dl addM merkleNodeOf)

/-- After a failed read there may be an extra examined value that
was never handed to the parent. Only a live child must match exactly. -/
structure Read (live : Bool) (xs : List VT) (s : St) : Prop where
  incl : values xs <+: seen s
  all : live = true → values xs = seen s

def Well : Tr → Bool → St → Prop
  | .tip n, _, .tip vs => vs.length ≤ n
  | .join b n l r, live, .join es u v xs ys q =>
      es.length ≤ n ∧ Ordered b es xs ys q ∧ Read live xs u ∧ Read live ys v ∧
      Well l live u ∧ Well r live v
  | _, _, _ => False

theorem Well.stop {tr : Tr} {s : St} {live : Bool} (h : Well tr live s) :
    Well tr false s := by
  induction tr generalizing s with
  | tip n =>
    cases s with
    | tip => exact h
    | join => simp [Well] at h
  | join b n l r il ir =>
    cases s with
    | tip => simp [Well] at h
    | join es u v xs ys q =>
      rw [Well] at h ⊢
      obtain ⟨hn,ho,hx,hy,hl,hr⟩ := h
      exact ⟨hn,ho,⟨hx.incl,by simp⟩,⟨hy.incl,by simp⟩,il hl,ir hr⟩

theorem empty_seen (tr : Tr) : seen (St.init tr) = [] := by cases tr <;> rfl

theorem well_init (tr : Tr) : Well tr true (St.init tr) := by
  induction tr with
  | tip n => exact Nat.zero_le _
  | join b n l r il ir =>
    rw [St.init,Well]
    exact ⟨Nat.zero_le _,Ordered.start _,⟨List.nil_prefix,fun _ => (empty_seen l).symm⟩,
      ⟨List.nil_prefix,fun _ => (empty_seen r).symm⟩,il,ir⟩

structure Cursor (b : ℕ) (l r : Tr) (es : List Entry) (live : Bool) (h : Half) : Prop where
  order : Ordered b es h.xs h.ys h.q
  x : Read live h.xs h.l
  y : Read live h.ys h.r
  left : Well l live h.l
  right : Well r live h.r

theorem Cursor.stop {b : ℕ} {l r : Tr} {es : List Entry} {h live}
    (hc : Cursor b l r es live h) : Cursor b l r es false h :=
  ⟨hc.order,⟨hc.x.incl,by simp⟩,⟨hc.y.incl,by simp⟩,hc.left.stop,hc.right.stop⟩

theorem cursor_init (b : ℕ) (l r : Tr) :
    Cursor b l r [] true ⟨St.init l,St.init r,[],[],[]⟩ :=
  ⟨Ordered.start b,⟨List.nil_prefix,fun _ => (empty_seen l).symm⟩,
    ⟨List.nil_prefix,fun _ => (empty_seen r).symm⟩,well_init _,well_init _⟩

def Progress (tr : Tr) (s : St) (out : Option VT × St) : Prop :=
  match out.1 with
  | none => Well tr false out.2 ∧ seen s <+: seen out.2
  | some x => Well tr true out.2 ∧ seen out.2 = seen s ++ [x.val] ∧ x.val ∉ seen s

def Advance (tr : Tr) (f : St → OracleComp HashSpec (Option VT × St)) :=
  ∀ s, Well tr true s → PathInv (Progress tr s) (f s)

theorem fill_order {b fuel : ℕ} {l r : Tr} {es : List Entry}
    {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (hl : Advance l nl) (hr : Advance r nr) (h : Half) (hc : Cursor b l r es true h) :
    PathInv (fun v => Cursor b l r es v.1 v.2) (fillM b nl nr fuel h) := by
  induction fuel generalizing h with
  | zero =>
    rw [fillM]
    change Cursor b l r es (!h.q.isEmpty) h
    cases (!h.q.isEmpty)
    · exact hc.stop
    · exact hc
  | succ fuel ih =>
    rw [fillM]
    by_cases hq : h.q = []
    · rw [if_neg (by simp [hq])]
      have ho := hc.order
      rw [hq] at ho
      by_cases he : h.xs.length = h.ys.length
      · rw [if_pos he]
        refine PathInv.bind (hl _ hc.left) ?_
        rintro ⟨_ | x,u⟩ hu
        · change Well l false u ∧ seen h.l <+: seen u at hu
          exact (show Cursor b l r es false {h with l := u} from
            ⟨hc.order,⟨hc.x.incl.trans hu.2,by simp⟩,hc.stop.y,hu.1,hc.stop.right⟩)
        · change Well l true u ∧ seen u = seen h.l ++ [x.val] ∧ x.val ∉ seen h.l at hu
          have hx : values (h.xs++[x]) = seen u := by
            rw [hu.2.1,← hc.x.all rfl];simp [values]
          apply ih
          exact ⟨ho.extendX he (by rw [hc.x.all rfl];exact hu.2.2),
            ⟨hx ▸ List.prefix_rfl,fun _ => hx⟩,hc.y,hu.1,hc.right⟩
      · rw [if_neg he]
        refine PathInv.bind (hr _ hc.right) ?_
        rintro ⟨_ | y,u⟩ hu
        · change Well r false u ∧ seen h.r <+: seen u at hu
          exact (show Cursor b l r es false {h with r := u} from
            ⟨hc.order,hc.stop.x,⟨hc.y.incl.trans hu.2,by simp⟩,hc.stop.left,hu.1⟩)
        · change Well r true u ∧ seen u = seen h.r ++ [y.val] ∧ y.val ∉ seen h.r at hu
          have hy : values (h.ys++[y]) = seen u := by
            rw [hu.2.1,← hc.y.all rfl];simp [values]
          apply ih
          exact ⟨ho.extendY (ho.balance.resolve_left he) (by rw [hc.y.all rfl];exact hu.2.2),
            hc.x,⟨hy ▸ List.prefix_rfl,fun _ => hy⟩,hc.left,hu.1⟩
    · rw [if_pos (by simp [hq])]
      exact hc


theorem after_call {tr : Tr} {s u : St} {x : VT}
    (hu : Well tr true u) (he : seen u = seen s ++ [x.val]) :
    Progress tr s ((if (seen s).contains x.val then none else some x),u) := by
  by_cases hx : x.val ∈ seen s
  · rw [if_pos (by simpa using hx)]
    exact And.intro hu.stop (show seen s <+: seen u by rw [he];exact List.prefix_append _ _)
  · rw [if_neg (by simpa using hx)]
    exact And.intro hu (And.intro he hx)

theorem exhausted {tr : Tr} {s : St} (h : Well tr true s) :
    Progress tr s (none,s) := And.intro h.stop List.prefix_rfl

theorem stalled {b n : ℕ} {l r : Tr} {es : List Entry}
    {u v : St} {xs ys : List VT} {q live} {h : Half} (hn : es.length ≤ n)
    (hc : Cursor b l r es live h) :
    Progress (.join b n l r) (.join es u v xs ys q)
      (none,.join es h.l h.r h.xs h.ys h.q) := by
  have hs := hc.stop
  exact And.intro (show Well (.join b n l r) false (.join es h.l h.r h.xs h.ys h.q) by
    rw [Well];exact ⟨hn,hs.order,hs.x,hs.y,hs.left,hs.right⟩)
    (show es.map Prod.snd <+: es.map Prod.snd from List.prefix_rfl)

theorem advance (c : Ctx) (tr : Tr) (k i : ℕ) : Advance tr (nextM c tr k i) := by
  induction tr generalizing k i with
  | tip n =>
    intro s hs
    cases s with
    | join => simp [Well] at hs
    | tip vs =>
      rw [nextM]
      by_cases hn : vs.length < n
      · rw [if_pos hn]
        refine PathInv.bind (Out.all _) ?_
        intro a _
        refine after_call (tr:=.tip n) (s:=.tip vs) (u:=.tip (vs++[merkleNodeOf a]))
          (x:=.low (merkleNodeOf a) vs.length) ?_ rfl
        rw [Well];simpa using hn
      · rw [if_neg hn];exact exhausted hs
  | join b n l r il ir =>
    intro s hs
    cases s with
    | tip => simp [Well] at hs
    | join es u v xs ys q =>
      rw [nextM]
      by_cases hn : es.length < n
      · rw [if_pos hn]
        rw [Well] at hs
        obtain ⟨len,ho,hx,hy,hl,hr⟩ := hs
        have hc : Cursor b l r es true ⟨u,v,xs,ys,q⟩ := ⟨ho,hx,hy,hl,hr⟩
        refine PathInv.bind (fill_order (il _ _) (ir _ _) _ hc) ?_
        rintro ⟨flag,h⟩ hh
        cases flag with
        | false => exact stalled len hh
        | true =>
          cases h with
          | mk u' v' xs' ys' q' =>
            cases q' with
            | nil => exact stalled len hh
            | cons p ps =>
              refine PathInv.bind (Out.all _) ?_
              intro a _
              let y := merkleNodeOf a
              refine after_call (tr:=.join b n l r) (s:=.join es u v xs ys q)
                (u:=.join (es++[(nodes p,y)]) u' v' xs' ys' ps) (x:=.up y p.1 p.2) ?_ ?_
              · rw [Well]
                exact ⟨by simpa using hn,hh.order.pop y,hh.x,hh.y,hh.left,hh.right⟩
              · simp [seen,VT.val]
      · rw [if_neg hn];exact exhausted hs


theorem from_empty (c : Ctx) (l r : Tr) (b k : ℕ) :
    PathInv (fun v => Cursor b l r [] v.1 v.2)
      (fillM b (nextM c l k 0) (nextM c r k 1) (l.cap+r.cap)
        ⟨St.init l,St.init r,[],[],[]⟩) :=
  fill_order (advance c l k 0) (advance c r k 1) _ (cursor_init b l r)

theorem lazy_order (xs : List Leaf) :
    PathInv (fun v => Cursor 19 (subTree 0) (subTree 1) [] v.1 v.2) (lazyTop xs) := by
  unfold lazyTop
  generalize subTree 0 = l
  generalize subTree 1 = r
  exact from_empty (ctx xs) l r 19 8

end Replay
end Search

namespace Search
namespace Replay
open ShrincsGolfCandidate.Match (disc newp disc_prefix disc_nodup)
open S2769 (Tr St VT Half Ctx agree fillM nextM batchM dl addM merkleNodeOf)

theorem extend_mem (c : Ctx) (k i : ℕ) (ps : List (Node × Node)) (es : List Entry) :
    PathInv (fun m => es <+: m) (addM c k i ps es) := by
  induction ps generalizing es with
  | nil => rw [addM];exact (show es <+: es from List.prefix_rfl)
  | cons p ps ih =>
    rw [addM]
    split
    · exact ih es
    · refine PathInv.bind (Out.all _) ?_
      intro a _
      exact (ih _).mono fun m hm => (List.prefix_append _ _).trans hm

theorem lookup_of_unique {es : List Entry} {p : Node × Node} {y : Node}
    (hn : (es.map Prod.fst).Nodup) (hm : (p,y) ∈ es) : es.lookup p = some y := by
  induction es with
  | nil => simp at hm
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with he|he
    · subst e;simp
    · have hp : p ≠ e.1 := by
        intro eq
        exact hn.1 (List.mem_map.mpr ⟨(p,y),he,eq⟩)
      rcases e with ⟨q,z⟩
      change p ≠ q at hp
      rw [List.lookup_cons,show (p == q) = false by simp [hp]]
      exact ih hn.2 he

def lookupVal (m : List Entry) (p : Node × Node) := (m.lookup p).getD 0

theorem replay_values {es m : List Entry} {F : List (Node × Node)}
    (hn : (es.map Prod.fst).Nodup) (hp : es.map Prod.fst <+: F) (hm : es <+: m) :
    es.map Prod.snd <+: F.map (lookupVal m) := by
  obtain ⟨tail,rfl⟩ := hm
  have he : (es.map Prod.fst).map (lookupVal (es++tail)) = es.map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨p,y⟩ h
    change ((es++tail).lookup p).getD 0 = y
    rw [List.lookup_append,lookup_of_unique hn h];rfl
  rw [← he]
  exact hp.map _

theorem for_length {α β : Type} (f : α → OracleComp HashSpec β) (xs : List α) :
    PathInv (fun ys => ys.length = xs.length) (S2769.forL f xs) := by
  induction xs with
  | nil => rw [S2769.forL];exact (show (0:ℕ) = 0 from rfl)
  | cons x xs ih =>
    rw [S2769.forL]
    refine PathInv.bind (Out.all _) ?_
    intro y _
    refine PathInv.bind ih ?_
    intro ys hl
    exact (show (y::ys).length = (x::xs).length by simp [hl])

structure Completed (tr : Tr) (s : St) (out : List Node × List VT) : Prop where
  pre : seen s <+: out.1
  cap : out.1.length ≤ tr.cap

theorem replay_order {b n : ℕ} {l r : Tr} {u v : St} {es : List Entry}
    {xs ys : List VT} {q : List (VT × VT)} {live : Bool}
    {L R : List Node × List VT}
    (h : Well (.join b n l r) live (.join es u v xs ys q))
    (hl : Completed l u L) (hr : Completed r v R) :
    (es.map Prod.fst).Nodup ∧ es.map Prod.fst <+: dl b n L.1 R.1 := by
  rw [Well] at h
  obtain ⟨hc,ho,hx,hy,_,_⟩ := h
  exact ⟨ho.unique,ho.first hc (hx.incl.trans hl.pre) (hy.incl.trans hr.pre)⟩

theorem complete (c : Ctx) (tr : Tr) (k i : ℕ) (s : St) {live : Bool}
    (h : Well tr live s) : PathInv (Completed tr s) (batchM c tr k i s) := by
  induction tr generalizing k i s with
  | tip n =>
    cases s with
    | join => simp [Well] at h
    | tip vs =>
      rw [Well] at h
      rw [batchM]
      refine PathInv.bind (for_length _ _) ?_
      intro ys hl
      simp only [List.length_drop,List.length_range] at hl
      refine (show Completed (.tip n) (.tip vs) _ from ⟨List.prefix_append vs ys,?_⟩)
      simp only [Tr.cap,List.length_append];omega
  | join b n l r il ir =>
    cases s with
    | tip => simp [Well] at h
    | join es u v xs ys q =>
      have hw := h
      rw [Well] at hw
      rw [batchM]
      obtain ⟨_,_,_,_,hu,hv⟩ := hw
      refine PathInv.bind (il _ _ _ hu) ?_
      intro L hl
      refine PathInv.bind (ir _ _ _ hv) ?_
      intro R hr
      obtain ⟨hn,hp⟩ := replay_order h hl hr
      refine PathInv.bind (extend_mem _ _ _ _ _) ?_
      intro m hm
      refine (show Completed (.join b n l r) (.join es u v xs ys q) _ from
        ⟨replay_values hn hp hm,?_⟩)
      simp [dl,Tr.cap]

end Replay
end Search

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-! Lookup order, prefix reuse, and list traversal bounds. -/
namespace Search
namespace Replay
open ShrincsGolfCandidate.Match (disc newp disc_prefix disc_nodup)
open S2769 (Tr St VT Half Ctx agree fillM nextM batchM dl addM merkleNodeOf)

/-- All the lookup keys of a non-root batch pass, including repeated pairs. -/
def probes (b n : ℕ) (L R : List Node × List VT) :=
  dl b n L.1 R.1 ++ keys ((S2769.pairs b L.2 R.2).take n)

theorem probes_length (b n : ℕ) (L R : List Node × List VT) :
    (probes b n L R).length ≤ 2*n := by
  simp only [probes,keys,dl,List.length_append,List.length_map,List.length_take]
  omega

theorem probes_match {b n : ℕ} {L R : List Node × List VT} {p : Node × Node}
    (hp : p ∈ probes b n L R) : agree b p.1 p.2 = true := by
  rcases List.mem_append.mp hp with h|h
  · exact (ShrincsGolfCandidate.Match.mem_disc _ _ _ _ _ (List.mem_of_mem_take h)).1
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have ht := List.mem_of_mem_take hq
    unfold S2769.pairs at ht
    obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact (List.mem_filter.mp hy).2

theorem probes_prefix {b n : ℕ} {l r : Tr} {u v : St} {es : List Entry}
    {xs ys : List VT} {q : List (VT × VT)} {live : Bool}
    {L R : List Node × List VT}
    (h : Well (.join b n l r) live (.join es u v xs ys q))
    (hl : Completed l u L) (hr : Completed r v R) :
    es.map Prod.fst <+: probes b n L R :=
  (replay_order h hl hr).2.trans (List.prefix_append _ _)

/-- j counts previous batch lookups. The first L positions reproduce the
distinct pairs already examined by lazy search, in their original order. -/
structure Probe (L j : ℕ) (m : List Entry) (todo : List (Node × Node)) : Prop where
  unique : (m.map Prod.fst).Nodup
  length : m.length ≤ max L j
  early : j < L → m.length = L ∧ (m.map Prod.fst).drop j <+: todo

theorem probe_start {m : List Entry} {ps : List (Node × Node)}
    (hn : (m.map Prod.fst).Nodup) (hp : m.map Prod.fst <+: ps) :
    Probe m.length 0 m ps :=
  ⟨hn,by omega,fun _ => ⟨rfl,by simpa using hp⟩⟩

theorem Probe.head {L j : ℕ} {m : List Entry} {p : Node × Node} {ps}
    (h : Probe L j m (p::ps)) (he : j < L) : (m.map Prod.fst)[j]? = some p := by
  obtain ⟨hl,tail,eq⟩ := h.early he
  have hi : j < (m.map Prod.fst).length := by simpa [hl] using he
  have ha := congrArg (fun z => z[0]?) eq
  rw [List.getElem?_append_left (by rw [List.length_drop];omega),List.getElem?_drop,
    Nat.add_zero] at ha
  exact ha

theorem Probe.hit {L j : ℕ} {m : List Entry} {p : Node × Node} {ps}
    (h : Probe L j m (p::ps)) : Probe L (j+1) m ps := by
  refine ⟨h.unique,h.length.trans (by omega),?_⟩
  intro he
  obtain ⟨hl,tail,eq⟩ := h.early (by omega)
  refine ⟨hl,tail,?_⟩
  have ha := congrArg (List.drop 1) eq
  rw [List.drop_append_of_le_length (by simp only [List.length_drop,List.length_map];omega),
    List.drop_drop] at ha
  exact ha

theorem Probe.miss {L j : ℕ} {m : List Entry} {p : Node × Node} {ps}
    (h : Probe L j m (p::ps)) (hn : p ∉ m.map Prod.fst) (v : Node) :
    Probe L (j+1) (m++[(p,v)]) ps := by
  have he : L ≤ j := by
    by_contra! hj
    exact hn (List.mem_of_getElem? (h.head hj))
  refine ⟨?_,?_,by intro hj;omega⟩
  · rw [List.map_append,List.map_singleton]
    exact List.nodup_append.mpr ⟨h.unique,by simp,by
      intro x hx y hy e;rw [List.mem_singleton] at hy;exact hn ((show x = p from e.trans hy) ▸ hx)⟩
  · have := h.length
    simp only [List.length_append,List.length_singleton]
    omega

def visits (p : Node × Node) : List (Node × Node) → ℕ
  | [] => 0
  | x::xs => if x = p then 1 else 1 + visits p xs

theorem visits_length (p : Node × Node) (ps : List (Node × Node)) :
    visits p ps ≤ ps.length := by
  induction ps with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [visits,List.length_cons]
    split <;> omega

theorem visits_hit (p : Node × Node) (ps qs : List (Node × Node)) :
    visits p (ps++p::qs) ≤ ps.length+1 := by
  induction ps with
  | nil => simp [visits]
  | cons x xs ih =>
    rw [List.cons_append,visits,List.length_cons]
    split <;> omega

theorem Probe.bound {L j : ℕ} {m : List Entry} {p : Node × Node} {ps}
    (h : Probe L j m (p::ps)) :
    visits p (m.map Prod.fst).reverse ≤ Budget.localLimit L j := by
  unfold Budget.localLimit
  by_cases he : j < L
  · rw [if_pos he]
    obtain ⟨hl,_⟩ := h.early he
    have ht : (m.map Prod.fst).length = L := by simp [hl]
    have hr := List.take_append_drop j (m.map Prod.fst)
    have hd : (m.map Prod.fst).drop j = p::(m.map Prod.fst).drop (j+1) :=
      by rw [List.drop_eq_getElem?_toList_append,h.head he];rfl
    rw [hd] at hr
    rw [← hr,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (visits_hit _ _ _).trans ?_
    simp only [List.length_reverse,List.length_drop,ht]
    omega
  · rw [if_neg he]
    refine (visits_length _ _).trans ?_
    rw [List.length_reverse,List.length_map]
    have := h.length
    omega

theorem add_skip (c : Ctx) (k i : ℕ) (m : List Entry) (ps : List (Node × Node))
    (hn : (m.map Prod.fst).Nodup) :
    addM c k i (m.map Prod.fst ++ ps) m = addM c k i ps m := by
  have aux (qs : List Entry) (hs : qs ⊆ m) :
      addM c k i (qs.map Prod.fst ++ ps) m = addM c k i ps m := by
    induction qs with
    | nil => rfl
    | cons e qs ih =>
      rcases e with ⟨p,y⟩
      have eq := lookup_of_unique hn (hs (List.mem_cons_self ..))
      rw [List.map_cons,List.cons_append,addM,if_pos (by rw [eq];rfl)]
      exact ih (fun _ hx => hs (List.mem_cons_of_mem _ hx))
  exact aux m (fun _ h => h)


theorem Probe.finish {L j : ℕ} {m : List Entry} {ps : List (Node × Node)}
    (h : Probe L j m ps) (c : Ctx) (k i : ℕ) :
    PathInv (fun u => Probe L (j+ps.length) u []) (addM c k i ps m) := by
  induction ps generalizing j m with
  | nil => rw [addM];exact h
  | cons p ps ih =>
    rw [addM,List.length_cons,show j+(ps.length+1) = j+1+ps.length by omega]
    split
    · exact ih h.hit
    · rename_i hx
      have hn : p ∉ m.map Prod.fst := by
        intro he
        obtain ⟨⟨q,v⟩,hq,eq⟩ := List.mem_map.mp he
        change q = p at eq
        subst q
        rw [lookup_of_unique h.unique hq] at hx
        exact hx rfl
      refine PathInv.bind (Out.all _) ?_
      intro a _
      exact ih (h.miss hn (merkleNodeOf a))

theorem replay_budget {b n : ℕ} {l r : Tr} {u v : St} {es : List Entry}
    {xs ys : List VT} {q : List (VT × VT)} {live : Bool}
    {L R : List Node × List VT} (h : Well (.join b n l r) live (.join es u v xs ys q))
    (hl : Completed l u L) (hr : Completed r v R) (c : Ctx) (k i : ℕ) :
    PathInv (fun m => (m.map Prod.fst).Nodup ∧ m.length ≤ 2*n)
      (addM c k i (probes b n L R) es) := by
  have hp := probe_start (replay_order h hl hr).1 (probes_prefix h hl hr)
  have he := probes_length b n L R
  have hn := (probes_prefix h hl hr).length_le
  rw [List.length_map] at hn
  refine (hp.finish c k i).mono ?_
  intro m hm
  exact ⟨hm.unique,hm.length.trans (by omega)⟩


theorem visits_filter (p : Node × Node) (g : Node × Node → Bool) (hg : g p = true)
    (ps : List (Node × Node)) : visits p (ps.filter g) ≤ visits p ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q qs ih =>
    by_cases h : q = p
    · subst q;simp [hg,visits]
    · rw [visits,if_neg h,List.filter_cons]
      split
      · rw [visits,if_neg h];omega
      · omega

theorem Probe.charged {L j : ℕ} {m : List Entry} {p : Node × Node} {ps}
    (h : Probe L j m (p::ps)) (g : Node × Node → Bool) (hg : g p = true) :
    Budget.pairsSpent L j + visits p ((m.map Prod.fst).reverse.filter g) ≤
      Budget.pairsSpent L (j+1) := by
  rw [Budget.pairs_next]
  exact Nat.add_le_add_left ((visits_filter p g hg _).trans h.bound) _

end Replay
end Search

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
