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

namespace ShrincsGolfCandidate.Match.Tapered.Native
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 24000
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KeyRoot
open Routing Limbs Contest RingWalk FtsVerify Levels CarryWord Chains PathChains PathVerify

/-- 2 instructions, 2 ordinary cycles. -/
def vStepCode : List (BitVec 32) := [
  0x002e9e93#32, 0x01d78eb3#32]

shrincs_block vStepRun := symRun {noAlias := true} vStepCode 0x2ca0#64 2

theorem vStep_at : CodeAt keygenImage 0x2ca0#64 vStepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vLoadCode : List (BitVec 32) := [
  0x000eee83#32]

shrincs_block vLoadRun := symRun {noAlias := true} vLoadCode 0x2ca8#64 1

theorem vLoad_at : CodeAt keygenImage 0x2ca8#64 vLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vDoneCode : List (BitVec 32) := [
  0x040e8263#32]

shrincs_block vDoneRun := symRun {noAlias := true} vDoneCode 0x2cac#64 1

theorem vDone_at : CodeAt keygenImage 0x2cac#64 vDoneCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vLoCode : List (BitVec 32) := [
  0xffcee8e3#32]

shrincs_block vLoRun := symRun {noAlias := true} vLoCode 0x2cb0#64 1

theorem vLo_at : CodeAt keygenImage 0x2cb0#64 vLoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vHiCode : List (BitVec 32) := [
  0xfe6ef6e3#32]

shrincs_block vHiRun := symRun {noAlias := true} vHiCode 0x2cb4#64 1

theorem vHi_at : CodeAt keygenImage 0x2cb4#64 vHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def vCmpCode : List (BitVec 32) := [
  0x003e9f13#32, 0x005e9f93#32, 0x41ef8f33#32, 0x01e38f33#32, 0x008f3f83#32,
  0x000f3f03#32, 0x00bfcfb3#32, 0x00af4f33#32, 0x01ff6f33#32, 0xfc0f12e3#32]

shrincs_block vCmpRun := symRun {noAlias := true} vCmpCode 0x2cb8#64 10

theorem vCmp_at : CodeAt keygenImage 0x2cb8#64 vCmpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def vFlagCode : List (BitVec 32) := [
  0x01d282b3#32, 0x00100513#32]

shrincs_block vFlagRun := symRun {noAlias := true} vFlagCode 0x2ce0#64 2

theorem vFlag_at : CodeAt keygenImage 0x2ce0#64 vFlagCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vFirstCode : List (BitVec 32) := [
  0x00a28023#32]

shrincs_block vFirstRun := symRun {noAlias := true} vFirstCode 0x2ce8#64 1

theorem vFirst_at : CodeAt keygenImage 0x2ce8#64 vFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vSecondCode : List (BitVec 32) := [
  0x00a80023#32]

shrincs_block vSecondRun := symRun {noAlias := true} vSecondCode 0x2cec#64 1

theorem vSecond_at : CodeAt keygenImage 0x2cec#64 vSecondCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
open Init (word)

/-- A packed list of globally numbered records with zero as the sentinel. -/
def headId (is : List ℕ) := is.headD 0
def Links (s : MachineState) (b : ℕ) : List ℕ → Prop
  | [] => True
  | i::is => 0 < i ∧ i < 160000 ∧
    s.getWord32 (ptr32 b i) = BitVec.ofNat 32 (headId is) ∧ Links s b is

theorem head_bounded {s : MachineState} {b : ℕ} {is : List ℕ} (h : Links s b is) :
    headId is < 160000 := by
  cases is with
  | nil => exact (by decide : 0 < 160000)
  | cons i is => rw [Links] at h;exact h.2.1

theorem zero_head {s : MachineState} {b : ℕ} {is : List ℕ} (h : Links s b is) :
    headId is = 0 ↔ is = [] := by
  cases is with
  | nil => simp [headId]
  | cons i is =>
    rw [Links] at h
    change i = 0 ↔ _
    simp [h.1.ne']

theorem lwu_step {img : Image} {s : MachineState} {r d : Reg} {a : Word}
    (hf : fetch img s = some (.base (.LWU d r 0))) (ha : s.getReg r = a)
    (hv : accessValid a 4 = true) :
    Steps img s 1 1 ((s.setReg d ((s.getWord32 a).zeroExtend 64)).setPC (s.pc+4#64)) := by
  have he : ordinaryStep s (.base (.LWU d r 0)) =
      some ((s.setReg d ((s.getWord32 a).zeroExtend 64)).setPC (s.pc+4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ha,
      show signExtend12 0 = (0:Word) by rfl,add_zero,hv]
    rfl
  exact Steps.step hf he (Steps.refl _)

theorem link_word {s : MachineState} {b i : ℕ} {is : List ℕ} (h : Links s b (i::is)) :
    (s.getWord32 (ptr32 b i)).zeroExtend 64 = word (headId is) := by
  rw [Links] at h
  have hi := head_bounded h.2.2.2
  rw [h.2.2.1,BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
  omega

theorem index_shift (b i : ℕ) :
    word b + (word i <<< 2) = ptr32 b i := by
  simp only [word,ptr32,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem val_index (i : ℕ) :
    valBase + ((word i <<< 5) - (word i <<< 3)) = valPtr i := by
  unfold valPtr cell
  congr 1
  simp only [word,BitVec.toNat_eq,BitVec.toNat_sub,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem index_lt {i j : ℕ} (hi : i ≤ 160000) (hj : j ≤ 160000) :
    BitVec.ult (word i) (word j) = true ↔ i < j := by
  rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

namespace Seen

theorem roomNext : room32 6641064 160000 := by unfold room32;decide

structure Params where
  lo : ℕ
  hi : ℕ
  x : Word
  y : Word

structure Env (s : MachineState) (a : Params) : Prop where
  lo : s.getReg .x28 = word a.lo
  hi : s.getReg .x6 = word a.hi
  base : s.getReg .x7 = valBase
  next : s.getReg .x15 = word 6641064
  x : s.getReg .x10 = a.x
  y : s.getReg .x11 = a.y
  bounds : a.lo ≤ a.hi ∧ a.hi ≤ 160000

def temp : List Reg := [.x29,.x30,.x31]
structure Same (s u : MachineState) : Prop where
  regs : RegsPreserved temp s u
  mem : ∀ p, u.getMem p = s.getMem p

theorem Same.refl (s : MachineState) : Same s s :=
  ⟨RegsPreserved.refl _ _,fun _ => rfl⟩

theorem Same.trans {s u v : MachineState} (h : Same s u) (g : Same u v) : Same s v :=
  ⟨h.regs.trans g.regs (fun _ e => e) (fun _ e => e),fun p => (g.mem p).trans (h.mem p)⟩

theorem Env.move {s u : MachineState} {a : Params} (h : Env s a) (g : Same s u) : Env u a :=
  ⟨(g.regs _ (by decide)).trans h.lo,(g.regs _ (by decide)).trans h.hi,
    (g.regs _ (by decide)).trans h.base,(g.regs _ (by decide)).trans h.next,
    (g.regs _ (by decide)).trans h.x,(g.regs _ (by decide)).trans h.y,h.bounds⟩

theorem Same.links {s u : MachineState} {b : ℕ} {is : List ℕ}
    (h : Same s u) (g : Links s b is) : Links u b is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    rw [Links] at g ⊢
    exact ⟨g.1,g.2.1,by rw [MachineState.getWord32,h.mem];exact g.2.2.1,ih g.2.2.2⟩


def loopPC (is : List ℕ) : Word := if is = [] then 0x2cf0 else 0x2cb0

theorem follow {s : MachineState} {a : Params} {i : ℕ} {is : List ℕ} (h : Env s a)
    (hp : s.pc = 0x2ca0) (hj : s.getReg .x29 = word i) (hl : Links s 6641064 (i::is)) :
    ∃ u, Steps keygenImage s 4 4 u ∧ Same s u ∧ u.pc = loopPC is ∧
      u.getReg .x29 = word (headId is) := by
  let v := vStepRun.res.toState s
  have st : Steps keygenImage s 2 2 v := symRun_sound vStepRun vStep_at s hp (by trivial)
  have hs : Same s v := ⟨SymState.regsPreserved (st:=vStepRun.res.st) rfl _ _,fun _ => rfl⟩
  have hx : v.getReg .x29 = ptr32 6641064 i := by
    simp only [v,Result.toState,SymState.toState_getReg,vStepRun.res,RegFile.get,
      E.eval,BinOp.eval,hj,h.next]
    exact index_shift _ _
  have hf : fetch keygenImage v = some (.base (.LWU .x29 .x29 0)) :=
    CodeAt.fetch_at vLoad_at 0 0x000eee83#32 rfl v rfl
  have hw := link_word (hs.links hl)
  rw [Links] at hl
  let w := (v.setReg .x29 (word (headId is))).setPC 0x2cac
  have sv : Steps keygenImage v 1 1 w := by
    have ht := lwu_step hf hx (ptr32_valid roomNext hl.2.1)
    rw [hw] at ht
    exact ht
  have hv : Same v w := by
    refine ⟨?_,fun _ => rfl⟩
    intro r hr
    cases r <;> simp [temp] at hr <;> rfl
  have sw := symRun_sound vDoneRun vDone_at w rfl (by trivial)
  have hw' : Same w (vDoneRun.res.toState w) :=
    ⟨SymState.regsPreserved (st:=vDoneRun.res.st) rfl _ _,fun _ => rfl⟩
  refine ⟨_,st.trans (sv.trans sw),hs.trans (hv.trans hw'),?_,rfl⟩
  have he : w.getReg .x29 = 0#64 ↔ is = [] := by
    have hn := head_bounded hl.2.2.2
    rw [show w.getReg .x29 = word (headId is) from rfl,← zero_head hl.2.2.2,word,
      BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  simp only [Result.toState,SymState.toState_pc,vDoneRun.res,E.eval,CmpOp.eval,
    beq_iff_eq,he,loopPC]
  rfl

def equalAt (s : MachineState) (a : Params) (i : ℕ) :=
  decide (s.getMem (valPtr i) = a.x ∧ s.getMem (valPtr i+8#64) = a.y)

theorem compare {s : MachineState} {a : Params} {i : ℕ}
    (h : Env s a) (hp : s.pc = 0x2cb8) (hj : s.getReg .x29 = word i) (hi : i < 160000) :
    Steps keygenImage s 10 10 (vCmpRun.res.toState s) ∧ Same s (vCmpRun.res.toState s) ∧
    (vCmpRun.res.toState s).pc = (if equalAt s a i then 0x2ce0 else 0x2ca0) ∧
    (vCmpRun.res.toState s).getReg .x29 = word i := by
  have he : s.getReg .x7 + ((s.getReg .x29 <<< ((5#64).toNat % 64)) -
      (s.getReg .x29 <<< ((3#64).toNat % 64))) = valPtr i := by
    rw [h.base,hj];exact val_index i
  have ho : vCmpRun.res.obligs s := by
    simp only [Result.obligs,vCmpRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,he,show 0#64 = (0:Word) by rfl,add_zero]
    exact valid_pair hi
  refine ⟨symRun_sound vCmpRun vCmp_at _ hp ho,
    ⟨SymState.regsPreserved (st:=vCmpRun.res.st) rfl _ _,fun _ => rfl⟩,?_,hj⟩
  simp only [Result.toState,SymState.toState_pc,vCmpRun.res,E.eval,BinOp.eval,CmpOp.eval,
    he,h.x,h.y,bne_iff_ne,ne_eq,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,
    equalAt,decide_eq_true_eq]
  split <;> rename_i hh
  · rfl
  · rw [if_pos (not_not.mp hh)];rfl

end Seen
end Search

namespace Search
open Init (word)
namespace Seen

def localId (a : Params) (i : ℕ) : Bool := decide (a.lo ≤ i ∧ i < a.hi)
def twin (s : MachineState) (a : Params) (i : ℕ) := localId a i && equalAt s a i

def fee (a : Params) (i : ℕ) :=
  if i < a.lo then 5 else if i < a.hi then 16 else 6

def resultPC (s : MachineState) (a : Params) (i : ℕ) : Word :=
  if twin s a i then 0x2ce0 else 0x2ca0

theorem Same.twin_eq {s u : MachineState} {a : Params} (h : Same s u) : twin u a = twin s a := by
  funext i
  rw [twin,twin,equalAt,equalAt,h.mem,h.mem]

def lowTest (s : MachineState) := vLoRun.res.toState s
def highTest (s : MachineState) := vHiRun.res.toState (lowTest s)

theorem visit {s : MachineState} {a : Params} {i : ℕ} (h : Env s a)
    (hp : s.pc = 0x2cb0) (hj : s.getReg .x29 = word i) (hi : i < 160000) :
    ∃ u k, Steps keygenImage s k k u ∧ k+4 = fee a i ∧ Same s u ∧
      u.pc = resultPC s a i ∧ u.getReg .x29 = word i := by
  have hl := index_lt hi.le (h.bounds.1.trans h.bounds.2)
  have hh := index_lt hi.le h.bounds.2
  have st := symRun_sound vLoRun vLo_at s hp (by trivial)
  have ls : Same s (lowTest s) :=
    ⟨SymState.regsPreserved (st:=vLoRun.res.st) rfl _ _,fun _ => rfl⟩
  have pc : (lowTest s).pc = if i < a.lo then 0x2ca0 else 0x2cb4 := by
    simp only [lowTest,Result.toState,SymState.toState_pc,vLoRun.res,E.eval,
      CmpOp.eval,h.lo,hj,hl]
    rfl
  by_cases lt : i < a.lo
  · refine ⟨_,_,st,by rw [fee,if_pos lt];rfl,ls,?_,hj⟩
    rw [if_pos lt] at pc
    rw [resultPC,if_neg (by simp [twin,localId,lt])]
    exact pc
  rw [if_neg lt] at pc
  have su := symRun_sound vHiRun vHi_at _ pc (by trivial)
  have hs : Same s (highTest s) := ls.trans
    ⟨SymState.regsPreserved (st:=vHiRun.res.st) rfl _ _,fun _ => rfl⟩
  have ph : (highTest s).pc = if i < a.hi then 0x2cb8 else 0x2ca0 := by
    have hj' : (lowTest s).getReg .x29 = word i := hj
    have he : (lowTest s).getReg .x6 = word a.hi := h.hi
    simp only [highTest,Result.toState,SymState.toState_pc,vHiRun.res,E.eval,
      CmpOp.eval,he,hj',Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hh]
    by_cases e : i < a.hi
    · rw [if_neg (not_not.mpr e),if_pos e];rfl
    · rw [if_pos e,if_neg e];rfl
  by_cases he : i < a.hi
  · rw [if_pos he] at ph
    obtain ⟨sv,hv,hvpc,hvj⟩ := compare (h.move hs) ph hj hi
    refine ⟨_,_,st.trans (su.trans sv),by rw [fee,if_neg lt,if_pos he];rfl,
      hs.trans hv,?_,hvj⟩
    have hloc : localId a i = true := decide_eq_true ⟨not_lt.mp lt,he⟩
    rw [resultPC,← hs.twin_eq,twin,hloc,Bool.true_and]
    exact hvpc
  · rw [if_neg he] at ph
    refine ⟨_,_,st.trans su,by rw [fee,if_neg lt,if_neg he];rfl,hs,?_,hj⟩
    rw [resultPC,if_neg (by simp [twin,localId,he])]
    exact ph


def endPC (q : Option ℕ) : Word := if q.isSome then 0x2ce0 else 0x2cf0
def totalFee (a : Params) (is : List ℕ) := (is.map (fee a)).sum

theorem scan {s : MachineState} {a : Params} {is : List ℕ} (h : Env s a)
    (hp : s.pc = loopPC is) (hj : s.getReg .x29 = word (headId is))
    (hl : Links s 6641064 is) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ totalFee a is ∧ Same s u ∧
      u.pc = endPC (is.find? (twin s a)) ∧
      u.getReg .x29 = word ((is.find? (twin s a)).getD 0) := by
  induction is generalizing s with
  | nil => exact ⟨_,_,Steps.refl _,Nat.zero_le _,Same.refl _,hp,hj⟩
  | cons i is ih =>
    have hv := hl
    rw [Links] at hv
    obtain ⟨u,k,st,hk,hu,pu,ju⟩ := visit (i:=i) h hp hj hv.2.1
    rw [resultPC] at pu
    rw [List.find?_cons]
    have he : totalFee a (i::is) = fee a i + totalFee a is := by simp [totalFee]
    rw [he]
    by_cases ht : twin s a i = true
    · rw [if_pos ht] at pu;rw [ht]
      exact ⟨u,k,st,by omega,hu,pu,ju⟩
    · rw [if_neg ht] at pu;rw [Bool.eq_false_iff.mpr ht]
      obtain ⟨v,sv,hv',pv,jv⟩ := follow (h.move hu) pu ju (hu.links hl)
      have hh := hu.trans hv'
      obtain ⟨w,m,sw,hm,hw,pw,jw⟩ := ih (h.move hh) pv jv (hh.links hv.2.2.2)
      rw [hh.twin_eq] at pw jw
      exact ⟨w,_,st.trans (sv.trans sw),by omega,hh.trans hw,pw,jw⟩

def future (a : Params) (i : ℕ) := decide (a.hi ≤ i)

theorem fee_sum (a : Params) (ha : a.lo ≤ a.hi) (is : List ℕ) :
    totalFee a is = Budget.seenCharge is.length (is.filter (localId a)).length
      (is.filter (future a)).length := by
  unfold Budget.seenCharge
  induction is with
  | nil => rfl
  | cons i is ih =>
    have he : totalFee a (i::is) = fee a i + totalFee a is := by simp [totalFee]
    rw [he,ih,fee,List.filter_cons,List.filter_cons,localId,future]
    by_cases h : i < a.lo
    · rw [if_pos h,if_neg (by simp [h]),if_neg (by simp;omega)]
      simp only [List.length_cons];omega
    rw [if_neg h]
    by_cases ht : i < a.hi
    · rw [if_pos ht,if_pos (by simp [not_lt.mp h,ht]),if_neg (by simp [ht])]
      simp only [List.length_cons];omega
    · rw [if_neg ht,if_neg (by simp [ht]),if_pos (by simp [not_lt.mp ht])]
      simp only [List.length_cons];omega

end Seen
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

namespace Search
open Init (word)
namespace Seen


/-- One unaligned byte per allocated value. -/
def flag (i : ℕ) := word 5841064 + word i

theorem flag_nat {i : ℕ} (hi : i < 160000) : (flag i).toNat = 5841064+i := by
  rw [flag,word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

theorem valid_flag {i : ℕ} (hi : i < 160000) : accessValid (flag i) 1 = true := by
  apply accessValid_of_nat <;> rw [flag_nat hi]
  · unfold MEMORY_BYTES;omega
  · omega

def mark (s : MachineState) (i j : ℕ) :=
  (s.setByte (flag j) 1).setByte (flag i) 1

def marked (s : MachineState) (i : ℕ) (hit : Option ℕ) :=
  match hit with
  | none => s
  | some j => mark s i j

def changed : List Reg := [.x29,.x30,.x31,.x5,.x10]

theorem mark_steps {s : MachineState} {i j : ℕ} (hp : s.pc = 0x2ce0)
    (hb : s.getReg .x5 = word 5841064) (hn : s.getReg .x16 = flag i)
    (hj : s.getReg .x29 = word j) (hi : i < 160000) (hl : j < 160000) :
    ∃ u, Steps keygenImage s 4 4 u ∧ u.pc = 0x2cf0 ∧
      RegsPreserved changed s u ∧ u.mem = (mark s i j).mem := by
  let t := vFlagRun.res.toState s
  have st : Steps keygenImage s 2 2 t := symRun_sound vFlagRun vFlag_at _ hp (by trivial)
  have hf : fetch keygenImage t = some (.base (.SB .x5 .x10 0)) :=
    CodeAt.fetch_at vFirst_at 0 0x00a28023#32 rfl t rfl
  have ha : t.getReg .x5 + signExtend12 0 = flag j := by
    change (s.getReg .x5 + s.getReg .x29) + 0 = _
    rw [hb,hj,add_zero];rfl
  let v := (t.setByte (flag j) 1).setPC 0x2cec
  have sv : Steps keygenImage t 1 1 v := by
    have he := Steps.of_sb hf (by rw [ha];exact valid_flag hl)
    rw [ha] at he
    exact he
  have hg : fetch keygenImage v = some (.base (.SB .x16 .x10 0)) :=
    CodeAt.fetch_at vSecond_at 0 0x00a80023#32 rfl v rfl
  have hc : v.getReg .x16 + signExtend12 0 = flag i := by
    change s.getReg .x16 + 0 = _
    rw [hn,add_zero]
  have sw := Steps.of_sb hg (by rw [hc];exact valid_flag hi)
  rw [hc] at sw
  refine ⟨_,st.trans (sv.trans sw),rfl,?_,rfl⟩
  intro r hr
  cases r <;> simp [changed] at hr <;> rfl

theorem Same.marked_mem {s u : MachineState} {i : ℕ} {q : Option ℕ} (h : Same s u) :
    (marked u i q).mem = (marked s i q).mem := by
  have hm : u.mem = s.mem := funext h.mem
  cases q with
  | none => exact hm
  | some j => simp only [marked,mark,MachineState.setByte,MachineState.setMem,
      MachineState.getMem,hm]

theorem mark_byte (s : MachineState) {i j z : ℕ} (hi : i < 160000) (hj : j < 160000)
    (hz : z < 160000) :
    (mark s i j).getByte (flag z) =
      if z = i ∨ z = j then 1 else s.getByte (flag z) := by
  unfold mark
  by_cases h : z = i
  · rw [h,getByte_setByte_eq,if_pos (Or.inl rfl)]
  rw [getByte_setByte_ne _ _ _ _ (by rw [ne_eq,BitVec.toNat_eq,flag_nat hi,flag_nat hz];omega)]
  by_cases g : z = j
  · rw [g,getByte_setByte_eq,if_pos (Or.inr rfl)]
  rw [if_neg (not_or.mpr ⟨h,g⟩),getByte_setByte_ne _ _ _ _
    (by rw [ne_eq,BitVec.toNat_eq,flag_nat hj,flag_nat hz];omega)]

theorem mark_stable (s : MachineState) {i j : ℕ} (hi : i < 160000) (hj : j < 160000) :
    Search.Stable s (mark s i j) 5841064 6001064 := by
  intro p hp
  have hn (z : ℕ) (hz : z < 160000) : p ≠ alignToDword (flag z) := by
    rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,flag_nat hz];omega
  rw [mark,getMem_setByte_ne _ _ _ _ (hn i hi),getMem_setByte_ne _ _ _ _ (hn j hj)]

theorem mark_scan {s : MachineState} {a : Params} {is : List ℕ}
    (h : Env s a) (hp : s.pc = loopPC is) (hj : s.getReg .x29 = word (headId is))
    (hl : Links s 6641064 is) (hb : s.getReg .x5 = word 5841064)
    (hn : s.getReg .x16 = flag a.hi) (hi : a.hi < 160000) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ totalFee a is + 4 ∧ u.pc = 0x2cf0 ∧
      RegsPreserved changed s u ∧
      u.mem = (marked s a.hi (is.find? (twin s a))).mem := by
  obtain ⟨v,k,st,hk,hs,pv,jv⟩ := scan h hp hj hl
  have hr : RegsPreserved changed s v := fun r h => hs.regs r
    (by simp only [changed,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
        simp [temp,h])
  cases he : is.find? (twin s a) with
  | none =>
    rw [he] at pv
    exact ⟨_,_,st,by omega,pv,hr,funext hs.mem⟩
  | some j =>
    rw [he] at pv jv
    have ht := List.find?_some he
    simp only [twin,Bool.and_eq_true,localId,decide_eq_true_eq] at ht
    obtain ⟨u,su,pu,ru,mu⟩ := mark_steps (i:=a.hi) (j:=j) pv
      ((hs.regs _ (by decide)).trans hb) ((hs.regs _ (by decide)).trans hn) jv hi (by omega)
    exact ⟨_,_,st.trans su,by omega,pu,hr.trans ru (fun _ e => e) (fun _ e => e),
      mu.trans (hs.marked_mem (q:=some j))⟩
end Seen
end Search

/-- 3 instructions, 3 ordinary cycles. -/
def vNextCode : List (BitVec 32) := [
  0x00269693#32, 0x0388b503#32, 0x00d786b3#32]

shrincs_block vNextRun := symRun {noAlias := true} vNextCode 0x2cf0#64 3

theorem vNext_at : CodeAt keygenImage 0x2cf0#64 vNextCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vNStoreCode : List (BitVec 32) := [
  0x00e6a023#32]

shrincs_block vNStoreRun := symRun {noAlias := true} vNStoreCode 0x2cfc#64 1

theorem vNStore_at : CodeAt keygenImage 0x2cfc#64 vNStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vHStoreCode : List (BitVec 32) := [
  0x00662023#32]

shrincs_block vHStoreRun := symRun {noAlias := true} vHStoreCode 0x2d00#64 1

theorem vHStore_at : CodeAt keygenImage 0x2d00#64 vHStoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def vCountCode : List (BitVec 32) := [
  0x00150513#32, 0x02a8bc23#32]

shrincs_block vCountRun := symRun {noAlias := true} vCountCode 0x2d04#64 2

theorem vCount_at : CodeAt keygenImage 0x2d04#64 vCountCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def vPopCode : List (BitVec 32) := [
  0x0003051b#32, 0x09813083#32, 0x09013403#32, 0x08813483#32, 0x08013903#32,
  0x07813983#32, 0x07013a03#32, 0x06813a83#32, 0x0a010113#32, 0x00008067#32]

shrincs_block vPopRun := symRun {noAlias := true} vPopCode 0x2d0c#64 10

theorem vPop_at : CodeAt keygenImage 0x2d0c#64 vPopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
open Init (word rowAddr row_offset row_valid)

theorem sw_step {img : Image} {s : MachineState} {r d : Reg} {a : Word}
    {x : Word} {off : BitVec 12}
    (hf : fetch img s = some (.base (.SW r d off)))
    (hr : s.getReg r + signExtend12 off = a) (hd : s.getReg d = x)
    (hv : accessValid a 4 = true) :
    Steps img s 1 1 ((s.setWord32 a (x.truncate 32)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SW r d off)) =
      some ((s.setWord32 a (x.truncate 32)).setPC (s.pc + 4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hr,hd,hv]
    rfl
  exact Steps.step hf hs (Steps.refl _)

theorem trunc_word (i : ℕ) : (word i).truncate 32 = BitVec.ofNat 32 i := by
  rw [word,BitVec.truncate_eq_setWidth,BitVec.toNat_eq,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

def prepend (s : MachineState) (b c i z j : ℕ) :=
  (s.setWord32 (ptr32 b i) (BitVec.ofNat 32 j)).setWord32 (ptr32 c z) (BitVec.ofNat 32 i)

namespace Seen

theorem roomHead : room32 984216 65536 := by unfold room32;decide

def publish (s : MachineState) (t i z j : ℕ) :=
  (prepend s 6641064 984216 i z j).setMem (rowAddr t 7) (s.getMem (rowAddr t 7) + 1#64)

structure Publication (s : MachineState) (t i z j : ℕ) : Prop where
  pc : s.pc = 0x2cf0
  tree : s.getReg .x17 = rowAddr t 0
  next : s.getReg .x15 = word 6641064
  first : s.getReg .x12 = ptr32 984216 z
  old : s.getReg .x14 = word j
  new : s.getReg .x13 = word i
  idx : s.getReg .x6 = word i
  tok : t < 1024
  iok : i < 160000
  zok : z < 65536

def pubChanges : List Reg := [.x10,.x13]

theorem publish_steps {s : MachineState} {t i z j : ℕ} (h : Publication s t i z j) :
    ∃ u, Steps keygenImage s 7 7 u ∧ u.pc = 0x2d0c ∧
      RegsPreserved pubChanges s u ∧ u.mem = (publish s t i z j).mem := by
  have ea : s.getReg .x17 + 56#64 = rowAddr t 7 := by rw [h.tree];exact row_offset t 7
  have ev := row_valid h.tok (by decide : 7 < 14)
  let v := vNextRun.res.toState s
  have st : Steps keygenImage s 3 3 v := symRun_sound vNextRun vNext_at s h.pc (by
    simp only [Result.obligs,vNextRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      ea];exact ev)
  have ha : v.getReg .x13 + signExtend12 0 = ptr32 6641064 i := by
    simp only [v,Result.toState,SymState.toState_getReg,vNextRun.res,RegFile.get,
      E.eval,BinOp.eval,h.next,h.new,show signExtend12 0 = (0:Word) by rfl,add_zero]
    exact index_shift _ _
  have hf : fetch keygenImage v = some (.base (.SW .x13 .x14 0)) :=
    CodeAt.fetch_at vNStore_at 0 0x00e6a023#32 rfl v rfl
  have sv := sw_step hf ha (show v.getReg .x14 = word j from h.old) (ptr32_valid roomNext h.iok)
  rw [trunc_word] at sv
  let w := (v.setWord32 (ptr32 6641064 i) (BitVec.ofNat 32 j)).setPC 0x2d00
  have hg : fetch keygenImage w = some (.base (.SW .x12 .x6 0)) :=
    CodeAt.fetch_at vHStore_at 0 0x00662023#32 rfl w rfl
  have hb : w.getReg .x12 + signExtend12 0 = ptr32 984216 z := by
    change s.getReg .x12 + 0 = _;rw [add_zero,h.first]
  have sw := sw_step hg hb (show w.getReg .x6 = word i from h.idx) (ptr32_valid roomHead h.zok)
  rw [trunc_word] at sw
  let y := (w.setWord32 (ptr32 984216 z) (BitVec.ofNat 32 i)).setPC 0x2d04
  have ed : y.getReg .x17 + 56#64 = rowAddr t 7 := ea
  have sy := symRun_sound vCountRun vCount_at y rfl (by
    simp only [Result.obligs,vCountRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      ed];exact ev)
  refine ⟨_, st.trans (sv.trans (sw.trans sy)),rfl,?_,?_⟩
  · intro r hr
    cases r <;> simp [pubChanges] at hr <;> rfl
  · have hc : y.getReg .x10 = s.getMem (rowAddr t 7) := by
      change s.getMem (s.getReg .x17 + 56#64) = _
      rw [ea]
    funext p
    change (vCountRun.res.toState y).getMem p = (publish s t i z j).getMem p
    simp only [Result.toState,SymState.toState_getMem,vCountRun.res,memEval,Addr.eval,E.eval,BinOp.eval,ed,hc]
    unfold publish
    split <;> rename_i hp
    · rw [hp,MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne hp];rfl

end Seen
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

/-- 8 instructions, 11 ordinary cycles. -/
def vHashCode : List (BitVec 32) := [
  0x15500613#32, 0x02c80633#32, 0x00c50633#32, 0x01c67633#32, 0x00261613#32,
  0x000f0737#32, 0x49870713#32, 0x00c70633#32]

shrincs_block vHashRun := symRun {noAlias := true} vHashCode 0x2c54#64 8

theorem vHash_at : CodeAt keygenImage 0x2c54#64 vHashCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vHeadCode : List (BitVec 32) := [
  0x00066703#32]

shrincs_block vHeadRun := symRun {noAlias := true} vHeadCode 0x2c74#64 1

theorem vHead_at : CodeAt keygenImage 0x2c74#64 vHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def vAddrCode : List (BitVec 32) := [
  0x005922b7#32, 0x0a828293#32, 0x00d28833#32]

shrincs_block vAddrRun := symRun {noAlias := true} vAddrCode 0x2c78#64 3

theorem vAddr_at : CodeAt keygenImage 0x2c78#64 vAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vInitCode : List (BitVec 32) := [
  0x00080023#32]

shrincs_block vInitRun := symRun {noAlias := true} vInitCode 0x2c84#64 1

theorem vInit_at : CodeAt keygenImage 0x2c84#64 vInitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def vTestCode : List (BitVec 32) := [
  0x006557b7#32, 0x5a878793#32, 0x06070063#32]

shrincs_block vTestRun := symRun {noAlias := true} vTestCode 0x2c88#64 3

theorem vTest_at : CodeAt keygenImage 0x2c88#64 vTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def vBeginCode : List (BitVec 32) := [
  0x0288be03#32, 0x00070e93#32, 0x0140006f#32]

shrincs_block vBeginRun := symRun {noAlias := true} vBeginCode 0x2c94#64 3

theorem vBegin_at : CodeAt keygenImage 0x2c94#64 vBeginCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
namespace Search
open Init (word)
namespace Seen

open Init (rowAddr row_offset row_valid)

def hash (x : Word) (t : ℕ) := (x.toNat + t*341) % 65536

theorem hash_lt (x : Word) (t : ℕ) : hash x t < 65536 := Nat.mod_lt _ (by decide)

theorem hash_index (x : Word) (t : ℕ) :
    (x + word t * 341#64) &&& 65535#64 = word (hash x t) := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,show (65535#64).toNat = 2^16-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_add,BitVec.toNat_mul,
    show (341#64).toNat = 341 by rfl,word,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat,hash]
  omega

structure Start (s : MachineState) (a : Params) (t : ℕ) (is : List ℕ) : Prop where
  pc : s.pc = 0x2c54
  tree : s.getReg .x17 = rowAddr t 0
  tag : s.getReg .x16 = word t
  mask : s.getReg .x28 = 65535#64
  base : s.getReg .x7 = valBase
  x : s.getReg .x10 = a.x
  y : s.getReg .x11 = a.y
  new : s.getReg .x13 = word a.hi
  idx : s.getReg .x6 = word a.hi
  lo : s.getMem (rowAddr t 5) = word a.lo
  head : s.getWord32 (ptr32 984216 (hash a.x t)) = BitVec.ofNat 32 (headId is)
  links : Links s 6641064 is
  tok : t < 1024
  low : a.lo ≤ a.hi
  iok : a.hi < 160000

theorem get_hash {s : MachineState} {a : Params} {t : ℕ} {is : List ℕ} (h : Start s a t is) :
    (vHashRun.res.toState s).getReg .x12 = ptr32 984216 (hash a.x t) := by
  simp only [Result.toState,SymState.toState_getReg,vHashRun.res,RegFile.get,E.eval,
    BinOp.eval,h.x,h.tag,h.mask]
  rw [hash_index,add_comm];exact index_shift _ _

def clear (s : MachineState) (i : ℕ) := s.setByte (flag i) 0

def preChanges : List Reg := [.x5,.x12,.x14,.x15,.x16]

structure Selected (s : MachineState) (a : Params) (t : ℕ) (is : List ℕ) : Prop where
  pc : s.pc = if is = [] then 0x2cf0 else 0x2c94
  tree : s.getReg .x17 = rowAddr t 0
  next : s.getReg .x15 = word 6641064
  first : s.getReg .x12 = ptr32 984216 (hash a.x t)
  old : s.getReg .x14 = word (headId is)
  new : s.getReg .x13 = word a.hi
  idx : s.getReg .x6 = word a.hi
  base : s.getReg .x7 = valBase
  x : s.getReg .x10 = a.x
  y : s.getReg .x11 = a.y
  flags : s.getReg .x5 = word 5841064
  byteAdr : s.getReg .x16 = flag a.hi
  lo : s.getMem (rowAddr t 5) = word a.lo
  links : Links s 6641064 is
  tok : t < 1024
  low : a.lo ≤ a.hi
  iok : a.hi < 160000


theorem flags_links {s u : MachineState} {is : List ℕ}
    (hu : Search.Stable s u 5841064 6001064) (h : Links s 6641064 is) :
    Links u 6641064 is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    rw [Links] at h ⊢
    refine ⟨h.1,h.2.1,?_,ih h.2.2.2⟩
    rw [MachineState.getWord32,hu _ (by
      rw [alignToDword_toNat,ptr32_nat roomNext h.2.1.le];omega)]
    exact h.2.2.1

theorem clear_stable {s u : MachineState} {i : ℕ} (hi : i < 160000)
    (h : u.mem = (clear s i).mem) : Search.Stable s u 5841064 6001064 := by
  intro p hp
  rw [show u.getMem p = (clear s i).getMem p from congrFun h p,clear,getMem_setByte_ne]
  rw [ne_eq,BitVec.toNat_eq,alignToDword_toNat,flag_nat hi];omega

theorem read_head {s : MachineState} {a : Params} {t : ℕ} {is : List ℕ} (h : Start s a t is) :
    (s.getWord32 (ptr32 984216 (hash a.x t))).zeroExtend 64 = word (headId is) := by
  have hb := head_bounded h.links
  rw [h.head,BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
  omega

theorem check_head {s : MachineState} {b : ℕ} {is : List ℕ} (hl : Links s b is) :
    word (headId is) = 0#64 ↔ is = [] := by
  have hn := head_bounded hl
  rw [← zero_head hl,word,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem select_steps {s : MachineState} {a : Params} {t : ℕ} {is : List ℕ} (h : Start s a t is) :
    ∃ u, Steps keygenImage s 16 19 u ∧ RegsPreserved preChanges s u ∧
      u.mem = (clear s a.hi).mem ∧ Selected u a t is := by
  let v := vHashRun.res.toState s
  have st : Steps keygenImage s 8 11 v := symRun_sound vHashRun vHash_at s h.pc (by trivial)
  have hf : fetch keygenImage v = some (.base (.LWU .x14 .x12 0)) :=
    CodeAt.fetch_at vHead_at 0 0x00066703#32 rfl v rfl
  let w := (v.setReg .x14 (word (headId is))).setPC 0x2c78
  have sv : Steps keygenImage v 1 1 w := by
    have hs := lwu_step hf (get_hash h) (ptr32_valid roomHead (hash_lt _ _))
    rw [show (v.getWord32 (ptr32 984216 (hash a.x t))).zeroExtend 64 = word (headId is)
      from read_head (s:=s) h] at hs
    exact hs
  let z := vAddrRun.res.toState w
  have sw : Steps keygenImage w 3 3 z := symRun_sound vAddrRun vAddr_at w rfl (by trivial)
  have ha : z.getReg .x16 = flag a.hi := by
    have hw : w.getReg .x13 = word a.hi := h.new
    simp only [z,Result.toState,SymState.toState_getReg,vAddrRun.res,RegFile.get,E.eval,
      BinOp.eval,hw]
    rw [add_comm];rfl
  have hg : fetch keygenImage z = some (.base (.SB .x16 .x0 0)) :=
    CodeAt.fetch_at vInit_at 0 0x00080023#32 rfl z rfl
  have hb : z.getReg .x16 + signExtend12 0 = flag a.hi := by
    rw [ha,show signExtend12 0 = (0 : Word) from rfl,add_zero]
  let y := (z.setByte (flag a.hi) 0).setPC 0x2c88
  have sz : Steps keygenImage z 1 1 y := by
    have he := Steps.of_sb hg (by rw [hb];exact valid_flag h.iok)
    rw [hb] at he
    exact he
  let u := vTestRun.res.toState y
  have sy : Steps keygenImage y 3 3 u := symRun_sound vTestRun vTest_at y rfl (by trivial)
  have hm : u.mem = (clear s a.hi).mem := rfl
  have hs := clear_stable h.iok hm
  refine ⟨u,st.trans (sv.trans (sw.trans (sz.trans sy))),?_,hm,
    ⟨?_,h.tree,rfl,get_hash (s:=s) h,rfl,h.new,h.idx,h.base,h.x,h.y,rfl,ha,?_,flags_links hs h.links,
      h.tok,h.low,h.iok⟩⟩
  · intro r hr
    cases r <;> simp [preChanges] at hr <;> rfl
  · have hy : y.getReg .x14 = word (headId is) := rfl
    simp only [u,Result.toState,SymState.toState_pc,vTestRun.res,E.eval,CmpOp.eval,
      hy,beq_iff_eq,check_head h.links]
    rfl
  · rw [hs _ (by rw [Init.row_nat h.tok (by decide : 5 < 14)];have ht := h.tok;omega),h.lo]

end Seen
end Search

namespace Search
open Init (word)
namespace Seen

open Init (rowAddr row_offset row_valid)

def visited : List Reg := .x28 :: changed

theorem marked_congr {s u : MachineState} (hm : u.mem = s.mem)
    (a : Params) (is : List ℕ) :
    (marked u a.hi (is.find? (twin u a))).mem =
      (marked s a.hi (is.find? (twin s a))).mem := by
  have he : twin u a = twin s a := by
    funext i
    simp only [twin,equalAt,MachineState.getMem,hm]
  rw [he]
  cases is.find? (twin s a) with
  | none => exact hm
  | some j => simp only [marked,mark,MachineState.setByte,MachineState.setMem,
      MachineState.getMem,hm]

theorem check_steps {s : MachineState} {a : Params} {t : ℕ} {is : List ℕ}
    (h : Selected s a t is) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ totalFee a is + 7 ∧ u.pc = 0x2cf0 ∧
      RegsPreserved visited s u ∧
      u.mem = (marked s a.hi (is.find? (twin s a))).mem := by
  by_cases hz : is = []
  · subst is
    exact ⟨_,_,Steps.refl _,Nat.zero_le _,h.pc.trans (if_pos rfl),RegsPreserved.refl _ _,rfl⟩
  have hp := h.pc.trans (if_neg hz)
  have he : s.getReg .x17 + 40#64 = rowAddr t 5 := by rw [h.tree];exact row_offset t 5
  let v := vBeginRun.res.toState s
  have st : Steps keygenImage s 3 3 v := symRun_sound vBeginRun vBegin_at s hp (by
    simp only [Result.obligs,vBeginRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,he]
    exact row_valid h.tok (by decide : 5 < 14))
  have hr : RegsPreserved visited s v :=
    SymState.regsPreserved (st:=vBeginRun.res.st) rfl _ _
  have hv : v.getReg .x28 = word a.lo := by
    change s.getMem (s.getReg .x17 + 40#64) = _
    rw [he,h.lo]
  have env : Env v a := ⟨hv,h.idx,h.base,h.next,h.x,h.y,h.low,h.iok.le⟩
  have pc : v.pc = loopPC is := by rw [loopPC,if_neg hz];rfl
  have hl : Links v 6641064 is := flags_links (s:=s) (fun _ _ => rfl) h.links
  obtain ⟨u,k,su,hk,pu,ru,mu⟩ := mark_scan env pc h.old hl h.flags h.byteAdr h.iok
  refine ⟨_,_,st.trans su,by omega,pu,hr.trans ru (fun _ e => e)
    (fun _ e => List.mem_cons_of_mem _ e),mu.trans ?_⟩
  exact marked_congr (s:=s) (u:=v) rfl a is

theorem publish_congr {s u : MachineState} (hm : u.mem = s.mem) (t i z j : ℕ) :
    (publish u t i z j).mem = (publish s t i z j).mem := by
  simp only [publish,prepend,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]

def post (s : MachineState) (a : Params) (t : ℕ) (is : List ℕ) :=
  let v := clear s a.hi
  let u := marked v a.hi (is.find? (twin v a))
  publish u t a.hi (hash a.x t) (headId is)

def allChanges := preChanges ++ (visited ++ pubChanges)

theorem record_steps {s : MachineState} {a : Params} {t : ℕ} {is : List ℕ}
    (h : Start s a t is) :
    ∃ u n k, Steps keygenImage s n k u ∧ k ≤ totalFee a is + 33 ∧
      u.pc = 0x2d0c ∧ RegsPreserved allChanges s u ∧ u.mem = (post s a t is).mem := by
  obtain ⟨v,sv,rv,mv,hv⟩ := select_steps h
  obtain ⟨w,k,sw,hk,pw,rw',mw⟩ := check_steps hv
  have hw : Publication w t a.hi (hash a.x t) (headId is) :=
    ⟨pw,(rw' _ (by decide)).trans hv.tree,(rw' _ (by decide)).trans hv.next,
      (rw' _ (by decide)).trans hv.first,(rw' _ (by decide)).trans hv.old,
      (rw' _ (by decide)).trans hv.new,(rw' _ (by decide)).trans hv.idx,h.tok,h.iok,hash_lt _ _⟩
  obtain ⟨u,su,pu,ru,mu⟩ := publish_steps hw
  have rr : RegsPreserved (visited ++ pubChanges) v u :=
    rw'.trans ru (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e)
  exact ⟨_,_,_,sv.trans (sw.trans su),by omega,pu,rv.trans rr
    (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e),
    mu.trans (publish_congr (mw.trans (marked_congr mv a is)) _ _ _ _)⟩

end Seen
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

/-- 6 instructions, 6 ordinary cycles. -/
def vSaveCode : List (BitVec 32) := [
  0x00369613#32, 0x00569293#32, 0x40c28633#32, 0x00c38633#32, 0x00a63023#32,
  0x00b63423#32]

shrincs_block vSaveRun := symRun {noAlias := true} vSaveCode 0x2c34#64 6

theorem vSave_at : CodeAt keygenImage 0x2c34#64 vSaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vLeftCode : List (BitVec 32) := [
  0x00f62823#32]

shrincs_block vLeftRun := symRun {noAlias := true} vLeftCode 0x2c4c#64 1

theorem vLeft_at : CodeAt keygenImage 0x2c4c#64 vLeftCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def vRightCode : List (BitVec 32) := [
  0x00e62a23#32]

shrincs_block vRightRun := symRun {noAlias := true} vRightCode 0x2c50#64 1

theorem vRight_at : CodeAt keygenImage 0x2c50#64 vRightCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
open Init (word)

def childPtr (i : ℕ) (right : Bool) := valPtr i + (if right then 20#64 else 16#64)

theorem value_nat {i : ℕ} (hi : i < 160000) : (valPtr i).toNat = 1361064+24*i := by
  rw [valPtr,cell_nat val_room (by omega),show valBase.toNat = 1361064 by rfl];omega

theorem child_nat {i : ℕ} (hi : i < 160000) (r : Bool) :
    (childPtr i r).toNat = 1361064+24*i+(if r then 20 else 16) := by
  cases r <;> simp only [childPtr,Bool.false_eq_true,if_false,if_true,BitVec.toNat_add,
    value_nat hi,BitVec.toNat_ofNat] <;> omega

theorem valid_child {i : ℕ} (hi : i < 160000) (r : Bool) :
    accessValid (childPtr i r) 4 = true := by
  apply accessValid_of_nat <;> rw [child_nat hi] <;> split
  · unfold MEMORY_BYTES;omega
  · unfold MEMORY_BYTES;omega
  · omega
  · omega

def setChildren (s : MachineState) (i : ℕ) (l r : Word) :=
  (s.setWord32 (childPtr i false) (l.truncate 32)).setWord32 (childPtr i true) (r.truncate 32)

theorem read_children {i : ℕ} (hi : i < 160000) (s : MachineState) (l r : Word) (b : Bool) :
    (setChildren s i l r).getWord32 (childPtr i b) = (if b then r else l).truncate 32 := by
  cases b with
  | true => exact store32_same _ _ _
  | false =>
    rw [setChildren,store32_other _ _ _ _ (by rw [child_nat hi,if_pos rfl];omega)
      (by rw [child_nat hi,if_neg (by decide : false ≠ true)];omega)
      (by rw [ne_eq,BitVec.toNat_eq,child_nat hi,child_nat hi];simp only [Bool.false_eq_true,if_true,if_false];omega),store32_same]
    rfl

namespace Seen
def setValue (s : MachineState) (a : Params) :=
  (s.setMem (valPtr a.hi) a.x).setMem (valPtr a.hi + 8#64) a.y

def save (s : MachineState) (a : Params) (l r : Word) :=
  setChildren (setValue s a) a.hi l r

def saveChanges : List Reg := [.x5,.x12]

theorem save_steps {s : MachineState} {a : Params}
    (hp : s.pc = 0x2c34) (hi : a.hi < 160000)
    (hb : s.getReg .x7 = valBase) (hn : s.getReg .x13 = word a.hi)
    (hx : s.getReg .x10 = a.x) (hy : s.getReg .x11 = a.y) :
    ∃ u, Steps keygenImage s 8 8 u ∧ u.pc = 0x2c54 ∧
      RegsPreserved saveChanges s u ∧ u.mem = (save s a (s.getReg .x15) (s.getReg .x14)).mem := by
  have ea : s.getReg .x7 + ((s.getReg .x13 <<< ((5#64).toNat % 64)) -
      (s.getReg .x13 <<< ((3#64).toNat % 64))) = valPtr a.hi := by
    rw [hb,hn];exact val_index _
  let v := vSaveRun.res.toState s
  have st : Steps keygenImage s 6 6 v := symRun_sound vSaveRun vSave_at s hp (by
    simp only [Result.obligs,vSaveRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      ea,show 0#64 = (0:Word) by rfl,add_zero]
    exact (valid_pair hi).symm)
  have ha : v.getReg .x12 = valPtr a.hi := ea
  have hm : v.mem = (setValue s a).mem := by
    funext p
    change (vSaveRun.res.toState s).getMem p = (setValue s a).getMem p
    simp only [Result.toState,SymState.toState_getMem,vSaveRun.res,memEval,Addr.eval,E.eval,
      BinOp.eval,ea,hx,hy,show 0#64 = (0:Word) by rfl,add_zero,setValue]
    by_cases h : p = valPtr a.hi + 8#64
    · rw [if_pos h,h,MachineState.getMem_setMem_eq]
    rw [if_neg h,MachineState.getMem_setMem_ne h]
    split <;> rename_i he
    · rw [he,MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne he]
  have hf : fetch keygenImage v = some (.base (.SW .x12 .x15 16)) :=
    CodeAt.fetch_at vLeft_at 0 0x00f62823#32 rfl v rfl
  have sv := sw_step hf (by rw [ha];rfl) (show v.getReg .x15 = s.getReg .x15 from rfl)
    (valid_child hi false)
  let w := (v.setWord32 (childPtr a.hi false) ((s.getReg .x15).truncate 32)).setPC 0x2c50
  have hg : fetch keygenImage w = some (.base (.SW .x12 .x14 20)) :=
    CodeAt.fetch_at vRight_at 0 0x00e62a23#32 rfl w rfl
  have hw : w.getReg .x12 = valPtr a.hi := ha
  have sw := sw_step hg (by rw [hw];rfl) (show w.getReg .x14 = s.getReg .x14 from rfl)
    (valid_child hi true)
  refine ⟨_,st.trans (sv.trans sw),rfl,?_,?_⟩
  · intro r hr
    cases r <;> simp [saveChanges] at hr <;> rfl
  · change (setChildren v a.hi (s.getReg .x15) (s.getReg .x14)).mem = _
    simp only [save,setChildren,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]

end Seen
end Search

namespace Search
open Init (word rowAddr)

theorem Stable.read32 {s u : MachineState} {lo hi b n i : ℕ}
    (h : Stable s u lo hi) (hr : room32 b n) (hi' : i < n)
    (hd : b + 4*n ≤ lo ∨ hi ≤ b) :
    u.getWord32 (ptr32 b i) = s.getWord32 (ptr32 b i) := by
  have hb := hr.1
  rw [MachineState.getWord32,h _ (by rw [alignToDword_toNat,ptr32_nat hr hi'.le];omega)];rfl

theorem Stable.links {s u : MachineState} {lo hi b : ℕ} {is : List ℕ}
    (h : Stable s u lo hi) (hr : room32 b 160000)
    (hd : b + 4*160000 ≤ lo ∨ hi ≤ b) (hs : Links s b is) : Links u b is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    rw [Links] at hs ⊢
    exact ⟨hs.1,hs.2.1,(h.read32 hr hs.2.1 hd).trans hs.2.2.1,ih hs.2.2.2⟩

theorem child_align {i : ℕ} (hi : i < 160000) (r : Bool) :
    (alignToDword (childPtr i r)).toNat = 1361064+24*i+16 := by
  rw [alignToDword_toNat,child_nat hi]
  split <;> omega

theorem children_mem {i : ℕ} (hi : i < 160000) (s : MachineState) (l r p : Word)
    (hp : p.toNat ≠ 1361064+24*i+16) : (setChildren s i l r).getMem p = s.getMem p := by
  have hn (b : Bool) : p ≠ alignToDword (childPtr i b) := by
    rw [ne_eq,BitVec.toNat_eq,child_align hi];exact hp
  rw [setChildren,MachineState.setWord32,MachineState.getMem_setMem_ne (hn true),
    MachineState.setWord32,MachineState.getMem_setMem_ne (hn false)]

theorem second_nat {i : ℕ} (hi : i < 160000) :
    (valPtr i + 8#64).toNat = 1361064+24*i+8 := by
  rw [BitVec.toNat_add,value_nat hi,BitVec.toNat_ofNat];omega

namespace Seen

theorem save_stable {s u : MachineState} {a : Params} {l r : Word}
    (hi : a.hi < 160000) (h : u.mem = (save s a l r).mem) :
    Search.Stable s u (1361064+24*a.hi) (1361064+24*(a.hi+1)) := by
  intro p hp
  have hn : p ≠ valPtr a.hi := by rw [ne_eq,BitVec.toNat_eq,value_nat hi];omega
  have ht : p ≠ valPtr a.hi + 8#64 := by rw [ne_eq,BitVec.toNat_eq,second_nat hi];omega
  rw [show u.getMem p = (save s a l r).getMem p from congrFun h p,
    save,children_mem hi _ _ _ _ (by omega),setValue,MachineState.getMem_setMem_ne ht,
    MachineState.getMem_setMem_ne hn]

theorem save_value {a : Params} (hi : a.hi < 160000) (s : MachineState) (l r : Word) :
    equalAt (save s a l r) a a.hi = true := by
  have ht : valPtr a.hi ≠ valPtr a.hi + 8#64 := by
    rw [ne_eq,BitVec.toNat_eq,value_nat hi,second_nat hi];omega
  rw [equalAt,decide_eq_true_eq,save,children_mem hi _ _ _ _ (by rw [value_nat hi];omega),
    children_mem hi _ _ _ _ (by rw [second_nat hi];omega),setValue,
    MachineState.getMem_setMem_ne ht,MachineState.getMem_setMem_eq,MachineState.getMem_setMem_eq]
  exact ⟨rfl,rfl⟩

structure AtValue (s : MachineState) (a : Params) (t : ℕ) (is : List ℕ) : Prop where
  pc : s.pc = 0x2c34
  tree : s.getReg .x17 = rowAddr t 0
  tag : s.getReg .x16 = word t
  mask : s.getReg .x28 = 65535#64
  base : s.getReg .x7 = valBase
  x : s.getReg .x10 = a.x
  y : s.getReg .x11 = a.y
  new : s.getReg .x13 = word a.hi
  idx : s.getReg .x6 = word a.hi
  lo : s.getMem (rowAddr t 5) = word a.lo
  head : s.getWord32 (ptr32 984216 (hash a.x t)) = BitVec.ofNat 32 (headId is)
  links : Links s 6641064 is
  tok : t < 1024
  low : a.lo ≤ a.hi
  iok : a.hi < 160000

def install (s : MachineState) (a : Params) (t : ℕ) (is : List ℕ) :=
  post (save s a (s.getReg .x15) (s.getReg .x14)) a t is

theorem post_congr {s u : MachineState} (hm : u.mem = s.mem) (a : Params) (t : ℕ)
    (is : List ℕ) : (post u a t is).mem = (post s a t is).mem := by
  have hc : (clear u a.hi).mem = (clear s a.hi).mem := by
    simp only [clear,MachineState.setByte,MachineState.setMem,MachineState.getMem,hm]
  exact publish_congr (marked_congr hc a is) _ _ _ _

theorem install_steps {s : MachineState} {a : Params} {t : ℕ} {is : List ℕ}
    (h : AtValue s a t is) :
    ∃ u n k, Steps keygenImage s n k u ∧ k ≤ totalFee a is + 41 ∧
      u.pc = 0x2d0c ∧ RegsPreserved allChanges s u ∧ u.mem = (install s a t is).mem := by
  obtain ⟨v,sv,pv,rv,mv⟩ := save_steps (a:=a) h.pc h.iok h.base h.new h.x h.y
  have hs := save_stable h.iok mv
  have hi := h.iok
  have ht := h.tok
  have hv : Start v a t is :=
    ⟨pv,(rv _ (by decide)).trans h.tree,(rv _ (by decide)).trans h.tag,
      (rv _ (by decide)).trans h.mask,(rv _ (by decide)).trans h.base,
      (rv _ (by decide)).trans h.x,(rv _ (by decide)).trans h.y,
      (rv _ (by decide)).trans h.new,(rv _ (by decide)).trans h.idx,
      (hs _ (by rw [Init.row_nat ht (by decide : 5 < 14)];omega)).trans h.lo,
      (hs.read32 roomHead (hash_lt _ _) (by omega)).trans h.head,
      hs.links roomNext (by omega) h.links,ht,h.low,hi⟩
  obtain ⟨u,n,k,su,hk,pu,ru,mu⟩ := record_steps hv
  refine ⟨_,_,_,sv.trans su,by omega,pu,rv.trans ru ?_ (fun _ e => e),
    mu.trans (post_congr mv a t is)⟩
  intro r hr
  simp only [saveChanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> decide

end Seen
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

/-- 9 instructions, 9 ordinary cycles. -/
def vPushCode : List (BitVec 32) := [
  0xf6010113#32, 0x08113c23#32, 0x08813823#32, 0x08913423#32, 0x09213023#32,
  0x07313c23#32, 0x07413823#32, 0x07513423#32, 0x0a010413#32]

shrincs_block vPushRun := symRun {noAlias := true} vPushCode 0x295c#64 9

theorem vPush_at : CodeAt keygenImage 0x295c#64 vPushCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 20 instructions, 20 ordinary cycles. -/
def vSetupCode : List (BitVec 32) := [
  0x00060713#32, 0x00058793#32, 0x00050813#32, 0x00451513#32, 0x00781593#32,
  0x40a585b3#32, 0x001308b7#32, 0x49888893#32, 0x00b888b3#32, 0x0288bf83#32,
  0x0388bf03#32, 0x00010e37#32, 0xfffe0e1b#32, 0x0208b503#32, 0x01ff02b3#32,
  0x02029293#32, 0x0202d313#32, 0x0014c3b7#32, 0x4a838393#32, 0x00050e63#32]

shrincs_block vSetupRun := symRun {noAlias := true} vSetupCode 0x2980#64 20

theorem vSetup_at : CodeAt keygenImage 0x2980#64 vSetupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

theorem sext_id {i : ℕ} (hi : i < 160000) :
    (BinOp.w WordOp.add).eval (word i) 0#64 = word i := by
  change ((word i).truncate 32 + (0 : BitVec 32)).signExtend 64 = _
  have hm : ((word i).truncate 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,trunc_word,BitVec.toNat_ofNat];omega
  rw [add_zero,BitVec.signExtend_eq_setWidth_of_msb_false hm,trunc_word,
    BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
  omega

def Link (pc : Word) := pc = 0x2548 ∨ pc = 0x2610 ∨ pc = 0x2804 ∨ pc = 0x2924

def Saved (s u : MachineState) (p : Word) : Prop :=
  u.getMem (cell p 13) = s.getReg .x21 ∧
  u.getMem (cell p 14) = s.getReg .x20 ∧
  u.getMem (cell p 15) = s.getReg .x19 ∧
  u.getMem (cell p 16) = s.getReg .x18 ∧
  u.getMem (cell p 17) = s.getReg .x9 ∧
  u.getMem (cell p 18) = s.getReg .x8 ∧
  u.getMem (cell p 19) = s.getReg .x1

def stackPush (s : MachineState) := vPushRun.res.toState s
def stackPop (s : MachineState) := vPopRun.res.toState s

theorem pop_steps {s u : MachineState} {p : Word} {i : ℕ} (hp : u.pc = 0x2d0c)
    (hs : u.getReg .x2 = p) (hr : room p 20) (hk : Saved s u p)
    (hl : Link (s.getReg .x1)) (hi : i < 160000) (hid : u.getReg .x6 = word i) :
    Steps keygenImage u 10 10 (stackPop u) ∧ (stackPop u).pc = s.getReg .x1 ∧
    (stackPop u).getReg .x2 = cell p 20 ∧ (stackPop u).getReg .x10 = word i ∧
    (stackPop u).mem = u.mem ∧
    (stackPop u).getReg .x21 = s.getReg .x21 ∧
    (stackPop u).getReg .x20 = s.getReg .x20 ∧
    (stackPop u).getReg .x19 = s.getReg .x19 ∧
    (stackPop u).getReg .x18 = s.getReg .x18 ∧
    (stackPop u).getReg .x9 = s.getReg .x9 ∧
    (stackPop u).getReg .x8 = s.getReg .x8 ∧
    (stackPop u).getReg .x1 = s.getReg .x1 := by
  have ho : vPopRun.res.obligs u := by
    simp only [Result.obligs,vPopRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    exact ⟨cell_valid (i:=13) hr (by decide),
      cell_valid (i:=14) hr (by decide),
      cell_valid (i:=15) hr (by decide),
      cell_valid (i:=16) hr (by decide),
      cell_valid (i:=17) hr (by decide),
      cell_valid (i:=18) hr (by decide),
      cell_valid (i:=19) hr (by decide)⟩
  have he : u.getMem (p+152#64) = s.getReg .x1 := hk.2.2.2.2.2.2
  rw [← hs] at hk
  obtain ⟨h13,h14,h15,h16,h17,h18,h19⟩ := hk
  refine ⟨symRun_sound vPopRun vPop_at u hp ho,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [stackPop,Result.toState,SymState.toState_pc,vPopRun.res,E.eval,BinOp.eval,hs,he]
    rcases hl with h|h|h|h <;> rw [h] <;> decide
  · simp only [stackPop,Result.toState,SymState.toState_getReg,vPopRun.res,RegFile.get,
      E.eval,BinOp.eval,hs];rfl
  · simp only [stackPop,Result.toState,SymState.toState_getReg,vPopRun.res,RegFile.get,
      E.eval,hid]
    exact sext_id hi
  all_goals simp only [stackPop,Result.toState,SymState.toState_getReg,vPopRun.res,RegFile.get,E.eval]
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19

theorem delta (p : Word) {j : ℕ} (_hj : j ≤ 20) :
    cell p 20 + word (2^64-160+8*j) = cell p j := by
  simp only [cell,word,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem push_mem {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 20) (q : Word) :
    (stackPush s).getMem q =
      if q = cell p 13 then s.getReg .x21 else
      if q = cell p 14 then s.getReg .x20 else
      if q = cell p 15 then s.getReg .x19 else
      if q = cell p 16 then s.getReg .x18 else
      if q = cell p 17 then s.getReg .x9 else
      if q = cell p 18 then s.getReg .x8 else
      if q = cell p 19 then s.getReg .x1 else s.getMem q := by
  simp only [stackPush,Result.toState,SymState.toState_getMem,vPushRun.res,memEval,
    Addr.eval,E.eval,hs]
  rw [← delta p (by decide : 13 ≤ 20),
    ← delta p (by decide : 14 ≤ 20),
    ← delta p (by decide : 15 ≤ 20),
    ← delta p (by decide : 16 ≤ 20),
    ← delta p (by decide : 17 ≤ 20),
    ← delta p (by decide : 18 ≤ 20),
    ← delta p (by decide : 19 ≤ 20)]
  rfl


theorem push_saved {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 20)
    : Saved s (stackPush s) p := by
  have he (i j : ℕ) : cell p i = cell p j ↔ (8*i)%2^64 = (8*j)%2^64 := by
    rw [cell,cell,add_right_inj,BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  simp only [Saved,push_mem hs,he]
  norm_num

theorem push_keep {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 20)
    (hr : room p 20) : Search.Stable s (stackPush s) (p.toNat + 104) (p.toNat + 160) := by
  intro q hq
  have hn (i : ℕ) (hi : 13 ≤ i) (hj : i ≤ 19) : q ≠ cell p i := by
    rw [ne_eq,BitVec.toNat_eq,cell_nat hr (by omega)];omega
  rw [push_mem hs,if_neg (hn 13 (by decide) (by decide)),
    if_neg (hn 14 (by decide) (by decide)),
    if_neg (hn 15 (by decide) (by decide)),
    if_neg (hn 16 (by decide) (by decide)),
    if_neg (hn 17 (by decide) (by decide)),
    if_neg (hn 18 (by decide) (by decide)),
    if_neg (hn 19 (by decide) (by decide))]

theorem push_steps {s : MachineState} {p : Word} (hs : s.getReg .x2 = cell p 20)
    (hr : room p 20) (hp : s.pc = 0x295c) :
    Steps keygenImage s 9 9 (stackPush s) ∧ (stackPush s).pc = 0x2980 ∧
      (stackPush s).getReg .x2 = p ∧ (stackPush s).getReg .x8 = cell p 20 ∧
      RegsPreserved [.x2,.x8] s (stackPush s) ∧ Saved s (stackPush s) p ∧
      Search.Stable s (stackPush s) (p.toNat+104) (p.toNat+160) := by
  have ho : vPushRun.res.obligs s := by
    simp only [Result.obligs,vPushRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hs]
    have hv (i : ℕ) (hi : i < 20) :
        accessValid (cell p 20 + word (2^64-160+8*i)) 8 = true := by
      rw [delta p hi.le];exact cell_valid hr hi
    exact ⟨hv 13 (by decide),
      hv 14 (by decide),
      hv 15 (by decide),
      hv 16 (by decide),
      hv 17 (by decide),
      hv 18 (by decide),
      hv 19 (by decide)⟩
  refine ⟨symRun_sound vPushRun vPush_at s hp ho,rfl,?_,?_,
    SymState.regsPreserved (st:=vPushRun.res.st) rfl _ _,push_saved hs,push_keep hs hr⟩
  · simp only [stackPush,Result.toState,SymState.toState_getReg,vPushRun.res,RegFile.get,
      E.eval,BinOp.eval,hs]
    exact (delta p (by decide : 0 ≤ 20)).trans (by simp [cell])
  · simp only [stackPush,Result.toState,SymState.toState_getReg,vPushRun.res,RegFile.get,
      E.eval,hs]

end Insert
end Search

namespace Search
open Init (word rowAddr row_valid row_offset)
namespace Insert

def setup (s : MachineState) := vSetupRun.res.toState s

structure RowInfo (s : MachineState) (t lo count : ℕ) (tip : Bool) : Prop where
  tree : s.getReg .x10 = word t
  kind : s.getMem (rowAddr t 4) = (if tip then 1#64 else 0#64)
  base : s.getMem (rowAddr t 5) = word lo
  size : s.getMem (rowAddr t 7) = word count
  tok : t < 1024
  limit : lo + count < 160000

def dataRegs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x14,.x15,.x16,.x17,.x28,.x30,.x31]

structure Data (s u : MachineState) (t lo count : ℕ) (tip : Bool) : Prop where
  pc : u.pc = if tip then 0x29d0 else 0x29e8
  regs : RegsPreserved dataRegs s u
  mem : u.mem = s.mem
  tree : u.getReg .x17 = rowAddr t 0
  tag : u.getReg .x16 = word t
  mask : u.getReg .x28 = 65535#64
  val : u.getReg .x7 = valBase
  loReg : u.getReg .x31 = word lo
  size : u.getReg .x30 = word count
  left : u.getReg .x15 = s.getReg .x11
  right : u.getReg .x14 = s.getReg .x12
  high : u.getReg .x5 = word (lo+count) <<< 32
  idx : u.getReg .x6 = word (lo+count)

theorem id_shift {i : ℕ} (hi : i < 160000) :
    (word i <<< 32) >>> 32 = word i := by
  rw [BitVec.toNat_eq,bv_shl_shr_toNat _ 32 (by decide),word,BitVec.toNat_ofNat]
  omega

theorem setup_steps {s : MachineState} {t lo count : ℕ} {tip : Bool}
    (hp : s.pc = 0x2980) (h : RowInfo s t lo count tip) :
    Steps keygenImage s 20 20 (setup s) ∧ Data s (setup s) t lo count tip := by
  have he : (setup s).getReg .x17 = rowAddr t 0 := by
    simp only [setup,Result.toState,SymState.toState_getReg,vSetupRun.res,RegFile.get,
      E.eval,BinOp.eval,h.tree]
    rw [add_comm];exact Init.address_math h.tok
  have hd (j : ℕ) : (word t <<< ((7#64).toNat % 64) - word t <<< ((4#64).toNat % 64)) +
      word (1246360 + 8*j) = rowAddr t j := by
    unfold word;rw [← bv_ofNat_add,← add_assoc,add_comm _ (BitVec.ofNat 64 1246360)]
    exact (congrArg (· + word (8*j)) (Init.address_math h.tok)).trans (row_offset _ _)
  have e4 : (word t <<< ((7#64).toNat % 64) - word t <<< ((4#64).toNat % 64)) +
      1246392#64 = rowAddr t 4 := hd 4
  have e5 : (word t <<< ((7#64).toNat % 64) - word t <<< ((4#64).toNat % 64)) +
      1246400#64 = rowAddr t 5 := hd 5
  have e7 : (word t <<< ((7#64).toNat % 64) - word t <<< ((4#64).toNat % 64)) +
      1246416#64 = rowAddr t 7 := hd 7
  have hi : word count + word lo = word (lo+count) := by rw [add_comm,word,word,bv_ofNat_add];rfl
  have ho : vSetupRun.res.obligs s := by
    simp only [Result.obligs,vSetupRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.tree]
    rw [e4,e7,e5]
    exact ⟨row_valid h.tok (by decide),row_valid h.tok (by decide),row_valid h.tok (by decide)⟩
  refine ⟨symRun_sound vSetupRun vSetup_at s hp ho,⟨?_,
    SymState.regsPreserved (st:=vSetupRun.res.st) rfl _ _,rfl,he,h.tree,rfl,rfl,?_,?_,rfl,rfl,?_,?_⟩⟩
  all_goals simp only [setup,Result.toState,SymState.toState_getReg,SymState.toState_pc,
    vSetupRun.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq,h.tree,e4,e5,e7,h.kind,h.base,h.size,hi]
  · cases tip <;> decide
  · rfl
  · exact id_shift h.limit


def entered (s : MachineState) := setup (stackPush s)

structure Call (s : MachineState) (p : Word) (t lo count : ℕ) (tip : Bool)
    : Prop extends RowInfo s t lo count tip where
  pc : s.pc = 0x295c
  sp : s.getReg .x2 = cell p 20
  space : room p 20
  above : 1361064 ≤ p.toNat
  link : Link (s.getReg .x1)

theorem saved_move {s v u : MachineState} {p : Word} (h : Saved s v p)
    (m : u.mem = v.mem) : Saved s u p := by
  simp only [Saved,MachineState.getMem,m];exact h

theorem stable_move {s v u : MachineState} {a b : ℕ} (h : Search.Stable s v a b)
    (m : u.mem = v.mem) : Search.Stable s u a b := fun q e => (congrFun m q).trans (h q e)

theorem enter_steps {s : MachineState} {p : Word} {t lo count : ℕ} {tip : Bool}
    (h : Call s p t lo count tip) :
    Steps keygenImage s 29 29 (entered s) ∧
      Data (stackPush s) (entered s) t lo count tip ∧
      (entered s).getReg .x2 = p ∧ (entered s).getReg .x8 = cell p 20 ∧
      Saved s (entered s) p ∧
      Search.Stable s (entered s) (p.toNat+104) (p.toNat+160) := by
  obtain ⟨st,hp,hs,hb,hr,hk,hm⟩ := push_steps h.sp h.space h.pc
  have hv (j : ℕ) (hj : j < 14) :
      (stackPush s).getMem (rowAddr t j) = s.getMem (rowAddr t j) := by
    apply hm
    have ha := h.above
    have ht := h.tok
    rw [Init.row_nat ht hj]
    omega
  have hl : RowInfo (stackPush s) t lo count tip :=
    ⟨(hr _ (by decide)).trans h.tree,(hv 4 (by decide)).trans h.kind,
      (hv 5 (by decide)).trans h.base,(hv 7 (by decide)).trans h.size,h.tok,h.limit⟩
  obtain ⟨su,hu⟩ := setup_steps hp hl
  exact ⟨st.trans su,hu,(hu.regs _ (by decide)).trans hs,(hu.regs _ (by decide)).trans hb,
    saved_move hk hu.mem,stable_move hm hu.mem⟩

end Insert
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

/-! Batch lookup of previously examined child pairs. -/

/-- 2 instructions, 2 ordinary cycles. -/
def pStepCode : List (BitVec 32) := [
  0x00269693#32, 0x00d906b3#32]

shrincs_block pStepRun := symRun {noAlias := true} pStepCode 0x2a68#64 2

theorem pStep_at : CodeAt keygenImage 0x2a68#64 pStepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pLoadCode : List (BitVec 32) := [
  0x0006e683#32]

shrincs_block pLoadRun := symRun {noAlias := true} pLoadCode 0x2a70#64 1

theorem pLoad_at : CodeAt keygenImage 0x2a70#64 pLoadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pDoneCode : List (BitVec 32) := [
  0x08068263#32]

shrincs_block pDoneRun := symRun {noAlias := true} pDoneCode 0x2a74#64 1

theorem pDone_at : CodeAt keygenImage 0x2a74#64 pDoneCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pLoCode : List (BitVec 32) := [
  0xfff6e8e3#32]

shrincs_block pLoRun := symRun {noAlias := true} pLoCode 0x2a78#64 1

theorem pLo_at : CodeAt keygenImage 0x2a78#64 pLoCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pHiCode : List (BitVec 32) := [
  0xfe66f6e3#32]

shrincs_block pHiRun := symRun {noAlias := true} pHiCode 0x2a7c#64 1

theorem pHi_at : CodeAt keygenImage 0x2a7c#64 pHiCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 4 instructions, 4 ordinary cycles. -/
def pAddrCode : List (BitVec 32) := [
  0x00369f13#32, 0x00569a13#32, 0x41ea0f33#32, 0x01e38f33#32]

shrincs_block pAddrRun := symRun {noAlias := true} pAddrCode 0x2a80#64 4

theorem pAddr_at : CodeAt keygenImage 0x2a80#64 pAddrCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pReadLCode : List (BitVec 32) := [
  0x010f6a03#32]

shrincs_block pReadLRun := symRun {noAlias := true} pReadLCode 0x2a90#64 1

theorem pReadL_at : CodeAt keygenImage 0x2a90#64 pReadLCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def pCmpLCode : List (BitVec 32) := [
  0x003a1a93#32, 0x005a1a13#32, 0x415a0a33#32, 0x01438a33#32, 0x008a3a83#32,
  0x000a3a03#32, 0x01dacab3#32, 0x00ba4a33#32, 0x015a6a33#32, 0xfa0a18e3#32]

shrincs_block pCmpLRun := symRun {noAlias := true} pCmpLCode 0x2a94#64 10

theorem pCmpL_at : CodeAt keygenImage 0x2a94#64 pCmpLCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pReadRCode : List (BitVec 32) := [
  0x014f6a03#32]

shrincs_block pReadRRun := symRun {noAlias := true} pReadRCode 0x2abc#64 1

theorem pReadR_at : CodeAt keygenImage 0x2abc#64 pReadRCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 10 instructions, 10 ordinary cycles. -/
def pCmpRCode : List (BitVec 32) := [
  0x003a1a93#32, 0x005a1a13#32, 0x415a0a33#32, 0x01438a33#32, 0x008a3a83#32,
  0x000a3a03#32, 0x00aacab3#32, 0x00ca4a33#32, 0x015a6a33#32, 0xf80a12e3#32]

shrincs_block pCmpRRun := symRun {noAlias := true} pCmpRCode 0x2ac0#64 10

theorem pCmpR_at : CodeAt keygenImage 0x2ac0#64 pCmpRCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pNewLCode : List (BitVec 32) := [
  0x00ff2823#32]

shrincs_block pNewLRun := symRun {noAlias := true} pNewLCode 0x2ae8#64 1

theorem pNewL_at : CodeAt keygenImage 0x2ae8#64 pNewLCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pNewRCode : List (BitVec 32) := [
  0x00ef2a23#32]

shrincs_block pNewRRun := symRun {noAlias := true} pNewRCode 0x2aec#64 1

theorem pNewR_at : CodeAt keygenImage 0x2aec#64 pNewRCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def pHitCode : List (BitVec 32) := [
  0x00068313#32, 0x2180006f#32]

shrincs_block pHitRun := symRun {noAlias := true} pHitCode 0x2af0#64 2

theorem pHit_at : CodeAt keygenImage 0x2af0#64 pHitCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

namespace Search
open Init (word)
namespace Pairs

theorem roomNext : room32 6001064 160000 := by unfold room32;decide

structure Params where
  lo : ℕ
  hi : ℕ
  x : Word
  y : Word
  z : Word
  w : Word

structure Env (s : MachineState) (a : Params) : Prop where
  lo : s.getReg .x31 = word a.lo
  hi : s.getReg .x6 = word a.hi
  base : s.getReg .x7 = valBase
  next : s.getReg .x18 = word 6001064
  x : s.getReg .x11 = a.x
  y : s.getReg .x29 = a.y
  z : s.getReg .x12 = a.z
  w : s.getReg .x10 = a.w
  bounds : a.lo ≤ a.hi ∧ a.hi ≤ 160000

def temp : List Reg := [.x13,.x30,.x20,.x21]
structure Same (s u : MachineState) : Prop where
  regs : RegsPreserved temp s u
  mem : ∀ p, u.getMem p = s.getMem p

theorem Same.refl (s : MachineState) : Same s s :=
  ⟨RegsPreserved.refl _ _,fun _ => rfl⟩

theorem Same.trans {s u v : MachineState} (h : Same s u) (g : Same u v) : Same s v :=
  ⟨h.regs.trans g.regs (fun _ e => e) (fun _ e => e),fun p => (g.mem p).trans (h.mem p)⟩

theorem Env.move {s u : MachineState} {a : Params} (h : Env s a) (g : Same s u) : Env u a :=
  ⟨(g.regs _ (by decide)).trans h.lo,(g.regs _ (by decide)).trans h.hi,
    (g.regs _ (by decide)).trans h.base,(g.regs _ (by decide)).trans h.next,
    (g.regs _ (by decide)).trans h.x,(g.regs _ (by decide)).trans h.y,
    (g.regs _ (by decide)).trans h.z,(g.regs _ (by decide)).trans h.w,h.bounds⟩

theorem Same.links {s u : MachineState} {b : ℕ} {is : List ℕ}
    (h : Same s u) (g : Links s b is) : Links u b is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    rw [Links] at g ⊢
    exact ⟨g.1,g.2.1,by rw [MachineState.getWord32,h.mem];exact g.2.2.1,ih g.2.2.2⟩


def loopPC (is : List ℕ) : Word := if is = [] then 0x2af8 else 0x2a78

theorem follow {s : MachineState} {a : Params} {i : ℕ} {is : List ℕ} (h : Env s a)
    (hp : s.pc = 0x2a68) (hj : s.getReg .x13 = word i) (hl : Links s 6001064 (i::is)) :
    ∃ u, Steps keygenImage s 4 4 u ∧ Same s u ∧ u.pc = loopPC is ∧
      u.getReg .x13 = word (headId is) := by
  let v := pStepRun.res.toState s
  have st : Steps keygenImage s 2 2 v := symRun_sound pStepRun pStep_at s hp (by trivial)
  have hs : Same s v := ⟨SymState.regsPreserved (st:=pStepRun.res.st) rfl _ _,fun _ => rfl⟩
  have hx : v.getReg .x13 = ptr32 6001064 i := by
    simp only [v,Result.toState,SymState.toState_getReg,pStepRun.res,RegFile.get,
      E.eval,BinOp.eval,hj,h.next]
    exact index_shift _ _
  have hf : fetch keygenImage v = some (.base (.LWU .x13 .x13 0)) :=
    CodeAt.fetch_at pLoad_at 0 0x0006e683#32 rfl v rfl
  have hw := link_word (hs.links hl)
  rw [Links] at hl
  let w := (v.setReg .x13 (word (headId is))).setPC 0x2a74
  have sv : Steps keygenImage v 1 1 w := by
    have ht := lwu_step hf hx (ptr32_valid roomNext hl.2.1)
    rw [hw] at ht
    exact ht
  have hv : Same v w := by
    refine ⟨?_,fun _ => rfl⟩
    intro r hr
    cases r <;> simp [temp] at hr <;> rfl
  have sw := symRun_sound pDoneRun pDone_at w rfl (by trivial)
  have hw' : Same w (pDoneRun.res.toState w) :=
    ⟨SymState.regsPreserved (st:=pDoneRun.res.st) rfl _ _,fun _ => rfl⟩
  refine ⟨_,st.trans (sv.trans sw),hs.trans (hv.trans hw'),?_,rfl⟩
  have he : w.getReg .x13 = 0#64 ↔ is = [] := by
    have hn := head_bounded hl.2.2.2
    rw [show w.getReg .x13 = word (headId is) from rfl,← zero_head hl.2.2.2,word,
      BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  simp only [Result.toState,SymState.toState_pc,pDoneRun.res,E.eval,CmpOp.eval,
    beq_iff_eq,he,loopPC]
  rfl


def child (s : MachineState) (i : ℕ) (b : Bool) :=
  (s.getWord32 (childPtr i b)).toNat

def valid (s : MachineState) (i : ℕ) := ∀ b, child s i b < 160000

def equalAt (s : MachineState) (i : ℕ) (x y : Word) :=
  decide (s.getMem (valPtr i) = x ∧ s.getMem (valPtr i+8#64) = y)

def matchesPair (s : MachineState) (a : Params) (i : ℕ) :=
  equalAt s (child s i false) a.x a.y && equalAt s (child s i true) a.z a.w

theorem Same.child_eq {s u : MachineState} (h : Same s u) : child u = child s := by
  funext i b
  rw [child,MachineState.getWord32,h.mem];rfl

theorem Same.valid_eq {s u : MachineState} (h : Same s u) : valid u = valid s := by
  funext i
  simp only [valid,h.child_eq]

theorem Same.match_eq {s u : MachineState} (h : Same s u) : matchesPair u = matchesPair s := by
  funext a i
  simp only [matchesPair,h.child_eq,equalAt,h.mem]

theorem lwu_offset {img : Image} {s : MachineState} {r d : Reg} {a : Word} {off : BitVec 12}
    (hf : fetch img s = some (.base (.LWU d r off))) (ha : s.getReg r + signExtend12 off = a)
    (hv : accessValid a 4 = true) :
    Steps img s 1 1 ((s.setReg d ((s.getWord32 a).zeroExtend 64)).setPC (s.pc+4#64)) := by
  have he : ordinaryStep s (.base (.LWU d r off)) =
      some ((s.setReg d ((s.getWord32 a).zeroExtend 64)).setPC (s.pc+4#64)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ha,hv]
    rfl
  exact Steps.step hf he (Steps.refl _)

theorem child_word (s : MachineState) (i : ℕ) (b : Bool) :
    (s.getWord32 (childPtr i b)).zeroExtend 64 = word (child s i b) := by
  rw [BitVec.toNat_eq,BitVec.toNat_setWidth,word,BitVec.toNat_ofNat];rfl

end Pairs
end Search

namespace Search
open Init (word)
namespace Pairs


theorem at_value {s : MachineState} {a : Params} {i : ℕ} (h : Env s a)
    (hp : s.pc = 0x2a80) (hj : s.getReg .x13 = word i) :
    ∃ u, Steps keygenImage s 4 4 u ∧ Same s u ∧ u.pc = 0x2a90 ∧
      u.getReg .x30 = valPtr i ∧ u.getReg .x13 = word i := by
  refine ⟨_,symRun_sound pAddrRun pAddr_at s hp (by trivial),
    ⟨SymState.regsPreserved (st:=pAddrRun.res.st) rfl _ _,fun _ => rfl⟩,rfl,?_,hj⟩
  simp only [Result.toState,SymState.toState_getReg,pAddrRun.res,RegFile.get,E.eval,
    BinOp.eval,hj,h.base]
  exact val_index i

theorem checkL {s : MachineState} {a : Params} {i : ℕ}
    (h : Env s a) (hp : s.pc = 0x2a90) (hj : s.getReg .x13 = word i)
    (ha : s.getReg .x30 = valPtr i) (hi : i < 160000) (hl : valid s i) :
    ∃ u, Steps keygenImage s 11 11 u ∧ Same s u ∧
      u.pc = (if equalAt s (child s i false) a.x a.y then 0x2abc else 0x2a68) ∧
      u.getReg .x30 = valPtr i ∧ u.getReg .x13 = word i := by
  have hf : fetch keygenImage s = some (.base (.LWU .x20 .x30 16)) :=
    CodeAt.fetch_at pReadL_at 0 0x010f6a03#32 rfl s hp
  let v := (s.setReg .x20 (word (child s i false))).setPC 0x2a94
  have st : Steps keygenImage s 1 1 v := by
    have ht := lwu_offset hf (by rw [ha];rfl) (valid_child hi false)
    rw [child_word,hp] at ht
    exact ht
  have hv : Same s v := by
    refine ⟨?_,fun _ => rfl⟩
    intro r hr
    cases r <;> simp [temp] at hr <;> rfl
  have he : v.getReg .x7 + ((v.getReg .x20 <<< ((5#64).toNat % 64)) -
      (v.getReg .x20 <<< ((3#64).toNat % 64))) = valPtr (child s i false) := by
    rw [(h.move hv).base];exact val_index _
  have ho : pCmpLRun.res.obligs v := by
    simp only [Result.obligs,pCmpLRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,he,show 0#64 = (0:Word) by rfl,add_zero]
    exact valid_pair (hl false)
  have hu : Same v (pCmpLRun.res.toState v) :=
    ⟨SymState.regsPreserved (st:=pCmpLRun.res.st) rfl _ _,fun _ => rfl⟩
  refine ⟨_,st.trans (symRun_sound pCmpLRun pCmpL_at v rfl ho),hv.trans hu,?_,ha,hj⟩
  simp only [Result.toState,SymState.toState_pc,pCmpLRun.res,E.eval,BinOp.eval,CmpOp.eval,
    he,(h.move hv).x,(h.move hv).y,bne_iff_ne,ne_eq,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,
    equalAt,decide_eq_true_eq,hv.mem]
  split <;> rename_i hh
  · rfl
  · rw [if_pos (not_not.mp hh)];rfl

theorem checkR {s : MachineState} {a : Params} {i : ℕ}
    (h : Env s a) (hp : s.pc = 0x2abc) (hj : s.getReg .x13 = word i)
    (ha : s.getReg .x30 = valPtr i) (hi : i < 160000) (hl : valid s i) :
    ∃ u, Steps keygenImage s 11 11 u ∧ Same s u ∧
      u.pc = (if equalAt s (child s i true) a.z a.w then 0x2ae8 else 0x2a68) ∧
      u.getReg .x30 = valPtr i ∧ u.getReg .x13 = word i := by
  have hf : fetch keygenImage s = some (.base (.LWU .x20 .x30 20)) :=
    CodeAt.fetch_at pReadR_at 0 0x014f6a03#32 rfl s hp
  let v := (s.setReg .x20 (word (child s i true))).setPC 0x2ac0
  have st : Steps keygenImage s 1 1 v := by
    have ht := lwu_offset hf (by rw [ha];rfl) (valid_child hi true)
    rw [child_word,hp] at ht
    exact ht
  have hv : Same s v := by
    refine ⟨?_,fun _ => rfl⟩
    intro r hr
    cases r <;> simp [temp] at hr <;> rfl
  have he : v.getReg .x7 + ((v.getReg .x20 <<< ((5#64).toNat % 64)) -
      (v.getReg .x20 <<< ((3#64).toNat % 64))) = valPtr (child s i true) := by
    rw [(h.move hv).base];exact val_index _
  have ho : pCmpRRun.res.obligs v := by
    simp only [Result.obligs,pCmpRRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,he,show 0#64 = (0:Word) by rfl,add_zero]
    exact valid_pair (hl true)
  have hu : Same v (pCmpRRun.res.toState v) :=
    ⟨SymState.regsPreserved (st:=pCmpRRun.res.st) rfl _ _,fun _ => rfl⟩
  refine ⟨_,st.trans (symRun_sound pCmpRRun pCmpR_at v rfl ho),hv.trans hu,?_,ha,hj⟩
  simp only [Result.toState,SymState.toState_pc,pCmpRRun.res,E.eval,BinOp.eval,CmpOp.eval,
    he,(h.move hv).z,(h.move hv).w,bne_iff_ne,ne_eq,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,
    equalAt,decide_eq_true_eq,hv.mem]
  split <;> rename_i hh
  · rfl
  · rw [if_pos (not_not.mp hh)];rfl



theorem check_both {s : MachineState} {a : Params} {i : ℕ}
    (h : Env s a) (hp : s.pc = 0x2a80) (hj : s.getReg .x13 = word i)
    (hi : i < 160000) (hl : valid s i) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 26 ∧ Same s u ∧
      u.pc = (if matchesPair s a i then 0x2ae8 else 0x2a68) ∧
      u.getReg .x30 = valPtr i ∧ u.getReg .x13 = word i := by
  obtain ⟨v,sv,hv,pv,av,jv⟩ := at_value h hp hj
  obtain ⟨w,sw,hw,pw,aw,jw⟩ := checkL (h.move hv) pv jv av hi (by rw [hv.valid_eq];exact hl)
  rw [hv.child_eq,equalAt,hv.mem,hv.mem] at pw
  have hs := hv.trans hw
  rw [matchesPair,equalAt]
  by_cases he : s.getMem (valPtr (child s i false)) = a.x ∧
      s.getMem (valPtr (child s i false)+8#64) = a.y
  · rw [decide_eq_true he,if_pos rfl] at pw
    obtain ⟨u,su,hu,pu,au,ju⟩ := checkR (h.move hs) pw jw aw hi (by rw [hs.valid_eq];exact hl)
    rw [hs.child_eq,equalAt,hs.mem,hs.mem] at pu
    rw [decide_eq_true he,Bool.true_and]
    exact ⟨_,_,sv.trans (sw.trans su),by decide,hs.trans hu,pu,au,ju⟩
  · rw [decide_eq_false he,if_neg (by decide : false ≠ true)] at pw
    rw [decide_eq_false he,Bool.false_and]
    exact ⟨_,_,sv.trans sw,by decide,hs,pw,aw,jw⟩

end Pairs
end Search

namespace Search
open Init (word)
namespace Pairs

def localId (a : Params) (i : ℕ) : Bool := decide (a.lo ≤ i ∧ i < a.hi)
def twin (s : MachineState) (a : Params) (i : ℕ) := localId a i && matchesPair s a i

def fee (a : Params) (i : ℕ) :=
  if i < a.lo then 5 else if i < a.hi then 32 else 6

def resultPC (s : MachineState) (a : Params) (i : ℕ) : Word :=
  if twin s a i then 0x2ae8 else 0x2a68

theorem Same.twin_eq {s u : MachineState} {a : Params} (h : Same s u) : twin u a = twin s a := by
  funext i
  rw [twin,twin,h.match_eq]

def lowTest (s : MachineState) := pLoRun.res.toState s
def highTest (s : MachineState) := pHiRun.res.toState (lowTest s)

theorem visit {s : MachineState} {a : Params} {i : ℕ} (h : Env s a)
    (hp : s.pc = 0x2a78) (hj : s.getReg .x13 = word i) (hi : i < 160000)
    (hv : localId a i = true → valid s i) :
    ∃ u k, Steps keygenImage s k k u ∧ k+4 ≤ fee a i ∧ Same s u ∧
      u.pc = resultPC s a i ∧ u.getReg .x13 = word i ∧
      (twin s a i = true → u.getReg .x30 = valPtr i) := by
  have hl := index_lt hi.le (h.bounds.1.trans h.bounds.2)
  have hh := index_lt hi.le h.bounds.2
  have st := symRun_sound pLoRun pLo_at s hp (by trivial)
  have ls : Same s (lowTest s) :=
    ⟨SymState.regsPreserved (st:=pLoRun.res.st) rfl _ _,fun _ => rfl⟩
  have pc : (lowTest s).pc = if i < a.lo then 0x2a68 else 0x2a7c := by
    simp only [lowTest,Result.toState,SymState.toState_pc,pLoRun.res,E.eval,
      CmpOp.eval,h.lo,hj,hl]
    rfl
  by_cases lt : i < a.lo
  · refine ⟨_,_,st,by rw [fee,if_pos lt];decide,ls,?_,hj,by simp [twin,localId,lt]⟩
    rw [if_pos lt] at pc
    rw [resultPC,if_neg (by simp [twin,localId,lt])]
    exact pc
  rw [if_neg lt] at pc
  have su := symRun_sound pHiRun pHi_at _ pc (by trivial)
  have hs : Same s (highTest s) := ls.trans
    ⟨SymState.regsPreserved (st:=pHiRun.res.st) rfl _ _,fun _ => rfl⟩
  have ph : (highTest s).pc = if i < a.hi then 0x2a80 else 0x2a68 := by
    have hj' : (lowTest s).getReg .x13 = word i := hj
    have he : (lowTest s).getReg .x6 = word a.hi := h.hi
    simp only [highTest,Result.toState,SymState.toState_pc,pHiRun.res,E.eval,
      CmpOp.eval,he,hj',Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hh]
    by_cases e : i < a.hi
    · rw [if_neg (not_not.mpr e),if_pos e];rfl
    · rw [if_pos e,if_neg e];rfl
  by_cases he : i < a.hi
  · rw [if_pos he] at ph
    have hloc : localId a i = true := decide_eq_true ⟨not_lt.mp lt,he⟩
    obtain ⟨v,n,sv,hk,hv',hvpc,hva,hvj⟩ := check_both (i:=i) (h.move hs) ph hj hi
      (by rw [hs.valid_eq];exact hv hloc)
    refine ⟨_,_,st.trans (su.trans sv),by rw [fee,if_neg lt,if_pos he];change 1+(1+n)+4 ≤ 32;omega,
      hs.trans hv',?_,hvj,fun _ => hva⟩
    rw [resultPC,← hs.twin_eq,twin,hloc,Bool.true_and]
    exact hvpc
  · rw [if_neg he] at ph
    refine ⟨_,_,st.trans su,by rw [fee,if_neg lt,if_neg he];decide,hs,?_,hj,by simp [twin,localId,he]⟩
    rw [resultPC,if_neg (by simp [twin,localId,he])]
    exact ph


def endPC (q : Option ℕ) : Word := if q.isSome then 0x2ae8 else 0x2af8


def charge (s : MachineState) (a : Params) : List ℕ → ℕ
  | [] => 0
  | i::is => fee a i + if twin s a i then 0 else charge s a is

theorem Same.charge_eq {s u : MachineState} {a : Params} {is : List ℕ}
    (h : Same s u) : charge u a is = charge s a is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [charge,charge,ih,h.twin_eq]

def FoundAt (u : MachineState) (q : Option ℕ) :=
  u.pc = endPC q ∧ ∀ i, q = some i → u.getReg .x13 = word i ∧ u.getReg .x30 = valPtr i

def children (s : MachineState) (a : Params) (is : List ℕ) :=
  ∀ i ∈ is, localId a i = true → valid s i

theorem scan {s : MachineState} {a : Params} {is : List ℕ} (h : Env s a)
    (hp : s.pc = loopPC is) (hj : s.getReg .x13 = word (headId is))
    (hl : Links s 6001064 is) (hc : children s a is) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ charge s a is ∧ Same s u ∧
      FoundAt u (is.find? (twin s a)) := by
  induction is generalizing s with
  | nil => exact ⟨_,_,Steps.refl _,le_rfl,Same.refl _,hp,fun i hi => nomatch hi⟩
  | cons i is ih =>
    have hv := hl
    rw [Links] at hv
    obtain ⟨u,k,st,hk,hu,pu,ju,au⟩ := visit (i:=i) h hp hj hv.2.1 (hc i (by simp))
    rw [resultPC] at pu
    rw [List.find?_cons,charge]
    by_cases ht : twin s a i = true
    · rw [if_pos ht] at pu
      rw [if_pos ht,ht]
      refine ⟨u,k,st,by omega,hu,pu,?_⟩
      intro j he
      change some i = some j at he
      cases he
      exact ⟨ju,au ht⟩
    · rw [if_neg ht] at pu
      rw [if_neg ht,Bool.eq_false_iff.mpr ht]
      obtain ⟨v,sv,hv',pv,jv⟩ := follow (h.move hu) pu ju (hu.links hl)
      have hh := hu.trans hv'
      have hh' : children v a is := by
        intro z hz
        rw [hh.valid_eq]
        exact hc z (List.mem_cons_of_mem _ hz)
      obtain ⟨w,m,sw,hm,hw,pw⟩ := ih (h.move hh) pv jv (hh.links hv.2.2.2) hh'
      rw [hh.twin_eq] at pw
      rw [hh.charge_eq] at hm
      exact ⟨w,_,st.trans (sv.trans sw),by omega,hh.trans hw,pw⟩

def tested (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | i::is => if pred i then 1 else 1 + tested pred is

def past (a : Params) (i : ℕ) := decide (i < a.lo)
def future (a : Params) (i : ℕ) := decide (a.hi ≤ i)

theorem charge_le (s : MachineState) (a : Params) (ha : a.lo ≤ a.hi) (is : List ℕ) :
    charge s a is ≤ 5*(is.filter (past a)).length +
      32*tested (matchesPair s a) (is.filter (localId a)) + 6*(is.filter (future a)).length := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    rw [charge,fee,twin,List.filter_cons,List.filter_cons,List.filter_cons]
    by_cases he : i < a.lo
    · simp only [if_pos he,show localId a i = false by simp [localId,he],
        show past a i = true by simp [past,he],show future a i = false by simp [future];omega,
        Bool.false_and,Bool.false_eq_true,if_false,if_true,List.length_cons]
      omega
    rw [if_neg he]
    have hp : past a i = false := decide_eq_false he
    by_cases ht : i < a.hi
    · have hl : localId a i = true := decide_eq_true ⟨not_lt.mp he,ht⟩
      have hf : future a i = false := decide_eq_false (not_le.mpr ht)
      simp only [if_pos ht,hp,hl,hf,Bool.true_and,Bool.false_eq_true,if_false,if_true,tested]
      split <;> omega
    · have hl : localId a i = false := by simp [localId,ht]
      have hf : future a i = true := decide_eq_true (not_lt.mp ht)
      simp only [if_neg ht,hp,hl,hf,Bool.false_and,Bool.false_eq_true,if_false,if_true,List.length_cons]
      omega


def key (a : Params) : Node × Node := (registers a.x a.y 0,registers a.z a.w 0)

def pairAt (s : MachineState) (i : ℕ) : Node × Node :=
  let value := fun j => registers (s.getMem (valPtr j)) (s.getMem (valPtr j+8#64)) 0
  (value (child s i false), value (child s i true))

theorem word_pair_eq (x y z w : Word) :
    registers x y 0 = registers z w 0 ↔ x = z ∧ y = w := by
  have hv (u v : Word) : (registers u v 0).toNat = u.toNat + v.toNat*2^64 := by
    have hh : (FtsVerify.Triple.mk u v 0).Holds (registers u v 0) := ⟨rfl,by change (0:Word).toNat < 2;decide⟩
    simpa using FtsVerify.Triple.value hh
  rw [BitVec.toNat_eq,hv,hv,BitVec.toNat_eq (x:=x),BitVec.toNat_eq (x:=y)]
  have := x.isLt
  have := z.isLt
  omega

theorem match_spec (s : MachineState) (a : Params) (i : ℕ) :
    matchesPair s a i = true ↔ pairAt s i = key a := by
  simp only [matchesPair,equalAt,Bool.and_eq_true,decide_eq_true_eq,
    pairAt,key,Prod.mk.injEq,word_pair_eq]

theorem tested_eq (s : MachineState) (a : Params) (is : List ℕ) :
    tested (matchesPair s a) is = Replay.visits (key a) (is.map (pairAt s)) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [tested,List.map_cons,Replay.visits,match_spec,ih]

theorem charge_bound {L j : ℕ} {m : List Replay.Entry} {ps : List (Node × Node)}
    {pre post : Budget.Profile} {side : Bool} {b : ℕ} {is : List ℕ}
    {s : MachineState} {a : Params} (ha : a.lo ≤ a.hi)
    (probe : Replay.Probe L j m (key a::ps))
    (g : Node × Node → Bool) (hg : g (key a) = true)
    (view : (is.filter (localId a)).map (pairAt s) = (m.map Prod.fst).reverse.filter g)
    (earlier : (is.filter (past a)).length ≤ Budget.compatible side b pre.tags)
    (later : 2*(is.filter (future a)).length ≤ Budget.compatible side b post.tags) :
    charge s a is ≤ Budget.mapFixed pre post side b + 32*Budget.localLimit L j := by
  apply (charge_le s a ha is).trans
  apply Budget.pair_charge earlier _ later
  rw [tested_eq,view]
  exact (Replay.visits_filter _ g hg _).trans probe.bound

end Pairs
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

/-! Rebinding or allocating a pair record. -/
namespace Search
open Init (word)
namespace Pairs


/-- A cache hit rebinds only the child identifiers, preserving the node value. -/
theorem hit_steps {s : MachineState} {i : ℕ} (hp : s.pc = 0x2ae8)
    (hi : i < 160000) (hj : s.getReg .x13 = word i) (ha : s.getReg .x30 = valPtr i) :
    ∃ u, Steps keygenImage s 4 4 u ∧ u.pc = 0x2d0c ∧ u.getReg .x6 = word i ∧
      RegsPreserved [.x6] s u ∧
      u.mem = (setChildren s i (s.getReg .x15) (s.getReg .x14)).mem := by
  have hf : fetch keygenImage s = some (.base (.SW .x30 .x15 16)) :=
    CodeAt.fetch_at pNewL_at 0 0x00ff2823#32 rfl s hp
  have sv := sw_step hf (by rw [ha];rfl) rfl (valid_child hi false)
  rw [hp] at sv
  let v := (s.setWord32 (childPtr i false) ((s.getReg .x15).truncate 32)).setPC 0x2aec
  have hg : fetch keygenImage v = some (.base (.SW .x30 .x14 20)) :=
    CodeAt.fetch_at pNewR_at 0 0x00ef2a23#32 rfl v rfl
  have hv : v.getReg .x30 = valPtr i := ha
  have sw := sw_step hg (by rw [hv];rfl) rfl (valid_child hi true)
  let w := (v.setWord32 (childPtr i true) ((s.getReg .x14).truncate 32)).setPC 0x2af0
  have su := symRun_sound pHitRun pHit_at w rfl (by trivial)
  refine ⟨_,sv.trans (sw.trans su),rfl,hj,?_,rfl⟩
  intro r hr
  cases r <;> simp at hr <;> rfl

def changed : List Reg := .x6 :: temp

theorem rebind {s : MachineState} {a : Params} {is : List ℕ} {i : ℕ} (h : Env s a)
    (hp : s.pc = loopPC is) (hj : s.getReg .x13 = word (headId is))
    (hl : Links s 6001064 is) (hc : children s a is)
    (hit : is.find? (twin s a) = some i) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ charge s a is + 4 ∧
      u.pc = 0x2d0c ∧ u.getReg .x6 = word i ∧ RegsPreserved changed s u ∧
      u.mem = (setChildren s i (s.getReg .x15) (s.getReg .x14)).mem := by
  obtain ⟨v,n,sv,hn,hv,pv,gv⟩ := scan h hp hj hl hc
  obtain ⟨jv,av⟩ := gv i hit
  rw [hit] at pv
  have he := List.find?_some hit
  simp only [twin,Bool.and_eq_true,localId,decide_eq_true_eq] at he
  obtain ⟨u,su,pu,ju,ru,mu⟩ := hit_steps pv (he.1.2.trans_le h.bounds.2) jv av
  refine ⟨_,_,sv.trans su,by omega,pu,ju,hv.regs.trans ru
    (fun _ e => List.mem_cons_of_mem _ e) ?_,mu.trans ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    exact List.mem_cons.mpr (Or.inl hr)
  · rw [hv.regs _ (by decide),hv.regs _ (by decide)]
    have hm : v.mem = s.mem := funext hv.mem
    simp only [setChildren,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]


end Pairs
end Search

/-- 5 instructions, 5 ordinary cycles. -/
def pMissCode : List (BitVec 32) := [
  0x00000f13#32, 0x01e2d693#32, 0x0188ba03#32, 0x0108bf83#32, 0x00d906b3#32]

shrincs_block pMissRun := symRun {noAlias := true} pMissCode 0x2af8#64 5

theorem pMiss_at : CodeAt keygenImage 0x2af8#64 pMissCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pChainCode : List (BitVec 32) := [
  0x0136a023#32]

shrincs_block pChainRun := symRun {noAlias := true} pChainCode 0x2b0c#64 1

theorem pChain_at : CodeAt keygenImage 0x2b0c#64 pChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pFirstCode : List (BitVec 32) := [
  0x0064a023#32]

shrincs_block pFirstRun := symRun {noAlias := true} pFirstCode 0x2b10#64 1

theorem pFirst_at : CodeAt keygenImage 0x2b10#64 pFirstCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def pLeaveCode : List (BitVec 32) := [
  0x00030693#32, 0x0580006f#32]

shrincs_block pLeaveRun := symRun {noAlias := true} pLeaveCode 0x2b14#64 2

theorem pLeave_at : CodeAt keygenImage 0x2b14#64 pLeaveCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
namespace Search
open Init (word)
namespace Pairs

open Init (rowAddr row_offset row_valid)

theorem roomHead : room32 722072 65536 := by unfold room32;decide

def hash (a : Params) (t : ℕ) := (a.x.toNat + 293*a.z.toNat + 37*t) % 65536

theorem hash_lt (a : Params) (t : ℕ) : hash a t < 65536 := Nat.mod_lt _ (by decide)

theorem hash_index (a : Params) (t : ℕ) :
    (a.x + word t * 37#64 + a.z * 293#64) &&& 65535#64 = word (hash a t) := by
  rw [BitVec.toNat_eq,BitVec.toNat_and,show (65535#64).toNat = 2^16-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,
    BitVec.toNat_mul,show (37#64).toNat = 37 by rfl,show (293#64).toNat = 293 by rfl,
    word,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat,hash]
  omega

theorem next_index {i : ℕ} (hi : i < 160000) :
    word 6001064 + ((word i <<< 32) >>> 30) = ptr32 6001064 i := by
  simp only [word,ptr32,BitVec.toNat_eq,BitVec.toNat_add,BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  omega

structure Header (s : MachineState) (t i z j : ℕ) : Prop where
  row : s.getReg .x17 = rowAddr t 0
  next : s.getReg .x18 = word 6001064
  first : s.getReg .x9 = ptr32 722072 z
  old : s.getReg .x19 = word j
  high : s.getReg .x5 = word i <<< 32
  idx : s.getReg .x6 = word i
  tok : t < 1024
  iok : i < 160000
  zok : z < 65536

def written : List Reg := [.x13,.x20,.x30,.x31]

theorem miss_steps {s : MachineState} {t i z j : ℕ} (h : Header s t i z j)
    (hp : s.pc = 0x2af8) :
    ∃ u, Steps keygenImage s 9 9 u ∧ u.pc = 0x2b70 ∧
      u.getReg .x13 = word i ∧ u.getReg .x20 = s.getMem (rowAddr t 3) ∧
      u.getReg .x31 = s.getMem (rowAddr t 2) ∧ u.getReg .x30 = 0 ∧
      RegsPreserved written s u ∧ u.mem = (prepend s 6001064 722072 i z j).mem := by
  have e3 : s.getReg .x17 + 24#64 = rowAddr t 3 := by rw [h.row];exact row_offset _ 3
  have e2 : s.getReg .x17 + 16#64 = rowAddr t 2 := by rw [h.row];exact row_offset _ 2
  let v := pMissRun.res.toState s
  have st : Steps keygenImage s 5 5 v := symRun_sound pMissRun pMiss_at s hp (by
    simp only [Result.obligs,pMissRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e3,e2]
    exact ⟨row_valid h.tok (by decide),row_valid h.tok (by decide)⟩)
  have ha : v.getReg .x13 + signExtend12 0 = ptr32 6001064 i := by
    simp only [v,Result.toState,SymState.toState_getReg,pMissRun.res,RegFile.get,
      E.eval,BinOp.eval,h.next,h.high,show signExtend12 0 = (0:Word) by rfl,add_zero]
    exact next_index h.iok
  have hf : fetch keygenImage v = some (.base (.SW .x13 .x19 0)) :=
    CodeAt.fetch_at pChain_at 0 0x0136a023#32 rfl v rfl
  have sv := sw_step hf ha (show v.getReg .x19 = word j from h.old) (ptr32_valid roomNext h.iok)
  rw [trunc_word] at sv
  let w := (v.setWord32 (ptr32 6001064 i) (BitVec.ofNat 32 j)).setPC 0x2b10
  have hg : fetch keygenImage w = some (.base (.SW .x9 .x6 0)) :=
    CodeAt.fetch_at pFirst_at 0 0x0064a023#32 rfl w rfl
  have hb : w.getReg .x9 + signExtend12 0 = ptr32 722072 z := by
    change s.getReg .x9 + 0 = _;rw [add_zero,h.first]
  have sw := sw_step hg hb (show w.getReg .x6 = word i from h.idx) (ptr32_valid roomHead h.zok)
  rw [trunc_word] at sw
  let y := (w.setWord32 (ptr32 722072 z) (BitVec.ofNat 32 i)).setPC 0x2b14
  have sy := symRun_sound pLeaveRun pLeave_at y rfl (by trivial)
  have hv : v.getReg .x20 = s.getMem (rowAddr t 3) := by
    change s.getMem (s.getReg .x17 + 24#64) = _;rw [e3]
  have hu : v.getReg .x31 = s.getMem (rowAddr t 2) := by
    change s.getMem (s.getReg .x17 + 16#64) = _;rw [e2]
  refine ⟨_,st.trans (sv.trans (sw.trans sy)),rfl,h.idx,hv,hu,rfl,?_,rfl⟩
  intro r hr
  cases r <;> simp [written] at hr <;> rfl

end Pairs
end Search

/-- 14 instructions, 14 ordinary cycles. -/
def pValueCode : List (BitVec 32) := [
  0x02079513#32, 0x01d55593#32, 0x01b55513#32, 0x40b50533#32, 0x00a38533#32,
  0x00053583#32, 0x02071613#32, 0x01d65e93#32, 0x01b65613#32, 0x41d60633#32,
  0x00c38f33#32, 0x000f3603#32, 0x00853e83#32, 0x008f3503#32]

shrincs_block pValueRun := symRun {noAlias := true} pValueCode 0x29e8#64 14

theorem pValue_at : CodeAt keygenImage 0x29e8#64 pValueCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 11 instructions, 17 ordinary cycles. -/
def pHashCode : List (BitVec 32) := [
  0x12500f13#32, 0x03e60f33#32, 0x02500493#32, 0x029804b3#32, 0x009584b3#32,
  0x01e48f33#32, 0x01cf7f33#32, 0x002f1f13#32, 0x000b04b7#32, 0x49848493#32,
  0x01e484b3#32]

shrincs_block pHashRun := symRun {noAlias := true} pHashCode 0x2a20#64 11

theorem pHash_at : CodeAt keygenImage 0x2a20#64 pHashCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pHeadCode : List (BitVec 32) := [
  0x0004e983#32]

shrincs_block pHeadRun := symRun {noAlias := true} pHeadCode 0x2a4c#64 1

theorem pHead_at : CodeAt keygenImage 0x2a4c#64 pHeadCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 3 instructions, 3 ordinary cycles. -/
def pBatchCode : List (BitVec 32) := [
  0x005b9937#32, 0x1a890913#32, 0x0a068063#32]

shrincs_block pBatchRun := symRun {noAlias := true} pBatchCode 0x2a50#64 3

theorem pBatch_at : CodeAt keygenImage 0x2a50#64 pBatchCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 1 instruction, 1 ordinary cycle. -/
def pTestCode : List (BitVec 32) := [
  0x08098e63#32]

shrincs_block pTestRun := symRun {noAlias := true} pTestCode 0x2a5c#64 1

theorem pTest_at : CodeAt keygenImage 0x2a5c#64 pTestCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)

/-- 2 instructions, 2 ordinary cycles. -/
def pBeginCode : List (BitVec 32) := [
  0x00098693#32, 0x0140006f#32]

shrincs_block pBeginRun := symRun {noAlias := true} pBeginCode 0x2a60#64 2

theorem pBegin_at : CodeAt keygenImage 0x2a60#64 pBeginCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) (by decide +kernel)
namespace Search
open Init (word)
namespace Pairs

open Init (rowAddr)

def readPair (s : MachineState) := pValueRun.res.toState s
def loadedRegs : List Reg := [.x10,.x11,.x12,.x29,.x30]

def inputs (s : MachineState) (lo hi : ℕ) : Params :=
  let l := valPtr (firstId (s.getReg .x15))
  let r := valPtr (firstId (s.getReg .x14))
  ⟨lo,hi,s.getMem l,s.getMem (l+8#64),s.getMem r,s.getMem (r+8#64)⟩

structure Values (s : MachineState) (a : Params) : Prop where
  x : s.getReg .x11 = a.x
  y : s.getReg .x29 = a.y
  z : s.getReg .x12 = a.z
  w : s.getReg .x10 = a.w

theorem value_steps {s : MachineState} (hp : s.pc = 0x29e8) (hb : s.getReg .x7 = valBase)
    (hl : firstId (s.getReg .x15) < 160000) (hr : firstId (s.getReg .x14) < 160000)
    (lo hi : ℕ) :
    Steps keygenImage s 14 14 (readPair s) ∧ (readPair s).pc = 0x2a20 ∧
      RegsPreserved loadedRegs s (readPair s) ∧ (readPair s).mem = s.mem ∧
      Values (readPair s) (inputs s lo hi) := by
  have el (r : Reg) : s.getReg .x7 + (((s.getReg r <<< ((32#64).toNat % 64)) >>>
        ((27#64).toNat % 64)) - ((s.getReg r <<< ((32#64).toNat % 64)) >>> ((29#64).toNat % 64))) =
      valPtr (firstId (s.getReg r)) := by
    rw [hb,add_comm];exact low_ptr _
  have ho : pValueRun.res.obligs s := by
    simp only [Result.obligs,pValueRun.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      el,show 0#64 = (0:Word) by rfl,add_zero]
    exact ⟨(valid_pair hr).2,(valid_pair hl).2,(valid_pair hr).1,(valid_pair hl).1⟩
  refine ⟨symRun_sound pValueRun pValue_at s hp ho,rfl,
    SymState.regsPreserved (st:=pValueRun.res.st) rfl _ _,rfl,⟨?_,?_,?_,?_⟩⟩
  all_goals simp only [readPair,Result.toState,SymState.toState_getReg,pValueRun.res,
    RegFile.get,E.eval,BinOp.eval,el,show 0#64 = (0:Word) by rfl,inputs]

def hashed (s : MachineState) := pHashRun.res.toState s
theorem hash_steps {s : MachineState} {a : Params} {t : ℕ}
    (hp : s.pc = 0x2a20) (h : Values s a) (ht : s.getReg .x16 = word t)
    (hm : s.getReg .x28 = 65535#64) :
    Steps keygenImage s 11 17 (hashed s) ∧ (hashed s).pc = 0x2a4c ∧
      RegsPreserved [.x9,.x30] s (hashed s) ∧ (hashed s).mem = s.mem ∧
      (hashed s).getReg .x9 = ptr32 722072 (hash a t) := by
  refine ⟨symRun_sound pHashRun pHash_at s hp (by trivial),rfl,
    SymState.regsPreserved (st:=pHashRun.res.st) rfl _ _,rfl,?_⟩
  simp only [hashed,Result.toState,SymState.toState_getReg,pHashRun.res,RegFile.get,
    E.eval,BinOp.eval,h.x,h.z,ht,hm,hash_index]
  rw [add_comm];exact index_shift _ _


def run (b : Bool) (is : List ℕ) := b && !is.isEmpty

def startPC (b : Bool) (is : List ℕ) : Word := if run b is then 0x2a78 else 0x2af8
def selectRegs : List Reg := [.x13,.x18,.x19]

structure Selected (s u : MachineState) (b : Bool) (is : List ℕ) : Prop where
  pc : u.pc = startPC b is
  head : u.getReg .x19 = word (headId is)
  next : u.getReg .x18 = word 6001064
  idx : run b is = true → u.getReg .x13 = word (headId is)
  regs : RegsPreserved selectRegs s u
  mem : u.mem = s.mem

theorem begin_steps {s : MachineState} {is : List ℕ} (hp : s.pc = 0x2a5c)
    (hh : s.getReg .x19 = word (headId is)) (hn : s.getReg .x18 = word 6001064)
    (hl : Links s 6001064 is) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 3 ∧ Selected s u true is := by
  let v := pTestRun.res.toState s
  have st : Steps keygenImage s 1 1 v := symRun_sound pTestRun pTest_at s hp (by trivial)
  have pv : v.pc = if is = [] then 0x2af8 else 0x2a60 := by
    simp only [v,Result.toState,SymState.toState_pc,pTestRun.res,E.eval,CmpOp.eval,hh,
      beq_iff_eq,Seen.check_head hl]
    rfl
  cases is with
  | nil =>
    rw [if_pos rfl] at pv
    exact ⟨_,_,st,by decide,pv,hh,hn,by simp [run],
      SymState.regsPreserved (st:=pTestRun.res.st) rfl _ _,rfl⟩
  | cons i is =>
    rw [if_neg (by simp)] at pv
    have su : Steps keygenImage v 2 2 (pBeginRun.res.toState v) :=
      symRun_sound pBeginRun pBegin_at v pv (by trivial)
    refine ⟨_,_,st.trans su,by decide,rfl,hh,hn,fun _ => hh,?_,rfl⟩
    intro r hr
    cases r <;> simp [selectRegs] at hr <;> rfl

theorem select_steps {s : MachineState} {is : List ℕ} {z : ℕ} {b : Bool}
    (hp : s.pc = 0x2a4c) (hf : s.getReg .x9 = ptr32 722072 z)
    (hb : s.getReg .x13 = if b then 1#64 else 0#64) (hz : z < 65536)
    (he : s.getWord32 (ptr32 722072 z) = BitVec.ofNat 32 (headId is))
    (hl : Links s 6001064 is) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ 7 ∧ Selected s u b is := by
  have fetchHead : fetch keygenImage s = some (.base (.LWU .x19 .x9 0)) :=
    CodeAt.fetch_at pHead_at 0 0x0004e983#32 rfl s hp
  have hw : (s.getWord32 (ptr32 722072 z)).zeroExtend 64 = word (headId is) := by
    have hm := head_bounded hl
    rw [he,BitVec.toNat_eq,BitVec.toNat_setWidth,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat]
    omega
  let v := (s.setReg .x19 (word (headId is))).setPC 0x2a50
  have st : Steps keygenImage s 1 1 v := by
    have ht := lwu_step fetchHead hf (ptr32_valid roomHead hz)
    rw [hw,hp] at ht
    exact ht
  let w := pBatchRun.res.toState v
  have sv : Steps keygenImage v 3 3 w := symRun_sound pBatchRun pBatch_at v rfl (by trivial)
  have hr : RegsPreserved selectRegs s w := by
    intro r h
    cases r <;> simp [selectRegs] at h <;> rfl
  have pc : w.pc = if b then 0x2a5c else 0x2af8 := by
    have hx : v.getReg .x13 = if b then 1#64 else 0#64 := hb
    simp only [w,Result.toState,SymState.toState_pc,pBatchRun.res,E.eval,CmpOp.eval,
      hx,beq_iff_eq]
    cases b <;> decide
  cases b with
  | false =>
    exact ⟨_,_,st.trans sv,by decide,pc,rfl,rfl,by simp [run],hr,rfl⟩
  | true =>
    have hw' : Links w 6001064 is :=
      Search.Stable.links (s:=s) (lo:=0) (hi:=0) (fun _ _ => rfl) roomNext (by decide) hl
    obtain ⟨u,k,su,hk,hu⟩ := begin_steps pc rfl rfl hw'
    exact ⟨_,_,st.trans (sv.trans su),by omega,hu.pc,hu.head,hu.next,hu.idx,
      hr.trans hu.regs (fun _ e => e) (fun _ e => e),hu.mem⟩

end Pairs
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

/-! Internal-node insertion from the child loads to either continuation. -/
namespace Search
open Init (word)
namespace Pairs

open Init (rowAddr)

structure Input (s : MachineState) (a : Params) (t : ℕ) (b : Bool) (is : List ℕ) : Prop where
  pc : s.pc = 0x29e8
  row : s.getReg .x17 = rowAddr t 0
  tag : s.getReg .x16 = word t
  mask : s.getReg .x28 = 65535#64
  base : s.getReg .x7 = valBase
  high : s.getReg .x5 = word a.hi <<< 32
  lo : s.getReg .x31 = word a.lo
  hi : s.getReg .x6 = word a.hi
  batch : s.getReg .x13 = if b then 1#64 else 0#64
  left : firstId (s.getReg .x15) < 160000
  right : firstId (s.getReg .x14) < 160000
  args : inputs s a.lo a.hi = a
  head : s.getWord32 (ptr32 722072 (hash a t)) = BitVec.ofNat 32 (headId is)
  links : Links s 6001064 is
  tok : t < 1024
  low : a.lo ≤ a.hi
  iok : a.hi < 160000

structure Prepared (s : MachineState) (a : Params) (t : ℕ) (b : Bool) (is : List ℕ)
    : Prop where
  toEnv : Env s a
  toHeader : Header s t a.hi (hash a t) (headId is)
  pc : s.pc = startPC b is
  cursor : run b is = true → s.getReg .x13 = word (headId is)
  links : Links s 6001064 is

def preRegs := loadedRegs ++ ([Reg.x9,.x30] ++ selectRegs)

theorem prepare_steps {s : MachineState} {a : Params} {t : ℕ} {b : Bool} {is : List ℕ}
    (h : Input s a t b is) :
    ∃ u n k, Steps keygenImage s n k u ∧ n ≤ k ∧ k ≤ 38 ∧
      RegsPreserved preRegs s u ∧ u.mem = s.mem ∧ Prepared u a t b is := by
  obtain ⟨sv,pv,rv,mv,hv⟩ := value_steps h.pc h.base h.left h.right a.lo a.hi
  rw [h.args] at hv
  obtain ⟨sw,pw,rw',mw,hw⟩ := hash_steps pv hv ((rv _ (by decide)).trans h.tag)
    ((rv _ (by decide)).trans h.mask)
  have hs : Search.Stable s (hashed (readPair s)) 0 0 :=
    fun p _ => congrFun (mw.trans mv) p
  have hl := hs.links roomNext (by decide) h.links
  have hb := (rw' .x13 (by decide)).trans ((rv _ (by decide)).trans h.batch)
  have he := (hs.read32 roomHead (hash_lt a t) (by decide)).trans h.head
  obtain ⟨u,k,su,hk,hu⟩ := select_steps pw hw hb (hash_lt _ _) he hl
  have rr : RegsPreserved ([Reg.x9,.x30] ++ selectRegs) (readPair s) u :=
    rw'.trans hu.regs (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e)
  have r : RegsPreserved preRegs s u :=
    rv.trans rr (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e)
  have m := hu.mem.trans (mw.trans mv)
  have hm : Search.Stable s u 0 0 := fun p _ => congrFun m p
  have env : Env u a :=
    ⟨(r _ (by decide)).trans h.lo,(r _ (by decide)).trans h.hi,(r _ (by decide)).trans h.base,
      hu.next,(rr _ (by decide)).trans hv.x,(rr _ (by decide)).trans hv.y,
      (rr _ (by decide)).trans hv.z,(rr _ (by decide)).trans hv.w,h.low,h.iok.le⟩
  have head : Header u t a.hi (hash a t) (headId is) :=
    ⟨(r _ (by decide)).trans h.row,hu.next,(hu.regs _ (by decide)).trans hw,hu.head,
      (r _ (by decide)).trans h.high,env.hi,h.tok,h.iok,hash_lt _ _⟩
  exact ⟨_,_,_,sv.trans (sw.trans su),by omega,by omega,r,m,
    {toEnv := env, toHeader := head, pc := hu.pc, cursor := hu.idx,
      links := hm.links roomNext (by decide) h.links}⟩


end Pairs
end Search

namespace Search
open Init (word)
namespace Pairs

open Init (rowAddr)

def lookup (s : MachineState) (a : Params) (b : Bool) (is : List ℕ) :=
  if run b is then is.find? (twin s a) else none

def cost (s : MachineState) (a : Params) (b : Bool) (is : List ℕ) :=
  if run b is then charge s a is else 0

theorem cost_batch (s : MachineState) (a : Params) (is : List ℕ) :
    cost s a true is = charge s a is := by cases is <;> rfl

theorem lookup_batch (s : MachineState) (a : Params) (is : List ℕ) :
    lookup s a true is = is.find? (twin s a) := by cases is <;> rfl

def afterProbe := changed ++ written

def Outcome (s u : MachineState) (a : Params) (t : ℕ) (is : List ℕ) : Option ℕ → Prop
  | some i => u.pc = 0x2d0c ∧ u.getReg .x6 = word i ∧
    u.mem = (setChildren s i (s.getReg .x15) (s.getReg .x14)).mem
  | none => u.pc = 0x2b70 ∧ u.getReg .x13 = word a.hi ∧
    u.getReg .x20 = s.getMem (rowAddr t 3) ∧ u.getReg .x31 = s.getMem (rowAddr t 2) ∧
    u.getReg .x30 = 0 ∧ Values u a ∧ u.getReg .x6 = word a.hi ∧
    u.mem = (prepend s 6001064 722072 a.hi (hash a t) (headId is)).mem

theorem to_loop {s : MachineState} {a : Params} {t : ℕ} {b : Bool} {is : List ℕ}
    (h : Prepared s a t b is) (hr : run b is = true) : s.pc = loopPC is := by
  have hn : is ≠ [] := by intro he;subst is;simp [run] at hr
  rw [h.pc,startPC,if_pos hr,loopPC,if_neg hn]

theorem no_hit {s : MachineState} {a : Params} {t : ℕ} {b : Bool} {is : List ℕ}
    (h : Prepared s a t b is) (hc : children s a is) (hl : lookup s a b is = none) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ cost s a b is ∧ Same s u ∧ u.pc = 0x2af8 := by
  by_cases hr : run b is = true
  · rw [lookup,if_pos hr] at hl
    obtain ⟨u,k,su,hk,hu,pu,_⟩ := scan h.toEnv (to_loop h hr) (h.cursor hr) h.links hc
    rw [hl] at pu
    exact ⟨_,_,su,by rw [cost,if_pos hr];exact hk,hu,pu⟩
  · exact ⟨_,_,Steps.refl _,Nat.zero_le _,Same.refl _,h.pc.trans (if_neg hr)⟩

theorem perform {s : MachineState} {a : Params} {t : ℕ} {b : Bool} {is : List ℕ}
    (h : Prepared s a t b is) (hc : children s a is) :
    ∃ u k, Steps keygenImage s k k u ∧ k ≤ cost s a b is + 9 ∧ RegsPreserved afterProbe s u ∧
      Outcome s u a t is (lookup s a b is) := by
  cases hl : lookup s a b is with
  | some i =>
    have hr : run b is = true := by
      by_contra hn
      rw [lookup,if_neg hn] at hl
      contradiction
    rw [lookup,if_pos hr] at hl
    obtain ⟨u,k,su,hk,pu,ju,ru,mu⟩ := rebind h.toEnv (to_loop h hr) (h.cursor hr) h.links hc hl
    exact ⟨_,_,su,by rw [cost,if_pos hr];omega,
      ru.mono (fun _ e => List.mem_append_left _ e),pu,ju,mu⟩
  | none =>
    obtain ⟨v,k,sv,hk,hv,pv⟩ := no_hit h hc hl
    have hd := h.toHeader
    have hh : Header v t a.hi (hash a t) (headId is) :=
      ⟨(hv.regs _ (by decide)).trans hd.row,(hv.regs _ (by decide)).trans hd.next,
        (hv.regs _ (by decide)).trans hd.first,(hv.regs _ (by decide)).trans hd.old,
        (hv.regs _ (by decide)).trans hd.high,(hv.regs _ (by decide)).trans hd.idx,
        hd.tok,hd.iok,hd.zok⟩
    obtain ⟨u,su,pu,ju,iu,ku,zu,ru,mu⟩ := miss_steps hh pv
    have he := h.toEnv.move hv
    have vals : Values u a := ⟨(ru _ (by decide)).trans he.x,(ru _ (by decide)).trans he.y,
      (ru _ (by decide)).trans he.z,(ru _ (by decide)).trans he.w⟩
    refine ⟨_,_,sv.trans su,by omega,hv.regs.trans ru
      (fun _ e => List.mem_append_left written (List.mem_cons_of_mem Reg.x6 e))
      (fun _ e => List.mem_append_right _ e),pu,ju,iu.trans (hv.mem _),ku.trans (hv.mem _),
      zu,vals,(ru _ (by decide)).trans hh.idx,mu.trans ?_⟩
    have hm : v.mem = s.mem := funext hv.mem
    simp only [prepend,MachineState.setWord32,MachineState.setMem,MachineState.getMem,hm]


theorem twin_congr {s v : MachineState} (hm : v.mem = s.mem) (a : Params) :
    twin v a = twin s a := by
  funext i
  simp only [twin,matchesPair,equalAt,child,MachineState.getWord32,MachineState.getMem,hm]

theorem cost_congr {s v : MachineState} (hm : v.mem = s.mem)
    (a : Params) (b : Bool) (is : List ℕ) : cost v a b is = cost s a b is := by
  have he : charge v a is = charge s a is := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [charge,charge,ih,twin_congr hm]
  rw [cost,cost,he]

theorem outcome_move {s v u : MachineState} {a : Params} {t : ℕ} {is : List ℕ}
    {x : Option ℕ} (hm : v.mem = s.mem) (hr : RegsPreserved preRegs s v)
    (h : Outcome v u a t is x) : Outcome s u a t is x := by
  cases x with
  | none =>
    simp only [Outcome,prepend,MachineState.setWord32,MachineState.setMem,MachineState.getMem,
      hm] at h ⊢
    exact h
  | some i =>
    simp only [Outcome,setChildren,MachineState.setWord32,MachineState.setMem,MachineState.getMem,
      hr .x15 (by decide),hr .x14 (by decide),hm] at h ⊢
    exact h

def allRegs := preRegs ++ afterProbe

/-- Both lazy insertion and batch reuse, up to the oracle header or the return sequence. -/
theorem dispatch {s : MachineState} {a : Params} {t : ℕ} {b : Bool} {is : List ℕ}
    (h : Input s a t b is) (hc : children s a is) :
    ∃ u n k, Steps keygenImage s n k u ∧ n ≤ k ∧ k ≤ cost s a b is + 47 ∧
      RegsPreserved allRegs s u ∧ Outcome s u a t is (lookup s a b is) := by
  obtain ⟨v,n,k,sv,hn,hk,rv,mv,hv⟩ := prepare_steps h
  have hcv : children v a is := by
    simp only [children,valid,child,MachineState.getWord32,MachineState.getMem,mv]
    exact hc
  obtain ⟨u,j,su,hj,ru,hu⟩ := perform hv hcv
  rw [cost_congr mv] at hj
  have he : lookup v a b is = lookup s a b is := by rw [lookup,twin_congr mv];rfl
  rw [he] at hu
  exact ⟨_,_,_,sv.trans su,by omega,by omega,rv.trans ru
    (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e),
    outcome_move mv rv hu⟩

end Pairs
end Search

end KeyRoot
end ShrincsGolfCandidate.Match.Tapered.Native
