/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Route

/-!
A piece has absolute indices. A chain may use one row while its indices
stay in that row. Adjacent pieces can then use different rows.
-/

public section
namespace SJSUWords
open SJSUReplay PlanarSummary

@[expose] def rowAt (rev : Bool) (k : Nat) := budget (limits rev).toArray k

def Piece (rev : Bool) (k n : Nat) (u v : Vertex) :=
  ∃ a : Series, a.node 0 = u ∧ a.node n = v ∧
    ∀ i, i < n → accept (rowAt rev (k+i)) (a.node i) (a.jet i) (a.node (i+1)) = true

variable {rev : Bool} {k n m : Nat} {u v w : Vertex}

theorem Chain.piece (h : Chain test (rowAt rev k) n u v) (hn : k%10000+n ≤ 10000) :
    Piece rev k n u v := by
  obtain ⟨a,ha,hb,pa⟩ := h.span Input.read accept_eq
  refine ⟨a,ha,hb,?_⟩
  intro i hi
  have he : rowAt rev (k+i) = rowAt rev k := by
    unfold rowAt budget
    rw [show (k+i)/10000 = k/10000 by omega]
  rw [he]
  exact pa i hi

theorem Piece.append (h : Piece rev k n u v) (g : Piece rev (k+n) m v w) :
    Piece rev k (n+m) u w := by
  obtain ⟨a,ha,ha',pa⟩ := h
  obtain ⟨b,hb,hb',pb⟩ := g
  let c : Series := ⟨fun i => if i ≤ n then a.node i else b.node (i-n),
    fun i => if i < n then a.jet i else b.jet (i-n)⟩
  have left (i : Nat) (hi : i ≤ n) : c.node i = a.node i := ite_eq_left hi
  have right (i : Nat) (hi : n ≤ i) : c.node i = b.node (i-n) := by
    by_cases he : i = n
    · subst i
      rw [left _ le_rfl,Nat.sub_self,hb,ha']
    exact ite_eq_right (by omega : ¬ i ≤ n)
  refine ⟨c,(left _ (Nat.zero_le _)).trans ha,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,hb']
  intro i hi
  by_cases hlt : i < n
  · rw [left _ hlt.le,left _ hlt,show c.jet i = a.jet i from ite_eq_left hlt]
    exact pa i hlt
  rw [right _ (by omega),right _ (by omega),
    show c.jet i = b.jet (i-n) from ite_eq_right hlt,show i+1-n = i-n+1 by omega,
    show k+i = k+n+(i-n) by omega]
  exact pb (i-n) (by omega)

/-- Prefixes require the epoch check only once. -/
@[expose] def FromEpoch (rev : Bool) (n : Nat) :=
  ∃ u v, Begins rev u ∧ Piece rev 0 n u v

theorem FromEpoch.prefix (h : FromEpoch rev n) :
    ∃ a, follow.Prefix rev n (a,0) := by
  obtain ⟨u,v,hu,a,ha,_,pa⟩ := h
  refine ⟨a,?_,?_⟩
  · change Begins rev (a.node 0)
    rwa [ha]
  intro i hi
  rw [follows,Method.one]
  have e := pa i hi
  rw [Nat.zero_add] at e ⊢
  exact e

theorem Path.epoch (hn : n ≤ 10000) (h : Path test rev n) : FromEpoch rev n := by
  obtain ⟨u,v,hu,hv⟩ := h
  refine ⟨u,v,hu,Chain.piece ?_ ?_⟩
  · unfold rowAt
    rw [first_row _ (by decide : 0 < 10000)]
    exact hv
  · simpa

/-- The arithmetic at each step needs only these two fields. -/
@[expose] def caps (frame inverse : Nat) : Row :=
  ⟨0,0,frame,inverse,0,PlanarSummary.empty.obs⟩

theorem Chain.sameCaps {r q : Row} (h : Chain test r n u v)
    (hf : r.frame = q.frame) (hi : r.inverse = q.inverse) : Chain test q n u v := by
  induction h with
  | one d ok =>
    apply Chain.one d
    unfold test at ok ⊢
    rwa [hf,hi] at ok
  | append _ _ a b => exact a.append b

theorem Chain.atIndex {f p : Nat} (h : Chain test (caps f p) n u v)
    (hf : f = (rowAt rev k).frame) (hi : p = (rowAt rev k).inverse)
    (hn : k%10000+n ≤ 10000) : Piece rev k n u v :=
  (h.sameCaps hf hi).piece hn

end SJSUWords
