/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Chain
public import SJSUFull.PackedInput.Step
public import SJSUFull.Replay.RowIndex

/-! A sequence of verified records gives a prefix of the replay theorem. -/

public section
namespace SJSUWords
open SJSUReplay PlanarSummary

@[expose] def Span (r : Row) (n : Nat) (u v : Vertex) :=
  ∃ a : Series, a.node 0 = u ∧ a.node n = v ∧
    ∀ i, i < n → accept r (a.node i) (a.jet i) (a.node (i+1)) = true

variable {r : Row} {n m : Nat} {u v w : Vertex}

theorem Span.single (d : Jet) (h : accept r u d v = true) : Span r 1 u v := by
  refine ⟨⟨fun i => if i = 0 then u else v,fun _ => d⟩,rfl,rfl,?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact h

theorem Span.append (h : Span r m u v) (g : Span r n v w) : Span r (m+n) u w := by
  obtain ⟨a,ha,ha',pa⟩ := h
  obtain ⟨b,hb,hb',pb⟩ := g
  let c : Series := ⟨fun i => if i ≤ m then a.node i else b.node (i-m),
    fun i => if i < m then a.jet i else b.jet (i-m)⟩
  have left (i : Nat) (hi : i ≤ m) : c.node i = a.node i := ite_eq_left hi
  have right (i : Nat) (hi : m ≤ i) : c.node i = b.node (i-m) := by
    by_cases he : i = m
    · subst i
      rw [left _ le_rfl,Nat.sub_self,hb,ha']
    exact ite_eq_right (by omega : ¬ i ≤ m)
  refine ⟨c,(left _ (Nat.zero_le _)).trans ha,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,hb']
  intro i hi
  by_cases hlt : i < m
  · rw [left _ hlt.le,left _ hlt,show c.jet i = a.jet i from ite_eq_left hlt]
    exact pa i hlt
  rw [right _ (by omega),right _ (by omega),
    show c.jet i = b.jet (i-m) from ite_eq_right hlt,show i+1-m = i-m+1 by omega]
  exact pb (i-m) (by omega)

theorem Chain.span {α : Type} {f : Test α} (d : α → Jet)
    (ok : ∀ s a j b, accept s a (d j) b = f s a j b)
    (h : Chain f r n u v) : Span r n u v := by
  induction h with
  | one j hj => exact Span.single (d j) ((ok _ _ _ _).trans hj)
  | append _ _ ha hb => exact ha.append hb

@[expose] def follow : Method (Series × Nat) where
  view a := a.1.node a.2
  propose a := (a.1.jet a.2,a.1,a.2+1)

theorem follows (a : Series) (i : Nat) : follow.iterate (a,0) i = (a,i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Method.iterate,ih]; rfl

theorem first_row (rev : Bool) {i : Nat} (hi : i < 10000) :
    budget (limits rev).toArray i = headRow rev := by
  have hn := Method.limits_length rev
  unfold headRow
  cases he : limits rev with
  | nil => simp [he] at hn
  | cons r rs => exact Method.head_budget r rs hi

theorem Path.prefix {α : Type} {f : Test α} (d : α → Jet)
    (ok : ∀ s a j b, accept s a (d j) b = f s a j b)
    {rev : Bool} (hn : n ≤ 10000) (h : Path f rev n) :
    ∃ a, follow.Prefix rev n (a,0) := by
  obtain ⟨x,y,hx,hy⟩ := h
  obtain ⟨a,ha,_,pa⟩ := hy.span d ok
  refine ⟨a,?_,?_⟩
  · change Begins rev (a.node 0)
    rwa [ha]
  intro i hi
  rw [follows,Nat.zero_add,Method.one,first_row rev (hi.trans_le hn)]
  exact pa i hi

end SJSUWords
