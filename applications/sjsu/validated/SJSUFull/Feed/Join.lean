/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Scan

/-!
A proof interface shared by the internal and external proposal methods.
Every vertex of the common path passes. An extra jump is permitted only
at a block boundary, with the same bound as in the direct calculation.
-/

public section
namespace SJSUFeed.Rules
open SJSUTaylor SJSUReplay

structure Step (r : Rules) (i : Nat) (u v : Vertex) : Prop where
  left : r.vertex u = true
  right : r.vertex v = true
  localTest : ∃ d w, r.interval d u w = true ∧
    (w = v ∨ ((i+1)%10000 = 0 ∧ r.nearby w v = true))

structure Path (r : Rules) (i j : Nat) (u v : Vertex) : Prop where
  positive : i < j
  path : ∃ x : Nat → Vertex, x i = u ∧ x j = v ∧
    ∀ k, i ≤ k → k < j → r.Step k (x k) (x (k+1))

structure Segment (r : Rules) (rev : Bool) (i j : Nat) (s t : Tick) : Prop where
  origin : i = 0 → Ten.origin rev (observe s) = true
  tests : r.Path i j (observe s) (observe t)

variable {r : Rules} {i j k : Nat} {u v w : Vertex} {rev : Bool} {s t a : Tick}

theorem Step.single (h : r.Step i u v) : r.Path i (i+1) u v := by
  refine ⟨by omega,fun k => if k = i then u else v,ite_eq_left rfl,ite_eq_right (by omega),?_⟩
  intro k hk hk'
  obtain rfl : k = i := by omega
  simpa only [ite_true,ite_eq_left rfl,ite_eq_right (Nat.succ_ne_self k)] using h

theorem Path.append (h : r.Path i j u v) (g : r.Path j k v w) : r.Path i k u w := by
  obtain ⟨ij,x,hi,hx,h1⟩ := h
  obtain ⟨jk,y,hy,hk,h2⟩ := g
  let z := fun a => if a ≤ j then x a else y a
  have l (a : Nat) (ha : a ≤ j) : z a = x a := ite_eq_left ha
  have d (a : Nat) (ha : j ≤ a) : z a = y a := by
    rcases Nat.eq_or_lt_of_le ha with he | he
    · subst a
      rw [l _ (Nat.le_refl j),hx,hy]
    exact ite_eq_right (Nat.not_le_of_lt he)
  refine ⟨by omega,z,(l i (Nat.le_of_lt ij)).trans hi,(d k (Nat.le_of_lt jk)).trans hk,?_⟩
  intro a ha hb
  by_cases e : a < j
  · rw [l a (by omega),l (a+1) e]
    exact h1 _ ha e
  rw [d a (by omega),d (a+1) (by omega)]
  exact h2 _ (by omega) hb

theorem Segment.append (h : r.Segment rev i j s t) (g : r.Segment rev j k t a) :
    r.Segment rev i k s a :=
  ⟨h.origin,h.tests.append g.tests⟩

end SJSUFeed.Rules
