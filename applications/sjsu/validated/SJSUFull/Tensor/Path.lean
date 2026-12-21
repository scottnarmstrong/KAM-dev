/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Scan
public import SJSUFull.Batched.Equivalence

/-!
Glue blocks along the full vertex, including the two copies of each mixed pair.
A witness contains the very same polynomial in the two tests.
-/

public section
namespace SJSUQuadratic.Tensor
open SJSUReplay

structure Piece where
  d : Jet
  e : Extra
  w : Vertex

structure Piece.Test (c : Piece) (i : Nat) (u v : PointData) : Prop where
  first : Giga.interval c.d u.v c.w = true
  joint : c.w = v.v ∨ (i+1)%10000 = 0 ∧ Giga.nearby c.w v.v = true
  start : same u.z (left c.e.z) = true
  stop : near (right c.e.z) v.z = true
  second : Fast.checked c.d c.e.h c.e.z = true

namespace Limits
variable (p : Limits)

structure Step (i : Nat) (u v : PointData) : Prop where
  first : p.good u = true
  last : p.good v = true
  localTest : ∃ c : Piece, c.Test i u v

structure Path (i j : Nat) (u v : PointData) : Prop where
  positive : i < j
  path : ∃ x : Nat → PointData, x i = u ∧ x j = v ∧
    ∀ k, i ≤ k → k < j → p.Step k (x k) (x (k+1))

structure Segment (rev : Bool) (i j : Nat) (s t : Pin) : Prop where
  origin : i = 0 → Ten.origin rev s.data.v = true
  tests : p.Path i j s.data t.data

variable {p} {i j k : Nat} {u v w : PointData} {rev : Bool} {s t a : Pin}

theorem Step.single (h : p.Step i u v) : p.Path i (i+1) u v := by
  refine ⟨by omega,fun k => if k = i then u else v,ite_eq_left rfl,ite_eq_right (by omega),?_⟩
  intro k hk hk'
  obtain rfl : k = i := by omega
  simpa only [ite_true,ite_eq_left rfl,ite_eq_right (Nat.succ_ne_self k)] using h

theorem Path.append (h : p.Path i j u v) (g : p.Path j k v w) : p.Path i k u w := by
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

theorem Segment.append (h : p.Segment rev i j s t) (g : p.Segment rev j k t a) :
    p.Segment rev i k s a :=
  ⟨h.origin,h.tests.append g.tests⟩

end Limits
end SJSUQuadratic.Tensor
