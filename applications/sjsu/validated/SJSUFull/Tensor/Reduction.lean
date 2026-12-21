/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Products
public import SJSUFull.Tensor.EdgeProof

/-!
Run only the upper triangle of the mixed-column calculations and check that
the two proposed polynomials agree for each reflected pair. The conclusion
uses all ordered pairs.
-/

public section
namespace SJSUQuadratic.Tensor.Fast
open SJSUReplay SJSUTaylor

variable {d : Jet} {h : Factors} {z : Mixed}

private theorem selected (hh : folded d h z = true) (i j : Slot) :
    (if slotIx j < slotIx i then
        all3 fun k => all2 fun a => decide (z i j k a = z j i k a)
      else contracted d h (d.y i) (d.y j) (z i j)) = true := by
  simp only [folded,bindTable,tab12_eq,three_eq,Batched.coded_eq,coded_eq] at hh
  exact all12_true (all12_true hh i) j

theorem reflected (op : opposite h = true) (hh : folded d h z = true) (i j : Slot) :
    UnitTest d h (d.y i) (d.y j) (z i j) := by
  have e := selected hh i j
  split at e
  next lt =>
    have p : z i j = z j i := by
      funext k a
      exact of_decide_eq_true (all2_true (all3_true e k) a)
    have f := selected hh j i
    rw [ite_eq_right (Nat.not_lt_of_le lt.le)] at f
    rw [p]
    exact swap (recovered op f)
  exact recovered op e

private theorem all_two {f : Axis → Bool} (h : ∀ i, f i = true) : all2 f = true := by
  rw [all2,h,h]
  rfl

private theorem all_three {f : Body → Bool} (h : ∀ i, f i = true) : all3 f = true := by
  rw [all3,h,h,h]
  rfl

private theorem all_twelve {f : Slot → Bool} (h : ∀ i, f i = true) : all12 f = true :=
  all_two fun _ => all_three fun _ => all_two fun _ => h _

theorem reduction {u v : Vertex} (hp : Giga.interval d u v = true)
    (test : checked d h z = true) : valid d h z = true := by
  have p := (Giga.interval_pass hp).2
  rw [checked,gravity_eq,Bool.and_eq_true,Bool.and_eq_true] at test
  obtain ⟨⟨ok,op⟩,hh⟩ := test
  rw [valid,Bool.and_eq_true]
  refine ⟨ok,all_twelve fun i => all_twelve fun j => all_three fun k => all_two fun a => ?_⟩
  have tg := reflected op hh i j
  have pz : SJSUPacked.OnGrid (z i j) 48 99 := fun l b => (tg l b).1
  rw [Bool.and_eq_true]
  exact ⟨pz k a,restore (p.frameGrid i) (p.frameGrid j) pz p.tests ok k a (tg k a).2⟩

end SJSUQuadratic.Tensor.Fast
