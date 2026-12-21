/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Matrices
public import SJSUFull.Batched.Equivalence

/-!
Recover all six coefficient comparisons for a fixed pair of columns.
The auxiliary signs are checked in the compressed representation itself.
-/

public section
namespace SJSUQuadratic.Tensor.Fast
open SJSUReplay
open SJSUReplay.Symmetric (upper upper01 upper02 upper12 takeUpper)

@[expose] def input (u : Track) : Fields := fun k => direct u k 511

@[expose] def contracted (d : Jet) (h : Factors) (u v z : Track) :=
  test (fun k => edgePack (d.sun k)) (fun k => factorPack (h.sun k) (input u k))
    (upper fun i k => edgePack (d.pair i k)).get
    (upper fun i k => factorPack (h.pair i k) (offset (input u) i k)).get (input v) z

@[expose] def UnitTest (d : Jet) (h : Factors) (u v z : Track) :=
  ∀ i a, SJSUPacked.checked (z i a) 48 99 = true ∧
    weighted 511 (model d h u v z i a 511) 142 448 1 (3*10^12) = true

private theorem oriented (d : Jet) (h : Factors) (x y z : Fields) (a : Axis) :
    let s := (upper fun i k => edgePack (d.pair i k)).get
    let t := (upper fun i k => factorPack (h.pair i k) (offset x i k)).get
    let g := upper fun i k => sumPair (s i k) (t i k) (offset z i k) (offset y i k)
    pairwise (fun i k => (g.get i k).get a) =
      pairwise (fun i k => coupled (d.pair i k) (h.pair i k)
        (offset x i k) (offset y i k) (offset z i k) a) := by
  simp only [pairwise,upper01,upper02,upper12,sumPair_eq]

variable {d : Jet} {h : Factors} {u v z : Track}

theorem recovered (op : opposite h = true) (hh : contracted d h u v z = true) :
    UnitTest d h u v z := by
  simp only [contracted,test,Batched.coded_eq,takeCoded,takeUpper,take3] at hh
  intro i a
  have hc := all2_true hh a
  rw [oriented,takePairs (signed op _ _ _ _ _)] at hc
  have e := all3_true hc i
  simp only [sumPair_eq,Batched.second_eq,Symmetric.second_eq,cost,
    Symmetric.narrow_eq (by decide : 79 ≤ 142),Bool.and_eq_true,coupled,
    assemble,← add_assoc] at e
  exact e

theorem swap (ht : UnitTest d h u v z) : UnitTest d h v u z := by
  intro i a
  rw [model_swap]
  exact ht _ _

theorem tab12_eq {α : Type} (f : Slot → α) : (tab12 f).get = f := by
  simp only [tab12,bindTable,two_eq,three_eq]

end SJSUQuadratic.Tensor.Fast
