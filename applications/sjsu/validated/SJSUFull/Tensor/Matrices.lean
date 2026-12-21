/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Width
public import SJSUFull.Tensor.Compute
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Symmetry in the input columns, antisymmetry of mutual contributions and
the two small matrix products used by the faster check.
-/

public section
namespace SJSUQuadratic.Tensor.Fast
open SJSUReplay
open SJSUReplay.Symmetric (applyTri)

@[expose] def coupled (r : Edge) (g : Series4) (x y z : Pair) (a : Axis) :=
  act (leanTensor r 511) a z*2^96 + eval4 511 g x y a

theorem contract (g : Series4) (x y : Pair) (a : Axis) :
    (applyTri (factorPack g x) y).get a = eval4 511 g x y a := by
  fin_cases a <;>
    simp [applyTri,factorPack,two,eval4,Batched.pack_eq] <;> ring

theorem linear (r : Edge) (z : Pair) (a : Axis) :
    (applyTri (edgePack r) z).get a = act (leanTensor r 511) a z := by
  fin_cases a
  · simp [applyTri,edgePack,two,Batched.pack_eq,act,leanTensor]
    ring
  have e : r.j 1 0 = r.j 0 1 := rfl
  simp [applyTri,edgePack,two,Batched.pack_eq,act,leanTensor,e]
  ring

theorem sumPair_eq (r : Edge) (g : Series4) (x y z : Pair) (a : Axis) :
    (sumPair (edgePack r) (factorPack g x) z y).get a = coupled r g x y z a := by
  simp only [sumPair,two_eq,linear,contract,coupled]

theorem eval_swap (w : Nat) (g : Series4) (x y : Pair) (a : Axis) :
    eval4 w g x y a = eval4 w g y x a := by
  unfold eval4
  ring

theorem model_swap (d : Jet) (h : Factors) (u v z : Track) (i : Body) (a : Axis) :
    model d h u v z i a = model d h v u z i a := by
  funext w
  dsimp only [model]
  congr 2
  · funext k
    exact eval_swap _ _ _ _ _
  funext k
  exact eval_swap _ _ _ _ _

theorem signed {h : Factors} (ok : opposite h = true)
    (d : Jet) (x y z : Fields) (a : Axis) (i k : Body) :
    coupled (d.pair i k) (h.pair i k) (offset x i k) (offset y i k) (offset z i k) a =
      -coupled (d.pair k i) (h.pair k i) (offset x k i) (offset y k i) (offset z k i) a := by
  by_cases ne : i = k
  · subst k
    simp [coupled,act,eval4,offset]
  have e (u v : Axis) :
      encode 511 (h.pair i k u v) = -encode 511 (h.pair k i u v) := by
    have hg := all3_true (all3_true ok i) k
    simp only [ne,decide_false,Bool.false_or] at hg
    simpa only [Batched.pack_eq,decide_eq_true_eq] using all2_true (all2_true hg u) v
  rw [d.swap i k]
  simp only [coupled,act,eval4,offset]
  split <;> simp only [e] <;> ring

theorem assemble (i : Body) (f g h k : Body → Int) :
    combine i (fun j => f j*2^96+h j) (fun j => g j*2^96+k j) =
      combine i f g*2^96 + combine i h k := by
  unfold combine
  ring

end SJSUQuadratic.Tensor.Fast
