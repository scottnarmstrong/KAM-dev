/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Edges
public import SJSUFull.Batched.Equivalence
import SJSUFull.Replay.IntervalProof
import Mathlib.Tactic.Ring

/-! Equality with the four coefficient tests, with no numerical hypotheses. -/

public section
namespace SJSUQuadratic.Tensor.Fast
open SJSUReplay

theorem edge_eq (x : Pair) (r : Edge) (g : Series4) :
    edge x r g = factorTest x r.w g := by
  have shift (a b : Int) : digits r.w*(a*b)*2^96 = a*(b*(digits r.w*2^96)) := by ring
  simp only [edge,component,factorTest,all2,scaleNumerator,square,shift,
    ite_true,show (0 : Axis) ≠ 1 from by decide,show (1 : Axis) ≠ 0 from by decide,
    ite_false]

theorem gravity_eq (d : Jet) (h : Factors) : gravity d h = factors d h := by
  have st : stored d.x = fun i => direct d.x i 895 := by
    funext i a
    exact Batched.pack_eq _ _
  simp only [gravity,Batched.coded_eq,takeCoded,edge_eq,factors,st]

end SJSUQuadratic.Tensor.Fast
