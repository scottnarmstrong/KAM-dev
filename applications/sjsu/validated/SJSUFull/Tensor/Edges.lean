/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Checks

/-!
Pack both coordinates and the inverse cube once. The four cleared
polynomials on a single edge share a squared distance and denominator.
-/

public section
namespace SJSUQuadratic.Tensor.Fast
open SJSUReplay

@[expose, noinline] def component (s target : Int) (g : List Int) :=
  SJSUPacked.checked g 46 99 && componentCost (s*digits g-target)

@[expose, noinline] def edge (d : Pair) (r : Edge) (g : Series4) :=
  let a := d 0*d 0
  let b := d 1*d 1
  let s := a+b
  let q := 2*(s*s)
  let w := digits r.w*2^96
  let x := d 0*w
  let y := d 1*w
  component q ((15*a-9*s)*x) (g 0 0) && component q ((15*a-3*s)*y) (g 0 1) &&
    (component q ((15*b-3*s)*x) (g 1 0) && component q ((15*b-9*s)*y) (g 1 1))

@[expose] def gravity (d : Jet) (h : Factors) :=
  bindTable (Batched.coded 895 d.x) fun x =>
    all3 (fun i => edge (x i) (d.sun i) (h.sun i)) &&
      all3 fun i => all3 fun k => decide (i = k) ||
        edge (offset x i k) (d.pair i k) (h.pair i k)

end SJSUQuadratic.Tensor.Fast
