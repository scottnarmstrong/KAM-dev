/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Batched.Tests

/-!
Extra integer comparisons for one quadratic trial. The gravity factors
use all four entries of a symmetric planar tensor. The sign of a tensor
for a planet pair changes when its direction is reversed.
-/

public section
namespace SJSUQuadratic.Tensor
open SJSUReplay
open SJSUPacked (checked derivative)

abbrev Series4 := Axis → Axis → List Int
abbrev Mixed := Slot → Slot → Track

structure Factors where
  sun : Body → Series4
  pair : Body → Body → Series4

@[expose] def digits := Batched.pack 895
@[expose] def stored (x : Track) : Fields := fun i a => digits (x i a)

@[expose] def scaleNumerator (d : Pair) (i j : Axis) :=
  (15*(d i*d i) - (if i = j then 9 else 3)*square d)*d j

@[expose, noinline] def componentCost (p : Int) := weighted 895 p 366 736 1 (10^18)

@[expose] def factorTest (d : Pair) (w : List Int) (h : Series4) :=
  all2 fun i => all2 fun j =>
    checked (h i j) 46 99 &&
    componentCost (2*(square d*square d)*digits (h i j)-digits w*scaleNumerator d i j*2^96)

@[expose] def factors (d : Jet) (h : Factors) :=
  let x := stored d.x
  all3 (fun i => factorTest (x i) (d.sun i).w (h.sun i)) &&
    all3 fun i => all3 fun k => decide (i = k) ||
      factorTest (offset x i k) (d.pair i k).w (h.pair i k)

@[expose] def response (g : SJSUReplay.Edge) (z : Pair) (a : Axis) :=
  digits (g.j a 0) * z 0 + digits (g.j a 1) * z 1

@[expose] def crossTerm (h : Series4) (x y : Pair) (a : Axis) :=
  digits (h 0 a)*(x 0*y 0) +
    digits (if a = 0 then h 0 1 else h 1 0)*(x 0*y 1+x 1*y 0) +
    digits (h 1 a)*(x 1*y 1)

@[expose, noinline] def columnCost (p : Int) := weighted 895 p 142 448 1 (3*10^12)

@[expose] def entry (d : Jet) (h : Factors) (u v z : Track) (i : Body) (a : Axis) :=
  let x := stored u
  let y := stored v
  let b := stored z
  let linear := combine i (fun k => response (d.sun k) (b k) a)
    (fun k => response (d.pair i k) (offset b i k) a)
  let mixed := combine i (fun k => crossTerm (h.sun k) (x k) (y k) a)
    (fun k => crossTerm (h.pair i k) (offset x i k) (offset y i k) a)
  columnCost (digits (derivative (derivative (z i a)))*2^352 + linear*2^96 + mixed)

@[expose] def columns (d : Jet) (h : Factors) (z : Mixed) :=
  all12 fun i => all12 fun j => all3 fun k => all2 fun a =>
    checked (z i j k a) 48 99 && entry d h (d.y i) (d.y j) (z i j) k a

@[expose] def valid (d : Jet) (h : Factors) (z : Mixed) :=
  factors d h && columns d h z

end SJSUQuadratic.Tensor
