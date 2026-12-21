/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Flex.Adaptive

/-!
Pack twelve columns into one integer with 320 bits per column. A scaled
reciprocal proposes the next row by a single multiplication and a mask.
All coefficients and both endpoint values are checked after unpacking.
-/

public section
namespace SJSUColumns
open SJSUTaylor SJSUReplay

@[expose] def unitStripe : Nat := (2^(320*12)-1) / (2^320-1)
@[expose] def bias : Nat := 2^318 * unitStripe
@[expose] def keep : Nat := (2^114-1)*unitStripe
@[expose] def base : Int := (2^112 * unitStripe : Nat)

@[expose] def bundle (v : Vec) (i : Nat) : Int := Id.run do
  let mut out : Int := 0
  for k in [:12] do out := (out <<< 320) + atI v (i+11-k)
  return out

@[expose] def reduce (z g : Int) : Int :=
  (((((z*g+bias).toNat >>> 206) &&& keep:Nat):Int)-base)

@[expose] def splitRow (z : Int) (k : Nat) (y : Vec) : Vec := Id.run do
  let mut v := (z + (base <<< k)).toNat >>> k
  let mut t := y
  for _ in [:12] do
    t := t.push (((v &&& (2^114-1):Nat):Int)-2^112)
    v := v >>> 320
  return t

@[expose] def endpoint (rows : Vec) (m : Nat) : Vec := Id.run do
  let mut q : Vec := Array.emptyWithCapacity 72
  let mut v : Vec := Array.emptyWithCapacity 72
  for i in [:6] do
    let mut x := atI rows i
    let mut y : Int := 0
    for k in [1:m+2] do
      let a := atI rows (6*k+i)
      x := (x <<< 2) + a
      y := (y <<< 2) + (k:Int)*a
    q := splitRow x (2*m+2) q
    v := splitRow y (2*m) v
  return q ++ v

@[expose] def frame (size : Nat) (frame : Vec) (j : Jacobian) : Vec × Vec := Id.run do
  let mut y := frame
  let mut rows : Vec := Array.emptyWithCapacity (6*(size+2))
  for i in [:12] do rows := rows.push (bundle y (12*i))
  for n in [:size] do
    let den : Int := ((n+1)*(n+2) : Nat)
    let g : Int := 2^110 / den
    for i in [:6] do
      let mut t : Int := 0
      for k in [:n+1] do
        let yr := 6*(n-k)
        let ar := 36*k+6*i
        for r in [:6] do t := t + atI j.force (ar+r) * atI rows (yr+r)
      let z := reduce t g
      rows := rows.push z
      y := splitRow z 0 y
  return (y,endpoint rows size)

@[expose, noinline] def next (s : Tick) : Jet × Tick :=
  let x := SJSUFlex.Adaptive.center 138 s.z
  let p := x.w.size/6
  let m := min (SJSUFlex.Adaptive.order x.w 75) p
  let j := SJSUFlex.Adaptive.jac m x
  let (y,nextY) := frame m s.f j
  (SJSUFlex.Adaptive.toSeries p m x j y,⟨advance x.x 6 (p+1),nextY⟩)

@[expose] def method : Method Tick := ⟨observe,next⟩

end SJSUColumns
