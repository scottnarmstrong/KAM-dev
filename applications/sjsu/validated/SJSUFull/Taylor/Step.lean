/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Jacobian

/-!
The proposed solution of the variational equation. We accumulate the twelve
columns of a row at once by packing them in a single integer. The integer
tests on the output are unchanged by this choice.
-/

public section
namespace SJSUTaylor
open SJSUReplay

@[expose] def pack (v : Vec) (i : Nat) : Int := Id.run do
  let mut out : Int := 0
  for k in [:12] do out := (out <<< 256) + atI v (i+11-k)
  return out

@[expose] def unpack (t den : Int) (y : Vec) : Vec := Id.run do
  let mut result := y
  let mut u := t
  for _ in [:12] do
    let q := (u+2^255) >>> 256
    result := result.push ((u-(q <<< 256))/den)
    u := q
  return result

@[expose] def variation (frame : Vec) (j : Jacobian) : Vec := Id.run do
  let mut y := frame
  let mut rows : Vec := Array.emptyWithCapacity (6*43)
  for n in [:43] do
    for i in [:6] do rows := rows.push (pack y (72*n+12*i))
    let den : Int := ((n+1)*(n+2) : Nat)
    for i in [:6] do
      let mut t : Int := 0
      for k in [:n+1] do
        let yr := 6*(n-k)
        let ar := 36*k+6*i
        for r in [:6] do t := t + atI j.force (ar+r) * atI rows (yr+r)
      y := unpack t (den <<< 96) y
  return y

@[expose] def advance (values : Vec) (width degree : Nat) : Vec := Id.run do
  let mut q : Vec := Array.emptyWithCapacity (2*width)
  let mut v : Vec := Array.emptyWithCapacity width
  for i in [:width] do
    let mut x : Int := 0
    let mut y : Int := 0
    for r in [:degree] do
      let k := degree-r
      let a := atI values (width*k+i)
      x := a + (x >>> 2)
      y := (k : Int)*a + (y >>> 2)
    q := q.push (atI values i + (x >>> 2))
    v := v.push y
  return q ++ v

@[expose] def column (values : Vec) (base stride n : Nat) : List Int :=
  (List.range n).map fun i => atI values (base+stride*i)

@[expose] def edgeData (x : Center) (j : Jacobian) (l : Nat) : Edge :=
  let s := (column x.s l 6 73).map fun a : Int => a <<< 160
  let w := column x.w l 6 73
  let mat := tab3 fun a => column j.blocks ((3*l+a.val)*43) 1 43
  bindTable mat fun coeff =>
    ⟨s ++ List.replicate 76 0, w, fun a b => coeff ⟨entry a b,by
      unfold entry
      omega⟩⟩

@[expose] def toJet (x : Center) (j : Jacobian) (y : Vec) : Jet :=
  let left := tab3 fun i => tab2 fun a => column x.x (2*i.val+a.val) 6 75
  let tangent := tab12 fun k => tab3 fun i => tab2 fun a =>
    column y (12*(2*i.val+a.val)+slotIx k) 72 45
  let sun := tab3 fun i => edgeData x j i.val
  let pair := tab3 fun i => edgeData x j (i.val+3)
  bindTable left fun v => bindTable tangent fun t =>
  bindTable sun fun f => bindTable pair fun g =>
    ⟨fun i => (v i).get, fun k i => ((t k).get i).get, f,
      fun i k => if i.val+k.val = 1 then g 0 else if i.val+k.val = 2 then g 1 else g 2⟩

@[expose, noinline] def next (s : Tick) : Jet × Tick :=
  let x := trajectory s.z
  let j := jacobian x
  let y := variation s.f j
  (toJet x j y,⟨advance x.x 6 74,advance y 72 44⟩)

end SJSUTaylor
