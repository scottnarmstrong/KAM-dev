/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Columns.Proposals

/-!
Propose polynomials with two possible cutoff rules. Reusing the packed
variational update is harmless because its output is checked separately.
-/

public section
namespace SJSUReplay.Ten
open SJSUTaylor
open SJSUFlex.Adaptive (tiny cutoff jac pad)

@[expose] def center (bits : Nat) (z : Vec) : Center := Id.run do
  let mut x := z
  let mut d := Array.emptyWithCapacity (12*79)
  let mut s := Array.emptyWithCapacity (6*79)
  let mut w := Array.emptyWithCapacity (6*79)
  for n in [:79] do
    let mut acc : Vec := Array.replicate 6 0
    for l in [:6] do
      let i := bodyA l
      let j := bodyB l
      for a in [:2] do
        let xi := atI x (6*n+2*i+a)
        let xj := if j = 3 then 0 else atI x (6*n+2*j+a)
        d := d.push (xi-xj)
      s := s.push (radius d l n)
      w := w.push (weight s w l n)
      for a in [:2] do
        let g := dot d (2*l+a) 12 w l 6 n >>> 160
        if j = 3 then
          acc := addAt acc (2*i+a) (-(g <<< 160))
          let m := atI ratios i * g
          for p in [:3] do acc := addAt acc (2*p+a) (-m)
        else
          acc := addAt acc (2*i+a) (-(atI ratios j * g))
          acc := addAt acc (2*j+a) (atI ratios i * g)
    let den : Int := (n+1)*(n+2)
    for i in [:6] do x := x.push ((atI acc i >>> 160)/den)
    if 22 ≤ n && cutoff d s w n bits then break
  return ⟨x,d,s,w⟩

@[expose] def order (w : Vec) (bits : Nat) : Nat := Id.run do
  for n in [12:47] do
    if tiny w (6*(n-1)) (6*(n+1)) (2^(160+2*n-bits)) then
      return n+1
  return 47

@[expose] def trialEdge (x : Center) (j : Jacobian) (p m l : Nat) : Edge :=
  let s := (column x.s l 6 p).map fun a : Int => a <<< 160
  let w := pad x.w l 6 p 79
  let mat := tab3 fun a => pad j.blocks ((3*l+a.val)*m) 1 m 47
  bindTable mat fun coeff =>
    ⟨s ++ List.replicate (161-p) 0, w, fun a b => coeff ⟨entry a b,by
      unfold entry
      omega⟩⟩

@[expose] def toSeries (p m : Nat) (x : Center) (j : Jacobian) (y : Vec) : Jet :=
  let left := tab3 fun i => tab2 fun a => pad x.x (2*i.val+a.val) 6 (p+2) 81
  let tangent := tab12 fun k => tab3 fun i => tab2 fun a =>
    pad y (12*(2*i.val+a.val)+slotIx k) 72 (m+2) 49
  let sun := tab3 fun i => trialEdge x j p m i.val
  let pair := tab3 fun i => trialEdge x j p m (i.val+3)
  bindTable left fun v => bindTable tangent fun t =>
  bindTable sun fun f => bindTable pair fun g =>
    ⟨fun i => (v i).get, fun k i => ((t k).get i).get, f,
      fun i k => if i.val+k.val = 1 then g 0 else if i.val+k.val = 2 then g 1 else g 2⟩

@[expose, noinline] def trial (s : Tick) (retry : Bool) : Jet × Tick :=
  let x := center (if retry then 1000 else 155) s.z
  let p := x.w.size/6
  let m := min (if retry then 47 else order x.w 83) p
  let j := jac m x
  let (y,nextY) := SJSUColumns.frame m s.f j
  (toSeries p m x j y,⟨advance x.x 6 (p+1),nextY⟩)

end SJSUReplay.Ten
