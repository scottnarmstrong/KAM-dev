/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Proposals

/-!
Select a degree using two successive coefficients, then append zeros to
the usual lengths. The cutoff is a heuristic. The standard weighted
tests check all terms of each resulting polynomial, including the tail
of every product. A rejected proposal has no dynamical consequences.
-/

public section
namespace SJSUFlex.Adaptive
open SJSUTaylor SJSUReplay

@[expose] def tiny (a : Vec) (first stop limit : Nat) : Bool := Id.run do
  for i in [first:stop] do
    if (atI a i).natAbs > limit then return false
  return true

@[expose] def cutoff (a b c : Vec) (n bits : Nat) :=
  let t := 2^(160+2*n-bits)
  tiny a (12*(n-1)) (12*(n+1)) t &&
    tiny b (6*(n-1)) (6*(n+1)) (t*16) && tiny c (6*(n-1)) (6*(n+1)) t

@[expose] def center (bits : Nat) (z : Vec) : Center := Id.run do
  let mut x := z
  let mut d := Array.emptyWithCapacity (12*73)
  let mut s := Array.emptyWithCapacity (6*73)
  let mut w := Array.emptyWithCapacity (6*73)
  for n in [:73] do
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
  for n in [12:43] do
    if tiny w (6*(n-1)) (6*(n+1)) (2^(160+2*n-bits)) then
      return n+1
  return 43

@[expose] def highPart (z : Int) := (z+2^255) >>> 256

@[expose] def joinParts (a b : Int) := a + (b <<< 256)

@[expose] def divideParts (z d : Int) : Int × Int :=
  let b := highPart z
  ((z - (b <<< 256)) / d, b/d)

/-- Prepare two entries together. The trace of the planar inverse-cube
Jacobian is the negative of the inverse cube. -/
@[expose] def jac (size : Nat) (x : Center) : Jacobian := Id.run do
  let d := makeVec (12*size) fun k => atI x.d k >>> 64
  let p := makeVec (6*size) fun k => joinParts (atI d (2*k)) (atI d (2*k+1))
  let s := makeVec (6*size) fun k => atI x.s k >>> 64
  let w := makeVec (6*size) fun k => atI x.w k >>> 64
  let mut a : Vec := Array.replicate (36*size) 0
  let mut z : Vec := Array.replicate (18*size) 0
  for l in [:6] do
    let i := bodyA l
    let j := bodyB l
    let mut v : Vec := Array.emptyWithCapacity size
    let mut out : Vec := Array.emptyWithCapacity size
    for n in [:size] do
      let dd := dot d (2*l) 12 p l 6 n
      let b := highPart dd
      let r := (dd - (b <<< 256)) >>> 96
      v := v.push (joinParts (atI s (6*n+l)-3*r) (-3*(b >>> 96)))
      let mut t := atI w (6*n+l) * atI v 0
      for k in [1:n+1] do
        t := t + atI w (6*(n-k)+l)*atI v k - atI s (6*k+l)*atI out (n-k)
      let (u,o) := divideParts t (atI s l)
      let c := -atI w (6*n+l)-u
      out := out.push (joinParts u o)
      z := setI z (3*l*size+n) u
      z := setI z ((3*l+1)*size+n) o
      z := setI z ((3*l+2)*size+n) c
      a := update a u n i j 0 0
      a := update a o n i j 0 1
      a := update a o n i j 1 0
      a := update a c n i j 1 1
  return ⟨z,a⟩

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
    q := unpack x (1 <<< (2*m+2)) q
    v := unpack y (1 <<< (2*m)) v
  return q ++ v

@[expose] def frame (size : Nat) (frame : Vec) (j : Jacobian) : Vec × Vec := Id.run do
  let mut y := frame
  let mut rows : Vec := Array.emptyWithCapacity (6*(size+2))
  for n in [:size] do
    for i in [:6] do rows := rows.push (pack y (72*n+12*i))
    let den : Int := ((n+1)*(n+2) : Nat)
    for i in [:6] do
      let mut t : Int := 0
      for k in [:n+1] do
        let yr := 6*(n-k)
        let ar := 36*k+6*i
        for r in [:6] do t := t + atI j.force (ar+r) * atI rows (yr+r)
      y := unpack t (den <<< 96) y
  for n in [size:size+2] do
    for i in [:6] do rows := rows.push (pack y (72*n+12*i))
  return (y,endpoint rows size)
@[expose] def pad (v : Vec) (base stride used total : Nat) :=
  column v base stride used ++ List.replicate (total-used) 0

@[expose] def edge (x : Center) (j : Jacobian) (p m l : Nat) : Edge :=
  let s := (column x.s l 6 p).map fun a : Int => a <<< 160
  let w := pad x.w l 6 p 73
  let mat := tab3 fun a => pad j.blocks ((3*l+a.val)*m) 1 m 43
  bindTable mat fun coeff =>
    ⟨s ++ List.replicate (149-p) 0, w, fun a b => coeff ⟨entry a b,by
      unfold entry
      omega⟩⟩

@[expose] def toSeries (p m : Nat) (x : Center) (j : Jacobian) (y : Vec) : Jet :=
  let left := tab3 fun i => tab2 fun a => pad x.x (2*i.val+a.val) 6 (p+2) 75
  let tangent := tab12 fun k => tab3 fun i => tab2 fun a =>
    pad y (12*(2*i.val+a.val)+slotIx k) 72 (m+2) 45
  let sun := tab3 fun i => edge x j p m i.val
  let pair := tab3 fun i => edge x j p m (i.val+3)
  bindTable left fun v => bindTable tangent fun t =>
  bindTable sun fun f => bindTable pair fun g =>
    ⟨fun i => (v i).get, fun k i => ((t k).get i).get, f,
      fun i k => if i.val+k.val = 1 then g 0 else if i.val+k.val = 2 then g 1 else g 2⟩

@[expose, noinline] def step (c r : Nat) (s : Tick) : (Jet × Tick) × Nat × Nat :=
  let x := center c s.z
  let p := x.w.size/6
  let m := min (order x.w r) p
  let j := jac m x
  let (y,nextY) := frame m s.f j
  ((toSeries p m x j y,⟨advance x.x 6 (p+1),nextY⟩),p-1,m-1)

@[expose, noinline] def next (s : Tick) : Jet × Tick :=
  (step 144 87 s).1

@[expose] def method : Method Tick := ⟨observe,next⟩

@[expose, noinline] def checkBlock (rev : Bool) (k : Nat) (f : Nat → Tick) :=
  method.block rev k (f k) (f (k+1))

end SJSUFlex.Adaptive
