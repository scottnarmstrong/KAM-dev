/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Tick

/-!
Taylor proposals for the trajectory. The centers have 160 fractional bits.
We use relative positions on six edges and the identity 2sw' + 3s'w = 0.
-/

public section
namespace SJSUTaylor

@[expose, inline] def bodyA (l : Nat) : Nat := if l < 3 then l else if l < 5 then 0 else 1
@[expose, inline] def bodyB (l : Nat) : Nat := if l < 3 then 3 else if l = 3 then 1 else 2

structure Center where
  x : Vec
  d : Vec
  s : Vec
  w : Vec

@[expose] def dot (a : Vec) (i p : Nat) (b : Vec) (j q n : Nat) : Int := Id.run do
  let mut v := 0
  for k in [:n+1] do
    v := v + atI a (i+p*k) * atI b (j+q*(n-k))
  return v

@[expose] def radius (d : Vec) (l n : Nat) : Int := Id.run do
  let mut v := 0
  for k in [:(n+1)/2] do
    let i := 12*k+2*l
    let j := 12*(n-k)+2*l
    v := v + atI d i * atI d j + atI d (i+1) * atI d (j+1)
  v := v + v
  if n%2 == 0 then
    let i := 12*(n/2)+2*l
    v := v + atI d i * atI d i + atI d (i+1) * atI d (i+1)
  return v >>> 160

@[expose] def weight (s w : Vec) (l n : Nat) : Int := Id.run do
  let r := atI s l
  if n == 0 then
    return (Nat.sqrt ((SJSUReplay.solar.natAbs^2 <<< 480)/r.toNat^3) : Int)
  let mut b := 0
  for k in [1:n+1] do
    b := b + ((2*n+k : Nat) : Int) * atI s (6*k+l) * atI w (6*(n-k)+l)
  return -b / (2*(n : Int)*r)

@[expose, inline] def addAt (v : Vec) (i : Nat) (a : Int) : Vec :=
  setI v i (atI v i + a)

@[expose] def trajectory (z : Vec) : Center := Id.run do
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
  return ⟨x,d,s,w⟩

end SJSUTaylor
