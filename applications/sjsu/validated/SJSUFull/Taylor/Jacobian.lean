/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Center

/-!
Symmetric Jacobian blocks with 96 fractional bits. Each truncated series solves
s J = w (s I - 3 d dᵀ) approximately. The degree and residual are tested separately.
-/

public section
namespace SJSUTaylor

structure Jacobian where
  blocks : Vec
  force : Vec

@[expose, inline] def entry (a b : Nat) : Nat := a+b
@[expose, inline] def index (n i j : Nat) := 36*n+6*i+j

@[expose] def update (a : Vec) (z : Int) (n i j r c : Nat) : Vec := Id.run do
  let mut v := a
  let col := 2*i+c
  let row := 2*i+r
  let mi := (z*atI ratios i) >>> 160
  if j = 3 then
    v := addAt v (index n row col) (-z)
    for k in [:3] do v := addAt v (index n (2*k+r) col) (-mi)
  else
    let mj := (z*atI ratios j) >>> 160
    v := addAt v (index n row col) (-mj)
    v := addAt v (index n row (2*j+c)) mj
    v := addAt v (index n (2*j+r) col) mi
    v := addAt v (index n (2*j+r) (2*j+c)) (-mi)
  return v

@[expose] def jacobian (x : Center) : Jacobian := Id.run do
  let d := makeVec (12*43) fun k => atI x.d k >>> 64
  let s := makeVec (6*43) fun k => atI x.s k >>> 64
  let w := makeVec (6*43) fun k => atI x.w k >>> 64
  let mut a : Vec := Array.replicate (36*43) 0
  let mut z : Vec := Array.emptyWithCapacity (18*43)
  for l in [:6] do
    let i := bodyA l
    let j := bodyB l
    for r in [:2] do
      for c in [r:2] do
        let mut v : Vec := Array.emptyWithCapacity 43
        let start := z.size
        for n in [:43] do
          let dd := dot d (2*l+r) 12 d (2*l+c) 12 n >>> 96
          v := v.push ((if r = c then atI s (6*n+l) else 0)-3*dd)
          let mut t := atI w (6*n+l) * atI v 0
          for k in [1:n+1] do
            t := t + atI w (6*(n-k)+l)*atI v k - atI s (6*k+l)*atI z (start+n-k)
          let coeff := t / atI s l
          z := z.push coeff
          a := update a coeff n i j r c
          if r != c then a := update a coeff n i j c r
  return ⟨z,a⟩

end SJSUTaylor
