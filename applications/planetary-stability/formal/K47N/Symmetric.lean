/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Speed

/-!
# Each planetary pair and each symmetric tensor entry once
-/
@[expose] public section
namespace K47N.Symmetric
open K47 K47.Log K47.Packed K47N.Shared

def entry (x : Nat → Word) (s w : Word) (tide : Matrix (List Int)) (j m a u : Nat) : Bool :=
  let g := (Word.prep large (tide a u)).scale (2^64 : Nat)
  let r := if a = u then s else Word.constant 0
  let num := r.minus (((x a).times (x u)).scale 3)
  Digits.le ((s.times g).minus (num.times w)) 896 (fine^3) m (if j = 4 then 10^21 else 10^19)

def triangle (f : Matrix Bool) : Bool :=
  every (fun a ↦ every (fun u ↦ decide (u < a) || f a u) 3) 3

def edgeTest (x : Nat → Word) (w : Word) (tide : Matrix (List Int)) (i j : Nat) : Bool :=
  let s := Word.sum (fun a ↦ (x a).times (x a)) 3
  let m := 1 + (Digits.lower 896 s).toNat / fine^2
  Speed.distances (edge i j) j s w &&
    Digits.le (radial s w) 896 (fine^8*solarDen^2) m (if j = 4 then 10^40 else 10^38) &&
    triangle (entry x s w tide j m)

def edges (f : Matrix Bool) : Bool :=
  every (fun n ↦
    let i := n/5
    let j := n%5
    decide (j ≤ i) || f i j) 20

def fields (p : Piece) : Bool :=
  let x := (grid 4 3 p.X).read
  edges (fun i j ↦ edgeTest (store 3 (dx x i j)).read (p.W i j) (p.tide i j) i j)

@[noinline] def verify (p : Piece) (v w : Node) : Bool :=
  frame v && frame w && Speed.positions p v w && fields p && Speed.columns p v w

end K47N.Symmetric
end
