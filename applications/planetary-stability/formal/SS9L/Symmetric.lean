/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Speed

/-!
# Each planetary pair and each symmetric tensor entry once
-/
@[expose] public section
namespace SS9L.Symmetric
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def entry (x : Nat → Word) (s w : Word) (tide : Matrix (List Int)) (j m a u : Nat) : Bool :=
  let g := (Word.prep large (tide a u)).scale (2^64 : Nat)
  let r := if a = u then s else Word.constant 0
  let num := r.minus (((x a).times (x u)).scale 3)
  Digits.le ((s.times g).minus (num.times w)) 832 (fine^3) m (if j = 9 then 10^22 else 10^20)

def triangle (f : Matrix Bool) : Bool :=
  every (fun a ↦ every (fun u ↦ decide (u < a) || f a u) 3) 3

def edgeTest (x : Nat → Word) (w : Word) (tide : Matrix (List Int)) (i j : Nat) : Bool :=
  let s := Word.sum (fun a ↦ (x a).times (x a)) 3
  let m := 1 + (Digits.lower 832 s).toNat / fine^2
  Speed.distances (edge i j) j s w &&
    Digits.le (radial s w) 832 (fine^8*solarDen^2) m (if j = 9 then 10^41 else 10^39) &&
    triangle (entry x s w tide j m)

def edges (f : Matrix Bool) : Bool :=
  every (fun n ↦
    let i := n/10
    let j := n%10
    decide (j ≤ i) || f i j) 90

def fields (p : Piece) : Bool :=
  let x := (grid 9 3 p.X).read
  edges (fun i j ↦ edgeTest (store 3 (dx x i j)).read (p.W i j) (p.tide i j) i j)

@[noinline] def verify (p : Piece) (v w : Node) : Bool :=
  frame v && frame w && Speed.positions p v w && fields p && Speed.columns p v w

end SS9L.Symmetric
end
