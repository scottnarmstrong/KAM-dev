/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Digits
public import K47N.Shared

/-!
# Shared evaluation with packed coefficient norms
-/

@[expose] public section
namespace K47N.Speed
open K47 K47.Log K47.Packed K47N.Shared

def positions (p : Piece) (v w : Node) : Bool :=
  let x := (grid 4 3 p.X).read
  let W := (grid 4 5 p.W).read
  let acc := (assembled (fun i j a ↦ (W i j).times (dx x i j a))).read
  every (fun i ↦ every (fun a ↦
    let l := p.pos i a
    let lhs := Word.prep large (deriv p.inv (deriv p.inv l))
    connection p.inv l v.state w.state (axis i a) &&
      Digits.le ((acc i a).minus (lhs.scale (fine*denom : Nat))) 896
        (fine*fine*denom) 1 (10^37)) 3) 4


def distances (k j : Nat) (s w : Word) : Bool :=
  let n := Digits.size 896 s
  let z := low large s.code
  let l := z + z.natAbs - n
  decide (s.bound < large) && decide (w.bound < large) && decide (0 ≤ Digits.lower 896 w) &&
    decide ((if j = 4 then 920 else 2630) * (fine:Int)^2 ≤ 10000*l) &&
    decide (((Log.low k : Int)*2000+1)^2 * (fine:Int)^2 ≤ (2*10^9)^2 * l) &&
    decide (0 ≤ (Log.high k : Int)*2000-1) &&
    decide ((2*10^9)^2 * (n : Int) ≤ ((Log.high k : Int)*2000-1)^2 * (fine:Int)^2)

def edgeTest (x : Nat → Word) (w : Word) (tide : Matrix (List Int)) (i j : Nat) : Bool :=
  let s := Word.sum (fun a ↦ (x a).times (x a)) 3
  let m := 1 + (Digits.lower 896 s).toNat / fine^2
  distances (edge i j) j s w &&
    Digits.le (radial s w) 896 (fine^8*solarDen^2) m (if j = 4 then 10^40 else 10^38) &&
    every (fun a ↦ every (fun u ↦
      let g := (Word.prep large (tide a u)).scale (2^64 : Nat)
      let r := if a = u then s else Word.constant 0
      let num := r.minus (((x a).times (x u)).scale 3)
      Digits.le ((s.times g).minus (num.times w)) 896 (fine^3) m
        (if j = 4 then 10^21 else 10^19)) 3) 3

def fields (p : Piece) : Bool :=
  let x := (grid 4 3 p.X).read
  every (fun n ↦
    let i := n/5
    let j := n%5
    i == j || edgeTest (store 3 (dx x i j)).read (p.W i j) (p.tide i j) i j) 20


@[noinline] def column (p : Piece) (v w : Matrix Int) (J : Tide) (k : Nat) : Stored (Nat → Bool) :=
  let poly := (grid 4 3 (p.var k)).read
  let Y := (grid 4 3 (fun i a ↦ Word.prep small (poly i a))).read
  let acc := (assembled (fun i j a ↦ Word.sum (fun u ↦ (J i j a u).times (dx Y i j u)) 3)).read
  ⟨fun i ↦ every (fun a ↦
    let l := poly i a
    let lhs := Word.prep small (deriv p.inv (deriv p.inv l))
    connection p.inv l (fun z ↦ v z k) (fun z ↦ w z k) (axis i a) &&
    Digits.le (Y i a) 160 coarse 8 1 &&
    Digits.le ((acc i a).minus (lhs.scale (coarse*denom : Nat))) 160
      (coarse*coarse*denom) 2 (10^18)) 3,4⟩

def columns (p : Piece) (v w : Node) : Bool :=
  let y := coords v
  let z := coords w
  let j := tidal p
  let f := store 24 (column p y.read z.read j.read)
  every (fun n ↦ (f.read (n/4)).read (n%4)) 96


@[noinline] def verify (p : Piece) (v w : Node) : Bool :=
  frame v && frame w && positions p v w && fields p && columns p v w

end K47N.Speed
end
