/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Route

/-!
# Symmetric matrix products in the variational equation

A three by three symmetric matrix acts by three row sums and
three pair differences. The same six products serve both directions
of the displacement. The original degree and digit bounds are kept.
-/

@[expose] public section
namespace SS9L.Coupled
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def putCode (A : Matrix Word) (x : Nat → Word) (a : Nat) (z : Int) : Word :=
  let bound := Word.sum (fun i ↦ (Narrow.blank (A a i)).times (Narrow.blank (x i))) 3
  {bound with code := z}

def dot (A : Matrix Word) (x : Nat → Word) (a : Nat) :=
  Word.sum (fun i ↦ (A a i).times (x i)) 3

@[noinline] def action (A : Matrix Word) (x : Nat → Word) : Stored (Nat → Word) :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let a := (A 0 0).code
  let b := (A 0 1).code
  let c := (A 0 2).code
  let d := (A 1 1).code
  let e := (A 1 2).code
  let f := (A 2 2).code
  let pq := b * (Y.code-X.code)
  let pr := c * (Z.code-X.code)
  let qr := e * (Z.code-Y.code)
  let r0 := putCode A x 0 ((a+b+c)*X.code + pq + pr)
  let r1 := putCode A x 1 ((b+d+e)*Y.code - pq + qr)
  let r2 := putCode A x 2 ((c+e+f)*Z.code - pr - qr)
  ⟨fun i ↦ match i with
    | 0 => r0
    | 1 => r1
    | 2 => r2
    | i+3 => dot A x (i+3),3⟩

def flipped (i j : Nat) := decide (j < i ∧ i < 9)

@[noinline] def actions (J : Tide) (Y : Matrix Word) : Stored (Nat → Nat → Nat → Word) :=
  let a := grid 9 10 fun i j ↦
    if flipped i j then (⟨fun _ ↦ Word.constant 0,0⟩ : Stored (Nat → Word))
    else action (J i j) (store 3 (dx Y i j)).read
  ⟨fun i j u ↦
    if flipped i j then ((a.read j i).read u).neg else (a.read i j).read u,45⟩

@[noinline] def column (p : Piece) (v w : Matrix Int) (J : Tide) (k : Nat) :
    Stored (Nat → Bool) :=
  let poly := (grid 9 3 (p.var k)).read
  let Y := (grid 9 3 (fun i a ↦ Word.prep small (poly i a))).read
  let acc := (assembled (actions J Y).read).read
  ⟨fun i ↦ every (fun a ↦
    let l := poly i a
    let lhs := Word.prep small (deriv p.inv (deriv p.inv l))
    connection p.inv l (fun z ↦ v z k) (fun z ↦ w z k) (axis i a) &&
    Digits.le (Y i a) 160 coarse 8 1 &&
    Digits.le ((acc i a).minus (lhs.scale (coarse*denom : Nat))) 160
      (coarse*coarse*denom) 2 (10^19)) 3,9⟩

@[noinline] def columns (p : Piece) (v w : Node) : Bool :=
  let y := coords v
  let z := coords w
  let j := tidal p
  let f := store 54 (column p y.read z.read j.read)
  every (fun n ↦ (f.read (n/9)).read (n%9)) 486

@[noinline] def test (p : Piece) (v w : Node) : Bool :=
  frame w && Narrow.positions p v w && Narrow.fields p && columns p v w

end SS9L.Coupled
end
