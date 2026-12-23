/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Spread

/-!
# Packed columns with derivatives and joins computed from moments
-/

@[expose] public section
namespace K47N.Dense
open K47 K47.Log K47.Packed K47N.Shared

def columnData (p : Piece) (k i a : Nat) := Spread.read p.inv (p.basis k (axis i a))

@[noinline] def column (p : Piece) (v w : Matrix Int) (J : Tide) (k : Nat) :
    Stored (Nat → Bool) :=
  let poly := (grid 4 3 (columnData p k)).read
  let Y := fun i a ↦ (poly i a).y
  let acc := (assembled (Coupled.actions J Y).read).read
  ⟨fun i ↦ every (fun a ↦
    let l := poly i a
    Spread.connection l (fun z ↦ v z k) (fun z ↦ w z k) (axis i a) &&
    Mask.variation l.y &&
    Mask.linear ((acc i a).minus (l.ddl.scale (coarse*denom : Nat)))) 3,4⟩

@[noinline] def columns (p : Piece) (v w : Node) : Bool :=
  let y := coords v
  let z := coords w
  let j := Bits.tidal p
  let f := store 24 (column p y.read z.read j.read)
  every (fun n ↦ (f.read (n/4)).read (n%4)) 96

@[noinline] def test (p : Piece) (v w : Node) : Bool :=
  frame w && Bits.positions p v w && Bits.fields p && columns p v w

def compare (j : Nat) (x : Int) : Bool :=
  let u := unpack (2^111) 39 x
  let y := Word.prep small u
  let d := deriv j u
  let e := Word.prep small (deriv j d)
  let a := Spread.read j x
  y.code == a.y.code && y.length == a.y.length && decide (y.bound ≤ a.y.bound) &&
    e.code == a.ddl.code && e.length == a.ddl.length && decide (e.bound ≤ a.ddl.bound) &&
    a.start == head u && a.speed == head d && a.stop == total u && a.finish == total d

@[noinline] def crossCheck (p : Piece) : Bool :=
  every (fun k ↦ every (fun j ↦ compare p.inv (p.basis k j)) 12) 24

end K47N.Dense
end
