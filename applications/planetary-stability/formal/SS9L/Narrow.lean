/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Symmetric

/-!
# Force residuals at lower precision in the packing base

All input coefficients retain their original precision. The exact
derivative identity for S³ W² uses products of three input factors
instead of eight. Every integer comparison is made before any division.
-/

@[expose] public section
namespace SS9L.Narrow
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def radix : Nat := 2^575

def X (p : Piece) (i a : Nat) := Word.prep radix (p.pos i a)
def X' (p : Piece) (i a : Nat) := Word.prep radix (deriv 1 (p.pos i a))
def W (p : Piece) (i j : Nat) :=
  Word.prep radix (unpack (2^175) 67 (p.radial (edge i j)))
def W' (p : Piece) (i j : Nat) :=
  Word.prep radix (deriv 1 (unpack (2^175) 67 (p.radial (edge i j))))

def positions (p : Piece) (v w : Node) : Bool :=
  let x := (grid 9 3 (X p)).read
  let weights := (grid 9 10 (W p)).read
  let acc := (assembled (fun i j a ↦ (weights i j).times (dx x i j a))).read
  every (fun i ↦ every (fun a ↦
    let l := p.pos i a
    let lhs := Word.prep radix (deriv p.inv (deriv p.inv l))
    connection p.inv l v.state w.state (axis i a) &&
      Digits.le ((acc i a).minus (lhs.scale (fine*denom : Nat))) 288
        (fine*fine*denom) 3 (10^39)) 3) 9

def entry (x : Nat → Word) (s w : Word) (tide : Matrix (List Int)) (j m a u : Nat) : Bool :=
  let g := (Word.prep radix (tide a u)).scale (2^64 : Nat)
  let r := if a = u then s else Word.constant 0
  let num := r.minus (((x a).times (x u)).scale 3)
  Digits.le ((s.times g).minus (num.times w)) 288 (fine^3) m (if j = 9 then 10^22 else 10^20)

def distances (k j : Nat) (s w : Word) : Bool :=
  let n := Digits.size 288 s
  let z := low radix s.code
  let l := z + z.natAbs - n
  decide (s.bound < radix) && decide (w.bound < radix) && decide (0 ≤ Digits.lower 288 w) &&
    decide ((if j = 9 then 750 else 159) * (fine:Int)^2 ≤ 10000*l) &&
    decide (((Bands.low k : Int)*2000+1)^2 * (fine:Int)^2 ≤ (2*10^9)^2 * l) &&
    decide (0 ≤ (Bands.high k : Int)*2000-1) &&
    decide ((2*10^9)^2 * (n : Int) ≤ ((Bands.high k : Int)*2000-1)^2 * (fine:Int)^2)

def slope (s w ds dw : Word) : Word :=
  ((ds.times w).scale 3).plus ((s.times dw).scale 2)

def blank (v : Word) : Word := {v with code := 0}

def initialError (s w : Word) : Nat :=
  ((low radix s.code)^3 * (low radix w.code)^2 * (solarDen:Int)^2 -
    (solarNum:Int)^2*(fine:Int)^8).natAbs

def radialCheck (s w ds dw : Word) (m limit : Nat) : Bool :=
  let d := slope s w ds dw
  let err := initialError s w +
    (Digits.size 288 s)^2 * Digits.size 288 w * Digits.size 288 d * solarDen^2
  decide ((radial (blank s) (blank w)).bound < large) &&
    decide (d.bound < radix) && decide (err*limit ≤ m*(fine^8*solarDen^2))

def sq (x : Nat → Word) := Word.sum (fun a ↦ (x a).times (x a)) 3
def dsq (x y : Nat → Word) := (Word.sum (fun a ↦ (x a).times (y a)) 3).scale 2

def edgeTest (x y : Nat → Word) (w dw : Word) (tide : Matrix (List Int)) (i j : Nat) : Bool :=
  let s := sq x
  let m := 1 + (Digits.lower 288 s).toNat / fine^2
  distances (edge i j) j s w &&
    radialCheck s w (dsq x y) dw m (if j = 9 then 10^41 else 10^39) &&
    Symmetric.triangle (entry x s w tide j m)

def fields (p : Piece) : Bool :=
  let x := (grid 9 3 (X p)).read
  let y := (grid 9 3 (X' p)).read
  Symmetric.edges (fun i j ↦ edgeTest (store 3 (dx x i j)).read (store 3 (dx y i j)).read
    (W p i j) (W' p i j) (p.tide i j) i j)

@[noinline] def verify (p : Piece) (v w : Node) : Bool :=
  frame v && frame w && positions p v w && fields p && Speed.columns p v w

end SS9L.Narrow
end
