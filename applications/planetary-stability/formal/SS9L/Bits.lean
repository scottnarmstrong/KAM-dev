/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Mask
public import SS9L.Coupled

/-!
# Shared signed shifts and sufficient bounds in the force tests
-/

@[expose] public section
namespace SS9L.Bits
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def decode (q : Nat) (b : Int) : Nat → Int → List Int
  | 0, _ => []
  | n+1, x =>
    let z := (x+b) >>> q
    (x - (z <<< q)) :: decode q b n z

def pack (q : Nat) : List Int → Word
  | [] => ⟨0,0,0⟩
  | z :: l =>
    let x := pack q l
    ⟨z + (x.code <<< q),x.length+1,max z.natAbs x.bound⟩

def pos (p : Piece) (i a : Nat) := decode 176 (2^175) 69 (p.position (axis i a))
def var (p : Piece) (k i a : Nat) := decode 112 (2^111) 39 (p.basis k (axis i a))
def tide (p : Piece) (i j a u : Nat) := decode 112 (2^111) 37 (p.jac (edge i j) (symm a u))
def radial (p : Piece) (i j : Nat) := decode 176 (2^175) 67 (p.radial (edge i j))
def W (p : Piece) (i j : Nat) := pack 576 (radial p i j)
def W' (p : Piece) (i j : Nat) := pack 576 (deriv 1 (radial p i j))
def X (p : Piece) (i a : Nat) := pack 576 (pos p i a)
def X' (p : Piece) (i a : Nat) := pack 576 (deriv 1 (pos p i a))
def J (p : Piece) (i j a u : Nat) := pack 320 (tide p i j a u)

@[noinline] def tidal (p : Piece) : Stored Tide :=
  let cached := grid 9 10 (fun i j ↦ grid 3 3 (J p i j))
  ⟨fun i j ↦ (cached.read i j).read,90⟩

@[noinline] def column (p : Piece) (v w : Matrix Int) (J : Tide) (k : Nat) :
    Stored (Nat → Bool) :=
  let poly := (grid 9 3 (var p k)).read
  let Y := (grid 9 3 (fun i a ↦ pack 320 (poly i a))).read
  let acc := (assembled (Coupled.actions J Y).read).read
  ⟨fun i ↦ every (fun a ↦
    let l := poly i a
    let lhs := pack 320 (deriv p.inv (deriv p.inv l))
    connection p.inv l (fun z ↦ v z k) (fun z ↦ w z k) (axis i a) &&
    Mask.variation (Y i a) &&
    Mask.linear ((acc i a).minus (lhs.scale (coarse*denom : Nat)))) 3,9⟩

@[noinline] def columns (p : Piece) (v w : Node) : Bool :=
  let y := coords v
  let z := coords w
  let j := tidal p
  let f := store 54 (column p y.read z.read j.read)
  every (fun n ↦ (f.read (n/9)).read (n%9)) 486

def positions (p : Piece) (v w : Node) : Bool :=
  let x := (grid 9 3 (X p)).read
  let weights := (grid 9 10 (W p)).read
  let acc := (assembled (fun i j a ↦ (weights i j).times (dx x i j a))).read
  every (fun i ↦ every (fun a ↦
    let l := pos p i a
    let lhs := pack 576 (deriv p.inv (deriv p.inv l))
    connection p.inv l v.state w.state (axis i a) &&
      Mask.acceleration ((acc i a).minus (lhs.scale (fine*denom : Nat)))) 3) 9

def entry (x : Nat → Word) (s w : Word) (tide : Matrix (List Int)) (j m a u : Nat) : Bool :=
  let g := (pack 576 (tide a u)).scale (2^64 : Nat)
  let r := if a = u then s else Word.constant 0
  let num := r.minus (((x a).times (x u)).scale 3)
  Mask.tide ((s.times g).minus (num.times w)) m j

def edgeTest (x y : Nat → Word) (w dw : Word) (t : Matrix (List Int)) (i j : Nat) : Bool :=
  let s := Narrow.sq x
  let m := 1 + (Digits.lower 288 s).toNat / fine^2
  Narrow.distances (edge i j) j s w &&
    Narrow.radialCheck s w (Narrow.dsq x y) dw m (if j = 9 then 10^41 else 10^39) &&
    Symmetric.triangle (entry x s w t j m)

def fields (p : Piece) : Bool :=
  let x := (grid 9 3 (X p)).read
  let y := (grid 9 3 (X' p)).read
  Symmetric.edges (fun i j ↦ edgeTest (store 3 (dx x i j)).read (store 3 (dx y i j)).read
    (W p i j) (W' p i j) (tide p i j) i j)

@[noinline] def test (p : Piece) (v w : Node) : Bool :=
  frame w && positions p v w && fields p && columns p v w

end SS9L.Bits
end
