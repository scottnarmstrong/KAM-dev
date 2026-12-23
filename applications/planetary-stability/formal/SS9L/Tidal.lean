/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Frames

/-!
# Shared tidal polynomials

Only six scalar polynomials per edge are independent. Decode the biased
digits once at each spacing used in the two different tests.
-/
@[expose] public section
namespace SS9L.Tidal
open SS9 SS9.Bands SS9.Wide SS9L.Shared

@[inline] def pack (q : Nat) (x : Int) : Word :=
  let v := Spread.wide 37 112 q (Spread.input 37 112 x)
  ⟨(v:Int) - Spread.baseline 37 q Spread.bound,37,Spread.bound⟩

def cache (a : Matrix Word) : Stored Tide :=
  let f := (grid 45 6 a).read
  ⟨fun i j r t ↦ f (edge i j) (symm r t),270⟩

@[noinline] def tidal (p : Piece) := cache (fun i j ↦ pack 320 (p.jac i j))

@[noinline] def columns (p : Piece) (v w : Node) : Bool :=
  let y := coords v
  let z := coords w
  let j := tidal p
  let f := store 54 (Dense.column p y.read z.read j.read)
  every (fun n ↦ (f.read (n/9)).read (n%9)) 486

def test (p : Piece) (v w : Node) : Bool :=
  Frames.frame w && Bits.positions p v w && Bits.fields p && columns p v w

end SS9L.Tidal
end
