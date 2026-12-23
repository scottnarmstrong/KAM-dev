/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Raw

/-!
# Shared position and force coefficients across the scalar checks

Spread up to 128 signed coefficients at a time. Both distance checks
and the inverse-cube derivative test use the same coefficient sums.
-/
@[expose] public section
namespace SS9L.Bulk
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def bias : Nat := 2^175

structure Data where
  value : Word
  slope : Word

@[inline] def wide (n x : Nat) :=
  Spread.wide n 176 576 (Spread.move n 176 576 64 x)

@[inline] def moment (n v : Nat) :=
  Spread.moment n 576 v + Spread.weight n 576 64 v

def scale (n : Nat) := Spread.series (fun i ↦ i*bias <<< (576*i)) n

@[inline] def read (n : Nat) (x : Int) : Data :=
  let v := wide n (Spread.input n 176 x)
  let d := moment n v
  let z : Int := (v:Int) - Spread.baseline n 576 bias
  let dz : Int := ((d >>> 576):Nat) - (((scale n >>> 576):Nat):Int)
  ⟨⟨z,n,bias⟩,⟨dz,n-1,bias*n⟩⟩

@[noinline] def pos (p : Piece) (i a : Nat) := read 69 (p.position (axis i a))
@[noinline] def weightAt (p : Piece) (k : Nat) := read 67 (p.radial k)

def positions (p : Piece) (v w : Node) (x : Matrix Word) (W : Nat → Word) : Bool :=
  let acc := (assembled (fun i j a ↦ (W (edge i j)).times (dx x i j a))).read
  every (fun i ↦ every (fun a ↦
    let l := Bits.pos p i a
    let lhs := Bits.pack 576 (deriv p.inv (deriv p.inv l))
    connection p.inv l v.state w.state (axis i a) &&
      Mask.acceleration ((acc i a).minus (lhs.scale (fine*denom : Nat)))) 3) 9

def entry (p : Piece) (x : Nat → Word) (s w : Word) (i j m a u : Nat) : Bool :=
  let g := (Tidal.pack 576 (p.jac (edge i j) (symm a u))).scale (2^64 : Nat)
  let r := if a = u then s else Word.constant 0
  let num := r.minus (((x a).times (x u)).scale 3)
  Mask.tide ((s.times g).minus (num.times w)) m j

def edgeTest (p : Piece) (x y : Nat → Word) (w dw : Word) (i j : Nat) : Bool :=
  let k := edge i j
  let s := Narrow.sq x
  let ns := Digits.size 288 s
  let nw := Digits.size 288 w
  let z := low Narrow.radix s.code
  let z' := low Narrow.radix w.code
  let l := z + z.natAbs - ns
  let m := 1 + l.toNat / fine^2
  let limit := if j = 9 then 10^41 else 10^39
  let d := Narrow.slope s w (Narrow.dsq x y) dw
  let err := Narrow.initialError s w + ns^2 * nw * Digits.size 288 d * solarDen^2
  (decide (s.bound < Narrow.radix) && decide (w.bound < Narrow.radix) &&
    decide (0 ≤ z' + z'.natAbs - nw) &&
    decide ((if j = 9 then 750 else 159) * (fine:Int)^2 ≤ 10000*l) &&
    decide (((Bands.low k : Int)*2000+1)^2 * (fine:Int)^2 ≤ (2*10^9)^2 * l) &&
    decide (0 ≤ (Bands.high k : Int)*2000-1) &&
    decide ((2*10^9)^2 * (ns : Int) ≤ ((Bands.high k : Int)*2000-1)^2 * (fine:Int)^2)) &&
    (decide ((radial (Narrow.blank s) (Narrow.blank w)).bound < large) &&
    decide (d.bound < Narrow.radix) && decide (err*limit ≤ m*(fine^8*solarDen^2))) &&
    Symmetric.triangle (entry p x s w i j m)

@[noinline] def forces (p : Piece) (v w : Node) : Bool :=
  let h := (grid 9 3 (pos p)).read
  let x := fun i a ↦ (h i a).value
  let y := fun i a ↦ (h i a).slope
  let W := (store 45 (weightAt p)).read
  positions p v w x (fun k ↦ (W k).value) &&
    Symmetric.edges (fun i j ↦
      let g := W (edge i j)
      edgeTest p (store 3 (dx x i j)).read (store 3 (dx y i j)).read
        g.value g.slope i j)

def test (p : Piece) (v w : Node) : Bool :=
  Frames.frame w && forces p v w && Raw.columns p v w

end SS9L.Bulk
end
