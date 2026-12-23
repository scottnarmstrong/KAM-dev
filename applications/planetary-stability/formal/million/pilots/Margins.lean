/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Bulk
public meta import SS9L.Bulk
public import SS9L.Path
public meta import SS9L.Path

/-!
# Diagnostic ratios for the pointwise predicates

Report usage as parts per billion of each allowance, rounded up.
The proof modules do not import this diagnostic.
-/
public section
namespace SS9L.Margins
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def ceiling (a b : Nat) : Nat := if b = 0 then 10^18 else (a*10^9+b-1)/b

def matrices (v : Node) : Array Nat := Id.run do
  let f := store 54 (fun i ↦ Frames.row (v.frame i))
  let mut B := 0
  let mut C := 0
  let mut E := 0
  for i in [:54] do
    B := max B (Frames.norm (f.read i)).toNat
    C := max C (Frames.norm (Frames.row (v.inverse i))).toNat
    E := max E (Frames.rowError v.inverse f.read i).toNat
  return #[ceiling (100*B) (220*coarse), ceiling C (649995000*coarse),
    ceiling (10^6*E) (6*coarse^2)]

def columnBounds (p : Piece) : Array Nat := Id.run do
  let J := Tidal.tidal p
  let mut ySize := 0
  let mut force := 0
  for k in [:54] do
    let poly := (grid 9 3 (Dense.columnData p k)).read
    let Y := fun i a ↦ (poly i a).y
    let acc := (Raw.combine (Raw.actions J.read Y).read).read
    for i in [:9] do
      for a in [:3] do
        let l := poly i a
        ySize := max ySize (Digits.size 160 l.y)
        let res := (acc i a).minus (l.ddl.scale (coarse*denom : Nat))
        force := max force (Digits.size 160 res)
  return #[ceiling ySize (8*coarse), ceiling (10^19*force) (2*coarse^2*denom)]

def tideMax (p : Piece) (x : Nat → Word) (s w : Word) (i j : Nat) : Nat := Id.run do
  let mut best := 0
  for a in [:3] do
    for u in [a:3] do
      let g := (Tidal.pack 576 (p.jac (edge i j) (symm a u))).scale (2^64 : Nat)
      let r := if a = u then s else Word.constant 0
      let num := r.minus (((x a).times (x u)).scale 3)
      best := max best (Digits.size 288 ((s.times g).minus (num.times w)))
  return best

def forceBounds (p : Piece) : Array Nat := Id.run do
  let h := (grid 9 3 (Bulk.pos p)).read
  let x := fun i a ↦ (h i a).value
  let y := fun i a ↦ (h i a).slope
  let W := (store 45 (Bulk.weightAt p)).read
  let acc := (assembled (fun i j a ↦ (W (edge i j)).value.times (dx x i j a))).read
  let mut force := 0
  let mut radialSun := 0
  let mut radialPair := 0
  let mut tidalSun := 0
  let mut tidalPair := 0
  let mut lower := 0
  let mut upper := 0
  let mut positive := 0
  for i in [:9] do
    for a in [:3] do
      let l := Bits.pos p i a
      let lhs := Bits.pack 576 (deriv p.inv (deriv p.inv l))
      force := max force (Digits.size 288 ((acc i a).minus (lhs.scale (fine*denom : Nat))))
    for j in [i+1:10] do
      let k := edge i j
      let X := (store 3 (dx x i j)).read
      let Y := (store 3 (dx y i j)).read
      let s := Narrow.sq X
      let ns := Digits.size 288 s
      let w := (W k).value
      let nw := Digits.size 288 w
      let l := (Digits.lower 288 s).toNat
      let m := 1 + l / fine^2
      let d := Narrow.slope s w (Narrow.dsq X Y) (W k).slope
      let err := Narrow.initialError s w + ns^2 * nw * Digits.size 288 d * solarDen^2
      let tide := tideMax p X s w i j
      if j = 9 then
        radialSun := max radialSun (ceiling (err*10^41) (m*fine^8*solarDen^2))
        tidalSun := max tidalSun (ceiling (tide*10^22) (m*fine^3))
      else
        radialPair := max radialPair (ceiling (err*10^39) (m*fine^8*solarDen^2))
        tidalPair := max tidalPair (ceiling (tide*10^20) (m*fine^3))
      let lowerBase := if j = 9 then 750 else 159
      lower := max lower (ceiling (lowerBase*fine^2) (10000*l))
      lower := max lower (ceiling ((Bands.low k*2000+1)^2*fine^2) ((2*10^9)^2*l))
      upper := max upper (ceiling ((2*10^9)^2*ns) ((Bands.high k*2000-1)^2*fine^2))
      let w0 := (low Narrow.radix w.code).toNat
      positive := max positive (ceiling (nw-w0) w0)
  return #[ceiling (10^39*force) (3*fine*fine*denom), radialSun, radialPair, tidalSun,
           tidalPair, lower, upper, positive]

def test (file : String) : IO Unit := do
  let raw ← IO.FS.readBinFile file
  let (v,t) := Read.node (Read.start raw)
  let mut s := t
  let mut first := v
  let mut n := 0
  while s.ok && s.index < raw.size do
    let (p,u) := Read.piece s
    let (w,j) := Read.node u
    unless j.ok && s.index < j.index do throw <| IO.userError "incomplete proposal"
    let a := matrices first
    let b := matrices w
    let c := forceBounds p
    let d := columnBounds p
    let stats := #[n, ticks p] ++ a ++ b ++ c ++ d
    IO.println (file ++ " " ++ String.intercalate " " (stats.toList.map toString))
    s := j
    n := n + ticks p
    first := w
  unless Read.finish s do throw <| IO.userError "unexpected proposal ending"

end SS9L.Margins
end
