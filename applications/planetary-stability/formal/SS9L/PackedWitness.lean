/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Packed
public import SS9.JoinTest
public import SS9L.LogOrder

/-!
# Integer tests for a complete ten-body step

All arrays are indexed from zero. The Sun has index 9 in the edge
expressions. Columns and rows have the order used in SS9.Join.
The widths, grids and degrees are those of the original SS9 file.
-/

@[expose] public section
namespace SS9.Wide
open Bands

def fine : Nat := 2^160
def coarse : Nat := 2^96
def large : Nat := 2^1663
def small : Nat := 2^319
def solarNum : Nat := 38242461180962491207645365
def solarDen : Nat := 991978955795777470885736072
def denom : Nat := 132712440041279419
def weight : Nat → Nat
  | 0 => 22031868551
  | 1 => 324858592000
  | 2 => 403503235625
  | 3 => 42828375816
  | 4 => 126712764100000
  | 5 => 37940584841800
  | 6 => 5794556400000
  | 7 => 6836527100580
  | _ => 975500000

def pair (i j : Nat) : Nat :=
  let a := min i j
  let c := max i j
  9 + a * (17-a) / 2 + (c-a-1)
def edge (i j : Nat) : Nat := if j = 9 then i else pair i j
def axis (i a : Nat) := a + 3*i
def symm (a u : Nat) : Nat :=
  match min a u with
  | 0 => max a u
  | 1 => 2 + max a u
  | _ => 5

structure Node where
  state : Nat → Int
  frame : Join.Rows
  inverse : Join.Rows

/-- Raw polynomials in the local variable t/h. -/
structure Piece where
  half : Bool
  position : Nat → Int
  basis : Nat → Nat → Int
  radial : Nat → Int
  jac : Nat → Nat → Int

def frameError (v : Node) (i : Nat) :=
  Join.sumTo (fun j ↦ ((if i = j then (coarse:Int)^2 else 0) -
    Join.product v.inverse v.frame i j).natAbs) 54
def frameRow (v : Node) (i : Nat) : Bool :=
  decide (100 * Join.size v.frame i ≤ 220 * (coarse : Int)) &&
  decide (Join.size v.inverse i ≤ 649995000 * (coarse : Int)) &&
  decide (10^6 * frameError v i ≤ 6 * (coarse : Int)^2)

def connection (j : Nat) (l : List Int) (v w : Nat → Int) (i : Nat) : Bool :=
  let speed := deriv j l
  decide (head l = v i) && decide ((v (i+27) - head speed).natAbs ≤ 8) &&
    decide (total l = w i) && decide (total speed = w (i+27))

def Word.le (a : Word) (b d m n : Nat) : Bool :=
  decide (a.bound < b) && decide (a.size b * n ≤ m*d)

/-- The first term is direct solar gravity. The second sum subtracts
the acceleration of the Sun. The last sum gives the other eight forces. -/
def assemble (f : Nat → Nat → Word) (i : Nat) : Word :=
  let ind := Word.sum (fun j ↦ (f j 9).scale (weight j)) 9
  let dir := Word.sum (fun j ↦ if j = i then .constant 0 else (f i j).scale (weight j)) 9
  ((((f i 9).scale denom).plus ind).plus dir).neg

namespace Piece
variable (p : Piece)

def inv : Nat := if p.half then 8 else 4
def pos (i a : Nat) := unpack (2^175) 69 (p.position (axis i a))
def var (k i a : Nat) := unpack (2^111) 39 (p.basis k (axis i a))
def W (i j : Nat) := Word.prep large (unpack (2^175) 67 (p.radial (edge i j)))
def tide (i j a u : Nat) := unpack (2^111) 37 (p.jac (edge i j) (symm a u))
def J (i j a u : Nat) := Word.prep small (p.tide i j a u)
def X (i a : Nat) := Word.prep large (p.pos i a)
def Y (k i a : Nat) := Word.prep small (p.var k i a)

def dx (i j a : Nat) : Word :=
  if j = 9 then p.X i a else (p.X i a).minus (p.X j a)
def dy (k i j a : Nat) : Word :=
  if j = 9 then p.Y k i a else (p.Y k i a).minus (p.Y k j a)
def sq (i j : Nat) :=
  Word.sum (fun a ↦ (p.dx i j a).times (p.dx i j a)) 3

def radialError (i j : Nat) :=
  let s := p.sq i j
  let w := p.W i j
  let main := ((s.times s).times s).times (w.times w)
  (main.scale (solarDen^2 : Nat)).minus (.constant (solarNum^2*fine^8 : Nat))

def tideError (i j a u : Nat) :=
  let s := p.sq i j
  let g := (Word.prep large (p.tide i j a u)).scale (2^64 : Nat)
  let r := if a = u then s else Word.constant 0
  let num := r.minus (((p.dx i j a).times (p.dx i j u)).scale 3)
  (s.times g).minus (num.times (p.W i j))

def domain (i j : Nat) : Bool :=
  let s := p.sq i j
  let w := p.W i j
  let k := edge i j
  decide (s.bound < large) && decide (w.bound < large) && decide (0 ≤ w.lower large) &&
    decide ((if j = 9 then 750 else 159) * (fine:Int)^2 ≤ 10000*s.lower large) &&
    decide (((Bands.low k : Int)*2000+1)^2 * (fine:Int)^2 ≤
      (2*10^9)^2 * s.lower large) &&
    decide (0 ≤ (Bands.high k : Int)*2000-1) &&
    decide ((2*10^9)^2 * (s.size large : Int) ≤
      ((Bands.high k : Int)*2000-1)^2 * (fine:Int)^2)

/-- Both cleared residuals have a factor proportional to the squared
distance in the physical error bound. Account for it before testing. -/
def allowance (s : Word) : Nat := 1 + (s.lower large).toNat / fine^2

def field (i j : Nat) : Bool :=
  p.domain i j &&
    (p.radialError i j).le large (fine^8*solarDen^2) (allowance (p.sq i j))
      (if j = 9 then 10^41 else 10^39) &&
    every (fun a ↦ every (fun u ↦
      (p.tideError i j a u).le large (fine^3) (allowance (p.sq i j))
        (if j = 9 then 10^22 else 10^20)) 3) 3

def force (i j a : Nat) := (p.W i j).times (p.dx i j a)
def jacobian (k i j a : Nat) :=
  Word.sum (fun u ↦ (p.J i j a u).times (p.dy k i j u)) 3

def accError (i a : Nat) :=
  let lhs := Word.prep large (deriv p.inv (deriv p.inv (p.pos i a)))
  (assemble (fun i j ↦ p.force i j a) i).minus (lhs.scale (fine*denom : Nat))

def varError (k i a : Nat) :=
  let lhs := Word.prep small (deriv p.inv (deriv p.inv (p.var k i a)))
  (assemble (fun i j ↦ p.jacobian k i j a) i).minus (lhs.scale (coarse*denom : Nat))

def nominal (v w : Node) (i : Nat) : Bool :=
  every (fun a ↦ connection p.inv (p.pos i a) v.state w.state (axis i a) &&
    (p.accError i a).le large (fine*fine*denom) 3 (10^39)) 3

def tangent (v w : Node) (k i : Nat) : Bool :=
  every (fun a ↦ connection p.inv (p.var k i a) (fun l ↦ Join.elem v.frame l k)
      (fun l ↦ Join.elem w.frame l k) (axis i a) &&
    (p.Y k i a).le small coarse 8 1 &&
    (p.varError k i a).le small (coarse*coarse*denom) 2 (10^19)) 3

def column (v w : Node) (k : Nat) := every (p.tangent v w k) 9
def body (v w : Node) (i : Nat) :=
  p.nominal v w i && every (fun j ↦ (i == j) || p.field i j) 10
def interact (n : Nat) : Bool := n/10 == n%10 || p.field (n/10) (n%10)
def transport (v w : Node) (n : Nat) : Bool := p.tangent v w (n/9) (n%9)
def verify (v w : Node) : Bool := every (p.body v w) 9 && every (p.column v w) 54

end Piece

/-- Cut a test into small independently checked groups of consecutive rows. -/
inductive Batch (test : Nat → Bool) : Nat → Nat → Prop
  | rows {i n} (h : every (fun k ↦ test (i+k)) n = true) : Batch test i (i+n)
  | join {i j k} (a : Batch test i j) (b : Batch test j k) : Batch test i k

structure Passed (p : Piece) (v w : Node) : Prop where
  left : Batch (frameRow v) 0 54
  right : Batch (frameRow w) 0 54
  nominal : Batch (p.nominal v w) 0 9
  fields : Batch p.interact 0 90
  columns : Batch (p.transport v w) 0 486

end SS9.Wide
end
