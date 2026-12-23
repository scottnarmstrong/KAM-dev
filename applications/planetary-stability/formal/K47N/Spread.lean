/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Bits

/-!
# Wider packed coefficients and derivatives by mask operations

A group of d consecutive digits still has the old spacing. Consecutive
groups begin at their final offsets. Halving d moves all second halves
at once. The last six masks apply the coefficient index as a multiplier.
-/

@[expose] public section
namespace K47N.Spread
open K47.Packed

def series (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => series f n + f n

def offset (p q d i : Nat) := p*i + (q-p)*(i/d*d)
def band (n p q d : Nat) :=
  series (fun i ↦ if i/d%2 = 1 then (2^p-1) <<< offset p q (d*2) i else 0) n

@[inline] def move (n p q d x : Nat) : Nat :=
  let take := x &&& band n p q d
  x - take + (take <<< ((q-p)*d))

@[inline] def wide (n p q x : Nat) : Nat :=
  let a := move n p q 32 x
  let b := move n p q 16 a
  let c := move n p q 8 b
  let v := move n p q 4 c
  move n p q 1 (move n p q 2 v)

@[inline] def input (n p : Nat) (x : Int) : Nat :=
  let b := 2^(p-1)
  let a := x + (b*Digits.ones (2^p) n : Nat)
  (a % ((2^p)^n:Nat)).toNat

def stripe (n q d : Nat) := series
  (fun i ↦ if i/d%2 = 1 then (2^q-1) <<< (q*i) else 0) n

@[inline] def weight (n q d v : Nat) := (v &&& stripe n q d)*d

@[inline] def moment (n q v : Nat) :=
  weight n q 1 v + weight n q 2 v + weight n q 4 v +
  weight n q 8 v + weight n q 16 v + weight n q 32 v

def baseline (n q b : Nat) := b*Digits.ones (2^q) n
def adjust (n q b : Nat) := series (fun i ↦ i*(i-1)*b <<< (q*i)) n

structure Data where
  y : Word
  ddl : Word
  start : Int
  speed : Int
  stop : Int
  finish : Int

def bound : Nat := 2^111

@[noinline] def read (j : Nat) (x : Int) : Data :=
  let a := input 39 112 x
  let v := wide 39 112 320 a
  let d := moment 39 320 v
  let e := moment 39 320 d - d
  let z : Int := (v:Int) - baseline 39 320 bound
  let dd : Int := ((e >>> 640):Nat) - (((adjust 39 320 bound >>> 640):Nat):Int)
  let first : Int := ((v &&& (2^320-1)):Nat) - (bound:Int)
  let second : Int := (((v >>> 320) &&& (2^320-1)):Nat) - (bound:Int)
  let total : Int := ((v % (2^320-1)):Nat) - (39*(bound:Int))
  let speed : Int := ((d % (2^320-1)):Nat) - (741*(bound:Int))
  ⟨⟨z,39,bound⟩,⟨dd*(j*j:Nat),37,bound*(39*j)^2⟩,
    first,second*j,total,speed*j⟩

def connection (r : Data) (v w : Nat → Int) (i : Nat) : Bool :=
  decide (r.start = v i) && decide ((v (i+12) - r.speed).natAbs ≤ 8) &&
    decide (r.stop = w i) && decide (r.finish = w (i+12))

end K47N.Spread
end
