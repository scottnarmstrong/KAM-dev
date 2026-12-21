/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Wire

/-!
Trial data for unaveraged SJSU. Integer divisions and the selection of a
basis affect the chance of success. All dynamical conclusions come from
checks on the resulting data, independent of how they were constructed.
-/

public section
namespace SJSUTaylor
open SJSUReplay

abbrev Vec := Array Int

structure Tick where
  z : Vec
  f : Vec
  deriving DecidableEq, BEq

@[expose, inline] def atI (a : Vec) (i : Nat) : Int := a.getD i 0
@[expose, inline] def setI (a : Vec) (i : Nat) (x : Int) : Vec :=
  a.setIfInBounds i x

@[expose] def makeVec (size : Nat) (f : Nat → Int) : Vec := Id.run do
  let mut v := Array.emptyWithCapacity size
  for i in [:size] do
    v := v.push (f i)
  return v

@[expose] def ratios : Vec := #[mass 0, mass 1, mass 2]

@[expose] def slotIx (i : Slot) : Nat := Wire.ix i
@[expose] def point (x : Vec) : Point := fun i => atI x (slotIx i)
@[expose] def matrix (f : Vec) : Matrix := fun i j => atI f (12*slotIx i+slotIx j)

/-- An integer approximation to an inverse. Rows are reduced at 128 fractional bits.
Slack of 2⁻¹⁵ in its norm is charged to the residual. -/
@[expose] def inverse (a : Vec) : Vec := Id.run do
  let mut b := makeVec 288 fun k =>
    if k%24 < 12 then atI a (12*(k/24)+k%24) <<< 32
    else if k/24+12 = k%24 then 2^128 else 0
  for p in [:12] do
    let mut pivot := p
    for i in [p+1:12] do
      if (atI b (24*pivot+p)).natAbs < (atI b (24*i+p)).natAbs then pivot := i
    if pivot != p then
      for j in [p:24] do
        let v := atI b (24*p+j)
        b := setI b (24*p+j) (atI b (24*pivot+j))
        b := setI b (24*pivot+j) v
    let divisor := atI b (24*p+p)
    for j in [p+1:24] do
      b := setI b (24*p+j) ((atI b (24*p+j) <<< 128) / divisor)
    for i in [:12] do
      if i != p then
        let mult := atI b (24*i+p)
        for j in [p+1:24] do
          let correction := (mult * atI b (24*p+j)) >>> 128
          b := setI b (24*i+j) (atI b (24*i+j)-correction)
  return makeVec 144 fun k => (atI b (24*(k/12)+12+k%12)*32767) >>> 111

@[expose] def rows (x : Vec) : Nat := Id.run do
  let mut r := 0
  for i in [:12] do
    let mut s := 0
    for j in [:12] do s := s + (atI x (12*i+j)).natAbs
    r := max r s
  return r

@[expose] def estimate (z : Point) (i : Body) : Reading :=
  let q := distance z 0 i
  let v := distance z 1 i
  let d := inner z i
  let g := solar * (2^160 + mass i)
  let w : Int := Nat.sqrt (2^512/q.toNat)
  let a := 2*w - (v <<< 96)/g
  let e := 2^96 - (q*v-d^2)*a/(g <<< 320)
  ⟨w,a,e⟩

@[expose, noinline] def observe (s : Tick) : Vertex :=
  let p := inverse s.f
  let z := point s.z
  ⟨z,matrix s.f,matrix p,rows s.f,rows p,(tab3 (estimate z)).get⟩

@[expose] def init (rev : Bool) (x : Vec) : Tick :=
  let z := SJSUReplay.initial rev
  let coords := #[z (0,0,0),z (0,0,1),z (0,1,0),z (0,1,1),z (0,2,0),z (0,2,1),
    z (1,0,0),z (1,0,1),z (1,1,0),z (1,1,1),z (1,2,0),z (1,2,1)]
  ⟨coords, makeVec 144 fun i =>
    let f := (atI x i * 131071) <<< 19
    if rev && i ≥ 72 then -f else f⟩

end SJSUTaylor
