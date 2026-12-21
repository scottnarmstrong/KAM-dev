/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Ten.Proposal

/-!
Decode a trial step from untrusted bytes. All paths return ordinary
integer data or failure. No conclusion will depend on decoding the
intended numbers, only on the tests for the numbers actually read.
-/

public section
namespace SJSUFeed
open SJSUTaylor SJSUReplay

@[expose, inline] def digit (b : ByteArray) (i : Nat) : UInt64 :=
  ((b[i]?.getD 0)-33).toUInt64

@[expose, inline] def limb (b : ByteArray) (i : Nat) : Nat :=
  (digit b i ||| (digit b (i+1) <<< 6) ||| (digit b (i+2) <<< 12) |||
    (digit b (i+3) <<< 18) ||| (digit b (i+4) <<< 24) ||| (digit b (i+5) <<< 30) |||
    (digit b (i+6) <<< 36) ||| (digit b (i+7) <<< 42) ||| (digit b (i+8) <<< 48) |||
    (digit b (i+9) <<< 54)).toNat

@[expose] def wide (b : ByteArray) (start n : Nat) : Vec :=
  makeVec n fun k =>
    let i := start+30*k
    let x := limb b i + ((limb b (i+10) + (limb b (i+20) <<< 60)) <<< 60)
    (x:Int) - 2^179

@[expose] def narrow (b : ByteArray) (start n : Nat) : Vec :=
  makeVec n fun k =>
    let i := start+20*k
    ((limb b i + (limb b (i+10) <<< 60) : Nat):Int) - 2^119

structure Sample where
  poly : Jet
  stop : Tick
  offset : Nat

@[expose, noinline] def decode (b : ByteArray) (i : Nat) : Option Sample :=
  let p := (digit b i).toNat
  let m := (digit b (i+1)).toNat
  let a := i+2
  let f := a+30*(18*p+24)
  let stop := f+20*(90*m+288)
  if p = 0 || p > 79 || m = 0 || m > 47 || m > p || stop > b.size then none
  else
    let x := wide b a (6*p+12)
    let s := wide b (a+30*(6*p+12)) (6*p)
    let w := wide b (a+30*(12*p+12)) (6*p)
    let z := wide b (f-360) 12
    let j := narrow b f (18*m)
    let y := narrow b (f+20*18*m) (72*(m+2))
    let v := narrow b (stop-2880) 144
    some ⟨Ten.toSeries p m ⟨x,#[],s,w⟩ ⟨j,#[]⟩ y,⟨z,v⟩,stop⟩

end SJSUFeed
