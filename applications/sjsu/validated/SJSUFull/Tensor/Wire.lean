/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Node

/-!
The second input stream stores four components on each of six edges,
then six position polynomials for each of the 78 unordered pairs of
input columns. Only the integer checks give this layout any meaning.
-/

public section
namespace SJSUQuadratic.Tensor
open SJSUTaylor SJSUReplay
open SJSUFlex.Adaptive (pad)

@[expose] def pairIx (i j : Slot) :=
  let p := min (slotIx i) (slotIx j)
  let q := max (slotIx i) (slotIx j)
  (12*p+q)-p*(p+1)/2

@[expose] def unpackCell (x : Vec) : Cell :=
  fun i j k => atI x (78*slotIx k+pairIx i j)

structure Pin where
  tick : Tick
  z : Cell

@[expose] def endpoint (s : Tick) (b : ByteArray) : Pin :=
  ⟨s,unpackCell (SJSUFeed.narrow b 0 936)⟩

@[expose] def Pin.data (s : Pin) : PointData := ⟨observe s.tick,s.z⟩

@[expose] def series (x : Vec) (l n : Nat) : Saved Series4 :=
  let arr := tab2 fun i => tab2 fun j => pad x ((4*l+2*i.val+j.val)*n) 1 n 47
  bindTable arr fun q => ⟨fun i => (q i).get,4⟩

@[expose] def unpackFactors (x : Vec) (n : Nat) : Factors :=
  let a := tab3 fun i => series x i.val n
  let b := tab3 fun i => series x (3+i.val) n
  bindTable a fun s => bindTable b fun p =>
    let c := tab3 fun i => tab3 fun k =>
      let ix : Body := if i.val+k.val = 1 then 0 else if i.val+k.val = 2 then 1 else 2
      let f := (p ix).get
      tab2 fun r => tab2 fun l =>
        if k < i then (f r l).map Int.neg else f r l
    bindTable c fun q => ⟨fun i => (s i).get,fun i k r => (((q i).get k).get r).get⟩

@[expose] def unpackMixed (x : Vec) (n : Nat) : Saved Mixed :=
  let a := tab12 fun i => tab12 fun j => tab3 fun k => tab2 fun r =>
    pad x ((pairIx i j*6+2*k.val+r.val)*n) 1 n 49
  bindTable a fun q => ⟨fun i j k => (((q i).get j).get k).get,144⟩

structure Extra where
  h : Factors
  z : Mixed
  offset : Nat

@[expose, noinline] def decode (b : ByteArray) (i : Nat) : Option Extra :=
  let m := (SJSUFeed.digit b i).toNat
  let n := (SJSUFeed.digit b (i+1)).toNat
  let a := i+2
  let f := a+20*24*m
  let stop := f+20*468*n
  if m = 0 || m > 47 || n < 2 || n > 49 || stop > b.size then none
  else
    let x := SJSUFeed.narrow b a (24*m)
    let y := SJSUFeed.narrow b f (468*n)
    bindTable (unpackMixed y n) fun z => some ⟨unpackFactors x m,z,stop⟩

end SJSUQuadratic.Tensor
