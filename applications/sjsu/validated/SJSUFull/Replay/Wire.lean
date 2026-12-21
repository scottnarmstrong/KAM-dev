/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Series

/-!
Little-endian format for the untrusted trial data. Signed words are two's complement.
The reader checks lengths. The resulting integers have no special status in the proof.
-/

public section
namespace SJSUReplay.Wire

@[expose] def vertexBytes : Nat := 8*488
@[expose] def jetBytes : Nat := 8*12006

@[expose] def limb (x : ByteArray) (i : Nat) : Nat :=
  let j := i*8
  let byte := fun k : Nat => (x[j+k]?.getD 0).toUInt64
  (byte 0 ||| (byte 1 <<< 8) ||| (byte 2 <<< 16) ||| (byte 3 <<< 24) |||
   (byte 4 <<< 32) ||| (byte 5 <<< 40) ||| (byte 6 <<< 48) ||| (byte 7 <<< 56)).toNat

@[expose] def signed (x : ByteArray) (i : Nat) : Int :=
  let u := limb x i
  if u < 2^63 then (u : Int) else (u : Int)-2^64

@[expose] def mat (x : ByteArray) (i : Nat) : Int :=
  signed x (i+1)*2^64 + (limb x i : Int)

@[expose] def real (x : ByteArray) (i : Nat) : Int :=
  mat x (i+1)*2^64 + (limb x i : Int)

@[expose] def ix (s : Slot) : Nat := s.1.val*6 + s.2.1.val*2 + s.2.2.val

@[expose] def readVertex (x : ByteArray) : Vertex where
  z := (tab12 fun i => real x (3*ix i)).get
  f :=
    let rows := tab12 fun i => tab12 fun j => mat x (36 + 2*(12*ix i+ix j))
    bindTable rows fun f => fun i => (f i).get
  inv :=
    let rows := tab12 fun i => tab12 fun j => signed x (324 + 12*ix i+ix j)
    bindTable rows fun f => fun i => (f i).get
  b := min (6*2^96) ((limb x 468+1)*2^48)
  p := limb x 469
  obs := (tab3 fun i =>
    let k := 470+6*i.val
    ⟨mat x k,mat x (k+2),mat x (k+4)⟩).get

@[expose] def readEdge (x : ByteArray) (i : Nat) : Edge :=
  let p := 7830+696*i
  let squares := (List.range 73).map fun k => real x (p+3*k)*2^160
  let weights := (List.range 73).map fun k => real x (p+219+3*k)
  let tensor := tab3 fun j =>
    (List.range 43).map fun k => mat x (p+438+86*j.val+2*k)
  bindTable tensor fun t =>
  ⟨squares ++ List.replicate 76 0,weights,
    fun a b => if a = 0 then (if b = 0 then t 0 else t 1)
               else (if b = 0 then t 1 else t 2)⟩

@[expose] def readJet (x : ByteArray) : Jet :=
  let q := tab3 fun i => tab2 fun a =>
    let p := 225*(2*i.val+a.val)
    (List.range 75).map fun k => real x (p+3*k)
  let f := tab12 fun j => tab3 fun i => tab2 fun a =>
    let p := 1350+90*(6*ix j+2*i.val+a.val)
    (List.range 45).map fun k => mat x (p+2*k)
  let single := tab3 fun i => readEdge x i.val
  let pairs := tab3 fun i => readEdge x (3+i.val)
  bindTable q fun q₀ => bindTable f fun f₀ =>
  bindTable single fun s => bindTable pairs fun p =>
  let pairAt := fun i k : Body =>
    if i = k then s i else if i.val+k.val = 1 then p 0
    else if i.val+k.val = 2 then p 1 else p 2
  ⟨fun i => (q₀ i).get,fun j i => ((f₀ j).get i).get,s,pairAt⟩

end SJSUReplay.Wire
