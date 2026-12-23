/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Shared

/-!
# Reading external proposals

A proposal supplies raw integers. The decoding is total. Bounds on
the actual dynamics are derived from tests on the decoded values.
-/
@[expose] public section
namespace SS9L.Read
open SS9.Wide

structure Cursor where
  bytes : ByteArray
  index : Nat
  ok : Bool

@[inline] def digit (s : ByteArray) (i : Nat) : UInt64 :=
  if h : i < s.size then (s[i] - 48).toUInt64 else 255

def consume (s : ByteArray) : Nat → Nat → Nat → Option Nat
  | 0, _, x => some x
  | n+1, i, x =>
    let a := digit s i
    let b := digit s (i+1)
    let c := digit s (i+2)
    let d := digit s (i+3)
    let e := digit s (i+4)
    let f := digit s (i+5)
    let g := digit s (i+6)
    let h := digit s (i+7)
    let j := digit s (i+8)
    let k := digit s (i+9)
    if a ||| b ||| c ||| d ||| e ||| f ||| g ||| h ||| j ||| k < 64 then
      let v := a <<< 54 ||| b <<< 48 ||| c <<< 42 ||| d <<< 36 ||| e <<< 30 |||
        f <<< 24 ||| g <<< 18 ||| h <<< 12 ||| j <<< 6 ||| k
      consume s n (i+10) ((x <<< 60) + v.toNat)
    else none

def next (s : Cursor) : Int × Cursor :=
  let a := digit s.bytes s.index
  let b := digit s.bytes (s.index+1)
  let d := 64*a.toNat+b.toNat
  let n := d/2
  if s.ok && a < 64 && b < 64 then
    match consume s.bytes n (s.index+2) 0 with
    | none => (0,{s with ok := false})
    | some u =>
      let neg := d%2 == 1
      (if neg then -(u:Int) else u,
        ⟨s.bytes,s.index+2+10*n,!(neg && u == 0)⟩)
  else (0,{s with ok := false})

def many : Nat → Cursor → Array Int → Array Int × Cursor
  | 0, s, a => (a,s)
  | n+1, s, a =>
    let (x,t) := next s
    if t.ok then many n t (a.push x) else (a,t)

def wordsAt (s : Cursor) (n : Nat) : Array Int × Cursor := many n s (Array.emptyWithCapacity n)

def node (s : Cursor) : Node × Cursor :=
  let (a,t) := wordsAt s 162
  (⟨fun i ↦ a[i]?.getD 0,
    fun i ↦ (a[54+i]?.getD 0).toNat,fun i ↦ (a[108+i]?.getD 0).toNat⟩,t)

def piece (s : Cursor) : Piece × Cursor :=
  let h := digit s.bytes s.index
  let (a,t) := wordsAt ⟨s.bytes,s.index+1,s.ok && (h == 1 || h == 2)⟩ 1800
  (⟨h == 1,fun i ↦ a[i]?.getD 0,fun k i ↦ a[27+27*k+i]?.getD 0,
    fun i ↦ a[1485+i]?.getD 0,fun k i ↦ a[1530+6*k+i]?.getD 0⟩,t)

def start (s : ByteArray) : Cursor := ⟨s,0,true⟩
def finish (s : Cursor) : Bool := s.ok && s.index == s.bytes.size

structure One where
  left : Node
  data : Piece
  right : Node
  endAt : Cursor

def one (s : ByteArray) : One :=
  let (v,t) := node (start s)
  let (p,u) := piece t
  let (w,j) := node u
  ⟨v,p,w,j⟩

end SS9L.Read
end
