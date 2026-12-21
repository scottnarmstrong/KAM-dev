/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Expand

/-!
The binary digits of i or i(i-1), packed by bit position. The lists are
small since each term has a single bit per coefficient. All indices used
in the checker are compared with the definitions in MaskProof.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix SJSUWords

@[expose] def upper (a b m : Nat) : Nat :=
  ((2^a-1) <<< a) * copies (2*b) (2*b*m)

@[expose] def widen (a b : Nat) : Nat → Nat → Nat
  | 0, x => x % 2^a
  | k+1, x =>
    let y := widen (2*a) (2*b) k x
    let hi := y &&& upper a b (2^k)
    y-hi + (hi <<< (b-a))

@[expose] def positionBits : List Nat :=
  [ 0x0,
    0x4cccccccccccccccccc,
    0x787878787878787878,
    0x7d02fd02fd02fd02fd0,
    0x5601a9fe5601a9fe560,
    0x180064ab67ff9b54980,
    0x1fffe3992d552d98e00,
    0x35554ad24999ce1f000,
    0x59998ce38e1e0fe0000,
    0x1e1e0f03f01ff000000,
    0x601ff003ffe00000000,
    0x1ffffc00000000000,
    0x7fe0000000000000000 ]

@[expose] def frameBits : List Nat :=
  [ 0x0,
    0xccccccccccc,
    0x187878787878,
    0xfd02fd02fd0,
    0x5601a9fe560,
    0x167ff9b54980,
    0x12d552d98e00,
    0x4999ce1f000,
    0x18e1e0fe0000,
    0x1f01ff000000,
    0x1ffe00000000 ]

@[expose] def distanceBits : List Nat :=
  [ 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0xccccccccccccccccccccccccccccccccccccc,
    0x10f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00ff00ff00ff00ff00ff00,
    0x1f0000ffff0000ffff0000ffff0000ffff0000,
    0xffffffff00000000ffffffff00000000,
    0xffffffffffffffff0000000000000000,
    0x1fffff00000000000000000000000000000000 ]

@[expose] def forceBits : List Nat :=
  [ 0xaaaaaaaaaaaaaaaaaa,
    0xcccccccccccccccccc,
    0xf0f0f0f0f0f0f0f0f0,
    0x100ff00ff00ff00ff00,
    0xffff0000ffff0000,
    0xffffffff00000000,
    0x1ff0000000000000000,
    0x0 ]

@[expose] def mask (w depth : Nat) (bits : List Nat) (k : Nat) : Nat :=
  widen 1 (w+1) depth (bits[k]?.getD 0) * (radix w - 1)

@[expose] def selectSum (sel : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => selectSum sel x k + ((x &&& sel k) <<< k)

@[expose] def scaled (w b n : Nat) (sel : Nat → Nat) (depth x : Nat) : Int :=
  let v := selectSum sel (clip w b n x) depth
  let z := selectSum sel (SJSUWords.offset w b n) depth
  (v:Int)-(z:Int)

@[expose] def forceSlope (x : Nat) : Int :=
  scaled 543 162 73 (mask 543 7 forceBits) 8 x / (radix 543:Int)

@[expose] def distanceSlope (x : Nat) : Int :=
  scaled 543 330 149 (mask 543 8 distanceBits) 8 x / (radix 543:Int)

@[expose] def positionAccel (x : Nat) : Int :=
  scaled 543 165 75 (mask 543 7 positionBits) 13 x / (radix 543:Int)^2

@[expose] def frameAccel (x : Nat) : Int :=
  scaled 383 99 45 (mask 383 6 frameBits) 11 x / (radix 383:Int)^2

end SJSUFast
