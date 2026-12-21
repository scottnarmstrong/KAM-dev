/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Std

/-!
Parallel evaluation of the absolute coefficient sum. Each lane contains
w low bits and a sign bit. The modulus uses two entire lanes and four more
bits. The result is four times the sequential integer total when 2*n ≤ w.
-/

public section
namespace SJSUReplay.Radix

@[expose] def half (w : Nat) := (2 : Nat)^w
@[expose] def radix (w : Nat) := (2 : Nat)^(w+1)

@[expose] def bias (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => half w + (bias w n <<< (w+1))

@[expose] def stripe (w : Nat) : Nat → Nat
  | 0 => 0
  | 1 => radix w - 1
  | n+2 => radix w - 1 + (stripe w n <<< (2*(w+1)))

@[expose, inline] def digits (w n : Nat) (p : Int) :=
  let v := p + (bias w n : Int)
  (v - ((v >>> ((w+1)*n)) <<< ((w+1)*n))).toNat

/-- Turn unsigned offset digits into the magnitudes of their centered values. -/
@[expose, inline] def unsigned (w n x : Nat) :=
  let h := bias w n
  let neg := h - (x &&& h)
  let flags := neg >>> w
  (x ^^^ (2*neg-flags)) + flags - h

@[expose, inline] def absolute (w n : Nat) (p : Int) := unsigned w n (digits w n p)

@[expose, inline] def even (w n x : Nat) := x &&& stripe w n
@[expose, inline] def odd (w n x : Nat) := (x-even w n x) >>> (w+1)

@[expose] def modulus (w : Nat) := 16 * radix w ^ 2 - 1

@[expose, inline] def score (w n : Nat) (p : Int) :=
  let x := absolute w n p
  let u := even w n x
  let v := (x-u) >>> (w+1)
  ((4*u+v)*4^n) % modulus w

/-- Sequential specification at an arbitrary lane width. -/
@[expose] def shift (w : Nat) (p : Int) :=
  (p + (half w : Int)) / (radix w : Int)

@[expose] def digit (w : Nat) (p : Int) := p - (radix w : Int)*shift w p

@[expose] def slow (w : Nat) : Nat → Int → Nat
  | 0, _ => 0
  | n+1, p => (digit w p).natAbs * 4^(n+1) + slow w n (shift w p)

end SJSUReplay.Radix
